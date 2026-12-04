/**
 * @file
 * @brief The memory map of bflat guests for ZKsync Airbender
 *
 * Airbender v3 keeps instructions and data apart: it decodes the
 * instructions ahead of the run from <output>.text (the .text section alone),
 * and a load from below the ROM bound reads <output>.bin. Each is its own
 * 4 MiB space at address 0 (common_constants/src/rom.rs ROM_BYTE_SIZE), and
 * the circuits take them as two tables: the decoder from the text, the ROM
 * table of the memory circuits from the image. So the code has the whole
 * instruction space, and everything read as data - .rodata, the load copy of
 * the RAM block and the unwind tables - lies in the data space over the same
 * addresses. Nothing reads the code as data: the Nethermind guest computes
 * the same, in the same cycles, with every byte of .text in its .bin
 * replaced. Earlier versions bound one 2 MiB ROM (circuit_defs/<machine>/
 * src/lib.rs MAX_ROM_SIZE) and decode the instructions from the image
 * itself: they cannot run this layout.
 *
 * Airbender starts with RAM zeroed, so whatever must run from RAM is copied
 * there by _start (entry.S) from one contiguous block of the data space.
 *
 * AIRBENDER_ROM_SIZE defaults to the v3 bound so an image that would not
 * prove fails to link, its unwind tables included unless the build drops
 * them (--remove-eh). The two spaces overlap, so the link passes
 * --no-check-sections (the platform manifest).
 *
 * v3 also proves only the unsigned RV32M instructions. The JIT leaves the
 * signed ones out of managed code (JitRiscVUnsignedMulDiv); for the native
 * code, bflat's post-link step (patch_elf --unsigned-muldiv) moves each one
 * into a trampoline in the area reserved at the end of .text.
 *
 * Copyright (C) 2026 Demerzel Solutions Limited (Nethermind)
 */
OUTPUT_FORMAT("elf32-littleriscv")
OUTPUT_ARCH("riscv")
ENTRY(_start)


MEMORY {
  /* RAM ends at 1 GiB, the address space the prover traces. Its origin
   * follows the ROM so an oversized image can still be simulated. */
  rom   (rx)  : ORIGIN = 0, LENGTH = 1024M
  /* The data space: what <output>.bin holds, over the same addresses. */
  romdata (r) : ORIGIN = 0, LENGTH = 1024M
  ram   (rw)  : ORIGIN = 64M, LENGTH = 960M
}

PHDRS {
  text PT_LOAD FLAGS(5);
  rodata PT_LOAD FLAGS(4);
  eh PT_LOAD FLAGS(4);
  ehhdr PT_LOAD FLAGS(4);
  data PT_LOAD FLAGS(6);
  tls PT_TLS;
}

SECTIONS
{
  .text : {
    __image_text_start = .;
    KEEP(*(.text.init))
    . = ALIGN(4);
    /* Early, so the copy of the exit sequence in the data space (.rom_head)
     * stays near address 0, and zkvm_platform_exit, which jumps to it, with
     * it. */
    KEEP(*(.text.airbender_finish))
    KEEP(*(.text.zkvm_platform_exit))
    . = ALIGN(4);
    *(.text._start)
    *(.text.__managed__Main)
    *(.text.*__managed__Main*)
    . = ALIGN(4);

    __start___managedcode = .;
    KEEP(*(__managedcode))
    __stop___managedcode  = .;
    . = ALIGN(4);

    __start___unbox = .;
    KEEP(*(__unbox))
    __stop___unbox  = .;

    *(.text .text.*)
    /* The native code is placed last, so all of it is within a jump of here. */
    . = ALIGN(4);
    __signed_tramp_start = .;
    . += 2048;
    __signed_tramp_end = .;
    . = ALIGN(16);
    __image_text_end = .;
  } >rom :text

  /* The data space starts with zeros, so no data has the address of a null
   * pointer, a load through one reads 0, and the image starts at address 0
   * (objcopy -O binary starts it at the lowest section). Among them, at the
   * address of airbender_exit_sequence in the code, is its copy: Airbender
   * takes the PC a finished run ends on from the unique exit sequence in the
   * image (entry.S). */
  .rom_head : {
    LONG(0)
    . = airbender_exit_sequence;
    KEEP(*(.rom_exit))
    . = ALIGN(256);
  } >romdata :rodata
  ASSERT(airbender_exit_sequence_copy == airbender_exit_sequence,
         "the copy of the exit sequence is not at its address in the code")

  .rodata : ALIGN(8) {
    *(.srodata .srodata.*)
    *(.rodata .rodata.*)
    /* The load copy of the RAM block follows: _start copies it by words. */
    . = ALIGN(16);
  } >romdata :rodata

  /* Everything initialised that runs from RAM, as one block _start copies:
   * keep every PROGBITS section between __ram_init_start and __ram_init_end,
   * and the TLS template last so .tbss (NOBITS) follows it directly. */
  .modules ALIGN(16) : {
    __ram_init_start = .;
    __start___modules = .;
    KEEP(*(__modules))
    __stop___modules  = .;
  } >ram AT>romdata :data

  .init_array ALIGN(8) : {
    PROVIDE_HIDDEN(__init_array_start = .);
    KEEP(*(SORT_BY_INIT_PRIORITY(.init_array.*)))
    KEEP(*(.init_array))
    PROVIDE_HIDDEN(__init_array_end = .);
  } >ram AT>romdata :data

  .fini_array ALIGN(8) : {
    PROVIDE_HIDDEN(__fini_array_start = .);
    KEEP(*(SORT_BY_INIT_PRIORITY(.fini_array.*)))
    KEEP(*(.fini_array))
    PROVIDE_HIDDEN(__fini_array_end = .);
  } >ram AT>romdata :data

  .got ALIGN(8) : {
    *(.got.plt)
    *(.got .got.*)
  } >ram AT>romdata :data

  .data ALIGN(64) : {
    __data_start = .;
    /* An opaque DSO token for __cxa_atexit; see the SP1 script. */
    PROVIDE_HIDDEN(__dso_handle = .);
    . += 8;
    *(.data .data.* .sdata .sdata.*)
    _data_end = .;
  } >ram AT>romdata :data

  .tdata ALIGN(8) : {
    __tdata_start = .;
    *(.tdata .tdata.* .gnu.linkonce.td.*)
    __tdata_end = .;
    . = ALIGN(4);
    __ram_init_end = .;
  } >ram AT>romdata :data :tls

  __ram_init_load = LOADADDR(.modules);
  /* The TLS module copies the template from here; its RAM copy is the
   * one _start made, so either address holds the same bytes. */
  __tdata_load = __tdata_start;
  __tdata_len = SIZEOF(.tdata);

  .tbss (NOLOAD) : {
    __tbss_start = .;
    *(.tbss .tbss.* .gnu.linkonce.tb.*)
    __tbss_end = .;
  } >ram :tls

  __tbss_len = SIZEOF(.tbss);

  .bss (NOLOAD) : ALIGN(8) {
    PROVIDE(_bss_start = .);
    *(.bss .bss.* .sbss .sbss.* COMMON .scommon);
    . = ALIGN(4);
    PROVIDE(_bss_end = .);
  } >ram

  . = ALIGN(8);
  PROVIDE(_global_pointer = .);

  /* The stack sits above .bss, growing down towards it; the heap takes the
   * rest of RAM above the stack. */
  . = ALIGN(16);
  PROVIDE(_init_stack_bottom = .);
  . += 16M;
  PROVIDE(_init_stack_top = .);
  PROVIDE(_kernel_heap_bottom = .);
  /* The bump pointer and heap floor cells pal/module.c shares with any
   * JIT-emitted inline allocation, at the top of RAM. */
  PROVIDE(g_zk_bump_ptr     = ORIGIN(ram) + LENGTH(ram) - 8);
  PROVIDE(g_zk_heap_floor   = ORIGIN(ram) + LENGTH(ram) - 16);
  PROVIDE(_kernel_heap_top  = ORIGIN(ram) + LENGTH(ram) - 24);
  PROVIDE(_kernel_heap_size = _kernel_heap_top - _kernel_heap_bottom);

  _end = .;

  /* .eh_frame and .dotnet_eh_table come last in the data space, after the
   * load copy of the RAM block, so --remove-eh (patch_elf, see the platform
   * manifest) drops them from the end of the image rather than leaving a hole
   * in it. Every address is explicit: the load copy has no VMA in the data
   * space, and the location counter after it is the RAM's. They come after
   * every other section: the TLS segment would take them in between .tdata
   * and .tbss, and objcopy would place them by its load address; and a NOLOAD
   * section after them would join their segment. Only their sizes are read:
   * an ADDR() of one, or a symbol assigned inside it, would keep an empty
   * table, which the linker then places in RAM. */
  __rom_image_end = __ram_init_load + (__ram_init_end - __ram_init_start);
  __rom_bound = DEFINED(AIRBENDER_ROM_SIZE) ? AIRBENDER_ROM_SIZE : 4M;
  __eh_frame_at = ALIGN(__rom_image_end, 8);
  __dotnet_eh_table_at = ALIGN(__eh_frame_at + SIZEOF(.eh_frame), 8);
  __eh_tables_end = __dotnet_eh_table_at + SIZEOF(.dotnet_eh_table);
  /* .eh_frame_hdr, the index libunwind searches by binary search, at the top
   * of the data space, above all of the code. lld sorts the index by the
   * offset of each function from it as an unsigned 32-bit number, which
   * orders the functions by address only if they all lie on one side of it;
   * among the code's addresses it would be out of order, and every lookup
   * would fall back to a scan of .eh_frame. pal/eh's synthetic program
   * headers report it as PT_GNU_EH_FRAME. */
  __eh_frame_hdr_at = (__rom_bound - SIZEOF(.eh_frame_hdr)) & ~7;

  .eh_frame __eh_frame_at : {
    KEEP(*(.eh_frame .eh_frame.*))
  } :eh

  .dotnet_eh_table __dotnet_eh_table_at : {
    KEEP(*(.dotnet_eh_table))
  } :eh

  .eh_frame_hdr __eh_frame_hdr_at : {
    __eh_frame_hdr_start = .;
    KEEP(*(.eh_frame_hdr))
    __eh_frame_hdr_end = .;
  } :ehhdr

  /* The data ends with the load copy of the RAM block when --remove-eh drops
   * the unwind tables, and with the tables otherwise. The linker cannot tell
   * which, so the platform manifest defines AIRBENDER_ROM_EH for a build that
   * keeps them, and the bounds then take them in: the data and the code stay
   * below the index. */
  __rom_end = DEFINED(AIRBENDER_ROM_EH) ? MAX(__rom_image_end, __eh_tables_end) : __rom_image_end;
  __rom_top = DEFINED(AIRBENDER_ROM_EH) ? __eh_frame_hdr_at : __rom_bound;
  ASSERT(__image_text_end <= __rom_top,
         "code does not fit Airbender's ROM; link with --defsym=AIRBENDER_ROM_SIZE=<bytes> to simulate it anyway")
  ASSERT(__rom_end <= __rom_top,
         "data does not fit Airbender's ROM; link with --defsym=AIRBENDER_ROM_SIZE=<bytes> to simulate it anyway")

  /DISCARD/ : {
    *(.debug*)
    *(.comment)
    *(.riscv.attributes)
  }
}
