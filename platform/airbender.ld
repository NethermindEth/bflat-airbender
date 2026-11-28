/**
 * @file
 * @brief The memory map of bflat guests for ZKsync Airbender
 *
 * Airbender reads instructions from a ROM at address 0 and starts with RAM
 * zeroed: the image is flat (objcopy -O binary), so everything initialised
 * is loaded in ROM, and whatever must run from RAM is copied there by _start
 * (entry.S) from one contiguous block.
 *
 * Airbender v3's ROM is 4 MiB (common_constants/src/rom.rs ROM_BYTE_SIZE);
 * earlier versions have 2 MiB (circuit_defs/<machine>/src/lib.rs
 * MAX_ROM_SIZE), and the simulator does not bound it. AIRBENDER_ROM_SIZE
 * defaults to the v3 limit so an image that would not prove fails to link,
 * its unwind tables included unless the build drops them (--remove-eh).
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
  ram   (rw)  : ORIGIN = 64M, LENGTH = 960M
}

PHDRS {
  text PT_LOAD FLAGS(5);
  rodata PT_LOAD FLAGS(4);
  eh PT_LOAD FLAGS(4);
  data PT_LOAD FLAGS(6);
  tls PT_TLS;
}

SECTIONS
{
  .text : {
    __image_text_start = .;
    KEEP(*(.text.init))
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

  .rodata ALIGN(32) : {
    *(.srodata .srodata.*)
    *(.rodata .rodata.*)
  } >rom :rodata

  /* Everything initialised that runs from RAM, as one block _start copies:
   * keep every PROGBITS section between __ram_init_start and __ram_init_end,
   * and the TLS template last so .tbss (NOBITS) follows it directly. */
  .modules ALIGN(16) : {
    __ram_init_start = .;
    __start___modules = .;
    KEEP(*(__modules))
    __stop___modules  = .;
  } >ram AT>rom :data

  .init_array ALIGN(8) : {
    PROVIDE_HIDDEN(__init_array_start = .);
    KEEP(*(SORT_BY_INIT_PRIORITY(.init_array.*)))
    KEEP(*(.init_array))
    PROVIDE_HIDDEN(__init_array_end = .);
  } >ram AT>rom :data

  .fini_array ALIGN(8) : {
    PROVIDE_HIDDEN(__fini_array_start = .);
    KEEP(*(SORT_BY_INIT_PRIORITY(.fini_array.*)))
    KEEP(*(.fini_array))
    PROVIDE_HIDDEN(__fini_array_end = .);
  } >ram AT>rom :data

  .got ALIGN(8) : {
    *(.got.plt)
    *(.got .got.*)
  } >ram AT>rom :data

  .data ALIGN(64) : {
    __data_start = .;
    /* An opaque DSO token for __cxa_atexit; see the SP1 script. */
    PROVIDE_HIDDEN(__dso_handle = .);
    . += 8;
    *(.data .data.* .sdata .sdata.*)
    _data_end = .;
  } >ram AT>rom :data

  .tdata ALIGN(8) : {
    __tdata_start = .;
    *(.tdata .tdata.* .gnu.linkonce.td.*)
    __tdata_end = .;
    . = ALIGN(4);
    __ram_init_end = .;
  } >ram AT>rom :data :tls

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

  /* The unwind tables come last in the ROM, after the load copy of the RAM
   * block, so --remove-eh (patch_elf, see the platform manifest) drops them
   * from the end of the flat image rather than leaving a hole in it. pal/eh's
   * synthetic program headers report .eh_frame_hdr as PT_GNU_EH_FRAME. The
   * address is explicit: the ROM region places by VMA, and the load copy
   * has none there. They come after every other section: the TLS segment
   * would take them in between .tdata and .tbss, and objcopy would place them
   * by its load address; and a NOLOAD section after them would join their
   * segment. */
  .eh_frame_hdr ALIGN(LOADADDR(.tdata) + SIZEOF(.tdata), 8) : {
    __eh_frame_hdr_start = .;
    KEEP(*(.eh_frame_hdr))
    __eh_frame_hdr_end = .;
  } :eh

  .eh_frame ALIGN(8) : {
    KEEP(*(.eh_frame .eh_frame.*))
  } :eh

  .dotnet_eh_table ALIGN(8) : {
    KEEP(*(.dotnet_eh_table))
  } :eh

  /* The ROM image ends with the load copy of the RAM block when --remove-eh
   * drops the unwind tables, and with the tables otherwise. The linker cannot
   * tell which, so the platform manifest defines AIRBENDER_ROM_EH for a build
   * that keeps them, and the bound then takes them in. */
  __rom_image_end = __ram_init_load + (__ram_init_end - __ram_init_start);
  /* The tables follow it in this order, each aligned to 8. Only their sizes
   * are read: an ADDR() of one, or a symbol assigned inside it, would keep an
   * empty table, which the linker then places in RAM. An empty one counts at
   * most 7 bytes of alignment. */
  __eh_tables_end = ALIGN(ALIGN(ALIGN(__rom_image_end, 8) + SIZEOF(.eh_frame_hdr), 8)
                          + SIZEOF(.eh_frame), 8) + SIZEOF(.dotnet_eh_table);
  __rom_end = DEFINED(AIRBENDER_ROM_EH) ? MAX(__rom_image_end, __eh_tables_end) : __rom_image_end;
  ASSERT(__rom_end <= (DEFINED(AIRBENDER_ROM_SIZE) ? AIRBENDER_ROM_SIZE : 4M),
         "image does not fit Airbender's ROM; link with --defsym=AIRBENDER_ROM_SIZE=<bytes> to simulate it anyway")

  /DISCARD/ : {
    *(.debug*)
    *(.comment)
    *(.riscv.attributes)
  }
}
