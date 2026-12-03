(* A Frama-C plug-in that prints the place of every statement Eva analysed, "STMT reached file:line:column function"
   or "STMT unreached file:line:column function", for verify/run_eva.sh to merge across the entry points of a harness: each entry
   point is an analysis of its own, so the coverage that counts is that of all of them together. A place, not a
   statement: the static inline functions of a header have a copy per source file, any of which may reach it. *)
let () =
  Boot.Main.extend (fun () ->
      if Eva.Analysis.is_computed () then
        Globals.Functions.iter (fun kf ->
            if Kernel_function.is_definition kf then
              let fd = Kernel_function.get_definition kf in
              List.iter
                (fun s ->
                  let pos = fst (Cil_datatype.Stmt.loc s) in
                  let file = Filepath.Normalized.to_pretty_string pos.Filepath.pos_path in
                  Format.printf "STMT %s %s:%d:%d %s@."
                    (if Eva.Results.is_reachable s then "reached" else "unreached")
                    file pos.Filepath.pos_lnum (pos.Filepath.pos_cnum - pos.Filepath.pos_bol)
                    (Kernel_function.get_name kf))
                fd.Cil_types.sallstmts))
