open Asllib
let classify s =
  try
    let tree = Builder.from_string ~ast_type:`Opn ~filename:"return.asl" ~ast_string:(s^"\n") `ASLv0 in
    match tree with
    | [{AST.desc = AST.D_Func { body = AST.SB_ASL stmt; _};_}] ->
        (match stmt.desc with
        | AST.S_Return None -> "void"
        | AST.S_Return (Some {desc = AST.E_Tuple xs; _}) -> "tuple:" ^ string_of_int (List.length xs)
        | AST.S_Return (Some _) -> "one"
        | _ -> "different-statement")
    | _ -> "different-declaration"
  with Error.ASLException _ -> "parser-error"
let declaration header =
  try
    let program = Builder.from_string ~ast_type:`Ast ~filename:"declaration.asl" ~ast_string:(header^"\n    return;\n") `ASLv0 in
    match program with
    | [{AST.desc = AST.D_Func f;_}] ->
      (match f.subprogram_type, f.return_type with
       | AST.ST_Procedure,None -> "procedure"
       | AST.ST_Function,Some _ -> "function"
       | AST.ST_Getter,Some _ -> "getter"
       | AST.ST_Setter,None -> "setter"
       | _ -> "different-slot")
    | _ -> "different-declaration"
  with Error.ASLException _ -> "parser-error"

let () =
  let inspect = if Array.length Sys.argv > 1 then declaration else classify in
  try while true do print_endline (inspect (read_line ())) done with End_of_file -> ()
