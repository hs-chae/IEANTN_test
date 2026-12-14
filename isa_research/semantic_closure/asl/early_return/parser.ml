(* Classify the historical parser's complete return-statement AST before typing.
   Each stdin line is one complete, comment-free statement from the release. *)
let classify text =
  let input = Lexing.from_string text in
  let lexer = Lexersupport.offside_token Lexer.token in
  try
    match Asl_parser.stmt_command_start lexer input with
    | Asl_ast.Stmt_ProcReturn _ -> "void"
    | Asl_ast.Stmt_FunReturn (Asl_ast.Expr_Tuple xs, _) ->
        "tuple:" ^ string_of_int (List.length xs)
    | Asl_ast.Stmt_FunReturn _ -> "one"
    | _ -> "different-statement"
  with Asl_parser.Error | Failure _ -> "parser-error"

let decl header =
  let input = Lexing.from_string (header ^ "\n    return;\n") in
  let lex = Lexersupport.offside_token Lexer.token in
  try
    match Asl_parser.declarations_start lex input with
    | [Asl_ast.Decl_FunDefn (Asl_ast.Type_Tuple [], _, _, _, _)] -> "unit function"
    | [Asl_ast.Decl_FunDefn _] -> "function"
    | [Asl_ast.Decl_ProcDefn _] -> "procedure"
    | [Asl_ast.Decl_VarGetterDefn _] -> "variable getter"
    | [Asl_ast.Decl_ArrayGetterDefn _] -> "array getter"
    | [Asl_ast.Decl_VarSetterDefn _] -> "variable setter"
    | [Asl_ast.Decl_ArraySetterDefn _] -> "array setter"
    | _ -> "unknown-declaration"
  with Asl_parser.Error | Failure _ -> "parser-error"

let () =
  let f = open_in Sys.argv.(1) in
  let buf = Lexing.from_channel f in
  ignore (Asl_parser.declarations_start (Lexersupport.offside_token Lexer.token) buf);
  close_in f;
  let process = if Array.length Sys.argv = 3 then begin
      let types = open_in Sys.argv.(2) in
      (try while true do Asl_ast.addTypeIdent (Asl_ast.Ident (input_line types)) done
       with End_of_file -> close_in types);
      decl
    end else classify in
  try while true do print_endline (process (read_line ())) done
  with End_of_file -> ()
