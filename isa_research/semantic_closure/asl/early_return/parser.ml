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

let () =
  let f = open_in Sys.argv.(1) in
  let buf = Lexing.from_channel f in
  ignore (Asl_parser.declarations_start (Lexersupport.offside_token Lexer.token) buf);
  close_in f;
  try while true do print_endline (classify (read_line ())) done
  with End_of_file -> ()
