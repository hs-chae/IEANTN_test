func main() => integer
begin
  Visits = 0;
  let (a,b) = FlatPair();
  println(a); println(b); println(Visits);
  Visits = 0;
  let (c,d) = NestedPair();
  println(c); println(d); println(Visits);
  Visits = 0; println(ImmediateExit(TRUE)); println(Visits);
  Visits = 0; println(ImmediateExit(FALSE)); println(Visits);
  return 0;
end;
