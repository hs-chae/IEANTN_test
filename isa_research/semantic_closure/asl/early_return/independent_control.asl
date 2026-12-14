integer Visits;
integer Touch(integer n)
    Visits = Visits * 10 + n;
    return n;
(integer,integer) FlatPair()
    return (Touch(1),Touch(2));
(integer,integer) NestedPair()
    return ((Touch(1),Touch(2)));
integer ImmediateExit(boolean b)
    if b then
        return Touch(7);
    return Touch(8);
