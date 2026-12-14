integer Visits;
integer Touch(integer n)
    Visits = Visits * 10 + n;
    return n;
integer Scalar(boolean first)
    if first then
        return Touch(1);
    return Touch(2);
(integer,integer,integer) TupleReturn()
    return (Touch(1), Touch(2), Touch(3));
ReturnVoid()
    return;
    Visits = 9;
integer LoopReturn()
    for i = 1 to 3
        if i == 2 then return Touch(4);
    return Touch(5);
integer TryReturn()
    try
        return Touch(6);
    catch e
        otherwise return Touch(7);
    return Touch(8);
integer FailOperand()
    Visits = 1;
    assert FALSE;
    return 2;
integer NestedFailure()
    return FailOperand();
    Visits = 9;
integer NoReturn()
    Visits = 2;
