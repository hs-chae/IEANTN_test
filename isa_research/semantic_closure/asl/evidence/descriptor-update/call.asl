Fault TestDescriptor(boolean clearAF, boolean clearAP)
    TLBRecord result;
    if clearAF then result.descupdate.AF = FALSE;
    if clearAP then result.descupdate.AP = FALSE;
    FaultRecord incoming;
    incoming.statuscode = Fault_None;
    fault = AArch64.CheckAndUpdateDescriptor(result.descupdate, incoming, FALSE, Zeros(64), AccType_NORMAL, FALSE, FALSE, FALSE);
    return fault.statuscode;
