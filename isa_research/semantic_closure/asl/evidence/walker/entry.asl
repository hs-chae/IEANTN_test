ConfigureWalk()
    TCR_EL1.E0PD0 = '0';
    TCR_EL1.E0PD1 = '0';
    TCR_EL1.EPD0 = '0';
    TCR_EL1.EPD1 = '0';
    TCR_EL1.HA = '0';
    TCR_EL1.HD = '0';
    TCR_EL1.HPD = '0';
    TCR_EL1.HPD0 = '0';
    TCR_EL1.HPD1 = '0';
    TCR_EL1.IPS = '101';
    TCR_EL1.IRGN0 = '01';
    TCR_EL1.IRGN1 = '00';
    TCR_EL1.NFD0 = '0';
    TCR_EL1.NFD1 = '0';
    TCR_EL1.NSA = '0';
    TCR_EL1.NSW = '0';
    TCR_EL1.ORGN0 = '01';
    TCR_EL1.ORGN1 = '00';
    TCR_EL1.PS = '000';
    TCR_EL1.SA = '0';
    TCR_EL1.SH0 = '00';
    TCR_EL1.SH1 = '00';
    TCR_EL1.SL0 = '00';
    TCR_EL1.SW = '0';
    TCR_EL1.T0SZ = '100111';
    TCR_EL1.T1SZ = '100111';
    TCR_EL1.TG0 = '00';
    TCR_EL1.TG1 = '00';
    SCTLR_EL1.M = '1';
    SCTLR_EL1.WXN = '0';
    SCTLR_EL1.EE = '0';
    SCTLR_EL1.C = '1';
    SCTLR_EL1.I = '1';
    MAIR_EL1 = '0000000000000000000000000000000000000000000000000000000011111111';
    PSTATE.EL = EL0;
    PSTATE.nRW = '0';
    TCR_EL1.TBI0 = '0';
    TCR_EL1.TBI1 = '0';
    TTBR0_EL1 = '0000000000000000000000000000000000000110000000000000000000000000';
    TableReads = 0;
    LastDescriptor = 0;

TLBRecord WalkAt(bits(64) va, AccType kind, boolean wr, integer size)
    ConfigureWalk();
    return AArch64.TranslationTableWalk(Zeros(52), TRUE, va, kind, wr, FALSE, FALSE, size);

AddressDescriptor StageAt(bits(64) va, AccType kind, boolean wr, integer size)
    ConfigureWalk();
    return AArch64.FirstStageTranslate(va, kind, wr, TRUE, size);
