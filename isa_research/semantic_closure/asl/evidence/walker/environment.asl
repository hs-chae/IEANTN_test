type TestTCR is (bits(1) E0PD0, bits(1) E0PD1, bits(1) EPD0, bits(1) EPD1, bits(1) HA, bits(1) HD, bits(1) HPD, bits(1) HPD0, bits(1) HPD1, bits(3) IPS, bits(2) IRGN0, bits(2) IRGN1, bits(1) NFD0, bits(1) NFD1, bits(1) NSA, bits(1) NSW, bits(2) ORGN0, bits(2) ORGN1, bits(3) PS, bits(1) SA, bits(2) SH0, bits(2) SH1, bits(2) SL0, bits(1) SW, bits(6) T0SZ, bits(6) T1SZ, bits(2) TG0, bits(2) TG1)
TestTCR TCR_EL1;
TestTCR TCR_EL2;
TestTCR TCR_EL3;
TestTCR VTCR_EL2;
TestTCR VSTCR_EL2;
type TestSCTLR is (bit EE)
TestSCTLR SCTLR_EL1;
TestSCTLR SCTLR_EL2;
TestSCTLR SCTLR_EL3;
type TestHCR is (bit NV, bit NV1)
TestHCR HCR_EL2;
type TestPState is (bits(2) EL)
TestPState PSTATE;
bits(64) TTBR0_EL1;
bits(64) TTBR0_EL2;
bits(64) TTBR0_EL3;
bits(64) TTBR1_EL1;
bits(64) TTBR1_EL2;
bits(64) VSTTBR_EL2;
bits(64) VTTBR_EL2;
constant bits(2) EL0 = '00';
constant bits(2) EL1 = '01';
constant bits(2) EL2 = '10';
constant bits(2) EL3 = '11';
enumeration Unpredictable {Unpredictable_LARGEIPA, Unpredictable_RESTnSZ};
enumeration Constraint {Constraint_FORCE, Constraint_FAULT, Constraint_FORCENOSLCHECK};
boolean AArch64.HaveHPDExt()
    return FALSE;

boolean EL2Enabled()
    return FALSE;

boolean HasS2Translation()
    return FALSE;

boolean Have52BitPAExt()
    return FALSE;

boolean Have52BitVAExt()
    return FALSE;

boolean HaveAccessFlagUpdateExt()
    return FALSE;

boolean HaveBlockBBM()
    return FALSE;

boolean HaveCommonNotPrivateTransExt()
    return FALSE;

boolean HaveDirtyBitModifierExt()
    return FALSE;

boolean HaveE0PDExt()
    return FALSE;

boolean HaveExtendedExecuteNeverExt()
    return FALSE;

boolean HaveNV2Ext()
    return FALSE;

boolean HaveNVExt()
    return FALSE;

boolean HaveSmallPageTblExt()
    return FALSE;

boolean IsSecure()
    return FALSE;

boolean IsSecureBelowEL3()
    return FALSE;

boolean IsSecureEL2Enabled()
    return FALSE;

boolean IsBlockDescriptorNTBitValid()
    return FALSE;

bits(2) S1TranslationRegime()
    return EL1;

boolean ELUsingAArch32(bits(2) el)
    return FALSE;

boolean HaveEL(bits(2) el)
    return el == EL0 || el == EL1;

boolean ELIsInHost(bits(2) el)
    return FALSE;

bits(2) AArch64.AccessUsesEL(AccType acctype)
    return EL0;

integer AddrTop(bits(64) addr, boolean fetch, bits(2) el)
    return 63;

integer PAMax()
    return 48;

Constraint ConstrainUnpredictable(Unpredictable v)
    UNDEFINED;

Unreachable()
    UNDEFINED;

bits(64) BigEndianReverse(bits(64) v)
    UNDEFINED;

boolean IsFault(AddressDescriptor d)
    return d.fault.statuscode != Fault_None;

AddressDescriptor AArch64.SecondStageWalk(AddressDescriptor d, bits(64) a, AccType k, boolean w, integer size, boolean hw)
    UNDEFINED;

MemoryAttributes S2AttrDecode(bits(2) sh, bits(4) attrs, AccType k)
    UNDEFINED;

MemoryAttributes TestAttrs()
    MemoryAttributes attrs;
    attrs.memtype = MemType_Normal;
    attrs.shareable = FALSE;
    attrs.outershareable = FALSE;
    return attrs;

MemoryAttributes WalkAttrDecode(bits(2) sh, bits(2) outer, bits(2) inner, boolean secondstage)
    assert sh == '00' && outer == '01' && inner == '01' && !secondstage;
    return TestAttrs();

MemoryAttributes AArch64.S1AttrDecode(bits(2) sh, bits(3) idx, AccType k)
    assert sh == '00' && idx == '000';
    return TestAttrs();

AccessDescriptor CreateAccessDescriptorPTW(AccType k, boolean s2, boolean s1, integer n)
    AccessDescriptor d;
    d.acctype = k;
    d.page_table_walk = TRUE;
    d.secondstage = s2;
    d.s2fs1walk = s1;
    d.level = n;
    return d;

integer TableReads;
integer LastDescriptor;
bits(64) _Mem[AddressDescriptor desc, integer size, AccessDescriptor ac]
    assert size == 8 && ac.page_table_walk && !ac.secondstage && !ac.s2fs1walk;
    assert desc.paddress.NS == '1' && desc.memattrs.memtype == MemType_Normal;
    p = UInt(desc.paddress.address);
    TableReads = TableReads + 1;
    LastDescriptor = p;
    case p of
        when 0x6000010 assert ac.level == 2; return '0000000000000000000000000000000000000110000000000001000000000011';
        when 0x6001000 assert ac.level == 3; return '0000000000000000000000000000000000000000010000000000010011000011';
        when 0x6001100 assert ac.level == 3; return '0000000001000000000000000000000000000000010000100000010001000011';
        when 0x6001108 assert ac.level == 3; return '0000000001000000000000000000000000000000010000100001010001000011';
        otherwise UNDEFINED;
