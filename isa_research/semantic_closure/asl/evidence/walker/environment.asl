type TestTCR is (bits(1) E0PD0, bits(1) E0PD1, bits(1) EPD0, bits(1) EPD1, bits(1) HA, bits(1) HD, bits(1) HPD, bits(1) HPD0, bits(1) HPD1, bits(3) IPS, bits(2) IRGN0, bits(2) IRGN1, bits(1) NFD0, bits(1) NFD1, bits(1) NSA, bits(1) NSW, bits(2) ORGN0, bits(2) ORGN1, bits(3) PS, bits(1) SA, bits(2) SH0, bits(2) SH1, bits(2) SL0, bits(1) SW, bits(6) T0SZ, bits(6) T1SZ, bits(2) TG0, bits(2) TG1)
TestTCR TCR_EL1;
TestTCR TCR_EL2;
TestTCR TCR_EL3;
TestTCR VTCR_EL2;
TestTCR VSTCR_EL2;
type SCTLRType = __register 64 {0 M, 2 C, 12 I, 19 WXN, 25 EE, 28 nTLSMD};
SCTLRType SCTLR_EL1;
SCTLRType SCTLR_EL2;
SCTLRType SCTLR_EL3;
type TestHCR is (bit NV, bit NV1, bit NV2, bit TGE, bit DC)
TestHCR HCR_EL2;
type TestPState is (bits(2) EL, bits(5) M, bit PAN, bit UAO)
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
enumeration Unpredictable {Unpredictable_LARGEIPA, Unpredictable_RESTnSZ, Unpredictable_RESMAIR, Unpredictable_AFUPDATE};
enumeration Constraint {Constraint_FORCE, Constraint_FAULT, Constraint_FORCENOSLCHECK, Constraint_TRUE};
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

type MAIRType = bits(64);
bits(64) MAIR_EL1;
bits(64) MAIR_EL2;
bits(64) MAIR_EL3;
SCTLRType HSCTLR;
SCTLRType SCTLR;
type TestMPAM3 is (bit FORCE_NS, bit SDEFLT)
TestMPAM3 MPAM3_EL3;
boolean HaveMTEExt()
    return FALSE;
boolean HaveMPAMExt()
    return FALSE;
boolean HaveEMPAMExt()
    return FALSE;
boolean MPAMisEnabled()
    UNDEFINED;
boolean UsingAArch32()
    return FALSE;
(boolean,bits(2)) ELFromM32(bits(5) m)
    UNDEFINED;
MPAMinfo genMPAM(integer n, boolean d, boolean s)
    UNDEFINED;
boolean S2CacheDisabled(AccType k)
    UNDEFINED;
(Constraint,bits(8)) ConstrainUnpredictableBits(Unpredictable v)
    UNDEFINED;
integer TableReads;
integer LastDescriptor;
bits(64) _Mem[AddressDescriptor desc, integer size, AccessDescriptor ac]
    assert size == 8 && ac.page_table_walk && !ac.secondstage && !ac.s2fs1walk;
    assert desc.paddress.NS == '1' && desc.memattrs.memtype == MemType_Normal;
    assert desc.memattrs.inner.attrs == '11' && desc.memattrs.inner.hints == '11' && !desc.memattrs.inner.transient;
    assert desc.memattrs.outer.attrs == '11' && desc.memattrs.outer.hints == '11' && !desc.memattrs.outer.transient;
    assert !desc.memattrs.shareable && !desc.memattrs.outershareable && !desc.memattrs.tagged;
    assert ac.mpam.mpam_ns == '1' && IsZero(ac.mpam.partid) && IsZero(ac.mpam.pmg);
    p = UInt(desc.paddress.address);
    TableReads = TableReads + 1;
    LastDescriptor = p;
    case p of
        when 0x6000010 assert ac.level == 2; return '0000000000000000000000000000000000000110000000000001000000000011';
        when 0x6001000 assert ac.level == 3; return '0000000000000000000000000000000000000000010000000000010011000011';
        when 0x6001100 assert ac.level == 3; return '0000000001000000000000000000000000000000010000100000010001000011';
        when 0x6001108 assert ac.level == 3; return '0000000001000000000000000000000000000000010000100001010001000011';
        otherwise UNDEFINED;

type TestSCR is (bit SIF)
TestSCR SCR_EL3;
boolean InGuardedPage;
boolean HaveUAOExt()
    return FALSE;
boolean HavePANExt()
    return FALSE;
boolean HaveTrapLoadStoreMultipleDeviceExt()
    return FALSE;
boolean AArch32.ExecutingLSMInstr()
    UNDEFINED;
boolean AArch64.ExecutingATS1xPInstr()
    UNDEFINED;
AccessDescriptor CreateAccessDescriptor(AccType k)
    UNDEFINED;
_Mem[AddressDescriptor desc, integer size, AccessDescriptor ac] = bits(64) v
    UNDEFINED;
TLBRecord AArch64.TranslateAddressS1Off(bits(64) va, AccType k, boolean w)
    UNDEFINED;
AddressDescriptor AArch64.InstructionDevice(AddressDescriptor d, bits(64) va, bits(52) ip, integer n, AccType k, boolean w, boolean s2, boolean s1)
    UNDEFINED;
