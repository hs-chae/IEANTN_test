enumeration Fault {Fault_None, Fault_Translation};
type FaultRecord is (Fault statuscode)
type AddressDescriptor is (FaultRecord fault)
enumeration AccType {AccType_NORMAL, AccType_ATOMICRW, AccType_ORDEREDRW, AccType_ORDEREDATOMICRW, AccType_AT, AccType_DC, AccType_DC_UNPRIV};
enumeration Unpredictable {Unpredictable_AFUPDATE};
enumeration Constraint {Constraint_TRUE, Constraint_FALSE};
Constraint ConstrainUnpredictable(Unpredictable v)
    UNDEFINED;
boolean HasS2Translation()
    return FALSE;
AddressDescriptor AArch64.SecondStageWalk(AddressDescriptor desc, bits(64) addr, AccType acctype, boolean iswrite, integer size, boolean hwupdatewalk)
    UNDEFINED;
boolean IsFault(AddressDescriptor d)
    return d.fault.statuscode != Fault_None;
type AccessDescriptor is (AccType t)
AccessDescriptor CreateAccessDescriptor(AccType t)
    AccessDescriptor acc;
    acc.t = t;
    return acc;
bits(64) _Mem[AddressDescriptor d, integer size, AccessDescriptor ac]
    UNDEFINED;
_Mem[AddressDescriptor d, integer size, AccessDescriptor ac] = bits(64) val
    UNDEFINED;
bits(2) AArch64.AccessUsesEL(AccType acctype)
    return '00';
constant bits(2) EL2 = '10';
constant bits(2) EL3 = '11';
type SCTLR is (bit EE)
SCTLR SCTLR_EL1;
SCTLR SCTLR_EL2;
SCTLR SCTLR_EL3;
bits(64) BigEndianReverse(bits(64) v)
    UNDEFINED;
