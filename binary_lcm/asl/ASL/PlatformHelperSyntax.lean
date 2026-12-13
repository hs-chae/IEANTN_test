import ASL.PlatformQuote
import ASL.PlatformInputs

namespace BinaryLCM.ASL.Platform
open Offside

def readXPath := procedureLines PlatformInputs.generalRegs "bits(width) X[integer n]"
def writeXPath := procedureLines PlatformInputs.generalRegs "X[integer n] = bits(width) value"
def readPCPath := procedureLines PlatformInputs.programCounter "bits(64) PC[]"
def branchToPath := procedureLines PlatformInputs.branchTo "BranchTo(bits(N) target, BranchType branch_type)"
def branchAddrPath := procedureLines PlatformInputs.branchAddr "bits(64) AArch64.BranchAddr(bits(64) vaddress)"
def addrTopPath := procedureLines PlatformInputs.addrTop "integer AddrTop(bits(64) address, boolean IsInstr, bits(2) el)"
def retPath := compile PlatformInputs.ret
def directPath := compile PlatformInputs.bUncond
def strPath := compile PlatformInputs.strReg
def extendPath := procedureLines PlatformInputs.extendReg "bits(N) ExtendReg(integer reg, ExtendType exttype, integer shift)"
def endianPath := procedureLines PlatformInputs.bigEndian "boolean BigEndian()"
def memWritePath := procedureLines PlatformInputs.mem "Mem[bits(64) address, integer size, AccType acctype] = bits(size*8) value"
def memSingleWritePath := procedureLines PlatformInputs.memSingle "AArch64.MemSingle[bits(64) address, integer size, AccType acctype, boolean wasaligned] = bits(size*8) value"
def memSingleReadPath := procedureLines PlatformInputs.memSingle "bits(size*8) AArch64.MemSingle[bits(64) address, integer size, AccType acctype, boolean wasaligned]"

def alignPath := procedureHeader PlatformInputs.alignment (Lexer.lines
  "boolean AArch64.CheckAlignment(bits(64) address, integer alignment, AccType acctype,
                               boolean iswrite)")

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
def readXCode : Code := asl_checked_code% readXPath
theorem readX_parsed : readXPath = some readXCode := by rfl
def writeXCode : Code := asl_checked_code% writeXPath
theorem writeX_parsed : writeXPath = some writeXCode := by rfl
def readPCCode : Code := asl_checked_code% readPCPath
theorem readPC_parsed : readPCPath = some readPCCode := by rfl
def branchToCode : Code := asl_checked_code% branchToPath
theorem branchTo_parsed : branchToPath = some branchToCode := by rfl
def branchAddrCode : Code := asl_checked_code% branchAddrPath
theorem branchAddr_parsed : branchAddrPath = some branchAddrCode := by rfl
def addrTopCode : Code := asl_checked_code% addrTopPath
theorem addrTop_parsed : addrTopPath = some addrTopCode := by rfl
def retCode : Code := asl_checked_code% retPath
theorem ret_parsed : retPath = some retCode := by rfl
def directCode : Code := asl_checked_code% directPath
theorem direct_parsed : directPath = some directCode := by rfl
def strCode : Code := asl_checked_code% strPath
theorem str_parsed : strPath = some strCode := by rfl
def extendCode : Code := asl_checked_code% extendPath
theorem extend_parsed : extendPath = some extendCode := by rfl
def endianCode : Code := asl_checked_code% endianPath
theorem endian_parsed : endianPath = some endianCode := by rfl
def memWriteCode : Code := asl_checked_code% memWritePath
theorem memWrite_parsed : memWritePath = some memWriteCode := by rfl
def memSingleWriteCode : Code := asl_checked_code% memSingleWritePath
theorem memSingleWrite_parsed : memSingleWritePath = some memSingleWriteCode := by rfl
def memSingleReadCode : Code := asl_checked_code% memSingleReadPath
theorem memSingleRead_parsed : memSingleReadPath = some memSingleReadCode := by rfl

def alignCode : Code := asl_checked_code% alignPath
theorem align_parsed : alignPath = some alignCode := by rfl

end BinaryLCM.ASL.Platform
