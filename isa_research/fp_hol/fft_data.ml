let fp_fft_data64 = prove
 (`!b s. bytes_loaded s (word(b + 0)) fp_fft_ro <=>
  read (memory :> bytes64 (word (b + 0))) s = word 0x3fc0faeece14fcea /\
  read (memory :> bytes64 (word (b + 8))) s = word 0x40876bebadd1af88 /\
  read (memory :> bytes64 (word (b + 16))) s = word 0x40ec8636de12ace4 /\
  read (memory :> bytes64 (word (b + 24))) s = word 0x3e9d442800000000 /\
  read (memory :> bytes64 (word (b + 32))) s = word 0x407da65ce46ec6a6 /\
  read (memory :> bytes64 (word (b + 40))) s = word 0x3fc0ef17ea2eba14 /\
  read (memory :> bytes64 (word (b + 48))) s = word 0x40a90874c91051c6 /\
  read (memory :> bytes64 (word (b + 56))) s = word 0x3ece603c6010c4c7 /\
  read (memory :> bytes64 (word (b + 64))) s = word 0x412c716fc416ae02 /\
  read (memory :> bytes64 (word (b + 72))) s = word 0x4128c37618681b1e /\
  read (memory :> bytes64 (word (b + 80))) s = word 0x3e8c716000000000 /\
  read (memory :> bytes64 (word (b + 88))) s = word 0x40b5ddcda51be02c /\
  read (memory :> bytes64 (word (b + 96))) s = word 0x41200bc289a1385b /\
  read (memory :> bytes64 (word (b + 104))) s = word 0x410cd07df3c6afc4 /\
  read (memory :> bytes64 (word (b + 112))) s = word 0x40047070833660f4 /\
  read (memory :> bytes64 (word (b + 120))) s = word 0x405c1c97bc987524`,
  REPEAT GEN_TAC THEN REWRITE_TAC[fp_fft_ro] THEN
  CONV_TAC(LAND_CONV DATA64_CONV) THEN REWRITE_TAC[bytes_loaded_nil]);;
