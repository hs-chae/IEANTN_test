let fp_public_goal =
 `!lr:int64. ensures_n arm
   (\s. aligned_bytes_loaded s (word 0x400088) fp_fft_mc /\
       read PC s = word 0x400088 /\ read X0 s = word 0x440000 /\ read X30 s = lr /\
       bytes_loaded s (word 0x420000) fp_fft_ro)
   (\s. read PC s = lr /\
   read (memory :> bytes64 (word 0x440000)) s = word 0x412c716fc416ae02 /\
   read (memory :> bytes64 (word 0x440008)) s = word 0x4128c37618681b1e /\
   read (memory :> bytes64 (word 0x440010)) s = word 0x41200bc289a1385b /\
   read (memory :> bytes64 (word 0x440018)) s = word 0x410cd07df3c6afc4 /\
   read (memory :> bytes64 (word 0x440020)) s = word 0x40ec8636de12ace4 /\
   read (memory :> bytes64 (word 0x440028)) s = word 0x3e9d442800000000 /\
   read (memory :> bytes64 (word 0x440030)) s = word 0x3e8c716000000000 /\
   read (memory :> bytes64 (word 0x440038)) s = word 0x40b5ddcda51be02c /\
   read (memory :> bytes64 (word 0x440040)) s = word 0x40a90874c91051c6 /\
   read (memory :> bytes64 (word 0x440048)) s = word 0x3ece603c6010c4c7 /\
   read (memory :> bytes64 (word 0x440050)) s = word 0x3fc0faeece14fcea /\
   read (memory :> bytes64 (word 0x440058)) s = word 0x40876bebadd1af88 /\
   read (memory :> bytes64 (word 0x440060)) s = word 0x407da65ce46ec6a6 /\
   read (memory :> bytes64 (word 0x440068)) s = word 0x3fc0ef17ea2eba14 /\
   read (memory :> bytes64 (word 0x440070)) s = word 0x40047070833660f4 /\
   read (memory :> bytes64 (word 0x440078)) s = word 0x405c1c97bc987524 /\
   read (memory :> bytes64 (word 0x440080)) s = word 0x404dd91cbfc1a000)
   (MAYCHANGE [PC;X8] ,, MAYCHANGE [Q0;Q1;Q2] ,, MAYCHANGE [memory :> bytes(word 0x440000,136)] ,, MAYCHANGE [events]) (\s. 26)`;;
