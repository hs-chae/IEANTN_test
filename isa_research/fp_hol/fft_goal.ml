let fp_fft_ex = ARM_MK_EXEC_RULE fp_fft_mc;;
let fp_fft_goal =
 `!pc (lr:int64). word_add (word_and (word pc) (word 0xfffffffffffff000)) (word 131072) = (word 0x420000:int64) /\
    word_add (word_and (word (pc + 8)) (word 0xfffffffffffff000)) (word 131072) = (word 0x420000:int64) /\
    word_add (word_and (word (pc + 16)) (word 0xfffffffffffff000)) (word 131072) = (word 0x420000:int64) /\
    word_add (word_and (word (pc + 24)) (word 0xfffffffffffff000)) (word 131072) = (word 0x420000:int64) /\
    word_add (word_and (word (pc + 36)) (word 0xfffffffffffff000)) (word 131072) = (word 0x420000:int64) /\
    word_add (word_and (word (pc + 44)) (word 0xfffffffffffff000)) (word 131072) = (word 0x420000:int64) /\
    word_add (word_and (word (pc + 56)) (word 0xfffffffffffff000)) (word 131072) = (word 0x420000:int64) /\
    word_add (word_and (word (pc + 64)) (word 0xfffffffffffff000)) (word 131072) = (word 0x420000:int64) /\
    nonoverlapping (word pc:int64,104) (word 4456448,16) /\
    nonoverlapping (word pc:int64,104) (word 4456464,16) /\
    nonoverlapping (word pc:int64,104) (word 4456480,16) /\
    nonoverlapping (word pc:int64,104) (word 4456496,16) /\
    nonoverlapping (word pc:int64,104) (word 4456512,16) /\
    nonoverlapping (word pc:int64,104) (word 4456528,16) /\
    nonoverlapping (word pc:int64,104) (word 4456544,16) /\
    nonoverlapping (word pc:int64,104) (word 4456560,16) /\
    nonoverlapping (word pc:int64,104) (word 4456576,8) /\
    nonoverlapping (word pc:int64,104) (word 0x440000,136) ==>
    ensures_n arm
    (\s. aligned_bytes_loaded s (word pc) fp_fft_mc /\ read PC s = word pc /\
        read X0 s = word 0x440000 /\ read X30 s = lr /\
        read (memory :> bytes128 (word 0x420000)) s = word 0x40876bebadd1af883fc0faeece14fcea /\
   read (memory :> bytes128 (word 0x420010)) s = word 0x3e9d44280000000040ec8636de12ace4 /\
   read (memory :> bytes128 (word 0x420020)) s = word 0x3fc0ef17ea2eba14407da65ce46ec6a6 /\
   read (memory :> bytes128 (word 0x420030)) s = word 0x3ece603c6010c4c740a90874c91051c6 /\
   read (memory :> bytes128 (word 0x420040)) s = word 0x4128c37618681b1e412c716fc416ae02 /\
   read (memory :> bytes128 (word 0x420050)) s = word 0x40b5ddcda51be02c3e8c716000000000 /\
   read (memory :> bytes128 (word 0x420060)) s = word 0x410cd07df3c6afc441200bc289a1385b /\
   read (memory :> bytes128 (word 0x420070)) s = word 0x405c1c97bc98752440047070833660f4)
    (\s. read PC s = lr /\ read (memory :> bytes128 (word 0x440000)) s = word 0x4128c37618681b1e412c716fc416ae02 /\
   read (memory :> bytes128 (word 0x440010)) s = word 0x410cd07df3c6afc441200bc289a1385b /\
   read (memory :> bytes128 (word 0x440020)) s = word 0x3e9d44280000000040ec8636de12ace4 /\
   read (memory :> bytes128 (word 0x440030)) s = word 0x40b5ddcda51be02c3e8c716000000000 /\
   read (memory :> bytes128 (word 0x440040)) s = word 0x3ece603c6010c4c740a90874c91051c6 /\
   read (memory :> bytes128 (word 0x440050)) s = word 0x40876bebadd1af883fc0faeece14fcea /\
   read (memory :> bytes128 (word 0x440060)) s = word 0x3fc0ef17ea2eba14407da65ce46ec6a6 /\
   read (memory :> bytes128 (word 0x440070)) s = word 0x405c1c97bc98752440047070833660f4 /\
   read (memory :> bytes64 (word 0x440080)) s = word 0x404dd91cbfc1a000)
    (MAYCHANGE [PC;X8] ,, MAYCHANGE [Q0;Q1;Q2] ,,
     MAYCHANGE [memory :> bytes(word 0x440000,136)] ,, MAYCHANGE [events]) (\s. 26)`;;
