/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import D30PostShard0
import D30PostShard1
import D30PostShard2
import D30PostShard3
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace RHFrontier.D30.Postprocess
open Psi2

theorem extend {n len : Nat} {st out : Nat × Nat} (hn : 0 < n)
    (valid : ∀ m, 2000 ≤ m → m < n → passes m (ledger m) = true)
    (state : st = ledger (n-1)) (run : block len n st = some out) :
    (∀ m, 2000 ≤ m → m < n+len → passes m (ledger m) = true) ∧
      out = ledger (n+len-1) := by
  subst st
  have hs := block_spec len n hn run
  refine ⟨?_, hs.1⟩
  intro m hm hM
  by_cases h : m < n
  · exact valid m hm h
  · exact hs.2 m (by omega) hM hm

theorem all_cells (m : Nat) (hm : 2000 ≤ m) (hM : m ≤ 12000) :
    passes m (ledger m) = true := by
  have hbase : ∀ m : Nat, 2000 ≤ m → m < 2 → passes m (ledger m) = true := by omega
  have h2 := extend (by decide) hbase (by rfl) Data.b2
  have h102 := extend (by decide) h2.1 h2.2 Data.b102
  have h202 := extend (by decide) h102.1 h102.2 Data.b202
  have h302 := extend (by decide) h202.1 h202.2 Data.b302
  have h402 := extend (by decide) h302.1 h302.2 Data.b402
  have h502 := extend (by decide) h402.1 h402.2 Data.b502
  have h602 := extend (by decide) h502.1 h502.2 Data.b602
  have h702 := extend (by decide) h602.1 h602.2 Data.b702
  have h802 := extend (by decide) h702.1 h702.2 Data.b802
  have h902 := extend (by decide) h802.1 h802.2 Data.b902
  have h1002 := extend (by decide) h902.1 h902.2 Data.b1002
  have h1102 := extend (by decide) h1002.1 h1002.2 Data.b1102
  have h1202 := extend (by decide) h1102.1 h1102.2 Data.b1202
  have h1302 := extend (by decide) h1202.1 h1202.2 Data.b1302
  have h1402 := extend (by decide) h1302.1 h1302.2 Data.b1402
  have h1502 := extend (by decide) h1402.1 h1402.2 Data.b1502
  have h1602 := extend (by decide) h1502.1 h1502.2 Data.b1602
  have h1702 := extend (by decide) h1602.1 h1602.2 Data.b1702
  have h1802 := extend (by decide) h1702.1 h1702.2 Data.b1802
  have h1902 := extend (by decide) h1802.1 h1802.2 Data.b1902
  have h2002 := extend (by decide) h1902.1 h1902.2 Data.b2002
  have h2102 := extend (by decide) h2002.1 h2002.2 Data.b2102
  have h2202 := extend (by decide) h2102.1 h2102.2 Data.b2202
  have h2302 := extend (by decide) h2202.1 h2202.2 Data.b2302
  have h2402 := extend (by decide) h2302.1 h2302.2 Data.b2402
  have h2502 := extend (by decide) h2402.1 h2402.2 Data.b2502
  have h2602 := extend (by decide) h2502.1 h2502.2 Data.b2602
  have h2702 := extend (by decide) h2602.1 h2602.2 Data.b2702
  have h2802 := extend (by decide) h2702.1 h2702.2 Data.b2802
  have h2902 := extend (by decide) h2802.1 h2802.2 Data.b2902
  have h3002 := extend (by decide) h2902.1 h2902.2 Data.b3002
  have h3102 := extend (by decide) h3002.1 h3002.2 Data.b3102
  have h3202 := extend (by decide) h3102.1 h3102.2 Data.b3202
  have h3302 := extend (by decide) h3202.1 h3202.2 Data.b3302
  have h3402 := extend (by decide) h3302.1 h3302.2 Data.b3402
  have h3502 := extend (by decide) h3402.1 h3402.2 Data.b3502
  have h3602 := extend (by decide) h3502.1 h3502.2 Data.b3602
  have h3702 := extend (by decide) h3602.1 h3602.2 Data.b3702
  have h3802 := extend (by decide) h3702.1 h3702.2 Data.b3802
  have h3902 := extend (by decide) h3802.1 h3802.2 Data.b3902
  have h4002 := extend (by decide) h3902.1 h3902.2 Data.b4002
  have h4102 := extend (by decide) h4002.1 h4002.2 Data.b4102
  have h4202 := extend (by decide) h4102.1 h4102.2 Data.b4202
  have h4302 := extend (by decide) h4202.1 h4202.2 Data.b4302
  have h4402 := extend (by decide) h4302.1 h4302.2 Data.b4402
  have h4502 := extend (by decide) h4402.1 h4402.2 Data.b4502
  have h4602 := extend (by decide) h4502.1 h4502.2 Data.b4602
  have h4702 := extend (by decide) h4602.1 h4602.2 Data.b4702
  have h4802 := extend (by decide) h4702.1 h4702.2 Data.b4802
  have h4902 := extend (by decide) h4802.1 h4802.2 Data.b4902
  have h5002 := extend (by decide) h4902.1 h4902.2 Data.b5002
  have h5102 := extend (by decide) h5002.1 h5002.2 Data.b5102
  have h5202 := extend (by decide) h5102.1 h5102.2 Data.b5202
  have h5302 := extend (by decide) h5202.1 h5202.2 Data.b5302
  have h5402 := extend (by decide) h5302.1 h5302.2 Data.b5402
  have h5502 := extend (by decide) h5402.1 h5402.2 Data.b5502
  have h5602 := extend (by decide) h5502.1 h5502.2 Data.b5602
  have h5702 := extend (by decide) h5602.1 h5602.2 Data.b5702
  have h5802 := extend (by decide) h5702.1 h5702.2 Data.b5802
  have h5902 := extend (by decide) h5802.1 h5802.2 Data.b5902
  have h6002 := extend (by decide) h5902.1 h5902.2 Data.b6002
  have h6102 := extend (by decide) h6002.1 h6002.2 Data.b6102
  have h6202 := extend (by decide) h6102.1 h6102.2 Data.b6202
  have h6302 := extend (by decide) h6202.1 h6202.2 Data.b6302
  have h6402 := extend (by decide) h6302.1 h6302.2 Data.b6402
  have h6502 := extend (by decide) h6402.1 h6402.2 Data.b6502
  have h6602 := extend (by decide) h6502.1 h6502.2 Data.b6602
  have h6702 := extend (by decide) h6602.1 h6602.2 Data.b6702
  have h6802 := extend (by decide) h6702.1 h6702.2 Data.b6802
  have h6902 := extend (by decide) h6802.1 h6802.2 Data.b6902
  have h7002 := extend (by decide) h6902.1 h6902.2 Data.b7002
  have h7102 := extend (by decide) h7002.1 h7002.2 Data.b7102
  have h7202 := extend (by decide) h7102.1 h7102.2 Data.b7202
  have h7302 := extend (by decide) h7202.1 h7202.2 Data.b7302
  have h7402 := extend (by decide) h7302.1 h7302.2 Data.b7402
  have h7502 := extend (by decide) h7402.1 h7402.2 Data.b7502
  have h7602 := extend (by decide) h7502.1 h7502.2 Data.b7602
  have h7702 := extend (by decide) h7602.1 h7602.2 Data.b7702
  have h7802 := extend (by decide) h7702.1 h7702.2 Data.b7802
  have h7902 := extend (by decide) h7802.1 h7802.2 Data.b7902
  have h8002 := extend (by decide) h7902.1 h7902.2 Data.b8002
  have h8102 := extend (by decide) h8002.1 h8002.2 Data.b8102
  have h8202 := extend (by decide) h8102.1 h8102.2 Data.b8202
  have h8302 := extend (by decide) h8202.1 h8202.2 Data.b8302
  have h8402 := extend (by decide) h8302.1 h8302.2 Data.b8402
  have h8502 := extend (by decide) h8402.1 h8402.2 Data.b8502
  have h8602 := extend (by decide) h8502.1 h8502.2 Data.b8602
  have h8702 := extend (by decide) h8602.1 h8602.2 Data.b8702
  have h8802 := extend (by decide) h8702.1 h8702.2 Data.b8802
  have h8902 := extend (by decide) h8802.1 h8802.2 Data.b8902
  have h9002 := extend (by decide) h8902.1 h8902.2 Data.b9002
  have h9102 := extend (by decide) h9002.1 h9002.2 Data.b9102
  have h9202 := extend (by decide) h9102.1 h9102.2 Data.b9202
  have h9302 := extend (by decide) h9202.1 h9202.2 Data.b9302
  have h9402 := extend (by decide) h9302.1 h9302.2 Data.b9402
  have h9502 := extend (by decide) h9402.1 h9402.2 Data.b9502
  have h9602 := extend (by decide) h9502.1 h9502.2 Data.b9602
  have h9702 := extend (by decide) h9602.1 h9602.2 Data.b9702
  have h9802 := extend (by decide) h9702.1 h9702.2 Data.b9802
  have h9902 := extend (by decide) h9802.1 h9802.2 Data.b9902
  have h10002 := extend (by decide) h9902.1 h9902.2 Data.b10002
  have h10102 := extend (by decide) h10002.1 h10002.2 Data.b10102
  have h10202 := extend (by decide) h10102.1 h10102.2 Data.b10202
  have h10302 := extend (by decide) h10202.1 h10202.2 Data.b10302
  have h10402 := extend (by decide) h10302.1 h10302.2 Data.b10402
  have h10502 := extend (by decide) h10402.1 h10402.2 Data.b10502
  have h10602 := extend (by decide) h10502.1 h10502.2 Data.b10602
  have h10702 := extend (by decide) h10602.1 h10602.2 Data.b10702
  have h10802 := extend (by decide) h10702.1 h10702.2 Data.b10802
  have h10902 := extend (by decide) h10802.1 h10802.2 Data.b10902
  have h11002 := extend (by decide) h10902.1 h10902.2 Data.b11002
  have h11102 := extend (by decide) h11002.1 h11002.2 Data.b11102
  have h11202 := extend (by decide) h11102.1 h11102.2 Data.b11202
  have h11302 := extend (by decide) h11202.1 h11202.2 Data.b11302
  have h11402 := extend (by decide) h11302.1 h11302.2 Data.b11402
  have h11502 := extend (by decide) h11402.1 h11402.2 Data.b11502
  have h11602 := extend (by decide) h11502.1 h11502.2 Data.b11602
  have h11702 := extend (by decide) h11602.1 h11602.2 Data.b11702
  have h11802 := extend (by decide) h11702.1 h11702.2 Data.b11802
  have h11902 := extend (by decide) h11802.1 h11802.2 Data.b11902
  exact h11902.1 m hm (by omega)


end RHFrontier.D30.Postprocess

#print axioms RHFrontier.D30.Postprocess.all_cells
