import Conjectures.Erdos.Oai14OrderTriple.Graph2
import Conjectures.Erdos.Oai14OrderTriple.OldMarkers2

/-
SPDX-License-Identifier: Apache-2.0
Combining packet invoices across every channel of the primed trial.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] [IsTotallyComplex K]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (hs : Stage G Y n g F.ε z) (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
def bills (L : Ladder V) (X' : History K (Pick (g.n 100) n) A') (a : ℕ)
    (sym : J → Fin (n+1)) (z : ℝ) (y : A' × J) :=
  q * I.mass * invoice G z F.ε (Y (sym y.2).val) (L.office.raw (X'.count y.1))
    (amount (oldBook V (X'.word y.1) a))

def billTotal (L : Ladder V) (X' : History K (Pick (g.n 100) n) A') (a : ℕ)
    (sym : J → Fin (n+1)) (z : ℝ) := ∑ y, bills L X' a sym z y

include hp hs hx
lemma orders_paid (sym : J → Fin (n+1)) (m : ℕ) :
    Paid (V.graphDilation a j z)
      (orders (Reduction.current L.office X' a j sym) m L.top) (billTotal L X' a sym z) := by
  apply paid_orders
  rintro ⟨d,k⟩
  change Paid _ (L.unit (a+1) (post (X'.word d) a (j,sym k)) (0+(X'.count d+0))).panel.watch _
  rw [zero_add,add_zero]
  exact packet_invoice hp hs hx.level (X'.word d) j (sym k) (hx.counts d).le

variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ}

lemma paid_capture (sym : J → Fin (n+1)) (m : ℕ) (R : Forms K J rank) :
    Paid (V.graphDilation a j z)
      (capture (Reduction.current L.office X' a j (Graph.symbols rank sym))
        X'.mat R m L.top U' (Tensor.raised L.floor X'.depth))
      (billTotal L X' a (Graph.symbols rank sym) z) := by
  apply Paid.add_taps (orders_paid hp hs j hx _ m)
  simp [Test.Taps]

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
The neutral comparison on calibrated histories, without a joint-price assumption.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] [IsTotallyComplex K]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (hs : Stage G Y n g F.ε z) (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : Endowment K} (a₀ : Tariff E G rank) (sym : J → Fin (n+1))
    (R' : Forms K J rank) {d : H' → ℝ}
open Spectral
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles

include hp hx in
theorem compare_trial [IsGalois ℚ K] (ht : Stage G Y n g F.ε a₀.origin)
    (hg : Tiers w₀ U' d) (hw : 1 ≤ w₀) (hf : Formula L.C)
    (ho : Organized R' E.z Y sym a₀.orders)
    (m : ℕ) (S' : Finset (FinPlace K)) (hS : E.includes S') :
    let Q := Reduction.current L.office X' a j (Graph.symbols rank sym)
    let p := Tensor.raised L.floor X'.depth
    let κ := V.graphDilation a j a₀.origin
    (∑ v ∈ S', v.place.weight * loss Q X'.mat R' m L.top U' p d κ L.C v (E.flag v)) ≤
      discounted Q X'.mat R' m L.top U' p d L.C a₀.discount +
        billTotal L X' a (Graph.symbols rank sym) a₀.origin := by
  have hr := hp.ready (Nat.zero_le _)
  have hk : 0 < V.graphDilation a j a₀.origin := exp_pos _
  have hb := current_supply (s:=sym) (L':=R') (m:=m) (c₀:=j) (t:=d)
    L hk profiles hx hr.sign hr.pad (hg.pos.le.trans hg.top)
    (hr.range 0 (Nat.zero_le _)).height
  refine hb.comparison hg hw (fun i => hx.floor.le.trans (hx.height i).1) a₀
    (V.dilation_folds a j a₀.origin) ho hk (fun i => ?_) hp.low L.C _ ?_ S' hS
  · exact (L.unit _ _ _).pure
  intro d' hd' _
  obtain ⟨b,t,hb',ht',hh⟩ := paid_capture hp ht j hx sym m R'
  exact joint_budget _ hd' hk hf hb' ht' hh

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Controlling the prime support of every history by one representative per symbol.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Relief
variable [NeZero q] (hp : Placed V) (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
variable {a' : ℕ} {v : FinPlace K} {κ : ℝ} {Q : Finset Nat.Primes}
include ha in
lemma distant_old (V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000))
    (hw : Limit g 1 G.size) : distant G (anchorAt V a j) (g.r 2) (oldBook V x a) := by
  rintro ⟨i,σ⟩ E he
  have ht := beyond V x a ha i _ (include_print he)
  have hb : barrier V a ≤ shade T i+E.x-|2*padding g| := exp_le_exp.mp ht
  have hu : anchorAt V a j + g.r 40 ≤ barrier V a :=
    anchor_upper V (fun _ => (j,0)) a
  have hs : shade T i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (log_nonpos (by norm_num) (by norm_num))
  linarith only [hb,hu,hs,abs_nonneg (2*padding g),((Scale.power g 2).add hw).to (reach g 40)]

include hp ha in
lemma old_pool (hw : Limit g 1 G.size) (hm : Average (g.r 2) (g.r (-100000))) :
    Within (g.r 2) (g.r 21000)
      (fun p => ∃ x : ℕ → Pick (g.n 100) n, relevant G (anchorAt V a j) (oldBook V x a) p) := by
  have ht (i : Pick (g.n 100) n) :=
    (distant_old ha (fun _ => i) j V hw).within hm
  have hn : Limit g 102 (Fintype.card (Pick (g.n 100) n)) := by
    simp only [Pick,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    exact ((cast g 100).mul (hp.coeff.kind.add (Scale.one g))).widen
  refine (within_sum univ _ _ (fun i _ => ht i)).relax ?_ ?_
  · exact (limit_sum hn (fun k => limit_sum hp.coeff.loc fun i =>
      (old_amount hp ha (fun _ => k) i).add
        ((old_pieces hp ha (fun _ => k) i).mul (hw.add (Scale.power g (-100000)))))).to
          (reach g 21000)
  rintro p ⟨x,k,E,he,hp'⟩
  obtain ⟨i,hi⟩ := old_mem x V a k E he
  exact ⟨i,mem_univ _,k,E,hi,hp'⟩

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
The joint invoice with no dependence on the age or placement of the previous markers.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Relief Width ProbeCalculus Module Shaping Shaping.Batch
variable {G : Mesh α} {Y : Pattern T K α} {i : T.Loc} {d : ℝ} {M : Book T K}
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {q : ℕ} [Finite X] [Nonempty X] {x : X → Fin q → 𝓞 K}
variable [IsTotallyComplex K] {J : Type} [Fintype J]
    {Y' : J → Pattern T K α} {Q : Finset Nat.Primes} {a : ℝ}
open Scale
variable [IsGalois ℚ K] {δ : ℝ}

lemma balance (hd : distant G u a M) (hs : ∀ p, relevant G u M p → p ∈ Q)
    (hm : Average a δ) (he : ∀ i, pieces M i * δ / (finrank ℚ K:ℝ) ≤ ε)
    (hb : BalancedRows Y') (z W : ℝ) :
    (∑ j, (invoice G z ε (Y' j) W (amount M) - netInvoice G z ε (Y' j) W)) ≤
      ∑ v ∈ places K Q, v.place.weight *
        ∑ j, ∑ i, restored M G (Y' j) u (exp (u-z)) v i := by
  have hl := sum_le_sum (s:=univ) (fun i _ => leaf_balance hd hs hm (he i) hb z W)
  rw [sum_comm,sum_comm (s:=univ) (t:=places K Q)] at hl
  simp only [← Finset.mul_sum] at hl
  have ht (v : FinPlace K) :
      (∑ i, ∑ j, restored M G (Y' j) u (exp (u-z)) v i) =
      ∑ j, ∑ i, restored M G (Y' j) u (exp (u-z)) v i := sum_comm
  simp only [ht] at hl
  simpa only [invoice,netInvoice,residual,volume,Finset.sum_mul,sum_sub_distrib,
    sum_add_distrib] using hl

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Credit for the actual old markers on every channel of a primed trial.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] [IsTotallyComplex K]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (hs : Stage G Y n g F.ε z) (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable [IsGalois ℚ K] (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)
include hp h hs hf se in
omit [Fintype J] in
lemma current_allowance (sym : J → Fin (n+1)) (hm : m ≤ 2*g.n 50000)
    (hv : g.r 2 ≤ log v.resPrime.val) (y : A' × J) :
    Allow L.C v (V.graphDilation a j z) (fraction g v.resPrime)
      (D^m) L.top (exp (g.r 100010)) (g.r 4) (currentRefund L X' a j sym z v y)
      (Reduction.current L.office X' a j sym y) := by
  change Allow _ _ _ _ _ _ _ _ _
    (L.unit (a+1) (post (X'.word y.1) a (j,sym y.2)) (0+(X'.count y.1+0))).panel
  rw [zero_add,add_zero]
  exact previous_price h.level (X'.word y.1) j (sym y.2) hp profiles bose se hm
    (h.counts _).le (hf.free v hv).2 hs.toFixed hf.lower

variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : Endowment K} (sym : J → Fin (n+1)) (R' : Forms K J rank) {d : H' → ℝ}

include hp h hs hf se in
lemma old_loss (hg : Tiers w₀ U' d) (hm : m ≤ 2*g.n 50000)
    (hv : g.r 2 ≤ log v.resPrime.val) (hS : E.includes S₀) :
    let sym' := Graph.symbols rank sym
    let p := Tensor.raised L.floor X'.depth
    q*I.mass*((∑ i, currentRefund L X' a j sym' z v i) -
      Fintype.card (A' × Channel J rank)*(fraction g v.resPrime*g.r 170000)) ≤
      loss (Reduction.current L.office X' a j sym') X'.mat R' (D^m) L.top U' p d
        (V.graphDilation a j z) L.C v (E.flag v) := by
  have hr := fraction_range g v.resPrime
  exact ordinary_loss _ _ _ _ _ _ _ _ (exp_pos _) (hS _ (hf.free _ hv).1)
    ⟨hr.1.le,hr.2⟩ (current_allowance hp hs j h hf se (Graph.symbols rank sym) hm hv)
    hg (h.bound hp) hp.coeff.degree

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Summing over independent histories after balancing each leaf.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] [IsTotallyComplex K]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (hs : Stage G Y n g F.ε z) (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable [IsGalois ℚ K] (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)
variable (sym : J → Fin (n+1))
    (hb : BalancedRows (fun j => Y (sym j).val))
    (hq : ∀ x, ∀ p, relevant G (anchorAt V a j) (oldBook V x a) p → p ∈ P')

include hp hs ha hf hb hq in
omit [DecidableEq J] in
lemma word_balance (W : ℝ) :
    (∑ k, (invoice G z F.ε (Y (sym k).val) W (amount (oldBook V x a)) -
      netInvoice G z F.ε (Y (sym k).val) W)) ≤
      ∑ v ∈ places K P', v.place.weight * ∑ k, ∑ i, restored (oldBook V x a) G
        (Y (sym k).val) (anchorAt V a j) (V.graphDilation a j z) v i := by
  refine balance (distant_old ha x j V hf.size) (hq x) hf.estimate (fun i => ?_) hb z W
  have ht : MinPow g 0 (finrank ℚ K) :=
    (one_hi g).up (by exact_mod_cast (show 1 ≤ finrank ℚ K from finrank_pos))
  exact (((old_pieces hp.toPlaced ha x i).mul (Scale.power g (-100000))).div ht).to hs.lower

include hp hs ha hf hb hq in
omit [DecidableEq J] in
lemma all_balance (X' : History K (Pick (g.n 100) n) A') :
    billTotal L X' a sym z - terminal L X' a sym z ≤
      q*I.mass*(∑ v ∈ places K P', v.place.weight * ∑ y, currentRefund L X' a j sym z v y) := by
  have hu := sum_le_sum (s:=univ) fun i _ => word_balance hp hs ha (X'.word i) j hf sym hb hq
    (L.office.raw (X'.count i))
  rw [sum_comm (t:=places K P')] at hu
  simp only [← Finset.mul_sum] at hu
  rw [billTotal,terminal,← sum_sub_distrib,Fintype.sum_prod_type]
  simp only [bills,← mul_sub,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) I.mass_pos.le)
  simpa only [Fintype.sum_prod_type,currentRefund] using hu

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Computing the total error in the transferred old-marker deductions.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Relief Width ProbeCalculus Module Shaping Shaping.Batch
variable {G : Mesh α} {Y : Pattern T K α} {i : T.Loc} {d : ℝ} {M : Book T K}
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {q : ℕ} [Finite X] [Nonempty X] {x : X → Fin q → 𝓞 K}
lemma aggregate {Q : Finset Nat.Primes} {r l : FinPlace K → ℝ}
    {a b c : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hw : ∑ p ∈ Q, Relief.weight p ≤ g.r 21000)
    (hr : b ≤ a*(∑ v ∈ places K Q, v.place.weight * r v))
    (hl : ∀ v ∈ places K Q,
      a*(r v - c*(fraction g v.resPrime*g.r 170000)) ≤ l v) :
    b - a*(c*g.r (-1000000)) ≤ ∑ v ∈ places K Q, v.place.weight * l v := by
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (fractions Q hw) hc) ha
  refine le_trans (sub_le_sub hr he) ?_
  rw [← sum_places K Q (fraction g),Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,
    Finset.mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun v hv => le_trans ?_ (mul_le_mul_of_nonneg_left (hl v hv)
    v.place.weight_pos.le)
  exact le_of_eq (by ring)

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Total deduction at the large primes with the full test on the graph.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] [IsTotallyComplex K]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (hs : Stage G Y n g F.ε z) (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable [IsGalois ℚ K] (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : Endowment K} (sym : J → Fin (n+1)) (R' : Forms K J rank) {d : H' → ℝ}
variable (hb : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))

include hp hs h hf se hb in
lemma large_primes (hg : Tiers w₀ U' d) (hm : m ≤ 2*g.n 50000)
    (hS : E.includes S₀) :
    let sym' := Graph.symbols rank sym
    let p := Tensor.raised L.floor X'.depth
    let Q := Reduction.current L.office X' a j sym'
    ∃ S₁ : Finset (FinPlace K), Disjoint S₀ S₁ ∧
      billTotal L X' a sym' z - terminal L X' a sym' z -
        q*I.mass*(Fintype.card (A' × Channel J rank)*g.r (-1000000)) ≤
      ∑ v ∈ S₁, v.place.weight * loss Q X'.mat R' (D^m) L.top U' p d
        (V.graphDilation a j z) L.C v (E.flag v) := by
  obtain ⟨Q,hQ,hq,hw⟩ := old_pool hp.toPlaced h.level j hf.size hf.estimate
  have hv (v : FinPlace K) (hv : v ∈ places K Q) := hQ _ (mem_places.mp hv)
  have ht := all_balance hp hs h.level j hf (Graph.symbols rank sym) hb
    (P':=Q) (fun x p h => hq p ⟨x,h⟩) X'
  refine ⟨places K Q,Finset.disjoint_left.mpr fun {v} he hu =>
    (hf.free v (hv v hu)).1 he,?_⟩
  exact aggregate (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) I.mass_pos.le)
    hw ht (fun v hu => old_loss hp hs j h hf se sym R' hg hm (hv v hu) hS)

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
The comparison restricted to the fixed places with no old marker terms on its right hand side.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] [IsTotallyComplex K]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (hs : Stage G Y n g F.ε z) (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable [IsGalois ℚ K] (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : Endowment K} (sym : J → Fin (n+1)) (R' : Forms K J rank) {d : H' → ℝ}
variable (hb : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))

include hp h se hb in
lemma restricted_comparison (a₀ : Tariff E G rank) (ht : Stage G Y n g F.ε a₀.origin)
    (hg : Tiers w₀ U' d) (hw : 1 ≤ w₀) (hF : Formula L.C)
    (ho : Organized R' E.z Y sym a₀.orders)
    (hm : m ≤ 2*g.n 50000) (hS : E.includes S₀) (hw' : Wide G a₀.origin S₀ g) :
    let sym' := Graph.symbols rank sym
    let Q := Reduction.current L.office X' a j sym'
    let p := Tensor.raised L.floor X'.depth
    let κ := V.graphDilation a j a₀.origin
    (∑ v ∈ S₀, v.place.weight * loss Q X'.mat R' (D^m) L.top U' p d κ L.C v (E.flag v)) ≤
      discounted Q X'.mat R' (D^m) L.top U' p d L.C a₀.discount +
        terminal L X' a sym' a₀.origin +
        q*I.mass*(Fintype.card (A' × Channel J rank)*g.r (-1000000)) := by
  obtain ⟨S₁,hn,h₁⟩ := large_primes hp ht j h hw' se sym R' hb hg hm hS
  have hs' : E.includes (S₀∪S₁) := fun v hv =>
    hS v (fun h => hv (mem_union_left _ h))
  have hc := compare_trial hp j h.toPrimed a₀ sym R' ht hg hw hF ho (D^m) _ hs'
  dsimp only at hc ⊢
  rw [sum_union hn] at hc
  linarith only [h₁,hc]

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Choice of a folded partition on the nominal cells and a common Witt prism at a finite place.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
open Atlas
variable (h : ShortTrial L X' a U') (se : Degree.SegreTheory)
open Polar Polar.Bridge
variable (B : Bank G z v) (hb : B.valid Y n g)
    (sym : J → Fin (n+1)) (hm : m ≤ 2*g.n 50000) (hv : v.resPrime.val ∣ D)
lemma mosaic_tiles (G : Mesh α) (z : ℝ) (v : FinPlace K) :
    Nonempty (Mosaic v.resPrime (tile G z)) := by
  refine mosaic v.resPrime _ (exp_pos z) ?_ ?_
  · exact fun i => exp_le_exp.mpr (le_add_of_nonneg_right (G.first_ge i))
  intro i j hij r hr hs
  rcases hij.lt_or_gt with e|e
  · exact hr.2.not_ge ((tile_le G z e).trans hs.1)
  exact hs.2.not_ge ((tile_le G z e).trans hr.1)

def bank [IsGalois ℚ K] (G : Mesh α) (z : ℝ) (v : FinPlace K) (F : Jets.Fontaine v.resPrime) :
    Bank G z v where
  M := (mosaic_tiles G z v).some
  P := F.prism K
  ready := F.available profiles

end OrderTriple.Press
end
