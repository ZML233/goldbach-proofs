import Conjectures.Goldbach.FcxValues.ShortFrame

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.ShortBalance.
-/

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.Balance with distinct profile names.
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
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
    {E : EndowmentGLG K} (a₀ : TariffGLG E G rank) (sym : J → Fin (n+1))
    (R' : Forms K J rank) {d : H' → ℝ}
open Spectral
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles

include hp hx in
theorem compare_trialGLG [IsGalois ℚ K] (ht : Stage G Y n g F.ε a₀.origin)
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
  refine hb.comparisonGLG hg hw (fun i => hx.floor.le.trans (hx.height i).1) a₀
    (V.dilation_folds a j a₀.origin) ho hk (fun i => ?_) hp.low L.C _ ?_ S' hS
  · exact (L.unit _ _ _).pure
  intro d' hd' _
  obtain ⟨b,t,hb',ht',hh⟩ := paid_capture hp ht j hx sym m R'
  exact joint_budget _ hd' hk hf hb' ht' hh

end OrderTriple.Press
end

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
    {E : EndowmentGLG K} (sym : J → Fin (n+1)) (R' : Forms K J rank) {d : H' → ℝ}

include hp h hs hf se in
lemma old_lossGLG (hg : Tiers w₀ U' d) (hm : m ≤ 2*g.n 50000)
    (hv : g.r 2 ≤ log v.resPrime.val) (hS : E.includes S₀) :
    let sym' := Graph.symbols rank sym
    let p := Tensor.raised L.floor X'.depth
    q*I.mass*((∑ i, currentRefund L X' a j sym' z v i) -
      Fintype.card (A' × Channel J rank)*(fraction g v.resPrime*g.r 170000)) ≤
      loss (Reduction.current L.office X' a j sym') X'.mat R' (D^m) L.top U' p d
        (V.graphDilation a j z) L.C v (E.flag v) := by
  have hr := fraction_range g v.resPrime
  exact ordinary_lossGLG _ _ _ _ _ _ _ _ (exp_pos _) (hS _ (hf.free _ hv).1)
    ⟨hr.1.le,hr.2⟩ (current_allowance hp hs j h hf se (Graph.symbols rank sym) hm hv)
    hg (h.bound hp) hp.coeff.degree

end OrderTriple.Press
end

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
    {E : EndowmentGLG K} (sym : J → Fin (n+1)) (R' : Forms K J rank) {d : H' → ℝ}
variable (hb : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))

include hp hs h hf se hb in
lemma large_primesGLG (hg : Tiers w₀ U' d) (hm : m ≤ 2*g.n 50000)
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
    hw ht (fun v hu => old_lossGLG hp hs j h hf se sym R' hg hm (hv v hu) hS)

end OrderTriple.Press
end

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
    {E : EndowmentGLG K} (sym : J → Fin (n+1)) (R' : Forms K J rank) {d : H' → ℝ}
variable (hb : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))

include hp h se hb in
lemma restricted_comparisonGLG (a₀ : TariffGLG E G rank) (ht : Stage G Y n g F.ε a₀.origin)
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
  obtain ⟨S₁,hn,h₁⟩ := large_primesGLG hp ht j h hw' se sym R' hb hg hm hS
  have hs' : E.includes (S₀∪S₁) := fun v hv =>
    hS v (fun h => hv (mem_union_left _ h))
  have hc := compare_trialGLG hp j h.toPrimed a₀ sym R' ht hg hw hF ho (D^m) _ hs'
  dsimp only at hc ⊢
  rw [sum_union hn] at hc
  linarith only [h₁,hc]

end OrderTriple.Press
end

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
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentGLG K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffGLG E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [Nonempty A'] (ch : Checked L v₀ a j X' (Graph.symbols rank sym) U' R₁ paid)
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesGLG A₁ Y sym)

include ch hb ho ht hd in
lemma Checked.width_rebateGLG :
    meanCut L X' a j (Graph.symbols rank sym) R₁ (heat U' (d-A₁.discount)) ≤
      q*I.mass*Fintype.card A'*((𝔼 i, Graph.saving G A₁.orders R₁ A₁.discount
        (L.office.total (stepAt D g i) X')) + g.r (-35)) := by
  have hc := credit_bound ho V.room.empty hb.mat hb.rank_eq ch.cal.entry
  have hf : Falling R₁.rank (heat U' (d-A₁.discount)) U' := by
    rw [hb.rank_eq]
    exact ht.rebate _ _ hd
  exact ch.refund hf (fun y => forecast_sub _ _ _ _ _ hb.depth A₁.discount_pos hc)

include ch hm in
omit [Nonempty A'] in
lemma Checked.width_freeGLG :
    (𝔼 i, Graph.saving G A₁.orders R₁ A₁.discount (L.office.total (stepAt D g i) X')) +
      volumes G A₁.origin Y (Graph.symbols rank sym) * L.office.meanWidth X' =
    Graph.saving G A₁.orders R₁ A₁.discount 0 +
      (𝔼 i, log (stepAt D g i) * volumes G A₁.origin Y (Graph.symbols rank sym)) := by
  let _ : Nonempty (Fin (g.n 50000)) := ⟨⟨0,g.n_pos _⟩⟩
  have hh := expect_congr (s:=univ) (t:=univ) rfl
    (fun i _ => remove_widthGLG A₁ R₁ hm (L.office.meanWidth X') (stepAt D g i))
  rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const,Fintype.expect_const] at hh
  simp only [ch.short.width]
  exact hh

end OrderTriple.Press
end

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
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentGLG K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffGLG E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [Nonempty A'] (ch : Checked L v₀ a j X' (Graph.symbols rank sym) U' R₁ paid)
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesGLG A₁ Y sym)
variable {B : ∀ v : FinPlace K, Bank G z v} {t₀ : FinPlace K → ℝ}
    {Q : Finset Nat.Primes} (hD : D = productPrimes Q)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
variable (hv' : ∀ v ∈ places K Q, Payable (U':=U') (B v) Y sym (R₂ v) D g (t₀ v))
    (hf' : Remote g) (hz : Limit g 1 (exp (-z)))

def advantageGLG (B : ∀ v : FinPlace K, Bank G z v) (Y : ℕ → Pattern T K α)
    (sym : J → Fin (n+1)) (A₁ : TariffGLG E G rank) (d : H' → ℝ)
    (R₁ : Tensor.RowData K (Channel J rank))
    (R₂ : FinPlace K → Tensor.RowData K (Channel J rank))
    (t₀ : FinPlace K → ℝ) (Q : Finset Nat.Primes) :=
  ∑ v ∈ places K Q, v.place.weight *
    ((B v).deposits Y (Graph.symbols rank sym) + t₀ v -
      (Graph.shift R₁ (R₂ v) d (E.flag v) + pivotFee G A₁.orders d))

include ch hb ho ht hD hv hv' hf' hz se in
lemma Checked.lowerGLG [Nonempty J] :
    q*I.mass*Fintype.card A'*
      ((𝔼 i, log (stepAt D g i) * volumes G z Y (Graph.symbols rank sym)) +
      advantageGLG B Y sym A₁ d R₁ R₂ t₀ Q - supportWeight K Q*g.r (-30)) ≤
      ∑ v ∈ places K Q, v.place.weight *
        meanGap L X' a j (Graph.symbols rank sym) z v R₁ (R₂ v) := by
  refine sum_balances hD B Y (Graph.symbols rank sym) g t₀
    (fun v => Graph.shift R₁ (R₂ v) d (E.flag v) + pivotFee G A₁.orders d) _ _ ?_
  intro v hv₀
  obtain ⟨hc,hs,u,hu,hg,l,hl,h⟩ := hv' v hv₀
  have hm := hv v hv₀
  have hd := credit_bound ho V.room.empty hb.mat hb.rank_eq ch.cal.entry
  have he : v.resPrime.val ∣ D := (prime_factor hv₀).trans hD.symm.dvd
  refine ch.loss (s:=sym) (e:=Sum.inl) (R':=R₂ v) se (fun _ => rfl) he hu hg hl h hf' hz hc hs ?_
  intro y
  exact
    forecast_mixed R₁ (R₂ v) d U' y (E.flag v) hb.depth hm.depth (hb.lengths hm)
      (fun i => ht.pos.le.trans (ht.bot i)) hd

end OrderTriple.Press
end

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
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentGLG K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffGLG E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [Nonempty A'] (ch : Checked L v₀ a j X' (Graph.symbols rank sym) U' R₁ paid)
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesGLG A₁ Y sym)
variable {B : ∀ v : FinPlace K, Bank G z v} {t₀ : FinPlace K → ℝ}
    {Q : Finset Nat.Primes} (hD : D = productPrimes Q)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
variable [IsGalois ℚ K] [IsTotallyComplex K]
    (hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))
    (hst : Stage G Y n g F.ε A₁.origin) (hw : 1 ≤ w₀) (hF : Formula L.C)
    (hS : E.includes (places K Q)) (hw' : Wide G A₁.origin (places K Q) g)

include ch hb ho ht hv hbal hst hw hF hS hw' se in
omit [Nonempty A'] in
lemma Checked.upper_meanGLG :
    (∑ v ∈ places K Q, v.place.weight *
      meanGap L X' a j (Graph.symbols rank sym) A₁.origin v R₁ (R₂ v)) ≤
    meanCut L X' a j (Graph.symbols rank sym) R₁ (heat U' (d-A₁.discount)) +
      terminal L X' a (Graph.symbols rank sym) A₁.origin +
      q*I.mass*(Fintype.card (A' × Channel J rank)*g.r (-1000000)) := by
  let _ : Nonempty (Fin (g.n 50000)) := ⟨⟨0,g.n_pos _⟩⟩
  have he (i : Fin (g.n 50000)) := restricted_comparisonGLG ch.mount j ch.short se sym R
    hbal A₁ hst ht hw hF ho (m:=i.val+1) (by omega) hS hw'
  have hg := expect_le_expect (s:=univ) fun i _ => he i
  dsimp only [meanGap,meanCut] at hg ⊢
  rw [expect_sum_comm,expect_add_distrib,expect_add_distrib,Fintype.expect_const,
    Fintype.expect_const] at hg
  simp only [hb.mat,hb.depth,stepAt,Ladder.prefixList]
  refine le_trans (sum_le_sum ?_) hg
  intro v hx
  rw [mul_expect,(hv v hx).mat,(hv v hx).depth]
  exact le_rfl

end OrderTriple.Press
end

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
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentGLG K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffGLG E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [Nonempty A'] (ch : Checked L v₀ a j X' (Graph.symbols rank sym) U' R₁ paid)
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesGLG A₁ Y sym)
variable {B : ∀ v : FinPlace K, Bank G z v} {t₀ : FinPlace K → ℝ}
    {Q : Finset Nat.Primes} (hD : D = productPrimes Q)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
variable [IsGalois ℚ K] [IsTotallyComplex K]
    (hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))
    (hst : Stage G Y n g F.ε A₁.origin) (hw : 1 ≤ w₀) (hF : Formula L.C)
    (hS : E.includes (places K Q)) (hw' : Wide G A₁.origin (places K Q) g)

include ch hb ho ht hd hm hv hbal hst hw hF hS hw' se in
lemma Checked.upperGLG :
    (∑ v ∈ places K Q, v.place.weight *
      meanGap L X' a j (Graph.symbols rank sym) A₁.origin v R₁ (R₂ v)) ≤
    q*I.mass*Fintype.card A'*
      ((𝔼 i, log (stepAt D g i) * volumes G A₁.origin Y (Graph.symbols rank sym)) +
       (Graph.saving G A₁.orders R₁ A₁.discount 0 +
        nominal G A₁.origin F.ε Y (Graph.symbols rank sym)) +
        (g.r (-35)+Fintype.card (Channel J rank)*g.r (-1000000))) := by
  have h₁ := ch.upper_meanGLG se hb ho ht hv hbal hst hw hF hS hw'
  have h₂ := ch.width_rebateGLG hb ho ht hd
  have h₃ := ch.width_freeGLG hm
  rw [terminal_eq,Fintype.card_prod,Nat.cast_mul] at h₁
  refine le_trans (h₁.trans (add_le_add (add_le_add h₂ le_rfl) le_rfl)) ?_
  exact le_of_eq (by linear_combination q*I.mass*Fintype.card A' * h₃)

end OrderTriple.Press
end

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
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentGLG K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffGLG E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [Nonempty A'] (ch : Checked L v₀ a j X' (Graph.symbols rank sym) U' R₁ paid)
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesGLG A₁ Y sym)
variable {B : ∀ v : FinPlace K, Bank G z v} {t₀ : FinPlace K → ℝ}
    {Q : Finset Nat.Primes} (hD : D = productPrimes Q)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
variable [IsGalois ℚ K] [IsTotallyComplex K]
    (hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))
    (hst : Stage G Y n g F.ε A₁.origin) (hw : 1 ≤ w₀) (hF : Formula L.C)
    (hS : E.includes (places K Q)) (hw' : Wide G A₁.origin (places K Q) g)
variable [Nonempty J] {banks : ∀ v, Bank G A₁.origin v}
    (hp' : ∀ v ∈ places K Q, Payable (U':=U') (banks v) Y sym (R₂ v) D g (t₀ v))

include ch hb ho ht hd hm hD hv hp' hbal hst hw hF hS hw' se in
lemma Checked.netGLG :
    advantageGLG banks Y sym A₁ d R₁ R₂ t₀ Q ≤
      Graph.saving G A₁.orders R₁ A₁.discount 0 +
      nominal G A₁.origin F.ε Y (Graph.symbols rank sym) +
      trialError K (Channel J rank) Q g := by
  have hlo := ch.lowerGLG se hb ho ht hD hv hp' hst.far hw'.lower
  have hup := ch.upperGLG se hb ho ht hd hm hv hbal hst hw hF hS hw'
  have h₁ := (mul_le_mul_iff_right₀ (volume_pos I q A')).mp (hlo.trans hup)
  unfold trialError
  linarith only [h₁]

end OrderTriple.Press
end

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
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentGLG K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffGLG E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [Nonempty A'] (ch : Checked L v₀ a j X' (Graph.symbols rank sym) U' R₁ paid)
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesGLG A₁ Y sym)
variable {B : ∀ v : FinPlace K, Bank G z v} {t₀ : FinPlace K → ℝ}
    {Q : Finset Nat.Primes} (hD : D = productPrimes Q)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
variable [IsGalois ℚ K] [IsTotallyComplex K]
    (hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))
    (hst : Stage G Y n g F.ε A₁.origin) (hw : 1 ≤ w₀) (hF : Formula L.C)
    (hS : E.includes (places K Q)) (hw' : Wide G A₁.origin (places K Q) g)
variable [Nonempty J] {banks : ∀ v, Bank G A₁.origin v}
    (hp' : ∀ v ∈ places K Q, Payable (U':=U') (banks v) Y sym (R₂ v) D g (t₀ v))

include hb ho ht hd hm hD hv hp' hbal hst hw hF hS hw' se in
lemma dossier_costGLG (hx : Dossier L v₀ U' (Graph.symbols rank sym) R₁) :
    advantageGLG banks Y sym A₁ d R₁ R₂ t₀ Q ≤
      Graph.saving G A₁.orders R₁ A₁.discount 0 +
      nominal G A₁.origin F.ε Y (Graph.symbols rank sym) +
      trialError K (Channel J rank) Q g := by
  obtain ⟨A,fi,pop,dec,a₁,X₀,i₀,p₀,hh,h₁,h₂,h₃⟩ := hx
  have eq : dec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst dec
  have hc : Checked L v₀ a₁ i₀ X₀ (Graph.symbols rank sym) U' R₁ p₀ :=
    ⟨hh,h₁,h₂,h₃⟩
  exact hc.netGLG se hb ho ht hd hm hD hv hbal hst hw hF hS hw' hp'

end OrderTriple.Press
end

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
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentGLG K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffGLG E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}

variable [IsGalois ℚ K] [IsTotallyComplex K] [Nonempty J]
    {Q : Finset Nat.Primes} {banks : ∀ v, Bank G A₁.origin v} {t₀ : FinPlace K → ℝ}
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesGLG A₁ Y sym)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
    (hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))
    (hw : 1 ≤ w₀) (hS : E.includes (places K Q))
    (hem : ∀ k, Y 0 k = ∅)
    (hdr : 1 < productPrimes Q)
    (hwt : ∀ v ∈ places K Q, ∀ i : BlockIndex rank, 2*|Short.flagWeight (E.flag v) i.2| ≤ w₀)
    (hp' : ∀ v ∈ places K Q, Bid (banks v) Y sym R U' d (E.flag v) (t₀ v))
include hb ho ht hd hm hv hbal hw hS hem hdr hwt hp' se in
theorem all_historiesGLG (he : 0 < ε) :
    ∀ᶠ g : Rate in atTop,
      advantageGLG banks Y sym A₁ d R₁ R₂ t₀ Q ≤
        Graph.saving G A₁.orders R₁ A₁.discount 0 +
        nominal G A₁.origin ε Y (Graph.symbols rank sym) +
        trialError K (Channel J rank) Q g := by
  obtain ⟨C₁,hC⟩ := supply_prices (supply_denseGLG E)
  have hf : Falling R₁.rank R₁.depth U' := by
    rw [hb.rank_eq,hb.depth]
    exact ht.untouched J rank
  have hi : Function.Injective R₁.rank := by rw [hb.rank_eq]; apply distinct
  have hc := calibration profiles bose se (frames K) hdr he hem
    (ht.pos.le.trans ht.top) hb.normal hi hf.ordered hf.bound hb.width
  have hj : ∀ᶠ g : Rate in atTop, ∀ v ∈ places K Q,
      Payable (U':=U') (banks v) Y sym (R₂ v) (productPrimes Q) g (t₀ v) :=
    (eventually_all_finset _).mpr fun v hx =>
      (hp' v hx).payable (hv v hx) (hwt v hx) (Nat.zero_lt_of_lt hdr) ht
  filter_upwards [hc,hj,stage (G:=G) (Y:=Y) (n:=n) A₁.origin he,wide G A₁.origin (places K Q)]
    with g hg hj hs hw'
  obtain ⟨p,⟨r⟩⟩ := hg C₁
  rw [← p.tolerance] at hs ⊢
  exact dossier_costGLG se hb ho ht hd hm rfl hv hbal hs hw
    (by rw [p.data.price]; exact hC) hS hw' hj r

end OrderTriple.Press
end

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
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentGLG K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffGLG E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}

variable [IsGalois ℚ K] [IsTotallyComplex K] [Nonempty J]
    {Q : Finset Nat.Primes} {banks : ∀ v, Bank G A₁.origin v} {t₀ : FinPlace K → ℝ}
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesGLG A₁ Y sym)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
    (hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))
    (hw : 1 ≤ w₀) (hS : E.includes (places K Q))
    (hem : ∀ k, Y 0 k = ∅)
    (hdr : 1 < productPrimes Q)
    (hwt : ∀ v ∈ places K Q, ∀ i : BlockIndex rank, 2*|Short.flagWeight (E.flag v) i.2| ≤ w₀)
    (hp' : ∀ v ∈ places K Q, Bid (banks v) Y sym R U' d (E.flag v) (t₀ v))

include hb ho ht hd hm hv hbal hw hS hem hdr hwt hp' se in
theorem graph_balanceGLG :
    advantageGLG banks Y sym A₁ d R₁ R₂ t₀ Q ≤
      Graph.saving G A₁.orders R₁ A₁.discount 0 +
      nominal G A₁.origin 0 Y (Graph.symbols rank sym) := by
  have he := (nominal_cont G A₁.origin Y (Graph.symbols rank sym)).continuousWithinAt
    (x:=0) (s:=Set.Ioi 0)
  refine ge_of_tendsto (tendsto_const_nhds.add he) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hh := all_historiesGLG se hb ho ht hd hm hv hbal hw hS hem hdr hwt hp' hε
  simpa only [add_zero] using ge_of_tendsto
    (tendsto_const_nhds.add (trial_error K (Channel J rank) Q)) hh

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open Placement.Terrace Atlas OrderTriple.Graph OrderTriple.Column Spectral
variable {K : Type} [Field K] [NumberField K] {H J α : Type} [Fintype H] [Fintype J]
    [LinearOrder H] [DecidableEq J] [LinearOrder α] [Fintype α] {rank : H → ℕ} {T : Layout}
    {G : Mesh α} {Y : ℕ → Pattern T K α} {n : ℕ} {sym : J → Fin (n+1)}
    {E : EndowmentGLG K} {A₁ : TariffGLG E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
variable [IsGalois ℚ K]
open OrderTriple.Mass
variable (ho : Organized R E.z Y sym A₁.orders)
    (hpay : ∀ v, AcceptGLG E.cover E.y v (E.w v) (r v) (E.f v))
    (hs : DepictsGLG (tile G A₁.origin) A₁.base E.cover)
open Relief Module
variable [IsTotallyComplex K] [Nonempty J] {Q : Finset Nat.Primes}
    {M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin)}
    {X : Tensor.RowData K (Channel J rank)} {X' : FinPlace K → Tensor.RowData K (Channel J rank)}
    (hx : Graph.Fixed R (Reduction.bare G Y (Graph.symbols rank sym)) X)
    (hy : ∀ v, Combo R (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v) (fun _ => true) (X' v))
structure SessionGLG (A₁ : TariffGLG E G rank) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    (Q : Finset Nat.Primes) : Prop where
  hm : MatchesGLG A₁ Y sym
  hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val)
  hS : E.includes (places K Q)
  hem : ∀ k, Y 0 k = ∅
  hdr : 1 < productPrimes Q

def revenueGLG (ho : Organized R E.z Y sym A₁.orders) (r : FinPlace K → ℝ)
    (M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin))
    (X' : FinPlace K → Tensor.RowData K (Channel J rank)) (Q : Finset Nat.Primes) (ε : ℝ) :=
  ∑ v ∈ places K Q, v.place.weight *
    ((station (M v)).deposits Y (Graph.symbols rank sym) + scoreGLG ho (M v) r -
      effect (X' v) (E.flag v) - ε)

omit [DecidableEq J] [IsTotallyComplex K] [Nonempty J] in
lemma revenue_contGLG : Continuous (revenueGLG ho r M X' Q) := by
  unfold revenueGLG
  fun_prop

omit [Nonempty J] in
include hy in
lemma revenue_eqGLG {Z : Tensor.RowData K (Channel J rank)}
    {Z' : FinPlace K → Tensor.RowData K (Channel J rank)}
    (hb : Graph.Basis R U d (Reduction.bare G Y (Graph.symbols rank sym)) Z)
    (hv : ∀ v ∈ places K Q, Variant R U d (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v) (Z' v)) :
    revenueGLG ho r M X' Q ε = advantageGLG (fun v => station (M v)) Y sym A₁ d Z Z'
      (fun v => scoreGLG ho (M v) r + pivotFee G A₁.orders d - ε) Q := by
  refine sum_congr rfl fun v he => ?_
  rw [hb.shift_eq (hv v he),effect,effect,((hv v he).combo.equal (hy v))]
  ring

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open Placement.Terrace Atlas OrderTriple.Graph OrderTriple.Column Spectral
variable {K : Type} [Field K] [NumberField K] {H J α : Type} [Fintype H] [Fintype J]
    [LinearOrder H] [DecidableEq J] [LinearOrder α] [Fintype α] {rank : H → ℕ} {T : Layout}
    {G : Mesh α} {Y : ℕ → Pattern T K α} {n : ℕ} {sym : J → Fin (n+1)}
    {E : EndowmentGLG K} {A₁ : TariffGLG E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
open Relief Module
variable {Q : Finset Nat.Primes} {A D : ℝ}
    {C : RationalForms K J rank} {γ : BlockIndex rank → ℝ}
    {β : α → Gal(K/ℚ) → BlockIndex rank → ℕ}
    {size : Channel J rank → ℝ}
variable {M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin)}
    (D₀ : Delivery C E.z Y sym A₁.orders)
    (e : Enlargement C (Reduction.bare G Y (Graph.symbols rank sym)) A)
    {X : Tensor.RowData K (Channel J rank)} {X' : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [IsGalois ℚ K]
def grossAtGLG (A₁ : TariffGLG E G rank) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    (r : FinPlace K → ℝ) (v : FinPlace K) (M : Mosaic v.resPrime (tile G A₁.origin)) :=
  (station M).deposits Y (Graph.symbols rank sym) +
    totalIndex rank * monicIncome M (ground v) A₁.base E.z (E.flag v) (E.principal r v) +
    means ((ground v).prism K) M rank A₁.base (extraOrderGLG A₁) -
    packetCharges ((ground v).prism K) M (Graph.counts Y sym)

def grossGLG (A₁ : TariffGLG E G rank) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    (r : FinPlace K → ℝ) (M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin))
    (Q : Finset Nat.Primes) :=
  localSum Q (fun v => grossAtGLG A₁ Y sym r v (M v))

lemma gross_identityGLG :
    ∀ᶠ Q in atTop, ∀ X', revenueGLG (delivered D₀ e) r M X' Q 0 =
      grossGLG A₁ Y sym r M Q -
        (totalPrice D₀ e G A₁.origin - ∑ j, volume G A₁.origin (Y (sym j).val) * log (e.t j)) -
        localSum Q (fun v => effect (X' v) (E.flag v)) := by
  filter_upwards [integrated_chart D₀ e G A₁.origin] with Q hQ X'
  rw [← hQ,grossGLG,← local_sub,← local_sub]
  refine sum_congr rfl fun v _ => ?_
  simp only [scoreGLG,netAt,grossAtGLG]
  congr 1
  exact (show ∀ a b c d e f : ℝ, a+(b+c-d-e)-f-0 = a+b+c-e-d-f by intros; ring) _ _ _ _ _ _

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open Placement.Terrace Atlas OrderTriple.Graph OrderTriple.Column Spectral
variable {K : Type} [Field K] [NumberField K] {H J α : Type} [Fintype H] [Fintype J]
    [LinearOrder H] [DecidableEq J] [LinearOrder α] [Fintype α] {rank : H → ℕ} {T : Layout}
    {G : Mesh α} {Y : ℕ → Pattern T K α} {n : ℕ} {sym : J → Fin (n+1)}
    {E : EndowmentGLG K} {A₁ : TariffGLG E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
open Relief Module
variable {Q : Finset Nat.Primes} {A D : ℝ}
    {C : RationalForms K J rank} {γ : BlockIndex rank → ℝ}
    {β : α → Gal(K/ℚ) → BlockIndex rank → ℕ}
    {size : Channel J rank → ℝ}
variable {M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin)}
    (D₀ : Delivery C E.z Y sym A₁.orders)
    (e : Enlargement C (Reduction.bare G Y (Graph.symbols rank sym)) A)
    {X : Tensor.RowData K (Channel J rank)} {X' : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [IsGalois ℚ K]
def fixedPayGLG (A₁ : TariffGLG E G rank) (γ : BlockIndex rank → ℝ) (D : ℝ) :=
  ∑ i : BlockIndex rank, A₁.discount i.1 *
    (assigned G A₁.orders i - finrank ℚ K * (γ i - D))

omit [IsGalois ℚ K] [DecidableEq J] [LinearOrder H] in
lemma fixed_payGLG (hm : MatchesGLG A₁ Y sym)
    (h : ∀ i, |Graph.length X (.inr i) - finrank ℚ K * (γ i-A)| ≤ finrank ℚ K * D) :
    Graph.saving G A₁.orders X A₁.discount 0 ≤ fixedPayGLG A₁ γ D +
      volumes G A₁.origin Y (Graph.symbols rank sym) * A := by
  rw [show volumes G A₁.origin Y (Graph.symbols rank sym) =
    finrank ℚ K * ∑ i : BlockIndex rank, A₁.discount i.1 from hm,Graph.saving,fixedPayGLG,
    Finset.mul_sum,Finset.sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have ha := (abs_le.mp (h i)).1
  linarith [mul_le_mul_of_nonneg_left ha (A₁.discount_pos i.1)]

omit [IsGalois ℚ K] [DecidableEq J] [LinearOrder H] in
lemma enlargement_costGLG (hem : ∀ k, Y 0 k = ∅) :
    volumes G A₁.origin Y (Graph.symbols rank sym) * A + narrow G A₁.origin Y sym ≤
      ∑ j, volume G A₁.origin (Y (sym j).val) * log (e.t j) := by
  rw [pure_volumes rank hem,volumes,narrow,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (e.log_min j) (unit_cost_nonneg ..)

end OrderTriple.Press
end
