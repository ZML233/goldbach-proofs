import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Scale

/-
SPDX-License-Identifier: Apache-2.0
Comparison after rescaling frequencies to integer endpoints.
The spectral and local arguments adapt Oai14OrderTriple by OpenAI and Goldbach.FctBalanced.
-/

/-
Spectral comparison on a hexagonal lattice for the scaled quartic profile.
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
    {E : EndowmentPS K} (a₀ : TariffPS E G rank) (sym : J → Fin (n+1))
    (R' : Forms K J rank) {d : H' → ℝ}
open Spectral
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles

include hp hx in
theorem compare_trialPS [IsGalois ℚ K] (ht : Stage G Y n g F.ε a₀.origin)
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
  refine hb.comparisonPS hg hw (fun i => hx.floor.le.trans (hx.height i).1) a₀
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
    {E : EndowmentPS K} (sym : J → Fin (n+1)) (R' : Forms K J rank) {d : H' → ℝ}

include hp h hs hf se in
lemma old_lossPS (hg : Tiers w₀ U' d) (hm : m ≤ 2*g.n 50000)
    (hv : g.r 2 ≤ log v.resPrime.val) (hS : E.includes S₀) :
    let sym' := Graph.symbols rank sym
    let p := Tensor.raised L.floor X'.depth
    q*I.mass*((∑ i, currentRefund L X' a j sym' z v i) -
      Fintype.card (A' × Channel J rank)*(fraction g v.resPrime*g.r 170000)) ≤
      loss (Reduction.current L.office X' a j sym') X'.mat R' (D^m) L.top U' p d
        (V.graphDilation a j z) L.C v (E.flag v) := by
  have hr := fraction_range g v.resPrime
  exact ordinary_lossPS _ _ _ _ _ _ _ _ (exp_pos _) (hS _ (hf.free _ hv).1)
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
    {E : EndowmentPS K} (sym : J → Fin (n+1)) (R' : Forms K J rank) {d : H' → ℝ}
variable (hb : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))

include hp hs h hf se hb in
lemma large_primesPS (hg : Tiers w₀ U' d) (hm : m ≤ 2*g.n 50000)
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
    hw ht (fun v hu => old_lossPS hp hs j h hf se sym R' hg hm (hv v hu) hS)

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
    {E : EndowmentPS K} (sym : J → Fin (n+1)) (R' : Forms K J rank) {d : H' → ℝ}
variable (hb : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))

include hp h se hb in
lemma restricted_comparisonPS (a₀ : TariffPS E G rank) (ht : Stage G Y n g F.ε a₀.origin)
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
  obtain ⟨S₁,hn,h₁⟩ := large_primesPS hp ht j h hw' se sym R' hb hg hm hS
  have hs' : E.includes (S₀∪S₁) := fun v hv =>
    hS v (fun h => hv (mem_union_left _ h))
  have hc := compare_trialPS hp j h.toPrimed a₀ sym R' ht hg hw hF ho (D^m) _ hs'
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
    {E : EndowmentPS K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffPS E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [Nonempty A'] (ch : Checked L v₀ a j X' (Graph.symbols rank sym) U' R₁ paid)
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesPS A₁ Y sym)

include ch hb ho ht hd in
lemma Checked.width_rebatePS :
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
lemma Checked.width_freePS :
    (𝔼 i, Graph.saving G A₁.orders R₁ A₁.discount (L.office.total (stepAt D g i) X')) +
      volumes G A₁.origin Y (Graph.symbols rank sym) * L.office.meanWidth X' =
    Graph.saving G A₁.orders R₁ A₁.discount 0 +
      (𝔼 i, log (stepAt D g i) * volumes G A₁.origin Y (Graph.symbols rank sym)) := by
  let _ : Nonempty (Fin (g.n 50000)) := ⟨⟨0,g.n_pos _⟩⟩
  have hh := expect_congr (s:=univ) (t:=univ) rfl
    (fun i _ => remove_widthPS A₁ R₁ hm (L.office.meanWidth X') (stepAt D g i))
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
    {E : EndowmentPS K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffPS E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [Nonempty A'] (ch : Checked L v₀ a j X' (Graph.symbols rank sym) U' R₁ paid)
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesPS A₁ Y sym)
variable {B : ∀ v : FinPlace K, Bank G z v} {t₀ : FinPlace K → ℝ}
    {Q : Finset Nat.Primes} (hD : D = productPrimes Q)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
variable (hv' : ∀ v ∈ places K Q, Payable (U':=U') (B v) Y sym (R₂ v) D g (t₀ v))
    (hf' : Remote g) (hz : Limit g 1 (exp (-z)))

def advantagePS (B : ∀ v : FinPlace K, Bank G z v) (Y : ℕ → Pattern T K α)
    (sym : J → Fin (n+1)) (A₁ : TariffPS E G rank) (d : H' → ℝ)
    (R₁ : Tensor.RowData K (Channel J rank))
    (R₂ : FinPlace K → Tensor.RowData K (Channel J rank))
    (t₀ : FinPlace K → ℝ) (Q : Finset Nat.Primes) :=
  ∑ v ∈ places K Q, v.place.weight *
    ((B v).deposits Y (Graph.symbols rank sym) + t₀ v -
      (Graph.shift R₁ (R₂ v) d (E.flag v) + pivotFee G A₁.orders d))

include ch hb ho ht hD hv hv' hf' hz se in
lemma Checked.lowerPS [Nonempty J] :
    q*I.mass*Fintype.card A'*
      ((𝔼 i, log (stepAt D g i) * volumes G z Y (Graph.symbols rank sym)) +
      advantagePS B Y sym A₁ d R₁ R₂ t₀ Q - supportWeight K Q*g.r (-30)) ≤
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
    {E : EndowmentPS K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffPS E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [Nonempty A'] (ch : Checked L v₀ a j X' (Graph.symbols rank sym) U' R₁ paid)
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesPS A₁ Y sym)
variable {B : ∀ v : FinPlace K, Bank G z v} {t₀ : FinPlace K → ℝ}
    {Q : Finset Nat.Primes} (hD : D = productPrimes Q)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
variable [IsGalois ℚ K] [IsTotallyComplex K]
    (hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))
    (hst : Stage G Y n g F.ε A₁.origin) (hw : 1 ≤ w₀) (hF : Formula L.C)
    (hS : E.includes (places K Q)) (hw' : Wide G A₁.origin (places K Q) g)

include ch hb ho ht hv hbal hst hw hF hS hw' se in
omit [Nonempty A'] in
lemma Checked.upper_meanPS :
    (∑ v ∈ places K Q, v.place.weight *
      meanGap L X' a j (Graph.symbols rank sym) A₁.origin v R₁ (R₂ v)) ≤
    meanCut L X' a j (Graph.symbols rank sym) R₁ (heat U' (d-A₁.discount)) +
      terminal L X' a (Graph.symbols rank sym) A₁.origin +
      q*I.mass*(Fintype.card (A' × Channel J rank)*g.r (-1000000)) := by
  let _ : Nonempty (Fin (g.n 50000)) := ⟨⟨0,g.n_pos _⟩⟩
  have he (i : Fin (g.n 50000)) := restricted_comparisonPS ch.mount j ch.short se sym R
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
    {E : EndowmentPS K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffPS E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [Nonempty A'] (ch : Checked L v₀ a j X' (Graph.symbols rank sym) U' R₁ paid)
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesPS A₁ Y sym)
variable {B : ∀ v : FinPlace K, Bank G z v} {t₀ : FinPlace K → ℝ}
    {Q : Finset Nat.Primes} (hD : D = productPrimes Q)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
variable [IsGalois ℚ K] [IsTotallyComplex K]
    (hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))
    (hst : Stage G Y n g F.ε A₁.origin) (hw : 1 ≤ w₀) (hF : Formula L.C)
    (hS : E.includes (places K Q)) (hw' : Wide G A₁.origin (places K Q) g)

include ch hb ho ht hd hm hv hbal hst hw hF hS hw' se in
lemma Checked.upperPS :
    (∑ v ∈ places K Q, v.place.weight *
      meanGap L X' a j (Graph.symbols rank sym) A₁.origin v R₁ (R₂ v)) ≤
    q*I.mass*Fintype.card A'*
      ((𝔼 i, log (stepAt D g i) * volumes G A₁.origin Y (Graph.symbols rank sym)) +
       (Graph.saving G A₁.orders R₁ A₁.discount 0 +
        nominal G A₁.origin F.ε Y (Graph.symbols rank sym)) +
        (g.r (-35)+Fintype.card (Channel J rank)*g.r (-1000000))) := by
  have h₁ := ch.upper_meanPS se hb ho ht hv hbal hst hw hF hS hw'
  have h₂ := ch.width_rebatePS hb ho ht hd
  have h₃ := ch.width_freePS hm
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
    {E : EndowmentPS K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffPS E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [Nonempty A'] (ch : Checked L v₀ a j X' (Graph.symbols rank sym) U' R₁ paid)
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesPS A₁ Y sym)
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
lemma Checked.netPS :
    advantagePS banks Y sym A₁ d R₁ R₂ t₀ Q ≤
      Graph.saving G A₁.orders R₁ A₁.discount 0 +
      nominal G A₁.origin F.ε Y (Graph.symbols rank sym) +
      trialError K (Channel J rank) Q g := by
  have hlo := ch.lowerPS se hb ho ht hD hv hp' hst.far hw'.lower
  have hup := ch.upperPS se hb ho ht hd hm hv hbal hst hw hF hS hw'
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
    {E : EndowmentPS K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffPS E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [Nonempty A'] (ch : Checked L v₀ a j X' (Graph.symbols rank sym) U' R₁ paid)
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesPS A₁ Y sym)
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
lemma dossier_costPS (hx : Dossier L v₀ U' (Graph.symbols rank sym) R₁) :
    advantagePS banks Y sym A₁ d R₁ R₂ t₀ Q ≤
      Graph.saving G A₁.orders R₁ A₁.discount 0 +
      nominal G A₁.origin F.ε Y (Graph.symbols rank sym) +
      trialError K (Channel J rank) Q g := by
  obtain ⟨A,fi,pop,dec,a₁,X₀,i₀,p₀,hh,h₁,h₂,h₃⟩ := hx
  have eq : dec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst dec
  have hc : Checked L v₀ a₁ i₀ X₀ (Graph.symbols rank sym) U' R₁ p₀ :=
    ⟨hh,h₁,h₂,h₃⟩
  exact hc.netPS se hb ho ht hd hm hD hv hbal hst hw hF hS hw' hp'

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
    {E : EndowmentPS K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffPS E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}

variable [IsGalois ℚ K] [IsTotallyComplex K] [Nonempty J]
    {Q : Finset Nat.Primes} {banks : ∀ v, Bank G A₁.origin v} {t₀ : FinPlace K → ℝ}
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesPS A₁ Y sym)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
    (hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))
    (hw : 1 ≤ w₀) (hS : E.includes (places K Q))
    (hem : ∀ k, Y 0 k = ∅)
    (hdr : 1 < productPrimes Q)
    (hwt : ∀ v ∈ places K Q, ∀ i : BlockIndex rank, 2*|Short.flagWeight (E.flag v) i.2| ≤ w₀)
    (hp' : ∀ v ∈ places K Q, Bid (banks v) Y sym R U' d (E.flag v) (t₀ v))
include hb ho ht hd hm hv hbal hw hS hem hdr hwt hp' se in
theorem all_historiesPS (he : 0 < ε) :
    ∀ᶠ g : Rate in atTop,
      advantagePS banks Y sym A₁ d R₁ R₂ t₀ Q ≤
        Graph.saving G A₁.orders R₁ A₁.discount 0 +
        nominal G A₁.origin ε Y (Graph.symbols rank sym) +
        trialError K (Channel J rank) Q g := by
  obtain ⟨C₁,hC⟩ := supply_prices (supply_densePS E)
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
  exact dossier_costPS se hb ho ht hd hm rfl hv hbal hs hw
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
    {E : EndowmentPS K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffPS E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}

variable [IsGalois ℚ K] [IsTotallyComplex K] [Nonempty J]
    {Q : Finset Nat.Primes} {banks : ∀ v, Bank G A₁.origin v} {t₀ : FinPlace K → ℝ}
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesPS A₁ Y sym)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
    (hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))
    (hw : 1 ≤ w₀) (hS : E.includes (places K Q))
    (hem : ∀ k, Y 0 k = ∅)
    (hdr : 1 < productPrimes Q)
    (hwt : ∀ v ∈ places K Q, ∀ i : BlockIndex rank, 2*|Short.flagWeight (E.flag v) i.2| ≤ w₀)
    (hp' : ∀ v ∈ places K Q, Bid (banks v) Y sym R U' d (E.flag v) (t₀ v))

include hb ho ht hd hm hv hbal hw hS hem hdr hwt hp' se in
theorem graph_balancePS :
    advantagePS banks Y sym A₁ d R₁ R₂ t₀ Q ≤
      Graph.saving G A₁.orders R₁ A₁.discount 0 +
      nominal G A₁.origin 0 Y (Graph.symbols rank sym) := by
  have he := (nominal_cont G A₁.origin Y (Graph.symbols rank sym)).continuousWithinAt
    (x:=0) (s:=Set.Ioi 0)
  refine ge_of_tendsto (tendsto_const_nhds.add he) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hh := all_historiesPS se hb ho ht hd hm hv hbal hw hS hem hdr hwt hp' hε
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
    {E : EndowmentPS K} {A₁ : TariffPS E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
variable [IsGalois ℚ K]
open OrderTriple.Mass
variable (ho : Organized R E.z Y sym A₁.orders)
    (hpay : ∀ v, AcceptPS E.cover E.y v (E.w v) (r v) (E.f v))
    (hs : DepictsPS (tile G A₁.origin) A₁.base E.cover)
open Relief Module
variable [IsTotallyComplex K] [Nonempty J] {Q : Finset Nat.Primes}
    {M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin)}
    {X : Tensor.RowData K (Channel J rank)} {X' : FinPlace K → Tensor.RowData K (Channel J rank)}
    (hx : Graph.Fixed R (Reduction.bare G Y (Graph.symbols rank sym)) X)
    (hy : ∀ v, Combo R (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v) (fun _ => true) (X' v))
structure SessionPS (A₁ : TariffPS E G rank) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    (Q : Finset Nat.Primes) : Prop where
  hm : MatchesPS A₁ Y sym
  hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val)
  hS : E.includes (places K Q)
  hem : ∀ k, Y 0 k = ∅
  hdr : 1 < productPrimes Q

def revenuePS (ho : Organized R E.z Y sym A₁.orders) (r : FinPlace K → ℝ)
    (M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin))
    (X' : FinPlace K → Tensor.RowData K (Channel J rank)) (Q : Finset Nat.Primes) (ε : ℝ) :=
  ∑ v ∈ places K Q, v.place.weight *
    ((station (M v)).deposits Y (Graph.symbols rank sym) + scorePS ho (M v) r -
      effect (X' v) (E.flag v) - ε)

omit [DecidableEq J] [IsTotallyComplex K] [Nonempty J] in
lemma revenue_contPS : Continuous (revenuePS ho r M X' Q) := by
  unfold revenuePS
  fun_prop

omit [Nonempty J] in
include hy in
lemma revenue_eqPS {Z : Tensor.RowData K (Channel J rank)}
    {Z' : FinPlace K → Tensor.RowData K (Channel J rank)}
    (hb : Graph.Basis R U d (Reduction.bare G Y (Graph.symbols rank sym)) Z)
    (hv : ∀ v ∈ places K Q, Variant R U d (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v) (Z' v)) :
    revenuePS ho r M X' Q ε = advantagePS (fun v => station (M v)) Y sym A₁ d Z Z'
      (fun v => scorePS ho (M v) r + pivotFee G A₁.orders d - ε) Q := by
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
    {E : EndowmentPS K} {A₁ : TariffPS E G rank} {R : Forms K J rank}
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
def grossAtPS (A₁ : TariffPS E G rank) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    (r : FinPlace K → ℝ) (v : FinPlace K) (M : Mosaic v.resPrime (tile G A₁.origin)) :=
  (station M).deposits Y (Graph.symbols rank sym) +
    totalIndex rank * monicIncome M (ground v) A₁.base E.z (E.flag v) (E.principal r v) +
    means ((ground v).prism K) M rank A₁.base (extraOrderPS A₁) -
    packetCharges ((ground v).prism K) M (Graph.counts Y sym)

def grossPS (A₁ : TariffPS E G rank) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    (r : FinPlace K → ℝ) (M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin))
    (Q : Finset Nat.Primes) :=
  localSum Q (fun v => grossAtPS A₁ Y sym r v (M v))

lemma gross_identityPS :
    ∀ᶠ Q in atTop, ∀ X', revenuePS (delivered D₀ e) r M X' Q 0 =
      grossPS A₁ Y sym r M Q -
        (totalPrice D₀ e G A₁.origin - ∑ j, volume G A₁.origin (Y (sym j).val) * log (e.t j)) -
        localSum Q (fun v => effect (X' v) (E.flag v)) := by
  filter_upwards [integrated_chart D₀ e G A₁.origin] with Q hQ X'
  rw [← hQ,grossPS,← local_sub,← local_sub]
  refine sum_congr rfl fun v _ => ?_
  simp only [scorePS,netAt,grossAtPS]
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
    {E : EndowmentPS K} {A₁ : TariffPS E G rank} {R : Forms K J rank}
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
def fixedPayPS (A₁ : TariffPS E G rank) (γ : BlockIndex rank → ℝ) (D : ℝ) :=
  ∑ i : BlockIndex rank, A₁.discount i.1 *
    (assigned G A₁.orders i - finrank ℚ K * (γ i - D))

omit [IsGalois ℚ K] [DecidableEq J] [LinearOrder H] in
lemma fixed_payPS (hm : MatchesPS A₁ Y sym)
    (h : ∀ i, |Graph.length X (.inr i) - finrank ℚ K * (γ i-A)| ≤ finrank ℚ K * D) :
    Graph.saving G A₁.orders X A₁.discount 0 ≤ fixedPayPS A₁ γ D +
      volumes G A₁.origin Y (Graph.symbols rank sym) * A := by
  rw [show volumes G A₁.origin Y (Graph.symbols rank sym) =
    finrank ℚ K * ∑ i : BlockIndex rank, A₁.discount i.1 from hm,Graph.saving,fixedPayPS,
    Finset.mul_sum,Finset.sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have ha := (abs_le.mp (h i)).1
  linarith [mul_le_mul_of_nonneg_left ha (A₁.discount_pos i.1)]

omit [IsGalois ℚ K] [DecidableEq J] [LinearOrder H] in
lemma enlargement_costPS (hem : ∀ k, Y 0 k = ∅) :
    volumes G A₁.origin Y (Graph.symbols rank sym) * A + narrow G A₁.origin Y sym ≤
      ∑ j, volume G A₁.origin (Y (sym j).val) * log (e.t j) := by
  rw [pure_volumes rank hem,volumes,narrow,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (e.log_min j) (unit_cost_nonneg ..)

end OrderTriple.Press
end

/-
Spectral comparison on a hexagonal lattice for the scaled quartic profile.
-/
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
    {E : EndowmentPS K} {A₁ : TariffPS E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
variable [IsGalois ℚ K]
open OrderTriple.Mass
variable (ho : Organized R E.z Y sym A₁.orders)
    (hpay : ∀ v, AcceptPS E.cover E.y v (E.w v) (r v) (E.f v))
    (hs : DepictsPS (tile G A₁.origin) A₁.base E.cover)
open Relief Module
variable [IsTotallyComplex K] [Nonempty J] {Q : Finset Nat.Primes}
    {M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin)}
    {X : Tensor.RowData K (Channel J rank)} {X' : FinPlace K → Tensor.RowData K (Channel J rank)}
    (hx : Graph.Fixed R (Reduction.bare G Y (Graph.symbols rank sym)) X)
    (hy : ∀ v, Combo R (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v) (fun _ => true) (X' v))
variable (ss : SessionPS A₁ Y sym Q)
    (ha : ∀ v, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ a in atTop, ∀ {U d}, Tiers a U d →
        Bid (station (M v)) Y sym R U d (E.flag v)
          (scorePS ho (M v) r + pivotFee G A₁.orders d - ε))

local instance : Costs := Cone.costs
include hx hy ss in
lemma gross_boundPS (ht : Tiers w U d) (hw : 1 ≤ w) (hd : ∀ i, 2*|A₁.discount i| ≤ w)
    (hwt : ∀ v ∈ places K Q, ∀ i : BlockIndex rank, 2*|Short.flagWeight (E.flag v) i.2| ≤ w)
    (hbids : ∀ v ∈ places K Q, Bid (station (M v)) Y sym R U d (E.flag v)
      (scorePS ho (M v) r + pivotFee G A₁.orders d - ε)) :
    revenuePS ho r M X' Q ε ≤ Graph.saving G A₁.orders X A₁.discount 0 +
      nominal G A₁.origin 0 Y (Graph.symbols rank sym) := by
  obtain ⟨Z,hb⟩ := ht.basis R (Reduction.bare G Y (Graph.symbols rank sym))
  have hz (v : FinPlace K) : ∃ W, v ∈ places K Q →
      Variant R U d (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v) W := by
    by_cases hv : v ∈ places K Q
    · obtain ⟨W,hh⟩ := ht.variant R (Reduction.bare G Y (Graph.symbols rank sym)) (hwt v hv)
      exact ⟨W,fun _ => hh⟩
    exact ⟨X,fun h => (hv h).elim⟩
  choose Z' hv using hz
  have hh := graph_balancePS (banks:=fun v => station (M v))
    (t₀:=fun v => scorePS ho (M v) r + pivotFee G A₁.orders d - ε)
    Degree.segreTheory hb ho ht hd ss.hm hv ss.hbal hw ss.hS ss.hem ss.hdr hwt hbids
  rw [revenue_eqPS ho hy hb hv]
  let F := Cyclic.Shape.bare 1 Matrix.det_one
  unfold Graph.saving at hh ⊢
  rw [(hx.combo F).equal (hb.combo F)]
  exact hh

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
    {E : EndowmentPS K} {A₁ : TariffPS E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
variable [IsGalois ℚ K]
open OrderTriple.Mass
variable (ho : Organized R E.z Y sym A₁.orders)
    (hpay : ∀ v, AcceptPS E.cover E.y v (E.w v) (r v) (E.f v))
    (hs : DepictsPS (tile G A₁.origin) A₁.base E.cover)
open Relief Module
variable [IsTotallyComplex K] [Nonempty J] {Q : Finset Nat.Primes}
    {M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin)}
    {X : Tensor.RowData K (Channel J rank)} {X' : FinPlace K → Tensor.RowData K (Channel J rank)}
    (hx : Graph.Fixed R (Reduction.bare G Y (Graph.symbols rank sym)) X)
    (hy : ∀ v, Combo R (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v) (fun _ => true) (X' v))
variable (ss : SessionPS A₁ Y sym Q)
    (ha : ∀ v, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ a in atTop, ∀ {U d}, Tiers a U d →
        Bid (station (M v)) Y sym R U d (E.flag v)
          (scorePS ho (M v) r + pivotFee G A₁.orders d - ε))

include hx hy ss ha in
lemma trial_limitPS :
    revenuePS ho r M X' Q 0 ≤ Graph.saving G A₁.orders X A₁.discount 0 +
      nominal G A₁.origin 0 Y (Graph.symbols rank sym) := by
  refine le_of_tendsto (revenue_contPS ho |>.continuousWithinAt (x:=0) (s:=Set.Ioi 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hh : ∀ᶠ w in atTop, ∀ v ∈ places K Q, ∀ {U d}, Tiers w U d →
      Bid (station (M v)) Y sym R U d (E.flag v)
        (scorePS ho (M v) r + pivotFee G A₁.orders d - ε) :=
    (eventually_all_finset _).mpr fun v _ => ha v ε hε
  have hd : ∀ᶠ w in atTop, ∀ i, 2*|A₁.discount i| ≤ w :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  have hw : ∀ᶠ w in atTop, ∀ v ∈ places K Q, ∀ i : BlockIndex rank,
      2*|Short.flagWeight (E.flag v) i.2| ≤ w :=
    (eventually_all_finset _).mpr fun _ _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨w,hb,h₁,h₂,h₃⟩ := (hh.and (hd.and (hw.and (eventually_ge_atTop 1)))).exists
  obtain ⟨U,d,ht⟩ := tiers H (lt_of_lt_of_le zero_lt_one h₃)
  exact gross_boundPS ho hx hy ss ht h₃ h₁ h₂ (fun v hv => hb v hv ht)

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
    {E : EndowmentPS K} {A₁ : TariffPS E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
variable [IsGalois ℚ K]
open OrderTriple.Mass
variable (ho : Organized R E.z Y sym A₁.orders)
    (hpay : ∀ v, AcceptPS E.cover E.y v (E.w v) (r v) (E.f v))
    (hs : DepictsPS (tile G A₁.origin) A₁.base E.cover)
open Relief Module
variable [IsTotallyComplex K] [Nonempty J] {Q : Finset Nat.Primes}
    {M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin)}
    {X : Tensor.RowData K (Channel J rank)} {X' : FinPlace K → Tensor.RowData K (Channel J rank)}
    (hx : Graph.Fixed R (Reduction.bare G Y (Graph.symbols rank sym)) X)
    (hy : ∀ v, Combo R (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v) (fun _ => true) (X' v))
def WitnessedPS (M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin))
    (r : FinPlace K → ℝ) (E : EndowmentPS K) (q : α → ℕ) :=
  ∃ x : Fin 2 → 𝓞 K, x 0 ≠ 0 ∧ (x 0:K)*E.z = x 1 ∧ ∀ v, SelectedPS E r q x v (M v)

omit [Fintype H] [LinearOrder H] [IsTotallyComplex K] [Nonempty J] in
include hpay hs in
lemma witnessesPS :
    ∃ M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin),
      WitnessedPS (A₁:=A₁) M r E A₁.base := by
  obtain ⟨x,h₀,he⟩ := E.lift_point
  choose M hm using fun v => select_portfolioPS hpay hs
    (mosaic_tiles G A₁.origin v).some.separate h₀ he v
  exact ⟨M,x,h₀,he,hm⟩

include hx hy in
lemma uniform_trialPS (ss : SessionPS A₁ Y sym Q)
    (hw : WitnessedPS (A₁:=A₁) M r E A₁.base) :
    revenuePS ho r M X' Q 0 ≤ Graph.saving G A₁.orders X A₁.discount 0 +
      nominal G A₁.origin 0 Y (Graph.symbols rank sym) := by
  obtain ⟨x,h₀,he,hm⟩ := hw
  refine trial_limitPS ho hx hy ss ?_
  intro v ε hε
  have late := chosen_ordersPS (q:=A₁.base) (O:=extraOrderPS A₁) ho symbol_limit h₀ he
    (station (M v)).ready (hm v)
  filter_upwards [late (ε/2) (half_pos hε)] with a ha U d hd
  have h := ha hd (ε/2) (half_pos hε)
  rw [obligation_eq, sub_sub,add_halves] at h
  exact ⟨U,hd.pos.le.trans hd.top,h⟩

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
    {E : EndowmentPS K} {A₁ : TariffPS E G rank} {R : Forms K J rank}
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
variable {γ' : FinPlace K → BlockIndex rank → ℝ}
omit [LinearOrder α] [Fintype α] [IsGalois ℚ K] in
lemma variant_payPS
    (hy : ∀ v, Combo e.L (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v)
      (fun _ => true) (X' v))
    (hm : ∀ v ∈ E.core, estimate (Reduction.bare G Y (Graph.symbols rank sym)) C
      (E.flag v) (fun _ => true) (γ' v) D A) :
    localSum Q (fun v => effect (X' v) (E.flag v)) ≤
      localSum Q (fun v => flagPay K (E.flag v) (γ' v) D) := by
  refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ v.place.weight_pos.le
  by_cases hv : v ∈ E.core
  · exact flag_bound _ _ (estimate.total (hm v hv) (hy v) e.multiples)
  exact (flag_voidPS v (X' v) (E.core_includes v hv)).le

variable [IsTotallyComplex K] [Nonempty J]
    (hw : WitnessedPS (A₁:=A₁) M r E A₁.base)
    (h₁ : estimate (Reduction.bare G Y (Graph.symbols rank sym)) C
      (Cyclic.Shape.bare 1 Matrix.det_one) (fun _ => false) γ D A)
    (h₂ : ∀ v ∈ E.core, estimate (Reduction.bare G Y (Graph.symbols rank sym)) C
      (E.flag v) (fun _ => true) (γ' v) D A)

include hw h₁ h₂ in
lemma tableau_boundPS (ss : SessionPS A₁ Y sym Q)
    (he : ∀ X', revenuePS (delivered D₀ e) r M X' Q 0 =
      grossPS A₁ Y sym r M Q -
        (totalPrice D₀ e G A₁.origin - ∑ j, volume G A₁.origin (Y (sym j).val) * log (e.t j)) -
        localSum Q (fun v => effect (X' v) (E.flag v))) :
    grossPS A₁ Y sym r M Q ≤ nominal G A₁.origin 0 Y (Graph.symbols rank sym) -
      narrow G A₁.origin Y sym + fixedPayPS A₁ γ D + totalPrice D₀ e G A₁.origin +
      localSum Q (fun v => flagPay K (E.flag v) (γ' v) D) := by
  let w := Reduction.bare G Y (Graph.symbols rank sym)
  obtain ⟨X,hx⟩ := Graph.fixed e.L w
  choose Z hz using fun v => Graph.combo e.L w (E.flag v) (fun _ => true)
  have hh := uniform_trialPS (delivered D₀ e) hx hz ss hw
  rw [he] at hh
  have hp := fixed_payPS ss.hm (h₁.total (hx.combo _) e.multiples)
  have hq := variant_payPS (Q:=Q) e hz h₂
  have hc := enlargement_costPS (A₁:=A₁) e ss.hem
  linarith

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
    {E : EndowmentPS K} {A₁ : TariffPS E G rank} {R : Forms K J rank}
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
variable {γ' : FinPlace K → BlockIndex rank → ℝ}
variable [IsTotallyComplex K] [Nonempty J]
    (hw : WitnessedPS (A₁:=A₁) M r E A₁.base)
    (ss : ∀ᶠ Q in atTop, SessionPS A₁ Y sym Q)
    (h₁ : Model C (Cyclic.Shape.bare 1 Matrix.det_one) (fun _ => false) γ D)
    (h₂ : ∀ v, Model C (E.flag v) (fun _ => true) (γ' v) D)
    (hg : 0 ≤ w) (hc : (Fintype.card (Channel J rank):ℝ) ≤ exp w)
    {B : ℝ} (hp : ∀ {A} (e : Enlargement C (Reduction.bare G Y (Graph.symbols rank sym)) A),
      totalPrice D₀ e G A₁.origin ≤ B)

include hw ss h₁ h₂ hg hc hp in
theorem graph_metricPS :
    ∀ᶠ Q in atTop, grossPS A₁ Y sym r M Q ≤
      nominal G A₁.origin 0 Y (Graph.symbols rank sym) -
      narrow G A₁.origin Y sym + fixedPayPS A₁ γ (D+1+w) + B +
      localSum Q (fun v => flagPay K (E.flag v) (γ' v) (D+1+w)) := by
  let s := Reduction.bare G Y (Graph.symbols rank sym)
  have hh : ∀ᶠ A in atTop, ∀ v ∈ E.core,
      estimate s C (E.flag v) (fun _ => true) (γ' v) (D+1+w) A :=
    (eventually_all_finset _).mpr fun v _ => (h₂ v).valid s hc hg
  obtain ⟨A,⟨e⟩,hu,hv⟩ := ((enlarge C s).and ((h₁.valid s hc hg).and hh)).exists
  filter_upwards [ss,gross_identityPS (M:=M) (r:=r) D₀ e] with Q hQ he
  exact (tableau_boundPS D₀ e hw hu hv hQ he).trans
    (by gcongr; exact hp e)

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
    {E : EndowmentPS K} {A₁ : TariffPS E G rank} {R : Forms K J rank}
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
variable {γ' : FinPlace K → BlockIndex rank → ℝ}
open OrderTriple.Sym OrderTriple.Short Cyclic Cyclic.Bridge Weighted OrderTriple.Mass
variable {s : Shape} {F : Flag} {j : ℕ}
def heightRowPS (x : K) := (𝔼 σ : K →+* ℂ, log (Bridge.size .hex σ (monic x)))/2

omit [IsGalois ℚ K] in
lemma height_rowPS (E : EndowmentPS K) :
    heightRow E.z - wsum (fun v => Spectral.delta v (monic E.z)) = Bridge.ht .hex E.y / 2 := by
  have he : E.y = E.y 0 • monic E.z := by
    ext i
    fin_cases i
    · simp [monic]
    exact E.normal.symm
  have h0 : monic E.z ≠ 0 := fun h => one_ne_zero (α:=K)
    (show (1:K) = 0 from congrFun h 0)
  conv => rhs; rw [he,ht_smul .hex E.first h0]
  unfold heightRow Bridge.ht
  ring

omit [IsGalois ℚ K] in
lemma pivot_deltaPS (h : AcceptPS E.cover E.y v (E.w v) (r v) (E.f v)) :
    chargeAt v 1 ((E.flag v).pivot (monic E.z)) = Spectral.delta v (monic E.z) := by
  have hp : (E.flag v).pivot E.y ≠ 0 := h.2.1
  rw [pivot_monic E.normal] at hp
  have hu : ‖v.embedding ((E.flag v).slope E.y)‖ ≤ 1 := by
    change ‖v.embedding ((E.f v).slope E.y)‖ ≤ 1
    simpa [VBound] using h.2.2.1
  rw [slope_monic E.normal E.first,v.norm_embedding,Flag.slope,map_div₀,
    div_le_iff₀ (v.abv.pos (right_ne_zero_of_mul hp)),one_mul] at hu
  rw [Spectral.delta,(E.flag v).max_abv_eq,max_eq_left hu,
    chargeAt,Jets.emb_apply,← v.norm_embedding]
  simp

omit [IsGalois ℚ K] in
lemma charge_heightPS (h : ∀ v, AcceptPS E.cover E.y v (E.w v) (r v) (E.f v)) :
    ∀ᶠ Q in atTop, heightRow E.z -
      localSum Q (fun v => chargeAt v 1 ((E.flag v).pivot (monic E.z))) = Bridge.ht .hex E.y / 2 := by
  filter_upwards [sum_total (total_wsum (finite_delta (monic E.z)))] with Q hh
  simp only [fun v => pivot_deltaPS (h v),hh,height_rowPS]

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
    {E : EndowmentPS K} {A₁ : TariffPS E G rank} {R : Forms K J rank}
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
variable {γ' : FinPlace K → BlockIndex rank → ℝ}
open OrderTriple.Sym OrderTriple.Short Cyclic Cyclic.Bridge Weighted OrderTriple.Mass
variable {s : Shape} {F : Flag} {j : ℕ}

def residualAtPS (A₁ : TariffPS E G rank) (Y : ℕ → Pattern T K α)
    (sym : J → Fin (n+1)) (v : FinPlace K) (M : Mosaic v.resPrime (tile G A₁.origin)) :=
  (station M).deposits Y (Graph.symbols rank sym) -
    packetCharges ((ground v).prism K) M (Graph.counts Y sym) +
    means ((ground v).prism K) M rank A₁.base (extraOrderPS A₁) +
    totalIndex rank * (finrank ℚ K * (Energy.contactPS E.cover v.resPrime/2) +
      residualBase M (ground v) A₁.base)

def markedPS (E : EndowmentPS K) (rank : H → ℕ) (v : FinPlace K) :=
  profileLog rank fun _ => Shape.hex.penalty (E.flag v)

def flagErrorPS (E : EndowmentPS K) (rank : H → ℕ) (v : FinPlace K) :=
  (finrank ℚ K:ℝ) * unsigned rank (E.flag v)

omit [DecidableEq J] [LinearOrder H] in
lemma separate_costPS (v : FinPlace K) (M : Mosaic v.resPrime (tile G A₁.origin))
    (hr : weightR (tile G A₁.origin) A₁.base = Energy.RPS E.cover)
    (D : ℝ) :
    grossAtPS A₁ Y sym r v M - flagPay K (E.flag v) (markedPS E rank v) D =
      mainSize K rank * (r v + Energy.RPS E.cover *
        chargeAt v 1 ((E.flag v).pivot (monic E.z))) +
      residualAtPS A₁ Y sym v M - D * flagErrorPS E rank v := by
  rw [grossAtPS,monicIncome,hr,EndowmentPS.principal,degree_real,markedPS,flag_exact]
  have hw : (E.flag v).w = E.w v * lp v := rfl
  have he : Shape.hex.penalty (E.flag v) = Shape.hex.penalty (E.f v) := rfl
  rw [hw,he,mul_add (lp v),mul_div_cancel₀ _ (lp_pos v).ne']
  unfold mainSize residualAtPS flagErrorPS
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
    {E : EndowmentPS K} {A₁ : TariffPS E G rank} {R : Forms K J rank}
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
variable {γ' : FinPlace K → BlockIndex rank → ℝ}
open OrderTriple.Sym OrderTriple.Short Cyclic Cyclic.Bridge Weighted OrderTriple.Mass
variable {s : Shape} {F : Flag} {j : ℕ}
variable [IsTotallyComplex K] [Nonempty J]
    (hw : WitnessedPS (A₁:=A₁) M r E A₁.base)
    (ss : ∀ᶠ Q in atTop, SessionPS A₁ Y sym Q)
    (hc : (Fintype.card (Channel J rank):ℝ) ≤ exp w)
    (hF : StableFrame C .hex D)
    (hg : 0 ≤ w)
    (hr : weightR (tile G A₁.origin) A₁.base = Energy.RPS E.cover)
    (hpay : ∀ v, AcceptPS E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport)
def tracePricePS (A₁ : TariffPS E G rank) :=
  (finrank ℚ K:ℝ) * ∑ h, A₁.discount h * totalLog (rank h)

def intervalPayPS (A₁ : TariffPS E G rank) :=
  ∑ i : BlockIndex rank, A₁.discount i.1 * assigned G A₁.orders i

def fullRatePS (A₁ : TariffPS E G rank) :=
  finrank ℚ K * ∑ i : BlockIndex rank, A₁.discount i.1

omit [IsGalois ℚ K] [IsTotallyComplex K] [Nonempty J] [LinearOrder H] in
lemma pure_exactPS (A₁ : TariffPS E G rank) (D : ℝ) :
    fixedPayPS A₁ (profileLog rank (fun _ => naturalLog .hex)) D =
      intervalPayPS A₁ - tracePricePS A₁ + D * fullRatePS A₁ := by
  rw [fixedPayPS,intervalPayPS,tracePricePS,fullRatePS,← monotone_price rank
    (fun _ => naturalLog .hex) A₁.discount]
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

def creditPS (A₁ : TariffPS E G rank) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1)) :=
  nominal G A₁.origin 0 Y (Graph.symbols rank sym) - narrow G A₁.origin Y sym + intervalPayPS A₁

def pressurePS (E : EndowmentPS K) (r : FinPlace K → ℝ) :=
  wsum r - Energy.RPS E.cover * (Bridge.ht .hex E.y / 2)

def allowancePS (A₁ : TariffPS E G rank) (Q : Finset Nat.Primes) :=
  fullRatePS A₁ + localSum Q (flagErrorPS E rank)

def quotaPS (A₁ : TariffPS E G rank) :=
  tracePricePS A₁ + mainSize K rank * (Energy.RPS E.cover * heightRow E.z)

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
    {E : EndowmentPS K} {A₁ : TariffPS E G rank} {R : Forms K J rank}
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
variable {γ' : FinPlace K → BlockIndex rank → ℝ}
open OrderTriple.Sym OrderTriple.Short Cyclic Cyclic.Bridge Weighted OrderTriple.Mass
variable {s : Shape} {F : Flag} {j : ℕ}
variable [IsTotallyComplex K] [Nonempty J]
    (hw : WitnessedPS (A₁:=A₁) M r E A₁.base)
    (ss : ∀ᶠ Q in atTop, SessionPS A₁ Y sym Q)
    (hc : (Fintype.card (Channel J rank):ℝ) ≤ exp w)
    (hF : StableFrame C .hex D)
    (hg : 0 ≤ w)
    (hr : weightR (tile G A₁.origin) A₁.base = Energy.RPS E.cover)
    (hpay : ∀ v, AcceptPS E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport)
def residuePS (A₁ : TariffPS E G rank) (Y : ℕ → Pattern T K α)
    (sym : J → Fin (n+1)) (M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin))
    (Q : Finset Nat.Primes) :=
  localSum Q (fun v => residualAtPS A₁ Y sym v (M v))

omit [IsTotallyComplex K] [Nonempty J] [DecidableEq J] [LinearOrder H] in
include hr hpay hfin in
lemma differencePS (D : ℝ) :
    ∀ᶠ Q in atTop, grossPS A₁ Y sym r M Q -
      localSum Q (fun v => flagPay K (E.flag v) (markedPS E rank v) D) =
        mainSize K rank * (wsum r + Energy.RPS E.cover * (heightRow E.z - Bridge.ht .hex E.y/2)) +
          residuePS A₁ Y sym M Q - D * localSum Q (flagErrorPS E rank) := by
  filter_upwards [charge_heightPS hpay,sum_total (total_wsum hfin)] with Q hh hs
  rw [grossPS,← local_sub]
  simp only [fun v => separate_costPS (A₁:=A₁) (r:=r) (Y:=Y) (sym:=sym) v (M v) hr D,
    local_add,local_sub,local_mul,hs,residuePS]
  rw [show heightRow E.z - Bridge.ht .hex E.y/2 =
    localSum Q (fun v => chargeAt v 1 ((E.flag v).pivot (monic E.z))) by linarith]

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
    {E : EndowmentPS K} {A₁ : TariffPS E G rank} {R : Forms K J rank}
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
variable {γ' : FinPlace K → BlockIndex rank → ℝ}
open OrderTriple.Sym OrderTriple.Short Cyclic Cyclic.Bridge Weighted OrderTriple.Mass
variable {s : Shape} {F : Flag} {j : ℕ}
variable [IsTotallyComplex K] [Nonempty J]
    (hw : WitnessedPS (A₁:=A₁) M r E A₁.base)
    (ss : ∀ᶠ Q in atTop, SessionPS A₁ Y sym Q)
    (hc : (Fintype.card (Channel J rank):ℝ) ≤ exp w)
    (hF : StableFrame C .hex D)
    (hg : 0 ≤ w)
    (hr : weightR (tile G A₁.origin) A₁.base = Energy.RPS E.cover)
    (hpay : ∀ v, AcceptPS E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport)
variable {B : ℝ}
    (hp : ∀ {A} (e : Enlargement C (Reduction.bare G Y (Graph.symbols rank sym)) A),
      totalPrice D₀ e G A₁.origin ≤ quotaPS A₁ + B)

include hw ss hc hF hg hr hpay hfin hp in
theorem metric_transferPS :
    ∀ᶠ Q in atTop, mainSize K rank * pressurePS E r ≤
      creditPS A₁ Y sym - residuePS A₁ Y sym M Q +
      B + (D+w+1+w) * allowancePS A₁ Q := by
  have hu : (Fintype.card (BlockIndex rank) : ℝ) ≤ exp w := by
    refine le_trans ?_ hc
    simp [Channel]
  have he := graph_metricPS D₀ hw ss
    (hF.pure hu (Cyclic.Shape.bare 1 Matrix.det_one)) (fun v => hF.perturb hu (E.flag v)) hg hc hp
  filter_upwards [he,differencePS (M:=M) (Y:=Y) (sym:=sym) hr hpay hfin (D+w+1+w)] with Q hQ h₁
  rw [pure_exactPS] at hQ
  unfold creditPS allowancePS pressurePS
  unfold quotaPS at hQ
  unfold markedPS at h₁
  linarith

end OrderTriple.Press
end

/-
Spectral comparison on a hexagonal lattice for the scaled quartic profile.
-/
noncomputable section
namespace OrderTriple
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column

variable {E : Type} [Field E] [NumberField E] {k : Cover}

def ReadPS (k : Cover) (y : Fin 2 → E) (v : FinPlace E) (w r : ℝ) : Prop :=
  ∃ A : Flag, 0 ≤ w ∧ A.pivot y ≠ 0 ∧
    VBound v.resPrime.val (v.embedding (A.slope y)) 0 ∧
    ∀ F : Jets.Fontaine v.resPrime, PayPS F (v.embedding (A.slope y)) k w
      ((r + contactPS k v.resPrime/2)/lp v + Shape.hex.penalty A*w)

def QuotePS (k : Cover) (y : Fin 2 → E) (v : FinPlace E) (r : ℝ) : Prop :=
  ∃ w, ReadPS k y v w (RPS k*r-contactPS k v.resPrime/2)

lemma free_readPS (k : Cover) {y : Fin 2 → E} (hy : y 0 ≠ 0) :
    ∀ᶠ v : FinPlace E in cofinite, ReadPS k y v 0 (RPS k*0-contactPS k v.resPrime/2) := by
  let A := Shape.bare !![1, 0; 0, 1] (by simp [Matrix.det_fin_two])
  filter_upwards [ae_jet (A.slope y)] with v hv
  refine ⟨A,le_rfl,?_,hv.val,fun F => ?_⟩
  · simpa [A,Shape.bare,Flag.pivot,Flag.β] using hy
  rw [sub_add_cancel,mul_zero,zero_div,mul_zero,add_zero]
  have h := two_seg F hv.val.coe (deriv_val F hv) le_rfl (le_refl 0)
  rw [PayPS,mul_zero]
  exact .iso (one_seg F hv.val.coe _ _ _) (h _ _) (one_seg F hv.val.coe _ _ _)
    (by simp [amount,two,one])

lemma ae_freePS (k : Cover) {y : Fin 2 → E} (hy : y 0 ≠ 0) :
    ∀ᶠ v : FinPlace E in cofinite, QuotePS k y v 0 := by
  filter_upwards [free_readPS k hy] with v hv
  exact ⟨0,hv⟩

end OrderTriple
end
noncomputable section
namespace OrderTriple.Completion
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column Mass
open scoped Classical BigOperators
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {k : Cover} {ε : ℝ}
def NeededPS (k : Cover) (K : Type) [Field K] [NumberField K] (ε : ℝ) :=
  ∀ (y : Fin 2 → K), y 0 ≠ 0 → (∀ t : ℚ, y 1 ≠ t*y 0) → Quadratic.ReadyPS y →
    ∀ (f : FinPlace K → Flag) (w r : FinPlace K → ℝ) (T : ℝ),
      w.HasFiniteSupport → Total r T → (∀ v, AcceptPS k y v (w v) (r v) (f v)) →
      BalancedPS k f w → T ≤ RPS k * (ht .hex y/2) + archPS k/2 + ε

def SufficesPS (k : Cover) :=
  ∀ ε : ℝ, 0 < ε → ∀ d : ℕ, ∃ M : ℕ, M.Prime ∧
    ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] {ζ : K},
      IsPrimitiveRoot ζ M → Module.finrank ℚ K ≤ d*M → NeededPS k K ε

def MarkBoundPS (k : Cover) (K : Type) [Field K] [NumberField K] (ε : ℝ) :=
  ∀ (y : Fin 2 → K), y 0 ≠ 0 → (∀ t : ℚ, y 1 ≠ t*y 0) → Quadratic.ReadyPS y →
    ∀ (g : FinPlace K → ℝ) (G : ℝ), Total g G →
      (∀ v, QuotePS k y v (g v)) → G ≤ ht .hex y / 2 + (k.feePN+ε)

end OrderTriple.Completion
end
noncomputable section
namespace OrderTriple.Completion
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column Mass
open scoped Classical BigOperators
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {k : Cover} {ε : ℝ}
lemma mark_boundPS (heps : 0 < ε) (h : NeededPS k K (RPS k*ε)) : MarkBoundPS k K ε := by
  intro y hy hir hq' g G hg hq
  have he (v : FinPlace K) : ∃ w, ReadPS k y v w (RPS k*g v-contactPS k v.resPrime/2) :=
    hq v
  have hh (v : FinPlace K) : ∃ w, ReadPS k y v w (RPS k*g v-contactPS k v.resPrime/2) ∧
      (ReadPS k y v 0 (RPS k*g v-contactPS k v.resPrime/2) → w = 0) := by
    by_cases h₀ : ReadPS k y v 0 (RPS k*g v-contactPS k v.resPrime/2)
    · exact ⟨0,h₀,fun _ => rfl⟩
    exact ⟨_,(he v).choose_spec,fun h' => (h₀ h').elim⟩
  choose w hw hw₀ using hh
  have hf : w.HasFiniteSupport := by
    refine eventually_cofinite.mp ?_
    filter_upwards [hg.eventually,free_readPS k hy] with v hv hz
    exact hw₀ v (by rwa [hv])
  let r := fun v => RPS k*g v-contactPS k v.resPrime/2
  have hr : Total r (RPS k * G - CPS k/2) := (hg.mul (RPS k)).sub ((total_contactPS K k).div 2)
  have hh' (v) : ∃ a, AcceptPS k y v (w v) (r v) a := hw v
  choose f hf' using hh'
  have hR := mass_posPS k
  have hb : RPS k * G - CPS k/2 ≤ RPS k * (ht .hex y/2) + archPS k/2 + RPS k*ε := by
    by_cases ha : BalancedPS k f w
    · exact h y hy hir hq' f w r _ hf hr hf' ha
    exact (unbalancedPS hy hir hf hr hf' ha).trans (le_add_of_nonneg_right (by positivity))
  rw [← OrderTriple.fee_eqPS,← add_assoc,← sub_le_iff_le_add,← sub_le_iff_le_add',
    le_div_iff₀ (by positivity)]
  linarith only [hb]

end OrderTriple.Completion
end
noncomputable section
namespace OrderTriple.Completion
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column Mass
open scoped Classical BigOperators
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {k : Cover} {ε : ℝ}
variable {ι : Type} [Fintype ι]
lemma MarkBoundPS.sum (h : MarkBoundPS k K ε)
    {y : ι → Fin 2 → K} (hy : ∀ i, y i 0 ≠ 0 ∧ ∀ t : ℚ, y i 1 ≠ t*y i 0)
    (hw : ∀ i, Quadratic.ReadyPS (y i))
    {b : FinPlace K → ℝ} {B : ℝ} (hb : Total b B)
    (hh : ∀ v, ∃ d : ι → ℝ, (∀ i, QuotePS k (y i) v (d i)) ∧ b v ≤ ∑ i, d i) :
    B ≤ ∑ i, (ht .hex (y i)/2 + (k.feePN+ε)) := by
  classical
  have h₁ (v : FinPlace K) : ∃ d : ι → ℝ, (∀ i, QuotePS k (y i) v (d i)) ∧ b v ≤ ∑ i, d i ∧
      (b v = 0 → (∀ i, QuotePS k (y i) v 0) → d = 0) := by
    by_cases hv : b v = 0 ∧ ∀ i, QuotePS k (y i) v 0
    · exact ⟨0,hv.2,by simp [hv.1],by simp⟩
    obtain ⟨d,hd,he⟩ := hh v
    exact ⟨d,hd,he,fun hv₁ hv₂ => (hv ⟨hv₁,hv₂⟩).elim⟩
  choose d hd hsum hout using h₁
  have hzero (i) : ∀ᶠ v in cofinite, d v i = 0 := by
    filter_upwards [hb.eventually,eventually_all.mpr (fun j => ae_freePS k (hy j).1)] with v hv hu
    rw [hout v hv hu]
    rfl
  have ht' (i) := total_wsum' (hzero i)
  exact (hb.le (Total.sum (fun i _ => ht' i)) hsum).trans
    (Finset.sum_le_sum fun i _ => h _ (hy i).1 (hy i).2 (hw i) _ _ (ht' i) (fun v => hd v i))

end OrderTriple.Completion
end
noncomputable section
namespace OrderTriple.Completion
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column Mass
open scoped Classical BigOperators
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {k : Cover} {ε : ℝ}
local instance : Algebra.IsAlgebraic ℚ Qbar := Bridge.qbar_alg
local instance : IsAlgClosure ℚ Qbar := Bridge.qbar_algClosure

open Module
lemma realizationPS {S : Set Qbar} (h : S.Finite) (H : SufficesPS k) (he : 0 < ε) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K) (f : K →+* Qbar),
      S ⊆ Set.range f ∧ (IsTotallyComplex K → MarkBoundPS k K ε) := by
  have := h.to_subtype
  let P := FiniteGaloisIntermediateField.adjoin ℚ S
  let F := P.toIntermediateField
  have hF : IsGalois ℚ F := P.isGalois
  have hD : FiniteDimensional ℚ F := P.finiteDimensional
  obtain ⟨M,hM,hH⟩ := H (RPS k*ε) (mul_pos (mass_posPS k) he) (finrank ℚ F)
  have : NeZero M := ⟨hM.ne_zero⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar M
  let L := IntermediateField.adjoin ℚ {ζ}
  have hL : IsCyclotomicExtension {M} ℚ L :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hG : IsGalois ℚ L := IsCyclotomicExtension.isGalois {M} ℚ L
  have hd : finrank ℚ L ≤ M := by
    rw [IsCyclotomicExtension.finrank L (Polynomial.cyclotomic.irreducible_rat hM.pos)]
    exact Nat.totient_le _
  let E : IntermediateField ℚ Qbar := F ⊔ L
  have hE : NumberField E := NumberField.of_module_finite ℚ E
  have hf : F ≤ E := le_sup_left
  have hl : L ≤ E := le_sup_right
  have hz : ζ ∈ E := hl (IntermediateField.mem_adjoin_simple_self ℚ _)
  have heζ : IsPrimitiveRoot (⟨ζ,hz⟩ : E) M := hζ.of_map_of_injective E.val.injective
  refine ⟨E,inferInstance,hE,inferInstance,E.val.toRingHom,?_,?_⟩
  · exact fun x hx => ⟨⟨x,hf (FiniteGaloisIntermediateField.subset_adjoin ℚ S hx)⟩,rfl⟩
  intro htot
  exact mark_boundPS he (hH heζ ((F.finrank_sup_le L).trans (Nat.mul_le_mul_left _ hd)))

end OrderTriple.Completion
end
noncomputable section
namespace OrderTriple.Completion
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column Mass
open scoped Classical BigOperators
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {k : Cover} {ε : ℝ}
open OrderTriple.Graph OrderTriple.Press

def GoalPS (k : Cover) (K : Type) [Field K] [NumberField K] (ε : ℝ) :=
  ∀ E : EndowmentPS K, E.cover = k → ∀ r : FinPlace K → ℝ,
    (∀ v, AcceptPS E.cover E.y v (E.w v) (r v) (E.f v)) → r.HasFiniteSupport →
    2 * pressurePS E r ≤ archPS E.cover + ε

lemma neededPS (h : GoalPS k K ε) (he : 0 < ε) : NeededPS k K ε := by
  intro y h₀ hir hq f w r T hw hr hv hb
  let E : EndowmentPS K := ⟨k,y,h₀,hir,hq,f,w,fun v => (hv v).1,hw,hb⟩
  have hh := h E rfl r hv (eventually_cofinite.mp hr.eventually)
  change 2 * (wsum r - RPS k * (ht .hex y / 2)) ≤ archPS k + ε at hh
  linarith only [hr.eq,he,hh]

end OrderTriple.Completion
end
