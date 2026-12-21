import Conjectures.Erdos.Oai14OrderTriple.Graph2
import Conjectures.Erdos.Oai14OrderTriple.OldMarkers2
import Conjectures.Erdos.Oai14OrderTriple.Scales3
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-
SPDX-License-Identifier: Apache-2.0
Separating the width-dependent part of the surviving invoice.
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
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge
def volumes (G : Mesh α) (z : ℝ) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1)) :=
  ∑ i, volume G z (Y (sym i).val)

variable [IsTotallyComplex K]
def nominal (G : Mesh α) (z ε : ℝ) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1)) :=
  ∑ i, residual G z ε (Y (sym i).val)

omit [DecidableEq J] in
lemma terminal_eq [Nonempty A'] (sym : J → Fin (n+1)) :
    terminal L X' a sym z = q*I.mass*Fintype.card A'*
      (volumes G z Y sym * L.office.meanWidth X' + nominal G z F.ε Y sym) := by
  have ha : (Fintype.card A':ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp only [terminal,Fintype.sum_prod_type,netInvoice,← Finset.mul_sum,
    sum_add_distrib,← Finset.sum_mul,volumes,nominal,Office.meanWidth,Fintype.expect_eq_sum_div_card,
    sum_const,card_univ,nsmul_eq_mul]
  field_simp

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Common hypotheses for averaging the three calibrated tests over stepAt indices.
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
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge
variable [Nonempty A'] [Nonempty J]
    {sym : J → Fin (n+1)} {R R' : Tensor.RowData K J}
    {paid : α → Gal(K/ℚ) → ℕ → J → Prop}
structure Checked (L : Ladder V) (v₀ : FinPlace K) (a : ℕ)
    (j : Fin (g.n 100)) (X' : History K (Pick (g.n 100) n) A')
    (sym : J → Fin (n+1)) (U' : ℝ) (R : Tensor.RowData K J)
    (paid : α → Gal(K/ℚ) → ℕ → J → Prop) : Prop where
  mount : Mounted L v₀
  trial : Trial K J D U' g
  flag : Screened G Y sym R (g.r 100) U'
  cal : L.Calibrated v₀ (g.n 50000) g (g.r 1000) (g.r (-1)) U' (g.r 100) (g.r (-50))
    sym R a X' j paid

variable {j} (ch : Checked L v₀ a j X' sym U' R paid)
include ch

omit [Nonempty A'] [Nonempty J] in
lemma Checked.short : ShortTrial L X' a U' :=
  ⟨ch.cal.primed,ch.cal.short,ch.trial.height.to (reach g 1)⟩

def stepAt (D : ℕ) (g : Rate) := Ladder.prefixList D (g.n 50000)

omit [Nonempty A'] [Nonempty J] in
lemma Checked.start :
    (𝔼 i, (forecast (T:=T) G paid R (L.office.total (stepAt D g i) X') -
      pureCost L.office X' a j sym (stepAt D g i) R.mat R.depth)) ≤ g.r (-40) :=
  ch.cal.lower.trans ((ch.mount.fee ch.trial).to (reach g (-40)))

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Averaging arithmetic for the two changes from the same initial survey.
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
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge
omit [Fintype J] [DecidableEq J] [Fintype A']
lemma average_change {ι : Type} [Fintype ι] [Nonempty ι]
    {f f' c c' : ι → ℝ} {z u u' : ℝ}
    (hf : (𝔼 i, (f i - c i)) ≤ u)
    (hf' : (𝔼 i, (c' i - f' i)) ≤ u')
    (hh : ∀ i, f' i - f i ≤ z) :
    (𝔼 i, (c' i - c i)) ≤ z + (u+u') := by
  have he := expect_le_expect (s:=univ) (fun i _ => hh i)
  rw [Fintype.expect_const,expect_sub_distrib] at he
  rw [expect_sub_distrib] at hf hf' ⊢
  linarith only [hf,hf',he]

lemma average_gap {ι : Type} [Fintype ι] {f f' c c' y : ι → ℝ} {u u' : ℝ}
    (hf : (𝔼 i, (f i - c i)) ≤ u)
    (hf' : (𝔼 i, (c' i - f' i)) ≤ u')
    (hh : ∀ i, f' i - f i ≤ y i) :
    (𝔼 i, (c' i - c i)) ≤ (𝔼 i, y i) + (u+u') := by
  have he := expect_le_expect (s:=univ) (fun i _ => hh i)
  rw [expect_sub_distrib] at hf hf' he ⊢
  linarith only [hf,hf',he]

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Forecast comparisons for the mixed and discounted row tests, uniformly in the chosen packet.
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
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge
variable [Nonempty A'] [Nonempty J]
    {sym : J → Fin (n+1)} {R R' : Tensor.RowData K J}
    {paid : α → Gal(K/ℚ) → ℕ → J → Prop}
variable {j} (ch : Checked L v₀ a j X' sym U' R paid)
    {l : ℕ} {d : J → ℝ} {z₀ : ℝ}

omit [Nonempty J] [Nonempty A']
include ch
lemma Checked.mixed (hr' : Screened G Y sym R' (g.r 100) U')
    (hz : ∀ y, unmarked R' y - forecast (T:=T) G paid R y ≤ z₀) :
    (𝔼 i, (mixedCost L.office X' a j sym (stepAt D g i) R'.mat R'.depth -
      pureCost L.office X' a j sym (stepAt D g i) R.mat R.depth)) ≤ z₀+g.r (-35) := by
  have hb := ch.mount.excess ch.trial
  have hm := ch.mount.mixing ch.trial
  have hv := (Scale.power g (-40)).add (hb.add hm)
  let _ : Nonempty (Fin (g.n 50000)) := ⟨⟨0,g.n_pos _⟩⟩
  exact (average_change ch.start (ch.cal.mixed R' hr') fun _ => hz _).trans
    (add_le_add le_rfl (hv.to (reach g (-35))))

lemma Checked.reduced {f : ℝ → ℝ} (hd : Falling R.rank d U')
    (hf : ∀ y, forecast (T:=T) G paid (Reduction.reset R d) y -
      forecast (T:=T) G paid R y ≤ f y) :
    (𝔼 i, (pureCost L.office X' a j sym (stepAt D g i) R.mat d -
      pureCost L.office X' a j sym (stepAt D g i) R.mat R.depth)) ≤
    (𝔼 i, f (L.office.total (stepAt D g i) X')) + g.r (-35) := by
  have hb := ch.mount.excess ch.trial
  have h₁ := ch.cal.reduced d hd.ordered fun i =>
    ⟨(hd.bound i).1,(hd.bound i).2.trans ch.short.top'⟩
  exact (average_gap ch.start h₁ fun _ => hf _).trans
    (add_le_add le_rfl (((Scale.power g (-40)).add hb).to (reach g (-35))))

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Cancellation of the width term at every initial segment index.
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

open Atlas Polar Polar.Bridge

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : Endowment K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : Tariff E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
def Matches (a : Tariff E G rank) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1)) :=
  volumes G a.origin Y (Graph.symbols rank sym) =
    finrank ℚ K * ∑ i : BlockIndex rank, a.discount i.1

omit [DecidableEq J] [LinearOrder H'] in
lemma remove_width (a : Tariff E G rank) (X : Tensor.RowData K (Channel J rank))
    (hm : Matches a Y sym) (W : ℝ) (m : ℕ) :
    Graph.saving G a.orders X a.discount (finrank ℚ K*(W-log m)) +
      volumes G a.origin Y (Graph.symbols rank sym)*W =
    Graph.saving G a.orders X a.discount 0 +
      log m * volumes G a.origin Y (Graph.symbols rank sym) := by
  have he : ∀ x : ℝ, Graph.saving G a.orders X a.discount x =
      Graph.saving G a.orders X a.discount 0 - (∑ i : BlockIndex rank, a.discount i.1)*x := by
    intro x
    rw [Graph.saving,Graph.saving,Finset.sum_mul,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he,show volumes G a.origin Y (Graph.symbols rank sym) = finrank ℚ K * ∑ i : BlockIndex rank, a.discount i.1 from hm]
  ring

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Density of a ring containing a square root of two and a nonreal number.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Cascade
open Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K]
lemma full_line (S : Subring ℂ) {a : ℂ} (ha : a ∈ S) (he : a^2=2) (x : ℝ) :
    (x : ℂ) ∈ S.topologicalClosure := by
  have hh : ((√2 : ℝ) : ℂ) ∈ S := by
    have hr : ((√2 : ℝ) : ℂ)^2 = a^2 := by
      rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),he]
      norm_num
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr with h|h
    · exact h.symm ▸ ha
    rw [h]; exact S.neg_mem ha
  let T := S.topologicalClosure.comap Complex.ofRealHom
  have ht : IsClosed (T : Set ℝ) := S.isClosed_topologicalClosure.preimage
    Complex.continuous_ofReal
  have hd : Dense ((AddSubgroup.closure {√2,1}) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using irrational_sqrt_two)
  have hs : AddSubgroup.closure {√2,1} ≤ T.toAddSubgroup :=
    (AddSubgroup.closure_le _).mpr (Set.pair_subset_iff.mpr
      ⟨S.le_topologicalClosure hh,T.one_mem⟩)
  exact closure_minimal (show (↑(AddSubgroup.closure {√2,1}) : Set ℝ) ⊆ T from hs) ht (hd x)

lemma full_plane (S : Subring ℂ) {a w : ℂ} (ha : a ∈ S) (he : a^2=2)
    (hw : w ∈ S) (hi : w.im ≠ 0) (x : ℂ) : x ∈ S.topologicalClosure := by
  have h := full_line S ha he
  have hf : x = ((x.re - x.im / w.im*w.re : ℝ) : ℂ) + (x.im / w.im : ℝ) * w := by
    apply Complex.ext <;> simp [div_mul_cancel₀ _ hi]
  rw [hf]
  exact S.topologicalClosure.add_mem (h _)
    (S.topologicalClosure.mul_mem (h _) (S.le_topologicalClosure hw))

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
A single price system with the full real-place inequality, and frames at every finite place.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Cascade
open Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K]
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
variable [IsGalois ℚ K]

lemma supply_prices (hd : ∀ τ : K →+* ℂ, DenseRange (intEmb τ)) :
    ∃ C : PriceSystem K, Broad.Formula C := by
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  obtain ⟨S,hs⟩ := Gauss.exists_core (algebraMap K (AlgebraicClosure K))
  obtain ⟨Z⟩ := Gauss.exists_zoom S
  let v : PPlace K 2 := Classical.ofNonempty
  exact ⟨_,Broad.formula Z v.val (Z.sheet hs.valid sensorFormula) hs hd⟩

lemma frames (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] : Jets.Lower K := by
  intro v
  obtain ⟨F⟩ := Jets.nonempty_fontaine v.resPrime
  exact ⟨_,F.available profiles⟩

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
The two integral generators retained in the endowment give density at every complex embedding.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Cascade
open Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K]
open Cyclic OrderTriple.Graph
lemma supply_dense (E : Endowment K) (τ : K →+* ℂ) : DenseRange (intEmb τ) := by
  obtain ⟨w,hw⟩ := E.ready.cube
  obtain ⟨a,ha⟩ := E.ready.two
  have hw' : w^2+w+1=0 := by simpa [Shape.Root,Shape.e] using hw
  have hx : w^3=1 := by linear_combination (w-1)*hw'
  have hw₀ : IsIntegral ℤ w := IsIntegral.of_pow (by decide : 0 < 3)
    (hx.symm ▸ isIntegral_one)
  have ha₀ : IsIntegral ℤ a := IsIntegral.of_pow (by decide : 0 < 2) (by
    rw [ha,show (2:K) = 1+1 by ring]
    exact isIntegral_one.add isIntegral_one)
  have ht : (τ a)^2=2 := by rw [← map_pow,ha,show (2:K) = 1+1 by ring,map_add,map_one]; ring
  have hi : (τ w).im ≠ 0 := by
    intro he
    have hc := congrArg Complex.re (congrArg τ hw')
    simp [pow_two,he] at hc
    nlinarith [sq_nonneg ((τ w).re+1/2)]
  intro x
  exact full_plane (intEmb τ).range ⟨(⟨a,ha₀⟩ : 𝓞 K),rfl⟩ ht
    ⟨(⟨w,hw₀⟩ : 𝓞 K),rfl⟩ hi x

end OrderTriple.Press
end
