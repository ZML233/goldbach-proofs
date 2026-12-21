import Conjectures.Erdos.Oai14OrderTriple.GraphBalance3
import Conjectures.Erdos.Oai14OrderTriple.Lengths

/-
SPDX-License-Identifier: Apache-2.0
Choosing all local bids ahead of the global separation parameter.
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
    {E : Endowment K} {A₁ : Tariff E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
variable [IsGalois ℚ K]
open OrderTriple.Mass
variable (ho : Organized R E.z Y sym A₁.orders)
    (hpay : ∀ v, Accept E.cover E.y v (E.w v) (r v) (E.f v))
    (hs : Depicts (tile G A₁.origin) A₁.base E.cover)
include hpay hs in
lemma arrivals :
    ∃ M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin), ∀ v, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ a in atTop, ∀ {U d}, Tiers a U d →
        Bid (station (M v)) Y sym R U d (E.flag v)
          (score ho (M v) r + pivotFee G A₁.orders d - ε) := by
  obtain ⟨x,h₀,he⟩ := E.lift_point
  choose M hm using fun v => select_portfolio hpay hs
    (mosaic_tiles G A₁.origin v).some.separate h₀ he v
  refine ⟨M,fun v ε hε => ?_⟩
  have late := chosen_orders (q:=A₁.base) (O:=extraOrder A₁) ho symbol_limit h₀ he
    (station (M v)).ready (hm v)
  filter_upwards [late (ε/2) (half_pos hε)] with a ha U d hd
  have h := ha hd (ε/2) (half_pos hε)
  rw [obligation_eq, sub_sub,add_halves] at h
  exact ⟨U,hd.pos.le.trans hd.top,h⟩

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Applying the graph inequality after all local margins have been made small.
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
    {E : Endowment K} {A₁ : Tariff E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
variable [IsGalois ℚ K]
open OrderTriple.Mass
variable (ho : Organized R E.z Y sym A₁.orders)
    (hpay : ∀ v, Accept E.cover E.y v (E.w v) (r v) (E.f v))
    (hs : Depicts (tile G A₁.origin) A₁.base E.cover)
open Relief Module
variable [IsTotallyComplex K] [Nonempty J] {Q : Finset Nat.Primes}
    {M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin)}
    {X : Tensor.RowData K (Channel J rank)} {X' : FinPlace K → Tensor.RowData K (Channel J rank)}
    (hx : Graph.Fixed R (Reduction.bare G Y (Graph.symbols rank sym)) X)
    (hy : ∀ v, Combo R (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v) (fun _ => true) (X' v))
variable (ss : Session A₁ Y sym Q)
    (ha : ∀ v, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ a in atTop, ∀ {U d}, Tiers a U d →
        Bid (station (M v)) Y sym R U d (E.flag v)
          (score ho (M v) r + pivotFee G A₁.orders d - ε))

local instance : Costs := Cone.costs
include hx hy ss in
lemma gross_bound (ht : Tiers w U d) (hw : 1 ≤ w) (hd : ∀ i, 2*|A₁.discount i| ≤ w)
    (hwt : ∀ v ∈ places K Q, ∀ i : BlockIndex rank, 2*|Short.flagWeight (E.flag v) i.2| ≤ w)
    (hbids : ∀ v ∈ places K Q, Bid (station (M v)) Y sym R U d (E.flag v)
      (score ho (M v) r + pivotFee G A₁.orders d - ε)) :
    revenue ho r M X' Q ε ≤ Graph.saving G A₁.orders X A₁.discount 0 +
      nominal G A₁.origin 0 Y (Graph.symbols rank sym) := by
  obtain ⟨Z,hb⟩ := ht.basis R (Reduction.bare G Y (Graph.symbols rank sym))
  have hz (v : FinPlace K) : ∃ W, v ∈ places K Q →
      Variant R U d (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v) W := by
    by_cases hv : v ∈ places K Q
    · obtain ⟨W,hh⟩ := ht.variant R (Reduction.bare G Y (Graph.symbols rank sym)) (hwt v hv)
      exact ⟨W,fun _ => hh⟩
    exact ⟨X,fun h => (hv h).elim⟩
  choose Z' hv using hz
  have hh := graph_balance (banks:=fun v => station (M v))
    (t₀:=fun v => score ho (M v) r + pivotFee G A₁.orders d - ε)
    Degree.segreTheory hb ho ht hd ss.hm hv ss.hbal hw ss.hS ss.hem ss.hdr hwt hbids
  rw [revenue_eq ho hy hb hv]
  let F := Cyclic.Shape.bare 1 Matrix.det_one
  unfold Graph.saving at hh ⊢
  rw [(hx.combo F).equal (hb.combo F)]
  exact hh

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
One common choice of gaps and the limit at zero local error.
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
    {E : Endowment K} {A₁ : Tariff E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
variable [IsGalois ℚ K]
open OrderTriple.Mass
variable (ho : Organized R E.z Y sym A₁.orders)
    (hpay : ∀ v, Accept E.cover E.y v (E.w v) (r v) (E.f v))
    (hs : Depicts (tile G A₁.origin) A₁.base E.cover)
open Relief Module
variable [IsTotallyComplex K] [Nonempty J] {Q : Finset Nat.Primes}
    {M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin)}
    {X : Tensor.RowData K (Channel J rank)} {X' : FinPlace K → Tensor.RowData K (Channel J rank)}
    (hx : Graph.Fixed R (Reduction.bare G Y (Graph.symbols rank sym)) X)
    (hy : ∀ v, Combo R (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v) (fun _ => true) (X' v))
variable (ss : Session A₁ Y sym Q)
    (ha : ∀ v, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ a in atTop, ∀ {U d}, Tiers a U d →
        Bid (station (M v)) Y sym R U d (E.flag v)
          (score ho (M v) r + pivotFee G A₁.orders d - ε))

include hx hy ss ha in
lemma trial_limit :
    revenue ho r M X' Q 0 ≤ Graph.saving G A₁.orders X A₁.discount 0 +
      nominal G A₁.origin 0 Y (Graph.symbols rank sym) := by
  refine le_of_tendsto (revenue_cont ho |>.continuousWithinAt (x:=0) (s:=Set.Ioi 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hh : ∀ᶠ w in atTop, ∀ v ∈ places K Q, ∀ {U d}, Tiers w U d →
      Bid (station (M v)) Y sym R U d (E.flag v)
        (score ho (M v) r + pivotFee G A₁.orders d - ε) :=
    (eventually_all_finset _).mpr fun v _ => ha v ε hε
  have hd : ∀ᶠ w in atTop, ∀ i, 2*|A₁.discount i| ≤ w :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  have hw : ∀ᶠ w in atTop, ∀ v ∈ places K Q, ∀ i : BlockIndex rank,
      2*|Short.flagWeight (E.flag v) i.2| ≤ w :=
    (eventually_all_finset _).mpr fun _ _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨w,hb,h₁,h₂,h₃⟩ := (hh.and (hd.and (hw.and (eventually_ge_atTop 1)))).exists
  obtain ⟨U,d,ht⟩ := tiers H (lt_of_lt_of_le zero_lt_one h₃)
  exact gross_bound ho hx hy ss ht h₃ h₁ h₂ (fun v hv => hb v hv ht)

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Fixing the local partitions once for all integral row scalings.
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
    {E : Endowment K} {A₁ : Tariff E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
variable [IsGalois ℚ K]
open OrderTriple.Mass
variable (ho : Organized R E.z Y sym A₁.orders)
    (hpay : ∀ v, Accept E.cover E.y v (E.w v) (r v) (E.f v))
    (hs : Depicts (tile G A₁.origin) A₁.base E.cover)
open Relief Module
variable [IsTotallyComplex K] [Nonempty J] {Q : Finset Nat.Primes}
    {M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin)}
    {X : Tensor.RowData K (Channel J rank)} {X' : FinPlace K → Tensor.RowData K (Channel J rank)}
    (hx : Graph.Fixed R (Reduction.bare G Y (Graph.symbols rank sym)) X)
    (hy : ∀ v, Combo R (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v) (fun _ => true) (X' v))
def Witnessed (M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin))
    (r : FinPlace K → ℝ) (E : Endowment K) (q : α → ℕ) :=
  ∃ x : Fin 2 → 𝓞 K, x 0 ≠ 0 ∧ (x 0:K)*E.z = x 1 ∧ ∀ v, Selected E r q x v (M v)

omit [Fintype H] [LinearOrder H] [IsTotallyComplex K] [Nonempty J] in
include hpay hs in
lemma witnesses :
    ∃ M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin),
      Witnessed (A₁:=A₁) M r E A₁.base := by
  obtain ⟨x,h₀,he⟩ := E.lift_point
  choose M hm using fun v => select_portfolio hpay hs
    (mosaic_tiles G A₁.origin v).some.separate h₀ he v
  exact ⟨M,x,h₀,he,hm⟩

include hx hy in
lemma uniform_trial (ss : Session A₁ Y sym Q)
    (hw : Witnessed (A₁:=A₁) M r E A₁.base) :
    revenue ho r M X' Q 0 ≤ Graph.saving G A₁.orders X A₁.discount 0 +
      nominal G A₁.origin 0 Y (Graph.symbols rank sym) := by
  obtain ⟨x,h₀,he,hm⟩ := hw
  refine trial_limit ho hx hy ss ?_
  intro v ε hε
  have late := chosen_orders (q:=A₁.base) (O:=extraOrder A₁) ho symbol_limit h₀ he
    (station (M v)).ready (hm v)
  filter_upwards [late (ε/2) (half_pos hε)] with a ha U d hd
  have h := ha hd (ε/2) (half_pos hε)
  rw [obligation_eq, sub_sub,add_halves] at h
  exact ⟨U,hd.pos.le.trans hd.top,h⟩

end OrderTriple.Press
end
