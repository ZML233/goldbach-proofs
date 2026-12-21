import Conjectures.Goldbach.FcxValues.ShortBalance

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.ShortPrecision.
-/

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.Charge with distinct profile names.
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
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
variable (ss : SessionGLG A₁ Y sym Q)
    (ha : ∀ v, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ a in atTop, ∀ {U d}, Tiers a U d →
        Bid (station (M v)) Y sym R U d (E.flag v)
          (scoreGLG ho (M v) r + pivotFee G A₁.orders d - ε))

local instance : Costs := Cone.costs
include hx hy ss in
lemma gross_boundGLG (ht : Tiers w U d) (hw : 1 ≤ w) (hd : ∀ i, 2*|A₁.discount i| ≤ w)
    (hwt : ∀ v ∈ places K Q, ∀ i : BlockIndex rank, 2*|Short.flagWeight (E.flag v) i.2| ≤ w)
    (hbids : ∀ v ∈ places K Q, Bid (station (M v)) Y sym R U d (E.flag v)
      (scoreGLG ho (M v) r + pivotFee G A₁.orders d - ε)) :
    revenueGLG ho r M X' Q ε ≤ Graph.saving G A₁.orders X A₁.discount 0 +
      nominal G A₁.origin 0 Y (Graph.symbols rank sym) := by
  obtain ⟨Z,hb⟩ := ht.basis R (Reduction.bare G Y (Graph.symbols rank sym))
  have hz (v : FinPlace K) : ∃ W, v ∈ places K Q →
      Variant R U d (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v) W := by
    by_cases hv : v ∈ places K Q
    · obtain ⟨W,hh⟩ := ht.variant R (Reduction.bare G Y (Graph.symbols rank sym)) (hwt v hv)
      exact ⟨W,fun _ => hh⟩
    exact ⟨X,fun h => (hv h).elim⟩
  choose Z' hv using hz
  have hh := graph_balanceGLG (banks:=fun v => station (M v))
    (t₀:=fun v => scoreGLG ho (M v) r + pivotFee G A₁.orders d - ε)
    Degree.segreTheory hb ho ht hd ss.hm hv ss.hbal hw ss.hS ss.hem ss.hdr hwt hbids
  rw [revenue_eqGLG ho hy hb hv]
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
variable (ss : SessionGLG A₁ Y sym Q)
    (ha : ∀ v, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ a in atTop, ∀ {U d}, Tiers a U d →
        Bid (station (M v)) Y sym R U d (E.flag v)
          (scoreGLG ho (M v) r + pivotFee G A₁.orders d - ε))

include hx hy ss ha in
lemma trial_limitGLG :
    revenueGLG ho r M X' Q 0 ≤ Graph.saving G A₁.orders X A₁.discount 0 +
      nominal G A₁.origin 0 Y (Graph.symbols rank sym) := by
  refine le_of_tendsto (revenue_contGLG ho |>.continuousWithinAt (x:=0) (s:=Set.Ioi 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hh : ∀ᶠ w in atTop, ∀ v ∈ places K Q, ∀ {U d}, Tiers w U d →
      Bid (station (M v)) Y sym R U d (E.flag v)
        (scoreGLG ho (M v) r + pivotFee G A₁.orders d - ε) :=
    (eventually_all_finset _).mpr fun v _ => ha v ε hε
  have hd : ∀ᶠ w in atTop, ∀ i, 2*|A₁.discount i| ≤ w :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  have hw : ∀ᶠ w in atTop, ∀ v ∈ places K Q, ∀ i : BlockIndex rank,
      2*|Short.flagWeight (E.flag v) i.2| ≤ w :=
    (eventually_all_finset _).mpr fun _ _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨w,hb,h₁,h₂,h₃⟩ := (hh.and (hd.and (hw.and (eventually_ge_atTop 1)))).exists
  obtain ⟨U,d,ht⟩ := tiers H (lt_of_lt_of_le zero_lt_one h₃)
  exact gross_boundGLG ho hx hy ss ht h₃ h₁ h₂ (fun v hv => hb v hv ht)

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
def WitnessedGLG (M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin))
    (r : FinPlace K → ℝ) (E : EndowmentGLG K) (q : α → ℕ) :=
  ∃ x : Fin 2 → 𝓞 K, x 0 ≠ 0 ∧ (x 0:K)*E.z = x 1 ∧ ∀ v, SelectedGLG E r q x v (M v)

omit [Fintype H] [LinearOrder H] [IsTotallyComplex K] [Nonempty J] in
include hpay hs in
lemma witnessesGLG :
    ∃ M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin),
      WitnessedGLG (A₁:=A₁) M r E A₁.base := by
  obtain ⟨x,h₀,he⟩ := E.lift_point
  choose M hm using fun v => select_portfolioGLG hpay hs
    (mosaic_tiles G A₁.origin v).some.separate h₀ he v
  exact ⟨M,x,h₀,he,hm⟩

include hx hy in
lemma uniform_trialGLG (ss : SessionGLG A₁ Y sym Q)
    (hw : WitnessedGLG (A₁:=A₁) M r E A₁.base) :
    revenueGLG ho r M X' Q 0 ≤ Graph.saving G A₁.orders X A₁.discount 0 +
      nominal G A₁.origin 0 Y (Graph.symbols rank sym) := by
  obtain ⟨x,h₀,he,hm⟩ := hw
  refine trial_limitGLG ho hx hy ss ?_
  intro v ε hε
  have late := chosen_ordersGLG (q:=A₁.base) (O:=extraOrderGLG A₁) ho symbol_limit h₀ he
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
variable {γ' : FinPlace K → BlockIndex rank → ℝ}
omit [LinearOrder α] [Fintype α] [IsGalois ℚ K] in
lemma variant_payGLG
    (hy : ∀ v, Combo e.L (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v)
      (fun _ => true) (X' v))
    (hm : ∀ v ∈ E.core, estimate (Reduction.bare G Y (Graph.symbols rank sym)) C
      (E.flag v) (fun _ => true) (γ' v) D A) :
    localSum Q (fun v => effect (X' v) (E.flag v)) ≤
      localSum Q (fun v => flagPay K (E.flag v) (γ' v) D) := by
  refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ v.place.weight_pos.le
  by_cases hv : v ∈ E.core
  · exact flag_bound _ _ (estimate.total (hm v hv) (hy v) e.multiples)
  exact (flag_voidGLG v (X' v) (E.core_includes v hv)).le

variable [IsTotallyComplex K] [Nonempty J]
    (hw : WitnessedGLG (A₁:=A₁) M r E A₁.base)
    (h₁ : estimate (Reduction.bare G Y (Graph.symbols rank sym)) C
      (Cyclic.Shape.bare 1 Matrix.det_one) (fun _ => false) γ D A)
    (h₂ : ∀ v ∈ E.core, estimate (Reduction.bare G Y (Graph.symbols rank sym)) C
      (E.flag v) (fun _ => true) (γ' v) D A)

include hw h₁ h₂ in
lemma tableau_boundGLG (ss : SessionGLG A₁ Y sym Q)
    (he : ∀ X', revenueGLG (delivered D₀ e) r M X' Q 0 =
      grossGLG A₁ Y sym r M Q -
        (totalPrice D₀ e G A₁.origin - ∑ j, volume G A₁.origin (Y (sym j).val) * log (e.t j)) -
        localSum Q (fun v => effect (X' v) (E.flag v))) :
    grossGLG A₁ Y sym r M Q ≤ nominal G A₁.origin 0 Y (Graph.symbols rank sym) -
      narrow G A₁.origin Y sym + fixedPayGLG A₁ γ D + totalPrice D₀ e G A₁.origin +
      localSum Q (fun v => flagPay K (E.flag v) (γ' v) D) := by
  let w := Reduction.bare G Y (Graph.symbols rank sym)
  obtain ⟨X,hx⟩ := Graph.fixed e.L w
  choose Z hz using fun v => Graph.combo e.L w (E.flag v) (fun _ => true)
  have hh := uniform_trialGLG (delivered D₀ e) hx hz ss hw
  rw [he] at hh
  have hp := fixed_payGLG ss.hm (h₁.total (hx.combo _) e.multiples)
  have hq := variant_payGLG (Q:=Q) e hz h₂
  have hc := enlargement_costGLG (A₁:=A₁) e ss.hem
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
variable {γ' : FinPlace K → BlockIndex rank → ℝ}
variable [IsTotallyComplex K] [Nonempty J]
    (hw : WitnessedGLG (A₁:=A₁) M r E A₁.base)
    (ss : ∀ᶠ Q in atTop, SessionGLG A₁ Y sym Q)
    (h₁ : Model C (Cyclic.Shape.bare 1 Matrix.det_one) (fun _ => false) γ D)
    (h₂ : ∀ v, Model C (E.flag v) (fun _ => true) (γ' v) D)
    (hg : 0 ≤ w) (hc : (Fintype.card (Channel J rank):ℝ) ≤ exp w)
    {B : ℝ} (hp : ∀ {A} (e : Enlargement C (Reduction.bare G Y (Graph.symbols rank sym)) A),
      totalPrice D₀ e G A₁.origin ≤ B)

include hw ss h₁ h₂ hg hc hp in
theorem graph_metricGLG :
    ∀ᶠ Q in atTop, grossGLG A₁ Y sym r M Q ≤
      nominal G A₁.origin 0 Y (Graph.symbols rank sym) -
      narrow G A₁.origin Y sym + fixedPayGLG A₁ γ (D+1+w) + B +
      localSum Q (fun v => flagPay K (E.flag v) (γ' v) (D+1+w)) := by
  let s := Reduction.bare G Y (Graph.symbols rank sym)
  have hh : ∀ᶠ A in atTop, ∀ v ∈ E.core,
      estimate s C (E.flag v) (fun _ => true) (γ' v) (D+1+w) A :=
    (eventually_all_finset _).mpr fun v _ => (h₂ v).valid s hc hg
  obtain ⟨A,⟨e⟩,hu,hv⟩ := ((enlarge C s).and ((h₁.valid s hc hg).and hh)).exists
  filter_upwards [ss,gross_identityGLG (M:=M) (r:=r) D₀ e] with Q hQ he
  exact (tableau_boundGLG D₀ e hw hu hv hQ he).trans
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
variable {γ' : FinPlace K → BlockIndex rank → ℝ}
open OrderTriple.Sym OrderTriple.Short Cyclic Cyclic.Bridge Weighted OrderTriple.Mass
variable {s : Shape} {F : Flag} {j : ℕ}
def heightRowGLG (x : K) := (𝔼 σ : K →+* ℂ, log (Bridge.size .square σ (monic x)))/2

omit [IsGalois ℚ K] in
lemma height_rowGLG (E : EndowmentGLG K) :
    heightRowGLG E.z - wsum (fun v => Spectral.delta v (monic E.z)) = Bridge.ht .square E.y / 2 := by
  have he : E.y = E.y 0 • monic E.z := by
    ext i
    fin_cases i
    · simp [monic]
    exact E.normal.symm
  have h0 : monic E.z ≠ 0 := fun h => one_ne_zero (α:=K)
    (show (1:K) = 0 from congrFun h 0)
  conv => rhs; rw [he,ht_smul .square E.first h0]
  unfold heightRowGLG Bridge.ht
  ring

omit [IsGalois ℚ K] in
lemma pivot_deltaGLG (h : AcceptGLG E.cover E.y v (E.w v) (r v) (E.f v)) :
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
lemma charge_heightGLG (h : ∀ v, AcceptGLG E.cover E.y v (E.w v) (r v) (E.f v)) :
    ∀ᶠ Q in atTop, heightRowGLG E.z -
      localSum Q (fun v => chargeAt v 1 ((E.flag v).pivot (monic E.z))) = Bridge.ht .square E.y / 2 := by
  filter_upwards [sum_total (total_wsum (finite_delta (monic E.z)))] with Q hh
  simp only [fun v => pivot_deltaGLG (h v),hh,height_rowGLG]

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
variable {γ' : FinPlace K → BlockIndex rank → ℝ}
open OrderTriple.Sym OrderTriple.Short Cyclic Cyclic.Bridge Weighted OrderTriple.Mass
variable {s : Shape} {F : Flag} {j : ℕ}

def residualAtGLG (A₁ : TariffGLG E G rank) (Y : ℕ → Pattern T K α)
    (sym : J → Fin (n+1)) (v : FinPlace K) (M : Mosaic v.resPrime (tile G A₁.origin)) :=
  (station M).deposits Y (Graph.symbols rank sym) -
    packetCharges ((ground v).prism K) M (Graph.counts Y sym) +
    means ((ground v).prism K) M rank A₁.base (extraOrderGLG A₁) +
    totalIndex rank * (finrank ℚ K * (Energy.contactGLG E.cover v.resPrime/2) +
      residualBase M (ground v) A₁.base)

def markedGLG (E : EndowmentGLG K) (rank : H → ℕ) (v : FinPlace K) :=
  profileLog rank fun _ => Shape.square.penalty (E.flag v)

def flagErrorGLG (E : EndowmentGLG K) (rank : H → ℕ) (v : FinPlace K) :=
  (finrank ℚ K:ℝ) * unsigned rank (E.flag v)

omit [DecidableEq J] [LinearOrder H] in
lemma separate_costGLG (v : FinPlace K) (M : Mosaic v.resPrime (tile G A₁.origin))
    (hr : weightR (tile G A₁.origin) A₁.base = Energy.RGLG E.cover)
    (D : ℝ) :
    grossAtGLG A₁ Y sym r v M - flagPay K (E.flag v) (markedGLG E rank v) D =
      mainSize K rank * (r v + Energy.RGLG E.cover *
        chargeAt v 1 ((E.flag v).pivot (monic E.z))) +
      residualAtGLG A₁ Y sym v M - D * flagErrorGLG E rank v := by
  rw [grossAtGLG,monicIncome,hr,EndowmentGLG.principal,degree_real,markedGLG,flag_exact]
  have hw : (E.flag v).w = E.w v * lp v := rfl
  have he : Shape.square.penalty (E.flag v) = Shape.square.penalty (E.f v) := rfl
  rw [hw,he,mul_add (lp v),mul_div_cancel₀ _ (lp_pos v).ne']
  unfold mainSize residualAtGLG flagErrorGLG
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
variable {γ' : FinPlace K → BlockIndex rank → ℝ}
open OrderTriple.Sym OrderTriple.Short Cyclic Cyclic.Bridge Weighted OrderTriple.Mass
variable {s : Shape} {F : Flag} {j : ℕ}
variable [IsTotallyComplex K] [Nonempty J]
    (hw : WitnessedGLG (A₁:=A₁) M r E A₁.base)
    (ss : ∀ᶠ Q in atTop, SessionGLG A₁ Y sym Q)
    (hc : (Fintype.card (Channel J rank):ℝ) ≤ exp w)
    (hF : StableFrame C .square D)
    (hg : 0 ≤ w)
    (hr : weightR (tile G A₁.origin) A₁.base = Energy.RGLG E.cover)
    (hpay : ∀ v, AcceptGLG E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport)
def tracePriceGLG (A₁ : TariffGLG E G rank) :=
  (finrank ℚ K:ℝ) * ∑ h, A₁.discount h * totalLog (rank h)

def intervalPayGLG (A₁ : TariffGLG E G rank) :=
  ∑ i : BlockIndex rank, A₁.discount i.1 * assigned G A₁.orders i

def fullRateGLG (A₁ : TariffGLG E G rank) :=
  finrank ℚ K * ∑ i : BlockIndex rank, A₁.discount i.1

omit [IsGalois ℚ K] [IsTotallyComplex K] [Nonempty J] [LinearOrder H] in
lemma pure_exactGLG (A₁ : TariffGLG E G rank) (D : ℝ) :
    fixedPayGLG A₁ (profileLog rank (fun _ => naturalLog .square)) D =
      intervalPayGLG A₁ - tracePriceGLG A₁ + D * fullRateGLG A₁ := by
  rw [fixedPayGLG,intervalPayGLG,tracePriceGLG,fullRateGLG,← monotone_price rank
    (fun _ => naturalLog .square) A₁.discount]
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

def creditGLG (A₁ : TariffGLG E G rank) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1)) :=
  nominal G A₁.origin 0 Y (Graph.symbols rank sym) - narrow G A₁.origin Y sym + intervalPayGLG A₁

def pressureGLG (E : EndowmentGLG K) (r : FinPlace K → ℝ) :=
  wsum r - Energy.RGLG E.cover * (Bridge.ht .square E.y / 2)

def allowanceGLG (A₁ : TariffGLG E G rank) (Q : Finset Nat.Primes) :=
  fullRateGLG A₁ + localSum Q (flagErrorGLG E rank)

def quotaGLG (A₁ : TariffGLG E G rank) :=
  tracePriceGLG A₁ + mainSize K rank * (Energy.RGLG E.cover * heightRowGLG E.z)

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
variable {γ' : FinPlace K → BlockIndex rank → ℝ}
open OrderTriple.Sym OrderTriple.Short Cyclic Cyclic.Bridge Weighted OrderTriple.Mass
variable {s : Shape} {F : Flag} {j : ℕ}
variable [IsTotallyComplex K] [Nonempty J]
    (hw : WitnessedGLG (A₁:=A₁) M r E A₁.base)
    (ss : ∀ᶠ Q in atTop, SessionGLG A₁ Y sym Q)
    (hc : (Fintype.card (Channel J rank):ℝ) ≤ exp w)
    (hF : StableFrame C .square D)
    (hg : 0 ≤ w)
    (hr : weightR (tile G A₁.origin) A₁.base = Energy.RGLG E.cover)
    (hpay : ∀ v, AcceptGLG E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport)
def residueGLG (A₁ : TariffGLG E G rank) (Y : ℕ → Pattern T K α)
    (sym : J → Fin (n+1)) (M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin))
    (Q : Finset Nat.Primes) :=
  localSum Q (fun v => residualAtGLG A₁ Y sym v (M v))

omit [IsTotallyComplex K] [Nonempty J] [DecidableEq J] [LinearOrder H] in
include hr hpay hfin in
lemma differenceGLG (D : ℝ) :
    ∀ᶠ Q in atTop, grossGLG A₁ Y sym r M Q -
      localSum Q (fun v => flagPay K (E.flag v) (markedGLG E rank v) D) =
        mainSize K rank * (wsum r + Energy.RGLG E.cover * (heightRowGLG E.z - Bridge.ht .square E.y/2)) +
          residueGLG A₁ Y sym M Q - D * localSum Q (flagErrorGLG E rank) := by
  filter_upwards [charge_heightGLG hpay,sum_total (total_wsum hfin)] with Q hh hs
  rw [grossGLG,← local_sub]
  simp only [fun v => separate_costGLG (A₁:=A₁) (r:=r) (Y:=Y) (sym:=sym) v (M v) hr D,
    local_add,local_sub,local_mul,hs,residueGLG]
  rw [show heightRowGLG E.z - Bridge.ht .square E.y/2 =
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
variable {γ' : FinPlace K → BlockIndex rank → ℝ}
open OrderTriple.Sym OrderTriple.Short Cyclic Cyclic.Bridge Weighted OrderTriple.Mass
variable {s : Shape} {F : Flag} {j : ℕ}
variable [IsTotallyComplex K] [Nonempty J]
    (hw : WitnessedGLG (A₁:=A₁) M r E A₁.base)
    (ss : ∀ᶠ Q in atTop, SessionGLG A₁ Y sym Q)
    (hc : (Fintype.card (Channel J rank):ℝ) ≤ exp w)
    (hF : StableFrame C .square D)
    (hg : 0 ≤ w)
    (hr : weightR (tile G A₁.origin) A₁.base = Energy.RGLG E.cover)
    (hpay : ∀ v, AcceptGLG E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport)
variable {B : ℝ}
    (hp : ∀ {A} (e : Enlargement C (Reduction.bare G Y (Graph.symbols rank sym)) A),
      totalPrice D₀ e G A₁.origin ≤ quotaGLG A₁ + B)

include hw ss hc hF hg hr hpay hfin hp in
theorem metric_transferGLG :
    ∀ᶠ Q in atTop, mainSize K rank * pressureGLG E r ≤
      creditGLG A₁ Y sym - residueGLG A₁ Y sym M Q +
      B + (D+w+1+w) * allowanceGLG A₁ Q := by
  have hu : (Fintype.card (BlockIndex rank) : ℝ) ≤ exp w := by
    refine le_trans ?_ hc
    simp [Channel]
  have he := graph_metricGLG D₀ hw ss
    (hF.pure hu (Cyclic.Shape.bare 1 Matrix.det_one)) (fun v => hF.perturb hu (E.flag v)) hg hc hp
  filter_upwards [he,differenceGLG (M:=M) (Y:=Y) (sym:=sym) hr hpay hfin (D+w+1+w)] with Q hQ h₁
  rw [pure_exactGLG] at hQ
  unfold creditGLG allowanceGLG pressureGLG
  unfold quotaGLG at hQ
  unfold markedGLG at h₁
  linarith

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.Precision with distinct profile names.
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
-/
noncomputable section
namespace OrderTriple
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column

variable {E : Type} [Field E] [NumberField E] {k : Cover}

def ReadGLG (k : Cover) (y : Fin 2 → E) (v : FinPlace E) (w r : ℝ) : Prop :=
  ∃ A : Flag, 0 ≤ w ∧ A.pivot y ≠ 0 ∧
    VBound v.resPrime.val (v.embedding (A.slope y)) 0 ∧
    ∀ F : Jets.Fontaine v.resPrime, PayGLG F (v.embedding (A.slope y)) k w
      ((r + contactGLG k v.resPrime/2)/lp v + Shape.square.penalty A*w)

def QuoteGLG (k : Cover) (y : Fin 2 → E) (v : FinPlace E) (r : ℝ) : Prop :=
  ∃ w, ReadGLG k y v w (RGLG k*r-contactGLG k v.resPrime/2)

lemma free_readGLG (k : Cover) {y : Fin 2 → E} (hy : y 0 ≠ 0) :
    ∀ᶠ v : FinPlace E in cofinite, ReadGLG k y v 0 (RGLG k*0-contactGLG k v.resPrime/2) := by
  let A := Shape.bare !![1, 0; 0, 1] (by simp [Matrix.det_fin_two])
  filter_upwards [ae_jet (A.slope y)] with v hv
  refine ⟨A,le_rfl,?_,hv.val,fun F => ?_⟩
  · simpa [A,Shape.bare,Flag.pivot,Flag.β] using hy
  rw [sub_add_cancel,mul_zero,zero_div,mul_zero,add_zero]
  have h := two_seg F hv.val.coe (deriv_val F hv) le_rfl (le_refl 0)
  exact .iso (h _ _) (one_seg F hv.val.coe _ _ _) (by simp [amount,two,one])

lemma ae_freeGLG (k : Cover) {y : Fin 2 → E} (hy : y 0 ≠ 0) :
    ∀ᶠ v : FinPlace E in cofinite, QuoteGLG k y v 0 := by
  filter_upwards [free_readGLG k hy] with v hv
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
def NeededGLG (k : Cover) (K : Type) [Field K] [NumberField K] (ε : ℝ) :=
  ∀ (y : Fin 2 → K), y 0 ≠ 0 → (∀ t : ℚ, y 1 ≠ t*y 0) → Quadratic.ReadyGLG y →
    ∀ (f : FinPlace K → Flag) (w r : FinPlace K → ℝ) (T : ℝ),
      w.HasFiniteSupport → Total r T → (∀ v, AcceptGLG k y v (w v) (r v) (f v)) →
      BalancedGLG k f w → T ≤ RGLG k * (ht .square y/2) + archGLG k/2 + ε

def SufficesGLG (k : Cover) :=
  ∀ ε : ℝ, 0 < ε → ∀ d : ℕ, ∃ M : ℕ, M.Prime ∧
    ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] {ζ : K},
      IsPrimitiveRoot ζ M → Module.finrank ℚ K ≤ d*M → NeededGLG k K ε

def MarkBoundGLG (k : Cover) (K : Type) [Field K] [NumberField K] (ε : ℝ) :=
  ∀ (y : Fin 2 → K), y 0 ≠ 0 → (∀ t : ℚ, y 1 ≠ t*y 0) → Quadratic.ReadyGLG y →
    ∀ (g : FinPlace K → ℝ) (G : ℝ), Total g G →
      (∀ v, QuoteGLG k y v (g v)) → G ≤ ht .square y / 2 + (k.feeGLG+ε)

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
lemma mark_boundGLG (heps : 0 < ε) (h : NeededGLG k K (RGLG k*ε)) : MarkBoundGLG k K ε := by
  intro y hy hir hq' g G hg hq
  have he (v : FinPlace K) : ∃ w, ReadGLG k y v w (RGLG k*g v-contactGLG k v.resPrime/2) :=
    hq v
  have hh (v : FinPlace K) : ∃ w, ReadGLG k y v w (RGLG k*g v-contactGLG k v.resPrime/2) ∧
      (ReadGLG k y v 0 (RGLG k*g v-contactGLG k v.resPrime/2) → w = 0) := by
    by_cases h₀ : ReadGLG k y v 0 (RGLG k*g v-contactGLG k v.resPrime/2)
    · exact ⟨0,h₀,fun _ => rfl⟩
    exact ⟨_,(he v).choose_spec,fun h' => (h₀ h').elim⟩
  choose w hw hw₀ using hh
  have hf : w.HasFiniteSupport := by
    refine eventually_cofinite.mp ?_
    filter_upwards [hg.eventually,free_readGLG k hy] with v hv hz
    exact hw₀ v (by rwa [hv])
  let r := fun v => RGLG k*g v-contactGLG k v.resPrime/2
  have hr : Total r (RGLG k * G - CGLG k/2) := (hg.mul (RGLG k)).sub ((total_contactGLG K k).div 2)
  have hh' (v) : ∃ a, AcceptGLG k y v (w v) (r v) a := hw v
  choose f hf' using hh'
  have hR := mass_posGLG k
  have hb : RGLG k * G - CGLG k/2 ≤ RGLG k * (ht .square y/2) + archGLG k/2 + RGLG k*ε := by
    by_cases ha : BalancedGLG k f w
    · exact h y hy hir hq' f w r _ hf hr hf' ha
    exact (unbalancedGLG hy hir hf hr hf' ha).trans (le_add_of_nonneg_right (by positivity))
  rw [← OrderTriple.fee_eqGLG,← add_assoc,← sub_le_iff_le_add,← sub_le_iff_le_add',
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
lemma MarkBoundGLG.sum (h : MarkBoundGLG k K ε)
    {y : ι → Fin 2 → K} (hy : ∀ i, y i 0 ≠ 0 ∧ ∀ t : ℚ, y i 1 ≠ t*y i 0)
    (hw : ∀ i, Quadratic.ReadyGLG (y i))
    {b : FinPlace K → ℝ} {B : ℝ} (hb : Total b B)
    (hh : ∀ v, ∃ d : ι → ℝ, (∀ i, QuoteGLG k (y i) v (d i)) ∧ b v ≤ ∑ i, d i) :
    B ≤ ∑ i, (ht .square (y i)/2 + (k.feeGLG+ε)) := by
  classical
  have h₁ (v : FinPlace K) : ∃ d : ι → ℝ, (∀ i, QuoteGLG k (y i) v (d i)) ∧ b v ≤ ∑ i, d i ∧
      (b v = 0 → (∀ i, QuoteGLG k (y i) v 0) → d = 0) := by
    by_cases hv : b v = 0 ∧ ∀ i, QuoteGLG k (y i) v 0
    · exact ⟨0,hv.2,by simp [hv.1],by simp⟩
    obtain ⟨d,hd,he⟩ := hh v
    exact ⟨d,hd,he,fun hv₁ hv₂ => (hv ⟨hv₁,hv₂⟩).elim⟩
  choose d hd hsum hout using h₁
  have hzero (i) : ∀ᶠ v in cofinite, d v i = 0 := by
    filter_upwards [hb.eventually,eventually_all.mpr (fun j => ae_freeGLG k (hy j).1)] with v hv hu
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
lemma realizationGLG {S : Set Qbar} (h : S.Finite) (H : SufficesGLG k) (he : 0 < ε) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K) (f : K →+* Qbar),
      S ⊆ Set.range f ∧ (IsTotallyComplex K → MarkBoundGLG k K ε) := by
  have := h.to_subtype
  let P := FiniteGaloisIntermediateField.adjoin ℚ S
  let F := P.toIntermediateField
  have hF : IsGalois ℚ F := P.isGalois
  have hD : FiniteDimensional ℚ F := P.finiteDimensional
  obtain ⟨M,hM,hH⟩ := H (RGLG k*ε) (mul_pos (mass_posGLG k) he) (finrank ℚ F)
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
  exact mark_boundGLG he (hH heζ ((F.finrank_sup_le L).trans (Nat.mul_le_mul_left _ hd)))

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

def GoalGLG (k : Cover) (K : Type) [Field K] [NumberField K] (ε : ℝ) :=
  ∀ E : EndowmentGLG K, E.cover = k → ∀ r : FinPlace K → ℝ,
    (∀ v, AcceptGLG E.cover E.y v (E.w v) (r v) (E.f v)) → r.HasFiniteSupport →
    2 * pressureGLG E r ≤ archGLG E.cover + ε

lemma neededGLG (h : GoalGLG k K ε) (he : 0 < ε) : NeededGLG k K ε := by
  intro y h₀ hir hq f w r T hw hr hv hb
  let E : EndowmentGLG K := ⟨k,y,h₀,hir,hq,f,w,fun v => (hv v).1,hw,hb⟩
  have hh := h E rfl r hv (eventually_cofinite.mp hr.eventually)
  change 2 * (wsum r - RGLG k * (ht .square y / 2)) ≤ archGLG k + ε at hh
  linarith only [hr.eq,he,hh]

end OrderTriple.Completion
end
