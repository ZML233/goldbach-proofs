import Conjectures.Goldbach.FctBalanced.Balance

/-
SPDX-License-Identifier: Apache-2.0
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
    {E : EndowmentGP K} {A₁ : TariffGP E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
variable [IsGalois ℚ K]
open OrderTriple.Mass
variable (ho : Organized R E.z Y sym A₁.orders)
    (hpay : ∀ v, AcceptGP E.cover E.y v (E.w v) (r v) (E.f v))
    (hs : DepictsGP (tile G A₁.origin) A₁.base E.cover)
open Relief Module
variable [IsTotallyComplex K] [Nonempty J] {Q : Finset Nat.Primes}
    {M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin)}
    {X : Tensor.RowData K (Channel J rank)} {X' : FinPlace K → Tensor.RowData K (Channel J rank)}
    (hx : Graph.Fixed R (Reduction.bare G Y (Graph.symbols rank sym)) X)
    (hy : ∀ v, Combo R (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v) (fun _ => true) (X' v))
variable (ss : SessionGP A₁ Y sym Q)
    (ha : ∀ v, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ a in atTop, ∀ {U d}, Tiers a U d →
        Bid (station (M v)) Y sym R U d (E.flag v)
          (scoreGP ho (M v) r + pivotFee G A₁.orders d - ε))

local instance : Costs := Cone.costs
include hx hy ss in
lemma gross_boundGP (ht : Tiers w U d) (hw : 1 ≤ w) (hd : ∀ i, 2*|A₁.discount i| ≤ w)
    (hwt : ∀ v ∈ places K Q, ∀ i : BlockIndex rank, 2*|Short.flagWeight (E.flag v) i.2| ≤ w)
    (hbids : ∀ v ∈ places K Q, Bid (station (M v)) Y sym R U d (E.flag v)
      (scoreGP ho (M v) r + pivotFee G A₁.orders d - ε)) :
    revenueGP ho r M X' Q ε ≤ Graph.saving G A₁.orders X A₁.discount 0 +
      nominal G A₁.origin 0 Y (Graph.symbols rank sym) := by
  obtain ⟨Z,hb⟩ := ht.basis R (Reduction.bare G Y (Graph.symbols rank sym))
  have hz (v : FinPlace K) : ∃ W, v ∈ places K Q →
      Variant R U d (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v) W := by
    by_cases hv : v ∈ places K Q
    · obtain ⟨W,hh⟩ := ht.variant R (Reduction.bare G Y (Graph.symbols rank sym)) (hwt v hv)
      exact ⟨W,fun _ => hh⟩
    exact ⟨X,fun h => (hv h).elim⟩
  choose Z' hv using hz
  have hh := graph_balanceGP (banks:=fun v => station (M v))
    (t₀:=fun v => scoreGP ho (M v) r + pivotFee G A₁.orders d - ε)
    Degree.segreTheory hb ho ht hd ss.hm hv ss.hbal hw ss.hS ss.hem ss.hdr hwt hbids
  rw [revenue_eqGP ho hy hb hv]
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
    {E : EndowmentGP K} {A₁ : TariffGP E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
variable [IsGalois ℚ K]
open OrderTriple.Mass
variable (ho : Organized R E.z Y sym A₁.orders)
    (hpay : ∀ v, AcceptGP E.cover E.y v (E.w v) (r v) (E.f v))
    (hs : DepictsGP (tile G A₁.origin) A₁.base E.cover)
open Relief Module
variable [IsTotallyComplex K] [Nonempty J] {Q : Finset Nat.Primes}
    {M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin)}
    {X : Tensor.RowData K (Channel J rank)} {X' : FinPlace K → Tensor.RowData K (Channel J rank)}
    (hx : Graph.Fixed R (Reduction.bare G Y (Graph.symbols rank sym)) X)
    (hy : ∀ v, Combo R (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v) (fun _ => true) (X' v))
variable (ss : SessionGP A₁ Y sym Q)
    (ha : ∀ v, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ a in atTop, ∀ {U d}, Tiers a U d →
        Bid (station (M v)) Y sym R U d (E.flag v)
          (scoreGP ho (M v) r + pivotFee G A₁.orders d - ε))

include hx hy ss ha in
lemma trial_limitGP :
    revenueGP ho r M X' Q 0 ≤ Graph.saving G A₁.orders X A₁.discount 0 +
      nominal G A₁.origin 0 Y (Graph.symbols rank sym) := by
  refine le_of_tendsto (revenue_contGP ho |>.continuousWithinAt (x:=0) (s:=Set.Ioi 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hh : ∀ᶠ w in atTop, ∀ v ∈ places K Q, ∀ {U d}, Tiers w U d →
      Bid (station (M v)) Y sym R U d (E.flag v)
        (scoreGP ho (M v) r + pivotFee G A₁.orders d - ε) :=
    (eventually_all_finset _).mpr fun v _ => ha v ε hε
  have hd : ∀ᶠ w in atTop, ∀ i, 2*|A₁.discount i| ≤ w :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  have hw : ∀ᶠ w in atTop, ∀ v ∈ places K Q, ∀ i : BlockIndex rank,
      2*|Short.flagWeight (E.flag v) i.2| ≤ w :=
    (eventually_all_finset _).mpr fun _ _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨w,hb,h₁,h₂,h₃⟩ := (hh.and (hd.and (hw.and (eventually_ge_atTop 1)))).exists
  obtain ⟨U,d,ht⟩ := tiers H (lt_of_lt_of_le zero_lt_one h₃)
  exact gross_boundGP ho hx hy ss ht h₃ h₁ h₂ (fun v hv => hb v hv ht)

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
    {E : EndowmentGP K} {A₁ : TariffGP E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
variable [IsGalois ℚ K]
open OrderTriple.Mass
variable (ho : Organized R E.z Y sym A₁.orders)
    (hpay : ∀ v, AcceptGP E.cover E.y v (E.w v) (r v) (E.f v))
    (hs : DepictsGP (tile G A₁.origin) A₁.base E.cover)
open Relief Module
variable [IsTotallyComplex K] [Nonempty J] {Q : Finset Nat.Primes}
    {M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin)}
    {X : Tensor.RowData K (Channel J rank)} {X' : FinPlace K → Tensor.RowData K (Channel J rank)}
    (hx : Graph.Fixed R (Reduction.bare G Y (Graph.symbols rank sym)) X)
    (hy : ∀ v, Combo R (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v) (fun _ => true) (X' v))
def WitnessedGP (M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin))
    (r : FinPlace K → ℝ) (E : EndowmentGP K) (q : α → ℕ) :=
  ∃ x : Fin 2 → 𝓞 K, x 0 ≠ 0 ∧ (x 0:K)*E.z = x 1 ∧ ∀ v, SelectedGP E r q x v (M v)

omit [Fintype H] [LinearOrder H] [IsTotallyComplex K] [Nonempty J] in
include hpay hs in
lemma witnessesGP :
    ∃ M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin),
      WitnessedGP (A₁:=A₁) M r E A₁.base := by
  obtain ⟨x,h₀,he⟩ := E.lift_point
  choose M hm using fun v => select_portfolioGP hpay hs
    (mosaic_tiles G A₁.origin v).some.separate h₀ he v
  exact ⟨M,x,h₀,he,hm⟩

include hx hy in
lemma uniform_trialGP (ss : SessionGP A₁ Y sym Q)
    (hw : WitnessedGP (A₁:=A₁) M r E A₁.base) :
    revenueGP ho r M X' Q 0 ≤ Graph.saving G A₁.orders X A₁.discount 0 +
      nominal G A₁.origin 0 Y (Graph.symbols rank sym) := by
  obtain ⟨x,h₀,he,hm⟩ := hw
  refine trial_limitGP ho hx hy ss ?_
  intro v ε hε
  have late := chosen_ordersGP (q:=A₁.base) (O:=extraOrderGP A₁) ho symbol_limit h₀ he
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
    {E : EndowmentGP K} {A₁ : TariffGP E G rank} {R : Forms K J rank}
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
lemma variant_payGP
    (hy : ∀ v, Combo e.L (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v)
      (fun _ => true) (X' v))
    (hm : ∀ v ∈ E.core, estimate (Reduction.bare G Y (Graph.symbols rank sym)) C
      (E.flag v) (fun _ => true) (γ' v) D A) :
    localSum Q (fun v => effect (X' v) (E.flag v)) ≤
      localSum Q (fun v => flagPay K (E.flag v) (γ' v) D) := by
  refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ v.place.weight_pos.le
  by_cases hv : v ∈ E.core
  · exact flag_bound _ _ (estimate.total (hm v hv) (hy v) e.multiples)
  exact (flag_voidGP v (X' v) (E.core_includes v hv)).le

variable [IsTotallyComplex K] [Nonempty J]
    (hw : WitnessedGP (A₁:=A₁) M r E A₁.base)
    (h₁ : estimate (Reduction.bare G Y (Graph.symbols rank sym)) C
      (Cyclic.Shape.bare 1 Matrix.det_one) (fun _ => false) γ D A)
    (h₂ : ∀ v ∈ E.core, estimate (Reduction.bare G Y (Graph.symbols rank sym)) C
      (E.flag v) (fun _ => true) (γ' v) D A)

include hw h₁ h₂ in
lemma tableau_boundGP (ss : SessionGP A₁ Y sym Q)
    (he : ∀ X', revenueGP (delivered D₀ e) r M X' Q 0 =
      grossGP A₁ Y sym r M Q -
        (totalPrice D₀ e G A₁.origin - ∑ j, volume G A₁.origin (Y (sym j).val) * log (e.t j)) -
        localSum Q (fun v => effect (X' v) (E.flag v))) :
    grossGP A₁ Y sym r M Q ≤ nominal G A₁.origin 0 Y (Graph.symbols rank sym) -
      narrow G A₁.origin Y sym + fixedPayGP A₁ γ D + totalPrice D₀ e G A₁.origin +
      localSum Q (fun v => flagPay K (E.flag v) (γ' v) D) := by
  let w := Reduction.bare G Y (Graph.symbols rank sym)
  obtain ⟨X,hx⟩ := Graph.fixed e.L w
  choose Z hz using fun v => Graph.combo e.L w (E.flag v) (fun _ => true)
  have hh := uniform_trialGP (delivered D₀ e) hx hz ss hw
  rw [he] at hh
  have hp := fixed_payGP ss.hm (h₁.total (hx.combo _) e.multiples)
  have hq := variant_payGP (Q:=Q) e hz h₂
  have hc := enlargement_costGP (A₁:=A₁) e ss.hem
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
    {E : EndowmentGP K} {A₁ : TariffGP E G rank} {R : Forms K J rank}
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
    (hw : WitnessedGP (A₁:=A₁) M r E A₁.base)
    (ss : ∀ᶠ Q in atTop, SessionGP A₁ Y sym Q)
    (h₁ : Model C (Cyclic.Shape.bare 1 Matrix.det_one) (fun _ => false) γ D)
    (h₂ : ∀ v, Model C (E.flag v) (fun _ => true) (γ' v) D)
    (hg : 0 ≤ w) (hc : (Fintype.card (Channel J rank):ℝ) ≤ exp w)
    {B : ℝ} (hp : ∀ {A} (e : Enlargement C (Reduction.bare G Y (Graph.symbols rank sym)) A),
      totalPrice D₀ e G A₁.origin ≤ B)

include hw ss h₁ h₂ hg hc hp in
theorem graph_metricGP :
    ∀ᶠ Q in atTop, grossGP A₁ Y sym r M Q ≤
      nominal G A₁.origin 0 Y (Graph.symbols rank sym) -
      narrow G A₁.origin Y sym + fixedPayGP A₁ γ (D+1+w) + B +
      localSum Q (fun v => flagPay K (E.flag v) (γ' v) (D+1+w)) := by
  let s := Reduction.bare G Y (Graph.symbols rank sym)
  have hh : ∀ᶠ A in atTop, ∀ v ∈ E.core,
      estimate s C (E.flag v) (fun _ => true) (γ' v) (D+1+w) A :=
    (eventually_all_finset _).mpr fun v _ => (h₂ v).valid s hc hg
  obtain ⟨A,⟨e⟩,hu,hv⟩ := ((enlarge C s).and ((h₁.valid s hc hg).and hh)).exists
  filter_upwards [ss,gross_identityGP (M:=M) (r:=r) D₀ e] with Q hQ he
  exact (tableau_boundGP D₀ e hw hu hv hQ he).trans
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
    {E : EndowmentGP K} {A₁ : TariffGP E G rank} {R : Forms K J rank}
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
def heightRowGP (x : K) := (𝔼 σ : K →+* ℂ, log (Bridge.size .square σ (monic x)))/2

omit [IsGalois ℚ K] in
lemma height_rowGP (E : EndowmentGP K) :
    heightRowGP E.z - wsum (fun v => Spectral.delta v (monic E.z)) = Bridge.ht .square E.y / 2 := by
  have he : E.y = E.y 0 • monic E.z := by
    ext i
    fin_cases i
    · simp [monic]
    exact E.normal.symm
  have h0 : monic E.z ≠ 0 := fun h => one_ne_zero (α:=K)
    (show (1:K) = 0 from congrFun h 0)
  conv => rhs; rw [he,ht_smul .square E.first h0]
  unfold heightRowGP Bridge.ht
  ring

omit [IsGalois ℚ K] in
lemma pivot_deltaGP (h : AcceptGP E.cover E.y v (E.w v) (r v) (E.f v)) :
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
lemma charge_heightGP (h : ∀ v, AcceptGP E.cover E.y v (E.w v) (r v) (E.f v)) :
    ∀ᶠ Q in atTop, heightRowGP E.z -
      localSum Q (fun v => chargeAt v 1 ((E.flag v).pivot (monic E.z))) = Bridge.ht .square E.y / 2 := by
  filter_upwards [sum_total (total_wsum (finite_delta (monic E.z)))] with Q hh
  simp only [fun v => pivot_deltaGP (h v),hh,height_rowGP]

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
    {E : EndowmentGP K} {A₁ : TariffGP E G rank} {R : Forms K J rank}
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

def residualAtGP (A₁ : TariffGP E G rank) (Y : ℕ → Pattern T K α)
    (sym : J → Fin (n+1)) (v : FinPlace K) (M : Mosaic v.resPrime (tile G A₁.origin)) :=
  (station M).deposits Y (Graph.symbols rank sym) -
    packetCharges ((ground v).prism K) M (Graph.counts Y sym) +
    means ((ground v).prism K) M rank A₁.base (extraOrderGP A₁) +
    totalIndex rank * (finrank ℚ K * (Energy.contactGP E.cover v.resPrime/2) +
      residualBase M (ground v) A₁.base)

def markedGP (E : EndowmentGP K) (rank : H → ℕ) (v : FinPlace K) :=
  profileLog rank fun _ => Shape.square.penalty (E.flag v)

def flagErrorGP (E : EndowmentGP K) (rank : H → ℕ) (v : FinPlace K) :=
  (finrank ℚ K:ℝ) * unsigned rank (E.flag v)

omit [DecidableEq J] [LinearOrder H] in
lemma separate_costGP (v : FinPlace K) (M : Mosaic v.resPrime (tile G A₁.origin))
    (hr : weightR (tile G A₁.origin) A₁.base = Energy.RGP E.cover)
    (D : ℝ) :
    grossAtGP A₁ Y sym r v M - flagPay K (E.flag v) (markedGP E rank v) D =
      mainSize K rank * (r v + Energy.RGP E.cover *
        chargeAt v 1 ((E.flag v).pivot (monic E.z))) +
      residualAtGP A₁ Y sym v M - D * flagErrorGP E rank v := by
  rw [grossAtGP,monicIncome,hr,EndowmentGP.principal,degree_real,markedGP,flag_exact]
  have hw : (E.flag v).w = E.w v * lp v := rfl
  have he : Shape.square.penalty (E.flag v) = Shape.square.penalty (E.f v) := rfl
  rw [hw,he,mul_add (lp v),mul_div_cancel₀ _ (lp_pos v).ne']
  unfold mainSize residualAtGP flagErrorGP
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
    {E : EndowmentGP K} {A₁ : TariffGP E G rank} {R : Forms K J rank}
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
    (hw : WitnessedGP (A₁:=A₁) M r E A₁.base)
    (ss : ∀ᶠ Q in atTop, SessionGP A₁ Y sym Q)
    (hc : (Fintype.card (Channel J rank):ℝ) ≤ exp w)
    (hF : StableFrame C .square D)
    (hg : 0 ≤ w)
    (hr : weightR (tile G A₁.origin) A₁.base = Energy.RGP E.cover)
    (hpay : ∀ v, AcceptGP E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport)
def tracePriceGP (A₁ : TariffGP E G rank) :=
  (finrank ℚ K:ℝ) * ∑ h, A₁.discount h * totalLog (rank h)

def intervalPayGP (A₁ : TariffGP E G rank) :=
  ∑ i : BlockIndex rank, A₁.discount i.1 * assigned G A₁.orders i

def fullRateGP (A₁ : TariffGP E G rank) :=
  finrank ℚ K * ∑ i : BlockIndex rank, A₁.discount i.1

omit [IsGalois ℚ K] [IsTotallyComplex K] [Nonempty J] [LinearOrder H] in
lemma pure_exactGP (A₁ : TariffGP E G rank) (D : ℝ) :
    fixedPayGP A₁ (profileLog rank (fun _ => naturalLog .square)) D =
      intervalPayGP A₁ - tracePriceGP A₁ + D * fullRateGP A₁ := by
  rw [fixedPayGP,intervalPayGP,tracePriceGP,fullRateGP,← monotone_price rank
    (fun _ => naturalLog .square) A₁.discount]
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

def creditGP (A₁ : TariffGP E G rank) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1)) :=
  nominal G A₁.origin 0 Y (Graph.symbols rank sym) - narrow G A₁.origin Y sym + intervalPayGP A₁

def pressureGP (E : EndowmentGP K) (r : FinPlace K → ℝ) :=
  wsum r - Energy.RGP E.cover * (Bridge.ht .square E.y / 2)

def allowanceGP (A₁ : TariffGP E G rank) (Q : Finset Nat.Primes) :=
  fullRateGP A₁ + localSum Q (flagErrorGP E rank)

def quotaGP (A₁ : TariffGP E G rank) :=
  tracePriceGP A₁ + mainSize K rank * (Energy.RGP E.cover * heightRowGP E.z)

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
    {E : EndowmentGP K} {A₁ : TariffGP E G rank} {R : Forms K J rank}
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
    (hw : WitnessedGP (A₁:=A₁) M r E A₁.base)
    (ss : ∀ᶠ Q in atTop, SessionGP A₁ Y sym Q)
    (hc : (Fintype.card (Channel J rank):ℝ) ≤ exp w)
    (hF : StableFrame C .square D)
    (hg : 0 ≤ w)
    (hr : weightR (tile G A₁.origin) A₁.base = Energy.RGP E.cover)
    (hpay : ∀ v, AcceptGP E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport)
def residueGP (A₁ : TariffGP E G rank) (Y : ℕ → Pattern T K α)
    (sym : J → Fin (n+1)) (M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin))
    (Q : Finset Nat.Primes) :=
  localSum Q (fun v => residualAtGP A₁ Y sym v (M v))

omit [IsTotallyComplex K] [Nonempty J] [DecidableEq J] [LinearOrder H] in
include hr hpay hfin in
lemma differenceGP (D : ℝ) :
    ∀ᶠ Q in atTop, grossGP A₁ Y sym r M Q -
      localSum Q (fun v => flagPay K (E.flag v) (markedGP E rank v) D) =
        mainSize K rank * (wsum r + Energy.RGP E.cover * (heightRowGP E.z - Bridge.ht .square E.y/2)) +
          residueGP A₁ Y sym M Q - D * localSum Q (flagErrorGP E rank) := by
  filter_upwards [charge_heightGP hpay,sum_total (total_wsum hfin)] with Q hh hs
  rw [grossGP,← local_sub]
  simp only [fun v => separate_costGP (A₁:=A₁) (r:=r) (Y:=Y) (sym:=sym) v (M v) hr D,
    local_add,local_sub,local_mul,hs,residueGP]
  rw [show heightRowGP E.z - Bridge.ht .square E.y/2 =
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
    {E : EndowmentGP K} {A₁ : TariffGP E G rank} {R : Forms K J rank}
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
    (hw : WitnessedGP (A₁:=A₁) M r E A₁.base)
    (ss : ∀ᶠ Q in atTop, SessionGP A₁ Y sym Q)
    (hc : (Fintype.card (Channel J rank):ℝ) ≤ exp w)
    (hF : StableFrame C .square D)
    (hg : 0 ≤ w)
    (hr : weightR (tile G A₁.origin) A₁.base = Energy.RGP E.cover)
    (hpay : ∀ v, AcceptGP E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport)
variable {B : ℝ}
    (hp : ∀ {A} (e : Enlargement C (Reduction.bare G Y (Graph.symbols rank sym)) A),
      totalPrice D₀ e G A₁.origin ≤ quotaGP A₁ + B)

include hw ss hc hF hg hr hpay hfin hp in
theorem metric_transferGP :
    ∀ᶠ Q in atTop, mainSize K rank * pressureGP E r ≤
      creditGP A₁ Y sym - residueGP A₁ Y sym M Q +
      B + (D+w+1+w) * allowanceGP A₁ Q := by
  have hu : (Fintype.card (BlockIndex rank) : ℝ) ≤ exp w := by
    refine le_trans ?_ hc
    simp [Channel]
  have he := graph_metricGP D₀ hw ss
    (hF.pure hu (Cyclic.Shape.bare 1 Matrix.det_one)) (fun v => hF.perturb hu (E.flag v)) hg hc hp
  filter_upwards [he,differenceGP (M:=M) (Y:=Y) (sym:=sym) hr hpay hfin (D+w+1+w)] with Q hQ h₁
  rw [pure_exactGP] at hQ
  unfold creditGP allowanceGP pressureGP
  unfold quotaGP at hQ
  unfold markedGP at h₁
  linarith

end OrderTriple.Press
end
