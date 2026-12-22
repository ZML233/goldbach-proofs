import Mathlib
import Conjectures.Erdos.P436.C23Sieve

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- Chowla.Lift.Spread
/-! # Spreading the seeds after two sets of symmetric edge deletions -/

noncomputable section

namespace Chowla.Lift

open Finset Chowla.Clusters Chowla.Paths
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α] {P : Finset ℕ} {X : α → ℝ}
  {Y Q σ t d β C e ε : ℝ} {E : Edges α} {S U W : Finset α} {V : ℕ → Finset α}

theorem spread_labels (h : Positions E X P Y Q) (hsym : Balanced E) (hP : 0 < P.card)
    (hd : Design (1/Y) (kernel Y P E) U W V t d σ β)
    (hmaj : Majorant (1/Y) C ε (kernel Y P E))
    (hS : S ⊆ U) (hSm : σ * Y ≤ S.card)
    (Ds Dw : Finset (Arc α)) (B : Finset α) (he : ε ≤ e) (hσ : C*σ ≤ t/2)
    (hs : 2 * (Ds.card : ℝ) < (β / 4) * (Y * (P.card : ℝ)^2))
    (hw : 2 * (Dw.card : ℝ) ≤ e * (Y * (P.card : ℝ)^2))
    (hb : 2 * (B.card : ℝ) ≤ e * Y) :
    ∃ (H : Edges α) (Z : Finset α), H ≤ remove E Dw ∧ Balanced H ∧ Z ⊆ V 4 ∧
      (∀ x ∈ Z, x ∉ B) ∧ (∀ ⦃x y p q⦄, (p,q) ∈ H x y → x ∈ Z ∧ y ∈ Z) ∧
      countEdges E univ univ - countEdges H univ univ ≤
        (2 + 20*(2/d)^6) * e * (Y * (P.card : ℝ)^2) ∧
      ∀ x ∈ Z, ∃ y, Paths.Reaches (kernel Y P (remove E Ds)) S 4 y ∧
        Paths.Reaches (kernel Y P (remove E Dw)) {y} 6 x := by
  have hY := h.ypos
  have hN : 0 < Y * (P.card : ℝ)^2 := by positivity
  have bs := (h.sub (remove_le E Ds)).bounds (hsym.remove Ds) hP
  have bw := (h.sub (remove_le E Dw)).bounds (hsym.remove Dw) hP
  have hsl := (remove_edges hY hP E Ds).trans_lt ((div_lt_iff₀ hN).mpr hs)
  have hwl := (remove_edges hY hP E Dw).trans ((div_le_iff₀ hN).mpr hw)
  obtain ⟨R,_,hR,hr⟩ := hd.spread hmaj h.mass_bound bs bw
    (kernel_mono hY.le (remove_le _ _) P) (kernel_mono hY.le (remove_le _ _) P)
    hsl hwl he hσ hS ((mass_ge hY).mpr hSm)
  let Z := V 4 \ (R ∪ B)
  let H := induced (remove E Dw) (univ \ (R ∪ B))
  refine ⟨H,Z,induced_le _ _,(hsym.remove Dw).induced _,sdiff_subset,?_,?_,?_,?_⟩
  · intro x hx hxB
    exact (mem_sdiff.mp hx).2 (mem_union_right _ hxB)
  · intro x y p q hp
    obtain ⟨hx,hy,hpq⟩ := mem_induced.mp hp
    have he' := ((mem_remove.mp hpq).1)
    have hv := hd.support x y ((kernel_pos hY hP).mpr ⟨_,he'⟩)
    exact ⟨mem_sdiff.mpr ⟨hv.1,(mem_sdiff.mp hx).2⟩,mem_sdiff.mpr ⟨hv.2,(mem_sdiff.mp hy).2⟩⟩
  · have hB : 2 * mass (1/Y) B ≤ e := by
      rw [mass,one_div,inv_mul_eq_div,← mul_div_assoc,div_le_iff₀ hY]
      exact hb
    have hsum : mass (1/Y) (R ∪ B) ≤ mass (1/Y) R + mass (1/Y) B := by
      unfold mass
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_union_le R B) (by positivity)
    have hcut := survivor_edges_loss bw (R ∪ B)
    rw [survivors, ← kernel_induced] at hcut
    have hcost : edges (1/Y) (kernel Y P E) univ univ -
        edges (1/Y) (kernel Y P H) univ univ ≤ (2 + 20*(2/d)^6) * e := by
      unfold H
      linarith only [hB,hsum,hR,hcut,hwl]
    rwa [kernel_edges hY, kernel_edges hY, ← sub_div,div_le_iff₀ hN] at hcost
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  exact hr x (mem_sdiff.mpr ⟨hx,fun h => hn (mem_union_left _ h)⟩)

end
end Chowla.Lift
end

-- Chowla.Lift.Density
/-! # Polynomial dependence on the density of the prescribed graph -/

noncomputable section

namespace Chowla.Lift

open Filter Chowla.Paths Chowla.PrimeTwist.Spectrum
noncomputable section

/-- The universal choices are deliberately small. -/
def densityGap : ℝ := 1 / 10^12

def cutFraction : ℝ := 1 / (1000 * arithmeticConst)

def cutoff (δ : ℝ) := testCut arithmeticConst cutFraction (δ/8) 0

def degree (δ : ℝ) := (floorDeg arithmeticConst (δ/8) (cutoff δ) / 2) / 2

theorem arith_ge : 1 ≤ arithmeticConst := by unfold arithmeticConst; norm_num
theorem cut_pos : 0 < cutFraction := by
  have := arithmeticConst_pos
  unfold cutFraction
  positivity

theorem cut_small : 192 * cutFraction ≤ 1 ∧ 4 * arithmeticConst * cutFraction ≤ 1 := by
  unfold cutFraction arithmeticConst
  norm_num

variable {δ : ℝ}

theorem cutoff_bounds (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    0 < cutoff δ ∧ arithmeticConst * cutoff δ ≤ (side arithmeticConst (δ/8) / 2) / 2 :=
  testCut_small arith_ge (by positivity) (by linarith) cut_pos cut_small.2 le_rfl

theorem degree_le_one (hδ : 0 < δ) (hδ' : δ ≤ 1) : degree δ ≤ 1 := by
  have hs := side_le_one arith_ge (by positivity : 0 < δ/8) (by linarith)
  unfold degree
  linarith [show floorDeg arithmeticConst (δ/8) (cutoff δ) ≤ side arithmeticConst (δ/8)
    from min_le_left _ _]

theorem degree_lower : ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    c * δ^256 ≤ degree δ := by
  obtain ⟨A,hA,h⟩ := testCut_range arithmeticConst_pos cut_pos
  obtain ⟨c,hc,hc'⟩ := ((bound_floorDeg hA 29 arithmeticConst_pos).div
    (by norm_num : (0:ℝ) < 2)).div (by norm_num : (0:ℝ) < 2)
  refine ⟨c/8^256,by positivity,?_⟩
  intro δ hδ hδ'
  rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
  exact hc' (δ/8) _ (h _ 0 (by positivity) (by linarith) le_rfl (by linarith))

theorem eventually_degree :
    ∀ᶠ N : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → N^(-densityGap) ≤ δ →
      N^(-(1:ℝ)/10) ≤ degree δ := by
  obtain ⟨A,hA,h⟩ := testCut_range arithmeticConst_pos cut_pos
  have hp := ((bound_floorDeg hA 29 arithmeticConst_pos).div
    (by norm_num : (0:ℝ) < 2)).div (by norm_num : (0:ℝ) < 2)
  have hg : densityGap * ((24 + 8 * 29 : ℕ) : ℝ) < 1/10 := by
    unfold densityGap; norm_num
  filter_upwards [hp.absorb hg] with N hN
  intro δ hδ hδ' hlo
  have hh := hN (δ/8) (cutoff δ)
    (h _ 0 (by positivity) (by linarith) le_rfl (by linarith)) (by linarith)
  simpa only [neg_div,degree] using hh

end
end Chowla.Lift
end

-- Chowla.Lift.Polynomial
/-! # One common polynomial loss for all three conclusions -/

noncomputable section

namespace Chowla.Lift

noncomputable section

variable {k : ℕ} {δ K Y Q H t : ℝ}

theorem density_retained (hk : 0 < k) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      0 < degree δ ∧ δ^1024 ≤ K * retained k (degree δ) := by
  obtain ⟨c,hc,h⟩ := degree_lower
  have hr := residueCost_pos hk
  refine ⟨(2*residueCost k)^2 / c^4,by positivity,?_⟩
  intro δ hδ hu
  have hd := h δ hδ hu
  refine ⟨(by positivity : 0 < c*δ^256).trans_le hd,?_⟩
  rw [retained_eq, div_mul_div_comm, mul_comm (c^4),mul_div_mul_left _ _ (by positivity),
    le_div_iff₀ (by positivity)]
  rw [show δ^1024 * c^4 = (c * δ^256)^4 by
    rw [mul_pow,← pow_mul, mul_comm]]
  exact pow_le_pow_left₀ (by positivity) hd 4

def polynomialCost (k : ℕ) (K : ℝ) :=
  (2 * cost k)^5 * (1 + (1 + 2*locationCost*K) * 4^k)

theorem density_costs (hk : 0 < k) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hK : 0 < K) (ht : 0 < t) (ht' : t ≤ 1)
    (h : δ^1024 ≤ K * retained k t) :
    maxDen k t ≤ K/δ^1024 ∧ errorBound k t ≤ polynomialCost k K / δ^1024 := by
  have hb := maxDen_pos hk ht
  have hμ := retained_pos hk ht
  have h1 : δ^1024 ≤ 1 := pow_le_one₀ hδ.le hδ'
  have h2 : δ^1024 / retained k t ≤ K := (div_le_iff₀ hμ).mpr h
  constructor
  · rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ maxDen k t * (K * retained k t) := mul_le_mul_of_nonneg_left h hb.le
      _ = K * t^2 := by unfold retained; field_simp
      _ ≤ K := mul_le_of_le_one_right hK.le (pow_le_one₀ ht.le ht')
  have hl := locationCost_pos
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2*locationCost)
  rw [le_div_iff₀ (by positivity)]
  unfold errorBound errorCost polynomialCost gain
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold cost; positivity)
  have h4 : (1 + 2 * locationCost / retained k t) * δ^1024 ≤ 1 + 2*locationCost*K := by
    rw [add_mul,one_mul,div_mul_eq_mul_div,mul_div_assoc]
    exact add_le_add h1 h3
  rw [add_mul,one_mul,mul_right_comm _ ((4:ℝ)^k)]
  exact add_le_add h1 (mul_le_mul_of_nonneg_right h4 (by positivity))

variable {α : Type*} {E : Edges α} {V : Finset α} {X φ : α → ℝ} {P : Finset ℕ}
  {B C μ B' C' μ' : ℝ}

theorem Synchronized.weaken
    (h : Synchronized E V X φ P k Y Q H B C μ)
    (hy : 0 ≤ Y) (hq : 0 ≤ Q) (hH : 0 ≤ H)
    (hb : B ≤ B') (hc : C ≤ C') (hμ : μ' ≤ μ) :
    Synchronized E V X φ P k Y Q H B' C' μ' := by
  obtain ⟨S,b,z,hb0,hb1,hs,he,hz,hp⟩ := h
  refine ⟨S,b,z,hb0,hb1.trans hb,hs,le_trans ?_ he,hz.trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hμ hy) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
      (by positivity)
  intro x hx
  obtain ⟨a,ha⟩ := hp x hx
  exact ⟨a,ha.trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩

/-- Uniform power 1024. Its multiplicative constant is independent of Y, Q,
the phases and the graph. -/
theorem polynomial (hk : 0 < k) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {α : Type*} {E : Edges α} {V : Finset α}
      {X φ : α → ℝ} {P : Finset ℕ} {Y Q H δ : ℝ},
      0 < Y → 0 < Q → 0 < H → 0 < δ → δ ≤ 1 →
      Synchronized E V X φ P k Y Q H (maxDen k (degree δ))
        (errorBound k (degree δ)) (retained k (degree δ)) →
      Synchronized E V X φ P k Y Q H (A / δ^1024) (A / δ^1024) (δ^1024 / A) := by
  obtain ⟨K,hK,h⟩ := density_retained hk
  let A := max 1 (max K (polynomialCost k K))
  have ha : 1 ≤ A := le_max_left _ _
  have hka : K ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hca : polynomialCost k K ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A,ha,?_⟩
  intro α E V X φ P Y Q H δ hy hq hh hd hd' hsync
  obtain ⟨ht,hμ⟩ := h δ hd hd'
  obtain ⟨hb,hc⟩ := density_costs hk hd hd' hK ht (degree_le_one hd hd') hμ
  exact hsync.weaken hy.le hq.le hh.le
    (hb.trans (div_le_div_of_nonneg_right hka (by positivity)))
    (hc.trans (div_le_div_of_nonneg_right hca (by positivity)))
    ((div_le_iff₀ (zero_lt_one.trans_le ha)).mpr (hμ.trans (by
      rw [mul_comm _ A]
      exact mul_le_mul_of_nonneg_right hka (retained_pos hk ht).le)))

end
end Chowla.Lift
end

-- Chowla.Lift.Gates
/-! # Simultaneous transport and regularity over all radii -/

noncomputable section

namespace Chowla.Lift

open Finset Chowla.Clusters Chowla.Clusters.Frame
noncomputable section

variable {α : Type*} {F : Frame α} {E G : Edges α} {σ θ ξ : ℝ} {r i : ℕ}

def baseRadius (F : Frame α) := F.grow (1/10)

/-- The terminal radius bounds every constant used through a lifting round. -/
structure Sized (F : Frame α) (σ θ : ℝ) : Prop where
  ready : F.Ready (baseRadius F) σ θ
  packing : (F.packConst (F.radii (baseRadius F) 11) : ℝ) ≤ F.N^((9 : ℝ)/10)
  movement : 2 * (moveConst (F.outer (F.radii (baseRadius F) 11)) : ℝ) ≤ F.N^((9 : ℝ)/10)

theorem Sized.lift (h : Sized F σ θ) (hr : r ∈ F.P) (ψ : α → ℝ) :
    Sized (F.lifted r hr ψ) σ θ := by
  refine ⟨h.ready.lift hr ψ,?_,?_⟩
  · change ((F.lifted r hr ψ).packConst ((F.lifted r hr ψ).radii (baseRadius F) 11) : ℝ) ≤ _
    rw [lifted_radii]
    exact h.packing
  · change 2 * (moveConst ((F.lifted r hr ψ).outer
      ((F.lifted r hr ψ).radii (baseRadius F) 11)) : ℝ) ≤ _
    rw [lifted_radii]
    exact h.movement

theorem Sized.pack (h : Sized F σ θ) :
    (F.packConst (F.radii (baseRadius F) 11) : ℝ) ≤ F.N^((96 : ℝ)/100) :=
  h.packing.trans (Real.rpow_le_rpow_of_exponent_le h.ready.hN (by norm_num))

theorem Sized.small (h : Sized F σ θ) : F.Small (1/10) := by
  have hc := h.ready.nonneg
  have hle : 1/10 ≤ F.radii (baseRadius F) 11 := h.ready.hC.trans (F.radii_ge hc 11)
  have h0 : 0 ≤ F.radii (baseRadius F) 11 := hc.trans (F.radii_ge hc 11)
  exact F.small_mono ((hle.trans (F.le_outer h0)).trans (F.le_grow (h0.trans (F.le_outer h0))))
    h.ready.hsmall

theorem Sized.pack_error (h : Sized F σ θ) :
    (F.packConst (F.radii (baseRadius F) 11) : ℝ) * F.N^((4:ℝ)/100) ≤ F.weak * F.N := by
  have hp := h.ready.pos
  apply (mul_le_mul_of_nonneg_right h.packing (Real.rpow_nonneg hp.le _)).trans
  unfold Frame.weak
  rw [← Real.rpow_add hp, show F.N ^ ((-1:ℝ)/10000) * F.N =
    F.N ^ ((-1:ℝ)/10000 + 1) by rw [Real.rpow_add hp,Real.rpow_one]]
  exact Real.rpow_le_rpow_of_exponent_le h.ready.hN (by norm_num)

theorem Sized.movement_error (h : Sized F σ θ) :
    2 * (moveConst (F.outer (F.radii (baseRadius F) 11)) : ℝ) * F.N^((105:ℝ)/100) ≤
      F.weak * F.N^2 := by
  have hp := h.ready.pos
  apply (mul_le_mul_of_nonneg_right h.movement (Real.rpow_nonneg hp.le _)).trans
  unfold Frame.weak
  rw [← Real.rpow_add hp, show F.N ^ ((-1:ℝ)/10000) * F.N^2 =
    F.N ^ ((-1:ℝ)/10000 + 2) by rw [Real.rpow_add hp,Real.rpow_two]]
  exact Real.rpow_le_rpow_of_exponent_le h.ready.hN (by norm_num)

variable [Fintype α] [DecidableEq α]

theorem Sized.exception_sum (h : Sized F σ θ) (hi : i ≤ 10) (hξ : F.weak ≤ ξ) :
    ∑ r ∈ F.P, ((F.exceptional (F.outer (F.radii (baseRadius F) i)) r F.cutoff).card : ℝ) ≤
      ξ * Fintype.card α * F.N^3 := by
  calc
    _ ≤ ∑ _ ∈ F.P, (ξ * F.N^2 * Fintype.card α) := by
      refine sum_le_sum fun r hr => (h.ready.exceptions hr (show i ≤ 11 by omega)).trans ?_
      rw [mul_right_comm _ (Fintype.card α : ℝ)]
      exact mul_le_mul_of_nonneg_right
        (h.movement_error.trans (mul_le_mul_of_nonneg_right hξ (sq_nonneg _))) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; unfold Frame.N; ring

theorem Sized.regular_set (h : Sized F σ θ) :
    ∃ B : ℕ → Finset α,
      (∀ r, ∀ x ∉ B r, F.Regular (F.radii (baseRadius F) 11) F.threshold (x,r)) ∧
      ∑ r ∈ F.P, ((B r).card : ℝ) ≤ F.weak * Fintype.card α * F.N := by
  obtain ⟨_,bad,_,_,hr,_,hb⟩ := h.ready.cover h.pack (i := 11) le_rfl
  let B := fun r => univ.filter fun x => (x,r) ∈ bad
  refine ⟨B,fun r x hx => hr _ (fun hz => hx (mem_filter.mpr ⟨mem_univ _,hz⟩)),?_⟩
  have hle : ∑ r ∈ F.P, (B r).card ≤ bad.card := by
    calc
      _ ≤ ∑ r ∈ F.P, (bad.filter (fun z => z.2 = r)).card := by
        refine sum_le_sum fun r _ => card_le_card_of_injOn (fun x => (x,r)) ?_ ?_
        · exact fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).2,rfl⟩
        · exact (Prod.mk_left_injective r).injOn
      _ ≤ _ := by
        rw [sum_card_fiberwise_eq_card_filter _ _ Prod.snd]
        exact card_filter_le _ _
  have hle' : ∑ r ∈ F.P, ((B r).card : ℝ) ≤ bad.card := by exact_mod_cast hle
  apply (hle'.trans hb).trans
  rw [mul_right_comm _ (Fintype.card α : ℝ), mul_right_comm F.weak]
  exact mul_le_mul_of_nonneg_right h.pack_error (Nat.cast_nonneg _)

theorem Sized.one_gate (h : Sized F σ θ) (he : F.Respects E)
    (hi : i ≤ 10) (hξ : F.weak ≤ ξ) :
    ∃ D : ℕ → Finset (Arc α),
      (∀ r, ∀ E' ≤ remove E (D r), ∀ V, F.Gate E E' V r ξ (F.radii (baseRadius F) i)) ∧
      ∑ r ∈ F.P, ((D r).card : ℝ) ≤ 4 * ξ * Fintype.card α * F.N^3 := by
  obtain ⟨K,_,hc,_,_,hk,_⟩ := h.ready.cover h.pack (i := i) (by omega)
  let A := fun r => F.exceptional (F.outer (F.radii (baseRadius F) i)) r F.cutoff
  let B := failed E F.P K ξ
  refine ⟨fun r => A r ∪ B r,?_,?_⟩
  · intro r E' hle V
    refine ⟨K,hc,?_⟩
    intro x y p q _ _ hp
    obtain ⟨hpq,hn,_⟩ := mem_remove.mp (hle x y hp)
    exact ⟨hpq, fun h => hn (mem_union_left _ h),
      useful_of_not_failed (F.labelling he) hpq (fun h => hn (mem_union_right _ h))⟩
  calc
    _ ≤ ∑ r ∈ F.P, (((A r).card : ℝ) + (B r).card) :=
      sum_le_sum fun r _ => by exact_mod_cast card_union_le (A r) (B r)
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact (add_le_add (h.exception_sum hi hξ)
        (failed_count (F.labelling he) (h.ready.weak_pos.le.trans hξ) K hk)).trans
        (le_of_eq (by unfold Frame.N; ring))

theorem Sized.all_gates (h : Sized F σ θ) (he : F.Respects E) (hξ : F.weak ≤ ξ) :
    ∃ D : ℕ → Finset (Arc α),
      (∀ r, ∀ i ≤ 10, ∀ V, F.Gate E (remove E (D r)) V r ξ (F.radii (baseRadius F) i)) ∧
      ∑ r ∈ F.P, ((D r).card : ℝ) ≤ 44 * ξ * Fintype.card α * F.N^3 := by
  choose D hg hs using fun i : Fin 11 => h.one_gate he (i := i.val) (by omega) hξ
  let T := fun r => univ.biUnion (fun i => D i r)
  refine ⟨T,?_,?_⟩
  · intro r i hi
    let j : Fin 11 := ⟨i,by omega⟩
    apply hg j r
    rintro x y ⟨p,q⟩ hp
    obtain ⟨h1,h2,h3⟩ := mem_remove.mp hp
    have sub : D j r ⊆ T r := subset_biUnion_of_mem (fun k => D k r) (mem_univ j)
    exact mem_remove.mpr ⟨h1, fun h => h2 (sub h), fun h => h3 (sub h)⟩
  calc
    _ ≤ ∑ i : Fin 11, ∑ r ∈ F.P, ((D i r).card : ℝ) :=
      sum_biUnion_card F.P univ (fun r i => D i r)
    _ ≤ ∑ _ : Fin 11, 4 * ξ * Fintype.card α * F.N^3 := sum_le_sum fun i _ => hs i
    _ = _ := by simp; ring

end
end Chowla.Lift
end

-- Chowla.Lift.One
/-! # A single scalar frequency lift -/

noncomputable section

namespace Chowla.Lift

open Finset Chowla.Paths Chowla.Clusters
open scoped Classical
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : Frame α} {E : Edges α} {σ θ a Y t d β C ε : ℝ}
  {U W : Finset α} {V : ℕ → Finset α}

theorem Sized.choice (h : Sized F σ θ) (he : F.Respects E)
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (ha : 0 < a)
    (hA : a*F.N ≤ (available F U σ Y).card) :
    ∃ (r : ℕ) (Ds Dw : Finset (Arc α)) (B : Finset α),
      r ∈ available F U σ Y ∧
      (∀ i ≤ 10, ∀ V, F.Gate E (remove E Ds) V r θ (F.radii (baseRadius F) i)) ∧
      (∀ i ≤ 10, ∀ V, F.Gate E (remove E Dw) V r F.weak (F.radii (baseRadius F) i)) ∧
      (∀ x ∉ B, F.Regular (F.radii (baseRadius F) 11) F.threshold (x,r)) ∧
      2 * (Ds.card : ℝ) ≤ (600*θ/a) * (Y*F.N^2) ∧
      2 * (Dw.card : ℝ) ≤ (600*F.weak/a) * (Y*F.N^2) ∧
      2 * (B.card : ℝ) ≤ (600*F.weak/a) * Y := by
  obtain ⟨Ds,hs,hs'⟩ := h.all_gates he h.ready.hθ
  obtain ⟨Dw,hw,hw'⟩ := h.all_gates he le_rfl
  obtain ⟨B,hb,hb'⟩ := h.regular_set
  have ht := h.ready.theta_pos
  have hw0 := h.ready.weak_pos
  have hN := h.ready.pos
  have hA' : available F U σ Y ⊆ F.P := filter_subset _ _
  have hbb : ∑ r ∈ F.P, ((B r).card : ℝ) ≤ 50 * F.weak * Fintype.card α * F.N := by
    exact hb'.trans (by
      rw [mul_assoc (50:ℝ), mul_assoc (50:ℝ)]
      exact le_mul_of_one_le_left (by positivity) (by norm_num))
  obtain ⟨r,hr,h1,h2,h3⟩ := choose_label Ds Dw B hA' ha hN ht hw0
    (by norm_num : (0:ℝ) ≤ 50) hY hA
    (hs'.trans (by gcongr; norm_num)) (hw'.trans (by gcongr; norm_num)) hbb
  norm_num only [show (12:ℝ)*50=600 by norm_num] at h1 h2 h3
  exact ⟨r,Ds r,Dw r,B r,hr,hs r,hw r,hb r,h1,h2,h3⟩

/-- Lift at one of the primes. A small exceptional set of irregular vertices
is deleted at the end of the round. Regularity is used only when choosing
the final roots, so the starting set may include irregular vertices. -/
theorem Sized.single (h : Sized F σ θ) (he : F.Respects E) (hsym : Balanced E)
    (hpos : Positions E F.X F.P Y F.Q)
    (hd : Design (1/Y) (kernel Y F.P E) U W V t d σ β)
    (hmaj : Majorant (1/Y) C ε (kernel Y F.P E))
    (hσ : C*σ ≤ t/2) (hsmall : 24 * σ ≤ t^3) (hlarge : 8 ≤ t^3 * F.N)
    (hs : 600*θ/(t^3/4) < β/4) (hw : ε ≤ 600*F.weak/(t^3/4)) :
    ∃ (H : Edges α), H ≤ E ∧ Balanced H ∧
      countEdges E univ univ - countEdges H univ univ ≤
        (2 + 20*(2/d)^6) * (600*F.weak/(t^3/4)) * (Y * F.N^2) ∧
      ∃ (r : ℕ) (hr : r ∈ F.P) (ψ : α → ℝ),
        (∀ x, Near ((r : ℝ)^F.d * ψ x - F.φ x) 0) ∧ (F.lifted r hr ψ).Respects H := by
  have hY := hpos.ypos
  have hN := h.ready.pos
  have hP : 0 < F.P.card := Nat.cast_pos.mp hN
  have hY' : (Fintype.card α : ℝ) ≤ 2*Y := by simpa using hpos.card_bound univ
  have ht := hd.dpos.trans_le hd.small
  have hdeg (u) (hu : u ∈ U) : t*F.N^2 ≤ (row E W u).card := by
    have h' := hd.toRight u hu
    rwa [kernel_degree hY, le_div_iff₀ (by positivity)] at h'
  have hs0 := h.ready.weak_pos.le.trans h.ready.hσ
  have hav := many_starts F he h.small hY' hY hN hs0 ht.le ((mass_ge hY).mp hd.left)
    W hdeg hsmall hlarge
  obtain ⟨r,Ds,Dw,B,hr,hgs,hgw,hreg,h1,h2,h3⟩ := h.choice he hY' (by positivity) hav
  obtain ⟨hr,hseed⟩ := mem_filter.mp hr
  have hseed' : σ*Y ≤ (seeds F U σ r).card := by
    linarith only [hseed,mul_nonneg hs0 hY.le]
  have hsub : seeds F U σ r ⊆ U := filter_subset _ _
  have h1' := h1.trans_lt (mul_lt_mul_of_pos_right hs (show 0 < Y * F.N^2 by positivity))
  obtain ⟨H,Z,hH,hHb,hZ,hB,hz,hcost,hpath⟩ := spread_labels hpos hsym hP hd hmaj hsub hseed'
    Ds Dw B hw hσ h1' h2 h3
  refine ⟨H,hH.trans (remove_le _ _),hHb,hcost,r,hr,?_⟩
  apply F.respects_lift h.ready he hr (hgw 10 le_rfl (V 4)) hZ
    (fun x hx => hreg x (hB x hx))
  · intro x hx
    exact F.propagate h.ready he (fun i hi => hgs i (by omega) (V 4))
      (fun i hi => hgw (4+i) (by omega) (V 4))
      (fun {x y} hp => support_link hY hP hd (remove_le _ _) x y hp)
      (fun {x y} hp => support_link hY hP hd (remove_le _ _) x y hp)
      (fun _ hy => (mem_filter.mp hy).2) (hpath x hx)
  intro x y p q hp
  have hv := hz hp
  exact ⟨hv.1,hv.2,hH x y hp⟩

end
end Chowla.Lift
end

-- Chowla.Lift.Evolution
/-! # Keeping the total integer multiplier through the lifting process -/

noncomputable section

namespace Chowla.Lift

open Finset Chowla.Clusters Chowla.Paths
noncomputable section

variable {α : Type*} {F : Frame α} {E G : Edges α} {σ θ H Y Q t d β C : ℝ}
  {X φ : α → ℝ} {P : Finset ℕ} {k n : ℕ}

def frame (h : Positions E X P Y Q) (k : ℕ) (hH : 0 < H) (φ : α → ℝ) : Frame α :=
  ⟨k,Q,H,P,X,φ,h.hQ,hH,h.primes,h.band,h.sep⟩

theorem frame_respects (h : Positions E X P Y Q) (hH : 0 < H)
    (hφ : Phase E φ k (1 / (10*H))) : (frame h k hH φ).Respects E := by
  intro x y p q hp
  refine ⟨(h.labels hp).1,(h.labels hp).2,?_,?_⟩
  · exact (h.loc hp).trans (le_of_eq (show Q/10 = 1/10 * Q by ring))
  exact (hφ hp).mono (le_of_eq (show 1/(10*H) = 1/10 / H by ring))

def shifted (F : Frame α) (H : ℝ) (hH : 0 < H) (ψ : α → ℝ) : Frame α :=
  { F with H := H, hH := hH, φ := ψ }

/-- The lift multiplier is carried integrally. Only a lower bound for its
growth and exact equality modulo one are needed after the last round. -/
def Progress (F : Frame α) (σ θ : ℝ) (n : ℕ) (E : Edges α) : Prop :=
  ∃ (m : ℕ) (H : ℝ) (hH : 0 < H) (ψ : α → ℝ),
    F.Q^n ≤ m ∧ H = m * F.H ∧ (∀ x, Near (m * ψ x - F.φ x) 0) ∧
    Sized (shifted F H hH ψ) σ θ ∧ (shifted F H hH ψ).Respects E

theorem Progress.initial (h : Sized F σ θ) (he : F.Respects E) : Progress F σ θ 0 E := by
  refine ⟨1,F.H,F.hH,F.φ,by simp,by simp,?_,h,he⟩
  exact fun x => Near.of_abs (by simp)

theorem Progress.sub (h : Progress F σ θ n E) (hle : G ≤ E) : Progress F σ θ n G := by
  obtain ⟨m,H,hH,ψ,h1,h2,h3,h4,h5⟩ := h
  exact ⟨m,H,hH,ψ,h1,h2,h3,h4,fun {x y _ _} hp => h5 (hle x y hp)⟩

theorem Progress.final (h : Progress F σ θ n E) :
    ∃ (m : ℕ) (ψ : α → ℝ), F.Q^n ≤ m ∧ (∀ x, Near (m * ψ x - F.φ x) 0) ∧
      Phase E ψ F.d (1 / (10 * (m * F.H))) := by
  obtain ⟨m,H,hH,ψ,h1,h2,h3,_,h5⟩ := h
  refine ⟨m,ψ,h1,h3,?_⟩
  intro x y p q hp
  exact (h5 hp).2.2.2.mono (le_of_eq (show 1/10/H = 1/(10*(m*F.H)) by rw [h2]; ring))

theorem progress_lift {m r : ℕ} {ψ ψ' : α → ℝ}
    (hd : 0 < F.d) (hH : 0 < H)
    (h₁ : F.Q^n ≤ m) (h₂ : H = m * F.H) (h₃ : ∀ x, Near (m * ψ x - F.φ x) 0)
    (hs : Sized (shifted F H hH ψ) σ θ)
    (hr : r ∈ F.P) (hp : ∀ x, Near ((r : ℝ)^F.d * ψ' x - ψ x) 0)
    (he : ((shifted F H hH ψ).lifted r hr ψ').Respects E) :
    Progress F σ θ (n+1) E := by
  have hQ := F.Qpos
  have hpow : F.Q ≤ (r : ℝ)^F.d := (F.band _ hr).1.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ (F.hQ.trans (F.band _ hr).1)
      (show 1 ≤ F.d from hd))
  refine ⟨m*r^F.d,(r:ℝ)^F.d * H,mul_pos (hQ.trans_le hpow) hH,ψ',?_,?_,?_,
    hs.lift hr ψ',he⟩
  · rw [Nat.cast_mul,Nat.cast_pow,pow_succ]
    exact mul_le_mul h₁ hpow hQ.le (Nat.cast_nonneg _)
  · rw [h₂,Nat.cast_mul,Nat.cast_pow]
    ring
  intro x
  have h := ((hp x).nat_mul m).add (h₃ x)
  rw [mul_zero,zero_add,mul_sub,sub_add_sub_cancel,← mul_assoc] at h
  simpa only [Nat.cast_mul,Nat.cast_pow] using h

def supply (t β : ℝ) := (t^3/4)*β/3000

def Round (N t d σ β : ℝ) : Prop :=
  StageParams N t d σ (t^3/4) (supply t β)
    (N^(-(1:ℝ)/10000)) (600*N^(-(1:ℝ)/10000)/(t^3/4))

theorem strong_gap (ht : 0 < t) (hβ : 0 < β) : 600*supply t β/(t^3/4) < β/4 := by
  rw [show 600*supply t β/(t^3/4) = β/5 by unfold supply; field_simp; norm_num]
  linarith

theorem Progress.advance [Fintype α] [DecidableEq α]
    {U W : Finset α} {V : ℕ → Finset α}
    (hp : Progress F σ (supply t β) n E) (hk : 0 < F.d)
    (hsym : Balanced E) (hpos : Positions E F.X F.P Y F.Q)
    (hd : Design (1/Y) (kernel Y F.P E) U W V t d σ β) (hβ : 0 < β)
    (hmaj : Majorant (1/Y) C (spectralError F.N) (kernel Y F.P E))
    (hσ : C*σ ≤ t/2) (hround : Round F.N t d σ β) :
    ∃ G : Edges α, G ≤ E ∧ Balanced G ∧
      countEdges E univ univ - countEdges G univ univ ≤ stageLoss F.N * (Y * F.N^2) ∧
      Progress F σ (supply t β) (n+1) G := by
  obtain ⟨m,H,hH,ψ,h1,h2,h3,hs,he⟩ := hp
  unfold Round at hround
  obtain ⟨G,hG,hb,hl,r,hr,ψ',hψ',he'⟩ := hs.single he hsym hpos hd hmaj hσ
    hround.small hround.large (strong_gap (hd.dpos.trans_le hd.small) hβ) hround.major
  exact ⟨G,hG,hb,hl.trans (mul_le_mul_of_nonneg_right hround.loss
    (mul_nonneg hpos.ypos.le (sq_nonneg _))),progress_lift hk hH h1 h2 h3 hs hr hψ' he'⟩

end
end Chowla.Lift
end

-- Chowla.Lift.Radius
/-! # Uniformity of the cluster radii and their packing costs -/

noncomputable section

namespace Chowla.Lift

open Filter Chowla.Clusters Chowla.Clusters.Frame
noncomputable section

/-- Purely numerical radii. They depend only on the degree. -/
def enlarge (k : ℕ) (C : ℝ) := 6 * (2:ℝ)^k * C

def coverRadius (k : ℕ) (C : ℝ) := enlarge k (enlarge k C)

def geometricRadius (k : ℕ) : ℕ → ℝ
  | 0 => enlarge k (1/10)
  | i+1 => coverRadius k (coverRadius k (geometricRadius k i))

theorem geometricRadius_eq {α : Type*} (F : Frame α) (i : ℕ) :
    F.radii (baseRadius F) i = geometricRadius F.d i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [radii_succ,ih]
    rfl

def coverCost (k : ℕ) :=
  let C := geometricRadius k 11
  let R := coverRadius k C
  4 * Clusters.width C * (Clusters.width (2*R))^2 * Clusters.width R

def moveCost (k : ℕ) := 2 * moveConst (coverRadius k (geometricRadius k 11))

def separationCost (k : ℕ) :=
  6 * ((2:ℝ)^k)^2 * enlarge k (coverRadius k (geometricRadius k 11))

/-- All three fixed constants are absorbed by a threshold independent of the
location set, the dyadic interval and the chosen frequencies. -/
theorem eventually_sized {k : ℕ} (hk : 0 < k) :
    ∀ᶠ L : ℝ in atTop, ∀ {α : Type*} (F : Frame α), F.d = k → L ≤ F.Q → L ≤ F.N →
      F.Q^(3*F.d) ≤ F.H → ∀ σ θ, F.weak ≤ σ → F.weak ≤ θ → θ ≤ 1 → Sized F σ θ := by
  filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop (separationCost k),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/10000)).eventually (eventually_ge_atTop 2),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/10)).eventually
      (eventually_ge_atTop (coverCost k : ℝ)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/10)).eventually
      (eventually_ge_atTop (moveCost k : ℝ))] with L hl hq hbig hc hm
  intro α F hd hQ hN hH σ θ hσ hθ hu
  subst k
  have hL := zero_le_one.trans hl
  have hn := hl.trans hN
  have hr := Real.rpow_le_rpow hL hN (by norm_num : (0:ℝ) ≤ 9/10)
  have h1 : (F.packConst (F.radii (baseRadius F) 11) : ℝ) ≤ F.N^((9:ℝ)/10) := by
    rw [geometricRadius_eq]
    exact hc.trans hr
  have h2 : 2 * (moveConst (F.outer (F.radii (baseRadius F) 11)) : ℝ) ≤ F.N^((9:ℝ)/10) := by
    rw [geometricRadius_eq]
    have hm' : (moveCost F.d : ℝ) ≤ F.N^((9:ℝ)/10) := hm.trans hr
    unfold moveCost at hm'
    push_cast at hm'
    exact hm'
  refine ⟨F.ready_of_height (F.le_grow (by norm_num)) hn ?_ hH ?_
    (h1.trans (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))) hσ hθ hu,h1,h2⟩
  · exact hbig.trans (Real.rpow_le_rpow hL hN (by norm_num : (0:ℝ) ≤ 3/10000))
  rw [geometricRadius_eq]
  exact (hq.trans_le hQ).trans_le (by
    simpa only [pow_one] using pow_le_pow_right₀ F.hQ (show 1 ≤ F.d from hk))

end
end Chowla.Lift
end

-- Chowla.Lift.Iterate
/-! # Iterating the scalar lift and descending to the prescribed frequencies -/

noncomputable section

namespace Chowla.Lift

open Filter Finset Chowla.Paths Chowla.PrimeTwist.Spectrum
noncomputable section

universe u
variable {α : Type u} [Fintype α] [DecidableEq α] {E : Edges α} {U W : Finset α}
  {V : ℕ → Finset α} {X φ : α → ℝ} {P : Finset ℕ} {Y Q H δ : ℝ} {k : ℕ}

/-- All steps use the same side, degree, and path thresholds. -/
def LiftParams (N δ : ℝ) :=
  Round N (side arithmeticConst (δ/8) / 2) (floorDeg arithmeticConst (δ/8) (cutoff δ) / 2)
    (cutoff δ) (beta arithmeticConst (δ/8) (cutoff δ) / 2)

def strong (δ : ℝ) :=
  supply (side arithmeticConst (δ/8) / 2) (beta arithmeticConst (δ/8) (cutoff δ) / 2)

theorem eventually_params : ∀ᶠ N : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    N ^ (-densityGap) ≤ δ → LiftParams N δ := by
  have hg : densityGap * 1557 < 1/20000 := by unfold densityGap; norm_num
  filter_upwards [eventually_stage arith_ge cut_pos cut_small.1 hg] with N hN
  intro δ hd hd' hl
  exact hN (δ/8) 0 (by positivity) (by linarith) le_rfl (by linarith) (by linarith)


theorem iterate (hk : 0 < k) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hp : Positions E X P Y Q) (hsym : Balanced E) (hH : 0 < H)
    (hφ : Phase E φ k (1/(10*H)))
    (hP : 0 < P.card) (hn : (rounds Y : ℝ)*stageLoss P.card ≤ totalLoss P.card)
    (hseed : Sized (frame hp k hH φ) (cutoff δ) (strong δ))
    (hparams : LiftParams P.card δ)
    (hprep : Prepared Y P E (δ/8) (cutoff δ) U W V) :
    ∃ G : Edges α, G ≤ E ∧ Progress (frame hp k hH φ) (cutoff δ) (strong δ) (rounds Y) G ∧
      ∃ U' W' V', Paths.Ready Y P G (δ/8) (cutoff δ) U' W' V' := by
  have hs := cutoff_bounds hd hd'
  have hb := beta_pos arithmeticConst_pos (by positivity : 0 < δ/8) hs.1
  let F := frame hp k hH φ
  let T := Progress F (cutoff δ) (strong δ)
  have hi : T 0 E := Progress.initial hseed (frame_respects hp hH hφ)
  have hsub : ∀ ⦃i G L⦄, T i G → L ≤ G → T i L :=
    fun _ _ _ ht he => Progress.sub ht he
  have hstep := hprep.iterate hp hsym hP T hi hsub (rounds Y) hn
  suffices h : ∃ G : Edges α, G ≤ E ∧ Balanced G ∧ T (rounds Y) G ∧
      ∃ U' W' V', Paths.Ready Y P G (δ/8) (cutoff δ) U' W' V' by
    obtain ⟨G,hG,_,ht,hr⟩ := h
    exact ⟨G,hG,ht,hr⟩
  apply hstep
  intro j _ G hG hsym' ht U' W' V' hr
  have nextRound := Progress.advance (F := F) (n := j) (E := G)
    (t := side arithmeticConst (δ/8) / 2)
    (d := floorDeg arithmeticConst (δ/8) (cutoff δ) / 2)
    (σ := cutoff δ) (β := beta arithmeticConst (δ/8) (cutoff δ) / 2)
    (C := arithmeticConst) (Y := Y) (U := U') (W := W') (V := V')
    ht hk hsym' (hp.sub hG) hr.design (half_pos hb) hr.majorant hs.2 hparams
  exact nextRound

theorem descend (hd : 0 < δ) (hd' : δ ≤ 1)
    (hp : Positions E X P Y Q) (hH : 1 ≤ H)
    (hparams : LiftParams P.card δ) (hdeg : (P.card:ℝ)^(-(1:ℝ)/10) ≤ degree δ)
    (ht : Terminal.{u} Y Q P k) (G : Edges α) (hle : G ≤ E)
    (hpr : Progress (frame hp k (zero_lt_one.trans_le hH) φ) (cutoff δ) (strong δ) (rounds Y) G)
    (hr : Paths.Ready Y P G (δ/8) (cutoff δ) U W V) :
    Synchronized E univ X φ P k Y Q (1/(10*H)) (maxDen k (degree δ))
      (errorBound k (degree δ)) (retained k (degree δ)) := by
  have hs := (cutoff_bounds hd hd').1
  have hb := beta_pos arithmeticConst_pos (by positivity : 0 < δ/8) hs
  have hle' := side_le_one arith_ge (by positivity : 0 < δ/8) (by linarith)
  obtain ⟨m,ψ,hm,hψ,hphase⟩ := hpr.final
  apply Synchronized.larger (U := V 4) _ hle (subset_univ _)
  unfold LiftParams Round at hparams
  exact ht (hp.sub hle) hH hphase hm hψ hr.design (by linarith)
    hparams.small hs (half_pos hb) hdeg

end
end Chowla.Lift
end

-- Chowla.Lift.Scalar
/-! # The scalar synchronization theorem for prescribed labelled edges -/

noncomputable section

namespace Chowla.Lift

open Filter Finset ErdosGRH Chowla.PrimeTwist Chowla.PrimeTwist.Spectrum
noncomputable section

/-- A simultaneously synchronized subset with polynomial dependence on δ.
Each vertex has its own numerator. The denominator and the real coefficient
are common to the entire set, and the count is in the original graph. -/
def Scalar (Y Q H δ A : ℝ) (k : ℕ) {α : Type*} [Fintype α]
    (E : Edges α) (X φ : α → ℝ) : Prop :=
  Synchronized E univ X φ (dyadicPrimes Q) k Y Q (1/(10*H))
    (A/δ^1024) (A/δ^1024) (δ^1024/A)

universe u

/-- Quantitative scalar frequency synchronization. The dyadic label set consists
of all primes Q ≤ p < 2Q, and the edge set may use any subset of the labels.
The hypothesis on Dirichlet L-functions enters only through the estimates for
those prime labels. -/
theorem scalar (hGRH : DirichletLNonvanishingRightOfHalf) (k : ℕ) (hk : 0 < k) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      let P := dyadicPrimes Q
      ∀ {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α]
        {E : Edges α} {X φ : α → ℝ} {H δ : ℝ},
        Positions E X P Y Q → Balanced E → Q^(3*k) ≤ H →
        (P.card : ℝ)^(-densityGap) ≤ δ → δ ≤ 1 →
        δ * (Fintype.card α : ℝ) * (P.card : ℝ)^2 ≤ countEdges E univ univ →
        Phase E φ k (1/(10*H)) → Scalar Y Q H δ A k E X φ := by
  obtain ⟨A,hA,hpoly⟩ := polynomial.{u} hk
  refine ⟨A,hA,?_⟩
  have hg : densityGap * 512 < 1/40000 := by unfold densityGap; norm_num
  filter_upwards [eventually_scale hGRH,
    Paths.eventually_ready.{u} hGRH cut_pos hg,
    Real.tendsto_log_atTop.eventually (eventually_sized.{u} hk),
    eventually_counts hGRH eventually_params, eventually_counts hGRH eventually_degree,
    eventually_terminal.{u} hGRH hk] with Y hscale hprep hsized hparams hdeg ht
  intro Q hQ hu P α inst dec ne E X φ H δ hp hsym hH hd hd' he hφ
  have hs := hscale Q hQ hu
  have hδ := (Real.rpow_pos_of_pos hs.npos _).trans_le hd
  have hH' := (one_le_pow₀ hp.hQ).trans hH
  have hH0 := zero_lt_one.trans_le hH'
  have hδ8 : 0 < δ/8 := by positivity
  have hD : (P.card : ℝ)^(-densityGap) ≤ 8*(δ/8) := by linarith
  have hcount : 8 * (δ/8) * (Fintype.card α : ℝ) * (P.card : ℝ)^2 ≤ countEdges E univ univ := by
    rw [show 8*(δ/8) = δ by ring]
    exact he
  obtain ⟨hP,hn,hprep'⟩ := hprep Q hQ hu
  obtain ⟨U,W,V,hinit⟩ := hprep' hp hsym hδ8 (by linarith) (J := 0) le_rfl
    (by linarith) hD hcount
  have hpar := hparams Q hQ hu δ hδ hd' hd
  have hseed : Sized (frame hp k hH0 φ) (cutoff δ) (strong δ) := by
    unfold LiftParams Round at hpar
    exact hsized (frame hp k hH0 φ) rfl hs.log_q hs.log_n hH (cutoff δ) (strong δ)
      hpar.start hpar.strong hpar.fraction
  obtain ⟨G,hle,hpr,U',W',V',hr⟩ := iterate hk hδ hd' hp hsym hH0 hφ hP hn hseed hpar hinit
  have hs' := descend hδ hd' hp hH' hpar (hdeg Q hQ hu δ hδ hd' hd) (ht Q hQ hu) G hle hpr hr
  exact hpoly hp.ypos hp.qpos (by positivity) hδ hd' hs'

end
end Chowla.Lift
end

-- Chowla.Lift.Margin
/-! # Power margins for a bounded number of density losses -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Filter

variable {a b N δ A Q : ℝ} {n : ℕ}

/-- A finite loss A/δ^n still leaves an inverse power of the number of primes.
The threshold depends only on the fixed parameters A, a, b, n. -/
theorem eventually_shrink (ha : a*(n:ℝ) < b) (hA : 0 < A) :
    ∀ᶠ N : ℝ in atTop, ∀ δ : ℝ, 0 < δ → N^(-a) ≤ δ →
      N^(-b) ≤ δ^n/A := by
  filter_upwards [eventually_gt_atTop 0,Paths.absorb
    (by linarith : -b < -a*(n:ℝ)) A] with N hN h
  intro δ _ hd
  rw [le_div_iff₀ hA,mul_comm]
  rw [Real.rpow_mul_natCast hN.le] at h
  exact h.trans (pow_le_pow_left₀ (by positivity) hd n)

theorem eventually_afford (ha : a*(n:ℝ) < 1) (hA : 0 < A) :
    ∀ᶠ N : ℝ in atTop, ∀ δ Q : ℝ, 0 < δ → 0 < Q → N ≤ 3*Q →
      N^(-a) ≤ δ → A/δ^n ≤ Q := by
  filter_upwards [eventually_gt_atTop 0, eventually_shrink ha
    (by positivity : 0 < 3*A)] with N hN h
  intro δ Q hd _ hle hlo
  have h1 := h δ hd hlo
  rw [Real.rpow_neg_one, ← one_div,div_le_div_iff₀ hN (by positivity)] at h1
  rw [div_le_iff₀ (by positivity)]
  linarith only [h1,mul_le_mul_of_nonneg_left hle (pow_nonneg hd.le n)]

theorem next_margin (ha : 0 < a) (n : ℕ) :
    0 < min densityGap (a/(n+1)) ∧ min densityGap (a/(n+1)) * n < a := by
  have hg : 0 < densityGap := by unfold densityGap; positivity
  have hp : 0 < a/(n+1) := by positivity
  refine ⟨lt_min hg hp,?_⟩
  have h := (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp
    (min_le_right densityGap (a/(n+1)))
  linarith [lt_min hg hp]

theorem one_le_loss (hA : 1 ≤ A) (hd : 0 < δ) (hd' : δ ≤ 1) (n : ℕ) :
    1 ≤ A/δ^n := (one_le_div (by positivity)).mpr ((pow_le_one₀ hd.le hd').trans hA)

theorem density_pos (hN : 0 < N) (hd : N^(-a) ≤ δ) : 0 < δ :=
  (Real.rpow_pos_of_pos hN _).trans_le hd

theorem gap_mono (hN : 1 ≤ N) (ha : a ≤ b) (hd : N^(-a) ≤ δ) : N^(-b) ≤ δ :=
  (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg ha)).trans hd

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Precision
/-! # Rescaling the top comparison to the scalar theorem -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Chowla.PrimeTwist

def height (k : ℕ) (h Q L : ℝ) := (h/Q)^k / (10*L)

variable {Y Q h L M δ : ℝ} {k : ℕ}

theorem height_ge (hk : 0 < k) (hQ : 0 < Q) (hL : 1 ≤ L) (hh : Q^4 * (10*L) ≤ h) :
    Q^(3*k) ≤ height k h Q L := by
  have hL0 := zero_lt_one.trans_le hL
  have h1 : 10*L ≤ (10*L)^k := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ 10*L) (show 1 ≤ k from hk)
  have h2 : Q^3 * (10*L) ≤ h / Q := (le_div_iff₀ hQ).mpr
    ((le_of_eq (by ring : Q^3 * (10*L) * Q = Q^4 * (10*L))).trans hh)
  rw [height,le_div_iff₀ (by positivity),pow_mul]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (Q^3)^k)).trans
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 _)

theorem precision_eq (k : ℕ) (hQ : 0 < Q) (hh : 0 < h) (hL : 0 < L) :
    1 / (10 * height k h Q L) = L * (Q/h)^k := by
  rw [height, div_pow,div_pow]
  field_simp

theorem precision_top (k : ℕ) (hQ : 0 < Q) (hh : 0 < h) (hL : 0 < L) :
    1 / (10 * height k h Q L) / Q^k = L / h^k := by
  rw [precision_eq _ hQ hh hL,div_pow]
  field_simp

/-- A single application of scalar synchronization with all losses denoted by M. -/
def Top (Y Q δ M : ℝ) (k : ℕ) : Prop :=
  let P := dyadicPrimes Q
  ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {E : Edges α} {x φ : α → ℝ}
    {H : ℝ}, Positions E x P Y Q → Balanced E → Q^(3*k) ≤ H →
    δ * (Fintype.card α : ℝ) * (P.card : ℝ)^2 ≤ countEdges E univ univ →
    Phase E φ k (1 / (10*H)) →
    Synchronized E univ x φ P k Y Q (1 / (10*H)) M M (1/M)

universe u

variable {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α]
  {E : Edges α} {x : α → ℝ} {f : α → ℝ[X]} {P : Finset ℕ}

theorem Top.step (hs : Top.{u} Y Q δ M (k+1))
    (hp : Positions E x (dyadicPrimes Q) Y Q) (hsym : Balanced E)
    (hy : 12 ≤ Y) (hL : 1 ≤ L) (hh : Q^4 * (10*L) ≤ h) (hm : 1 ≤ M)
    (he : δ * (Fintype.card α:ℝ) * ((dyadicPrimes Q).card:ℝ)^2 ≤ countEdges E univ univ)
    (hf : ∀ r, (f r).natDegree ≤ k+1) (hc : Compatible E x f (k+1) 1 Q h L) :
    ∃ S b g a T, Y * ((dyadicPrimes Q).card:ℝ)^2 / M ≤ countEdges E S S ∧
      Descends S E x f g a k b Y Q h L M T := by
  have hq := hp.qpos
  have hl := zero_lt_one.trans_le hL
  have hh' := (by positivity : 0 < Q^4 * (10*L)).trans_le hh
  have ht := top_phase (Nat.succ_pos k) hf hc
  rw [← precision_eq _ hq hh' hl] at ht
  obtain ⟨S,b,τ,hb,hb',_,hc',hτ,hS⟩ := hs hp hsym
    (height_ge (Nat.succ_pos k) hq hL hh) he ht
  rw [precision_top _ hq hh' hl] at hτ
  have hS' : ∀ r ∈ S, ∃ a : ℤ,
      |(f r).coeff (k+1) - ((a:ℝ)/b + τ/(x r)^(k+1))| ≤ M * (L/h^(k+1)) := by
    intro r hr
    rw [← precision_top _ hq hh' hl]
    exact hS r hr
  obtain ⟨g,a,T,hdesc⟩ := descend_of_scalar hp hy hh' hl hm hf hc hb hb' hτ hS'
  refine ⟨S,b,g,a,T,?_,hdesc⟩
  exact le_trans (le_of_eq (by ring)) hc'

end Poly
end
end Chowla.Lift
end

-- Chowla.Law.Swap
/-! # Replacing a prime divisor of the sampled integer -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

open Chowla.Swap
variable {u : Cut} {a b B p q : ℕ} {f g : Obs} {δ ε : ℝ}

theorem I_prefix (u : Cut) (hab : a ≤ b) (hf : Bdd f) (h0 : ∀ X n, 0 ≤ f X n) :
    I u a f ≤ I u b f := by
  rw [← I_restrict u hab]
  have hh : Bdd (fun X n => if n ≤ a*X then f X n else 0) := by
    obtain ⟨C, hC⟩ := hf
    refine ⟨C, fun X n => ?_⟩
    dsimp only
    split
    · exact hC _ _
    rw [abs_zero]
    exact (abs_nonneg _).trans (hC X n)
  apply I_mono _ _ hh hf
  intro X n
  split
  · exact le_rfl
  exact h0 _ _

theorem L_prime {p : ℕ} (hp : p.Prime) : L p = -1 := by
  simp [L, ArithmeticFunction.liouville_apply hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime hp]

theorem Fit.dist_le (hf : Fit u b f δ) (hg : Fit u b g δ) (he : 0 ≤ ε)
    (hδ : 4 * b * δ ≤ ε^2) :
    I u b (fun X n => |f X n - g X n|) ≤ ε := by
  have h := I_dist_sq_le u b hf.bound.bdd hg.bound.bdd
  have hm := mul_le_mul_of_nonneg_left (hf.sqerr_le hg) (Nat.cast_nonneg b : (0:ℝ) ≤ b)
  exact le_of_sq_le_sq (by linarith only [h, hm, hδ]) he

theorem Fit.weaken (hf : Fit u b f δ) (hd : δ ≤ ε) : Fit u b f ε :=
  ⟨hf.ext, hf.bound, fun k hk => (hf.near k hk).trans (by linarith)⟩

def swapDiff (f : Obs) (p q : ℕ) : Obs :=
  fun X n => if p ∣ n then |f X n - f X (q*(n/p))| else 0

theorem Bdd.swapDiff (hf : Bdd f) (p q : ℕ) : Bdd (Law.swapDiff f p q) :=
  bdd_guard_dvd p (hf.sub (hf.comp (fun n => q*(n/p)))).abs

theorem Fit.swapDiff_le (hf : Fit u B f δ) (hp : p.Prime) (hq : q.Prime)
    (hpb : p*b ≤ B) (hqb : q*b ≤ B) (he : 0 ≤ ε) (hδ : 4*b*δ ≤ ε^2) :
    I u b (swapDiff f p q) ≤ ε := by
  have h := ((hf.restrict hpb).dilate hp.pos).dist_le
    ((hf.restrict hqb).dilate hq.pos) he hδ
  have ha : b ≤ p*b := Nat.le_mul_of_pos_left b hp.pos
  refine (I_prefix u ha (hf.bound.bdd.swapDiff p q) fun X n => ?_).trans ?_
  · simp only [swapDiff]
    split
    · exact abs_nonneg _
    exact le_rfl
  unfold swapDiff
  rw [I_dilate u b (fun X n => |f X n - f X (q*(n/p))|) hp.pos]
  simp only [L_prime hp, L_prime hq, neg_one_mul, neg_sub_neg] at h
  simpa only [Nat.mul_div_cancel_left _ hp.pos, abs_sub_comm] using h

/-- The predictor obtained by moving each available divisor to its match. -/
def substitute (s : Finset (ℕ × ℕ)) (f : Obs) : Obs :=
  fun X n => ∑ a ∈ s, if a.1 ∣ n then f X (a.2*(n/a.1)) else 0

theorem Bdd.substitute (hf : Bdd f) (s : Finset (ℕ × ℕ)) :
    Bdd (Law.substitute s f) :=
  bdd_sum s (fun a X n => if a.1 ∣ n then f X (a.2*(n/a.1)) else 0)
      fun _ _ => bdd_swap _ _ hf

theorem substitute_avoids {J E : Finset ℚ} (hf : Reads J f) (s : Finset (ℕ × ℕ))
    (h : ∀ a ∈ s, 0 < a.1 ∧ 0 < a.2 ∧ ∀ r ∈ J, (a.1:ℚ)/a.2*r ∉ E) :
    Exterior E (substitute s f) := by
  apply Exterior.sum s (F := fun a X n => if a.1 ∣ n then f X (a.2*(n/a.1)) else 0)
  intro a ha
  obtain ⟨hp,hq,hav⟩ := h a ha
  apply (hf.swap hp hq).exterior
  rw [disjoint_left]
  intro x hx hk
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
  exact hav _ hr hk

def firstCount (s : Finset (ℕ × ℕ)) : Obs :=
  fun _ n => ∑ a ∈ s, if a.1 ∣ n then (1:ℝ) else 0

theorem bdd_firstCount (s : Finset (ℕ × ℕ)) : Bdd (firstCount s) :=
  bdd_sum s (fun a _ n => if a.1 ∣ n then (1:ℝ) else 0) (fun a _ => bdd_dvd a.1)

theorem substitute_point (s : Finset (ℕ × ℕ)) (f : Obs) (hg : UnitBound g)
    (μ : ℝ) (X n : ℕ) :
    |μ * g X n - substitute s f X n| ≤ |firstCount s X n - μ| +
      (∑ a ∈ s, swapDiff g a.1 a.2 X n) +
        substitute s (fun X n => |g X n - f X n|) X n := by
  have h₁ : |μ * g X n - firstCount s X n * g X n| ≤ |firstCount s X n - μ| := by
    rw [← sub_mul, abs_mul, abs_sub_comm μ]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg X n)
  apply (abs_sub_le _ (firstCount s X n * g X n) _).trans
  rw [add_assoc]
  apply add_le_add h₁
  simp only [firstCount, sum_mul, substitute, ← sum_sub_distrib, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
  by_cases h : a.1 ∣ n
  · simp only [swapDiff, ite_eq_left h, one_mul]
    exact abs_sub_le _ _ _
  simp [swapDiff, h]

/-- No bound on the complexity of the predictor g is needed. -/
theorem I_substitute {A : ℕ} (s : Finset (ℕ × ℕ))
    (hs : ∀ a ∈ s, Nat.Prime a.1 ∧ Nat.Prime a.2 ∧ A < a.1 ∧ a.1 < a.2 ∧ a.2 ≤ 2*a.1)
    (hd : ∀ a ∈ s, ∀ c ∈ s, a ≠ c → Disjoint ({a.1, a.2} : Finset ℕ) {c.1, c.2})
    (hf : UnitBound f) (hg : Fit u B g δ) (hb : ∀ a ∈ s, a.2*b ≤ B)
    (he : 0 ≤ ε) (hδ : 4*b*δ ≤ ε^2) :
    let μ := ∑ a ∈ s, (a.1:ℝ)⁻¹
    I u b (fun X n => |μ * g X n - substitute s f X n|) ≤
      μ * I u (2*b) (fun X n => |g X n - f X n|) + 5*b*√μ + s.card*ε := by
  intro μ
  have h₁ := ((bdd_firstCount s).sub (bdd_const μ)).abs
  have h₂ := bdd_sum s (fun a => swapDiff g a.1 a.2) fun a _ =>
    hg.bound.bdd.swapDiff a.1 a.2
  have h₃ := (hg.bound.bdd.sub hf.bdd).abs.substitute s
  have h := I_mono u b (((bdd_const μ).mul hg.bound.bdd).sub (hf.bdd.substitute s)).abs
    ((h₁.add h₂).add h₃) (substitute_point s f hg.bound μ)
  rw [I_add _ _ (h₁.add h₂) h₃, I_add _ _ h₁ h₂,
    I_sum _ _ s (fun a => swapDiff g a.1 a.2) (fun a _ => hg.bound.bdd.swapDiff a.1 a.2)] at h
  have ha : I u b (fun X n => |firstCount s X n - μ|) ≤ b*√μ :=
    (pair_deviation_le u b s hs hd).1
  have hsum : (∑ a ∈ s, I u b (swapDiff g a.1 a.2)) ≤ s.card * ε := by
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro a hai
    obtain ⟨hp,hq,_,hpq,_⟩ := hs a hai
    exact hg.swapDiff_le hp hq
      ((Nat.mul_le_mul_right b hpq.le).trans (hb _ hai)) (hb _ hai) he hδ
  have hlen : ∀ X n, |(|g X n - f X n|)| ≤ 2 := by
    intro X n
    rw [abs_abs]
    exact (abs_sub _ _).trans (by linarith only [hf X n, hg.bound X n])
  have mass : (∑ a ∈ s, (a.2:ℝ)⁻¹) ≤ μ :=
    pair_mass_le s fun a hai => ⟨(hs a hai).1.pos, (hs a hai).2.2.2.1.le⟩
  have hnn := I_nonneg u (2*b) (hg.bound.bdd.sub hf.bdd).abs fun _ _ => abs_nonneg _
  have htr : I u b (substitute s (fun X n => |g X n - f X n|)) ≤
      μ * I u (2*b) (fun X n => |g X n - f X n|) + 2*b*√μ*2 :=
    (I_swap_sum_le (f := fun X n => |g X n - f X n|) u b s hs hd hlen fun _ _ => abs_nonneg _).trans
      (add_le_add (mul_le_mul_of_nonneg_right mass hnn) le_rfl)
  linarith only [h, ha, hsum, htr]

end Chowla.Law
end
end

-- Chowla.Law.Omit
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

open Chowla.Swap

variable {u : Cut} {b : ℕ} {f g : Obs} {δ ε η : ℝ}

theorem loss_le_dist (u : Cut) (b : ℕ) (hf : UnitBound f) (hg : UnitBound g) :
    loss u b f ≤ loss u b g + 4 * I u b (fun X n => |g X n - f X n|) := by
  rw [← I_const_mul _ _ _ (hg.bdd.sub hf.bdd).abs]
  unfold loss sqerr
  have h := (bdd_const 4).mul (hg.bdd.sub hf.bdd).abs
  rw [← I_add _ _ (u.bdd_y.sub hg.bdd).sq h]
  apply I_mono _ _ (u.bdd_y.sub hf.bdd).sq ((u.bdd_y.sub hg.bdd).sq.add h)
  intro X n
  have t : |2 * u.y X n - f X n - g X n| ≤ 4 := by
    obtain ⟨x,y⟩ := abs_le.mp (u.unit X n)
    obtain ⟨a,c⟩ := abs_le.mp (hf X n)
    obtain ⟨p,q⟩ := abs_le.mp (hg X n)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have e := mul_le_mul_of_nonneg_right t (abs_nonneg (g X n - f X n))
  rw [← abs_mul] at e
  linarith only [(le_abs_self _).trans e]

theorem clip_scaled_le (u : Cut) (b : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (hg : UnitBound g) (hf : Bdd f)
    (h : I u b (fun X n => |μ*g X n - f X n|) ≤ μ * η) :
    I u b (fun X n => |g X n - clip (f X n / μ)|) ≤ η := by
  apply le_of_mul_le_mul_left _ hμ
  have h₀ := (hg.bdd.sub (unit_clip (fun X n => f X n / μ)).bdd).abs
  rw [← I_const_mul _ _ _ h₀]
  refine (I_mono u b ((bdd_const μ).mul h₀) (((bdd_const μ).mul hg.bdd).sub hf).abs ?_).trans h
  intro X n
  apply (mul_le_mul_of_nonneg_left (clip_dist (hg X n) _) hμ.le).trans
  rw [← abs_of_pos hμ, ← abs_mul, abs_of_pos hμ, mul_sub, mul_div_cancel₀ _ hμ.ne']

theorem exists_fit_away (u : Cut) (b : ℕ) (E : Finset ℚ) (hε : 0 < ε) :
    ∃ f : Obs, Fit u b f ε ∧ Exterior E f := by
  let η := ε/16
  have hη : 0 < η := by unfold η; positivity
  let δ := min η (η^2 / (4 * ((↑(2*b:ℕ):ℝ) + 1)))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨f, hf⟩ := exists_fit u (2*b) hδ
  obtain ⟨J,hJ,hfJ⟩ := hf.ext
  have hJ' : 0 ∉ J := by simpa using hJ
  obtain ⟨A,hA⟩ := exists_swap_bound J (insert 0 E) hJ'
  obtain ⟨s,hs,hd,hK⟩ := exists_prime_pairs A ((1 + 5*b / η)^2)
  let μ := ∑ a ∈ s, (a.1 : ℝ)⁻¹
  have hμ : 0 < μ := lt_of_lt_of_le (by positivity) hK
  have hm : 5*b*√μ ≤ μ*η := by
    have h1 : 1 + 5*b / η ≤ √μ := le_of_sq_le_sq (by rw [Real.sq_sqrt hμ.le]; exact hK)
      (Real.sqrt_nonneg _)
    have h2 := (div_le_iff₀ hη).mp (show 5*b / η ≤ √μ by linarith)
    apply (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg μ)).trans
    rw [mul_right_comm, ← sq, Real.sq_sqrt hμ.le]
  let τ := μ*η / ((s.card:ℝ) + 1)
  have hτ : 0 < τ := by unfold τ; positivity
  have hsτ : s.card * τ ≤ μ * η := by
    have ht : τ * ((s.card:ℝ)+1) = μ*η := div_mul_cancel₀ _ (by positivity)
    linarith only [hτ, ht]
  let ξ := min δ (τ^2 / (4*((b:ℝ)+1)))
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hξδ : ξ ≤ δ := min_le_left _ _
  have hδ' : 4*(↑(2*b:ℕ):ℝ)*δ ≤ η^2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*((↑(2*b:ℕ):ℝ)+1))).mp
      (show δ ≤ _ from min_le_right _ (η^2 / (4*((↑(2*b:ℕ):ℝ)+1))))
    linarith only [h,hδ]
  have hξ' : 4*b*ξ ≤ τ^2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*((b:ℝ)+1))).mp
      (show ξ ≤ _ from min_le_right _ (τ^2 / (4*((b:ℝ)+1))))
    linarith only [h,hξ]
  let B := 2*b + s.sup (fun a => a.2*b)
  have hb : 2*b ≤ B := Nat.le_add_right _ _
  have hb' : b ≤ B := by omega
  have hB : ∀ a ∈ s, a.2*b ≤ B := fun a ha =>
    (le_sup (f := fun a => a.2*b) ha).trans (Nat.le_add_left _ _)
  obtain ⟨g,hg⟩ := exists_fit u B hξ
  have hc := ((hg.restrict hb).weaken hξδ).dist_le hf hη.le hδ'
  have he := I_substitute s hs hd hf.bound hg hB hτ.le hξ'
  have hclose : I u b (fun X n => |μ*g X n - substitute s f X n|) ≤ μ * (3*η) := by
    have := mul_le_mul_of_nonneg_left hc hμ.le
    change _ ≤ μ * _ + 5*b*√μ + s.card*τ at he
    linarith only [this, he, hsτ, hm]
  have ho : Exterior (insert 0 E) (substitute s f) := by
    apply substitute_avoids hfJ s
    intro a ha
    obtain ⟨hp,hq,hpA,hpq,_⟩ := hs a ha
    exact ⟨hp.pos,hq.pos,fun r hr => (hA _ _ hp hq hpA (hpA.trans hpq) hpq.ne r hr).1⟩
  let w : Obs := fun X n => clip (substitute s f X n / μ)
  have hw : UnitBound w := unit_clip _
  have hw' : Exterior (insert 0 E) w := ho.map (fun x => clip (x/μ))
  refine ⟨w, ⟨hw'.mono (by simp), hw, ?_⟩, hw'.mono (subset_insert ..)⟩
  intro k hk
  have d : I u b (fun X n => |g X n - w X n|) ≤ 3*η :=
    clip_scaled_le u b hμ hg.bound (hf.bound.bdd.substitute s) hclose
  have loss_g := (hg.restrict hb').near k hk
  have bound := loss_le_dist u b hw hg.bound
  have hδη : δ ≤ η := min_le_left _ _
  have heη : 16*η = ε := by dsimp [η]; ring
  linarith only [hξδ,hδη,loss_g,bound,d,heη,hη]

end Chowla.Law
end
end

-- Chowla.Law.RecoverMean
/-! # Recovery of a signed prediction on the upper scale

For each prime in the band, extend the nonnegative integral up to twice
that prime and pass to the quotient grid. Covariance of the prediction
then leaves the recovery error on the lower scale. Translation invariance
gives the same estimate for a sliding average.
-/

noncomputable section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Law

variable {u : Cut} {P p : ℕ} {f C : Obs} {t : ℝ}

private theorem Fit.recover_quotient (hf : Fit u (4*P) f (t^2)) (ht : 0 < t)
    (hC : UnitBound C) (hp : p ∈ primes P) :
    I u 2 (fun X n => |C X (p*n) + f X (p*n)|) ≤
      I u 2 (fun X n => |f X n - C X (p*n)|) + 3*t := by
  obtain ⟨⟨_, hu⟩, hp'⟩ := mem_primes.mp hp
  have hF := hf.bound.bdd.comp (p * ·)
  have hG := (bdd_const (L p)).mul hf.bound.bdd
  have hC' := hC.bdd.comp (p * ·)
  have he : I u 2 (fun X n => |f X (p*n) - L p * f X n|) ≤ 3*t := by
    have hsq := I_dist_sq_le u 2 hF hG
    have hcov := hf.covariance (b := 2) hp'.pos (by omega)
    rw [Nat.cast_ofNat] at hsq
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hsq, hcov, sq_nonneg t]
  have ha := (hf.bound.bdd.sub hC').abs
  have hb := (hF.sub hG).abs
  refine le_trans ?_ (add_le_add le_rfl he)
  rw [← I_add u 2 ha hb]
  apply I_mono u 2 (hC'.add hF).abs (ha.add hb)
  intro X n
  rw [L_prime hp', neg_one_mul, sub_neg_eq_add, abs_sub_comm]
  calc
    _ = |(C X (p*n) - f X n) + (f X (p*n) + f X n)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _

/-- Bounding the mark mass by twice the band origin gives a uniform
coefficient for the lower-scale recovery and covariance errors. -/
theorem Fit.recover_prime (hf : Fit u (4*P) f (t^2)) (ht : 0 < t)
    (hC : UnitBound C) (hp : p ∈ primes P) :
    I u (2*P) (fun X n => Erase.mark p n * |C X n + f X n|) ≤
      (2*P : ℝ) * (I u 2 (fun X n => |f X n - C X (p*n)|) + 3*t) := by
  obtain ⟨⟨hl, hu⟩, hp'⟩ := mem_primes.mp hp
  have hA := (hC.bdd.add hf.bound.bdd).abs
  have hB : Bdd (fun _ n => Erase.mark p n) := bdd_mark p 0
  refine (I_prefix u (show 2*P ≤ p*2 by omega) (hB.mul hA)
    (fun X n => mul_nonneg (Erase.mark_nonneg _ _) (abs_nonneg _))).trans ?_
  simp only [Erase.mark, ite_mul, zero_mul]
  rw [I_dilate u 2 (fun X n => (p : ℝ) * |C X n + f X n|) hp'.pos,
    I_const_mul u 2 _ (hA.comp (p * ·))]
  exact mul_le_mul (by exact_mod_cast hu.le) (hf.recover_quotient ht hC hp)
    (I_nonneg u 2 (hA.comp (p * ·)) (fun _ _ => abs_nonneg _)) (by positivity)

/-- Weighted upper-scale recovery, including the empty prime band. -/
theorem Fit.recoverMean (hf : Fit u (4*P) f (t^2)) (ht : 0 < t)
    (hP : 0 < P) (hC : UnitBound C) :
    I u (2*P) (fun X n => markMean P X n * |C X n + f X n|) ≤
      (2*P : ℝ) * (recoveryCost u P f C + 3*t) := by
  let A (p : ℕ) : Obs := fun X n => Erase.mark p n * |C X n + f X n|
  have hA : ∀ p ∈ primes P, Bdd (A p) :=
    fun p _ => (bdd_mark p 0).mul (hC.bdd.add hf.bound.bdd).abs
  simp only [markMean, expect_mul]
  rw [I_expect u (2*P) (primes P) A hA]
  calc
    _ ≤ 𝔼 p ∈ primes P, (2*P : ℝ) * (I u 2 (fun X n => |f X n - C X (p*n)|) + 3*t) :=
      expect_le_expect (fun p hp => hf.recover_prime ht hC hp)
    _ ≤ _ := by
      rw [← mul_expect, expect_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (mul_pos zero_lt_two (Nat.cast_pos.mpr hP)).le
      refine add_le_add le_rfl ?_
      by_cases h : (primes P).Nonempty
      · rw [expect_const h]
      simp only [not_nonempty_iff_eq_empty.mp h, expect_empty]
      positivity

private theorem I_average_shift_eq {α : Type*} (u : Cut) (b : ℕ) {g : Obs}
    (hg : Bdd g) (s : Finset α) (hs : s.Nonempty) (v : α → ℕ) :
    I u b (fun X n => 𝔼 i ∈ s, g X (n + v i)) = I u b g := by
  rw [I_expect u b s (fun i X n => g X (n + v i)) (fun i _ => hg.comp (· + v i))]
  simp only [I_shift u b hg, expect_const hs]

/-- Sliding the marked error over a word of length P costs nothing. -/
theorem Fit.recoverMean_shift (hf : Fit u (4*P) f (t^2)) (ht : 0 < t)
    (hP : 0 < P) (hC : UnitBound C) :
    I u (2*P) (fun X n => 𝔼 v ∈ range P,
      markMean P X (n+v) * |C X (n+v) + f X (n+v)|) ≤
      (2*P : ℝ) * (recoveryCost u P f C + 3*t) := by
  have h := (reads_markMean P).bdd.mul (hC.bdd.add hf.bound.bdd).abs
  rw [I_average_shift_eq u _ h (range P) ⟨0, mem_range.mpr hP⟩ (fun i => i)]
  exact hf.recoverMean ht hP hC

/-- The same sliding estimate with finite word coordinates. -/
theorem Fit.recoverMean_fin (hf : Fit u (4*P) f (t^2)) (ht : 0 < t)
    (hP : 0 < P) (hC : UnitBound C) :
    I u (2*P) (fun X n => 𝔼 v : Fin P,
      markMean P X (n+v.val) * |C X (n+v.val) + f X (n+v.val)|) ≤
      (2*P : ℝ) * (recoveryCost u P f C + 3*t) := by
  have h := (reads_markMean P).bdd.mul (hC.bdd.add hf.bound.bdd).abs
  rw [I_average_shift_eq u _ h (univ : Finset (Fin P)) ⟨⟨0,hP⟩, mem_univ _⟩ Fin.val]
  exact hf.recoverMean ht hP hC

end Chowla.Law
end
end

-- Chowla.Law.Progression
/-! # Dilation to a common prime progression -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

open scoped BigOperators
variable {u : Cut} {P p : ℕ} {f C : Obs}

/-- Telescoping on the unit cube. -/
theorem prod_dist_le {α : Type*} (s : Finset α) (x y : α → ℝ)
    (hx : ∀ a, |x a| ≤ 1) (hy : ∀ a, |y a| ≤ 1) :
    |(∏ a ∈ s, x a) - (∏ a ∈ s, y a)| ≤ ∑ a ∈ s, |x a - y a| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha]
    apply (abs_sub_le _ (y a * ∏ i ∈ s, x i) _).trans
    rw [← sub_mul, ← mul_sub, abs_mul, abs_mul (y a), abs_prod]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (prod_le_one₀
      (fun _ _ => abs_nonneg _) (fun i _ => hx i)))
      ((mul_le_of_le_one_left (abs_nonneg _) (hy a)).trans ih)

/-- Each letter costs the same mean error, even though the dilating prime
is shared by all the letters. -/
theorem product_cost (u : Cut) (s : Finset ℕ) (p : ℕ) (hf : UnitBound f) (hC : UnitBound C) :
    |I u 1 (fun X n => ∏ h ∈ s, f X (n+h)) -
      I u 1 (fun X n => ∏ h ∈ s, C X (p*(n+h)))| ≤
        s.card * I u 2 (fun X n => |f X n - C X (p*n)|) := by
  let F : Obs := fun X n => |f X n - C X (p*n)|
  have hF : Bdd F := (hf.bdd.sub (hC.bdd.comp (p*·))).abs
  have hd : UnitBound (fun X n => C X (p*n)) := fun X _ => hC X _
  have h₁ := (hf.prod_shifts s).bdd
  have h₂ := (hd.prod_shifts s).bdd
  rw [← I_sub _ _ h₁ h₂]
  apply (abs_I_le _ _ (h₁.sub h₂)).trans
  let G := fun (h : ℕ) (X n : ℕ) => F X (n+h)
  have hG : ∀ h ∈ s, Bdd (G h) := fun h _ => hF.comp (· + h)
  apply (I_mono _ _ (h₁.sub h₂).abs (bdd_sum s G hG)
    (fun X n => prod_dist_le s _ _ (fun i => hf X (n+i)) (fun i => hC X (p*(n+i))))).trans
  rw [I_sum u 1 s G hG, ← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro i _
  rw [show G i = (fun X n => F X (n+i)) from rfl, I_shift _ _ hF i]
  exact I_prefix _ (by decide : 1 ≤ 2) hF fun _ _ => abs_nonneg _

theorem marked_letter (u : Cut) (s : Finset ℕ) (hp : p ∈ primes P)
    (hC : UnitBound C) (v : ℕ) :
    I u (2*P) (fun X n => Erase.mark p (n+v) * (factor P p X n * step s C p v X n)) =
      (P:ℝ) * I u 1 (fun X n => ∏ h ∈ s, C X (p*(n+h))) := by
  obtain ⟨⟨_, hp'⟩, hp₀⟩ := mem_primes.mp hp
  let F : Obs := fun X n => (if p ∣ n then (P:ℝ) else 0) * ∏ h ∈ s, C X (n+p*h)
  have hF : Bdd F := by
    have h₁ := (Reads.const (J := ∅) (P:ℝ)).restrictDvd hp₀.pos
    simpa only [Law.step, add_zero] using h₁.bdd.mul (hC.step s p 0).bdd
  calc
    _ = I u (2*P) (fun X n => if n ≤ p*X then F X (n+v) else 0) := by
      apply I_congr
      intro X n _ _
      have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp₀.ne_zero
      dsimp only [step, factor, Erase.mark, F]
      by_cases ha : n ≤ p*X <;> by_cases hb : p ∣ n+v <;> simp [ha, hb, ← mul_assoc, mul_div_cancel₀ _ hp0]
    _ = I u p (fun X n => F X (n+v)) := I_restrict u hp'.le _
    _ = I u p F := I_shift _ _ hF _
    _ = I u (p*1) (fun X n => if p ∣ n then (P:ℝ) * ∏ h ∈ s, C X (n+p*h) else 0) := by
      simp only [F, mul_one, ite_mul, zero_mul]
    _ = I u 1 (fun X n => (P:ℝ) * ∏ h ∈ s, C X (p*n+p*h)) :=
      I_dilate _ _ (fun X n => (P:ℝ) * ∏ h ∈ s, C X (n+p*h)) hp₀.pos
    _ = _ := by
      have hd : UnitBound (fun X n => C X (p*n)) := fun X _ => hC X _
      rw [← I_const_mul _ _ _ (hd.prod_shifts s).bdd]
      simp only [Nat.mul_add]

theorem marked_identity (u : Cut) (s : Finset ℕ) (hP : 0 < P) (hC : UnitBound C) :
    I u (2*P) (marked P s C) =
      (P:ℝ) * 𝔼 p ∈ primes P, I u 1 (fun X n => ∏ h ∈ s, C X (p*(n+h))) := by
  let T (p v : ℕ) : Obs := fun X n =>
    Erase.mark p (n+v) * (factor P p X n * step s C p v X n)
  have hb : ∀ p ∈ primes P, ∀ v ∈ range P, Bdd (T p v) := fun p hp v _ =>
    (bdd_mark _ _).mul ((unit_factor hp).mul (hC.step s p v)).bdd
  unfold marked
  rw [I_expect _ _ _ (fun p X n => 𝔼 v ∈ range P, T p v X n)
    (fun p hp => bdd_expect _ _ (hb p hp)), mul_expect]
  apply expect_congr rfl
  intro p hp
  rw [I_expect _ _ _ _ (hb p hp)]
  simp only [T, marked_letter u s hp hC, expect_const (nonempty_range_iff.mpr hP.ne')]

theorem product_recovery (u : Cut) (s : Finset ℕ) (hP : 0 < P) (hne : (primes P).Nonempty)
    (hf : UnitBound f) (hC : UnitBound C) :
    |I u 1 (fun X n => ∏ h ∈ s, f X (n+h)) -
      I u (2*P) (marked P s C) / (P:ℝ)| ≤ s.card * recoveryCost u P f C := by
  rw [marked_identity u s hP hC, mul_div_cancel_left₀ _ (by positivity : (P:ℝ) ≠ 0)]
  let F := I u 1 (fun X n => ∏ h ∈ s, f X (n+h))
  let G (p : ℕ) := I u 1 (fun X n => ∏ h ∈ s, C X (p*(n+h)))
  have eq : F - (𝔼 p ∈ primes P, G p) = 𝔼 p ∈ primes P, (F - G p) := by
    rw [expect_sub_distrib, expect_const hne]
  rw [eq, recoveryCost, mul_expect]
  exact (abs_expect_le _ _).trans (expect_le_expect fun p _ => product_cost u s p hf hC)

end Chowla.Law
end
end
