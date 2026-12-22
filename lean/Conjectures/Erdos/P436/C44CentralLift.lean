import Mathlib
import Conjectures.Erdos.P436.C24Lift
import Conjectures.Erdos.P436.C33CentralLift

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

-- Chowla.CentralLift.Transport
/-! # Uniformity of path uniqueness in the level and the correction -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift

variable {α ι : Type*} {F : Geometry α ι}

def Geometry.system (F : Geometry α ι) (m : ℕ) (τ : α → Coeff) : Scheme α ι where
  pos := F.pos
  base := F.base
  limit := F.limit
  grow := F.grow
  base_ge := F.base_ge
  grows := F.grows
  monotone := F.monotone
  Comp := F.At m τ
  degree := fun {_ _ _ _ _} h => h.choose_spec.2.1
  location := fun {_ _ _ _ _} h => F.location h.choose_spec.1
  extend := by
    rintro _ _ _ _ _ _ ⟨D,hD,h⟩ hle
    exact ⟨D,F.extend hD hle,h⟩
  reverse := fun {_ _ _ _ _} h => h.reverse
  Branch := F.Via m τ
  palette := F.palette
  J := F.J
  J₀ := F.J₀
  colors := fun {_ _ _ _ _} hC h => F.colors hC h.choose_spec.1
  color_cap := F.color_cap
  initial_cap := F.initial_cap
  two := fun {_ _ _ _ _ _ _ _} hC hu hv hw h k => Geometry.At.two hC hu hv hw h k
  three := fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _} hC hp hq hr hs h k l => Geometry.At.three hC hp hq hr hs h k l
  descend := fun {_ _ _ _ _ _} hC ha hb hne h k => Geometry.Via.descend hC ha hb hne h k

namespace Separation
variable (S : Separation F) {m : ℕ} {τ : α → Coeff}

/-- The physical coordinates are recovered by adding the two endpoint
corrections. At internal vertices these cancel exactly. -/
def Route (m : ℕ) (τ : α → Coeff) (n : ℕ) (x y : α) (a b : ℕ) (B : Coeff) : Prop :=
  ∃ A, S.Path n x y a b A ∧ ∀ i, 0 < i → i ≤ F.pos.d →
    (A + shift a (τ x) - shift b (τ y)) i = (m:ℤ)^i * B i

lemma one_route {x y : α} {p q r : ℕ} {c : Hor ι} {B : Coeff}
    (hp : p ∈ F.pos.P) (hq : q ∈ F.pos.P) (hr : r ∈ F.pos.P)
    (h : F.At m τ F.limit (x,p) (y,q) c B) :
    S.Route m τ 1 x y (q*r) (p*r) (shift r B) := by
  obtain ⟨A,hA,hB⟩ := h
  refine ⟨_,S.one hp hq hr hA,?_⟩
  intro i hi hd
  have he := hB.2 i hi hd
  simp only [Pi.sub_apply,Pi.add_apply,shift,Nat.cast_mul,mul_pow] at he ⊢
  linear_combination (r:ℤ)^i * he

lemma append_route {n a b d : ℕ} {x y z : α} {A B : Coeff} (hn : n ≤ 2)
    (h : S.Route m τ n x y a b A) (k : S.Route m τ 1 y z b d B) :
    S.Route m τ (n+1) x z a d (A+B) := by
  obtain ⟨D,hD,hA⟩ := h
  obtain ⟨L,hL,hB⟩ := k
  refine ⟨_,S.append hn hD hL,?_⟩
  intro i hi hd
  have h₁ := hA i hi hd
  have h₂ := hB i hi hd
  simp only [Pi.sub_apply,Pi.add_apply] at h₁ h₂ ⊢
  linear_combination h₁ + h₂

lemma unique_route {n p q b : ℕ} {x y : α} {A B : Coeff}
    (hm : 0 < m) (hn : n ≤ 3) (hp : p ∈ F.pos.P) (hq : q ∈ F.pos.P)
    (hxp : p ∉ S.bad x) (hxq : q ∉ S.bad x)
    (h : S.Route m τ 1 x y (p*q) b A) (k : S.Route m τ n x y (p*q) b B) :
    ∀ i, 0 < i → i ≤ F.pos.d → A i = B i := by
  obtain ⟨D,hD,hA⟩ := h
  obtain ⟨L,hL,hB⟩ := k
  intro i hi hd
  have h₁ := hA i hi hd
  have h₂ := hB i hi hd
  simp only [Pi.sub_apply,Pi.add_apply,S.unique hn hp hq hxp hxq hD hL i hi hd] at h₁
  exact mul_left_cancel₀ (show (m:ℤ)^i ≠ 0 by positivity) (h₁.symm.trans h₂)

/-- The same forbidden sets serve at all levels. -/
def marks (m : ℕ) (hm : 0 < m) (τ : α → Coeff) : Marked (F.system m τ) where
  bad := S.bad
  Path := S.Route m τ
  one := fun {_ _ _ _ _ _ _} hp hq hr h => S.one_route hp hq hr h
  append := fun {_ _ _ _ _ _ _ _ _} hn h k => S.append_route hn h k
  unique := fun {_ _ _ _ _ _ _ _} hn hp hq hxp hxq h k => S.unique_route hm hn hp hq hxp hxq h k

end Separation
end Chowla.CentralLift
end
end

-- Chowla.CentralLift.Colors
/-! # Initial clusters from two-step walks grouped by horizontal sum -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
open scoped Classical
namespace Chowla.CentralLift.Scheme

variable {α ι : Type*} (F : Scheme α ι)
variable {E : Edges α} {Y σ t : ℝ} {U : Finset α}

/-- A pair of directed comparisons from the middle point gives a colour
of the path between its endpoints. -/
def Colored (ab : Pt α × Pt α) (z : Pt α) (c : Hor ι) : Prop :=
  ∃ f g D B, F.Comp F.base z ab.1 f D ∧ F.Comp F.base z ab.2 g B ∧ g - f = c

variable [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
lemma color_exists (he : F.Respects E) (hs : F.base ≤ F.limit)
    (z : Pt α) (ab : Pt α × Pt α) (hz : ab ∈ pairs F.pos E z) :
    ∃ c ∈ F.palette F.base ab.1 ab.2, F.Colored ab z c := by
  obtain ⟨ha,hb,-⟩ := mem_offDiag.mp hz
  obtain ⟨hpa,ha⟩ := (mem_adjacent F.pos).mp ha
  obtain ⟨hpb,hb⟩ := (mem_adjacent F.pos).mp hb
  obtain ⟨f,D,hf⟩ := he.2 ha
  obtain ⟨g,B,hg⟩ := he.2 hb
  have hbr := F.two hs hpa hpb (he.1 ha).1 (F.reverse hf) (F.reverse hg)
  have hid : -f - -g = g - f := by funext i; simp only [Pi.sub_apply,Pi.neg_apply];ring
  rw [hid] at hbr
  exact ⟨_,F.colors hs hbr,f,g,D,B,hf,hg,rfl⟩

theorem color_cluster (he : F.Respects E) (hs : F.base ≤ F.limit)
    (Z : Finset (Pt α)) (ab : Pt α × Pt α) (c : Hor ι) :
    F.Cluster F.initial (Z.filter fun z => ab ∈ pairs F.pos E z ∧ F.Colored ab z c) := by
  let S := Z.filter fun z => ab ∈ pairs F.pos E z ∧ F.Colored ab z c
  have rel (z) (hz : z ∈ S) := mem_offDiag.mp (mem_filter.mp hz).2.1
  have hlabel (z) (hz : z ∈ S) : z.2 ∈ F.P :=
    (he.1 ((mem_adjacent F.pos).mp (rel _ hz).1).2).1
  refine ⟨hlabel,?_⟩
  intro u hu v hv
  obtain ⟨ua,ub,hne⟩ := rel u hu
  have hdiff : ab.1.2 ≠ ab.2.2 := fun h => hne (adj_unique F.pos he.1 ua ub h)
  have ha := ((mem_adjacent F.pos).mp ua).1
  have hb := ((mem_adjacent F.pos).mp ub).1
  obtain ⟨f,g,A,B,hf,hg,hid⟩ := (mem_filter.mp hu).2.2
  obtain ⟨f',g',D,L,hf',hg',hid'⟩ := (mem_filter.mp hv).2.2
  have heq : f-f' = g-g' := by
    funext i
    have h := congrFun (hid.trans hid'.symm) i
    simp only [Pi.sub_apply] at h ⊢
    linarith only [h]
  have h1 := F.two hs (hlabel _ hu) (hlabel _ hv) ha hf hf'
  have h2 := F.two hs (hlabel _ hu) (hlabel _ hv) hb hg hg'
  rw [heq] at h1
  exact F.descend hs ha hb hdiff h1 h2

theorem rare_pairs (he : F.Respects E) (hs : F.base ≤ F.limit)
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (hσ : 0 ≤ σ)
    (Z : Finset (Pt α))
    (hz : ∀ z ∈ Z, ¬ F.reached z.2 F.initial (σ*F.N) z.1) :
    ∑ z ∈ Z, ((pairs F.pos E z).card : ℝ) ≤ 2 * F.J₀ * σ * Y * F.N^3 := by
  have hN : 0 ≤ F.N := Nat.cast_nonneg _
  have bound (ab : Pt α × Pt α) :
      ((Z.filter fun z => ab ∈ pairs F.pos E z).card : ℝ) ≤ F.J₀ * (σ*F.N) := by
    let R (c : Hor ι) := Z.filter fun z => ab ∈ pairs F.pos E z ∧ F.Colored ab z c
    let T := F.palette F.base ab.1 ab.2
    have hsub : (Z.filter fun z => ab ∈ pairs F.pos E z) ⊆ T.biUnion R := by
      intro z h
      obtain ⟨hz',hab⟩ := mem_filter.mp h
      obtain ⟨c,hc,hcol⟩ := F.color_exists he hs z ab hab
      exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨hz',hab,hcol⟩⟩
    apply (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _ ∈ T, σ*F.N := by
        refine sum_le_sum fun c hc => ?_
        by_contra! h
        obtain ⟨z,hz'⟩ := card_pos.mp (Nat.cast_pos.mp ((mul_nonneg hσ hN).trans_lt h))
        exact hz z (mem_filter.mp hz').1 ⟨_,F.color_cluster he hs Z ab c,hz',h.le⟩
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (F.initial_cap _ _)) (by positivity)
  rw [sum_card_incidence Z (pairPool F.pos) (pairs F.pos E)
    (fun z _ => pairs_subset F.pos he.1 z)]
  calc
    _ ≤ ∑ _ ∈ pairPool F.pos, F.J₀ * (σ*F.N) := sum_le_sum fun ab _ => bound ab
    _ = ((pairPool F.pos).card : ℝ) * (F.J₀ * (σ * F.N)) := by simp
    _ ≤ (2 * Y * F.N^2) * (F.J₀ * (σ * F.N)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (Nat.cast_le.mpr (pairPool_bound F.pos)).trans
      rw [Nat.cast_mul,Nat.cast_pow]
      exact mul_le_mul_of_nonneg_right hY (sq_nonneg _)
    _ = _ := by ring

end Chowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Starts
/-! # Initial clusters from two-step walks grouped by horizontal sum -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
open scoped Classical
namespace Chowla.CentralLift.Scheme

variable {α ι : Type*} (F : Scheme α ι)
variable {E : Edges α} {Y σ t : ℝ} {U : Finset α}

variable [Fintype α] [DecidableEq α]

def seeds (U : Finset α) (σ : ℝ) (r : ℕ) : Finset α :=
  U.filter fun u => F.reached r F.initial (σ*F.N) u

def available (U : Finset α) (σ Y : ℝ) : Finset ℕ :=
  F.P.filter fun r => 4 * σ * Y ≤ ((seeds F U σ r).card : ℝ)

omit [Fintype α] [DecidableEq α] in
theorem seeds_sum (U : Finset α) (σ : ℝ) :
    (( (U ×ˢ F.P).filter fun z => F.reached z.2 F.initial (σ*F.N) z.1).card : ℝ) =
      ∑ r ∈ F.P, ((seeds F U σ r).card : ℝ) := by
  simp only [seeds,card_filter,sum_product,Nat.cast_sum]
  rw [sum_comm]

omit [Fintype α] [DecidableEq α] in
theorem seeds_upper (hY : 0 ≤ Y) (hu : (U.card : ℝ) ≤ 2*Y) (hσ : 0 ≤ σ) :
    ∑ r ∈ F.P, ((seeds F U σ r).card : ℝ) ≤
      2*Y*((available F U σ Y).card : ℝ) + 4*σ*Y*F.N := by
  let f := fun r => ((seeds F U σ r).card : ℝ)
  let s := available F U σ Y
  rw [← sum_filter_add_sum_filter_not F.P (fun r => r ∈ s) f]
  apply add_le_add
  · have hs : s ⊆ F.P := filter_subset _ _
    have h : (F.P.filter fun r => r ∈ s) = s := by
      ext r; simp [and_iff_right_of_imp (show r ∈ s → r ∈ F.P from fun hr => hs hr)]
    rw [h]
    exact (sum_le_sum (g := fun _ => 2*Y) (fun r _ =>
      (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hu)).trans
        (le_of_eq (by simp [s,mul_comm]))
  · calc
      _ ≤ ∑ _ ∈ F.P.filter (fun r => r ∉ s), 4*σ*Y := by
        refine sum_le_sum fun r hr => ?_
        obtain ⟨hp,hn⟩ := mem_filter.mp hr
        exact le_of_not_ge (fun h => hn (mem_filter.mpr ⟨hp,h⟩))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

theorem total_upper (he : F.Respects E) (hs : F.base ≤ F.limit)
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (hσ : 0 ≤ σ) (U : Finset α) :
    ∑ z ∈ U ×ˢ F.P, ((pairs F.pos E z).card : ℝ) ≤
      (2 * Y * ((available F U σ Y).card : ℝ) + 4 * σ * Y * F.N) * F.N^2 +
        2 * F.J₀ * σ * Y * F.N^3 := by
  let good := fun z : Pt α => F.reached z.2 F.initial (σ * F.N) z.1
  have hY0 : 0 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)]
  have hu : (U.card : ℝ) ≤ 2*Y := (Nat.cast_le.mpr (card_le_univ U)).trans hY
  rw [← sum_filter_add_sum_filter_not (U ×ˢ F.P) good]
  apply add_le_add _ (rare_pairs F he hs hY hσ _ (fun z hz => (mem_filter.mp hz).2))
  calc
    _ ≤ ∑ _ ∈ (U ×ˢ F.P).filter good, F.N^2 := by
      apply sum_le_sum
      intro z _
      have h : (pairs F.pos E z).card ≤ F.P.card^2 := by
        rw [pairs,offDiag_card,sq]
        exact (Nat.sub_le _ _).trans (Nat.mul_le_mul (adj_bound F.pos he.1 _) (adj_bound F.pos he.1 _))
      unfold P at h
      unfold N Frame.N
      exact_mod_cast h
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul, seeds_sum F]
      exact mul_le_mul_of_nonneg_right (seeds_upper F hY0 hu hσ) (sq_nonneg _)

/-- The labels from which one may start at at least 4σY vertices.
The loss t³/4 is measured against the current, already pruned, graph. -/
theorem many_starts (he : F.Respects E) (hs : F.base ≤ F.limit)
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (hY0 : 0 < Y)
    (hN : 0 < F.N) (hσ : 0 ≤ σ) (ht : 0 ≤ t) (hU : t*Y ≤ U.card)
    (W : Finset α) (hdeg : ∀ u ∈ U, t * F.N^2 ≤ (row E W u).card)
    (hsmall : 24 * (1 + F.J₀) * σ ≤ t^3) (hlarge : 8 ≤ t^3 * F.N) :
    (t^3/4)*F.N ≤ ((available F U σ Y).card : ℝ) := by
  have hu : (U.card : ℝ) ≤ 2*Y := (Nat.cast_le.mpr (card_le_univ U)).trans hY
  have hlo := total_lower F.pos he.1 hN hU hu ht W hdeg
  have hhi := total_upper F he hs hY hσ U
  have h1 := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ Y * F.N^3 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ Y * F.N^2 by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < Y * F.N^2 by positivity)
  have hh : 0 ≤ (F.J₀:ℝ) * σ * Y * F.N^3 := by positivity
  change t^3 * Y * F.N^3 ≤ (∑ z ∈ U ×ˢ F.P, ((pairs F.pos E z).card : ℝ)) + 2*Y*F.N^2 at hlo
  have hh' : 0 ≤ σ * Y * F.N^3 := by positivity
  linarith only [hlo,hhi,h1,h2,hh,hh']

end Chowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Gates
/-! # Simultaneous transport and regularity over all radii -/

noncomputable section

namespace Chowla.CentralLift

open Finset Chowla.Clusters Chowla.Lift
noncomputable section

variable {α ι : Type*} {F : Scheme α ι} {E G : Edges α} {σ θ ξ : ℝ} {r i : ℕ}

/-- The terminal radius bounds every constant used through a lifting round. -/
structure Sized (F : Scheme α ι) (σ θ : ℝ) : Prop where
  ready : F.Ready F.initial σ θ
  packing : (F.packConst (F.radii F.initial 11) : ℝ) ≤ F.N^((9 : ℝ)/10)
  movement : 2 * (F.moveConst (F.outer (F.radii F.initial 11)) : ℝ) ≤ F.N^((9 : ℝ)/10)

theorem Sized.pack_error (h : Sized F σ θ) :
    (F.packConst (F.radii F.initial 11) : ℝ) * F.N^((2:ℝ)/100) ≤ F.weak * F.N := by
  have hp := h.ready.pos
  apply (mul_le_mul_of_nonneg_right h.packing (Real.rpow_nonneg hp.le _)).trans
  unfold Scheme.weak Frame.weak
  rw [← Real.rpow_add hp, show F.pos.N ^ ((-1:ℝ)/10000) * F.N =
    F.N ^ ((-1:ℝ)/10000 + 1) by rw [Real.rpow_add hp,Real.rpow_one]]
  exact Real.rpow_le_rpow_of_exponent_le h.ready.hN (by norm_num)

theorem Sized.movement_error (h : Sized F σ θ) :
    2 * (F.moveConst (F.outer (F.radii F.initial 11)) : ℝ) * F.N^((105:ℝ)/100) ≤
      F.weak * F.N^2 := by
  have hp := h.ready.pos
  apply (mul_le_mul_of_nonneg_right h.movement (Real.rpow_nonneg hp.le _)).trans
  unfold Scheme.weak Frame.weak
  rw [← Real.rpow_add hp, show F.pos.N ^ ((-1:ℝ)/10000) * F.N^2 =
    F.N ^ ((-1:ℝ)/10000 + 2) by rw [Real.rpow_add hp,Real.rpow_two]]
  exact Real.rpow_le_rpow_of_exponent_le h.ready.hN (by norm_num)

variable [Fintype α] [DecidableEq α]

theorem Sized.cover (h : Sized F σ θ) (hi : i ≤ 11) :
    ∃ K bad, F.Covers (F.radii F.initial i) F.threshold K ∧ bad ⊆ F.pool ∧
      (∀ z ∉ bad, F.Regular (F.radii F.initial i) F.threshold z) ∧
      (∑ T ∈ K, T.card) ≤ 3 * Fintype.card α * F.P.card ∧
      (bad.card : ℝ) ≤ (F.packConst (F.radii F.initial 11) : ℝ) *
        Fintype.card α * F.N^((2 : ℝ)/100) := by
  have hc := h.ready.nonneg.trans (F.radii_ge h.ready.nonneg i)
  have hs := F.small_mono (F.le_grow (hc.trans (F.le_outer hc))) (h.ready.small hi)
  have hle : (F.packConst (F.radii F.initial i) : ℝ) ≤ (F.packConst (F.radii F.initial 11) : ℝ) :=
    Nat.cast_le.mpr (Nat.mul_le_mul_left _
      (width_mono (mul_le_mul_of_nonneg_left (F.outer_mono
        (F.radii_mono h.ready.nonneg hi)) (by norm_num))))
  have hk := (hle.trans h.packing).trans (Real.rpow_le_rpow_of_exponent_le h.ready.hN
    (by norm_num : (9:ℝ)/10 ≤ 98/100))
  obtain ⟨K,bad,hK,hb,hr,hsize,he⟩ := F.covering_power hc hs h.ready.hN hk h.ready.width_threshold
  exact ⟨K,bad,hK,hb,hr,hsize,he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) (Real.rpow_nonneg h.ready.pos.le _))⟩

theorem Sized.exceptions (h : Sized F σ θ) (hr : r ∈ F.P) (hi : i ≤ 11) :
    ((F.exceptional (F.outer (F.radii F.initial i)) r F.cutoff).card : ℝ) ≤
      2 * (F.moveConst (F.outer (F.radii F.initial 11)) : ℝ) *
        Fintype.card α * F.N^((105 : ℝ)/100) := by
  have hc := h.ready.nonneg.trans (F.radii_ge h.ready.nonneg i)
  have hs := F.small_mono (F.le_grow (hc.trans (F.le_outer hc))) (h.ready.small hi)
  have hle := F.outer_mono (F.radii_mono h.ready.nonneg hi)
  have hm : F.moveConst (F.outer (F.radii F.initial i)) ≤
      F.moveConst (F.outer (F.radii F.initial 11)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (width_mono
      (mul_le_mul_of_nonneg_left hle (by norm_num))))
      (Nat.add_le_add (Nat.pow_le_pow_left (width_mono hle) _)
        (Nat.pow_le_pow_left (width_mono hle) _))
  apply (F.exceptional_power hr hs).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg h.ready.pos.le _)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (by norm_num)

theorem Sized.exception_sum (h : Sized F σ θ) (hi : i ≤ 10) (hξ : F.weak ≤ ξ) :
    ∑ r ∈ F.P, ((F.exceptional (F.outer (F.radii F.initial i)) r F.cutoff).card : ℝ) ≤
      ξ * Fintype.card α * F.N^3 := by
  calc
    _ ≤ ∑ _ ∈ F.P, (ξ * F.N^2 * Fintype.card α) := by
      refine sum_le_sum fun r hr => (h.exceptions hr (show i ≤ 11 by omega)).trans ?_
      rw [mul_right_comm _ (Fintype.card α : ℝ)]
      exact mul_le_mul_of_nonneg_right
        (h.movement_error.trans (mul_le_mul_of_nonneg_right hξ (sq_nonneg _))) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; unfold Scheme.N Scheme.P Frame.N; ring

theorem Sized.regular_set (h : Sized F σ θ) :
    ∃ B : ℕ → Finset α,
      (∀ r, ∀ x ∉ B r, F.Regular (F.radii F.initial 11) F.threshold (x,r)) ∧
      ∑ r ∈ F.P, ((B r).card : ℝ) ≤ F.weak * Fintype.card α * F.N := by
  obtain ⟨_,bad,_,_,hr,_,hb⟩ := h.cover (i := 11) le_rfl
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
      (∀ r, ∀ E' ≤ remove E (D r), ∀ V, F.Gate E E' V r ξ (F.radii F.initial i)) ∧
      ∑ r ∈ F.P, ((D r).card : ℝ) ≤ 4 * ξ * Fintype.card α * F.N^3 := by
  obtain ⟨K,_,hc,_,_,hk,_⟩ := h.cover (i := i) (by omega)
  let A := fun r => F.exceptional (F.outer (F.radii F.initial i)) r F.cutoff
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
        (le_of_eq (by unfold Scheme.N Scheme.P Frame.N; ring))

theorem Sized.all_gates (h : Sized F σ θ) (he : F.Respects E) (hξ : F.weak ≤ ξ) :
    ∃ D : ℕ → Finset (Arc α),
      (∀ r, ∀ i ≤ 10, ∀ E' ≤ remove E (D r), ∀ V, F.Gate E E' V r ξ (F.radii F.initial i)) ∧
      ∑ r ∈ F.P, ((D r).card : ℝ) ≤ 44 * ξ * Fintype.card α * F.N^3 := by
  choose D hg hs using fun i : Fin 11 => h.one_gate he (i := i.val) (by omega) hξ
  let T := fun r => univ.biUnion (fun i => D i r)
  refine ⟨T,?_,?_⟩
  · intro r i hi E' he'
    let j : Fin 11 := ⟨i,by omega⟩
    apply hg j r
    rintro x y ⟨p,q⟩ hp
    obtain ⟨h1,h2,h3⟩ := mem_remove.mp (he' x y hp)
    have sub : D j r ⊆ T r := subset_biUnion_of_mem (fun k => D k r) (mem_univ j)
    exact mem_remove.mpr ⟨h1, fun h => h2 (sub h), fun h => h3 (sub h)⟩
  calc
    _ ≤ ∑ i : Fin 11, ∑ r ∈ F.P, ((D i r).card : ℝ) :=
      sum_biUnion_card F.P univ (fun r i => D i r)
    _ ≤ ∑ _ : Fin 11, 4 * ξ * Fintype.card α * F.N^3 := sum_le_sum fun i _ => hs i
    _ = _ := by simp; ring

end
end Chowla.CentralLift
end

-- Chowla.CentralLift.Forbidden
/-! # Marked labels and symmetric edge choices -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
open scoped Classical
namespace Chowla.CentralLift

variable {α ι : Type*} {F : Scheme α ι} {E : Edges α} {σ θ ξ a Y : ℝ} {U : Finset α}

namespace Marked
variable (M : Marked F)

/-- The estimate takes account of both labels at each vertex. Reversal
then excludes both labels at each endpoint. -/
def Few : Prop := ∀ x, 2*((M.bad x).card : ℝ) ≤ F.N^((9:ℝ)/10)

variable [Fintype α] [DecidableEq α]

def forbidden (E : Edges α) : Finset (Arc α) :=
  univ.biUnion fun x => ((row E univ x).filter fun a =>
    a.2.1 ∈ M.bad x ∨ a.2.2 ∈ M.bad x).image (Prod.mk x)

@[simp] lemma mem_forbidden {x y : α} {p q : ℕ} :
    (x,y,p,q) ∈ M.forbidden E ↔ (p,q) ∈ E x y ∧ (p ∈ M.bad x ∨ q ∈ M.bad x) := by
  simp [forbidden]

lemma forbidden_count (h : Sized F σ θ) (he : F.Respects E) (hf : M.Few) :
    ((M.forbidden E).card : ℝ) ≤ F.weak * Fintype.card α * F.N^2 := by
  have hN := h.ready.pos
  have hpow : F.N^((9:ℝ)/10) * F.N ≤ F.weak * F.N^2 := by
    unfold Scheme.weak Frame.weak
    change _ ≤ F.N^((-1:ℝ)/10000) * F.N^2
    rw [show F.N^((9:ℝ)/10) * F.N = F.N^((9:ℝ)/10 + 1) by
      rw [Real.rpow_add hN,Real.rpow_one],
      ← Real.rpow_two F.N, ← Real.rpow_add hN]
    exact Real.rpow_le_rpow_of_exponent_le h.ready.hN (by norm_num)
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ : α, F.weak * F.N^2 := by
      refine sum_le_sum fun x _ => ?_
      refine (Nat.cast_le.mpr card_image_le).trans ?_
      let T := (row E univ x).filter fun a => a.2.1 ∈ M.bad x ∨ a.2.2 ∈ M.bad x
      have hle := (F.labelling he).delete_cost univ x (M.bad x) (M.bad x) false T
        (filter_subset _ _) (fun z hz => (mem_filter.mp hz).2.imp_right Or.inl)
      apply (Nat.cast_le.mpr hle).trans
      simp only [Bool.toNat_false,add_zero,Nat.cast_mul,← two_mul]
      exact (mul_le_mul_of_nonneg_right (hf x) hN.le).trans hpow
    _ = _ := by simp;ring

lemma all_gates (h : Sized F σ θ) (he : F.Respects E) (hf : M.Few) (hξ : F.weak ≤ ξ) :
    ∃ D : ℕ → Finset (Arc α),
      (∀ r, M.forbidden E ⊆ D r) ∧
      (∀ r, ∀ i ≤ 10, ∀ V, F.Gate E (remove E (D r)) V r ξ (F.radii F.initial i)) ∧
      ∑ r ∈ F.P, ((D r).card : ℝ) ≤ 45 * ξ * Fintype.card α * F.N^3 := by
  obtain ⟨D,hg,hcount⟩ := h.all_gates he hξ
  refine ⟨fun r => D r ∪ M.forbidden E,fun _ => subset_union_right,?_,?_⟩
  · intro r i hi V
    apply hg r i hi _ _ V
    rintro x y ⟨p,q⟩ hz
    obtain ⟨h₁,h₂,h₃⟩ := mem_remove.mp hz
    exact mem_remove.mpr ⟨h₁,fun h => h₂ (mem_union_left _ h),fun h => h₃ (mem_union_left _ h)⟩
  · calc
      _ ≤ ∑ r ∈ F.P, ((D r).card + ((M.forbidden E).card : ℝ)) :=
        sum_le_sum fun _ _ => by exact_mod_cast card_union_le _ _
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const,nsmul_eq_mul]
        have hf' := (M.forbidden_count h he hf).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hξ (Nat.cast_nonneg _))
            (sq_nonneg _))
        apply (add_le_add hcount (mul_le_mul_of_nonneg_left hf' (Nat.cast_nonneg _))).trans
        exact le_of_eq (by unfold Scheme.N Scheme.P Frame.N;ring)

end Marked
end Chowla.CentralLift
end
end

-- Chowla.CentralLift.One
/-! # A single central coefficient lift -/

noncomputable section

namespace Chowla.CentralLift.Marked

open Finset Chowla.Paths Chowla.Clusters Chowla.Lift
open scoped Classical
noncomputable section

variable {α ι : Type*} [Fintype α] [DecidableEq α]
  {F : Scheme α ι} (M : Marked F) {E : Edges α} {σ θ a Y t d β C ε : ℝ}
  {U W : Finset α} {V : ℕ → Finset α}

theorem choice (h : Sized F σ θ) (he : F.Respects E) (hf : M.Few)
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (ha : 0 < a)
    (hA : a*F.N ≤ (F.available U σ Y).card) :
    ∃ (r : ℕ) (Ds Dw : Finset (Arc α)) (B : Finset α),
      r ∈ F.available U σ Y ∧ M.forbidden E ⊆ Dw ∧
      (∀ i ≤ 10, ∀ V, F.Gate E (remove E Ds) V r θ (F.radii F.initial i)) ∧
      (∀ i ≤ 10, ∀ V, F.Gate E (remove E Dw) V r F.weak (F.radii F.initial i)) ∧
      (∀ x ∉ B, F.Regular (F.radii F.initial 11) F.threshold (x,r)) ∧
      2 * (Ds.card : ℝ) ≤ (600*θ/a) * (Y*F.N^2) ∧
      2 * (Dw.card : ℝ) ≤ (600*F.weak/a) * (Y*F.N^2) ∧
      2 * (B.card : ℝ) ≤ (600*F.weak/a) * Y := by
  obtain ⟨Ds,_,hs,hs'⟩ := M.all_gates h he hf h.ready.hθ
  obtain ⟨Dw,hm,hw,hw'⟩ := M.all_gates h he hf le_rfl
  obtain ⟨B,hb,hb'⟩ := h.regular_set
  have ht := h.ready.theta_pos
  have hw0 := h.ready.weak_pos
  have hN := h.ready.pos
  have hA' : F.available U σ Y ⊆ F.P := filter_subset _ _
  have hbb : ∑ r ∈ F.P, ((B r).card : ℝ) ≤ 50 * F.weak * Fintype.card α * F.N := by
    exact hb'.trans (by
      rw [mul_assoc (50:ℝ), mul_assoc (50:ℝ)]
      exact le_mul_of_one_le_left (by positivity) (by norm_num))
  obtain ⟨r,hr,h1,h2,h3⟩ := choose_label Ds Dw B hA' ha hN ht hw0
    (by norm_num : (0:ℝ) ≤ 50) hY hA
    (hs'.trans (by gcongr; norm_num)) (hw'.trans (by gcongr; norm_num)) hbb
  norm_num only [show (12:ℝ)*50=600 by norm_num] at h1 h2 h3
  exact ⟨r,Ds r,Dw r,B r,hr,hm r,hs r,hw r,hb r,h1,h2,h3⟩

/-- Lift at one of the primes. A small exceptional set of irregular vertices
is deleted at the end of the round. Regularity is used only when choosing
the final roots, so the starting set may include irregular vertices. -/
theorem single (h : Sized F σ θ) (he : F.Respects E) (hf : M.Few) (hroom : M.Room) (hsym : Balanced E)
    (hpos : Positions E F.X F.P Y F.Q)
    (hd : Design (1/Y) (kernel Y F.P E) U W V t d σ β)
    (hmaj : Majorant (1/Y) C ε (kernel Y F.P E))
    (hσ : C*σ ≤ t/2) (hsmall : 24 * (1 + F.J₀) * σ ≤ t^3) (hlarge : 8 ≤ t^3 * F.N)
    (hs : 600*θ/(t^3/4) < β/4) (hw : ε ≤ 600*F.weak/(t^3/4)) :
    ∃ (H : Edges α), H ≤ E ∧ Balanced H ∧
      countEdges E univ univ - countEdges H univ univ ≤
        (2 + 20*(2/d)^6) * (600*F.weak/(t^3/4)) * (Y * F.N^2) ∧
      ∃ (r : ℕ), r ∈ F.P ∧ ∃ τ : α → Coeff, Lifted F H r τ := by
  have hY := hpos.ypos
  have hN := h.ready.pos
  have hP : 0 < F.P.card := Nat.cast_pos.mp hN
  have hY' : (Fintype.card α : ℝ) ≤ 2*Y := by simpa using hpos.card_bound univ
  have ht := hd.dpos.trans_le hd.small
  have hdeg (u) (hu : u ∈ U) : t*F.N^2 ≤ (row E W u).card := by
    have h' := hd.toRight u hu
    rwa [kernel_degree hY, le_div_iff₀ (by positivity)] at h'
  have hs0 := h.ready.weak_pos.le.trans h.ready.hσ
  have hav := F.many_starts he h.ready.base_le hY' hY hN hs0 ht.le ((mass_ge hY).mp hd.left)
    W hdeg hsmall hlarge
  obtain ⟨r,Ds,Dw,B,hr,hban,hgs,hgw,hreg,h1,h2,h3⟩ := M.choice h he hf hY' (by positivity) hav
  obtain ⟨hr,hseed⟩ := mem_filter.mp hr
  have hseed' : σ*Y ≤ (F.seeds U σ r).card := by
    linarith only [hseed,mul_nonneg hs0 hY.le]
  have hsub : F.seeds U σ r ⊆ U := filter_subset _ _
  have h1' := h1.trans_lt (mul_lt_mul_of_pos_right hs (show 0 < Y * F.N^2 by positivity))
  obtain ⟨H,Z,hH,hHb,hZ,hB,hz,hcost,hpath⟩ := spread_labels hpos hsym hP hd hmaj hsub hseed'
    Ds Dw B hw hσ h1' h2 h3
  refine ⟨H,hH.trans (remove_le _ _),hHb,hcost,r,hr,?_⟩
  apply M.advance h.ready he hr hroom (fun i hi => hgs i (by omega) (V 4))
    (fun i hi => hgw (4+i) (by omega) (V 4))
    (fun {x y} hp => support_link hY hP hd (remove_le _ _) x y hp)
    (fun {x y} hp => support_link hY hP hd (remove_le _ _) x y hp)
    (fun _ hy => (mem_filter.mp hy).2) hZ (fun x hx => hreg x (hB x hx)) hpath
  · intro x y p q hp
    have hv := hz hp
    exact ⟨hv.1,hv.2,hH x y hp⟩
  · intro x y p q hp hbad
    obtain ⟨h₁,h₂,-⟩ := mem_remove.mp (hH x y hp)
    exact h₂ (hban (M.mem_forbidden.mpr ⟨h₁,Or.inr hbad⟩))

end
end Chowla.CentralLift.Marked
end

-- Chowla.CentralLift.Progress
/-! # Accumulating central corrections in the original variable -/

noncomputable section
noncomputable section
open Finset Chowla.Lift Chowla.Paths
namespace Chowla.CentralLift.Geometry

variable {α ι : Type*} {F : Geometry α ι} {E G : Edges α} {m r n : ℕ} {τ ψ : α → Coeff}
  {σ θ Y β C t d : ℝ}

abbrev start (F : Geometry α ι) : Scheme α ι := F.system 1 0

lemma sized_system (h : Sized F.start σ θ) (m : ℕ) (τ : α → Coeff) :
    Sized (F.system m τ) σ θ := by
  obtain ⟨⟨a,b,c,d,e,f,g,h⟩,i,j⟩ := h
  exact ⟨⟨a,b,c,d,e,f,g,h⟩,i,j⟩

lemma Corrects.respects (h : F.Corrects E m τ) (he : F.Respects E) :
    (F.system m τ).Respects E := by
  refine ⟨he.1,?_⟩
  intro x y p q hp
  obtain ⟨c,A,hA⟩ := he.2 hp
  obtain ⟨B,hB⟩ := (h.2 hp hA).normal
  exact ⟨c,B,A,hA,hB⟩

lemma Corrects.combine (h : F.Corrects E m τ) (hle : G ≤ E)
    (k : Lifted (F.system m τ) G r ψ) :
    F.Corrects G (m*r) (fun x => τ x + shift m (ψ x)) := by
  constructor
  · intro x i hi
    simp only [Pi.add_apply,h.1 x i hi,shift,k.1 x i hi,mul_zero,add_zero]
  intro x y p q hp c A hA
  obtain ⟨B,hB⟩ := (h.2 (hle x y hp) hA).normal
  have hl := k.2 hp (c := c) (A := B) ⟨A,hA,hB⟩
  intro i hi hd
  obtain ⟨z,hz⟩ := hl i hi hd
  refine ⟨z,?_⟩
  have hb := hB.2 i hi hd
  simp only [Pi.add_apply,Pi.sub_apply,shift,Nat.cast_mul,mul_pow] at hb hz ⊢
  linear_combination hb + (m:ℤ)^i * hz

/-- The iteration invariant. The correction is always integral in the
original variable, whereas the graph gets sparser at each step. -/
def Progress (F : Geometry α ι) (n : ℕ) (E : Edges α) : Prop :=
  ∃ (m : ℕ) (τ : α → Coeff), F.pos.Q^n ≤ m ∧ F.Corrects E m τ

theorem Progress.initial (F : Geometry α ι) (E : Edges α) : F.Progress 0 E := by
  refine ⟨1,0,by simp,fun _ _ _ => rfl,?_⟩
  intro x y p q hp c A hA i hi hd
  simp

theorem Progress.sub (h : F.Progress n E) (hle : G ≤ E) : F.Progress n G := by
  obtain ⟨m,τ,hl,hτ,h⟩ := h
  exact ⟨m,τ,hl,hτ,fun {x y _ _} hp => h (hle x y hp)⟩

theorem Respects.sub (h : F.Respects E) (hle : G ≤ E) : F.Respects G :=
  ⟨fun {x y _ _} hp => h.1 (hle x y hp),fun {x y _ _} hp => h.2 (hle x y hp)⟩

variable [Fintype α] [DecidableEq α]

theorem Progress.advance (S : Separation F) {U W : Finset α} {V : ℕ → Finset α}
    (h : F.Progress n E) (he : F.Respects E)
    (hsize : Sized F.start σ (supply t β))
    (hfew : (S.marks 1 one_pos 0).Few) (hroom : (S.marks 1 one_pos 0).Room)
    (hsym : Balanced E) (hpos : Positions E F.pos.X F.pos.P Y F.pos.Q)
    (hd : Design (1/Y) (kernel Y F.pos.P E) U W V t d σ β) (hβ : 0 < β)
    (hmaj : Majorant (1/Y) C (spectralError F.pos.N) (kernel Y F.pos.P E))
    (hσ : C*σ ≤ t/2) (hsmall : 24*(1 + F.J₀)*σ ≤ t^3) (hr : Round F.pos.N t d σ β) :
    ∃ G : Edges α, G ≤ E ∧ Balanced G ∧
      countEdges E univ univ - countEdges G univ univ ≤ stageLoss F.pos.N * (Y * F.pos.N^2) ∧
      F.Progress (n+1) G := by
  obtain ⟨m,τ,hQ,hτ⟩ := h
  have hposQ := F.pos.Qpos
  have hm : 0 < m := Nat.cast_pos.mp ((pow_pos hposQ n).trans_le hQ)
  unfold Round at hr
  obtain ⟨G,hG,hs,hc,r,hpr,ψ,hψ⟩ := (S.marks m hm τ).single
    (sized_system hsize m τ) (hτ.respects he) hfew hroom hsym hpos hd hmaj hσ hsmall
    hr.large (strong_gap (hd.dpos.trans_le hd.small) hβ) hr.major
  refine ⟨G,hG,hs,hc.trans (mul_le_mul_of_nonneg_right hr.loss
    (mul_nonneg hpos.ypos.le (sq_nonneg _))),m*r,_,?_,hτ.combine hG hψ⟩
  rw [pow_succ,Nat.cast_mul]
  exact mul_le_mul hQ (F.pos.band _ hpr).1 hposQ.le (Nat.cast_nonneg _)

end Chowla.CentralLift.Geometry
end
end

-- Chowla.CentralLift.Bound
/-! # Quantitative two-step composition on polynomially growing windows

Horizontal errors have weight one and central errors weight two. Thus
composition increases only the bound and keeps the growth exponent fixed.
-/

noncomputable section
noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift

def blend (K C : ℝ) := 2*C + K*C^2

def bump (K C : ℝ) := blend K (C^3)

variable {K C M R S T : ℝ}

lemma blend_ge (hk : 0 ≤ K) (_hc : 0 ≤ C) : 2*C ≤ blend K C :=
  le_add_of_nonneg_right (by positivity)

lemma blend_mono (hk : 0 ≤ K) (hc : 0 ≤ C) (hle : C ≤ M) : blend K C ≤ blend K M := by
  unfold blend
  gcongr

lemma bump_ge (hk : 0 ≤ K) (hc : 1 ≤ C) : C ≤ bump K C := by
  have hc' := zero_le_one.trans hc
  have hh : C ≤ C^3 := by simpa using pow_le_pow_right₀ hc (by decide : 1 ≤ 3)
  exact hh.trans ((by linarith : C^3 ≤ 2*C^3).trans (blend_ge hk (by positivity)))

lemma bump_mono (hk : 0 ≤ K) (hc : 0 ≤ C) (hle : C ≤ M) : bump K C ≤ bump K M :=
  blend_mono hk (by positivity) (pow_le_pow_left₀ hc hle 3)

variable {ι : Type*}

structure Local (C R : ℝ) (e : ι → ℝ) (g : ℝ) : Prop where
  horiz : ∀ i, |e i| ≤ C*R
  central : |g| ≤ C*R^2

variable {e f : ι → ℝ} {g j : ℝ}

lemma Local.reverse (h : Local C R e g) : Local C R (-e) (-g) :=
  ⟨fun i => by simpa using h.horiz i,by simpa using h.central⟩

lemma Local.mono (h : Local C R e g) (hr : 0 ≤ R) (hle : C ≤ M) : Local M R e g :=
  ⟨fun i => (h.horiz i).trans (by gcongr),h.central.trans (by gcongr)⟩

lemma Local.resize (h : Local C S e g) (hc : 1 ≤ C)
    (hs : 0 ≤ S) (hr : 0 ≤ R) (hle : S ≤ C*R) : Local (C^3) R e g := by
  have hc' := zero_le_one.trans hc
  constructor
  · intro i
    exact (h.horiz i).trans ((mul_le_mul_of_nonneg_left hle hc').trans
      (by rw [← mul_assoc,← sq]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (by decide : 2 ≤ 3)) hr))
  exact h.central.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hle 2) hc').trans
    (le_of_eq (by ring)))

variable [Fintype ι] {B : Bracket ι} {D : ℝ}

def cost (ι : Type*) [Fintype ι] (D : ℝ) := (Fintype.card ι:ℝ)^2 * D

lemma cost_nonneg (hD : 0 ≤ D) : 0 ≤ cost ι D := by unfold cost; positivity

lemma Local.chain (hB : B.Bounded D) (hc : 0 ≤ C) (hr : 0 ≤ R)
    (h : Local C R e g) (k : Local C R f j) :
    Local (blend (cost ι D) C) R (e+f) (g+j+B.apply e f) := by
  have hh := hB.eval (mul_nonneg hc hr) h.horiz k.horiz
  constructor
  · intro i
    rw [Pi.add_apply]
    refine (abs_add_le _ _).trans ((add_le_add (h.horiz i) (k.horiz i)).trans ?_)
    rw [← two_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (blend_ge (cost_nonneg hB.nonneg) hc) hr
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add h.central k.central)) hh).trans
  unfold blend cost
  exact le_of_eq (by ring)

structure Controlled (B : Bracket ι) (C R S : ℝ) (x y : ι → ℝ) (u v : ℝ)
    (a : Hor ι) (A : ℝ) : Prop where
  base : 1 ≤ C
  left : 1 ≤ R
  right : 1 ≤ S
  lr : S ≤ C*R
  rl : R ≤ C*S
  rep : ∃ e g, Match B x y u v a A e g ∧ Local C R e g ∧ Local C S e g

namespace Controlled
variable {x y z : ι → ℝ} {u v w A L : ℝ} {a b : Hor ι}

lemma mono (h : Controlled B C R S x y u v a A) (hle : C ≤ M) :
    Controlled B M R S x y u v a A := by
  have hr := zero_le_one.trans h.left
  have hs := zero_le_one.trans h.right
  obtain ⟨e,g,ha,hb,hc⟩ := h.rep
  exact ⟨h.base.trans hle,h.left,h.right,h.lr.trans (by gcongr),h.rl.trans (by gcongr),
    e,g,ha,hb.mono hr hle,hc.mono hs hle⟩

lemma reverse (h : Controlled B C R S x y u v a A) :
    Controlled B C S R y x v u (-a) (-A) := by
  obtain ⟨e,g,ha,hb,hc⟩ := h.rep
  exact ⟨h.base,h.right,h.left,h.rl,h.lr,-e,-g,ha.reverse,hc.reverse,hb.reverse⟩

lemma chain (hB : B.Bounded D) (h : Controlled B C R S x y u v a A)
    (k : Controlled B C S T y z v w b L) :
    Controlled B (bump (cost ι D) C) R T x z u w (a+b) (A+L+lattice B b a) := by
  have hc := zero_le_one.trans h.base
  have hr := zero_le_one.trans h.left
  have hs := zero_le_one.trans h.right
  have ht := zero_le_one.trans k.right
  have hk : 0 ≤ cost ι D := cost_nonneg hB.nonneg
  have hpow : C^2 ≤ C^3 := pow_le_pow_right₀ h.base (by decide)
  have hle : C^2 ≤ bump (cost ι D) C := hpow.trans
    ((by linarith [pow_nonneg hc 3] : C^3 ≤ 2*C^3).trans (blend_ge hk (by positivity)))
  have h₁ : C ≤ C^3 := by simpa using pow_le_pow_right₀ h.base (by decide : 1 ≤ 3)
  obtain ⟨e,g,he,her,hes⟩ := h.rep
  obtain ⟨f,j,hf,hfs,hft⟩ := k.rep
  refine ⟨h.base.trans (bump_ge hk h.base),h.left,k.right,?_,?_,
    _,_,he.chain hf,Local.chain hB (by positivity) hr (her.mono hr h₁)
      (hfs.resize h.base hs hr h.lr),
    Local.chain hB (by positivity) ht (hes.resize h.base hs ht k.rl) (hft.mono ht h₁)⟩
  · apply k.lr.trans
    apply (mul_le_mul_of_nonneg_left h.lr hc).trans
    rw [← mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_right hle hr
  apply h.rl.trans
  apply (mul_le_mul_of_nonneg_left k.rl hc).trans
  rw [← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right hle ht

lemma same (h : Controlled B C R S x y u v a A)
    (k : Controlled B C R S x y u v a L) :
    |A-L| ≤ 2*C*R^2 := by
  obtain ⟨e,g,he,her,_⟩ := h.rep
  obtain ⟨f,j,hf,hfr,_⟩ := k.rep
  rw [(he.same hf).2,mul_assoc,two_mul]
  exact (abs_sub _ _).trans (add_le_add hfr.central her.central)

lemma difference (hB : B.Bounded D) (h : Controlled B C R S x y u v a A)
    (k : Controlled B C R S x y u v b L) {Z : ℝ} (hle : R ≤ Z) :
    (∀ i, |vec (a-b) i| ≤ 2*C*Z) ∧
    |2 * B.apply x (vec (a-b)) + (A-L+lattice B a b)| ≤ blend (cost ι D) C*Z^2 := by
  have hc := zero_le_one.trans h.base
  have hr := zero_le_one.trans h.left
  obtain ⟨e,g,he,her,_⟩ := h.rep
  obtain ⟨f,j,hf,hfr,_⟩ := k.rep
  constructor
  · have hv : vec (a-b) = f-e := by
      rw [vec_sub]
      have heq := he.horiz.symm.trans hf.horiz
      calc
        _ = ((e + y + vec a) - y - e) - vec b := by abel
        _ = _ := by rw [heq]; abel
    intro i
    rw [hv,Pi.sub_apply]
    refine (abs_sub _ _).trans ((add_le_add (hfr.horiz i) (her.horiz i)).trans ?_)
    rw [← two_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  rw [he.difference hf]
  apply (abs_add_le _ _).trans
  exact (add_le_add ((abs_sub _ _).trans (add_le_add hfr.central her.central))
    (hB.eval (mul_nonneg hc hr) her.horiz hfr.horiz)).trans
    ((le_of_eq (by unfold blend cost; ring :
      C*R^2 + C*R^2 + (Fintype.card ι:ℝ)^2 * D * (C*R)^2 =
        blend (cost ι D) C * R^2)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hle 2)
        ((by positivity : 0 ≤ 2*C).trans (blend_ge (cost_nonneg hB.nonneg) hc))))

end Controlled
end Chowla.CentralLift
end
end

-- Chowla.CentralLift.Charts
/-! # Fixed horizontal and central coordinates -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift

variable {α ι : Type*} [Fintype ι]

lemma eval_add (d : ℕ) (A B : Coeff) (t : ℝ) :
    rightEval d (A+B) t = rightEval d A t + rightEval d B t := by
  simp [rightEval,coeffEval,add_mul,sum_add_distrib]

lemma eval_neg (d : ℕ) (A : Coeff) (t : ℝ) :
    rightEval d (-A) t = -rightEval d A t := by
  simp [rightEval,coeffEval]

lemma eval_shift (d a : ℕ) (A : Coeff) (t : ℝ) :
    rightEval d (shift a A) t = rightEval d A (a*t) := by
  simp only [rightEval,coeffEval,shift,Int.cast_mul,Int.cast_pow,Int.cast_natCast,mul_pow]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- Coordinates before the central corrections. The parameter H in the
auxiliary frame is unused. The physical window has radius h. -/
structure Charts (α ι : Type*) [Fintype ι] where
  pos : Frame α
  h : ℝ
  hpos : 0 < h
  B : Bracket ι
  D : ℝ
  hB : B.Bounded D
  v : α → ℕ → ι → ℝ
  z : α → ℕ → ℝ

namespace Charts
variable (G : Charts α ι)

abbrev d := G.pos.d
abbrev n := G.d + 1
abbrev X := G.pos.X
abbrev Q := G.pos.Q
abbrev P := G.pos.P
abbrev K := cost ι G.D

lemma kpos : 0 ≤ G.K := cost_nonneg G.hB.nonneg

def weight (x : α) (t : ℝ) := (1 + |t/G.h - G.X x|)^G.n

lemma weight_ge (x : α) (t : ℝ) : 1 ≤ G.weight x t :=
  one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))

lemma weight_center (x : α) : G.weight x (G.h * G.X x) = 1 := by
  simp [weight,mul_div_cancel_left₀ _ G.hpos.ne']

def jump (C : ℝ) := bump G.K (max 1 C)
def radius (C : ℝ) := G.jump (G.jump C)
def grow (C : ℝ) := 2*G.radius C

lemma jump_ge (C : ℝ) : max 1 C ≤ G.jump C := bump_ge G.kpos (le_max_left _ _)
lemma jump_large (C : ℝ) : C ≤ G.jump C := (le_max_right _ _).trans (G.jump_ge C)
lemma jump_mono : Monotone G.jump := fun _ _ h =>
  bump_mono G.kpos (zero_le_one.trans (le_max_left _ _)) (max_le_max_left _ h)
lemma radius_ge (C : ℝ) : 1 ≤ G.radius C := (le_max_left _ _).trans (G.jump_ge _)
lemma radius_large (C : ℝ) : C ≤ G.radius C := (G.jump_large C).trans (G.jump_large _)
lemma radius_mono : Monotone G.radius := G.jump_mono.comp G.jump_mono
lemma grow_ge (C : ℝ) : G.radius C ≤ G.grow C := by unfold grow; linarith [G.radius_ge C]
lemma grow_mono : Monotone G.grow := fun _ _ h =>
  mul_le_mul_of_nonneg_left (G.radius_mono h) (by norm_num)

/-- A composed right polynomial may have acquired an integral constant
through the alternating product of two horizontal right translations. -/
def Compare (C : ℝ) (x y : α) (a b : ℕ) (c : Hor ι) (A : Coeff) : Prop :=
  ∃ k : ℤ, ∀ t : ℝ, Controlled G.B C (G.weight x (a*t)) (G.weight y (b*t))
    (vectorEval G.d (G.v x) (a*t)) (vectorEval G.d (G.v y) (b*t))
    (coeffEval G.d (G.z x) (a*t)) (coeffEval G.d (G.z y) (b*t))
    c (rightEval G.d A t + k)

namespace Compare
variable {G} {C M : ℝ} {x y z : α} {a b r : ℕ} {c e : Hor ι} {A L : Coeff}

lemma mono (h : G.Compare C x y a b c A) (hle : C ≤ M) : G.Compare M x y a b c A := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun t => (hk t).mono hle⟩

lemma reverse (h : G.Compare C x y a b c A) : G.Compare C y x b a (-c) (-A) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨-k,fun t => ?_⟩
  simpa only [eval_neg,Int.cast_neg,neg_add] using (hk t).reverse

lemma dilate (h : G.Compare C x y a b c A) (r : ℕ) :
    G.Compare C x y (a*r) (b*r) c (shift r A) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,fun t => ?_⟩
  simpa only [eval_shift,Nat.cast_mul,mul_assoc] using hk (r*t)

lemma chain (h : G.Compare C x y a b c A) (k : G.Compare C y z b r e L) :
    G.Compare (G.jump C) x z a r (c+e) (A+L) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  refine ⟨i+j+lattice G.B e c,fun t => ?_⟩
  have h' := Controlled.chain G.hB ((hi t).mono (le_max_right 1 C))
    ((hj t).mono (le_max_right 1 C))
  rw [eval_add,Int.cast_add,Int.cast_add,
    show rightEval G.d A t + rightEval G.d L t +
        (i + (j:ℝ) + lattice G.B e c) =
      rightEval G.d A t + i + (rightEval G.d L t + j) + lattice G.B e c by ring]
  exact h'

end Compare
end Charts

def digits (C : ℝ) := ⌈C+1⌉₊
def paletteSize (ι : Type*) [Fintype ι] (C : ℝ) := (2 * digits C + 1)^Fintype.card ι

def box (C : ℝ) (v : ι → ℝ) : Finset (Hor ι) := by
  classical
  exact Fintype.piFinset fun i => Icc (⌊v i⌋ - digits C) (⌊v i⌋ + digits C)

lemma box_card (C : ℝ) (v : ι → ℝ) : (box C v).card = paletteSize ι C := by
  classical
  have hi (i : ι) :
      (Icc (⌊v i⌋ - digits C) (⌊v i⌋ + digits C)).card = 2*digits C + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [box,Fintype.card_piFinset,hi,prod_const,card_univ,paletteSize]

lemma palette_mono {C R : ℝ} (h : C ≤ R) : paletteSize ι C ≤ paletteSize ι R := by
  unfold paletteSize
  have hd : digits C ≤ digits R := Nat.ceil_mono (by linarith)
  gcongr

lemma mem_box {C : ℝ} {v : ι → ℝ} {c : Hor ι} (h : ∀ i, |v i - c i| ≤ C) : c ∈ box C v := by
  classical
  apply Fintype.mem_piFinset.mpr
  intro i
  have hh := abs_le.mp (h i)
  have hs : C+1 ≤ (digits C:ℝ) := Nat.le_ceil _
  have hi := Int.floor_le (v i)
  have hj := Int.lt_floor_add_one (v i)
  apply mem_Icc.mpr
  constructor
  · exact_mod_cast (show (⌊v i⌋:ℝ) - digits C ≤ c i by linarith)
  exact_mod_cast (show (c i:ℝ) ≤ (⌊v i⌋:ℝ) + digits C by linarith)

namespace Charts
variable (G : Charts α ι)

def Comp (C : ℝ) (u v : Pt α) (c : Hor ι) (A : Coeff) : Prop :=
  |G.pos.loc u - G.pos.loc v| ≤ C*G.Q ∧ Degree G.d A ∧
    G.Compare C u.1 v.1 v.2 u.2 c A

def Branch (C : ℝ) (u v : Pt α) (a : ℕ) (c : Hor ι) (A : Coeff) : Prop :=
  u.2 ∈ G.P ∧ v.2 ∈ G.P ∧ a ∈ G.P ∧ Degree G.d A ∧
    G.Compare (G.radius C) u.1 v.1 (v.2*a) (u.2*a) c A

def offset (u v : Pt α) :=
  vectorEval G.d (G.v u.1) (G.h * G.X u.1) -
    vectorEval G.d (G.v v.1) (u.2 * (G.h * G.X u.1 / v.2))

variable {G} {u v : Pt α} {C : ℝ} {a : ℕ} {c : Hor ι} {A : Coeff}

lemma Branch.test (h : G.Branch C u v a c A) :
    ∃ k : ℤ, ∀ t : ℝ, Controlled G.B (G.radius C)
      (G.weight u.1 (v.2*t)) (G.weight v.1 (u.2*t))
      (vectorEval G.d (G.v u.1) (v.2*t)) (vectorEval G.d (G.v v.1) (u.2*t))
      (coeffEval G.d (G.z u.1) (v.2*t)) (coeffEval G.d (G.z v.1) (u.2*t))
      c (rightEval G.d A (t/a) + k) := by
  obtain ⟨_,_,ha,_,k,hk⟩ := h
  have ha' : (a:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.pos.prime _ ha).ne_zero
  refine ⟨k,fun t => ?_⟩
  simpa only [Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ ha'] using hk (t/a)

lemma Branch.color (h : G.Branch C u v a c A) : c ∈ box (G.radius C) (G.offset u v) := by
  have hp : (v.2:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.pos.prime _ h.2.1).ne_zero
  obtain ⟨k,hk⟩ := h.test
  have hw := hk (G.h * G.X u.1 / v.2)
  rw [mul_div_cancel₀ _ hp,G.weight_center] at hw
  obtain ⟨e,g,he,hb,_⟩ := hw.rep
  apply mem_box
  intro i
  have hh := congrFun he.horiz i
  unfold offset
  simp only [Pi.add_apply,Pi.sub_apply,vec] at hh ⊢
  rw [hh,add_sub_right_comm,add_sub_cancel_right,add_sub_cancel_right]
  simpa using hb.horiz i

end Charts

section
variable {A B : Coeff} {d : ℕ}

lemma Degree.shifted (h : Degree d A) (a : ℕ) : Degree d (shift a A) := by
  intro i hi
  simp [shift,h i hi]

lemma Degree.neg (h : Degree d A) : Degree d (-A) := by
  intro i hi
  simp [h i hi]

lemma Degree.add (h : Degree d A) (k : Degree d B) : Degree d (A+B) := by
  intro i hi
  simp [h i hi,k i hi]

lemma Degree.sub (h : Degree d A) (k : Degree d B) : Degree d (A-B) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

namespace Charts.Comp
variable {G : Charts α ι}
    {u v w : Pt α} {C M : ℝ} {c e f : Hor ι}

lemma mono (h : G.Comp C u v c A) (hle : C ≤ M) : G.Comp M u v c A :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hle G.pos.Qpos.le),h.2.1,h.2.2.mono hle⟩

lemma reverse (h : G.Comp C u v c A) : G.Comp C v u (-c) (-A) :=
  ⟨(abs_sub_comm _ _).le.trans h.1,h.2.1.neg,h.2.2.reverse⟩

lemma two (hu : u.2 ∈ G.P) (hv : v.2 ∈ G.P) (hw : w.2 ∈ G.P)
    (h : G.Comp C u w c A) (k : G.Comp C v w e B) :
    G.Branch C u v w.2 (c-e) (shift v.2 A - shift u.2 B) := by
  refine ⟨hu,hv,hw,(h.2.1.shifted _).sub (k.2.1.shifted _),?_⟩
  have h₁ := h.2.2.dilate v.2
  have h₂ := (k.2.2.dilate u.2).reverse
  rw [Nat.mul_comm w.2 v.2] at h₁
  rw [Nat.mul_comm v.2 u.2,Nat.mul_comm w.2 u.2] at h₂
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact (h₁.chain h₂).mono (G.jump_large _)

lemma three {x x' y y' : α} {p q r s : ℕ} {D : Coeff}
    (hp : p ∈ G.P) (_hq : q ∈ G.P) (hr : r ∈ G.P) (hs : s ∈ G.P)
    (h : G.Comp C (x,p) (y,q) c D) (k : G.Comp C (x',p) (y',q) e B)
    (l : G.Comp C (x,r) (x',s) f A) :
    G.Branch C (y,r) (y',s) p (f-c+e) (shift q A - shift s D + shift r B) := by
  refine ⟨hr,hs,hp,((l.2.1.shifted _).sub (h.2.1.shifted _)).add (k.2.1.shifted _),?_⟩
  have h₁ := (h.2.2.dilate s).reverse
  have h₂ := l.2.2.dilate q
  have h₃ := k.2.2.dilate r
  dsimp only at h₁ h₂ h₃
  rw [Nat.mul_comm p s,Nat.mul_comm q s] at h₁
  rw [Nat.mul_comm q r,Nat.mul_comm p r] at h₃
  rw [sub_eq_neg_add,sub_eq_neg_add]
  exact (h₁.chain h₂).chain (h₃.mono (G.jump_large _))

end Charts.Comp
end
end Chowla.CentralLift
end
end

-- Chowla.CentralLift.Rigidity
/-! # Interpolation on physical windows and division of branch coefficients -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift

variable {A B : Coeff} {a b d : ℕ}

def plusConst (A : Coeff) (k : ℤ) : Coeff := A + (fun i => if i = 0 then k else 0)

lemma plusConst_eval (d : ℕ) (A : Coeff) (k : ℤ) (t : ℝ) :
    rightEval d (plusConst A k) t = rightEval d A t + k := by
  rw [plusConst,eval_add]
  simp [rightEval,coeffEval]

lemma compare_scaled {k l : ℤ} {C R H : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ t : ℝ, |t-C| ≤ R →
      |(rightEval d A (t/a)+k) - (rightEval d B (t/b)+l)| ≤ H)
    (hw : ((a:ℝ)*b) * max 1 (Poly.interpolation d * H) < R) :
    ∀ i : ℕ, 0 < i → i ≤ d → A i * (b:ℤ)^i = B i * (a:ℤ)^i := by
  intro i hi hd
  have hh := Poly.compare_integer (i := i) (c := C) ha hb
    (plusConst A k) (plusConst B l) d
    (by simpa only [rightEval] using
      (show ∀ t : ℝ, |t-C| ≤ R →
        |rightEval d (plusConst A k) (t/a) - rightEval d (plusConst B l) (t/b)| ≤ H by
        simpa only [plusConst_eval] using h)) hw hi hd
  simp only [plusConst,Pi.add_apply,ite_eq_right hi.ne',add_zero] at hh
  exact_mod_cast hh

lemma descend_pair (hcop : Nat.Coprime a b) (hA : Degree d A) (hB : Degree d B)
    (h : ∀ i : ℕ, 0 < i → i ≤ d → A i * (b:ℤ)^i = B i * (a:ℤ)^i) :
    ∃ D : Coeff, Degree d D ∧ A = shift a D ∧
      ∀ i : ℕ, 0 < i → i ≤ d → A i = (a:ℤ)^i * D i ∧ B i = (b:ℤ)^i * D i := by
  let U (i : ℕ) := (a^i).gcdA (b^i)
  let V (i : ℕ) := (a^i).gcdB (b^i)
  let D : Coeff := fun i => if i = 0 then A i else U i * A i + V i * B i
  have hD : Degree d D := by
    intro i hi
    simp [D,hA i hi,hB i hi]
  have he (i : ℕ) (hi : 0 < i) (hd : i ≤ d) :
      A i = (a:ℤ)^i * D i ∧ B i = (b:ℤ)^i * D i := by
    have hbez : (a:ℤ)^i * U i + (b:ℤ)^i * V i = 1 := by
      rw [← Int.natCast_pow, ← Int.natCast_pow, ← Nat.gcd_eq_gcd_ab,
        (hcop.pow i i).gcd_eq_one, Int.natCast_one]
    simp only [D,ite_eq_right hi.ne']
    constructor
    · linear_combination V i * h i hi hd - A i * hbez
    linear_combination -U i * h i hi hd - B i * hbez
  refine ⟨D,hD,?_,he⟩
  funext i
  by_cases hi : i = 0
  · simp [shift,D,hi]
  by_cases hd : i ≤ d
  · exact (he i (Nat.pos_of_ne_zero hi) hd).1
  rw [hA i (lt_of_not_ge hd),hD.shifted a i (lt_of_not_ge hd)]

lemma eval_unshift (ha : 0 < a) (A : Coeff) (t : ℝ) :
    rightEval d (shift a A) (t/a) = rightEval d A t := by
  rw [eval_shift,mul_div_cancel₀ _ (show (a:ℝ) ≠ 0 by positivity)]

/-- Truncation above d does not change the evaluation used on an edge. -/
def truncate (d : ℕ) (A : Coeff) : Coeff := fun i => if i ≤ d then A i else 0

lemma degree_truncate (d : ℕ) (A : Coeff) : Degree d (truncate d A) :=
  fun _ hi => ite_eq_right (not_le.mpr hi)

lemma eval_truncate (d : ℕ) (A : Coeff) (t : ℝ) :
    rightEval d (truncate d A) t = rightEval d A t := by
  unfold rightEval coeffEval
  refine sum_congr rfl fun i hi => ?_
  simp only [truncate,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma descend_pair_all (ha : 0 < a) (hcop : Nat.Coprime a b)
    (h : ∀ i : ℕ, 0 < i → i ≤ d → A i * (b:ℤ)^i = B i * (a:ℤ)^i) :
    ∃ D : Coeff, ∀ t : ℝ, rightEval d A (t/a) = rightEval d D t := by
  have he (i : ℕ) (hi : 0 < i) (hd : i ≤ d) :
      truncate d A i * (b:ℤ)^i = truncate d B i * (a:ℤ)^i := by
    simpa only [truncate,ite_eq_left hd] using h i hi hd
  obtain ⟨D,_,hD,_⟩ := descend_pair hcop (degree_truncate d A) (degree_truncate d B) he
  exact ⟨D,fun t => by rw [← eval_truncate,hD,eval_unshift ha]⟩

namespace Charts
variable {α ι : Type*} [Fintype ι] {G : Charts α ι}
variable {x y : α} {c : Hor ι} {C : ℝ}

lemma weight_small (G : Charts α ι) {q : ℕ} {t : ℝ} (hq : 0 < q)
    (h : |t - G.h * G.X x / q| ≤ G.h / q) : G.weight x (q*t) ≤ 2^G.n := by
  have hq' : 0 < (q:ℝ) := by positivity
  have hh := G.hpos
  have he : q*t/G.h - G.X x = (q/G.h) * (t - G.h*G.X x/q) := by field_simp
  unfold weight
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < (q:ℝ)/G.h)]
  apply pow_le_pow_left₀ (by positivity)
  have hl := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (q:ℝ)/G.h)
  rw [show (q:ℝ)/G.h * (G.h/q) = 1 by field_simp] at hl
  linarith

lemma Compare.location (h : G.Compare C x y a b c A) (ha : a ∈ G.P) :
    |G.pos.loc (x,b) - G.pos.loc (y,a)| ≤ (2*C)*G.Q := by
  obtain ⟨k,hk⟩ := h
  have hp : 0 < (a:ℝ) := by exact_mod_cast (G.pos.prime _ ha).pos
  have hh := G.hpos
  have hw := hk (G.h*G.X x/a)
  rw [mul_div_cancel₀ _ hp.ne',G.weight_center] at hw
  have hc := zero_le_one.trans hw.base
  have hr := hw.lr
  rw [mul_one] at hr
  let z := b*(G.h*G.X x/a)/G.h - G.X y
  have hz : |z| ≤ C := by
    apply le_trans _ hr
    change _ ≤ (1+|z|)^G.n
    exact (le_add_of_nonneg_left zero_le_one).trans
      (by simpa using pow_le_pow_right₀ (show 1 ≤ 1+|z| by simp) (show 1 ≤ G.n by unfold n; omega))
  change |(b:ℝ)*G.X x - a*G.X y| ≤ _
  rw [show (b:ℝ)*G.X x - a*G.X y = z*a by unfold z; field_simp,
    abs_mul,abs_of_pos hp]
  exact (mul_le_mul hz (G.pos.band _ ha).2 hp.le hc).trans (le_of_eq (by ring))

end Charts
end Chowla.CentralLift
end
end

-- Chowla.CentralLift.Descent
/-! # Descent from two equally coloured branches -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift.Charts

variable {α ι : Type*} [Fintype ι] {G : Charts α ι}
variable {u v : Pt α} {C L : ℝ} {a b : ℕ} {c : Hor ι} {A B : Coeff}

/-- The natural local interpolation test needs h large compared with Q³. -/
def Wide (G : Charts α ι) (L : ℝ) :=
  (2*G.Q)^2 * max 1 (Poly.interpolation G.d * (2*G.radius L*(2^G.n)^2)) < G.h / (2*G.Q)

lemma Wide.for_labels (h : G.Wide L) {q : ℕ} (ha : a ∈ G.P) (hb : b ∈ G.P) (hq : q ∈ G.P) :
    ((a:ℝ)*b) * max 1 (Poly.interpolation G.d * (2*G.radius L*(2^G.n)^2)) < G.h / q := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (G.pos.prime _ hq).pos
  have hle : (a:ℝ)*b ≤ (2*G.Q)^2 := by
    rw [sq]
    exact mul_le_mul (G.pos.band _ ha).2 (G.pos.band _ hb).2
      (Nat.cast_nonneg _) (mul_nonneg (by norm_num) G.pos.Qpos.le)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (zero_le_one.trans (le_max_left _ _)))
    (h.trans_le (div_le_div_of_nonneg_left G.hpos.le hq' (G.pos.band _ hq).2))

lemma Branch.descend (hw : G.Wide L) (hle : C ≤ L) (hne : a ≠ b)
    (h : G.Branch C u v a c A) (k : G.Branch C u v b c B) :
    ∃ D, G.Comp (G.grow C) u v c D ∧
      ∀ i : ℕ, 0 < i → i ≤ G.d → A i = (a:ℤ)^i * D i ∧ B i = (b:ℤ)^i * D i := by
  have ha := G.pos.prime _ h.2.2.1
  have hb := G.pos.prime _ k.2.2.1
  have hq := G.pos.prime _ h.2.1
  obtain ⟨i,hi⟩ := h.test
  obtain ⟨j,hj⟩ := k.test
  have he : ∀ t, |t-G.h*G.X u.1/v.2| ≤ G.h/v.2 →
      |(rightEval G.d A (t/a) + i) - (rightEval G.d B (t/b) + j)| ≤
        2*G.radius L*(2^G.n)^2 := by
    intro t ht
    have hl := G.weight_small hq.pos ht
    have hh := G.radius_mono hle
    have hn := zero_le_one.trans (G.radius_ge L)
    exact ((hi t).same (hj t)).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hh (by norm_num))
      (pow_le_pow_left₀ (zero_le_one.trans (G.weight_ge _ _)) hl 2)
      (sq_nonneg _) (by positivity))
  have hm := compare_scaled ha.pos hb.pos he (hw.for_labels h.2.2.1 k.2.2.1 h.2.1)
  obtain ⟨D,hD,hA,heq⟩ := descend_pair ((Nat.coprime_primes ha hb).mpr hne)
    h.2.2.2.1 k.2.2.2.1 hm
  have hd : G.Compare (G.radius C) u.1 v.1 v.2 u.2 c D := by
    refine ⟨i,fun t => ?_⟩
    simpa only [hA,eval_unshift ha.pos] using hi t
  exact ⟨D,⟨hd.location h.2.1,hD,hd.mono (G.grow_ge C)⟩,heq⟩

/-- A concrete comparison geometry, with a finite palette chosen by
looking at the first endpoint of each ordered pair. -/
def geometry (G : Charts α ι) (C L : ℝ) (hC : 1/10 ≤ C) (hw : G.Wide L) :
    Geometry α ι where
  pos := G.pos
  base := C
  limit := L
  grow := G.grow
  base_ge := hC
  grows := fun {_} _ => (G.radius_large _).trans (G.grow_ge _)
  monotone := G.grow_mono
  Comp := G.Comp
  degree := fun {_ _ _ _ _} h => h.2.1
  location := fun {_ _ _ _ _} h => h.1
  extend := fun {_ _ _ _ _ _} h le => h.mono le
  reverse := fun {_ _ _ _ _} h => h.reverse
  Branch := G.Branch
  palette := fun R u v => box (G.radius R) (G.offset u v)
  J := paletteSize ι (G.radius L)
  J₀ := paletteSize ι (G.radius C)
  colors := fun {_ _ _ _ _ _} _ h => h.color
  color_cap := fun {_} h u v => (box_card _ _).le.trans (palette_mono (G.radius_mono h))
  initial_cap := fun _ _ => (box_card _ _).le
  two := fun {_ _ _ _ _ _ _ _} _ hu hv ha h k => Comp.two hu hv ha h k
  three := fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ hp hq hr hs h k l =>
    Comp.three hp hq hr hs h k l
  descend := by
    intro R u v a b c A B hr ha hb hne h k
    obtain ⟨D,hD,he⟩ := Branch.descend hw hr hne h k
    exact ⟨c,D,hD,he⟩

end Chowla.CentralLift.Charts

namespace Chowla.CentralLift

variable {α ι : Type*} [Fintype ι]

def form (B : Bracket ι) (c : Hor ι) : Hor ι := fun i => 2 * ∑ j, B.M i j * c j

def linear (a : Hor ι) (x : ι → ℝ) := ∑ i, (a i:ℝ)*x i

lemma linear_form (B : Bracket ι) (c : Hor ι) (x : ι → ℝ) :
    linear (form B c) x = 2 * B.apply x (vec c) := by
  simp only [linear,form,Bracket.apply,vec,Int.cast_mul,Int.cast_sum,Int.cast_ofNat,
    mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

@[simp] lemma linear_zero (x : ι → ℝ) : linear 0 x = 0 := by simp [linear]

lemma form_bound {B : Bracket ι} {D R : ℝ} {c : Hor ι} (hB : B.Bounded D)
    (hc : ∀ i, |vec c i| ≤ R) : ∀ i, |(form B c i:ℝ)| ≤ 2*(Fintype.card ι:ℝ)*(D*R) := by
  intro i
  have hh : |∑ j, (B.M i j:ℝ) * (c j:ℝ)| ≤ (Fintype.card ι:ℝ)*(D*R) := by
    apply (abs_sum_le_sum_abs _ _).trans
    have h := sum_le_sum (s := univ) fun j _ => show |(B.M i j:ℝ) * (c j:ℝ)| ≤ D*R by
      rw [abs_mul]
      exact mul_le_mul (hB i j) (hc j) (abs_nonneg _) hB.nonneg
    simpa using h
  simp only [form,Int.cast_mul,Int.cast_ofNat,Int.cast_sum,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

namespace Charts
variable (G : Charts α ι)

def ceiling (L : ℝ) := G.jump (G.radius L)
def height (L : ℝ) := 2*(Fintype.card ι:ℝ)*(G.D*(2*G.ceiling L*2^G.n))
def accuracy (L : ℝ) := blend G.K (G.ceiling L)*(2^G.n)^2

def test (x : α) (a : Hor ι) (t : ℝ) := linear a (vectorEval G.d (G.v x) t)

/-- The numerical requirement for pairs of products of at most two labels. -/
def Long (L : ℝ) := (2*G.Q)^4 * max 1 (Poly.interpolation G.d * (2*G.accuracy L)) < G.h

lemma acc_nonneg (L : ℝ) : 0 ≤ G.accuracy L := by
  have hc : 0 ≤ G.ceiling L := zero_le_one.trans ((le_max_left _ _).trans (G.jump_ge _))
  have hk := G.kpos
  unfold accuracy blend
  positivity

lemma long_pair {L : ℝ} (h : G.Long L) {p q : ℕ} (hp : p ∈ G.P) (hq : q ∈ G.P) :
    ((p*q:ℕ):ℝ)*(p*q:ℕ) * max 1 (Poly.interpolation G.d * G.accuracy L) < G.h := by
  have h₁ : ((p*q:ℕ):ℝ) ≤ (2*G.Q)^2 := by
    rw [Nat.cast_mul,sq]
    exact mul_le_mul (G.pos.band _ hp).2 (G.pos.band _ hq).2
      (Nat.cast_nonneg _) (mul_nonneg (by norm_num) G.pos.Qpos.le)
  apply lt_of_le_of_lt _ h
  rw [← sq,show (2*G.Q)^4 = ((2*G.Q)^2)^2 by ring]
  have ha := G.acc_nonneg L
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2)
    (max_le_max le_rfl (mul_le_mul_of_nonneg_left (by linarith)
      (zero_le_one.trans (Poly.interpolation_ge _))))
    (zero_le_one.trans (le_max_left _ _)) (sq_nonneg _)

end Charts
end Chowla.CentralLift
end
end

-- Chowla.Paths.CentralStage
/-! # Parameter choices for the coloured central lifting argument

The initial cutoff depends on the number of colours at the first radius.
The later radii only affect packing, movement and the room for avoiding
the forbidden labels. Those costs are paid at separate powers of N.
-/

noncomputable section
noncomputable section
open Filter Chowla.Clusters Chowla.CentralLift
namespace Chowla.Paths

variable {N C c a d J σ θ t D α w e : ℝ}

/-- The initial two-edge paths are grouped by horizontal sum. -/
theorem central_small (hc : 1 ≤ C) (hp : 0 < c) (hc₁ : 192*c ≤ 1)
    (hd : 0 < d) (hd1 : d ≤ 1) (hj : 0 ≤ J) :
    24 * (1 + J) * testCut C c d J ≤ (side C d / 2) ^ 3 := by
  have he : 24 * (1 + J) * testCut C c d J = 24 * testCut C c d 0 := by
    unfold testCut
    have h : 0 < 1 + J := by positivity
    field_simp
    ring
  rw [he]
  exact stage_small hc hp hc₁ hd hd1 le_rfl

theorem eventually_central_stage (hc : 1 ≤ C) (hp : 0 < c) (hc₁ : 192*c ≤ 1)
    (ha : a * 1557 < 1/20000) :
    ∀ᶠ N : ℝ in atTop, ∀ d J, 0 < d → d ≤ 1 → 0 ≤ J → (1+J)*d ≤ 1 → N ^ (-a) ≤ 8*d →
      let σ := testCut C c d J
      let t := side C d / 2
      let D := floorDeg C d σ / 2
      let α := t ^ 3 / 4
      let θ := α * (beta C d σ / 2) / 3000
      let w := N ^ (-(1:ℝ)/10000)
      24 * (1+J) * σ ≤ t^3 ∧ StageParams N t D σ α θ w (600*w/α) := by
  filter_upwards [eventually_stage hc hp hc₁ ha] with N h
  exact fun d J hd hd1 hj hj' hdens =>
    ⟨central_small hc hp hc₁ hd hd1 hj, h d J hd hd1 hj hj' hdens⟩

theorem colour_budget (hN : 1 ≤ N) (hbig : 2 ≤ N^((3:ℝ)/10000)) :
    2 * N^((9:ℝ)/10) * N^((4:ℝ)/100) < N^((989:ℝ)/1000) := by
  have hpos := zero_lt_one.trans_le hN
  have hgt : 1 < N := by
    by_contra! h
    rw [le_antisymm h hN, Real.one_rpow] at hbig
    norm_num at hbig
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hpos.le ((9:ℝ)/10)))
      (Real.rpow_nonneg hpos.le ((4:ℝ)/100))) ?_
  rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
  exact Real.rpow_lt_rpow_of_exponent_lt hgt (by norm_num)

variable {A ι : Type*} {F : Scheme A ι}

theorem StageParams.central_sized (h : StageParams F.N t D σ α θ F.weak e)
    (hN : 1 ≤ F.N) (hbig : 2 ≤ F.N^((3:ℝ)/10000))
    (hsmall : F.Small (F.grow (F.outer (F.radii F.initial 11))))
    (hw : (Chowla.Clusters.width F.limit : ℝ) ≤ F.N^((4:ℝ)/100))
    (hj : (F.J : ℝ) ≤ F.N^((9:ℝ)/10))
    (hpack : (F.packConst (F.radii F.initial 11) : ℝ) ≤ F.N^((9 : ℝ)/10))
    (hmove : 2 * (F.moveConst (F.outer (F.radii F.initial 11)) : ℝ) ≤ F.N^((9 : ℝ)/10)) :
    Chowla.CentralLift.Sized F σ θ := by
  have hb := F.le_grow (by linarith [F.base_ge] : 0 ≤ F.base)
  refine ⟨⟨hb,hN,hbig,hsmall,?_,h.start,h.strong,h.fraction⟩,hpack,hmove⟩
  unfold Scheme.occupancy
  rw [Nat.cast_mul,← mul_assoc]
  apply lt_of_le_of_lt _ (colour_budget hN hbig)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hj (by norm_num)) hw
    (Nat.cast_nonneg _) (by positivity)

theorem central_room [Fintype A] [DecidableEq A] (M : Marked F)
    (hN : 1 ≤ F.N) (hbig : 2 ≤ F.N^((3:ℝ)/10000))
    (hw : (Chowla.Clusters.width F.limit : ℝ) ≤ F.N^((4:ℝ)/100))
    (hbad : ∀ x, ((M.bad x).card : ℝ) ≤ F.N^((9:ℝ)/10) / 2) : M.Room := by
  intro x y
  have h₁ : 1 ≤ F.N^((9:ℝ)/10) := Real.one_le_rpow hN (by norm_num)
  have h₂ : 1 + ((M.bad x).card : ℝ) + (M.bad y).card ≤ 2 * F.N^((9:ℝ)/10) := by
    linarith [hbad x, hbad y]
  exact (mul_le_mul h₂ hw (Nat.cast_nonneg _) (by linarith)).trans_lt
    ((colour_budget hN hbig).trans_le (Real.rpow_le_rpow_of_exponent_le hN (show (989:ℝ)/1000 ≤ 995/1000 by norm_num)))

end Chowla.Paths
end
end
