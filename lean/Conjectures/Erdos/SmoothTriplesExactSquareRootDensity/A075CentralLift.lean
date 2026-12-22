import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A049PrimeTwist
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A056Lift
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A057Lift
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A066CentralLift

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.CentralLift.Colors
/-! # Initial clusters from two-step walks grouped by horizontal sum -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Clusters ArrayChowla.Lift
open scoped Classical
namespace ArrayChowla.CentralLift.Scheme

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

end ArrayChowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Starts
/-! # Initial clusters from two-step walks grouped by horizontal sum -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Clusters ArrayChowla.Lift
open scoped Classical
namespace ArrayChowla.CentralLift.Scheme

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

end ArrayChowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Gates
/-! # Simultaneous transport and regularity over all radii -/

noncomputable section

namespace ArrayChowla.CentralLift

open Finset ArrayChowla.Clusters ArrayChowla.Lift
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
end ArrayChowla.CentralLift
end

-- Chowla.CentralLift.Forbidden
/-! # Marked labels and symmetric edge choices -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Clusters ArrayChowla.Lift
open scoped Classical
namespace ArrayChowla.CentralLift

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
end ArrayChowla.CentralLift
end
end

-- Chowla.CentralLift.One
/-! # A single central coefficient lift -/

noncomputable section

namespace ArrayChowla.CentralLift.Marked

open Finset ArrayChowla.Paths ArrayChowla.Clusters ArrayChowla.Lift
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
end ArrayChowla.CentralLift.Marked
end

-- Chowla.Paths.CentralStage
/-! # Parameter choices for the coloured central lifting argument

The initial cutoff depends on the number of colours at the first radius.
The later radii only affect packing, movement and the room for avoiding
the forbidden labels. Those costs are paid at separate powers of N.
-/

noncomputable section
noncomputable section
open Filter ArrayChowla.Clusters ArrayChowla.CentralLift
namespace ArrayChowla.Paths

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
    (hw : (ArrayChowla.Clusters.width F.limit : ℝ) ≤ F.N^((4:ℝ)/100))
    (hj : (F.J : ℝ) ≤ F.N^((9:ℝ)/10))
    (hpack : (F.packConst (F.radii F.initial 11) : ℝ) ≤ F.N^((9 : ℝ)/10))
    (hmove : 2 * (F.moveConst (F.outer (F.radii F.initial 11)) : ℝ) ≤ F.N^((9 : ℝ)/10)) :
    ArrayChowla.CentralLift.Sized F σ θ := by
  have hb := F.le_grow (by linarith [F.base_ge] : 0 ≤ F.base)
  refine ⟨⟨hb,hN,hbig,hsmall,?_,h.start,h.strong,h.fraction⟩,hpack,hmove⟩
  unfold Scheme.occupancy
  rw [Nat.cast_mul,← mul_assoc]
  apply lt_of_le_of_lt _ (colour_budget hN hbig)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hj (by norm_num)) hw
    (Nat.cast_nonneg _) (by positivity)

theorem central_room [Fintype A] [DecidableEq A] (M : Marked F)
    (hN : 1 ≤ F.N) (hbig : 2 ≤ F.N^((3:ℝ)/10000))
    (hw : (ArrayChowla.Clusters.width F.limit : ℝ) ≤ F.N^((4:ℝ)/100))
    (hbad : ∀ x, ((M.bad x).card : ℝ) ≤ F.N^((9:ℝ)/10) / 2) : M.Room := by
  intro x y
  have h₁ : 1 ≤ F.N^((9:ℝ)/10) := Real.one_le_rpow hN (by norm_num)
  have h₂ : 1 + ((M.bad x).card : ℝ) + (M.bad y).card ≤ 2 * F.N^((9:ℝ)/10) := by
    linarith [hbad x, hbad y]
  exact (mul_le_mul h₂ hw (Nat.cast_nonneg _) (by linarith)).trans_lt
    ((colour_budget hN hbig).trans_le (Real.rpow_le_rpow_of_exponent_le hN (show (989:ℝ)/1000 ≤ 995/1000 by norm_num)))

end ArrayChowla.Paths
end
end

-- Chowla.Lift.Gates
/-! # Simultaneous transport and regularity over all radii -/

noncomputable section

namespace ArrayChowla.Lift

open Finset ArrayChowla.Clusters ArrayChowla.Clusters.Frame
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
end ArrayChowla.Lift
end

-- Chowla.Lift.One
/-! # A single scalar frequency lift -/

noncomputable section

namespace ArrayChowla.Lift

open Finset ArrayChowla.Paths ArrayChowla.Clusters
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
end ArrayChowla.Lift
end

-- Chowla.Lift.Evolution
/-! # Keeping the total integer multiplier through the lifting process -/

noncomputable section

namespace ArrayChowla.Lift

open Finset ArrayChowla.Clusters ArrayChowla.Paths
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
end ArrayChowla.Lift
end

-- Chowla.CentralLift.Progress
/-! # Accumulating central corrections in the original variable -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Lift ArrayChowla.Paths
namespace ArrayChowla.CentralLift.Geometry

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

end ArrayChowla.CentralLift.Geometry
end
end

-- Chowla.Lift.Radius
/-! # Uniformity of the cluster radii and their packing costs -/

noncomputable section

namespace ArrayChowla.Lift

open Filter ArrayChowla.Clusters ArrayChowla.Clusters.Frame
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
end ArrayChowla.Lift
end

-- Chowla.Paths.Labelled
/-! # Returning the stable-kernel iteration to the labelled graphs -/

noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.Paths

open ArrayChowla.Lift

variable {α : Type*} [Fintype α] [DecidableEq α]
  {Y Q C ε t d b B e σ β : ℝ} {U W : Finset α} {V : ℕ → Finset α}
  {P : Finset ℕ} {X : α → ℝ} {E : Edges α}

/-- The geometric or frequency data can depend on the actual retained labels.
The hypothesis is one lift on an admissible graph with the current data.
The resulting data must persist on subgraphs. -/
theorem Stable.iterate_labelled
    (h : Stable (1/Y) C ε t d b B σ β (kernel Y P E) U W V)
    (hpos : Positions E X P Y Q) (hsym : Balanced E) (hP : 0 < P.card)
    (F : ℕ → Edges α → Prop) (h₀ : F 0 E) (hsub : ∀ ⦃i G H⦄, F i G → H ≤ G → F i H)
    (n : ℕ) (he : 0 ≤ e) (hn : n * e ≤ B)
    (lift : ∀ j < n, ∀ G : Edges α, G ≤ E → Balanced G → F j G → ∀ R,
      Design (1/Y) (kernel Y P G) (U \ R) (W \ R) (fun i => V i \ R)
        (t / 2) (d / 2) σ (β / 2) →
      ∃ H : Edges α, H ≤ G ∧ Balanced H ∧
        countEdges G univ univ - countEdges H univ univ ≤ e * (Y * (P.card : ℝ)^2) ∧
        F (j+1) H) :
    ∃ G : Edges α, G ≤ E ∧ Balanced G ∧ F n G ∧ ∃ R,
      State (1/Y) d b (n * e) (kernel Y P E) (kernel Y P G) R ∧
      d * mass (1/Y) R ≤ 8 * (n * e) ∧
      Design (1/Y) (kernel Y P G) (U \ R) (W \ R) (fun i => V i \ R)
        (t / 2) (d / 2) σ (β / 2) := by
  let L := fun j (T : α → α → ℝ) (_ : Finset α) =>
    ∃ G : Edges α, G ≤ E ∧ Balanced G ∧ F j G ∧ T = kernel Y P G
  have hL : L 0 (kernel Y P E) ∅ := ⟨E,le_rfl,hsym,h₀,rfl⟩
  have hY := hpos.ypos
  suffices ∃ T R, L n T R ∧ State (1/Y) d b (n * e) (kernel Y P E) T R ∧
      d * mass (1/Y) R ≤ 8 * (n * e) ∧ Design (1/Y) T (U \ R) (W \ R)
        (fun i => V i \ R) (t / 2) (d / 2) σ (β / 2) by
    obtain ⟨T,R,⟨G,hg,hgs,hfg,rfl⟩,st,hcost,hd⟩ := this
    exact ⟨G,hg,hgs,hfg,R,st,hcost,hd⟩
  apply h.iterate L hL n he hn
  intro j hj T R hT hd
  obtain ⟨G,hg,hgs,hfg,rfl⟩ := hT
  obtain ⟨H,hh,hhs,hl,hr⟩ := lift j hj G hg hgs hfg R hd
  have hHE := hh.trans hg
  refine ⟨kernel Y P H,(hpos.sub hHE).bounds hhs hP,kernel_mono hY.le hh P, ?_, ?_⟩
  · rw [kernel_edges hY, kernel_edges hY, ← sub_div, div_le_iff₀ (by positivity)]
    exact hl
  · intro S _
    refine ⟨induced H (univ \ S),(induced_le _ _).trans hHE,hhs.induced _,
      hsub hr (induced_le _ _),?_⟩
    rw [kernel_induced]
    rfl

end ArrayChowla.Paths
end
end

-- Chowla.Paths.PrimeSetup
/-! # The four-step graph construction for labelled dyadic-prime edges

The ambient threshold is independent of the finite vertex set, the
placement of the vertices, the prescribed edge set and the choice of σ.
-/

noncomputable section
noncomputable section
open Finset Filter
namespace ArrayChowla.Paths

open ArrayChowla.PrimeTwist ArrayChowla.PrimeTwist.Spectrum ErdosGRH
open ArrayChowla.Lift

variable {Y Q d A a : ℝ}

theorem density_kernel {α : Type*} [Fintype α] [DecidableEq α] (hY : 0 < Y)
    {P : Finset ℕ} (hp : 0 < P.card) {E : Edges α}
    (hd : 8 * d * (Fintype.card α : ℝ) * (P.card : ℝ) ^ 2 ≤ countEdges E univ univ) :
    8 * d * mass (1 / Y) (univ : Finset α) ≤
      edges (1 / Y) (kernel Y P E) univ univ := by
  rw [kernel_edges hY, mass, card_univ, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) hd
  field_simp

/-- Stable data on the induced labelled graph. -/
def Prepared {α : Type*} [Fintype α] [DecidableEq α] (Y : ℝ) (P : Finset ℕ)
    (E : Edges α) (d σ : ℝ) (U W : Finset α) (V : ℕ → Finset α) : Prop :=
  Stable (1 / Y) arithmeticConst (spectralError P.card)
    (side arithmeticConst d) (floorDeg arithmeticConst d σ)
    (width arithmeticConst d σ) (totalLoss P.card) σ (beta arithmeticConst d σ)
    (kernel Y P (induced E (V 4))) U W V

/-- Direct input from the prime expansion theorem to the uniform construction.
Here 8d is the input edge density. A common lower bound A dᵏ is
permitted for all test-set thresholds used in the applications. -/
theorem eventually_prepare_primes (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : 0 < A) (k : ℕ) (ha : a * ((48 + 16*k : ℕ) : ℝ) < 1/40000) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
    let P := dyadicPrimes Q
    0 < P.card ∧ (⌈Real.log Y ^ 10⌉₊ : ℝ) * stageLoss P.card ≤ totalLoss P.card ∧
      ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
        {X : α → ℝ} {E : Edges α} {d σ : ℝ},
      Positions E X P Y Q → Balanced E → Range A k d σ →
      (P.card : ℝ) ^ (-a) ≤ 8*d →
      8 * d * (Fintype.card α : ℝ) * (P.card : ℝ) ^ 2 ≤ countEdges E univ univ →
      ∃ U W V, Prepared Y P E d σ U W V := by
  filter_upwards [eventually_dyadic_budget hGRH arithmeticConst_pos hA k ha,
    eventually_majorant hGRH, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2)]
      with Y hb hmaj hy
  intro Q hQ hQY
  let P := dyadicPrimes Q
  obtain ⟨hN,_,hsteps,hadm⟩ := hb Q hQ hQY
  have hP : 0 < P.card := Nat.cast_pos.mp hN
  refine ⟨hP,hsteps,?_⟩
  intro α inst dec ne X E d σ hpos hsym hr hdens hcount
  have hY := hpos.ypos
  have hw : 0 < 1 / Y := by positivity
  have h₁ : Real.log Y ^ 44 ≤ Q :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ Real.log Y) (show 44 ≤ 1000000 by decide)).trans hQ
  have h₂ : Q ≤ Y :=
    (show Q ≤ Q ^ 3 by
      simpa only [pow_one] using pow_le_pow_right₀ hpos.hQ (show 1 ≤ 3 by decide)).trans hQY
  have hm : Majorant (1 / Y) arithmeticConst (spectralError P.card) (kernel Y P E) := by
    apply hmaj Q h₁ h₂ X E _ hpos.sep hpos.labels
    · intro x y p q h
      exact (hpos.loc h).trans (by linarith [hpos.hQ])
    · intro x
      constructor <;> linarith [(hpos.scale x).1,(hpos.scale x).2]
  have hm0 : 0 < mass (1 / Y) (univ : Finset α) := by
    rw [mass, card_univ]
    exact mul_pos hw (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨U,W,hs⟩ := prepare (hpos.bounds hsym hP) hw hm hm0 hpos.mass_bound
    (density_kernel hY hP hcount) (hadm d σ hr hdens)
  refine ⟨U,W,layer (1 / Y) (kernel Y P E) (floorDeg arithmeticConst d σ) (U ∪ W),?_⟩
  rw [Prepared, kernel_induced]
  exact hs

end ArrayChowla.Paths
end
end

-- Chowla.Paths.PrimeIteration
/-! # Iterating the lifted graph at the arithmetic scales

This module joins the dyadic-prime comparison, the four-step path theorem,
the two choices of endpoint cutoff, and the labelled pruning iteration.
The single-lift hypothesis is left in a form shared by both applications.
-/

noncomputable section
noncomputable section
open Finset Filter
namespace ArrayChowla.Paths
open ArrayChowla.PrimeTwist ArrayChowla.PrimeTwist.Spectrum ErdosGRH
open ArrayChowla.Lift

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : Finset ℕ} {Y Q d σ c a : ℝ} {X : α → ℝ} {E : Edges α} {U W : Finset α}
  {V : ℕ → Finset α}

/-- The uniform interface for one geometric step and for the terminal graph. -/
structure Ready (Y : ℝ) (P : Finset ℕ) (E : Edges α) (d σ : ℝ)
    (U W : Finset α) (V : ℕ → Finset α) : Prop where
  design : Design (1/Y) (kernel Y P E) U W V (side arithmeticConst d / 2)
    (floorDeg arithmeticConst d σ / 2) σ (beta arithmeticConst d σ / 2)
  majorant : Majorant (1/Y) arithmeticConst (spectralError P.card) (kernel Y P E)

/-- The retained kernel is induced on the original labelled graph, so all
outer deletions can be specified by actual subcollections of labels. -/
theorem Prepared.iterate (h : Prepared Y P E d σ U W V)
    (hpos : Positions E X P Y Q) (hsym : Balanced E) (hP : 0 < P.card)
    (F : ℕ → Edges α → Prop) (h₀ : F 0 E) (hsub : ∀ ⦃i G H⦄, F i G → H ≤ G → F i H)
    (n : ℕ) (hn : n * stageLoss P.card ≤ totalLoss P.card)
    (lift : ∀ j < n, ∀ G : Edges α, G ≤ E → Balanced G → F j G →
      ∀ U' W' V', Ready Y P G d σ U' W' V' →
      ∃ H : Edges α, H ≤ G ∧ Balanced H ∧
        countEdges G univ univ - countEdges H univ univ ≤
          stageLoss P.card * (Y * (P.card : ℝ)^2) ∧ F (j+1) H) :
    ∃ G : Edges α, G ≤ E ∧ Balanced G ∧ F n G ∧
      ∃ U' W' V', Ready Y P G d σ U' W' V' := by
  unfold Prepared at h
  have hle := induced_le E (V 4)
  have hs : 0 ≤ stageLoss P.card := by unfold stageLoss; positivity
  have hl (j : ℕ) (hj : j < n) (G : Edges α) (hg : G ≤ induced E (V 4))
      (hgs : Balanced G) (hfg : F j G) (R : Finset α)
      (hD : Design (1/Y) (kernel Y P G) (U \ R) (W \ R) (fun i => V i \ R)
          (side arithmeticConst d / 2) (floorDeg arithmeticConst d σ / 2)
          σ (beta arithmeticConst d σ / 2)) :
      ∃ H : Edges α, H ≤ G ∧ Balanced H ∧
        countEdges G univ univ - countEdges H univ univ ≤
          stageLoss P.card * (Y * (P.card : ℝ)^2) ∧ F (j+1) H :=
    lift j hj G (hg.trans hle) hgs hfg _ _ _
      ⟨hD,h.majorant.mono (kernel_mono hpos.ypos.le hg _)⟩
  obtain ⟨G,hg,hgs,hfg,R,_,_,hD⟩ := h.iterate_labelled
    (hpos.sub hle) (hsym.induced _) hP F (hsub h₀ hle) hsub n hs hn hl
  exact ⟨G,hg.trans hle,hgs,hfg,_,_,_,hD,h.majorant.mono (kernel_mono hpos.ypos.le hg _)⟩

/-- Given an ordinary labelled graph of density at least 8d, supply all
estimates needed for the adaptive lifting iteration. J = 0 is allowed.
The displayed scale gap controls the allowed density exponent. -/
theorem eventually_ready (hGRH : DirichletLNonvanishingRightOfHalf)
    (hc : 0 < c) (ha : a * 512 < 1/40000) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
    let P := dyadicPrimes Q
    0 < P.card ∧ (⌈Real.log Y ^ 10⌉₊ : ℝ) * stageLoss P.card ≤ totalLoss P.card ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
        {X : ι → ℝ} {E : Edges ι} {d J : ℝ},
      Positions E X P Y Q → Balanced E → 0 < d → d ≤ 1 →
      0 ≤ J → (1 + J) * d ≤ 1 → (P.card : ℝ) ^ (-a) ≤ 8*d →
      8 * d * (Fintype.card ι : ℝ) * (P.card : ℝ) ^ 2 ≤ countEdges E univ univ →
      ∃ U W V, Prepared Y P E d (testCut arithmeticConst c d J) U W V := by
  obtain ⟨A,hA,hcut⟩ := testCut_range arithmeticConst_pos hc
  have ha' : a * ((48 + 16 * 29 : ℕ) : ℝ) < 1/40000 := by norm_num; exact ha
  filter_upwards [eventually_prepare_primes hGRH hA 29 ha'] with Y hy
  intro Q hlo hup
  obtain ⟨hp,hl,h⟩ := hy Q hlo hup
  refine ⟨hp,hl,?_⟩
  intro ι inst dec ne X E d J hpos hsym hd hd1 hj hj1
  exact h hpos hsym (hcut d J hd hd1 hj hj1)

end ArrayChowla.Paths
end
end

-- Chowla.CentralLift.Iterate
/-! # Iteration with one fixed geometry and one fixed marking -/

noncomputable section
noncomputable section
open Filter Finset ArrayChowla.Lift ArrayChowla.Paths ArrayChowla.PrimeTwist.Spectrum
namespace ArrayChowla.CentralLift

variable {α ι : Type*} {F : Geometry α ι} {S : Separation F} {N d J Y : ℝ}

def seed (d J : ℝ) := testCut arithmeticConst cutFraction d J
def sideSize (d : ℝ) := side arithmeticConst d / 2
def floorSize (d J : ℝ) := floorDeg arithmeticConst d (seed d J) / 2
def budget (d J : ℝ) := beta arithmeticConst d (seed d J) / 2
def Params (N d J : ℝ) :=
  24*(1+J)*seed d J ≤ (sideSize d)^3 ∧
    Round N (sideSize d) (floorSize d J) (seed d J) (budget d J) ∧
    N^(-(1:ℝ)/10) ≤ floorSize d J

theorem eventually_params :
    ∀ᶠ N : ℝ in atTop, ∀ d J : ℝ, 0 < d → d ≤ 1 → 0 ≤ J → (1+J)*d ≤ 1 →
      N^(-densityGap) ≤ 8*d → Params N d J := by
  have hg : densityGap * 1557 < 1/20000 := by unfold densityGap; norm_num
  obtain ⟨A,hA,h⟩ := testCut_range arithmeticConst_pos cut_pos
  have hp := (bound_floorDeg hA 29 arithmeticConst_pos).div (by norm_num : (0:ℝ) < 2)
  have hl : densityGap * ((24 + 8 * 29 : ℕ) : ℝ) < 1/10 := by
    unfold densityGap; norm_num
  filter_upwards [eventually_central_stage arith_ge cut_pos cut_small.1 hg,
    hp.absorb hl] with N hstage hmin
  intro d J hd hd' hj hj' hlo
  obtain ⟨h₁,h₂⟩ := hstage d J hd hd' hj hj' hlo
  refine ⟨h₁,h₂,?_⟩
  have hm := hmin d _ (h d J hd hd' hj hj') hlo
  simpa only [neg_div,floorSize,seed] using hm

/-- Fixed geometric margins. All reference the original data. -/
structure Fits (S : Separation F) : Prop where
  hN : 1 ≤ F.pos.N
  hbig : 2 ≤ F.pos.N^((3:ℝ)/10000)
  hsmall : F.start.Small (F.grow (F.start.outer (F.start.radii F.start.initial 11)))
  hwidth : (ArrayChowla.Clusters.width F.limit : ℝ) ≤ F.pos.N^((4:ℝ)/100)
  hj : (F.J : ℝ) ≤ F.pos.N^((9:ℝ)/10)
  hpacking : (F.start.packConst (F.start.radii F.start.initial 11) : ℝ) ≤ F.pos.N^((9:ℝ)/10)
  hmovement : 2*(F.start.moveConst (F.start.outer (F.start.radii F.start.initial 11)) : ℝ) ≤
    F.pos.N^((9:ℝ)/10)
  hbad : ∀ x, ((S.bad x).card : ℝ) ≤ F.pos.N^((9:ℝ)/10) / 2

variable [Fintype α] [DecidableEq α] {E : Edges α} {U W : Finset α} {V : ℕ → Finset α}

/-- The geometric costs enter only through a single size check. -/
theorem iterate (h : Fits S) (hd : 0 < d) (hd' : d ≤ 1)
    (he : F.Respects E) (hpos : Positions E F.pos.X F.pos.P Y F.pos.Q) (hsym : Balanced E)
    (n : ℕ) (hn : (n:ℝ)*stageLoss F.pos.N ≤ totalLoss F.pos.N)
    (hp : Params F.pos.N d F.J₀)
    (hprep : Prepared Y F.pos.P E d (seed d F.J₀) U W V) :
    ∃ G : Edges α, G ≤ E ∧ Balanced G ∧ F.Progress n G ∧
      ∃ U' W' V', Paths.Ready Y F.pos.P G d (seed d F.J₀) U' W' V' := by
  have hP : 0 < F.pos.P.card := Nat.cast_pos.mp (zero_lt_one.trans_le h.hN)
  have hs := testCut_small arith_ge hd hd' cut_pos cut_small.2 (Nat.cast_nonneg F.J₀)
  have hb := beta_pos arithmeticConst_pos hd hs.1
  have hsize : Sized F.start (seed d F.J₀) (supply (sideSize d) (budget d F.J₀)) := by
    have hr := hp.2.1
    unfold Round at hr
    exact StageParams.central_sized (F := F.start) hr h.hN h.hbig h.hsmall
      h.hwidth h.hj h.hpacking h.hmovement
  have hroom := central_room (S.marks 1 one_pos 0) h.hN h.hbig h.hwidth h.hbad
  have hfew : (S.marks 1 one_pos 0).Few := by
    intro x
    change 2 * ((S.bad x).card:ℝ) ≤ F.pos.N^((9:ℝ)/10)
    linarith [h.hbad x]
  apply hprep.iterate hpos hsym hP F.Progress (Geometry.Progress.initial F E)
    (fun _ _ _ hi hg => Geometry.Progress.sub hi hg) n hn
  intro j hj G hG hs' ht U' W' V' hr
  exact ht.advance S (he.sub hG) hsize hfew hroom hs' (hpos.sub hG) hr.design (half_pos hb)
    hr.majorant hs.2 hp.1 hp.2.1

end ArrayChowla.CentralLift
end
end

-- Chowla.CentralLift.Terminal
/-! # A terminal graph with a large central modulus

All retained edges satisfy the corrected congruence, with rich
collision-free walks available at every retained vertex.
-/

noncomputable section
noncomputable section
open Filter Finset ArrayChowla.Lift ArrayChowla.Paths ArrayChowla.PrimeTwist ArrayChowla.PrimeTwist.Spectrum
namespace ArrayChowla.CentralLift

variable {α ι : Type*} [Fintype α] [DecidableEq α] {F : Geometry α ι}
  {E G : Edges α} {U W Z : Finset α} {V : ℕ → Finset α} {Y d : ℝ}

/-- Consequences needed for rational splitting and the last graph comparison. -/
structure Terminal (F : Geometry α ι) (Y d : ℝ) (E G : Edges α) (Z : Finset α)
    (m : ℕ) (τ : α → Coeff) : Prop where
  sub : G ≤ E
  symm : Balanced G
  labels : Positions G F.pos.X F.pos.P Y F.pos.Q
  support : ∀ ⦃x y p q⦄, (p,q) ∈ G x y → x ∈ Z ∧ y ∈ Z
  graph : ∃ U W V, Paths.Ready Y F.pos.P G d (seed d F.J₀) U W V ∧ Z = V 4
  mass : (sideSize d)^2 * (Y * F.pos.N^2) ≤ countEdges G univ univ
  degree : ∀ x ∈ Z, floorSize d F.J₀ * F.pos.N^2 ≤ (row G Z x).card
  walks : ∀ x ∈ Z, Lift.capacity (length Y F.pos.P.card) F.pos.P.card ≤ (row G Z x).card
  small : Z.card < F.pos.P.card ^ length Y F.pos.P.card
  large : F.pos.Q^(rounds Y) ≤ m
  correction : F.Corrects G m τ

theorem terminate {S : Separation F} (h : Fits S) (hd : 0 < d) (hd' : d ≤ 1)
    (he : F.Respects E) (hpos : Positions E F.pos.X F.pos.P Y F.pos.Q) (hsym : Balanced E)
    (hs : Scale Y F.pos.Q F.pos.P.card)
    (hn : (rounds Y:ℝ)*stageLoss F.pos.N ≤ totalLoss F.pos.N)
    (hp : Params F.pos.N d F.J₀)
    (hprep : Prepared Y F.pos.P E d (seed d F.J₀) U W V) :
    ∃ G Z m τ, Terminal F Y d E G Z m τ := by
  obtain ⟨G,hG,hb,⟨m,τ,hm,hτ⟩,U',W',V',hr⟩ :=
    iterate h hd hd' he hpos hsym _ hn hp hprep
  have hP : 0 < F.pos.P.card := Nat.cast_pos.mp hs.npos
  have hy := hpos.ypos
  have hdeg := design_minimum hy hP hr.design
  refine ⟨G,V' 4,m,τ,hG,hb,hpos.sub hG,?_,⟨U',W',V',hr,rfl⟩,?_,hdeg,
    (fun x hx => hs.degree hp.2.2 (hdeg x hx)),hs.walk_size _ (hpos.card_bound _),hm,hτ⟩
  · intro x y p q hx
    exact hr.design.support x y ((kernel_pos hy hP).mpr ⟨_,hx⟩)
  have hm := hr.design.edge_mass
  rw [kernel_edges hy, le_div_iff₀ (by positivity)] at hm
  exact hm

open ErdosGRH
universe u v

/-- Uniformly in the initial palette, the whole lift uses only the fixed
analytic band, density and polynomial-size margins. -/
theorem eventually_terminal (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ Y : ℝ in atTop, ∀ (α : Type u) (ι : Type v) [Fintype α] [DecidableEq α] [Nonempty α]
      (F : Geometry α ι) (S : Separation F) (E : Edges α) (d : ℝ),
    F.pos.P = dyadicPrimes F.pos.Q → Real.log Y ^ 1000000 ≤ F.pos.Q → F.pos.Q ^ 3 ≤ Y →
    Fits S → 0 < d → d ≤ 1 → (1+F.J₀)*d ≤ 1 → F.pos.N^(-densityGap) ≤ 8*d →
    F.Respects E → Positions E F.pos.X F.pos.P Y F.pos.Q → Balanced E →
    8*d*(Fintype.card α : ℝ)*F.pos.N^2 ≤ countEdges E univ univ →
    ∃ G Z m τ, Terminal F Y d E G Z m τ := by
  have hg : densityGap * 512 < 1/40000 := by unfold densityGap; norm_num
  filter_upwards [Paths.eventually_ready.{u} hGRH cut_pos hg, eventually_scale hGRH,
    eventually_counts hGRH eventually_params] with Y hprep hscale hparams
  intro α ι inst dec ne F S E d hpr hlo hup hfit hd hd' hj hl he hpos hsym hdens
  have hs := hscale F.pos.Q hlo hup
  have hp := hparams F.pos.Q hlo hup
  have hr := hprep F.pos.Q hlo hup
  rw [← hpr] at hs hp
  dsimp only at hr
  rw [← hpr] at hr
  obtain ⟨hP,hn,h₀⟩ := hr
  obtain ⟨U,W,V,hV⟩ := h₀ hpos hsym hd hd' (Nat.cast_nonneg F.J₀) hj hl hdens
  exact terminate hfit hd hd' he hpos hsym hs hn
    (hp d F.J₀ hd hd' (Nat.cast_nonneg F.J₀) hj hl) hV

end ArrayChowla.CentralLift
end
end
