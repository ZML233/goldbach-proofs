import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Conjectures.ArxivProblems.TriangularMinusOne.BoundaryDisk
import Conjectures.ArxivProblems.TriangularMinusOne.WeightedAngle

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 2.2–2.3 (Part 4) of the Erdős–Oler conjecture proof (G. Wang, J. Yue, and X. Zeng,
arXiv:2612.21789v1):
- Disjoint open circular-sector packing (`sum_disj_Ioo_le`, `sum_circle_arcs_le`) yielding
  `∑_{f ∋ v} faceAngle f v ≤ 360` at every vertex `v ∈ C.V` with zero measure theory.
- Complex unit-ray rotation algebra (`unitC`, `rayAngle`, `unitC_rot_angleDeg`).
- Unique left/right incident face per directed edge (`leftFace_unique`, `rightFace_unique`),
  yielding the single CCW cyclic fan at every interior vertex (`∑ faceAngle = 360`, `deg ≥ 4`)
  and the single CCW linear wedge fan at every boundary vertex
  (`∑ faceAngle = 60 * refT C i + linkIncl C (prevFin i) - linkIncl C i`).
- Exact Euler identity `|F_phys| + |Q| = 2|V| - 2` by summing face angles, exact surplus budget
  `S + J_∂ + Eb = E0 < 2` (`budget`), and master `PhysicalDiskData` packaging.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real Classical

/-! ### Part 1: Disjoint open intervals and circular sector packing -/

/-- Purely finite sum bound for pairwise disjoint open intervals `(p i, q i) ⊆ [0, M]`. -/
lemma sum_disj_Ioo_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (p q : ι → ℝ) (M : ℝ)
    (hM : 0 ≤ M)
    (hbnd : ∀ i ∈ S, 0 ≤ p i ∧ p i < q i ∧ q i ≤ M)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (Set.Ioo (p i) (q i)) (Set.Ioo (p j) (q j))) :
    ∑ i ∈ S, (q i - p i) ≤ M := by
  induction hn : S.card using Nat.strong_induction_on generalizing S M with
  | ind n ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image S q hS
      have hcard_lt : (S.erase i₀).card < n := by
        rw [← hn]; exact Finset.card_erase_lt_of_mem hi₀
      have hsub_bnd : ∀ j ∈ S.erase i₀, 0 ≤ p j ∧ p j < q j ∧ q j ≤ p i₀ := by
        intro j hj
        have hjS : j ∈ S := Finset.mem_of_mem_erase hj
        have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
        have ⟨hpj, hltj, _⟩ := hbnd j hjS
        have ⟨_, hlt0, _⟩ := hbnd i₀ hi₀
        have hqle : q j ≤ q i₀ := hmax j hjS
        refine ⟨hpj, hltj, ?_⟩
        by_contra hgt; push Not at hgt
        set x := (max (p j) (p i₀) + q j) / 2
        have hmx : max (p j) (p i₀) < q j := max_lt hltj hgt
        have hx1 : x ∈ Set.Ioo (p j) (q j) :=
          ⟨lt_of_le_of_lt (le_max_left (p j) (p i₀)) (by dsimp only [x]; linarith), by dsimp only [x]; linarith⟩
        have hx2 : x ∈ Set.Ioo (p i₀) (q i₀) :=
          ⟨lt_of_le_of_lt (le_max_right (p j) (p i₀)) (by dsimp only [x]; linarith), by dsimp only [x]; linarith⟩
        exact Set.disjoint_left.mp (hdisj j hjS i₀ hi₀ hne) hx1 hx2
      have hsub_disj : ∀ i ∈ S.erase i₀, ∀ j ∈ S.erase i₀, i ≠ j →
          Disjoint (Set.Ioo (p i) (q i)) (Set.Ioo (p j) (q j)) :=
        fun i hi j hj hne => hdisj i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hne
      have hih := ih (S.erase i₀).card hcard_lt (S.erase i₀) (p i₀) (hbnd i₀ hi₀).1 hsub_bnd hsub_disj rfl
      rw [← Finset.add_sum_erase S (fun i => q i - p i) hi₀]
      linarith [(hbnd i₀ hi₀).2.2]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]; exact hM

/-- Packing bound for pairwise disjoint open circular arcs `(a i, a i + L i)` of lengths `< π`
on `ℝ / 2πℤ`: `∑ i ∈ S, L i ≤ 2 * π`. -/
lemma sum_circle_arcs_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (a L : ι → ℝ)
    (hbnd : ∀ i ∈ S, 0 ≤ a i ∧ a i < 2 * Real.pi ∧ 0 < L i ∧ L i < Real.pi)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∀ θ₁ θ₂ : ℝ, a i < θ₁ → θ₁ < a i + L i → a j < θ₂ → θ₂ < a j + L j →
        ¬ (Real.cos θ₁ = Real.cos θ₂ ∧ Real.sin θ₁ = Real.sin θ₂)) :
    ∑ i ∈ S, L i ≤ 2 * Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  -- Split each arc into 1 or 2 intervals in `[0, 2π]` indexed by `S × Bool`:
  let T : Finset (ι × Bool) :=
    (S.image (fun i => (i, false))) ∪ ((S.filter (fun i => 2 * Real.pi < a i + L i)).image (fun i => (i, true)))
  let p : ι × Bool → ℝ := fun x => if x.2 then 0 else a x.1
  let q : ι × Bool → ℝ := fun x => if x.2 then a x.1 + L x.1 - 2 * Real.pi else min (a x.1 + L x.1) (2 * Real.pi)
  have hT_sum : ∑ x ∈ T, (q x - p x) = ∑ i ∈ S, L i := by
    have hdisjU : Disjoint (S.image (fun i => (i, false)))
        ((S.filter (fun i => 2 * Real.pi < a i + L i)).image (fun i => (i, true))) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
      simp at h
    rw [Finset.sum_union hdisjU,
        Finset.sum_image (fun _ _ _ _ h => by simpa using h),
        Finset.sum_image (fun _ _ _ _ h => by simpa using h)]
    have h2 : ∑ i ∈ S.filter (fun i => 2 * Real.pi < a i + L i), (q (i, true) - p (i, true)) =
        ∑ i ∈ S, if 2 * Real.pi < a i + L i then a i + L i - 2 * Real.pi else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => by simp [p, q]
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [p, q, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · rw [min_eq_right (le_of_lt h)]; ring
    · push Not at h; rw [min_eq_left h]; ring
  rw [← hT_sum]
  apply sum_disj_Ioo_le T p q (2 * Real.pi) (by positivity)
  · intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rcases Finset.mem_image.mp hx1 with ⟨i, hi, rfl⟩
      have ⟨ha0, ha2, hL0, _⟩ := hbnd i hi
      simp only [p, q, Bool.false_eq_true, ↓reduceIte]
      exact ⟨ha0, lt_min (by linarith) ha2, min_le_right _ _⟩
    · rcases Finset.mem_image.mp hx2 with ⟨i, hi, rfl⟩
      have hiF := Finset.mem_filter.mp hi
      have ⟨_, ha2, _, hLpi⟩ := hbnd i hiF.1
      simp only [p, q, ↓reduceIte]
      exact ⟨le_rfl, by linarith [hiF.2], by linarith⟩
  · intro x hx y hy hne
    rw [Set.disjoint_left]; intro θ hθx hθy
    -- Recover angle `θ_x ∈ (a x.1, a x.1 + L x.1)` with same `(cos, sin)` as `θ`:
    have hlift : ∀ z ∈ T, θ ∈ Set.Ioo (p z) (q z) →
        z.1 ∈ S ∧ ∃ φ : ℝ, a z.1 < φ ∧ φ < a z.1 + L z.1 ∧
          Real.cos φ = Real.cos θ ∧ Real.sin φ = Real.sin θ := by
      intro z hz hθz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · rcases Finset.mem_image.mp hz1 with ⟨i, hi, rfl⟩
        simp only [p, q, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioo] at hθz
        exact ⟨hi, θ, hθz.1, lt_of_lt_of_le hθz.2 (min_le_left _ _), rfl, rfl⟩
      · rcases Finset.mem_image.mp hz2 with ⟨i, hi, rfl⟩
        have hiF := Finset.mem_filter.mp hi
        simp only [p, q, ↓reduceIte, Set.mem_Ioo] at hθz
        refine ⟨hiF.1, θ + 2 * Real.pi, by linarith [(hbnd i hiF.1).2.1], by linarith [hθz.2],
          Real.cos_add_two_pi θ, Real.sin_add_two_pi θ⟩
    obtain ⟨hxS, φ₁, hφ1a, hφ1b, hc1, hs1⟩ := hlift x hx hθx
    obtain ⟨hyS, φ₂, hφ2a, hφ2b, hc2, hs2⟩ := hlift y hy hθy
    by_cases h12 : x.1 = y.1
    · -- Same arc `i = x.1 = y.1`, opposite `Bool`: `(0, a + L - 2π)` vs `(a, 2π)` are disjoint since `L < π < 2π`!
      have hb_ne : x.2 ≠ y.2 := fun hb => hne (Prod.ext h12 hb)
      have ⟨_, _, _, hLpi⟩ := hbnd x.1 hxS
      rcases x with ⟨i, bx⟩; rcases y with ⟨j, by_⟩; dsimp only at h12 hb_ne; subst h12
      cases bx <;> cases by_
      · exact hb_ne rfl
      · simp only [p, q, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioo] at hθx hθy; linarith
      · simp only [p, q, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioo] at hθx hθy; linarith
      · exact hb_ne rfl
    · exact hdisj x.1 hxS y.1 hyS h12 φ₁ φ₂ hφ1a hφ1b hφ2a hφ2b ⟨hc1.trans hc2.symm, hs1.trans hs2.symm⟩

/-! ### Part 2: Unit complex rays, `rayAngle`, and open-sector containment -/

/-- Embed `Pt` into `ℂ`. -/
def toC (p : Pt) : ℂ := ⟨p 0, p 1⟩

/-- Unit complex vector `(u - v) / |u - v|` on `S¹ ⊂ ℂ`. -/
noncomputable def unitC (v u : Pt) : ℂ :=
  ⟨(u 0 - v 0) / dist v u, (u 1 - v 1) / dist v u⟩

/-- Polar angle in `[0, 2π)` of the vector `u - v`. -/
noncomputable def rayAngle (v u : Pt) : ℝ :=
  let θ := Complex.arg (toC (u - v))
  if 0 ≤ θ then θ else θ + 2 * Real.pi

lemma toC_sub_re (v u : Pt) : (toC (u - v)).re = u 0 - v 0 := rfl
lemma toC_sub_im (v u : Pt) : (toC (u - v)).im = u 1 - v 1 := rfl

lemma norm_toC_sub (v u : Pt) : ‖toC (u - v)‖ = dist v u := by
  have h1 : ‖toC (u - v)‖ ^ 2 = (dist v u) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, toC_sub_re, toC_sub_im, ← distSq_eq_dist_sq]
    unfold distSq; ring
  have h2 : 0 ≤ ‖toC (u - v)‖ := norm_nonneg _
  have h3 : 0 ≤ dist v u := dist_nonneg
  nlinarith

lemma toC_sub_ne_zero {v u : Pt} (h : u ≠ v) : toC (u - v) ≠ 0 := by
  intro h0
  have h1 : dist v u = 0 := by rw [← norm_toC_sub, h0, norm_zero]
  exact h (dist_eq_zero.mp h1).symm

lemma rayAngle_bounds (v u : Pt) : 0 ≤ rayAngle v u ∧ rayAngle v u < 2 * Real.pi := by
  unfold rayAngle; dsimp only
  have h1 := Complex.neg_pi_lt_arg (toC (u - v))
  have h2 := Complex.arg_le_pi (toC (u - v))
  have hpi := Real.pi_pos
  split_ifs with h
  · exact ⟨h, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

lemma cos_sin_rayAngle {v u : Pt} (h : u ≠ v) :
    Real.cos (rayAngle v u) = (u 0 - v 0) / dist v u ∧
    Real.sin (rayAngle v u) = (u 1 - v 1) / dist v u := by
  have hne : toC (u - v) ≠ 0 := toC_sub_ne_zero h
  have hc := Complex.cos_arg hne
  have hs := Complex.sin_arg (toC (u - v))
  rw [toC_sub_re, norm_toC_sub] at hc
  rw [toC_sub_im, norm_toC_sub] at hs
  unfold rayAngle; dsimp only
  split_ifs
  · exact ⟨hc, hs⟩
  · rw [Real.cos_add_two_pi, Real.sin_add_two_pi]; exact ⟨hc, hs⟩

lemma unitC_eq_exp_rayAngle {v u : Pt} (h : u ≠ v) :
    unitC v u = Complex.exp ((rayAngle v u : ℂ) * Complex.I) := by
  have ⟨hc, hs⟩ := cos_sin_rayAngle h
  apply Complex.ext
  · simp [unitC, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc]
  · simp [unitC, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hs]

lemma unitC_ne_zero {v u : Pt} (h : u ≠ v) : unitC v u ≠ 0 := by
  rw [unitC_eq_exp_rayAngle h]; exact Complex.exp_ne_zero _

/-- Exact rotation identity for a CCW corner `0 < cross2 v a b`:
rotating `unitC v a` by `deg (angleDeg a v b)` yields `unitC v b`! -/
lemma cos_sin_add_deg_angleDeg {v a b : Pt} (hcr : 0 < cross2 v a b) :
    0 < deg (angleDeg a v b) ∧ deg (angleDeg a v b) < Real.pi ∧
    Real.cos (rayAngle v a + deg (angleDeg a v b)) = (b 0 - v 0) / dist v b ∧
    Real.sin (rayAngle v a + deg (angleDeg a v b)) = (b 1 - v 1) / dist v b := by
  have hva : a ≠ v := fun h => by subst h; unfold cross2 at hcr; linarith
  have hvb : b ≠ v := fun h => by subst h; unfold cross2 at hcr; linarith
  have hda : 0 < dist v a := dist_pos.mpr hva.symm
  have hdb : 0 < dist v b := dist_pos.mpr hvb.symm
  have hda_ne : dist v a ≠ 0 := ne_of_gt hda
  have hdb_ne : dist v b ≠ 0 := ne_of_gt hdb
  have hcos_d : Real.cos (deg (angleDeg a v b)) = dotAt a v b / (dist v a * dist v b) :=
    cosd_angleDeg hva hvb
  have hsin_d : Real.sin (deg (angleDeg a v b)) = cross2 v a b / (dist v a * dist v b) := by
    have hs := sind_angleDeg hva hvb
    rw [abs_of_pos hcr] at hs; exact hs
  have hsin_pos : 0 < Real.sin (deg (angleDeg a v b)) := by rw [hsin_d]; positivity
  have ⟨ha0, ha180⟩ := angleDeg_bounds a v b
  have hpi := Real.pi_pos
  have hd_pos : 0 < deg (angleDeg a v b) := by
    by_contra hle; push Not at hle
    have hd0 : deg (angleDeg a v b) = 0 := le_antisymm hle (deg_nonneg ha0)
    rw [hd0, Real.sin_zero] at hsin_pos; linarith
  have hd_lt : deg (angleDeg a v b) < Real.pi := by
    have hle : deg (angleDeg a v b) ≤ Real.pi := by
      unfold deg; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 180)]; nlinarith
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso; rw [heq, Real.sin_pi] at hsin_pos; linarith
  have ⟨hca, hsa⟩ := cos_sin_rayAngle hva
  have hsqa : (a 0 - v 0) ^ 2 + (a 1 - v 1) ^ 2 = (dist v a) ^ 2 := by
    rw [← distSq_eq_dist_sq]; unfold distSq; ring
  refine ⟨hd_pos, hd_lt, ?_, ?_⟩
  · rw [Real.cos_add, hca, hsa, hcos_d, hsin_d]
    have hnum : (a 0 - v 0) * dotAt a v b - (a 1 - v 1) * cross2 v a b =
        (dist v a) ^ 2 * (b 0 - v 0) := by rw [← hsqa]; unfold dotAt cross2; ring
    calc (a 0 - v 0) / dist v a * (dotAt a v b / (dist v a * dist v b)) -
         (a 1 - v 1) / dist v a * (cross2 v a b / (dist v a * dist v b))
        = ((a 0 - v 0) * dotAt a v b - (a 1 - v 1) * cross2 v a b) / ((dist v a) ^ 2 * dist v b) := by ring
      _ = ((dist v a) ^ 2 * (b 0 - v 0)) / ((dist v a) ^ 2 * dist v b) := by rw [hnum]
      _ = (b 0 - v 0) / dist v b := by field_simp [hda_ne, hdb_ne]
  · rw [Real.sin_add, hca, hsa, hcos_d, hsin_d]
    have hnum : (a 1 - v 1) * dotAt a v b + (a 0 - v 0) * cross2 v a b =
        (dist v a) ^ 2 * (b 1 - v 1) := by rw [← hsqa]; unfold dotAt cross2; ring
    calc (a 1 - v 1) / dist v a * (dotAt a v b / (dist v a * dist v b)) +
         (a 0 - v 0) / dist v a * (cross2 v a b / (dist v a * dist v b))
        = ((a 1 - v 1) * dotAt a v b + (a 0 - v 0) * cross2 v a b) / ((dist v a) ^ 2 * dist v b) := by ring
      _ = ((dist v a) ^ 2 * (b 1 - v 1)) / ((dist v a) ^ 2 * dist v b) := by rw [hnum]
      _ = (b 1 - v 1) / dist v b := by field_simp [hda_ne, hdb_ne]

lemma unitC_rot_angleDeg {v a b : Pt} (hcr : 0 < cross2 v a b) :
    unitC v b = unitC v a * Complex.exp ((deg (angleDeg a v b) : ℂ) * Complex.I) := by
  have hva : a ≠ v := fun h => by subst h; unfold cross2 at hcr; linarith
  have hvb : b ≠ v := fun h => by subst h; unfold cross2 at hcr; linarith
  have ⟨_, _, hcos, hsin⟩ := cos_sin_add_deg_angleDeg hcr
  rw [unitC_eq_exp_rayAngle hva, ← Complex.exp_add, ← add_mul]
  have hcast : ((rayAngle v a : ℂ) + (deg (angleDeg a v b) : ℂ)) =
      ((rayAngle v a + deg (angleDeg a v b) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast]
  apply Complex.ext
  · simp only [unitC, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, hcos]
  · simp only [unitC, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_add, add_zero, hsin]

/-- For sufficiently small `r > 0`, every angle `θ ∈ (rayAngle v a, rayAngle v a + deg(∠avb))`
puts `v + r • (cos θ, sin θ)` strictly inside `faceInt {v, a, b}`. -/
lemma ray_mem_faceInt_of_angle_between {v a b : Pt} (hcr : 0 < cross2 v a b)
    {r θ : ℝ} (hr0 : 0 < r) (hr : r < cross2 v a b / (dist a b + 1))
    (hθ1 : rayAngle v a < θ) (hθ2 : θ < rayAngle v a + deg (angleDeg a v b)) :
    mkPt (v 0 + r * Real.cos θ) (v 1 + r * Real.sin θ) ∈ faceInt ({v, a, b} : Finset Pt) := by
  have hva : a ≠ v := fun h => by subst h; unfold cross2 at hcr; linarith
  have hvb : b ≠ v := fun h => by subst h; unfold cross2 at hcr; linarith
  have hda : 0 < dist v a := dist_pos.mpr hva.symm
  have hdb : 0 < dist v b := dist_pos.mpr hvb.symm
  have ⟨_, hd_lt, hcb, hsb⟩ := cos_sin_add_deg_angleDeg hcr
  have ⟨hca, hsa⟩ := cos_sin_rayAngle hva
  rw [mem_faceInt_iff_cross2 hcr]
  set q := mkPt (v 0 + r * Real.cos θ) (v 1 + r * Real.sin θ)
  have hc1 : cross2 v a q = r * dist v a * Real.sin (θ - rayAngle v a) := by
    have h1 : Real.sin (θ - rayAngle v a) = Real.sin θ * Real.cos (rayAngle v a) - Real.cos θ * Real.sin (rayAngle v a) :=
      Real.sin_sub _ _
    rw [h1, hca, hsa]
    have hne : dist v a ≠ 0 := ne_of_gt hda
    unfold cross2; simp only [q, mkPt_zero, mkPt_one]
    field_simp [hne]; ring
  have hc2 : cross2 b v q = r * dist v b * Real.sin (rayAngle v a + deg (angleDeg a v b) - θ) := by
    have h1 : Real.sin (rayAngle v a + deg (angleDeg a v b) - θ) =
        Real.sin (rayAngle v a + deg (angleDeg a v b)) * Real.cos θ -
        Real.cos (rayAngle v a + deg (angleDeg a v b)) * Real.sin θ := Real.sin_sub _ _
    rw [h1, hcb, hsb]
    have hne : dist v b ≠ 0 := ne_of_gt hdb
    unfold cross2; simp only [q, mkPt_zero, mkPt_one]
    field_simp [hne]; ring
  have hc3 : 0 < cross2 a b q := by
    have hdiff : cross2 a b q = cross2 v a b + r * ((b 0 - a 0) * Real.sin θ - (b 1 - a 1) * Real.cos θ) := by
      unfold cross2; simp only [q, mkPt_zero, mkPt_one]; ring
    have hcs : ((b 0 - a 0) * Real.sin θ - (b 1 - a 1) * Real.cos θ) ^ 2 ≤ (dist a b) ^ 2 := by
      have hid : ((b 0 - a 0) * Real.sin θ - (b 1 - a 1) * Real.cos θ) ^ 2 +
          ((b 0 - a 0) * Real.cos θ + (b 1 - a 1) * Real.sin θ) ^ 2 =
          ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      rw [Real.sin_sq_add_cos_sq, mul_one] at hid
      have hds : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 = (dist a b) ^ 2 := by
        rw [← distSq_eq_dist_sq]; unfold distSq; ring
      nlinarith [sq_nonneg ((b 0 - a 0) * Real.cos θ + (b 1 - a 1) * Real.sin θ)]
    have hab_ge : -dist a b ≤ (b 0 - a 0) * Real.sin θ - (b 1 - a 1) * Real.cos θ := by
      nlinarith [dist_nonneg (x := a) (y := b)]
    have hden : 0 < dist a b + 1 := by linarith [dist_nonneg (x := a) (y := b)]
    have hr_mul : r * (dist a b + 1) < cross2 v a b := (lt_div_iff₀ hden).mp hr
    rw [hdiff]; nlinarith
  refine ⟨hc3, ?_, ?_⟩
  · rw [hc2]; exact mul_pos (mul_pos hr0 hdb) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  · rw [hc1]; exact mul_pos (mul_pos hr0 hda) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

set_option maxHeartbeats 800000 in
/-- At any vertex `v` of a `PlanarComplex V`, the incident face angles sum to at most `360°`. -/
lemma sum_faceAngle_at_vertex_le_360 {V : Finset Pt} (K : PlanarComplex V) (v : Pt) :
    ∑ f ∈ K.faces.filter (fun f => v ∈ f), faceAngle f v ≤ 360 := by
  set Fv := K.faces.filter (fun f => v ∈ f)
  -- For each `f ∈ Fv`, pick CCW ordering `{v, a_f, b_f}` with `0 < cross2 v a_f b_f`:
  have hccw : ∀ f ∈ Fv, ∃ a b : Pt, f = {v, a, b} ∧ 0 < cross2 v a b := by
    intro f hf
    have hfK := (Finset.mem_filter.mp hf).1
    have hv := (Finset.mem_filter.mp hf).2
    have hcard : (f.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, K.faces_card f hfK]
    obtain ⟨x, y, hxy, her⟩ := Finset.card_eq_two.mp hcard
    have hfeq : f = {v, x, y} := by rw [← Finset.insert_erase hv, her]
    have hvx : v ≠ x := fun h => by subst h; have := Finset.notMem_erase v f; rw [her] at this; simp at this
    have hvy : v ≠ y := fun h => by subst h; have := Finset.notMem_erase v f; rw [her] at this; simp at this
    have hcr := K.faces_nondeg v x y (hfeq ▸ hfK) hvx hvy hxy
    rcases lt_or_gt_of_ne hcr with hneg | hpos
    · refine ⟨y, x, ?_, by unfold cross2 at hneg ⊢; linarith⟩
      rw [hfeq]; ext z; simp; tauto
    · exact ⟨x, y, hfeq, hpos⟩
  let af : Finset Pt → Pt := fun f => if h : f ∈ Fv then (hccw f h).choose else 0
  let bf : Finset Pt → Pt := fun f => if h : f ∈ Fv then (hccw f h).choose_spec.choose else 0
  have hspec : ∀ f ∈ Fv, f = {v, af f, bf f} ∧ 0 < cross2 v (af f) (bf f) := fun f hf => by
    simp only [af, bf, dif_pos hf]; exact (hccw f hf).choose_spec.choose_spec
  by_cases hne : Fv.Nonempty
  · -- Pick a common radius `r > 0` smaller than `cross2 v (af f) (bf f) / (dist (af f) (bf f) + 1)` for all `f ∈ Fv`:
    obtain ⟨f₀, hf₀, hmin⟩ := Finset.exists_min_image Fv
      (fun f => cross2 v (af f) (bf f) / (dist (af f) (bf f) + 1)) hne
    set r₀ := cross2 v (af f₀) (bf f₀) / (dist (af f₀) (bf f₀) + 1)
    have hr₀ : 0 < r₀ := div_pos (hspec f₀ hf₀).2 (by linarith [dist_nonneg (x := af f₀) (y := bf f₀)])
    set r := r₀ / 2
    have hr_pos : 0 < r := by positivity
    have hr_lt : ∀ f ∈ Fv, r < cross2 v (af f) (bf f) / (dist (af f) (bf f) + 1) := fun f hf => by
      have hm := hmin f hf; dsimp only [r, r₀] at *; linarith
    have hrad := sum_circle_arcs_le Fv (fun f => rayAngle v (af f)) (fun f => deg (angleDeg (af f) v (bf f)))
      (fun f hf => by
        have h1 := rayAngle_bounds v (af f)
        have h2 := cos_sin_add_deg_angleDeg (hspec f hf).2
        exact ⟨h1.1, h1.2, h2.1, h2.2.1⟩)
      (fun f₁ hf₁ f₂ hf₂ hne_f θ₁ θ₂ h1a h1b h2a h2b ⟨hcos, hsin⟩ => by
        have hq1 := ray_mem_faceInt_of_angle_between (hspec f₁ hf₁).2 hr_pos (hr_lt f₁ hf₁) h1a h1b
        have hq2 := ray_mem_faceInt_of_angle_between (hspec f₂ hf₂).2 hr_pos (hr_lt f₂ hf₂) h2a h2b
        rw [← (hspec f₁ hf₁).1] at hq1
        rw [← (hspec f₂ hf₂).1, ← hcos, ← hsin] at hq2
        exact Set.disjoint_left.mp (K.disj_f_f f₁ (Finset.mem_filter.mp hf₁).1 f₂ (Finset.mem_filter.mp hf₂).1 hne_f) hq1 hq2)
    have hsum_deg : ∑ f ∈ Fv, deg (angleDeg (af f) v (bf f)) = (∑ f ∈ Fv, faceAngle f v) * Real.pi / 180 := by
      have hterm : ∀ f ∈ Fv, deg (angleDeg (af f) v (bf f)) = faceAngle f v * Real.pi / 180 := by
        intro f hf
        have ⟨hfeq, hcr⟩ := hspec f hf
        set a := af f; set b := bf f
        have hva : v ≠ a := fun h => by rw [h] at hcr; unfold cross2 at hcr; linarith
        have hvb : v ≠ b := fun h => by rw [h] at hcr; unfold cross2 at hcr; linarith
        have hab : a ≠ b := fun h => by rw [h] at hcr; unfold cross2 at hcr; linarith
        rw [hfeq, (faceAngle_triple hva hvb hab).1]; rfl
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.sum_mul]
    rw [hsum_deg] at hrad
    have hpi := Real.pi_pos
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 180)] at hrad
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; norm_num

/-- Every angle of a triangle with sides `≥ 1` and `circumradius < 1` is strictly less than `120°`. -/
lemma angleDeg_lt_120_of_circumradius_lt_one {v a b : Pt} (hcr : cross2 v a b ≠ 0)
    (hva1 : 1 ≤ dist v a) (hvb1 : 1 ≤ dist v b) (hR : circumradius v a b < 1) :
    angleDeg a v b < 120 := by
  have hva : a ≠ v := fun h => by subst h; apply hcr; unfold cross2; ring
  have hvb : b ≠ v := fun h => by subst h; apply hcr; unfold cross2; ring
  have hcr' : cross2 a v b ≠ 0 := by intro h; apply hcr; unfold cross2 at h ⊢; linarith
  have hsin := law_of_sines hcr'
  have hR_eq : circumradius a v b = circumradius v a b :=
    circumradius_perm (by ext x; simp; tauto) hva (fun h => by subst h; apply hcr; unfold cross2; ring)
      hvb.symm hva.symm hvb.symm (fun h => by subst h; apply hcr; unfold cross2; ring)
  rw [hR_eq] at hsin
  by_contra hge; push Not at hge
  have ⟨_, ha180⟩ := angleDeg_bounds a v b
  have hpi := Real.pi_pos
  have hdeg120 : deg 120 = 2 * Real.pi / 3 := by unfold deg; ring
  have hcos_le : cosd (angleDeg a v b) ≤ -(1 / 2 : ℝ) := by
    have h1 := cos_antitone_Icc (show 0 ≤ deg 120 by rw [hdeg120]; positivity)
      (show deg (angleDeg a v b) ≤ Real.pi by unfold deg; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 180)]; nlinarith)
      (show deg 120 ≤ deg (angleDeg a v b) by unfold deg; rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 180)]; nlinarith)
    have hc120 : Real.cos (deg 120) = -(1 / 2 : ℝ) := by
      rw [hdeg120, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    unfold cosd; linarith
  have hloc := law_of_cosines hva hvb
  rw [distSq_eq_dist_sq, distSq_eq_dist_sq, distSq_eq_dist_sq] at hloc
  -- Since `dist v a, dist v b ≥ 1` and `cosd θ ≤ -1/2 < 0`, `dist a b ^ 2 ≥ 2 - 2 cosd θ`!
  have hdab_sq : 2 - 2 * cosd (angleDeg a v b) ≤ (dist a b) ^ 2 := by
    have h1 : 1 ≤ dist v a * dist v b := by nlinarith
    have h2 : 1 ≤ (dist v a) ^ 2 := by nlinarith
    have h3 : 1 ≤ (dist v b) ^ 2 := by nlinarith
    nlinarith
  have hsin_sq : (sind (angleDeg a v b)) ^ 2 = 1 - (cosd (angleDeg a v b)) ^ 2 := by
    unfold sind cosd; linarith [Real.sin_sq_add_cos_sq (deg (angleDeg a v b))]
  have hsin_pos : 0 < sind (angleDeg a v b) := by
    rw [sind_angleDeg hva hvb]; exact div_pos (abs_pos.mpr hcr) (mul_pos (by linarith) (by linarith))
  have hR_pos : 0 < circumradius v a b := by
    have hdab_pos : 0 < dist a b := dist_pos.mpr (fun h => by subst h; apply hcr; unfold cross2; ring)
    nlinarith [hsin]
  have hR_sq : (dist a b) ^ 2 = 4 * (circumradius v a b) ^ 2 * (sind (angleDeg a v b)) ^ 2 := by
    rw [hsin]; ring
  have hbound : 4 * (sind (angleDeg a v b)) ^ 2 ≤ 2 - 2 * cosd (angleDeg a v b) := by
    rw [hsin_sq]
    have hc_ge : -1 ≤ cosd (angleDeg a v b) := Real.neg_one_le_cos _
    -- `2 - 2c - 4(1 - c^2) = 2(1 - c)(1 - 2(1 + c)) = 2(1 - c)(-1 - 2c) ≥ 0` since `c ≤ -1/2`!
    nlinarith
  have hR2_lt : (circumradius v a b) ^ 2 < 1 := by nlinarith only [hR_pos, hR]
  nlinarith only [sq_pos_of_pos hsin_pos, hR2_lt, hR_sq, hdab_sq, hbound]

/-! ### Part 3: CCW neighbor fans (`nextNbr` / `prevNbr`), interior & boundary angle sums -/

/-- Two distinct faces of a `PlanarComplex V` sharing edge `s(v, u)` cannot lie on the same
strict half-plane of the oriented line `v → u`. -/
lemma leftFace_unique {V : Finset Pt} (K : PlanarComplex V) {v u w₁ w₂ : Pt}
    (hf₁ : ({v, u, w₁} : Finset Pt) ∈ K.faces) (hf₂ : ({v, u, w₂} : Finset Pt) ∈ K.faces)
    (h1 : 0 < cross2 v u w₁) (h2 : 0 < cross2 v u w₂) : w₁ = w₂ := by
  by_contra hne
  have hf_ne : ({v, u, w₁} : Finset Pt) ≠ {v, u, w₂} := by
    intro heq
    have hw1 : w₁ ∈ ({v, u, w₂} : Finset Pt) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
    rcases hw1 with rfl | rfl | rfl
    · unfold cross2 at h1; linarith
    · unfold cross2 at h1; linarith
    · exact hne rfl
  have hvu : v ≠ u := fun h => by subst h; unfold cross2 at h1; linarith
  have hd_pos : 0 < distSq v u := by rw [distSq_eq_dist_sq]; exact sq_pos_of_pos (dist_pos.mpr hvu)
  set m := (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • u
  set dir := mkPt (-(u 1 - v 1)) (u 0 - v 0)
  have hcross_dir : cross2 v u (m + (1 : ℝ) • dir) = distSq v u := by
    unfold cross2 distSq; simp only [m, dir, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one]; ring
  -- Pick `t > 0` small enough so `m + t • dir` lies in both `faceInt {v, u, w₁}` and `faceInt {v, u, w₂}`:
  have hsmall : ∀ w : Pt, 0 < cross2 v u w → ∃ t₀ : ℝ, 0 < t₀ ∧
      ∀ t : ℝ, 0 < t → t < t₀ → m + t • dir ∈ faceInt ({v, u, w} : Finset Pt) := by
    intro w hw
    set a1 := |cross2 u w (v + dir) - cross2 u w v| + 1
    set a2 := |cross2 w v (u + dir) - cross2 w v u| + 1
    refine ⟨min (cross2 v u w / (4 * a1)) (cross2 v u w / (4 * a2)),
      lt_min (div_pos hw (by positivity)) (div_pos hw (by positivity)), fun t ht0 htt => ?_⟩
    rw [mem_faceInt_iff_cross2 hw]
    have hc0 : cross2 v u (m + t • dir) = t * distSq v u := by
      unfold cross2 distSq; simp only [m, dir, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one]; ring
    have hc1 : cross2 u w (m + t • dir) = (1 / 2) * cross2 v u w + t * (cross2 u w (v + dir) - cross2 u w v) := by
      unfold cross2; simp only [m, dir, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one]; ring
    have hc2 : cross2 w v (m + t • dir) = (1 / 2) * cross2 v u w + t * (cross2 w v (u + dir) - cross2 w v u) := by
      unfold cross2; simp only [m, dir, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one]; ring
    have ht1 : t * (4 * a1) < cross2 v u w := (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le htt (min_le_left _ _))
    have ht2 : t * (4 * a2) < cross2 v u w := (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le htt (min_le_right _ _))
    have hb1 := neg_abs_le (cross2 u w (v + dir) - cross2 u w v)
    have hb2 := neg_abs_le (cross2 w v (u + dir) - cross2 w v u)
    exact ⟨by rw [hc1]; nlinarith, by rw [hc2]; nlinarith, by rw [hc0]; positivity⟩
  obtain ⟨t₁, ht₁, h1f⟩ := hsmall w₁ h1
  obtain ⟨t₂, ht₂, h2f⟩ := hsmall w₂ h2
  set t := min t₁ t₂ / 2
  have hmin_pos : 0 < min t₁ t₂ := lt_min ht₁ ht₂
  have ht0 : 0 < t := by positivity
  have ht_lt : t < min t₁ t₂ := by dsimp only [t]; linarith
  exact Set.disjoint_left.mp (K.disj_f_f _ hf₁ _ hf₂ hf_ne)
    (h1f t ht0 (lt_of_lt_of_le ht_lt (min_le_left _ _)))
    (h2f t ht0 (lt_of_lt_of_le ht_lt (min_le_right _ _)))

lemma rightFace_unique {V : Finset Pt} (K : PlanarComplex V) {v u w₁ w₂ : Pt}
    (hf₁ : ({v, u, w₁} : Finset Pt) ∈ K.faces) (hf₂ : ({v, u, w₂} : Finset Pt) ∈ K.faces)
    (h1 : cross2 v u w₁ < 0) (h2 : cross2 v u w₂ < 0) : w₁ = w₂ := by
  have heq : ∀ w : Pt, ({v, u, w} : Finset Pt) = {u, v, w} := fun w => by ext z; simp; tauto
  exact leftFace_unique K (heq w₁ ▸ hf₁) (heq w₂ ▸ hf₂)
    (by unfold cross2 at h1 ⊢; linarith) (by unfold cross2 at h2 ⊢; linarith)

/-- Faces of `P.K` incident to vertex `v`. -/
noncomputable def facesAt {C : ContainerData} (P : PhysicalComplex C) (v : Pt) : Finset (Finset Pt) :=
  P.K.faces.filter (fun f => v ∈ f)

/-- Neighbors of vertex `v` in `P.K`. -/
noncomputable def nbrs {C : ContainerData} (P : PhysicalComplex C) (v : Pt) : Finset Pt :=
  C.V.filter (fun u => s(v, u) ∈ P.K.edges)

/-- CCW successor of neighbor `u` around `v`: the unique `w` with `{v, u, w} ∈ P.K.faces`
and `0 < cross2 v u w` (default `u` if none exists). -/
noncomputable def nextNbr {C : ContainerData} (P : PhysicalComplex C) (v u : Pt) : Pt :=
  if h : ∃ w : Pt, ({v, u, w} : Finset Pt) ∈ P.K.faces ∧ 0 < cross2 v u w then h.choose else u

/-- CW predecessor of neighbor `w` around `v`: the unique `u` with `{v, u, w} ∈ P.K.faces`
and `0 < cross2 v u w` (default `w` if none exists). -/
noncomputable def prevNbr {C : ContainerData} (P : PhysicalComplex C) (v w : Pt) : Pt :=
  if h : ∃ u : Pt, ({v, u, w} : Finset Pt) ∈ P.K.faces ∧ 0 < cross2 v u w then h.choose else w

lemma nextNbr_eq_of_face {C : ContainerData} (P : PhysicalComplex C) {v u w : Pt}
    (hf : ({v, u, w} : Finset Pt) ∈ P.K.faces) (hcr : 0 < cross2 v u w) :
    nextNbr P v u = w := by
  have hex : ∃ w' : Pt, ({v, u, w'} : Finset Pt) ∈ P.K.faces ∧ 0 < cross2 v u w' := ⟨w, hf, hcr⟩
  unfold nextNbr; rw [dif_pos hex]
  exact leftFace_unique P.K hex.choose_spec.1 hf hex.choose_spec.2 hcr

lemma prevNbr_eq_of_face {C : ContainerData} (P : PhysicalComplex C) {v u w : Pt}
    (hf : ({v, u, w} : Finset Pt) ∈ P.K.faces) (hcr : 0 < cross2 v u w) :
    prevNbr P v w = u := by
  have hex : ∃ u' : Pt, ({v, u', w} : Finset Pt) ∈ P.K.faces ∧ 0 < cross2 v u' w := ⟨u, hf, hcr⟩
  unfold prevNbr; rw [dif_pos hex]
  have heq : ∀ x : Pt, ({v, x, w} : Finset Pt) = {v, w, x} := fun x => by ext z; simp; tauto
  exact rightFace_unique P.K (heq _ ▸ hex.choose_spec.1) (heq _ ▸ hf)
    (by unfold cross2 at *; linarith [hex.choose_spec.2]) (by unfold cross2 at *; linarith)

private lemma incFace_third_vertex {V : Finset Pt} (K : PlanarComplex V) {v u : Pt}
    (hvu : v ≠ u) {f : Finset Pt} (hf : f ∈ incFaces K s(v, u)) :
    ∃ w : Pt, v ≠ w ∧ u ≠ w ∧ f = {v, u, w} ∧ w ∈ V := by
  have hfK : f ∈ K.faces := (Finset.mem_filter.mp hf).1
  have hv : v ∈ f := (Finset.mem_filter.mp hf).2 v (Sym2.mem_mk_left v u)
  have hu : u ∈ f := (Finset.mem_filter.mp hf).2 u (Sym2.mem_mk_right v u)
  have hrem : (f \ ({v, u} : Finset Pt)).card = 1 := by
    have hsub : ({v, u} : Finset Pt) ⊆ f := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hvu, K.faces_card f hfK]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hrem
  have hw_mem : w ∈ f \ ({v, u} : Finset Pt) := by rw [hw_eq]; simp
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw_mem
  have hfeq : f = {v, u, w} := by
    ext x; constructor
    · intro hx
      by_cases h1 : x = v; subst h1; simp
      by_cases h2 : x = u; subst h2; simp
      have : x ∈ f \ ({v, u} : Finset Pt) := Finset.mem_sdiff.mpr ⟨hx, by simp [h1, h2]⟩
      rw [hw_eq, Finset.mem_singleton] at this; subst this; simp
    · intro hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact hv | exact hu | exact hw_mem.1
  exact ⟨w, Ne.symm hw_mem.2.1, Ne.symm hw_mem.2.2, hfeq, K.faces_sub f hfK hw_mem.1⟩

/-- Every interior edge `s(v, u)` has a unique left face (`0 < cross2 v u w₁`) and unique right face
(`cross2 v u w₂ < 0`). -/
lemma int_edge_left_right_faces {C : ContainerData} (P : PhysicalComplex C) {v u : Pt}
    (he : s(v, u) ∈ P.K.edges) (hnot : s(v, u) ∉ polyEdgeSet C.Q) :
    (∃ w₁ : Pt, ({v, u, w₁} : Finset Pt) ∈ P.K.faces ∧ 0 < cross2 v u w₁) ∧
    (∃ w₂ : Pt, ({v, u, w₂} : Finset Pt) ∈ P.K.faces ∧ cross2 v u w₂ < 0) := by
  have hvu : v ≠ u := fun h => P.K.edges_nodiag s(v, u) he (by subst h; rfl)
  have hinc2 : edgeInc P.K s(v, u) = 2 := P.hinc_int _ he hnot
  obtain ⟨f₁, f₂, hf12, hpair⟩ := Finset.card_eq_two.mp hinc2
  have hf1_inc : f₁ ∈ incFaces P.K s(v, u) := by rw [hpair]; simp
  have hf2_inc : f₂ ∈ incFaces P.K s(v, u) := by rw [hpair]; simp
  obtain ⟨w₁, hvw1, huw1, rfl, _⟩ := incFace_third_vertex P.K hvu hf1_inc
  obtain ⟨w₂, hvw2, huw2, rfl, _⟩ := incFace_third_vertex P.K hvu hf2_inc
  have hf1 : ({v, u, w₁} : Finset Pt) ∈ P.K.faces := (Finset.mem_filter.mp hf1_inc).1
  have hf2 : ({v, u, w₂} : Finset Pt) ∈ P.K.faces := (Finset.mem_filter.mp hf2_inc).1
  have hw12 : w₁ ≠ w₂ := fun h => hf12 (by rw [h])
  have hc1 := P.K.faces_nondeg v u w₁ hf1 hvu hvw1 huw1
  have hc2 := P.K.faces_nondeg v u w₂ hf2 hvu hvw2 huw2
  rcases lt_or_gt_of_ne hc1 with h1n | h1p <;> rcases lt_or_gt_of_ne hc2 with h2n | h2p
  · exact absurd (rightFace_unique P.K hf1 hf2 h1n h2n) hw12
  · exact ⟨⟨w₂, hf2, h2p⟩, ⟨w₁, hf1, h1n⟩⟩
  · exact ⟨⟨w₁, hf1, h1p⟩, ⟨w₂, hf2, h2n⟩⟩
  · exact absurd (leftFace_unique P.K hf1 hf2 h1p h2p) hw12

/-- For every boundary link `C.Q[i] → C.Q[nextFin i]`: forward has a unique left face and no right
face; backward has a unique right face and no left face. -/
lemma bdry_edge_one_sided {C : ContainerData} (P : PhysicalComplex C) (i : Fin C.Q.length) :
    (∃ w : Pt, ({C.Q[i], C.Q[nextFin i], w} : Finset Pt) ∈ P.K.faces ∧ 0 < cross2 C.Q[i] C.Q[nextFin i] w) ∧
    (¬ ∃ w : Pt, ({C.Q[i], C.Q[nextFin i], w} : Finset Pt) ∈ P.K.faces ∧ cross2 C.Q[i] C.Q[nextFin i] w < 0) := by
  have he : s(C.Q[i], C.Q[nextFin i]) ∈ P.K.edges :=
    P.hbdry_sub (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hne : C.Q[i] ≠ C.Q[nextFin i] := fun h => P.K.edges_nodiag _ he (by rw [h]; rfl)
  obtain ⟨f, hf_eq⟩ := Finset.card_eq_one.mp (P.hinc_bdry i)
  have hf_inc : f ∈ incFaces P.K s(C.Q[i], C.Q[nextFin i]) := by rw [hf_eq]; simp
  obtain ⟨w, _, _, rfl, _⟩ := incFace_third_vertex P.K hne hf_inc
  have hfK : ({C.Q[i], C.Q[nextFin i], w} : Finset Pt) ∈ P.K.faces := (Finset.mem_filter.mp hf_inc).1
  have hccw := P.hbdry_face_ccw i w hfK
  refine ⟨⟨w, hfK, hccw⟩, ?_⟩
  rintro ⟨w', hf', hneg⟩
  linarith [P.hbdry_face_ccw i w' hf']

/-- Along any `m`-step CCW chain `u 0, u 1, ..., u m` around `v`, the unit complex ray rotates
by `deg (∑ j : Fin m, angleDeg (u j) v (u (j + 1)))`. -/
lemma unitC_chain_rot (v : Pt) (u : ℕ → Pt) (m : ℕ)
    (hstep : ∀ j < m, 0 < cross2 v (u j) (u (j + 1))) :
    unitC v (u m) = unitC v (u 0) *
      Complex.exp ((deg (∑ j : Fin m, angleDeg (u j.val) v (u (j.val + 1))) : ℂ) * Complex.I) := by
  induction m with
  | zero => simp [deg]
  | succ m ih =>
    have h1 := ih (fun j hj => hstep j (by omega))
    have h2 := unitC_rot_angleDeg (hstep m (by omega))
    rw [h2, h1, mul_assoc, ← Complex.exp_add, ← add_mul]
    congr 2; rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last, deg]
    push_cast; ring

/-- Any closed `m`-cycle (`m ≥ 1`) of CCW steps around `v` has total angle sum `≥ 360°`. -/
lemma closed_ccw_cycle_angle_ge_360 (v : Pt) (u : ℕ → Pt) (m : ℕ) (hm : 1 ≤ m)
    (hstep : ∀ j < m, 0 < cross2 v (u j) (u (j + 1))) (hcl : u m = u 0) :
    360 ≤ ∑ j : Fin m, angleDeg (u j.val) v (u (j.val + 1)) := by
  have hrot := unitC_chain_rot v u m hstep
  rw [hcl] at hrot
  have hu0 : u 0 ≠ v := fun h => by have := hstep 0 (by omega); rw [h] at this; unfold cross2 at this; linarith
  have hexp1 : Complex.exp ((deg (∑ j : Fin m, angleDeg (u j.val) v (u (j.val + 1))) : ℂ) * Complex.I) = 1 :=
    mul_left_cancel₀ (unitC_ne_zero hu0) (by rw [mul_one]; exact hrot.symm)
  obtain ⟨N, hN⟩ := Complex.exp_eq_one_iff.mp hexp1
  have him : deg (∑ j : Fin m, angleDeg (u j.val) v (u (j.val + 1))) = (N : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hN
    simp at this; linarith
  have hpi := Real.pi_pos
  have hΘ_eq : ∑ j : Fin m, angleDeg (u j.val) v (u (j.val + 1)) = 360 * (N : ℝ) := by
    unfold deg at him
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
    have h1 : (∑ j : Fin m, angleDeg (u j.val) v (u (j.val + 1))) * Real.pi = 360 * (N : ℝ) * Real.pi := by linarith
    exact mul_right_cancel₀ hpi_ne h1
  have hΘ_pos : 0 < ∑ j : Fin m, angleDeg (u j.val) v (u (j.val + 1)) := by
    refine Finset.sum_pos (fun j _ => ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hd := (cos_sin_add_deg_angleDeg (hstep j.val j.isLt)).1
    unfold deg at hd; nlinarith
  have hN_pos : 1 ≤ N := by
    have : (0 : ℝ) < (N : ℝ) := by nlinarith
    have : (0 : ℤ) < N := by exact_mod_cast this
    omega
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
  linarith

/-- Every vertex `v ∈ C.V` belongs to at least one face of `P.K` (so `nbrs P v` is nonempty). -/
lemma vertex_has_face {C : ContainerData} (P : PhysicalComplex C) {v : Pt} (hv : v ∈ C.V) :
    (facesAt P v).Nonempty := by
  obtain ⟨f, hfK, hvf⟩ := (P.hcovers v).mp (C.hV_in_star v hv)
  refine ⟨f, Finset.mem_filter.mpr ⟨hfK, ?_⟩⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (P.K.faces_card f hfK)
  rcases mem_closedTri_triple.mp hvf with ⟨u, w, z, hu, hw, hz, hsum, rfl⟩
  by_contra hnot
  have hna : u • a + w • b + z • c ≠ a := fun h => hnot (by rw [h]; simp)
  have hnb : u • a + w • b + z • c ≠ b := fun h => hnot (by rw [h]; simp)
  have hnc : u • a + w • b + z • c ≠ c := fun h => hnot (by rw [h]; simp)
  by_cases hu0 : u = 0
  · by_cases hw0 : w = 0
    · apply hnc; rw [hu0, hw0, show z = 1 by linarith]; simp
    · by_cases hz0 : z = 0
      · apply hnb; rw [hu0, hz0, show w = 1 by linarith]; simp
      · have he : s(b, c) ∈ P.K.edges := P.K.faces_edges _ hfK b (by simp) c (by simp) hbc
        have hw_pos : 0 < w := lt_of_le_of_ne hw (Ne.symm hw0)
        exact P.K.disj_v_e _ hv _ he ⟨z, lt_of_le_of_ne hz (Ne.symm hz0), by linarith,
          by rw [hu0, zero_smul, zero_add, show w = 1 - z by linarith]⟩
  · by_cases hw0 : w = 0
    · by_cases hz0 : z = 0
      · apply hna; rw [hw0, hz0, show u = 1 by linarith]; simp
      · have he : s(a, c) ∈ P.K.edges := P.K.faces_edges _ hfK a (by simp) c (by simp) hac
        have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
        exact P.K.disj_v_e _ hv _ he ⟨z, lt_of_le_of_ne hz (Ne.symm hz0), by linarith,
          by rw [hw0, zero_smul, add_zero, show u = 1 - z by linarith]⟩
    · by_cases hz0 : z = 0
      · have he : s(a, b) ∈ P.K.edges := P.K.faces_edges _ hfK a (by simp) b (by simp) hab
        have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
        exact P.K.disj_v_e _ hv _ he ⟨w, lt_of_le_of_ne hw (Ne.symm hw0), by linarith,
          by rw [hz0, zero_smul, add_zero, show u = 1 - w by linarith]⟩
      · exact P.K.disj_v_f _ hv _ hfK
          ((mem_faceInt_triple hab hac hbc).mpr ⟨u, w, z, lt_of_le_of_ne hu (Ne.symm hu0),
            lt_of_le_of_ne hw (Ne.symm hw0), lt_of_le_of_ne hz (Ne.symm hz0), hsum, rfl⟩)

/-- At any interior vertex `v ∈ C.V \ C.Q.toFinset`, `nextNbr P v` forms a single CCW cycle of
length `d = (nbrs P v).card = (facesAt P v).card ≥ 4` with `∑_{f ∋ v} faceAngle f v = 360`. -/
lemma interior_vertex_fan {C : ContainerData} (P : PhysicalComplex C) {v : Pt}
    (hv : v ∈ C.V) (hnotQ : v ∉ C.Q.toFinset) :
    let d := (nbrs P v).card
    4 ≤ d ∧ (facesAt P v).card = d ∧
    (∀ u ∈ nbrs P v, nextNbr P v u ∈ nbrs P v ∧ prevNbr P v (nextNbr P v u) = u ∧
      nextNbr P v (prevNbr P v u) = u ∧
      ({v, u, nextNbr P v u} : Finset Pt) ∈ facesAt P v ∧ 0 < cross2 v u (nextNbr P v u)) ∧
    (∀ u ∈ nbrs P v, (nextNbr P v)^[d] u = u ∧ ∀ m, 0 < m → m < d → (nextNbr P v)^[m] u ≠ u) ∧
    (∑ f ∈ facesAt P v, faceAngle f v = 360) := by
  have hnot_bdry : ∀ u : Pt, s(v, u) ∉ polyEdgeSet C.Q := by
    intro u he
    rcases Finset.mem_image.mp he with ⟨i, _, hi⟩
    rw [Sym2.eq_iff] at hi
    rcases hi with ⟨h1, _⟩ | ⟨_, h1⟩
    · exact hnotQ (List.mem_toFinset.mpr (h1 ▸ List.getElem_mem i.isLt))
    · exact hnotQ (List.mem_toFinset.mpr (h1 ▸ List.getElem_mem (nextFin i).isLt))
  have hstep_prop : ∀ u ∈ nbrs P v, nextNbr P v u ∈ nbrs P v ∧ prevNbr P v (nextNbr P v u) = u ∧
      nextNbr P v (prevNbr P v u) = u ∧
      ({v, u, nextNbr P v u} : Finset Pt) ∈ facesAt P v ∧ 0 < cross2 v u (nextNbr P v u) := by
    intro u hu
    have he : s(v, u) ∈ P.K.edges := (Finset.mem_filter.mp hu).2
    obtain ⟨⟨w₁, hf1, hc1⟩, ⟨w₂, hf2, hc2⟩⟩ := int_edge_left_right_faces P he (hnot_bdry u)
    have hnw : nextNbr P v u = w₁ := nextNbr_eq_of_face P hf1 hc1
    have hpw : prevNbr P v u = w₂ := by
      have heq : ({v, w₂, u} : Finset Pt) = {v, u, w₂} := by ext z; simp; tauto
      exact prevNbr_eq_of_face P (heq.symm ▸ hf2) (by unfold cross2 at hc2 ⊢; linarith)
    have hvw1 : v ≠ w₁ := fun h => by rw [h] at hc1; unfold cross2 at hc1; linarith
    have hw1_mem : w₁ ∈ nbrs P v := Finset.mem_filter.mpr ⟨P.K.faces_sub _ hf1 (by simp),
      P.K.faces_edges _ hf1 v (by simp) w₁ (by simp) hvw1⟩
    have hf1_at : ({v, u, w₁} : Finset Pt) ∈ facesAt P v := Finset.mem_filter.mpr ⟨hf1, by simp⟩
    have heq2 : ({v, w₂, u} : Finset Pt) = {v, u, w₂} := by ext z; simp; tauto
    refine ⟨hnw ▸ hw1_mem, by rw [hnw]; exact prevNbr_eq_of_face P hf1 hc1,
      by rw [hpw]; exact nextNbr_eq_of_face P (heq2.symm ▸ hf2) (by unfold cross2 at hc2 ⊢; linarith),
      hnw ▸ hf1_at, hnw ▸ hc1⟩
  -- Map `u ↦ {v, u, nextNbr P v u}` is a bijection `nbrs P v → facesAt P v`:
  have hmap_bij : (nbrs P v).image (fun u => ({v, u, nextNbr P v u} : Finset Pt)) = facesAt P v := by
    ext f; simp only [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact (hstep_prop u hu).2.2.2.1
    · intro hf
      have hfK := (Finset.mem_filter.mp hf).1
      have hvf := (Finset.mem_filter.mp hf).2
      have hcard : (f.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvf, P.K.faces_card f hfK]
      obtain ⟨x, y, hxy, her⟩ := Finset.card_eq_two.mp hcard
      have hfeq : f = {v, x, y} := by rw [← Finset.insert_erase hvf, her]
      have hvx : v ≠ x := fun h => by subst h; have := Finset.notMem_erase v f; rw [her] at this; simp at this
      have hvy : v ≠ y := fun h => by subst h; have := Finset.notMem_erase v f; rw [her] at this; simp at this
      have hcr := P.K.faces_nondeg v x y (hfeq ▸ hfK) hvx hvy hxy
      rcases lt_or_gt_of_ne hcr with hneg | hpos
      · have hy_nbr : y ∈ nbrs P v := Finset.mem_filter.mpr ⟨P.K.faces_sub _ hfK (by rw [hfeq]; simp),
          P.K.faces_edges _ hfK v (by rw [hfeq]; simp) y (by rw [hfeq]; simp) hvy⟩
        have hfeq' : ({v, y, x} : Finset Pt) = f := by rw [hfeq]; ext z; simp; tauto
        refine ⟨y, hy_nbr, ?_⟩
        rw [nextNbr_eq_of_face P (hfeq'.symm ▸ hfK) (by unfold cross2 at hneg ⊢; linarith)]; exact hfeq'
      · have hx_nbr : x ∈ nbrs P v := Finset.mem_filter.mpr ⟨P.K.faces_sub _ hfK (by rw [hfeq]; simp),
          P.K.faces_edges _ hfK v (by rw [hfeq]; simp) x (by rw [hfeq]; simp) hvx⟩
        refine ⟨x, hx_nbr, ?_⟩
        rw [nextNbr_eq_of_face P (hfeq ▸ hfK) hpos]; exact hfeq.symm
  have hmap_inj : Set.InjOn (fun u => ({v, u, nextNbr P v u} : Finset Pt)) (nbrs P v) := by
    intro u₁ hu₁ u₂ hu₂ heq
    dsimp only at heq
    have hc1 := (hstep_prop u₁ hu₁).2.2.2.2
    have hc2 := (hstep_prop u₂ hu₂).2.2.2.2
    have hu1_in : u₁ ∈ ({v, u₂, nextNbr P v u₂} : Finset Pt) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu1_in
    rcases hu1_in with rfl | rfl | h12
    · unfold cross2 at hc1; linarith
    · rfl
    · exfalso
      have hn1_in : nextNbr P v u₁ ∈ ({v, u₂, nextNbr P v u₂} : Finset Pt) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn1_in
      rcases hn1_in with hnv | hnu | hnn
      · rw [hnv] at hc1; unfold cross2 at hc1; linarith
      · rw [hnu, h12] at hc1; unfold cross2 at hc1 hc2; linarith
      · rw [hnn, h12] at hc1; unfold cross2 at hc1; linarith
  have hFcard : (facesAt P v).card = (nbrs P v).card := by
    rw [← hmap_bij, Finset.card_image_of_injOn hmap_inj]
  -- Every `u ∈ nbrs P v` has a minimal period `m ≥ 1` with `m ≤ d`, whose orbit has angle sum `≥ 360°`:
  have horbit_all : ∀ u ∈ nbrs P v,
      (nextNbr P v)^[(nbrs P v).card] u = u ∧
      (∀ m, 0 < m → m < (nbrs P v).card → (nextNbr P v)^[m] u ≠ u) ∧
      ∑ f ∈ facesAt P v, faceAngle f v = 360 := by
    intro u₀ hu₀
    have hmem_iter : ∀ n : ℕ, (nextNbr P v)^[n] u₀ ∈ nbrs P v := by
      intro n; induction n with
      | zero => exact hu₀
      | succ n ih => rw [Function.iterate_succ_apply']; exact (hstep_prop _ ih).1
    have hinj_next : Set.InjOn (nextNbr P v) (nbrs P v) := fun a ha b hb hab => by
      have := congrArg (prevNbr P v) hab
      rwa [(hstep_prop a ha).2.1, (hstep_prop b hb).2.1] at this
    -- Pigeonhole on `Fin ((nbrs P v).card + 1)` gives some `p > 0` with `f^[p] u₀ = u₀`:
    have hex_per : ∃ p : ℕ, 0 < p ∧ (nextNbr P v)^[p] u₀ = u₀ := by
      have hcard_lt : (nbrs P v).card < Fintype.card (Fin ((nbrs P v).card + 1)) := by simp
      obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun i : Fin ((nbrs P v).card + 1) => (⟨(nextNbr P v)^[i.val] u₀, hmem_iter i.val⟩ : nbrs P v))
        (by rw [Fintype.card_coe]; exact hcard_lt)
      have heq' : (nextNbr P v)^[i.val] u₀ = (nextNbr P v)^[j.val] u₀ := congrArg Subtype.val heq
      have hcancel : ∀ a b : ℕ, a < b → (nextNbr P v)^[a] u₀ = (nextNbr P v)^[b] u₀ →
          (nextNbr P v)^[b - a] u₀ = u₀ := by
        intro a
        induction a with
        | zero => intro b _ h; simpa using h.symm
        | succ a iha =>
          intro b hab h
          have h1 : (nextNbr P v) ((nextNbr P v)^[a] u₀) = (nextNbr P v) ((nextNbr P v)^[b - 1] u₀) := by
            rw [← Function.iterate_succ_apply' (nextNbr P v), ← Function.iterate_succ_apply' (nextNbr P v),
                show (b - 1).succ = b by omega]; exact h
          have h2 := hinj_next (hmem_iter a) (hmem_iter (b - 1)) h1
          have h3 := iha (b - 1) (by omega) h2
          rwa [show b - 1 - a = b - (a + 1) by omega] at h3
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact ⟨j.val - i.val, by omega, hcancel i.val j.val hlt heq'⟩
      · exact ⟨i.val - j.val, by omega, hcancel j.val i.val hgt heq'.symm⟩
    let m := Nat.find hex_per
    have hm_pos : 0 < m := (Nat.find_spec hex_per).1
    have hm_per : (nextNbr P v)^[m] u₀ = u₀ := (Nat.find_spec hex_per).2
    have hm_min : ∀ k, 0 < k → k < m → (nextNbr P v)^[k] u₀ ≠ u₀ := fun k hk1 hk2 h =>
      Nat.find_min hex_per hk2 ⟨hk1, h⟩
    have hm_inj : ∀ a b : Fin m, (nextNbr P v)^[a.val] u₀ = (nextNbr P v)^[b.val] u₀ → a = b := by
      intro a b hab; by_contra hne
      have hcancel : ∀ x y : ℕ, x < y → y < m → (nextNbr P v)^[x] u₀ = (nextNbr P v)^[y] u₀ → False := by
        intro x y hxy hym h
        have hstep_c : ∀ t : ℕ, t ≤ x → (nextNbr P v)^[x - t] u₀ = (nextNbr P v)^[y - t] u₀ := by
          intro t ht; induction t with
          | zero => simpa using h
          | succ t iht =>
            have hprev := iht (by omega)
            have h1 : (nextNbr P v) ((nextNbr P v)^[x - (t + 1)] u₀) = (nextNbr P v) ((nextNbr P v)^[y - (t + 1)] u₀) := by
              rw [← Function.iterate_succ_apply' (nextNbr P v), ← Function.iterate_succ_apply' (nextNbr P v),
                  show (x - (t + 1)).succ = x - t by omega, show (y - (t + 1)).succ = y - t by omega]; exact hprev
            exact hinj_next (hmem_iter _) (hmem_iter _) h1
        have h0 := hstep_c x le_rfl; rw [Nat.sub_self] at h0
        exact hm_min (y - x) (by omega) (by omega) h0.symm
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hcancel a.val b.val hlt b.isLt hab
      · exact hcancel b.val a.val hgt a.isLt hab.symm
    let orb : Finset Pt := Finset.univ.image (fun j : Fin m => (nextNbr P v)^[j.val] u₀)
    have horb_sub : orb ⊆ nbrs P v := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact hmem_iter j.val
    have horb_card : orb.card = m := by
      rw [Finset.card_image_of_injective _ (fun a b h => hm_inj a b h), Finset.card_univ, Fintype.card_fin]
    -- Angle sum over `orb` is `≥ 360°`, while total angle sum over `facesAt P v` is `≤ 360°`:
    have horb_ang : 360 ≤ ∑ j : Fin m, faceAngle ({v, (nextNbr P v)^[j.val] u₀, (nextNbr P v)^[j.val + 1] u₀} : Finset Pt) v := by
      have hge := closed_ccw_cycle_angle_ge_360 v (fun n => (nextNbr P v)^[n] u₀) m hm_pos
        (fun j _ => by rw [Function.iterate_succ_apply']; exact (hstep_prop _ (hmem_iter j)).2.2.2.2) hm_per
      refine hge.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
      have hcr := (hstep_prop _ (hmem_iter j.val)).2.2.2.2
      rw [← Function.iterate_succ_apply' (nextNbr P v)] at hcr
      have h1 : v ≠ (nextNbr P v)^[j.val] u₀ := fun h => by rw [← h] at hcr; unfold cross2 at hcr; linarith
      have h2 : v ≠ (nextNbr P v)^[j.val + 1] u₀ := fun h => by rw [← h] at hcr; unfold cross2 at hcr; linarith
      have h3 : (nextNbr P v)^[j.val] u₀ ≠ (nextNbr P v)^[j.val + 1] u₀ := fun h => by rw [← h] at hcr; unfold cross2 at hcr; linarith
      exact (faceAngle_triple h1 h2 h3).1.symm
    let Forb : Finset (Finset Pt) := orb.image (fun u => ({v, u, nextNbr P v u} : Finset Pt))
    have hForb_sub : Forb ⊆ facesAt P v := by
      rw [← hmap_bij]; exact Finset.image_subset_image horb_sub
    have hForb_sum : ∑ f ∈ Forb, faceAngle f v =
        ∑ j : Fin m, faceAngle ({v, (nextNbr P v)^[j.val] u₀, (nextNbr P v)^[j.val + 1] u₀} : Finset Pt) v := by
      rw [Finset.sum_image (fun a ha b hb h => hmap_inj (horb_sub ha) (horb_sub hb) h),
          Finset.sum_image (fun a _ b _ h => hm_inj a b h)]
      refine Finset.sum_congr rfl fun j _ => by rw [Function.iterate_succ_apply']
    have hall_le : ∑ f ∈ facesAt P v, faceAngle f v ≤ 360 := sum_faceAngle_at_vertex_le_360 P.K v
    have hpos_face : ∀ f ∈ facesAt P v, 0 < faceAngle f v := by
      intro f hf
      rw [← hmap_bij] at hf; rcases Finset.mem_image.mp hf with ⟨u, hu, rfl⟩
      have hcr := (hstep_prop u hu).2.2.2.2
      have h1 : v ≠ u := fun h => by rw [← h] at hcr; unfold cross2 at hcr; linarith
      have h2 : v ≠ nextNbr P v u := fun h => by rw [← h] at hcr; unfold cross2 at hcr; linarith
      have h3 : u ≠ nextNbr P v u := fun h => by rw [← h] at hcr; unfold cross2 at hcr; linarith
      rw [(faceAngle_triple h1 h2 h3).1]
      have hd := (cos_sin_add_deg_angleDeg hcr).1
      unfold deg at hd; nlinarith [Real.pi_pos]
    have hForb_eq : Forb = facesAt P v := by
      by_contra hne_F
      have hss : Forb ⊂ facesAt P v := ssubset_iff_subset_ne.mpr ⟨hForb_sub, hne_F⟩
      obtain ⟨f_ex, hf_ex, hnot_ex⟩ := Finset.exists_of_ssubset hss
      have hsplit := Finset.sum_sdiff hForb_sub (f := fun f => faceAngle f v)
      have hdiff_pos : 0 < ∑ f ∈ facesAt P v \ Forb, faceAngle f v :=
        Finset.sum_pos (fun f hf => hpos_face f (Finset.mem_sdiff.mp hf).1)
          ⟨f_ex, Finset.mem_sdiff.mpr ⟨hf_ex, hnot_ex⟩⟩
      linarith
    have hm_eq : m = (nbrs P v).card := by
      have h1 : Forb.card = (facesAt P v).card := congrArg Finset.card hForb_eq
      rw [Finset.card_image_of_injOn (fun a ha b hb h => hmap_inj (horb_sub ha) (horb_sub hb) h),
          horb_card, hFcard] at h1
      exact h1
    refine ⟨hm_eq ▸ hm_per, fun k hk1 hk2 => hm_min k hk1 (hm_eq ▸ hk2), by linarith [hForb_eq ▸ hForb_sum]⟩
  -- Pick any neighbor `u₀ ∈ nbrs P v` (exists since `vertex_has_face` gives a face at `v`):
  obtain ⟨f₀, hf₀⟩ := vertex_has_face P hv
  rw [← hmap_bij] at hf₀
  obtain ⟨u₀, hu₀, _⟩ := Finset.mem_image.mp hf₀
  have hsum360 : ∑ f ∈ facesAt P v, faceAngle f v = 360 := (horbit_all u₀ hu₀).2.2
  have hlt120 : ∀ f ∈ facesAt P v, faceAngle f v < 120 := by
    intro f hf
    rw [← hmap_bij] at hf; rcases Finset.mem_image.mp hf with ⟨u, hu, rfl⟩
    have hfK := (Finset.mem_filter.mp (hstep_prop u hu).2.2.2.1).1
    have hcr := (hstep_prop u hu).2.2.2.2
    have h1 : v ≠ u := fun h => by rw [← h] at hcr; unfold cross2 at hcr; linarith
    have h2 : v ≠ nextNbr P v u := fun h => by rw [← h] at hcr; unfold cross2 at hcr; linarith
    have h3 : u ≠ nextNbr P v u := fun h => by rw [← h] at hcr; unfold cross2 at hcr; linarith
    rw [(faceAngle_triple h1 h2 h3).1]
    have hR := P.hcircum_lt_one _ hfK
    rw [faceCircumradius_triple h1 h2 h3] at hR
    exact angleDeg_lt_120_of_circumradius_lt_one (ne_of_gt hcr)
      (C.hsep hv (P.K.faces_sub _ hfK (by simp)) h1)
      (C.hsep hv (P.K.faces_sub _ hfK (by simp)) h2) hR
  have hd4 : 4 ≤ (nbrs P v).card := by
    have hlt_sum : ∑ f ∈ facesAt P v, faceAngle f v < ∑ _f ∈ facesAt P v, (120 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (vertex_has_face P hv) hlt120
    rw [hsum360, Finset.sum_const, nsmul_eq_mul, hFcard] at hlt_sum
    have h3 : (3 : ℝ) < ((nbrs P v).card : ℝ) := by linarith
    have : 3 < (nbrs P v).card := by exact_mod_cast h3
    omega
  exact ⟨hd4, hFcard, hstep_prop, fun u hu => ⟨(horbit_all u hu).1, (horbit_all u hu).2.1⟩, hsum360⟩

/-! ### Part 4: Boundary heights, inclinations, boundary fans, Euler formula & budget -/

/-- Reference sector count `t(i) ∈ {1, 2, 3}` at boundary vertex `C.Q[i]`:
`3` at noncorner wall vertices, `2` at `120°` corners (`r = 0, 2` of `stdRhom ℓ`), `1` at `60°` corners. -/
def refT (C : ContainerData) (i : Fin C.Q.length) : ℕ :=
  if i.val % C.k ≠ 0 then 3
  else if C.isRhom && (i.val / C.k = 0 || i.val / C.k = 2) then 2
  else 1

/-- Side direction angle (in degrees) of container side `r`:
- Triangle (`isRhom = false`): `0°, 120°, 240°`.
- Rhombus (`isRhom = true`): `300°, 60°, 120°, 240°`. -/
def sideDirDeg (isRhom : Bool) (r : ℕ) : ℝ :=
  if isRhom then
    match r with | 0 => 300 | 1 => 60 | 2 => 120 | _ => 240
  else
    match r with | 0 => 0 | 1 => 120 | _ => 240

/-- Height `u_i` of boundary vertex `C.Q[i]` above its container side `r = i.val / C.k`. -/
noncomputable def wallHeight (C : ContainerData) (i : Fin C.Q.length) : ℝ :=
  let r : ℕ := i.val / C.k
  have hr : r < C.C.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← C.hQ_len]; exact i.isLt)
  have hCpos : 0 < C.C.length := by rw [C.hC_len]; cases C.isRhom <;> simp
  (toHoriz (C.C[r]'hr) (C.C[(r + 1) % C.C.length]'(Nat.mod_lt _ hCpos)) C.ℓ C.Q[i]) 1

/-- Signed inclination `ψ_i ∈ (-30°, 30°)` of boundary link `C.Q[i] → C.Q[nextFin i]`
relative to its reference side `r = i.val / C.k`. -/
noncomputable def linkIncl (C : ContainerData) (i : Fin C.Q.length) : ℝ :=
  arcsind ((wallHeight C (nextFin i) - wallHeight C i) / dist C.Q[i] C.Q[nextFin i])

lemma sideDirDeg_unitVec (C : ContainerData) (r : ℕ) (hr : r < C.C.length) :
    let hCpos : 0 < C.C.length := by rw [C.hC_len]; cases C.isRhom <;> simp
    let U := C.C[r]'hr
    let W := C.C[(r + 1) % C.C.length]'(Nat.mod_lt _ hCpos)
    (W 0 - U 0) / C.ℓ = cosd (sideDirDeg C.isRhom r) ∧
    (W 1 - U 1) / C.ℓ = sind (sideDirDeg C.isRhom r) := by
  have hℓne : C.ℓ ≠ 0 := ne_of_gt C.hℓ_pos
  have hc0 : cosd 0 = 1 := by unfold cosd deg; simp
  have hs0 : sind 0 = 0 := by unfold sind deg; simp
  have hc60 : cosd 60 = 1 / 2 := by
    unfold cosd deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.cos_pi_div_three]
  have hs60 : sind 60 = Real.sqrt 3 / 2 := by
    unfold sind deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.sin_pi_div_three]
  have hc120 : cosd 120 = -(1 / 2) := by
    unfold cosd deg; rw [show (120 : ℝ) * Real.pi / 180 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hs120 : sind 120 = Real.sqrt 3 / 2 := by
    unfold sind deg; rw [show (120 : ℝ) * Real.pi / 180 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hc240 : cosd 240 = -(1 / 2) := by
    unfold cosd deg; rw [show (240 : ℝ) * Real.pi / 180 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]
  have hs240 : sind 240 = -(Real.sqrt 3 / 2) := by
    unfold sind deg; rw [show (240 : ℝ) * Real.pi / 180 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]
  have hc300 : cosd 300 = 1 / 2 := by
    unfold cosd deg; rw [show (300 : ℝ) * Real.pi / 180 = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub, Real.cos_pi_div_three]
  have hs300 : sind 300 = -(Real.sqrt 3 / 2) := by
    unfold sind deg; rw [show (300 : ℝ) * Real.pi / 180 = 2 * Real.pi - Real.pi / 3 by ring, Real.sin_two_pi_sub, Real.sin_pi_div_three]
  by_cases hR : C.isRhom = false
  · have hCeq : C.C = [stdV0 C.ℓ, stdV1 C.ℓ, stdV2 C.ℓ] := by rw [C.hC_eq, hR]; simp
    have hr3 : r < 3 := by rw [C.hC_len, hR] at hr; simpa using hr
    dsimp only; unfold sideDirDeg; simp only [hR, Bool.false_eq_true, ↓reduceIte]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
    · simp only [hCeq, List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ,
        stdV0, stdV1, mkPt_zero, mkPt_one, hc0, hs0]
      exact ⟨by field_simp [hℓne]; ring, by simp⟩
    · simp only [hCeq, List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ,
        stdV1, stdV2, mkPt_zero, mkPt_one, hc120, hs120]
      exact ⟨by field_simp [hℓne]; ring, by field_simp [hℓne]; ring⟩
    · simp only [hCeq, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.mod_self,
        List.getElem_cons_zero, List.getElem_cons_succ, stdV2, stdV0, mkPt_zero, mkPt_one, hc240, hs240]
      exact ⟨by field_simp [hℓne]; ring, by field_simp [hℓne]; ring⟩
  · have hRt : C.isRhom = true := by cases h : C.isRhom <;> simp_all
    have hCeq : C.C = stdRhomPoly C.ℓ := by rw [C.hC_eq, hRt]; simp
    have hr4 : r < 4 := by rw [C.hC_len, hRt] at hr; simpa using hr
    dsimp only; unfold sideDirDeg; simp only [hRt, ↓reduceIte]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
    · simp only [hCeq, stdRhomPoly, List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ,
        mkPt_zero, mkPt_one, hc300, hs300]
      exact ⟨by field_simp [hℓne]; ring, by field_simp [hℓne]; ring⟩
    · simp only [hCeq, stdRhomPoly, List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ,
        mkPt_zero, mkPt_one, hc60, hs60]
      exact ⟨by field_simp [hℓne]; ring, by field_simp [hℓne]; ring⟩
    · simp only [hCeq, stdRhomPoly, List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ,
        mkPt_zero, mkPt_one, hc120, hs120]
      exact ⟨by field_simp [hℓne]; ring, by field_simp [hℓne]; ring⟩
    · simp only [hCeq, stdRhomPoly, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.mod_self,
        List.getElem_cons_zero, List.getElem_cons_succ, mkPt_zero, mkPt_one, hc240, hs240]
      exact ⟨by field_simp [hℓne]; ring, by field_simp [hℓne]; ring⟩

lemma wallHeight_corner_zero (C : ContainerData) (i : Fin C.Q.length) (h0 : i.val % C.k = 0) :
    wallHeight C i = 0 := by
  have hk0 : 0 < C.k := by have := C.hk; omega
  have hr : i.val / C.k < C.C.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← C.hQ_len]; exact i.isLt)
  have hieq : (i.val / C.k) * C.k = i.val := by
    have h1 := Nat.div_add_mod i.val C.k; rw [h0, add_zero, Nat.mul_comm] at h1; exact h1
  have hQi : C.Q[i] = C.C[i.val / C.k]'hr := by
    have h1 := C.hQ_corners (i.val / C.k) hr
    exact (list_get_eq hieq.symm).trans h1
  unfold wallHeight; dsimp only; rw [hQi, toHoriz_U]; simp

set_option maxHeartbeats 800000 in
lemma wallHeight_and_linkIncl_props (C : ContainerData) (i : Fin C.Q.length) :
    0 ≤ wallHeight C i ∧ wallHeight C i < 1 / 2 ∧
    |linkIncl C i| < 30 ∧
    0 ≤ (wallHeight C (nextFin i) - wallHeight C i) * linkIncl C i ∧
    |linkIncl C i| ≤ 60 * |wallHeight C (nextFin i) - wallHeight C i| ∧
    unitC C.Q[i] C.Q[nextFin i] =
      Complex.exp ((deg (sideDirDeg C.isRhom (i.val / C.k) + linkIncl C i) : ℂ) * Complex.I) := by
  have hk0 : 0 < C.k := by have := C.hk; omega
  set r := i.val / C.k
  set j := i.val % C.k
  have hr : r < C.C.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← C.hQ_len]; exact i.isLt)
  have hj : j < C.k := Nat.mod_lt i.val hk0
  have hCpos : 0 < C.C.length := by rw [C.hC_len]; cases C.isRhom <;> simp
  have hi_eq : r * C.k + j = i.val := by have := Nat.div_add_mod i.val C.k; dsimp only [r, j]; linarith
  set U := C.C[r]'hr
  set W := C.C[(r + 1) % C.C.length]'(Nat.mod_lt _ hCpos)
  set fr := toHoriz U W C.ℓ
  have hsc := C.hside_chain_x_lt r hr j hj
  have hA_eq : C.Q[r * C.k + j]'(by rw [C.hQ_len]; exact lt_of_lt_of_le (show r * C.k + j < (r + 1) * C.k by nlinarith) (Nat.mul_le_mul_right C.k hr)) = C.Q[i] :=
    list_get_eq hi_eq
  have hB_eq : C.Q[(r * C.k + j + 1) % C.Q.length]'(Nat.mod_lt _ (by rw [C.hQ_len]; exact Nat.mul_pos hCpos hk0)) = C.Q[nextFin i] :=
    list_get_eq (by dsimp only [nextFin]; rw [hi_eq])
  rw [hA_eq, hB_eq] at hsc
  -- Verify `(fr C.Q[i]) 1 = wallHeight C i` and `(fr C.Q[nextFin i]) 1 = wallHeight C (nextFin i)`:
  have huA : (fr C.Q[i]) 1 = wallHeight C i := rfl
  have huB : (fr C.Q[nextFin i]) 1 = wallHeight C (nextFin i) := by
    by_cases hj1 : j + 1 < C.k
    · have hQlen : C.Q.length = C.C.length * C.k := C.hQ_len
      have hltQ : i.val + 1 < C.Q.length := by
        have : r + 1 ≤ C.C.length := hr; nlinarith [hQlen, hi_eq]
      have hdiv : (nextFin i).val / C.k = r := by
        dsimp only [nextFin]; rw [Nat.mod_eq_of_lt hltQ, ← hi_eq, add_assoc]
        exact mul_add_div_right r (j + 1) C.k hk0 hj1
      unfold wallHeight; dsimp only
      have hU : C.C[(nextFin i).val / C.k]'(Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← C.hQ_len]; exact (nextFin i).isLt)) = U :=
        list_get_eq hdiv
      have hW : C.C[((nextFin i).val / C.k + 1) % C.C.length]'(Nat.mod_lt _ hCpos) = W :=
        list_get_eq (by rw [hdiv])
      rw [hU, hW]
    · have hjeq : j + 1 = C.k := by omega
      have hQlen : C.Q.length = C.C.length * C.k := C.hQ_len
      have hmod0 : (nextFin i).val % C.k = 0 := by
        dsimp only [nextFin]
        by_cases hlast : r + 1 < C.C.length
        · have hltQ : i.val + 1 < C.Q.length := by nlinarith [hQlen, hi_eq]
          rw [Nat.mod_eq_of_lt hltQ, show i.val + 1 = (r + 1) * C.k by nlinarith [hi_eq, hjeq], Nat.mul_mod_left]
        · have heqQ : i.val + 1 = C.Q.length := by nlinarith [hQlen, hi_eq, hjeq, hr]
          rw [heqQ, Nat.mod_self, Nat.zero_mod]
      have hB_corner : C.Q[nextFin i] = W := by
        dsimp only [W]
        have hrn : (r + 1) % C.C.length < C.C.length := Nat.mod_lt _ hCpos
        rw [← C.hQ_corners ((r + 1) % C.C.length) hrn]
        apply list_get_eq; dsimp only [nextFin]
        by_cases hlast : r + 1 < C.C.length
        · have hltQ : i.val + 1 < C.Q.length := by nlinarith [hQlen, hi_eq]
          rw [Nat.mod_eq_of_lt hltQ, Nat.mod_eq_of_lt hlast]; nlinarith [hi_eq, hjeq]
        · have hr_top : r + 1 = C.C.length := by omega
          have heqQ : i.val + 1 = C.Q.length := by nlinarith [hQlen, hi_eq, hjeq, hr]
          rw [heqQ, Nat.mod_self, hr_top, Nat.mod_self, zero_mul]
      rw [wallHeight_corner_zero C (nextFin i) hmod0, hB_corner]
      dsimp only [fr]; rw [toHoriz_V C.hℓ_pos (C.hside_len r hr)]; simp
  have hne_AB : C.Q[i] ≠ C.Q[nextFin i] := fun h => by
    rw [h] at hsc; exact lt_irrefl _ hsc.2.1
  have hd_ge1 : 1 ≤ dist C.Q[i] C.Q[nextFin i] :=
    C.hsep (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem i.isLt)))
      (C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem (nextFin i).isLt))) hne_AB
  have hd_pos : 0 < dist C.Q[i] C.Q[nextFin i] := by linarith
  set Δu := wallHeight C (nextFin i) - wallHeight C i
  set d := dist C.Q[i] C.Q[nextFin i]
  set z := Δu / d
  have hΔu_lt : |Δu| < 1 / 2 := abs_lt.mpr ⟨by linarith [hsc.2.2.2.1, hsc.2.2.2.2.1, hsc.2.2.2.2.2.1, hsc.2.2.2.2.2.2.1],
    by linarith [hsc.2.2.2.1, hsc.2.2.2.2.1, hsc.2.2.2.2.2.1, hsc.2.2.2.2.2.2.1]⟩
  have hz_abs_le : |z| ≤ |Δu| := by
    dsimp only [z]; rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]; nlinarith [abs_nonneg Δu]
  have hz_lt_half : |z| < 1 / 2 := lt_of_le_of_lt hz_abs_le hΔu_lt
  have hψ_abs : |linkIncl C i| = arcsind |z| := by
    unfold linkIncl arcsind
    have h1 : |Real.arcsin z| = Real.arcsin |z| := by
      rcases le_total 0 z with hz0 | hz0
      · rw [abs_of_nonneg hz0, abs_of_nonneg (Real.arcsin_nonneg.mpr hz0)]
      · rw [abs_of_nonpos hz0, abs_of_nonpos (Real.arcsin_nonpos.mpr hz0), Real.arcsin_neg]
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 180), abs_of_pos Real.pi_pos, h1]
  have hψ_lt30 : |linkIncl C i| < 30 := by
    rw [hψ_abs, ← arcsind_half]
    unfold arcsind
    have hpi := Real.pi_pos
    have hlt := Real.strictMonoOn_arcsin ⟨by linarith [abs_nonneg z], by linarith⟩
      ⟨by norm_num, by norm_num⟩ hz_lt_half
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt (by norm_num)) hpi
  have hψ_sign : 0 ≤ Δu * linkIncl C i := by
    unfold linkIncl arcsind
    have hpi := Real.pi_pos
    rcases le_total 0 Δu with h0 | h0
    · have hz0 : 0 ≤ z := div_nonneg h0 (le_of_lt hd_pos)
      have ha0 : 0 ≤ Real.arcsin z := Real.arcsin_nonneg.mpr hz0
      exact mul_nonneg h0 (by positivity)
    · have hz0 : z ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 (le_of_lt hd_pos)
      have ha0 : Real.arcsin z ≤ 0 := Real.arcsin_nonpos.mpr hz0
      have hdiv : Real.arcsin z * 180 / Real.pi ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) (le_of_lt hpi)
      nlinarith
  have hψ_60 : |linkIncl C i| ≤ 60 * |Δu| := by
    rw [hψ_abs]
    have h1 := arcsind_le_60_mul (abs_nonneg z) (le_of_lt hz_lt_half)
    linarith
  -- Finally verify `unitC C.Q[i] C.Q[nextFin i] = exp(deg(sideDirDeg + linkIncl) * I)`:
  have hunit : unitC C.Q[i] C.Q[nextFin i] =
      Complex.exp ((deg (sideDirDeg C.isRhom r + linkIncl C i) : ℂ) * Complex.I) := by
    have ⟨hce, hse⟩ := sideDirDeg_unitVec C r hr
    set gx := (fr C.Q[nextFin i]) 0 - (fr C.Q[i]) 0
    have hgx_pos : 0 < gx := by dsimp only [gx]; linarith [hsc.2.1]
    have hdist_eq : gx ^ 2 + Δu ^ 2 = d ^ 2 := by
      have hhd := toHoriz_dist C.hℓ_pos (C.hside_len r hr) C.Q[i] C.Q[nextFin i]
      have hds := distSq_eq_dist_sq (fr C.Q[i]) (fr C.Q[nextFin i])
      rw [hhd] at hds; unfold distSq at hds; rw [huA, huB] at hds; dsimp only [gx, Δu, d]; linarith
    have hsψ : sind (linkIncl C i) = z := by
      unfold sind deg linkIncl arcsind
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      rw [show Real.arcsin z * 180 / Real.pi * Real.pi / 180 = Real.arcsin z by field_simp [hpi]]
      exact Real.sin_arcsin (by linarith [(abs_lt.mp hz_lt_half).1]) (by linarith [(abs_lt.mp hz_lt_half).2])
    have hcψ : cosd (linkIncl C i) = gx / d := by
      have hsq : (cosd (linkIncl C i)) ^ 2 = (gx / d) ^ 2 := by
        have hpy : (sind (linkIncl C i)) ^ 2 + (cosd (linkIncl C i)) ^ 2 = 1 := by
          unfold sind cosd; exact Real.sin_sq_add_cos_sq _
        rw [hsψ] at hpy; dsimp only [z] at hpy
        have hd_ne : d ≠ 0 := ne_of_gt hd_pos
        rw [div_pow] at hpy ⊢; field_simp [hd_ne] at hpy ⊢; nlinarith [hdist_eq]
      have hcn : 0 ≤ cosd (linkIncl C i) := by
        unfold cosd deg linkIncl arcsind
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        rw [show Real.arcsin z * 180 / Real.pi * Real.pi / 180 = Real.arcsin z by field_simp [hpi]]
        exact Real.cos_arcsin_nonneg z
      have hgn : 0 ≤ gx / d := div_nonneg (le_of_lt hgx_pos) (le_of_lt hd_pos)
      nlinarith
    have hinvA := fromHoriz_toHoriz C.hℓ_pos (C.hside_len r hr) C.Q[i]
    have hinvB := fromHoriz_toHoriz C.hℓ_pos (C.hside_len r hr) C.Q[nextFin i]
    have hdx : C.Q[nextFin i] 0 - C.Q[i] 0 = gx * cosd (sideDirDeg C.isRhom r) - Δu * sind (sideDirDeg C.isRhom r) := by
      have hA0 := congrArg (fun p : Pt => p 0) hinvA
      have hB0 := congrArg (fun p : Pt => p 0) hinvB
      simp only [fromHoriz, mkPt_zero] at hA0 hB0
      rw [← hA0, ← hB0, hce, hse]; dsimp only [gx, Δu]; rw [← huA, ← huB]; ring
    have hdy : C.Q[nextFin i] 1 - C.Q[i] 1 = gx * sind (sideDirDeg C.isRhom r) + Δu * cosd (sideDirDeg C.isRhom r) := by
      have hA1 := congrArg (fun p : Pt => p 1) hinvA
      have hB1 := congrArg (fun p : Pt => p 1) hinvB
      simp only [fromHoriz, mkPt_one] at hA1 hB1
      rw [← hA1, ← hB1, hce, hse]; dsimp only [gx, Δu]; rw [← huA, ← huB]; ring
    have hd_ne : d ≠ 0 := ne_of_gt hd_pos
    apply Complex.ext
    · simp only [unitC, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      rw [show deg (sideDirDeg C.isRhom r + linkIncl C i) = deg (sideDirDeg C.isRhom r) + deg (linkIncl C i) by unfold deg; ring,
          Real.cos_add]
      change (C.Q[nextFin i] 0 - C.Q[i] 0) / d = cosd (sideDirDeg C.isRhom r) * cosd (linkIncl C i) -
        sind (sideDirDeg C.isRhom r) * sind (linkIncl C i)
      rw [hdx, hcψ, hsψ]; dsimp only [z]; field_simp [hd_ne]
    · simp only [unitC, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      rw [show deg (sideDirDeg C.isRhom r + linkIncl C i) = deg (sideDirDeg C.isRhom r) + deg (linkIncl C i) by unfold deg; ring,
          Real.sin_add]
      change (C.Q[nextFin i] 1 - C.Q[i] 1) / d = sind (sideDirDeg C.isRhom r) * cosd (linkIncl C i) +
        cosd (sideDirDeg C.isRhom r) * sind (linkIncl C i)
      rw [hdy, hcψ, hsψ]; dsimp only [z]; field_simp [hd_ne]
  exact ⟨huA ▸ hsc.2.2.2.1, huA ▸ hsc.2.2.2.2.1, hψ_lt30, hψ_sign, hψ_60, hunit⟩

lemma sideDirDeg_corner_turn (C : ContainerData) (i : Fin C.Q.length) :
    ∃ N : ℤ, sideDirDeg C.isRhom ((prevFin i).val / C.k) + 180 - sideDirDeg C.isRhom (i.val / C.k) =
      60 * (refT C i : ℝ) + 360 * (N : ℝ) := by
  have hk0 : 0 < C.k := by have := C.hk; omega
  have hQlen : C.Q.length = C.C.length * C.k := C.hQ_len
  have hCpos : 0 < C.C.length := by rw [C.hC_len]; cases C.isRhom <;> simp
  have hQpos : 0 < C.Q.length := by rw [hQlen]; exact Nat.mul_pos hCpos hk0
  by_cases hmod : i.val % C.k = 0
  · set r := i.val / C.k
    have hr_lt : r < C.C.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hQlen]; exact i.isLt)
    have hprev_div : (prevFin i).val / C.k = if r = 0 then C.C.length - 1 else r - 1 := by
      dsimp only [prevFin]
      by_cases hi0 : i.val = 0
      · have h0 : r = 0 := by dsimp only [r]; rw [hi0]; simp
        rw [if_pos h0, hi0, zero_add, Nat.mod_eq_of_lt (by omega : C.Q.length - 1 < C.Q.length)]
        have heq : C.Q.length - 1 = (C.C.length - 1) * C.k + (C.k - 1) := by
          have hsm : (C.C.length - 1) * C.k = C.C.length * C.k - C.k := by
            simpa using Nat.sub_mul C.C.length 1 C.k
          have hck : C.k ≤ C.C.length * C.k := Nat.le_mul_of_pos_left C.k hCpos
          omega
        rw [heq]; exact mul_add_div_right (C.C.length - 1) (C.k - 1) C.k hk0 (by omega)
      · have hdm : C.k * r = i.val := by have := Nat.div_add_mod i.val C.k; rw [hmod, add_zero] at this; exact this
        have hr_pos : 0 < r := by
          by_contra hr0; have hreq : r = 0 := Nat.eq_zero_of_not_pos hr0
          rw [hreq, mul_zero] at hdm; exact hi0 hdm.symm
        rw [if_neg (by omega : r ≠ 0)]
        have hlt : i.val - 1 < C.Q.length := by have := i.isLt; omega
        rw [show i.val + C.Q.length - 1 = (i.val - 1) + C.Q.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        have heq : i.val - 1 = (r - 1) * C.k + (C.k - 1) := by
          have hsm : (r - 1) * C.k = r * C.k - C.k := by simpa using Nat.sub_mul r 1 C.k
          have hck : C.k ≤ r * C.k := Nat.le_mul_of_pos_left C.k hr_pos
          have hmul : r * C.k = i.val := by rw [Nat.mul_comm]; exact hdm
          omega
        rw [heq]; exact mul_add_div_right (r - 1) (C.k - 1) C.k hk0 (by omega)
    rw [hprev_div]; unfold refT sideDirDeg
    have hr_def : i.val / C.k = r := rfl
    rw [hr_def]
    cases hR : C.isRhom
    · have hcl : C.C.length = 3 := by rw [C.hC_len, hR]; simp
      have hr3 : r < 3 := by rw [hcl] at hr_lt; exact hr_lt
      rw [hcl, if_neg (not_not.mpr hmod)]
      simp only [hR, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      match hre : r with
      | 0 => exact ⟨1, by simp; norm_num⟩
      | 1 => exact ⟨0, by simp; norm_num⟩
      | 2 => exact ⟨0, by simp; norm_num⟩
      | _ + 3 => exact absurd hr3 (by omega)
    · have hcl : C.C.length = 4 := by rw [C.hC_len, hR]; simp
      have hr4 : r < 4 := by rw [hcl] at hr_lt; exact hr_lt
      rw [hcl, if_neg (not_not.mpr hmod)]
      simp only [hR, Bool.true_and, ↓reduceIte]
      match hre : r with
      | 0 => exact ⟨0, by simp; norm_num⟩
      | 1 => exact ⟨1, by simp; norm_num⟩
      | 2 => exact ⟨0, by simp; norm_num⟩
      | 3 => exact ⟨0, by simp; norm_num⟩
      | _ + 4 => exact absurd hr4 (by omega)
  · have hprev_div : (prevFin i).val / C.k = i.val / C.k := by
      dsimp only [prevFin]
      have hi_pos : 0 < i.val := Nat.pos_of_ne_zero fun h => hmod (by rw [h]; simp)
      have hlt : i.val - 1 < C.Q.length := by have := i.isLt; omega
      rw [show i.val + C.Q.length - 1 = (i.val - 1) + C.Q.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      have hdm : (i.val / C.k) * C.k + i.val % C.k = i.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod i.val C.k
      have hmod_pos : 0 < i.val % C.k := Nat.pos_of_ne_zero hmod
      have heq : i.val - 1 = (i.val / C.k) * C.k + (i.val % C.k - 1) := by omega
      rw [heq]; exact mul_add_div_right (i.val / C.k) (i.val % C.k - 1) C.k hk0 (by have := Nat.mod_lt i.val hk0; omega)
    rw [hprev_div]; unfold refT; rw [if_pos hmod]
    exact ⟨0, by norm_num⟩

set_option maxHeartbeats 800000 in
/-- Boundary vertex linear CCW fan: at every `i : Fin C.Q.length`, `nextNbr P C.Q[i]` forms a
single linear chain from `C.Q[nextFin i]` to `C.Q[prevFin i]` of `m = (facesAt P C.Q[i]).card ≥ 1`
faces (so `(nbrs P C.Q[i]).card = m + 1`), with exact angle sum
`60 * refT C i + linkIncl C (prevFin i) - linkIncl C i`. -/
lemma boundary_vertex_fan {C : ContainerData} (P : PhysicalComplex C) (i : Fin C.Q.length) :
    let v := C.Q[i]
    let m := (facesAt P v).card
    1 ≤ m ∧ (nbrs P v).card = m + 1 ∧
    (nextNbr P v)^[m] C.Q[nextFin i] = C.Q[prevFin i] ∧
    (∀ j < m, (nextNbr P v)^[j] C.Q[nextFin i] ∈ nbrs P v ∧
      ({v, (nextNbr P v)^[j] C.Q[nextFin i], (nextNbr P v)^[j + 1] C.Q[nextFin i]} : Finset Pt) ∈ facesAt P v ∧
      0 < cross2 v ((nextNbr P v)^[j] C.Q[nextFin i]) ((nextNbr P v)^[j + 1] C.Q[nextFin i])) ∧
    (∀ a b : Fin (m + 1), (nextNbr P v)^[a.val] C.Q[nextFin i] = (nextNbr P v)^[b.val] C.Q[nextFin i] → a = b) ∧
    (nbrs P v = Finset.univ.image (fun j : Fin (m + 1) => (nextNbr P v)^[j.val] C.Q[nextFin i])) ∧
    (∑ f ∈ facesAt P v, faceAngle f v =
      60 * (refT C i : ℝ) + linkIncl C (prevFin i) - linkIncl C i) := by
  set v := C.Q[i]
  have hQ3 : 3 ≤ C.Q.length := C.hstar.len_ge
  have hQnod : C.Q.Nodup := C.hstar.nodup
  have hv_mem : v ∈ C.V := C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem i.isLt))
  have hprev_next : nextFin (prevFin i) = i := by
    ext; dsimp only [nextFin, prevFin]
    by_cases h0 : i.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : C.Q.length - 1 < C.Q.length),
          show C.Q.length - 1 + 1 = C.Q.length by omega, Nat.mod_self]
    · rw [show i.val + C.Q.length - 1 = (i.val - 1) + C.Q.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < C.Q.length),
          show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
  have hnext_prev : ∀ j : Fin C.Q.length, prevFin (nextFin j) = j := fun j => by
    ext; dsimp only [nextFin, prevFin]
    by_cases hlast : j.val + 1 < C.Q.length
    · rw [Nat.mod_eq_of_lt hlast, show j.val + 1 + C.Q.length - 1 = j.val + C.Q.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    · have heq : j.val + 1 = C.Q.length := by have := j.isLt; omega
      rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : C.Q.length - 1 < C.Q.length)]; omega
  have hu_start_mem : C.Q[nextFin i] ∈ nbrs P v := Finset.mem_filter.mpr
    ⟨C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem (nextFin i).isLt)),
     P.hbdry_sub (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  have hu_end_mem : C.Q[prevFin i] ∈ nbrs P v := Finset.mem_filter.mpr
    ⟨C.hQ_sub (List.mem_toFinset.mpr (List.getElem_mem (prevFin i).isLt)), by
      rw [Sym2.eq_swap]; exact P.hbdry_sub (by
        have hmem := Finset.mem_image_of_mem (fun j : Fin C.Q.length => s(C.Q[j], C.Q[nextFin j])) (Finset.mem_univ (prevFin i))
        simpa only [polyEdgeSet, hprev_next, v] using hmem)⟩
  have hstart_ne_end : C.Q[nextFin i] ≠ C.Q[prevFin i] := by
    intro h
    have hidx : nextFin i = prevFin i := Fin.ext ((List.Nodup.getElem_inj_iff hQnod).mp h)
    have h1 := congrArg Fin.val hidx; dsimp only [nextFin, prevFin] at h1
    by_cases h0 : i.val = 0
    · rw [h0] at h1; simp [Nat.mod_eq_of_lt (show 1 < C.Q.length by omega),
        Nat.mod_eq_of_lt (show C.Q.length - 1 < C.Q.length by omega)] at h1; omega
    · by_cases hl : i.val + 1 = C.Q.length
      · rw [hl, Nat.mod_self, show i.val + C.Q.length - 1 = (i.val - 1) + C.Q.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < C.Q.length)] at h1; omega
      · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < C.Q.length),
            show i.val + C.Q.length - 1 = (i.val - 1) + C.Q.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < C.Q.length)] at h1; omega
  -- Identify which edges `s(v, u)` lie in `polyEdgeSet C.Q`: ONLY `u = Q[nextFin i]` and `u = Q[prevFin i]`!
  have hbdry_nbr_iff : ∀ u : Pt, s(v, u) ∈ polyEdgeSet C.Q ↔ u = C.Q[nextFin i] ∨ u = C.Q[prevFin i] := by
    intro u; constructor
    · intro he; rcases Finset.mem_image.mp he with ⟨j, _, hj⟩
      rw [Sym2.eq_iff] at hj
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hij : j = i := Fin.ext ((List.Nodup.getElem_inj_iff hQnod).mp h1)
        exact Or.inl (by rw [← h2, hij])
      · have hij : nextFin j = i := Fin.ext ((List.Nodup.getElem_inj_iff hQnod).mp h2)
        have hjp : j = prevFin i := by rw [← hij, hnext_prev j]
        exact Or.inr (by rw [← h1, hjp])
    · rintro (rfl | rfl)
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      · rw [Sym2.eq_swap]; have hmem := Finset.mem_image_of_mem
          (fun j : Fin C.Q.length => s(C.Q[j], C.Q[nextFin j])) (Finset.mem_univ (prevFin i))
        simpa only [polyEdgeSet, hprev_next, v] using hmem
  -- Outgoing step properties for every `u ∈ nbrs P v` with `u ≠ Q[prevFin i]`, and incoming for `u ≠ Q[nextFin i]`:
  have hout : ∀ u ∈ nbrs P v, u ≠ C.Q[prevFin i] →
      nextNbr P v u ∈ nbrs P v ∧ prevNbr P v (nextNbr P v u) = u ∧
      ({v, u, nextNbr P v u} : Finset Pt) ∈ facesAt P v ∧ 0 < cross2 v u (nextNbr P v u) := by
    intro u hu hne_end
    have he := (Finset.mem_filter.mp hu).2
    have hleft : ∃ w : Pt, ({v, u, w} : Finset Pt) ∈ P.K.faces ∧ 0 < cross2 v u w := by
      by_cases hbd : s(v, u) ∈ polyEdgeSet C.Q
      · rcases (hbdry_nbr_iff u).mp hbd with rfl | rfl
        · exact (bdry_edge_one_sided P i).1
        · exact absurd rfl hne_end
      · exact (int_edge_left_right_faces P he hbd).1
    rcases hleft with ⟨w, hf, hcr⟩
    have hnw : nextNbr P v u = w := nextNbr_eq_of_face P hf hcr
    have hvw : v ≠ w := fun h => by rw [h] at hcr; unfold cross2 at hcr; linarith
    refine ⟨hnw ▸ Finset.mem_filter.mpr ⟨P.K.faces_sub _ hf (by simp), P.K.faces_edges _ hf v (by simp) w (by simp) hvw⟩,
      by rw [hnw]; exact prevNbr_eq_of_face P hf hcr,
      hnw ▸ Finset.mem_filter.mpr ⟨hf, by simp⟩, hnw ▸ hcr⟩
  have hin : ∀ u ∈ nbrs P v, u ≠ C.Q[nextFin i] →
      prevNbr P v u ∈ nbrs P v ∧ nextNbr P v (prevNbr P v u) = u ∧
      ({v, prevNbr P v u, u} : Finset Pt) ∈ facesAt P v ∧ 0 < cross2 v (prevNbr P v u) u := by
    intro u hu hne_start
    have he := (Finset.mem_filter.mp hu).2
    have hright : ∃ w : Pt, ({v, w, u} : Finset Pt) ∈ P.K.faces ∧ 0 < cross2 v w u := by
      by_cases hbd : s(v, u) ∈ polyEdgeSet C.Q
      · rcases (hbdry_nbr_iff u).mp hbd with rfl | rfl
        · exact absurd rfl hne_start
        · obtain ⟨w, hf, hcr⟩ := (bdry_edge_one_sided P (prevFin i)).1
          have hf' : ({C.Q[prevFin i], v, w} : Finset Pt) ∈ P.K.faces := by simpa only [hprev_next] using hf
          have hcr' : 0 < cross2 C.Q[prevFin i] v w := by simpa only [hprev_next] using hcr
          have hfeq : ({v, w, C.Q[prevFin i]} : Finset Pt) = {C.Q[prevFin i], v, w} := by ext z; simp; tauto
          exact ⟨w, hfeq.symm ▸ hf', by unfold cross2 at hcr' ⊢; linarith⟩
      · obtain ⟨w, hf, hcr⟩ := (int_edge_left_right_faces P he hbd).2
        have hfeq : ({v, w, u} : Finset Pt) = {v, u, w} := by ext z; simp; tauto
        exact ⟨w, hfeq.symm ▸ hf, by unfold cross2 at hcr ⊢; linarith⟩
    rcases hright with ⟨w, hf, hcr⟩
    have hpw : prevNbr P v u = w := prevNbr_eq_of_face P hf hcr
    have hvw : v ≠ w := fun h => by rw [h] at hcr; unfold cross2 at hcr; linarith
    refine ⟨hpw ▸ Finset.mem_filter.mpr ⟨P.K.faces_sub _ hf (by simp), P.K.faces_edges _ hf v (by simp) w (by simp) hvw⟩,
      by rw [hpw]; exact nextNbr_eq_of_face P hf hcr,
      hpw ▸ Finset.mem_filter.mpr ⟨hf, by simp⟩, hpw ▸ hcr⟩
  -- `Q[prevFin i]` has NO outgoing face, and `Q[nextFin i]` has NO incoming face:
  have hno_out_end : ∀ w : Pt, ({v, C.Q[prevFin i], w} : Finset Pt) ∈ P.K.faces → ¬ (0 < cross2 v C.Q[prevFin i] w) := by
    intro w hf hcr
    have hfeq : ({C.Q[prevFin i], C.Q[nextFin (prevFin i)], w} : Finset Pt) = {v, C.Q[prevFin i], w} := by
      simp only [hprev_next]; ext z; simp; tauto
    have hcr' : cross2 C.Q[prevFin i] C.Q[nextFin (prevFin i)] w < 0 := by
      simp only [hprev_next]; unfold cross2 at hcr ⊢; linarith
    exact (bdry_edge_one_sided P (prevFin i)).2 ⟨w, hfeq.symm ▸ hf, hcr'⟩
  have hno_in_start : ∀ w : Pt, ({v, w, C.Q[nextFin i]} : Finset Pt) ∈ P.K.faces → ¬ (0 < cross2 v w C.Q[nextFin i]) := by
    intro w hf hcr
    have hfeq : ({C.Q[i], C.Q[nextFin i], w} : Finset Pt) = {v, w, C.Q[nextFin i]} := by ext z; simp; tauto
    exact (bdry_edge_one_sided P i).2 ⟨w, hfeq.symm ▸ hf, by unfold cross2 at hcr ⊢; linarith⟩
  -- Bijection `(nbrs P v).erase C.Q[prevFin i] → facesAt P v` via `u ↦ {v, u, nextNbr P v u}`:
  have hmap_bij : ((nbrs P v).erase C.Q[prevFin i]).image (fun u => ({v, u, nextNbr P v u} : Finset Pt)) = facesAt P v := by
    ext f; simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨u, ⟨hne, hu⟩, rfl⟩; exact (hout u hu hne).2.2.1
    · intro hf
      have hfK := (Finset.mem_filter.mp hf).1
      have hvf := (Finset.mem_filter.mp hf).2
      have hcard : (f.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvf, P.K.faces_card f hfK]
      obtain ⟨x, y, hxy, her⟩ := Finset.card_eq_two.mp hcard
      have hfeq : f = {v, x, y} := by rw [← Finset.insert_erase hvf, her]
      have hvx : v ≠ x := fun h => by subst h; have := Finset.notMem_erase v f; rw [her] at this; simp at this
      have hvy : v ≠ y := fun h => by subst h; have := Finset.notMem_erase v f; rw [her] at this; simp at this
      have hcr := P.K.faces_nondeg v x y (hfeq ▸ hfK) hvx hvy hxy
      rcases lt_or_gt_of_ne hcr with hneg | hpos
      · have hy_nbr : y ∈ nbrs P v := Finset.mem_filter.mpr ⟨P.K.faces_sub _ hfK (by rw [hfeq]; simp),
          P.K.faces_edges _ hfK v (by rw [hfeq]; simp) y (by rw [hfeq]; simp) hvy⟩
        have hfeq' : ({v, y, x} : Finset Pt) = f := by rw [hfeq]; ext z; simp; tauto
        have hc' : 0 < cross2 v y x := by unfold cross2 at hneg ⊢; linarith
        have hy_ne : y ≠ C.Q[prevFin i] := fun h => hno_out_end x (h ▸ hfeq'.symm ▸ hfK) (h ▸ hc')
        refine ⟨y, ⟨hy_ne, hy_nbr⟩, ?_⟩
        rw [nextNbr_eq_of_face P (hfeq'.symm ▸ hfK) hc']; exact hfeq'
      · have hx_nbr : x ∈ nbrs P v := Finset.mem_filter.mpr ⟨P.K.faces_sub _ hfK (by rw [hfeq]; simp),
          P.K.faces_edges _ hfK v (by rw [hfeq]; simp) x (by rw [hfeq]; simp) hvx⟩
        have hx_ne : x ≠ C.Q[prevFin i] := fun h => hno_out_end y (h ▸ hfeq ▸ hfK) (h ▸ hpos)
        refine ⟨x, ⟨hx_ne, hx_nbr⟩, ?_⟩
        rw [nextNbr_eq_of_face P (hfeq ▸ hfK) hpos]; exact hfeq.symm
  have hmap_inj : Set.InjOn (fun u => ({v, u, nextNbr P v u} : Finset Pt)) ((nbrs P v).erase C.Q[prevFin i]) := by
    intro u₁ hu₁ u₂ hu₂ heq
    dsimp only at heq
    have hc1 := (hout u₁ (Finset.mem_of_mem_erase hu₁) (Finset.ne_of_mem_erase hu₁)).2.2.2
    have hc2 := (hout u₂ (Finset.mem_of_mem_erase hu₂) (Finset.ne_of_mem_erase hu₂)).2.2.2
    have hu1_in : u₁ ∈ ({v, u₂, nextNbr P v u₂} : Finset Pt) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu1_in
    rcases hu1_in with rfl | rfl | h12
    · unfold cross2 at hc1; linarith
    · rfl
    · exfalso
      have hn1_in : nextNbr P v u₁ ∈ ({v, u₂, nextNbr P v u₂} : Finset Pt) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn1_in
      rcases hn1_in with hnv | hnu | hnn
      · rw [hnv] at hc1; unfold cross2 at hc1; linarith
      · rw [hnu, h12] at hc1; unfold cross2 at hc1 hc2; linarith
      · rw [hnn, h12] at hc1; unfold cross2 at hc1; linarith
  have hFcard : (nbrs P v).card = (facesAt P v).card + 1 := by
    rw [← hmap_bij, Finset.card_image_of_injOn hmap_inj, Finset.card_erase_of_mem hu_end_mem]
    have h1 := Finset.card_pos.mpr ⟨C.Q[prevFin i], hu_end_mem⟩; omega
  have hm_pos : 1 ≤ (facesAt P v).card := Finset.card_pos.mpr (vertex_has_face P hv_mem)
  -- Follow `nextNbr P v` from `u₀ = C.Q[nextFin i]`: it MUST hit `C.Q[prevFin i]` (cannot cycle!)
  have hpos_face : ∀ f ∈ facesAt P v, 0 < faceAngle f v := by
    intro f hf; rw [← hmap_bij] at hf; rcases Finset.mem_image.mp hf with ⟨u, hu, rfl⟩
    have hcr := (hout u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)).2.2.2
    have h1 : v ≠ u := fun h => by rw [← h] at hcr; unfold cross2 at hcr; linarith
    have h2 : v ≠ nextNbr P v u := fun h => by rw [← h] at hcr; unfold cross2 at hcr; linarith
    have h3 : u ≠ nextNbr P v u := fun h => by rw [← h] at hcr; unfold cross2 at hcr; linarith
    rw [(faceAngle_triple h1 h2 h3).1]; have hd := (cos_sin_add_deg_angleDeg hcr).1; unfold deg at hd; nlinarith [Real.pi_pos]
  -- Helper: NO closed `nextNbr`-cycle exists among `(nbrs P v).erase C.Q[prevFin i]` (else its angle sum ≥ 360° leaves no room for `Q[nextFin i]`'s face!):
  have hno_cycle : ∀ (u : Pt) (p : ℕ), 1 ≤ p →
      (∀ t < p, (nextNbr P v)^[t] u ∈ (nbrs P v).erase C.Q[prevFin i]) →
      (nextNbr P v)^[p] u = u → False := by
    intro u p hp hstay hcl
    -- Take minimal `q ≥ 1` with `(nextNbr P v)^[q] u = u`:
    have hex : ∃ q : ℕ, 0 < q ∧ (nextNbr P v)^[q] u = u := ⟨p, hp, hcl⟩
    let q := Nat.find hex
    have hq_pos : 0 < q := (Nat.find_spec hex).1
    have hq_cl : (nextNbr P v)^[q] u = u := (Nat.find_spec hex).2
    have hq_le : q ≤ p := Nat.find_le ⟨hp, hcl⟩
    have hq_min : ∀ k, 0 < k → k < q → (nextNbr P v)^[k] u ≠ u := fun k hk1 hk2 h => Nat.find_min hex hk2 ⟨hk1, h⟩
    have hinj_out : Set.InjOn (nextNbr P v) ((nbrs P v).erase C.Q[prevFin i]) := fun a ha b hb hab => by
      have := congrArg (prevNbr P v) hab
      rwa [(hout a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)).2.1,
           (hout b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)).2.1] at this
    have hq_inj : ∀ a b : Fin q, (nextNbr P v)^[a.val] u = (nextNbr P v)^[b.val] u → a = b := by
      intro a b hab; by_contra hne
      have hcancel : ∀ x y : ℕ, x < y → y < q → (nextNbr P v)^[x] u = (nextNbr P v)^[y] u → False := by
        intro x y hxy hyq h
        have hc : ∀ t : ℕ, t ≤ x → (nextNbr P v)^[x - t] u = (nextNbr P v)^[y - t] u := by
          intro t ht; induction t with
          | zero => simpa using h
          | succ t iht =>
            have hprev := iht (by omega)
            have h1 : (nextNbr P v) ((nextNbr P v)^[x - (t + 1)] u) = (nextNbr P v) ((nextNbr P v)^[y - (t + 1)] u) := by
              rw [← Function.iterate_succ_apply' (nextNbr P v), ← Function.iterate_succ_apply' (nextNbr P v),
                  show (x - (t + 1)).succ = x - t by omega, show (y - (t + 1)).succ = y - t by omega]; exact hprev
            exact hinj_out (hstay _ (by omega)) (hstay _ (by omega)) h1
        have h0 := hc x le_rfl; rw [Nat.sub_self] at h0
        exact hq_min (y - x) (by omega) (by omega) h0.symm
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hcancel a.val b.val hlt b.isLt hab
      · exact hcancel b.val a.val hgt a.isLt hab.symm
    let Forb := (Finset.univ : Finset (Fin q)).image
      (fun j => ({v, (nextNbr P v)^[j.val] u, (nextNbr P v)^[j.val + 1] u} : Finset Pt))
    have hForb_sub : Forb ⊆ facesAt P v := fun f hf => by
      rcases Finset.mem_image.mp hf with ⟨j, _, rfl⟩
      rw [Function.iterate_succ_apply']
      exact (hout _ (Finset.mem_of_mem_erase (hstay j.val (by omega))) (Finset.ne_of_mem_erase (hstay j.val (by omega)))).2.2.1
    have hstart_not_orb : C.Q[nextFin i] ∉ (Finset.univ : Finset (Fin q)).image (fun j => (nextNbr P v)^[j.val] u) := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
      let j' : ℕ := if j.val = 0 then q - 1 else j.val - 1
      have hj'_lt : j' < q := by dsimp only [j']; split_ifs <;> omega
      have hj'_next : nextNbr P v ((nextNbr P v)^[j'] u) = C.Q[nextFin i] := by
        rw [← Function.iterate_succ_apply' (nextNbr P v)]
        dsimp only [j']; split_ifs with h0
        · rw [show (q - 1).succ = q by omega, hq_cl]; rw [h0] at hj; simpa using hj
        · rw [show (j.val - 1).succ = j.val by omega]; exact hj
      have hst := hstay j' (by omega)
      have ho := hout _ (Finset.mem_of_mem_erase hst) (Finset.ne_of_mem_erase hst)
      rw [hj'_next] at ho
      exact hno_in_start _ (Finset.mem_filter.mp ho.2.2.1).1 ho.2.2.2
    have hf_start : ({v, C.Q[nextFin i], nextNbr P v C.Q[nextFin i]} : Finset Pt) ∈ facesAt P v :=
      (hout _ hu_start_mem hstart_ne_end).2.2.1
    have hf_start_not : ({v, C.Q[nextFin i], nextNbr P v C.Q[nextFin i]} : Finset Pt) ∉ Forb := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
      rw [Function.iterate_succ_apply'] at hj
      have heq := hmap_inj (hstay j.val (by omega)) (Finset.mem_erase.mpr ⟨hstart_ne_end, hu_start_mem⟩) hj
      exact hstart_not_orb (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq⟩)
    have hForb_ge : 360 ≤ ∑ f ∈ Forb, faceAngle f v := by
      have hge := closed_ccw_cycle_angle_ge_360 v (fun n => (nextNbr P v)^[n] u) q hq_pos
        (fun j hj => by rw [Function.iterate_succ_apply']; exact (hout _ (Finset.mem_of_mem_erase (hstay j (by omega)))
          (Finset.ne_of_mem_erase (hstay j (by omega)))).2.2.2) hq_cl
      have hsum_eq : ∑ f ∈ Forb, faceAngle f v =
          ∑ j : Fin q, angleDeg ((nextNbr P v)^[j.val] u) v ((nextNbr P v)^[j.val + 1] u) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hcr := (hout _ (Finset.mem_of_mem_erase (hstay j.val (by omega)))
            (Finset.ne_of_mem_erase (hstay j.val (by omega)))).2.2.2
          rw [← Function.iterate_succ_apply' (nextNbr P v)] at hcr
          have h1 : v ≠ (nextNbr P v)^[j.val] u := fun h => by rw [← h] at hcr; unfold cross2 at hcr; linarith
          have h2 : v ≠ (nextNbr P v)^[j.val + 1] u := fun h => by rw [← h] at hcr; unfold cross2 at hcr; linarith
          have h3 : (nextNbr P v)^[j.val] u ≠ (nextNbr P v)^[j.val + 1] u := fun h => by rw [← h] at hcr; unfold cross2 at hcr; linarith
          exact (faceAngle_triple h1 h2 h3).1
        · intro a _ b _ hab
          dsimp only at hab
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hab
          exact hq_inj a b (hmap_inj (hstay a.val (by omega)) (hstay b.val (by omega)) hab)
      linarith
    have hsplit := Finset.sum_sdiff hForb_sub (f := fun f => faceAngle f v)
    have hdiff_pos : 0 < ∑ f ∈ facesAt P v \ Forb, faceAngle f v :=
      Finset.sum_pos (fun f hf => hpos_face f (Finset.mem_sdiff.mp hf).1)
        ⟨_, Finset.mem_sdiff.mpr ⟨hf_start, hf_start_not⟩⟩
    have hall := sum_faceAngle_at_vertex_le_360 P.K v
    change ∑ f ∈ facesAt P v, faceAngle f v ≤ 360 at hall
    linarith
  have hhit_end : ∀ u ∈ nbrs P v, ∃ s : ℕ, (nextNbr P v)^[s] u = C.Q[prevFin i] := by
    intro u hu
    by_contra hno; push Not at hno
    have hstay : ∀ t : ℕ, (nextNbr P v)^[t] u ∈ (nbrs P v).erase C.Q[prevFin i] := by
      intro t; induction t with
      | zero => exact Finset.mem_erase.mpr ⟨hno 0, hu⟩
      | succ t ih =>
        have hm := (hout _ (Finset.mem_of_mem_erase ih) (Finset.ne_of_mem_erase ih)).1
        rw [Function.iterate_succ_apply']
        refine Finset.mem_erase.mpr ⟨?_, hm⟩
        rw [← Function.iterate_succ_apply' (nextNbr P v)]; exact hno (t + 1)
    obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun j : Fin ((nbrs P v).card + 1) => (⟨(nextNbr P v)^[j.val] u, Finset.mem_of_mem_erase (hstay j.val)⟩ : nbrs P v))
      (by rw [Fintype.card_coe]; simp)
    have heq' : (nextNbr P v)^[a.val] u = (nextNbr P v)^[b.val] u := congrArg Subtype.val heq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact hno_cycle ((nextNbr P v)^[a.val] u) (b.val - a.val) (by omega)
        (fun t _ => by rw [← Function.iterate_add_apply]; exact hstay _)
        (by rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]; exact heq'.symm)
    · exact hno_cycle ((nextNbr P v)^[b.val] u) (a.val - b.val) (by omega)
        (fun t _ => by rw [← Function.iterate_add_apply]; exact hstay _)
        (by rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt)]; exact heq')
  -- Every `u ∈ nbrs P v` is reached from `C.Q[nextFin i]` by iterating `nextNbr P v`!
  have hhit_from_start : ∀ u ∈ nbrs P v, ∃ r : ℕ, (nextNbr P v)^[r] C.Q[nextFin i] = u ∧
      ∀ t < r, (nextNbr P v)^[t] C.Q[nextFin i] ∈ (nbrs P v).erase C.Q[prevFin i] := by
    intro u hu
    -- Walk backward via `prevNbr P v`: cannot cycle (else forward cycle!), so must hit `C.Q[nextFin i]`!
    by_contra hno
    have hback : ∀ t : ℕ, (prevNbr P v)^[t] u ∈ (nbrs P v).erase C.Q[nextFin i] ∧
        (nextNbr P v)^[t] ((prevNbr P v)^[t] u) = u ∧
        ∀ s < t, (nextNbr P v)^[s] ((prevNbr P v)^[t] u) ∈ (nbrs P v).erase C.Q[prevFin i] := by
      intro t; induction t with
      | zero =>
        refine ⟨Finset.mem_erase.mpr ⟨fun h => hno ⟨0, h.symm, fun _ h' => by omega⟩, hu⟩, rfl, fun _ h => by omega⟩
      | succ t ih =>
        have hpt := hin _ (Finset.mem_of_mem_erase ih.1) (Finset.ne_of_mem_erase ih.1)
        have hmem_t1 : (prevNbr P v)^[t + 1] u ∈ nbrs P v := by rw [Function.iterate_succ_apply']; exact hpt.1
        have hstep1 : nextNbr P v ((prevNbr P v)^[t + 1] u) = (prevNbr P v)^[t] u := by
          rw [Function.iterate_succ_apply']; exact hpt.2.1
        have hne_end_t1 : (prevNbr P v)^[t + 1] u ≠ C.Q[prevFin i] := by
          intro heq
          have hf := hpt.2.2.1; rw [← Function.iterate_succ_apply' (prevNbr P v)] at hf
          have hc := hpt.2.2.2; rw [← Function.iterate_succ_apply' (prevNbr P v)] at hc
          exact hno_out_end _ (heq ▸ (Finset.mem_filter.mp hf).1) (heq ▸ hc)
        have hf_back : (nextNbr P v)^[t + 1] ((prevNbr P v)^[t + 1] u) = u := by
          rw [Function.iterate_succ_apply, hstep1, ih.2.1]
        have hstay_t1 : ∀ s < t + 1, (nextNbr P v)^[s] ((prevNbr P v)^[t + 1] u) ∈ (nbrs P v).erase C.Q[prevFin i] := by
          intro s hs
          cases s with
          | zero => exact Finset.mem_erase.mpr ⟨hne_end_t1, hmem_t1⟩
          | succ s =>
            rw [Function.iterate_succ_apply, hstep1]
            exact ih.2.2 s (by omega)
        exact ⟨Finset.mem_erase.mpr ⟨fun h => hno ⟨t + 1, h ▸ hf_back, fun s hs => h ▸ hstay_t1 s hs⟩, hmem_t1⟩,
          hf_back, hstay_t1⟩
    obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun j : Fin ((nbrs P v).card + 1) => (⟨(prevNbr P v)^[j.val] u, Finset.mem_of_mem_erase (hback j.val).1⟩ : nbrs P v))
      (by rw [Fintype.card_coe]; simp)
    have heq' : (prevNbr P v)^[a.val] u = (prevNbr P v)^[b.val] u := congrArg Subtype.val heq
    have hback_fwd : ∀ x y : ℕ, x < y → (prevNbr P v)^[x] u = (prevNbr P v)^[y] u → False := by
      intro x y hxy h
      have hcy : (nextNbr P v)^[y - x] ((prevNbr P v)^[y] u) = (prevNbr P v)^[y] u := by
        have h1 : (nextNbr P v)^[x] ((nextNbr P v)^[y - x] ((prevNbr P v)^[y] u)) = u := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hxy)]; exact (hback y).2.1
        have h2 : (nextNbr P v)^[x] ((prevNbr P v)^[x] u) = u := (hback x).2.1
        -- Walk back `x` steps using `prevNbr`? Even simpler: `(prevNbr^[y] u) = prevNbr^[y-x] (prevNbr^[x] u) = prevNbr^[y-x] (prevNbr^[y] u)`!
        have hiter : ∀ k : ℕ, k ≤ y - x → (nextNbr P v)^[k] ((prevNbr P v)^[y] u) = (prevNbr P v)^[y - k] u := by
          intro k hk; induction k with
          | zero => simp
          | succ k ihk =>
            rw [Function.iterate_succ_apply', ihk (by omega)]
            have h1' := hin _ (Finset.mem_of_mem_erase (hback (y - (k + 1))).1) (Finset.ne_of_mem_erase (hback (y - (k + 1))).1)
            rw [show y - k = (y - (k + 1)) + 1 by omega, Function.iterate_succ_apply']; exact h1'.2.1
        rw [hiter (y - x) le_rfl, show y - (y - x) = x by omega]; exact h
      exact hno_cycle ((prevNbr P v)^[y] u) (y - x) (by omega)
        (fun t ht => (hback y).2.2 t (by omega)) hcy
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact hback_fwd a.val b.val hlt heq'
    · exact hback_fwd b.val a.val hgt heq'.symm
  -- Let `L` be the minimal step count from `C.Q[nextFin i]` to `C.Q[prevFin i]`:
  let L := Nat.find (hhit_end C.Q[nextFin i] hu_start_mem)
  have hL_hit : (nextNbr P v)^[L] C.Q[nextFin i] = C.Q[prevFin i] := Nat.find_spec (hhit_end C.Q[nextFin i] hu_start_mem)
  have hL_ne : ∀ t < L, (nextNbr P v)^[t] C.Q[nextFin i] ≠ C.Q[prevFin i] := fun t ht =>
    Nat.find_min (hhit_end C.Q[nextFin i] hu_start_mem) ht
  have hL_stay : ∀ t < L, (nextNbr P v)^[t] C.Q[nextFin i] ∈ (nbrs P v).erase C.Q[prevFin i] := by
    intro t ht; induction t with
    | zero => exact Finset.mem_erase.mpr ⟨hstart_ne_end, hu_start_mem⟩
    | succ t iht =>
      have hm := (hout _ (Finset.mem_of_mem_erase (iht (by omega))) (Finset.ne_of_mem_erase (iht (by omega)))).1
      rw [Function.iterate_succ_apply']
      refine Finset.mem_erase.mpr ⟨?_, hm⟩
      rw [← Function.iterate_succ_apply' (nextNbr P v)]; exact hL_ne (t + 1) ht
  have hL_pos : 1 ≤ L := by
    by_contra h0; have hL0 : L = 0 := by omega
    rw [hL0] at hL_hit; exact hstart_ne_end hL_hit
  have hL_inj : ∀ a b : Fin (L + 1), (nextNbr P v)^[a.val] C.Q[nextFin i] = (nextNbr P v)^[b.val] C.Q[nextFin i] → a = b := by
    intro a b hab; by_contra hne
    have hc : ∀ x y : ℕ, x < y → y ≤ L → (nextNbr P v)^[x] C.Q[nextFin i] = (nextNbr P v)^[y] C.Q[nextFin i] → False := by
      intro x y hxy hyL h
      exact hno_cycle ((nextNbr P v)^[x] C.Q[nextFin i]) (y - x) (by omega)
        (fun t ht => by rw [← Function.iterate_add_apply]; exact hL_stay _ (by omega))
        (by rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hxy)]; exact h.symm)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hc a.val b.val hlt (by omega) hab
    · exact hc b.val a.val hgt (by omega) hab.symm
  have hnbrs_eq : nbrs P v = Finset.univ.image (fun j : Fin (L + 1) => (nextNbr P v)^[j.val] C.Q[nextFin i]) := by
    ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hu
      obtain ⟨r, hr_eq, hr_stay⟩ := hhit_from_start u hu
      have hr_le : r ≤ L := by
        by_contra hgt; push Not at hgt
        exact (Finset.ne_of_mem_erase (hr_stay L hgt)) hL_hit
      exact ⟨⟨r, by omega⟩, hr_eq⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j.val < L
      · exact Finset.mem_of_mem_erase (hL_stay j.val hj)
      · rw [show j.val = L by omega, hL_hit]; exact hu_end_mem
  have hL_eq : L = (facesAt P v).card := by
    have h1 : (nbrs P v).card = L + 1 := by
      rw [hnbrs_eq, Finset.card_image_of_injective _ (fun a b h => hL_inj a b h), Finset.card_univ, Fintype.card_fin]
    omega
  -- Compute exact angle sum via `unitC_chain_rot`:
  have hfaces_eq : facesAt P v = (Finset.univ : Finset (Fin L)).image
      (fun j => ({v, (nextNbr P v)^[j.val] C.Q[nextFin i], (nextNbr P v)^[j.val + 1] C.Q[nextFin i]} : Finset Pt)) := by
    rw [← hmap_bij]
    have her : (nbrs P v).erase C.Q[prevFin i] = (Finset.univ : Finset (Fin L)).image
        (fun j => (nextNbr P v)^[j.val] C.Q[nextFin i]) := by
      ext u; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
      rw [hnbrs_eq]; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, ⟨j, rfl⟩⟩
        have hjL : j.val < L := by
          by_contra hge; exact hne (by rw [show j.val = L by omega]; exact hL_hit)
        exact ⟨⟨j.val, hjL⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨hL_ne j.val j.isLt, ⟨⟨j.val, by omega⟩, rfl⟩⟩
    rw [her, Finset.image_image]
    refine Finset.image_congr fun j _ => by simp only [Function.comp_apply, Function.iterate_succ_apply']
  have hsum_ang : ∑ f ∈ facesAt P v, faceAngle f v =
      ∑ j : Fin L, angleDeg ((nextNbr P v)^[j.val] C.Q[nextFin i]) v ((nextNbr P v)^[j.val + 1] C.Q[nextFin i]) := by
    rw [hfaces_eq, Finset.sum_image]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hcr := (hout _ (Finset.mem_of_mem_erase (hL_stay j.val j.isLt))
        (Finset.ne_of_mem_erase (hL_stay j.val j.isLt))).2.2.2
      rw [← Function.iterate_succ_apply' (nextNbr P v)] at hcr
      have h1 : v ≠ (nextNbr P v)^[j.val] C.Q[nextFin i] := fun h => by rw [← h] at hcr; unfold cross2 at hcr; linarith
      have h2 : v ≠ (nextNbr P v)^[j.val + 1] C.Q[nextFin i] := fun h => by rw [← h] at hcr; unfold cross2 at hcr; linarith
      have h3 : (nextNbr P v)^[j.val] C.Q[nextFin i] ≠ (nextNbr P v)^[j.val + 1] C.Q[nextFin i] := fun h => by rw [← h] at hcr; unfold cross2 at hcr; linarith
      exact (faceAngle_triple h1 h2 h3).1
    · intro a _ b _ hab
      dsimp only at hab
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hab
      have h1 := hmap_inj (hL_stay a.val a.isLt) (hL_stay b.val b.isLt) hab
      have h2 := hL_inj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ h1
      exact Fin.ext (by simpa using congrArg Fin.val h2)
  have hrot := unitC_chain_rot v (fun n => (nextNbr P v)^[n] C.Q[nextFin i]) L
    (fun j hj => by rw [Function.iterate_succ_apply']; exact (hout _ (Finset.mem_of_mem_erase (hL_stay j hj))
      (Finset.ne_of_mem_erase (hL_stay j hj))).2.2.2)
  rw [hL_hit, ← hsum_ang] at hrot
  have hunit_out := (wallHeight_and_linkIncl_props C i).2.2.2.2.2
  have hunit_in_rev := (wallHeight_and_linkIncl_props C (prevFin i)).2.2.2.2.2
  have hQeq_prev_next : C.Q[nextFin (prevFin i)] = v := by simp only [hprev_next, v]
  rw [hQeq_prev_next] at hunit_in_rev
  have hunit_in : unitC v C.Q[prevFin i] =
      Complex.exp ((deg (sideDirDeg C.isRhom ((prevFin i).val / C.k) + 180 + linkIncl C (prevFin i)) : ℂ) * Complex.I) := by
    have hneg : unitC v C.Q[prevFin i] = -unitC C.Q[prevFin i] v := by
      apply Complex.ext <;> (simp only [unitC, Complex.neg_re, Complex.neg_im, dist_comm]; ring)
    rw [hneg, hunit_in_rev]
    have h180 : Complex.exp ((deg 180 : ℂ) * Complex.I) = -1 := by
      rw [show deg 180 = Real.pi by unfold deg; ring, Complex.exp_pi_mul_I]
    calc -Complex.exp ((deg (sideDirDeg C.isRhom ((prevFin i).val / C.k) + linkIncl C (prevFin i)) : ℂ) * Complex.I)
        = Complex.exp ((deg (sideDirDeg C.isRhom ((prevFin i).val / C.k) + linkIncl C (prevFin i)) : ℂ) * Complex.I) *
            Complex.exp ((deg 180 : ℂ) * Complex.I) := by rw [h180]; ring
      _ = _ := by
        rw [← Complex.exp_add, ← add_mul]; congr 2; unfold deg; push_cast; ring
  simp only [Function.iterate_zero, id_eq] at hrot
  change unitC v C.Q[nextFin i] = _ at hunit_out
  rw [hunit_in, hunit_out, ← Complex.exp_add, ← add_mul] at hrot
  obtain ⟨K, hK⟩ := Complex.exp_eq_exp_iff_exists_int.mp hrot
  have him : deg (sideDirDeg C.isRhom ((prevFin i).val / C.k) + 180 + linkIncl C (prevFin i)) =
      deg (sideDirDeg C.isRhom (i.val / C.k) + linkIncl C i) + deg (∑ f ∈ facesAt P v, faceAngle f v) +
        (K : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hK
    simp at this
    have hdeg_add : deg (sideDirDeg C.isRhom (i.val / C.k) + linkIncl C i) +
        deg (∑ f ∈ facesAt P v, faceAngle f v) =
        deg (sideDirDeg C.isRhom (i.val / C.k) + linkIncl C i + ∑ f ∈ facesAt P v, faceAngle f v) := by
      unfold deg; ring
    linarith
  obtain ⟨N, hN⟩ := sideDirDeg_corner_turn C i
  have hpi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  have hdeg_eq : ∑ f ∈ facesAt P v, faceAngle f v =
      60 * (refT C i : ℝ) + linkIncl C (prevFin i) - linkIncl C i + 360 * ((N - K : ℤ) : ℝ) := by
    unfold deg at him
    have h1 : (sideDirDeg C.isRhom ((prevFin i).val / C.k) + 180 + linkIncl C (prevFin i)) * Real.pi =
        (sideDirDeg C.isRhom (i.val / C.k) + linkIncl C i + ∑ f ∈ facesAt P v, faceAngle f v + 360 * (K : ℝ)) * Real.pi := by
      linarith
    have h2 := mul_right_cancel₀ hpi_ne h1
    push_cast; linarith
  have hsum_pos : 0 < ∑ f ∈ facesAt P v, faceAngle f v := Finset.sum_pos hpos_face (vertex_has_face P hv_mem)
  have hsum_le : ∑ f ∈ facesAt P v, faceAngle f v ≤ 360 := sum_faceAngle_at_vertex_le_360 P.K v
  have hψ1 := abs_lt.mp (wallHeight_and_linkIncl_props C i).2.2.1
  have hψ2 := abs_lt.mp (wallHeight_and_linkIncl_props C (prevFin i)).2.2.1
  have ht_bnds : (1 : ℝ) ≤ (refT C i : ℝ) ∧ (refT C i : ℝ) ≤ 3 := by
    unfold refT; split_ifs <;> norm_num
  have hNK_zero : N - K = 0 := by
    have hlt1 : ((N - K : ℤ) : ℝ) < 1 := by linarith
    have hgt1 : (-1 : ℝ) < ((N - K : ℤ) : ℝ) := by linarith
    have h1 : N - K < 1 := by exact_mod_cast hlt1
    have h2 : -1 < N - K := by exact_mod_cast hgt1
    omega
  have hang_eq : ∑ f ∈ facesAt P v, faceAngle f v =
      60 * (refT C i : ℝ) + linkIncl C (prevFin i) - linkIncl C i := by
    rw [hdeg_eq, hNK_zero]; norm_num
  dsimp only
  rw [← hL_eq]
  refine ⟨hL_pos, by omega, hL_hit, fun j hj => ?_, hL_inj, hnbrs_eq, hang_eq⟩
  have hst := hL_stay j hj
  have ho := hout _ (Finset.mem_of_mem_erase hst) (Finset.ne_of_mem_erase hst)
  rw [← Function.iterate_succ_apply' (nextNbr P v)] at ho
  exact ⟨Finset.mem_of_mem_erase hst, ho.2.2.1, ho.2.2.2⟩

/-- Sum of reference boundary sector counts: `∑ i : Fin C.Q.length, (refT C i : ℝ) = 3 * C.Q.length - 6`. -/
lemma sum_refT_eq (C : ContainerData) :
    ∑ i : Fin C.Q.length, (refT C i : ℝ) = 3 * (C.Q.length : ℝ) - 6 := by
  have hk0 : 0 < C.k := by have := C.hk; omega
  have hQlen : C.Q.length = C.C.length * C.k := C.hQ_len
  -- Compute `∑ i, (3 - refT C i) = 6`:
  have hdiff : ∑ i : Fin C.Q.length, ((3 : ℝ) - (refT C i : ℝ)) = 6 := by
    have hterm : ∀ i : Fin C.Q.length,
        (3 : ℝ) - (refT C i : ℝ) =
          if i.val % C.k = 0 then
            if C.isRhom && (i.val / C.k = 0 || i.val / C.k = 2) then 1 else 2
          else 0 := by
      intro i; unfold refT
      by_cases h0 : i.val % C.k = 0
      · rw [if_neg (not_not.mpr h0), if_pos h0]; split_ifs <;> norm_num
      · rw [if_pos h0, if_neg h0]; norm_num
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    -- Reindex by `r * C.k + j` via `Fin C.C.length × Fin C.k ≃ Fin C.Q.length`:
    let e : Fin C.C.length × Fin C.k ≃ Fin C.Q.length :=
      { toFun := fun p => ⟨p.1.val * C.k + p.2.val, by rw [hQlen]; have := p.1.isLt; have := p.2.isLt; nlinarith⟩
        invFun := fun i =>
          (⟨i.val / C.k, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hQlen]; exact i.isLt)⟩,
           ⟨i.val % C.k, Nat.mod_lt i.val hk0⟩)
        left_inv := fun ⟨r, j⟩ => by
          ext
          · exact mul_add_div_right r.val j.val C.k hk0 j.isLt
          · exact mul_add_mod_right r.val j.val C.k j.isLt
        right_inv := fun i => by ext; dsimp only; have := Nat.div_add_mod i.val C.k; linarith }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hinner : ∀ r : Fin C.C.length,
        ∑ j : Fin C.k, (if (r.val * C.k + j.val) % C.k = 0 then
          if C.isRhom && ((r.val * C.k + j.val) / C.k = 0 || (r.val * C.k + j.val) / C.k = 2) then (1 : ℝ) else 2 else 0) =
        if C.isRhom && (r.val = 0 || r.val = 2) then 1 else 2 := by
      intro r
      have h0 : (⟨0, hk0⟩ : Fin C.k) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0]
      have hrest : ∑ j ∈ Finset.univ.erase (⟨0, hk0⟩ : Fin C.k),
          (if (r.val * C.k + j.val) % C.k = 0 then
            if C.isRhom && ((r.val * C.k + j.val) / C.k = 0 || (r.val * C.k + j.val) / C.k = 2) then (1 : ℝ) else 2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj0 : j.val ≠ 0 := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
        rw [mul_add_mod_right r.val j.val C.k j.isLt, if_neg hj0]
      rw [hrest, add_zero, mul_add_mod_right r.val 0 C.k hk0, mul_add_div_right r.val 0 C.k hk0 hk0, if_pos rfl]
    simp only [e, Equiv.coe_fn_mk]
    rw [Finset.sum_congr rfl fun r _ => hinner r]
    cases hR : C.isRhom
    · have hcl : C.C.length = 3 := by rw [C.hC_len, hR]; rfl
      rw [Fintype.sum_equiv (finCongr hcl) _ (fun _ : Fin 3 => (2 : ℝ)) (fun r => by simp [hR])]
      norm_num
    · have hcl : C.C.length = 4 := by rw [C.hC_len, hR]; rfl
      rw [Fintype.sum_equiv (finCongr hcl) _ (fun r : Fin 4 => if r.val = 0 ∨ r.val = 2 then (1 : ℝ) else 2)
        (fun r => by simp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]; split_ifs with h <;> simp [h])]
      simp [Fin.sum_univ_four]; norm_num
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hdiff
  linarith

/-- **Euler's formula for the physical Delaunay disk** (`eq:diskcounts`):
`P.K.faces.card + C.Q.length = 2 * C.V.card - 2`. -/
theorem physical_disk_euler {C : ContainerData} (P : PhysicalComplex C) :
    (P.K.faces.card : ℝ) + (C.Q.length : ℝ) = 2 * (C.V.card : ℝ) - 2 := by
  have hQnod : C.Q.Nodup := C.hstar.nodup
  -- Double-sum `∑ f ∈ P.K.faces, ∑ v ∈ f, faceAngle f v`:
  have hLHS : ∑ f ∈ P.K.faces, ∑ v ∈ f, faceAngle f v = 180 * (P.K.faces.card : ℝ) := by
    have hface180 : ∀ f ∈ P.K.faces, ∑ v ∈ f, faceAngle f v = 180 := by
      intro f hf
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (P.K.faces_card f hf)
      have ⟨h1, h2, h3⟩ := faceAngle_triple hab hac hbc
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]), Finset.sum_singleton,
          h1, h2, h3]
      linarith [angleDeg_sum_eq_180 (P.K.faces_nondeg a b c hf hab hac hbc)]
    rw [Finset.sum_congr rfl hface180, Finset.sum_const, nsmul_eq_mul]; ring
  have hswap : ∑ f ∈ P.K.faces, ∑ v ∈ f, faceAngle f v =
      ∑ v ∈ C.V, ∑ f ∈ facesAt P v, faceAngle f v := by
    calc ∑ f ∈ P.K.faces, ∑ v ∈ f, faceAngle f v
        = ∑ f ∈ P.K.faces, ∑ v ∈ C.V, if v ∈ f then faceAngle f v else 0 := by
          refine Finset.sum_congr rfl fun f hf => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (P.K.faces_sub f hf)]
      _ = ∑ v ∈ C.V, ∑ f ∈ P.K.faces, if v ∈ f then faceAngle f v else 0 := Finset.sum_comm
      _ = ∑ v ∈ C.V, ∑ f ∈ facesAt P v, faceAngle f v := by
          refine Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_filter]; rfl
  -- Split `C.V` into `(C.V \ C.Q.toFinset) ∪ C.Q.toFinset`:
  have hsplit := Finset.sum_sdiff C.hQ_sub (f := fun v => ∑ f ∈ facesAt P v, faceAngle f v)
  have hint_sum : ∑ v ∈ C.V \ C.Q.toFinset, ∑ f ∈ facesAt P v, faceAngle f v =
      360 * ((C.V.card : ℝ) - (C.Q.length : ℝ)) := by
    have h1 : ∀ v ∈ C.V \ C.Q.toFinset, ∑ f ∈ facesAt P v, faceAngle f v = 360 := fun v hv =>
      (interior_vertex_fan P (Finset.mem_sdiff.mp hv).1 (Finset.mem_sdiff.mp hv).2).2.2.2.2
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul,
        Finset.card_sdiff, Finset.inter_eq_left.mpr C.hQ_sub, List.toFinset_card_of_nodup hQnod]
    have hle : C.Q.length ≤ C.V.card := by
      rw [← List.toFinset_card_of_nodup hQnod]; exact Finset.card_le_card C.hQ_sub
    rw [Nat.cast_sub hle]; ring
  have hbdry_sum : ∑ v ∈ C.Q.toFinset, ∑ f ∈ facesAt P v, faceAngle f v =
      180 * (C.Q.length : ℝ) - 360 := by
    have himg : C.Q.toFinset = Finset.univ.image (fun i : Fin C.Q.length => C.Q[i]) := by
      ext x; simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and, List.mem_iff_getElem]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨i.val, i.isLt, rfl⟩
    rw [himg, Finset.sum_image (g := fun i : Fin C.Q.length => C.Q[i])
      (fun i _ j _ h => Fin.ext ((List.Nodup.getElem_inj_iff hQnod).mp h))]
    have hterm : ∀ i : Fin C.Q.length,
        ∑ f ∈ facesAt P C.Q[i], faceAngle f C.Q[i] =
          60 * (refT C i : ℝ) + linkIncl C (prevFin i) - linkIncl C i :=
      fun i => (boundary_vertex_fan P i).2.2.2.2.2.2
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    have hQ3 : 3 ≤ C.Q.length := C.hstar.len_ge
    have htel : ∑ i : Fin C.Q.length, linkIncl C (prevFin i) = ∑ i : Fin C.Q.length, linkIncl C i := by
      refine Fintype.sum_equiv
        { toFun := prevFin, invFun := nextFin
          left_inv := fun i => by
            ext; dsimp only [nextFin, prevFin]
            by_cases h0 : i.val = 0
            · rw [h0, zero_add, Nat.mod_eq_of_lt (show C.Q.length - 1 < C.Q.length by omega),
                  show C.Q.length - 1 + 1 = C.Q.length by omega, Nat.mod_self]
            · have hi_lt : i.val < C.Q.length := i.isLt
              rw [show i.val + C.Q.length - 1 = (i.val - 1) + C.Q.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (show i.val - 1 < C.Q.length by omega),
                  show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi_lt]
          right_inv := fun i => by
            ext; dsimp only [nextFin, prevFin]
            by_cases hlast : i.val + 1 < C.Q.length
            · rw [Nat.mod_eq_of_lt hlast, show i.val + 1 + C.Q.length - 1 = i.val + C.Q.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
            · have heq : i.val + 1 = C.Q.length := by have := i.isLt; omega
              rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (show C.Q.length - 1 < C.Q.length by omega)]; omega }
        _ _ (fun _ => rfl)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, htel, sum_refT_eq C]
    ring
  linarith

/-- **Exact budget identity `(budget)`** of Section 2.3:
`∑_{f ∈ K_phys} (B_f - 1) + ∑_{e ∈ ∂Q} (|e| - 1) + Eb = E0 < 2`. -/
theorem physical_disk_budget {C : ContainerData} (P : PhysicalComplex C) :
    (∑ f ∈ P.K.faces, (faceNormArea f - 1)) +
      (∑ e ∈ polyEdgeSet C.Q, (edgeLen e - 1)) + C.Eb = C.E0 := by
  have heul := physical_disk_euler P
  have hQ3 : 3 ≤ C.Q.length := C.hstar.len_ge
  have hQnod : C.Q.Nodup := C.hstar.nodup
  have hS : ∑ f ∈ P.K.faces, (faceNormArea f - 1) =
      4 * polySignedArea C.Q / Real.sqrt 3 - (P.K.faces.card : ℝ) := by
    rw [Finset.sum_sub_distrib, P.harea_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hJ : ∑ e ∈ polyEdgeSet C.Q, (edgeLen e - 1) = polyPerim C.Q - (C.Q.length : ℝ) := by
    rw [Finset.sum_sub_distrib, sum_polyEdgeSet_len hQ3 hQnod, Finset.sum_const, nsmul_eq_mul, mul_one,
        polyEdgeSet_card hQ3 hQnod]
  rw [hS, hJ]
  linarith [C.hbudget_poly, heul]

/-- Master Section 2.2–2.3 physical disk package ready for `GluedPlane.lean` and `Assembly.lean`. -/
structure PhysicalDiskData where
  C : ContainerData
  P : PhysicalComplex C
  heuler : (P.K.faces.card : ℝ) + (C.Q.length : ℝ) = 2 * (C.V.card : ℝ) - 2
  hbudget : (∑ f ∈ P.K.faces, (faceNormArea f - 1)) +
      (∑ e ∈ polyEdgeSet C.Q, (edgeLen e - 1)) + C.Eb = C.E0

/-- Build `PhysicalDiskData` from any putative Erdős–Oler counterexample (`k ≥ 3`, `ℓ < k`,
`P.card = Tnum k - 1`, `P ⊆ stdTri ℓ`). -/
noncomputable def build_physical_disk_data {k : ℕ} (hk : 3 ≤ k) {ℓ : ℝ} (hℓ_lt : ℓ < k)
    {P0 : Finset Pt} (hcard : P0.card = Tnum k - 1)
    (hsep : Set.Pairwise (P0 : Set Pt) (fun x y => 1 ≤ dist x y))
    (hsub : (P0 : Set Pt) ⊆ stdTri ℓ) : PhysicalDiskData :=
  let C := build_container_data hk hℓ_lt hcard hsep hsub
  let P := build_physical_complex C
  { C := C, P := P, heuler := physical_disk_euler P, hbudget := physical_disk_budget P }

end Conjectures.ArxivProblems.TriangularMinusOneAux
