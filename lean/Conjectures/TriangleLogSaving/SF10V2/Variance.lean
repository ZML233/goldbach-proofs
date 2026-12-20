import Mathlib
import Conjectures.TriangleLogSaving.SF4V2.Arith
import Conjectures.TriangleLogSaving.SF4V2.Kernel
import Conjectures.TriangleLogSaving.SF4V2.Abel
import Conjectures.TriangleLogSaving.SF10V2.Arith

namespace Conjectures.TriangleLogSaving.SF10V2Aux

open Finset Real MeasureTheory Filter Topology
open Conjectures.TriangleLogSaving.SF4V2

noncomputable section

lemma sf10_fw_integrableOn {Xd ud : ℝ} (hXd0 : 0 < Xd) (hud0 : 0 < ud) (w : ℝ) :
    IntegrableOn (fun x : ℝ =>
      if x - ud * w < 0 then 0 else (sf10E1 (x - ud * w) - sf10E1 x) ^ 2)
      (Set.Icc ((2 / 3 : ℝ) * Xd) Xd) := by
  have hmeas : Measurable (fun x : ℝ =>
      if x - ud * w < 0 then 0 else (sf10E1 (x - ud * w) - sf10E1 x) ^ 2) := by
    unfold sf10E1
    refine Measurable.ite (measurableSet_lt (measurable_id.sub measurable_const) measurable_const)
      measurable_const ?_
    exact (((sf4CenterSum_measurable _ _).comp (measurable_id.sub measurable_const)).sub
      (sf4CenterSum_measurable _ _)).pow_const 2
  refine (integrableOn_const (C := (2 * (ud * |w| + 1)) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
  split_ifs with hlt
  · positivity
  · push Not at hlt
    have hsub := sf4CenterSum_sub_abs_le zero_le_one sf10_mu_sq_abs_le_one sf10_six_div_pi_sq_abs_le_one
      (s := x) (t := x - ud * w) (by linarith [hx.1, hXd0]) hlt
    have hdiff : |(x - ud * w) - x| = ud * |w| := by
      rw [show (x - ud * w) - x = -(ud * w) by ring, abs_neg, abs_mul, abs_of_pos hud0]
    rw [hdiff] at hsub
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hsub 2
    rw [sq_abs] at hsq
    simpa only [sf10E1, one_mul, mul_one] using hsq

private lemma sf10_Vw_branchA_small {Csf : ℝ} (hCsf : 0 < Csf)
    (hsf9 : ∀ Z u : ℝ, 2 ≤ Z → 0 < u → u ≤ Z →
      (∫ x in Set.Icc Z (2 * Z), (sf10E1 (x + u) - sf10E1 x) ^ 2) ≤
        Z * (Csf * (u ^ (1 / 4 : ℝ) + u / Z ^ (39 / 100 : ℝ))) ^ 2)
    {a d : ℕ} {h Y : ℝ} (ha : 1 ≤ a) (hd : 1 ≤ d) (hh : 4 ≤ h) (hY : h ^ (5 / 2 : ℝ) ≤ Y)
    (hXd6 : 6 ≤ (a : ℝ) * Y / (d : ℝ)) (w : ℝ)
    (hw_small : ((a : ℝ) * h / (d : ℝ)) * |w| ≤ ((a : ℝ) * Y / (d : ℝ)) / 3) :
    let Xd : ℝ := (a : ℝ) * Y / (d : ℝ)
    let ud : ℝ := (a : ℝ) * h / (d : ℝ)
    let M : ℝ := ((a : ℝ) * h) ^ (1 / 4 : ℝ) + (a : ℝ) ^ (61 / 100 : ℝ) * h * Y ^ (-39 / 100 : ℝ)
    (1 : ℝ) / (1 + |w|) ^ 22 * ((1 / Xd) * ∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd,
      if x - ud * w < 0 then 0 else (sf10E1 (x - ud * w) - sf10E1 x) ^ 2) ≤
      (1000 * Csf ^ 2 + 20000 * (3 : ℝ) ^ 19) * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2 *
        (1 / (1 + |w|) ^ 2) := by
  intro Xd ud M
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha0 : (0 : ℝ) < (a : ℝ) := by linarith
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hh0 : 0 < h := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hh0 _) hY
  have hXd0 : 0 < Xd := by linarith
  have hud0 : 0 < ud := by unfold ud; positivity
  let Iinner : ℝ := ∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd,
    if x - ud * w < 0 then 0 else (sf10E1 (x - ud * w) - sf10E1 x) ^ 2
  by_cases hw0 : w = 0
  · subst hw0
    have hI0 : Iinner = 0 := by
      unfold Iinner
      refine setIntegral_eq_zero_of_forall_eq_zero (fun x _ => ?_)
      simp only [mul_zero, sub_zero]; split_ifs <;> ring
    change (1 : ℝ) / (1 + |(0 : ℝ)|) ^ 22 * ((1 / Xd) * Iinner) ≤ _
    rw [hI0, mul_zero, mul_zero]; positivity
  · have hw_abs_pos : 0 < |w| := abs_pos.mpr hw0
    have hu_pos : 0 < ud * |w| := mul_pos hud0 hw_abs_pos
    have hB_scale : ∀ c : ℝ, (1 / 3 : ℝ) ≤ c → c ≤ 1 →
        ((ud * |w|) ^ (1 / 4 : ℝ) + (ud * |w|) / (c * Xd) ^ (39 / 100 : ℝ)) ^ 2 ≤
          9 * ((ud * |w|) ^ (1 / 4 : ℝ) + (ud * |w|) / Xd ^ (39 / 100 : ℝ)) ^ 2 := by
      intro c hc1 _
      have hcpos : 0 < c := by linarith
      have hc39 : (1 / 3 : ℝ) ≤ c ^ (39 / 100 : ℝ) := by
        calc (1 / 3 : ℝ) = (1 / 3 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 / 3 : ℝ) ^ (39 / 100 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
          _ ≤ c ^ (39 / 100 : ℝ) := Real.rpow_le_rpow (by norm_num) hc1 (by norm_num)
      have hdiv : (ud * |w|) / (c * Xd) ^ (39 / 100 : ℝ) ≤ 3 * ((ud * |w|) / Xd ^ (39 / 100 : ℝ)) := by
        rw [Real.mul_rpow hcpos.le hXd0.le]
        calc (ud * |w|) / (c ^ (39 / 100 : ℝ) * Xd ^ (39 / 100 : ℝ))
            ≤ (ud * |w|) / ((1 / 3 : ℝ) * Xd ^ (39 / 100 : ℝ)) :=
              div_le_div_of_nonneg_left hu_pos.le (by positivity)
                (mul_le_mul_of_nonneg_right hc39 (by positivity))
          _ = 3 * ((ud * |w|) / Xd ^ (39 / 100 : ℝ)) := by ring
      have hsum : (ud * |w|) ^ (1 / 4 : ℝ) + (ud * |w|) / (c * Xd) ^ (39 / 100 : ℝ) ≤
          3 * ((ud * |w|) ^ (1 / 4 : ℝ) + (ud * |w|) / Xd ^ (39 / 100 : ℝ)) := by
        linarith [show 0 ≤ (ud * |w|) ^ (1 / 4 : ℝ) by positivity]
      have hsq := pow_le_pow_left₀ (by positivity) hsum 2
      linarith only [hsq, show (3 * ((ud * |w|) ^ (1 / 4 : ℝ) + (ud * |w|) / Xd ^ (39 / 100 : ℝ))) ^ 2 =
        9 * ((ud * |w|) ^ (1 / 4 : ℝ) + (ud * |w|) / Xd ^ (39 / 100 : ℝ)) ^ 2 by ring]
    have hsf_bound : (1 / Xd) * Iinner ≤
        100 * Csf ^ 2 * ((ud * |w|) ^ (1 / 4 : ℝ) + (ud * |w|) / Xd ^ (39 / 100 : ℝ)) ^ 2 := by
      have hint_on : ∀ a₀ b₀ : ℝ, 0 ≤ a₀ →
          IntegrableOn (fun x => (sf10E1 (x + ud * |w|) - sf10E1 x) ^ 2) (Set.Icc a₀ b₀) := by
        intro a₀ b₀ ha₀
        have hmeas : Measurable (fun x : ℝ => (sf10E1 (x + ud * |w|) - sf10E1 x) ^ 2) := by
          unfold sf10E1
          exact (((sf4CenterSum_measurable _ _).comp (measurable_id.add measurable_const)).sub
            (sf4CenterSum_measurable _ _)).pow_const 2
        refine (integrableOn_const (C := (2 * (ud * |w| + 1)) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
          hmeas.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hsub := sf4CenterSum_sub_abs_le zero_le_one sf10_mu_sq_abs_le_one
          sf10_six_div_pi_sq_abs_le_one (s := x) (t := x + ud * |w|) (by linarith [hx.1, ha₀]) (by linarith [hx.1, ha₀, hu_pos])
        have hdiff : |(x + ud * |w|) - x| = ud * |w| := by rw [add_sub_cancel_left, abs_of_pos hu_pos]
        rw [hdiff] at hsub
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hsub 2
        rw [sq_abs] at hsq; simpa only [sf10E1, mul_one, one_mul] using hsq
      by_cases hw_neg : w < 0
      · have habs : |w| = -w := abs_of_neg hw_neg
        let Z : ℝ := Xd / 2
        have hZ2 : 2 ≤ Z := by unfold Z; linarith
        have huZ : ud * |w| ≤ Z := by unfold Z; linarith
        have hI_eq : Iinner = ∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd, (sf10E1 (x + ud * |w|) - sf10E1 x) ^ 2 := by
          unfold Iinner
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
          have heq : x - ud * w = x + ud * |w| := by rw [habs]; ring
          rw [heq, ite_eq_right (not_lt.mpr (by linarith [hx.1, hXd0, hu_pos]))]
        have hle_Z : Iinner ≤ ∫ x in Set.Icc Z (2 * Z), (sf10E1 (x + ud * |w|) - sf10E1 x) ^ 2 := by
          rw [hI_eq]
          refine MeasureTheory.setIntegral_mono_set (hint_on Z (2 * Z) (by linarith))
            (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
            (MeasureTheory.ae_of_all _ (fun x hx => ⟨by unfold Z; linarith [hx.1], by unfold Z; linarith [hx.2]⟩))
        have hsf := hsf9 Z (ud * |w|) hZ2 hu_pos huZ
        have hZeq : Z = (1 / 2 : ℝ) * Xd := by unfold Z; ring
        have hsc := hB_scale (1 / 2) (by norm_num) (by norm_num)
        rw [← hZeq] at hsc
        have h1 : (1 / Xd) * Iinner ≤ (1 / 2 : ℝ) * (Csf ^ 2 *
            ((ud * |w|) ^ (1 / 4 : ℝ) + (ud * |w|) / Z ^ (39 / 100 : ℝ)) ^ 2) := by
          calc (1 / Xd) * Iinner
              ≤ (1 / Xd) * (Z * (Csf * ((ud * |w|) ^ (1 / 4 : ℝ) + (ud * |w|) / Z ^ (39 / 100 : ℝ))) ^ 2) :=
                mul_le_mul_of_nonneg_left (hle_Z.trans hsf) (by positivity)
            _ = (1 / 2 : ℝ) * (Csf ^ 2 * ((ud * |w|) ^ (1 / 4 : ℝ) + (ud * |w|) / Z ^ (39 / 100 : ℝ)) ^ 2) := by
                rw [hZeq, mul_pow]; field_simp [hXd0.ne']
        nlinarith only [h1, hsc, sq_nonneg Csf,
          sq_nonneg ((ud * |w|) ^ (1 / 4 : ℝ) + (ud * |w|) / Xd ^ (39 / 100 : ℝ))]
      · have hw_pos : 0 < w := lt_of_le_of_ne (not_lt.mp hw_neg) (Ne.symm hw0)
        have habs : |w| = w := abs_of_pos hw_pos
        have hI_eq : Iinner = ∫ x in Set.Icc ((2 / 3 : ℝ) * Xd - ud * w) (Xd - ud * w),
            (sf10E1 (x + ud * |w|) - sf10E1 x) ^ 2 := by
          have h1 : Iinner = ∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd,
              (sf10E1 ((x - ud * w) + ud * |w|) - sf10E1 (x - ud * w)) ^ 2 := by
            unfold Iinner
            refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
            have hnn : 0 ≤ x - ud * w := by rw [← habs]; linarith [hx.1, hXd0]
            rw [ite_eq_right (not_lt.mpr hnn), habs, sub_add_cancel, sub_sq_comm]
          rw [h1]
          let g : ℝ → ℝ := fun t => (sf10E1 (t + ud * |w|) - sf10E1 t) ^ 2
          have himg : (fun x : ℝ => x - ud * w) '' Set.Icc ((2 / 3 : ℝ) * Xd) Xd =
              Set.Icc ((2 / 3 : ℝ) * Xd - ud * w) (Xd - ud * w) := by
            ext t; simp only [Set.mem_image, Set.mem_Icc]
            constructor
            · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
            · rintro ⟨h1, h2⟩; exact ⟨t + ud * w, ⟨by linarith, by linarith⟩, by ring⟩
          have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
            (s := Set.Icc ((2 / 3 : ℝ) * Xd) Xd) (f := fun x : ℝ => x - ud * w)
            (f' := fun _ => (1 : ℝ)) measurableSet_Icc
            (fun x _ => ((hasDerivAt_id x).sub_const (ud * w)).hasDerivWithinAt)
            (fun _ _ _ _ h => by linarith) g
          rw [himg] at hch
          simpa [g] using hch.symm
        let Z₁ : ℝ := (1 / 3 : ℝ) * Xd
        let Z₂ : ℝ := (2 / 3 : ℝ) * Xd
        have hZ₁2 : 2 ≤ Z₁ := by unfold Z₁; linarith
        have hZ₂2 : 2 ≤ Z₂ := by unfold Z₂; linarith
        have huZ₁ : ud * |w| ≤ Z₁ := by unfold Z₁; linarith
        have huZ₂ : ud * |w| ≤ Z₂ := by unfold Z₂; linarith
        have hint1 := hint_on Z₁ (2 * Z₁) (by linarith)
        have hint2 := (hint_on Z₂ (2 * Z₂) (by linarith)).mono_set Set.Ioc_subset_Icc_self
        have hdisj : Disjoint (Set.Icc Z₁ (2 * Z₁)) (Set.Ioc Z₂ (2 * Z₂)) := by
          rw [Set.disjoint_left]; intro x hx1 hx2; dsimp only [Z₁, Z₂] at hx1 hx2; linarith [hx1.2, hx2.1]
        have hsub_union : Set.Icc ((2 / 3 : ℝ) * Xd - ud * w) (Xd - ud * w) ⊆
            Set.Icc Z₁ (2 * Z₁) ∪ Set.Ioc Z₂ (2 * Z₂) := by
          intro x hx
          have huw : ud * w ≤ Z₁ := habs ▸ huZ₁
          have hlo : Z₁ ≤ x := by dsimp only [Z₁] at huw ⊢; linarith only [hx.1, huw]
          have hhi : x ≤ 2 * Z₂ := by dsimp only [Z₂]; linarith only [hx.2, mul_pos hud0 hw_pos, hXd0]
          by_cases hmid : x ≤ 2 * Z₁
          · exact Or.inl ⟨hlo, hmid⟩
          · exact Or.inr ⟨by dsimp only [Z₁, Z₂] at hmid ⊢; linarith only [hmid], hhi⟩
        have hle_sum : Iinner ≤
            (∫ x in Set.Icc Z₁ (2 * Z₁), (sf10E1 (x + ud * |w|) - sf10E1 x) ^ 2) +
            (∫ x in Set.Icc Z₂ (2 * Z₂), (sf10E1 (x + ud * |w|) - sf10E1 x) ^ 2) := by
          rw [hI_eq]
          calc _ ≤ ∫ x in Set.Icc Z₁ (2 * Z₁) ∪ Set.Ioc Z₂ (2 * Z₂),
                  (sf10E1 (x + ud * |w|) - sf10E1 x) ^ 2 :=
                MeasureTheory.setIntegral_mono_set (hint1.union hint2)
                  (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
                  (MeasureTheory.ae_of_all _ hsub_union)
            _ = (∫ x in Set.Icc Z₁ (2 * Z₁), (sf10E1 (x + ud * |w|) - sf10E1 x) ^ 2) +
                (∫ x in Set.Ioc Z₂ (2 * Z₂), (sf10E1 (x + ud * |w|) - sf10E1 x) ^ 2) :=
                MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hint1 hint2
            _ = _ := by rw [MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc]
        have hsf1 := hsf9 Z₁ (ud * |w|) hZ₁2 hu_pos huZ₁
        have hsf2 := hsf9 Z₂ (ud * |w|) hZ₂2 hu_pos huZ₂
        have hsc1 := hB_scale (1 / 3) (by norm_num) (by norm_num)
        have hsc2 := hB_scale (2 / 3) (by norm_num) (by norm_num)
        have h1 : (1 / Xd) * (Z₁ * (Csf * ((ud * |w|) ^ (1 / 4 : ℝ) + (ud * |w|) / Z₁ ^ (39 / 100 : ℝ))) ^ 2) ≤
            3 * Csf ^ 2 * ((ud * |w|) ^ (1 / 4 : ℝ) + (ud * |w|) / Xd ^ (39 / 100 : ℝ)) ^ 2 := by
          rw [mul_pow]
          have hrew : (1 / Xd) * (Z₁ * (Csf ^ 2 * ((ud * |w|) ^ (1 / 4 : ℝ) + (ud * |w|) / Z₁ ^ (39 / 100 : ℝ)) ^ 2)) =
              (1 / 3 : ℝ) * Csf ^ 2 * ((ud * |w|) ^ (1 / 4 : ℝ) + (ud * |w|) / ((1 / 3 : ℝ) * Xd) ^ (39 / 100 : ℝ)) ^ 2 := by
            unfold Z₁; field_simp [hXd0.ne']
          rw [hrew]; nlinarith only [hsc1, sq_nonneg Csf]
        have h2 : (1 / Xd) * (Z₂ * (Csf * ((ud * |w|) ^ (1 / 4 : ℝ) + (ud * |w|) / Z₂ ^ (39 / 100 : ℝ))) ^ 2) ≤
            6 * Csf ^ 2 * ((ud * |w|) ^ (1 / 4 : ℝ) + (ud * |w|) / Xd ^ (39 / 100 : ℝ)) ^ 2 := by
          rw [mul_pow]
          have hrew : (1 / Xd) * (Z₂ * (Csf ^ 2 * ((ud * |w|) ^ (1 / 4 : ℝ) + (ud * |w|) / Z₂ ^ (39 / 100 : ℝ)) ^ 2)) =
              (2 / 3 : ℝ) * Csf ^ 2 * ((ud * |w|) ^ (1 / 4 : ℝ) + (ud * |w|) / ((2 / 3 : ℝ) * Xd) ^ (39 / 100 : ℝ)) ^ 2 := by
            unfold Z₂; field_simp [hXd0.ne']
          rw [hrew]; nlinarith only [hsc2, sq_nonneg Csf]
        have h3 := mul_le_mul_of_nonneg_left (hle_sum.trans (add_le_add hsf1 hsf2)) (by positivity : 0 ≤ 1 / Xd)
        rw [mul_add] at h3
        nlinarith only [h3, h1, h2, sq_nonneg Csf, sq_nonneg ((ud * |w|) ^ (1 / 4 : ℝ) + (ud * |w|) / Xd ^ (39 / 100 : ℝ))]
    have hterm1 : (ud * |w|) ^ (1 / 4 : ℝ) ≤ (d : ℝ) ^ (-(1 / 4 : ℝ)) * (1 + |w|) * ((a : ℝ) * h) ^ (1 / 4 : ℝ) := by
      rw [Real.mul_rpow hud0.le (abs_nonneg w)]
      have hud_rpow : ud ^ (1 / 4 : ℝ) = (d : ℝ) ^ (-(1 / 4 : ℝ)) * ((a : ℝ) * h) ^ (1 / 4 : ℝ) := by
        unfold ud
        rw [Real.div_rpow (by positivity) hd0.le, Real.rpow_neg hd0.le, div_eq_inv_mul]
      have hw14 : |w| ^ (1 / 4 : ℝ) ≤ 1 + |w| := by
        calc |w| ^ (1 / 4 : ℝ) ≤ (1 + |w|) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (abs_nonneg w) (by linarith) (by norm_num)
          _ ≤ (1 + |w|) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg w]) (by norm_num)
          _ = 1 + |w| := Real.rpow_one _
      rw [hud_rpow]
      calc (d : ℝ) ^ (-(1 / 4 : ℝ)) * ((a : ℝ) * h) ^ (1 / 4 : ℝ) * |w| ^ (1 / 4 : ℝ)
          ≤ (d : ℝ) ^ (-(1 / 4 : ℝ)) * ((a : ℝ) * h) ^ (1 / 4 : ℝ) * (1 + |w|) :=
            mul_le_mul_of_nonneg_left hw14 (by positivity)
        _ = (d : ℝ) ^ (-(1 / 4 : ℝ)) * (1 + |w|) * ((a : ℝ) * h) ^ (1 / 4 : ℝ) := by ring
    have hterm2 : (ud * |w|) / Xd ^ (39 / 100 : ℝ) ≤
        (d : ℝ) ^ (-(1 / 4 : ℝ)) * (1 + |w|) * ((a : ℝ) ^ (61 / 100 : ℝ) * h * Y ^ (-39 / 100 : ℝ)) := by
      have heq : (ud * |w|) / Xd ^ (39 / 100 : ℝ) =
          (d : ℝ) ^ (-(61 / 100 : ℝ)) * |w| * ((a : ℝ) ^ (61 / 100 : ℝ) * h * Y ^ (-39 / 100 : ℝ)) := by
        unfold ud Xd
        rw [Real.div_rpow (by positivity) hd0.le, Real.mul_rpow ha0.le hY0.le,
          Real.rpow_neg hd0.le, show (-39 / 100 : ℝ) = -(39 / 100 : ℝ) by norm_num, Real.rpow_neg hY0.le]
        have ha_sp : (a : ℝ) / (a : ℝ) ^ (39 / 100 : ℝ) = (a : ℝ) ^ (61 / 100 : ℝ) := by
          rw [div_eq_iff (Real.rpow_pos_of_pos ha0 _).ne', ← Real.rpow_add ha0,
            show (61 / 100 : ℝ) + 39 / 100 = 1 by norm_num, Real.rpow_one]
        have hd_sp : (d : ℝ) ^ (39 / 100 : ℝ) / (d : ℝ) = ((d : ℝ) ^ (61 / 100 : ℝ))⁻¹ := by
          rw [div_eq_iff hd0.ne', eq_comm, inv_mul_eq_iff_eq_mul₀ (Real.rpow_pos_of_pos hd0 _).ne',
            ← Real.rpow_add hd0, show (61 / 100 : ℝ) + 39 / 100 = 1 by norm_num, Real.rpow_one]
        calc (a : ℝ) * h / (d : ℝ) * |w| / ((a : ℝ) ^ (39 / 100 : ℝ) * Y ^ (39 / 100 : ℝ) / (d : ℝ) ^ (39 / 100 : ℝ))
            = ((d : ℝ) ^ (39 / 100 : ℝ) / (d : ℝ)) * |w| *
                (((a : ℝ) / (a : ℝ) ^ (39 / 100 : ℝ)) * h * (Y ^ (39 / 100 : ℝ))⁻¹) := by
                field_simp [hd0.ne', (Real.rpow_pos_of_pos ha0 _).ne',
                  (Real.rpow_pos_of_pos hY0 _).ne', (Real.rpow_pos_of_pos hd0 _).ne']
          _ = ((d : ℝ) ^ (61 / 100 : ℝ))⁻¹ * |w| * ((a : ℝ) ^ (61 / 100 : ℝ) * h * (Y ^ (39 / 100 : ℝ))⁻¹) := by
                rw [hd_sp, ha_sp]
      rw [heq]
      have hd_cmp : (d : ℝ) ^ (-(61 / 100 : ℝ)) ≤ (d : ℝ) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hd_cmp (show |w| ≤ 1 + |w| by linarith) (abs_nonneg w) (by positivity)) (by positivity)
    have hsum_bd : ((ud * |w|) ^ (1 / 4 : ℝ) + (ud * |w|) / Xd ^ (39 / 100 : ℝ)) ^ 2 ≤
        (d : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + |w|) ^ 2 * M ^ 2 := by
      have h1 : (ud * |w|) ^ (1 / 4 : ℝ) + (ud * |w|) / Xd ^ (39 / 100 : ℝ) ≤
          (d : ℝ) ^ (-(1 / 4 : ℝ)) * (1 + |w|) * M := by unfold M; linarith only [hterm1, hterm2]
      calc _ ≤ ((d : ℝ) ^ (-(1 / 4 : ℝ)) * (1 + |w|) * M) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = (d : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + |w|) ^ 2 * M ^ 2 := by
            rw [mul_pow, mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ (-(1 / 4 : ℝ))) 2,
              ← Real.rpow_mul hd0.le]; norm_num
    have h1w20 : (1 + |w|) ^ 2 / (1 + |w|) ^ 22 ≤ 1 / (1 + |w|) ^ 2 := by
      have hne : (1 : ℝ) + |w| ≠ 0 := by positivity
      have hpow : (1 + |w|) ^ 2 ≤ (1 + |w|) ^ 20 := pow_le_pow_right₀ (by linarith [abs_nonneg w]) (by norm_num)
      calc (1 + |w|) ^ 2 / (1 + |w|) ^ 22 = 1 / (1 + |w|) ^ 20 := by field_simp [hne]
        _ ≤ 1 / (1 + |w|) ^ 2 := div_le_div_of_nonneg_left zero_le_one (by positivity) hpow
    calc (1 : ℝ) / (1 + |w|) ^ 22 * ((1 / Xd) * Iinner)
        ≤ (1 : ℝ) / (1 + |w|) ^ 22 * (100 * Csf ^ 2 * ((d : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + |w|) ^ 2 * M ^ 2)) :=
          mul_le_mul_of_nonneg_left (hsf_bound.trans (mul_le_mul_of_nonneg_left hsum_bd (by positivity))) (by positivity)
      _ = 100 * Csf ^ 2 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2 * ((1 + |w|) ^ 2 / (1 + |w|) ^ 22) := by ring
      _ ≤ 100 * Csf ^ 2 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2 * (1 / (1 + |w|) ^ 2) :=
          mul_le_mul_of_nonneg_left h1w20 (by positivity)
      _ ≤ (1000 * Csf ^ 2 + 20000 * (3 : ℝ) ^ 19) * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2 * (1 / (1 + |w|) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hC : 100 * Csf ^ 2 ≤ 1000 * Csf ^ 2 + 20000 * (3 : ℝ) ^ 19 := by
            nlinarith only [sq_nonneg Csf, show (0 : ℝ) ≤ (3 : ℝ) ^ 19 by positivity]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (sq_nonneg M)

private lemma sf10_Vw_branchA_large {Csf : ℝ}
    {a d : ℕ} {h Y : ℝ} (ha : 1 ≤ a) (hd : 1 ≤ d) (hh : 4 ≤ h) (hY : h ^ (5 / 2 : ℝ) ≤ Y)
    (hXd6 : 6 ≤ (a : ℝ) * Y / (d : ℝ)) (w : ℝ)
    (hw_large : ((a : ℝ) * Y / (d : ℝ)) / 3 < ((a : ℝ) * h / (d : ℝ)) * |w|) :
    let Xd : ℝ := (a : ℝ) * Y / (d : ℝ)
    let ud : ℝ := (a : ℝ) * h / (d : ℝ)
    let M : ℝ := ((a : ℝ) * h) ^ (1 / 4 : ℝ) + (a : ℝ) ^ (61 / 100 : ℝ) * h * Y ^ (-39 / 100 : ℝ)
    (1 : ℝ) / (1 + |w|) ^ 22 * ((1 / Xd) * ∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd,
      if x - ud * w < 0 then 0 else (sf10E1 (x - ud * w) - sf10E1 x) ^ 2) ≤
      (1000 * Csf ^ 2 + 20000 * (3 : ℝ) ^ 19) * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2 *
        (1 / (1 + |w|) ^ 2) := by
  intro Xd ud M
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha0 : (0 : ℝ) < (a : ℝ) := by linarith
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hh0 : 0 < h := by linarith
  have hh1 : 1 ≤ h := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hh0 _) hY
  have hXd0 : 0 < Xd := by linarith
  have hud0 : 0 < ud := by unfold ud; positivity
  have hM2_sq : (a : ℝ) ^ (122 / 100 : ℝ) * h ^ 2 * Y ^ (-78 / 100 : ℝ) ≤ M ^ 2 := by
    have h1 : (a : ℝ) ^ (61 / 100 : ℝ) * h * Y ^ (-39 / 100 : ℝ) ≤ M := by
      unfold M; linarith only [show 0 ≤ ((a : ℝ) * h) ^ (1 / 4 : ℝ) by positivity]
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    calc (a : ℝ) ^ (122 / 100 : ℝ) * h ^ 2 * Y ^ (-78 / 100 : ℝ)
        = ((a : ℝ) ^ (61 / 100 : ℝ) * h * Y ^ (-39 / 100 : ℝ)) ^ 2 := by
            rw [mul_pow, mul_pow, ← Real.rpow_natCast ((a : ℝ) ^ (61 / 100 : ℝ)) 2,
              ← Real.rpow_mul ha0.le, ← Real.rpow_natCast (Y ^ (-39 / 100 : ℝ)) 2,
              ← Real.rpow_mul hY0.le]
            norm_num
      _ ≤ M ^ 2 := hsq
  let Iinner : ℝ := ∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd,
    if x - ud * w < 0 then 0 else (sf10E1 (x - ud * w) - sf10E1 x) ^ 2
  have hI_le : Iinner ≤ (1 / 3 : ℝ) * Xd * (256 * ud * |w|) := by
    have hpt : ∀ x ∈ Set.Icc ((2 / 3 : ℝ) * Xd) Xd,
        (if x - ud * w < 0 then 0 else (sf10E1 (x - ud * w) - sf10E1 x) ^ 2) ≤ 256 * ud * |w| := by
      intro x hx; split_ifs with hlt
      · positivity
      · push Not at hlt
        have hx0 : 0 ≤ x := by linarith only [hx.1, hXd0]
        have hx_le : x ≤ 3 * (ud * |w|) := by linarith only [hx.2, hw_large]
        have hxu_le : x - ud * w ≤ 4 * (ud * |w|) := by
          have : -(ud * w) ≤ ud * |w| := by have := neg_le_abs w; nlinarith only [this, hud0]
          linarith only [hx_le, this]
        have h1 := sf10_sqfree_error_le_four_sqrt (x - ud * w) hlt
        have h2 := sf10_sqfree_error_le_four_sqrt x hx0
        have h3 : Real.sqrt (x - ud * w) ≤ 2 * Real.sqrt (ud * |w|) := by
          calc Real.sqrt (x - ud * w) ≤ Real.sqrt (4 * (ud * |w|)) := Real.sqrt_le_sqrt hxu_le
            _ = 2 * Real.sqrt (ud * |w|) := by rw [Real.sqrt_mul (by norm_num)]; norm_num
        have h4 : Real.sqrt x ≤ 2 * Real.sqrt (ud * |w|) := by
          calc Real.sqrt x ≤ Real.sqrt (4 * (ud * |w|)) := Real.sqrt_le_sqrt (by linarith only [hx_le, show 0 ≤ ud * |w| by positivity])
            _ = 2 * Real.sqrt (ud * |w|) := by rw [Real.sqrt_mul (by norm_num)]; norm_num
        have hdiff : |sf10E1 (x - ud * w) - sf10E1 x| ≤ 16 * Real.sqrt (ud * |w|) := by
          have htri := abs_sub (sf10E1 (x - ud * w)) (sf10E1 x)
          unfold sf10E1 at htri ⊢; linarith only [htri, h1, h2, h3, h4]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at hsq; linarith only [hsq]
    calc Iinner
        ≤ ∫ _x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd, (256 * ud * |w|) :=
          MeasureTheory.setIntegral_mono_on (sf10_fw_integrableOn hXd0 hud0 w)
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hpt
      _ = ((1 / 3 : ℝ) * Xd) * (256 * ud * |w|) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith only [hXd0])]; ring
  have hw_gt : Y / (3 * h) < |w| := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (a : ℝ) * Y < 3 * (a : ℝ) * h * |w| := by
      have hmul := mul_lt_mul_of_pos_right hw_large (show 0 < 3 * (d : ℝ) by positivity)
      have hlhs : (a : ℝ) * Y / (d : ℝ) / 3 * (3 * (d : ℝ)) = (a : ℝ) * Y := by field_simp [hd0.ne']
      have hrhs : (a : ℝ) * h / (d : ℝ) * |w| * (3 * (d : ℝ)) = 3 * (a : ℝ) * h * |w| := by field_simp [hd0.ne']
      linarith only [hmul, hlhs, hrhs]
    nlinarith only [h1, ha0]
  have h1w19 : |w| / (1 + |w|) ^ 22 ≤ (3 * h / Y) ^ 19 * (1 / (1 + |w|) ^ 2) := by
    have hge : Y / (3 * h) ≤ 1 + |w| := by linarith only [hw_gt]
    have hinv : 1 / (1 + |w|) ^ 19 ≤ (3 * h / Y) ^ 19 := by
      calc 1 / (1 + |w|) ^ 19 ≤ 1 / (Y / (3 * h)) ^ 19 :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ (by positivity) hge 19)
        _ = (3 * h / Y) ^ 19 := by rw [div_pow, one_div_div, div_pow]
    have hwle : |w| / (1 + |w|) ≤ 1 := div_le_one_of_le₀ (by linarith only [abs_nonneg w]) (by positivity)
    have hne : (1 : ℝ) + |w| ≠ 0 := by positivity
    calc |w| / (1 + |w|) ^ 22
        = (|w| / (1 + |w|)) * (1 / (1 + |w|) ^ 19) * (1 / (1 + |w|) ^ 2) := by field_simp [hne]
      _ ≤ 1 * (3 * h / Y) ^ 19 * (1 / (1 + |w|) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hwle hinv (by positivity) zero_le_one) (by positivity)
      _ = (3 * h / Y) ^ 19 * (1 / (1 + |w|) ^ 2) := by ring
  have hhy19 : ud * (3 * h / Y) ^ 19 ≤ (3 : ℝ) ^ 19 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2 := by
    have hd_le : (d : ℝ) ^ (-(1 : ℝ)) ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
    have ha_le : (a : ℝ) ≤ (a : ℝ) ^ (122 / 100 : ℝ) := by
      calc (a : ℝ) = (a : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (a : ℝ) ^ (122 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
    have hhy_cmp : h ^ 20 / Y ^ 19 ≤ h ^ 2 * Y ^ (-78 / 100 : ℝ) := by
      rw [show (-78 / 100 : ℝ) = -(78 / 100 : ℝ) by norm_num, Real.rpow_neg hY0.le, ← div_eq_mul_inv,
        div_le_div_iff₀ (pow_pos hY0 19) (by positivity)]
      have hY18 : h ^ (18 : ℝ) ≤ Y ^ (1822 / 100 : ℝ) := by
        calc h ^ (18 : ℝ) ≤ h ^ ((5 / 2 : ℝ) * (1822 / 100 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)
          _ = (h ^ (5 / 2 : ℝ)) ^ (1822 / 100 : ℝ) := Real.rpow_mul hh0.le _ _
          _ ≤ Y ^ (1822 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) hY (by norm_num)
      calc h ^ 20 * Y ^ (78 / 100 : ℝ)
          = (h ^ 2 * Y ^ (78 / 100 : ℝ)) * h ^ (18 : ℝ) := by
              rw [show (18 : ℝ) = ((18 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        _ ≤ (h ^ 2 * Y ^ (78 / 100 : ℝ)) * Y ^ (1822 / 100 : ℝ) := mul_le_mul_of_nonneg_left hY18 (by positivity)
        _ = h ^ 2 * Y ^ 19 := by
              rw [mul_assoc, ← Real.rpow_add hY0, show (78 / 100 : ℝ) + 1822 / 100 = ((19 : ℕ) : ℝ) by norm_num,
                Real.rpow_natCast]
    have hud_eq : ud * (3 * h / Y) ^ 19 = (3 : ℝ) ^ 19 * (d : ℝ) ^ (-(1 : ℝ)) * (a : ℝ) * (h ^ 20 / Y ^ 19) := by
      unfold ud; rw [Real.rpow_neg_one, div_pow, mul_pow]; ring
    rw [hud_eq]
    calc (3 : ℝ) ^ 19 * (d : ℝ) ^ (-(1 : ℝ)) * (a : ℝ) * (h ^ 20 / Y ^ 19)
        ≤ (3 : ℝ) ^ 19 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * (a : ℝ) ^ (122 / 100 : ℝ) *
            (h ^ 2 * Y ^ (-78 / 100 : ℝ)) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hd_le (by positivity)) ha_le ha0.le (by positivity))
            hhy_cmp (by positivity) (by positivity)
      _ = (3 : ℝ) ^ 19 * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((a : ℝ) ^ (122 / 100 : ℝ) * h ^ 2 * Y ^ (-78 / 100 : ℝ)) := by ring
      _ ≤ (3 : ℝ) ^ 19 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2 := mul_le_mul_of_nonneg_left hM2_sq (by positivity)
  have hI_div : (1 / Xd) * Iinner ≤ 256 * ud * |w| := by
    have h1 := mul_le_mul_of_nonneg_left hI_le (by positivity : 0 ≤ 1 / Xd)
    have h2 : (1 / Xd) * ((1 / 3 : ℝ) * Xd * (256 * ud * |w|)) = (256 / 3 : ℝ) * ud * |w| := by
      field_simp [hXd0.ne']
    rw [h2] at h1; linarith only [h1, show 0 ≤ ud * |w| by positivity]
  calc (1 : ℝ) / (1 + |w|) ^ 22 * ((1 / Xd) * Iinner)
      ≤ (1 : ℝ) / (1 + |w|) ^ 22 * (256 * ud * |w|) := mul_le_mul_of_nonneg_left hI_div (by positivity)
    _ = 256 * ud * (|w| / (1 + |w|) ^ 22) := by ring
    _ ≤ 256 * ud * ((3 * h / Y) ^ 19 * (1 / (1 + |w|) ^ 2)) := mul_le_mul_of_nonneg_left h1w19 (by positivity)
    _ = 256 * (ud * (3 * h / Y) ^ 19) * (1 / (1 + |w|) ^ 2) := by ring
    _ ≤ 256 * ((3 : ℝ) ^ 19 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2) * (1 / (1 + |w|) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhy19 (by norm_num)) (by positivity)
    _ ≤ (1000 * Csf ^ 2 + 20000 * (3 : ℝ) ^ 19) * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2 * (1 / (1 + |w|) ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hC : 256 * (3 : ℝ) ^ 19 ≤ 1000 * Csf ^ 2 + 20000 * (3 : ℝ) ^ 19 := by
          nlinarith only [sq_nonneg Csf, show (0 : ℝ) ≤ (3 : ℝ) ^ 19 by positivity]
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC
          (show 0 ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) by positivity)) (sq_nonneg M)
        linarith only [h1]

private lemma sf10_Vw_branchA_pt {Csf : ℝ} (hCsf : 0 < Csf)
    (hsf9 : ∀ Z u : ℝ, 2 ≤ Z → 0 < u → u ≤ Z →
      (∫ x in Set.Icc Z (2 * Z), (sf10E1 (x + u) - sf10E1 x) ^ 2) ≤
        Z * (Csf * (u ^ (1 / 4 : ℝ) + u / Z ^ (39 / 100 : ℝ))) ^ 2)
    {a d : ℕ} {h Y : ℝ} (ha : 1 ≤ a) (hd : 1 ≤ d) (hh : 4 ≤ h) (hY : h ^ (5 / 2 : ℝ) ≤ Y)
    (hXd6 : 6 ≤ (a : ℝ) * Y / (d : ℝ)) (w : ℝ) :
    let Xd : ℝ := (a : ℝ) * Y / (d : ℝ)
    let ud : ℝ := (a : ℝ) * h / (d : ℝ)
    let M : ℝ := ((a : ℝ) * h) ^ (1 / 4 : ℝ) + (a : ℝ) ^ (61 / 100 : ℝ) * h * Y ^ (-39 / 100 : ℝ)
    (1 : ℝ) / (1 + |w|) ^ 22 * ((1 / Xd) * ∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd,
      if x - ud * w < 0 then 0 else (sf10E1 (x - ud * w) - sf10E1 x) ^ 2) ≤
      (1000 * Csf ^ 2 + 20000 * (3 : ℝ) ^ 19) * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2 *
        (1 / (1 + |w|) ^ 2) := by
  by_cases hw_small : ((a : ℝ) * h / (d : ℝ)) * |w| ≤ ((a : ℝ) * Y / (d : ℝ)) / 3
  · exact sf10_Vw_branchA_small hCsf hsf9 ha hd hh hY hXd6 w hw_small
  · exact sf10_Vw_branchA_large ha hd hh hY hXd6 w (not_le.mp hw_small)

private lemma sf10_Vw_branchB_Idiv_small {Xd ud w : ℝ}
    (hXd0 : 0 < Xd) (hXd_hi : Xd < 6) (hud0 : 0 < ud) (huw1 : ud * |w| ≤ 1) :
    (1 / Xd) * (∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd,
      if x - ud * w < 0 then 0 else (sf10E1 (x - ud * w) - sf10E1 x) ^ 2) ≤
      1200 * (ud / Xd) * |w| := by
  let Iinner : ℝ := ∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd,
    if x - ud * w < 0 then 0 else (sf10E1 (x - ud * w) - sf10E1 x) ^ 2
  let ind : ℕ → ℝ → ℝ := fun n x =>
    (Set.Icc ((n : ℝ) - ud * |w|) ((n : ℝ) + ud * |w|)).indicator (fun _ => (16 : ℝ)) x
  let dom : ℝ → ℝ := fun x => ud * |w| + ∑ n ∈ Finset.range 8, ind n x
  have hind_int : ∀ n : ℕ, Integrable (ind n) := fun n =>
    (integrableOn_const (C := (16 : ℝ)) (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hdom_int : IntegrableOn dom (Set.Icc ((2 / 3 : ℝ) * Xd) Xd) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      (sf10_integrable_finset_sum (Finset.range 8) ind (fun n _ => (hind_int n).integrableOn))
  have hpt : ∀ x ∈ Set.Icc ((2 / 3 : ℝ) * Xd) Xd,
      (if x - ud * w < 0 then 0 else (sf10E1 (x - ud * w) - sf10E1 x) ^ 2) ≤ dom x := by
    intro x hx; split_ifs with hlt
    · have hsnn : 0 ≤ ∑ n ∈ Finset.range 8, ind n x :=
        Finset.sum_nonneg (fun _ _ => Set.indicator_nonneg (fun _ _ => by norm_num) _)
      unfold dom; linarith only [hsnn, show 0 ≤ ud * |w| by positivity]
    · push Not at hlt
      by_cases hfl : ⌊x - ud * w⌋₊ = ⌊x⌋₊
      · unfold sf10E1 sf4CenterSum
        rw [ite_eq_right (not_lt.mpr hlt), ite_eq_right (not_lt.mpr (by linarith only [hx.1, hXd0])), hfl]
        have heq : ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (sf4Mu n) ^ 2) - 6 / Real.pi ^ 2 * (x - ud * w)) -
            ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (sf4Mu n) ^ 2) - 6 / Real.pi ^ 2 * x) =
            (6 / Real.pi ^ 2) * (ud * w) := by ring
        rw [heq, mul_pow]
        have h6pi : (6 / Real.pi ^ 2) ^ 2 ≤ 1 := by
          have h1 : (6 : ℝ) / Real.pi ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith [Real.pi_gt_three]) (sq_nonneg _)
          nlinarith only [h1, show 0 ≤ (6 : ℝ) / Real.pi ^ 2 by positivity]
        have hsq : (ud * w) ^ 2 ≤ ud * |w| := by
          rw [show (ud * w) ^ 2 = (ud * |w|) ^ 2 by rw [mul_pow, mul_pow, sq_abs]]
          nlinarith only [huw1, show 0 ≤ ud * |w| by positivity]
        have hsnn : 0 ≤ ∑ n ∈ Finset.range 8, ind n x :=
          Finset.sum_nonneg (fun _ _ => Set.indicator_nonneg (fun _ _ => by norm_num) _)
        unfold dom; nlinarith only [h6pi, hsq, hsnn, sq_nonneg (ud * w)]
      · have hdiff_le4 : (sf10E1 (x - ud * w) - sf10E1 x) ^ 2 ≤ 16 := by
          have hsub := sf4CenterSum_sub_abs_le zero_le_one sf10_mu_sq_abs_le_one
            sf10_six_div_pi_sq_abs_le_one (s := x) (t := x - ud * w) (by linarith only [hx.1, hXd0]) hlt
          have hdiff : |(x - ud * w) - x| = ud * |w| := by
            rw [show (x - ud * w) - x = -(ud * w) by ring, abs_neg, abs_mul, abs_of_pos hud0]
          rw [hdiff] at hsub
          have h4 : |sf10E1 (x - ud * w) - sf10E1 x| ≤ 4 := by unfold sf10E1; linarith only [hsub, huw1]
          have hsq := pow_le_pow_left₀ (abs_nonneg _) h4 2
          rw [sq_abs] at hsq
          linarith only [hsq]
        have hex_n : ∃ n ∈ Finset.range 8, x ∈ Set.Icc ((n : ℝ) - ud * |w|) ((n : ℝ) + ud * |w|) := by
          have hx_le6 : x < 6 := by linarith only [hx.2, hXd_hi]
          have hxu_le7 : x - ud * w < 7 := by
            have : -(ud * w) ≤ ud * |w| := by have := neg_le_abs w; nlinarith only [this, hud0]
            linarith only [hx_le6, this, huw1]
          by_cases hlt_fl : ⌊x - ud * w⌋₊ < ⌊x⌋₊
          · refine ⟨⌊x⌋₊, Finset.mem_range.mpr ?_, ?_, ?_⟩
            · have : (⌊x⌋₊ : ℝ) < 6 := (Nat.floor_le (by linarith only [hx.1, hXd0])).trans_lt hx_le6
              exact_mod_cast (show (⌊x⌋₊ : ℝ) < 8 by linarith only [this])
            · have h1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith only [hx.1, hXd0])
              linarith only [h1, show 0 ≤ ud * |w| by positivity]
            · have h1 : x - ud * w < (⌊x⌋₊ : ℝ) := by
                have hle : ⌊x - ud * w⌋₊ + 1 ≤ ⌊x⌋₊ := hlt_fl
                have h2 : x - ud * w < (⌊x - ud * w⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
                have h3 : (⌊x - ud * w⌋₊ : ℝ) + 1 ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hle
                linarith only [h2, h3]
              have : ud * w ≤ ud * |w| := mul_le_mul_of_nonneg_left (le_abs_self w) hud0.le
              linarith only [h1, this]
          · have hgt_fl : ⌊x⌋₊ < ⌊x - ud * w⌋₊ := by omega
            refine ⟨⌊x - ud * w⌋₊, Finset.mem_range.mpr ?_, ?_, ?_⟩
            · have : (⌊x - ud * w⌋₊ : ℝ) < 7 := (Nat.floor_le hlt).trans_lt hxu_le7
              exact_mod_cast (show (⌊x - ud * w⌋₊ : ℝ) < 8 by linarith only [this])
            · have h1 : (⌊x - ud * w⌋₊ : ℝ) ≤ x - ud * w := Nat.floor_le hlt
              have : -(ud * w) ≤ ud * |w| := by have := neg_le_abs w; nlinarith only [this, hud0]
              linarith only [h1, this]
            · have h1 : x < (⌊x - ud * w⌋₊ : ℝ) := by
                have hle : ⌊x⌋₊ + 1 ≤ ⌊x - ud * w⌋₊ := hgt_fl
                have h2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
                have h3 : (⌊x⌋₊ : ℝ) + 1 ≤ (⌊x - ud * w⌋₊ : ℝ) := by exact_mod_cast hle
                linarith only [h2, h3]
              linarith only [h1, show 0 ≤ ud * |w| by positivity]
        obtain ⟨n₀, hn₀, hxn₀⟩ := hex_n
        have h16 : (16 : ℝ) ≤ ∑ n ∈ Finset.range 8, ind n x := by
          calc (16 : ℝ) = ind n₀ x := by unfold ind; rw [Set.indicator_of_mem hxn₀]
            _ ≤ _ := Finset.single_le_sum (f := fun n => ind n x) (fun _ _ => Set.indicator_nonneg (fun _ _ => by norm_num) _) hn₀
        unfold dom; linarith only [hdiff_le4, h16, show 0 ≤ ud * |w| by positivity]
  have hI_le : Iinner ≤ 260 * ud * |w| := by
    calc Iinner
        ≤ ∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd, dom x :=
          MeasureTheory.setIntegral_mono_on (sf10_fw_integrableOn hXd0 hud0 w) hdom_int measurableSet_Icc hpt
      _ = (∫ _x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd, ud * |w|) +
          ∑ n ∈ Finset.range 8, ∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd, ind n x := by
          unfold dom
          rw [MeasureTheory.integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne))
            (sf10_integrable_finset_sum (Finset.range 8) ind (fun n _ => (hind_int n).integrableOn)),
            sf10_integral_finset_sum (Finset.range 8) ind (fun n _ => (hind_int n).integrableOn)]
      _ ≤ (1 / 3 : ℝ) * Xd * (ud * |w|) + ∑ _n ∈ Finset.range 8, (32 * ud * |w|) := by
          refine add_le_add ?_ (Finset.sum_le_sum (fun n _ => ?_))
          · rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith only [hXd0])]; ring_nf; rfl
          · calc _ ≤ ∫ x : ℝ, ind n x :=
                  MeasureTheory.setIntegral_le_integral (hind_int n)
                    (Filter.Eventually.of_forall (fun _ => Set.indicator_nonneg (fun _ _ => by norm_num) _))
              _ = 32 * ud * |w| := by
                  unfold ind
                  rw [MeasureTheory.integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
                    Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [show 0 ≤ ud * |w| by positivity])]
                  ring
      _ ≤ 260 * ud * |w| := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          nlinarith only [hXd_hi, show 0 ≤ ud * |w| by positivity]
  calc (1 / Xd) * Iinner ≤ (1 / Xd) * (260 * ud * |w|) := mul_le_mul_of_nonneg_left hI_le (by positivity)
    _ = 260 * (ud / Xd) * |w| := by ring
    _ ≤ 1200 * (ud / Xd) * |w| := by nlinarith only [show 0 ≤ (ud / Xd) * |w| by positivity]

private lemma sf10_Vw_branchB_Idiv_large {Xd ud w : ℝ}
    (hXd0 : 0 < Xd) (hXd_hi : Xd < 6) (hud0 : 0 < ud) (huw1 : 1 < ud * |w|) :
    (1 / Xd) * (∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd,
      if x - ud * w < 0 then 0 else (sf10E1 (x - ud * w) - sf10E1 x) ^ 2) ≤
      1200 * (ud / Xd) * |w| := by
  let Iinner : ℝ := ∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd,
    if x - ud * w < 0 then 0 else (sf10E1 (x - ud * w) - sf10E1 x) ^ 2
  have hpt : ∀ x ∈ Set.Icc ((2 / 3 : ℝ) * Xd) Xd,
      (if x - ud * w < 0 then 0 else (sf10E1 (x - ud * w) - sf10E1 x) ^ 2) ≤ 576 * ud * |w| := by
    intro x hx; split_ifs with hlt
    · positivity
    · push Not at hlt
      have hx0 : 0 ≤ x := by linarith only [hx.1, hXd0]
      have hx_le : x ≤ 6 * (ud * |w|) := by nlinarith only [hx.2, hXd_hi, huw1]
      have hxu_le : x - ud * w ≤ 7 * (ud * |w|) := by
        have : -(ud * w) ≤ ud * |w| := by have := neg_le_abs w; nlinarith only [this, hud0]
        linarith only [hx_le, this]
      have h1 := sf10_sqfree_error_le_four_sqrt (x - ud * w) hlt
      have h2 := sf10_sqfree_error_le_four_sqrt x hx0
      have h3 : Real.sqrt (x - ud * w) ≤ 3 * Real.sqrt (ud * |w|) := by
        calc Real.sqrt (x - ud * w) ≤ Real.sqrt (9 * (ud * |w|)) := Real.sqrt_le_sqrt (by linarith only [hxu_le, huw1])
          _ = 3 * Real.sqrt (ud * |w|) := by rw [Real.sqrt_mul (by norm_num)]; norm_num
      have h4 : Real.sqrt x ≤ 3 * Real.sqrt (ud * |w|) := by
        calc Real.sqrt x ≤ Real.sqrt (9 * (ud * |w|)) := Real.sqrt_le_sqrt (by linarith only [hx_le, huw1])
          _ = 3 * Real.sqrt (ud * |w|) := by rw [Real.sqrt_mul (by norm_num)]; norm_num
      have hdiff : |sf10E1 (x - ud * w) - sf10E1 x| ≤ 24 * Real.sqrt (ud * |w|) := by
        have htri := abs_sub (sf10E1 (x - ud * w)) (sf10E1 x)
        unfold sf10E1 at htri ⊢; linarith only [htri, h1, h2, h3, h4]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at hsq; linarith only [hsq]
  have hI_le : Iinner ≤ (1 / 3 : ℝ) * Xd * (576 * ud * |w|) := by
    calc Iinner
        ≤ ∫ _x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd, (576 * ud * |w|) :=
          MeasureTheory.setIntegral_mono_on (sf10_fw_integrableOn hXd0 hud0 w)
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hpt
      _ = ((1 / 3 : ℝ) * Xd) * (576 * ud * |w|) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith only [hXd0])]; ring
  have h1 : (1 / Xd) * Iinner ≤ 192 * ud * |w| := by
    have h2 := mul_le_mul_of_nonneg_left hI_le (by positivity : 0 ≤ 1 / Xd)
    have h3 : (1 / Xd) * ((1 / 3 : ℝ) * Xd * (576 * ud * |w|)) = 192 * ud * |w| := by
      field_simp [hXd0.ne']; ring
    linarith only [h2, h3]
  have hud_le : ud ≤ 6 * (ud / Xd) := by
    calc ud = Xd * (ud / Xd) := by field_simp [hXd0.ne']
      _ ≤ 6 * (ud / Xd) := mul_le_mul_of_nonneg_right hXd_hi.le (by positivity)
  calc (1 / Xd) * Iinner ≤ 192 * ud * |w| := h1
    _ ≤ 192 * (6 * (ud / Xd)) * |w| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hud_le (by norm_num)) (abs_nonneg w)
    _ ≤ 1200 * (ud / Xd) * |w| := by nlinarith only [show 0 ≤ (ud / Xd) * |w| by positivity]

private lemma sf10_Vw_branchB_pt {a d : ℕ} {h Y : ℝ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hh : 4 ≤ h) (hY : h ^ (5 / 2 : ℝ) ≤ Y)
    (hXd_lo : (1 / 2 : ℝ) ≤ (a : ℝ) * Y / (d : ℝ)) (hXd_hi : (a : ℝ) * Y / (d : ℝ) < 6) (w : ℝ) :
    let Xd : ℝ := (a : ℝ) * Y / (d : ℝ)
    let ud : ℝ := (a : ℝ) * h / (d : ℝ)
    let M : ℝ := ((a : ℝ) * h) ^ (1 / 4 : ℝ) + (a : ℝ) ^ (61 / 100 : ℝ) * h * Y ^ (-39 / 100 : ℝ)
    (1 : ℝ) / (1 + |w|) ^ 22 * ((1 / Xd) * ∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd,
      if x - ud * w < 0 then 0 else (sf10E1 (x - ud * w) - sf10E1 x) ^ 2) ≤
      2400 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2 * (1 / (1 + |w|) ^ 2) := by
  intro Xd ud M
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hh0 : 0 < h := by linarith
  have hh1 : 1 ≤ h := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hh0 _) hY
  have hXd0 : 0 < Xd := by linarith
  have hud0 : 0 < ud := by unfold ud; positivity
  have hhY_le1 : h / Y ≤ 1 := by
    have hhY : h ≤ Y := by
      calc h = h ^ (1 : ℝ) := (Real.rpow_one h).symm
        _ ≤ h ^ (5 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)
        _ ≤ Y := hY
    exact (div_le_one hY0).mpr hhY
  have hM1_sq : ((a : ℝ) * h) ^ (1 / 2 : ℝ) ≤ M ^ 2 := by
    have h1 : ((a : ℝ) * h) ^ (1 / 4 : ℝ) ≤ M := by
      unfold M; linarith [show 0 ≤ (a : ℝ) ^ (61 / 100 : ℝ) * h * Y ^ (-39 / 100 : ℝ) by positivity]
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rwa [← Real.rpow_natCast (((a : ℝ) * h) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (by positivity),
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num] at hsq
  have hd_le_2aY : (d : ℝ) ≤ 2 * (a : ℝ) * Y := by
    rw [le_div_iff₀ hd0] at hXd_lo; linarith
  have hhy_le_M : h / Y ≤ 2 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2 := by
    have hd_half : (d : ℝ) ^ (1 / 2 : ℝ) ≤ (2 * (a : ℝ) * Y) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hd0.le hd_le_2aY (by norm_num)
    have hsqrt2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hprod : (d : ℝ) ^ (1 / 2 : ℝ) * (h / Y) ≤ 2 * ((a : ℝ) * h) ^ (1 / 2 : ℝ) := by
      calc (d : ℝ) ^ (1 / 2 : ℝ) * (h / Y)
          ≤ (2 * (a : ℝ) * Y) ^ (1 / 2 : ℝ) * (h / Y) := mul_le_mul_of_nonneg_right hd_half (by positivity)
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) * ((a : ℝ) * h) ^ (1 / 2 : ℝ) * (h / Y) ^ (1 / 2 : ℝ) := by
            rw [mul_assoc (2 : ℝ), Real.mul_rpow (by norm_num) (by positivity),
              Real.mul_rpow ha0.le hY0.le, Real.mul_rpow ha0.le hh0.le, Real.div_rpow hh0.le hY0.le]
            have hYeq : Y ^ (1 / 2 : ℝ) / Y = (Y ^ (1 / 2 : ℝ))⁻¹ := by
              rw [div_eq_iff hY0.ne', eq_comm, inv_mul_eq_iff_eq_mul₀ (Real.rpow_pos_of_pos hY0 _).ne',
                ← Real.rpow_add hY0, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
            have hheq : h = h ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hh0]; norm_num
            calc (2 : ℝ) ^ (1 / 2 : ℝ) * ((a : ℝ) ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ)) * (h / Y)
                = (2 : ℝ) ^ (1 / 2 : ℝ) * (a : ℝ) ^ (1 / 2 : ℝ) * h * (Y ^ (1 / 2 : ℝ) / Y) := by ring
              _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (a : ℝ) ^ (1 / 2 : ℝ) * (h ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ)) * (Y ^ (1 / 2 : ℝ))⁻¹ := by
                  rw [hYeq, ← hheq]
              _ = (2 : ℝ) ^ (1 / 2 : ℝ) * ((a : ℝ) ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ)) * (h ^ (1 / 2 : ℝ) / Y ^ (1 / 2 : ℝ)) := by
                  rw [div_eq_mul_inv]; ring
        _ ≤ 2 * ((a : ℝ) * h) ^ (1 / 2 : ℝ) * 1 := by
            have hhY12 : (h / Y) ^ (1 / 2 : ℝ) ≤ 1 := by
              calc (h / Y) ^ (1 / 2 : ℝ) ≤ (1 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hhY_le1 (by norm_num)
                _ = 1 := Real.one_rpow _
            exact mul_le_mul (mul_le_mul_of_nonneg_right hsqrt2 (by positivity)) hhY12 (by positivity) (by positivity)
        _ = 2 * ((a : ℝ) * h) ^ (1 / 2 : ℝ) := mul_one _
    calc h / Y = (d : ℝ) ^ (-(1 / 2 : ℝ)) * ((d : ℝ) ^ (1 / 2 : ℝ) * (h / Y)) := by
          rw [← mul_assoc, ← Real.rpow_add hd0]; norm_num
      _ ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * ((a : ℝ) * h) ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 2 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * ((a : ℝ) * h) ^ (1 / 2 : ℝ) := by ring
      _ ≤ 2 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2 := mul_le_mul_of_nonneg_left hM1_sq (by positivity)
  let Iinner : ℝ := ∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd,
    if x - ud * w < 0 then 0 else (sf10E1 (x - ud * w) - sf10E1 x) ^ 2
  have hud_div : ud / Xd = h / Y := by unfold ud Xd; field_simp [ha0.ne', hd0.ne', hY0.ne']
  have hI_div : (1 / Xd) * Iinner ≤ 1200 * (h / Y) * |w| := by
    rw [← hud_div]
    by_cases huw1 : ud * |w| ≤ 1
    · exact sf10_Vw_branchB_Idiv_small hXd0 hXd_hi hud0 huw1
    · exact sf10_Vw_branchB_Idiv_large hXd0 hXd_hi hud0 (not_le.mp huw1)
  have hw_dec : |w| / (1 + |w|) ^ 22 ≤ 1 / (1 + |w|) ^ 2 := by
    have hne : (1 : ℝ) + |w| ≠ 0 := by positivity
    have hle1 : |w| ≤ (1 + |w|) ^ 20 :=
      (show |w| ≤ 1 + |w| by linarith).trans (le_self_pow₀ (by linarith [abs_nonneg w]) (by norm_num))
    calc |w| / (1 + |w|) ^ 22 ≤ (1 + |w|) ^ 20 / (1 + |w|) ^ 22 := div_le_div_of_nonneg_right hle1 (by positivity)
      _ = 1 / (1 + |w|) ^ 2 := by field_simp [hne]
  calc (1 : ℝ) / (1 + |w|) ^ 22 * ((1 / Xd) * Iinner)
      ≤ (1 : ℝ) / (1 + |w|) ^ 22 * (1200 * (h / Y) * |w|) := mul_le_mul_of_nonneg_left hI_div (by positivity)
    _ = 1200 * (h / Y) * (|w| / (1 + |w|) ^ 22) := by ring
    _ ≤ 1200 * (2 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2) * (1 / (1 + |w|) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hhy_le_M (by norm_num)) hw_dec (by positivity) (by positivity)
    _ = 2400 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2 * (1 / (1 + |w|) ^ 2) := by ring

private lemma sf10_Vw_branchC_pt {a d : ℕ} {h Y : ℝ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hh : 4 ≤ h) (hY : h ^ (5 / 2 : ℝ) ≤ Y)
    (hXd_lt : (a : ℝ) * Y / (d : ℝ) < 1 / 2) (w : ℝ) :
    let Xd : ℝ := (a : ℝ) * Y / (d : ℝ)
    let ud : ℝ := (a : ℝ) * h / (d : ℝ)
    let M : ℝ := ((a : ℝ) * h) ^ (1 / 4 : ℝ) + (a : ℝ) ^ (61 / 100 : ℝ) * h * Y ^ (-39 / 100 : ℝ)
    (1 : ℝ) / (1 + |w|) ^ 22 * ((1 / Xd) * ∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd,
      if x - ud * w < 0 then 0 else (sf10E1 (x - ud * w) - sf10E1 x) ^ 2) ≤
      64 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2 * (1 / (1 + |w|) ^ 2) := by
  intro Xd ud M
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hh0 : 0 < h := by linarith
  have hh1 : 1 ≤ h := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hh0 _) hY
  have hXd0 : 0 < Xd := by unfold Xd; positivity
  have hud0 : 0 < ud := by unfold ud; positivity
  have hhY_le1 : h / Y ≤ 1 := by
    have hhY : h ≤ Y := by
      calc h = h ^ (1 : ℝ) := (Real.rpow_one h).symm
        _ ≤ h ^ (5 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)
        _ ≤ Y := hY
    exact (div_le_one hY0).mpr hhY
  have hM1_sq : ((a : ℝ) * h) ^ (1 / 2 : ℝ) ≤ M ^ 2 := by
    have h1 : ((a : ℝ) * h) ^ (1 / 4 : ℝ) ≤ M := by
      unfold M; linarith [show 0 ≤ (a : ℝ) ^ (61 / 100 : ℝ) * h * Y ^ (-39 / 100 : ℝ) by positivity]
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rwa [← Real.rpow_natCast (((a : ℝ) * h) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (by positivity),
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num] at hsq
  have hud_le1 : ud ≤ 1 := by
    have : ud = Xd * (h / Y) := by unfold ud Xd; field_simp [ha0.ne', hd0.ne', hY0.ne']
    nlinarith [hhY_le1]
  have hud_le_M : ud ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2 := by
    have h1 : ud ≤ ud ^ (1 / 2 : ℝ) := by
      calc ud = ud ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ud ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hud0 hud_le1 (by norm_num)
    have h2 : ud ^ (1 / 2 : ℝ) = (d : ℝ) ^ (-(1 / 2 : ℝ)) * ((a : ℝ) * h) ^ (1 / 2 : ℝ) := by
      unfold ud; rw [Real.div_rpow (by positivity) hd0.le, Real.rpow_neg hd0.le, div_eq_inv_mul]
    calc ud ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) * ((a : ℝ) * h) ^ (1 / 2 : ℝ) := h2 ▸ h1
      _ ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2 := mul_le_mul_of_nonneg_left hM1_sq (by positivity)
  have hpt : ∀ x ∈ Set.Icc ((2 / 3 : ℝ) * Xd) Xd,
      (if x - ud * w < 0 then 0 else (sf10E1 (x - ud * w) - sf10E1 x) ^ 2) ≤ 144 * ud * |w| := by
    intro x hx; split_ifs with hlt
    · positivity
    · push Not at hlt
      by_cases huw : ud * |w| < 1 / 2
      · have hx1 : x < 1 := by linarith [hx.2]
        have hxu1 : x - ud * w < 1 := by
          have : -(ud * w) ≤ ud * |w| := by have := neg_le_abs w; nlinarith
          linarith [hx.2]
        unfold sf10E1 sf4CenterSum
        rw [ite_eq_right (not_lt.mpr hlt), ite_eq_right (not_lt.mpr (by linarith [hx.1, hXd0])),
          Nat.floor_eq_zero.mpr hxu1, Nat.floor_eq_zero.mpr hx1]
        simp only [Finset.Ioc_eq_empty (by omega : ¬ 0 < 0), Finset.sum_empty, zero_sub]
        have heq : -(6 / Real.pi ^ 2 * (x - ud * w)) - -(6 / Real.pi ^ 2 * x) =
            (6 / Real.pi ^ 2) * (ud * w) := by ring
        rw [heq, mul_pow]
        have h6pi : (6 / Real.pi ^ 2) ^ 2 ≤ 1 := by
          have h1 : (6 : ℝ) / Real.pi ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith [Real.pi_gt_three]) (sq_nonneg _)
          nlinarith [show 0 ≤ (6 : ℝ) / Real.pi ^ 2 by positivity]
        have hsq : (ud * w) ^ 2 ≤ ud * |w| := by
          rw [show (ud * w) ^ 2 = (ud * |w|) ^ 2 by rw [mul_pow, mul_pow, sq_abs]]
          nlinarith [show 0 ≤ ud * |w| by positivity]
        nlinarith [sq_nonneg (ud * w), show 0 ≤ ud * |w| by positivity]
      · push Not at huw
        have hx_le : x ≤ ud * |w| := by linarith [hx.2]
        have hxu_le : x - ud * w ≤ 2 * (ud * |w|) := by
          have : -(ud * w) ≤ ud * |w| := by have := neg_le_abs w; nlinarith
          linarith [hx_le]
        have h1 := sf10_sqfree_error_le_four_sqrt (x - ud * w) hlt
        have h2 := sf10_sqfree_error_le_four_sqrt x (by linarith [hx.1, hXd0])
        have h3 : Real.sqrt (x - ud * w) ≤ 2 * Real.sqrt (ud * |w|) := by
          calc Real.sqrt (x - ud * w) ≤ Real.sqrt (4 * (ud * |w|)) := Real.sqrt_le_sqrt (by linarith)
            _ = 2 * Real.sqrt (ud * |w|) := by rw [Real.sqrt_mul (by norm_num)]; norm_num
        have h4 : Real.sqrt x ≤ Real.sqrt (ud * |w|) := Real.sqrt_le_sqrt hx_le
        have hdiff : |sf10E1 (x - ud * w) - sf10E1 x| ≤ 12 * Real.sqrt (ud * |w|) := by
          have htri := abs_sub (sf10E1 (x - ud * w)) (sf10E1 x)
          unfold sf10E1 at htri ⊢; linarith
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at hsq; linarith
  have hI_le : (∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd,
      if x - ud * w < 0 then 0 else (sf10E1 (x - ud * w) - sf10E1 x) ^ 2) ≤ (1 / 3 : ℝ) * Xd * (144 * ud * |w|) := by
    calc _ ≤ ∫ _x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd, (144 * ud * |w|) :=
          MeasureTheory.setIntegral_mono_on (sf10_fw_integrableOn hXd0 hud0 w)
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hpt
      _ = ((1 / 3 : ℝ) * Xd) * (144 * ud * |w|) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hI_div : (1 / Xd) * (∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd,
      if x - ud * w < 0 then 0 else (sf10E1 (x - ud * w) - sf10E1 x) ^ 2) ≤ 64 * ud * |w| := by
    have h1 := mul_le_mul_of_nonneg_left hI_le (by positivity : 0 ≤ 1 / Xd)
    have h2 : (1 / Xd) * ((1 / 3 : ℝ) * Xd * (144 * ud * |w|)) = 48 * ud * |w| := by
      field_simp [hXd0.ne']; ring
    linarith [show 0 ≤ ud * |w| by positivity]
  have hw_dec : |w| / (1 + |w|) ^ 22 ≤ 1 / (1 + |w|) ^ 2 := by
    have hne : (1 : ℝ) + |w| ≠ 0 := by positivity
    have hle1 : |w| ≤ (1 + |w|) ^ 20 :=
      (show |w| ≤ 1 + |w| by linarith).trans (le_self_pow₀ (by linarith [abs_nonneg w]) (by norm_num))
    calc |w| / (1 + |w|) ^ 22 ≤ (1 + |w|) ^ 20 / (1 + |w|) ^ 22 := div_le_div_of_nonneg_right hle1 (by positivity)
      _ = 1 / (1 + |w|) ^ 2 := by field_simp [hne]
  calc (1 : ℝ) / (1 + |w|) ^ 22 * ((1 / Xd) * _)
      ≤ (1 : ℝ) / (1 + |w|) ^ 22 * (64 * ud * |w|) := mul_le_mul_of_nonneg_left hI_div (by positivity)
    _ = 64 * ud * (|w| / (1 + |w|) ^ 22) := by ring
    _ ≤ 64 * ((d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2) * (1 / (1 + |w|) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hud_le_M (by norm_num)) hw_dec (by positivity) (by positivity)
    _ = 64 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2 * (1 / (1 + |w|) ^ 2) := by ring

lemma sf10_Vw_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (a d : ℕ) (h Y : ℝ), 1 ≤ a → 1 ≤ d → 4 ≤ h → h ^ (5 / 2 : ℝ) ≤ Y →
      let Xd : ℝ := (a : ℝ) * Y / (d : ℝ)
      let ud : ℝ := (a : ℝ) * h / (d : ℝ)
      let M : ℝ := ((a : ℝ) * h) ^ (1 / 4 : ℝ) + (a : ℝ) ^ (61 / 100 : ℝ) * h * Y ^ (-39 / 100 : ℝ)
      (1 / Xd) * (∫ w : ℝ, (1 : ℝ) / (1 + |w|) ^ 22 *
        ∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd,
          if x - ud * w < 0 then 0 else (sf10E1 (x - ud * w) - sf10E1 x) ^ 2) ≤
        C * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2 := by
  obtain ⟨Csf, hCsf, hsf9⟩ := sf10_SF9_sqfree
  let K0 : ℝ := 1000 * Csf ^ 2 + 20000 * (3 : ℝ) ^ 19
  refine ⟨Real.pi * K0, by unfold K0; positivity, ?_⟩
  intro a d h Y ha hd hh hY Xd ud M
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hh0 : 0 < h := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hh0 _) hY
  have hXd0 : 0 < Xd := by unfold Xd; positivity
  have hud0 : 0 < ud := by unfold ud; positivity
  let Iinner : ℝ → ℝ := fun w =>
    ∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd,
      if x - ud * w < 0 then 0 else (sf10E1 (x - ud * w) - sf10E1 x) ^ 2
  have hInt_all : Integrable (fun w : ℝ => (1 : ℝ) / (1 + |w|) ^ 22 * Iinner w) := by
    let Gx : ℝ × ℝ → ℝ := fun p =>
      (1 : ℝ) / (1 + |p.2|) ^ 22 *
        (if p.1 - ud * p.2 < 0 then 0 else (sf10E1 (p.1 - ud * p.2) - sf10E1 p.1) ^ 2)
    have hGx_meas : Measurable Gx := by
      have habs_m : Measurable (fun w : ℝ => |w|) := continuous_abs.measurable
      unfold Gx sf10E1
      refine (measurable_const.div ((measurable_const.add (habs_m.comp measurable_snd)).pow_const 22)).mul ?_
      refine Measurable.ite
        (measurableSet_lt (measurable_fst.sub (measurable_const.mul measurable_snd)) measurable_const)
        measurable_const ?_
      exact (((sf4CenterSum_measurable _ _).comp (measurable_fst.sub (measurable_const.mul measurable_snd))).sub
        ((sf4CenterSum_measurable _ _).comp measurable_fst)).pow_const 2
    have hdom_prod : Integrable (fun p : ℝ × ℝ => (2 * (ud + 1)) ^ 2 * (1 / (1 + |p.2|) ^ 20))
        ((volume.restrict (Set.Icc ((2 / 3 : ℝ) * Xd) Xd)).prod volume) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).mul_prod
        (sf4_integral_inv_one_add_abs_pow (m := 20) (by norm_num)).1
    have hGx_int : Integrable Gx ((volume.restrict (Set.Icc ((2 / 3 : ℝ) * Xd) Xd)).prod volume) := by
      refine hdom_prod.mono' hGx_meas.aestronglyMeasurable ?_
      have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Icc ((2 / 3 : ℝ) * Xd) Xd)).prod volume),
          p ∈ Set.Icc ((2 / 3 : ℝ) * Xd) Xd ×ˢ (Set.univ : Set ℝ) :=
        (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod MeasurableSet.univ)).mpr
          ((ae_restrict_mem measurableSet_Icc).mono (fun x hx => Filter.Eventually.of_forall (fun w => ⟨hx, trivial⟩)))
      filter_upwards [hae] with p hp
      unfold Gx sf10E1
      rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
      split_ifs with hlt
      · rw [mul_zero]; positivity
      · push Not at hlt
        have hsub := sf4CenterSum_sub_abs_le zero_le_one sf10_mu_sq_abs_le_one sf10_six_div_pi_sq_abs_le_one
          (s := p.1) (t := p.1 - ud * p.2) (by linarith [hp.1.1, hXd0]) hlt
        have hdiff : |(p.1 - ud * p.2) - p.1| = ud * |p.2| := by
          rw [show (p.1 - ud * p.2) - p.1 = -(ud * p.2) by ring, abs_neg, abs_mul, abs_of_pos hud0]
        rw [hdiff] at hsub
        have h1 : 2 * 1 * (ud * |p.2| + 1) ≤ (2 * (ud + 1)) * (1 + |p.2|) := by nlinarith [abs_nonneg p.2]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (hsub.trans h1) 2
        rw [sq_abs, mul_pow] at hsq
        have hne : (1 : ℝ) + |p.2| ≠ 0 := by positivity
        calc (1 : ℝ) / (1 + |p.2|) ^ 22 * _
            ≤ (1 : ℝ) / (1 + |p.2|) ^ 22 * ((2 * (ud + 1)) ^ 2 * (1 + |p.2|) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (2 * (ud + 1)) ^ 2 * (1 / (1 + |p.2|) ^ 20) := by field_simp [hne]
    refine hGx_int.integral_prod_right.congr (Filter.Eventually.of_forall (fun w => ?_))
    dsimp only [Gx, Iinner]; rw [integral_const_mul]
  have hpt : ∀ w : ℝ, (1 / Xd) * ((1 : ℝ) / (1 + |w|) ^ 22 * Iinner w) ≤
      (K0 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2) * (1 / (1 + |w|) ^ 2) := by
    intro w
    have hcomm : (1 / Xd) * ((1 : ℝ) / (1 + |w|) ^ 22 * Iinner w) =
        (1 : ℝ) / (1 + |w|) ^ 22 * ((1 / Xd) * Iinner w) := by ring
    rw [hcomm]
    by_cases hXd6 : 6 ≤ Xd
    · exact sf10_Vw_branchA_pt hCsf hsf9 ha hd hh hY hXd6 w
    · push Not at hXd6
      by_cases hXd_half : (1 / 2 : ℝ) ≤ Xd
      · refine (sf10_Vw_branchB_pt ha hd hh hY hXd_half hXd6 w).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hC : (2400 : ℝ) ≤ K0 := by unfold K0; nlinarith only [sq_nonneg Csf]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (sq_nonneg M)
      · push Not at hXd_half
        refine (sf10_Vw_branchC_pt ha hd hh hY hXd_half w).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hC : (64 : ℝ) ≤ K0 := by unfold K0; nlinarith only [sq_nonneg Csf]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (sq_nonneg M)
  rw [← integral_const_mul]
  have hdom := (sf4_integral_inv_one_add_abs_pow (m := 2) le_rfl).1.const_mul (K0 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2)
  calc (∫ w : ℝ, (1 / Xd) * ((1 : ℝ) / (1 + |w|) ^ 22 * Iinner w))
      ≤ ∫ w : ℝ, (K0 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2) * ((1 : ℝ) / (1 + |w|) ^ 2) :=
        MeasureTheory.integral_mono (hInt_all.const_mul (1 / Xd)) hdom hpt
    _ = (K0 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2) * ∫ w : ℝ, (1 : ℝ) / (1 + |w|) ^ 2 := integral_const_mul _ _
    _ ≤ (K0 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2) * Real.pi :=
        mul_le_mul_of_nonneg_left (sf4_integral_inv_one_add_abs_pow (m := 2) le_rfl).2 (by unfold K0; positivity)
    _ = Real.pi * K0 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2 := by ring


end

end Conjectures.TriangleLogSaving.SF10V2Aux
