import Conjectures.Erdos.P334.MassProduct
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Marks

/- Uses Common.exists_rpow_le_exp_rpow and the admissible family results in
   KcTargetThm26BilinearV2.Minor.Red.Marks. The size estimate follows
   AY_mem_facts of Minor.Red.Facts, applied before any range restriction. -/

noncomputable section
open Finset Filter KcThm26 KcThm26.MinRed KcSieveInterior
open scoped Classical

namespace PD334

private lemma mark_arithmetic {N k a : ℕ} {lam : ℕ → ℝ} {B₀ : ℝ}
    (hN : 3 ≤ N) (hB : 0 < B₀) (hF : Family N k lam B₀ (1 / 4))
    (ha : InA N k lam a) :
    0 < a ∧ a.Coprime N ∧
      (a : ℝ) ≤ Real.exp (2 * (k : ℝ) * Real.log (N : ℝ) ^ (1 / 4 : ℝ)) := by
  obtain ⟨f, hf, rfl⟩ := (inA_iff_prod
    (fun _ _ hij => markSet_disjoint hF hB hN hij) a).mp ha
  refine ⟨Finset.prod_pos (fun i _ => (mem_markSet.mp (hf i)).2.1.pos),
    Nat.coprime_prod_left_iff.mpr (fun i _ => ?_), ?_⟩
  · obtain ⟨_, hp, hnd, _⟩ := mem_markSet.mp (hf i)
    exact hp.coprime_iff_not_dvd.mpr hnd
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ _i : Fin k, Real.exp (2 * Real.log (N : ℝ) ^ (1 / 4 : ℝ)) := by
      refine prod_le_prod_nonneg (fun _ _ => Nat.cast_nonneg _) (fun i _ => ?_)
      have hl := lam_mono hF hB hN (i.val + 1) k (by omega) (by omega) le_rfl
      exact (mem_markSet.mp (hf i)).2.2.2.2.trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hl.trans hF.2.1) (by norm_num)))
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
      congr 1
      ring

private lemma mark_mass {N k : ℕ} {lam : ℕ → ℝ} {B₀ : ℝ}
    (hN : 4 ≤ N) (hB : 2 ≤ B₀) (hF : Family N k lam B₀ (1 / 4))
    (hL : Real.exp 20 ≤ Real.log (N : ℝ))
    (hsize : Real.exp (2 * (k : ℝ) * Real.log (N : ℝ) ^ (1 / 4 : ℝ)) ≤ (N : ℝ)) :
    (1 / 30 : ℝ) ^ k ≤ mass ((Icc 1 N).filter (InA N k lam)) := by
  have hB' : 0 < B₀ := by linarith
  have hN' : 3 ≤ N := by omega
  have hd : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j) :=
    fun _ _ hij => markSet_disjoint hF hB' hN' hij
  obtain ⟨hfirst, hlast, hsub⟩ := family_large hF hB (by norm_num) hL
  have hv := (Vi_bounds hF hB' hN hfirst hlast hsub).2.1
  refine hv.trans (prod_mass_le_mass (markSet N k lam) _
    (fun _ _ hp => (mem_markSet.mp hp).2.1) hd ?_)
  intro f hf
  have ha := (inA_iff_prod hd (∏ i, f i)).mpr ⟨f, hf, rfl⟩
  obtain ⟨hpos, _, hbound⟩ := mark_arithmetic hN' hB' hF ha
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, Nat.cast_le.mp (hbound.trans hsize)⟩, ha⟩

private lemma mark_family (k : ℕ) {B₀ : ℝ} (hB : 0 < B₀) :
    ∀ᶠ N : ℕ in atTop, ∃ lam : ℕ → ℝ, Family N (k + 1) lam B₀ (1 / 4) := by
  let C := B₀ * (7 : ℝ) ^ k
  obtain ⟨L₀, hL₀, hbound⟩ := exists_rpow_le_exp_rpow
    (α := (1 / 4 : ℝ)) (P := C) (by norm_num) (by unfold C; positivity)
  have hlim : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_ge_atTop L₀] with N hL
  have hpos : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le (hL₀.trans hL)
  refine ⟨fun i => B₀ * (7 : ℝ) ^ (i - 1) * Real.log (Real.log (N : ℝ)), ?_, ?_, ?_⟩
  · simp
  · have hb := hbound _ hL
    rw [Real.rpow_def_of_pos hpos C, Real.exp_le_exp, mul_comm _ C] at hb
    exact hb
  · intro i hi _
    have hi' : i + 1 - 1 = (i - 1) + 1 := by omega
    dsimp only
    rw [hi', pow_succ]
    exact le_of_eq (by ring)

private lemma mark_size (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      Real.exp (2 * (k : ℝ) * Real.log (N : ℝ) ^ (1 / 4 : ℝ)) ≤ zz (3 / 4) N ∧
      zz (3 / 4) N ≤ (N : ℝ) ∧ zz (3 / 4) N ≤ (N : ℝ) ^ δ := by
  have hlim : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow {a : ℝ} (ha : 0 < a) :
      Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp hlim
  filter_upwards [eventually_ge_atTop 1, hlim.eventually_ge_atTop 1,
    (hpow (a := 1 / 2) (by norm_num)).eventually_ge_atTop (2 * (k : ℝ)),
    (hpow (a := 1 / 4) (by norm_num)).eventually_ge_atTop (1 / δ)] with N hN hL hkL hd
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hl : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le hL
  unfold zz KcSieveParameters.cutoff
  refine ⟨Real.exp_le_exp.mpr ?_, ?_, ?_⟩
  · calc
      _ ≤ Real.log (N : ℝ) ^ (1 / 2 : ℝ) * Real.log (N : ℝ) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hkL (by positivity)
      _ = _ := by rw [← Real.rpow_add hl]; norm_num
  · exact (Real.exp_le_exp.mpr (Real.rpow_le_self_of_one_le hL (by norm_num))).trans_eq
      (Real.exp_log hn)
  · rw [Real.rpow_def_of_pos hn δ, Real.exp_le_exp]
    have hu := (div_le_iff₀ hδ).mp hd
    calc
      _ ≤ Real.log (N : ℝ) ^ (3 / 4 : ℝ) * (Real.log (N : ℝ) ^ (1 / 4 : ℝ) * δ) :=
        le_mul_of_one_le_right (by positivity) hu
      _ = _ := by rw [← mul_assoc, ← Real.rpow_add hl]; norm_num

/-- Choose all marking scales after the constants have been fixed. -/
theorem eventually_marks {k : ℕ} {B₀ δ : ℝ}
    (hk : 1 ≤ k) (hB : 2 ≤ B₀) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∃ lam : ℕ → ℝ,
      Family N k lam B₀ (1 / 4) ∧
      (∀ a ∈ (Icc 1 N).filter (InA N k lam),
        0 < a ∧ a.Coprime N ∧ (a : ℝ) ≤ zz (3 / 4) N ∧ (a : ℝ) ≤ (N : ℝ) ^ δ) ∧
      (1 / 30 : ℝ) ^ k ≤ mass ((Icc 1 N).filter (InA N k lam)) := by
  have hB' : 0 < B₀ := by linarith
  have hlim : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have families := mark_family (k - 1) hB'
  rw [Nat.sub_add_cancel hk] at families
  filter_upwards [eventually_ge_atTop 4, hlim.eventually_ge_atTop (Real.exp 20),
    families, mark_size k hδ] with N hN hL hfamily hsize
  obtain ⟨lam, hF⟩ := hfamily
  obtain ⟨hz, hzn, hzd⟩ := hsize
  refine ⟨lam, hF, ?_, mark_mass hN hB hF hL (hz.trans hzn)⟩
  intro a ha
  obtain ⟨hpos, hcop, hu⟩ := mark_arithmetic (by omega) hB' hF (mem_filter.mp ha).2
  exact ⟨hpos, hcop, hu.trans hz, (hu.trans hz).trans hzd⟩

end PD334
