import Conjectures.TriangleLogSaving.Fb13.FBArc

-- Extends our PF17 MajorArcs comparison to a moving lower cutoff.
noncomputable section
namespace FB
open Filter PF
open scoped Classical

private lemma compare_endpoint {A B x y p F X L : ℝ}
    (hp : 0 ≤ p) (hF : 1 ≤ F) (hL : 0 < L) (hx : x ≤ X)
    (hxy : p * y ≤ x) (hrem : x ≤ p * y + p) (hpX : p ≤ X / L)
    (hA : |A - x/F| ≤ x/L) (hB : |B - y/F| ≤ y/L) :
    |A - p * B| ≤ 3 * (X / L) := by
  have ha := abs_le.mp (hA.trans (div_le_div_of_nonneg_right hx hL.le))
  have hb : |p * (B - y/F)| ≤ X/L := by
    rw [abs_mul, abs_of_nonneg hp]
    calc
      _ ≤ p * (y / L) := mul_le_mul_of_nonneg_left hB hp
      _ = p * y / L := (mul_div_assoc _ _ _).symm
      _ ≤ X/L := div_le_div_of_nonneg_right (hxy.trans hx) hL.le
  have hmain : 0 ≤ x/F - p * (y/F) ∧ x/F - p * (y/F) ≤ X/L := by
    rw [← mul_div_assoc, ← sub_div]
    have hn := sub_nonneg.mpr hxy
    exact ⟨div_nonneg hn (zero_le_one.trans hF),
      (div_le_self hn hF).trans ((sub_le_iff_le_add'.mpr hrem).trans hpX)⟩
  have hb' := abs_le.mp hb
  apply abs_le.mpr
  constructor <;> linarith only [ha.1, ha.2, hb'.1, hb'.2, hmain.1, hmain.2]

private lemma compare_difference {A B C D p S T : ℝ} (hp : 0 < p) (hst : 6 * S ≤ T)
    (ht : |A - p*C| ≤ 3 * S) (hb : |B - p*D| ≤ 3 * S) :
    |(1/p) * (A - B) - (C - D)| ≤ (1/p) * T := by
  have h : |(A - B) - p * (C - D)| ≤ T := by
    have h₁ := abs_le.mp ht
    have h₂ := abs_le.mp hb
    apply abs_le.mpr
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, hst]
  have he : (1/p) * (A - B) - (C - D) = (1/p) * ((A - B) - p * (C - D)) := by
    rw [mul_sub (1/p) (A-B) (p*(C-D)), ← mul_assoc (1/p) p,
      one_div, inv_mul_cancel₀ hp.ne', one_mul]
  rw [he, abs_mul, abs_of_nonneg (show 0 ≤ 1/p by positivity)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

private lemma compare_moving (K D : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ (C p t q r s : ℕ),
    cut X ≤ C → 0 < p → p * C ≤ t → t ≤ X → 1 ≤ q → (q:ℝ) ≤ (Real.log X)^K →
    Nat.Coprime r q → Nat.Coprime s q →
    |(1/(p:ℝ)) * (θap t q r - θap (p * C - 1) q r) -
      (θap (t/p) q s - θap (C - 1) q s)| ≤ (1/(p:ℝ)) * save X D := by
  have htend : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [arc_sw K (D+1), log_pow_lt_cut (D+1),
    htend.eventually (eventually_ge_atTop 6)] with X hsw hcut hl
  intro C p t q r s hCX hp hpt htX hq hqK hr hs
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hφ : (1:ℝ) ≤ q.totient := by
    exact_mod_cast Nat.totient_pos.mpr hq
  have hlog : 0 < Real.log X := by linarith only [hl]
  have hpow := pow_pos hlog (D+1)
  have hpc : C ≤ p * C := Nat.le_mul_of_pos_left _ hp
  have hpres : (p:ℝ) ≤ (X:ℝ)/(Real.log X)^(D+1) := by
    apply (le_div_iff₀ hpow).mpr
    have hpower : (Real.log X)^(D+1) ≤ (C:ℝ) := hcut.le.trans (Nat.cast_le.mpr hCX)
    exact (mul_le_mul_of_nonneg_left hpower hp'.le).trans (by exact_mod_cast hpt.trans htX)
  have hpair (x y : ℕ) (hx : cut X - 1 ≤ x) (hy : cut X - 1 ≤ y)
      (hxX : x ≤ X) (hxy : p*y ≤ x) (hrem : x ≤ p*y+p) :
      |θap x q r - (p:ℝ) * θap y q s| ≤ 3 * save X (D+1) := by
    have hyX := (Nat.le_mul_of_pos_left y hp).trans (hxy.trans hxX)
    exact compare_endpoint hp'.le hφ hpow (by exact_mod_cast hxX)
      (by exact_mod_cast hxy) (by exact_mod_cast hrem) hpres
      (hsw x q r hx hxX hq hqK hr) (hsw y q s hy hyX hq hqK hs)
  have hst : 6 * save X (D+1) ≤ save X D := by
    unfold save
    rw [pow_succ, ← div_div, ← mul_div_assoc]
    apply (div_le_iff₀ hlog).mpr
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  apply compare_difference hp' hst
  · have hty : C ≤ t/p :=
      (Nat.le_div_iff_mul_le hp).mpr ((Nat.mul_comm _ _).le.trans hpt)
    have hmod := Nat.mod_add_div t p
    have hmod' := Nat.mod_lt t hp
    exact hpair t (t/p) (by omega) (by omega) htX (by omega) (by omega)
  · have hc := cut_pos X
    have he : p * (C - 1) + p = p * C := by
      rw [← Nat.mul_succ, show (C - 1).succ = C by omega]
    exact hpair (p * C - 1) (C - 1) (by omega) (by omega)
      (by omega) (by omega) (by omega)

private lemma outer_sum_bound {X D : ℕ} (hl : 0 < Real.log X)
    (hc : coeffB X X ≤ (Real.log X)^2) {S : Finset ℕ} (hS : S ⊆ outer X) (f : ℕ → ℝ)
    (hf : ∀ p ∈ S, |f p| ≤ (1/(p:ℝ)) * save X (D+2)) :
    |∑ p ∈ S, f p| ≤ save X D := by
  have he : (∑ p ∈ outer X, 1/(p:ℝ)) = coeffB X X := by
    unfold coeffB
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpc := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    exact (ite_eq_left ((Nat.le_div_iff_mul_le (cut_pos X)).mp hpc)).symm
  calc
    _ ≤ ∑ p ∈ S, |f p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, 1 / (p:ℝ) * save X (D+2) := Finset.sum_le_sum hf
    _ ≤ ∑ p ∈ outer X, 1 / (p:ℝ) * save X (D+2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS fun p _ _ => by unfold save; positivity
    _ = coeffB X X * save X (D+2) := by rw [← Finset.sum_mul, he]
    _ ≤ (Real.log X)^2 * save X (D+2) :=
      mul_le_mul_of_nonneg_right hc (by unfold save; positivity)
    _ = _ := by
      unfold save
      rw [pow_add]
      field_simp

private lemma moving_residue (K D : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ C : ℕ, usable X C → ∀ q r b : ℕ,
      1 ≤ q → (q:ℝ) ≤ (Real.log X)^K → b ≤ X →
      |∑ x ∈ Finset.Ioc 0 b, if x ≡ r [MOD q] then num (source C) x else 0| ≤ save X D := by
  filter_upwards [eventually_gt_atTop 1, log_pow_lt_cut K, coeff_bound,
    compare_moving K (D+2)] with X hX hcut hc hcmp
  intro C hu q r b hq hL hb
  have hlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  have hqX : q < cut X := by exact_mod_cast hL.trans_lt hcut
  have hCX : cut X ≤ cut (source C) := by
    rw [source_cut ((cut_pos X).trans_le hu.1)]
    exact hu.1
  have hqC := hqX.trans_le hCX
  by_cases hr : Nat.Coprime r q
  · obtain ⟨s, hs, he⟩ := num_remainder (t := b) hq hqC hr
    rw [he, ← Finset.sum_filter]
    refine outer_sum_bound hlog (hc X) ?_ _ ?_
    · intro p hp
      obtain ⟨hpo, ht⟩ := Finset.mem_filter.mp hp
      obtain ⟨hi, hprime⟩ := Finset.mem_filter.mp hpo
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hCX.trans (Finset.mem_Icc.mp hi).1, ?_⟩, hprime⟩
      exact (Nat.le_div_iff_mul_le (cut_pos X)).mpr
        ((Nat.mul_le_mul_left p hCX).trans (ht.trans hb))
    · intro p hp
      obtain ⟨hpo, ht⟩ := Finset.mem_filter.mp hp
      exact hcmp _ p b q r (s p) hCX (Finset.mem_filter.mp hpo).2.pos ht hb hq hL hr (hs p hpo)
  · rw [num_nonunit hq hqC hr, abs_zero]
    unfold save
    positivity

private theorem major_phase_norm (δ : ℝ) (x : ℕ) : ‖phase δ x‖ = 1 := by
  simp [phase, Complex.norm_exp]

private theorem major_phase_step (δ : ℝ) (x : ℕ) :
    ‖phase δ (x+1) - phase δ x‖ ≤ 8 * |δ| := by
  have h : phase δ (x+1) = phase δ x * Complex.exp (Complex.I * ↑(2*Real.pi*δ)) := by
    rw [phase, phase, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h, ← mul_sub_one, norm_mul, major_phase_norm, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

private theorem major_variation {a b X K : ℕ} (hb : b ≤ X) {δ : ℝ}
    (hδ : |δ| * X ≤ 2*(Real.log X)^K) :
    (∑ x ∈ Finset.Ico a b, ‖phase δ (x+1) - phase δ x‖) ≤ 16*(Real.log X)^K := by
  calc
    _ ≤ ∑ _x ∈ Finset.Ico a b, 8 * |δ| :=
      Finset.sum_le_sum fun x _ => major_phase_step δ x
    _ ≤ (X:ℝ) * (8 * |δ|) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.sub_le _ _).trans hb))
        (by positivity)
    _ ≤ _ := by linarith only [hδ]

private theorem major_interval {a b X : ℕ} {β B : ℝ} {f : ℕ → ℝ}
    (ha : a ≤ b) (hb : b ≤ X)
    (h : ∀ t ≤ X, ‖arcSum β f 0 t‖ ≤ B) :
    ‖arcSum β f a b‖ ≤ B+B := by
  have he : arcSum β f a b = arcSum β f 0 b - arcSum β f 0 a := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact Finset.sum_Ioc_consecutive _ (Nat.zero_le a) ha
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add (h _ hb) (h _ (ha.trans hb)))

private theorem major_budget {X K D : ℕ} (hL : 34 ≤ Real.log X) :
    ((Real.log X)^K * save X (D+K+K+1) + (Real.log X)^K * save X (D+K+K+1)) *
      (1 + 16*(Real.log X)^K) ≤ save X D := by
  have hl : 0 < Real.log X := by linarith
  have h₁ := one_le_pow₀ (by linarith : 1 ≤ Real.log X) (n := K)
  have hs : 0 ≤ save X (D+K+K+1) := by unfold save; positivity
  calc
    _ ≤ ((Real.log X)^K * save X (D+K+K+1) + (Real.log X)^K * save X (D+K+K+1)) *
        (17*(Real.log X)^K) :=
      mul_le_mul_of_nonneg_left (by linarith only [h₁]) (by positivity)
    _ = 34 * ((Real.log X)^K * (Real.log X)^K * save X (D+K+K+1)) := by ring
    _ ≤ Real.log X * ((Real.log X)^K * (Real.log X)^K * save X (D+K+K+1)) :=
      mul_le_mul_of_nonneg_right hL (by positivity)
    _ = _ := by
      simp only [save, pow_add, pow_one]
      field_simp

private theorem major_local {X K D : ℕ} {f : ℕ → ℝ} (hL : 34 ≤ Real.log X)
    (hr : ∀ q r b : ℕ, 1 ≤ q → (q:ℝ) ≤ (Real.log X)^K → b ≤ X →
      |∑ x ∈ Finset.Ioc 0 b, if x ≡ r [MOD q] then f x else 0| ≤ save X (D+K+K+1))
    (α : ℝ) (hα : major X K α) (a b : ℕ) (hab : span X a b) :
    ‖arcSum α f a b‖ ≤ save X D := by
  obtain ⟨q,c,hq,hqK,hδ⟩ := hα
  let β := (c:ℝ)/q
  have hl : 0 < Real.log X := by linarith
  have hp (t : ℕ) (ht : t ≤ X) :
      ‖arcSum β f 0 t‖ ≤ (Real.log X)^K * save X (D+K+K+1) :=
    (arc_rational f c q t _ hq (fun r => hr q r t hq hqK ht)).trans
      (mul_le_mul_of_nonneg_right hqK (by unfold save; positivity))
  have he : arcSum α f a b =
      ∑ x ∈ Finset.Ioc a b, ((f x:ℂ) * phase β x) * phase (α-β) x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc, ← phase_add, add_sub_cancel]
  rw [he]
  refine le_trans ?_ (major_budget (K := K) hL)
  refine arc_abel (fun x => (f x:ℂ) * phase β x) (phase (α-β))
    hab.2.1 ?_ (major_phase_norm _ _).le (major_variation hab.2.2 hδ)
  intro t hat htb
  exact major_interval hat (htb.trans hab.2.2) hp

theorem gen_major : MA := by
  intro K D
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 34),
    moving_residue K (D+K+K+1)] with X hL hr C hu
  exact major_local hL (hr C hu)

end FB
end
