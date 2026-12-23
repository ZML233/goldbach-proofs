import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.ExplorepBRatioResolventDeterminant : (by
  classical
  exact ∀ N : ℕ, 4 ≤ N → Even N →
    let S := ((Finset.range N) ×ˢ (Finset.range N)).filter (fun a => a.1.Prime ∧ a.2.Prime ∧ a.1 ≤ a.2 ∧ a.1 * a.2 < N ∧ (N - a.1 * a.2).Prime)
    let G : ℝ := (((Finset.range N).filter (fun p => p.Prime ∧ (N-p).Prime)).card : ℝ)
    let x : ℕ × ℕ → ℝ := fun a => Real.pi * (1 - |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ))
    let y : ℕ × ℕ → ℝ := fun a => 1 - Real.cos (x a)
    let R : ℝ → ℝ := fun t => G + ∑ a ∈ S, (1 + t * y a)⁻¹
    ∀ t : ℝ, 0 < t →
      let H := G + ∑ a ∈ S, ((1 + t * y a)⁻¹)^2
      (R 0 * H = (R t)^2 ↔ (S = ∅ ∨ (G = 0 ∧ ∀ a ∈ S, ∀ b ∈ S, a = b ∨ (a.1 = a.2 ∧ b.1 = b.2))))) := by
  classical
  dsimp only
  intro N hN4 _hEven t ht
  set S : Finset (ℕ × ℕ) :=
    ((Finset.range N) ×ˢ (Finset.range N)).filter
      (fun a => a.1.Prime ∧ a.2.Prime ∧ a.1 ≤ a.2 ∧ a.1 * a.2 < N ∧ (N - a.1 * a.2).Prime)
  set G : ℝ := (((Finset.range N).filter (fun p => p.Prime ∧ (N - p).Prime)).card : ℝ)
  let x : ℕ × ℕ → ℝ := fun a =>
    Real.pi * (1 - |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ))
  let y : ℕ × ℕ → ℝ := fun a => 1 - Real.cos (x a)
  let w : ℕ × ℕ → ℝ := fun a => (1 + t * y a)⁻¹
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hG_nn : 0 ≤ G := by positivity
  have hx_mem : ∀ a ∈ S, x a ∈ Set.Icc (0 : ℝ) Real.pi ∧ 0 < x a := by
    intro a ha
    have hf := (Finset.mem_filter.mp ha).2
    have hqP : a.1.Prime := hf.1
    have hrP : a.2.Prime := hf.2.1
    have hqr : a.1 ≤ a.2 := hf.2.2.1
    have hprod : a.1 * a.2 < N := hf.2.2.2.1
    have hq_pos : (0 : ℝ) < (a.1 : ℝ) := by exact_mod_cast hqP.pos
    have hr_pos : (0 : ℝ) < (a.2 : ℝ) := by exact_mod_cast hrP.pos
    have hlogq_pos : 0 < Real.log (a.1 : ℝ) :=
      Real.log_pos (by exact_mod_cast hqP.one_lt)
    have hlog_le : Real.log (a.1 : ℝ) ≤ Real.log (a.2 : ℝ) :=
      Real.log_le_log hq_pos (by exact_mod_cast hqr)
    have hr_lt_N : a.2 < N := by
      have : 1 * a.2 < N := by
        calc 1 * a.2 ≤ a.1 * a.2 := Nat.mul_le_mul_right a.2 hqP.pos
          _ < N := hprod
      omega
    have hlogr_lt : Real.log (a.2 : ℝ) < Real.log (N : ℝ) :=
      Real.log_lt_log hr_pos (by exact_mod_cast hr_lt_N)
    have habs_eq : |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| =
        Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ) :=
      abs_of_nonneg (sub_nonneg.mpr hlog_le)
    have hdiv_nn : 0 ≤ |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ) :=
      div_nonneg (abs_nonneg _) hlogN_pos.le
    have hdiv_lt : |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ) < 1 := by
      rw [habs_eq, div_lt_one hlogN_pos]
      linarith
    have hx_pos : 0 < x a := mul_pos Real.pi_pos (by linarith)
    have hx_le : x a ≤ Real.pi := by
      dsimp [x]
      have : 1 - |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ) ≤ 1 := by linarith
      simpa using mul_le_mul_of_nonneg_left this Real.pi_pos.le
    exact ⟨⟨hx_pos.le, hx_le⟩, hx_pos⟩
  have hy_pos : ∀ a ∈ S, 0 < y a := by
    intro a ha
    obtain ⟨hxI, hx_pos⟩ := hx_mem a ha
    have hcos_lt : Real.cos (x a) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ hxI hx_pos
    rw [Real.cos_zero] at hcos_lt
    dsimp [y]
    linarith
  have hw_lt_one : ∀ a ∈ S, w a < 1 := by
    intro a ha
    have hty_pos : 0 < t * y a := mul_pos ht (hy_pos a ha)
    have hgt1 : 1 < 1 + t * y a := by linarith
    dsimp [w]
    exact inv_lt_one_of_one_lt₀ hgt1
  have hw_eq_iff : ∀ a ∈ S, ∀ b ∈ S,
      w a = w b ↔ a = b ∨ (a.1 = a.2 ∧ b.1 = b.2) := by
    intro a ha b hb
    have hfa := (Finset.mem_filter.mp ha).2
    have hfb := (Finset.mem_filter.mp hb).2
    have ha1P : a.1.Prime := hfa.1
    have ha2P : a.2.Prime := hfa.2.1
    have ha_le : a.1 ≤ a.2 := hfa.2.2.1
    have hb1P : b.1.Prime := hfb.1
    have hb2P : b.2.Prime := hfb.2.1
    have hb_le : b.1 ≤ b.2 := hfb.2.2.1
    have hya_pos : 0 < 1 + t * y a := by linarith [mul_pos ht (hy_pos a ha)]
    have hyb_pos : 0 < 1 + t * y b := by linarith [mul_pos ht (hy_pos b hb)]
    have ha1_pos : (0 : ℝ) < (a.1 : ℝ) := by exact_mod_cast ha1P.pos
    have ha2_pos : (0 : ℝ) < (a.2 : ℝ) := by exact_mod_cast ha2P.pos
    have hb1_pos : (0 : ℝ) < (b.1 : ℝ) := by exact_mod_cast hb1P.pos
    have hb2_pos : (0 : ℝ) < (b.2 : ℝ) := by exact_mod_cast hb2P.pos
    constructor
    · intro hweq
      have hden : 1 + t * y a = 1 + t * y b := inv_injective hweq
      have hyeq : y a = y b := mul_left_cancel₀ ht.ne' (by linarith)
      have hcoseq : Real.cos (x a) = Real.cos (x b) := by
        dsimp [y] at hyeq; linarith
      have hxeq : x a = x b :=
        Real.strictAntiOn_cos.injOn (hx_mem a ha).1 (hx_mem b hb).1 hcoseq
      have hdiv_eq :
          |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ) =
          |Real.log (b.2 : ℝ) - Real.log (b.1 : ℝ)| / Real.log (N : ℝ) := by
        have h1 : 1 - |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ) =
            1 - |Real.log (b.2 : ℝ) - Real.log (b.1 : ℝ)| / Real.log (N : ℝ) :=
          mul_left_cancel₀ Real.pi_pos.ne' hxeq
        linarith
      have habs_eq :
          |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| =
          |Real.log (b.2 : ℝ) - Real.log (b.1 : ℝ)| :=
        (div_left_inj₀ hlogN_pos.ne').mp hdiv_eq
      have hla : Real.log (a.1 : ℝ) ≤ Real.log (a.2 : ℝ) :=
        Real.log_le_log ha1_pos (by exact_mod_cast ha_le)
      have hlb : Real.log (b.1 : ℝ) ≤ Real.log (b.2 : ℝ) :=
        Real.log_le_log hb1_pos (by exact_mod_cast hb_le)
      rw [abs_of_nonneg (sub_nonneg.mpr hla), abs_of_nonneg (sub_nonneg.mpr hlb)] at habs_eq
      have hlog_div : Real.log ((a.2 : ℝ) / (a.1 : ℝ)) = Real.log ((b.2 : ℝ) / (b.1 : ℝ)) := by
        rw [Real.log_div ha2_pos.ne' ha1_pos.ne', Real.log_div hb2_pos.ne' hb1_pos.ne']
        exact habs_eq
      have hrat_eq : (a.2 : ℝ) / (a.1 : ℝ) = (b.2 : ℝ) / (b.1 : ℝ) :=
        Real.log_injOn_pos (div_pos ha2_pos ha1_pos) (div_pos hb2_pos hb1_pos) hlog_div
      have hmulR : (a.2 : ℝ) * (b.1 : ℝ) = (b.2 : ℝ) * (a.1 : ℝ) := by
        field_simp [ha1_pos.ne', hb1_pos.ne'] at hrat_eq
        linarith
      have hmulN : a.2 * b.1 = b.2 * a.1 := by exact_mod_cast hmulR
      have hdvd : a.2 ∣ b.2 * a.1 := ⟨b.1, hmulN.symm⟩
      rcases ha2P.dvd_mul.mp hdvd with hdb2 | hda1
      · have h2eq : a.2 = b.2 := (Nat.prime_dvd_prime_iff_eq ha2P hb2P).mp hdb2
        rw [h2eq] at hmulN
        have h1eq : b.1 = a.1 := mul_left_cancel₀ hb2P.ne_zero hmulN
        left
        exact Prod.ext h1eq.symm h2eq
      · have haeq : a.2 = a.1 := (Nat.prime_dvd_prime_iff_eq ha2P ha1P).mp hda1
        rw [haeq] at hmulN
        have hbeq : b.1 = b.2 := by
          have : a.1 * b.1 = a.1 * b.2 := by rw [hmulN, mul_comm]
          exact mul_left_cancel₀ ha1P.ne_zero this
        right
        exact ⟨haeq.symm, hbeq⟩
    · rintro (rfl | ⟨haeq, hbeq⟩)
      · rfl
      · dsimp [w, y, x]
        rw [haeq, hbeq]
        simp
  have hdet :
      2 * ((G + ∑ a ∈ S, (1 + 0 * y a)⁻¹) * (G + ∑ a ∈ S, (w a) ^ 2) -
        (G + ∑ a ∈ S, w a) ^ 2) =
      2 * G * (∑ a ∈ S, (w a - 1) ^ 2) +
        ∑ a ∈ S, ∑ b ∈ S, (w a - w b) ^ 2 := by
    have hR0 : (∑ a ∈ S, (1 + 0 * y a)⁻¹) = (S.card : ℝ) := by simp
    rw [hR0]
    have hGsum : (∑ a ∈ S, (w a - 1) ^ 2) =
        (∑ a ∈ S, (w a) ^ 2) - 2 * (∑ a ∈ S, w a) + (S.card : ℝ) := by
      have h1 : ∀ a ∈ S, (w a - 1) ^ 2 = (w a) ^ 2 - 2 * w a + 1 := fun _ _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hpair : (∑ a ∈ S, ∑ b ∈ S, (w a - w b) ^ 2) =
        2 * ((S.card : ℝ) * (∑ a ∈ S, (w a) ^ 2) - (∑ a ∈ S, w a) ^ 2) := by
      have hinner : ∀ a ∈ S, (∑ b ∈ S, (w a - w b) ^ 2) =
          (S.card : ℝ) * (w a) ^ 2 - 2 * w a * (∑ b ∈ S, w b) + (∑ b ∈ S, (w b) ^ 2) := by
        intro a _
        have h1 : ∀ b ∈ S, (w a - w b) ^ 2 = (w a) ^ 2 - 2 * w a * w b + (w b) ^ 2 :=
          fun _ _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      rw [show (∑ x ∈ S, 2 * w x) = 2 * ∑ x ∈ S, w x by rw [← Finset.mul_sum]]
      ring
    rw [hGsum, hpair]
    ring
  have hterm1_nn : 0 ≤ 2 * G * (∑ a ∈ S, (w a - 1) ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) hG_nn) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hterm2_nn : 0 ≤ ∑ a ∈ S, ∑ b ∈ S, (w a - w b) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · intro heq
    have hsum0 : 2 * G * (∑ a ∈ S, (w a - 1) ^ 2) +
        ∑ a ∈ S, ∑ b ∈ S, (w a - w b) ^ 2 = 0 := by
      rw [← hdet, heq, sub_self, mul_zero]
    have h1_zero : 2 * G * (∑ a ∈ S, (w a - 1) ^ 2) = 0 := by linarith
    have h2_zero : ∑ a ∈ S, ∑ b ∈ S, (w a - w b) ^ 2 = 0 := by linarith
    by_cases hSe : S = ∅
    · left; exact hSe
    · right
      have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
      obtain ⟨a0, ha0⟩ := hSne
      have hpos_sum : 0 < ∑ a ∈ S, (w a - 1) ^ 2 := by
        have hlt1 : w a0 < 1 := hw_lt_one a0 ha0
        have ha0_pos : 0 < (w a0 - 1) ^ 2 := by
          have : (w a0 - 1) ^ 2 = (1 - w a0) ^ 2 := by ring
          rw [this]
          exact pow_pos (by linarith) 2
        exact lt_of_lt_of_le ha0_pos
          (Finset.single_le_sum (fun a _ => sq_nonneg (w a - 1)) ha0)
      have hG_zero : G = 0 := by
        have : G * (∑ a ∈ S, (w a - 1) ^ 2) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right hpos_sum.ne'
      refine ⟨hG_zero, fun a ha b hb => ?_⟩
      have houter : ∀ x ∈ S, (∑ y ∈ S, (w x - w y) ^ 2) = 0 := by
        exact (Finset.sum_eq_zero_iff_of_nonneg
          (fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg (w x - w y))).mp h2_zero
      have hinner : (w a - w b) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (w a - w y))).mp
          (houter a ha) b hb
      have hweq : w a = w b := sub_eq_zero.mp (sq_eq_zero_iff.mp hinner)
      exact (hw_eq_iff a ha b hb).mp hweq
  · intro hcond
    have hsum0 : 2 * G * (∑ a ∈ S, (w a - 1) ^ 2) +
        ∑ a ∈ S, ∑ b ∈ S, (w a - w b) ^ 2 = 0 := by
      rcases hcond with hSe | ⟨hG0, hall⟩
      · rw [hSe]; simp
      · rw [hG0]
        have h2 : (∑ a ∈ S, ∑ b ∈ S, (w a - w b) ^ 2) = 0 := by
          refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
          rw [(hw_eq_iff a ha b hb).mpr (hall a ha b hb), sub_self]
          ring
        simp [h2]
    rw [← hdet] at hsum0
    linarith
