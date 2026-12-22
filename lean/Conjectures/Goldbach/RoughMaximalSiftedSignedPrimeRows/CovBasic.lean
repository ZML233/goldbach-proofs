import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.CovDefs

-- Adapted from allezgavin, RoughAsymmetricMaximalSiftedCovariance.Basic (Codex, GPT-6.3-Astra and GPT-6.2-Sol).
noncomputable section
open Finset
open scoped Classical
namespace QCov

variable {N n : ℕ} {η : ℝ}

theorem np (h : B N η) : 0 < N := lt_of_lt_of_le (by decide) h.1
theorem nr (h : B N η) : (0:ℝ) < N := by exact_mod_cast np h
theorem n1 (h : B N η) : (1:ℝ) ≤ N := by exact_mod_cast np h
theorem lp (h : B N η) : 0 < L N := Real.log_pos (by exact_mod_cast (by have := h.1; omega : 1 < N))
theorem a1 (h : B N η) : 1 ≤ A N := le_add_of_nonneg_right (lp h).le
theorem ap (h : B N η) : 0 < A N := zero_lt_one.trans_le (a1 h)
theorem z1 (h : B N η) : 1 ≤ z N η := Real.one_le_rpow (n1 h) h.2.2.1.le
theorem zp (h : B N η) : 0 < z N η := zero_lt_one.trans_le (z1 h)
theorem zn (h : B N η) : z N η ≤ N :=
  (Real.rpow_le_rpow_of_exponent_le (n1 h) (by linarith [h.2.2.2] : η ≤ 1)).trans_eq
    (Real.rpow_one _)
theorem x1 (h : B N η) : 1 ≤ X N η := Real.one_le_rpow (n1 h) (Real.sqrt_nonneg _)
theorem dp (η : ℝ) : 0 < δ η := Real.exp_pos _
theorem d1 (η : ℝ) : δ η ≤ 1 := Real.exp_le_one_iff.mpr (by apply neg_nonpos.mpr; positivity)
theorem ep (N : ℕ) (η : ℝ) : 0 ≤ E N η := by unfold E; positivity

theorem primeP {p : ℕ} (hp : p ∈ Masked.P N η) :
    p.Prime ∧ 2 < p ∧ ¬ p ∣ N ∧ (p:ℝ) < z N η := (mem_filter.mp hp).2

theorem pm (N : ℕ) (η : ℝ) : (m N η).primeFactors = Masked.P N η :=
  Nat.primeFactors_prod (fun _ hp => (primeP hp).1)
theorem mp (N : ℕ) (η : ℝ) : 0 < m N η := prod_pos fun _ hp => (primeP hp).1.pos
theorem mc (N : ℕ) (η : ℝ) : (m N η).Coprime N := Nat.coprime_prod_left_iff.mpr
  (fun _ hp => (primeP hp).1.coprime_iff_not_dvd.mpr (primeP hp).2.2.1)
theorem mo (N : ℕ) (η : ℝ) : Odd (m N η) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h
  have hp := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h,(mp N η).ne'⟩
  rw [pm] at hp
  exact lt_irrefl _ (primeP hp).2.1
theorem ms (N : ℕ) (η : ℝ) : Squarefree (m N η) := by
  refine squarefree_prod_of_pairwise_isCoprime ?_ (fun _ hp => (primeP hp).1.squarefree)
  exact fun _ hp _ hq he => Nat.coprime_iff_isRelPrime.mp
    ((Nat.coprime_primes (primeP hp).1 (primeP hq).1).mpr he)

theorem t_range (h : B N η) : 0 ≤ T N η ∧ T N η ≤ 1 := by
  have hh : ∀ p ∈ Masked.P N η, (0:ℝ) ≤ 1 - 1/(p:ℝ) := by
    intro p hp
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (primeP hp).1.one_le
    exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ)<p)).mpr hp1)
  have hv : v N η ≤ 1 := (prod_le_prod₀ hh
    (fun p _ => sub_le_self _ (by positivity))).trans (by simp)
  have hp : φ N ≤ 1 := (div_le_one (nr h)).mpr (by exact_mod_cast Nat.totient_le N)
  have hv0 : 0 ≤ v N η := prod_nonneg hh
  exact ⟨mul_nonneg (by unfold φ; positivity) hv0, (mul_le_mul hp hv hv0 zero_le_one).trans (by simp)⟩

theorem cop_m (hn : 0 < n) (ho : ok N η n) : n.Coprime (m N η) := by
  refine Nat.coprime_prod_right_iff.mpr ?_
  intro p hp
  refine Nat.Coprime.symm ((primeP hp).1.coprime_iff_not_dvd.mpr fun hd => ?_)
  exact not_le.mpr (primeP hp).2.2.2 (ho.2.2 p
    (Nat.mem_primeFactors.mpr ⟨(primeP hp).1,hd,hn.ne'⟩))

theorem rough (h : B N η) (hn : n.Coprime N) (hm : n.Coprime (m N η)) :
    ∀ p ∈ n.primeFactors, z N η ≤ (p:ℝ) := by
  intro p hp
  obtain ⟨pp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have hpN := pp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd hn)
  have hp2 : 2 < p := by
    have hne : p ≠ 2 := by rintro rfl; exact hpN (even_iff_two_dvd.mp h.2.1)
    exact lt_of_le_of_ne pp.two_le hne.symm
  by_contra! hu
  have hp' : p ∈ Masked.P N η :=
    mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast hu.trans_le (zn h)),pp,hp2,hpN,hu⟩
  exact pp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd hm) (dvd_prod_of_mem _ hp')

theorem dmem {R d : ℕ} (hd : d ∈ D N η R) :
    0 < d ∧ d ≤ R ∧ ok N η d ∧ d.Coprime (m N η * N) := by
  obtain ⟨a,b⟩ := mem_filter.mp hd
  obtain ⟨c,e⟩ := mem_Icc.mp a
  exact ⟨c,e,b,(cop_m c b).mul_right b.1⟩

theorem frange (h : B N η) (d : ℕ) : 0 ≤ F N η d ∧ F N η d ≤ L N / d := by
  have hl := lp h
  have ht := t_range h
  exact ⟨div_nonneg (mul_nonneg hl.le ht.1) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right (mul_le_of_le_one_right hl.le ht.2) (Nat.cast_nonneg _)⟩

end QCov
