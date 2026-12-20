import Conjectures.Erdos.P451.Defs

/-!
The small prime band divides the shift. In the other band the residues
of the shift are controlled by the support of the Fourier weights.
-/
noncomputable section
namespace Erdos451
open Filter Finset Real

lemma large_props {k p : ℕ} {δ : ℝ} (h : p ∈ largeBand k δ) :
    Nat.Prime p ∧ k < p ∧ p < 2*k := by
  obtain ⟨h', _⟩ := mem_filter.mp h
  obtain ⟨h'', hp⟩ := mem_filter.mp h'
  exact ⟨hp, mem_Ioo.mp h''⟩

lemma small_prod_pos (k : ℕ) (δ : ℝ) : 0 < pp (smallBand k δ) :=
  prod_pos fun _ h => (mem_filter.mp (mem_filter.mp h).1).2.pos

lemma large_coprime {k p : ℕ} {δ : ℝ} (h : p ∈ largeBand k δ) :
    Nat.Coprime p (pp (smallBand k δ)) := by
  refine Nat.coprime_prod_right_iff.mpr ?_
  intro q hq
  have hq' := mem_filter.mp hq
  refine (Nat.coprime_primes (large_props h).1 (mem_filter.mp hq'.1).2).mpr ?_
  rintro rfl
  exact (not_lt.mpr (mem_filter.mp h).2) hq'.2

lemma all_residues {k : ℕ} {δ : ℝ} {t : ℕ}
    (h : ∀ p : ↥(largeBand k δ), (pp (smallBand k δ) * t) % p.val < p.val - k)
    (p : ℕ) (hp : Nat.Prime p) (hkp : k < p) (hpk : p < 2*k) :
    (pp (smallBand k δ) * t) % p < p-k := by
  have hband : p ∈ band k := mem_filter.mpr ⟨mem_Ioo.mpr ⟨hkp,hpk⟩,hp⟩
  rcases lt_or_ge ((p : ℝ) - k) (δ * k) with hs | hl
  · have hm : p ∈ smallBand k δ := mem_filter.mpr ⟨hband,hs⟩
    have hd : p ∣ pp (smallBand k δ) := dvd_prod_of_mem id hm
    rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd _)]
    omega
  · exact h ⟨p,mem_filter.mpr ⟨hband,hl⟩⟩

lemma endpoint_avoids {k x p : ℕ} (hp : Nat.Prime p) (hkp : k < p)
    (hx : x % p < p-k) :
    ¬ p ∣ ∏ i ∈ Icc 1 k, (k+1+x-i) := by
  intro hd
  obtain ⟨i, hi, hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  obtain ⟨hi1,hik⟩ := mem_Icc.mp hi
  have he : (k+1+x-i) % p = 0 := Nat.mod_eq_zero_of_dvd hdiv
  rw [show k+1+x-i = x+(k+1-i) by omega, Nat.add_mod,
    Nat.mod_eq_of_lt (show k+1-i < p by omega),
    Nat.mod_eq_of_lt (show x % p + (k+1-i) < p by omega)] at he
  omega

lemma endpoint_lower {k t R : ℕ} (ht : 2*k+1 ≤ t) (hR : 0 < R) :
    2*k < k+1+R*t := by
  have : t ≤ R*t := Nat.le_mul_of_pos_left t hR
  omega

lemma scale_room (η : ℝ) (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, 4 * (k : ℝ) + 4 ≤ exp (η * k) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (16 / η^2)
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 1] with k hk hk1
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk'' : 16 / η^2 ≤ (k : ℝ) := hM.le.trans (by exact_mod_cast hk)
  have ha : 16 ≤ (k : ℝ) * η^2 := (div_le_iff₀ (by positivity)).mp hk''
  have hb := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) k)
  have hc := Real.quadratic_le_exp_of_nonneg (show 0 ≤ η * k by positivity)
  nlinarith only [hb, hc, hk', show 0 ≤ η * k by positivity]

lemma endpoint_upper {η : ℝ} {k R t : ℕ} (hη : 0 < η)
    (hroom : 4 * (k : ℝ) + 4 ≤ exp (η*k)) (hR : 0 < R)
    (hlogR : log (R : ℝ) ≤ η*k)
    (ht : t < (2*k+1) + ⌈exp (2*η*k)⌉₊) :
    ((k+1+R*t : ℕ) : ℝ) ≤ exp (6*η*k) := by
  let X := exp (η*k)
  have hX : 1 ≤ X := one_le_exp (by positivity)
  have hX2 : exp (2*η*k) = X^2 := by
    rw [show 2*η*(k : ℝ) = η*k + η*k by ring, exp_add, sq]
  have hX6 : exp (6*η*k) = X^6 := by
    rw [show 6*η*(k : ℝ) = (↑(6 : ℕ) : ℝ)*(η*k) by norm_num; ring, exp_nat_mul]
  have ht' : (t : ℝ) ≤ (2*(k:ℝ)+1) + ⌈exp (2*η*k)⌉₊ := by exact_mod_cast ht.le
  have hceil := Nat.ceil_lt_add_one (exp_pos (2*η*k)).le
  rw [hX2] at ht' hceil
  change 4 * (k : ℝ) + 4 ≤ X at hroom
  have ht2 : (t : ℝ) ≤ X^3 := by
    have hh : 2 ≤ X := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hxx := mul_le_mul_of_nonneg_right hh (sq_nonneg X)
    nlinarith only [ht', hceil, hxx, hroom, hh]
  have hRX : (R : ℝ) ≤ X := (Real.log_le_iff_le_exp (by positivity)).mp hlogR
  have hm : (R : ℝ) * t ≤ X * X^3 :=
    mul_le_mul hRX ht2 (Nat.cast_nonneg _) (zero_le_one.trans hX)
  have h4 : X ≤ X^4 := by simpa using pow_le_pow_right₀ hX (show 1 ≤ (4:ℕ) by decide)
  have h2 : 2 ≤ X^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have h6 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ X^4 by positivity)
  rw [hX6]
  push_cast
  nlinarith only [hroom, hm, h4, h6, Nat.cast_nonneg (α := ℝ) k]

end Erdos451
