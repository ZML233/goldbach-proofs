import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Harmonic
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.LineSieve
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Totient

/-!
Global weights for all reduced classes of a modulus. The sieve controls
the model uniformly, so the only distribution hypothesis in estimate
is the comparison of the two Fourier sums.
-/

namespace GN06.ColumnGraph.PrimeWeights

open GN06.Segments GN06.EdgeFourier Finset

noncomputable section

variable {M K j : ℕ} {P : Finset ℕ}

/-- Normalized logarithmic weight on the primes. -/
def F (M : ℕ) (z : ℤ) : ℝ :=
  if z.toNat.Prime then (M.totient : ℝ) / M * Real.log z.toNat else 0

/-- Inverse-density weight on integers with no prime divisor in P. -/
def G (P : Finset ℕ) (z : ℤ) : ℝ :=
  if ∀ p ∈ P, ¬(p:ℤ) ∣ z then ∏ p ∈ P, (1 - 1 / (p:ℝ))⁻¹ else 0

/-- All reduced progressions, all intervals in the band and all real
frequencies. No pointwise weight bounds enter this hypothesis. -/
def Fourier (M K : ℕ) (P : Finset ℕ) (δ : ℝ) : Prop :=
  ∀ r : ℤ, r.natAbs.Coprime M → ∀ l h : ℤ,
    (∀ t ∈ Icc l h, inBand (scale K) (r + (M:ℤ)*t)) → ∀ ξ : ℝ,
      ‖fourier (Icc l h) (progression M r (F M)) ξ -
        fourier (Icc l h) (progression M r (G P)) ξ‖ ≤ δ

private theorem log_bound (hK : 10 ≤ K) {z : ℤ}
    (hz : inBand (scale K) z) (hp : z.toNat.Prime) :
    Real.log z.toNat ≤ (K:ℝ)^2 := by
  have hu : z.toNat ≤ 2^(4*K + 1) := by
    rw [pow_succ']
    have h := hz.2
    unfold scale at h
    omega
  have h' : (10:ℝ) ≤ K := by exact_mod_cast hK
  calc
    _ ≤ Real.log ((2:ℝ)^(4*K+1)) :=
      Real.log_le_log (Nat.cast_pos.mpr hp.pos) (by exact_mod_cast hu)
    _ = ((4*K+1 : ℕ):ℝ) * Real.log 2 := Real.log_pow _ _
    _ ≤ ((4*K+1 : ℕ):ℝ) * 2 :=
      mul_le_mul_of_nonneg_left (Real.log_le_self (by norm_num)) (Nat.cast_nonneg _)
    _ ≤ _ := by
      push_cast
      nlinarith

theorem prime (hM : 0 < M) (hK : 10 ≤ K) (z : ℤ) (hz : inBand (scale K) z) :
    0 ≤ F M z ∧ F M z ≤ (K:ℝ)^2 ∧ (F M z ≠ 0 → z.toNat.Prime) := by
  unfold F
  split
  · rename_i hp
    have hu : (M.totient:ℝ) / M ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hM)).mpr (by exact_mod_cast Nat.totient_le M)
    have hn : 0 ≤ Real.log z.toNat :=
      Real.log_nonneg (by exact_mod_cast hp.pos)
    exact ⟨mul_nonneg (by positivity) hn,
      (mul_le_of_le_one_left hn hu).trans (log_bound hK hz hp), fun _ => hp⟩
  · exact ⟨le_rfl, sq_nonneg _, fun h => False.elim (h rfl)⟩

/-- With one forbidden residue per prime, the ten exponent doublings
cost a total of 160 bits. -/
theorem normalization (hj : 5 ≤ j)
    (hp : ∀ p ∈ P, p.Prime ∧ 2^j ≤ p ∧ p < 2^(1024*j)) :
    1 ≤ (∏ p ∈ P, (1 - 1 / (p:ℝ))⁻¹) ∧
      (∏ p ∈ P, (1 - 1 / (p:ℝ))⁻¹) ≤ (2:ℝ)^160 := by
  let B : ℕ → Finset ℕ := fun _ => {0}
  have hb : Dyadic.budget B P ≤ (2:ℚ)^160 :=
    LineSieve.budget_blocks (a := j) (K := 1) (m := 10) (by omega) hp
      (fun _ _ => by simp [B])
  have hc : 1 ≤ Dyadic.clean B P * Dyadic.budget B P := by
    apply Dyadic.clean_bound
    intro p ht
    exact ⟨(hp p ht).1.pos, by simpa [B] using (hp p ht).1.two_le⟩
  have hn : 0 ≤ Dyadic.clean B P :=
    nonneg_of_mul_nonneg_left (zero_le_one.trans hc)
      (zero_lt_one.trans_le (Dyadic.budget_ge _ _))
  have hq := hc.trans (mul_le_mul_of_nonneg_left hb hn)
  have hr : 1 ≤ (∏ p ∈ P, (1 - 1 / (p:ℝ))) * (2:ℝ)^160 := by
    rw [← Rat.cast_le (K := ℝ)] at hq
    simpa only [Dyadic.clean, Dyadic.rate, B, card_singleton, Nat.cast_one,
      Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] using hq
  have hlocal (p : ℕ) (ht : p ∈ P) : 0 < 1 - 1 / (p:ℝ) := by
    have hp' : (1:ℝ) < p := by exact_mod_cast (hp p ht).1.one_lt
    exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp')).mpr hp')
  have hpos := prod_pos hlocal
  rw [prod_inv_distrib]
  refine ⟨(one_le_inv₀ hpos).mpr ?_, (inv_le_iff_one_le_mul₀' hpos).mpr hr⟩
  exact prod_le_one₀ (fun p ht => (hlocal p ht).le) (fun p _ => sub_le_self _ (by positivity))

theorem model (hj : 5 ≤ j)
    (hp : ∀ p ∈ P, p.Prime ∧ 2^j ≤ p ∧ p < 2^(1024*j)) (z : ℤ) :
    0 ≤ G P z ∧ G P z ≤ (2:ℝ)^160 ∧ ((∀ p ∈ P, ¬(p:ℤ) ∣ z) → 1 ≤ G P z) := by
  unfold G
  split
  · obtain ⟨h₁,h₂⟩ := normalization hj hp
    exact ⟨zero_le_one.trans h₁,h₂,fun _ => h₁⟩
  · rename_i h
    exact ⟨le_rfl, by positivity, fun h' => False.elim (h h')⟩

/-- The single analytic input supplies the estimates used for both
the internal labels and the terminal lists. -/
theorem estimate {M K j : ℕ} {P : Finset ℕ} {δ : ℝ}
    (hM : 0 < M) (hK : 10 ≤ K) (hbig : 2^160 ≤ K) (hj : 5 ≤ j)
    (hp : ∀ p ∈ P, p.Prime ∧ 2^j ≤ p ∧ p < 2^(1024*j))
    (h : Fourier M K P δ) :
    Estimate M (scale K) P (F M) (G P) ((K:ℝ)^2) ((2:ℝ)^160) δ := by
  have hu : (2:ℝ)^160 ≤ K := by exact_mod_cast hbig
  have h₁ : (1:ℝ) ≤ 2^160 := one_le_pow₀ (by norm_num)
  have h₂ := hu.trans (le_self_pow₀ (h₁.trans hu) (by decide : 2 ≠ 0))
  exact ⟨h₁,h₂,prime hM hK,fun z _ => model hj hp z,h⟩

end
end GN06.ColumnGraph.PrimeWeights
