import Conjectures.Goldbach.RoughHybridResidueEnergyOfCenteredInversePhases.Defs

noncomputable section
open Finset
open scoped Classical
namespace Hybrid

private theorem half {α : Type} (S : Finset α) (f d : α → ℕ) (q t : ℕ)
    (hf : Set.InjOn f S)
    (hd : ∀ i ∈ S, d i ∈ q.divisors)
    (hb : ∀ i ∈ S, 0 < f i ∧ f i ≤ q*t ∧ d i ∣ f i) :
    (∑ i ∈ S, ((t:ℝ)+f i)⁻¹ * (d i : ℝ)) ≤
    (q.divisors.card:ℝ) * (1 + Real.log ((q*t:ℕ):ℝ)) := by
  let g := fun i => (d i, f i / d i)
  let F := fun p : ℕ × ℕ => (p.2 : ℝ)⁻¹
  have he (i) (hi : i ∈ S) : d i * (f i / d i) = f i :=
    Nat.mul_div_cancel' (hb i hi).2.2
  have hin : Set.InjOn g S := by
    intro i hi j hj hij
    apply hf hi hj
    rw [← he i hi, ← he j hj]
    exact congrArg (fun p : ℕ × ℕ => p.1 * p.2) hij
  have sub : S.image g ⊆ q.divisors ×ˢ Icc 1 (q*t) := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    have h := hb i hi
    refine mem_product.mpr ⟨hd i hi, mem_Icc.mpr ⟨?_, (Nat.div_le_self _ _).trans h.2.1⟩⟩
    exact Nat.pos_of_ne_zero fun hz => by
      have hh := he i hi
      change f i / d i = 0 at hz
      rw [hz, mul_zero] at hh
      exact h.1.ne' hh.symm
  calc
    _ ≤ ∑ i ∈ S, F (g i) := by
      refine sum_le_sum fun i hi => ?_
      have hp : 0 < (f i : ℝ) := by exact_mod_cast (hb i hi).1
      have hh : (d i : ℝ) * ↑(f i / d i) = (f i : ℝ) := by exact_mod_cast he i hi
      have hdp : 0 < (d i : ℝ) := by
        exact_mod_cast Nat.pos_of_dvd_of_pos (hb i hi).2.2 (hb i hi).1
      have hle := one_div_le_one_div_of_le hp (le_add_of_nonneg_left (Nat.cast_nonneg t))
      rw [one_div, one_div] at hle
      refine (mul_le_mul_of_nonneg_right hle hdp.le).trans_eq ?_
      change (f i : ℝ)⁻¹ * (d i : ℝ) = (↑(f i / d i) : ℝ)⁻¹
      rw [← hh, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hdp.ne', mul_one]
    _ = ∑ p ∈ S.image g, F p := (sum_image hin).symm
    _ ≤ ∑ p ∈ q.divisors ×ˢ Icc 1 (q*t), F p :=
      sum_le_sum_of_subset_of_nonneg sub fun p _ _ => by unfold F; positivity
    _ = (q.divisors.card:ℝ) * ↑(harmonic (q*t)) := by
      rw [sum_product, harmonic_eq_sum_Icc, Rat.cast_sum]
      simp [F]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) (by positivity)

private theorem injN (q t : ℕ) (hc : t.Coprime q) :
    Set.InjOn (fun i : ℕ × ℕ => n q t i.1 i.2) ↑(range t ×ˢ Ico 1 q) := by
  rintro ⟨a,h⟩ hi ⟨b,k⟩ hj he
  simp only [mem_coe, mem_product, mem_range, mem_Ico] at hi hj
  have hh : a*q+h*t ≡ b*q+k*t [MOD q*t] := he
  have hx := hh.of_dvd (dvd_mul_left t q)
  have hy := hh.of_dvd (dvd_mul_right q t)
  simp only [Nat.ModEq, Nat.add_mul_mod_self_right] at hx
  rw [Nat.add_comm (a*q), Nat.add_comm (b*q)] at hy
  simp only [Nat.ModEq, Nat.add_mul_mod_self_right] at hy
  exact Prod.ext ((Nat.ModEq.cancel_right_of_coprime hc hx).eq_of_lt_of_lt hi.1 hj.1)
    ((Nat.ModEq.cancel_right_of_coprime hc.symm hy).eq_of_lt_of_lt hi.2.2 hj.2.2)

theorem total (q t : ℕ) (hq : 2 ≤ q) (ht : 0 < t) (hc : t.Coprime q) (htq : t ≤ q) :
    (∑ a ∈ range t, ∑ h ∈ Ico 1 q, W q t a h * (Nat.gcd h q : ℝ)) ≤
    4 * (q.divisors.card:ℝ) * (1+Real.log q) := by
  let S := range t ×ˢ Ico 1 q
  let f := fun i : ℕ × ℕ => n q t i.1 i.2
  let d := fun i : ℕ × ℕ => Nat.gcd i.2 q
  have hq0 : 0 < q := by omega
  have hi : Set.InjOn f S := injN q t hc
  have hd (i) (_ : i ∈ S) : d i ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hq0.ne'⟩
  have lt (i) : f i < q*t := Nat.mod_lt _ (Nat.mul_pos hq0 ht)
  have hb (i) (hi' : i ∈ S) : 0 < f i ∧ f i ≤ q*t ∧ d i ∣ f i := by
    have eq : f i ≡ i.2*t [MOD q] := by
      unfold f n Nat.ModEq
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right q t), Nat.add_comm, Nat.add_mul_mod_self_right]
    have he : Nat.gcd (f i) q = d i := eq.gcd_eq.trans (hc.gcd_mul_right_cancel _)
    refine ⟨?_, (lt i).le, he ▸ Nat.gcd_dvd_left (f i) q⟩
    obtain ⟨hp,hl⟩ := mem_Ico.mp (mem_product.mp hi').2
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at eq
    have ho : 0*t ≡ i.2*t [MOD q] := by simpa using eq
    have := (Nat.ModEq.cancel_right_of_coprime hc.symm ho).eq_of_lt_of_lt hq0 hl
    omega
  have hr : Set.InjOn (fun i => q*t - f i) S := by
    intro i h j k e
    apply hi h k
    change q*t - f i = q*t - f j at e
    have := lt i
    have := lt j
    omega
  have hb' (i) (h : i ∈ S) : 0 < q*t-f i ∧ q*t-f i ≤ q*t ∧ d i ∣ q*t-f i :=
    ⟨Nat.sub_pos_of_lt (lt i), Nat.sub_le _ _,
      Nat.dvd_sub (dvd_mul_of_dvd_left (Nat.gcd_dvd_right i.2 q) t) (hb i h).2.2⟩
  have hlog : 1 + Real.log ((q*t:ℕ):ℝ) ≤ 2 * (1 + Real.log q) := by
    have h := Real.log_le_log (by exact_mod_cast ht : (0:ℝ) < t)
      (by exact_mod_cast htq : (t:ℝ) ≤ q)
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    linarith
  rw [← sum_product (f := fun i : ℕ × ℕ => W q t i.1 i.2 * (Nat.gcd i.2 q : ℝ))]
  simp only [W, K, add_mul, sum_add_distrib]
  refine (add_le_add (half S f d q t hi hd hb) (half S _ d q t hr hd hb')).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) q.divisors.card)]

end Hybrid
