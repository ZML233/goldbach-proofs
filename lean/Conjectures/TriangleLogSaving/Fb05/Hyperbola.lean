import Conjectures.TriangleLogSaving.Fb05.Model

noncomputable section
namespace Band
open scoped Classical
open Finset

private def hconv : ArithmeticFunction ℝ :=
  (ArithmeticFunction.liouville : ArithmeticFunction ℝ) *
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ)

private theorem hconv_sum (x : ℕ) : hconv x = ∑ i ∈ x.divisors, lam i := by
  rw [hconv, ArithmeticFunction.coe_mul_zeta_apply]
  refine sum_congr rfl fun i hi => ?_
  rw [ArithmeticFunction.intCoe_apply, ArithmeticFunction.liouville_apply
    (Nat.pos_of_mem_divisors hi).ne', ArithmeticFunction.cardFactors_apply, lam]
  simp

private theorem hconv_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    hconv (p^k) = if Even k then 1 else 0 := by
  rw [hconv_sum, Nat.sum_divisors_prime_pow hp]
  simp only [lam, ← ArithmeticFunction.cardFactors_apply,
    ArithmeticFunction.cardFactors_apply_prime_pow hp, neg_one_geom_sum, Nat.even_add_one]
  simp only [ite_not]

private theorem hconv_square {x : ℕ} (hx : x ≠ 0) :
    (∑ i ∈ x.divisors, lam i) = if IsSquare x then 1 else 0 := by
  have h : hconv.IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_liouville.intCast.mul
      ArithmeticFunction.isMultiplicative_zeta.natCast
  rw [← hconv_sum, h.multiplicative_factorization _ hx,
    Nat.prod_factorization_eq_prod_primeFactors]
  by_cases hs : IsSquare x
  · rw [ite_eq_left hs]
    refine prod_eq_one fun p hp => ?_
    have hp' := Nat.prime_of_mem_primeFactors hp
    rw [hconv_power hp', ite_eq_left (Nat.isSquare_iff_even_factorization.mp hs p hp')]
  · rw [ite_eq_right hs]
    rw [Nat.isSquare_iff_even_factorization] at hs
    push Not at hs
    obtain ⟨p, hp, hk⟩ := hs
    replace hk := Nat.not_even_iff_odd.mpr hk
    have hm : p ∈ x.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      intro he
      exact hk (by rw [he]; exact Even.zero)
    exact prod_eq_zero hm (by rw [hconv_power hp, ite_eq_right hk])

private theorem hconv_count (n : ℕ) :
    (∑ x ∈ Icc 1 n, if IsSquare x then (1:ℝ) else 0) = (Nat.sqrt n : ℝ) := by
  have hi : Function.Injective (fun i : ℕ => i * i) := by
    intro a b h
    simpa only [Nat.sqrt_eq] using congrArg Nat.sqrt h
  have he : (Icc 1 n).filter IsSquare = (Icc 1 (Nat.sqrt n)).image (fun i => i * i) := by
    ext x
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hx, hn⟩, ⟨i, hi⟩⟩
      subst x
      exact ⟨i, ⟨Nat.pos_of_mul_pos_left hx, Nat.le_sqrt.mpr hn⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hn⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hi hi, Nat.le_sqrt.mp hn⟩, IsSquare.mul_self i⟩
  rw [← sum_filter, he, sum_const, card_image_of_injective _ hi, Nat.card_Icc]
  simp

private theorem hconv_kernel {x : ℕ} (hx : x ≠ 0) :
    (∑ p ∈ x.divisorsAntidiagonal, kernel p.1 * lam p.2) =
      lam x * Real.log x + if IsSquare x then 1 else 0 := by
  rw [Nat.sum_divisorsAntidiagonal (fun d m => kernel d * lam m),
    ← hconv_square hx, ← Nat.sum_div_divisors x lam,
    ← ArithmeticFunction.vonMangoldt_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hdiv := Nat.dvd_of_mem_divisors hd
  have hd' := Nat.pos_of_mem_divisors hd
  have hm := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hdiv) hd'
  have he : lam d * lam (x/d) = lam x := by
    rw [← lam_mul hd' hm, Nat.mul_div_cancel' hdiv]
  rw [kernel, ← he]
  ring

private def hregion (n : ℕ) :=
  ((Ioc 0 n) ×ˢ (Ioc 0 n)).filter fun p => p.1 * p.2 ∈ Icc 1 n

private theorem hregion_mem {n : ℕ} {p : ℕ × ℕ} :
    p ∈ hregion n ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 * p.2 ≤ n := by
  simp only [hregion, mem_filter, mem_product, mem_Ioc, mem_Icc]
  constructor
  · exact fun h => ⟨h.1.1.1, h.1.2.1, h.2.2⟩
  · rintro ⟨ha, hb, hab⟩
    exact ⟨⟨⟨ha, (Nat.le_mul_of_pos_right _ hb).trans hab⟩,
      hb, (Nat.le_mul_of_pos_left _ ha).trans hab⟩, Nat.mul_pos ha hb, hab⟩

private theorem hregion_sum (n : ℕ) :
    W n + (Nat.sqrt n:ℝ) = ∑ p ∈ hregion n, kernel p.1 * lam p.2 := by
  rw [W, acc, ← hconv_count, ← sum_add_distrib, hregion,
    ← sum_fiberwise_eq_sum_filter _ _ (fun p : ℕ × ℕ => p.1 * p.2)]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hx, hn⟩ := mem_Icc.mp hx
  rw [← hconv_kernel (Nat.ne_of_gt hx), Nat.divisorsAntidiagonal_eq_prod_filter_of_le
    (Nat.ne_of_gt hx) hn]

private theorem hcut_pos (n : ℕ) : 0 < D n :=
  Nat.floor_pos.mpr (Real.one_le_exp (Real.sqrt_nonneg _))

private theorem hcut_sub {c z : ℕ} (h : c ≤ z) :
    M z - M c = ∑ d ∈ Ioc c z, kernel d := by
  have hs : Icc 1 c ⊆ Icc 1 z := Icc_subset_Icc_right h
  have he : Icc 1 z \ Icc 1 c = Ioc c z := by
    ext d
    simp only [mem_sdiff, mem_Icc, mem_Ioc]
    omega
  rw [M, M, acc, acc, ← sum_sdiff_eq_sub hs, he]

private theorem hregion_left (n : ℕ) :
    (∑ p ∈ hregion n with p.1 ≤ D n, kernel p.1 * lam p.2) = part1 n := by
  have ht : ∀ p ∈ (hregion n).filter (fun p => p.1 ≤ D n), p.1 ∈ Icc 1 (D n) := by
    intro p hp
    obtain ⟨hp, hd⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(hregion_mem.mp hp).1, hd⟩
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) ht, part1]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hd, hD⟩ := mem_Icc.mp hd
  rw [L, acc, mul_sum]
  symm
  refine sum_bij (fun m _ => (d,m)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨hm, hnm⟩ := mem_Icc.mp hm
    have hdm : d * m ≤ n := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hnm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hregion_mem.mpr ⟨hd, hm, hdm⟩, hD⟩, rfl⟩
  · exact fun _ _ _ _ h => congrArg Prod.snd h
  · rintro ⟨d',m⟩ hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    change d' = d at he
    subst d'
    obtain ⟨_, hm, hdm⟩ := hregion_mem.mp (mem_filter.mp hp).1
    refine ⟨m, mem_Icc.mpr ⟨hm, (Nat.le_div_iff_mul_le hd).mpr ?_⟩, rfl⟩
    rw [mul_comm]
    exact hdm

private theorem hregion_right (n : ℕ) :
    (∑ p ∈ hregion n with ¬p.1 ≤ D n, kernel p.1 * lam p.2) = part2 n := by
  have ht : ∀ p ∈ (hregion n).filter (fun p => ¬p.1 ≤ D n),
      p.2 ∈ Icc 1 (n / D n) := by
    intro p hp
    obtain ⟨hp, hd⟩ := mem_filter.mp hp
    obtain ⟨_, hm, hdm⟩ := hregion_mem.mp hp
    refine mem_Icc.mpr ⟨hm, (Nat.le_div_iff_mul_le (hcut_pos n)).mpr ?_⟩
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (not_le.mp hd).le).trans hdm
  rw [← sum_fiberwise_of_maps_to (g := Prod.snd) ht, part2]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨hm, hmD⟩ := mem_Icc.mp hm
  have hD : D n ≤ n / m := by
    rw [Nat.le_div_iff_mul_le hm, mul_comm]
    exact (Nat.le_div_iff_mul_le (hcut_pos n)).mp hmD
  rw [hcut_sub hD, mul_sum]
  symm
  refine sum_bij (fun d _ => (d,m)) ?_ ?_ ?_ (fun d _ => mul_comm (lam m) (kernel d))
  · intro d hd
    obtain ⟨hd, hnd⟩ := mem_Ioc.mp hd
    have hdm := (Nat.le_div_iff_mul_le hm).mp hnd
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨hregion_mem.mpr ⟨(hcut_pos n).trans hd, hm, hdm⟩, not_le.mpr hd⟩, rfl⟩
  · exact fun _ _ _ _ h => congrArg Prod.fst h
  · rintro ⟨d,m'⟩ hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    change m' = m at he
    subst m'
    obtain ⟨hp, hd⟩ := mem_filter.mp hp
    exact ⟨d, mem_Ioc.mpr ⟨not_le.mp hd, (Nat.le_div_iff_mul_le hm).mpr
      (hregion_mem.mp hp).2.2⟩, rfl⟩

theorem hyperbola (n : ℕ) : W n + (Nat.sqrt n:ℝ) = part1 n + part2 n := by
  rw [hregion_sum, ← hregion_left, ← hregion_right, sum_filter_add_sum_filter_not]

end Band
end
