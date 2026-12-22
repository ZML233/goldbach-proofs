import Conjectures.Goldbach.FerrLagBalancedClass.ParityBound

/- The 4-orbit mod q is half the 2-orbit mod 3q. Decomposing the
   complete second moments by denominator pairs q with 3q, without
   choices of CRT representatives. -/
namespace LagBalanced.Cert
open Finset GoldbachLiLiuPackedHead GoldbachLiLiuCanonicalPrefix
open GoldbachLiLiuStationaryHeadArithmetic GoldbachLiLiuFourier GoldbachLiLiuResidueLimits
open GBLin.AliasPack LagBalanced.Quartic


variable {q : ℕ}

theorem coprime_three (h : ¬ 3 ∣ q) : Nat.Coprime 3 q :=
  Nat.prime_three.coprime_iff_not_dvd.mpr h

theorem binary_three_order (hn : ¬ 3 ∣ q) :
    orderOf (2 : ZMod (3*q)) = 2 * E q := by
  have he : E (3*q) = E q := by
    apply Nat.dvd_antisymm _ (period_dvd (dvd_mul_left q 3))
    apply orderOf_dvd_of_pow_eq_one
    have hq : 4 ^ E q ≡ 1 [MOD q] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      exact pow_orderOf_eq_one _
    have h3 : 4 ^ E q ≡ 1 [MOD 3] := by
      simpa only [one_pow] using (show 4 ≡ 1 [MOD 3] by decide).pow (E q)
    have hh := (Nat.modEq_and_modEq_iff_modEq_mul (coprime_three hn)).mp ⟨h3,hq⟩
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh
  have hd : 2 ∣ orderOf (2 : ZMod (3*q)) := by
    have h3 : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
    conv => lhs; rw [← h3]
    apply orderOf_dvd_of_pow_eq_one
    have hu := congrArg (ZMod.castHom (dvd_mul_right 3 q) (ZMod 3))
      (pow_orderOf_eq_one (2 : ZMod (3*q)))
    simpa only [map_pow, map_ofNat, map_one] using hu
  rw [← he, E, show (4 : ZMod (3*q)) = 2^2 by norm_num,
    orderOf_pow_of_dvd (by decide : (2 : ℕ) ≠ 0) hd, Nat.mul_div_cancel' hd]

theorem divs_three (ho : Odd q) :
    (3*q).divisors = q.divisors ∪ q.divisors.image (fun d => 3*d) := by
  have hq := ho.pos
  have hz : 3*q ≠ 0 := by positivity
  ext d
  rw [mem_union, mem_image, Nat.mem_divisors, Nat.mem_divisors]
  constructor
  · rintro ⟨hd,_⟩
    by_cases h : 3 ∣ d
    · obtain ⟨j,rfl⟩ := h
      have hj := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hd
      exact Or.inr ⟨j, Nat.mem_divisors.mpr ⟨hj,hq.ne'⟩,rfl⟩
    · exact Or.inl ⟨(coprime_three h).symm.dvd_of_dvd_mul_left hd, hq.ne'⟩
  · rintro (⟨hd,_⟩|⟨j,hj,rfl⟩)
    · exact ⟨dvd_mul_of_dvd_right hd _,hz⟩
    · exact ⟨Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp hj).1,hz⟩

theorem sum_three (ho : Odd q) (hn : ¬ 3 ∣ q) (f : ℕ → ℝ) :
    (∑ d ∈ (3*q).divisors, f d) = ∑ d ∈ q.divisors, (f d + f (3*d)) := by
  have hd : Disjoint q.divisors (q.divisors.image (fun d => 3*d)) := by
    rw [disjoint_left]
    intro d hd h3
    obtain ⟨k,_,rfl⟩ := mem_image.mp h3
    exact hn (dvd_trans (dvd_mul_right _ _) (Nat.mem_divisors.mp hd).1)
  have hi : Set.InjOn (fun d : ℕ => 3*d) (q.divisors : Set ℕ) :=
    fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) he
  rw [divs_three ho, sum_union hd, sum_image hi, sum_add_distrib]

theorem triple_prim (ho : Odd q) (hn : ¬ 3 ∣ q) :
    prim q 1 + prim (3*q) 1 = 3/2 * prim4 Ftwo q := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    have hm : q ∈ q.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, ho.pos.ne'⟩
    have h3 : Odd (3*q) := (by decide : Odd 3).mul ho
    have he : (∑ d ∈ q.divisors, (prim d 1 + prim (3*d) 1)) =
        ∑ d ∈ q.divisors, 3/2 * prim4 Ftwo d := by
      have hfour : raw4 Ftwo q = (q : ℝ) / E q := Quartic.raw_one ho (h := E q) rfl
      rw [← sum_three ho hn (fun d => prim d 1), ← GBLin.AliasPack.raw_eq_sum h3 1,
        GBLin.AliasPack.raw_one h3 (binary_three_order hn), ← mul_sum,
        ← Quartic.raw_eq_sum ho, hfour]
      push_cast
      ring
    have he' : (∑ d ∈ q.divisors.erase q, (prim d 1 + prim (3*d) 1)) =
        ∑ d ∈ q.divisors.erase q, 3/2 * prim4 Ftwo d := by
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨hdn,hm'⟩ := mem_erase.mp hd
      have hdq := (Nat.mem_divisors.mp hm').1
      exact ih d ((Nat.le_of_dvd ho.pos hdq).lt_of_ne hdn) (ho.of_dvd_nat hdq)
        (fun h => hn (dvd_trans h hdq))
    rw [← add_sum_erase _ _ hm, ← add_sum_erase _ _ hm, he'] at he
    exact add_right_cancel he

theorem K_eq (ho : Odd q) (hn : ¬ 3 ∣ q) :
    K q = 18/5 * (prim q 1 / (q.totient : ℝ)^2 +
      prim (3*q) 1 / ((3*q).totient : ℝ)^2) := by
  have he : prim (3*q) 1 = 3/2 * prim4 Ftwo q - prim q 1 := by
    linarith only [triple_prim ho hn]
  rw [K, Nat.totient_mul (coprime_three hn), show (3:ℕ).totient = 2 by decide, he]
  push_cast
  ring

end LagBalanced.Cert
