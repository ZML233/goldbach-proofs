import Conjectures.TwinPrimes.F3bgcFlatSliceTypeOneAndPnt.PrimeSums

/-
SPDX-License-Identifier: Apache-2.0
Comparison sums on the full monic space. A divisor supported on e
is written as a square times a squarefree divisor of e.
-/

open Polynomial Finset
open scoped Classical
noncomputable section
namespace FlatThree

variable {p q d e F B J : R} {D n k m : ℕ}

theorem full_mult (hd : d.Monic) (h : d.natDegree ≤ n) :
    ((M n).filter fun F => d ∣ F) = (M (n-d.natDegree)).image (d * ·) := by
  have h₀ : d ∈ M d.natDegree := mMem.mpr ⟨hd,rfl⟩
  ext F
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨hF,hh⟩
    exact ⟨F/d,mDiv hF h₀ hh,EuclideanDomain.mul_div_cancel' hd.ne_zero hh⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨Nat.add_sub_of_le h ▸ mMul h₀ ha,dvd_mul_right _ _⟩

theorem full_count (hd : d.Monic) (h : d.natDegree ≤ n) :
    ((M n).filter fun F => d ∣ F).card = 3^(n-d.natDegree) := by
  rw [full_mult hd h,card_image_of_injective _ (fun _ _ => mul_left_cancel₀ hd.ne_zero),mCard]

theorem mu_cop (hp : p.Monic) (hq : q.Monic) (hc : IsCoprime p q) : mu (p*q) = mu p * mu q := by
  rw [monic_ufd (hp.mul hq),monic_ufd hp,monic_ufd hq,Wave152A.moeb,Wave152A.moeb,
    Wave152A.moeb,hc.isRelPrime.moebius_mul, Int.cast_mul]

def supported (e p : R) : Prop := ∃ j : ℕ, p ∣ e^j

def smoothSet (e : R) (m : ℕ) :=
  (V (m+1)).filter (fun p => p.Monic ∧ supported e p)

theorem smooth_mem : p ∈ smoothSet e m ↔ p.Monic ∧ p.natDegree ≤ m ∧ supported e p := by
  rw [smoothSet,mem_filter]
  exact ⟨fun h => ⟨h.2.1,Nat.le_of_lt_succ (vLt h.1 h.2.1.ne_zero),h.2.2⟩,
    fun h => ⟨vOfLe h.2.1,h.1,h.2.2⟩⟩

theorem smooth_count (hs : Small n k) (he : e.Monic) (hd : e.natDegree ≤ 20*n) (m : ℕ) :
    (smoothSet e m).card ≤ 3^(m/2+1+k) := by
  let T := V (m/2+1) ×ˢ divs e
  have hi : smoothSet e m ⊆ T.image (fun z => z.1^2*z.2) := by
    intro p hp
    obtain ⟨hm,hdeg,j,hj⟩ := smooth_mem.mp hp
    obtain ⟨s,v,h₁,h₂,hsv⟩ := square_part hm.ne_zero
    have hv := (h₁.pow 2).of_mul_monic_left (show (s^2*v).Monic from hsv ▸ hm)
    have hv' : v ∣ p := ⟨s^2,hsv.trans (mul_comm _ _)⟩
    have hdegx := congrArg natDegree hsv
    rw [(h₁.pow 2).natDegree_mul hv,natDegree_pow] at hdegx
    refine mem_image.mpr ⟨(s,v),mem_product.mpr ⟨vOfLe (by dsimp; omega),?_⟩,hsv.symm⟩
    exact (div_mem he.ne_zero).mpr
      ⟨hv,h₂.isRadical j _ (hv'.trans hj)⟩
  refine (card_le_card hi).trans (card_image_le.trans ?_)
  unfold T
  rw [card_product,vCard,pow_add _ _ k]
  exact Nat.mul_le_mul_left _ (hs.div _ he.ne_zero hd)

theorem supported_part (he : e.Monic) (hF : F.Monic) :
    ∃ s q : R, s.Monic ∧ q.Monic ∧ supported e s ∧ IsCoprime e q ∧ F = s*q := by
  let S := (divs F).filter (supported e)
  have h₁ : (1:R) ∈ S := mem_filter.mpr
    ⟨(div_mem hF.ne_zero).mpr ⟨monic_one,one_dvd _⟩,0,one_dvd _⟩
  obtain ⟨s,hs,hmax⟩ := S.exists_max_image natDegree ⟨1,h₁⟩
  obtain ⟨hm,q,rfl⟩ := (div_mem hF.ne_zero).mp (mem_filter.mp hs).1
  obtain ⟨j,hj⟩ := (mem_filter.mp hs).2
  have hq := hm.of_mul_monic_left hF
  refine ⟨s,q,hm,hq,⟨j,hj⟩,?_,rfl⟩
  apply isCoprime_of_prime_dvd (fun h => he.ne_zero h.1)
  intro P hP ha hb
  have hpn := monic_normalize hP.ne_zero
  have hd : s*normalize P ∈ S := by
    refine mem_filter.mpr ⟨(div_mem hF.ne_zero).mpr
      ⟨hm.mul hpn,mul_dvd_mul_left _ (normalize_dvd_iff.mpr hb)⟩,j+1,?_⟩
    rw [pow_succ]
    exact mul_dvd_mul hj (normalize_dvd_iff.mpr ha)
  have hh := hmax _ hd
  rw [hm.natDegree_mul hpn,natDegree_normalize] at hh
  have := FqtBezoutUnitsAndProgressionAvgAux.irreducible_natDegree_pos hP.irreducible
  omega

theorem smooth_divs (hs : p.Monic) (hq : q.Monic) (hp : supported e p) (hc : IsCoprime e q)
    (hm : (p*q).natDegree = m) :
    ((smoothSet e m).filter fun B => B ∣ p*q) = divs p := by
  ext B
  rw [mem_filter,smooth_mem,div_mem hs.ne_zero]
  constructor
  · rintro ⟨⟨hB,_,j,hj⟩,hd⟩
    exact ⟨hB,(hc.pow_left.of_isCoprime_of_dvd_left hj).dvd_of_dvd_mul_right hd⟩
  · rintro ⟨hB,hd⟩
    obtain ⟨j,hj⟩ := hp
    have hd' := dvd_mul_of_dvd_left hd q
    exact ⟨⟨hB,hm ▸ natDegree_le_of_dvd hd' (hs.mul hq).ne_zero,j,hd.trans hj⟩,hd'⟩

theorem smooth_sum (hs : p.Monic) (hq : q.Monic) (hp : supported e p) (hc : IsCoprime e q) :
    ∑ B ∈ divs p, mu (p*q/B) = mu q * (if p = 1 then 1 else 0) := by
  obtain ⟨j,hj⟩ := hp
  have hcop := hc.pow_left.of_isCoprime_of_dvd_left hj
  have hdiv (B : R) (h : B ∈ divs p) : p/B ∈ divs p ∧ p/(p/B) = B := by
    obtain ⟨hm,hd⟩ := (div_mem hs.ne_zero).mp h
    obtain ⟨hi,he,_⟩ := mon_div hs hm hd
    exact ⟨(div_mem hs.ne_zero).mpr ⟨hi,B,he.symm.trans (mul_comm _ _)⟩,div_div hs hm hd⟩
  rw [← mu_divs hs,mul_sum]
  refine sum_bij (fun B _ => p/B) (fun B h => (hdiv B h).1) ?_ ?_ ?_
  · exact fun a ha b hb he => (hdiv _ ha).2.symm.trans ((congrArg (p / ·) he).trans (hdiv _ hb).2)
  · exact fun a ha => ⟨p/a,(hdiv a ha).1,(hdiv a ha).2⟩
  intro B hB
  obtain ⟨hm,hd⟩ := (div_mem hs.ne_zero).mp hB
  obtain ⟨hv,he,_⟩ := mon_div hs hm hd
  have he' : q*(p/B) = p*q/B := by
    apply EuclideanDomain.eq_div_of_mul_eq_left hm.ne_zero
    linear_combination q*he
  obtain ⟨_,hh⟩ := (div_mem hs.ne_zero).mp (hdiv _ hB).1
  rw [← he',mu_cop hq hv (hcop.symm.of_isCoprime_of_dvd_right hh)]

theorem mu_smooth (he : e.Monic) (hF : F ∈ M m) : mu (e*F) =
    mu e * ∑ B ∈ smoothSet e m, if B ∣ F then mu (F/B) else 0 := by
  obtain ⟨hF',hm⟩ := mMem.mp hF
  obtain ⟨s,q,hs,hq,hp,hc,rfl⟩ := supported_part he hF'
  rw [← sum_filter,smooth_divs hs hq hp hc hm,smooth_sum hs hq hp hc]
  by_cases h : s = 1
  · rw [ite_eq_left h,mul_one,h,one_mul,mu_cop he hq hc]
  · have hsf : ¬Squarefree (e*(s*q)) := by
      intro ht
      obtain ⟨j,hj⟩ := hp
      have hu := (squarefree_mul_iff.mp ht).1.isCoprime.pow_left.isUnit_of_dvd' hj
        (dvd_mul_right s q)
      exact h (hs.isUnit_iff.mp hu)
    rw [ite_eq_right h,mul_zero,mul_zero,mu_sf,ite_eq_right hsf]

theorem full_sum (hd : d.Monic) (h : d.natDegree ≤ n) (g : R → ℝ) :
    ∑ F ∈ M n, (if d ∣ F then g F else 0) = ∑ F ∈ M (n-d.natDegree), g (d*F) := by
  rw [← sum_filter,full_mult hd h,sum_image (fun _ _ _ _ => mul_left_cancel₀ hd.ne_zero)]

theorem mu_quotient (hB : B.Monic) (hd : B.natDegree ≤ m) :
    |∑ F ∈ M m, if B ∣ F then mu (F/B) else 0| ≤ (3:ℝ)^1 := by
  rw [full_sum hB hd (fun F => mu (F/B))]
  have hh (F : R) : B*F/B = F :=
    (EuclideanDomain.eq_div_of_mul_eq_left hB.ne_zero (mul_comm F B)).symm
  simp only [hh]
  by_cases h : 2 ≤ m-B.natDegree
  · rw [mu_total _ h,abs_zero]; positivity
  refine (abs_sum_card _ _ (fun _ _ => mu_le _)).trans ?_
  rw [mCard]
  push_cast
  exact rPow (by omega)

theorem reduce_unit {x a y : ℝ} (ha : |a| ≤ 1) (hx : |x| ≤ y) : |a*x| ≤ y := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg x) ha).trans hx

theorem full_mu (hs : Small n k) (he : e.Monic) (hd : e.natDegree ≤ 20*n) (m : ℕ) :
    |∑ F ∈ M m, mu (e*F)| ≤ (3:ℝ)^(m/2+1+k+1) := by
  rw [sum_congr rfl (fun _ h => mu_smooth he h),← mul_sum,sum_comm]
  exact reduce_unit (mu_le e) (abs_sum_bound (smooth_count hs he hd m)
    (fun _ h => mu_quotient (smooth_mem.mp h).1 (smooth_mem.mp h).2.1) le_rfl)

theorem full_high (hs : Small n k) (hn : 100000*k ≤ n) (hD : D ≤ n/2) :
    |highPiece (M n) D| ≤ (3:ℝ)^(n-8*k) := by
  have := hs.big
  refine abs_sum_bound (mCard D).le (j := (n-D)/2+1+k+1) ?_ (by omega)
  intro d hd
  obtain ⟨hm,he⟩ := mMem.mp hd
  rw [full_sum hm (by omega) mu,he]
  exact reduce_unit (mu_le _) (full_mu hs hm (by omega) _)

theorem poly_real (hs : Small n k) {m : ℕ} (hm : m ≤ n) : (m:ℝ) ≤ (3:ℝ)^k := by
  exact_mod_cast (show m ≤ n+1 by omega).trans hs.poly

theorem high_bound (hs : Small n k) {s : Finset R}
    (hk : 8*k ≤ m) (h : ∀ D ≤ n/2, |highPiece s D| ≤ (3:ℝ)^(m-8*k)) :
    |highTotal n s| ≤ (3:ℝ)^(m-6*k) := by
  refine abs_sum_bound (i := k) (j := k+(m-8*k)) ?_ ?_ (by omega)
  · rw [card_range]
    exact le_trans (by omega) hs.poly
  intro D hD
  have hd := mem_range.mp hD
  rw [abs_mul,Nat.abs_cast,pow_add]
  exact mul_le_mul (poly_real hs (by omega)) (h D (by omega)) (abs_nonneg _) (by positivity)

open FqtBezoutUnitsAndProgressionAvgAux (Λ lambda_pow lambda_eq_zero_of_not_prime_pow
  irreducible_natDegree_pos sum_mon_lambda)

def powers (n : ℕ) := (V (n/2+1) ×ˢ range (n+1)).image (fun z => z.1^z.2)

theorem power_card (hs : Small n k) : (powers n).card ≤ 3^(n/2+1+k) := by
  refine card_image_le.trans ?_
  rw [card_product,vCard,card_range,pow_add _ _ k]
  exact Nat.mul_le_mul_left _ hs.poly

def gapPrime (n : ℕ) (F : R) := (if Irreducible F then (n:ℝ) else 0) - Λ F

theorem power_support (hF : F ∈ M n) (h : gapPrime n F ≠ 0) :
    F ∈ powers n ∧ |gapPrime n F| ≤ (n:ℝ) := by
  obtain ⟨hm,hd⟩ := mMem.mp hF
  have hi : ¬Irreducible F := by
    intro hp
    have hh := lambda_pow hm hp (le_refl 1)
    rw [pow_one,hd] at hh
    exact h (by rw [gapPrime,ite_eq_left hp,hh,sub_self])
  rw [gapPrime,ite_eq_right hi,zero_sub] at h ⊢
  have hv : ∃ p : R, p.Monic ∧ Irreducible p ∧ ∃ j : ℕ, 1 ≤ j ∧ F = p^j := by
    by_contra hc
    exact h (by rw [lambda_eq_zero_of_not_prime_pow hc,neg_zero])
  obtain ⟨p,hp,hp',j,hj,rfl⟩ := hv
  have h₁ : 2 ≤ j := by
    by_contra! h₁
    exact hi (by rw [show j = 1 by omega,pow_one]; exact hp')
  rw [natDegree_pow] at hd
  have h₂ := Nat.mul_le_mul_right p.natDegree h₁
  have h₃ := Nat.mul_le_mul_left j (irreducible_natDegree_pos hp')
  refine ⟨mem_image.mpr ⟨(p,j),mem_product.mpr
    ⟨vOfLe (by dsimp; omega),mem_range.mpr (by dsimp; omega)⟩,rfl⟩,?_⟩
  rw [lambda_pow hp hp' hj,abs_neg,Nat.abs_cast]
  exact_mod_cast (show p.natDegree ≤ n by omega)

theorem full_prime (hs : Small n k) (hn : 100000*k ≤ n) :
    |(n:ℝ) * (primeSet (M n)).card - 3^n| ≤ (3:ℝ)^(n-6*k) := by
  have hΛ : ∑ F ∈ M n, Λ F = (3:ℝ)^n := by
    rw [M_eq,sum_mon_lambda hs.pos,ZMod.card,Nat.cast_ofNat]
  have he : (n:ℝ) * (primeSet (M n)).card - 3^n = ∑ F ∈ M n, gapPrime n F := by
    rw [primeSet,← sum_boole,mul_sum,← hΛ,← sum_sub_distrib]
    exact sum_congr rfl fun F _ => by unfold gapPrime; split_ifs <;> simp
  let s := (M n).filter fun F => gapPrime n F ≠ 0
  have hh : s ⊆ powers n := fun F h => (power_support (mem_filter.mp h).1 (mem_filter.mp h).2).1
  have hd : ∑ F ∈ s, gapPrime n F = ∑ F ∈ M n, gapPrime n F :=
    sum_subset (filter_subset _ _) (fun _ h hn => Classical.byContradiction fun h' => hn (mem_filter.mpr ⟨h,h'⟩))
  rw [he,← hd]
  exact abs_sum_bound ((card_le_card hh).trans (power_card hs)) (fun F h =>
    (power_support (mem_filter.mp h).1 (mem_filter.mp h).2).2.trans (poly_real hs le_rfl))
    (by have := hs.big; omega)

end FlatThree
