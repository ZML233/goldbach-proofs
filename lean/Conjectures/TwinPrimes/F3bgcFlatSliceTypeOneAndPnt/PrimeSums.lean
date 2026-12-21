import Conjectures.TwinPrimes.F3bgcFlatSliceTypeOneAndPnt.Signed
import Conjectures.TwinPrimes.FqMoebiusInverseLiouvilleSieve

/-
SPDX-License-Identifier: Apache-2.0
A balanced divisor identity for the prime count. The short range
contains a squarefree indicator, and the other range is signed.
-/

open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace FlatThree
open FqtBezoutUnitsAndProgressionAvgAux (irreducible_natDegree_pos exists_monic_irreducible_dvd)

variable {p q d e F J : R} {D n k m : ℕ}

theorem mMul (hp0 : p ∈ M n) (hq0 : q ∈ M m) : p*q ∈ M (n+m) := by
  obtain ⟨hp,rfl⟩ := mMem.mp hp0
  obtain ⟨hq,rfl⟩ := mMem.mp hq0
  exact mMem.mpr ⟨hp.mul hq,hp.natDegree_mul hq⟩

theorem mon_div (hp : p.Monic) (hd : d.Monic) (h : d ∣ p) :
    (p/d).Monic ∧ d*(p/d) = p ∧ d.natDegree + (p/d).natDegree = p.natDegree := by
  have he := EuclideanDomain.mul_div_cancel' hd.ne_zero h
  have hm := hd.of_mul_monic_left (he.symm ▸ hp : (d*(p/d)).Monic)
  exact ⟨hm,he,(hd.natDegree_mul hm).symm.trans (congrArg natDegree he)⟩

theorem mDiv (hp0 : p ∈ M n) (hd0 : d ∈ M D) (h : d ∣ p) : p/d ∈ M (n-D) := by
  obtain ⟨hp,rfl⟩ := mMem.mp hp0
  obtain ⟨hd,rfl⟩ := mMem.mp hd0
  obtain ⟨hm,_,he⟩ := mon_div hp hd h
  exact mMem.mpr ⟨hm,by omega⟩

theorem div_div (hp : p.Monic) (hd : d.Monic) (h : d ∣ p) : p/(p/d) = d := by
  obtain ⟨hm,he,_⟩ := mon_div hp hd h
  exact (EuclideanDomain.eq_div_of_mul_eq_left hm.ne_zero he).symm

theorem monic_ufd (hp : p.Monic) : mu p = (Wave152A.moeb p : ℝ) := by
  rw [mu_sf,Wave152A.moeb]
  split
  · rename_i hs
    rw [hs.moebius_eq,lam_fac hp,normalizedFactors,Multiset.card_map]
    push_cast
    rfl
  · rw [moebius_of_not_squarefree ‹_›,Int.cast_zero]

theorem mu_one : mu 1 = 1 := by rw [monic_ufd monic_one,Wave152A.moeb_one,Int.cast_one]

theorem mu_prime (hm : p.Monic) (hp : Irreducible p) : mu p = -1 := by
  rw [monic_ufd hm,Wave152A.moeb,hp.moebius_eq,Int.cast_neg,Int.cast_one]

theorem mu_divs (hp : p.Monic) : ∑ d ∈ divs p, mu d = if p = 1 then 1 else 0 := by
  have he : divs p = (Wave152A.MDle p.natDegree).filter fun d => d ∣ p := by
    ext d
    rw [div_mem hp.ne_zero,mem_filter,Wave152A.mem_MDle]
    exact ⟨fun h => ⟨⟨h.1,natDegree_le_of_dvd h.2 hp.ne_zero⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have h (d : R) (hd : d ∈ divs p) := monic_ufd ((div_mem hp.ne_zero).mp hd).1
  rw [sum_congr rfl h,← Int.cast_sum,he,sum_filter,Wave152A.sum_moebius_divisors hp]
  split <;> simp

theorem mu_total (n : ℕ) (hn : 2 ≤ n) : ∑ p ∈ M n, mu p = 0 := by
  have he : M n = Wave152A.MD n := by ext p; rw [mMem,Wave152A.mem_MD]
  have h (p : R) (hp : p ∈ M n) := monic_ufd (mMem.mp hp).1
  rw [sum_congr rfl h,← Int.cast_sum,he]
  exact_mod_cast Wave152A.totalSum_eq_zero (F := ZMod 3) n hn

def sfFlag (F : R) : ℝ := if Squarefree F then 1 else 0

theorem sf_expand (hF0 : F ∈ M n) :
    sfFlag F = ∑ j ∈ range (n/2+1), ∑ J ∈ sfM j, if J^2 ∣ F then mu J else 0 := by
  obtain ⟨hF,rfl⟩ := mMem.mp hF0
  have he := congrArg (Int.cast (R := ℝ)) (Wave152A.sq2_eq_squarefree _ _ hF rfl)
  rw [Wave152A.sq2,Int.cast_sum] at he
  have hflag : sfFlag F = Int.cast (R := ℝ) (if Squarefree F then (1:ℤ) else 0) := by
    unfold sfFlag
    split_ifs <;> simp
  rw [hflag,← he]
  have hmap (J : R) (hJ : J ∈ Wave152A.MDle (F.natDegree/2)) :
      J.natDegree ∈ range (F.natDegree/2+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Wave152A.mem_MDle.mp hJ).2)
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun j hj => ?_
  have hh : ((Wave152A.MDle (F := ZMod 3) (F.natDegree/2)).filter fun J =>
      J.natDegree = j) = M j := by
    ext J
    rw [mem_filter,Wave152A.mem_MDle,mMem]
    have := mem_range.mp hj
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
  rw [hh,sfM,sum_filter]
  refine sum_congr rfl fun J hJ => ?_
  have hm := monic_ufd (mMem.mp hJ).1
  split_ifs with hd hs hs
  · exact hm.symm
  · rw [← hm,mu_sf,ite_eq_right hs]
  all_goals simp

theorem sf_mu_mul (hp : p.Monic) (hq : q.Monic) (hs : Squarefree (p*q)) :
    mu (p*q) = mu p * mu q := by
  have ht := squarefree_mul_iff.mp hs
  rw [mu_sf,ite_eq_left hs,mu_sf,ite_eq_left ht.2.1,mu_sf,ite_eq_left ht.2.2,lam_mul hp hq]

theorem split_sign (hp : p.Monic) (hq : q.Monic) :
    mu p * sfFlag (p*q) = mu q * mu (p*q) := by
  unfold sfFlag
  split
  · rename_i hs
    have ht := (squarefree_mul_iff.mp hs).2.2
    rw [sf_mu_mul hp hq hs,mu_sf q,ite_eq_left ht,mul_one,mul_left_comm,lam_sq hq,mul_one]
  · rw [mu_sf (p*q),ite_eq_right ‹_›,mul_zero,mul_zero]

theorem divs_peel (hp : p.Monic) (hi : Irreducible p) (hq : q.Monic) (hs : Squarefree (p*q)) :
    divs (p*q) = divs q ∪ (divs q).image (p * ·) ∧
      Disjoint (divs q) ((divs q).image (p * ·)) := by
  have hn : ¬ p ∣ q := fun h => hi.not_isUnit (hs p (mul_dvd_mul_left p h))
  constructor
  · ext d
    rw [div_mem (hp.mul hq).ne_zero,mem_union,mem_image,div_mem hq.ne_zero]
    constructor
    · rintro ⟨hd,hd'⟩
      by_cases h : p ∣ d
      · obtain ⟨a,rfl⟩ := h
        exact .inr ⟨a,(div_mem hq.ne_zero).mpr
          ⟨hp.of_mul_monic_left hd,(mul_dvd_mul_iff_left hp.ne_zero).mp hd'⟩,rfl⟩
      · exact .inl ⟨hd,(hi.isRelPrime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd'⟩
    · rintro (⟨hd,h⟩|⟨a,ha,rfl⟩)
      · exact ⟨hd,dvd_mul_of_dvd_right h _⟩
      obtain ⟨ha,h⟩ := (div_mem hq.ne_zero).mp ha
      exact ⟨hp.mul ha,mul_dvd_mul_left p h⟩
  · refine disjoint_left.mpr fun d hd hh => ?_
    obtain ⟨a,_,rfl⟩ := mem_image.mp hh
    exact hn ((dvd_mul_right _ _).trans ((div_mem hq.ne_zero).mp hd).2)

def testWeight (n : ℕ) (d : R) : ℝ := mu d * ((n:ℝ)-d.natDegree)

theorem test_peel (hp : p.Monic) (hi : Irreducible p) (hq : q.Monic)
    (hs : Squarefree (p*q)) (n : ℕ) :
    ∑ d ∈ divs (p*q), testWeight n d = (p.natDegree:ℝ) * (if q = 1 then 1 else 0) := by
  obtain ⟨he,hd⟩ := divs_peel hp hi hq hs
  have hin : Function.Injective (p * ·) := fun _ _ => mul_left_cancel₀ hp.ne_zero
  rw [he,sum_union hd,sum_image hin.injOn,← sum_add_distrib,← mu_divs hq,mul_sum]
  refine sum_congr rfl fun d h => ?_
  obtain ⟨hm,h⟩ := (div_mem hq.ne_zero).mp h
  have hsf := Squarefree.squarefree_of_dvd (mul_dvd_mul_left p h) hs
  rw [testWeight,testWeight,sf_mu_mul hp hm hsf,mu_prime hp hi,hp.natDegree_mul hm]
  push_cast
  ring

theorem test_prime (hn : 0 < n) (hF0 : F ∈ M n) :
    (∑ d ∈ divs F, testWeight n d) * sfFlag F =
      if Irreducible F then (n:ℝ) else 0 := by
  obtain ⟨hF,rfl⟩ := mMem.mp hF0
  by_cases hs : Squarefree F
  · rw [sfFlag,ite_eq_left hs,mul_one]
    obtain ⟨p,hp,hi,q,rfl⟩ := exists_monic_irreducible_dvd hF hn
    have hq := hp.of_mul_monic_left hF
    rw [test_peel hp hi hq hs]
    by_cases h : q = 1
    · simp [h,hi]
    have hh : ¬Irreducible (p*q) := fun hi' => h (hq.isUnit_iff.mp
      ((hi'.isUnit_or_isUnit rfl).resolve_left hi.not_isUnit))
    rw [ite_eq_right h,mul_zero,ite_eq_right hh]
  have hi : ¬Irreducible F := fun hi => hs hi.squarefree
  rw [sfFlag,ite_eq_right hs,mul_zero,ite_eq_right hi]

def shortDivs (F : R) (m : ℕ) := (divs F).filter fun d => d.natDegree < m

theorem by_degree (hF : F.Monic) (m : ℕ) (g : R → ℝ) :
    ∑ d ∈ shortDivs F m, g d =
      ∑ i ∈ range m, ∑ d ∈ M i, if d ∣ F then g d else 0 := by
  have hmap (d : R) (hd : d ∈ shortDivs F m) : d.natDegree ∈ range m :=
    mem_range.mpr (mem_filter.mp hd).2
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext d
  rw [mem_filter,shortDivs,mem_filter,div_mem hF.ne_zero,mem_filter,mMem]
  exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.1.2⟩,
    fun h => ⟨⟨⟨h.1.1,h.2⟩,h.1.2.symm ▸ mem_range.mp hi⟩,h.1.2⟩⟩

theorem test_switch (hF : F ∈ M n) :
    ∑ d ∈ (divs F).filter (fun d => ¬d.natDegree < n/2+1), testWeight n d * sfFlag F =
      ∑ e ∈ shortDivs F ((n+1)/2), (e.natDegree:ℝ) * (mu e * mu F) := by
  obtain ⟨hm,hdeg⟩ := mMem.mp hF
  have hdiv (d : R) (hd : d ∈ divs F) :
      F/d ∈ divs F ∧ d*(F/d) = F ∧ d.natDegree+(F/d).natDegree = n ∧ F/(F/d) = d := by
    obtain ⟨h₁,h₂⟩ := (div_mem hm.ne_zero).mp hd
    obtain ⟨h₃,h₄,h₅⟩ := mon_div hm h₁ h₂
    exact ⟨(div_mem hm.ne_zero).mpr ⟨h₃,⟨d,h₄.symm.trans (mul_comm _ _)⟩⟩,h₄,h₅.trans hdeg,div_div hm h₁ h₂⟩
  refine sum_bij (fun d _ => F/d) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd',hs⟩ := mem_filter.mp hd
    obtain ⟨h₁,_,h₂,_⟩ := hdiv _ hd'
    exact mem_filter.mpr ⟨h₁,by omega⟩
  · intro a ha b hb he
    exact (hdiv _ (mem_filter.mp ha).1).2.2.2.symm.trans
      ((congrArg (F / ·) he).trans (hdiv _ (mem_filter.mp hb).1).2.2.2)
  · intro e he
    obtain ⟨he',hs⟩ := mem_filter.mp he
    obtain ⟨h₁,_,h₂,h₃⟩ := hdiv _ he'
    exact ⟨F/e,mem_filter.mpr ⟨h₁,by omega⟩,h₃⟩
  · intro d hd
    have h := (mem_filter.mp hd).1
    obtain ⟨h₁,he,h₂,_⟩ := hdiv _ h
    have hw := split_sign ((div_mem hm.ne_zero).mp h).1 ((div_mem hm.ne_zero).mp h₁).1
    rw [he] at hw
    have hh : (n:ℝ)-d.natDegree = ((F/d).natDegree:ℝ) := by
      rw [sub_eq_iff_eq_add,add_comm]
      exact_mod_cast h₂.symm
    rw [testWeight,hh,mul_right_comm,hw,mul_comm]

def primeSet (s : Finset R) := @Finset.filter R (fun p => Irreducible p) (Classical.decPred _) s

def lowPiece (s : Finset R) (D : ℕ) : ℝ :=
  ∑ d ∈ sfM D, mu d * ∑ F ∈ s, if d ∣ F then sfFlag F else 0

def highPiece (s : Finset R) (D : ℕ) : ℝ :=
  ∑ d ∈ M D, mu d * ∑ F ∈ s, if d ∣ F then mu F else 0

def lowTotal (n : ℕ) (s : Finset R) : ℝ :=
  ∑ D ∈ range (n/2+1), ((n:ℝ)-D) * lowPiece s D

def highTotal (n : ℕ) (s : Finset R) : ℝ :=
  ∑ D ∈ range ((n+1)/2), (D:ℝ) * highPiece s D

variable {s : Finset R}

theorem low_total_eq (hs : ∀ F ∈ s, F ∈ M n) :
    lowTotal n s = ∑ F ∈ s, ∑ d ∈ shortDivs F (n/2+1), testWeight n d * sfFlag F := by
  have he (F : R) (hF : F ∈ s) := by_degree (mMem.mp (hs F hF)).1 (n/2+1)
    (fun d => testWeight n d * sfFlag F)
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun D _ => ?_
  rw [lowPiece,sfM,sum_filter,mul_sum,sum_comm (s := s)]
  refine sum_congr rfl fun d hd => ?_
  have he := (mMem.mp hd).2
  by_cases h : Squarefree d
  · rw [ite_eq_left h,mul_sum,mul_sum]
    refine sum_congr rfl fun F _ => ?_
    rw [testWeight,he]
    split <;> ring
  rw [ite_eq_right h,mul_zero]
  symm
  exact sum_eq_zero fun F _ => by simp [testWeight,mu_sf,h]

theorem high_total_eq (hs : ∀ F ∈ s, F ∈ M n) :
    highTotal n s = ∑ F ∈ s, ∑ d ∈ shortDivs F ((n+1)/2), (d.natDegree:ℝ) * (mu d * mu F) := by
  have he (F : R) (hF : F ∈ s) := by_degree (mMem.mp (hs F hF)).1 ((n+1)/2)
    (fun d => (d.natDegree:ℝ) * (mu d * mu F))
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun D _ => ?_
  rw [highPiece,mul_sum,sum_comm (s := s)]
  refine sum_congr rfl fun d hd => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun F _ => ?_
  rw [(mMem.mp hd).2]
  split <;> simp

theorem prime_identity (hn : 0 < n) (hs : ∀ F ∈ s, F ∈ M n) :
    (n:ℝ) * (primeSet s).card = lowTotal n s + highTotal n s := by
  rw [low_total_eq hs,high_total_eq hs,← sum_add_distrib,primeSet,← sum_boole,mul_sum]
  refine sum_congr rfl fun F hF => ?_
  rw [← test_switch (hs F hF),shortDivs,sum_filter_add_sum_filter_not,← sum_mul,
    test_prime hn (hs F hF)]
  split <;> simp

end FlatThree
