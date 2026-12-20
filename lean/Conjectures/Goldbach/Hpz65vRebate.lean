import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz65vRebate : (by
  classical
  exact
    ∀ (n M : ℕ) (w : ℕ → ℚ), 0 < n → n ≤ M →
      let S := n.primeFactors
      (∀ p ∈ S, 0 ≤ w p ∧ w p ≤ 2) →
      let a := fun p => max 0 (w p - 1)
      let B := ∏ p ∈ S, min 1 (w p)
      let A := fun T : Finset ℕ => ∏ p ∈ T, a p
      let mu := fun T : Finset ℕ => A T * ∏ p ∈ S \ T, (1 - a p)
      let P := fun U : Finset ℕ => (∏ p ∈ U, p)^2
      let G := fun T : Finset ℕ =>
        (T.powerset.filter fun U => P U ≤ M ∧ P (T \ U) ≤ M).card
      let D := n.divisors.filter fun d => Squarefree d ∧ d^2 ≤ M
      2 * B * (∑ d ∈ D, A d.primeFactors) =
        (∏ p ∈ S, w p) + B * ∑ T ∈ S.powerset, mu T * (G T : ℚ)) := by
  classical

  have mirror :
    ∀ (T : Finset ℕ) (L R : ℕ), (∀ p ∈ T, 0 < p) →
      let P := fun U : Finset ℕ => (∏ p ∈ U, p)^2
      P T ≤ L * R →
      let K := fun m : ℕ => (T.powerset.filter fun U => P U ≤ m).card
      K L + K R = 2^T.card +
        (T.powerset.filter fun U => P U ≤ L ∧ P (T \ U) ≤ R).card := by
    intro T L R _ P limit K
    let A := T.powerset.filter fun U => P U ≤ L
    let B := T.powerset.filter fun U => P (T \ U) ≤ R
    have union : A ∪ B = T.powerset := by
      apply Finset.Subset.antisymm (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      intro U h
      have eq : P (T \ U)*P U = P T := by
        unfold P
        rw [← mul_pow,Finset.prod_sdiff (Finset.mem_powerset.mp h)]
      by_cases l : P U ≤ L
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,l⟩)
      apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨h,?_⟩
      by_contra! r
      have a := Nat.mul_lt_mul_of_lt_of_lt (lt_of_not_ge l) r
      rw [mul_comm (P U),eq] at a
      omega
    have inv (U) (h : U ∈ T.powerset) : T \ (T \ U) = U := by
      have s := Finset.mem_powerset.mp h
      ext i
      simp only [Finset.mem_sdiff]
      exact ⟨fun ⟨m,n⟩ => by by_contra k;exact n ⟨m,k⟩,fun k => ⟨s k,fun u => u.2 k⟩⟩
    have b : B.card = K R := by
      unfold K
      apply Finset.card_bij (fun U _ => T \ U)
      · intro U h
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,(Finset.mem_filter.mp h).2⟩
      · intro U h V k e
        exact (inv U (Finset.mem_filter.mp h).1).symm.trans ((congrArg (fun X => T \ X) e).trans (inv V (Finset.mem_filter.mp k).1))
      intro V h
      obtain ⟨m,v⟩ := Finset.mem_filter.mp h
      refine ⟨T \ V,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,?_⟩,inv _ m⟩
      rwa [inv _ m]
    have e := Finset.card_union_add_card_inter A B
    rw [union,Finset.card_powerset,b] at e
    have a : A ∩ B = T.powerset.filter (fun U => P U ≤ L ∧ P (T \ U) ≤ R) := by
      ext U
      simp only [A,B,Finset.mem_inter,Finset.mem_filter]
      tauto
    rw [a] at e
    exact e.symm
  have thin :
    ∀ (S : Finset ℕ) (a : ℕ → ℚ) (f g : Finset ℕ → ℚ),
      (∀ p ∈ S, 0 ≤ a p ∧ a p ≤ 1) →
      let A := fun T : Finset ℕ => ∏ p ∈ T, a p
      let mu := fun T : Finset ℕ => A T * ∏ p ∈ S \ T, (1 - a p)
      let F := fun (u : Finset ℕ → ℚ) (T : Finset ℕ) => ∑ U ∈ T.powerset, u U
      (∀ u : Finset ℕ → ℚ, (∑ T ∈ S.powerset, mu T * F u T) =
        ∑ U ∈ S.powerset, A U * u U) ∧
      (∑ T ∈ S.powerset, mu T * F f T * F g T) =
        ∑ U ∈ S.powerset, ∑ V ∈ S.powerset, A (U ∪ V) * f U * g V := by
  
    intro S a f g _ A mu F
    have moment (U) (h : U ∈ S.powerset) :
        (∑ T ∈ S.powerset, if U ⊆ T then mu T else 0) = A U := by
      let b := fun i => if i ∈ U then (0:ℚ) else 1-a i
      have e : (∏ i ∈ S, (a i+b i)) = A U := by
        have l (i) : a i+b i = if i ∈ U then a i else 1 := by unfold b;split <;> ring
        simp_rw [l]
        rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (Finset.mem_powerset.mp h)]
      rw [← e,Finset.prod_add]
      apply Finset.sum_congr rfl
      intro T _
      by_cases u : U ⊆ T
      · simp only [u,ite_true,mu,A]
        congr 1
        apply Finset.prod_congr rfl
        intro i hi
        simp [b,show i ∉ U from fun m => (Finset.mem_sdiff.mp hi).2 (u m)]
      obtain ⟨i,m,n⟩ := Finset.not_subset.mp u
      have z := Finset.prod_eq_zero (f := b) (Finset.mem_sdiff.mpr ⟨(Finset.mem_powerset.mp h) m,n⟩) (by simp [b,m])
      simp [u,z]
    have form (u : Finset ℕ → ℚ) (T) (h : T ∈ S.powerset) :
        F u T = ∑ U ∈ S.powerset, if U ⊆ T then u U else 0 := by
      rw [← Finset.sum_filter]
      have e : S.powerset.filter (fun U => U ⊆ T) = T.powerset := by
        ext U
        simp only [Finset.mem_filter,Finset.mem_powerset]
        exact ⟨And.right,fun m => ⟨m.trans (Finset.mem_powerset.mp h),m⟩⟩
      rw [e]
    constructor
    · intro u
      rw [Finset.sum_congr rfl (fun T h => congrArg (fun v => mu T*v) (form u T h))]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro U h
      rw [← moment U h,Finset.sum_mul]
      simp [mul_ite,ite_mul]
    have expand (T) (h : T ∈ S.powerset) :
        mu T*F f T*F g T = ∑ U ∈ S.powerset, ∑ V ∈ S.powerset,
          (if U ∪ V ⊆ T then mu T else 0)*f U*g V := by
      rw [form f T h,form g T h]
      simp only [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro U _
      apply Finset.sum_congr rfl
      intro V _
      simp only [Finset.union_subset_iff]
      split_ifs <;> simp_all only [mul_zero,zero_mul] <;> tauto
    rw [Finset.sum_congr rfl expand,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro U hu
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro V hv
    rw [← Finset.sum_mul,← Finset.sum_mul,moment _ (Finset.mem_powerset.mpr
      (Finset.union_subset (Finset.mem_powerset.mp hu) (Finset.mem_powerset.mp hv)))]
  intro n M w hn hM S hw a B A mu P G D
  let val := fun U : Finset ℕ => ∏ p ∈ U, p
  have dvd (U) (h : U ∈ S.powerset) : val U ∣ n :=
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp h)).trans n.prod_primeFactors_dvd
  have pr (U) (h : U ∈ S.powerset) : (val U).primeFactors = U :=
    Nat.primeFactors_prod fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp h hp)).1
  let f := fun U => if P U ≤ M then (1:ℚ) else 0
  have div : (∑ U ∈ S.powerset, A U*f U) = ∑ d ∈ D, A d.primeFactors := by
    unfold f
    simp only [mul_ite,mul_one,mul_zero,← Finset.sum_filter]
    apply Finset.sum_bij (fun U _ => val U)
    · intro U h
      obtain ⟨m,l⟩ := Finset.mem_filter.mp h
      have s := Nat.squarefree_prod_primeFactors (val U)
      rw [pr U m] at s
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd U m,hn.ne'⟩,s,l⟩
    · intro U h V k e
      rw [← pr U (Finset.mem_filter.mp h).1,← pr V (Finset.mem_filter.mp k).1,e]
    · intro d h
      obtain ⟨m,s,t⟩ := Finset.mem_filter.mp h
      have z := Nat.prod_primeFactors_of_squarefree s
      exact ⟨d.primeFactors,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors m) hn.ne'),by unfold P;rwa [z]⟩,z⟩
    intro U h
    rw [pr U (Finset.mem_filter.mp h).1]
  have eq (T) (h : T ∈ S.powerset) :
      2 * (∑ U ∈ T.powerset, f U) = (∑ _U ∈ T.powerset, (1:ℚ)) + G T := by
    have top := Nat.le_of_dvd hn (dvd T h)
    have lim : P T ≤ M*M := by
      change val T^2 ≤ _
      rw [sq]
      exact Nat.mul_le_mul (top.trans hM) (top.trans hM)
    have q := mirror T M M (fun p m => (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp h m)).1.pos) lim
    change (T.powerset.filter fun U => P U ≤ M).card + (T.powerset.filter fun U => P U ≤ M).card = 2^T.card+G T at q
    simp only [f,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_powerset,two_mul]
    exact_mod_cast q
  have ha (p) (h : p ∈ S) : 0 ≤ a p ∧ a p ≤ 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (by linarith [(hw p h).2])⟩
  have mom := (thin S a f f ha).1
  have total : B*(∑ U ∈ S.powerset, A U) = ∏ p ∈ S, w p := by
    unfold A B
    rw [← Finset.prod_add_one,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p h
    unfold a
    rcases le_total 1 (w p) with e|e
    · rw [min_eq_left e,max_eq_right (sub_nonneg.mpr e)]
      ring
    rw [min_eq_right e,max_eq_left (sub_nonpos.mpr e)]
    ring
  have t := mom (fun _ => 1)
  simp only [mul_one] at t
  rw [← div,← mom f,← total,← t]
  rw [show 2*B=B*2 by ring,mul_assoc,← mul_add]
  congr 1
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T h
  change 2*(mu T*∑ U ∈ T.powerset, f U) = mu T*(∑ _U ∈ T.powerset, (1:ℚ))+mu T*G T
  rw [mul_left_comm,eq T h,mul_add]
