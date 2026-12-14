import QuarterModuli
namespace QuarterFifth.Recovery
open Finset OAI.LargePrimeGaps MathlibNt.SieveTheory.LinearSieve
open scoped Classical

theorem prefix_level {q D : ℕ} {s : Finset ℕ} (hq : q.Prime)
    (hm : ∀ p ∈ s, q < p) (hs : ∀ p ∈ s, p*p < D)
    (hb : LowerRosserBoundarySet D q s) :
    q * s.prod id < D ∧ D ≤ (q * s.prod id) * q^2 := by
  have hn : q ∉ s := fun h => lt_irrefl q (hm q h)
  have h := ((lowerRosserBoundarySet_iff_cube_le hn hq
    (fun p hp => (hm p hp).le)).mp hb).2.2.2
  refine ⟨core_below hq hm hs hb, ?_⟩
  convert h using 1
  ring

theorem prod_divides_iff (F : Finset ℕ) (n : ℕ) (hp : ∀ p ∈ F, Nat.Prime p) :
    F.prod id ∣ n ↔ ∀ p ∈ F, p ∣ n := by
  constructor
  · intro h p hx
    exact dvd_trans (dvd_prod_of_mem id hx) h
  · induction F using Finset.induction_on with
    | empty => simp
    | @insert p F hn ih =>
      intro h
      have hp' : ∀ x ∈ F, Nat.Prime x := fun x hx => hp x (mem_insert_of_mem hx)
      have hc : Nat.Coprime (F.prod id) p := by
        apply Nat.coprime_prod_left_iff.mpr
        intro x hx
        exact (Nat.coprime_primes (hp' x hx) (hp p (mem_insert_self _ _))).mpr
          (fun he => hn (he ▸ hx))
      rw [prod_insert hn,id_eq]
      exact hc.symm.mul_dvd_of_dvd_of_dvd (h p (mem_insert_self _ _))
        (ih hp' fun x hx => h x (mem_insert_of_mem hx))

theorem prefix_point (F : Finset ℕ) (n : ℕ) (hp : ∀ p ∈ F, Nat.Prime p) :
    (∑ u ∈ F.powerset, (-1:ℝ)^u.card * (if u.prod id ∣ n then (1:ℝ) else 0)) =
      if (F.prod id).Coprime n then 1 else 0 := by
  let f := fun p : ℕ => if p ∣ n then (1:ℝ) else 0
  calc
    _ = ∏ p ∈ F, ((1:ℝ) - f p) := by
      rw [prod_sub (fun _ => (1:ℝ)) f]
      apply sum_congr rfl
      intro u hu
      simp only [prod_const_one,mul_one,prod_divides_iff u n (fun p h => hp p (mem_powerset.mp hu h))]
      split
      next h => rw [prod_eq_one (f := f) (fun p hx => ite_eq_left (h p hx))]
      next h =>
        push Not at h
        obtain ⟨p,hp',hn⟩ := h
        rw [prod_eq_zero hp' (show f p = 0 from ite_eq_right hn)]
    _ = _ := by
      simp only [Nat.coprime_prod_left_iff]
      split
      next h =>
        exact prod_eq_one fun p hx => by
          simp [f,(hp p hx).coprime_iff_not_dvd.mp (h p hx)]
      next h =>
        push Not at h
        obtain ⟨p,hp',hn⟩ := h
        have hd := not_not.mp (mt (hp p hp').coprime_iff_not_dvd.mpr hn)
        exact prod_eq_zero hp' (by simp [f,hd])

theorem prefix_count (S : BoundingSieve) (c : ℕ) (F : Finset ℕ)
    (hp : ∀ p ∈ F, Nat.Prime p) (hc : ∀ p ∈ F, ¬ p ∣ c) :
    (∑ u ∈ F.powerset, (-1:ℝ)^u.card * S.multSum (c * u.prod id)) =
      ∑ n ∈ S.support with c ∣ n ∧ (F.prod id).Coprime n, S.weights n := by
  unfold BoundingSieve.multSum
  simp_rw [mul_sum]
  rw [sum_comm,sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases h : c ∣ n
  · have he : ∀ u ∈ F.powerset, c * u.prod id ∣ n ↔ u.prod id ∣ n := by
      intro u hu
      have hco : (u.prod id).Coprime c := Nat.coprime_prod_left_iff.mpr fun p hx =>
        (hp p (mem_powerset.mp hu hx)).coprime_iff_not_dvd.mpr (hc p (mem_powerset.mp hu hx))
      exact ⟨fun h => dvd_of_mul_left_dvd h, hco.symm.mul_dvd_of_dvd_of_dvd h⟩
    have hh := congrArg (fun x : ℝ => x * S.weights n) (prefix_point F n hp)
    simp only [sum_mul,mul_assoc,ite_mul,one_mul,zero_mul] at hh
    simp only [h,true_and]
    refine Eq.trans ?_ hh
    apply sum_congr rfl
    intro u hu
    simp only [he u hu]
  · rw [ite_eq_right (fun h' => h h'.1)]
    exact sum_eq_zero fun u _ => by simp only [mul_zero,ite_eq_right (show ¬ c * u.prod id ∣ n from fun hd => h (dvd_of_mul_right_dvd hd))]

theorem prefix_rem (S : BoundingSieve) (c : ℕ) (F : Finset ℕ)
    (hp : ∀ p ∈ F, Nat.Prime p) (hc : ∀ p ∈ F, ¬ p ∣ c)
    (hm : ∀ u ∈ F.powerset, S.nu (c * u.prod id) = S.nu c * ∏ p ∈ u, S.nu p) :
    -(∑ u ∈ F.powerset, (-1:ℝ)^u.card * S.rem (c * u.prod id)) =
      S.totalMass * S.nu c * (∏ p ∈ F, (1 - S.nu p)) -
      ∑ n ∈ S.support with c ∣ n ∧ (F.prod id).Coprime n, S.weights n := by
  unfold BoundingSieve.rem
  simp_rw [mul_sub]
  rw [sum_sub_distrib,neg_sub,prefix_count S c F hp hc,prod_sub (fun _ => (1:ℝ)) S.nu,mul_sum]
  congr 1
  apply sum_congr rfl
  intro u hu
  rw [hm u hu,prod_const_one]
  ring

theorem prefix_exact (S : BoundingSieve) (C F : Finset ℕ)
    (hC : C ⊆ S.prodPrimes.primeFactors) (hF : F ⊆ S.prodPrimes.primeFactors)
    (hd : Disjoint C F) :
    -(∑ u ∈ F.powerset, (-1:ℝ)^u.card * S.rem (C.prod id * u.prod id)) =
      S.totalMass * S.nu (C.prod id) * (∏ p ∈ F, (1 - S.nu p)) -
      ∑ n ∈ S.support with C.prod id ∣ n ∧ (F.prod id).Coprime n, S.weights n := by
  have hp : ∀ p ∈ F, Nat.Prime p := fun _ hx => Nat.prime_of_mem_primeFactors (hF hx)
  have aux (A : Finset ℕ) (ha : A ⊆ S.prodPrimes.primeFactors) :
      A.prod id ∣ S.prodPrimes ∧ (A.prod id).primeFactors = A := by
    constructor
    · simpa only [id_eq,Nat.prod_primeFactors_of_squarefree S.prodPrimes_squarefree] using
        prod_dvd_prod_of_subset A S.prodPrimes.primeFactors id ha
    · have h : ∀ p ∈ A, Nat.Prime p := fun _ hx => Nat.prime_of_mem_primeFactors (ha hx)
      simpa only [id_eq] using Nat.primeFactors_prod h
  have hc := aux C hC
  apply prefix_rem S _ F hp
  · intro p hx h
    have hh := Nat.mem_primeFactors.mpr ⟨hp p hx,h,ne_zero_of_dvd_ne_zero S.prodPrimes_ne_zero hc.1⟩
    rw [hc.2] at hh
    exact disjoint_left.mp hd hh hx
  · intro u hu
    have hs := mem_powerset.mp hu
    have hd' := Disjoint.mono_right hs hd
    have ha := aux (C ∪ u) (union_subset hC (hs.trans hF))
    rw [← prod_union hd',← S.prod_primeFactors_nu ha.1,ha.2,prod_union hd',
      ← S.prod_primeFactors_nu hc.1,hc.2]

theorem blocked_budget {B b W : ℝ} (hb : 0 < b)
    (cap : B ≤ 0.422942212 * b) (hw : 0.07212 * b ≤ W) :
    B - W < 0.83 * B := by
  linarith only [hb,cap,hw]
end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.prefix_exact
#print axioms QuarterFifth.Recovery.prefix_level
#print axioms QuarterFifth.Recovery.blocked_budget
