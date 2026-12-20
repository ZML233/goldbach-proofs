import Mathlib
open Finset


theorem Conjectures.Goldbach.Hpz77vGuard : (by
  classical
  exact
    ∀ q : ℕ, 1 < q → (∀ p ∈ q.primeFactors, q < p^5) →
      let P := q.primeFactors
      let D := P ×ˢ P
      let X := (D.filter fun t => t.1^3 ≤ q ∧ q < t.2^3 ∧ t.2^2 ≤ q).card
      let B := D.filter fun t => t.1 ≤ t.2 ∧ t.1*t.2 ∣ q ∧ (t.1*t.2)^2 ≤ q
      ((0 < X ∧ B.Nonempty) ↔
        (q.primeFactorsList.length = 4 ∧ ∃ p ∈ P, q < p^3))) := by
  classical
  intro q hq h P D X B
  have nq : q ≠ 0 := by omega
  have mp (p) : p ∈ P ↔ p ∈ q.primeFactorsList := by simp [P,Nat.mem_primeFactors]
  have cap : q.primeFactorsList.length ≤ 4 := by
    let p := q.minFac
    have hp := Nat.minFac_prime (show q ≠ 1 by omega)
    have hm : p ∈ P := Nat.mem_primeFactors.mpr ⟨hp,Nat.minFac_dvd q,nq⟩
    have aux (l : List ℕ) (hl : ∀ x ∈ l, p ≤ x) : p^l.length ≤ l.prod := by
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.length_cons,pow_succ',List.prod_cons]
        exact Nat.mul_le_mul (hl x (by simp)) (ih fun y hy => hl y (by simp [hy]))
    have e := aux q.primeFactorsList (fun x hx => Nat.minFac_le_of_dvd
      (Nat.prime_of_mem_primeFactorsList hx).two_le (Nat.dvd_of_mem_primeFactorsList hx))
    rw [Nat.prod_primeFactorsList nq] at e
    by_contra! hl
    exact (h p hm).not_ge ((Nat.pow_le_pow_right hp.pos hl).trans e)
  constructor
  · rintro ⟨hx,⟨⟨a,b⟩,hb⟩⟩
    obtain ⟨⟨x,y⟩,hy⟩ := card_pos.mp hx
    simp only [B,D,mem_filter,mem_product] at hb hy
    obtain ⟨⟨ha,hb⟩,hab,hd,hs⟩ := hb
    obtain ⟨⟨_,hy⟩,_,hy3,hy2⟩ := hy
    refine ⟨?_,y,hy,hy3⟩
    have pa := (Nat.mem_primeFactors.mp ha).1
    have pb := (Nat.mem_primeFactors.mp hb).1
    have py := (Nat.mem_primeFactors.mp hy).1
    obtain ⟨r,hr⟩ := hd
    have ap := pa.pos
    have bp := pb.pos
    have rp : 0 < r := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at hr; omega
    have ab : 0 < a*b := by positivity
    have le : a*b ≤ r := by rw [hr,sq] at hs; exact Nat.le_of_mul_le_mul_left hs ab
    have br : b < a^2 := by
      by_contra! e
      have u := Nat.pow_le_pow_left (Nat.mul_le_mul_left a e) 2
      exact (h a ha).not_ge (calc
        a^5 ≤ a^6 := Nat.pow_le_pow_right ap (by decide)
        _ = (a*a^2)^2 := by ring
        _ ≤ q := u.trans hs)
    have b3 : b^3 ≤ q := by
      calc
        _ = b*b^2 := by ring
        _ ≤ a^2*b^2 := Nat.mul_le_mul_right _ br.le
        _ ≤ q := by rw [← mul_pow]; exact hs
    have by' : b < y := by by_contra! e; exact hy3.not_ge ((Nat.pow_le_pow_left e 3).trans b3)
    have yr : y ∣ r := by
      have dy := (Nat.mem_primeFactors.mp hy).2.1
      rw [hr] at dy
      rcases py.dvd_mul.mp dy with e|e
      · rcases py.dvd_mul.mp e with u|u
        · have := Nat.le_of_dvd ap u; omega
        · have := Nat.le_of_dvd bp u; omega
      exact e
    obtain ⟨s,es⟩ := yr
    have sp : 1 < s := by
      by_contra! u
      interval_cases s
      · simp at es; omega
      simp at es
      rw [es] at hr le
      rw [hr,sq] at hy2
      have eq := le.antisymm (Nat.le_of_mul_le_mul_right hy2 py.pos)
      exact (Nat.ne_of_lt by') ((Nat.prime_dvd_prime_iff_eq pb py).mp (by rw [← eq]; exact dvd_mul_left b a))
    have ln (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :=
      (Nat.perm_primeFactorsList_mul ha.ne' hb.ne').length_eq
    have e : s.primeFactorsList ≠ [] := by rw [Ne,Nat.primeFactorsList_eq_nil]; omega
    have len := List.length_pos_of_ne_nil e
    apply le_antisymm cap
    rw [hr,ln _ _ ab rp,List.length_append,ln _ _ ap bp,List.length_append,
      es,ln _ _ py.pos (by omega),List.length_append,Nat.primeFactorsList_prime pa,
      Nat.primeFactorsList_prime pb,Nat.primeFactorsList_prime py]
    simp; omega
  · rintro ⟨hl,p,hp,hp3⟩
    obtain ⟨a,b,c,d,he⟩ := List.length_eq_four.mp hl
    have hs := (Nat.primeFactorsList_sorted q).pairwise
    rw [he] at hs
    simp at hs
    have eq := Nat.prod_primeFactorsList nq
    rw [he] at eq
    simp at eq
    have ma : a ∈ P := by rw [mp,he]; simp
    have mb : b ∈ P := by rw [mp,he]; simp
    have md : d ∈ P := by rw [mp,he]; simp
    have ap := (Nat.mem_primeFactors.mp ma).1.pos
    have ab : a ≤ b := by tauto
    have bc : b ≤ c := by tauto
    have cd : c ≤ d := by tauto
    have pd : p ≤ d := by rw [mp,he] at hp; simp at hp; omega
    have l : a^4 ≤ q := by rw [← eq,show a^4 = a*(a*(a*a)) by ring]; gcongr <;> omega
    have dl : d ≤ a^2 := by
      by_contra! e
      apply (h a ma).not_ge
      rw [← eq,show a^5 = a*(a*(a*a^2)) by ring]
      gcongr; omega
    constructor
    · apply card_pos.mpr
      refine ⟨(a,d),mem_filter.mpr ⟨mem_product.mpr ⟨ma,md⟩,?_,hp3.trans_le (Nat.pow_le_pow_left pd 3),?_⟩⟩
      · exact (Nat.pow_le_pow_right ap (by decide : 3 ≤ 4)).trans l
      · exact (Nat.pow_le_pow_left dl 2).trans (by rw [← pow_mul]; exact l)
    · refine ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ma,mb⟩,ab,⟨c*d,?_⟩,?_⟩⟩
      · dsimp; rw [← eq]; ring
      · dsimp; rw [← eq,sq,mul_assoc]; gcongr <;> omega


