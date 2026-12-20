import Mathlib.NumberTheory.PowModTotient
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin

theorem Conjectures.Goldbach.Hpz66sFresh : (by
  classical
  exact
    ∀ (S : Finset ℕ) (a d B h : ℕ), 0 < d → (∀ m ∈ S, Odd m) →
      ∃ (k : ℕ) (F : ℕ → Finset ℕ), B < k ∧ (∃ j : ℕ, k = a+d*j) ∧
        (∀ m ∈ S, m < 4^k ∧ ¬ Nat.Prime (4^k - m) ∧ (F m).card = h ∧
          ∀ p ∈ F m, Nat.Prime p ∧ B < p ∧ p ∣ (4^k - m)) ∧
        ∀ m ∈ S, ∀ t ∈ S, m ≠ t → Disjoint (F m) (F t)) := by
  classical
  have quotient :
    ∀ (S P : Finset ℕ) (r d : ℕ), 0 < d →
      (∀ m ∈ S, Odd m ∧ m < 4^r) → (∀ p ∈ P, Nat.Prime p) →
      let U := (∏ m ∈ S, (4^r - m)) * ∏ p ∈ P, p
      ∃ D : ℕ, 0 < D ∧ d ∣ D ∧
        ∀ j : ℕ, 0 < j → ∀ m ∈ S, ∃ b : ℕ, 1 < b ∧ Nat.Coprime b U ∧
          4^(r + D*j) - m = (4^r - m)*b := by
    intro S P r d hd small prime U
    let V := ∏ m ∈ S, (4^r-m)
    let Q := V * ∏ p ∈ P.erase 2, p
    let N := Q*V
    have vp : 0 < V := Finset.prod_pos fun m h => Nat.sub_pos_of_lt (small m h).2
    have qp : 0 < Q := Nat.mul_pos vp (Finset.prod_pos fun p h => (prime p (Finset.mem_of_mem_erase h)).pos)
    have np : 0 < N := Nat.mul_pos qp vp
    have rp (m) (h : m ∈ S) : 2 ∣ 4^r := by
      have odd := (small m h).1
      have l := (small m h).2
      have pos : r ≠ 0 := by
        intro z
        rw [z,pow_zero] at l
        obtain ⟨k,hk⟩ := odd
        omega
      exact dvd_pow (by decide : 2 ∣ 4) pos
    have vc : Nat.Coprime 2 V := by
      apply Nat.coprime_prod_right_iff.mpr
      intro m h
      apply Nat.prime_two.coprime_iff_not_dvd.mpr
      obtain ⟨k,e⟩ := (small m h).1
      have l := (small m h).2
      have a := rp m h
      omega
    have pc : Nat.Coprime 2 (∏ p ∈ P.erase 2, p) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro p h
      obtain ⟨ne,m⟩ := Finset.mem_erase.mp h
      exact Nat.prime_two.coprime_iff_not_dvd.mpr fun k =>
        ne (((Nat.dvd_prime (prime p m)).mp k).resolve_left (by decide)).symm
    have co : Nat.Coprime 4 N := by
      have a : Nat.Coprime 2 N := (vc.mul_right pc).mul_right vc
      exact a.mul_left a
    let D := Nat.totient N * d
    have dp := Nat.mul_pos (Nat.totient_pos.mpr np) hd
    refine ⟨D,dp,dvd_mul_left _ _,?_⟩
    intro j hj m hm
    have big : 1 < 4^(D*j) := one_lt_pow₀ (by decide : 1 < (4:ℕ)) (Nat.mul_pos dp hj).ne'
    have eq : Nat.ModEq N (4^(D*j)) 1 := by
      unfold D
      rw [mul_assoc,pow_mul]
      simpa using (Nat.ModEq.pow_totient co).pow (d*j)
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add big.le).mp eq.symm
    have l := (small m hm).2
    have dv : 4^r-m ∣ V := Finset.dvd_prod_of_mem _ hm
    obtain ⟨a,ha⟩ := dv
    let b := 1+4^r*Q*a*k
    have rel : 4^(r+D*j)-m=(4^r-m)*b := by
      apply Nat.sub_eq_of_eq_add
      rw [pow_add,hk]
      unfold N
      rw [ha]
      unfold b
      have h := Nat.sub_add_cancel l.le
      calc
        _ = (4^r-m)*(1+4^r*Q*a*k) + ((4^r)-(4^r-m)) := by
          rw [show 4^r-(4^r-m)=m by omega]
          rw [mul_add (4^r-m),mul_one,add_right_comm,h]
          ring
        _ = _ := by rw [show 4^r-(4^r-m)=m by omega]
    have bp : 1 < b := by
      apply Nat.lt_of_mul_lt_mul_left (a := 4^r-m)
      rw [mul_one,← rel,pow_add]
      have a1 := Nat.mul_lt_mul_of_pos_left big (show 0 < 4^r by omega)
      omega
    refine ⟨b,bp,?_,rel⟩
    apply Nat.coprime_of_dvd
    intro p hp hpb hpu
    have t : U ∣ Q*2 := by
      unfold U Q
      by_cases e : 2 ∈ P
      · rw [mul_assoc,Finset.prod_erase_mul _ _ e]
      rw [Finset.erase_eq_of_notMem e]
      exact dvd_mul_right _ _
    have a1 : p ∣ 4^r*Q := by
      rcases hp.dvd_mul.mp (hpu.trans t) with u|u
      · exact dvd_mul_of_dvd_right u _
      exact dvd_mul_of_dvd_left (u.trans (rp _ hm)) _
    exact hp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left a1 a) k)).mp hpb)
  intro S a d B h hd odd
  let M := B+∑ m ∈ S, m
  have small (m) (hm : m ∈ S) : m ≤ M := by
    have l := Finset.single_le_sum (f := fun i => i) (fun i _ => Nat.zero_le i) hm
    unfold M
    omega
  let P := (Finset.range (M+1)).filter Nat.Prime
  have aux (l : ℕ) : ∃ k : ℕ, B < k ∧ (∃ j, k=a+d*j) ∧
      ∀ m ∈ S, 1 < 4^k-m ∧ (l ≠ 0 → ¬Nat.Prime (4^k-m)) ∧
        ∃ F : Finset ℕ, F.card = l ∧ ∀ p ∈ F, Nat.Prime p ∧ M < p ∧ p ∣ 4^k-m := by
    induction l with
    | zero =>
      let k := a+d*(M+2)
      have l := Nat.le_mul_of_pos_left (M+2) hd
      have u : M+2 ≤ k := by unfold k;omega
      refine ⟨k,by unfold M at u;omega,⟨M+2,rfl⟩,?_⟩
      intro m hm
      have v := Nat.lt_two_pow_self (n := k)
      have b : 2^k ≤ (4:ℕ)^k := Nat.pow_le_pow_left (by decide) _
      exact ⟨by have := small m hm;omega,fun e => (e rfl).elim,∅,rfl,by simp⟩
    | succ l ih =>
      obtain ⟨r,br,⟨j,eq⟩,good⟩ := ih
      obtain ⟨D,dp,dv,H⟩ := quotient S P r d hd
        (fun m hm => ⟨odd m hm,by have := (good m hm).1;omega⟩)
        (fun p hp => (Finset.mem_filter.mp hp).2)
      obtain ⟨v,hv⟩ := dv
      refine ⟨r+D*1,by omega,⟨j+v,by rw [eq,hv];ring⟩,?_⟩
      intro m hm
      obtain ⟨a1,_,F,size,pr⟩ := good m hm
      obtain ⟨b,bp,co,e⟩ := H 1 (by decide) m hm
      obtain ⟨p,pp,pb⟩ := Nat.exists_prime_and_dvd bp.ne'
      let U := (∏ i ∈ S, (4^r-i))*∏ q ∈ P, q
      have u : ¬p ∣ U := fun h => Nat.not_coprime_of_dvd_of_dvd pp.one_lt pb h co
      have large : M < p := by
        by_contra! z
        have y : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),pp⟩
        exact u (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun i => i) y) _)
      have fresh : p ∉ F := by
        intro h
        have g : 4^r-m ∣ ∏ i ∈ S, (4^r-i) := Finset.dvd_prod_of_mem _ hm
        exact u (dvd_mul_of_dvd_left ((pr p h).2.2.trans g) _)
      rw [e]
      have z := Nat.mul_lt_mul_of_pos_left bp (by omega : 0 < 4^r-m)
      rw [mul_one] at z
      refine ⟨a1.trans z,?_,insert p F,by rw [Finset.card_insert_of_notMem fresh,size],?_⟩
      · intro _ h
        exact z.ne (((Nat.dvd_prime h).mp (dvd_mul_right _ _)).resolve_left a1.ne')
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl|hq
      · exact ⟨pp,large,dvd_mul_of_dvd_right pb _⟩
      obtain ⟨q1,q2,q3⟩ := pr q hq
      exact ⟨q1,q2,dvd_mul_of_dvd_left q3 _⟩
  obtain ⟨k,u,v,g⟩ := aux (h+1)
  have sets (m) (hm : m ∈ S) : ∃ F : Finset ℕ, F.card=h ∧
      ∀ p ∈ F, Nat.Prime p ∧ M < p ∧ p ∣ 4^k-m := by
    obtain ⟨F,e,l⟩ := (g m hm).2.2
    obtain ⟨A,s,t⟩ := Finset.exists_subset_card_eq (show h ≤ F.card by omega)
    exact ⟨A,t,fun p hp => l p (s hp)⟩
  let F := fun m => if hm : m ∈ S then (sets m hm).choose else ∅
  have good (m) (hm : m ∈ S) : (F m).card=h ∧ ∀ p ∈ F m, Nat.Prime p ∧ M < p ∧ p ∣ 4^k-m := by
    simpa only [F,dite_eq_left hm] using (sets m hm).choose_spec
  refine ⟨k,F,u,v,?_,?_⟩
  · intro m hm
    obtain ⟨l,t,_⟩ := g m hm
    refine ⟨by omega,t (by omega),(good m hm).1,?_⟩
    intro p hp
    obtain ⟨a1,b1,c1⟩ := (good m hm).2 p hp
    exact ⟨a1,by unfold M at b1;omega,c1⟩
  intro m hm t ht ne
  apply Finset.disjoint_left.mpr
  intro p h1 h2
  have rem (i) (hi : i ∈ S) (h : p ∈ F i) : 4^k % p = i := by
    have a1 := (g i hi).1
    obtain ⟨_,l,v1⟩ := (good i hi).2 p h
    exact Eq.trans (Nat.modEq_of_dvd' (show i ≤ 4^k by omega) v1).symm
      (Nat.mod_eq_of_lt ((small i hi).trans_lt l))
  exact ne ((rem m hm h1).symm.trans (rem t ht h2))
