import Conjectures.Goldbach.TmInwardFactorScan.Base
open Finset
namespace Inward

variable {j n d : ℕ}

lemma chooseEnd (hn : 4 ≤ n) :
    ∃ d, valid n d ∧ tgt n d ∧ (∀ j, 2 ≤ j → j < d → more n j) := by
  have ex : ∃ i, 2 ≤ i ∧ (n ≤ i*(i+1) ∨ i ∣ n) := ⟨n,by omega,Or.inr (dvd_refl _)⟩
  let a := Nat.find ex
  obtain ⟨ha,hstop⟩ := Nat.find_spec ex
  change 2 ≤ a at ha
  change n ≤ a*(a+1) ∨ a ∣ n at hstop
  have pre (j : ℕ) (hj : 2 ≤ j) (h : j < a) : more n j := by
    have H := Nat.find_min ex h
    exact ⟨hj,lt_of_not_ge (fun e => H ⟨hj,Or.inl e⟩),fun e => H ⟨hj,Or.inr e⟩⟩
  have lo : a*(a-1) < n := by
    by_cases eq : a = 2
    · rw [eq];omega
    have H := (pre (a-1) (by omega) (by omega)).2.1
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ a),mul_comm] at H
  refine ⟨a,⟨ha,lo⟩,?_,pre⟩
  unfold tgt
  by_cases p : Nat.Prime n
  · rw [ite_eq_left p]
    have an : a < n := by nlinarith [Nat.mul_le_mul_left a (show 1 ≤ a-1 by omega)]
    have nd : ¬ a ∣ n := fun h => by rcases p.eq_one_or_self_of_dvd _ h with h|h <;> omega
    have up : n < a*(a+1) := lt_of_le_of_ne (hstop.resolve_right nd) (fun e => nd ⟨a+1,e⟩)
    have qlt : qt n a < a+1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < a)).mpr
      (by rw [mul_comm];omega)
    exact ⟨lo,up,by unfold gap; omega⟩
  · rw [ite_eq_right p]
    have hmin := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    have H : a ≤ n.minFac := Nat.find_min' ex ⟨hmin,Or.inr (Nat.minFac_dvd n)⟩
    apply le_antisymm H
    rcases hstop with h|h
    · by_contra! hlt
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) p
      nlinarith
    · exact Nat.minFac_le_of_dvd ha h

lemma eqn (hn : 4 ≤ n) (hj : 2 ≤ j) :
    0 < remn n j ∧ remn n j ≤ j ∧ j*qt n j + remn n j = n ∧ off n j < j := by
  have A := Nat.div_add_mod (n-1) j
  have B := Nat.mod_lt (n-1) (show 0 < j by omega)
  unfold off remn qt; omega

lemma qlow (V : valid n j) : j-1 ≤ qt n j := by
  obtain ⟨hj,h⟩ := V
  exact (Nat.le_div_iff_mul_le (by omega : 0 < j)).mpr (by rw [mul_comm];omega)

lemma prior (M : more n j) : n/j = qt n j ∧ n % j = remn n j ∧ j+1 ≤ qt n j ∧
    0 < off n j ∧ valid n (j+1) := by
  obtain ⟨hj,h,hd⟩ := M
  have a := Nat.div_add_mod n j
  have z : n % j ≠ 0 := fun he => hd (Nat.dvd_of_mod_eq_zero he)
  have b := Nat.mod_lt n (by omega : 0 < j)
  have Q : qt n j = n/j := by
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm];omega
    · rw [Nat.add_mul,one_mul,mul_comm (n/j)];omega
  have R : n % j = remn n j := by unfold remn; rw [Q];omega
  refine ⟨Q.symm,R,?_,?_,by refine ⟨by omega,?_⟩;rwa [Nat.add_sub_cancel,mul_comm]⟩
  · apply (Nat.le_div_iff_mul_le (by omega : 0 < j)).mpr
    rw [mul_comm];omega
  · unfold off;omega

lemma posit (hn : 4 ≤ n) (p : n.Prime) (V : valid n d) : 0 < off n d := by
  obtain ⟨hd,h⟩ := V
  have dn : d < n := by nlinarith [Nat.mul_le_mul_left d (show 1 ≤ d-1 by omega)]
  obtain ⟨_,_,eq,_⟩ := eqn hn hd
  by_contra! f
  unfold off at f
  have hh : d ∣ n := ⟨qt n d+1,by rw [Nat.mul_add,mul_one]; have := (eqn hn hd).2.1;omega⟩
  rcases p.eq_one_or_self_of_dvd d hh with a|a <;> omega

end Inward
