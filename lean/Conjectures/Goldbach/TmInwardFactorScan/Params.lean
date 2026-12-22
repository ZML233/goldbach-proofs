import Conjectures.Goldbach.TmInwardFactorScan.Stop
open Finset
namespace Inward

variable {j n : ℕ}
def Ready (n j : ℕ) := valid n j ∧ ini n j < j ∧ dist n j+2*j ≤ n ∧
    n + ini n j = (j-1)*(dist n j + j)+j

lemma twoReady (hn : 4 ≤ n) : Ready n 2 := by
  unfold Ready valid ini dist
  simp;omega

lemma afterReady (M : more n j) : Ready n (j+1) := by
  obtain ⟨D,R,Q,H,V⟩ := prior M
  have hj := M.1
  have A := Nat.div_add_mod n j
  have B := Nat.mod_lt n (by omega : 0 < j)
  have C : n % j ≠ 0 := fun eq => M.2.2 (Nat.dvd_of_mod_eq_zero eq)
  have U := Nat.mul_le_mul_right (n/j) hj
  refine ⟨V,?_⟩
  simp only [dist,ini,ite_eq_right (show j+1 ≠ 2 by omega),Nat.add_sub_cancel]
  rw [Nat.sub_add_cancel (show j+1 ≤ n/j by omega)]
  have L : j*(n/j) ≥ 2*(n/j) := U
  omega

lemma fields (hn : 4 ≤ n) (b : ℤ) (R : Ready n j) :
    b ≤ startAt b n j - j - 1 ∧
    spot b n j = startAt b n j + ↑((ini n j+dist n j)/j) ∧
    (ini n j+dist n j) % j = off n j ∧
    edge b n j = spot b n j + ↑(gap n j) + 1 ∧
    startAt b n j ≤ spot b n j ∧ edge b n j ≤ b+n := by
  obtain ⟨V,I,N,F⟩ := R
  have hj := V.1
  obtain ⟨hr,hu,eq,ho⟩ := eqn hn hj
  have E : n + off n j = j*(qt n j+1) := by
    unfold off; rw [Nat.mul_add,mul_one]; omega
  have A : ini n j+dist n j+j*(qt n j+1) = off n j + j*(dist n j+j) := by
    have D : j-1+1 = j := by omega
    have G : j*(dist n j+j) = (j-1)*(dist n j+j) + (dist n j+j) := by
      calc
        _ = (j-1+1)*(dist n j+j) := by rw [D]
        _ = _ := by ring
    omega
  have low := qlow V
  have H : qt n j+1 ≤ dist n j+j := by
    by_contra! lt
    have := Nat.mul_le_mul_left j (show dist n j+j+1 ≤ qt n j+1 by omega)
    rw [Nat.mul_add j _ 1,Nat.mul_one] at this
    omega
  let k := dist n j+j-(qt n j+1)
  have U : ini n j+dist n j = k*j+off n j := by
    have T : k+(qt n j+1)=dist n j+j := by unfold k;omega
    have B := congrArg (j * ·) T
    rw [Nat.mul_add j k,mul_comm j k] at B
    omega
  have Q : (ini n j+dist n j)/j = k := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [add_mul,one_mul];omega
  have O : (ini n j+dist n j) % j = off n j := by
    have G := Nat.div_add_mod (ini n j+dist n j) j
    rw [Q,mul_comm j k] at G;omega
  have K := Int.natCast_nonneg k
  rw [Q]
  change (0:ℤ) ≤ ↑(dist n j+j-(qt n j+1)) at K
  unfold startAt spot gap edge k
  omega

end Inward
