import Conjectures.Goldbach.DswStepRoughFourthMoment.PairDiagonal4

section
-- MarkedIntegral4
open Finset Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace Score4DSW
open DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]


def markedRow (ψ:K→ℂ) (f:K[X]→ℂ) (β:K→ℂ) (a H d:ℕ) (ds:Multiset ℕ) (P u c w:K[X]) :=
  ∑ x∈Mi.M K (a-d) ×ˢ Mi.V K H, wtA f β H ds (P*x.1,x.2) *
    rowphase ψ (X^(a-H)) u c w (P*x.1,x.2)

theorem expand_sq {ι:Type*} (s:Finset ι) (x:ι→ℂ) :
    ((‖∑ i∈s,x i‖^2:ℝ):ℂ)=∑ i∈s,∑ k∈s,x i*conj (x k) := by
  have h:=Complex.mul_conj' (∑ i∈s,x i)
  push_cast at h ⊢
  rw [←h,map_sum,Finset.sum_mul]
  apply sum_congr rfl;intro i _;rw [Finset.mul_sum]

def markedIntegral (ψ:K→ℂ) (f:K[X]→ℂ) (β:K→ℂ) (a H d r j:ℕ) (ds:Multiset ℕ) (P:K[X]) : ℝ :=
  ∑ u∈Mi.V K j, ∑ c∈Mi.M K r, ∑ w∈(Mi.V K r).filter (fun w=>IsCoprime w c),
    ‖markedRow ψ f β a H d ds P u c w‖^2

theorem marked_integral_expand (ψ:K→ℂ) (f:K[X]→ℂ) (β:K→ℂ) (a H d r j:ℕ) (ds:Multiset ℕ) (P:K[X]) :
  (markedIntegral ψ f β a H d r j ds P:ℂ) =
  ∑ B∈Mi.M K (a-d),∑ C∈Mi.M K (a-d),∑ p∈Mi.V K H ×ˢ Mi.V K H,
    wtPair f β H ds (P*B) (P*C) p * pairIntegral ψ (P*B) (P*C) p.1 p.2 (X^(a-H)) r j := by
  classical
  let V:=Mi.V K H
  let M:=Mi.M K (a-d)
  let T:=M ×ˢ V
  let UV:=Mi.V K j
  let CM:=Mi.M K r
  let W:=fun c:K[X]=>(Mi.V K r).filter (fun w=>IsCoprime w c)
  let A:=fun x:K[X]×K[X]=>(P*x.1,x.2)
  let F:=fun (x y:K[X]×K[X]) (u c w:K[X])=>
    wtPair f β H ds (A x).1 (A y).1 (x.2,y.2) *
      (rowphase ψ (X^(a-H)) u c w (A x) * conj (rowphase ψ (X^(a-H)) u c w (A y)))
  have h (u c w:K[X]) :
    ((‖markedRow ψ f β a H d ds P u c w‖^2:ℝ):ℂ) = ∑ x∈T,∑ y∈T,F x y u c w := by
    unfold markedRow
    rw [expand_sq]
    apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _
    dsimp [F,A,wtPair];rw [map_mul];ring
  have z (x y:K[X]×K[X]) : (∑ u∈UV,∑ c∈CM,∑ w∈W c,F x y u c w)=
    wtPair f β H ds (A x).1 (A y).1 (x.2,y.2) * pairIntegral ψ (A x).1 (A y).1 x.2 y.2 (X^(a-H)) r j := by
    dsimp [F,A,pairIntegral,UV,CM,W];simp_rw [mul_sum]
  unfold markedIntegral
  simp only [Complex.ofReal_sum]
  simp_rw [h]
  change (∑ u∈UV,∑ c∈CM,∑ w∈W c,∑ x∈T,∑ y∈T,F x y u c w)=_
  simp_rw [sum_comm (s:=W _) (t:=T)]
  simp_rw [sum_comm (s:=CM) (t:=T)]
  simp_rw [sum_comm (s:=UV) (t:=T)]
  simp_rw [z]
  dsimp only [T,A]
  simp_rw [sum_product]
  apply sum_congr rfl;intro B _
  rw [sum_comm]
end Score4DSW
end
end
