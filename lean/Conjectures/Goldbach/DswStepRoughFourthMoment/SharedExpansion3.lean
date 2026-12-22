import Conjectures.Goldbach.DswStepRoughFourthMoment.PrimePool
import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedK4Rows
import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedSelector3

section
-- SharedExpansion3
open Finset Polynomial DSWWeak Score5Markers Score5Pool
open scoped Classical
noncomputable section
namespace SharedRecip3
variable {α V:Type} [DecidableEq V] [Fintype α] [DecidableEq α]
def pairRow (s:Finset V) (S:V→Finset α) (A:Fin 4→V→ℂ) (i l:Fin 4) (p:α) (g:α→ℂ) : ℂ :=
  ∏ k:Fin 4,∑v∈s,if (k=i ∨ k=l) ∧ p∉S v then 0 else A k v*∏q∈S v,g q

theorem rows_expand (s:Finset V) (S:V→Finset α) (A:Fin 4→V→ℂ) (m:ℕ) :
  let N:=24*m+1
  ∀ c:ℕ→ℂ,∀ μ:ℕ→(α→Fin 9)→ℝ,∀ g:ℕ→(α→Fin 9)→α→ℂ,
  (∀T:Fin 4→Finset α,(∀i,(T i).card≤m) →
    (if distinctRows T then (0:ℂ) else 1) =
      ∑j∈range N,c j*∑y,(μ j y:ℂ)*(∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),∑p:α,
        if p∈T i ∧ p∈T l then rowProd T (g j y) else 0)) →
  (∀x∈Fintype.piFinset (fun _:Fin 4=>s), (∏k:Fin 4,A k (x k))≠0 → ∀i,(S (x i)).card≤m) →
  (∑x∈(Fintype.piFinset (fun _:Fin 4=>s)).filter (fun x=>¬distinctRows (fun i=>S (x i))),∏ k:Fin 4,A k (x k)) =
     ∑j∈range N,c j*∑y,(μ j y:ℂ)*(∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),∑p:α,
       pairRow s S A i l p (g j y)) := by
  classical
  intro N c μ g hsel hslots
  let X:=Fintype.piFinset (fun _:Fin 4=>s)
  let B:=fun x:Fin 4→V=>∏k,A k (x k)
  let Sx:=fun (x:Fin 4→V) k=>S (x k)
  let Z:=fun (x:Fin 4→V) j y i l p=> if p∈Sx x i ∧ p∈Sx x l then B x *rowProd (Sx x) (g j y) else 0
  have point (x:Fin 4→V) (hx:x∈X):
      (if ¬distinctRows (Sx x) then B x else 0)=
      ∑j∈range N,c j*∑y,(μ j y:ℂ)*(∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),∑p:α,Z x j y i l p) := by
    by_cases hb : B x=0
    · simp [hb,Z]
    have he := congrArg (fun v:ℂ=>B x*v) (hsel (Sx x) (hslots x hx hb))
    calc
      _=B x*(if distinctRows (Sx x) then 0 else 1):=by split_ifs <;> simp_all
      _=_:=by
        refine he.trans ?_
        simp only [mul_sum]
        apply sum_congr rfl;intro j _
        apply sum_congr rfl;intro y _
        apply sum_congr rfl;intro i _
        apply sum_congr rfl;intro l _
        apply sum_congr rfl;intro p _
        dsimp only [Z];split <;> ring
  have combine (j:ℕ) (y:α→Fin 9) (i l:Fin 4) (p:α):
      (∑x∈X,Z x j y i l p) = pairRow s S A i l p (g j y) := by
    unfold pairRow;rw [Finset.prod_univ_sum]
    apply sum_congr rfl;intro x hx
    by_cases h:p∈Sx x i ∧ p∈Sx x l
    · dsimp only [Z];rw [if_pos h]
      unfold B rowProd;rw [←prod_mul_distrib]
      apply prod_congr rfl;intro k _
      have hk:¬((k=i ∨ k=l) ∧ p∉S (x k)) :=by
        rintro ⟨rfl|rfl,hp⟩
        · exact hp h.1
        · exact hp h.2
      rw [if_neg hk]
    · dsimp only [Z];rw [if_neg h];symm
      by_cases hi:p∈Sx x i
      · have hl:p∉S (x l):=fun hl=>h ⟨hi,hl⟩
        apply prod_eq_zero (mem_univ l);simp [hl]
      · apply prod_eq_zero (mem_univ i);simp [show p∉S (x i) from hi]
  rw [sum_filter]
  change (∑x∈X,if ¬distinctRows (Sx x) then B x else 0)=_
  rw [sum_congr rfl point]
  simp only [mul_sum]
  rw [sum_comm (s:=X) (t:=range N)]
  apply sum_congr rfl;intro j _
  rw [sum_comm (s:=X) (t:=univ)]
  apply sum_congr rfl;intro y _
  rw [sum_comm (s:=X) (t:=univ)]
  apply sum_congr rfl;intro i _
  rw [sum_comm (s:=X) (t:=univ.filter _)]
  apply sum_congr rfl;intro l _
  rw [sum_comm (s:=X) (t:=univ)]
  apply sum_congr rfl;intro p _
  simp only [←mul_sum,combine]
end SharedRecip3
end
end
