import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedElementary
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakElementary

section
-- FrequencySupport4
open Polynomial Finset
namespace Score4DSW
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]


theorem support_of_sum_ne (ψ : K→ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
   (hn : ∀ x, ‖ψ x‖=1) (hnt : ∃ x, ψ x ≠ 1) (D F : K[X]) (h : ℕ)
   (hD : D.Monic) (hd : h≤D.natDegree) (hp : 0<h) (hs : (∑ t ∈ Mi.V K h, Mi.E ψ D (t*F)) ≠ 0) :
   F % D = 0 ∨ (F % D).natDegree+h < D.natDegree := by
  by_cases hz : F % D=0
  · exact Or.inl hz
  right
  by_contra! bad
  have hlarge : ¬ (F % D).degree < ((D.natDegree-h : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hz]; intro hlt
    have hx : (F % D).natDegree < D.natDegree-h := by exact_mod_cast hlt
    omega
  apply hs
  simpa only [mul_comm F] using (DSWWeak.short_cancel ψ ha hnt hD rfl hd hp (θ:=F) hlarge)



theorem fixed_divisor_of_sum_ne (ψ : K→ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hnt : ∃ x, ψ x ≠ 1)
    (M C P W U R L y b : K[X]) (h : ℕ) (hM : M.Monic) (hC : C.Monic) (hP : P.Monic)
    (hw : W.natDegree<M.natDegree) (hr : R=0 ∨ R.natDegree<P.natDegree)
    (hc : C.natDegree<h) (hb : b.natDegree=0) (hy : C*y=W+M*L) :
    let D := X^h*(M*C*P)
    let F := X^h*(C*y*P+M*(P*U+R))+b*(M*C*P)
    (∑ t ∈ Mi.V K h, Mi.E ψ D (t*F)) ≠ 0 → C ∣ W-M*U := by
  intro D F hs
  have hg : D.natDegree = h + M.natDegree + C.natDegree + P.natDegree := by
    dsimp [D]; rw [natDegree_X_pow_mul h (mul_ne_zero (mul_ne_zero hM.ne_zero hC.ne_zero) hP.ne_zero),natDegree_mul (mul_ne_zero hM.ne_zero hC.ne_zero) hP.ne_zero,natDegree_mul hM.ne_zero hC.ne_zero]; omega
  have hd : 0 < D.natDegree := by omega
  have hD : D.Monic := (monic_X_pow h).mul ((hM.mul hC).mul hP)
  have cut := support_of_sum_ne ψ ha hn hnt D F h hD (by omega) (by omega) hs
  have hh : (F % D).natDegree < M.natDegree+C.natDegree+P.natDegree := by
    rcases cut with hz|hu
    · rw [hz,natDegree_zero]; omega
    · omega
  have hrem : X^h*(W*P+M*R+(M*P)*(L+U-(F/D)*C))+b*(M*C*P)=F % D := by
    set k := F/D
    calc _ = F-D*k := by dsimp only [F,D]; rw [hy]; ring
         _ = _ := by have hz : D*k+F % D=F := EuclideanDomain.div_add_mod F D; linear_combination -hz
  exact long_support M C P W U R L (F/D) y b hM.ne_zero hP.ne_zero hw hr hc hb hy (by rwa [hrem])


theorem combine3 (ψ : K→ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (A B C x y z : K[X]) (hA : A.Monic) (hB : B.Monic) (hC : C.Monic) :
    Mi.E ψ A x * Mi.E ψ B y * Mi.E ψ C z =
      Mi.E ψ (A*B*C) ((B*C)*x+(A*C)*y+(A*B)*z) := by
  rw [Mi.eadd ψ ha,Mi.eadd ψ ha]
  have e1 : Mi.E ψ (A*B*C) ((B*C)*x)=Mi.E ψ A x := by
    rw [show A*B*C=(B*C)*A by ring]; exact Mi.liftE ψ (B*C) A x (hB.mul hC) hA
  have e2 : Mi.E ψ (A*B*C) ((A*C)*y)=Mi.E ψ B y := by
    rw [show A*B*C=(A*C)*B by ring]; exact Mi.liftE ψ (A*C) B y (hA.mul hC) hB
  rw [e1,e2,Mi.liftE ψ (A*B) C z (hA.mul hB) hC]

theorem fixed_divisor_three_phases (ψ : K→ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hnt : ∃ x, ψ x ≠ 1)
    (M C P W U R L y b : K[X]) (h : ℕ) (hM : M.Monic) (hC : C.Monic) (hP : P.Monic)
    (hw : W.natDegree<M.natDegree) (hr : R=0 ∨ R.natDegree<P.natDegree)
    (hc : C.natDegree<h) (hb : b.natDegree=0) (hy : C*y=W+M*L)
    (nonzero : (∑ t ∈ Mi.V K h, Mi.E ψ M (y*t)*Mi.E ψ (C*P) ((P*U+R)*t)*Mi.E ψ (X^h) (b*t)) ≠ 0) :
    C ∣ W-M*U := by
  apply fixed_divisor_of_sum_ne ψ ha hn hnt M C P W U R L y b h hM hC hP hw hr hc hb hy
  convert nonzero using 2
  rename_i t ht
  rw [combine3 ψ ha M (C*P) (X^h) (y*t) ((P*U+R)*t) (b*t) hM (hC.mul hP) (monic_X_pow h)]
  congr 1 <;> ring
end
end Score4DSW
end
