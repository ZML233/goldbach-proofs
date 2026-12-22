import Conjectures.Goldbach.DswStepRoughFourthMoment.FrequencySupport4
import Conjectures.Goldbach.DswStepRoughFourthMoment.MarkedDenCount4

section
-- CompleteSharedCount4
open Polynomial Finset
namespace Score4DSW
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
theorem bounded_remainders_of_sum_ne (ψ : K→ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hnt : ∃ x, ψ x ≠ 1)
    (M C P W U R L y b : K[X]) (h : ℕ) (hM : M.Monic) (hC : C.Monic) (hP : P.Monic)
    (hw : W.natDegree<M.natDegree) (hr : R=0 ∨ R.natDegree<P.natDegree)
    (hp : 0<h) (hb : b.natDegree=0) (hy : C*y=W+M*L) :
    let D := X^h*(M*C*P)
    let F := X^h*(C*y*P+M*(P*U+R))+b*(M*C*P)
    (∑ t ∈ Mi.V K h, Mi.E ψ D (t*F)) ≠ 0 → ∃ S : K[X], (S=0 ∨ h+S.natDegree≤C.natDegree) ∧ C∣W+M*(S-U) := by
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
  exact ⟨_,residue_support M C P W U R L (F/D) y b hM.ne_zero hP.ne_zero hw hr hb hy (by rwa [hrem])⟩
theorem bounded_remainders_three_phases (ψ : K→ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hnt : ∃ x, ψ x ≠ 1)
    (M C P W U R L y b : K[X]) (h : ℕ) (hM : M.Monic) (hC : C.Monic) (hP : P.Monic)
    (hw : W.natDegree<M.natDegree) (hr : R=0 ∨ R.natDegree<P.natDegree)
    (hp : 0<h) (hb : b.natDegree=0) (hy : C*y=W+M*L)
    (nonzero : (∑ t ∈ Mi.V K h, Mi.E ψ M (y*t)*Mi.E ψ (C*P) ((P*U+R)*t)*Mi.E ψ (X^h) (b*t)) ≠ 0) :
    ∃ S : K[X], (S=0 ∨ h+S.natDegree≤C.natDegree) ∧ C∣W+M*(S-U) := by
  apply bounded_remainders_of_sum_ne ψ ha hn hnt M C P W U R L y b h hM hC hP hw hr hp hb hy
  convert nonzero using 2
  rename_i t ht
  rw [combine3 ψ ha M (C*P) (X^h) (y*t) ((P*U+R)*t) (b*t) hM (hC.mul hP) (monic_X_pow h)]
  congr 1 <;> ring


theorem complete_count (ψ : K→ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hnt : ∃x,ψ x≠1) (M P W U R b : K[X]) (h c k L : ℕ)
    (hM : M.Monic) (hP : P.Monic) (hw : W.natDegree<M.natDegree) (hw0 : W≠0)
    (hr : R=0 ∨ R.natDegree<P.natDegree) (hp : 0<h) (hk : 0<k) (hb : b.natDegree=0)
    (As : Finset K[X]) (hm : ∀ C ∈ As, C ∈ Mi.M K c)
    (hs : ∀ C ∈ As, ∃ y l : K[X], C*y=W+M*l ∧
       (∑ t ∈ Mi.V K h, Mi.E ψ M (y*t)*Mi.E ψ (C*P) ((P*U+R)*t)*Mi.E ψ (X^h) (b*t)) ≠ 0)
    (hL : ∀ S∈Mi.V K (c+1-h), (W+M*(S-U)).natDegree ≤ L) :
    As.card ≤ (Fintype.card K)^(c+1-h)*((L+1)^((Fintype.card K)^k)*2^(L/k)) := by
  rw [← Mi.cardV K (c+1-h)]
  apply marked_count M W U _ As c k L hk hw0 hw hL
  intro C hmem
  obtain ⟨hC, hd⟩ := Mi.miff.mp (hm C hmem)
  obtain ⟨y,l,hy,ht⟩ := hs C hmem
  obtain ⟨S, hS, hv⟩ := bounded_remainders_three_phases ψ ha hn hnt M C P W U R l y b h hM hC hP hw hr hp hb hy ht
  refine ⟨hm C hmem, S, Mi.memV.mpr ?_, hv⟩
  rcases hS with rfl|hdeg
  · simp
  · exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (show S.natDegree<c+1-h by omega))
end
end Score4DSW
end
