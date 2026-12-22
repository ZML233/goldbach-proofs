import Conjectures.Goldbach.DswStepRoughFourthMoment.GenuineCount4
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakRealRow

section
-- GenuineMass4
open Finset Polynomial
open scoped Classical
noncomputable section
namespace Score4DSW
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem genuine_complete_abs (ψ:K→ℂ) (hn:∀x,‖ψ x‖=1) (M P V C Q b w:K[X])
    (r h:ℕ) (hM:M.Monic) (hr:M.natDegree=r) :
    ‖genuineComplete ψ M P V C Q b w r h‖ ≤ (Fintype.card K:ℝ)^h := by
  unfold genuineComplete
  calc _ ≤ ∑ t∈Mi.V K h, ‖(Mi.E ψ (X^h) (b*t)*Mi.E ψ (V*(C*P)) (Q*(V*t))) *
            ∑ z∈(Mi.V K r).filter (fun z=>M∣(V*(C*P))*z-1),Mi.E ψ M (w*(V*t)*z)‖ := norm_sum_le _ _
       _ ≤ ∑ _t∈Mi.V K h,(1:ℝ) := by
           apply sum_le_sum; intro t _
           rw [DSWWeak.inverse_selection (V*(C*P)) M r hM hr]
           split_ifs <;> simp only [Mi.E, norm_mul, hn, one_mul, mul_zero, norm_zero, zero_le_one, le_refl]
       _ = _ := by simp [Mi.cardV]




theorem genuine_mass (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y)
    (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1) (M P V Q b w i:K[X]) (r h c k:ℕ)
    (hM:M.Monic) (hr:M.natDegree=r) (hP:P.Monic) (hV:V.Monic) (hPi:M∣P*i-1)
    (hw0:w≠0) (hw:w.natDegree<M.natDegree) (hp:0<h) (hk:0<k) (hb:b.natDegree=0)
    (weight:K[X]→ℂ) (hwt:∀ A∈Mi.M K c, ‖weight A‖≤1) :
    let L := r + max (c+1-h) (Q/P).natDegree
    ∑ C∈Mi.M K c, ‖weight C*genuineComplete ψ M P V C Q b w r h‖ ≤
      (Fintype.card K:ℝ)^h * ((Fintype.card K)^(c+1-h)*((L+1)^((Fintype.card K)^k)*2^(L/k)):ℕ) := by
  intro L
  let g := fun C:K[X]=>genuineComplete ψ M P V C Q b w r h
  let A := (Mi.M K c).filter (fun C=>g C≠0)
  have hA : ∀ C∈A,C∈Mi.M K c := fun _ hh=>(mem_filter.mp hh).1
  have hsmall : ((w*i) % M).natDegree<r := by
    rw [←hr]; apply (natDegree_lt_iff_degree_lt (marked_residue_ne M P w i hPi hw0 hw)).mpr
    exact (degree_mod_lt _ hM.ne_zero).trans_eq (degree_eq_natDegree hM.ne_zero)
  have hi : A.card ≤ (Fintype.card K)^(c+1-h)*((L+1)^((Fintype.card K)^k)*2^(L/k)) := by
    apply genuine_complete_count ψ ha hn hnt M P V Q b w i r h c k L hM hP hV hPi hw0 hw hp hk hb A hA (fun _ hh=>(mem_filter.mp hh).2)
    intro S hS
    have hd : S.natDegree≤c+1-h := by
      by_cases h0 : S=0
      · simp [h0]
      · exact ((natDegree_lt_iff_degree_lt h0).mpr (Mi.memV.mp hS)).le
    have hs : (S-Q/P).natDegree≤max (c+1-h) (Q/P).natDegree :=
      (natDegree_sub_le _ _).trans (max_le_max_right _ hd)
    have hprod : (M*(S-Q/P)).natDegree≤L :=
      natDegree_mul_le.trans (by dsimp [L]; rw [hr]; omega)
    apply (natDegree_add_le _ _).trans
    exact max_le (by dsimp [L];omega) hprod
  calc
    _ = ∑ C∈A, ‖weight C*g C‖ := by
        symm;apply sum_subset (filter_subset ..);intro C hC hnC
        have hz : g C=0 := by
          by_contra hh; exact hnC (mem_filter.mpr ⟨hC,hh⟩)
        simp [hz]
    _ ≤ ∑ _C∈A,(Fintype.card K:ℝ)^h := by
        apply sum_le_sum;intro C hC
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hwt C (hA C hC)) (norm_nonneg _)).trans
          (by rw [one_mul]; exact genuine_complete_abs ψ hn M P V C Q b w r h hM hr)
    _ = (Fintype.card K:ℝ)^h * (A.card:ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (by positivity)
end Score4DSW
end
end
