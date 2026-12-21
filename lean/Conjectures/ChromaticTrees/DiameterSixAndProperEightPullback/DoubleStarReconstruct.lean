module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.DoubleStarAlignment
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.DoubleStarCut
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.SideFactors
import Mathlib.Tactic.FinCases

section

public section

namespace DiameterSix.DoubleStar
open Classical Finset SimpleGraph Graph MvPolynomial
noncomputable section
variable {A B : Type*} [Fintype A] [Fintype B]

theorem reconstruct_joined (p : A → Fin 2) (q : B → Fin 2) (c d : Fin 2 → ℕ)
    (w : A → ℕ) (v : B → ℕ)
    (fp : ∀ i, Nonempty (Fiber p i)) (fq : ∀ i, Nonempty (Fiber q i))
    (wp : ∀ a, 0 < w a) (wq : ∀ b, 0 < v b)
    (hc : ({c 0,c 1} : Multiset ℕ) = {d 0,d 1})
    (hw : univ.val.map w = univ.val.map v)
    (hx : OrdinaryCSFEq (joined p c w) (joined q d v)) :
    Nonempty (joined p c w ≃g joined q d v) := by
  classical
  have hsum : c 0 + c 1 = d 0 + d 1 := by simpa using congrArg Multiset.sum hc
  have prod (n : ℕ) :
      chromaticEval (side p c w 0) (X : Fin n → MvPolynomial _ ℚ) * chromaticEval (side p c w 1) X =
      chromaticEval (side q d v 0) X * chromaticEval (side q d v 1) X := by
    rw [color_product, color_product, hx n, diagonal_eq c d w v hsum hw]
  let G (i : Fin 2) := side p c w i
  let H (i : Fin 2) := side q d v i
  have tg (i : Fin 2) : (G i).IsTree := twig_tree (c i) (fun a : Fiber p i => w a.val)
  have th (i : Fin 2) : (H i).IsTree := twig_tree (d i) (fun b : Fiber q i => v b.val)
  have eqprod := csf_product_eq_of_coloring_products (G 0) (G 1) (H 0) (H 1) (tg 0) (tg 1) (th 0) (th 1) prod
  have pair := power_factors (tg 0) (tg 1) (th 0) (th 1) eqprod
  have get_profile (i j : Fin 2) (he : csfInPowerSums (G i) = csfInPowerSums (H j)) :
      (c i = d j ∧ pool p w i = pool q v j) ∨ (pool p w i = {d j} ∧ pool q v j = {c i}) := by
    letI := fp i
    letI := fq j
    exact twig_profiles (c i) (d j) (fun a : Fiber p i => w a.val) (fun b : Fiber q j => v b.val)
      (fun a => wp a.val) (fun b => wq b.val) ((ordinaryCSFEq_iff_csfInPowerSums_eq (tg i) (th j)).mpr he)
  rcases pair with same | swap
  · apply align_joined p q c d w v hc
    intro i
    fin_cases i
    · exact get_profile 0 0 same.1
    · exact get_profile 1 1 same.2
  · let e := Equiv.swap (0 : Fin 2) 1
    have he0 : e 0 = 1 := by simp [e]
    have he1 : e 1 = 0 := by simp [e]
    have swapped_hubs : ({c 0,c 1} : Multiset ℕ) = {d (e 0),d (e 1)} := by
      rw [he0,he1,hc]
      exact Multiset.cons_swap _ _ _
    have profiles (i : Fin 2) :
        (c i = d (e i) ∧ pool p w i = pool q v (e i)) ∨
          (pool p w i = {d (e i)} ∧ pool q v (e i) = {c i}) := by
      fin_cases i
      · change (c 0 = d (e 0) ∧ pool p w 0 = pool q v (e 0)) ∨
          (pool p w 0 = {d (e 0)} ∧ pool q v (e 0) = {c 0})
        rw [he0]
        exact get_profile 0 1 swap.1
      · change (c 1 = d (e 1) ∧ pool p w 1 = pool q v (e 1)) ∨
          (pool p w 1 = {d (e 1)} ∧ pool q v (e 1) = {c 1})
        rw [he1]
        exact get_profile 1 0 swap.2
    obtain ⟨j,hj,hpj⟩ := aligned_profiles c (d ∘ e) (pool p w) (pool q v ∘ e) swapped_hubs profiles
    exact joined_iso p q c d w v (j.trans e) hj hpj

end
end DiameterSix.DoubleStar
end
end
