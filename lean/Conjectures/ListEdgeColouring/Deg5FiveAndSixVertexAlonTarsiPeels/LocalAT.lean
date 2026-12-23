import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.Fixture

open Finset MvPolynomial

namespace D5Peel
variable {n m : ℕ} (u v : Fin m → Fin n)
def Pairs := (univ : Finset (Fin m × Fin m)).filter fun e =>
  e.1 < e.2 ∧ (u e.1=u e.2 ∨ u e.1=v e.2 ∨ v e.1=u e.2 ∨ v e.1=v e.2)
noncomputable def Q : MvPolynomial (Fin m) ℤ :=
  ∏ e ∈ Pairs u v, (X e.1 - X e.2)
noncomputable def alpha (w:Fin m→ℕ) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm w

theorem color_of_cert (w:Fin m→ℕ) (full:(alpha w).degree=(Pairs u v).card)
    (nz:(Q u v).coeff (alpha w)≠0) : Colourable u v w := by
  classical
  intro L len
  have ub : (Q u v).totalDegree ≤ (Pairs u v).card := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ e ∈ Pairs u v, (1:ℕ) := Finset.sum_le_sum (fun e _ => by
        apply (MvPolynomial.totalDegree_sub _ _).trans
        simp [MvPolynomial.totalDegree_X])
      _ = _ := by simp
  have ht : (alpha w).degree=(Q u v).totalDegree := by
    apply le_antisymm (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr nz))
    exact ub.trans_eq full.symm
  let ZL (i:Fin m):Finset ℤ := (L i).image Int.ofNat
  have many (i:Fin m) : alpha w i < (ZL i).card := by
    rw [show (ZL i).card=(L i).card from card_image_of_injective _ (fun _ _ h=>Int.ofNat.inj h)]
    exact len i
  obtain ⟨s, hs, nonzero⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero
    (Q u v) (alpha w) nz ht.symm ZL many
  let c (i:Fin m) := (s i).toNat
  have castc (i:Fin m) : (c i:ℤ)=s i := by
    obtain ⟨x,hx,h⟩ := mem_image.mp (hs i)
    simp only [c,←h,Int.toNat_natCast,Int.ofNat_eq_natCast]
  refine ⟨c,?_,?_⟩
  · intro i
    obtain ⟨x,hx,h⟩ := mem_image.mp (hs i)
    simpa [c,←h] using hx
  · have ordered {i j:Fin m} (lt:i<j) (h:touch u v i j) : c i≠c j := by
      have edge : (i,j)∈Pairs u v := mem_filter.mpr ⟨mem_univ _,lt,h⟩
      intro equal
      have val : s i=s j := (castc i).symm.trans ((congrArg (fun x:ℕ=>(x:ℤ)) equal).trans (castc j))
      apply nonzero
      simp only [Q,map_prod,map_sub,MvPolynomial.eval_X]
      exact Finset.prod_eq_zero edge (sub_eq_zero.mpr val)
    intro i j ne h
    rcases lt_or_gt_of_ne ne with l|l
    · exact ordered l h
    · apply Ne.symm
      apply ordered l
      rcases h with h|h|h|h <;> simp [touch,h]
end D5Peel
