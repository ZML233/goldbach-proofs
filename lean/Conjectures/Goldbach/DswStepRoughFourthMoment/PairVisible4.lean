import Conjectures.Goldbach.DswStepRoughFourthMoment.PairIntegral4

section
-- PairVisible4
open Polynomial Finset
open scoped Classical
noncomputable section
namespace Score4DSW
open DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

lemma window_nonzero (G U V t s:K[X]) (a H b j:ℕ)
    (hG:G.Monic) (hU:U.Monic) (hV:V.Monic) (hgd:G.natDegree+b=a)
    (hu:U.natDegree=b) (hv:V.natDegree=b) (hHa:H≤a) (hp:0<H)
    (ht:t∈Mi.V K H) (hs:s∈Mi.V K H) (hZ:t*V-s*U≠0) :
    window (G*U*V) (X^(a-H)*(t*V-s*U)) j ↔ (t*V-s*U).natDegree+j < H+b := by
  let Z := t*V-s*U
  let D := G*U*V
  have hD : D.Monic := (hG.mul hU).mul hV
  have hm : ∀p∈Mi.V K H,p.natDegree<H := by
    intro p hx;by_cases h:p=0
    · simpa [h] using hp
    · exact (natDegree_lt_iff_degree_lt h).mpr (Mi.memV.mp hx)
  have hz : Z.natDegree<H+b := by
    apply (natDegree_sub_le _ _).trans_lt
    apply max_lt
    · exact natDegree_mul_le.trans_lt (by have := hm t ht; omega)
    · exact natDegree_mul_le.trans_lt (by have := hm s hs; omega)
  have hdn : D.natDegree=a+b := by dsimp [D]; rw [natDegree_mul (mul_ne_zero hG.ne_zero hU.ne_zero) hV.ne_zero,natDegree_mul hG.ne_zero hU.ne_zero];omega
  have hNZ : X^(a-H)*Z≠0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hZ
  have hsc : (X^(a-H)*Z).natDegree=a-H+Z.natDegree := by simpa only [Z,add_comm] using natDegree_X_pow_mul (a-H) hZ
  have hlt : (X^(a-H)*Z).degree<D.degree := by
    rw [degree_eq_natDegree hD.ne_zero]
    exact (natDegree_lt_iff_degree_lt hNZ).mp (by omega)
  change window D (X^(a-H)*Z) j ↔ Z.natDegree+j<H+b
  rw [window,(Polynomial.mod_eq_self_iff hD.ne_zero).mpr hlt,or_iff_right hNZ,hsc,hdn]
  omega

def visPairs (G U V : K[X]) (a H j:ℕ) :=
   (Mi.V K H ×ˢ Mi.V K H).filter (fun p=>p.1*V-p.2*U ≠0 ∧
      window (G*U*V) (X^(a-H)*(p.1*V-p.2*U)) j)



theorem vis_card_mul (G U V:K[X]) (a H b j:ℕ)
    (hG:G.Monic) (hU:U.Monic) (hV:V.Monic) (hgd:G.natDegree+b=a)
    (hu:U.natDegree=b) (hv:V.natDegree=b) (hHa:H≤a) (hb:b<H) (hcop:IsCoprime U V) :
    (visPairs G U V a H j).card*(Fintype.card K)^j ≤ (Fintype.card K)^(2*H) := by
  let W := fun (k : ℕ) (P:K[X])=>P=0 ∨ P.natDegree<k
  let S := {p:K[X]×K[X]| W H p.1 ∧ W H p.2 ∧ p.1*V-p.2*U≠0 ∧ W (H+b-j) (p.1*V-p.2*U)}
  have hF := nonzero_fiber_bound K b H j U V hb hU hV hu hv hcop
  have hf : S.Finite ∧ S.ncard ≤ (Fintype.card K)^(2*H-j) := hF
  have mm (x:K[X]) (hx:x∈Mi.V K H) : W H x := by
    by_cases he:x=0
    · exact Or.inl he
    · exact Or.inr ((natDegree_lt_iff_degree_lt he).mpr (Mi.memV.mp hx))
  have h1 (p:K[X]×K[X]) (h:p∈visPairs G U V a H j) : (p.1*V-p.2*U).natDegree+j<H+b := by
    obtain ⟨hf,hz,hw⟩:=mem_filter.mp h
    obtain ⟨hx,hy⟩:=mem_product.mp hf
    exact (window_nonzero G U V p.1 p.2 a H b j hG hU hV hgd hu hv hHa (by omega) hx hy hz).mp hw
  by_cases hj:H+b≤j
  · have he : visPairs G U V a H j=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp; have := h1 p hp;omega
    simp [he]
  · have hsub : (visPairs G U V a H j : Set (K[X]×K[X])) ⊆ S := by
      intro p hp
      obtain ⟨hm,hz,hw⟩:=mem_filter.mp hp
      obtain ⟨hx,hy⟩:=mem_product.mp hm
      exact ⟨mm _ hx,mm _ hy,hz,Or.inr (by have := h1 p hp;omega)⟩
    have hle := (Set.ncard_le_ncard hsub hf.1).trans hf.2
    rw [Set.ncard_coe_finset] at hle
    calc _ ≤ (Fintype.card K)^(2*H-j)*(Fintype.card K)^j := Nat.mul_le_mul_right _ hle
         _ = (Fintype.card K)^(2*H) := by rw [←pow_add];congr 1;omega
end Score4DSW
end
end
