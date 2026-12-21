import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Weights

namespace TwigTree
open Finset SimpleGraph ForestSignature
noncomputable section
open Classical

variable {n m : ℕ} {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)}
variable {A B C D U : Finset (Fin n)} {x y z v w : Fin n} {k l : ℕ}
variable {R : Type} [CommRing R] (a b : R)

def key (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :=
  (S.card,(boundary G S).card,(internal G S).card)

theorem key_count (G : SimpleGraph (Fin n)) (u v w : ℕ) :
    Fintype.card {S // key G S = (u,v,w)} = genDeg G u v w := by
  rw [Fintype.card_subtype]
  unfold genDeg
  refine congrArg Finset.card ?_
  ext S
  simp only [mem_filter,key,Prod.mk.injEq]

theorem key_perm {H : SimpleGraph (Fin n)} (h : EqStats G H) :
    ∃ e : Finset (Fin n) ≃ Finset (Fin n), ∀ S, key H (e S) = key G S := by
  have eq (i : ℕ × ℕ × ℕ) : Fintype.card {S // key G S = i} = Fintype.card {S // key H S = i} := by
    obtain ⟨u,v,w⟩ := i
    rw [key_count,key_count,h.gen]
  let f := fun i => Fintype.equivOfCardEq (eq i)
  refine ⟨(Equiv.sigmaFiberEquiv (key G)).symm.trans
    ((Equiv.sigmaCongr (Equiv.refl _) f).trans (Equiv.sigmaFiberEquiv (key H))),?_⟩
  intro S
  exact (f (key G S) ⟨S,rfl⟩).property

theorem invariance {H : SimpleGraph (Fin n)} (h : EqStats G H) :
    gen a b G univ = gen a b H univ := by
  obtain ⟨e,he⟩ := key_perm h
  have hh (K : SimpleGraph (Fin n)) :
      gen a b K univ =
      ∑ S : Finset (Fin n), if full K S then a ^ S.card * b ^ (boundary K S).card else 0 := by
    rw [gen]
    simp only [cut_global,powerset_univ]
  rw [hh,hh]
  apply Fintype.sum_equiv e
  intro S
  have h0 := he S
  simp only [key,Prod.mk.injEq] at h0
  simp only [full,h0.1,h0.2.1,h0.2.2]
  split <;> rename_i h <;> simp [h]

end
end TwigTree
