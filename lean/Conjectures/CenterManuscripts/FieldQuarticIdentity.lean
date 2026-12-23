import Mathlib

open Polynomial

private lemma quartic_right {K : Type} [Field K] (F G H : Polynomial K)
    (h : IsCoprime F G) (hf : F.natDegree ≤ 4) (hg : G.natDegree = 4)
    (hh : H.natDegree ≤ 7) :
    ∃ A B : Polynomial K, A.natDegree ≤ 3 ∧ B.natDegree ≤ 3 ∧ H = A*F+B*G := by
  obtain ⟨u,v,hu⟩ := h
  let A := (H*u) % G
  let B := H*v + ((H*u)/G)*F
  have eq : H = A*F+B*G := by
    have he := EuclideanDomain.mod_add_div (H*u) G
    unfold A B
    linear_combination -F * he - H * hu
  have hA : A.natDegree ≤ 3 := by
    have ht := natDegree_mod_lt (H*u) (q:=G) (by omega)
    unfold A
    omega
  refine ⟨A,B,hA,?_,eq⟩
  by_cases hb : B=0
  · simp [hb]
  have hn : G ≠ 0 := by rintro rfl;simp at hg
  have hAF := natDegree_mul_le (p:=A) (q:=F)
  have hs := natDegree_sub_le H (A*F)
  rw [show H-A*F=B*G by rw [eq];ring,natDegree_mul hb hn] at hs
  omega

theorem Conjectures.CenterManuscripts.FieldQuarticIdentity : (by
  classical
  exact ∀ (K : Type) [Field K] (F G : Polynomial K), IsCoprime F G → F.natDegree ≤ 4 → G.natDegree ≤ 4 → (F.natDegree = 4 ∨ G.natDegree = 4) → ∀ H : Polynomial K, H.natDegree ≤ 7 → ∃ A B : Polynomial K, A.natDegree ≤ 3 ∧ B.natDegree ≤ 3 ∧ H = A * F + B * G) := by
  intro K _ F G h hf hg hx H hh
  rcases hx with hx|hx
  · obtain ⟨B,A,hB,hA,he⟩ := quartic_right G F H h.symm hg hx hh
    exact ⟨A,B,hA,hB,he.trans (add_comm _ _)⟩
  · exact quartic_right F G H h hf hx hh
