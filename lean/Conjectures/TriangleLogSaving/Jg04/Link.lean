import Conjectures.TriangleLogSaving.Jg04.PDefs
namespace JgFour
open Finset
open scoped Classical
variable {b v w z m j : ℕ} {U : Pt} {L M : List ℕ} {F K : Fam}
    {q : ℕ → ℕ} {t : CT} {T : List CT}

theorem lowerCount (j : ℕ) (f : Pt → ℕ) (G : Fam) (A : List Pt)
    (h : ∀ x ∈ G, x ∈ A ∧ (f x).testBit j = true) :
    G.card ≤ totalHit j (A.map f) := by
  induction A generalizing G with
  | nil =>
    have e : G = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro x hx; simpa using (h x hx).1)
    rw [e,card_empty]
    exact Nat.zero_le _
  | cons x A ih =>
    have a := ih (G.erase x) (by
      intro y hy
      obtain ⟨n,k⟩ := mem_erase.mp hy
      obtain ⟨m,e⟩ := h y k
      exact ⟨(List.mem_cons.mp m).resolve_left n,e⟩)
    rw [List.map_cons,totalHit]
    by_cases r : x ∈ G
    · have e := card_erase_add_one r
      rw [unitHit,ite_eq_left (h x r).2]
      omega
    rw [erase_eq_of_notMem r] at a
    omega

theorem checkedT (h : checkT b q T = true) (e : T[j]? = some t) :
    cGood t = true ∧ oldLoss b t + q (j+1) ≤ 2 := by
  induction T generalizing j q with
  | nil => simp at e
  | cons u T ih =>
    simp only [checkT,Bool.and_eq_true,decide_eq_true_eq] at h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at e
      subst u
      exact h.1
    | succ j =>
      rw [List.getElem?_cons_succ] at e
      exact ih (q:=fun i => q (i+1)) (j:=j) h.2 e

theorem oldCount (h : cGood t = true) (b : ℕ) :
    ((cFamily b).filter fun U => cSep U t).card ≤ oldLoss b t := by
  let R := (List.range 175).filter fun i => cKeep b i && cHit (uM i) t
  refine le_trans (card_le_card (t := R.toFinset.image uRow) ?_)
    (card_image_le.trans (List.toFinset_card_le R))
  intro U hu
  obtain ⟨m,q⟩ := mem_filter.mp hu
  obtain ⟨i,u,rfl⟩ := mem_image.mp m
  obtain ⟨l,k⟩ := cKeepOK.mp u
  apply mem_image_of_mem
  simp only [R,List.mem_toFinset,List.mem_filter,List.mem_range,Bool.and_eq_true]
  exact ⟨l,k,(cSepHit h _).mp q⟩

theorem supply (c : cTest K) (h : checkT b q T = true) (e : T[j]? = some t) :
    q (j+1) ≤ ((K \ cFamily b).filter fun U => cSep U t).card := by
  obtain ⟨g,f⟩ := checkedT h e
  obtain ⟨x,y,z,m,n,p⟩ := cPoints g
  have o := oldCount g b
  have a : 2 ≤ (K.filter fun U => cSep U t).card := c _ x _ y _ z m n p
  have u : (K.filter fun U => cSep U t) ⊆
      ((K \ cFamily b).filter fun U => cSep U t) ∪ ((cFamily b).filter fun U => cSep U t) := by
    intro U hu
    obtain ⟨k,r⟩ := mem_filter.mp hu
    by_cases hU : U ∈ cFamily b
    · exact mem_union_right _ (mem_filter.mpr ⟨hU,r⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨k,hU⟩,r⟩)
  have d := (card_le_card u).trans (card_union_le _ _)
  omega
end JgFour
