import Conjectures.TriangleLogSaving.Jg04.Link
namespace JgFour
open Finset
open scoped Classical
variable {b v w z m j s a c : ℕ} {U : Pt} {L M : List ℕ} {F K : Fam}
    {q : ℕ → ℕ} {t : CT} {T : List CT}

theorem packBit (h : T[j]? = some t) :
    (pack v T).testBit j = cHit v t := by
  induction T generalizing j with
  | nil => simp at h
  | cons u T ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst u
      rw [pack,Nat.testBit_bit_zero]
    | succ j =>
      rw [List.getElem?_cons_succ] at h
      rw [pack,Nat.testBit_bit_succ,ih h]

theorem planMember (hz : Zone b z L) (h : admits T z L M v = true)
    (ht : checkT b q T = true) (sub : U ⊆ uD)
    (eq : uSet v = U ∨ uSet v = uD \ U) :
    ∃ m ∈ M, (acts (cFamily b) U → m.testBit 0 = true) ∧
      ∀ i t, T[i]? = some t → cSep U t → m.testBit (i+1) = true := by
  simp only [admits,List.any_eq_true,beq_iff_eq] at h
  obtain ⟨m,hm,e⟩ := h
  have lift (i : ℕ) (a : (topCode T z L v).testBit i = true) : m.testBit i = true := by
    have f := congrArg (fun n : ℕ => n.testBit i) e
    simp only [Nat.testBit_and,a,Bool.true_and] at f
    exact f
  refine ⟨m,hm,?_,?_⟩
  · intro g
    apply lift
    rw [topCode,Nat.testBit_bit_zero,Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro hmem
    exact ineffective (hz v (List.contains_iff_mem.mp hmem)) sub eq g
  · intro i t r k
    apply lift
    have p := (checkedT ht r).1
    rw [topCode,Nat.testBit_bit_succ,packBit r,← cSepHit p]
    rcases eq with eq|eq
    · rwa [eq]
    obtain ⟨l,u,f,_⟩ := cPoints p
    rw [eq]
    simp only [cSep,mem_sdiff,l,u,f,true_and] at k ⊢
    tauto

def accepted (M : List ℕ) (q : ℕ → ℕ) :=
  ∀ {P : List ℕ}, (∀ p ∈ P, p ∈ M) → (∀ i, q i ≤ totalHit i P) → 13 ≤ P.length

end JgFour
