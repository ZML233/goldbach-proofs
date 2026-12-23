import Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy.Actual

namespace D5

abbrev E8 := {p : Fin 8 × Fin 8 // p.1 < p.2}
def join8 (e : E8) := s(e.val.1,e.val.2)
def forbid (x y : Fin 8) : Prop := x.val / 2 = y.val / 2
def pm : Finset E8 := Finset.univ.filter fun e => e.val.1.val / 2 = e.val.2.val / 2
def usable := Finset.univ \ pm

lemma join_loop : Loop join8 := fun e => by rw [join8,Sym2.mk_isDiag_iff];exact e.property.ne

lemma join_inj : Function.Injective join8 := by
  intro e f eq
  rcases Sym2.eq_iff.mp eq with h|h
  · exact Subtype.ext (Prod.ext h.1 h.2)
  · have hlt := e.property
    rw [h.1,h.2] at hlt;exact (hlt.not_ge f.property.le).elim

lemma complete8reg (e:E8) : (Finset.univ.filter (fun z:E8 => join8 z=join8 e)).card=1 ∧
    ∀ x∈join8 e, (star join8 Finset.univ x).card=7 := by
  classical
  refine ⟨?_,fun x _ => ?_⟩
  · have eq : Finset.univ.filter (fun z:E8 => join8 z=join8 e) = {e} := by ext; simp [join_inj.eq_iff]
    simp [eq]
  · have eq : star join8 Finset.univ x =
        Finset.univ.filter (fun z:E8 => x=z.val.1 ∨ x=z.val.2) := by
      ext; simp [star,join8,Sym2.mem_iff]
    rw [eq];fin_cases x <;> decide

lemma complete8act : Finset.univ.map (Function.Embedding.refl (Fin 8)) = act join8 Finset.univ := by
  classical
  ext x
  have h : ∃e:E8, x=e.val.1 ∨ x=e.val.2 := by fin_cases x <;> decide
  obtain ⟨e,he⟩:=h
  have hx := act_mem join8 Finset.univ (Finset.mem_univ e) (v:=x) (by simpa [join8,Sym2.mem_iff] using he)
  simp [hx]

lemma pm_perfect : pm ⊆ Finset.univ ∧
    (∀e∈pm,∀f∈pm,¬Adj join8 e f) ∧
    ∀x∈act join8 Finset.univ, ∃e∈pm,x∈join8 e := by
  have sep : ∀e f:E8, e∈pm → f∈pm → e≠f → ∀x:Fin 8,
      ¬ ((x=e.val.1 ∨ x=e.val.2) ∧ (x=f.val.1 ∨ x=f.val.2)) := by decide +kernel
  have sat : ∀x:Fin 8, ∃e∈pm, x=e.val.1 ∨ x=e.val.2 := by decide +kernel
  refine ⟨Finset.subset_univ _,?_,?_⟩
  · rintro e he f hf ⟨ne,x,a,b⟩
    exact sep e f he hf ne x ⟨Sym2.mem_iff.mp a,Sym2.mem_iff.mp b⟩
  · intro x _; obtain ⟨e,he,h⟩ := sat x;exact ⟨e,he,Sym2.mem_iff.mpr h⟩

abbrev ColorHost := ∀ L : E8 → Finset ℕ, Exact usable L → Sol join8 usable L

end D5
