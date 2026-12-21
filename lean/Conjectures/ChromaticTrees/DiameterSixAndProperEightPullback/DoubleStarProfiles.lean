module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.DoubleStarException
import Mathlib.Data.Fintype.EquivFin

section

public section

namespace DiameterSix.DoubleStar
open Classical Finset SimpleGraph Graph CoreTypesGraph
noncomputable section

variable {A B : Type*} [Fintype A] [Fintype B]

theorem pair_eq_iff {X : Type*} [DecidableEq X] (a b c d : X) :
    ({a,b} : Multiset X) = {c,d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have hc : c ∈ ({a,b} : Multiset X) := by rw [h]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact Or.inl ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp h)⟩
    · have hh : c ::ₘ ({a} : Multiset X) = c ::ₘ {d} :=
        (Multiset.cons_swap a c 0).symm.trans h
      exact Or.inr ⟨Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp hh),rfl⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact Multiset.cons_swap _ _ _

private theorem singleton_weights {X : Type*} [Fintype X] [Unique X] (w : X → ℕ) :
    univ.val.map w = {w default} := by
  have hu : (univ : Finset X) = {default} := by
    classical
    ext x
    simp [Subsingleton.elim]
  rw [hu]
  rfl

theorem twig_profiles [Nonempty A] [Nonempty B] (c d : ℕ) (w : A → ℕ) (v : B → ℕ)
    (hw : ∀ a, 0 < w a) (hv : ∀ b, 0 < v b)
    (he : OrdinaryCSFEq (twig c w) (twig d v)) :
    (c = d ∧ univ.val.map w = univ.val.map v) ∨ (univ.val.map w = {d} ∧ univ.val.map v = {c}) := by
  classical
  have obs := (degreeLeaves_of_ordinaryCSFEq _ _ (twig_tree c w) (twig_tree d v)
    (twig_order c w hw) (twig_order d v hv) he).2.2
  have ha : 0 < Fintype.card A := Fintype.card_pos
  have hb : 0 < Fintype.card B := Fintype.card_pos
  by_cases hc : 2 ≤ Fintype.card A + c
  · rw [twig_labels c w hw hc] at obs
    by_cases hd : 2 ≤ Fintype.card B + d
    · rw [twig_labels d v hv hd] at obs
      have count := congrArg Multiset.card obs
      simp only [Multiset.card_add, Multiset.card_singleton, Multiset.card_map, ← Finset.card_def, Finset.card_univ] at count
      have hab : Fintype.card A = Fintype.card B := by omega
      by_cases hlarge : 1 < Fintype.card A
      · have filt := congrArg (Multiset.filter (fun x : ℕ × ℕ => x.1 ≠ 1)) obs
        have hA : Fintype.card A ≠ 1 := by omega
        have hB : Fintype.card B ≠ 1 := by omega
        have hc' : c = d := by
          simpa [Multiset.filter_add, Multiset.filter_map, Multiset.filter_singleton, Function.comp_def, hA, hB, hab] using filt
        have htab := obs
        rw [hab,hc'] at htab
        have hh := congrArg (Multiset.map Prod.snd) (add_left_cancel htab)
        exact Or.inl ⟨hc', by simpa only [Multiset.map_map, Function.comp_def] using hh⟩
      · letI : Unique A := (Fintype.card_eq_one_iff_nonempty_unique.mp (by omega)).some
        letI : Unique B := (Fintype.card_eq_one_iff_nonempty_unique.mp (by omega)).some
        have ww := singleton_weights w
        have vv := singleton_weights v
        have oo := congrArg (Multiset.map Prod.snd) obs
        simp only [Multiset.map_add, Multiset.map_singleton, Multiset.map_map, Function.comp_def, ww, vv] at oo
        have hh : ({c, w default} : Multiset ℕ) = {d, v default} := oo
        rcases (pair_eq_iff _ _ _ _).mp hh with h | h
        · exact Or.inl ⟨h.1, ww.trans ((congrArg (fun k : ℕ => ({k} : Multiset ℕ)) h.2).trans vv.symm)⟩
        · exact Or.inr ⟨ww.trans (congrArg (fun k : ℕ => ({k} : Multiset ℕ)) h.2),
            vv.trans (congrArg (fun k : ℕ => ({k} : Multiset ℕ)) h.1.symm)⟩
    · have hd0 : d = 0 := by omega
      subst d
      letI : Unique B := (Fintype.card_eq_one_iff_nonempty_unique.mp (by omega)).some
      rw [twig_exception_labels v hv] at obs
      have count := congrArg Multiset.card obs
      simp only [Multiset.card_add, Multiset.card_singleton, Multiset.card_map, ← Finset.card_def, Finset.card_univ] at count
      omega
  · have hc0 : c = 0 := by omega
    subst c
    letI : Unique A := (Fintype.card_eq_one_iff_nonempty_unique.mp (by omega)).some
    rw [twig_exception_labels w hw] at obs
    by_cases hd : 2 ≤ Fintype.card B + d
    · rw [twig_labels d v hv hd] at obs
      have count := congrArg Multiset.card obs
      simp only [Multiset.card_add, Multiset.card_singleton, Multiset.card_map, ← Finset.card_def, Finset.card_univ] at count
      omega
    · have hd0 : d = 0 := by omega
      subst d
      letI : Unique B := (Fintype.card_eq_one_iff_nonempty_unique.mp (by omega)).some
      rw [twig_exception_labels v hv] at obs
      have heq := congrArg Prod.snd (Multiset.singleton_inj.mp obs)
      have heq' : w default = v default := by simpa using heq
      exact Or.inl ⟨rfl, (singleton_weights w).trans (by rw [heq', ← singleton_weights v])⟩

end
end DiameterSix.DoubleStar
end
end
