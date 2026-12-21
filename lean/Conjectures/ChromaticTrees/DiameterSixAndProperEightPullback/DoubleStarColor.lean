module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.WeightedLeaves
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

section

public section

namespace DiameterSix.DoubleStar
open Classical Finset SimpleGraph Graph
noncomputable section

variable {A K R : Type*} [Fintype A] [Fintype K] [CommRing R]

abbrev joined (p : A → Fin 2) (c : Fin 2 → ℕ) (w : A → ℕ) :=
  inflate (attachLeaves (⊤ : SimpleGraph (Fin 2)) p) (Sum.elim c w)

abbrev side (p : A → Fin 2) (c : Fin 2 → ℕ) (w : A → ℕ) (s : Fin 2) :=
  inflate (attachLeaves (⊥ : SimpleGraph Unit) (fun _ : {a : A // p a = s} => ()))
    (Sum.elim (fun _ => c s) (fun a => w a.val))

abbrev armActivity (a : K → R) (w : ℕ) (i : K) : R :=
  ∑ j ∈ univ.filter (fun j => j ≠ i), a j * otherActivity a j ^ w

abbrev sideActivity (p : A → Fin 2) (c : Fin 2 → ℕ) (w : A → ℕ) (a : K → R)
    (s : Fin 2) (i : K) : R :=
  (a i * otherActivity a i ^ c s) * (∏ t ∈ univ.filter (fun t => p t = s), armActivity a (w t) i)

theorem side_color (p : A → Fin 2) (c : Fin 2 → ℕ) (w : A → ℕ) (a : K → R) (s : Fin 2) :
    chromaticEval (side p c w s) a = ∑ i, sideActivity p c w a s i := by
  classical
  rw [chromatic_inflate]
  have he := weighted_attach (⊥ : SimpleGraph Unit) (fun _ : {a : A // p a = s} => ())
    (fun (_ : Unit) i => a i * otherActivity a i ^ c s)
    (fun (t : {a : A // p a = s}) i => a i * otherActivity a i ^ w t.val)
  rw [show (fun u i => a i * otherActivity a i ^ Sum.elim (fun _ : Unit => c s)
        (fun t : {t : A // p t = s} => w t.val) u) =
      Sum.elim (fun (_ : Unit) i => a i * otherActivity a i ^ c s)
        (fun (t : {t : A // p t = s}) i => a i * otherActivity a i ^ w t.val) by
      funext u; cases u <;> rfl]
  rw [he]
  unfold weightedColoring
  let e : (Unit → K) ≃ K := Equiv.funUnique Unit K
  have ht (f : Unit → K) :
      (∀ u v, (⊥ : SimpleGraph Unit).Adj u v → f u ≠ f v) := by simp
  have term (f : Unit → K) :
      (if ∀ u v, (⊥ : SimpleGraph Unit).Adj u v → f u ≠ f v then
        ∏ u : Unit, (a (f u) * otherActivity a (f u) ^ c s) *
          ∏ v ∈ univ.filter (fun (_ : {t : A // p t = s}) => () = u),
            armActivity a (w v.val) (f u) else 0) = sideActivity p c w a s (e f) := by
    rw [if_pos (ht f), Fintype.prod_unique]
    change (a (f ()) * otherActivity a (f ()) ^ c s) *
      (∏ v ∈ univ.filter (fun (_ : {t : A // p t = s}) => () = ()),
        armActivity a (w v.val) (f ())) = sideActivity p c w a s (f ())
    have hfilt : (univ.filter (fun (_ : {t : A // p t = s}) => () = ())) = univ := by simp
    rw [hfilt]
    unfold sideActivity
    congr 1
    have hu : (univ : Finset A).subtype (fun t => p t = s) = univ := by ext t; simp
    rw [← hu]
    exact prod_subtype_eq_prod_filter (fun t => armActivity a (w t) (f ()))
  calc
    _ = ∑ f : Unit → K, sideActivity p c w a s (e f) := by
      apply sum_congr
      · ext f; simp
      · intro f _
        simpa only [armActivity] using term f
    _ = _ := e.sum_comp _

private theorem top_colors (f : Fin 2 → K) :
    (∀ u v, (⊤ : SimpleGraph (Fin 2)).Adj u v → f u ≠ f v) ↔ f 0 ≠ f 1 := by
  refine ⟨fun h => h 0 1 (by decide), ?_⟩
  intro h u v huv
  fin_cases u <;> fin_cases v
  · exact huv.elim rfl
  · exact h
  · exact h.symm
  · exact huv.elim rfl

theorem joined_color (p : A → Fin 2) (c : Fin 2 → ℕ) (w : A → ℕ) (a : K → R) :
    chromaticEval (joined p c w) a =
      ∑ i, ∑ j, if i ≠ j then sideActivity p c w a 0 i * sideActivity p c w a 1 j else 0 := by
  classical
  rw [chromatic_inflate]
  have he := weighted_attach (⊤ : SimpleGraph (Fin 2)) p
    (fun u i => a i * otherActivity a i ^ c u)
    (fun v i => a i * otherActivity a i ^ w v)
  rw [show (fun u i => a i * otherActivity a i ^ Sum.elim c w u) =
      Sum.elim (fun u i => a i * otherActivity a i ^ c u)
        (fun v i => a i * otherActivity a i ^ w v) by funext u; cases u <;> rfl, he]
  unfold weightedColoring
  let e := finTwoArrowEquiv K
  let term (pair : K × K) :=
    if pair.1 ≠ pair.2 then sideActivity p c w a 0 pair.1 * sideActivity p c w a 1 pair.2 else 0
  have ht (f : Fin 2 → K) :
      (if ∀ u v, (⊤ : SimpleGraph (Fin 2)).Adj u v → f u ≠ f v then
        ∏ u : Fin 2, (a (f u) * otherActivity a (f u) ^ c u) *
          ∏ v ∈ univ.filter (fun v => p v = u), armActivity a (w v) (f u) else 0) = term (e f) := by
    unfold term
    have hf : (e f).1 = f 0 := rfl
    have hg : (e f).2 = f 1 := rfl
    simp only [hf, hg]
    by_cases hc : f 0 ≠ f 1
    · rw [if_pos ((top_colors f).mpr hc), if_pos hc, Fin.prod_univ_two] <;> rfl
    · rw [if_neg (fun h => hc ((top_colors f).mp h)), if_neg hc]
  calc
    _ = ∑ f : Fin 2 → K, term (e f) := by
      apply sum_congr
      · ext f; simp
      · intro f _
        have hh := ht f
        by_cases hf : ∀ u v, (⊤ : SimpleGraph (Fin 2)).Adj u v → f u ≠ f v
        · rw [if_pos hf] at hh ⊢
          refine Eq.trans ?_ hh
          apply prod_congr rfl
          intro u _
          dsimp only
          congr 1
          apply prod_congr
          · ext v; simp
          · intro v _
            rfl
        · rw [if_neg hf] at hh ⊢
          exact hh
    _ = _ := (e.sum_comp term).trans (Fintype.sum_prod_type term)

end
end DiameterSix.DoubleStar
end
end
