import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Terms

/- SPDX-License-Identifier: Apache-2.0
A correct formula fragment preserves the context after emitting its
entire code, regardless of the output already on the tape.
-/

namespace RealExpDecision

open OMA.TarskiH3

def GoodP (p : Script) (f : P) : Prop :=
  ∀ e : List ℕ, ∃ φ : OForm, φ.isBounded e.length = true ∧
    (∀ o : List ℕ, p.foldl emit (e, o) = (e, o ++ fListEnc e.length φ)) ∧
    ∀ σ : X, φ.Realize ℝ (fun _ => 0) σ ↔ f (envRead e σ)

theorem good_false : GoodP falsity (fun _ => False) :=
  fun _ => ⟨.bot, rfl, fun _ => rfl, fun _ => Iff.rfl⟩

theorem GoodT.le {a b : Word} {f g : T} (ha : GoodT a f) (hb : GoodT b g) :
    GoodP (weakLe a b) (fun x => f x ≤ g x) := by
  intro e
  obtain ⟨t, ht, hc, he⟩ := ha e
  obtain ⟨u, hu, hd, hf⟩ := hb e
  refine ⟨.le t u, by simp [OForm.isBounded, ht, hu], fun o => ?_, fun σ => ?_⟩
  · simp [weakLe, emit, fListEnc, hc, hd]
  · change t.eval ℝ (fun _ => 0) σ ≤ u.eval ℝ (fun _ => 0) σ ↔ _
    rw [he, hf]

variable {p q : Script} {f g : P}

theorem GoodP.imp (hp : GoodP p f) (hq : GoodP q g) :
    GoodP (imply p q) (fun x => f x → g x) := by
  intro e
  obtain ⟨φ, hφ, hc, he⟩ := hp e
  obtain ⟨ψ, hψ, hd, hf⟩ := hq e
  refine ⟨.imp φ ψ, by simp [OForm.isBounded, hφ, hψ], fun o => ?_, fun σ => ?_⟩
  · change (p ++ q).foldl emit (e, o ++ [3]) = _
    rw [List.foldl_append, hc, hd]
    simp [fListEnc]
  · exact imp_congr (he σ) (hf σ)

theorem GoodP.not (hp : GoodP p f) : GoodP (negate p) (fun x => ¬f x) :=
  hp.imp good_false

theorem GoodP.and (hp : GoodP p f) (hq : GoodP q g) :
    GoodP (both p q) (fun x => f x ∧ g x) := by
  have eq : (fun x => f x ∧ g x) = (fun x => ¬(f x → ¬g x)) := by
    funext x
    exact propext (by tauto)
  rw [eq]
  exact (hp.imp hq.not).not

private theorem emit_enter (i : ℕ) (e o : List ℕ) :
    emit (e, o) (5 + i, []) = (i :: e, o ++ [7]) := by
  have h (j : ℕ) (hj : j < 5) : 5 + i ≠ j := by omega
  simp only [emit, h 0 (by decide), h 1 (by decide), h 2 (by decide),
    h 3 (by decide), h 4 (by decide), ↓reduceIte, Nat.add_sub_cancel_left]

theorem GoodP.all (i : ℕ) (hp : GoodP p f) :
    GoodP (bindAll i p) (fun x => ∀ r : ℝ, f (Function.update x i r)) := by
  intro e
  obtain ⟨φ, hφ, hc, he⟩ := hp (i :: e)
  refine ⟨.all e.length φ, ?_, fun o => ?_, fun σ => ?_⟩
  · simp only [List.length_cons] at hφ
    simp [OForm.isBounded, hφ]
  · rw [bindAll, List.foldl_cons, emit_enter, List.foldl_append, hc]
    simp [emit, fListEnc]
  · change (∀ r : ℝ, φ.Realize ℝ (fun _ => 0) (Function.update σ e.length r)) ↔ _
    apply forall_congr'
    intro r
    rw [he, envRead_cons]

end RealExpDecision
