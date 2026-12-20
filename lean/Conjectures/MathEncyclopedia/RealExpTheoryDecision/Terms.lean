import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Compiler
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Machine
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Trace

/- SPDX-License-Identifier: Apache-2.0
The de Bruijn level of a variable is the position of the innermost
binder for its name, counted from the outside. The default valuation is zero.
-/

namespace RealExpDecision

open OMA.TarskiH3

def envRead (e : List ℕ) (σ : X) : X :=
  fun i => if e.idxOf i < e.length then σ (level e i) else 0

theorem envRead_nil (σ : X) : envRead [] σ = fun _ => 0 := by
  funext i
  simp [envRead]

theorem envRead_cons (i : ℕ) (e : List ℕ) (σ : X) (r : ℝ) :
    envRead (i :: e) (Function.update σ e.length r) =
      Function.update (envRead e σ) i r := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [envRead, level]
  · rw [Function.update_of_ne hj]
    simp only [envRead, List.idxOf_cons_ne e (Ne.symm hj), List.length_cons,
      Nat.succ_lt_succ_iff]
    split
    · have hl : level (i :: e) j = level e j := by
        simp only [level, List.idxOf_cons_ne e (Ne.symm hj), List.length_cons]
        omega
      rw [hl, Function.update_of_ne (by unfold level; omega)]
    · rfl

def GoodT (w : Word) (f : T) : Prop :=
  ∀ e : List ℕ, ∃ t : OTerm, t.isBounded e.length = true ∧
    resolveTerm e w = tListEnc t ∧
    ∀ σ : X, t.eval ℝ (fun _ => 0) σ = f (envRead e σ)

theorem good_zero : GoodT zWord (fun _ => 0) :=
  fun _ => ⟨.zero, rfl, rfl, fun _ => rfl⟩

theorem good_one : GoodT oWord (fun _ => 1) :=
  fun _ => ⟨.one, rfl, rfl, fun _ => rfl⟩

theorem good_var (i : ℕ) : GoodT (varWord i) (fun x => x i) := by
  intro e
  by_cases h : e.idxOf i < e.length
  · refine ⟨.bvar (level e i), ?_, ?_, fun σ => ?_⟩
    · change decide (level e i < e.length) = true
      exact decide_eq_true (by unfold level; omega)
    · simp [resolveTerm, varWord, resolve, h, tListEnc]
    · change σ (level e i) = envRead e σ i
      exact (ite_eq_left h).symm
  · refine ⟨.zero, rfl, ?_, fun σ => ?_⟩
    · simp [resolveTerm, varWord, resolve, h, tListEnc]
    · change (0 : ℝ) = envRead e σ i
      exact (ite_eq_right h).symm

variable {a b : Word} {f g : T}

theorem GoodT.neg (ha : GoodT a f) : GoodT (uni 9 a) (fun x => -f x) := by
  intro e
  obtain ⟨t, ht, hc, he⟩ := ha e
  refine ⟨.neg t, ht, congrArg (List.cons 9) hc, fun σ => ?_⟩
  exact congrArg Neg.neg (he σ)

theorem GoodT.exp (ha : GoodT a f) : GoodT (uni 3 a) (fun x => Real.exp (f x)) := by
  intro e
  obtain ⟨t, ht, hc, he⟩ := ha e
  refine ⟨.exp t, ht, congrArg (List.cons 3) hc, fun σ => ?_⟩
  exact congrArg Real.exp (he σ)

theorem GoodT.add (ha : GoodT a f) (hb : GoodT b g) :
    GoodT (bin 1 a b) (fun x => f x + g x) := by
  intro e
  obtain ⟨t, ht, hc, he⟩ := ha e
  obtain ⟨u, hu, hd, hf⟩ := hb e
  refine ⟨.add t u, by simp [OTerm.isBounded, ht, hu], ?_, fun σ => ?_⟩
  · unfold resolveTerm at hc hd
    simp only [bin, resolveTerm, List.map_cons, List.map_append, hc, hd, tListEnc]
    rfl
  · exact congrArg₂ (· + ·) (he σ) (hf σ)

theorem GoodT.mul (ha : GoodT a f) (hb : GoodT b g) :
    GoodT (bin 5 a b) (fun x => f x * g x) := by
  intro e
  obtain ⟨t, ht, hc, he⟩ := ha e
  obtain ⟨u, hu, hd, hf⟩ := hb e
  refine ⟨.mul t u, by simp [OTerm.isBounded, ht, hu], ?_, fun σ => ?_⟩
  · unfold resolveTerm at hc hd
    simp only [bin, resolveTerm, List.map_cons, List.map_append, hc, hd, tListEnc]
    rfl
  · exact congrArg₂ (· * ·) (he σ) (hf σ)

end RealExpDecision
