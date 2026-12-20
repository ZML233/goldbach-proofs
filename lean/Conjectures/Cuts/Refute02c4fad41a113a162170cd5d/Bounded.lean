import Mathlib.Computability.Halting

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP
open Nat.Partrec (Code)
open Denumerable Encodable

/-- We specialize the search to the halting problem at input zero. -/
def trial (x d : ℕ) : ℕ :=
  cond (Code.evaln d (ofNat Code x) 0).isSome 0 1

theorem trial_prim : Primrec₂ trial := by
  exact Primrec.cond (Primrec.option_isSome.comp (Code.primrec_evaln.comp
    ((Primrec.snd.pair ((Primrec.ofNat Code).comp .fst)).pair (.const 0)))) (.const 0) (.const 1)

theorem trial_vec : @Nat.Primrec' 2 (fun v => trial v.head v.tail.head) :=
  Nat.Primrec'.prim_iff₂.mpr trial_prim

theorem succeeds (c : Code) :
    (∃ d, trial (encode c) d = 0) ↔ (c.eval 0).Dom := by
  simp only [trial, ofNat_encode, Part.dom_iff_mem, Code.evaln_complete]
  constructor
  · rintro ⟨d, hd⟩
    cases h : Code.evaln d c 0 with
    | none => simp [h] at hd
    | some v => exact ⟨v, d, h⟩
  · rintro ⟨v, d, hd⟩
    exact ⟨d, by rw [Option.mem_def] at hd; simp [hd]⟩

theorem reduce {α : Type} [Primcodable α] {p : α → Prop} {f : ℕ → α}
    (hf : Computable f) (he : ∀ x, p (f x) ↔ ∃ d, trial x d = 0) :
    ¬ComputablePred p := by
  rintro ⟨inst, h⟩
  apply ComputablePred.halting_problem 0
  have hp : ComputablePred (fun c : Code => p (f (encode c))) :=
    ⟨fun c => inst _, h.comp (hf.comp Computable.encode)⟩
  exact hp.of_eq fun c => (he _).trans (succeeds c)

end ThreePCP
