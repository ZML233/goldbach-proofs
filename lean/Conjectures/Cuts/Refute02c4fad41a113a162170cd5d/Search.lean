import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Compile
import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Bounded

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP
open List.Vector

theorem read_eq {n k : ℕ} (x : Fin n → ℕ) (hx : ∀ i, x i < k)
    (s t : Store) (ha : Agree k s t) :
    ofFn (fun i => t (x i)) = ofFn (fun i => s (x i)) :=
  congrArg ofFn (funext fun i => ha _ (hx i))

theorem prepend_read {n : ℕ} (x : Fin n → ℕ) (k : ℕ) (s : Store) :
    ofFn (fun i => s (Fin.cases k x i)) = s k ::ᵥ ofFn (fun i => s (x i)) := by
  apply List.Vector.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem compile {n : ℕ} {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) (k : ℕ)
    (x : Fin n → ℕ) (hx : ∀ i, x i < k) :
    Calculates k (fun s => f (ofFn fun i => s (x i))) := by
  induction hf generalizing k with
  | zero =>
    refine ⟨clear k, fun s => ⟨_, run_clear _ _, fun l hl => ?_, ?_⟩⟩
    · simp [put, ne_of_lt hl]
    · simp [put]
  | succ =>
    simp only [head_ofFn]
    exact (Calculates.copy (hx 0)).succ
  | get i =>
    simp only [get_ofFn]
    exact Calculates.copy (hx i)
  | @comp m n f g _ _ hf hg =>
    refine compose (fs:=fun i s => g i (ofFn fun j => s (x j))) f ?_ ?_ ?_
    · exact fun i => hg i _ x (fun j => Nat.lt_of_lt_of_le (hx j) (Nat.le_add_right _ _))
    · exact fun i s t ha => congrArg (g i) (read_eq x hx s t ha)
    · exact hf (k+n) (fun i => k+i.val) (fun i => by omega)
  | @prec n f g _ _ hf hg =>
    simp only [head_ofFn, tail_ofFn]
    let y (i : Fin n) := x i.succ
    have hy : ∀ i, y i < k := fun i => hx _
    refine iterate (step:=fun s m v => g (m ::ᵥ v ::ᵥ ofFn (fun i => s (y i))))
      (hx 0) (hf k y hy) ?_ ?_
    · have h := hg (k+3) (Fin.cases (k+1) (Fin.cases k y)) (by
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · refine Fin.cases ?_ (fun l => ?_) j
          · change k < k+3; omega
          · simpa using Nat.lt_trans (hy l) (show k < k+3 by omega))
      simp only [prepend_read] at h
      exact h
    · intro s t ha
      rw [read_eq y hy s t ha]

theorem search_program : Calculates 2 (fun s => trial (s 0) (s 1)) := by
  have h := compile trial_vec 2 Fin.val (fun i => i.isLt)
  simpa only [head_ofFn, tail_ofFn] using! h

end ThreePCP
