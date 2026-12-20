import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Payload
import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Surface

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP

/-- Ordinary ink is mode zero, startup mode one, and all-allowed mode two. -/
def paint (t mode offset : ℕ) (w : Word) :=
  if mode = 2 then white w.length
  else if mode = 1 then
    tabulate w.length (fun j => if (offset+j) % (t+1) = 0 then true else w.getD j false)
  else w

def block (t : ℕ) (b : Bool) := if b then white t else black t ++ [true]
def sketch (t : ℕ) (v : Word) := v.flatMap (block t)

@[simp] theorem paint_length (t m o : ℕ) (w : Word) :
    (paint t m o w).length = w.length := by unfold paint; split_ifs <;> simp

theorem paint_get {t m o i : ℕ} {w : Word} (hi : i < w.length) :
    (paint t m o w)[i]? =
    if m = 2 ∨ m = 1 ∧ (o+i) % (t+1) = 0 then some true else w[i]? := by
  by_cases h : m = 2
  · simp [paint,h, white_get hi]
  by_cases g : m = 1
  · rw [paint,ite_eq_right h,ite_eq_left g,tab_get _ hi]
    by_cases e : (o+i) % (t+1) = 0
    · simp [g,e]
    · simp [g,e,List.getD,List.getElem?_eq_getElem hi]
  · simp [paint,h,g]

theorem paint_add (t m o : ℕ) (x y : Word) :
    paint t m o (x++y) = paint t m o x ++ paint t m (o+x.length) y := by
  apply word_eq (by simp)
  intro i hi
  rw [paint_length,List.length_append] at hi
  rw [paint_get (by rwa [List.length_append])]
  by_cases h : i < x.length
  · rw [List.getElem?_append_left h, List.getElem?_append_left (by rwa [paint_length]),
      paint_get h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right
      (by rw [paint_length];omega),paint_length,paint_get (by omega),
      show o+x.length+(i-x.length)=o+i by omega]

@[simp] theorem paint_white (t m o n : ℕ) : paint t m o (white n) = white n := by
  apply word_eq (paint_length _ _ _ _)
  intro i hi
  rw [paint_length] at hi
  rw [paint_get hi]
  rw [white_length] at hi
  rw [white_get hi]; simp

theorem sketch_len (t : ℕ) (v : Word) :
    (sketch t v).length + v.count true = v.length*(t+1) := by
  induction v with
  | nil => simp [sketch]
  | cons b v ih =>
    rw [show sketch t (b::v) = block t b ++ sketch t v by rfl,
      List.length_append,List.count_cons,List.length_cons,Nat.succ_mul v.length]
    cases b <;> simp [block] <;> omega

theorem writer_next {i : ℕ} (h : Writer i) : ¬Writer (i+1) := by unfold Writer at *; omega

theorem paint_y {t m o e i : ℕ} {p s : Bool} (ht : 32 ≤ t) (he : e ≤ t-3)
    (hp : p = true → 0 < e) (hc : m = 1 → (o+e) % (t+1) = 0) (hm : s = true → m ≠ 2) :
    YBlock t s i p (paint t m o (black t ++ [true])) := by
  have hh (hs : s = true) (j : ℕ) (hj : j < t) (hne : j ≠ e) :
      (paint t m o (black t ++ [true]))[j]? = some false := by
    have h : ¬ (m = 2 ∨ m = 1 ∧ (o+j) % (t+1) = 0) := by
      rintro (g | ⟨g,h⟩)
      · exact hm hs g
      have eq : o+j ≡ o+e [MOD t+1] := h.trans (hc g).symm
      have h' : j % (t+1) = e % (t+1) := Nat.ModEq.add_left_cancel' o eq
      rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h'
      contradiction
    rw [paint_get (by simp;omega),ite_eq_right h,List.getElem?_append_left (by simpa)]
    simp [black,hj]
  refine ⟨by simp,?_,?_,?_⟩
  · rw [paint_get (by simp),List.getElem?_append_right (by simp),black_length,Nat.sub_self]
    simp
  · intro hs _
    by_cases h : e = 0
    · exact ⟨1,by omega,hh hs 1 (by omega) (by omega)⟩
    · exact ⟨0,by omega,hh hs 0 (by omega) (by omega)⟩
  · intro hs h j hj
    have := hp h
    unfold Pin at hj
    exact hh hs j (by omega) (by omega)

theorem paint_band {t i m o e : ℕ} {v : Word} {p s : Bool}
    (ht : 32 ≤ t) (hf : Form Writer i v) (he : e+v.count true ≤ t-3)
    (hp : p = true → 0 < e ∧ ¬Writer i)
    (hc : m = 1 → (o+e) % (t+1) = 0) (hm : s = true → m ≠ 2) :
    Band t s i p v (paint t m o (sketch t v)) (v.getLast?.getD p) := by
  induction v generalizing i p o e with
  | nil =>
    have h : paint t m o (sketch t []) = [] := List.length_eq_zero_iff.mp
      (by rw [paint_length]; rfl)
    rw [h]; exact .nil _ _
  | cons b v ih =>
    rw [Form] at hf
    rw [List.count_cons] at he
    rw [show sketch t (b::v) = block t b ++ sketch t v by rfl,paint_add,
      List.getLast?_cons,Option.getD_some]
    cases b with
    | true =>
      have hw := hf.1 rfl
      have hpp : p = false := by cases p with
                                | false => rfl
                                | true => exact False.elim ((hp rfl).2 hw)
      subst p
      simp only [block,ite_true,white_length,paint_white]
      apply Band.x hw
      refine ih (e:=e+1) hf.2 (by simp at he; omega) (fun _ => ⟨by omega, writer_next hw⟩) ?_
      intro h
      rw [show o+t+(e+1) = o+e+(t+1) by omega,Nat.add_mod_right]
      exact hc h
    | false =>
      change Band t s i p (false::v)
        (paint t m o (black t ++ [true]) ++ paint t m (o+(black t ++ [true]).length) (sketch t v)) _
      rw [List.length_append, black_length, List.length_singleton]
      refine .y (paint_y ht (by omega : e ≤ t-3) (fun h => (hp h).1) hc hm)
        (ih (e:=e) hf.2 (by simp at he;exact he) (by simp) ?_)
      intro h
      rw [show o+(t+1)+e = o+e+(t+1) by omega,Nat.add_mod_right]
      exact hc h

end ThreePCP
