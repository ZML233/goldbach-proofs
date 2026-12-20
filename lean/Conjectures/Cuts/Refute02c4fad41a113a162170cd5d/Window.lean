import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Land

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP

def tabulate {α : Type} (n : ℕ) (f : ℕ → α) := (List.range n).map f
@[simp] theorem tab_length {α : Type} (n : ℕ) (f : ℕ → α) : (tabulate n f).length = n := by
  simp [tabulate]
theorem tab_get {α : Type} {n i : ℕ} (f : ℕ → α) (hi : i < n) :
    (tabulate n f)[i]? = some (f i) := by
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simp [tabulate]

theorem slot_ok {α : Type} {x : List α} {i : ℕ} {c : α} (h : x[i]? = some c) :
    i < x.length := (List.getElem?_eq_some_iff.mp h).choose

theorem word_eq {α : Type} {a b : List α} (e : a.length = b.length)
    (h : ∀ i < a.length, a[i]? = b[i]?) : a = b := by
  apply List.ext_getElem e
  intro i hi hi'
  have he := h i hi
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] at he
  exact Option.some.inj he

/-- A sampling window records the position of the first sample relative to each end.
The balance equation here removes all rounding cases at concatenation boundaries. -/
structure Window (d z : ℕ) (w : Word) (e : ℕ) (y : Word) : Prop where
  start : z < d
  stop : e < d
  bal : z + y.length*d = w.length+e
  get : ∀ i < y.length, y[i]? = w[z+i*d]?

namespace Window
variable {d z e b : ℕ} {w u y v : Word}

theorem id (hz : z < d) : Window d z [] z [] :=
  ⟨hz, hz, by simp, fun _ h => by simp at h⟩

theorem compose (h : Window d z w e y) (g : Window d e u b v) :
    Window d z (w++u) b (y++v) := by
  have h₁ := h.bal
  have h₂ := g.bal
  refine ⟨h.start, g.stop, ?_, ?_⟩
  · rw [List.length_append, List.length_append, Nat.add_mul]; omega
  · intro i hi
    rw [List.length_append] at hi
    by_cases hy : i < y.length
    · have hx := Nat.mul_le_mul_right d hy
      rw [Nat.succ_mul] at hx
      have := h.stop
      rw [List.getElem?_append_left hy, h.get i hy, List.getElem?_append_left (by omega)]
    · have he : z + i*d = w.length + (e + (i-y.length)*d) := by
        have eq := congrArg (fun k => k*d) (Nat.add_sub_of_le (le_of_not_gt hy))
        change (y.length + (i-y.length))*d = i*d at eq
        rw [Nat.add_mul] at eq
        omega
      rw [List.getElem?_append_right (by omega), he, at_append, g.get _ (by omega)]

theorem unique (h : Window d z w e y) (g : Window d z w b v) : e = b ∧ y = v := by
  have h₁ := h.bal
  have h₂ := g.bal
  have he := h.stop
  have hb := g.stop
  have hl : y.length = v.length := by
    rcases lt_trichotomy y.length v.length with hl | hl | hl
    · have hm := Nat.mul_le_mul_right d hl
      rw [Nat.succ_mul] at hm
      omega
    · exact hl
    · have hm := Nat.mul_le_mul_right d hl
      rw [Nat.succ_mul] at hm
      omega
  rw [hl] at h₁
  exact ⟨by omega, word_eq hl (fun i hi => (h.get i hi).trans (g.get i (by omega)).symm)⟩

theorem exists_out (hz : z < d) (w : Word) : ∃ e y, Window d z w e y := by
  let m := w.length+(d-1-z)
  let n := m/d
  let e := d-1-m % d
  have hmod := Nat.mod_lt m (show 0 < d by omega)
  have hb : z+n*d = w.length+e := by
    have hd := Nat.div_add_mod m d
    rw [Nat.mul_comm d] at hd
    unfold n e
    unfold m at *
    omega
  let f := fun i => w.getD (z+i*d) false
  refine ⟨e, tabulate n f, hz, by unfold e; omega, by rw [tab_length]; exact hb, ?_⟩
  intro i hi
  rw [tab_length] at hi
  have hx := Nat.mul_le_mul_right d hi
  rw [Nat.succ_mul] at hx
  have he : e < d := by unfold e; omega
  have h : z+i*d < w.length := by omega
  rw [tab_get _ hi]
  simp [f, List.getD, List.getElem?_eq_getElem h]

theorem factor (h : Window d z w e y) (g : Window d z (w++u) b v) :
    ∃ r, v = y++r ∧ Window d e u b r := by
  obtain ⟨k, r, hr⟩ := exists_out h.stop u
  obtain ⟨rfl, rfl⟩ := g.unique (h.compose hr)
  exact ⟨r, rfl, hr⟩

end Window

namespace Sheet

def Trace (S : Sheet) (z : ℕ) (v : Word) (e : ℕ) (y : Word) :=
  Window S.d z (S.text v) e y

theorem text_append (S : Sheet) (a b : Word) : S.text (a++b) = S.text a ++ S.text b :=
  List.flatMap_append

namespace Trace
variable {S : Sheet} {z e b : ℕ} {v w y u : Word}
theorem join (h : S.Trace z v e y) (g : S.Trace e w b u) : S.Trace z (v++w) b (y++u) := by
  unfold Trace; rw [text_append]; exact Window.compose h g

theorem factor (h : S.Trace z v e y) (g : S.Trace z (v++w) b u) :
    ∃ r, u = y++r ∧ S.Trace e w b r := by
  unfold Trace at g
  rw [text_append] at g
  exact Window.factor h g

theorem nil (h : z < S.d) : S.Trace z [] z [] := Window.id h
theorem single {b' : Bool} (h : Window S.d z (S.write b') e y) : S.Trace z [b'] e y := by
  simpa [Trace, text] using h
end Trace
end Sheet
end ThreePCP
