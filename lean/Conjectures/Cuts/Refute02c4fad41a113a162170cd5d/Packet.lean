import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Bright

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP

/-- A sector has 4096 potential writers and enough space after them for a safe wrap. -/
def qSize : ℕ := 131200
def packSize : ℕ := 537920000
def group32 : Word := true :: black 31
def core (r : ℕ) := black r ++ copies 4096 group32
def sector (r : ℕ) := core r ++ black (128-r)
def pulse := sector 11 ++ copies 4099 (sector 7)

/-- Start the secondary startup writers at residue 19. An extra 31 blanks
complete the last group, so all writer groups have identical width. -/
def startWord := black 18 ++ copies 383 group32

@[simp] theorem group_length : group32.length = 32 := by simp [group32]
theorem core_length (r : ℕ) : (core r).length = r + 131072 := by
  rw [core, List.length_append, black_length, copies.length, group_length]
theorem sector_length {r : ℕ} (hr : r ≤ 128) : (sector r).length = qSize := by
  rw [sector, List.length_append, core_length, black_length, qSize]; omega
theorem pulse_length : pulse.length = packSize := by
  rw [pulse, List.length_append, copies.length, sector_length (by decide), sector_length (by decide)]
  rfl
theorem start_length : startWord.length = 12274 := by
  rw [startWord, List.length_append, copies.length, group_length, black_length]

theorem group_form {i : ℕ} (hi : Writer i) (n : ℕ) : Form Writer i (copies n group32) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    rw [copies.succ, Form.add, group_length]
    exact ⟨⟨fun _ => hi, Form.blank _ _ _⟩, ih (by unfold Writer at *; omega)⟩

theorem sector_form (i r : ℕ) (hr : Writer (i+r)) : Form Writer i (sector r) := by
  rw [sector, Form.add, core, Form.add, black_length]
  exact ⟨⟨Form.blank _ _ _, group_form hr _⟩, Form.blank _ _ _⟩

theorem pulse_form {i : ℕ} (hi : i % 32 = 0) : Form Writer i pulse := by
  have aux (n i : ℕ) (h : i % 32 = 0) : Form Writer i (copies n (sector 7)) := by
    induction n generalizing i with
    | zero => trivial
    | succ n ih =>
      rw [copies.succ, Form.add, sector_length (by decide)]
      exact ⟨sector_form _ _ (by unfold Writer; omega), ih _ (by unfold qSize; omega)⟩
  rw [pulse, Form.add, sector_length (by decide)]
  exact ⟨sector_form _ _ (by unfold Writer; omega), aux _ _ (by unfold qSize; omega)⟩

theorem start_form : Form Writer 1 startWord := by
  rw [startWord, Form.add, black_length]
  exact ⟨Form.blank _ _ _, group_form (by decide) _⟩

/-- Whole units of work, indexed by the absolute command position. -/
inductive Chunk (D : ℕ) : ℕ → Word → List ℕ → Prop
  | blank (i) : Chunk D i [false] []
  | dummy {i} : i % 32 = 3 → Chunk D i [true] []
  | packet {i v} : i % D = qSize*v → Chunk D i pulse [v]

inductive Chain (D : ℕ) : ℕ → Word → List ℕ → Prop
  | nil (i) : Chain D i [] []
  | cons {i a b l r} : Chunk D i a l → Chain D (i+a.length) b r → Chain D i (a++b) (l++r)

variable {D i j : ℕ} {a b : Word} {l r : List ℕ}

theorem Chunk.single (h : Chunk D i a l) : Chain D i a l := by
  simpa only [List.append_nil] using Chain.cons h (Chain.nil _)

theorem Chunk.bounds (h : Chunk D i a l) : 0 < a.length ∧ a.length ≤ packSize := by
  cases h with
  | blank | dummy => exact ⟨by decide, by unfold packSize; decide⟩
  | packet => rw [pulse_length]; exact ⟨by unfold packSize; decide, le_refl _⟩

theorem Chain.append (h : Chain D i a l) (g : Chain D (i+a.length) b r) :
    Chain D i (a++b) (l++r) := by
  induction h with
  | nil => exact g
  | cons h _ ih =>
    rw [List.length_append, ← Nat.add_assoc] at g
    rw [List.append_assoc, List.append_assoc]
    exact .cons h (ih g)

theorem Chain.join (h : Chain D i a l) (g : Chain D (i+a.length) b []) : Chain D i (a++b) l := by
  simpa only [List.append_nil] using h.append g

theorem Chain.pad (i n : ℕ) : Chain D i (black n) [] := by
  induction n generalizing i with
  | zero => exact .nil _
  | succ n ih => exact .cons (.blank i) (ih _)

theorem Chain.pop (h : Chain D i a l) (hne : 0 < a.length) :
    ∃ v u y z, a = v++u ∧ l = y++z ∧ Chunk D i v y ∧ Chain D (i+v.length) u z := by
  cases h with
  | nil => contradiction
  | cons h g => exact ⟨_,_,_,_,rfl,rfl,h,g⟩

theorem Chain.form (h : Chain D i a l) (hd : 32 ∣ D) : Form Writer i a := by
  induction h with
  | nil => trivial
  | @cons i v w y z hv _ ih =>
    rw [Form.add]
    refine ⟨?_,ih⟩
    cases hv with
    | blank => exact ⟨by simp, trivial⟩
    | dummy h => exact ⟨fun _ => Or.inl h, trivial⟩
    | packet h =>
      apply pulse_form
      rw [← Nat.mod_mod_of_dvd i hd, h]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (by unfold qSize; decide) _)

def agreeClock (D i k j : ℕ) := k % D = (i+4+qSize*j) % D

theorem clock32 {k : ℕ} (hd : 32 ∣ D) (h : agreeClock D i k j) : k % 32 = (i+4) % 32 := by
  unfold agreeClock at h
  rw [← Nat.mod_mod_of_dvd k hd, h, Nat.mod_mod_of_dvd _ hd]
  unfold qSize; omega

def pending (D i : ℕ) := decide (i % D = 0)

end ThreePCP
