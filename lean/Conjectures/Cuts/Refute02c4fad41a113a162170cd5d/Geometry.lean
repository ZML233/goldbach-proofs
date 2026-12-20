import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Read

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP

def Writer (i : ℕ) := i % 32 = 3 ∨ i % 32 = 7 ∨ i % 32 = 11 ∨ i % 32 = 19
def Backup (i : ℕ) := i % 32 = 5 ∨ i % 32 = 9 ∨ i % 32 = 13 ∨ i % 32 = 21
def Plain (i : ℕ) := i % 32 = 4 ∨ i % 32 = 8 ∨ i % 32 = 12 ∨ i % 32 = 20
def Active (i : ℕ) := i = 0 ∨ Writer i ∨ Backup i
def Hot (i : ℕ) := i % 32 = 0 ∨ Writer i ∨ Backup i
def Pin (t j : ℕ) := j = 0 ∨ j = t-2 ∨ j = t-1

instance (i : ℕ) : Decidable (Writer i) := by unfold Writer; infer_instance
instance (i : ℕ) : Decidable (Backup i) := by unfold Backup; infer_instance
instance (i : ℕ) : Decidable (Plain i) := by unfold Plain; infer_instance
instance (i : ℕ) : Decidable (Active i) := by unfold Active; infer_instance
instance (t j : ℕ) : Decidable (Pin t j) := by unfold Pin; infer_instance

def white (n : ℕ) := List.replicate n true
def black (n : ℕ) := List.replicate n false
def mesh (t : ℕ) := tabulate (t+1) (fun j => decide (¬ Pin t j))

@[simp] theorem white_length (n : ℕ) : (white n).length = n := List.length_replicate
@[simp] theorem black_length (n : ℕ) : (black n).length = n := List.length_replicate
@[simp] theorem mesh_length (t : ℕ) : (mesh t).length = t+1 := tab_length _ _
theorem white_add (n m : ℕ) : white (n+m) = white n ++ white m := List.replicate_add _ _ _
theorem white_get {i n : ℕ} (hi : i < n) : (white n)[i]? = some true := by
  simp [white, hi]
theorem mesh_get {t i : ℕ} (hi : i < t+1) : (mesh t)[i]? = some (decide (¬ Pin t i)) :=
  tab_get _ hi

structure Board where
  t : ℕ
  D : ℕ
  large : 32 ≤ t
  wide : 32 ≤ D
  aligned : 32 ∣ D
  period : D ∣ t-1
  col : ℕ → ℕ → Word
  size : ∀ i j, (col i j).length = t+1
  start : ∀ j, j < t-2 → (col 0 j)[0]? = some true
  penult : ∀ i, col i (t-2) = white (t+1)
  last : ∀ i, col i (t-1) = if i = D-1 ∨ Plain i then white (t+1) else mesh t
  dark : ∀ i j, ¬ Active i → j < t-2 → col i j = black (t+1)
  light : ∀ i j, Backup i → j < t-2 → col i j = white (t+1)

namespace Board
variable (B : Board)

def d := B.D*B.t

theorem tpos : 0 < B.t := by have := B.large; omega
theorem dpos : 3*B.t ≤ B.d := Nat.mul_le_mul_right _ (by have := B.wide; omega)
theorem dlarge : 2 ≤ B.d := by have := B.dpos; have := B.large; omega
theorem product : B.t+1 ≤ (B.t+1)*B.d :=
  Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) B.dlarge)

def ink (y : ℕ) : Bool :=
  let w := (y+B.t-2) % B.d
  (B.col (w/B.t) (w % B.t)).getD ((y+B.t)/B.d) false

def sheet : Sheet where
  t := B.t
  d := B.d
  ht := by have := B.large; omega
  hd := B.dlarge
  W := tabulate ((B.t+1)*B.d - (B.t+1)) B.ink
  size := by rw [tab_length]; have := B.product; omega

theorem short_word : B.sheet.write true = white B.t ++ B.sheet.W := by
  change true :: (List.replicate (B.t-1) true ++ _) = List.replicate B.t true ++ _
  have h : List.replicate B.t true = true :: List.replicate (B.t-1) true := by
    have e := List.replicate_succ (a:=true) (n:=B.t-1)
    rwa [Nat.sub_add_cancel B.tpos] at e
  rw [h]; rfl

theorem short_len : (B.sheet.write true).length + 1 = (B.t+1)*B.d := by
  rw [B.short_word, List.length_append, white_length, Nat.add_comm B.t]; exact B.sheet.size

theorem long_word : B.sheet.write false = false :: B.sheet.W := rfl

theorem long_len : (B.sheet.write false).length + B.t = (B.t+1)*B.d := by
  rw [B.long_word, List.length_cons]
  have h : B.sheet.W.length + B.t + 1 = (B.t+1)*B.d := B.sheet.size
  omega

theorem coord {a b c : ℕ} (h : a < c) :
    (a + b*c) / c = b ∧ (a + b*c) % c = a := by
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h, Nat.mul_comm b c,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem limits {i j : ℕ} (hi : i < B.D) (hj : j < B.t) : i*B.t+j < B.d := by
  have h := Nat.mul_le_mul_right B.t hi
  rw [Nat.succ_mul] at h
  unfold d; omega

theorem lookup {y i j x k a : ℕ} (hi : i < B.D) (hj : j < B.t) (hx : x < B.t+1)
    (ha : a < B.d) (hy : y+B.t = a + x*B.d)
    (hw : y+B.t-2 = i*B.t+j + k*B.d) (hl : y < B.sheet.W.length) :
    B.sheet.W[y]? = (B.col i j)[x]? := by
  have h := tab_get B.ink (n:=(B.t+1)*B.d-(B.t+1)) (i:=y) (by
    change y < (tabulate _ B.ink).length at hl
    rwa [tab_length] at hl)
  have hc := B.limits hi hj
  have hw' : (y+B.t-2) % B.d = i*B.t+j := hw ▸ (coord (b:=k) hc).2
  have hd' : (y+B.t)/B.d = x := by rw [hy]; exact (coord ha).1
  have hq : (i*B.t+j)/B.t = i := by rw [Nat.add_comm]; exact (coord hj).1
  have hr : (i*B.t+j) % B.t = j := by rw [Nat.add_comm]; exact (coord hj).2
  rw [show B.sheet.W[y]? = some (B.ink y) from h]
  simp only [ink, hw', hq, hr, hd', List.getD, List.getElem?_eq_getElem
    (show x < (B.col i j).length by rwa [B.size]), Option.getD_some]

theorem sample_bound {z x : ℕ} (hz : z+1 < B.d) (hx : x < B.t+1) :
    z + x*B.d + 1 < (B.t+1)*B.d := by
  have h := Nat.mul_le_mul_right B.d hx
  rw [Nat.succ_mul x] at h
  omega

theorem short {i j : ℕ} (hi : i < B.D) (hj : j < B.t)
    (hz : i*B.t+j+2+1 < B.d) :
    B.sheet.Trace (i*B.t+j+2) [true] (i*B.t+j+3) (B.col i j) := by
  let z := i*B.t+j+2
  apply Sheet.Trace.single
  refine ⟨show z < B.d by unfold z; omega, hz, ?_, ?_⟩
  · rw [B.size]
    change _ + (B.t+1)*B.d = _ + _
    have := B.short_len; omega
  · intro x hx
    rw [B.size] at hx
    change _ = _[z+x*B.d]?
    rw [short_word]
    have hd := B.dpos
    have ht := B.large
    by_cases h : z+x*B.d < B.t
    · have hi0 : i = 0 := by
        by_contra ne
        have := Nat.le_mul_of_pos_left B.t (by omega : 0 < i)
        unfold z at h; omega
      have hx0 : x = 0 := by
        by_contra ne
        have := Nat.le_mul_of_pos_left B.d (by omega : 0 < x)
        omega
      have hj' : j < B.t-2 := by unfold z at h; omega
      rw [List.getElem?_append_left (by simpa using h), white_get h]
      exact hi0.symm ▸ hx0.symm ▸ B.start j hj'
    · rw [List.getElem?_append_right (by rw [white_length]; omega), white_length]
      have hs := B.sheet.size
      change B.sheet.W.length + B.t + 1 = (B.t+1)*B.d at hs
      have hl := B.sample_bound (z:=z) hz hx
      symm
      exact B.lookup (k:=x) hi hj hx (a:=z) (by unfold z; omega)
        (by omega) (by unfold z at *; omega) (by omega)

end Board
end ThreePCP
