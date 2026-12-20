import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact accounting for the recursive placement of complete binary grids. -/

namespace GN06.Packing

def width (w b : ℕ) (Δ : ℕ → ℕ) : ℕ → ℕ
  | 0 => (b+3)*w
  | j+1 => 2*Δ j

def fan (w b : ℕ) (Δ : ℕ → ℕ) (j : ℕ) : ℕ :=
  Δ j / width w b Δ j - 1

def perBlock (w b : ℕ) (Δ : ℕ → ℕ) (d : ℕ) : ℕ :=
  (∏ i ∈ Finset.range d, fan w b Δ i) * 2^d

def outer (w b : ℕ) (Δ : ℕ → ℕ) (D m : ℕ) : ℕ :=
  (m*w - 2*width w b Δ 0) / width w b Δ D

variable {w b : ℕ} {Δ : ℕ → ℕ} {D m G : ℕ}

theorem perBlock_zero (w b : ℕ) (Δ : ℕ → ℕ) : perBlock w b Δ 0 = 1 := by
  simp [perBlock]

theorem perBlock_succ (w b : ℕ) (Δ : ℕ → ℕ) (i : ℕ) :
    perBlock w b Δ (i+1) = (2 * fan w b Δ i) * perBlock w b Δ i := by
  rw [perBlock, perBlock, Finset.prod_range_succ, Nat.pow_succ]
  ac_rfl

/-- The step condition compares the actual center separation with
the previous block, counting its unused tail as part of its width. -/
def LongSteps (w b : ℕ) (Δ : ℕ → ℕ) (D : ℕ) : Prop :=
  ∀ i < D, 200*b*D*width w b Δ i ≤ Δ i

theorem width_pos (hw : 0 < w) (hb : 0 < b) (hg : LongSteps w b Δ D)
    {i : ℕ} (hi : i ≤ D) : 0 < width w b Δ i := by
  induction i with
  | zero => exact Nat.mul_pos (by omega : 0 < b+3) hw
  | succ i ih =>
    have hprev := ih (by omega)
    have hp := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 200) hb) (by omega : 0 < D)
    exact Nat.mul_pos (by decide : 0 < 2)
      (Nat.lt_of_lt_of_le (Nat.mul_pos hp hprev) (hg i hi))

/-- The retained width y lies in [0,x]. The loss is at most r/A of x,
written without division. -/
structure Saves (A r x y : ℕ) : Prop where
  fits : y ≤ x
  budget : A*x ≤ A*y + r*x

namespace Saves

variable {A i j x y z : ℕ}

theorem scale (h : Saves A i x y) (u : ℕ) : Saves A i (u*x) (u*y) := by
  refine ⟨Nat.mul_le_mul_left u h.fits, ?_⟩
  have hu := Nat.mul_le_mul_left u h.budget
  rw [Nat.mul_add, Nat.mul_left_comm u A x, Nat.mul_left_comm u A y,
    Nat.mul_left_comm u i x] at hu
  exact hu

theorem extend (h : Saves A i x y) (hz : A*y ≤ A*z + j*y) :
    A*x ≤ A*z + (i+j)*x := by
  have h₁ := h.budget
  have h₂ := Nat.mul_le_mul_left j h.fits
  rw [Nat.add_mul]
  omega

theorem combine (h : Saves A i x y) (h' : Saves A j y z) :
    Saves A (i+j) x z :=
  ⟨h'.fits.trans h.fits, h.extend h'.budget⟩

end Saves

theorem division_tail (x : ℕ) {y : ℕ} (hy : 0 < y) : x ≤ x/y*y + y := by
  have h := Nat.div_add_mod x y
  rw [Nat.mul_comm y] at h
  have := Nat.mod_lt x hy
  omega

theorem fan_saves {A W δ : ℕ} (hW : 0 < W) (hδ : A * (2*W) ≤ δ) :
    Saves A 1 δ ((δ/W-1)*W) := by
  have hq := Nat.mul_le_mul_right W (show δ/W ≤ δ/W-1+1 by omega)
  rw [Nat.add_mul, Nat.one_mul] at hq
  have hδ' := division_tail δ hW
  have htail : δ ≤ (δ/W-1)*W + 2*W := by omega
  have hu := Nat.mul_le_mul_left A htail
  rw [Nat.mul_add] at hu
  exact ⟨(Nat.mul_le_mul_right W (Nat.sub_le (δ/W) 1)).trans
    (Nat.div_mul_le_self δ W), by omega⟩

theorem step_saves (hw : 0 < w) (hb : 0 < b) (hg : LongSteps w b Δ D)
    {i : ℕ} (hi : i < D) :
    Saves (100*b*D) 1 (width w b Δ (i+1)) ((2*fan w b Δ i) * width w b Δ i) := by
  have hδ : (100*b*D) * (2*width w b Δ i) ≤ Δ i := by
    calc
      _ = (2*100)*b*D*width w b Δ i := by ac_rfl
      _ ≤ Δ i := hg i hi
  have h := (fan_saves (width_pos hw hb hg hi.le) hδ).scale 2
  rw [← Nat.mul_assoc 2] at h
  exact h

theorem level_saves (hw : 0 < w) (hb : 0 < b) (hg : LongSteps w b Δ D)
    {i : ℕ} (hi : i ≤ D) :
    Saves (100*b*D) i (width w b Δ i) (perBlock w b Δ i * width w b Δ 0) := by
  induction i with
  | zero =>
    rw [perBlock_zero, Nat.one_mul]
    exact ⟨le_rfl,by simp⟩
  | succ i ih =>
    have h₀ := step_saves hw hb hg hi
    have h₁ := (ih (by omega)).scale (2 * fan w b Δ i)
    rw [perBlock_succ, Nat.mul_assoc (2 * fan w b Δ i)]
    simpa only [Nat.add_comm 1 i] using h₀.combine h₁

theorem block_saves (hw : 0 < w) (hb : 0 < b) (hg : LongSteps w b Δ D) :
    Saves (100*b) 1 (width w b Δ D) (perBlock w b Δ D * width w b Δ 0) := by
  obtain ⟨hf,hl⟩ := level_saves hw hb hg (Nat.le_refl D)
  refine ⟨hf, ?_⟩
  rcases Nat.eq_zero_or_pos D with hd | hd
  · subst D
    simp [perBlock_zero]
  · apply Nat.le_of_mul_le_mul_left _ hd
    rw [Nat.mul_add, Nat.one_mul, ← Nat.mul_assoc D (100*b),
      Nat.mul_comm D (100*b), ← Nat.mul_assoc D (100*b), Nat.mul_comm D (100*b)]
    exact hl

theorem tail_saves {A W T L : ℕ} (hW : 0 < W) (ht : A*(L+W) ≤ T) :
    Saves A 1 T ((T-L)/W*W) := by
  have hu := division_tail (T-L) hW
  have htail : T ≤ (T-L)/W*W + (L+W) := by omega
  have hl := Nat.mul_le_mul_left A htail
  rw [Nat.mul_add] at hl
  exact ⟨(Nat.div_mul_le_self _ _).trans (Nat.sub_le T L), by omega⟩

theorem before_deletion (hw : 0 < w) (hb : 0 < b) (hg : LongSteps w b Δ D)
    (ht : 100*b*(2*width w b Δ 0 + width w b Δ D) ≤ m*w) :
    Saves (100*b) 2 (m*w)
      ((outer w b Δ D m * perBlock w b Δ D) * width w b Δ 0) := by
  have ht' := tail_saves (width_pos hw hb hg (Nat.le_refl D)) ht
  have hb' := (block_saves hw hb hg).scale (outer w b Δ D m)
  rw [Nat.mul_assoc (outer w b Δ D m)]
  exact ht'.combine hb'

theorem deletion_cost {A L c : ℕ} (hk : (A-1)*c ≤ A*G) :
    A * (c*L) ≤ A * (G*L) + 1 * (c*L) := by
  rw [Nat.sub_mul, Nat.one_mul] at hk
  have h := Nat.mul_le_mul_right L (Nat.sub_le_iff_le_add.mp hk)
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc A G] at h
  simpa using h

theorem after_deletion (hw : 0 < w) (hb : 0 < b) (hg : LongSteps w b Δ D)
    (ht : 100*b*(2*width w b Δ 0 + width w b Δ D) ≤ m*w)
    (hk : (100*b-1)*(outer w b Δ D m * perBlock w b Δ D) ≤ 100*b*G) :
    100*b*m ≤ 100*b*(G*(b+3)) + 3*m := by
  have h := (before_deletion hw hb hg ht).extend (deletion_cost hk)
  apply Nat.le_of_mul_le_mul_right _ hw
  rw [Nat.add_mul, Nat.mul_assoc (100*b) m, Nat.mul_assoc (100*b) (G*(b+3)),
    Nat.mul_assoc G (b+3), Nat.mul_assoc 3 m]
  exact h

theorem from_loss (hb : 0 < b)
    (h : 100*b*m ≤ 100*b*(G*(b+3)) + 3*m) :
    m ≤ (b+4)*G := by
  have h₁ : (100*b-3)*m ≤ 100*b*(G*(b+3)) := by
    rw [Nat.sub_mul]
    omega
  have h₂ : 100*b*(b+3) ≤ (100*b-3)*(b+4) := by
    rw [Nat.sub_mul, show b+4 = (b+3)+1 by omega, Nat.mul_succ (100*b) (b+3)]
    omega
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 100*b-3)
  calc
    _ ≤ 100*b*(G*(b+3)) := h₁
    _ = 100*b*(b+3)*G := by ac_rfl
    _ ≤ (100*b-3)*(b+4)*G := Nat.mul_le_mul_right G h₂
    _ = _ := Nat.mul_assoc ..

/-- Whole blocks occupy the region between two reserved end gaps.
The final loss permits deletion of complete grids, all of the same size. -/
theorem enough (hw : 0 < w) (hb : 0 < b)
    (hg : ∀ i < D, 200*b*D*width w b Δ i ≤ Δ i)
    (ht : 100*b*(2*width w b Δ 0 + width w b Δ D) ≤ m*w)
    (hk : (100*b-1)*(outer w b Δ D m * perBlock w b Δ D) ≤ 100*b*G) :
    m ≤ (b+4)*G :=
  from_loss hb (after_deletion hw hb hg ht hk)


end GN06.Packing
