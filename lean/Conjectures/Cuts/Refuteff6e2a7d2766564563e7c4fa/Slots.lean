import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Packing

/-! Converting positions into row indices. Only the row indices are
rounded. Adjacent columns leave exactly three joints, or enough slack
to interpolate across a long gap. This remains true after deleting grids. -/

namespace GN06.Packing

open Finset GN06.Reuse GN06.ReuseBridge GN06.ReuseRows

variable {w b d m g v x y s : ℕ} {Δ : ℕ → ℕ} {ω η : Bits} {I : Finset ℕ}

def slot (w : ℕ) (Δ : ℕ → ℕ) (d x : ℕ) (ω : Bits) : ℕ := (x + offset Δ d ω) / w

theorem div_shift_le (hw : 0 < w) (h : x + b*w ≤ y) : x/w + b ≤ y/w := by
  rw [← Nat.add_mul_div_right x b hw]
  exact Nat.div_le_div_right h

theorem div_shift (hw : 0 < w) (h : x + b*w = y) : x/w + b = y/w := by
  rw [← h,Nat.add_mul_div_right x b hw]

theorem Gap.indices (hw : 0 < w) (h : Gap ((b+3)*w) x y) :
    x/w + b+3 ≤ y/w := by
  rw [Nat.add_assoc]
  exact div_shift_le hw (by unfold Gap at h; omega)

theorem pool_spaced (hw : 0 < w) (hg : LongSteps w (2^s) Δ (bits s))
    (ht : 2*((2^s+3)*w) ≤ m*w) (hi : I ⊆ pool w (2^s) Δ (bits s) m) :
    Spaced I (slot w Δ (bits s)) s m := by
  have hb : 0 < 2^s := Nat.pow_pos (by decide)
  constructor
  · intro a ha ω hω
    obtain ⟨hl,hu⟩ := pool_room hw hb hg ht (hi ha) hω
    have hlo := Nat.div_le_div_right (c := w) hl
    rw [Nat.mul_div_cancel _ hw] at hlo
    have hhi := div_shift_le hw
      (show a + offset Δ (bits s) ω + (2^s+3)*w ≤ m*w by omega)
    rw [Nat.mul_div_cancel _ hw] at hhi
    unfold slot
    omega
  · intro a ha ω hω c hc η hη hne
    rcases pool_apart hw hb hg (hi ha) hω (hi hc) hη hne with h | h
    · have := h.indices hw
      exact Or.inl (by unfold slot; omega)
    · have := h.indices hw
      exact Or.inr (by unfold slot; omega)

/-- v is the exact physical length without rounding. g counts whole
two-move joints. In the long case v differs from g*w by less than w. -/
def Room (w b g v : ℕ) : Prop :=
  (g = 3 ∧ v = 3*w) ∨ (b+3 ≤ g ∧ v < g*w+w ∧ g*w < v+w)

theorem div_error (hw : 0 < w) (h : x/w + b ≤ y/w) :
    let g := y/w - x/w - b
    let v := y-x-b*w
    v < g*w+w ∧ g*w < v+w := by
  have hx := Nat.mod_add_div x w
  have hy := Nat.mod_add_div y w
  have hx' := Nat.mod_lt x hw
  have hy' := Nat.mod_lt y hw
  rw [Nat.mul_comm w] at hx hy
  have he : y/w = x/w + b + (y/w - x/w - b) := by omega
  have hm := congrArg (fun z => z*w) he
  simp only [Nat.add_mul] at hm
  dsimp only
  omega

theorem Gap.room (hw : 0 < w) (h : Gap ((b+3)*w) x y) :
    Room w b (y/w - x/w - b) (y - x - b*w) := by
  rcases h with h | h
  · have he := div_shift hw h
    rw [Nat.add_mul] at h
    exact Or.inl (by omega)
  · rw [←Nat.mul_assoc] at h
    have he := div_shift_le hw h
    exact Or.inr ⟨by omega,div_error hw (by omega)⟩

theorem pool_between (hw : 0 < w) (hb : 0 < b) (hg : LongSteps w b Δ d)
    (hx : x ∈ pool w b Δ d m) (hω : ω ∈ words d) (hy : y ∈ pool w b Δ d m)
    (hη : η ∈ words d) (hlt : x + offset Δ d ω < y + offset Δ d η) :
    Room w b (slot w Δ d y η - slot w Δ d x ω - b)
      (y + offset Δ d η - (x + offset Δ d ω) - b*w) := by
  have hn : x ≠ y ∨ ω ≠ η := by
    by_cases h : x = y
    · exact Or.inr fun he => (Nat.ne_of_lt hlt) (by rw [h,he])
    exact Or.inl h
  rcases pool_apart hw hb hg hx hω hy hη hn with h | h
  · exact h.room hw
  · unfold Gap at h
    omega

theorem pool_ends (hw : 0 < w) (hb : 0 < b) (hg : LongSteps w b Δ d)
    (ht : 2*((b+3)*w) ≤ m*w) (hx : x ∈ pool w b Δ d m) (hω : ω ∈ words d) :
    Room w b (slot w Δ d x ω) (x + offset Δ d ω) ∧
    Room w b (m - slot w Δ d x ω - b) (m*w - (x + offset Δ d ω) - b*w) := by
  obtain ⟨hl,hu⟩ := pool_room hw hb hg ht hx hω
  have hlo := Nat.div_le_div_right (c := w) hl
  rw [Nat.mul_div_cancel _ hw] at hlo
  have top := (show Gap ((b+3)*w) (x + offset Δ d ω) (m*w) from Or.inr hu).room hw
  rw [Nat.mul_div_cancel _ hw] at top
  have herr := div_error hw
    (show 0/w + 0 ≤ (x + offset Δ d ω)/w by simp)
  simp only [Nat.zero_div,Nat.sub_zero,Nat.zero_mul] at herr
  exact ⟨Or.inr ⟨hlo,herr⟩,top⟩

theorem Room.range (hr : Room w b g v) (hb : 100 ≤ b) :
    3 ≤ g ∧ 99 * (g*w) ≤ 100*v ∧ 100*v ≤ 101 * (g*w) := by
  rcases hr with ⟨rfl,rfl⟩ | ⟨hl,hu,hd⟩
  · omega
  · have := Nat.mul_le_mul_right w (show 100 ≤ g by omega)
    omega

theorem Room.half (hr : Room (2*x) b g v) (hb : 100 ≤ b) :
    3 ≤ g ∧ 99 * ((2*g)*x) ≤ 100*v ∧ 100*v ≤ 101 * ((2*g)*x) := by
  rw [Nat.mul_comm 2 g, Nat.mul_assoc g 2 x]
  exact hr.range hb

end GN06.Packing
