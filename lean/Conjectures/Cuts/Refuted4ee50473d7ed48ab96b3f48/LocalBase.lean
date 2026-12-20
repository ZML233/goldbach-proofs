import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.Core
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/-!
A prime residue for both arms of a large step. Modulo 15, the right
center has two unit neighbors and the left center permits one or two
intermediate sites of least factor 3 or 5. The extra condition modulo 7
keeps all exits coprime to 105. The anchors are eleven below the centers.
-/

namespace Drift.Local

private def tag (a : ℕ) : ℕ :=
  let b := a % 15
  let pos := b = 1 ∨ b = 4 ∨ b = 7 ∨ b = 13
  let s := if b = 4 ∨ b = 11 then 15-b else if pos then b+1 else b-1
  let t := if pos then (if a % 7 = 6 then 1 else a % 7 + 1)
           else (if a % 7 = 1 then 6 else a % 7 - 1)
  (91*s + 15*t) % 105

def residue (y : ℕ) : ℕ := tag (y % 105)

def kind (y : ℕ) : ℕ := (y % 105 + 105 - residue y) % 15

def right (_y : ℕ) : Finset ℕ := {10,12}

def left (y : ℕ) : Finset ℕ :=
  if kind y = 14 then {8,10,14,16}
  else if kind y = 8 then {2,4,10,14,16}
  else if kind y = 1 then {6,8,12,14}
  else {6,8,12,18,20}

variable {y z t p : ℕ}

theorem congr (hh : y % 105 = z % 105) :
    residue y = residue z ∧ right y = right z ∧ left y = left z := by
  have hr : residue y = residue z := congrArg tag hh
  have hk : kind y = kind z := by unfold kind; rw [hh, hr]
  exact ⟨hr, rfl, by unfold left; rw [hk]⟩

theorem limits_right (ht : t ∈ right y) : 2 ≤ t ∧ t ≤ 20 ∧ t ≠ 11 ∧ t % 2 = 0 := by
  simp [right] at ht
  omega

theorem limits_left (ht : t ∈ left y) : 2 ≤ t ∧ t ≤ 20 ∧ t ≠ 11 ∧ t % 2 = 0 := by
  unfold left at ht
  split_ifs at ht <;> simp at ht <;> omega

theorem card_le (y : ℕ) : (right y).card + (left y).card ≤ 7 := by
  unfold left right
  split_ifs <;> decide

theorem residue_lt (y : ℕ) : residue y < 105 := Nat.mod_lt _ (by decide)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem finite_check : ∀ a : Fin 105, Nat.Coprime a.val 105 →
    Nat.Coprime (residue a.val) 105 ∧
    (kind a.val = 14 ∨ kind a.val = 8 ∨ kind a.val = 1 ∨ kind a.val = 7) ∧
    (∀ t ∈ right a.val, Nat.Coprime (a.val + 105 + residue a.val - 11 + t) 105) ∧
    (∀ t ∈ left a.val, Nat.Coprime (a.val + 210 - residue a.val - 11 + t) 105) := by
  decide +kernel

private theorem unit_mod {a : ℕ} : a.Coprime 105 ↔ (a % 105).Coprime 105 := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, Nat.coprime_iff_gcd_eq_one]

private theorem test_units (hy : y.Coprime 105) :
    (residue y).Coprime 105 ∧
    (kind y = 14 ∨ kind y = 8 ∨ kind y = 1 ∨ kind y = 7) ∧
    (∀ t ∈ right y, Nat.Coprime (y % 105 + 105 + residue y - 11 + t) 105) ∧
    (∀ t ∈ left y, Nat.Coprime (y % 105 + 210 - residue y - 11 + t) 105) := by
  have h := finite_check ⟨y % 105, Nat.mod_lt _ (by decide)⟩ (unit_mod.mp hy)
  have hh : y % 105 % 105 = y % 105 := Nat.mod_mod _ _
  obtain ⟨hr, hf, hb⟩ := congr hh
  have hk : kind (y % 105) = kind y := by unfold kind; rw [hh, hr]
  simpa only [hr, hf, hb, hk] using h

theorem residue_unit (hy : y.Coprime 105) : (residue y).Coprime 105 :=
  (test_units hy).1

theorem kind_cases (hy : y.Coprime 105) :
    kind y = 14 ∨ kind y = 8 ∨ kind y = 1 ∨ kind y = 7 :=
  (test_units hy).2.1

theorem kind_eq (hp : p % 105 = residue y) (hm : p + 20 ≤ y) :
    kind y = (y-p) % 15 := by
  have := residue_lt y
  unfold kind
  omega

theorem right_unit (hy : y.Coprime 105) (hp : p % 105 = residue y) (hm : p + 20 ≤ y)
    (ht : t ∈ right y) : (y+p-11+t).Coprime 105 := by
  have hu := (test_units hy).2.2.1 t ht
  have he : (y+p-11+t) % 105 = (y % 105 + 105 + residue y - 11 + t) % 105 := by omega
  exact unit_mod.mpr (he.symm ▸ unit_mod.mp hu)

theorem left_unit (hy : y.Coprime 105) (hp : p % 105 = residue y) (hm : p + 20 ≤ y)
    (ht : t ∈ left y) : (y-p-11+t).Coprime 105 := by
  have hu := (test_units hy).2.2.2 t ht
  have he : (y-p-11+t) % 105 = (y % 105 + 210 - residue y - 11 + t) % 105 := by omega
  exact unit_mod.mpr (he.symm ▸ unit_mod.mp hu)

end Drift.Local
