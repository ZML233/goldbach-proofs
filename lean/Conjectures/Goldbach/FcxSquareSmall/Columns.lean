import Conjectures.Goldbach.FcxSquareSmall.Strips

/-
SPDX-License-Identifier: Apache-2.0
The remaining coefficient intervals for nonzero leading coefficient.
-/

namespace SquareSmall.Verify

def maxA (neg : Bool) : ℤ := if neg then 738 else 204
def maxLead (neg : Bool) : ℕ := if neg then 31 else 57

def lowerC (neg : Bool) (a b : ℕ) : ℤ :=
  -((maxA neg - (b:ℤ)^2) / (a:ℤ))

def upperC (neg : Bool) (a b : ℕ) : ℤ :=
  ((b:ℤ)^2 - if neg then 1 else -(maxA neg)) / (a:ℤ) + 1

def Chunk (neg : Bool) (a b : ℕ) (l u : ℤ) : Prop :=
  ∀ g : Form, g.a = a → g.b = b → l ≤ g.c → g.c < u → Clear neg g

def Column (neg : Bool) (a b : ℕ) := Chunk neg a b (lowerC neg a b) (upperC neg a b)

def Cover (P : ℕ → Prop) (l u : ℕ) : Prop := ∀ i, l ≤ i → i < u → P i

def Level (neg : Bool) (a : ℕ) := Cover (Column neg a) 0 (a/2+1)
def Complete (neg : Bool) := Cover (Level neg) 1 (maxLead neg + 1)

def scan (neg : Bool) (a b : ℕ) (l u : ℤ) (data : ℕ) : ℕ :=
  sweep (u-l).toNat (fun i => row neg a b (l+i)) data

variable {neg : Bool} {a b data i j k : ℕ} {l m u : ℤ} {P : ℕ → Prop}

theorem scan_ok (data : ℕ) (h : scan neg a b l u data = 1) : Chunk neg a b l u := by
  intro g ha hb hl hu
  have h₁ : scan neg a b l u data ≠ 0 := h.symm ▸ one_ne_zero
  obtain ⟨d,hd⟩ := (sweep_ok h₁).2 (g.c-l).toNat (by omega)
  apply row_ok (data:=d)
  rw [ha,hb,show l+((g.c-l).toNat:ℤ) = g.c by omega] at *; assumption

theorem join (h : Chunk neg a b l m) (h' : Chunk neg a b m u) : Chunk neg a b l u := by
  intro g ha hb hl hu
  rcases lt_or_ge g.c m with hx|hx
  · exact h _ ha hb hl hx
  exact h' _ ha hb hx hu

theorem start {v w : ℤ} (h : Chunk neg a b v w)
    (hl : v = lowerC neg a b) (hu : w = upperC neg a b) : Column neg a b := by
  rwa [hl,hu] at h

theorem first (h : P i) : Cover P i (i+1) := by
  intro j hj hj'
  rwa [show j=i by omega]

theorem together (h : Cover P i j) (h' : Cover P j k) : Cover P i k := by
  intro x hx hy
  rcases lt_or_ge x j with h₁|h₁
  · exact h _ hx h₁
  exact h' _ h₁ hy

lemma abs_le_of_scaled_sq {x m : ℤ} (h : 3*x^2 < 3*(m+1)^2) (hm : 0 ≤ m) :
    -m ≤ x ∧ x ≤ m := by
  constructor
  · by_contra! h₀
    have := pow_le_pow_left₀ (by omega : 0 ≤ m+1) (show m+1 ≤ -x by omega) 2
    nlinarith
  by_contra! h₀
  have := pow_le_pow_left₀ (by omega : 0 ≤ m+1) (show m+1 ≤ x by omega) 2
  nlinarith

variable {z : ℕ} {g : Form}

lemma A_range (hz : Base neg z) (hg : Reduced neg z g) :
    (if neg then 1 else -(maxA neg)) ≤ g.A ∧ g.A ≤ maxA neg := by
  have h : (z:ℤ) ≤ cap neg := by exact_mod_cast hz.le
  have h₁ := hg.hA
  have h₂ : 3*g.A^2 < 3*(maxA neg+1)^2 := by
    have hm : 4*((cap neg):ℤ) < 3*(maxA neg+1)^2 := by cases neg <;> decide
    omega
  obtain ⟨ha,hb⟩ := abs_le_of_scaled_sq h₂ (by cases neg <;> decide)
  refine ⟨?_,hb⟩
  split
  · have hx := hg.ha
    split at hx <;> grind
  exact ha

lemma a_range (hz : Base neg z) (hg : Reduced neg z g) :
    g.a ≤ (maxLead neg:ℤ) := by
  have h : (z:ℤ) ≤ cap neg := by exact_mod_cast hz.le
  have h₁ := (A_range hz hg).2
  have h₂ := hg.ha
  cases neg
  · by_contra! h₀
    have h₃ : 58 ≤ g.a := by norm_num [maxLead] at h₀; omega
    have hh := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 58) h₃ 4
    norm_num [cap] at h h₂
    omega
  by_contra! h₀
  have h₃ : 32 ≤ g.a := by norm_num [maxLead] at h₀; omega
  have hh := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 32) h₃ 2
  norm_num [maxA] at h₁ h₂
  omega

theorem Complete.elim (h : Complete neg) (hz : Base neg z) (hg : Reduced neg z g)
    (ha : 0 < g.a) (hb : 0 ≤ g.b) (hab : 2*g.b ≤ g.a) : Excluded neg z g := by
  have h₁ := a_range hz hg
  have h₂ := A_range hz hg
  unfold Form.A at h₂
  have hv := h g.a.toNat (by omega) (by omega) g.b.toNat (by omega) (by omega)
  refine hv g (by omega) (by omega) ?_ ?_ z hz hg
  · rw [lowerC,Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg hb,neg_le,
      Int.le_ediv_iff_mul_le ha]
    linarith only [h₂.2]
  rw [upperC,Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg hb,Int.lt_add_one_iff,
    Int.le_ediv_iff_mul_le ha]
  linarith only [h₂.1]

end SquareSmall.Verify
