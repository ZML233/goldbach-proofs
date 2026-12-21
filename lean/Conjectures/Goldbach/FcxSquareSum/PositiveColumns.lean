import Conjectures.Goldbach.FcxSquareSum.PositiveFast
import Conjectures.Goldbach.FcxSquareLarge.EndColumns

/-
SPDX-License-Identifier: Apache-2.0
Only one sign of the second coordinate is needed on the boundary.
The interval coverage adapts FcxSquareLarge.EndColumns.
-/
namespace PositiveGrid.Verify
open EndGrid (Base cap)
open EndGrid.Verify (Cover first together lowerC upperC A_range)
open SquareSmall (Form)
open SquareSmall.Verify (sweep sweep_ok offset key ends ends_ok rawEntry entry_fit Raw)

def minimum (a A : ℤ) : ℤ := max 2 (max ((3*A^2+3)/4) ((27*a^4+255)/256))
def lo (a A : ℤ) : ℤ := 4*(A^3+minimum a A*a^2)
def hi (a A : ℤ) : ℤ := 4*(A^3+225000*a^2)

variable {rev : Bool} {z : ℕ} {g : Form} {a b c e B : ℤ} {n data : ℕ}

lemma lower (hz : Base false z) (hg : Chosen z g) : minimum g.a g.A ≤ (z:ℤ) := by
  have h₀ := hz.1
  have h₁ := hg.reduced.hA
  have h₂ := hg.tight
  unfold minimum
  omega

lemma band (hz : Base false z) (hg : Chosen z g) :
    lo g.a g.A ≤ (2*g.J)^2 ∧ (2*g.J)^2 ≤ hi g.a g.A := by
  have he := Form.square hg.reduced.good
  rw [hg.reduced.hd,ite_eq_right (by decide)] at he
  have hb := mul_le_mul_of_nonneg_right (lower hz hg) (sq_nonneg g.a)
  have hc := mul_le_mul_of_nonneg_right
    (show (z:ℤ) ≤ 225000 by exact_mod_cast (show z ≤ 225000 from hz.le)) (sq_nonneg g.a)
  unfold lo hi
  constructor <;> linarith only [hb,hc,he]

def strip (a b c : ℤ) (rev : Bool) (data : ℕ) : ℕ :=
  let A := b^2-a*c
  let q := SquareSmall.Verify.flip rev (offset a b A)
  let s : ℤ := ((data % 131072:ℕ):ℤ) - 65536
  let n := data / 131072 % 65536
  if ends (a^2) q (lo a A) (hi a A) s n then
    sweep n (fun i => Fast.check (rawEntry a b c rev s i)) (data / 8589934592)
  else 0

lemma strip_ok (hs : strip g.a g.b g.c rev data ≠ 0)
    (h₀ : 0 ≤ SquareSmall.Verify.flip rev (2*g.J)) (hz : Base false z) (hg : Chosen z g) :
    Excluded z g := by
  let s : ℤ := ((data % 131072:ℕ):ℤ) - 65536
  let n := data / 131072 % 65536
  let q := SquareSmall.Verify.flip rev (offset g.a g.b g.A)
  let f : ℕ → ℕ → ℕ := fun i => Fast.check (rawEntry g.a g.b g.c rev s i)
  change (if ends (g.a^2) q (lo g.a g.A) (hi g.a g.A) s n then
    sweep n f (data / 8589934592) else 0) ≠ 0 at hs
  split at hs
  · rename_i he
    have hj : q + g.a^2*SquareSmall.Verify.flip rev g.e = SquareSmall.Verify.flip rev (2*g.J) := by
      rw [key hg.reduced.good]
      unfold q SquareSmall.Verify.flip
      split <;> ring
    have hb := band hz hg
    have h₂ : (q+g.a^2*SquareSmall.Verify.flip rev g.e)^2 = (2*g.J)^2 := by
      rw [hj]; unfold SquareSmall.Verify.flip; split <;> simp
    obtain ⟨hL,hU⟩ := ends_ok (sq_nonneg _) he (hj.symm ▸ h₀)
      (by rw [h₂]; exact hb.1) (by rw [h₂]; exact hb.2)
    let i := (SquareSmall.Verify.flip rev g.e - s).toNat
    obtain ⟨t,ht⟩ := (sweep_ok hs).2 i (by unfold i; omega)
    have hi : SquareSmall.Verify.flip rev (s+i) = g.e := by
      have : s+(i:ℤ) = SquareSmall.Verify.flip rev g.e := by unfold i; omega
      rw [this]
      unfold SquareSmall.Verify.flip
      split <;> simp
    unfold f at ht
    rw [Fast.check_eq] at ht
    exact sound ht (entry_fit hg.reduced s i hi) hz hg.reduced
  contradiction

def row (a b c : ℤ) (data : ℕ) : ℕ :=
  let d := strip a b c false data
  if d == 0 then 0 else if b=0 ∨ 2*b=a then d else strip a b c true d

lemma row_ok (hs : row g.a g.b g.c data ≠ 0) : Clear g := by
  dsimp only [row] at hs
  split at hs
  · contradiction
  rename_i h
  intro z hz hg
  rcases le_or_gt 0 (2*g.J) with hj|hj
  · exact strip_ok (rev:=false) (data:=data) (by simpa using h) hj hz hg
  rw [ite_eq_right (show ¬(g.b=0 ∨ 2*g.b=g.a) from fun ht => by have := hg.edge ht; omega)] at hs
  exact strip_ok hs (by simp [SquareSmall.Verify.flip]; omega) hz hg

def Chunk (a b : ℕ) (l u : ℤ) : Prop :=
  ∀ g : Form, g.a = a → g.b = b → l ≤ g.c → g.c < u → Clear g

def Column (a b : ℕ) := Chunk a b (lowerC false a b) (upperC false a b)

def Level (a : ℕ) := Cover (Column a) 0 (a/2+1)
def Complete := Cover (Level ) 1 (39)

def scan (a b : ℕ) (l u : ℤ) (data : ℕ) : ℕ :=
  sweep (u-l).toNat (fun i => row a b (l+i)) data

variable {a b data i j k : ℕ} {l m u : ℤ} {P : ℕ → Prop}

theorem scan_ok (data : ℕ) (h : scan a b l u data = 1) : Chunk a b l u := by
  intro g ha hb hl hu
  have h₁ : scan a b l u data ≠ 0 := h.symm ▸ one_ne_zero
  obtain ⟨d,hd⟩ := (sweep_ok h₁).2 (g.c-l).toNat (by omega)
  apply row_ok (data:=d)
  rw [ha,hb,show l+((g.c-l).toNat:ℤ) = g.c by omega] at *; assumption

theorem join (h : Chunk a b l m) (h' : Chunk a b m u) : Chunk a b l u := by
  intro g ha hb hl hu
  rcases lt_or_ge g.c m with hx|hx
  · exact h _ ha hb hl hx
  exact h' _ ha hb hx hu

theorem start {v w : ℤ} (h : Chunk a b v w)
    (hl : v = lowerC false a b) (hu : w = upperC false a b) : Column a b := by
  rwa [hl,hu] at h

lemma a_range (hz : Base false z) (hg : Chosen z g) : g.a ≤ 38 := by
  have h : z ≤ 225000 := hz.le
  have h₂ := hg.tight
  by_contra! h₀
  have hh := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 39) (show 39 ≤ g.a by omega) 4
  norm_num at hh
  omega

theorem Complete.elim (h : Complete ) (hz : Base false z) (hg : Chosen z g)
    (ha : 0 < g.a) (hb : 0 ≤ g.b) (hab : 2*g.b ≤ g.a) : Excluded z g := by
  have h₁ := a_range hz hg
  have h₂ := A_range hz hg.reduced
  unfold Form.A at h₂
  have hv := h g.a.toNat (by omega) (by omega) g.b.toNat (by omega) (by omega)
  refine hv g (by omega) (by omega) ?_ ?_ z hz hg
  · rw [lowerC,Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg hb,neg_le,
      Int.le_ediv_iff_mul_le ha]
    linarith only [h₂.2]
  rw [upperC,Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg hb,Int.lt_add_one_iff,
    Int.le_ediv_iff_mul_le ha]
  linarith only [h₂.1]

end PositiveGrid.Verify
