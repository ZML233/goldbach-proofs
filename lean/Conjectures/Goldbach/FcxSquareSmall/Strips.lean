import Conjectures.Goldbach.FcxSquareSmall.Fast

/-
SPDX-License-Identifier: Apache-2.0
Cover the last coefficient by intervals on either side of the vertex.
The two boundary comparisons certify each pair of integer endpoints.
-/

namespace SquareSmall.Verify

def sweep (n : ℕ) (f : ℕ → ℕ → ℕ) (t : ℕ) : ℕ :=
  Nat.rec (motive:=fun _ => ℕ) t (fun i r => if r == 0 then 0 else f i r) n

lemma sweep_ok {n t : ℕ} {f : ℕ → ℕ → ℕ} (h : sweep n f t ≠ 0) :
    t ≠ 0 ∧ ∀ i < n, ∃ data, f i data ≠ 0 := by
  induction n with
  | zero => exact ⟨h,by simp⟩
  | succ n ih =>
    change (if sweep n f t == 0 then 0 else f n (sweep n f t)) ≠ 0 at h
    split at h
    · contradiction
    rename_i hn
    obtain ⟨ht,hh⟩ := ih (by simpa using hn)
    refine ⟨ht,fun i hi => ?_⟩
    by_cases he : i = n
    · exact ⟨_,he.symm ▸ h⟩
    exact hh i (by omega)

def least (neg : Bool) (a A : ℤ) : ℤ :=
  max 2 (max ((3*A^2+3)/4) (if neg then 0 else (3*a^4+1023)/1024))

def lo (neg : Bool) (a A : ℤ) : ℤ :=
  4*(A^3+(if neg then -((cap neg):ℤ) else least neg a A)*a^2)

def hi (neg : Bool) (a A : ℤ) : ℤ :=
  4*(A^3+(if neg then -(least neg a A) else ((cap neg):ℤ))*a^2)

def flip (rev : Bool) (x : ℤ) := if rev then -x else x
def offset (_a b A : ℤ) := 3*b*A-b^3

variable {neg rev : Bool} {z : ℕ} {g : Form} {a b c e B : ℤ} {n data : ℕ}

lemma lower (hz : Base neg z) (hg : Reduced neg z g) : least neg g.a g.A ≤ (z:ℤ) := by
  have h₀ := hz.1
  have h₁ := hg.hA
  have h₂ := hg.ha
  unfold least
  split at h₂ <;> simp only [*,ite_true] <;> omega

lemma band (hz : Base neg z) (hg : Reduced neg z g) :
    lo neg g.a g.A ≤ (2*g.J)^2 ∧ (2*g.J)^2 ≤ hi neg g.a g.A := by
  have he := Form.square hg.good
  rw [hg.hd] at he
  have hb := mul_le_mul_of_nonneg_right (lower hz hg) (sq_nonneg g.a)
  have hc := mul_le_mul_of_nonneg_right
    (show (z:ℤ) ≤ cap neg by exact_mod_cast hz.le) (sq_nonneg g.a)
  unfold lo hi
  split_ifs at he ⊢ <;> constructor <;> linarith only [hb,hc,he]

lemma key (hg : g.good) : 2*g.J = offset g.a g.b g.A + g.a^2*g.e := by
  unfold Form.good at hg
  unfold Form.J offset Form.A
  linear_combination -g.a * hg

/-- j(i) = q + m i for m ≥ 0. The lower endpoint (exclusive) is
below the vertex or below the lower square bound. -/
def ends (m q l h s : ℤ) (n : ℕ) : Bool :=
  let x := q+m*(s-1)
  let y := q+m*(s+n)
  (decide (x < 0) || decide (x^2 < l)) && decide (0 ≤ y) && decide (h < y^2)

lemma ends_ok {m q l h s u : ℤ} (h₀ : 0 ≤ m) (he : ends m q l h s n = true)
    (hp : 0 ≤ q + m*u) (hl : l ≤ (q + m*u)^2) (hh : (q + m*u)^2 ≤ h) :
    s ≤ u ∧ u < s+n := by
  simp only [ends,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at he
  constructor
  · by_contra! hu
    have h₁ := add_le_add_right (mul_le_mul_of_nonneg_left
      (show u ≤ s-1 by omega) h₀) q
    rcases he.1.1 with h|h
    · linarith
    exact (not_lt_of_ge (hl.trans (pow_le_pow_left₀ hp (by linarith) 2))) h
  by_contra! hu
  have h₁ := add_le_add_right (mul_le_mul_of_nonneg_left hu h₀) q
  exact (not_lt_of_ge ((pow_le_pow_left₀ he.1.2 (by linarith) 2).trans hh)) he.2


def rawEntry (a b c : ℤ) (rev : Bool) (s : ℤ) (i : ℕ) : Raw :=
  ⟨a.toNat,b.toNat,c.toNat,(-c).toNat,
   if rev then (-s).toNat else s.toNat+i,
   if rev then s.toNat+i else (-s).toNat⟩

lemma entry_fit (hg : Reduced neg z g) (s : ℤ) (i : ℕ) (he : flip rev (s+i) = g.e) :
    (rawEntry g.a g.b g.c rev s i).Fits g := by
  have h := hg.hn
  unfold Form.normal at h
  refine ⟨?_,?_,?_,?_,hg.good⟩ <;> simp only [rawEntry]
  · omega
  · omega
  · omega
  unfold flip at he
  split_ifs at * <;> omega

def strip (neg : Bool) (a b c : ℤ) (rev : Bool) (data : ℕ) : ℕ :=
  let A := b^2-a*c
  let q := flip rev (offset a b A)
  let s : ℤ := ((data % 131072:ℕ):ℤ) - 65536
  let n := data / 131072 % 16384
  if ends (a^2) q (lo neg a A) (hi neg a A) s n then
    sweep n (fun i => Fast.check neg (rawEntry a b c rev s i)) (data / 2147483648)
  else 0

lemma strip_ok (hs : strip neg g.a g.b g.c rev data ≠ 0)
    (h₀ : 0 ≤ flip rev (2*g.J)) (hz : Base neg z) (hg : Reduced neg z g) :
    Excluded neg z g := by
  let s : ℤ := ((data % 131072:ℕ):ℤ) - 65536
  let n := data / 131072 % 16384
  let q := flip rev (offset g.a g.b g.A)
  let f : ℕ → ℕ → ℕ := fun i => Fast.check neg (rawEntry g.a g.b g.c rev s i)
  change (if ends (g.a^2) q (lo neg g.a g.A) (hi neg g.a g.A) s n then
    sweep n f (data / 2147483648) else 0) ≠ 0 at hs
  split at hs
  · rename_i he
    have hj : q + g.a^2*flip rev g.e = flip rev (2*g.J) := by
      rw [key hg.good]
      unfold q flip
      split <;> ring
    have hb := band hz hg
    have h₂ : (q+g.a^2*flip rev g.e)^2 = (2*g.J)^2 := by
      rw [hj]; unfold flip; split <;> simp
    obtain ⟨hL,hU⟩ := ends_ok (sq_nonneg _) he (hj.symm ▸ h₀)
      (by rw [h₂]; exact hb.1) (by rw [h₂]; exact hb.2)
    let i := (flip rev g.e - s).toNat
    obtain ⟨t,ht⟩ := (sweep_ok hs).2 i (by unfold i; omega)
    have hi : flip rev (s+i) = g.e := by
      have : s+(i:ℤ) = flip rev g.e := by unfold i; omega
      rw [this]
      unfold flip
      split <;> simp
    unfold f at ht
    exact Fast.sound ht (entry_fit hg s i hi) hz hg
  contradiction

def row (neg : Bool) (a b c : ℤ) (data : ℕ) : ℕ :=
  let d := strip neg a b c false data
  if d == 0 then 0 else strip neg a b c true d

lemma row_ok (hs : row neg g.a g.b g.c data ≠ 0) : Clear neg g := by
  simp only [row] at hs
  split at hs
  · contradiction
  rename_i h
  intro z hz hg
  rcases le_total 0 (2*g.J) with hj|hj
  · exact strip_ok (rev:=false) (data:=data) (by simpa using h) hj hz hg
  exact strip_ok hs (by simp [flip]; omega) hz hg

end SquareSmall.Verify
