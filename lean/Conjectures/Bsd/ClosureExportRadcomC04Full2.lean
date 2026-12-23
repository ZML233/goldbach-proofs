import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Full
import Conjectures.Bsd.ClosureExportRadcomC06Ext3
import Conjectures.Bsd.ClosureExportRadcomC03ext5c
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Bsd.ClosureExportRadcomC03ext5b2
import Conjectures.Bsd.ClosureExportRadcomC07C08

/-!
BSD desk C04Full2: C04 slot depth/allowance/aligned/cross layer, wall regularity and
determinant/triangle wall layer, and PacketGrid depth/bound, over the accepted C04Full,
C06Ext3, C03ext5c (Core/Here), C03ext5d (Eval/Here, evalBase, Simple), C03ext5b2 and
C07C08 modules.

Carrier: Band.ell_mul_log_le_one from C04/Slot/DepthBasic.lean, inlined as a Mathlib-only
inequality.

Exports under Conjectures.Bsd.SeedC04:
* Band exp/log estimates and Box.translate;
* Box.Split, Box.Period, Box.allowance, Box.lowDepth, Box.highDepth, Box.Aligned,
  Box.Cross and their API;
* WallRep.IsLocal, GrowsAt, Grows, ConstantAt, Regular, Inverts, Kills, Freeze,
  Stabilize, IsDet, triWidth, TriangleAt, Triangle;
* PacketGrid.depth, PacketGrid.bound.

C04 PacketRF, RRegular, RTheory, KD, RFTransport, Good, PGood, C04.Construction and
C04/Packet/Tests stay blocked; see REPORT for the exact first missing identifiers.
-/

noncomputable section

open scoped BigOperators

open Filter
open Conjectures.Bsd.SeedC03 (Sheet)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC07 (logPrime)

namespace Conjectures.Bsd

/-- Carrier: a band of width at most 0.54 satisfies ell * log (2 / ell) <= 1. -/
theorem ClosureExportRadcomC04Full2 :
    ∀ {e : ℝ}, 0 < e → e ≤ 0.54 → e * Real.log (2 / e) ≤ 1 := by
  intro e he hes
  rw [mul_comm, ← le_div_iff₀ he, ← mul_one_div 2,
    Real.log_mul (by norm_num) (by positivity)]
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num),
    Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / e by positivity)]

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC04

/-- Positivity of the prime logarithm. -/
theorem logPrime_pos (p : Nat.Primes) : 0 < logPrime p :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

/-! ## Band and Box estimates -/

namespace Band

variable (I : Band)

theorem exp_lt_two {e : ℝ} (h : e ≤ 0.54) : Real.exp e < 2 :=
  (Real.exp_le_exp.mpr h).trans_lt <|
    (Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans_lt (by norm_num)

theorem ell_lt_logPrime (p : Nat.Primes) : I.ell < logPrime p := by
  refine Real.exp_lt_exp.mp ((exp_lt_two I.ell_le).trans_le ?_)
  rw [logPrime, Real.exp_log (by exact_mod_cast p.property.pos)]
  exact_mod_cast p.property.two_le

theorem one_lt_log : 1 < Real.log (2 / I.ell) := by
  rw [← Real.exp_lt_exp, Real.exp_log (div_pos (by norm_num) I.ell_pos)]
  refine (Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans_lt ?_
  rw [lt_div_iff₀ I.ell_pos]
  linarith [I.ell_le]

theorem ell_mul_log_le_one : I.ell * Real.log (2 / I.ell) ≤ 1 := by
  rw [mul_comm, ← le_div_iff₀ I.ell_pos, ← mul_one_div 2,
    Real.log_mul (by norm_num) (div_pos (by norm_num) I.ell_pos).ne']
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num),
    Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / I.ell from div_pos one_pos I.ell_pos)]

theorem nuLo_translate (t : ℝ) : (I.translate t).nuLo = I.nuLo * Real.exp t := by
  rw [nuLo, lo_translate, Real.exp_add, nuLo]

theorem nuHi_translate (t : ℝ) : (I.translate t).nuHi = I.nuHi * Real.exp t := by
  rw [nuHi, hi_translate, Real.exp_add, nuHi]

theorem nuLo_le_nuLo {I J : Band} (h : I ≤ J) : J.nuLo ≤ I.nuLo :=
  Real.exp_le_exp.mpr h.1

theorem translate_le_translate {I J : Band} (h : I ≤ J) (t : ℝ) :
    I.translate t ≤ J.translate t := by
  constructor
  · simpa using h.1
  · simpa using h.2

end Band

namespace Box

variable (B : Box)

/-- Translate in log frequency. -/
def translate (t : ℝ) : Box := B.withBand (B.band.translate t)

@[simp] theorem band_translate (t : ℝ) : (B.translate t).band = B.band.translate t := rfl

@[simp] theorem h_translate (t : ℝ) : (B.translate t).h = B.h := rfl

@[simp] theorem translate_zero : B.translate 0 = B :=
  Box.ext (by simp) rfl

theorem translate_translate (s t : ℝ) :
    (B.translate s).translate t = B.translate (s + t) :=
  Box.ext (by simp [Box.translate, Band.translate_translate]) rfl

end Box

/-! ## Slot depth vocabulary: splits, periods, allowance, depths, alignment, crossings -/

namespace Box

variable (B : Box)

/-- Band subdivision, as a family of boxes. -/
structure Split {ι : Type*} (A : ι → Box) : Prop where
  part : B.band.Subdivision (fun i ↦ (A i).band)
  thick : ∀ i, (A i).h = B.h

/-- Period partition at thickness h. -/
structure Period (p : Nat.Primes) (h : ℝ) {ι : Type*} (A : ι → Box) : Prop where
  exists_part : ∃ x, Band.Partition x (x + logPrime p) (fun i ↦ (A i).band)
  thick : ∀ i, (A i).h = h

/-- Allowance: the box thickness times the log ratio of the doubled band. -/
def allowance : ℝ := B.h * Real.log (2 / B.ell)

/-- Low depth of a prime shift. -/
def lowDepth (p : Nat.Primes) (s : ℝ) : ℝ :=
  max (s - B.h * logPrime p) 0 * B.nuLo

/-- High depth of a prime shift. -/
def highDepth (p : Nat.Primes) (s : ℝ) : ℝ :=
  (s + B.h * logPrime p) * B.nuHi

theorem lowDepth_nonneg (p : Nat.Primes) (s : ℝ) : 0 ≤ B.lowDepth p s :=
  mul_nonneg (le_max_right ..) B.nuLo_pos.le

theorem highDepth_nonneg (p : Nat.Primes) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ B.highDepth p s :=
  mul_nonneg (add_nonneg hs (mul_nonneg B.h_nonneg (logPrime_pos p).le)) B.nuHi_pos.le

/-- Prime-aligned box inside a target box at depth d. -/
structure Aligned (p : Nat.Primes) (d : ℝ) (B A : Box) : Prop where
  band : ∃ n : ℤ, A.band.translate (n * logPrime p) = B.band
  thick : A.h ≤ B.h
  depth : d ≤ logPrime p * min A.nuLo B.nuLo * (B.h - A.h)

/-- Crossing preorder (including ordinary slot restriction). -/
def Cross (p : Nat.Primes) (d : ℝ) (B A : Box) : Prop :=
  ∃ n : ℤ, A.translate (n * logPrime p) ≤ B ∧
    (n ≠ 0 → d ≤ logPrime p * min A.nuLo (A.band.translate (n * logPrime p)).nuLo *
      (B.h - A.h))

variable {B} {A : Box} {p : Nat.Primes} {d : ℝ}

theorem Aligned.cross (h : Aligned p d B A) : Cross p d B A := by
  obtain ⟨n, hn⟩ := h.band
  exact ⟨n, ⟨hn.le, h.thick⟩, fun _ ↦ by rw [hn]; exact h.depth⟩

theorem Cross.of_le (h : A ≤ B) : Cross p d B A :=
  ⟨0, by simpa using h, fun h' ↦ absurd rfl h'⟩

theorem Cross.thick (h : Cross p d B A) : A.h ≤ B.h := by
  obtain ⟨_, h, _⟩ := h
  exact h.2

theorem Cross.mono (h : Cross p d B A) {d' : ℝ} (hd : d' ≤ d) : Cross p d' B A := by
  obtain ⟨n, h, k⟩ := h
  exact ⟨n, h, fun hn ↦ hd.trans (k hn)⟩

theorem Aligned.mono (h : Aligned p d B A) {d' : ℝ} (hd : d' ≤ d) : Aligned p d' B A :=
  { h with depth := hd.trans h.depth }

theorem Cross.of_translate (n : ℤ) (h : A.translate (n * logPrime p) ≤ B)
    (hd : d ≤ logPrime p * min A.nuLo B.nuLo * (B.h - A.h)) :
    Cross p d B A := by
  have := logPrime_pos p
  have : 0 ≤ B.h - A.h := sub_nonneg.mpr h.2
  refine ⟨n, h, fun _ ↦ hd.trans ?_⟩
  gcongr
  exact Real.exp_le_exp.mpr (by simpa [Band.nuLo, Band.lo_translate] using h.1.1)

theorem Cross.factor (h : Cross p d B A) :
    A ≤ B ∨ ∃ C ≤ B, Aligned p d C A := by
  obtain ⟨n, hle, hd⟩ := h
  by_cases hn : n = 0
  · exact .inl (by simpa [hn] using hle)
  exact .inr ⟨_, B.withBand_le hle.1, ⟨n, rfl⟩, hle.2, hd hn⟩

/-! ### Allowance and depth estimates -/

theorem h_le_allowance : B.h ≤ B.allowance :=
  le_mul_of_one_le_right B.h_nonneg B.one_lt_log.le

theorem allowance_nonneg : 0 ≤ B.allowance :=
  B.h_nonneg.trans B.h_le_allowance

theorem mass_le_h : B.mass ≤ B.h :=
  mul_le_of_le_one_right B.h_nonneg (B.ell_le.trans (by norm_num))

theorem mass_le_allowance : B.mass ≤ B.allowance :=
  B.mass_le_h.trans B.h_le_allowance

theorem ell_mul_allowance_le : B.ell * B.allowance ≤ B.h := by
  rw [allowance, mul_left_comm]
  exact mul_le_of_le_one_right B.h_nonneg B.ell_mul_log_le_one

@[simp] theorem allowance_translate (t : ℝ) :
    (B.translate t).allowance = B.allowance := by
  simp [allowance, Box.band_translate, Band.ell_translate]

theorem allowance_mono {A B : Box} (h : A.h ≤ B.h) (g : B.ell ≤ A.ell) :
    A.allowance ≤ B.allowance := by
  have hlog : Real.log (2 / A.ell) ≤ Real.log (2 / B.ell) := by
    apply Real.log_le_log (div_pos (by norm_num) A.ell_pos)
    rw [div_le_div_iff₀ A.ell_pos B.ell_pos]
    linarith [g]
  exact mul_le_mul h hlog (zero_lt_one.trans A.one_lt_log).le B.h_nonneg

theorem mass_le_period (p : Nat.Primes) : B.mass ≤ B.h * logPrime p :=
  mul_le_mul_of_nonneg_left (B.ell_lt_logPrime p).le B.h_nonneg

theorem lowDepth_pos (p : Nat.Primes) (s : ℝ) :
    0 < B.lowDepth p s ↔ B.h * logPrime p < s := by
  rw [lowDepth, mul_pos_iff_of_pos_right B.nuLo_pos]
  simp

theorem sub_le_lowDepth (p : Nat.Primes) {s : ℝ} :
    (s - B.h * logPrime p) * B.nuLo ≤ B.lowDepth p s :=
  mul_le_mul_of_nonneg_right (le_max_left ..) B.nuLo_pos.le

theorem lowDepth_le (p : Nat.Primes) {s : ℝ} (hs : 0 ≤ s) :
    B.lowDepth p s ≤ s * B.nuLo :=
  mul_le_mul_of_nonneg_right
    (max_le (sub_le_self _ (mul_nonneg B.h_nonneg (logPrime_pos p).le)) hs)
    B.nuLo_pos.le

theorem le_highDepth (p : Nat.Primes) (s : ℝ) : s * B.nuHi ≤ B.highDepth p s :=
  mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg B.h_nonneg (logPrime_pos p).le))
    B.nuHi_pos.le

theorem lowDepth_le_highDepth (p : Nat.Primes) {s : ℝ} (hs : 0 ≤ s) :
    B.lowDepth p s ≤ B.highDepth p s :=
  (B.lowDepth_le p hs).trans <|
    (mul_le_mul_of_nonneg_left B.nuLo_lt_nuHi.le hs).trans (B.le_highDepth p s)

theorem lowDepth_mono {A : Box} {p : Nat.Primes} {s t : ℝ} (ha : A ≤ B) (hs : s ≤ t) :
    B.lowDepth p s ≤ A.lowDepth p t := by
  have h1 : s - B.h * logPrime p ≤ t - A.h * logPrime p :=
    sub_le_sub hs (mul_le_mul_of_nonneg_right ha.2 (logPrime_pos p).le)
  refine mul_le_mul (max_le (h1.trans (le_max_left ..)) (le_max_right ..))
    (Real.exp_le_exp.mpr ha.1.1) B.nuLo_pos.le (le_max_right ..)

theorem highDepth_mono {A : Box} {p : Nat.Primes} {s t : ℝ} (ha : A ≤ B) (ht : 0 ≤ t)
    (hs : s ≤ t) : A.highDepth p s ≤ B.highDepth p t :=
  mul_le_mul (add_le_add hs (mul_le_mul_of_nonneg_right ha.2 (logPrime_pos p).le))
    (Real.exp_le_exp.mpr ha.1.2) A.nuHi_pos.le
    (add_nonneg ht (mul_nonneg B.h_nonneg (logPrime_pos p).le))

theorem lowDepth_translate (p : Nat.Primes) (s t : ℝ) :
    (B.translate t).lowDepth p s = B.lowDepth p s * Real.exp t := by
  simp [lowDepth, Box.band_translate, Band.nuLo_translate, mul_assoc]

theorem highDepth_translate (p : Nat.Primes) (s t : ℝ) :
    (B.translate t).highDepth p s = B.highDepth p s * Real.exp t := by
  simp [highDepth, Box.band_translate, Band.nuHi_translate, mul_assoc]

end Box

/-! ## Wall regularity, freezing and determinant walls -/

namespace WallRep

variable {C : Sheet} {J : Type}

/-- Length applies to all objects on the domain. -/
def IsLocal (W : WallRep C J) (D : WallDom) (ℓ : C.LocLen) : Prop :=
  ∀ ⦃A⦄, D.Valid A → ℓ.Local (W.X A).full

/-- Along this line, the length has a clipped affine profile. -/
def GrowsAt (W : WallRep C J) (D : WallDom) (ℓ : C.LocLen) (A : HMat ℕ) (v : QRow ℕ) :
    Prop :=
  ∃ a c : ℝ, 0 ≤ c ∧ ∀ t, D.Scalar t →
    ℓ.obj (W.X (A + t • v.sq)) = c * max (a + t) 0

/-- Everywhere in this direction the length has a clipped affine profile. -/
def Grows (W : WallRep C J) (D : WallDom) (ℓ : C.LocLen) (v : QRow ℕ) : Prop :=
  ∀ ⦃A⦄, D.Valid A → W.GrowsAt D ℓ A v

/-- Along this line, constant length. -/
def ConstantAt (W : WallRep C J) (D : WallDom) (ℓ : C.LocLen) (A : HMat ℕ)
    (v : QRow ℕ) : Prop :=
  ∀ t, D.Scalar t → ℓ.obj (W.X (A + t • v.sq)) = ℓ.obj (W.X A)

/-- Regularity of length along rays. -/
structure Regular (W : WallRep C J) (D : WallDom) (ℓ : C.LocLen) : Prop where
  isLocal : W.IsLocal D ℓ
  shape {A v} : D.Valid A → D.Ray v → W.GrowsAt D ℓ A v ∨ W.ConstantAt D ℓ A v

/-- This step acts invertibly. -/
def Inverts (W : WallRep C J) (D : WallDom) (p : Wall J) : Prop :=
  ∀ ⦃A⦄, D.Valid A → (W.d p A).Iso

/-- This step acts by zero; all alternates act invertibly. -/
structure Kills (W : WallRep C J) (D : WallDom) (p : Wall J) : Prop where
  zero {A} : D.Valid A → W.d p A = (W.X A).zero (W.X (A + p.wt))
  alt {q} : D.Step q → p.Alt q → W.Inverts D q

/-- Freezing a wall step: killing and stabilization along its ray. -/
structure Freeze (W : WallRep C J) (D : WallDom) (p : Wall J) (W' : WallRep C J)
    (f : HMat ℕ → C.Arr) : Prop extends W.Hom D W' f where
  kills : W'.Kills D p
  ker {A} : D.Valid A → (f A).ker = W.im p A
  epi {A} : D.Valid A → ∀ᶠ n : ℕ in atTop, (f (A + n • p.v.sq)).Epi

/-- Stabilizing (without prior quotient). -/
structure Stabilize (W : WallRep C J) (D : WallDom) (r : Wall J) (W' : WallRep C J)
    (f : HMat ℕ → C.Arr) : Prop extends W.Hom D W' f where
  inverts : W'.Inverts D r
  iso {A} : D.Valid A → ∀ᶠ n : ℕ in atTop, (f (A + n • r.wt)).Iso

/-- Determinant wall system in any domain, with a length possibly defined just on a
subcategory. -/
structure IsDet (W : WallRep C J) (D : WallDom) (ℓ : C.LocLen) (s : Finset ℕ) (c : ℝ) :
    Prop where
  laws : W.Laws D
  cover : W.Cover D
  isLocal : W.IsLocal D ℓ
  len {A} : D.Valid A → ℓ.obj (W.X A) = c * (A.restr s).detP

section Triangle

variable (W : WallRep C ℤ)

/-- Width used in the triangle incidence condition. Identity on the other axes. -/
def triWidth (s : Finset ℕ) (i j : ℕ) : HMat ℕ :=
  HMat.diagId s + (3 : ℝ) • HMat.diagId {i, j}

/-- A single orientation and target width for the triangle incidence. -/
def TriangleAt (i j : ℕ) (A : HMat ℕ) : Prop :=
  ∀ (k : ℤ) ⦃t⦄, RatReal t → 0 < t → t < 1 →
    W.im ⟨Conjectures.Bsd.SeedC03.QMat.unitRow i + Conjectures.Bsd.SeedC03.QMat.unitRow j, 0, 1⟩ A ≤
      W.im ⟨Conjectures.Bsd.SeedC03.QMat.unitRow i, k, t⟩ A ⊔
        W.im ⟨Conjectures.Bsd.SeedC03.QMat.unitRow j, -k, 1 - t⟩ A

/-- Triangle incidence condition for a finite set of axes. -/
def Triangle (s : Finset ℕ) : Prop :=
  ∀ ⦃i j⦄, i ∈ s → j ∈ s → i ≠ j → W.TriangleAt i j (triWidth s i j)

end Triangle

end WallRep

/-! ## Packet grid depth and bound -/

namespace PacketGrid

/-- Grid depth at span a. -/
def depth (a : ℝ) (n : ℕ) : ℝ := a / (2 ^ n) ^ 2

/-- RHS of the grid estimate (cost per unit ambient rank). -/
def bound {ι : Type*} (B : Box) (K : ℝ) (a : ι → ℝ) (I : Finset ι) (n : ℕ) : ℝ :=
  K * B.nuLo * n * (B.h / B.ell + ∑ i ∈ I, depth (a i) n)

end PacketGrid

end Conjectures.Bsd.SeedC04
