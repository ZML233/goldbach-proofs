import Conjectures.Erdos.P931.Base03
import Conjectures.Erdos.P931.Krylov02

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Erdős 931 task from Xiru An with Claude and OpenAI Codex,
with the proof and finite identity data of Peilin Liu.
https://github.com/dawncx0825/erdos-931-palomar/tree/291365a98bee2671e0d6733ca752fce9498cce63
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
OpenAI math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1. Mathlib contributors.
Related Vojta work by Alpöge et al., Anthropic, PBC and Luke Sernau with Claude.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Changes include proofs, certificate computations, coefficients and rearranged dependencies.
Apache License, Version 2.0. The entry file contains the full license and notices.
-/

/- EqBTerm -/
section
noncomputable section

namespace JSP773.EqB

open Polynomial Finset

def gv (𝕜 : Type*) [Field 𝕜] (k i : ℕ) : 𝕜 := 2 * (i : 𝕜) - ((k : 𝕜) - 1)

def gw (𝕜 : Type*) [Field 𝕜] (k i : ℕ) : 𝕜 := (-1) ^ i * ((k - 1).choose i : 𝕜)

def gP (𝕜 : Type*) [Field 𝕜] (k : ℕ) : 𝕜[X] := ∏ i ∈ range k, (X - C (gv 𝕜 k i))

section casts

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

lemma gv_cast (k i : ℕ) : ((gv ℚ k i : ℚ) : 𝕜) = gv 𝕜 k i := by
  simp only [gv, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_one]

lemma gw_cast (k i : ℕ) : ((gw ℚ k i : ℚ) : 𝕜) = gw 𝕜 k i := by
  simp only [gw, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]

lemma gv_pg {k : ℕ} (hk : 1 ≤ k) (i : ℕ) : gv 𝕜 k i = DSec1.pg (k - 1) i := by
  rw [gv, DSec1.pg, Nat.cast_sub hk, Nat.cast_one]

lemma gw_Wg {k i : ℕ} (hk : 1 ≤ k) (hi : i < k) : gw 𝕜 k i = DSec1.Wg (k - 1) i := by
  rw [DSec1.Wg, DSec1.W_pg (by omega), gw]

lemma gP_cast (k : ℕ) : (gP ℚ k).map (algebraMap ℚ 𝕜) = gP 𝕜 k := by
  simp only [gP, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  exact prod_congr rfl fun i _ => by rw [show algebraMap ℚ 𝕜 (gv ℚ k i) = gv 𝕜 k i from gv_cast k i]

end casts

structure Term where

  c : ℕ

  d : ℕ

  e : ℕ

  a : ℕ

  b : ℕ
deriving DecidableEq, Repr

namespace Term

def wt (t : Term) : ℕ := t.c + t.d + 3 * t.e

def Iv (k : ℕ) (t : Term) : ℤ := ((k : ℤ) - 1) * ((t.c : ℤ) + t.e) - (k : ℤ) - (t.a : ℤ)

def Lv (k : ℕ) (t : Term) : ℤ := ((k : ℤ) - 1) * ((t.d : ℤ) + t.e) - (k : ℤ) - (t.b : ℤ)

def slack (k m n : ℕ) (t : Term) : ℤ := t.Iv k * (m : ℤ) + t.Lv k * (n : ℤ)

end Term

section analytic

variable {𝕜 : Type*} [Field 𝕜]

def Pat (k : ℕ) (f : RatFunc 𝕜) : RatFunc 𝕜 := ∏ i ∈ range k, (f - RatFunc.C (gv 𝕜 k i))

def Uf (k : ℕ) (f : RatFunc 𝕜) : RatFunc 𝕜 := RF.deriv f / Pat k f

def Zf (k : ℕ) (f g : RatFunc 𝕜) : RatFunc 𝕜 :=
  Uf k f * RF.deriv (Uf k g) - RF.deriv (Uf k f) * Uf k g

def termV (k : ℕ) (f g : RatFunc 𝕜) (t : Term) : RatFunc 𝕜 :=
  Pat k f * Pat k g * f ^ t.a * g ^ t.b * Uf k f ^ t.c * Uf k g ^ t.d * Zf k f g ^ t.e

def Jv {ι : Type*} (k : ℕ) (s : Finset ι) (tm : ι → Term) (Cc : ι → ℚ) (f g : RatFunc 𝕜) :
    RatFunc 𝕜 :=
  ∑ x ∈ s, RatFunc.C ((Cc x : ℚ) : 𝕜) * termV k f g (tm x)

def IsMark (k : ℕ) (f : RatFunc 𝕜) (τ : 𝕜) : Prop :=
  ∃ i < k, 0 < RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i))

abbrev polyF (F : 𝕜[X]) : RatFunc 𝕜 := RF.ofPoly F

abbrev lauF (F : 𝕜[X]) (m : ℕ) : RatFunc 𝕜 := RF.ofPoly F / RF.ofPoly (X ^ m)

end analytic

def rres (k : ℕ) (ξ : ℚ) : ℚ := 1 / (derivative (gP ℚ k)).eval ξ

def phi (k : ℕ) (ξ : ℚ) (a i : ℕ) : ℚ :=
  (((gP ℚ k).comp (X + C ξ)) * (X + C ξ) ^ a).coeff i

def binTS (d e : ℕ) (q : ℚ) (l h : ℕ) : ℚ :=
  if h ≤ e then
    (∑ t ∈ range (d + 1), if t + (e - h) = l then (d.choose t : ℚ) * q ^ (d - t) else 0) *
      (e.choose h : ℚ)
  else 0

def certTerm (k : ℕ) (ξ η : ℚ) (p q : ℕ) (t : Term) (i j l h : ℕ) : ℚ :=
  (rres k ξ * p) ^ (t.c + t.e) * rres k η ^ (t.d + t.e) *
    phi k ξ t.a i * phi k η t.b j * binTS t.d t.e (q : ℚ) l h

def LocalCert {ι : Type*} (k w : ℕ) (s : Finset ι) (tm : ι → Term) (Cc : ι → ℚ)
    (ξ η : ℚ) (p q : ℕ) : Prop :=
  ∀ i j l h : ℕ, 1 ≤ i → 1 ≤ j → p * i + q * j + l + 2 * h < w →
    ∑ x ∈ s, Cc x * certTerm k ξ η p q (tm x) i j l h = 0

end JSP773.EqB
end
end

/- EqBCol -/
section
noncomputable section

namespace JSP773.EqB

open Polynomial Finset

abbrev Col := ℕ × ℕ × ℕ

def colTerm (x : Col) : Term := ⟨x.1, 3 - x.1, 0, x.2.1, x.2.2⟩

def dslack (k q p : ℕ) (x : Col) : ℤ :=
  ((k : ℤ) - 1) * (((x.1 : ℤ) - 1) * (q : ℤ) + (2 - (x.1 : ℤ)) * (p : ℤ))
    - (q : ℤ) - (p : ℤ) - (x.2.1 : ℤ) * (q : ℤ) - (x.2.2 : ℤ) * (p : ℤ)

def colCQ (k : ℕ) (x : Col) (i j : ℕ) : ℚ :=
  gw ℚ k i ^ x.1 * gv ℚ k i ^ x.2.1 * (gw ℚ k j ^ (3 - x.1) * gv ℚ k j ^ x.2.2)

def gvZ (k i : ℕ) : ℤ := 2 * (i : ℤ) - ((k : ℤ) - 1)

def gwZ (k i : ℕ) : ℤ := (-1) ^ i * (((k - 1).choose i : ℕ) : ℤ)

def colCZ (k : ℕ) (x : Col) (i j : ℕ) : ℤ :=
  gwZ k i ^ x.1 * gvZ k i ^ x.2.1 * (gwZ k j ^ (3 - x.1) * gvZ k j ^ x.2.2)

def exc : List (ℕ × ℕ) := [(7, 7), (7, 8), (7, 9), (8, 8), (9, 9)]

def nrep (k u : ℕ) : ℕ := (k + 1 - u) / 2

def cpar (k : ℕ) (x : Col) : ℕ × ℕ :=
  ((x.2.1 + (k - 1) * x.1) % 2, (x.2.2 + (k - 1) * (3 - x.1)) % 2)

structure ColFam (k q p : ℕ) where

  Cols : Finset Col

  u : ℕ

  v : ℕ
  hu : u < 2
  hv : v < 2
  hr : ∀ x ∈ Cols, x.1 ≤ 3
  ha : ∀ x ∈ Cols, x.2.1 < k
  hb : ∀ x ∈ Cols, x.2.2 < k
  hparX : ∀ x ∈ Cols, (x.2.1 + (k - 1) * x.1) % 2 = u % 2
  hparY : ∀ x ∈ Cols, (x.2.2 + (k - 1) * (3 - x.1)) % 2 = v % 2
  hpos : ∀ x ∈ Cols, 0 < dslack k q p x
  hinj : ∀ x ∈ Cols, ∀ y ∈ Cols, dslack k q p x = dslack k q p y → x = y
  hcard : nrep k u * nrep k v < Cols.card

structure ColRelRep (k q p : ℕ) where

  Cols : Finset Col

  c : Col → ℚ

  u : ℕ

  v : ℕ
  hu : u < 2
  hv : v < 2
  hr : ∀ x ∈ Cols, x.1 ≤ 3
  ha : ∀ x ∈ Cols, x.2.1 < k
  hb : ∀ x ∈ Cols, x.2.2 < k
  hparX : ∀ x ∈ Cols, (x.2.1 + (k - 1) * x.1) % 2 = u % 2
  hparY : ∀ x ∈ Cols, (x.2.2 + (k - 1) * (3 - x.1)) % 2 = v % 2
  hvanish : ∀ i < nrep k u, ∀ j < nrep k v, ∑ x ∈ Cols, c x * colCQ k x i j = 0

  x₀ : Col
  hx₀ : x₀ ∈ Cols
  hc₀ : c x₀ ≠ 0
  hpos : ∀ x ∈ Cols, c x ≠ 0 → 0 < dslack k q p x
  huniq : ∀ x ∈ Cols, x ≠ x₀ → c x ≠ 0 → dslack k q p x₀ < dslack k q p x

structure ColRel (k q p : ℕ) where

  Cols : Finset Col

  c : Col → ℚ

  u : ℕ

  v : ℕ
  hu : u < 2
  hv : v < 2
  hr : ∀ x ∈ Cols, x.1 ≤ 3
  ha : ∀ x ∈ Cols, x.2.1 < k
  hb : ∀ x ∈ Cols, x.2.2 < k
  hparX : ∀ x ∈ Cols, (x.2.1 + (k - 1) * x.1) % 2 = u % 2
  hparY : ∀ x ∈ Cols, (x.2.2 + (k - 1) * (3 - x.1)) % 2 = v % 2
  hvanish : ∀ i < k, ∀ j < k, ∑ x ∈ Cols, c x * colCQ k x i j = 0

  x₀ : Col
  hx₀ : x₀ ∈ Cols
  hc₀ : c x₀ ≠ 0
  hpos : ∀ x ∈ Cols, c x ≠ 0 → 0 < dslack k q p x
  huniq : ∀ x ∈ Cols, x ≠ x₀ → c x ≠ 0 → dslack k q p x₀ < dslack k q p x

lemma colCQ_entryG {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {k i j : ℕ} {x : Col}
    (hk : 1 ≤ k) (hi : i < k) (hj : j < k) :
    ((colCQ k x i j : ℚ) : 𝕜) =
      DSec1.entryG (DSec1.Wg (k - 1) i) (DSec1.pg (k - 1) i) (DSec1.Wg (k - 1) j)
        (DSec1.pg (k - 1) j) 3 0 0 (DSec1.consK 3 0 (1 : 𝕜) 1) x := by
  have h1 : ((colCQ k x i j : ℚ) : 𝕜) =
      gw 𝕜 k i ^ x.1 * gv 𝕜 k i ^ x.2.1 * (gw 𝕜 k j ^ (3 - x.1) * gv 𝕜 k j ^ x.2.2) := by
    simp only [colCQ, Rat.cast_mul, Rat.cast_pow, gv_cast, gw_cast]
  rw [h1, gw_Wg hk hi, gw_Wg hk hj, gv_pg hk i, gv_pg hk j, DSec1.entryG, DSec1.consK]
  simp

lemma colCQ_eq_colCZ (k : ℕ) (x : Col) (i j : ℕ) : colCQ k x i j = ((colCZ k x i j : ℤ) : ℚ) := by
  simp only [colCQ, colCZ, gv, gw, gvZ, gwZ]
  push_cast
  ring

lemma colRel_cast_vanish {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {k i j : ℕ} (hk : 1 ≤ k)
    (hi : i < k) (hj : j < k) {Cols : Finset Col} {c : Col → ℚ}
    (hvan : ∑ x ∈ Cols, c x * colCQ k x i j = 0) :
    ∑ x ∈ Cols, ((c x : ℚ) : 𝕜) *
        DSec1.entryG (DSec1.Wg (k - 1) i) (DSec1.pg (k - 1) i) (DSec1.Wg (k - 1) j)
          (DSec1.pg (k - 1) j) 3 0 0 (DSec1.consK 3 0 (1 : 𝕜) 1) x = 0 := by
  have h : ((∑ x ∈ Cols, c x * colCQ k x i j : ℚ) : 𝕜) = 0 := by rw [hvan]; exact Rat.cast_zero
  push_cast at h
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) h
  rw [colCQ_entryG hk hi hj]

lemma slack_colTerm {k m n : ℕ} (hk : 1 ≤ k) {x : Col} (hx : x.1 ≤ 3) :
    (colTerm x).slack k m n = DSec1.slackT (k - 1) (k - 1) m n 3 1 1 x := by
  simp only [Term.slack, Term.Iv, Term.Lv, colTerm, DSec1.slackT]
  push_cast [Nat.cast_sub hk, Nat.cast_sub hx]
  ring

lemma slackT_eq_smul_dslack {k s q p : ℕ} (hk : 1 ≤ k) (x : Col) :
    DSec1.slackT (k - 1) (k - 1) (s * q) (s * p) 3 1 1 x = (s : ℤ) * dslack k q p x := by
  simp only [DSec1.slackT, dslack]
  push_cast [Nat.cast_sub hk]
  ring

end JSP773.EqB
end
end

/- EqBPigeon -/
section
noncomputable section

namespace JSP773.EqB

open Polynomial Finset

private def colVec (k n m : ℕ) (x : Col) : Fin n × Fin m → ℚ :=
  fun ij => colCQ k x ij.1.val ij.2.val

private lemma finrank_colVec_target (n m : ℕ) :
    Module.finrank ℚ (Fin n × Fin m → ℚ) = n * m := by
  rw [Module.finrank_pi ℚ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem colRelRep_of_colFam {k q p : ℕ} (A : ColFam k q p) : Nonempty (ColRelRep k q p) := by
  classical

  have hni : ¬ LinearIndependent ℚ
      (fun x : {x // x ∈ A.Cols} => colVec k (nrep k A.u) (nrep k A.v) x.val) := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    rw [finrank_colVec_target, Fintype.card_coe] at hcard
    exact absurd A.hcard (not_lt.2 hcard)
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hni

  set c : Col → ℚ := fun x => if h : x ∈ A.Cols then g ⟨x, h⟩ else 0 with hc
  have hcval : ∀ x : {x // x ∈ A.Cols}, c x.val = g x := fun x => by
    simp only [hc, x.property, ↓reduceDIte]

  have hvan : ∀ i < nrep k A.u, ∀ j < nrep k A.v, ∑ x ∈ A.Cols, c x * colCQ k x i j = 0 := by
    intro i hi j hj
    have h0 := congrFun hg (⟨i, hi⟩, ⟨j, hj⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    rw [← Finset.sum_coe_sort A.Cols (fun x => c x * colCQ k x i j)]
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) h0
    rw [hcval x]
    rfl

  have hi₀' : c i₀.val ≠ 0 := by rw [hcval i₀]; exact hi₀
  have hTne : (A.Cols.filter (fun x => c x ≠ 0)).Nonempty :=
    ⟨i₀.val, Finset.mem_filter.2 ⟨i₀.property, hi₀'⟩⟩
  obtain ⟨x₀, hx₀T, hmin⟩ :=
    Finset.exists_min_image (A.Cols.filter (fun x => c x ≠ 0)) (dslack k q p) hTne
  obtain ⟨hx₀mem, hx₀ne⟩ := Finset.mem_filter.1 hx₀T
  exact ⟨{ Cols := A.Cols
           c := c
           u := A.u
           v := A.v
           hu := A.hu
           hv := A.hv
           hr := A.hr
           ha := A.ha
           hb := A.hb
           hparX := A.hparX
           hparY := A.hparY
           hvanish := hvan
           x₀ := x₀
           hx₀ := hx₀mem
           hc₀ := hx₀ne
           hpos := fun x hx _ => A.hpos x hx
           huniq := fun x hx hxne hcx =>
             lt_of_le_of_ne (hmin x (Finset.mem_filter.2 ⟨hx, hcx⟩))
               (fun heq => hxne (A.hinj x hx x₀ hx₀mem heq.symm)) }⟩

end JSP773.EqB
end
end

/- EqBRefl -/
section
noncomputable section

namespace JSP773.EqB

open Polynomial Finset

section Rows

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

private lemma entryG_factor (W X Z Y : 𝕜) (x : Col) (κ : ℕ → 𝕜) :
    DSec1.entryG W X Z Y 3 0 0 κ x =
      (W ^ x.1 * X ^ (x.2.1 - 0) * (x.2.1.choose 0 : 𝕜) *
        (Z ^ (3 - x.1) * Y ^ (x.2.2 - 0) * (x.2.2.choose 0 : 𝕜))) * κ x.1 := rfl

private lemma sum_capK_eq_consK (W X Z Y : 𝕜) {x : Col} (hx : x.1 ≤ 3) :
    ∑ r ∈ Finset.range 4, DSec1.entryG W X Z Y 3 0 0 (DSec1.capK r) x =
      DSec1.entryG W X Z Y 3 0 0 (DSec1.consK 3 0 (1 : 𝕜) 1) x := by
  simp only [entryG_factor]
  rw [← Finset.mul_sum]
  congr 1
  have h4 : x.1 < 4 := by omega
  simp only [DSec1.capK, DSec1.consK, Finset.sum_ite_eq, Finset.mem_range, h4, ↓reduceIte,
    Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one]

private lemma rowsOK_iff_col {Cols : Finset Col} {c : Col → 𝕜} (hr : ∀ x ∈ Cols, x.1 ≤ 3)
    (W X Z Y : 𝕜) :
    DSec1.rowsOK Cols c 3 1 1 W X Z Y 0 0 ↔
      ∑ x ∈ Cols, c x * DSec1.entryG W X Z Y 3 0 0 (DSec1.consK 3 0 (1 : 𝕜) 1) x = 0 := by
  constructor
  · rintro (h | h)
    ·
      have h1 := h 1 1 le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) 0 (by norm_num)
      rwa [Nat.cast_one] at h1
    ·
      have hsum : ∑ r ∈ Finset.range 4,
          ∑ x ∈ Cols, c x * DSec1.entryG W X Z Y 3 0 0 (DSec1.capK r) x = 0 :=
        Finset.sum_eq_zero fun r hr' => h r (by simpa using Finset.mem_range.1 hr')
      rw [Finset.sum_comm] at hsum
      refine Eq.trans (Finset.sum_congr rfl fun x hx => ?_) hsum
      rw [← Finset.mul_sum, sum_capK_eq_consK W X Z Y (hr x hx)]
  · intro h
    refine Or.inl fun e d he hd hew hdw _ hh hhh => ?_
    obtain ⟨rfl, rfl, rfl⟩ : e = 1 ∧ d = 1 ∧ hh = 0 := by omega
    rwa [Nat.cast_one]

end Rows

theorem colRel_of_colRelRep {k q p : ℕ} (hk : 1 ≤ k) (R : ColRelRep k q p) :
    Nonempty (ColRel k q p) := by

  have hbridge : ∀ i < k, ∀ j < k,
      (∑ x ∈ R.Cols, R.c x * colCQ k x i j) =
        ∑ x ∈ R.Cols, R.c x * DSec1.entryG (DSec1.Wg (k - 1) i) (DSec1.pg (k - 1) i)
          (DSec1.Wg (k - 1) j) (DSec1.pg (k - 1) j) 3 0 0 (DSec1.consK 3 0 (1 : ℚ) 1) x := by
    intro i hi j hj
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx := colCQ_entryG (𝕜 := ℚ) (k := k) (i := i) (j := j) (x := x) hk hi hj
    rw [Rat.cast_id] at hx
    rw [hx]

  have hrep : ∀ t ≤ k - 1, t < (k - 1 + 2 - (R.u + 0) % 2) / 2 → ∀ s ≤ k - 1,
      s < (k - 1 + 2 - (R.v + 0) % 2) / 2 →
      DSec1.rowsOK R.Cols R.c 3 1 1 (DSec1.Wg (k - 1) t) (DSec1.pg (k - 1) t)
        (DSec1.Wg (k - 1) s) (DSec1.pg (k - 1) s) 0 0 := by
    intro t ht hrt s hs hrs
    have ht' : t < k := by omega
    have hs' : s < k := by omega
    have htu : t < nrep k R.u := by simp only [nrep]; have := R.hu; omega
    have hsv : s < nrep k R.v := by simp only [nrep]; have := R.hv; omega
    rw [rowsOK_iff_col R.hr, ← hbridge t ht' s hs']
    exact R.hvanish t htu s hsv

  have hvanall : ∀ i < k, ∀ j < k, ∑ x ∈ R.Cols, R.c x * colCQ k x i j = 0 := by
    intro i hi j hj
    rw [hbridge i hi j hj]
    exact (rowsOK_iff_col R.hr _ _ _ _).1
      (DSec1.rowsOK_all (𝕜 := ℚ) R.hparX R.hparY hrep (show i ≤ k - 1 by omega)
        (show j ≤ k - 1 by omega))
  exact ⟨{ Cols := R.Cols
           c := R.c
           u := R.u
           v := R.v
           hu := R.hu
           hv := R.hv
           hr := R.hr
           ha := R.ha
           hb := R.hb
           hparX := R.hparX
           hparY := R.hparY
           hvanish := hvanall
           x₀ := R.x₀
           hx₀ := R.hx₀
           hc₀ := R.hc₀
           hpos := R.hpos
           huniq := R.huniq }⟩

end JSP773.EqB
end
end

/- EqBSplit -/
section
noncomputable section

namespace JSP773.EqB

open Polynomial Finset

private def parIdx : Finset (ℕ × ℕ) := Finset.range 2 ×ˢ Finset.range 2

private lemma mem_parIdx {b : ℕ × ℕ} : b ∈ parIdx ↔ b.1 < 2 ∧ b.2 < 2 := by
  simp only [parIdx, Finset.mem_product, Finset.mem_range]

private lemma sum_nrep_sq (k : ℕ) :
    ∑ b ∈ parIdx, nrep k b.1 * nrep k b.2 = k * k := by
  have h : nrep k 0 + nrep k 1 = k := by simp only [nrep]; omega
  have h2 : (nrep k 0 + nrep k 1) * (nrep k 0 + nrep k 1) = k * k := by rw [h]
  simp only [parIdx, Finset.sum_product, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  linarith [h2]

theorem colFam_of_card {k q p : ℕ} (S : Finset Col)
    (hr : ∀ x ∈ S, x.1 ≤ 3) (ha : ∀ x ∈ S, x.2.1 < k) (hb : ∀ x ∈ S, x.2.2 < k)
    (hpos : ∀ x ∈ S, 0 < dslack k q p x)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, cpar k x = cpar k y → dslack k q p x = dslack k q p y → x = y)
    (hcard : k * k < S.card) : Nonempty (ColFam k q p) := by
  by_contra hcon

  have hle : ∀ b ∈ parIdx, (S.filter (fun x => cpar k x = b)).card ≤ nrep k b.1 * nrep k b.2 := by
    intro b hbmem
    obtain ⟨hb1, hb2⟩ := mem_parIdx.1 hbmem
    by_contra hbig
    rw [not_le] at hbig

    have hfst : ∀ x ∈ S.filter (fun x => cpar k x = b),
        (x.2.1 + (k - 1) * x.1) % 2 = b.1 % 2 := by
      intro x hx
      have hxc : cpar k x = b := (Finset.mem_filter.1 hx).2
      have h1 : (x.2.1 + (k - 1) * x.1) % 2 = b.1 := congrArg Prod.fst hxc
      rw [h1, Nat.mod_eq_of_lt hb1]
    have hsnd : ∀ x ∈ S.filter (fun x => cpar k x = b),
        (x.2.2 + (k - 1) * (3 - x.1)) % 2 = b.2 % 2 := by
      intro x hx
      have hxc : cpar k x = b := (Finset.mem_filter.1 hx).2
      have h1 : (x.2.2 + (k - 1) * (3 - x.1)) % 2 = b.2 := congrArg Prod.snd hxc
      rw [h1, Nat.mod_eq_of_lt hb2]
    exact hcon ⟨{ Cols := S.filter (fun x => cpar k x = b)
                  u := b.1
                  v := b.2
                  hu := hb1
                  hv := hb2
                  hr := fun x hx => hr x (Finset.mem_filter.1 hx).1
                  ha := fun x hx => ha x (Finset.mem_filter.1 hx).1
                  hb := fun x hx => hb x (Finset.mem_filter.1 hx).1
                  hparX := hfst
                  hparY := hsnd
                  hpos := fun x hx => hpos x (Finset.mem_filter.1 hx).1
                  hinj := fun x hx y hy hd =>
                    hinj x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1
                      ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm) hd
                  hcard := hbig }⟩

  have hmaps : ∀ x ∈ S, cpar k x ∈ parIdx := by
    intro x _
    exact mem_parIdx.2 ⟨Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num)⟩
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  have hbound := Finset.sum_le_sum hle
  rw [← hfib, sum_nrep_sq] at hbound
  omega

end JSP773.EqB
end
end

/- EqBSelP -/
section
noncomputable section

namespace JSP773.EqB

open Polynomial Finset

lemma dslack_alt {k q p h : ℕ} (hpq : p = q + h) (x : Col) :
    dslack k q p x =
      (((k : ℤ) - 3) - x.2.1 - x.2.2) * (q : ℤ) +
        ((2 - (x.1 : ℤ)) * ((k : ℤ) - 1) - 1 - x.2.2) * (h : ℤ) := by
  subst hpq
  simp only [dslack]
  push_cast
  ring

private def tri_EqBSelP (r N : ℕ) : Finset Col :=
  (Finset.range (N + 1)).biUnion fun a => (Finset.range (N + 1 - a)).image fun b => (r, a, b)

private lemma mem_tri_EqBSelP {r N : ℕ} {x : Col} : x ∈ tri_EqBSelP r N ↔ x.1 = r ∧ x.2.1 + x.2.2 ≤ N := by
  obtain ⟨r', a, b⟩ := x
  simp only [tri_EqBSelP, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha', b', hb', h1, h2, h3⟩
    subst h2; subst h3
    exact ⟨h1.symm, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨a, by omega, b, by omega, h1.symm, rfl, rfl⟩

private lemma tri_disj_EqBSelP {r r' N N' : ℕ} (h : r ≠ r') : Disjoint (tri_EqBSelP r N) (tri_EqBSelP r' N') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  exact h (((mem_tri_EqBSelP.1 hx).1).symm.trans (mem_tri_EqBSelP.1 hx').1)

private lemma sum_tri_EqBSelP (N : ℕ) :
    2 * ∑ a ∈ Finset.range (N + 1), (N + 1 - a) = (N + 1) * (N + 2) := by
  induction N with
  | zero => simp
  | succ M ih =>
    have h : ∑ a ∈ Finset.range (M + 1), (M + 1 + 1 - a)
        = (∑ a ∈ Finset.range (M + 1), (M + 1 - a)) + (M + 1) := by
      have hc : ∀ a ∈ Finset.range (M + 1), M + 1 + 1 - a = (M + 1 - a) + 1 := by
        intro a ha
        simp only [Finset.mem_range] at ha
        omega
      rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_one]
    rw [Finset.sum_range_succ, h, show M + 1 + 1 - (M + 1) = 1 from by omega,
      show (M + 1 + 1) * (M + 1 + 2) = (M + 1) * (M + 2) + (2 * (M + 1) + 2) from by ring]
    linarith [ih]

private lemma card_tri_EqBSelP (r N : ℕ) : 2 * (tri_EqBSelP r N).card = (N + 1) * (N + 2) := by
  have hdisj : ((Finset.range (N + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun a => (Finset.range (N + 1 - a)).image fun b => (r, a, b)) := by
    intro u _ v _ huv
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
    rintro x ⟨c, -, hc⟩ ⟨d, -, hd⟩
    have h2 : u = v ∧ c = d := by simpa using hc.trans hd.symm
    exact absurd h2.1 huv
  have hc : ∀ a ∈ Finset.range (N + 1),
      ((Finset.range (N + 1 - a)).image fun b => (r, a, b)).card = N + 1 - a := by
    intro a _
    rw [Finset.card_image_of_injective _ (by intro c d hcd; simpa using hcd), Finset.card_range]
  rw [tri_EqBSelP, Finset.card_biUnion hdisj, Finset.sum_congr rfl hc]
  exact sum_tri_EqBSelP N

private def selP (k : ℕ) : Finset Col :=
  tri_EqBSelP 0 (k - 3) ∪ tri_EqBSelP 1 (k - 3) ∪ tri_EqBSelP 2 (k - 4) ∪ tri_EqBSelP 3 (k - 5)

private lemma mem_selP {k : ℕ} {x : Col} : x ∈ selP k ↔
    (x.1 = 0 ∧ x.2.1 + x.2.2 ≤ k - 3) ∨ (x.1 = 1 ∧ x.2.1 + x.2.2 ≤ k - 3) ∨
      (x.1 = 2 ∧ x.2.1 + x.2.2 ≤ k - 4) ∨ (x.1 = 3 ∧ x.2.1 + x.2.2 ≤ k - 5) := by
  simp only [selP, Finset.mem_union, mem_tri_EqBSelP]
  tauto

private lemma selP_range {k : ℕ} (hk : 7 ≤ k) {x : Col} (hx : x ∈ selP k) :
    x.1 ≤ 3 ∧ x.2.1 + x.2.2 + 3 ≤ k := by
  rcases mem_selP.1 hx with ⟨hr, hab⟩ | ⟨hr, hab⟩ | ⟨hr, hab⟩ | ⟨hr, hab⟩ <;> omega

private lemma card_selP {k : ℕ} (hk : 7 ≤ k) :
    2 * (selP k).card =
      (k - 2) * (k - 1) + (k - 2) * (k - 1) + ((k - 3) * (k - 2) + (k - 4) * (k - 3)) := by
  have hcard : (selP k).card =
      (tri_EqBSelP 0 (k - 3)).card + (tri_EqBSelP 1 (k - 3)).card + (tri_EqBSelP 2 (k - 4)).card + (tri_EqBSelP 3 (k - 5)).card := by
    rw [selP, Finset.card_union_of_disjoint (by
          simp only [Finset.disjoint_union_left]
          exact ⟨⟨tri_disj_EqBSelP (by norm_num), tri_disj_EqBSelP (by norm_num)⟩, tri_disj_EqBSelP (by norm_num)⟩),
        Finset.card_union_of_disjoint (by
          simp only [Finset.disjoint_union_left]
          exact ⟨tri_disj_EqBSelP (by norm_num), tri_disj_EqBSelP (by norm_num)⟩),
        Finset.card_union_of_disjoint (tri_disj_EqBSelP (by norm_num))]
  have h0 := card_tri_EqBSelP 0 (k - 3)
  have h1 := card_tri_EqBSelP 1 (k - 3)
  have h2 := card_tri_EqBSelP 2 (k - 4)
  have h3 := card_tri_EqBSelP 3 (k - 5)
  rw [show k - 3 + 1 = k - 2 by omega, show k - 3 + 2 = k - 1 by omega] at h0 h1
  rw [show k - 4 + 1 = k - 3 by omega, show k - 4 + 2 = k - 2 by omega] at h2
  rw [show k - 5 + 1 = k - 4 by omega, show k - 5 + 2 = k - 3 by omega] at h3
  rw [hcard]
  linarith

private lemma selP_pos {k q p h : ℕ} (hk : 7 ≤ k) (hh : 1 ≤ h) (hpq : p = q + h)
    (hq : (k - 1) * h < q) : ∀ x ∈ selP k, 0 < dslack k q p x := by
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
  have hqZ : ((k : ℤ) - 1) * (h : ℤ) < (q : ℤ) := by
    have h1 : (((k - 1) * h : ℕ) : ℤ) < ((q : ℕ) : ℤ) := Int.ofNat_lt.2 hq
    rwa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h1
  have hq0Z : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq0
  have hh0Z : (0 : ℤ) < (h : ℤ) := by exact_mod_cast hh
  intro x hx
  rw [dslack_alt hpq]
  rcases mem_selP.1 hx with ⟨hr, hab⟩ | ⟨hr, hab⟩ | ⟨hr, hab⟩ | ⟨hr, hab⟩ <;> rw [hr]
  ·
    push_cast
    have c1 : (0 : ℤ) ≤ (k : ℤ) - 3 - x.2.1 - x.2.2 := by omega
    have c2 : (0 : ℤ) < 2 * ((k : ℤ) - 1) - 1 - x.2.2 := by omega
    nlinarith [mul_nonneg c1 hq0Z.le, mul_pos c2 hh0Z]
  ·
    push_cast
    have c1 : (0 : ℤ) ≤ (k : ℤ) - 3 - x.2.1 - x.2.2 := by omega
    have c2 : (0 : ℤ) < 1 * ((k : ℤ) - 1) - 1 - x.2.2 := by omega
    nlinarith [mul_nonneg c1 hq0Z.le, mul_pos c2 hh0Z]
  ·
    push_cast
    have c1 : (0 : ℤ) ≤ (k : ℤ) - 4 - x.2.1 - x.2.2 := by omega
    have c2 : (1 : ℤ) + x.2.2 ≤ (k : ℤ) - 1 := by omega
    nlinarith [mul_nonneg c1 hq0Z.le, mul_le_mul_of_nonneg_right c2 hh0Z.le, hqZ]
  ·
    push_cast
    have c1 : (0 : ℤ) ≤ (k : ℤ) - 5 - x.2.1 - x.2.2 := by omega
    have c2 : (k : ℤ) + x.2.2 ≤ 2 * ((k : ℤ) - 1) := by omega
    nlinarith [mul_nonneg c1 hq0Z.le, mul_le_mul_of_nonneg_right c2 hh0Z.le, hqZ]

private lemma collide_EqBSelP {p q : ℕ} (hcop : Nat.Coprime p q) (hp : 0 < p) {X Y : ℤ}
    (heq : X * (q : ℤ) + Y * (p : ℤ) = 0) (hX : X % 2 = 0) (hY : Y % 2 = 0) :
    (X = 0 ∧ Y = 0) ∨ (2 * (p : ℤ) ≤ X ∧ Y ≤ -(2 * (q : ℤ))) ∨
      (X ≤ -(2 * (p : ℤ)) ∧ 2 * (q : ℤ) ≤ Y) := by
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hqZ : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hcopZ : IsCoprime (p : ℤ) (q : ℤ) := Nat.Coprime.isCoprime hcop
  obtain ⟨t, ht⟩ : (p : ℤ) ∣ X :=
    hcopZ.dvd_of_dvd_mul_right ⟨-Y, by linear_combination heq⟩
  have hY' : Y = -((q : ℤ) * t) := by
    have h2 : (p : ℤ) * ((q : ℤ) * t + Y) = 0 := by rw [ht] at heq; linear_combination heq
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hpZ.ne'
    · linarith
  have htev : t % 2 = 0 := by
    by_contra hodd
    have hpe : (p : ℤ) % 2 = 0 := by
      have hev : Even ((p : ℤ) * t) := by rw [← ht]; exact Int.even_iff.2 hX
      rcases Int.even_mul.1 hev with hh | hh
      · exact Int.even_iff.1 hh
      · exact absurd (Int.even_iff.1 hh) (by omega)
    have hqe : (q : ℤ) % 2 = 0 := by
      obtain ⟨c, hc⟩ := Int.even_iff.2 hY
      have hev : Even ((q : ℤ) * t) :=
        ⟨-c, by rw [show (q : ℤ) * t = -Y from by rw [hY']; ring, hc]; ring⟩
      rcases Int.even_mul.1 hev with hh | hh
      · exact Int.even_iff.1 hh
      · exact absurd (Int.even_iff.1 hh) (by omega)
    have h2 : (2 : ℕ) ∣ Nat.gcd p q := Nat.dvd_gcd (by omega) (by omega)
    rw [Nat.Coprime] at hcop
    omega
  obtain ⟨z, hz⟩ : ∃ z, t = 2 * z := ⟨t / 2, by omega⟩
  rcases lt_trichotomy z 0 with hzn | hz0 | hzp
  · refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · rw [ht, hz]; nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ -1 - z) hpZ.le]
    · rw [hY', hz]; nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ -1 - z) hqZ]
  · exact Or.inl ⟨by rw [ht, hz, hz0]; ring, by rw [hY', hz, hz0]; ring⟩
  · refine Or.inr (Or.inl ⟨?_, ?_⟩)
    · rw [ht, hz]; nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ z - 1) hpZ.le]
    · rw [hY', hz]; nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ z - 1) hqZ]

private lemma key_eq_EqBSelP {k q p h : ℕ} (hk : 7 ≤ k) (hpq : p = q + h)
    (hq : (k - 1) * h < q) (hcop : Nat.Coprime p q) (hp : 2 * k - 2 ≤ p)
    {x y : Col} (hxr : x.1 ≤ 3) (hyr : y.1 ≤ 3)
    (hxa : x.2.1 + x.2.2 + 3 ≤ k) (hya : y.2.1 + y.2.2 + 3 ≤ k)
    (hpar : cpar k x = cpar k y) (hd : dslack k q p x = dslack k q p y) : x = y := by
  obtain ⟨r, a, b⟩ := x
  obtain ⟨r', a', b'⟩ := y
  simp only at hxr hyr hxa hya
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
  have hp0 : 0 < p := by omega
  have hk1 : (1 : ℕ) ≤ k := by omega
  have hpar' := hpar
  simp only [cpar, Prod.mk.injEq] at hpar'
  obtain ⟨hpar1, hpar2⟩ := hpar'
  obtain ⟨m, hm⟩ : ∃ m, (k - 1) * r = m := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m', (k - 1) * r' = m' := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, (k - 1) * (3 - r) = n := ⟨_, rfl⟩
  obtain ⟨n', hn'⟩ : ∃ n', (k - 1) * (3 - r') = n' := ⟨_, rfl⟩
  rw [hm, hm'] at hpar1
  rw [hn, hn'] at hpar2
  have hmZ : (m : ℤ) = ((k : ℤ) - 1) * (r : ℤ) := by
    rw [← hm]; push_cast [Nat.cast_sub hk1]; ring
  have hm'Z : (m' : ℤ) = ((k : ℤ) - 1) * (r' : ℤ) := by
    rw [← hm']; push_cast [Nat.cast_sub hk1]; ring
  have hmn : (m : ℤ) - (m' : ℤ) = (n' : ℤ) - (n : ℤ) := by
    rw [← hm, ← hm', ← hn, ← hn']
    push_cast [Nat.cast_sub hk1, Nat.cast_sub hxr, Nat.cast_sub hyr]
    ring
  have heq : ((a : ℤ) - (a' : ℤ) - ((m : ℤ) - (m' : ℤ))) * (q : ℤ)
      + ((b : ℤ) - (b' : ℤ) + ((m : ℤ) - (m' : ℤ))) * (p : ℤ) = 0 := by
    simp only [dslack] at hd
    rw [hmZ, hm'Z]
    linear_combination -hd
  have hXe : ((a : ℤ) - (a' : ℤ) - ((m : ℤ) - (m' : ℤ))) % 2 = 0 := by omega
  have hYe : ((b : ℤ) - (b' : ℤ) + ((m : ℤ) - (m' : ℤ))) % 2 = 0 := by rw [hmn]; omega
  have hmle : m ≤ (k - 1) * 3 := by rw [← hm]; exact Nat.mul_le_mul_left _ hxr
  have hm'le : m' ≤ (k - 1) * 3 := by rw [← hm']; exact Nat.mul_le_mul_left _ hyr
  rcases collide_EqBSelP hcop hp0 heq hXe hYe with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  ·
    have hdvd : ((k : ℤ) - 1) ∣ ((a : ℤ) - (a' : ℤ)) :=
      ⟨(r : ℤ) - (r' : ℤ), by rw [hmZ, hm'Z] at h1; linear_combination h1⟩
    have haa : (a : ℤ) - (a' : ℤ) = 0 :=
      Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; omega)
    have hmm : m = m' := by omega
    have hrr : r = r' :=
      Nat.eq_of_mul_eq_mul_left (show 0 < k - 1 by omega) (by rw [hm, hm']; exact hmm)
    subst hrr
    have e2 : a = a' := by omega
    subst e2
    have e3 : b = b' := by omega
    subst e3
    rfl
  ·
    omega
  · omega

private def cols7 : Finset Col :=
  {(0, 0, 0), (0, 0, 2), (0, 0, 4), (0, 2, 0), (0, 2, 2), (0, 4, 0),
   (1, 0, 0), (1, 0, 2), (1, 0, 4), (1, 2, 0), (1, 2, 2), (1, 4, 0),
   (2, 0, 0), (2, 0, 2), (2, 2, 0),
   (3, 0, 0), (3, 0, 2), (3, 2, 0)}

private lemma cols7_sub : cols7 ⊆ (selP 7).filter fun x => cpar 7 x = (0, 0) := by
  intro x hx
  fin_cases hx <;> exact Finset.mem_filter.2 ⟨mem_selP.2 (by decide), by decide⟩

private lemma card_selP7 :
    nrep 7 0 * nrep 7 0 < ((selP 7).filter fun x => cpar 7 x = (0, 0)).card := by
  have h1 := Finset.card_le_card cols7_sub
  have h2 : cols7.card = 18 := by decide
  simp only [nrep]
  omega

theorem colFam_large_p {k q p h : ℕ} (hk : 7 ≤ k) (hh : 1 ≤ h) (hpq : p = q + h)
    (hq : (k - 1) * h < q) (hcop : Nat.Coprime p q) (hp : 2 * k - 2 ≤ p) :
    Nonempty (ColFam k q p) := by
  have hinj : ∀ x ∈ selP k, ∀ y ∈ selP k, cpar k x = cpar k y →
      dslack k q p x = dslack k q p y → x = y := fun x hx y hy hpar hd =>
    key_eq_EqBSelP hk hpq hq hcop hp (selP_range hk hx).1 (selP_range hk hy).1 (selP_range hk hx).2
      (selP_range hk hy).2 hpar hd
  rcases eq_or_lt_of_le hk with h7 | h8
  ·
    subst h7
    refine ⟨{ Cols := (selP 7).filter fun x => cpar 7 x = (0, 0)
              u := 0
              v := 0
              hu := by norm_num
              hv := by norm_num
              hr := fun x hx => (selP_range hk (Finset.mem_filter.1 hx).1).1
              ha := fun x hx => by
                have := (selP_range hk (Finset.mem_filter.1 hx).1).2; omega
              hb := fun x hx => by
                have := (selP_range hk (Finset.mem_filter.1 hx).1).2; omega
              hparX := fun x hx => by
                have h := (Finset.mem_filter.1 hx).2
                simp only [cpar, Prod.mk.injEq] at h
                omega
              hparY := fun x hx => by
                have h := (Finset.mem_filter.1 hx).2
                simp only [cpar, Prod.mk.injEq] at h
                omega
              hpos := fun x hx => selP_pos hk hh hpq hq x (Finset.mem_filter.1 hx).1
              hinj := fun x hx y hy hd =>
                hinj x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1
                  ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm) hd
              hcard := card_selP7 }⟩
  ·
    refine colFam_of_card (selP k) (fun x hx => (selP_range hk hx).1)
      (fun x hx => by have := (selP_range hk hx).2; omega)
      (fun x hx => by have := (selP_range hk hx).2; omega) (selP_pos hk hh hpq hq) hinj ?_
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 8 := ⟨k - 8, by omega⟩
    have hc := card_selP (by omega : 7 ≤ j + 8)
    rw [show j + 8 - 2 = j + 6 by omega, show j + 8 - 1 = j + 7 by omega,
      show j + 8 - 3 = j + 5 by omega, show j + 8 - 4 = j + 4 by omega] at hc
    nlinarith [hc]

end JSP773.EqB
end
end

/- EqBSelQ -/
section
noncomputable section

namespace JSP773.EqB

open Polynomial Finset

private lemma dslack_alt' {k q p h : ℕ} (hpq : p = q + h) (x : Col) :
    dslack k q p x =
      (((k : ℤ) - 3) - x.2.1 - x.2.2) * (q : ℤ) +
        ((2 - (x.1 : ℤ)) * ((k : ℤ) - 1) - 1 - x.2.2) * (h : ℤ) := by
  subst hpq
  simp only [dslack]
  push_cast
  ring

private def tri_EqBSelQ (r N : ℕ) : Finset Col :=
  (Finset.range (N + 1)).biUnion fun a => (Finset.range (N + 1 - a)).image fun b => (r, a, b)

private lemma mem_tri_EqBSelQ {r N : ℕ} {x : Col} : x ∈ tri_EqBSelQ r N ↔ x.1 = r ∧ x.2.1 + x.2.2 ≤ N := by
  obtain ⟨r', a, b⟩ := x
  simp only [tri_EqBSelQ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha', b', hb', h1, h2, h3⟩
    subst h2; subst h3
    exact ⟨h1.symm, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨a, by omega, b, by omega, h1.symm, rfl, rfl⟩

private lemma tri_disj_EqBSelQ {r r' N N' : ℕ} (h : r ≠ r') : Disjoint (tri_EqBSelQ r N) (tri_EqBSelQ r' N') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  exact h (((mem_tri_EqBSelQ.1 hx).1).symm.trans (mem_tri_EqBSelQ.1 hx').1)

private lemma sum_tri_EqBSelQ (N : ℕ) :
    2 * ∑ a ∈ Finset.range (N + 1), (N + 1 - a) = (N + 1) * (N + 2) := by
  induction N with
  | zero => simp
  | succ M ih =>
    have h : ∑ a ∈ Finset.range (M + 1), (M + 1 + 1 - a)
        = (∑ a ∈ Finset.range (M + 1), (M + 1 - a)) + (M + 1) := by
      have hc : ∀ a ∈ Finset.range (M + 1), M + 1 + 1 - a = (M + 1 - a) + 1 := by
        intro a ha
        simp only [Finset.mem_range] at ha
        omega
      rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_one]
    rw [Finset.sum_range_succ, h, show M + 1 + 1 - (M + 1) = 1 from by omega,
      show (M + 1 + 1) * (M + 1 + 2) = (M + 1) * (M + 2) + (2 * (M + 1) + 2) from by ring]
    linarith [ih]

private lemma card_tri_EqBSelQ (r N : ℕ) : 2 * (tri_EqBSelQ r N).card = (N + 1) * (N + 2) := by
  have hdisj : ((Finset.range (N + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun a => (Finset.range (N + 1 - a)).image fun b => (r, a, b)) := by
    intro u _ v _ huv
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
    rintro x ⟨c, -, hc⟩ ⟨d, -, hd⟩
    have h2 : u = v ∧ c = d := by simpa using hc.trans hd.symm
    exact absurd h2.1 huv
  have hc : ∀ a ∈ Finset.range (N + 1),
      ((Finset.range (N + 1 - a)).image fun b => (r, a, b)).card = N + 1 - a := by
    intro a _
    rw [Finset.card_image_of_injective _ (by intro c d hcd; simpa using hcd), Finset.card_range]
  rw [tri_EqBSelQ, Finset.card_biUnion hdisj, Finset.sum_congr rfl hc]
  exact sum_tri_EqBSelQ N

private def triB (k : ℕ) : Finset Col :=
  (Finset.range 4).biUnion fun b => (Finset.range (k - 3 - b)).image fun a => (2, a, b)

private lemma mem_triB {k : ℕ} {x : Col} :
    x ∈ triB k ↔ x.1 = 2 ∧ x.2.2 ≤ 3 ∧ x.2.1 + x.2.2 + 4 ≤ k := by
  obtain ⟨r, a, b⟩ := x
  simp only [triB, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨c, hc, d, hd, h1, h2, h3⟩
    subst h2; subst h3
    exact ⟨h1.symm, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨b, by omega, a, by omega, h1.symm, rfl, rfl⟩

private lemma triB_disj {k r N : ℕ} (h : r ≠ 2) : Disjoint (tri_EqBSelQ r N) (triB k) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  exact h (((mem_tri_EqBSelQ.1 hx).1).symm.trans (mem_triB.1 hx').1)

private lemma card_triB {k : ℕ} (hk : 7 ≤ k) :
    (triB k).card = (k - 3) + (k - 4) + (k - 5) + (k - 6) := by
  have hdisj : ((Finset.range 4 : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun b => (Finset.range (k - 3 - b)).image fun a => (2, a, b)) := by
    intro u _ v _ huv
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
    rintro x ⟨c, -, hc⟩ ⟨d, -, hd⟩
    have h2 : c = d ∧ u = v := by simpa using hc.trans hd.symm
    exact absurd h2.2 huv
  have hc : ∀ b ∈ Finset.range 4,
      ((Finset.range (k - 3 - b)).image fun a => (2, a, b)).card = k - 3 - b := by
    intro b _
    rw [Finset.card_image_of_injective _ (by intro c d hcd; simpa using hcd), Finset.card_range]
  rw [triB, Finset.card_biUnion hdisj, Finset.sum_congr rfl hc]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  omega

private def selQ (k : ℕ) : Finset Col := tri_EqBSelQ 0 (k - 3) ∪ tri_EqBSelQ 1 (k - 3) ∪ triB k

private lemma mem_selQ {k : ℕ} {x : Col} : x ∈ selQ k ↔
    (x.1 = 0 ∧ x.2.1 + x.2.2 ≤ k - 3) ∨ (x.1 = 1 ∧ x.2.1 + x.2.2 ≤ k - 3) ∨
      (x.1 = 2 ∧ x.2.2 ≤ 3 ∧ x.2.1 + x.2.2 + 4 ≤ k) := by
  simp only [selQ, Finset.mem_union, mem_tri_EqBSelQ, mem_triB]
  tauto

private lemma selQ_range {k : ℕ} (hk : 7 ≤ k) {x : Col} (hx : x ∈ selQ k) :
    x.1 ≤ 2 ∧ x.2.1 + x.2.2 + 3 ≤ k ∧ (x.1 = 2 → x.2.2 ≤ 3) := by
  rcases mem_selQ.1 hx with ⟨hr, hab⟩ | ⟨hr, hab⟩ | ⟨hr, hb, hab⟩ <;> omega

private lemma card_selQ {k : ℕ} (hk : 7 ≤ k) :
    2 * (selQ k).card = (k - 2) * (k - 1) + (k - 2) * (k - 1)
      + 2 * ((k - 3) + (k - 4) + (k - 5) + (k - 6)) := by
  have hcard : (selQ k).card =
      (tri_EqBSelQ 0 (k - 3)).card + (tri_EqBSelQ 1 (k - 3)).card + (triB k).card := by
    rw [selQ, Finset.card_union_of_disjoint (by
          simp only [Finset.disjoint_union_left]
          exact ⟨triB_disj (by norm_num), triB_disj (by norm_num)⟩),
        Finset.card_union_of_disjoint (tri_disj_EqBSelQ (by norm_num))]
  have h0 := card_tri_EqBSelQ 0 (k - 3)
  have h1 := card_tri_EqBSelQ 1 (k - 3)
  have h2 := card_triB hk
  rw [show k - 3 + 1 = k - 2 by omega, show k - 3 + 2 = k - 1 by omega] at h0 h1
  rw [hcard]
  linarith

private lemma selQ_pos {k q p h : ℕ} (hk : 7 ≤ k) (hh : 1 ≤ h) (hpq : p = q + h)
    (hq : (k - 1) * h < q) : ∀ x ∈ selQ k, 0 < dslack k q p x := by
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
  have hqZ : ((k : ℤ) - 1) * (h : ℤ) < (q : ℤ) := by
    have h1 : (((k - 1) * h : ℕ) : ℤ) < ((q : ℕ) : ℤ) := Int.ofNat_lt.2 hq
    rwa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h1
  have hq0Z : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq0
  have hh0Z : (0 : ℤ) < (h : ℤ) := by exact_mod_cast hh
  intro x hx
  rw [dslack_alt' hpq]
  rcases mem_selQ.1 hx with ⟨hr, hab⟩ | ⟨hr, hab⟩ | ⟨hr, hb, hab⟩ <;> rw [hr]
  ·
    push_cast
    have c1 : (0 : ℤ) ≤ (k : ℤ) - 3 - x.2.1 - x.2.2 := by omega
    have c2 : (0 : ℤ) < 2 * ((k : ℤ) - 1) - 1 - x.2.2 := by omega
    nlinarith [mul_nonneg c1 hq0Z.le, mul_pos c2 hh0Z]
  ·
    push_cast
    have c1 : (0 : ℤ) ≤ (k : ℤ) - 3 - x.2.1 - x.2.2 := by omega
    have c2 : (0 : ℤ) < 1 * ((k : ℤ) - 1) - 1 - x.2.2 := by omega
    nlinarith [mul_nonneg c1 hq0Z.le, mul_pos c2 hh0Z]
  ·
    push_cast
    have c1 : (0 : ℤ) ≤ (k : ℤ) - 4 - x.2.1 - x.2.2 := by omega
    have c2 : (1 : ℤ) + x.2.2 ≤ (k : ℤ) - 1 := by omega
    nlinarith [mul_nonneg c1 hq0Z.le, mul_le_mul_of_nonneg_right c2 hh0Z.le, hqZ]

private lemma collide_EqBSelQ {p q : ℕ} (hcop : Nat.Coprime p q) (hp : 0 < p) {X Y : ℤ}
    (heq : X * (q : ℤ) + Y * (p : ℤ) = 0) (hX : X % 2 = 0) (hY : Y % 2 = 0) :
    (X = 0 ∧ Y = 0) ∨ (2 * (p : ℤ) ≤ X ∧ Y ≤ -(2 * (q : ℤ))) ∨
      (X ≤ -(2 * (p : ℤ)) ∧ 2 * (q : ℤ) ≤ Y) := by
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hqZ : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hcopZ : IsCoprime (p : ℤ) (q : ℤ) := Nat.Coprime.isCoprime hcop
  obtain ⟨t, ht⟩ : (p : ℤ) ∣ X :=
    hcopZ.dvd_of_dvd_mul_right ⟨-Y, by linear_combination heq⟩
  have hY' : Y = -((q : ℤ) * t) := by
    have h2 : (p : ℤ) * ((q : ℤ) * t + Y) = 0 := by rw [ht] at heq; linear_combination heq
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hpZ.ne'
    · linarith
  have htev : t % 2 = 0 := by
    by_contra hodd
    have hpe : (p : ℤ) % 2 = 0 := by
      have hev : Even ((p : ℤ) * t) := by rw [← ht]; exact Int.even_iff.2 hX
      rcases Int.even_mul.1 hev with hh | hh
      · exact Int.even_iff.1 hh
      · exact absurd (Int.even_iff.1 hh) (by omega)
    have hqe : (q : ℤ) % 2 = 0 := by
      obtain ⟨c, hc⟩ := Int.even_iff.2 hY
      have hev : Even ((q : ℤ) * t) :=
        ⟨-c, by rw [show (q : ℤ) * t = -Y from by rw [hY']; ring, hc]; ring⟩
      rcases Int.even_mul.1 hev with hh | hh
      · exact Int.even_iff.1 hh
      · exact absurd (Int.even_iff.1 hh) (by omega)
    have h2 : (2 : ℕ) ∣ Nat.gcd p q := Nat.dvd_gcd (by omega) (by omega)
    rw [Nat.Coprime] at hcop
    omega
  obtain ⟨z, hz⟩ : ∃ z, t = 2 * z := ⟨t / 2, by omega⟩
  rcases lt_trichotomy z 0 with hzn | hz0 | hzp
  · refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · rw [ht, hz]; nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ -1 - z) hpZ.le]
    · rw [hY', hz]; nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ -1 - z) hqZ]
  · exact Or.inl ⟨by rw [ht, hz, hz0]; ring, by rw [hY', hz, hz0]; ring⟩
  · refine Or.inr (Or.inl ⟨?_, ?_⟩)
    · rw [ht, hz]; nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ z - 1) hpZ.le]
    · rw [hY', hz]; nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ z - 1) hqZ]

private lemma key_eq_q {k q p : ℕ} (hk : 17 ≤ k) (hpq : p = q + 1) (hq1 : k + 1 ≤ q)
    (hcop : Nat.Coprime p q) {x y : Col} (hxr : x.1 ≤ 2) (hyr : y.1 ≤ 2)
    (hxa : x.2.1 + x.2.2 + 3 ≤ k) (hya : y.2.1 + y.2.2 + 3 ≤ k)
    (hxb : x.1 = 2 → x.2.2 ≤ 3) (hyb : y.1 = 2 → y.2.2 ≤ 3)
    (hpar : cpar k x = cpar k y) (hd : dslack k q p x = dslack k q p y) : x = y := by
  obtain ⟨r, a, b⟩ := x
  obtain ⟨r', a', b'⟩ := y
  simp only at hxr hyr hxa hya hxb hyb
  have hp0 : 0 < p := by omega
  have hk1 : (1 : ℕ) ≤ k := by omega
  have hpar' := hpar
  simp only [cpar, Prod.mk.injEq] at hpar'
  obtain ⟨hpar1, hpar2⟩ := hpar'
  obtain ⟨m, hm⟩ : ∃ m, (k - 1) * r = m := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m', (k - 1) * r' = m' := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, (k - 1) * (3 - r) = n := ⟨_, rfl⟩
  obtain ⟨n', hn'⟩ : ∃ n', (k - 1) * (3 - r') = n' := ⟨_, rfl⟩
  rw [hm, hm'] at hpar1
  rw [hn, hn'] at hpar2
  have hmZ : (m : ℤ) = ((k : ℤ) - 1) * (r : ℤ) := by
    rw [← hm]; push_cast [Nat.cast_sub hk1]; ring
  have hm'Z : (m' : ℤ) = ((k : ℤ) - 1) * (r' : ℤ) := by
    rw [← hm']; push_cast [Nat.cast_sub hk1]; ring
  have hmn : (m : ℤ) - (m' : ℤ) = (n' : ℤ) - (n : ℤ) := by
    rw [← hm, ← hm', ← hn, ← hn']
    push_cast [Nat.cast_sub hk1, Nat.cast_sub (show r ≤ 3 by omega),
      Nat.cast_sub (show r' ≤ 3 by omega)]
    ring
  have heq : ((a : ℤ) - (a' : ℤ) - ((m : ℤ) - (m' : ℤ))) * (q : ℤ)
      + ((b : ℤ) - (b' : ℤ) + ((m : ℤ) - (m' : ℤ))) * (p : ℤ) = 0 := by
    simp only [dslack] at hd
    rw [hmZ, hm'Z]
    linear_combination -hd
  have hXe : ((a : ℤ) - (a' : ℤ) - ((m : ℤ) - (m' : ℤ))) % 2 = 0 := by omega
  have hYe : ((b : ℤ) - (b' : ℤ) + ((m : ℤ) - (m' : ℤ))) % 2 = 0 := by rw [hmn]; omega
  have hmle : m ≤ (k - 1) * 2 := by rw [← hm]; exact Nat.mul_le_mul_left _ hxr
  have hm'le : m' ≤ (k - 1) * 2 := by rw [← hm']; exact Nat.mul_le_mul_left _ hyr

  have hmb : m ≤ k - 1 ∨ b ≤ 3 := by
    rcases Nat.lt_or_ge r 2 with hr | hr
    · refine Or.inl ?_
      calc m = (k - 1) * r := hm.symm
        _ ≤ (k - 1) * 1 := Nat.mul_le_mul_left _ (by omega)
        _ = k - 1 := by ring
    · exact Or.inr (hxb (by omega))
  have hm'b : m' ≤ k - 1 ∨ b' ≤ 3 := by
    rcases Nat.lt_or_ge r' 2 with hr | hr
    · refine Or.inl ?_
      calc m' = (k - 1) * r' := hm'.symm
        _ ≤ (k - 1) * 1 := Nat.mul_le_mul_left _ (by omega)
        _ = k - 1 := by ring
    · exact Or.inr (hyb (by omega))
  rcases collide_EqBSelQ hcop hp0 heq hXe hYe with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  ·
    have hdvd : ((k : ℤ) - 1) ∣ ((a : ℤ) - (a' : ℤ)) :=
      ⟨(r : ℤ) - (r' : ℤ), by rw [hmZ, hm'Z] at h1; linear_combination h1⟩
    have haa : (a : ℤ) - (a' : ℤ) = 0 :=
      Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; omega)
    have hmm : m = m' := by omega
    have hrr : r = r' :=
      Nat.eq_of_mul_eq_mul_left (show 0 < k - 1 by omega) (by rw [hm, hm']; exact hmm)
    subst hrr
    have e2 : a = a' := by omega
    subst e2
    have e3 : b = b' := by omega
    subst e3
    rfl
  ·
    rcases hm'b with hcase | hcase <;> omega
  ·
    rcases hmb with hcase | hcase <;> omega

theorem colFam_big_k_q {k q p : ℕ} (hk : 17 ≤ k) (hpq : p = q + 1) (hq1 : k + 1 ≤ q)
    (hq2 : q ≤ 2 * k - 4) (hcop : Nat.Coprime p q) : Nonempty (ColFam k q p) := by
  have hk7 : 7 ≤ k := by omega
  have hq : (k - 1) * 1 < q := by omega
  refine colFam_of_card (selQ k) (fun x hx => by have := (selQ_range hk7 hx).1; omega)
    (fun x hx => by have := (selQ_range hk7 hx).2.1; omega)
    (fun x hx => by have := (selQ_range hk7 hx).2.1; omega)
    (selQ_pos hk7 le_rfl hpq hq)
    (fun x hx y hy hpar hd =>
      key_eq_q hk hpq hq1 hcop (selQ_range hk7 hx).1 (selQ_range hk7 hy).1
        (selQ_range hk7 hx).2.1 (selQ_range hk7 hy).2.1 (selQ_range hk7 hx).2.2
        (selQ_range hk7 hy).2.2 hpar hd) ?_
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 17 := ⟨k - 17, by omega⟩
  have hc := card_selQ (by omega : 7 ≤ j + 17)
  rw [show j + 17 - 2 = j + 15 by omega, show j + 17 - 1 = j + 16 by omega,
    show j + 17 - 3 = j + 14 by omega, show j + 17 - 4 = j + 13 by omega,
    show j + 17 - 5 = j + 12 by omega, show j + 17 - 6 = j + 11 by omega] at hc
  nlinarith [hc]

end JSP773.EqB
end
end

/- EqBSelK -/
section
noncomputable section

namespace JSP773.EqB

open Polynomial Finset

private lemma dslackK (k : ℕ) (x : Col) :
    dslack k k (k + 1) x =
      ((k : ℤ) - 1) * ((k : ℤ) + 2 - (x.1 : ℤ)) - 2 * (k : ℤ) - 1
        - (x.2.1 : ℤ) * (k : ℤ) - (x.2.2 : ℤ) * ((k : ℤ) + 1) := by
  simp only [dslack]
  push_cast
  ring

private def tri_EqBSelK (r N : ℕ) : Finset Col :=
  (Finset.range (N + 1)).biUnion fun a => (Finset.range (N + 1 - a)).image fun b => (r, a, b)

private lemma mem_tri_EqBSelK {r N : ℕ} {x : Col} : x ∈ tri_EqBSelK r N ↔ x.1 = r ∧ x.2.1 + x.2.2 ≤ N := by
  obtain ⟨r', a, b⟩ := x
  simp only [tri_EqBSelK, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha', b', hb', h1, h2, h3⟩
    subst h2; subst h3
    exact ⟨h1.symm, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨a, by omega, b, by omega, h1.symm, rfl, rfl⟩

private lemma sum_tri_EqBSelK (N : ℕ) :
    2 * ∑ a ∈ Finset.range (N + 1), (N + 1 - a) = (N + 1) * (N + 2) := by
  induction N with
  | zero => simp
  | succ M ih =>
    have h : ∑ a ∈ Finset.range (M + 1), (M + 1 + 1 - a)
        = (∑ a ∈ Finset.range (M + 1), (M + 1 - a)) + (M + 1) := by
      have hc : ∀ a ∈ Finset.range (M + 1), M + 1 + 1 - a = (M + 1 - a) + 1 := by
        intro a ha
        simp only [Finset.mem_range] at ha
        omega
      rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_one]
    rw [Finset.sum_range_succ, h, show M + 1 + 1 - (M + 1) = 1 from by omega,
      show (M + 1 + 1) * (M + 1 + 2) = (M + 1) * (M + 2) + (2 * (M + 1) + 2) from by ring]
    linarith [ih]

private lemma card_tri_EqBSelK (r N : ℕ) : 2 * (tri_EqBSelK r N).card = (N + 1) * (N + 2) := by
  have hdisj : ((Finset.range (N + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun a => (Finset.range (N + 1 - a)).image fun b => (r, a, b)) := by
    intro u _ v _ huv
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
    rintro x ⟨c, -, hc⟩ ⟨d, -, hd⟩
    have h2 : u = v ∧ c = d := by simpa using hc.trans hd.symm
    exact absurd h2.1 huv
  have hc : ∀ a ∈ Finset.range (N + 1),
      ((Finset.range (N + 1 - a)).image fun b => (r, a, b)).card = N + 1 - a := by
    intro a _
    rw [Finset.card_image_of_injective _ (by intro c d hcd; simpa using hcd), Finset.card_range]
  rw [tri_EqBSelK, Finset.card_biUnion hdisj, Finset.sum_congr rfl hc]
  exact sum_tri_EqBSelK N

private def row (r b₀ M : ℕ) : Finset Col := (Finset.range M).image fun a => (r, a, b₀)

private lemma mem_row {r b₀ M : ℕ} {x : Col} :
    x ∈ row r b₀ M ↔ x.1 = r ∧ x.2.2 = b₀ ∧ x.2.1 < M := by
  obtain ⟨r', a, b⟩ := x
  simp only [row, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha', h1, h2, h3⟩
    subst h2
    exact ⟨h1.symm, h3.symm, ha'⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨a, h3, h1.symm, rfl, h2.symm⟩

private lemma card_row (r b₀ M : ℕ) : (row r b₀ M).card = M := by
  have hinj : Function.Injective (fun a : ℕ => ((r, a, b₀) : Col)) := by
    intro c d hcd
    have h := congrArg (fun z : Col => z.2.1) hcd
    simpa using h
  rw [row, Finset.card_image_of_injective _ hinj, Finset.card_range]

private def lay (k : ℕ) : Finset Col := (Finset.range (k - 3)).image fun b => (0, k - 2 - b, b)

private lemma mem_lay {k : ℕ} {x : Col} :
    x ∈ lay k ↔ x.1 = 0 ∧ x.2.2 < k - 3 ∧ x.2.1 = k - 2 - x.2.2 := by
  obtain ⟨r, a, b⟩ := x
  simp only [lay, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨b', hb', h1, h2, h3⟩
    subst h3
    exact ⟨h1.symm, hb', h2.symm⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨b, h2, h1.symm, h3.symm, rfl⟩

private lemma card_lay (k : ℕ) : (lay k).card = k - 3 := by
  have hinj : Function.Injective (fun b : ℕ => ((0, k - 2 - b, b) : Col)) := by
    intro c d hcd
    have h := congrArg (fun z : Col => z.2.2) hcd
    simpa using h
  rw [lay, Finset.card_image_of_injective _ hinj, Finset.card_range]

private lemma disj_of_mem {A B : Finset Col} (h : ∀ x : Col, x ∈ A → x ∈ B → False) :
    Disjoint A B := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  exact h x hx hx'

private def selK (k : ℕ) : Finset Col :=
  tri_EqBSelK 0 (k - 3) ∪ lay k ∪ tri_EqBSelK 1 (k - 3) ∪ row 2 0 (k - 3) ∪ row 2 1 (k - 4) ∪
    row 3 0 (k - 5) ∪ row 3 1 (k - 5)

private lemma mem_selK {k : ℕ} {x : Col} : x ∈ selK k ↔
    ((((((x.1 = 0 ∧ x.2.1 + x.2.2 ≤ k - 3) ∨
      (x.1 = 0 ∧ x.2.2 < k - 3 ∧ x.2.1 = k - 2 - x.2.2)) ∨
      (x.1 = 1 ∧ x.2.1 + x.2.2 ≤ k - 3)) ∨
      (x.1 = 2 ∧ x.2.2 = 0 ∧ x.2.1 < k - 3)) ∨
      (x.1 = 2 ∧ x.2.2 = 1 ∧ x.2.1 < k - 4)) ∨
      (x.1 = 3 ∧ x.2.2 = 0 ∧ x.2.1 < k - 5)) ∨
      (x.1 = 3 ∧ x.2.2 = 1 ∧ x.2.1 < k - 5) := by
  simp only [selK, Finset.mem_union, mem_tri_EqBSelK, mem_lay, mem_row]

private lemma selK_range {k : ℕ} (hk : 17 ≤ k) {x : Col} (hx : x ∈ selK k) :
    x.1 ≤ 3 ∧ x.2.1 + x.2.2 + 2 ≤ k ∧ (x.1 ≤ 1 ∨ x.2.2 ≤ 1) ∧ (x.1 ≤ 2 ∨ x.2.1 + 6 ≤ k) := by
  rcases mem_selK.1 hx with ((((((⟨h1, h2⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2⟩) | ⟨h1, h2, h3⟩) |
    ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) <;> omega

private lemma selK_pos {k : ℕ} (hk : 17 ≤ k) : ∀ x ∈ selK k, 0 < dslack k k (k + 1) x := by
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
  have hkZ : (17 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  intro x hx
  rw [dslackK]
  rcases mem_selK.1 hx with ((((((⟨h1, h2⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2⟩) | ⟨h1, h2, h3⟩) |
    ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) <;> rw [h1] <;> push_cast
  ·
    have hm : ((x.2.1 : ℤ) + (x.2.2 : ℤ)) * (k : ℤ) ≤ ((k : ℤ) - 3) * (k : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) hk0
    have hb : (x.2.2 : ℤ) ≤ (k : ℤ) - 3 := by omega
    nlinarith [hm, hb]
  ·
    have hs : (x.2.1 : ℤ) + (x.2.2 : ℤ) = (k : ℤ) - 2 := by omega
    have hm : ((x.2.1 : ℤ) + (x.2.2 : ℤ)) * (k : ℤ) = ((k : ℤ) - 2) * (k : ℤ) := by rw [hs]
    have hb : (x.2.2 : ℤ) ≤ (k : ℤ) - 4 := by omega
    nlinarith [hm, hb]
  ·
    have hm : ((x.2.1 : ℤ) + (x.2.2 : ℤ)) * (k : ℤ) ≤ ((k : ℤ) - 3) * (k : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) hk0
    have hb : (x.2.2 : ℤ) ≤ (k : ℤ) - 3 := by omega
    nlinarith [hm, hb]
  ·
    have hm : ((x.2.1 : ℤ) + (x.2.2 : ℤ)) * (k : ℤ) ≤ ((k : ℤ) - 4) * (k : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) hk0
    have hb : (x.2.2 : ℤ) ≤ 1 := by omega
    nlinarith [hm, hb]
  ·
    have hm : ((x.2.1 : ℤ) + (x.2.2 : ℤ)) * (k : ℤ) ≤ ((k : ℤ) - 4) * (k : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) hk0
    have hb : (x.2.2 : ℤ) ≤ 1 := by omega
    nlinarith [hm, hb]
  ·
    have hm : ((x.2.1 : ℤ) + (x.2.2 : ℤ)) * (k : ℤ) ≤ ((k : ℤ) - 5) * (k : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) hk0
    have hb : (x.2.2 : ℤ) ≤ 1 := by omega
    nlinarith [hm, hb]
  ·
    have hm : ((x.2.1 : ℤ) + (x.2.2 : ℤ)) * (k : ℤ) ≤ ((k : ℤ) - 5) * (k : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) hk0
    have hb : (x.2.2 : ℤ) ≤ 1 := by omega
    nlinarith [hm, hb]

private lemma card_selK (j : ℕ) :
    2 * (selK (j + 17)).card = 2 * ((j + 17) * (j + 17)) + 4 * j + 32 := by
  have h1 : (selK (j + 17)).card =
      (tri_EqBSelK 0 (j + 14)).card + (lay (j + 17)).card + (tri_EqBSelK 1 (j + 14)).card +
        (row 2 0 (j + 14)).card + (row 2 1 (j + 13)).card + (row 3 0 (j + 12)).card +
        (row 3 1 (j + 12)).card := by
    simp only [selK, show j + 17 - 3 = j + 14 from by omega, show j + 17 - 4 = j + 13 from by omega,
      show j + 17 - 5 = j + 12 from by omega]
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    all_goals
      refine disj_of_mem fun x hA hB => ?_
    all_goals
      simp only [Finset.mem_union, mem_tri_EqBSelK, mem_lay, mem_row] at hA hB
    all_goals omega
  have h2 := card_tri_EqBSelK 0 (j + 14)
  have h3 := card_tri_EqBSelK 1 (j + 14)
  have h4 := card_lay (j + 17)
  rw [show j + 17 - 3 = j + 14 from by omega] at h4
  have h5 := card_row 2 0 (j + 14)
  have h6 := card_row 2 1 (j + 13)
  have h7 := card_row 3 0 (j + 12)
  have h8 := card_row 3 1 (j + 12)
  rw [h1, h4, h5, h6, h7, h8]
  nlinarith [h2, h3]

private lemma collideZ {p q : ℕ} (hcop : Nat.Coprime p q) (hp : 0 < p) {X Y : ℤ}
    (heq : X * (q : ℤ) + Y * (p : ℤ) = 0) (hX : X % 2 = 0) (hY : Y % 2 = 0) :
    ∃ z : ℤ, X = 2 * z * (p : ℤ) ∧ Y = -(2 * z * (q : ℤ)) := by
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hcopZ : IsCoprime (p : ℤ) (q : ℤ) := Nat.Coprime.isCoprime hcop
  obtain ⟨t, ht⟩ : (p : ℤ) ∣ X :=
    hcopZ.dvd_of_dvd_mul_right ⟨-Y, by linear_combination heq⟩
  have hY' : Y = -((q : ℤ) * t) := by
    have h2 : (p : ℤ) * ((q : ℤ) * t + Y) = 0 := by rw [ht] at heq; linear_combination heq
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hpZ.ne'
    · linarith
  have htev : t % 2 = 0 := by
    by_contra hodd
    have hpe : (p : ℤ) % 2 = 0 := by
      have hev : Even ((p : ℤ) * t) := by rw [← ht]; exact Int.even_iff.2 hX
      rcases Int.even_mul.1 hev with hh | hh
      · exact Int.even_iff.1 hh
      · exact absurd (Int.even_iff.1 hh) (by omega)
    have hqe : (q : ℤ) % 2 = 0 := by
      obtain ⟨c, hc⟩ := Int.even_iff.2 hY
      have hev : Even ((q : ℤ) * t) :=
        ⟨-c, by rw [show (q : ℤ) * t = -Y from by rw [hY']; ring, hc]; ring⟩
      rcases Int.even_mul.1 hev with hh | hh
      · exact Int.even_iff.1 hh
      · exact absurd (Int.even_iff.1 hh) (by omega)
    have h2 : (2 : ℕ) ∣ Nat.gcd p q := Nat.dvd_gcd (by omega) (by omega)
    rw [Nat.Coprime] at hcop
    omega
  obtain ⟨z, hz⟩ : ∃ z, t = 2 * z := ⟨t / 2, by omega⟩
  exact ⟨z, by rw [ht, hz]; ring, by rw [hY', hz]; ring⟩

private lemma key_eq_aux {k : ℕ} (hk : 17 ≤ k) {r a b r' a' b' : ℕ}
    (hrr : r' ≤ r) (hxr : r ≤ 3) (hyr : r' ≤ 3)
    (hxa : a + b + 2 ≤ k) (hya : a' + b' + 2 ≤ k)
    (hb2 : r ≤ 1 ∨ b ≤ 1) (ha3 : r ≤ 2 ∨ a + 6 ≤ k)
    (hp1 : (a + (k - 1) * r) % 2 = (a' + (k - 1) * r') % 2)
    (hp2 : (b + (k - 1) * (3 - r)) % 2 = (b' + (k - 1) * (3 - r')) % 2)
    (hd : dslack k k (k + 1) (r, a, b) = dslack k k (k + 1) (r', a', b')) :
    r = r' ∧ a = a' ∧ b = b' := by
  have hk1 : (1 : ℕ) ≤ k := by omega
  have hkZ : (17 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk

  obtain ⟨m, hm⟩ : ∃ m, (k - 1) * r = m := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m', (k - 1) * r' = m' := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, (k - 1) * (3 - r) = n := ⟨_, rfl⟩
  obtain ⟨n', hn'⟩ : ∃ n', (k - 1) * (3 - r') = n' := ⟨_, rfl⟩
  rw [hm, hm'] at hp1
  rw [hn, hn'] at hp2
  have hmZ : (m : ℤ) = ((k : ℤ) - 1) * (r : ℤ) := by
    rw [← hm]; push_cast [Nat.cast_sub hk1]; ring
  have hm'Z : (m' : ℤ) = ((k : ℤ) - 1) * (r' : ℤ) := by
    rw [← hm']; push_cast [Nat.cast_sub hk1]; ring
  have hmn : (m : ℤ) - (m' : ℤ) = (n' : ℤ) - (n : ℤ) := by
    rw [← hm, ← hm', ← hn, ← hn']
    push_cast [Nat.cast_sub hk1, Nat.cast_sub hxr, Nat.cast_sub hyr]
    ring
  have hmle : m ≤ (k - 1) * 3 := by rw [← hm]; exact Nat.mul_le_mul_left _ hxr
  have hmm' : m' ≤ m := by rw [← hm, ← hm']; exact Nat.mul_le_mul_left _ hrr

  have heq : ((a : ℤ) - (a' : ℤ) - ((m : ℤ) - (m' : ℤ))) * (k : ℤ)
      + ((b : ℤ) - (b' : ℤ) + ((m : ℤ) - (m' : ℤ))) * ((k : ℤ) + 1) = 0 := by
    rw [dslackK, dslackK] at hd
    push_cast at hd
    rw [hmZ, hm'Z]
    linear_combination -hd
  have hXe : ((a : ℤ) - (a' : ℤ) - ((m : ℤ) - (m' : ℤ))) % 2 = 0 := by omega
  have hYe : ((b : ℤ) - (b' : ℤ) + ((m : ℤ) - (m' : ℤ))) % 2 = 0 := by rw [hmn]; omega
  have hcop : Nat.Coprime (k + 1) k := by
    have h1 : Nat.Coprime 1 k := Nat.coprime_one_left k
    have h2 : Nat.Coprime (1 + k) k := Nat.coprime_add_self_left.mpr h1
    rwa [Nat.add_comm 1 k] at h2
  have heq' : ((a : ℤ) - (a' : ℤ) - ((m : ℤ) - (m' : ℤ))) * ((k : ℕ) : ℤ)
      + ((b : ℤ) - (b' : ℤ) + ((m : ℤ) - (m' : ℤ))) * ((k + 1 : ℕ) : ℤ) = 0 := by
    push_cast
    linear_combination heq
  obtain ⟨z, hXz, hYz⟩ := collideZ (p := k + 1) (q := k) hcop (by omega) heq' hXe hYe
  push_cast at hXz hYz

  have hXub : (a : ℤ) - (a' : ℤ) - ((m : ℤ) - (m' : ℤ)) ≤ (k : ℤ) - 2 := by omega
  have hXlb : -(4 * (k : ℤ)) + 5 ≤ (a : ℤ) - (a' : ℤ) - ((m : ℤ) - (m' : ℤ)) := by omega
  have hz : z = 0 ∨ z = -1 := by
    rcases le_or_gt z (-2) with hz2 | hz2
    · exfalso
      have h1 : 2 * z * ((k : ℤ) + 1) ≤ -4 * ((k : ℤ) + 1) :=
        mul_le_mul_of_nonneg_right (by omega) (by linarith)
      linarith [hXz, hXlb, h1]
    · rcases le_or_gt 1 z with hz1 | hz1
      · exfalso
        have h1 : 2 * 1 * ((k : ℤ) + 1) ≤ 2 * z * ((k : ℤ) + 1) :=
          mul_le_mul_of_nonneg_right (by omega) (by linarith)
        linarith [hXz, hXub, h1]
      · omega
  rcases hz with rfl | rfl
  ·
    have hX0 : (a : ℤ) - (a' : ℤ) - ((m : ℤ) - (m' : ℤ)) = 0 := by rw [hXz]; ring
    have hY0 : (b : ℤ) - (b' : ℤ) + ((m : ℤ) - (m' : ℤ)) = 0 := by rw [hYz]; ring
    clear hXz hYz heq heq' hXe hYe hmZ hm'Z hmn hp1 hp2 hd hXub hXlb
    rcases hb2 with hb2 | hb2 <;> rcases ha3 with ha3 | ha3 <;>
      interval_cases r <;> interval_cases r' <;> omega
  ·
    have hX0 : (a : ℤ) - (a' : ℤ) - ((m : ℤ) - (m' : ℤ)) = -2 * (k : ℤ) - 2 := by rw [hXz]; ring
    have hY0 : (b : ℤ) - (b' : ℤ) + ((m : ℤ) - (m' : ℤ)) = 2 * (k : ℤ) := by rw [hYz]; ring
    clear hXz hYz heq heq' hXe hYe hmZ hm'Z hmn hp1 hp2 hd hXub hXlb
    rcases hb2 with hb2 | hb2 <;> rcases ha3 with ha3 | ha3 <;>
      interval_cases r <;> interval_cases r' <;> omega

private lemma key_eq_EqBSelK {k : ℕ} (hk : 17 ≤ k) {x y : Col}
    (hx : x.1 ≤ 3 ∧ x.2.1 + x.2.2 + 2 ≤ k ∧ (x.1 ≤ 1 ∨ x.2.2 ≤ 1) ∧ (x.1 ≤ 2 ∨ x.2.1 + 6 ≤ k))
    (hy : y.1 ≤ 3 ∧ y.2.1 + y.2.2 + 2 ≤ k ∧ (y.1 ≤ 1 ∨ y.2.2 ≤ 1) ∧ (y.1 ≤ 2 ∨ y.2.1 + 6 ≤ k))
    (hpar : cpar k x = cpar k y) (hd : dslack k k (k + 1) x = dslack k k (k + 1) y) : x = y := by
  obtain ⟨r, a, b⟩ := x
  obtain ⟨r', a', b'⟩ := y
  obtain ⟨hxr, hxa, hxb, hx3⟩ := hx
  obtain ⟨hyr, hya, hyb, hy3⟩ := hy
  simp only [cpar, Prod.mk.injEq] at hpar
  obtain ⟨hp1, hp2⟩ := hpar
  rcases le_total r' r with hrr | hrr
  · obtain ⟨e1, e2, e3⟩ := key_eq_aux (r := r) (a := a) (b := b) (r' := r') (a' := a') (b' := b')
      hk hrr hxr hyr hxa hya hxb hx3 hp1 hp2 hd
    rw [e1, e2, e3]
  · obtain ⟨e1, e2, e3⟩ := key_eq_aux (r := r') (a := a') (b := b') (r' := r) (a' := a) (b' := b)
      hk hrr hyr hxr hya hxa hyb hy3 hp1.symm hp2.symm hd.symm
    rw [e1, e2, e3]

theorem colFam_big_k_eq {k q p : ℕ} (hk : 17 ≤ k) (hq : q = k) (hp : p = k + 1) :
    Nonempty (ColFam k q p) := by
  rw [hq, hp]
  refine colFam_of_card (selK k) (fun x hx => (selK_range hk hx).1)
    (fun x hx => by have h := (selK_range hk hx).2.1; omega)
    (fun x hx => by have h := (selK_range hk hx).2.1; omega)
    (selK_pos hk)
    (fun x hx y hy hpar hd => key_eq_EqBSelK hk (selK_range hk hx) (selK_range hk hy) hpar hd) ?_
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 17 := ⟨k - 17, by omega⟩
  have hc := card_selK j
  linarith [hc]

end JSP773.EqB
end
end
