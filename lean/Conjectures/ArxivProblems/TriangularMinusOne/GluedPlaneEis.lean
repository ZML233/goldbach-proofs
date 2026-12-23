import Conjectures.ArxivProblems.TriangularMinusOne.BoundaryDiskFans
import Conjectures.ArxivProblems.TriangularMinusOne.EquilSurfaceFlip

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 2.3 (Part 1: Pure Eisenstein reference domains, boundary gluing combinatorics,
and enclosing BigTri(M) lattice complexes) of the Erdős–Oler conjecture proof
(G. Wang, J. Yue, and X. Zeng, arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

/-! ### Part 1: Eisenstein reference domains `Ω_ref(isRhom, k)` and boundary parameterization -/

/-- Vertices of the reference Eisenstein domain `Ω_ref(isRhom, k)`:
- Triangle (`isRhom = false`): `{(a, b) | 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ k}` (`Tnum k` vertices, `k²` faces).
- Rhombus (`isRhom = true`): `{(a, b) | 0 ≤ a ≤ k ∧ 0 ≤ a + b ≤ k}` (`(k+1)²` vertices, `2k²` faces). -/
def inRefVert (isRhom : Bool) (k : ℕ) (p : Eis) : Bool :=
  if isRhom then
    decide (0 ≤ p.1) && decide (p.1 ≤ (k : ℤ)) &&
    decide (0 ≤ p.1 + p.2) && decide (p.1 + p.2 ≤ (k : ℤ))
  else
    decide (0 ≤ p.1) && decide (0 ≤ p.2) && decide (p.1 + p.2 ≤ (k : ℤ))

/-- Reference Eisenstein face membership of a CCW lattice dart `fr = (p, dir)`:
all 3 vertices of its left equilateral triangle lie in `Ω_ref(isRhom, k)`. -/
def inRefFace (isRhom : Bool) (k : ℕ) (fr : DevFrame) : Bool :=
  inRefVert isRhom k fr.1 &&
  inRefVert isRhom k (stepNextF fr).1 &&
  inRefVert isRhom k (stepNextF (stepNextF fr)).1

lemma inRefFace_stepNextF (isRhom : Bool) (k : ℕ) (fr : DevFrame) :
    inRefFace isRhom k (stepNextF fr) = inRefFace isRhom k fr := by
  unfold inRefFace
  rw [stepNextF_cube]
  cases inRefVert isRhom k fr.1 <;>
    cases inRefVert isRhom k (stepNextF fr).1 <;>
    cases inRefVert isRhom k (stepNextF (stepNextF fr)).1 <;> rfl

/-- Boundary cycle length of `Ω_ref(isRhom, k)`: `4k` for rhombus, `3k` for triangle. -/
def refBdryLen (isRhom : Bool) (k : ℕ) : ℕ :=
  (if isRhom then 4 else 3) * k

/-- Reference boundary sector count `refT_idx isRhom k i ∈ {1, 2, 3}` (matches `refT C i`). -/
def refTIdx (isRhom : Bool) (k i : ℕ) : ℕ :=
  if i % k ≠ 0 then 3
  else if isRhom && (i / k = 0 || i / k = 2) then 2
  else 1

lemma refT_eq_refTIdx (C : ContainerData) (i : Fin C.Q.length) :
    refT C i = refTIdx C.isRhom C.k i.val := rfl

lemma qLen_eq_refBdryLen (C : ContainerData) :
    C.Q.length = refBdryLen C.isRhom C.k := by
  rw [C.hQ_len, C.hC_len]; rfl

/-- CCW Eisenstein boundary vertex at index `i < refBdryLen isRhom k`, matching `C.Q[i]`. -/
def bdryEis (isRhom : Bool) (k i : ℕ) : Eis :=
  let r := i / k
  let j : ℤ := (i % k : ℕ)
  let kz : ℤ := (k : ℤ)
  if isRhom then
    match r with
    | 0 => (j, -j)
    | 1 => (kz, j - kz)
    | 2 => (kz - j, j)
    | _ => (0, kz - j)
  else
    match r with
    | 0 => (j, 0)
    | 1 => (kz - j, j)
    | _ => (0, kz - j)

/-- Outgoing CCW boundary direction `∈ Fin 6` at index `i`, matching `sideDirDeg C.isRhom (i / k)`. -/
def bdryDir (isRhom : Bool) (k i : ℕ) : Fin 6 :=
  let r := i / k
  if isRhom then
    match r with
    | 0 => 5
    | 1 => 1
    | 2 => 2
    | _ => 4
  else
    match r with
    | 0 => 0
    | 1 => 2
    | _ => 4

/-- Exterior-side boundary dart (`stepTwin` of the CCW interior boundary dart at `i`):
its tail is `bdryEis (next i)` and its head is `bdryEis i`. -/
def extBdryDart (isRhom : Bool) (k i : ℕ) : DevFrame :=
  stepTwin (bdryEis isRhom k i, bdryDir isRhom k i)

lemma unitVec_add_two_eq (d : Fin 6) :
    eAdd (unitVec d) (unitVec (d + 2)) = unitVec (d + 1) := by
  fin_cases d <;> decide

lemma stepNextF_one (fr : DevFrame) :
    (stepNextF fr).1 = eAdd fr.1 (unitVec fr.2) := rfl

lemma stepNextF_two (fr : DevFrame) :
    (stepNextF (stepNextF fr)).1 = eAdd fr.1 (unitVec (fr.2 + 1)) := by
  simp only [stepNextF, eAdd_assoc, unitVec_add_two_eq]

lemma stepTwin_nextF_two (fr : DevFrame) :
    (stepNextF (stepNextF (stepTwin fr))).1 = eAdd fr.1 (unitVec (fr.2 + 5)) := by
  rcases fr with ⟨p, d⟩
  rw [stepNextF_two]; unfold stepTwin; dsimp only
  rw [eAdd_assoc]
  have h : eAdd (unitVec d) (unitVec (d + 3 + 1)) = unitVec (d + 5) := by
    fin_cases d <;> decide
  rw [h]

lemma bdryEis_inRefVert (isRhom : Bool) {k i : ℕ} (hk : 1 ≤ k) (hi : i < refBdryLen isRhom k) :
    inRefVert isRhom k (bdryEis isRhom k i) = true := by
  have hk0 : 0 < k := by omega
  have hj : i % k < k := Nat.mod_lt i hk0
  cases isRhom
  · have hr : i / k < 3 := Nat.div_lt_of_lt_mul (by unfold refBdryLen at hi; simp at hi; omega)
    unfold bdryEis inRefVert; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
    match hre : i / k with
    | 0 => simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    | 1 => simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    | 2 => simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    | _ + 3 => exact absurd (hre ▸ hr) (by omega)
  · have hr : i / k < 4 := Nat.div_lt_of_lt_mul (by unfold refBdryLen at hi; simp at hi; omega)
    unfold bdryEis inRefVert; dsimp only; simp only [↓reduceIte]
    match hre : i / k with
    | 0 => simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    | 1 => simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    | 2 => simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    | 3 => simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    | _ + 4 => exact absurd (hre ▸ hr) (by omega)

lemma bdryEis_step (isRhom : Bool) {k i : ℕ} (hk : 1 ≤ k) (hi : i < refBdryLen isRhom k) :
    eAdd (bdryEis isRhom k i) (unitVec (bdryDir isRhom k i)) =
      bdryEis isRhom k ((i + 1) % refBdryLen isRhom k) := by
  have hk0 : 0 < k := by omega
  set r := i / k
  set j := i % k
  have hj : j < k := Nat.mod_lt i hk0
  have hdm : r * k + j = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i k
  cases isRhom
  · have hlen : refBdryLen false k = 3 * k := by unfold refBdryLen; simp
    rw [hlen] at hi ⊢
    have hr : r < 3 := by
      have : r * k < 3 * k := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    by_cases hlast : j + 1 < k
    · have hi1 : i + 1 < 3 * k := by
        have : r * k + k ≤ 3 * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
        omega
      have hdiv : (i + 1) / k = r := by
        rw [show i + 1 = r * k + (j + 1) by omega]; exact mul_add_div_right r (j + 1) k hk0 hlast
      have hmod : (i + 1) % k = j + 1 := by
        rw [show i + 1 = r * k + (j + 1) by omega]; exact mul_add_mod_right r (j + 1) k hlast
      rw [Nat.mod_eq_of_lt hi1]
      unfold bdryEis bdryDir; dsimp only
      rw [hdiv, hmod]; change eAdd _ _ = _
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hri : i / k = r := rfl
      have hji : i % k = j := rfl
      rw [hri, hji]
      match hre : r with
      | 0 => ext <;> simp [eAdd, unitVec, rotEis] <;> omega
      | 1 => ext <;> simp [eAdd, unitVec, rotEis] <;> omega
      | 2 => ext <;> simp [eAdd, unitVec, rotEis] <;> omega
      | _ + 3 => exact absurd hr (by omega)
    · have hj_eq : j = k - 1 := by omega
      have hri : i / k = r := rfl
      have hji : i % k = j := rfl
      unfold bdryEis bdryDir; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hri, hji]
      match hre : r with
      | 0 =>
        have hi1 : (i + 1) % (3 * k) = k := by rw [show i + 1 = k by omega]; exact Nat.mod_eq_of_lt (by omega)
        rw [hi1, Nat.div_self hk0, Nat.mod_self]
        ext <;> simp [eAdd, unitVec, rotEis] <;> omega
      | 1 =>
        have hi1 : (i + 1) % (3 * k) = 2 * k := by rw [show i + 1 = 2 * k by omega]; exact Nat.mod_eq_of_lt (by omega)
        rw [hi1, Nat.mul_div_cancel 2 hk0, Nat.mul_mod_left 2 k]
        ext <;> simp [eAdd, unitVec, rotEis] <;> omega
      | 2 =>
        have hi1 : (i + 1) % (3 * k) = 0 := by rw [show i + 1 = 3 * k by omega, Nat.mod_self]
        rw [hi1, Nat.zero_div, Nat.zero_mod]
        ext <;> simp [eAdd, unitVec, rotEis] <;> omega
      | _ + 3 => exact absurd hr (by omega)
  · have hlen : refBdryLen true k = 4 * k := by unfold refBdryLen; simp
    rw [hlen] at hi ⊢
    have hr : r < 4 := by
      have : r * k < 4 * k := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    by_cases hlast : j + 1 < k
    · have hi1 : i + 1 < 4 * k := by
        have : r * k + k ≤ 4 * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
        omega
      have hdiv : (i + 1) / k = r := by
        rw [show i + 1 = r * k + (j + 1) by omega]; exact mul_add_div_right r (j + 1) k hk0 hlast
      have hmod : (i + 1) % k = j + 1 := by
        rw [show i + 1 = r * k + (j + 1) by omega]; exact mul_add_mod_right r (j + 1) k hlast
      rw [Nat.mod_eq_of_lt hi1]
      unfold bdryEis bdryDir; dsimp only; simp only [↓reduceIte]
      rw [hdiv, hmod]
      have hri : i / k = r := rfl
      have hji : i % k = j := rfl
      rw [hri, hji]
      match hre : r with
      | 0 => ext <;> simp [eAdd, unitVec, rotEis] <;> omega
      | 1 => ext <;> simp [eAdd, unitVec, rotEis] <;> omega
      | 2 => ext <;> simp [eAdd, unitVec, rotEis] <;> omega
      | 3 => ext <;> simp [eAdd, unitVec, rotEis] <;> omega
      | _ + 4 => exact absurd hr (by omega)
    · have hj_eq : j = k - 1 := by omega
      have hri : i / k = r := rfl
      have hji : i % k = j := rfl
      unfold bdryEis bdryDir; dsimp only; simp only [↓reduceIte]
      rw [hri, hji]
      match hre : r with
      | 0 =>
        have hi1 : (i + 1) % (4 * k) = k := by rw [show i + 1 = k by omega]; exact Nat.mod_eq_of_lt (by omega)
        rw [hi1, Nat.div_self hk0, Nat.mod_self]
        ext <;> simp [eAdd, unitVec, rotEis] <;> omega
      | 1 =>
        have hi1 : (i + 1) % (4 * k) = 2 * k := by rw [show i + 1 = 2 * k by omega]; exact Nat.mod_eq_of_lt (by omega)
        rw [hi1, Nat.mul_div_cancel 2 hk0, Nat.mul_mod_left 2 k]
        ext <;> simp [eAdd, unitVec, rotEis] <;> omega
      | 2 =>
        have hi1 : (i + 1) % (4 * k) = 3 * k := by rw [show i + 1 = 3 * k by omega]; exact Nat.mod_eq_of_lt (by omega)
        rw [hi1, Nat.mul_div_cancel 3 hk0, Nat.mul_mod_left 3 k]
        ext <;> simp [eAdd, unitVec, rotEis] <;> omega
      | 3 =>
        have hi1 : (i + 1) % (4 * k) = 0 := by rw [show i + 1 = 4 * k by omega, Nat.mod_self]
        rw [hi1, Nat.zero_div, Nat.zero_mod]
        ext <;> simp [eAdd, unitVec, rotEis] <;> omega
      | _ + 4 => exact absurd hr (by omega)

lemma bdryEis_inj (isRhom : Bool) {k : ℕ} (hk : 1 ≤ k)
    {i₁ i₂ : ℕ} (hi1 : i₁ < refBdryLen isRhom k) (hi2 : i₂ < refBdryLen isRhom k)
    (heq : bdryEis isRhom k i₁ = bdryEis isRhom k i₂) : i₁ = i₂ := by
  have hk0 : 0 < k := by omega
  obtain ⟨r1, hr1d⟩ : ∃ x, i₁ / k = x := ⟨_, rfl⟩
  obtain ⟨j1, hj1d⟩ : ∃ x, i₁ % k = x := ⟨_, rfl⟩
  obtain ⟨r2, hr2d⟩ : ∃ x, i₂ / k = x := ⟨_, rfl⟩
  obtain ⟨j2, hj2d⟩ : ∃ x, i₂ % k = x := ⟨_, rfl⟩
  have hj1 : j1 < k := hj1d ▸ Nat.mod_lt i₁ hk0
  have hj2 : j2 < k := hj2d ▸ Nat.mod_lt i₂ hk0
  have hdm1 : r1 * k + j1 = i₁ := by rw [← hr1d, ← hj1d, Nat.mul_comm]; exact Nat.div_add_mod i₁ k
  have hdm2 : r2 * k + j2 = i₂ := by rw [← hr2d, ← hj2d, Nat.mul_comm]; exact Nat.div_add_mod i₂ k
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  unfold bdryEis at h1 h2; dsimp only at h1 h2
  rw [hr1d, hj1d, hr2d, hj2d] at h1 h2
  cases isRhom
  · have hlen : refBdryLen false k = 3 * k := by unfold refBdryLen; simp
    rw [hlen] at hi1 hi2
    have hr1 : r1 < 3 := Nat.lt_of_mul_lt_mul_right (by omega : r1 * k < 3 * k)
    have hr2 : r2 < 3 := Nat.lt_of_mul_lt_mul_right (by omega : r2 * k < 3 * k)
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    rcases (by omega : r1 = 0 ∨ r1 = 1 ∨ r1 = 2) with rfl | rfl | rfl <;>
    rcases (by omega : r2 = 0 ∨ r2 = 1 ∨ r2 = 2) with rfl | rfl | rfl <;> (simp at h1 h2; omega)
  · have hlen : refBdryLen true k = 4 * k := by unfold refBdryLen; simp
    rw [hlen] at hi1 hi2
    have hr1 : r1 < 4 := Nat.lt_of_mul_lt_mul_right (by omega : r1 * k < 4 * k)
    have hr2 : r2 < 4 := Nat.lt_of_mul_lt_mul_right (by omega : r2 * k < 4 * k)
    simp only [↓reduceIte] at h1 h2
    rcases (by omega : r1 = 0 ∨ r1 = 1 ∨ r1 = 2 ∨ r1 = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : r2 = 0 ∨ r2 = 1 ∨ r2 = 2 ∨ r2 = 3) with rfl | rfl | rfl | rfl <;> (simp at h1 h2; omega)

/-- Exact characterization of CCW boundary darts of `Ω_ref(isRhom, k)`:
`fr` lies inside `Ω_ref` while `stepTwin fr` lies outside iff `fr = (bdryEis i, bdryDir i)`. -/
lemma inRefFace_bdry_iff (isRhom : Bool) {k : ℕ} (hk : 1 ≤ k) (fr : DevFrame) :
    (inRefFace isRhom k fr = true ∧ inRefFace isRhom k (stepTwin fr) = false) ↔
      ∃ i : Fin (refBdryLen isRhom k), fr = (bdryEis isRhom k i.val, bdryDir isRhom k i.val) := by
  have hk0 : 0 < k := by omega
  rcases fr with ⟨⟨a, b⟩, d⟩
  constructor
  · rintro ⟨hin, hout⟩
    unfold inRefFace at hin hout
    rw [stepNextF_one, stepNextF_two] at hin
    have htw1 : (stepTwin ((a, b), d)).1 = eAdd (a, b) (unitVec d) := rfl
    have htw2 : (stepNextF (stepTwin ((a, b), d))).1 = (a, b) := by
      unfold stepNextF stepTwin; dsimp only; rw [eAdd_assoc, unitVec_opp, eAdd_zero]
    have htw3 := stepTwin_nextF_two ((a, b), d)
    rw [htw1, htw2, htw3] at hout
    simp only [Bool.and_eq_true] at hin
    rcases hin with ⟨⟨h1, h2⟩, h3⟩
    have h4 : inRefVert isRhom k (eAdd (a, b) (unitVec (d + 5))) = false := by
      cases h : inRefVert isRhom k (eAdd (a, b) (unitVec (d + 5)))
      · rfl
      · simp [h1, h2, h] at hout
    cases isRhom
    · unfold inRefVert at h1 h2 h3 h4
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        Bool.and_eq_false_iff, decide_eq_false_iff_not] at h1 h2 h3 h4
      fin_cases d <;> simp [eAdd, unitVec, rotEis] at h1 h2 h3 h4
      · -- d = 0: b = 0, 0 ≤ a < k → i = a.toNat
        have hb0 : b = 0 := by omega
        refine ⟨⟨a.toNat, by unfold refBdryLen; simp; omega⟩, ?_⟩
        have ha : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
        have hlt : a.toNat < k := by omega
        unfold bdryEis bdryDir; dsimp only
        rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]; simp [ha, hb0]
      · omega
      · -- d = 2: a + b = k, 0 < a ≤ k → i = k + b.toNat
        have hab : a + b = k := by omega
        refine ⟨⟨k + b.toNat, by unfold refBdryLen; simp; omega⟩, ?_⟩
        have hb : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by omega)
        have hlt : b.toNat < k := by omega
        have hdiv : (k + b.toNat) / k = 1 := by
          rw [show k + b.toNat = 1 * k + b.toNat by omega]; exact mul_add_div_right 1 b.toNat k hk0 hlt
        have hmod : (k + b.toNat) % k = b.toNat := by
          rw [show k + b.toNat = 1 * k + b.toNat by omega]; exact mul_add_mod_right 1 b.toNat k hlt
        unfold bdryEis bdryDir; dsimp only; rw [hdiv, hmod]
        apply Prod.ext
        · simp only [Bool.false_eq_true, ↓reduceIte]; ext <;> dsimp only <;> omega
        · simp
      · omega
      · -- d = 4: a = 0, 0 < b ≤ k → i = 2 * k + (k - b.toNat)
        have ha0 : a = 0 := by omega
        refine ⟨⟨2 * k + (k - b.toNat), by unfold refBdryLen; simp; omega⟩, ?_⟩
        have hb : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by omega)
        have hlt : k - b.toNat < k := by omega
        have hdiv : (2 * k + (k - b.toNat)) / k = 2 := mul_add_div_right 2 (k - b.toNat) k hk0 hlt
        have hmod : (2 * k + (k - b.toNat)) % k = k - b.toNat := mul_add_mod_right 2 (k - b.toNat) k hlt
        unfold bdryEis bdryDir; dsimp only; rw [hdiv, hmod]
        apply Prod.ext
        · simp only [Bool.false_eq_true, ↓reduceIte]; ext <;> dsimp only <;> omega
        · simp
      · omega
    · unfold inRefVert at h1 h2 h3 h4
      simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        Bool.and_eq_false_iff, decide_eq_false_iff_not] at h1 h2 h3 h4
      fin_cases d <;> simp [eAdd, unitVec, rotEis] at h1 h2 h3 h4
      · omega
      · -- d = 1: a = k, -k ≤ b < 0 → i = k + (b + k).toNat
        have hak : a = k := by omega
        refine ⟨⟨k + (b + k).toNat, by unfold refBdryLen; simp; omega⟩, ?_⟩
        have hbk : ((b + k).toNat : ℤ) = b + k := Int.toNat_of_nonneg (by omega)
        have hlt : (b + k).toNat < k := by omega
        have hdiv : (k + (b + k).toNat) / k = 1 := by
          rw [show k + (b + k).toNat = 1 * k + (b + k).toNat by omega]
          exact mul_add_div_right 1 _ k hk0 hlt
        have hmod : (k + (b + k).toNat) % k = (b + k).toNat := by
          rw [show k + (b + k).toNat = 1 * k + (b + k).toNat by omega]
          exact mul_add_mod_right 1 _ k hlt
        unfold bdryEis bdryDir; dsimp only; rw [hdiv, hmod]
        apply Prod.ext
        · simp only [↓reduceIte]; ext <;> dsimp only <;> omega
        · simp
      · -- d = 2: a + b = k, 0 < a ≤ k → i = 2 * k + b.toNat
        have hab : a + b = k := by omega
        refine ⟨⟨2 * k + b.toNat, by unfold refBdryLen; simp; omega⟩, ?_⟩
        have hb : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by omega)
        have hlt : b.toNat < k := by omega
        have hdiv : (2 * k + b.toNat) / k = 2 := mul_add_div_right 2 _ k hk0 hlt
        have hmod : (2 * k + b.toNat) % k = b.toNat := mul_add_mod_right 2 _ k hlt
        unfold bdryEis bdryDir; dsimp only; rw [hdiv, hmod]
        apply Prod.ext
        · simp only [↓reduceIte]; ext <;> dsimp only <;> omega
        · simp
      · omega
      · -- d = 4: a = 0, 0 < b ≤ k → i = 3 * k + (k - b.toNat)
        have ha0 : a = 0 := by omega
        refine ⟨⟨3 * k + (k - b.toNat), by unfold refBdryLen; simp; omega⟩, ?_⟩
        have hb : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by omega)
        have hlt : k - b.toNat < k := by omega
        have hdiv : (3 * k + (k - b.toNat)) / k = 3 := mul_add_div_right 3 _ k hk0 hlt
        have hmod : (3 * k + (k - b.toNat)) % k = k - b.toNat := mul_add_mod_right 3 _ k hlt
        unfold bdryEis bdryDir; dsimp only; rw [hdiv, hmod]
        apply Prod.ext
        · simp only [↓reduceIte]; ext <;> dsimp only <;> omega
        · simp
      · -- d = 5: a + b = 0, 0 ≤ a < k → i = a.toNat
        have hab : a + b = 0 := by omega
        refine ⟨⟨a.toNat, by unfold refBdryLen; simp; omega⟩, ?_⟩
        have ha : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
        have hlt : a.toNat < k := by omega
        unfold bdryEis bdryDir; dsimp only
        rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
        apply Prod.ext
        · simp only [↓reduceIte]; ext <;> dsimp only <;> omega
        · simp
  · rintro ⟨i, heq⟩
    rw [heq]
    set r := i.val / k; set j := i.val % k
    have hj : j < k := Nat.mod_lt i.val hk0
    unfold inRefFace
    rw [stepNextF_one, stepNextF_two, stepTwin_nextF_two]
    have htw1 : (stepTwin (bdryEis isRhom k i.val, bdryDir isRhom k i.val)).1 =
        eAdd (bdryEis isRhom k i.val) (unitVec (bdryDir isRhom k i.val)) := rfl
    have htw2 : (stepNextF (stepTwin (bdryEis isRhom k i.val, bdryDir isRhom k i.val))).1 =
        bdryEis isRhom k i.val := by
      unfold stepNextF stepTwin; dsimp only; rw [eAdd_assoc, unitVec_opp, eAdd_zero]
    rw [htw1, htw2]
    unfold bdryEis bdryDir inRefVert; dsimp only
    have hri : i.val / k = r := rfl; have hji : i.val % k = j := rfl
    rw [hri, hji]
    cases isRhom
    · have hr : r < 3 := Nat.div_lt_of_lt_mul (by have := i.isLt; unfold refBdryLen at this; simp at this; omega)
      simp only [Bool.false_eq_true, ↓reduceIte]
      match hre : r with
      | 0 | 1 | 2 =>
        simp [eAdd, unitVec, rotEis, Fin.val_add]; constructor <;> omega
      | _ + 3 => exact absurd hr (by omega)
    · have hr : r < 4 := Nat.div_lt_of_lt_mul (by have := i.isLt; unfold refBdryLen at this; simp at this; omega)
      simp only [↓reduceIte]
      match hre : r with
      | 0 | 1 | 2 | 3 =>
        simp [eAdd, unitVec, rotEis, Fin.val_add]; constructor <;> omega
      | _ + 4 => exact absurd hr (by omega)

lemma inRefFace_extBdry_iff (isRhom : Bool) {k : ℕ} (hk : 1 ≤ k) (fr : DevFrame) :
    (inRefFace isRhom k fr = false ∧ inRefFace isRhom k (stepTwin fr) = true) ↔
      ∃ i : Fin (refBdryLen isRhom k), fr = extBdryDart isRhom k i.val := by
  have h := inRefFace_bdry_iff isRhom hk (stepTwin fr)
  rw [stepTwin_invol] at h
  constructor
  · intro ⟨h1, h2⟩
    obtain ⟨i, hi⟩ := h.mp ⟨h2, h1⟩
    exact ⟨i, by unfold extBdryDart; rw [← hi, stepTwin_invol]⟩
  · rintro ⟨i, rfl⟩
    unfold extBdryDart
    have h1 := (inRefFace_bdry_iff isRhom hk (bdryEis isRhom k i.val, bdryDir isRhom k i.val)).mpr ⟨i, rfl⟩
    rw [stepTwin_invol]; exact ⟨h1.2, h1.1⟩

/-- Every exterior dart's tail either lies outside `Ω_ref` or is a boundary vertex `bdryEis i`. -/
lemma inRefFace_false_vert (isRhom : Bool) {k : ℕ} (hk : 1 ≤ k) {fr : DevFrame}
    (h : inRefFace isRhom k fr = false) :
    inRefVert isRhom k fr.1 = false ∨ ∃ i : Fin (refBdryLen isRhom k), fr.1 = bdryEis isRhom k i.val := by
  by_cases hv : inRefVert isRhom k fr.1 = false
  · exact Or.inl hv
  · right
    have hvt : inRefVert isRhom k fr.1 = true := by cases h1 : inRefVert isRhom k fr.1 <;> simp_all
    rcases fr with ⟨⟨a, b⟩, d⟩
    unfold inRefFace at h; rw [stepNextF_one, stepNextF_two] at h
    have hk0 : 0 < k := by omega
    cases isRhom
    · unfold inRefVert at hvt h
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        Bool.and_eq_false_iff, decide_eq_false_iff_not] at hvt h
      have hbd : b = 0 ∨ a + b = k ∨ a = 0 := by
        fin_cases d <;> simp [eAdd, unitVec, rotEis] at h <;> omega
      rcases hbd with hb0 | hab | ha0
      · by_cases hak : a < k
        · refine ⟨⟨a.toNat, by unfold refBdryLen; simp; omega⟩, ?_⟩
          have ha : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
          have hlt : a.toNat < k := by omega
          unfold bdryEis; dsimp only; rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
          simp only [Bool.false_eq_true, ↓reduceIte]; ext <;> dsimp only <;> omega
        · refine ⟨⟨k, by unfold refBdryLen; simp; omega⟩, ?_⟩
          unfold bdryEis; dsimp only; rw [Nat.div_self hk0, Nat.mod_self]
          simp only [Bool.false_eq_true, ↓reduceIte]; ext <;> dsimp only <;> omega
      · by_cases hbk : b < k
        · refine ⟨⟨k + b.toNat, by unfold refBdryLen; simp; omega⟩, ?_⟩
          have hb : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by omega)
          have hlt : b.toNat < k := by omega
          have hdiv : (k + b.toNat) / k = 1 := by
            rw [show k + b.toNat = 1 * k + b.toNat by omega]; exact mul_add_div_right 1 _ k hk0 hlt
          have hmod : (k + b.toNat) % k = b.toNat := by
            rw [show k + b.toNat = 1 * k + b.toNat by omega]; exact mul_add_mod_right 1 _ k hlt
          unfold bdryEis; dsimp only; rw [hdiv, hmod]
          simp only [Bool.false_eq_true, ↓reduceIte]; ext <;> dsimp only <;> omega
        · refine ⟨⟨2 * k, by unfold refBdryLen; simp; omega⟩, ?_⟩
          unfold bdryEis; dsimp only; rw [Nat.mul_div_cancel 2 hk0, Nat.mul_mod_left 2 k]
          simp only [Bool.false_eq_true, ↓reduceIte]; ext <;> dsimp only <;> omega
      · by_cases hb0' : b = 0
        · refine ⟨⟨0, by unfold refBdryLen; simp; omega⟩, ?_⟩
          unfold bdryEis; dsimp only; simp [ha0, hb0']
        · refine ⟨⟨2 * k + (k - b.toNat), by unfold refBdryLen; simp; omega⟩, ?_⟩
          have hb : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by omega)
          have hlt : k - b.toNat < k := by omega
          have hdiv : (2 * k + (k - b.toNat)) / k = 2 := mul_add_div_right 2 _ k hk0 hlt
          have hmod : (2 * k + (k - b.toNat)) % k = k - b.toNat := mul_add_mod_right 2 _ k hlt
          unfold bdryEis; dsimp only; rw [hdiv, hmod]
          simp only [Bool.false_eq_true, ↓reduceIte]; ext <;> dsimp only <;> omega
    · unfold inRefVert at hvt h
      simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        Bool.and_eq_false_iff, decide_eq_false_iff_not] at hvt h
      have hbd : a + b = 0 ∨ a = k ∨ a + b = k ∨ a = 0 := by
        fin_cases d <;> simp [eAdd, unitVec, rotEis] at h <;> omega
      rcases hbd with hab0 | hak | habk | ha0
      · by_cases hlt : a < k
        · refine ⟨⟨a.toNat, by unfold refBdryLen; simp; omega⟩, ?_⟩
          have ha : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
          have hl : a.toNat < k := by omega
          unfold bdryEis; dsimp only; rw [Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl]
          simp only [↓reduceIte]; ext <;> dsimp only <;> omega
        · refine ⟨⟨k, by unfold refBdryLen; simp; omega⟩, ?_⟩
          unfold bdryEis; dsimp only; rw [Nat.div_self hk0, Nat.mod_self]
          simp only [↓reduceIte]; ext <;> dsimp only <;> omega
      · by_cases hlt : b < 0
        · refine ⟨⟨k + (b + k).toNat, by unfold refBdryLen; simp; omega⟩, ?_⟩
          have hbk : ((b + k).toNat : ℤ) = b + k := Int.toNat_of_nonneg (by omega)
          have hl : (b + k).toNat < k := by omega
          have hdiv : (k + (b + k).toNat) / k = 1 := by
            rw [show k + (b + k).toNat = 1 * k + (b + k).toNat by omega]; exact mul_add_div_right 1 _ k hk0 hl
          have hmod : (k + (b + k).toNat) % k = (b + k).toNat := by
            rw [show k + (b + k).toNat = 1 * k + (b + k).toNat by omega]; exact mul_add_mod_right 1 _ k hl
          unfold bdryEis; dsimp only; rw [hdiv, hmod]
          simp only [↓reduceIte]; ext <;> dsimp only <;> omega
        · refine ⟨⟨2 * k, by unfold refBdryLen; simp; omega⟩, ?_⟩
          unfold bdryEis; dsimp only; rw [Nat.mul_div_cancel 2 hk0, Nat.mul_mod_left 2 k]
          simp only [↓reduceIte]; ext <;> dsimp only <;> omega
      · by_cases hlt : b < k
        · refine ⟨⟨2 * k + b.toNat, by unfold refBdryLen; simp; omega⟩, ?_⟩
          have hb : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by omega)
          have hl : b.toNat < k := by omega
          have hdiv : (2 * k + b.toNat) / k = 2 := mul_add_div_right 2 _ k hk0 hl
          have hmod : (2 * k + b.toNat) % k = b.toNat := mul_add_mod_right 2 _ k hl
          unfold bdryEis; dsimp only; rw [hdiv, hmod]
          simp only [↓reduceIte]; ext <;> dsimp only <;> omega
        · refine ⟨⟨3 * k, by unfold refBdryLen; simp; omega⟩, ?_⟩
          unfold bdryEis; dsimp only; rw [Nat.mul_div_cancel 3 hk0, Nat.mul_mod_left 3 k]
          simp only [↓reduceIte]; ext <;> dsimp only <;> omega
      · by_cases hb0 : b = 0
        · refine ⟨⟨0, by unfold refBdryLen; simp; omega⟩, ?_⟩
          unfold bdryEis; dsimp only; simp [ha0, hb0]
        · refine ⟨⟨3 * k + (k - b.toNat), by unfold refBdryLen; simp; omega⟩, ?_⟩
          have hb : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by omega)
          have hl : k - b.toNat < k := by omega
          have hdiv : (3 * k + (k - b.toNat)) / k = 3 := mul_add_div_right 3 _ k hk0 hl
          have hmod : (3 * k + (k - b.toNat)) % k = k - b.toNat := mul_add_mod_right 3 _ k hl
          unfold bdryEis; dsimp only; rw [hdiv, hmod]
          simp only [↓reduceIte]; ext <;> dsimp only <;> omega

/-- Exact exterior fan structure at boundary vertex `bdryEis isRhom k i`:
starting from the reversed incoming boundary direction `dirInRev = bdryDir (prev i) + 3`,
rotating CCW by `s = 0, ..., 6 - refTIdx - 1` covers EVERY exterior dart at `bdryEis i`,
its strict intermediate rays (`0 < s < 6 - refTIdx`) point strictly outside `Ω_ref`,
and the remaining `refTIdx` sectors starting at `bdryDir i` lie inside `Ω_ref`. -/
lemma ext_sector_at_bdry (isRhom : Bool) {k : ℕ} (hk : 2 ≤ k) (i : Fin (refBdryLen isRhom k)) :
    let L := refBdryLen isRhom k
    let ip := (i.val + L - 1) % L
    let dStart : Fin 6 := bdryDir isRhom k ip + 3
    let t := refTIdx isRhom k i.val
    bdryDir isRhom k i.val = dStart + Fin.ofNat 6 (6 - t) ∧
    (∀ s < 6 - t, inRefFace isRhom k (bdryEis isRhom k i.val, dStart + Fin.ofNat 6 s) = false) ∧
    (∀ s, 0 < s → s < 6 - t →
      inRefVert isRhom k (eAdd (bdryEis isRhom k i.val) (unitVec (dStart + Fin.ofNat 6 s))) = false) ∧
    (∀ s < t, inRefFace isRhom k (bdryEis isRhom k i.val, bdryDir isRhom k i.val + Fin.ofNat 6 s) = true) := by
  dsimp only
  rcases i with ⟨iv, hi_lt⟩
  dsimp only
  have hk0 : 0 < k := by omega
  set L := refBdryLen isRhom k
  set ip := (iv + L - 1) % L
  set r := iv / k
  set j := iv % k
  have hj : j < k := Nat.mod_lt iv hk0
  have hdm : r * k + j = iv := by rw [Nat.mul_comm]; exact Nat.div_add_mod iv k
  have hip_div : ip / k = if j ≠ 0 then r else if r = 0 then (if isRhom then 4 else 3) - 1 else r - 1 := by
    dsimp only [ip, L, refBdryLen]
    set c := if isRhom then 4 else 3
    have hc : 1 ≤ c := by cases isRhom <;> simp [c]
    have hi_c : iv < c * k := hi_lt
    by_cases hj0 : j = 0
    · rw [if_neg (not_not.mpr hj0)]
      by_cases hr0 : r = 0
      · rw [if_pos hr0]
        have hi0 : iv = 0 := by nlinarith
        rw [hi0, zero_add]
        have hck : 1 ≤ c * k := Nat.mul_pos hc hk0
        have hlt : c * k - 1 < c * k := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have heq : c * k - 1 = (c - 1) * k + (k - 1) := by
          have h1 : (c - 1) * k = c * k - k := by simpa using Nat.sub_mul c 1 k
          have h2 : k ≤ c * k := Nat.le_mul_of_pos_left k hc
          omega
        rw [heq]; exact mul_add_div_right (c - 1) (k - 1) k hk0 (by omega)
      · rw [if_neg hr0]
        have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have h2 : k ≤ r * k := Nat.le_mul_of_pos_left k hr1
        have hi_pos : 0 < iv := by omega
        have hi_lt' : iv - 1 < c * k := by omega
        rw [show iv + c * k - 1 = (iv - 1) + c * k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt']
        have heq : iv - 1 = (r - 1) * k + (k - 1) := by
          have h1 : (r - 1) * k = r * k - k := by simpa using Nat.sub_mul r 1 k
          omega
        rw [heq]; exact mul_add_div_right (r - 1) (k - 1) k hk0 (by omega)
    · rw [if_pos hj0]
      have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
      have hi_pos : 0 < iv := by omega
      have hi_lt' : iv - 1 < c * k := by omega
      rw [show iv + c * k - 1 = (iv - 1) + c * k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt']
      have heq : iv - 1 = r * k + (j - 1) := by omega
      rw [heq]; exact mul_add_div_right r (j - 1) k hk0 (by omega)
  have hri : iv / k = r := rfl
  have hji : iv % k = j := rfl
  -- Case split on `isRhom`, side `r`, and `j = 0` vs `0 < j`:
  cases isRhom
  · have hL : L = 3 * k := by unfold L refBdryLen; simp
    have hi_3 : iv < 3 * k := hL ▸ hi_lt
    have hr : r < 3 := Nat.lt_of_mul_lt_mul_right (by omega : r * k < 3 * k)
    by_cases hj0 : j = 0
    · have ht : refTIdx false k iv = 1 := by unfold refTIdx; rw [hji, hj0]; simp
      rw [ht]
      have hip_d : ip / k = if r = 0 then 2 else r - 1 := by rw [hip_div]; simp [hj0]
      unfold bdryDir bdryEis; dsimp only; rw [hip_d, hri, hji, hj0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      match hre : r with
      | 0 | 1 | 2 =>
        refine ⟨by decide, fun s hs => ?_, fun s hs1 hs2 => ?_, fun s hs => ?_⟩
        · have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl <;>
            (unfold inRefFace; rw [stepNextF_one, stepNextF_two]; unfold inRefVert;
             simp [eAdd, unitVec, rotEis, Fin.val_add, Fin.ofNat]; try omega)
        · have : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
          rcases this with rfl | rfl | rfl | rfl <;>
            (unfold inRefVert; simp [eAdd, unitVec, rotEis, Fin.val_add, Fin.ofNat]; try omega)
        · have : s = 0 := by omega
          subst this; unfold inRefFace; rw [stepNextF_one, stepNextF_two]; unfold inRefVert
          simp [eAdd, unitVec, rotEis, Fin.val_add, Fin.ofNat]; try omega
      | _ + 3 => exact absurd hr (by omega)
    · have ht : refTIdx false k iv = 3 := by unfold refTIdx; rw [hji, if_pos hj0]
      rw [ht]
      have hip_d : ip / k = r := by rw [hip_div, if_pos hj0]
      unfold bdryDir bdryEis; dsimp only; rw [hip_d, hri, hji]
      simp only [Bool.false_eq_true, ↓reduceIte]
      match hre : r with
      | 0 | 1 | 2 =>
        refine ⟨by decide, fun s hs => ?_, fun s hs1 hs2 => ?_, fun s hs => ?_⟩
        · have : s = 0 ∨ s = 1 ∨ s = 2 := by omega
          rcases this with rfl | rfl | rfl <;>
            (unfold inRefFace; rw [stepNextF_one, stepNextF_two]; unfold inRefVert;
             simp [eAdd, unitVec, rotEis, Fin.val_add, Fin.ofNat]; try omega)
        · have : s = 1 ∨ s = 2 := by omega
          rcases this with rfl | rfl <;>
            (unfold inRefVert; simp [eAdd, unitVec, rotEis, Fin.val_add, Fin.ofNat]; try omega)
        · have : s = 0 ∨ s = 1 ∨ s = 2 := by omega
          rcases this with rfl | rfl | rfl <;>
            (unfold inRefFace; rw [stepNextF_one, stepNextF_two]; unfold inRefVert;
             simp [eAdd, unitVec, rotEis, Fin.val_add, Fin.ofNat]; try omega)
      | _ + 3 => exact absurd hr (by omega)
  · have hL : L = 4 * k := by unfold L refBdryLen; simp
    have hi_4 : iv < 4 * k := hL ▸ hi_lt
    have hr : r < 4 := Nat.lt_of_mul_lt_mul_right (by omega : r * k < 4 * k)
    by_cases hj0 : j = 0
    · have hip_d : ip / k = if r = 0 then 3 else r - 1 := by rw [hip_div]; simp [hj0]
      unfold refTIdx bdryDir bdryEis; dsimp only; rw [hip_d, hri, hji, hj0]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, Bool.true_and]
      match hre : r with
      | 0 | 2 =>
        simp only [decide_true, Bool.true_or, Bool.or_true, ↓reduceIte]
        refine ⟨by decide, fun s hs => ?_, fun s hs1 hs2 => ?_, fun s hs => ?_⟩
        · have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;>
            (unfold inRefFace; rw [stepNextF_one, stepNextF_two]; unfold inRefVert;
             simp [eAdd, unitVec, rotEis, Fin.val_add, Fin.ofNat]; try omega)
        · have : s = 1 ∨ s = 2 ∨ s = 3 := by omega
          rcases this with rfl | rfl | rfl <;>
            (unfold inRefVert; simp [eAdd, unitVec, rotEis, Fin.val_add, Fin.ofNat]; try omega)
        · have : s = 0 ∨ s = 1 := by omega
          rcases this with rfl | rfl <;>
            (unfold inRefFace; rw [stepNextF_one, stepNextF_two]; unfold inRefVert;
             simp [eAdd, unitVec, rotEis, Fin.val_add, Fin.ofNat]; try omega)
      | 1 | 3 =>
        simp only [Nat.reduceEqDiff, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by decide, fun s hs => ?_, fun s hs1 hs2 => ?_, fun s hs => ?_⟩
        · have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl <;>
            (unfold inRefFace; rw [stepNextF_one, stepNextF_two]; unfold inRefVert;
             simp [eAdd, unitVec, rotEis, Fin.val_add, Fin.ofNat]; try omega)
        · have : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
          rcases this with rfl | rfl | rfl | rfl <;>
            (unfold inRefVert; simp [eAdd, unitVec, rotEis, Fin.val_add, Fin.ofNat]; try omega)
        · have : s = 0 := by omega
          subst this; unfold inRefFace; rw [stepNextF_one, stepNextF_two]; unfold inRefVert
          simp [eAdd, unitVec, rotEis, Fin.val_add, Fin.ofNat]; try omega
      | _ + 4 => exact absurd hr (by omega)
    · have ht : refTIdx true k iv = 3 := by unfold refTIdx; rw [hji, if_pos hj0]
      rw [ht]
      have hip_d : ip / k = r := by rw [hip_div, if_pos hj0]
      unfold bdryDir bdryEis; dsimp only; rw [hip_d, hri, hji]
      simp only [↓reduceIte]
      match hre : r with
      | 0 | 1 | 2 | 3 =>
        refine ⟨by decide, fun s hs => ?_, fun s hs1 hs2 => ?_, fun s hs => ?_⟩
        · have : s = 0 ∨ s = 1 ∨ s = 2 := by omega
          rcases this with rfl | rfl | rfl <;>
            (unfold inRefFace; rw [stepNextF_one, stepNextF_two]; unfold inRefVert;
             simp [eAdd, unitVec, rotEis, Fin.val_add, Fin.ofNat]; try omega)
        · have : s = 1 ∨ s = 2 := by omega
          rcases this with rfl | rfl <;>
            (unfold inRefVert; simp [eAdd, unitVec, rotEis, Fin.val_add, Fin.ofNat]; try omega)
        · have : s = 0 ∨ s = 1 ∨ s = 2 := by omega
          rcases this with rfl | rfl | rfl <;>
            (unfold inRefFace; rw [stepNextF_one, stepNextF_two]; unfold inRefVert;
             simp [eAdd, unitVec, rotEis, Fin.val_add, Fin.ofNat]; try omega)
      | _ + 4 => exact absurd hr (by omega)

/-! ### Part 2: Enclosing Eisenstein triangle `BigTri(M)` (side `R = 3M`) and exact counts -/

/-- Enclosing equilateral triangle `BigTri(M) = {(a, b) | -M ≤ a ∧ -M ≤ b ∧ a + b ≤ M}`
of side length `R = 3M`. -/
def inBigTri (M : ℕ) (p : Eis) : Bool :=
  decide (-(M : ℤ) ≤ p.1) && decide (-(M : ℤ) ≤ p.2) && decide (p.1 + p.2 ≤ (M : ℤ))

/-- Face membership of a CCW lattice dart `fr` in `BigTri(M)`. -/
def inBigTriFace (M : ℕ) (fr : DevFrame) : Bool :=
  inBigTri M fr.1 &&
  inBigTri M (stepNextF fr).1 &&
  inBigTri M (stepNextF (stepNextF fr)).1

lemma inBigTriFace_stepNextF (M : ℕ) (fr : DevFrame) :
    inBigTriFace M (stepNextF fr) = inBigTriFace M fr := by
  unfold inBigTriFace; rw [stepNextF_cube]
  cases inBigTri M fr.1 <;> cases inBigTri M (stepNextF fr).1 <;>
    cases inBigTri M (stepNextF (stepNextF fr)).1 <;> rfl

/-- Translation by `(M, M)` maps `BigTri(M)` identically onto the standard triangle `Ω_ref(false, 3M)`. -/
lemma inBigTri_iff_shift (M : ℕ) (p : Eis) :
    inBigTri M p = inRefVert false (3 * M) (p.1 + M, p.2 + M) := by
  unfold inBigTri inRefVert
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h1 : decide (-(M : ℤ) ≤ p.1) = decide (0 ≤ p.1 + (M : ℤ)) := by
    apply decide_eq_decide.mpr; omega
  have h2 : decide (-(M : ℤ) ≤ p.2) = decide (0 ≤ p.2 + (M : ℤ)) := by
    apply decide_eq_decide.mpr; omega
  have h3 : decide (p.1 + p.2 ≤ (M : ℤ)) = decide (p.1 + (M : ℤ) + (p.2 + (M : ℤ)) ≤ ((3 * M : ℕ) : ℤ)) := by
    apply decide_eq_decide.mpr; push_cast; omega
  rw [h1, h2, h3]

lemma inBigTriFace_iff_shift (M : ℕ) (fr : DevFrame) :
    inBigTriFace M fr = inRefFace false (3 * M) ((fr.1.1 + M, fr.1.2 + M), fr.2) := by
  unfold inBigTriFace inRefFace
  rw [stepNextF_one, stepNextF_two, stepNextF_one, stepNextF_two,
      inBigTri_iff_shift, inBigTri_iff_shift, inBigTri_iff_shift]
  have h1 : ∀ d : Fin 6,
      ((eAdd fr.1 (unitVec d)).1 + (M : ℤ), (eAdd fr.1 (unitVec d)).2 + (M : ℤ)) =
      eAdd (fr.1.1 + (M : ℤ), fr.1.2 + (M : ℤ)) (unitVec d) := fun d => by
    ext <;> simp [eAdd] <;> ring
  rw [h1 fr.2, h1 (fr.2 + 1)]

/-- Every `Ω_ref(isRhom, k)` vertex lies strictly inside `BigTri(M)` with margin `≥ 2` when `M ≥ k + 2`. -/
lemma inRefVert_imp_bigTri_margin (isRhom : Bool) {k M : ℕ} (hM : k + 2 ≤ M) {p : Eis}
    (hp : inRefVert isRhom k p = true) :
    -(M : ℤ) + 2 ≤ p.1 ∧ -(M : ℤ) + 2 ≤ p.2 ∧ p.1 + p.2 ≤ (M : ℤ) - 2 := by
  unfold inRefVert at hp
  cases isRhom
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hp; omega
  · simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hp; omega

/-- Finite vertex set of `Ω_ref(isRhom, k)`. -/
def refVertsFinset (isRhom : Bool) (k : ℕ) : Finset Eis :=
  ((Finset.Icc (-(k : ℤ)) (k : ℤ)) ×ˢ (Finset.Icc (-(k : ℤ)) (k : ℤ))).filter (fun p => inRefVert isRhom k p)

lemma mem_refVertsFinset (isRhom : Bool) (k : ℕ) (p : Eis) :
    p ∈ refVertsFinset isRhom k ↔ inRefVert isRhom k p = true := by
  unfold refVertsFinset
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
  intro hp; unfold inRefVert at hp
  cases isRhom
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hp; omega
  · simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hp; omega

lemma refVertsFinset_card (isRhom : Bool) (k : ℕ) :
    (refVertsFinset isRhom k).card = if isRhom then (k + 1) ^ 2 else Tnum k := by
  cases isRhom
  · simp only [Bool.false_eq_true, ↓reduceIte]
    -- Bijection with `Σ a : Fin (k + 1), Fin (k + 1 - a.val)`:
    have hbij : refVertsFinset false k =
        (Finset.range (k + 1)).biUnion (fun a => (Finset.range (k + 1 - a)).image (fun b : ℕ => ((a : ℤ), (b : ℤ)))) := by
      ext ⟨x, y⟩
      rw [mem_refVertsFinset]
      simp only [inRefVert, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · intro ⟨⟨hx, hy⟩, hxy⟩
        exact ⟨x.toNat, by omega, y.toNat, by omega, Prod.ext (Int.toNat_of_nonneg hx) (Int.toNat_of_nonneg hy)⟩
      · rintro ⟨a, ha, b, hb, h⟩
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩; omega
    rw [hbij, Finset.card_biUnion]
    · have hterm : ∀ a ∈ Finset.range (k + 1),
          ((Finset.range (k + 1 - a)).image (fun b : ℕ => ((a : ℤ), (b : ℤ)))).card = k + 1 - a := fun a _ => by
        rw [Finset.card_image_of_injective _ (fun b1 b2 h => by
          have := congrArg Prod.snd h; dsimp only at this; exact_mod_cast this), Finset.card_range]
      rw [Finset.sum_congr rfl hterm]
      -- `∑ a ∈ range (k+1), (k + 1 - a) = ∑ j ∈ range (k+1), (j + 1) = (k+1)*(k+2)/2 = Tnum k`:
      have hrev : ∑ a ∈ Finset.range (k + 1), (k + 1 - a) = ∑ a ∈ Finset.range (k + 1), (a + 1) := by
        rw [← Finset.sum_range_reflect (fun a => a + 1) (k + 1)]
        refine Finset.sum_congr rfl fun a ha => by rw [Finset.mem_range] at ha; omega
      rw [hrev]
      clear hbij hterm hrev
      induction k with
      | zero => decide
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        unfold Tnum
        have h1 : (n + 1) * (n + 2) % 2 = 0 := by
          rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · rw [show (m + m + 1) * (m + m + 2) = 2 * ((2 * m + 1) * (m + 1)) by ring]; omega
          · rw [show (2 * m + 1 + 1) * (2 * m + 1 + 2) = 2 * ((m + 1) * (2 * m + 3)) by ring]; omega
        have h2 : (n + 1 + 1) * (n + 1 + 2) % 2 = 0 := by
          rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · rw [show (m + m + 1 + 1) * (m + m + 1 + 2) = 2 * ((m + 1) * (2 * m + 3)) by ring]; omega
          · rw [show (2 * m + 1 + 1 + 1) * (2 * m + 1 + 1 + 2) = 2 * ((2 * m + 3) * (m + 2)) by ring]; omega
        have hsum : (n + 1) * (n + 2) + 2 * (n + 1 + 1) = (n + 1 + 1) * (n + 1 + 2) := by ring
        omega
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, h⟩
      have := congrArg Prod.fst h; dsimp only at this; exact hab (by exact_mod_cast this.symm)
  · simp only [↓reduceIte]
    have hbij : refVertsFinset true k =
        ((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).image
          (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ) - (p.1 : ℤ))) := by
      ext ⟨x, y⟩
      rw [mem_refVertsFinset]
      simp only [inRefVert, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        Finset.mem_image, Finset.mem_product, Finset.mem_range]
      constructor
      · intro ⟨⟨⟨hx0, hxk⟩, hs0⟩, hsk⟩
        refine ⟨(x.toNat, (x + y).toNat), ⟨by omega, by omega⟩, ?_⟩
        ext <;> dsimp only
        · exact Int.toNat_of_nonneg hx0
        · rw [Int.toNat_of_nonneg hs0, Int.toNat_of_nonneg hx0]; ring
      · rintro ⟨⟨a, s⟩, ⟨ha, hs⟩, h⟩
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩; omega
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_product, Finset.card_range, sq]
    · rintro ⟨a1, s1⟩ ⟨a2, s2⟩ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      have ha : a1 = a2 := by exact_mod_cast h1
      subst ha
      have hs : s1 = s2 := by omega
      rw [hs]

/-- Finite dart set of `Ω_ref(isRhom, k)`. -/
def refDartsFinset (isRhom : Bool) (k : ℕ) : Finset DevFrame :=
  ((refVertsFinset isRhom k) ×ˢ (Finset.univ : Finset (Fin 6))).filter (fun fr => inRefFace isRhom k fr)

lemma mem_refDartsFinset (isRhom : Bool) (k : ℕ) (fr : DevFrame) :
    fr ∈ refDartsFinset isRhom k ↔ inRefFace isRhom k fr = true := by
  unfold refDartsFinset
  simp only [Finset.mem_filter, Finset.mem_product, mem_refVertsFinset, Finset.mem_univ, and_true,
    and_iff_right_iff_imp]
  intro h; unfold inRefFace at h; simp only [Bool.and_eq_true] at h; exact h.1.1

/-- Count of reference darts: `3 * (2k²)` for rhombus, `3 * k²` for triangle. -/
lemma refDartsFinset_card (isRhom : Bool) (k : ℕ) :
    (refDartsFinset isRhom k).card = 3 * (if isRhom then 2 * k ^ 2 else k ^ 2) := by
  -- Every triangle has exactly ONE dart with `dir = 0` (upward) or `dir = 1` (downward):
  -- Wait: a CCW lattice triangle has directions `{0, 2, 4}` (upward) OR `{1, 3, 5}` (downward)!
  -- So `refDartsFinset = D0 ∪ D2 ∪ D4 ∪ D1 ∪ D3 ∪ D5`, with `stepNextF` bijecting `D0 → D2 → D4` and `D1 → D3 → D5`!
  let Ddir (d : Fin 6) : Finset DevFrame := (refDartsFinset isRhom k).filter (fun fr => fr.2 = d)
  have hpart : (refDartsFinset isRhom k).card = ∑ d : Fin 6, (Ddir d).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext fr; simp [Ddir]
    · intro d1 _ d2 _ hne; change Disjoint (Ddir d1) (Ddir d2); rw [Finset.disjoint_left]; intro fr h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hstep_card : ∀ d : Fin 6, (Ddir (d + 2)).card = (Ddir d).card := fun d => by
    refine Finset.card_bij (fun fr _ => stepNextF (stepNextF fr)) ?_ ?_ ?_
    · intro fr hfr
      rcases Finset.mem_filter.mp hfr with ⟨hm, hd⟩
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [mem_refDartsFinset, inRefFace_stepNextF, inRefFace_stepNextF]; exact (mem_refDartsFinset _ _ _).mp hm
      · unfold stepNextF; dsimp only; rw [hd]; fin_cases d <;> rfl
    · intro x _ y _ h
      have := congrArg stepNextF h; rwa [stepNextF_cube, stepNextF_cube] at this
    · intro fr hfr
      rcases Finset.mem_filter.mp hfr with ⟨hm, hd⟩
      refine ⟨stepNextF fr, Finset.mem_filter.mpr ⟨?_, ?_⟩, stepNextF_cube fr⟩
      · rw [mem_refDartsFinset, inRefFace_stepNextF]; exact (mem_refDartsFinset _ _ _).mp hm
      · unfold stepNextF; dsimp only; rw [hd]
  rw [hpart, Fin.sum_univ_six]
  have h20 : (Ddir 2).card = (Ddir 0).card := hstep_card 0
  have h40 : (Ddir 4).card = (Ddir 0).card := (hstep_card 2).trans h20
  have h31 : (Ddir 3).card = (Ddir 1).card := hstep_card 1
  have h51 : (Ddir 5).card = (Ddir 1).card := (hstep_card 3).trans h31
  rw [h20, h40, h31, h51]
  -- Count `Ddir 0` (upward triangles) and `Ddir 1` (downward triangles):
  cases isRhom
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hD0 : (Ddir 0).card = if k = 0 then 0 else Tnum (k - 1) := by
      cases k with
      | zero =>
        simp only [↓reduceIte, Finset.card_eq_zero]
        ext ⟨⟨a, b⟩, d⟩
        simp only [Ddir, Finset.mem_filter, mem_refDartsFinset, inRefFace, stepNextF_one, stepNextF_two,
          inRefVert, Finset.notMem_empty, iff_false, not_and]
        intro h1 hd; subst hd; simp [eAdd, unitVec, rotEis] at h1; omega
      | succ n =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hcard_n : Tnum n = (refVertsFinset false n).card := by rw [refVertsFinset_card false n]; simp
        rw [hcard_n]
        refine Finset.card_bij (fun fr _ => fr.1) ?_ ?_ ?_
        · intro ⟨⟨a, b⟩, d⟩ hfr
          rcases Finset.mem_filter.mp hfr with ⟨hm, rfl⟩
          rw [mem_refDartsFinset, inRefFace, stepNextF_one, stepNextF_two] at hm
          rw [mem_refVertsFinset]; unfold inRefVert at hm ⊢
          simp [eAdd, unitVec, rotEis, Nat.cast_add, Nat.cast_one] at hm ⊢; omega
        · intro ⟨p1, d1⟩ h1 ⟨p2, d2⟩ h2 hp
          dsimp only at hp
          exact Prod.ext hp ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
        · intro ⟨a, b⟩ hp
          rw [mem_refVertsFinset] at hp; unfold inRefVert at hp
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hp
          refine ⟨((a, b), 0), Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
          rw [mem_refDartsFinset, inRefFace, stepNextF_one, stepNextF_two]; unfold inRefVert
          simp [eAdd, unitVec, rotEis, Nat.cast_add, Nat.cast_one]; omega
    have hD1 : (Ddir 1).card = if k ≤ 1 then 0 else Tnum (k - 2) := by
      cases k with
      | zero =>
        simp only [Nat.zero_le, ↓reduceIte, Finset.card_eq_zero]
        ext ⟨⟨a, b⟩, d⟩
        simp only [Ddir, Finset.mem_filter, mem_refDartsFinset, inRefFace, stepNextF_one, stepNextF_two,
          inRefVert, Finset.notMem_empty, iff_false, not_and]
        intro h1 hd; subst hd; simp [eAdd, unitVec, rotEis] at h1; omega
      | succ n =>
        cases n with
        | zero =>
          simp only [le_refl, ↓reduceIte, Finset.card_eq_zero]
          ext ⟨⟨a, b⟩, d⟩
          simp only [Ddir, Finset.mem_filter, mem_refDartsFinset, inRefFace, stepNextF_one,
            inRefVert, Finset.notMem_empty, iff_false, not_and]
          intro h1 hd; subst hd; simp [stepNextF, eAdd, unitVec, rotEis] at h1; omega
        | succ m =>
          have hnotle : ¬ m + 1 + 1 ≤ 1 := by omega
          rw [if_neg hnotle, show m + 1 + 1 - 2 = m by omega]
          have hcard_m : Tnum m = (refVertsFinset false m).card := by rw [refVertsFinset_card false m]; simp
          rw [hcard_m]
          refine Finset.card_bij (fun fr _ => (fr.1.1 - 1, fr.1.2)) ?_ ?_ ?_
          · intro ⟨⟨a, b⟩, d⟩ hfr
            rcases Finset.mem_filter.mp hfr with ⟨hm, rfl⟩
            rw [mem_refDartsFinset, inRefFace, stepNextF_one, stepNextF_two] at hm
            rw [mem_refVertsFinset]; unfold inRefVert at hm ⊢
            simp [eAdd, unitVec, rotEis, Nat.cast_add, Nat.cast_one] at hm ⊢; omega
          · intro ⟨⟨a1, b1⟩, d1⟩ h1 ⟨⟨a2, b2⟩, d2⟩ h2 hp
            rcases Prod.mk.inj hp with ⟨ha, hb⟩
            exact Prod.ext (Prod.ext (by omega) hb)
              ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
          · intro ⟨a, b⟩ hp
            rw [mem_refVertsFinset] at hp; unfold inRefVert at hp
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hp
            refine ⟨((a + 1, b), 1), Finset.mem_filter.mpr ⟨?_, rfl⟩, by ext <;> simp⟩
            rw [mem_refDartsFinset, inRefFace, stepNextF_one, stepNextF_two]; unfold inRefVert
            simp [eAdd, unitVec, rotEis, Nat.cast_add, Nat.cast_one]; omega
    rw [hD0, hD1]
    rcases k with _ | _ | m
    · decide
    · decide
    · rw [if_neg (by omega), if_neg (by omega), show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 + 1 - 2 = m by omega]
      unfold Tnum
      have h1 : (m + 2) * (m + 3) % 2 = 0 := by
        rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · have : (t + t + 2) * (t + t + 3) = 2 * ((t + 1) * (2 * t + 3)) := by ring
          omega
        · have : (2 * t + 1 + 2) * (2 * t + 1 + 3) = 2 * ((2 * t + 3) * (t + 2)) := by ring
          omega
      have h2 : (m + 1) * (m + 2) % 2 = 0 := by
        rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · have : (t + t + 1) * (t + t + 2) = 2 * ((2 * t + 1) * (t + 1)) := by ring
          omega
        · have : (2 * t + 1 + 1) * (2 * t + 1 + 2) = 2 * ((t + 1) * (2 * t + 3)) := by ring
          omega
      have hsq : (m + 2) ^ 2 = (m + 2) * (m + 3) / 2 + (m + 1) * (m + 2) / 2 := by
        have hsum : (m + 2) * (m + 3) + (m + 1) * (m + 2) = 2 * (m + 2) ^ 2 := by ring
        omega
      have heq1 : m + 1 + 1 = m + 2 := by omega
      have heq2 : m + 1 + 2 = m + 3 := by omega
      rw [heq1, heq2]; omega
  · simp only [↓reduceIte]
    have hD0 : (Ddir 0).card = k ^ 2 := by
      cases k with
      | zero =>
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.card_eq_zero]
        ext ⟨⟨a, b⟩, d⟩
        simp only [Ddir, Finset.mem_filter, mem_refDartsFinset, inRefFace, stepNextF_one, stepNextF_two,
          inRefVert, Finset.notMem_empty, iff_false, not_and]
        intro h1 hd; subst hd; simp [eAdd, unitVec, rotEis] at h1; omega
      | succ n =>
        have h0 : (n + 1) ^ 2 = (refVertsFinset true n).card := by rw [refVertsFinset_card true n]; simp
        rw [h0]
        refine Finset.card_bij (fun fr _ => fr.1) ?_ ?_ ?_
        · intro ⟨⟨a, b⟩, d⟩ hfr
          rcases Finset.mem_filter.mp hfr with ⟨hm, rfl⟩
          rw [mem_refDartsFinset, inRefFace, stepNextF_one, stepNextF_two] at hm
          rw [mem_refVertsFinset]; unfold inRefVert at hm ⊢
          simp [eAdd, unitVec, rotEis, Nat.cast_add, Nat.cast_one] at hm ⊢; omega
        · intro ⟨p1, d1⟩ h1 ⟨p2, d2⟩ h2 hp
          exact Prod.ext hp ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
        · intro ⟨a, b⟩ hp
          rw [mem_refVertsFinset] at hp; unfold inRefVert at hp
          simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hp
          refine ⟨((a, b), 0), Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
          rw [mem_refDartsFinset, inRefFace, stepNextF_one, stepNextF_two]; unfold inRefVert
          simp [eAdd, unitVec, rotEis, Nat.cast_add, Nat.cast_one]; omega
    have hD1 : (Ddir 1).card = k ^ 2 := by
      cases k with
      | zero =>
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.card_eq_zero]
        ext ⟨⟨a, b⟩, d⟩
        simp only [Ddir, Finset.mem_filter, mem_refDartsFinset, inRefFace, stepNextF_one,
          inRefVert, Finset.notMem_empty, iff_false, not_and]
        intro h1 hd; subst hd; simp [stepNextF, eAdd, unitVec, rotEis] at h1; omega
      | succ n =>
        have h0 : (n + 1) ^ 2 = (refVertsFinset true n).card := by rw [refVertsFinset_card true n]; simp
        rw [h0]
        refine Finset.card_bij (fun fr _ => (fr.1.1 - 1, fr.1.2 + 1)) ?_ ?_ ?_
        · intro ⟨⟨a, b⟩, d⟩ hfr
          rcases Finset.mem_filter.mp hfr with ⟨hm, rfl⟩
          rw [mem_refDartsFinset, inRefFace, stepNextF_one, stepNextF_two] at hm
          rw [mem_refVertsFinset]; unfold inRefVert at hm ⊢
          simp [eAdd, unitVec, rotEis, Nat.cast_add, Nat.cast_one] at hm ⊢; omega
        · intro ⟨⟨a1, b1⟩, d1⟩ h1 ⟨⟨a2, b2⟩, d2⟩ h2 hp
          rcases Prod.mk.inj hp with ⟨ha, hb⟩
          exact Prod.ext (Prod.ext (by omega) (by omega))
            ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
        · intro ⟨a, b⟩ hp
          rw [mem_refVertsFinset] at hp; unfold inRefVert at hp
          simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hp
          refine ⟨((a + 1, b - 1), 1), Finset.mem_filter.mpr ⟨?_, rfl⟩, by ext <;> simp⟩
          rw [mem_refDartsFinset, inRefFace, stepNextF_one, stepNextF_two]; unfold inRefVert
          simp [eAdd, unitVec, rotEis, Nat.cast_add, Nat.cast_one]; omega
    omega

/-- Finite vertex and dart sets of `BigTri(M)` (side `R = 3M`). -/
def bigTriVerts (M : ℕ) : Finset Eis :=
  (refVertsFinset false (3 * M)).image (fun p => (p.1 - (M : ℤ), p.2 - (M : ℤ)))

def bigTriDarts (M : ℕ) : Finset DevFrame :=
  (refDartsFinset false (3 * M)).image (fun fr => ((fr.1.1 - (M : ℤ), fr.1.2 - (M : ℤ)), fr.2))

lemma mem_bigTriVerts (M : ℕ) (p : Eis) :
    p ∈ bigTriVerts M ↔ inBigTri M p = true := by
  unfold bigTriVerts
  rw [Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [inBigTri_iff_shift]; simp only [sub_add_cancel]
    exact (mem_refVertsFinset false (3 * M) q).mp hq
  · intro hp
    rw [inBigTri_iff_shift] at hp
    exact ⟨(p.1 + M, p.2 + M), (mem_refVertsFinset false (3 * M) _).mpr hp, by ext <;> simp⟩

lemma mem_bigTriDarts (M : ℕ) (fr : DevFrame) :
    fr ∈ bigTriDarts M ↔ inBigTriFace M fr = true := by
  unfold bigTriDarts
  rw [Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [inBigTriFace_iff_shift]; simp only [sub_add_cancel]
    exact (mem_refDartsFinset false (3 * M) q).mp hq
  · intro hp
    rw [inBigTriFace_iff_shift] at hp
    exact ⟨((fr.1.1 + M, fr.1.2 + M), fr.2), (mem_refDartsFinset false (3 * M) _).mpr hp, by ext <;> simp⟩

lemma bigTriVerts_card (M : ℕ) : (bigTriVerts M).card = Tnum (3 * M) := by
  unfold bigTriVerts
  rw [Finset.card_image_of_injective _ (fun p1 p2 h => by
    rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext (by omega) (by omega)),
    refVertsFinset_card false (3 * M)]; simp

lemma bigTriDarts_card (M : ℕ) : (bigTriDarts M).card = 3 * (3 * M) ^ 2 := by
  unfold bigTriDarts
  rw [Finset.card_image_of_injective _ (fun f1 f2 h => by
    rcases Prod.mk.inj h with ⟨hp, hd⟩
    rcases Prod.mk.inj hp with ⟨h1, h2⟩
    exact Prod.ext (Prod.ext (by omega) (by omega)) hd),
    refDartsFinset_card false (3 * M)]; simp

lemma bigTriBdry_iff {M : ℕ} (hM : 1 ≤ M) (fr : DevFrame) :
    (fr ∈ bigTriDarts M ∧ stepTwin fr ∉ bigTriDarts M) ↔
      ∃ i : Fin (3 * (3 * M)),
        fr = (let p := bdryEis false (3 * M) i.val
              ((p.1 - (M : ℤ), p.2 - (M : ℤ)), bdryDir false (3 * M) i.val)) := by
  rw [mem_bigTriDarts, mem_bigTriDarts, Bool.not_eq_true, inBigTriFace_iff_shift, inBigTriFace_iff_shift]
  have htw : (((stepTwin fr).1.1 + (M : ℤ), (stepTwin fr).1.2 + (M : ℤ)), (stepTwin fr).2) =
      stepTwin ((fr.1.1 + (M : ℤ), fr.1.2 + (M : ℤ)), fr.2) := by
    unfold stepTwin; ext <;> simp [eAdd] <;> ring
  rw [htw, inRefFace_bdry_iff false (by omega : 1 ≤ 3 * M)]
  constructor
  · rintro ⟨i, hi⟩
    have hi' : i.val < 3 * (3 * M) := by have := i.isLt; unfold refBdryLen at this; simpa using this
    refine ⟨⟨i.val, hi'⟩, ?_⟩
    rcases Prod.mk.inj hi with ⟨hp, hd⟩
    have h1 := congrArg Prod.fst hp
    have h2 := congrArg Prod.snd hp
    exact Prod.ext (Prod.ext (by dsimp only at h1 ⊢; omega) (by dsimp only at h2 ⊢; omega)) hd
  · rintro ⟨i, hi⟩
    have hi' : i.val < refBdryLen false (3 * M) := by unfold refBdryLen; simpa using i.isLt
    refine ⟨⟨i.val, hi'⟩, ?_⟩
    rw [hi]; ext <;> simp

/-- Boundary darts of `BigTri(M)` have exact shoelace sum `(3M)²` and zero `unitVec` sum. -/
lemma bigTriBdry_shoelace_and_vec {M : ℕ} (hM : 1 ≤ M) :
    let B := (bigTriDarts M).filter (fun fr => stepTwin fr ∉ bigTriDarts M)
    B.card = 3 * (3 * M) ∧
    (∑ fr ∈ B, dartShoelace fr = ((3 * M : ℕ) ^ 2 : ℤ)) ∧
    (∑ fr ∈ B, unitVec fr.2 = (0, 0)) := by
  dsimp only
  set B := (bigTriDarts M).filter (fun fr => stepTwin fr ∉ bigTriDarts M)
  have hB_img : B = Finset.univ.image (fun i : Fin (3 * (3 * M)) =>
      let p := bdryEis false (3 * M) i.val
      ((p.1 - (M : ℤ), p.2 - (M : ℤ)), bdryDir false (3 * M) i.val)) := by
    ext fr; simp only [B, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact (bigTriBdry_iff hM fr).trans (exists_congr fun _ => eq_comm)
  have hinj : Function.Injective (fun i : Fin (3 * (3 * M)) =>
      let p := bdryEis false (3 * M) i.val
      ((p.1 - (M : ℤ), p.2 - (M : ℤ)), bdryDir false (3 * M) i.val)) := by
    intro i j h
    rcases Prod.mk.inj h with ⟨hp, _⟩
    rcases Prod.mk.inj hp with ⟨h1, h2⟩
    have heq : bdryEis false (3 * M) i.val = bdryEis false (3 * M) j.val := Prod.ext (by omega) (by omega)
    exact Fin.ext (bdryEis_inj false (by omega) (by unfold refBdryLen; simp)
      (by unfold refBdryLen; simp) heq)
  have hcard : B.card = 3 * (3 * M) := by
    rw [hB_img, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hgreen := discrete_greens_theorem stepTwin stepNextF stepTwin_invol stepNextF_cube
    (fun ⟨_, d⟩ h => by have := congrArg Prod.snd h; unfold stepNextF at this; dsimp only at this; fin_cases d <;> simp at this)
    (fun ⟨_, d⟩ h => by have := congrArg Prod.snd h; unfold stepNextF at this; dsimp only at this; fin_cases d <;> simp at this)
    (bigTriDarts M)
    (fun fr hfr => by rw [mem_bigTriDarts, inBigTriFace_stepNextF]; exact (mem_bigTriDarts M fr).mp hfr)
    id (fun _ _ => rfl) (fun _ _ _ => rfl)
  have hsh : ∑ fr ∈ B, dartShoelace fr = ((3 * M : ℕ) ^ 2 : ℤ) := by
    have hD := bigTriDarts_card M
    dsimp only [id] at hgreen
    change 3 * ∑ fr ∈ B, dartShoelace fr = ((bigTriDarts M).card : ℤ) at hgreen
    rw [hD] at hgreen; push_cast at hgreen ⊢; linarith
  have hvec : ∑ fr ∈ B, unitVec fr.2 = (0, 0) := by
    rw [hB_img, Finset.sum_image (fun a _ b _ h => hinj h)]
    set R := 3 * M
    have hR0 : 0 < R := by omega
    let e : Fin 3 × Fin R ≃ Fin (3 * R) :=
      { toFun := fun p => ⟨p.1.val * R + p.2.val, by have := p.1.isLt; have := p.2.isLt; nlinarith⟩
        invFun := fun i => (⟨i.val / R, Nat.div_lt_of_lt_mul (by have := i.isLt; omega)⟩,
                            ⟨i.val % R, Nat.mod_lt i.val hR0⟩)
        left_inv := fun ⟨r, j⟩ => by ext; exact mul_add_div_right r.val j.val R hR0 j.isLt; exact mul_add_mod_right r.val j.val R j.isLt
        right_inv := fun i => by ext; dsimp only; have := Nat.div_add_mod i.val R; linarith }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hdir : ∀ (r : Fin 3) (j : Fin R), bdryDir false R (r.val * R + j.val) =
        match r.val with | 0 => 0 | 1 => 2 | _ => 4 := fun r j => by
      unfold bdryDir; dsimp only; rw [mul_add_div_right r.val j.val R hR0 j.isLt]; rfl
    simp only [e, Equiv.coe_fn_mk]
    have hcongr : ∀ r : Fin 3,
        ∑ j : Fin R, unitVec (bdryDir false R (r.val * R + j.val)) =
          R • unitVec (match r.val with | 0 => 0 | 1 => 2 | _ => 4) := fun r => by
      rw [Finset.sum_congr rfl fun j _ => congrArg unitVec (hdir r j), Finset.sum_const,
          Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl fun r _ => hcongr r, Fin.sum_univ_three]
    ext <;> simp [unitVec, rotEis] <;> ring
  exact ⟨hcard, hsh, hvec⟩

end Conjectures.ArxivProblems.TriangularMinusOneAux
