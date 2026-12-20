import Conjectures.Cuts.Refuteb9d3712d1fb0e6fc56af0e00.Oscillation
import Conjectures.Cuts.Refuteb9d3712d1fb0e6fc56af0e00.Kronecker

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Moore's coloring `c : Ω → Ω → ℕ` from oscillation and uniform Kronecker.
-/

open Set Order

namespace Refute336HL

open OmegaOne

noncomputable section

/-- The fixed `ℤ`-linearly independent family `Ω → UnitAddCircle`. -/
def zMoore : Ω → UnitAddCircle := exists_linearIndependent_omegaOne.choose

theorem hzMoore : LinearIndependent ℤ zMoore := exists_linearIndependent_omegaOne.choose_spec

/-- The oscillation function `osc coherentSeq lowerTrace`. -/
def oscMoore : Ω → Ω → ℕ := osc coherentSeq lowerTrace

/-- Open arcs in `UnitAddCircle` indexed by `ℕ`, pairwise disjoint and nonempty. -/
def openArc (n : ℕ) : Set UnitAddCircle :=
  ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (1 - (1 / 2 : ℝ) ^ n) (1 - (1 / 2 : ℝ) ^ (n + 1))

theorem isOpen_openArc (n : ℕ) : IsOpen (openArc n) :=
  (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo)

theorem nonempty_openArc (n : ℕ) : (openArc n).Nonempty := by
  have hlt : (1 - (1 / 2 : ℝ) ^ n) < (1 - (1 / 2 : ℝ) ^ (n + 1)) := by
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    rw [pow_succ]
    linarith
  obtain ⟨x, hx⟩ := Set.nonempty_Ioo.mpr hlt
  exact ⟨(x : UnitAddCircle), x, hx, rfl⟩

theorem openArc_disjoint {m n : ℕ} (hmn : m ≠ n) : Disjoint (openArc m) (openArc n) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have hx0 : 0 < x := by
    have h1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [hx.1]
  have hx1 : x < 1 := by
    have h1 : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
    linarith [hx.2]
  have hy0 : 0 < y := by
    have h1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [hy.1]
  have hy1 : y < 1 := by
    have h1 : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    linarith [hy.2]
  have hdiff : ∃ k : ℤ, y - x = (k : ℝ) * 1 := by
    have h0 : ((y - x : ℝ) : UnitAddCircle) = 0 := by
      rw [QuotientAddGroup.mk_sub, hxy, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
    exact ⟨k, by simpa [zsmul_eq_mul] using hk.symm⟩
  obtain ⟨k, hk⟩ := hdiff
  have hk0 : k = 0 := by
    have hlt1 : (k : ℝ) < 1 := by linarith
    have hgt1 : (-1 : ℝ) < (k : ℝ) := by linarith
    have h1 : k < 1 := by exact_mod_cast hlt1
    have h2 : -1 < k := by exact_mod_cast hgt1
    omega
  have heq : y = x := by
    rw [hk0] at hk
    simp only [Int.cast_zero, zero_mul] at hk
    linarith
  subst heq
  rcases lt_or_gt_of_ne hmn with h | h
  · have hle : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (m + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    linarith [hx.2, hy.1]
  · have hle : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ (n + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    linarith [hy.2, hx.1]

/-- Color index of a point in `UnitAddCircle`. -/
def arcIdx (u : UnitAddCircle) : ℕ :=
  open Classical in
  if h : ∃ n, u ∈ openArc n then h.choose else 0

theorem arcIdx_eq_of_mem {u : UnitAddCircle} {n : ℕ} (hu : u ∈ openArc n) : arcIdx u = n := by
  classical
  have hex : ∃ m, u ∈ openArc m := ⟨n, hu⟩
  rw [arcIdx, dite_eq_left hex]
  by_contra hne
  exact Set.disjoint_left.mp (openArc_disjoint hne) hex.choose_spec hu

/-- Moore's coloring `c : Ω → Ω → ℕ`. -/
def mooreColor (α β : Ω) : ℕ :=
  arcIdx ((oscMoore α β) • zMoore α)

/-- Uniform Kronecker bound for hitting a prescribed color tuple `target : Fin r → ℕ`
along an injective `r`-tuple `a : Fin r → Ω`. -/
theorem exists_kronecker_bound {r : ℕ} (a : Fin r → Ω) (ha : Function.Injective a)
    (target : Fin r → ℕ) :
    ∃ N : ℕ, ∀ u : Fin r → UnitAddCircle, ∃ m ≤ N,
      ∀ i : Fin r, arcIdx (u i + m • zMoore (a i)) = target i := by
  let U : Set (Fin r → UnitAddCircle) := Set.pi Set.univ fun i => openArc (target i)
  have hUo : IsOpen U := isOpen_set_pi Set.finite_univ fun i _ => isOpen_openArc (target i)
  have hUne : U.Nonempty := by
    choose p hp using fun i => nonempty_openArc (target i)
    exact ⟨p, fun i _ => hp i⟩
  obtain ⟨N, hN⟩ := uniformKronecker r (zMoore ∘ a) (hzMoore.comp a ha) U hUo hUne
  refine ⟨N, fun u => ?_⟩
  obtain ⟨m, hmN, hmu⟩ := hN u
  refine ⟨m, hmN, fun i => arcIdx_eq_of_mem ?_⟩
  simpa only [U, Set.mem_pi, Set.mem_univ, true_implies, Pi.add_apply, Pi.smul_apply,
    Function.comp_apply] using hmu i (Set.mem_univ i)

end

end Refute336HL
