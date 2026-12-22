import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A061Waves
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A062Direct

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Direct.Dictionary
/-! # A dictionary for interval cuts with arbitrary unit phases -/

noncomputable section

open Finset Real
open ArrayChowla.Levels ArrayChowla.Raise
open scoped Classical

namespace ArrayChowla.Direct

private theorem log_card_dictionary {n m h : ℕ} (hn : 0 < n) (hm : 0 < m)
    {η C : ℝ} (hh : 2 ≤ h) (hη : 0 < η) (hη1 : η ≤ 1) (hC : 0 < C)
    (hn' : log n ≤ C * size h (η / 2)) (hm' : (m : ℝ) ≤ 9 / η) :
    log ((n : ℝ) * (m * m * ((h + 1 : ℝ) * (h + 1)))) ≤
      (3 * C + 26) * size h η := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
  have hh0 : (0 : ℝ) < h := zero_lt_one.trans_le hh1
  have hr := one_le_size hh hη hη1
  have he := log_nonneg ((le_div_iff₀ hη).mpr (by simpa using hη1) : 1 ≤ 1 / η)
  have hl := log_nonneg hh1
  have h2 : log 2 ≤ 2 := (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
  have h9 : log 9 ≤ 9 := (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)).trans (by norm_num)
  have hu : size h (η / 2) ≤ 3 * size h η := by
    unfold size
    rw [show 1 / (η / 2) = 2 * (1 / η) by ring,
      log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity)]
    linarith
  have hv : log m ≤ 10 * size h η := by
    refine (log_le_log hm0 hm').trans ?_
    unfold size
    rw [show 9 / η = 9 * (1 / η) by ring, log_mul (by norm_num) (by positivity)]
    linarith
  have ht : log ((h : ℝ) + 1) ≤ 3 * size h η := by
    refine (log_le_log (by positivity) (by linarith : (h : ℝ) + 1 ≤ 2 * h)).trans ?_
    rw [log_mul (by norm_num) hh0.ne']
    unfold size
    linarith
  rw [log_mul hn0.ne' (by positivity), log_mul (by positivity) (by positivity),
    log_mul hm0.ne' hm0.ne', log_mul (by positivity) (by positivity)]
  linarith only [hn', hv, ht, mul_le_mul_of_nonneg_left hu hC.le]

variable {X : Type*} {v : X → ℤ → ℂ} {A : Wave.Source}

/-- Record an uncut orbit, a unit phase, and two cut endpoints. -/
private theorem piece_parameters (hA : A.tests = Set.range v) (h : ℕ)
    (a : A.system.atoms) :
    ∃ x : X, ∃ z : {z : ℂ // ‖z‖ ≤ 1}, ∃ l r : Fin (h + 1),
      ∀ t : ℕ, t < h → a.val t = if l.val ≤ t ∧ t < r.val then z.val * v x t else 0 := by
  obtain ⟨a, U, ⟨u,hu,z,hz,I,hI,he⟩, rfl⟩ := a
  rw [hA] at hu
  obtain ⟨x, rfl⟩ := hu
  obtain ⟨l,r,hlr,hr,hmem⟩ := cut_on_window h I hI
  refine ⟨x, ⟨z,hz.le⟩, ⟨l,by omega⟩, ⟨r,by omega⟩, ?_⟩
  intro t ht
  change U (t : ℤ) = if l ≤ t ∧ t < r then z * v x t else 0
  rw [he, hmem t (mem_Ico.mpr (by omega))]
  simp

private theorem mul_error {a b x y : ℂ} {η : ℝ}
    (ha : ‖a‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hab : ‖a - b‖ ≤ η / 2) (hxy : ‖x - y‖ ≤ η / 2) :
    ‖a * x - b * y‖ ≤ η := by
  rw [show a * x - b * y = a * (x-y) + (a-b) * y by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  linarith [mul_le_of_le_one_left (norm_nonneg (x-y)) ha,
    mul_le_of_le_one_right (norm_nonneg (a-b)) hy]

/-- A logarithmic bound for the orbit labels gives a logarithmic
dictionary of genuine atoms with all the cuts and phases allowed. -/
theorem LogCodes.atomNet (hc : LogCodes v) (hA : A.tests = Set.range v) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      AtomNet A.system h η (C * size h η) := by
  obtain ⟨C,hC,hcode⟩ := hc
  refine ⟨3 * C + 26, by positivity, ?_⟩
  intro h hh η hη hη1
  choose x z l r hx using piece_parameters hA h
  obtain ⟨n,hn,label,hlabel⟩ := hcode h hh (η/2) (by positivity) (by linarith)
  obtain ⟨m,hm,hm',phase,hphase⟩ := disk_labels hη hη1
  let Y := Fin n × (Fin m × Fin m) × (Fin (h+1) × Fin (h+1))
  let tag (a : A.system.atoms) : Y := (label (x a), phase (z a), l a, r a)
  obtain ⟨S,hS,hrep⟩ := finite_representatives tag
  let D := S.image (fun a : A.system.atoms => a.val)
  let a₀ : A.system.atoms := ⟨0, A.system.zero⟩
  have hD : D.Nonempty := by
    obtain ⟨b,hb,_⟩ := hrep a₀
    exact ⟨b.val, mem_image_of_mem _ hb⟩
  refine ⟨D,hD,?_,?_,?_⟩
  · have hcard : D.card ≤ Fintype.card Y := card_image_le.trans hS
    have hn0 := (label (x a₀)).isLt
    have hlog := log_card_dictionary (by omega : 0 < n) hm hh hη hη1 hC hn hm'
    have hD0 : (0 : ℝ) < D.card := by exact_mod_cast card_pos.mpr hD
    exact (log_le_log hD0 (Nat.cast_le.mpr hcard)).trans (by simpa [Y] using hlog)
  · rintro _ hd
    obtain ⟨a,_,rfl⟩ := mem_image.mp hd
    exact a.property
  · intro a ha
    let a' : A.system.atoms := ⟨a,ha⟩
    obtain ⟨b,hb,he⟩ := hrep a'
    refine ⟨b.val, mem_image_of_mem _ hb, fun t ht => ?_⟩
    obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
    obtain ⟨he₃,he₄⟩ := Prod.mk.inj he₂
    obtain ⟨he₅,he₆⟩ := Prod.mk.inj he₄
    change ‖b.val t - a'.val t‖ ≤ η
    rw [hx b t ht, hx a' t ht, he₅, he₆]
    split
    · have hu : v (x a') ∈ A.tests := hA.symm ▸ Set.mem_range_self _
      exact mul_error (z b).property (A.bound hu _) (hphase _ _ he₃) (hlabel _ _ he₁ t ht)
    · simpa using hη.le

end ArrayChowla.Direct
end

-- Chowla.Minimax.Allowed
/-! # Admissibility of the joint test with one cut

A single order-connected set uses at most three pieces. The two
observables are multiplied after conjugating the test on the base.
-/

noncomputable section
noncomputable section
open scoped Classical ComplexConjugate

namespace ArrayChowla.Minimax

variable {Q N : ℕ} {I : Set ℤ} {X : Type*} {d : X → X → ℝ}

def cell (I : Set ℤ) (n : ℕ) : ℕ :=
  if (n:ℤ) ∈ I then 1 else if ∃ a ∈ I, a ≤ (n:ℤ) then 2 else 0

lemma cell_lt (I : Set ℤ) (n : ℕ) : cell I n < 3 := by
  unfold cell
  split_ifs <;> decide

lemma cell_mem (I : Set ℤ) (n : ℕ) : cell I n = 1 ↔ (n:ℤ) ∈ I := by
  unfold cell
  split_ifs <;> simp_all

lemma cell_mono (hI : I.OrdConnected) : Monotone (cell I) := by
  intro n m hnm
  have h : (n:ℤ) ≤ m := by exact_mod_cast hnm
  unfold cell
  by_cases hn : (n:ℤ) ∈ I
  · rw [ite_eq_left hn,ite_eq_left (show ∃ a ∈ I, a ≤ (m:ℤ) from ⟨_,hn,h⟩)]
    split <;> decide
  rw [ite_eq_right hn]
  by_cases h' : ∃ a ∈ I, a ≤ (n:ℤ)
  · rw [ite_eq_left h']
    obtain ⟨a,ha,han⟩ := h'
    have hm : (m:ℤ) ∉ I := fun hm => hn (hI.out ha hm (Set.mem_Icc.mpr ⟨han,h⟩))
    rw [ite_eq_right hm,ite_eq_left (show ∃ a ∈ I, a ≤ (m:ℤ) from ⟨_,ha,han.trans h⟩)]
  · rw [ite_eq_right h']
    exact Nat.zero_le _

def cellLabel (hQ : 3 ≤ Q) (I : Set ℤ) (n : ℕ) : Fin Q :=
  ⟨cell I n,(cell_lt I n).trans_le hQ⟩

lemma cell_connected (hQ : 3 ≤ Q) (hI : I.OrdConnected) (i : Fin Q) :
    ((cellLabel hQ I) ⁻¹' {i}).OrdConnected := by
  have hm : Monotone (cellLabel hQ I) := fun _ _ h => cell_mono hI h
  exact Set.ordConnected_singleton.preimage_mono hm

/-- A bound for a single factor in a joint observation. -/
structure Regular (d : X → X → ℝ) (K : ℝ) (φ : X → ℂ) : Prop where
  bound : ∀ x, ‖φ x‖ ≤ 1
  lip : ∀ x y, ‖φ x - φ y‖ ≤ K * d x y

variable {K L : ℝ} {φ ψ : X → ℂ} {z : ℂ}

theorem joint_lip (hφ : Regular d K φ) (hψ : Regular d L ψ)
    (hz : ‖z‖ = 1) (x y : X) :
    ‖z * ψ x * conj (φ x) - z * ψ y * conj (φ y)‖ ≤ (K+L) * d x y := by
  have hx : ‖z * ψ x‖ ≤ 1 := by rw [norm_mul,hz,one_mul]; exact hψ.bound x
  have hy : ‖conj (φ y)‖ ≤ 1 := by rw [Complex.norm_conj]; exact hφ.bound y
  rw [show z * ψ x * conj (φ x) - z * ψ y * conj (φ y) =
    z * ψ x * conj (φ x - φ y) + (z * (ψ x - ψ y)) * conj (φ y) by rw [map_sub]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul (z * ψ x), Complex.norm_conj, norm_mul (z * _), norm_mul z (ψ x - ψ y), hz, one_mul,
    (add_mul)]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hx).trans (hφ.lip x y))
    ((mul_le_of_le_one_right (norm_nonneg _) hy).trans (hψ.lip x y))

theorem joint_allowed (hd : ∀ x y, 0 ≤ d x y)
    (hφ : Regular d K φ) (hψ : Regular d L ψ)
    (hQ : 3 ≤ Q) (hKL : K+L ≤ Q) (hz : ‖z‖ = 1) (hI : I.OrdConnected) :
    LocalSieve.Allowed N Q d (jointTest φ ψ z I) := by
  refine ⟨?_,1,by decide,by omega,cellLabel hQ I,cell_connected hQ hI,?_⟩
  · intro n hn x
    unfold jointTest
    split
    · rw [norm_mul, norm_mul, hz, one_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hφ.bound _)).trans (hψ.bound _)
    · simp
  intro n hn m hm hc _ x y
  have he : cell I n = cell I m := congrArg Fin.val hc
  have hi : (n:ℤ) ∈ I ↔ (m:ℤ) ∈ I := by rw [← cell_mem, ← cell_mem, he]
  unfold jointTest
  rw [hi]
  split
  · exact (joint_lip hφ hψ hz x y).trans
      ((mul_le_mul_of_nonneg_right hKL (hd x y)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (Nat.cast_nonneg _)))
  · rw [sub_self,norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (abs_nonneg _) (hd x y))

end ArrayChowla.Minimax
end
end
