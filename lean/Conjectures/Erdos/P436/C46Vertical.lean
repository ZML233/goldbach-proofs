import Mathlib
import Conjectures.Erdos.P436.C45Waves

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- Chowla.Direct.Codes
/-! # Finite indexing of a family of polynomial orbits

Each family has one fixed observable. Combining finitely many families
retains a logarithmic entropy bound, with constants depending on the
chosen families. The zero word is added separately.
-/

noncomputable section

open Finset Real
open scoped BigOperators Classical

namespace Chowla.Direct

/-- Logarithmic size parameter for the label sets. -/
noncomputable def size (h : ℕ) (η : ℝ) := 1 + log h + log (1 / η)

lemma one_le_size {h : ℕ} {η : ℝ} (hh : 2 ≤ h) (hη : 0 < η) (hη1 : η ≤ 1) :
    1 ≤ size h η := by
  have h1 : 1 ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
  have h2 : 1 ≤ 1 / η := (le_div_iff₀ hη).mpr (by simpa)
  unfold size
  linarith [log_nonneg h1, log_nonneg h2]

/-- A label determines all values on an initial interval to the stated
accuracy. Labels need not be populated. -/
def LogCodes {X : Type*} (v : X → ℤ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∃ n : ℕ, log n ≤ C * size h η ∧
      ∃ label : X → Fin n, ∀ x y, label x = label y →
        ∀ t : ℕ, t < h → ‖v x t - v y t‖ ≤ η

/-- A collection of orbits with one common observable. -/
structure Family where
  Param : Type
  word : Param → ℤ → ℂ
  bounded : ∀ x t, ‖word x t‖ ≤ 1
  affine : ∀ x (u : ℤ) (p : ℕ), 0 < p →
    ∃ y, ∀ n, word y n = word x (u + p * n)

namespace Family

variable {ι : Type*} (W : ι → Family)

abbrev Index := Option (Σ i, (W i).Param)

def value : Index W → ℤ → ℂ
  | none => 0
  | some ⟨i,x⟩ => (W i).word x

def source : Wave.Source where
  tests := Set.range (value W)
  zero := ⟨none, rfl⟩
  bound := by
    rintro _ ⟨_ | ⟨i,x⟩, rfl⟩ t
    · simp [value]
    · exact (W i).bounded x t
  affine := by
    rintro _ u p hp ⟨_ | ⟨i,x⟩, rfl⟩
    · exact ⟨none, rfl⟩
    · obtain ⟨y,hy⟩ := (W i).affine x u p hp
      exact ⟨some ⟨i,y⟩, funext hy⟩

lemma mem_source (i : ι) (x : (W i).Param) :
    (W i).word x ∈ (source W).tests := ⟨some ⟨i,x⟩, rfl⟩

theorem logCodes [Fintype ι] (hc : ∀ i, LogCodes (W i).word) :
    LogCodes (value W) := by
  choose C hC hlabels using hc
  let B := ∑ i, C i
  let K := (Fintype.card ι : ℝ) + 1
  have hK : 1 ≤ K := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hB : 0 ≤ B := sum_nonneg fun i _ => (hC i).le
  refine ⟨B + K, by linarith, ?_⟩
  intro h hh η hη hη1
  let R := size h η
  have hR : 1 ≤ R := one_le_size hh hη hη1
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  choose n hn tag htag using fun i => hlabels i h hh η hη hη1
  let Y := Option (Σ i, Fin (n i))
  let f : Index W → Y
    | none => none
    | some ⟨i,x⟩ => some ⟨i, tag i x⟩
  refine ⟨Fintype.card Y, ?_, (Fintype.equivFin Y) ∘ f, ?_⟩
  · apply (log_le_iff_le_exp (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card Y)).mpr
    have hbound (i : ι) : (n i : ℝ) ≤ exp (B * R) := by
      apply le_exp_of_log_le
      exact (hn i).trans (mul_le_mul_of_nonneg_right
        (single_le_sum (f := C) (fun j _ => (hC j).le) (mem_univ i)) hR0)
    have h1 : 1 ≤ exp (B * R) := one_le_exp_iff.mpr (mul_nonneg hB hR0)
    have hK' : K ≤ exp (K * R) :=
      (le_mul_of_one_le_right (by linarith) hR).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    calc
      _ = (∑ i, (n i : ℝ)) + 1 := by simp [Y, Fintype.card_sigma]
      _ ≤ (∑ _i : ι, exp (B * R)) + exp (B * R) :=
        (add_le_add) (sum_le_sum fun i _ => hbound i) h1
      _ = exp (B * R) * K := by simp [K]; ring
      _ ≤ exp (B * R) * exp (K * R) := mul_le_mul_of_nonneg_left hK' (exp_pos _).le
      _ = _ := by rw [← exp_add, ← add_mul]
  · intro x y hxy t ht
    have he : f x = f y := (Fintype.equivFin Y).injective hxy
    rcases x with _ | ⟨i,x⟩ <;> rcases y with _ | ⟨j,y⟩
    · simpa only [value, sub_self, norm_zero] using hη.le
    · cases he
    · cases he
    · have hsig : (⟨i,tag i x⟩ : Σ i, Fin (n i)) = ⟨j,tag j y⟩ := Option.some.inj he
      obtain ⟨rfl,hxy'⟩ := Sigma.mk.inj hsig
      exact htag i x y (eq_of_heq hxy') t ht

end Family
end Chowla.Direct
end

-- Chowla.Direct.Dictionary
/-! # A dictionary for interval cuts with arbitrary unit phases -/

noncomputable section

open Finset Real
open Chowla.Levels Chowla.Raise
open scoped Classical

namespace Chowla.Direct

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

end Chowla.Direct
end

-- Chowla.Prefix.Scheduled
/-! # The initial segment cut on the scheduled slots -/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen)

namespace Scheduled

variable {Q P : ℕ}

/-- The maximum initial segment length used as the record budget parameter. -/
abbrev cutoff (Q : ℕ) := ⌊X Q (h Q * k Q)⌋₊

/-- The initial segment slots, ordered by stage and by position within the stage. -/
abbrev slots (s : Bins.Supply Q) := s.block (h Q)

theorem cutoff_lower (a : Ranges Q) : Q^2 ≤ cutoff Q := by
  apply Nat.le_floor
  rw [Nat.cast_pow]
  refine le_trans ?_ (a.base.trans (X_mono Q (Nat.zero_le _)))
  exact pow_le_pow_left₀ (Nat.cast_nonneg Q) (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)) 2

theorem cutoff_large (a : Ranges Q) : 200 ≤ cutoff Q := by
  apply Nat.le_floor
  refine le_trans ?_ (a.large.trans (X_mono Q (Nat.zero_le _)))
  norm_num

theorem top (a : Ranges Q) (hp : cutoff Q ^ 6 ≤ P) : 3 * cutoff Q < P := by
  have hk := cutoff_large a
  have h : 3 * cutoff Q < cutoff Q ^ 2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact h.trans_le ((Nat.pow_le_pow_right (by omega) (show 2 ≤ 6 by decide)).trans hp)

/-- Every initial segment slot has early-slot reciprocal mass. -/
theorem volume (s : Bins.Supply Q) (i : Fin (h Q) × Fin (k Q)) :
    log (u Q)^10 ≤ (slots s i).V := by
  have hi : i.1.val * k Q + i.2.val < h Q * k Q := by
    have hmul := Nat.mul_le_mul_right (k Q) (show i.1.val + 1 ≤ h Q from i.1.isLt)
    rw [Nat.succ_mul] at hmul
    exact (Nat.add_lt_add_left i.2.isLt _).trans_le hmul
  simpa only [v, ite_eq_left hi] using s.volume (i.1.val * k Q + i.2.val)

/-- The same initial threshold works for every possible supply of slots. -/
theorem budget_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q in atTop, ∀ s : Bins.Supply Q, exp (StageBins.budget (slots s)) - 1 ≤ ε^2 := by
  filter_upwards [Block.early_eventually hε] with Q h s
  exact h (slots s) (volume s)

theorem step_range (a : Large Q) : Sample.Schedule.L Q ^ h Q ≤ 3/2 :=
  (pow_le_pow_right₀ (L_ge_one Q) a.hm).trans a.L_m

theorem length (s : Bins.Supply Q) (b : Label (slots s)) :
    Q^2 * Block.step (chosen (slots s) b) ≤ cutoff Q := by
  exact Block.length_le _ ((pow_le_pow_left₀ (Nat.cast_nonneg _)
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num : (1:ℝ) ≤ 2)) 2).trans
    s.ranges.base) (s.block_X _ b)

theorem cap (a : Large Q) (s : Bins.Supply Q) (b : Label (slots s))
    {B₀ : ℝ} (hB : 0 ≤ B₀) :
    B₀ * (Fixed.cap (chosen (slots s) b))^2 ≤ B Q B₀ (h Q) :=
  Block.cap_le _ hB fun j => s.stage_cap j.val (j.isLt.trans_le a.hm) (fun i => b (j,i))

end Scheduled

end Chowla.Prefix
end
end

-- Chowla.Vertical.Progression
/-! # Freezing the arithmetic, interval and residue parameters -/

noncomputable section
noncomputable section
open Finset Chowla.LocalSieve Chowla.Minimax
open scoped BigOperators
namespace Chowla.Vertical

variable {N J Q p q : ℕ} (b : Fin p) (hJ : 0 < J) (hq : 0 < q) (c : ℕ → Fin Q)

/-- Subdivide the local indices themselves into residue classes.
This also fixes the global residue and does not require that p be prime. -/
def cell (i : ℕ) : Fin Q × Fin J × Fin q :=
  (c (b.val + p*i), grid N hJ (b.val+p*i), ⟨i % q, Nat.mod_lt i hq⟩)

theorem cell_middle (hc : ∀ d, (c ⁻¹' {d}).OrdConnected) {i j m : ℕ}
    (hj : j < length N b) (he : cell (N:=N) b hJ hq c i = cell (N:=N) b hJ hq c j)
    (hi : i ≤ m) (hm : m ≤ j) (hr : m % q = i % q) :
    cell (N:=N) b hJ hq c m = cell (N:=N) b hJ hq c i := by
  have hn := lt_length.mp hj
  have h₁ := Nat.add_le_add_left (Nat.mul_le_mul_left p hi) b.val
  have h₂ := Nat.add_le_add_left (Nat.mul_le_mul_left p hm) b.val
  have ha : b.val+p*m < N := h₂.trans_lt hn
  have hb : b.val+p*i < N := h₁.trans_lt ha
  simp only [cell, Prod.mk.injEq] at he ⊢
  refine ⟨?_,Fin.ext ?_, Fin.ext hr⟩
  · exact (hc _).out (show b.val+p*i ∈ c ⁻¹' {c (b.val+p*i)} from rfl)
      (show b.val+p*j ∈ c ⁻¹' {c (b.val+p*i)} from he.1.symm) ⟨h₁,h₂⟩
  · have hh := congrArg Fin.val he.2.1
    rw [grid_val hJ hb, grid_val hJ hn] at hh
    rw [grid_val hJ ha, grid_val hJ hb]
    exact le_antisymm
      ((Nat.div_le_div_right (Nat.mul_le_mul_right _ h₂)).trans_eq hh.symm)
      (Nat.div_le_div_right (Nat.mul_le_mul_right _ h₁))

theorem cell_progression (hc : ∀ d, (c ⁻¹' {d}).OrdConnected)
    (hp : 0 < length N b) (g : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ i < length N b, g i ≤ 2) (havg : δ ≤ 𝔼 i ∈ range (length N b), g i) :
    ∃ a M : ℕ, 0 < M ∧
      δ * length N b ≤ 4 * (Q:ℝ) * J * q * M ∧
      (∀ t < M, a+q*t < length N b ∧
        cell (N:=N) b hJ hq c (a+q*t) = cell (N:=N) b hJ hq c a) ∧
      δ/2 ≤ 𝔼 t ∈ range M, g (a+q*t) := by
  let e := cell (N:=N) b hJ hq c
  obtain ⟨k,hk,hu,hv⟩ := dense_fibre (nonempty_range_iff.mpr hp.ne') e g hδ
    (fun i hi => hg i (mem_range.mp hi)) havg
  let S := (range (length N b)).filter (fun i => e i = k)
  have hsame (i) (hi : i ∈ S) (j) (hj : j ∈ S) : e i = e j :=
    (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have hres (i) (hi : i ∈ S) (j) (hj : j ∈ S) : i % q = j % q :=
    congrArg (fun e : Fin Q × Fin J × Fin q => e.2.2.val) (hsame i hi j hj)
  have hmid (i) (hi : i ∈ S) (j) (hj : j ∈ S) (t) (h₁ : i ≤ t)
      (h₂ : t ≤ j) (h₃ : t % q = i % q) : t ∈ S := by
    have hj' := mem_range.mp (mem_filter.mp hj).1
    refine mem_filter.mpr ⟨mem_range.mpr (h₂.trans_lt hj'), ?_⟩
    exact (cell_middle b hJ hq c hc hj' (hsame i hi j hj) h₁ h₂ h₃).trans (mem_filter.mp hi).2
  obtain ⟨a,M,hM,he⟩ := progression_of_mid hk hq hres hmid
  have hs (t : ℕ) (ht : t < M) : a+q*t ∈ S :=
    by
      unfold S
      rw [he]
      exact mem_image.mpr ⟨t,mem_range.mpr ht,rfl⟩
  refine ⟨a,M,hM,?_,?_,?_⟩
  · rw [he, card_image_of_injective _ (ap_injective hq a)] at hu
    simp only [card_range, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hu
    convert hu using 1
    ring
  · intro t ht
    have ha : a ∈ S := by simpa using hs 0 hM
    exact ⟨mem_range.mp (mem_filter.mp (hs t ht)).1, hsame _ (hs t ht) _ ha⟩
  · rwa [he, expect_image (ap_injective hq a).injOn] at hv

end Chowla.Vertical
end
end

-- Chowla.Vertical.Mean
/-! # Averaging an admissible family along a central circle -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

open MeasureTheory

abbrev Angle := CircleFourier.Circle

variable {X : Type*} [PseudoMetricSpace X]
  (A : IsometricCircleAction X) {N Q : ℕ} {F : ℕ → X → ℂ}

def avg (f : X → ℂ) (x : X) := ∫ t : Angle, f (A.act t x) ∂circleHaar

def family (F : ℕ → X → ℂ) (n : ℕ) : X → ℂ := avg A (F n)

theorem avg_invariant (f : X → ℂ) (a : Angle) (x : X) :
    avg A f (A.act a x) = avg A f x := by
  simp only [avg, ← A.add_act]
  exact integral_add_right_eq_self (fun t => f (A.act t x)) a

theorem avg_const (c : ℂ) (x : X) : avg A (fun _ => c) x = c := by
  simp [avg]

theorem avg_norm {f : X → ℂ} {B : ℝ} (hf : ∀ x, ‖f x‖ ≤ B) (x : X) :
    ‖avg A f x‖ ≤ B := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa using integral_mono_of_nonneg
    (ae_of_all circleHaar (fun t : Angle => norm_nonneg (f (A.act t x))))
    (integrable_const B) (ae_of_all circleHaar (fun t => hf (A.act t x)))

theorem along_continuous {f : X → ℂ} (hf : Continuous f) (x : X) :
    Continuous (fun t => f (A.act t x)) :=
  hf.comp (A.continuous_act.comp (continuous_id.prodMk continuous_const))

theorem avg_sub_le {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g)
    {x y : X} {B : ℝ} (h : ∀ t, ‖f (A.act t x) - g (A.act t y)‖ ≤ B) :
    ‖avg A f x - avg A g y‖ ≤ B := by
  rw [avg, avg, ← integral_sub (circle_integrable_of_continuous (along_continuous A hf x))
    (circle_integrable_of_continuous (along_continuous A hg y))]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa using integral_mono_of_nonneg
    (ae_of_all circleHaar (fun t : Angle => norm_nonneg (f (A.act t x) - g (A.act t y))))
    (integrable_const B) (ae_of_all circleHaar h)

theorem allowed_lip (hf : LocalSieve.Allowed N Q dist F) {n : ℕ} (hn : n < N) :
    LipschitzWith (Q : ℝ≥0) (F n) := by
  obtain ⟨_,q,_,_,c,_,h⟩ := hf
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simpa only [dist_eq_norm_sub, sub_self, abs_zero, zero_add, NNReal.coe_natCast] using
    h n hn n hn rfl rfl x y

theorem allowed (hf : LocalSieve.Allowed N Q dist F) :
    LocalSieve.Allowed N Q dist (family A F) := by
  have hlip := fun n hn => (allowed_lip hf (n := n) hn).continuous
  obtain ⟨hb,q,hq,hQ,c,hc,h⟩ := hf
  refine ⟨fun n hn => avg_norm A (hb n hn), q,hq,hQ,c,hc,?_⟩
  intro n hn m hm h₁ h₂ x y
  refine avg_sub_le A (hlip n hn) (hlip m hm) fun t => ?_
  simpa only [(A.isometry_act t).dist_eq] using h n hn m hm h₁ h₂ (A.act t x) (A.act t y)

theorem expect_family {ι : Type*} (s : Finset ι) (f : ι → X → ℂ) (g : ι → X)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    (𝔼 i ∈ s, (avg A (f i) (g i)).re) =
      ∫ t : Angle, (𝔼 i ∈ s, (f i (A.act t (g i))).re) ∂circleHaar := by
  simp only [expect_eq_sum_div_card, div_eq_inv_mul]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    exact sum_congr rfl fun i hi =>
      (integral_re (circle_integrable_of_continuous (along_continuous A (hf i hi) (g i)))).symm
  · intro i hi
    exact circle_integrable_of_continuous (Complex.continuous_re.comp (along_continuous A (hf i hi) (g i)))

theorem avg_re_nonneg {f : X → ℂ} (hf : Continuous f) (hn : ∀ x, 0 ≤ (f x).re) (x : X) :
    0 ≤ (avg A f x).re := by
  refine le_trans ?_ (integral_re
    (circle_integrable_of_continuous (along_continuous A hf x))).le
  exact integral_nonneg (fun _ => hn _)

/-- The same translate works across the entire trajectory. -/
theorem overall_translate (hf : LocalSieve.Allowed N Q dist F) (g : ℕ → X) :
    ∃ t : Angle, LocalLift.overall N (family A F) g ≤
      LocalLift.overall N F (fun n => A.act t (g n)) := by
  let m (t : Angle) := LocalLift.overall N F (fun n => A.act t (g n))
  have hc : Continuous m := by
    simp only [m, LocalLift.overall, expect_eq_sum_div_card, div_eq_inv_mul]
    exact continuous_const.mul (continuous_finsetSum _ (fun n hn =>
      Complex.continuous_re.comp (along_continuous A (allowed_lip hf (mem_range.mp hn)).continuous (g n))))
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  refine ⟨t, ?_⟩
  unfold LocalLift.overall family
  rw [expect_family A _ _ _ (fun n hn => (allowed_lip hf (mem_range.mp hn)).continuous)]
  have hm : ∀ u : Angle, m u ≤ m t := fun u => ht (Set.mem_univ u)
  have h := integral_mono (circle_integrable_of_continuous hc)
    (integrable_const (m t)) hm
  rw [integral_const, probReal_univ, one_smul] at h
  exact h

end Chowla.Vertical
end
end

-- Chowla.Vertical.Freeze
/-! # A significant frozen discrepancy on a single long progression -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

open LocalSieve Minimax LocalLift

variable {X : Type*} [PseudoMetricSpace X]
  (A : IsometricCircleAction X) {N Q p J : ℕ} {b : Fin p} {F : ℕ → X → ℂ}

theorem freeze (hp : p ≤ N) (hf : Allowed N Q dist F)
    (h : ℕ → X) {δ : ℝ} (hδ : 0 < δ) (hJ : 0 < J) (hgrid : 8*(Q:ℝ) ≤ δ*J)
    (hc : δ ≤ along N b F h - along N b (family A F) h) :
    ∃ (a M q : ℕ) (f : X → ℂ), 0 < M ∧ 0 < q ∧ q ≤ Q ∧
      δ * length N b ≤ 4 * (Q:ℝ) * J * q * M ∧
      (∀ t < M, a + q*t < length N b) ∧
      LipschitzWith (Q:ℝ≥0) f ∧ (∀ y, ‖f y‖ ≤ 1) ∧
      δ/4 ≤ ‖𝔼 t ∈ range M, (f (h (a+q*t)) - avg A f (h (a+q*t)))‖ := by
  let n (i : ℕ) := b.val + p*i
  let g (i : ℕ) := (F (n i) (h i)).re - (avg A (F (n i)) (h i)).re
  have h₁ (i : ℕ) (hi : i < length N b) : g i ≤ 2 := by
    have hb := hf.1 (n i) (lt_length.mp hi)
    have h₂ := (Complex.abs_re_le_norm _).trans (avg_norm A hb (h i))
    have h₃ := (Complex.re_le_norm _).trans (hb (h i))
    unfold g
    linarith only [(abs_le.mp h₂).1,h₃]
  have h₂ : δ ≤ 𝔼 i ∈ range (length N b), g i := by
    simp only [g,expect_sub_distrib]
    exact hc
  have hl := fun i hi => allowed_lip hf (n:=n i) (lt_length.mp hi)
  obtain ⟨hb,q,hq,hq',c,ht,he⟩ := hf
  obtain ⟨a,M,hM,hsize,hsub,ha⟩ :=
    cell_progression b hJ hq c ht (length_pos hp b) g hδ h₁ h₂
  let f := F (n a)
  have ha' : a < length N b := by simpa using (hsub 0 hM).1
  refine ⟨a,M,q,f,hM,hq,hq',hsize,fun t ht => (hsub t ht).1,hl a ha',
    hb (n a) (lt_length.mp ha'),?_⟩
  let v := fun t => f (h (a+q*t)) - avg A f (h (a+q*t))
  have hdiff (t : ℕ) (ht : t ∈ range M) : g (a+q*t) ≤ (v t).re + δ/4 := by
    let i := a + q*t
    obtain ⟨hi,hi'⟩ := hsub t (mem_range.mp ht)
    have hn := lt_length.mp hi
    have hn' := lt_length.mp ha'
    have hmod : n i % q = n a % q := by
      dsimp [n,i]
      rw [Nat.add_mod, Nat.mul_mod p, Nat.add_mul_mod_self_left, ← Nat.mul_mod, ← Nat.add_mod]
    have hclose (y : X) : ‖F (n i) y - f y‖ ≤ δ/8 := by
      have hx := he (n i) hn (n a) hn' (congrArg Prod.fst hi') hmod y y
      rw [dist_self, add_zero] at hx
      have hw := grid_width hJ hn hn' (congrArg (fun w => w.2.1) hi')
      refine hx.trans ((mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)).trans ?_)
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (Nat.cast_pos.mpr hJ)]
      linarith
    have hclose' := avg_sub_le A (hl i hi).continuous (hl a ha').continuous
      (x := h i) (y := h i) (fun t => hclose (A.act t (h i)))
    have h₃ := (Complex.abs_re_le_norm _).trans hclose'
    have h₄ := (Complex.abs_re_le_norm _).trans (hclose (h i))
    simp only [Complex.sub_re] at h₃ h₄
    change (F (n i) (h i)).re - (avg A (F (n i)) (h i)).re ≤
      (f (h i) - avg A f (h i)).re + δ/4
    rw [Complex.sub_re]
    unfold f at *
    linarith only [(abs_le.mp h₃).1, (abs_le.mp h₄).2]
  have hmean := ha.trans (expect_le_expect hdiff)
  rw [expect_add_distrib, expect_const (nonempty_range_iff.mpr hM.ne')] at hmean
  refine le_trans ?_ (Complex.re_le_norm (𝔼 t ∈ range M, v t))
  rw [Complex.re_expect]
  linarith

end Chowla.Vertical
end
end

-- Chowla.Vertical.Circle
/-! # The nonconstant part of a central circle average -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

open MeasureTheory

variable {X Ω : Type*} [PseudoMetricSpace X] {m : ℕ}

def cap (O δ : ℝ) := (O + 1)^3 / δ^3 + 2

theorem cap_pos {O δ : ℝ} (ho : 0 ≤ O) (hδ : 0 < δ) :
    0 < cap O δ := by unfold cap; positivity

theorem zero_mem (hm : 0 < m) : (0:ℤ) ∈ fejerFrequencies m :=
  mem_image.mpr ⟨(⟨0,hm⟩,⟨0,hm⟩),mem_univ _,sub_self _⟩

theorem zero_coefficient (hm : 0 < m) : fejerCoefficient m 0 = 1 := by
  have hd : univ.filter (fun t : Fin m × Fin m => fejerPairFrequency t = 0) =
      (univ : Finset (Fin m)).diag := by
    ext ⟨i,j⟩
    simp [fejerPairFrequency, sub_eq_zero, Fin.ext_iff]
  rw [fejerCoefficient, hd, diag_card, card_univ, Fintype.card_fin,
    div_self (Nat.cast_ne_zero.mpr hm.ne')]

variable (A : IsometricCircleAction X)

theorem zero_component (hm : 0 < m) (f : X → ℂ) (x : X) :
    A.component m 0 f x = avg A f x := by
  let := A.toAddAction
  change (fejerCoefficient m 0 : ℂ) *
    (∫ t : Angle, character ((-(-0:ℤ)) • t) * f (A.act t x) ∂circleHaar) = _
  simp only [zero_coefficient hm, Complex.ofReal_one, neg_zero, zero_smul,
    character_zero, one_mul, avg]

theorem sum_nonzero (hm : 0 < m) (f : X → ℂ) (x : X) :
    ∑ j : (fejerFrequencies m).erase 0, A.component m j.val f x =
      A.smooth m f x - avg A f x := by
  rw [sum_coe_sort _ (fun j => A.component m j f x), eq_sub_iff_add_eq,
    ← zero_component A hm, sum_erase_add _ _ (zero_mem hm), A.smooth_eq_sum]

/-- The nonconstant Fejér terms have a large component whenever
subtracting the central mean changes a finite average significantly. -/
theorem circle_frequency {D L : ℝ≥0} (hd : ∀ t x, dist (A.act t x) x ≤ D * ‖t‖)
    {S : Finset Ω} (hs : S.Nonempty) (x : Ω → X) {f : X → ℂ}
    (hf : LipschitzWith L f) (hb : ∀ y, ‖f y‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (hc : δ ≤ ‖𝔼 i ∈ S, (f (x i) - avg A f (x i))‖) :
    ∃ (k : ℤ) (v : X → ℂ), k ≠ 0 ∧ |(k:ℝ)| ≤ cap (L * (D:ℝ)) (δ/2) ∧
      LipschitzWith L v ∧ (∀ y, ‖v y‖ ≤ 1) ∧
      (∀ (t : Angle) y, v (A.act t y) = character (k • t) * v y) ∧
      δ / (2 * (cap (L * (D:ℝ)) (δ/2))^2) ≤ ‖𝔼 i ∈ S, v (x i)‖ := by
  let O := (L:ℝ) * D
  have hO : 0 ≤ O := by unfold O; positivity
  have hδ' : 0 < δ/2 := by positivity
  obtain ⟨m,hm,hcut,hmax⟩ := exists_fejer_cutoff hO hδ'
  let J := (fejerFrequencies m).erase 0
  have hcard : (Fintype.card ↥J : ℝ) ≤ (cap O (δ/2))^2 := by
    rw [Fintype.card_coe]
    have h₁ : J.card ≤ m^2 := (card_erase_le ..).trans (card_fejerFrequencies_le m)
    refine (Nat.cast_le.mpr h₁).trans ?_
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hmax 2
  have he (y : X) : ‖A.smooth m f y - f y‖ ≤ δ/2 := by
    refine (A.smooth_error hm hf.continuous hO
      (show 0 < (δ/2) / (2 * (O+1)) by positivity) ?_ y).trans
        (fejer_error_le_of_cutoff hO hδ' hm hcut)
    intro t z
    rw [← dist_eq_norm, show O * ‖t‖ = (L:ℝ) * (D * ‖t‖) from mul_assoc ..]
    exact (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hd t z) L.coe_nonneg)
  have herr (i : Ω) (_hi : i ∈ S) :
      ‖(∑ j : J, A.component m j.val f (x i)) - (f (x i) - avg A f (x i))‖ ≤ δ/2 := by
    rw [sum_nonzero A hm, sub_sub_sub_cancel_right]
    exact he _
  obtain ⟨j,hj⟩ := biased_summand hs _ (fun j : J => fun i => A.component m j.val f (x i))
    hδ (pow_pos (cap_pos hO hδ') 2) hcard herr hc
  have hmem := mem_erase.mp j.property
  have hfreq : |(j.val:ℝ)| < m := by exact_mod_cast abs_lt_of_mem_fejerFrequencies hmem.2
  refine ⟨-j.val,A.component m j.val f, neg_ne_zero.mpr hmem.1, ?_,
    A.component_lipschitz hm _ hf, ?_, A.component_character _ _ _,hj⟩
  · rw [Int.cast_neg, abs_neg]
    exact hfreq.le.trans hmax
  · simpa using A.component_norm_le hm j.val (f:=f) (B:=1) (by simpa using hb)

end Chowla.Vertical
end
end

-- Chowla.Vertical.Extract
/-! # A vertical character from a local discrepancy -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

open LocalSieve Minimax LocalLift

variable {X : Type*} [PseudoMetricSpace X]

/-- A local discrepancy supplies a single, genuine character on a long
progression inside the original line, at explicit polynomial cost. -/
theorem extract (A : IsometricCircleAction X) {D : ℝ≥0}
    (hd : ∀ t x, dist (A.act t x) x ≤ D * ‖t‖)
    {N Q p J : ℕ} {b : Fin p} (hp : p ≤ N) {F : ℕ → X → ℂ}
    (hf : Allowed N Q dist F) (h : ℕ → X) {δ : ℝ} (hδ : 0 < δ)
    (hJ : 0 < J) (hgrid : 8*(Q:ℝ) ≤ δ*J)
    (hc : δ ≤ along N b F h - along N b (family A F) h) :
    ∃ (a M q : ℕ) (k : ℤ) (v : X → ℂ), 0 < M ∧ 0 < q ∧ q ≤ Q ∧
      δ * length N b ≤ 4 * (Q:ℝ) * J * q * M ∧ (∀ t < M, a + q*t < length N b) ∧
      k ≠ 0 ∧ |(k:ℝ)| ≤ cap (Q * (D:ℝ)) (δ/4/2) ∧
      LipschitzWith (Q:ℝ≥0) v ∧ (∀ y, ‖v y‖ ≤ 1) ∧
      (∀ (t : Angle) y, v (A.act t y) = character (k • t) * v y) ∧
      (δ/4) / (2 * (cap (Q * (D:ℝ)) (δ/4/2))^2) ≤
        ‖𝔼 t ∈ range M, v (h (a+q*t))‖ := by
  obtain ⟨a,M,q,f,hM,hq,hq',hsize,hline,hl,hb,hfrozen⟩ := freeze A hp hf h hδ hJ hgrid hc
  obtain ⟨k,v,hk,hcap,hv,hunit,hchar,hbias⟩ :=
    circle_frequency A hd (nonempty_range_iff.mpr hM.ne') (fun i => h (a+q*i)) hl hb
      (div_pos hδ (by norm_num : (0:ℝ) < 4)) hfrozen
  rw [NNReal.coe_natCast] at hcap hbias
  exact ⟨a,M,q,k,v,hM,hq,hq',hsize,hline,hk,hcap,hv,hunit,hchar,hbias⟩

end Chowla.Vertical
end
end

-- Chowla.Vertical.Central
/-! # Isometric circle translation by an arbitrary rational central direction

The central vector may lie outside the top layer. Clearing the denominators
in its coordinates and multiplying by the lattice grid gives a usable
period, whether or not that period is primitive.
-/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

namespace Central
open Module NilpotentLieBCHGroup Real
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (v : L)

def period := D.grid * arrayDenominator (D.basis.equivFun v)

theorem period_pos : 0 < period D v :=
  Nat.mul_pos D.grid_pos (arrayDenominator_pos _)

def direction : ℝ ⊗[ℚ] L :=
  rationalLieInclusion ((period D v : ℚ) • v)

theorem direction_eq :
    direction D v = (period D v : ℝ) • rationalLieInclusion v := by
  simp only [direction, Nat.cast_smul_eq_nsmul, map_nsmul]

theorem direction_ne (hv : v ≠ 0) : direction D v ≠ 0 := by
  rw [direction_eq]
  refine smul_ne_zero (Nat.cast_ne_zero.mpr (period_pos D v).ne') ?_
  intro h
  exact hv (rationalLieInclusion_injective D.basis (h.trans (map_zero _).symm))

theorem direction_lattice : (⟨direction D v⟩ : D.RealGroup) ∈ D.realLattice := by
  refine Subgroup.mem_map.mpr ⟨⟨(period D v : ℚ) • v⟩,?_,rfl⟩
  have he : D.basis.equivFun ((period D v : ℚ) • v) ∈ scaledIntegerGrid D.grid := by
    refine ⟨clearedArray (D.basis.equivFun v),?_⟩
    rw [map_smul]
    ext i
    change (period D v : ℚ) * D.basis.equivFun v i =
      (D.grid : ℚ) * (clearedArray (D.basis.equivFun v) i : ℚ)
    rw [clearedArray_cast, period, Nat.cast_mul, mul_assoc]
  have h := D.inner_grid he
  change (⟨D.basis.equivFun.symm (D.basis.equivFun
    ((period D v : ℚ) • v))⟩ : D.filtration.Group) ∈ D.lattice at h
  rwa [LinearEquiv.symm_apply_apply] at h

theorem direction_central (hz : ∀ w : L, ⁅v,w⁆ = 0) (x : ℝ ⊗[ℚ] L) :
    ⁅direction D v, x⁆ = 0 := by
  rw [direction_eq, smul_lie, rationalLieInclusion_central v hz, smul_zero]

theorem period_bound {p : ℝ} (hD : D.GeometryComplexityLE p)
    (hv : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ p) :
    (period D v : ℝ) ≤ exp (p + d*p) := by
  rw [period, Nat.cast_mul, exp_add, Real.exp_nat_mul, arrayDenominator, Nat.cast_prod]
  refine mul_le_mul hD.2.1 ?_ (prod_nonneg fun _ _ => Nat.cast_nonneg _) (exp_nonneg _)
  calc
    _ ≤ ∏ _i : Fin d, exp p := prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ =>
      ((rationalLogHeight_le_iff _ _).mp (hv i)).2
    _ = _ := by simp

theorem norm_bound {p : ℝ} (hD : D.GeometryComplexityLE p)
    (hv : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ p) :
    coordinateL2Norm ((D.basis.baseChange ℝ).equivFun (direction D v)) ≤ exp (p^2+3*p) := by
  have hp := (Nat.cast_nonneg _).trans hD.1
  have ha (q : ℚ) (hq : rationalLogHeight q ≤ p) : |(q:ℝ)| ≤ exp p := by
    have hden : 1 ≤ (q.den:ℝ) := by exact_mod_cast q.den_pos
    have hnum : |(q.num:ℝ)| ≤ exp p := by
      simpa using ((rationalLogHeight_le_iff _ _).mp hq).1
    rw [Rat.cast_def, abs_div, abs_of_nonneg (Nat.cast_nonneg q.den : (0:ℝ) ≤ q.den)]
    exact (div_le_self (abs_nonneg _) hden).trans hnum
  refine (coordinateL2Norm_le_card_bound _
    (mul_nonneg (Nat.cast_nonneg (period D v)) (exp_nonneg p)) ?_).trans ?_
  · intro i
    change |(D.basis.baseChange ℝ).repr (direction D v) i| ≤ _
    rw [direction_eq, map_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _), rationalLieInclusion_coordinates]
    exact mul_le_mul_of_nonneg_left (ha _ (hv i)) (Nat.cast_nonneg _)
  · rw [Fintype.card_fin]
    have h₁ : (d:ℝ) + 1 ≤ exp p := (add_le_add hD.1 le_rfl).trans (Real.add_one_le_exp _)
    refine (mul_le_mul h₁ (mul_le_mul_of_nonneg_right (period_bound D v hD hv)
      (exp_nonneg _)) (by positivity) (exp_nonneg _)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hD.1 hp]

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (hz : ∀ w : L, ⁅v,w⁆ = 0)

def action : let := D.metricSpace
    IsometricCircleAction D.Space := by
  let := D.metricSpace
  exact centralBCHCircleAction (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 (direction D v)
    (direction_central D v hz) (direction_lattice D v)

theorem action_coe (r : ℝ) (x : D.Space) :
    let := D.metricSpace
    (action D v hz).act (r : Angle) x =
      realBCHLine (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
        (direction D v) r • x := by
  let := D.metricSpace
  exact centralBCHCircleAction_act_coe (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 (direction D v)
    (direction_central D v hz) (direction_lattice D v) r x

theorem displacement {p : ℝ} (hD : D.GeometryComplexityLE p)
    (hv : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ p) (t : Angle) (x : D.Space) :
    let := D.metricSpace
    dist ((action D v hz).act t x) x ≤ exp (p^2 + 3*p) * ‖t‖ := by
  let := D.metricSpace
  exact (centralBCHCircleAction_displacement (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 (direction D v)
    (direction_central D v hz) (direction_lattice D v) t x).trans
    (mul_le_mul_of_nonneg_right (norm_bound D v hD hv) (norm_nonneg _))

theorem commutes (w : L) (hw : ∀ y : L, ⁅w,y⁆ = 0) :
    let := D.metricSpace
    (action D v hz).Commutes (action D w hw) := by
  let := D.metricSpace
  exact centralBCHCircleAction_commutes (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 (direction D v) (direction D w)
    (direction_central D v hz) (direction_central D w hw)
    (direction_lattice D v) (direction_lattice D w)

end Central
end Chowla.Vertical
end
end

-- Chowla.Vertical.Twist
/-! # A half-turn in a nonzero central mode -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

open NilpotentLieBCHGroup
open scoped TensorProduct

theorem half_turn {k : ℤ} (hk : k ≠ 0) :
    character (k • ((1 / 2 / (k : ℝ) : ℝ) : Angle)) = -1 := by
  have h := fourier_add_half_inv_index hk (by norm_num : (0:ℝ) < 1) (0 : Angle)
  simpa [fourier_apply,character] using h

theorem exists_twist {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (v : L)
    (hz : ∀ w : L, ⁅v,w⁆ = 0) {k : ℤ} (hk : k ≠ 0) (f : D.Space → ℂ)
    (hf : let := D.metricSpace
      ∀ t x, f ((Central.action D v hz).act t x) = character (k • t) * f x) :
    ∃ z : D.RealGroup, z.coord ∈ (LieAlgebra.center ℚ L).toSubmodule.baseChange ℝ ∧
      (∀ x, Commute z x) ∧ ∀ x, f (z • x) = (-1:ℂ) * f x := by
  let := D.metricSpace
  let r := 1 / 2 / (k : ℝ)
  refine ⟨realBCHLine (Central.direction D v) r, ?_,
    realBCHLine_commute _ (Central.direction_central D v hz) _, ?_⟩
  · have hv : v ∈ (LieAlgebra.center ℚ L).toSubmodule := by
      intro y
      rw [← lie_skew,hz,neg_zero]
    change r • ((1:ℝ) ⊗ₜ[ℚ] ((Central.period D v:ℚ) • v)) ∈ _
    exact Submodule.smul_mem _ r
      (Submodule.tmul_mem_baseChange_of_mem 1
        (Submodule.smul_mem _ (Central.period D v:ℚ) hv))
  · intro x
    have h := hf (r : Angle) x
    rw [Central.action_coe,show character (k • (r : Angle)) = -1 from half_turn hk] at h
    exact h

end Chowla.Vertical
end
end

-- Chowla.Vertical.Torus
/-! # A polynomial-size Fejér expansion on a fixed-dimensional central torus

The frequencies and the indexing set work simultaneously for all
observables with the prescribed bounds. Each summand inherits every
equivariance commuting with the torus action.
-/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

variable {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]

def height (d : ℕ) (O δ : ℝ) := cap O (δ / (d+1))

theorem height_pos (d : ℕ) {O δ : ℝ} (h : 0 ≤ O) (hδ : 0 < δ) :
    0 < height d O δ := cap_pos h (by positivity)

/-- The frequency bound is cubic in the Lipschitz constant, the orbit
speed, and the inverse tolerance. The number of summands is at most
the frequency bound raised to twice the torus dimension. -/
theorem torus (A : ι → IsometricCircleAction X)
    (hc : ∀ i j, (A i).Commutes (A j)) {D : ℝ≥0}
    (hd : ∀ i t x, dist ((A i).act t x) x ≤ D * ‖t‖)
    (L : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (J : Type) (inst : Fintype J), letI := inst
      ∃ (ν : J → ι → ℤ) (V : J → (X → ℂ) → X → ℂ),
        (Fintype.card J : ℝ) ≤
          (height (Fintype.card ι) (L * (D:ℝ)) δ)^(2 * Fintype.card ι) ∧
        (∀ j i, |(ν j i : ℝ)| ≤ height (Fintype.card ι) (L * (D:ℝ)) δ) ∧
        ∀ f : X → ℂ, LipschitzWith L f → (∀ y, ‖f y‖ ≤ 1) →
          (∀ j, LipschitzWith L (V j f) ∧ ∀ y, ‖V j f y‖ ≤ 1) ∧
          (∀ j i (t : Angle) y, V j f ((A i).act t y) = character (ν j i • t) * V j f y) ∧
          (∀ (g : X → X) (z : ℂ), (∀ i t y, (A i).act t (g y) = g ((A i).act t y)) →
            (∀ y, f (g y) = z * f y) → ∀ j y, V j f (g y) = z * V j f y) ∧
          ∀ y, ‖(∑ j, V j f y) - f y‖ ≤ δ := by
  classical
  let s := (univ : Finset ι).toList
  have hs : s.length = Fintype.card ι := by simp [s]
  have hi (i : ι) : ∃ t : Fin s.length, s.get t = i :=
    List.mem_iff_get.mp (by simp [s])
  choose u hu using hi
  let O := (L:ℝ)*D
  have hO : 0 ≤ O := mul_nonneg L.coe_nonneg D.coe_nonneg
  let ε := δ / (s.length + 1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨N,hN,hcut,hcap⟩ := exists_fejer_cutoff hO hε
  have hmax : (N:ℝ) ≤ height (Fintype.card ι) O δ := by rw [←hs]; exact hcap
  let J := Fin s.length → FejerChoice N
  let ν (j : J) (i : ι) := -(j (u i) : ℤ)
  let V (j : J) := iteratedCircleComponent N A s (fun r => (j r : ℤ))
  refine ⟨J,inferInstance,ν,V,?_,?_,?_⟩
  · refine (Nat.cast_le.mpr (card_fejerChoices N s.length)).trans ?_
    rw [Nat.cast_pow,hs]
    exact pow_le_pow_left₀ (Nat.cast_nonneg N) hmax _
  · intro j i
    have h : |(j (u i) : ℤ)| < (N:ℤ) := abs_lt_of_mem_fejerFrequencies (j (u i)).property
    simp only [ν, Int.cast_neg, abs_neg]
    exact (show |((j (u i) : ℤ):ℝ)| ≤ N by exact_mod_cast h.le).trans hmax
  · intro f hf hb
    refine ⟨?_,?_,?_,?_⟩
    · intro j
      refine ⟨iteratedCircleComponent_lipschitz hN A s _ hf, ?_⟩
      have h := iteratedCircleComponent_norm_le hN A s (fun r => (j r : ℤ)) (B:=1)
        (f:=f) (by simpa using hb)
      simpa only [NNReal.coe_one] using h
    · intro j i t x
      have h := iteratedCircleComponent_character N A s (fun r => (j r : ℤ))
        (fun i _ j _ => hc i j) f (u i) t x
      rw [hu i] at h
      exact h
    · intro g z hg hz j
      exact iteratedCircleComponent_equivariant N A s _ g z (fun i _ => hg i) hz
    · intro y
      have hη : 0 < ε / (2*(O+1)) := by positivity
      unfold V
      rw [← iteratedCircleSmooth_eq_sum hN A s hf y]
      refine (iteratedCircleSmooth_orbit_error hN A s hf hη
        (fun i _ => hd i) y).trans ?_
      refine (mul_le_mul_of_nonneg_left (fejer_error_le_of_cutoff hO hε hN hcut)
        (Nat.cast_nonneg _)).trans ?_
      unfold ε
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith

end Chowla.Vertical
end
end

-- Chowla.Vertical.ExtractExp
/-! # Explicit costs for the local circle extraction -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

namespace Budget

variable {x y : ℝ}

theorem mesh {Q : ℕ} (hx : 3 ≤ x) (hQ : (Q:ℝ) ≤ x) :
    ∃ J : ℕ, 0 < J ∧ 8*(Q:ℝ) ≤ x⁻¹*J ∧ (J:ℝ) ≤ x^4 := by
  have hp : 0 < x := by linarith
  let J := ⌈8*x^2⌉₊
  have hJ : 8*x^2 ≤ (J:ℝ) := Nat.le_ceil _
  refine ⟨J, Nat.cast_pos.mp ((show 0 < 8*x^2 by positivity).trans_le hJ), ?_, ?_⟩
  · rw [← div_eq_inv_mul, le_div_iff₀ hp]
    apply le_trans _ hJ
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by norm_num)) hp.le
  · have h₂ : 9 ≤ x^2 := by nlinarith
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*x^2)).le.trans ?_
    nlinarith only [h₂,mul_le_mul_of_nonneg_right h₂ (sq_nonneg x)]

theorem cutoff (hx : 3 ≤ x) (hy : 0 ≤ y) (h : y ≤ x^2) :
    cap y (x⁻¹/4/2) ≤ x^19 := by
  have hp : 0 < x := by linarith
  have h₂ : 9 ≤ x^2 := by nlinarith
  have h₁ : y + 1 ≤ x^3 := by
    nlinarith only [h,h₂,mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
  have h₃ : (x⁻¹/4/2)⁻¹ ≤ x^3 := by
    rw [inv_div, div_div_eq_mul_div, div_inv_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_left h₂ hp.le,hp]
  rw [cap, div_eq_mul_inv, ← inv_pow]
  refine (add_le_add (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 3)
    (pow_le_pow_left₀ (by positivity) h₃ 3) (by positivity) (by positivity)) le_rfl).trans ?_
  have h₄ := pow_le_pow_right₀ (show 1 ≤ x by linarith) (show 0 ≤ 18 by decide)
  rw [pow_zero] at h₄
  nlinarith only [h₄,mul_le_mul_of_nonneg_right hx (pow_nonneg hp.le 18)]

theorem bias (hx : 3 ≤ x) (hy : 0 ≤ y) (h : y ≤ x^2) :
    (x^41)⁻¹ ≤ (x⁻¹/4)/(2 * (cap y (x⁻¹/4/2))^2) := by
  have hp : 0 < x := by linarith
  have hc := cap_pos hy (by positivity : 0 < x⁻¹/4/2)
  have h₂ : 8 ≤ x^2 := by nlinarith
  rw [div_div]
  have ht : 4 * (2*(cap y (x⁻¹/4/2))^2) ≤ x^40 := calc
    _ = 8 * (cap y (x⁻¹/4/2))^2 := by ring
    _ ≤ x^2 * (x^19)^2 :=
      mul_le_mul h₂ (pow_le_pow_left₀ hc.le (cutoff hx hy h) _) (sq_nonneg _) (sq_nonneg _)
    _ = _ := by ring
  refine le_trans ?_ (div_le_div_of_nonneg_left (inv_nonneg.mpr hp.le) (by positivity) ht)
  exact le_of_eq (by field_simp)

theorem length_cost (hx : 3 ≤ x) {Q J q M H T : ℕ} (hQ : (Q:ℝ) ≤ x)
    (hJ : (J:ℝ) ≤ x^4) (hq : q ≤ Q) (hH : H ≤ T)
    (hs : x⁻¹*T ≤ 4 * (Q:ℝ) * J * q * M) :
    (x^41)⁻¹ * H ≤ M := by
  have hp : 0 < x := by linarith
  have h₂ : 4 ≤ x^2 := by nlinarith
  have ht : 4 * (Q:ℝ) * J * q ≤ x^40 := calc
    _ ≤ x^2 * x * x^4 * x :=
      mul_le_mul (mul_le_mul (mul_le_mul h₂ hQ (by positivity) (sq_nonneg _))
        hJ (by positivity) (by positivity)) ((Nat.cast_le.mpr hq).trans hQ)
          (by positivity) (by positivity)
    _ = x^8 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have hm := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hH) (inv_nonneg.mpr hp.le)).trans
    (hs.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)))
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  rw [← div_eq_inv_mul, div_le_iff₀ hp] at hm
  exact hm.trans_eq (by ring)

end Budget

open LocalSieve Minimax LocalLift Real

variable {X : Type*} [PseudoMetricSpace X]

/-- All three losses are bounded by a factor of exp(41 r), including
the length lost at the freezing step. -/
theorem extract_exp (A : IsometricCircleAction X) {D : ℝ≥0}
    (hd : ∀ t x, dist (A.act t x) x ≤ D * ‖t‖)
    {N Q p : ℕ} {b : Fin p} (hp : p ≤ N) {F : ℕ → X → ℂ}
    (hf : Allowed N Q dist F) (h : ℕ → X) (H : ℕ) (hH : H ≤ length N b)
    {r : ℝ} (hr : 2 ≤ r) (hQ : (Q:ℝ) ≤ exp r) (hD : (D:ℝ) ≤ exp r)
    (hc : exp (-r) ≤ along N b F h - along N b (family A F) h) :
    ∃ (a M q : ℕ) (k : ℤ) (v : X → ℂ), 0 < M ∧ 0 < q ∧ q ≤ Q ∧
      exp (-(41*r)) * H ≤ M ∧ (∀ t < M, a + q*t < length N b) ∧
      k ≠ 0 ∧ |(k:ℝ)| ≤ exp (41*r) ∧
      LipschitzWith (Q:ℝ≥0) v ∧ (∀ y, ‖v y‖ ≤ 1) ∧
      (∀ (t : Angle) y, v (A.act t y) = character (k • t) * v y) ∧
      exp (-(41*r)) ≤ ‖𝔼 t ∈ range M, v (h (a+q*t))‖ := by
  have hx : 3 ≤ exp r := by linarith only [hr,Real.add_one_le_exp r]
  have hy := mul_nonneg (Nat.cast_nonneg Q) D.coe_nonneg
  have hprod : (Q:ℝ)*D ≤ (exp r)^2 := (mul_le_mul hQ hD D.coe_nonneg
    (exp_nonneg r)).trans_eq (sq _).symm
  obtain ⟨J,hJ,hgrid,hJ'⟩ := Budget.mesh hx hQ
  rw [exp_neg] at hc
  obtain ⟨a,M,q,k,v,hM,hq,hq',hs,hi,hk,hw,hl,hu,hv,hb⟩ :=
    extract A hd hp hf h (inv_pos.mpr (exp_pos r)) hJ hgrid hc
  have he : exp (41*r) = (exp r)^41 := by simpa using Real.exp_nat_mul r 41
  rw [exp_neg,he]
  exact ⟨a,M,q,k,v,hM,hq,hq',Budget.length_cost hx hQ hJ' hq' hH hs,hi,hk,
    hw.trans ((Budget.cutoff hx hy hprod).trans (pow_le_pow_right₀ (by linarith) (by decide))),
    hl,hu,hv,(Budget.bias hx hy hprod).trans hb⟩

end Chowla.Vertical
end
end

-- Chowla.Vertical.Descent
/-! # Descending the invariant part through a rational central quotient -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

open Module NilpotentLieBCHGroup Real LocalSieve
open scoped TensorProduct

def quotientExponent (s : ℕ) : ℕ :=
  Classical.choose (exists_rationalReconstructionLipschitzBound_exp s)

theorem quotientExponent_two (s : ℕ) : 2 ≤ quotientExponent s :=
  (Classical.choose_spec (exists_rationalReconstructionLipschitzBound_exp s)).1

section

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d e : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (v : L)
    (hz : ∀ w : L, ⁅v,w⁆ = 0) (I : LieIdeal ℚ L)
    (hI : I.toSubmodule = Submodule.span ℚ {v})

include hI in
theorem central_representative (z : D.RealGroup) (h : z.coord ∈ I.toSubmodule.baseChange ℝ) :
    let := D.metricSpace
    ∃ t : Angle, ∀ x, (Central.action D v hz).act t x = z • x := by
  let := D.metricSpace
  rw [hI, Submodule.baseChange_span, Set.image_singleton] at h
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp h
  have hm : (Central.period D v : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Central.period_pos D v).ne'
  refine ⟨((a / Central.period D v : ℝ) : Angle),?_⟩
  intro x
  rw [Central.action_coe]
  congr 1
  apply NilpotentLieBCHGroup.ext
  change (a / Central.period D v : ℝ) • Central.direction D v = z.coord
  rw [Central.direction_eq, smul_smul, div_mul_cancel₀ _ hm]
  exact ha

variable [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ I))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ I))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ I))] [T2Space (ℝ ⊗[ℚ] (L ⧸ I))]
    (E : RationalFilteredNilmanifold (L ⧸ I) s e)

abbrev lineMap := realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
  (hM := E.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap I)

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ I))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ I))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ I))] [T2Space (ℝ ⊗[ℚ] (L ⧸ I))] in
theorem lineMap_surjective (y : E.Space) :
    ∃ x : D.RealGroup, QuotientGroup.mk (lineMap D I E x) = y := by
  induction y using Quotient.inductionOn with
  | h y =>
    obtain ⟨x, hx⟩ := LinearMap.lTensor_surjective ℝ (lieQuotientMap_surjective I) y.coord
    exact ⟨⟨x⟩,congrArg QuotientGroup.mk (NilpotentLieBCHGroup.ext hx)⟩

variable {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) (hE : E.GeometryComplexityLE p)
    (hΓ : E.lattice ≤ D.lattice.map (mapOfSteps
      (hL:=D.filtration.lowerCentralSeries_eq_bot) (hM:=E.filtration.lowerCentralSeries_eq_bot)
      (lieQuotientMap I)))
    (he : ∀ i j, rationalLogHeight (E.basis.repr (lieQuotientMap I (D.basis j)) i) ≤ p)


include hI hp hD hE hΓ he in
theorem descend_one {Q Q' : ℕ} (hQ : (Q:ℝ) ≤ exp p)
    (hQ' : exp ((p+1+quotientExponent s)^(quotientExponent s)) ≤ Q') (f : D.Space → ℂ)
    (hf : let := D.metricSpace; LipschitzWith (Q:ℝ≥0) f)
    (hb : ∀ y, ‖f y‖ ≤ 1) :
    let := D.metricSpace
    let := E.metricSpace
    ∃ g : E.Space → ℂ, LipschitzWith (Q':ℝ≥0) g ∧ (∀ y, ‖g y‖ ≤ 1) ∧
      ∀ x : D.RealGroup, g (QuotientGroup.mk (lineMap D I E x)) =
        avg (Central.action D v hz) f (QuotientGroup.mk x) := by
  let := D.metricSpace
  let := E.metricSpace
  let A := Central.action D v hz
  let H := ⌈exp p⌉₊
  have hker (k : D.RealGroup) (hk : k ∈ (lineMap D I E).ker) (x : D.RealGroup) :
      avg A f (QuotientGroup.mk (k * x)) = avg A f (QuotientGroup.mk x) := by
    have hm := (realification_mkQ_eq_zero_iff I.toSubmodule k.coord).mp
      (congrArg (fun z : E.RealGroup => z.coord) (MonoidHom.mem_ker.mp hk))
    obtain ⟨t,ht⟩ := central_representative D v hz I hI k hm
    have hact := congrArg (avg A f) (ht (QuotientGroup.mk x))
    exact hact.symm.trans (avg_invariant A f t _)
  have hl : LipschitzWith (Q:ℝ≥0) (avg A f) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm]
    refine avg_sub_le A hf.continuous hf.continuous fun t => ?_
    rw [← dist_eq_norm]
    exact (hf.dist_le_mul _ _).trans_eq (by rw [(A.isometry_act t).dist_eq])
  have hu : ∀ y, ‖avg A f y‖ ≤ ((1:ℝ≥0):ℝ) := by simpa using avg_norm A hb
  let : MetricSpace (D.RealGroup ⧸ D.lattice.map realificationHom) := D.metricSpace
  let : MetricSpace (E.RealGroup ⧸ E.lattice.map realificationHom) := E.metricSpace
  obtain ⟨g,hg,hgl,hgu⟩ := exists_lipschitz_realification_reconstruction
    D.basis E.basis (lieQuotientMap I) (lieQuotientMap_surjective I) D.lattice E.lattice hΓ
    D.grid E.grid H D.grid_pos E.grid_pos (one_le_ceil_exp p) D.outer_grid E.outer_grid
    (fun i j => rationalHeightLE_ceil_exp (he i j))
    (fun i j k => rationalHeightLE_ceil_exp (hE.2.2.1 i j k))
    (avg A f) hker Q 1 hl hu
  refine ⟨g,hgl.weaken ?_,fun y => (hgu y).trans_eq NNReal.coe_one,hg⟩
  rw [Fintype.card_fin,Fintype.card_fin,← NNReal.coe_le_coe,NNReal.coe_natCast]
  refine le_trans ?_ hQ'
  exact (Classical.choose_spec (exists_rationalReconstructionLipschitzBound_exp s)).2
    d e H Q 1 (p+1) (by linarith) (hD.1.trans (by linarith))
    (hE.1.trans (by linarith)) (ceil_exp_le_exp_add_one hp)
    (by simpa using hQ.trans (exp_le_exp.mpr (show p ≤ p+1 by linarith)))
    (by simpa using Real.one_le_exp (show 0 ≤ p+1 by linarith))

include hI hp hD hE hΓ he in
theorem descend_allowed {N Q Q' : ℕ} (hQ : (Q:ℝ) ≤ exp p)
    (hQ' : exp ((p+1+quotientExponent s)^(quotientExponent s)) ≤ Q') (hqq : Q ≤ Q')
    (F : ℕ → D.Space → ℂ) (hf : let := D.metricSpace; Allowed N Q dist F) :
    let := D.metricSpace
    let := E.metricSpace
    ∃ G : ℕ → E.Space → ℂ, Allowed N Q' dist G ∧ ∀ n < N, ∀ x : D.RealGroup,
      G n (QuotientGroup.mk (lineMap D I E x)) =
        family (Central.action D v hz) F n (QuotientGroup.mk x) := by
  classical
  let := D.metricSpace
  let := E.metricSpace
  have h₀ (n : ℕ) (hn : n < N) := descend_one D v hz I hI E hp hD hE hΓ he hQ hQ'
    (F n) (allowed_lip hf hn) (hf.1 n hn)
  choose! G hl hu hg using h₀
  refine ⟨G,?_,hg⟩
  have ha := LocalLift.enlarge (allowed (Central.action D v hz) hf)
    (fun _ _ => dist_nonneg) hqq
  obtain ⟨_,q,hq,hq',c,hc,h⟩ := ha
  refine ⟨hu,q,hq,hq',c,hc,?_⟩
  intro n hn m hm he₁ he₂ x y
  have ht : ‖G n x - G m x‖ ≤ Q' * |(n:ℝ)/N-(m:ℝ)/N| := by
    obtain ⟨z,rfl⟩ := lineMap_surjective D I E x
    rw [hg n hn,hg m hm]
    have hr := h n hn m hm he₁ he₂ (QuotientGroup.mk z) (QuotientGroup.mk z)
    rw [dist_self,add_zero] at hr
    exact hr
  have hs := (hl m hm).dist_le_mul x y
  rw [dist_eq_norm, NNReal.coe_natCast] at hs
  rw [mul_add]
  exact (norm_sub_le_norm_sub_add_norm_sub (G n x) (G m x) (G m y)).trans
    (add_le_add ht hs)

end
end Chowla.Vertical
end
end

-- Chowla.Vertical.WeightedTorus
/-! # Common torus frequency on weighted subintervals -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

variable {X ι Ω V J : Type*} [Fintype J]

/-- Uniform approximation of a test only costs its error times the
total mass. Individual weights may be arbitrarily large. -/
theorem weighted_component (S : Finset Ω) (w u : Ω → ℂ) (v : J → Ω → ℂ)
    {δ B M : ℝ} (hδ : 0 < δ) (hB : 0 < B) (hM : 0 < M)
    (hm : (Fintype.card J : ℝ) ≤ M) (hw : ∑ i ∈ S, ‖w i‖ ≤ B)
    (he : ∀ i ∈ S, ‖(∑ j, v j i) - u i‖ ≤ δ/2)
    (hc : δ*B ≤ ‖∑ i ∈ S, w i * u i‖) :
    ∃ j, δ*B/(2*M) ≤ ‖∑ i ∈ S, w i * v j i‖ := by
  let r := fun j => ∑ i ∈ S, w i * v j i
  have he' : ‖(∑ j, r j) - ∑ i ∈ S, w i * u i‖ ≤ B * (δ/2) := by
    unfold r
    rw [sum_comm, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ δ/2))
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sum, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (he i hi) (norm_nonneg _)
  have hr : δ*B/2 ≤ ∑ j, ‖r j‖ := by
    have h := norm_le_norm_add_norm_sub (∑ j, r j) (∑ i ∈ S, w i * u i)
    linarith only [h,hc,he',norm_sum_le univ r]
  have hn : (univ : Finset J).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hr
    exact (not_lt_of_ge hr) (by positivity)
  have hsmall : (∑ _j : J, δ*B/(2*M)) ≤ δ*B/2 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ δ*B/(2*M))).trans_eq ?_
    field_simp
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le hn (hsmall.trans hr)
  exact ⟨j,hj⟩

theorem large_colour [Fintype V] [Nonempty V] (c : V → J) {M : ℝ}
    (hm : (Fintype.card J:ℝ) ≤ M) :
    ∃ (j : J) (W : Finset V), W.Nonempty ∧ (Fintype.card V:ℝ) ≤ M * W.card ∧
      ∀ t ∈ W, c t = j := by
  classical
  have hJ : Nonempty J := Nonempty.map c inferInstance
  let w := fun j => univ.filter (fun t => c t = j)
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => (w j).card) univ_nonempty
  have hs : Fintype.card V ≤ Fintype.card J * (w j).card := calc
    Fintype.card V = ∑ t : V, (1:ℕ) := by simp
    _ = ∑ i : J, ∑ _ ∈ w i, (1:ℕ) :=
      (sum_fiberwise_of_maps_to (fun v _ => mem_univ (c v)) _).symm
    _ ≤ ∑ _i : J, (w j).card := sum_le_sum fun i hi => by simpa using hj i hi
    _ = _ := by simp
  have hn : (w j).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, card_empty, mul_zero] at hs
    exact Fintype.card_pos.not_ge hs
  refine ⟨j,w j,hn,?_,fun t ht => (mem_filter.mp ht).2⟩
  have hreal : (Fintype.card V:ℝ) ≤ (Fintype.card J:ℝ) * (w j).card := by exact_mod_cast hs
  exact hreal.trans (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))

variable [Fintype ι] [PseudoMetricSpace X] [Fintype V] [Nonempty V]

def count (d : ℕ) (O δ : ℝ) := (height d O (δ/2))^(2*d)

/-- Each vertex can carry its own weighted interval, orbit and
observable. Both extraction costs are explicit, independent of the
number of vertices and of the number of points on an interval. -/
theorem common_frequency (A : ι → IsometricCircleAction X)
    (hc : ∀ i j, (A i).Commutes (A j)) {D : ℝ≥0}
    (hd : ∀ i t x, dist ((A i).act t x) x ≤ D * ‖t‖)
    (L : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) (B : V → ℝ) (hB : ∀ v, 0 < B v)
    (S : V → Finset Ω) (w : V → Ω → ℂ) (x : V → Ω → X)
    (F : V → X → ℂ) (hl : ∀ v, LipschitzWith L (F v)) (hb : ∀ v y, ‖F v y‖ ≤ 1)
    (hw : ∀ v, ∑ i ∈ S v, ‖w v i‖ ≤ B v)
    (hu : ∀ v, δ*B v ≤ ‖∑ i ∈ S v, w v i * F v (x v i)‖) :
    ∃ (ν : ι → ℤ) (W : Finset V) (G : V → X → ℂ),
      W.Nonempty ∧ (Fintype.card V:ℝ) ≤ count (Fintype.card ι) (L * (D:ℝ)) δ * W.card ∧
      (∀ i, |(ν i : ℝ)| ≤ height (Fintype.card ι) (L * (D:ℝ)) (δ/2)) ∧
      (∀ v, LipschitzWith L (G v) ∧ ∀ y, ‖G v y‖ ≤ 1) ∧
      (∀ v i (t : Angle) y, G v ((A i).act t y) = character (ν i • t) * G v y) ∧
      (∀ v (g : X → X) (z : ℂ), (∀ i t y, (A i).act t (g y) = g ((A i).act t y)) →
        (∀ y, F v (g y) = z * F v y) → ∀ y, G v (g y) = z * G v y) ∧
      ∀ v ∈ W, δ*B v/(2*count (Fintype.card ι) (L * (D:ℝ)) δ) ≤
        ‖∑ i ∈ S v, w v i * G v (x v i)‖ := by
  obtain ⟨J,inst,ν,U,hcard,hfreq,hU⟩ := torus A hc hd L (show 0 < δ/2 by positivity)
  let R := count (Fintype.card ι) (L * (D:ℝ)) δ
  have hR : 0 < R := pow_pos (height_pos _ (mul_nonneg L.coe_nonneg D.coe_nonneg)
    (by positivity : 0 < δ/2)) _
  have hgood (v : V) := hU (F v) (hl v) (hb v)
  have pick (v : V) : ∃ j : J, δ*B v/(2*R) ≤
      ‖∑ i ∈ S v, w v i * U j (F v) (x v i)‖ :=
    weighted_component (S v) (w v) (fun i => F v (x v i))
      (fun j i => U j (F v) (x v i)) hδ (hB v) hR hcard (hw v)
      (fun i _ => (hgood v).2.2.2 (x v i)) (hu v)
  choose c hchoose using pick
  obtain ⟨j,W,hn,hm,hconst⟩ := large_colour c hcard
  exact ⟨ν j, W, fun v => U j (F v), hn,hm,hfreq j,fun v => (hgood v).1 j,
    fun v => (hgood v).2.1 j, fun v g z hg hz => (hgood v).2.2.1 g z hg hz j,
    fun v hv => hconst v hv ▸ hchoose v⟩

end Chowla.Vertical
end
end

-- Chowla.LocalLift.QuotientBranch
/-! # The quotient branch of the local lift induction -/

noncomputable section
noncomputable section
namespace Chowla.LocalLift.Orbit
open OAI.Erdos3.CircleFourier
open Vertical
open Transport (Action)

universe u
variable {G J J' : Type*} {X Y : Type u} [PseudoMetricSpace X]
  [Group G] [Group J] [Group J']
  {N Q K P M T : ℕ} {g : G} {L : Action G} {ε : ℝ}
  {D : Orbit G J X} {D' : Orbit G J' Y}
  {C : Problem.{u} → Prop}

def averaged (D : Orbit G J X) (L : Action G) (g : G) (N Q : ℕ)
    (A : IsometricCircleAction X) (ε : ℝ) : (D.problem L g N Q).Case :=
  fun _p b F h => along N b F h ≤ along N b (family A F) h + ε

/-- A single child, no prime exceptions, and no requirement on the
chosen translate other than constancy along each global trajectory. -/
theorem Central.branch (c : Central D D' M)
    (hmetric : D.d = dist) (A : IsometricCircleAction X)
    (horbit : ∀ x y, c.q x = c.q y → ∃ t : Angle, A.act t x = y)
    (hact : ∀ t : Angle, ∃ z : J, D.π z = 1 ∧
      ∀ u n, D.read (z*u) n = A.act t (D.read u n))
    (hk : Q * (M+1) ≤ K) (hc : C (D'.problem L g N K)) :
    (D.problem L g N Q).Branch P N ε T 0 1 C (D.averaged L g N Q A ε) := by
  refine Problem.Branch.singleton _ hc ?_
  rintro p hp b F hF - ⟨h,hh,rfl⟩ hgap
  have htest : LocalSieve.Allowed (X := X) N Q dist F := by rw [← hmetric]; exact hF
  refine c.transfer hk F (family A F) (by rw [hmetric]; exact allowed A htest)
    ?_ ?_ h hh hgap
  · intro n hn x y hxy
    obtain ⟨t,rfl⟩ := horbit x y hxy
    exact (avg_invariant A (F n) t x).symm
  · intro u hu
    obtain ⟨t,hle⟩ := overall_translate A htest (D.read u)
    obtain ⟨z,hz,ha⟩ := hact t
    refine ⟨z * u,by rw [map_mul,hz,hu,one_mul],?_⟩
    rw [show D.read (z*u) = fun n => A.act t (D.read u n) from funext (ha u)]
    exact hle

end Chowla.LocalLift.Orbit
end
end

-- Chowla.LocalLift.Affine
/-! # Extending a rational factor without a prime-sized denominator

Only the cosets of the residual kernel trajectory need agree. An affine
map on natural indices with positive or zero integral coefficients is
enough. Its coefficients can even be chosen below the original period.
-/

noncomputable section
noncomputable section

namespace Chowla.LocalLift

theorem affine_inv {p q : ℕ} (hp : Nat.Prime p) (hq : 0 < q)
    (hqp : q < p) (b : ℕ) :
    ∃ a < q, ∃ c < q, ∀ i : ℕ, a*(b+p*i)+c ≡ i [MOD q] := by
  have hc : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr
    (fun h => hqp.not_ge (Nat.le_of_dvd hq h))
  have : NeZero q := ⟨hq.ne'⟩
  let u := (p : ZMod q)⁻¹
  let v := -(u*b)
  refine ⟨u.val,u.val_lt,v.val,v.val_lt,fun i => ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
  have hu : u * p = 1 := (mul_comm ..).trans (ZMod.coe_mul_inv_eq_one p hc)
  rw [mul_add,← mul_assoc,hu,one_mul]
  unfold v
  ring

namespace Orbit
open Transport (Action)

variable {G J X : Type*} [Group G] [Group J]

/-- Readout of a polynomial trajectory against a right lattice. We
only need functoriality of integer reindexing, and that equality of
cosets is preserved by left multiplication at the same index. -/
structure Affine (D : Orbit G J X) (L : Action G) where
  reindex : ℕ → ℕ → J →* J
  read : ∀ a c h n, D.read (reindex a c h) n = D.read h (a*n+c)
  kernel : ∀ a c h, D.π h = 1 → D.π (reindex a c h) = 1
  proj : ∀ (p : ℕ) (b : Fin p) h, D.π (reindex p b h) = L p b (D.π h)
  left : ∀ u h k n, D.read h n = D.read k n → D.read (u*h) n = D.read (u*k) n

namespace Affine
variable {D : Orbit G J X} {L : Action G} (s : Affine D L) {p : ℕ} (b : Fin p)

def line : J →* J := s.reindex p b

@[simp] lemma read_line (u : J) (i : ℕ) :
    D.read (s.line b u) i = D.read u (b.val+p*i) := by
  rw [line,s.read,add_comm]

@[simp] lemma proj_line (u : J) : D.π (s.line b u) = L p b (D.π u) := s.proj p b u

/-- The smooth extension is the inverse affine substitution. The
projected identity follows from injectivity of the base restriction. -/
theorem smooth {a : J} {A : G} {bound : J → Prop}
    (ha : D.π a = L p b A) (hinj : Function.Injective (L p b))
    (back : ∃ a', s.line b a' = a ∧ bound a') :
    ∃ a', D.π a' = A ∧ s.line b a' = a ∧ bound a' := by
  obtain ⟨a',ha',hb⟩ := back
  exact ⟨a',hinj (by rw [← s.proj_line,ha',ha]),ha',hb⟩

/-- The right factor is first divided by the restriction of a rational
global lift. The affine inverse is used only on this kernel residual. -/
theorem rational {r : J} {R : G} {bound : J → Prop}
    (hp : Nat.Prime p) (hr : D.π r = L p b R)
    (r₀ : J) (hr₀ : D.π r₀ = R)
    (u : J) (hu : (s.line b r₀)⁻¹ * r = u)
    {q : ℕ} (hq : 0 < q) (hqp : q < p)
    (period : ∀ n m, n ≡ m [MOD q] → D.read u n = D.read u m)
    (hb : ∀ a < q, ∀ c < q, bound (r₀ * s.reindex a c u)) :
    ∃ r', D.π r' = R ∧ (∀ i, D.read (s.line b r') i = D.read r i) ∧ bound r' := by
  obtain ⟨a,ha,c,hc,hac⟩ := affine_inv hp hq hqp b.val
  have hker : D.π u = 1 := by
    rw [← hu,map_mul,map_inv,s.proj_line,hr₀,hr,inv_mul_cancel]
  refine ⟨r₀ * s.reindex a c u,?_,?_,hb a ha c hc⟩
  · rw [map_mul,hr₀,s.kernel _ _ _ hker,mul_one]
  intro i
  rw [map_mul]
  have hu' : s.line b r₀ * u = r := by rw [← hu,mul_inv_cancel_left]
  refine Eq.trans ?_ (congrArg (fun h => D.read h i) hu')
  apply s.left
  rw [s.read_line,s.read]
  exact period _ _ (hac i)

end Affine
end Orbit
end Chowla.LocalLift
end
end
