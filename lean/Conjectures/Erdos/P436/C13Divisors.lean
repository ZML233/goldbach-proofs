import Mathlib
import Conjectures.Erdos.P436.C01Levels
import Conjectures.Erdos.P436.C11Lift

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

-- Chowla.Divisors.Laws
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

/-- Forward translation invariance implies the same identity for integer shifts
if one supplies a bounded observation on all of ℤ. -/
lemma I_translate (u : Cut) (b : ℕ) {F : ℤ → ℝ} {C : ℝ}
    (hF : ∀ x, |F x| ≤ C) (a : ℤ) :
    I u b (fun _ n => F ((n:ℤ)+a)) = I u b (fun _ n => F n) := by
  let f : Obs := fun _ n => F ((n:ℤ)+a)
  let g : Obs := fun _ n => F n
  have hf : Bdd f := ⟨C, fun _ _ => hF _⟩
  have hg : Bdd g := ⟨C, fun _ _ => hF _⟩
  change I u b f = I u b g
  rw [← I_shift u b hf (-a).toNat, ← I_shift u b hg a.toNat]
  apply I_congr
  intro X n _ _
  unfold f g
  congr 1
  omega

/-- Push the integer shift onto the residue condition. -/
lemma I_progression (u : Cut) (b : ℕ) {F : ℤ → ℝ} {C : ℝ}
    (hF : ∀ x, |F x| ≤ C) {d : ℕ} (hd : 0 < d) (a : ℤ) :
    I u b (fun _ n => F ((d:ℤ)*n+a)) =
      I u (d*b) (fun _ n => if (d:ℤ) ∣ (n:ℤ)-a then F n else 0) := by
  have hc : 0 ≤ C := (abs_nonneg _).trans (hF 0)
  let g : ℤ → ℝ := fun z => if (d:ℤ) ∣ z-a then F z else 0
  have hg : ∀ z, |g z| ≤ C := by
    intro z
    unfold g
    split
    · exact hF z
    · simpa using hc
  rw [← I_translate u (d*b) hg a]
  simp only [g, add_sub_cancel_right, Int.natCast_dvd_natCast]
  rw [I_dilate u b (fun _ n => F ((n:ℤ)+a)) hd]
  simp only [Int.natCast_mul]

lemma I_mono_time (u : Cut) {a b : ℕ} (hab : a ≤ b) {f : Obs}
    (hf : Bdd f) (h : ∀ X n, 0 ≤ f X n) : I u a f ≤ I u b f := by
  rw [← I_restrict u hab f]
  obtain ⟨C,hC⟩ := hf
  have hc : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  refine I_mono u b ⟨C, fun X n => ?_⟩ ⟨C,hC⟩ (fun X n => ?_)
  · dsimp only
    split
    · exact hC _ _
    · simpa using hc
  · split
    · exact le_rfl
    · exact h _ _

lemma w_eq_card (A : Finset ℕ) (z : ℤ) :
    w A z = ((A.filter (fun p : ℕ => (p:ℤ) ∣ z)).card:ℝ) := by
  simp [w]

lemma I_affine_eq (u : Cut) (b : ℕ) (A : Finset ℕ) {d : ℕ}
    (ha : ∀ p ∈ A, p.Prime) (hd : ∀ p ∈ A, ¬p ∣ d)
    (F : ℝ → ℝ) (C : ℝ) (hF : ∀ z : ℤ, |F (w A z)| ≤ C) (a : ℤ) :
    I u b (fun _ n => F (w A ((d:ℤ)*n+a))) = I u b (fun _ n => F (w A n)) := by
  have hc : Nat.Coprime d (∏ p ∈ A, p) :=
    Nat.Coprime.prod_right (t := A) (s := fun p => p) fun p hp =>
      ((ha p hp).coprime_iff_not_dvd.mpr (hd p hp)).symm
  obtain ⟨x,y,hxy⟩ := hc.isCoprime
  rw [← I_translate u b (F := fun z => F (w A z)) hF (x*a)]
  apply I_congr
  intro X n _ _
  apply congrArg F
  apply sum_congr rfl
  intro p hp
  have hpa : (p : ℤ) ∣ (↑(∏ p ∈ A, p) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem (fun q => q) hp)
  have hdiv : (p:ℤ) ∣ (d:ℤ)*n+a - d*((n:ℤ)+x*a) := by
    have he : (d:ℤ)*n+a - d*((n:ℤ)+x*a) = y*(↑(∏ p ∈ A, p):ℤ)*a := by
      linear_combination -a*hxy
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpa y) a
  have hp' := ((ha p hp).coprime_iff_not_dvd.mpr (hd p hp)).isCoprime
  have hdvd : (p:ℤ) ∣ (d:ℤ)*n+a ↔ (p:ℤ) ∣ (n:ℤ)+x*a :=
    (Int.modEq_iff_dvd.mpr hdiv).symm.dvd_iff.trans
      ⟨hp'.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h d⟩
  simp only [hdvd]

end Chowla.Divisors
end
end

-- Chowla.Divisors.Blocks
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

open Real

/-- A wide geometric prime block. Chebyshev's bounds suffice throughout. -/
def block (x : ℝ) : Finset ℕ := Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊x/16⌋₊

lemma mem_block {x : ℝ} (hx : 0 ≤ x) {p : ℕ} :
    p ∈ block x ↔ p.Prime ∧ x/16 < p ∧ (p:ℝ) ≤ x := by
  simp only [block, mem_sdiff, Nat.mem_primesLE, Nat.le_floor_iff hx,
    Nat.le_floor_iff (show 0 ≤ x/16 by positivity),lt_iff_not_ge]
  tauto

private lemma log_sqrt_le {x : ℝ} (hx : 100000000 ≤ x) : log x ≤ √x / 25 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 10000 ≤ √x := by
    nlinarith only [sq_sqrt hx0.le,sqrt_nonneg x,hx]
  have hsq := sq_sqrt (sqrt_nonneg x)
  have hx2 : 100 ≤ √(√x) := by nlinarith only [hsq,hx1,sqrt_nonneg (√x)]
  have hlog := log_le_sub_one_of_pos (sqrt_pos_of_pos (sqrt_pos_of_pos hx0))
  rw [log_sqrt (sqrt_nonneg x),log_sqrt hx0.le] at hlog
  nlinarith only [hlog,hsq,mul_le_mul_of_nonneg_right hx2 (sqrt_nonneg (√x))]

private lemma theta_gap {x : ℝ} (hx : 100000000 ≤ x) :
    x/8 ≤ Chebyshev.theta x - Chebyshev.theta (x/16) := by
  have hx0 : 0 < x := by linarith
  have h1 := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by positivity)
  rw [log_inv] at h1
  have h2 := log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
  have h3 := log_le_log (show 0 < x+2 by positivity)
    (show x+2 ≤ x^2 by nlinarith)
  rw [log_pow] at h3
  norm_num at h3
  have h4 := log_sqrt_le hx
  have hs := sq_sqrt hx0.le
  have h5 : √x ≤ x := by nlinarith only [hs,hx]
  have h6 := mul_le_mul_of_nonneg_left h4 (sqrt_nonneg x)
  have h7 := mul_le_mul_of_nonneg_left (show 1/2 ≤ log 2 by linarith)
    (show 0 ≤ x-1 by linarith)
  have h8 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ x/16 by positivity)
  linarith only [h3,h4,h5,h6,h7,h8,hs,hx,Chebyshev.theta_ge' (x:=x) (by linarith),
    Chebyshev.theta_le_log4_mul_x (x:=x/16) (by positivity)]

theorem card_block_lower {x : ℝ} (hx : 100000000 ≤ x) :
    x / (8 * log x) ≤ ((block x).card:ℝ) := by
  have hx0 : 0 < x := by linarith
  have hlog := log_pos (show 1 < x by linarith)
  have hsub : Nat.primesLE ⌊x/16⌋₊ ⊆ Nat.primesLE ⌊x⌋₊ := by
    intro p hp
    obtain ⟨hp,hp'⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hp.trans (Nat.floor_mono (by linarith)),hp'⟩
  have he : ∑ p ∈ block x, log p = Chebyshev.theta x - Chebyshev.theta (x/16) := by
    rw [Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE]
    exact eq_sub_of_add_eq (sum_sdiff hsub)
  have hupper : ∑ p ∈ block x, log p ≤ ((block x).card:ℝ)*log x := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp',-,hpx⟩ := (mem_block hx0.le).mp hp
    exact log_le_log (Nat.cast_pos.mpr hp'.pos) hpx
  rw [div_le_iff₀ (by positivity)]
  linarith only [hupper,he,theta_gap hx]

theorem mass_block_lower {x : ℝ} (hx : 100000000 ≤ x) :
    (8 * log x)⁻¹ ≤ mass (block x) := by
  have hx0 : 0 < x := by linarith
  calc
    _ = (x / (8 * log x)) * x⁻¹ := by
      rw [div_eq_mul_inv,mul_comm x,mul_assoc,mul_inv_cancel₀ hx0.ne',mul_one]
    _ ≤ ((block x).card:ℝ) * x⁻¹ :=
      mul_le_mul_of_nonneg_right (card_block_lower hx) (by positivity)
    _ ≤ _ := by
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro p hp
      obtain ⟨hp',-,hpx⟩ := (mem_block hx0.le).mp hp
      exact inv_anti₀ (Nat.cast_pos.mpr hp'.pos) hpx

end Chowla.Divisors
end
end

-- Chowla.Divisors.Supply
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

open Real

lemma submass_exists {A : Finset ℕ} {y : ℝ} (hy : 0 < y) (hA : y ≤ mass A) :
    ∃ S ⊆ A, y ≤ mass S ∧ mass S ≤ y+1 := by
  let B := A.powerset.filter (fun S => y ≤ mass S)
  have hmem {S : Finset ℕ} : S ∈ B ↔ S ⊆ A ∧ y ≤ mass S := by simp [B]
  obtain ⟨S,hS,hmin⟩ := exists_min_image B Finset.card ⟨A,hmem.mpr ⟨Subset.rfl,hA⟩⟩
  obtain ⟨hS',hS''⟩ := hmem.mp hS
  have hn : S.Nonempty := by
    by_contra! h
    simp [h,mass] at hS''
    linarith
  obtain ⟨p,hp⟩ := hn
  have he : mass (S.erase p) < y := by
    by_contra! h
    exact (card_erase_lt_of_mem hp).not_ge (hmin _ (hmem.mpr ⟨(erase_subset _ _).trans hS',h⟩))
  have hs : mass S = mass (S.erase p) + (p:ℝ)⁻¹ := (sum_erase_add _ _ hp).symm
  have hp1 : (p:ℝ)⁻¹ ≤ 1 := by
    rcases Nat.eq_zero_or_pos p with h|h
    · simp [h]
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast h)
  exact ⟨S,hS',hS'',by linarith⟩

lemma harmonic_real (n : ℕ) : (harmonic n:ℝ) = mass (Ioc 0 n) := by
  have he : Ioc 0 n = Icc 1 n := by ext p; simp only [mem_Ioc,mem_Icc]; omega
  simp only [mass,he,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]

lemma mass_le_harmonic {A : Finset ℕ} {Q : ℕ} (ha : ∀ p ∈ A, 0 < p ∧ p ≤ Q) :
    mass A ≤ 1 + log Q := by
  apply le_trans _ (harmonic_le_one_add_log Q)
  rw [harmonic_real]
  exact sum_le_sum_of_subset_of_nonneg (fun p hp => mem_Ioc.mpr (ha p hp)) (fun _ _ _ => by positivity)

private lemma part_harmonic {m : ℕ} (hm : 0 < m) :
    log m - 1 ≤ mass (Ioc m (m*m)) := by
  have hm2 : m ≤ m*m := Nat.le_mul_self m
  have hs : Ioc 0 m ⊆ Ioc 0 (m*m) := fun p hp =>
    mem_Ioc.mpr ⟨(mem_Ioc.mp hp).1, (mem_Ioc.mp hp).2.trans hm2⟩
  have he : Ioc 0 (m*m) \ Ioc 0 m = Ioc m (m*m) := by
    ext n
    simp only [mem_Ioc,mem_sdiff]
    omega
  have hd : mass (Ioc m (m*m)) + mass (Ioc 0 m) = mass (Ioc 0 (m*m)) := by
    rw [← he]
    exact sum_sdiff hs
  have h1 := harmonic_le_one_add_log m
  have h2 := log_add_one_le_harmonic (m*m)
  rw [harmonic_real] at h1 h2
  have h3 : log (↑(m*m:ℕ):ℝ) ≤ log (↑(m*m+1:ℕ):ℝ) :=
    log_le_log (by positivity) (by exact_mod_cast Nat.le_succ _)
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at h3
  linarith

private lemma geometric_disjoint {i j : ℕ} (h : i < j) :
    Disjoint (block (16^i)) (block (16^j)) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  have hu := ((mem_block (by positivity)).mp hp).2.2
  have hl := ((mem_block (by positivity)).mp hq).2.1
  have he := pow_le_pow_right₀ (show 1 ≤ (16:ℝ) by norm_num) (show i+1 ≤ j from h)
  rw [pow_succ] at he
  linarith

private lemma geometric_mass {m : ℕ} (hm : 8 ≤ m) :
    log m - 1 ≤ 120 * mass ((Ioc m (m*m)).biUnion (fun i => block (16^i))) := by
  have hdis : (↑(Ioc m (m*m)) : Set ℕ).PairwiseDisjoint (fun i => block (16^i)) := by
    intro i _ j _ h
    exact (lt_or_gt_of_ne h).elim geometric_disjoint (fun h => (geometric_disjoint h).symm)
  apply (part_harmonic (by omega : 0 < m)).trans
  unfold mass
  rw [sum_biUnion hdis, mul_sum]
  apply sum_le_sum
  intro i hi
  have hi' := (mem_Ioc.mp hi).1
  have hix : (100000000:ℝ) ≤ 16^i := le_trans
    (by norm_num : (100000000:ℝ) ≤ 16^8)
    (pow_le_pow_right₀ (by norm_num) (by omega))
  have hip : 0 < (i:ℝ) := Nat.cast_pos.mpr (by omega)
  apply le_trans _ (mul_le_mul_of_nonneg_left (mass_block_lower hix) (show (0:ℝ) ≤ 120 by norm_num))
  rw [log_pow,← div_eq_mul_inv,le_div_iff₀ (by have := log_pos (show (1:ℝ) < 16 by norm_num); positivity)]
  calc
    _ = 8*log 16 := by field_simp
    _ ≤ _ := by linarith only [log_le_sub_one_of_pos (show (0:ℝ) < 16 by norm_num)]

/-- A prescribed reciprocal mass, confined to the small-prime sector. -/
theorem small_supply {m : ℕ} (hm : 8 ≤ m) {y : ℝ} (hy : 0 < y) (hlog : 120*y ≤ log m-1) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 16^m < p ∧ p ≤ 16^(m*m)) ∧
      y ≤ mass S ∧ mass S ≤ y+1 := by
  obtain ⟨S,hS,hs⟩ := submass_exists hy
    (show y ≤ mass ((Ioc m (m*m)).biUnion (fun i => block (16^i))) by linarith [geometric_mass hm])
  refine ⟨S,?_,hs⟩
  intro p hp
  obtain ⟨i,hi,hp'⟩ := mem_biUnion.mp (hS hp)
  obtain ⟨hp₀,hp₁,hp₂⟩ := (mem_block (by positivity)).mp hp'
  obtain ⟨hi₀,hi₁⟩ := mem_Ioc.mp hi
  have he := pow_le_pow_right₀ (show 1 ≤ (16:ℝ) by norm_num) (show m+1 ≤ i from hi₀)
  rw [pow_succ] at he
  refine ⟨hp₀,?_,?_⟩
  · exact_mod_cast (show (16:ℝ)^m < p by linarith)
  · exact_mod_cast (hp₂.trans (pow_le_pow_right₀ (by norm_num) hi₁))

end Chowla.Divisors
end
end

-- Chowla.Divisors.Subsets
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

def weight (h : Finset ℕ) : ℝ := (↑(∏ p ∈ h, p) : ℝ)⁻¹

lemma weight_nonneg (h : Finset ℕ) : 0 ≤ weight h := by unfold weight; positivity

def elementary (S : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ h ∈ S.powersetCard m, weight h

lemma elementary_nonneg (S : Finset ℕ) (m : ℕ) : 0 ≤ elementary S m :=
  sum_nonneg fun _ _ => weight_nonneg _

@[simp] lemma elementary_zero (S : Finset ℕ) : elementary S 0 = 1 := by
  simp [elementary, weight]

/-- Remove one prime from each subset. The identity keeps both
the exact increment and the cost of avoiding repeated primes. -/
lemma elementary_recurrence (S : Finset ℕ) (m : ℕ) :
    ((m:ℝ)+1) * elementary S (m+1) =
      ∑ h ∈ S.powersetCard m, weight h * mass (S \ h) := by
  have hr : ((m:ℝ)+1) * elementary S (m+1) =
      ∑ h ∈ S.powersetCard (m+1), ∑ _p ∈ h, weight h := by
    rw [elementary, mul_sum]
    refine sum_congr rfl fun h hh => ?_
    rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hh).2, Nat.cast_add, Nat.cast_one]
  rw [hr]
  simp only [mass, mul_sum]
  rw [sum_sigma' (σ := fun _ => ℕ) _ (fun h => h) (fun h _ => weight h),
      sum_sigma' (σ := fun _ => ℕ) _ (fun h => S \ h) (fun h p => weight h * (p:ℝ)⁻¹)]
  refine sum_bij' (fun x _ => ⟨x.1.erase x.2, x.2⟩) (fun x _ => ⟨insert x.2 x.1, x.2⟩)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
  · obtain ⟨h,hp⟩ := mem_sigma.mp hx
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
    apply mem_sigma.mpr
    exact ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hs,
      by rw [card_erase_of_mem hp, hc]; omega⟩, mem_sdiff.mpr ⟨hs hp, notMem_erase _ _⟩⟩
  · obtain ⟨h,hp⟩ := mem_sigma.mp hx
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
    obtain ⟨hp₁,hp₂⟩ := mem_sdiff.mp hp
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hp₁ hs,
      by rw [card_insert_of_notMem hp₂,hc]⟩, mem_insert_self ..⟩
  · obtain ⟨h,hp⟩ := mem_sigma.mp hx
    simp only [insert_erase hp]
  · obtain ⟨h,hp⟩ := mem_sigma.mp hx
    simp only [erase_insert (mem_sdiff.mp hp).2]
  · obtain ⟨h,hp⟩ := mem_sigma.mp hx
    dsimp only [weight]
    rw [← mul_prod_erase _ _ hp, Nat.cast_mul, mul_inv, mul_comm]

lemma elementary_bound_add (S : Finset ℕ) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    elementary S (m+j) ≤ elementary S m * (mass S / m)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih
      (div_nonneg (mass_nonneg _) (Nat.cast_nonneg _)))
    have hp : (0:ℝ) < m := by exact_mod_cast hm
    rw [← mul_div_assoc, le_div_iff₀ hp, mul_comm]
    have hi : (m:ℝ) ≤ ((m+j : ℕ):ℝ)+1 := by push_cast; linarith [(Nat.cast_nonneg (α:=ℝ) j)]
    refine (mul_le_mul_of_nonneg_right hi (elementary_nonneg S (m+j+1))).trans ?_
    rw [elementary_recurrence, elementary, sum_mul]
    refine sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg h)
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p _ _ => by positivity)

lemma elementary_lower (S : Finset ℕ) {m : ℕ} (hm : 0 < m)
    (hS : 2 ≤ mass S) (hp : ∀ p ∈ S, m ≤ p) :
    ((m:ℝ)⁻¹)^m ≤ elementary S m := by
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  suffices ∀ k : ℕ, k ≤ m → ((m:ℝ)⁻¹)^k ≤ elementary S k from this m le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : ((k:ℝ)+1) ≤ m := by exact_mod_cast hk
    rw [pow_succ, ← div_eq_mul_inv, div_le_iff₀ hmr, mul_comm]
    refine (ih (by omega)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk' (elementary_nonneg S (k+1)))
    rw [elementary_recurrence, elementary]
    refine sum_le_sum fun h hh => ?_
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hh
    have ha : mass h ≤ 1 := by
      refine (sum_le_card_nsmul h (fun p => (p:ℝ)⁻¹) ((m:ℝ)⁻¹)
        (fun p hph => ?_)).trans ?_
      · simpa using one_div_le_one_div_of_le hmr (show (m:ℝ) ≤ p from by exact_mod_cast hp p (hs hph))
      · rw [nsmul_eq_mul, hc, ← div_eq_mul_inv, div_le_one hmr]
        exact_mod_cast (show k ≤ m by omega)
    have he : mass (S \ h) + mass h = mass S := sum_sdiff hs
    exact le_mul_of_one_le_right (weight_nonneg _) (by linarith)

end Chowla.Divisors
end
end

-- Chowla.Divisors.Rare
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

/-- The expected number of size-m subsets of S dividing a random integer. -/
lemma I_factorial (u : Cut) (b : ℕ) (S : Finset ℕ) (m : ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    I u b (fun _ n => ∑ h ∈ S.powersetCard m,
      if (∏ p ∈ h, p) ∣ n then (1:ℝ) else 0) = b * elementary S m := by
  rw [I_sum u b _ (fun h : Finset ℕ => fun _ n =>
    if (∏ p ∈ h, p) ∣ n then (1:ℝ) else 0) (fun h _ => Swap.bdd_dvd _),
    elementary, mul_sum]
  exact sum_congr rfl fun h hh => Swap.I_dvd u b
    (prod_pos fun p hp => (hS p ((mem_powersetCard.mp hh).1 hp)).pos)

lemma prod_dvd_of_primes {h : Finset ℕ} {n : ℕ}
    (hp : ∀ p ∈ h, p.Prime) (hd : ∀ p ∈ h, p ∣ n) : (∏ p ∈ h, p) ∣ n := by
  rw [← Int.natCast_dvd_natCast, Nat.cast_prod]
  exact prod_dvd_of_coprime (s := fun p : ℕ => (p:ℤ))
    (fun p hp' q hq hn => ((Nat.coprime_primes (hp p hp') (hp q hq)).mpr hn).isCoprime)
    (fun p hp' => Int.natCast_dvd_natCast.mpr (hd p hp'))

lemma bdd_flag (P : ℕ → Prop) [DecidablePred P] :
    Bdd fun _ n => if P n then (1:ℝ) else 0 := by
  refine ⟨1, fun _ _ => ?_⟩
  dsimp only
  split <;> simp

lemma I_rare (u : Cut) (b : ℕ) (S : Finset ℕ) (m : ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    I u b (fun _ n => if (m:ℝ) ≤ w S n then (1:ℝ) else 0) ≤ b * elementary S m := by
  rw [← I_factorial u b S m hS]
  refine I_mono u b (bdd_flag _) (bdd_sum _ (fun h : Finset ℕ => fun _ n =>
    if (∏ p ∈ h, p) ∣ n then (1:ℝ) else 0) (fun h _ => Swap.bdd_dvd _)) ?_
  intro X n
  split
  · rename_i h
    rw [w_eq_card] at h
    have hc : m ≤ #(S.filter fun p : ℕ => (p:ℤ) ∣ n) := by exact_mod_cast h
    obtain ⟨T,hT,hcard⟩ := exists_subset_card_eq hc
    have hm : T ∈ S.powersetCard m := mem_powersetCard.mpr
      ⟨hT.trans (filter_subset _ _), hcard⟩
    have hdvd : (∏ p ∈ T, p) ∣ n :=
      prod_dvd_of_primes (fun p hp => hS p (mem_filter.mp (hT hp)).1)
        (fun p hp => Int.natCast_dvd_natCast.mp (mem_filter.mp (hT hp)).2)
    have he := single_le_sum (s := S.powersetCard m)
      (f := fun h => if (∏ p ∈ h, p) ∣ n then (1:ℝ) else 0)
      (fun _ _ => by split <;> simp) hm
    rw [ite_eq_left hdvd] at he
    exact he
  · exact sum_nonneg fun _ _ => by split <;> simp

/-- The rare-event bound can be used for an arbitrary predicate lying over the tail. -/
lemma I_rare_sub (u : Cut) (b : ℕ) (S : Finset ℕ) (m : ℕ)
    (hS : ∀ p ∈ S, p.Prime) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ n, P n → (m:ℝ) ≤ w S n) :
    I u b (fun _ n => if P n then (1:ℝ) else 0) ≤ b * elementary S m := by
  refine (I_mono u b (bdd_flag P) (bdd_flag _) ?_).trans (I_rare u b S m hS)
  intro X n
  by_cases hp : P n
  · simp [hp, h n hp]
  · rw [ite_eq_right hp]
    split <;> simp

/-- On a rare unweighted set, at most U marked rows can contribute
at one common output. The shift may be chosen differently for each row. -/
lemma sum_rare (u : Cut) (b : ℕ) (A S : Finset ℕ) {Q : ℕ}
    (hA : ∀ d ∈ A, 0 < d ∧ d < 2*Q)
    (hS : ∀ p ∈ S, p.Prime) (m : ℕ) (a : ℕ → ℤ)
    (P : ℤ → Prop) [DecidablePred P] {U : ℝ} (hU : 0 ≤ U)
    (hrare : ∀ z, P z → (m:ℝ) ≤ w S z)
    (hcap : ∀ z, P z →
      (∑ d ∈ A, if (d:ℤ) ∣ z - a d then (1:ℝ) else 0) ≤ U) :
    (∑ d ∈ A, I u b (fun _ n => if P ((d:ℤ)*n+a d) then (1:ℝ) else 0))
      ≤ U * ((2*Q*b:ℕ) : ℝ) * elementary S m := by
  let H : ℕ → Obs := fun d _ n =>
    if (d:ℤ) ∣ (n:ℤ)-a d then if P n then 1 else 0 else 0
  have hH (d : ℕ) : Bdd (H d) := by
    refine ⟨1, fun _ _ => ?_⟩
    unfold H
    split_ifs <;> simp
  let F (z : ℤ) := if P z then (1:ℝ) else 0
  have hF (z : ℤ) : |F z| ≤ 1 := by unfold F; split <;> simp
  calc
    _ ≤ ∑ d ∈ A, I u (2*Q*b) (H d) := by
      apply sum_le_sum
      intro d hd
      change I u b (fun _ n => F ((d:ℤ)*n+a d)) ≤ _
      rw [I_progression u b hF (hA d hd).1 (a d)]
      exact I_mono_time u (Nat.mul_le_mul_right _ (hA d hd).2.le) (hH d)
        (fun _ _ => by unfold F; split_ifs <;> simp)
    _ = I u (2*Q*b) (fun X n => ∑ d ∈ A, H d X n) :=
      (I_sum u _ _ _ (fun d _ => hH d)).symm
    _ ≤ I u (2*Q*b) (fun _ n => U * F n) := by
      apply I_mono u _ (bdd_sum _ _ (fun d _ => hH d))
        ((bdd_const U).mul ⟨1, fun _ n => hF n⟩)
      intro X n
      by_cases hp : P n
      · simpa only [H, F, ite_eq_left hp, mul_one] using hcap _ hp
      · simp [H, F, hp]
    _ ≤ _ := by
      rw [I_const_mul u _ _ (show Bdd (fun _ n => F n) from ⟨1, fun _ n => hF n⟩), mul_assoc U]
      exact mul_le_mul_of_nonneg_left (I_rare_sub u (2*Q*b) S m hS (fun n => P n)
        (fun n h => hrare _ h)) hU

end Chowla.Divisors
end
end

-- Chowla.Divisors.Scales
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

open Real Filter

def slope : ℝ := 1 / 100000
def rate : ℝ := slope / 10

lemma rate_pos : 0 < rate := by norm_num [rate,slope]

def order (x : ℝ) := ⌊exp (x/10)⌋₊
def lower (x γ : ℝ) := ⌊(slope - 2*γ)*x⌋₊
def upper (x γ : ℝ) := ⌈(slope + 2*γ)*x⌉₊
def bot (x γ : ℝ) := exp ((rate-γ)*x^2)
def top (x γ : ℝ) := exp ((rate+γ)*x^2)

structure Ready (D : ℕ) (γ δ x : ℝ) : Prop where
  Dpos : 0 < D
  gpos : 0 < γ
  gsmall : γ < rate
  dpos : 0 < δ
  xbig : 200000 ≤ x
  dx : (16:ℝ)*D ≤ x
  gx : 100 ≤ γ*x
  lg : log x + 1 ≤ γ*x
  freq : 1 ≤ δ * γ^2 * x
  dec : 3 ≤ δ * x
  rare : -log δ ≤ x

variable {D Q : ℕ} {γ δ x : ℝ}

lemma Ready.xpos (H : Ready D γ δ x) : 0 < x := by linarith only [H.xbig]

theorem eventually_ready (hD : 0 < D) (hg : 0 < γ) (hgr : γ < rate) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, Ready D γ δ x := by
  filter_upwards [eventually_ge_atTop (200000:ℝ),eventually_ge_atTop (16*(D:ℝ)),
    (tendsto_id.const_mul_atTop hg).eventually_ge_atTop 100,
    (tendsto_sqrt_atTop.const_mul_atTop hg).eventually_ge_atTop 2,
    (tendsto_id.const_mul_atTop (show 0 < δ*γ^2 by positivity)).eventually_ge_atTop 1,
    (tendsto_id.const_mul_atTop hδ).eventually_ge_atTop 3,
    eventually_ge_atTop (-log δ)] with x hx hd h1 h2 h3 h4 h5
  refine ⟨hD,hg,hgr,hδ,hx,hd,h1,?_,h3,h4,h5⟩
  have hx0 : 0 < x := by linarith only [hx]
  have hlog := log_le_sub_one_of_pos (sqrt_pos_of_pos hx0)
  rw [log_sqrt hx0.le] at hlog
  have hv := mul_le_mul_of_nonneg_right h2 (sqrt_nonneg x)
  rw [mul_assoc γ,← sq,sq_sqrt hx0.le] at hv
  linarith only [hv,hlog]

lemma Ready.m_lower (H : Ready D γ δ x) : exp (x/10) / 2 ≤ (order x:ℝ) := by
  have h : exp (x/10) < (order x:ℝ)+1 := Nat.lt_floor_add_one _
  linarith only [h,H.xbig,add_one_le_exp (x/10)]

lemma order_bound (x : ℝ) : (order x:ℝ) ≤ exp (x/10) :=
  Nat.floor_le (exp_pos _).le

lemma Ready.mpos (H : Ready D γ δ x) : 0 < order x :=
  Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) H.m_lower)

lemma Ready.log_m (H : Ready D γ δ x) :
    x/10-1 ≤ log (order x) ∧ log (order x) ≤ x/10 := by
  have hl := log_le_log (by positivity) H.m_lower
  rw [log_div (exp_pos _).ne' (by norm_num),log_exp] at hl
  refine ⟨by linarith only [hl,log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)],?_⟩
  exact (log_le_iff_le_exp (Nat.cast_pos.mpr H.mpos)).mpr (order_bound x)

lemma Ready.x_le_m (H : Ready D γ δ x) : x ≤ (order x:ℝ) := by
  rw [← log_le_log_iff H.xpos (Nat.cast_pos.mpr H.mpos)]
  have h := mul_le_mul_of_nonneg_right H.gsmall.le H.xpos.le
  unfold rate slope at h
  linarith only [h,H.log_m.1,H.lg,H.xpos]

lemma Ready.m_big (H : Ready D γ δ x) : 8 ≤ order x ∧ D ≤ order x := by
  constructor
  · exact_mod_cast (show (8:ℝ) ≤ order x by linarith only [H.x_le_m,H.xbig])
  · exact_mod_cast (show (D:ℝ) ≤ order x by linarith only [H.x_le_m,H.dx,H.xpos])

lemma Ready.supply (H : Ready D γ δ x) :
    2 ≤ slope*x ∧ slope*x+1 ≤ x ∧ 120*(slope*x) ≤ log (order x) - 1 := by
  unfold slope
  constructor
  · linarith only [H.xbig]
  constructor
  · linarith only [H.xbig]
  · linarith only [H.xbig,H.log_m.1]

lemma Ready.left (H : Ready D γ δ x) :
    (slope-3*γ)*x ≤ (lower x γ:ℝ) ∧ (lower x γ:ℝ)+1+γ*x ≤ slope*x := by
  have h0 : 0 ≤ slope-2*γ := by have := H.gsmall; unfold rate at this; linarith [H.gpos]
  unfold lower
  constructor
  · linarith only [H.gx,Nat.lt_floor_add_one ((slope-2*γ)*x)]
  · linarith only [H.gx,Nat.floor_le (mul_nonneg h0 H.xpos.le)]

lemma Ready.right (H : Ready D γ δ x) :
    slope*x+1+γ*x ≤ (upper x γ:ℝ) ∧ (upper x γ:ℝ) ≤ (slope+3*γ)*x ∧ upper x γ ≤ order x := by
  have h0 : 0 ≤ slope+2*γ := by unfold slope; have := H.gpos; positivity
  unfold upper
  constructor
  · linarith only [H.gx,Nat.le_ceil ((slope+2*γ)*x)]
  constructor
  · linarith only [H.gx,Nat.ceil_lt_add_one (mul_nonneg h0 H.xpos.le)]
  · apply Nat.ceil_le.mpr
    exact (mul_le_of_le_one_left H.xpos.le
      (by have := H.gsmall; unfold rate slope at *; linarith only [this])).trans H.x_le_m

end Chowla.Divisors
end
end

-- Chowla.Divisors.Thresholds
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

open Real Filter
variable {D Q : ℕ} {γ δ x : ℝ}

lemma Ready.upper_cap (H : Ready D γ δ x) :
    ((order x + upper x γ:ℕ):ℝ)^(upper x γ) * exp (2*x) * 16 ≤ top x γ := by
  have hm := H.mpos
  have he : ((order x + upper x γ:ℕ):ℝ) ≤ 2 * (order x:ℝ) := by exact_mod_cast
    (show order x + upper x γ ≤ 2 * order x by have := H.right.2.2; omega)
  have hg := log_le_log (by positivity) he
  rw [log_mul (by norm_num) (by positivity)] at hg
  have h₁ : log ((order x + upper x γ:ℕ):ℝ) ≤ 1 + x/10 := by
    linarith only [hg,H.log_m.2,log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hl : (upper x γ:ℝ) ≤ x := H.right.2.1.trans
    (mul_le_of_le_one_left H.xpos.le (by have := H.gsmall; unfold rate slope at *; linarith only [this]))
  unfold top
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_exp]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ upper x γ by positivity)
  have h₃ := mul_le_mul_of_nonneg_right H.right.2.1 H.xpos.le
  have h₄ := mul_le_mul_of_nonneg_right H.gx H.xpos.le
  unfold rate
  linarith only [h₂,h₃,h₄,hl,H.xbig,log_le_sub_one_of_pos (show (0:ℝ) < 16 by norm_num)]

lemma Ready.rare_cap (H : Ready D γ δ x) (hQ : 1 < Q) (hx : x = log (log Q)) :
    bot x γ * (16 * D * log Q) * (x / (order x:ℝ))^(lower x γ) ≤ δ := by
  have hD := H.Dpos
  have hm := H.mpos
  have hxp := H.xpos
  have hQ1 : (1:ℝ) < Q := by exact_mod_cast hQ
  have hlog := log_pos hQ1
  have hn : γ*x - x/10 ≤ 0 := by
    have hg := mul_le_mul_of_nonneg_right H.gsmall.le hxp.le
    unfold rate slope at hg
    linarith only [hg,hxp]
  have hr₁ : log x - log (order x) ≤ γ*x - x/10 := by linarith only [H.log_m.1,H.lg]
  have hr₂ := mul_le_mul_of_nonneg_left hr₁ (show (0:ℝ) ≤ lower x γ by positivity)
  have hr₃ := mul_le_mul_of_nonpos_right H.left.1 hn
  have hr₄ := mul_le_mul_of_nonneg_right H.gx H.xpos.le
  have hr₅ := log_le_sub_one_of_pos (show 0 < (16:ℝ)*D by positivity)
  unfold bot
  rw [← log_le_log_iff (by positivity) H.dpos,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_div (by positivity) (by positivity),log_exp,← hx]
  unfold rate slope
  unfold slope at hr₃
  linarith only [hr₂,hr₃,hr₄,hr₅,H.dx,H.rare,H.xbig,sq_nonneg (γ*x)]

lemma Ready.freq_cap (H : Ready D γ δ x) {s : ℝ} (hs : s ≤ x) :
    s / (γ*x)^2 ≤ δ := by
  have := H.xpos
  have := H.gpos
  rw [div_le_iff₀ (by positivity)]
  linarith only [hs,mul_le_mul_of_nonneg_right H.freq H.xpos.le]

lemma Ready.extra_cap (H : Ready D γ δ x) {s : ℝ} (hs : s ≤ 1 + exp x) :
    (1 + s) / exp (2*x) ≤ δ := by
  have he := add_one_le_exp x
  have hx := H.xpos
  have hd := H.dpos
  rw [div_le_iff₀ (exp_pos _), two_mul,exp_add,← mul_assoc]
  have h₁ : 3 ≤ δ*exp x := H.dec.trans
    (mul_le_mul_of_nonneg_left (by linarith only [he]) hd.le)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (exp_pos x).le
  linarith only [hs,he,hx,h₂]

lemma Ready.allowance (H : Ready D γ δ x) (hQ : 1 < Q) (hx : x = log (log Q)) :
    log (16 * D * log Q * (order x:ℝ)^(order x)) ≤ (log Q)^(1/5:ℝ) * x := by
  have hm := H.mpos
  have hD := H.Dpos
  have hQ1 : (1:ℝ) < Q := by exact_mod_cast hQ
  have hlog := log_pos hQ1
  have hd := log_le_sub_one_of_pos (show 0 < (16:ℝ)*D by positivity)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,rpow_def_of_pos hlog,← hx]
  have h₂ := mul_le_mul_of_nonneg_left H.log_m.2
    (show 0 ≤ (order x:ℝ) by positivity)
  have h₃ : (order x:ℝ) ≤ exp (x*(1/5)) :=
    (order_bound x).trans (exp_le_exp.mpr (by linarith only [H.xpos]))
  have h₄ := add_one_le_exp (x*(1/5))
  have h₅ : (3:ℝ) ≤ exp (x*(1/5)) := by linarith only [H.xbig,h₄]
  linarith only [h₂,hd,H.dx,H.xpos,mul_le_mul_of_nonneg_right h₃ H.xpos.le,
    mul_le_mul_of_nonneg_right h₅ H.xpos.le]

end Chowla.Divisors
end
end

-- Chowla.MarkedGraph.Phases
noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

variable {ι : Type*} [Fintype ι] {P U : Finset ℕ} {Q η δ σ : ℝ}
  {X h j : ℕ} {z : ι → ℕ} {f : ι → ℕ → ℂ}

def bundle (c : ι → ℂ) (f : ι → ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ i, c i * f i n

def phase (w : ℂ) := conj w / ‖w‖

theorem phase_unit (w : ℂ) : ‖phase w‖ ≤ 1 := by
  by_cases hw : w = 0
  · simp [phase,hw]
  rw [phase,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    RCLike.norm_conj,div_self (norm_ne_zero_iff.mpr hw)]

theorem phase_eq (w : ℂ) : phase w * w = ‖w‖ := by
  rw [phase,div_mul_eq_mul_div,mul_comm (conj w),Complex.mul_conj']
  by_cases hw : w = 0
  · simp [hw]
  rw [sq,mul_div_cancel_right₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hw)]

omit [Fintype ι] in theorem Blocks.contained (a : Scale X h Q) (b : Blocks X h z) (i : ι) :
    Ico (z i) (z i+h) ⊆ Ico 1 (3*X) := by
  have h₁ := a.hx
  have h₂ := b.extent i
  have h₃ := a.xpos
  exact Ico_subset_Ico (by omega) (by omega)

theorem Blocks.global (a : Scale X h Q) (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) (c : ι → ℂ)
    {n : ℕ} (hn : bundle c f n ≠ 0) :
    X ≤ n ∧ n < 3*X := by
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hn
  have h₁ := hf i n (right_ne_zero_of_mul hi)
  have h₂ := b.extent i
  have h₃ := a.hx
  omega

variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]

theorem Blocks.total_eq (a : Scale X h Q) (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) (c : ι → ℂ) :
    total P U j X (bundle c f) = ∑ i, c i * score P U j h (z i) (f i) := by
  unfold total bundle score
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [mul_left_comm _ (c i)]
  apply Eq.symm
  apply sum_subset (b.contained a i)
  intro n _ hn
  have he : f i n = 0 := by
    by_contra hf'
    exact hn (mem_Ico.mpr (hf i n hf'))
  simp [he]

theorem Blocks.aligned (a : Scale X h Q) (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) :
    ∃ c : ι → ℂ, (∀ i, ‖c i‖ ≤ 1) ∧
      ‖total P U j X (bundle c f)‖ = ∑ i, ‖score P U j h (z i) (f i)‖ := by
  refine ⟨fun i => phase (score P U j h (z i) (f i)), fun _ => phase_unit _,?_⟩
  rw [b.total_eq a hf]
  simp only [phase_eq,← Complex.ofReal_sum]
  exact Complex.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)

theorem score_lower (a : Scale X h Q) (hδ : 0 < δ) (hσ : 0 < σ)
    (hv : δ * height X h ≤ Fintype.card ι)
    (hb : ∀ i, σ*h ≤ ‖score P U j h (z i) (f i)‖) :
    (δ*σ/100) * X ≤ ∑ i, ‖score P U j h (z i) (f i)‖ := by
  have hh := a.hpos
  apply le_trans _ (sum_le_sum (s := univ) (fun i _ => hb i))
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right hv (by positivity))
  unfold height position
  exact le_of_eq (by field_simp)

theorem Blocks.weighted (act : Acts U) (a : Scale X h Q) (b : Blocks X h z) (g : Primes P U Q)
    (hf : ∀ i, Supported (z i) h (f i)) (hη : 0 < η)
    (hb : η * X ≤ ∑ i, ‖score P U j h (z i) (f i)‖) :
    ∃ c : ι → ℂ, (∀ i, ‖c i‖ ≤ 1) ∧
      η^2 * X * (U.card:ℝ)^2 ≤ 16*Q * energy (length X Q) (ν P j) U (bundle c f) := by
  obtain ⟨c,hc,he⟩ := b.aligned (P := P) (U := U) (j := j) a hf
  have hs (n : ℕ) (hn : 3*X ≤ n) : bundle c f n = 0 := by
    by_contra hz
    exact (b.global a hf c hz).2.not_ge hn
  exact ⟨c,hc,energy_lower act a g hs hη (hb.trans_eq he.symm)⟩

end Chowla.MarkedGraph
end
end

-- Chowla.OrbitReduction.Triangular
/-! # Triangularity for a single lattice correction

We use the filtration by Lie layers on the whole polynomial Lie algebra.
A right correction in layer k affects the logarithm additively in the
quotient by layer k+1, coefficient by coefficient.
-/

noncomputable section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.VectorPolynomial
namespace Chowla.OrbitReduction

variable {M σ : Type*} [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
  {F : NilpotentLieFiltration M s} {w : σ → ℕ}

theorem log_mul_remainder (p q : F.PolynomialOrbit w) {k : ℕ}
    (h : ∀ α, coefficients q.log α ∈ F.layer k) (α : σ →₀ ℕ) :
    coefficients (p*q).log α - (coefficients p.log α + coefficients q.log α) ∈
      F.layer (k+1) := by
  let P : NilpotentLieFiltration (VectorPolynomial σ ℚ M) s := F.polynomialFiltration
  have hp : p.log ∈ P.layer 1 := by rw [P.one_eq_top]; exact Submodule.mem_top
  have hq : q.log ∈ P.layer k := h
  have hr := lieBCH_sub_add_mem P.lowerCentralSeries_eq_bot
    (P.layerIdeal (k+1)) p.log q.log (by
      change ⁅p.log, q.log⁆ ∈ P.layer (k+1)
      simpa only [Nat.add_comm 1 k] using P.lie_mem hp hq)
  change (p*q).log - (p.log + q.log) ∈ F.polynomialLayer (k+1) at hr
  simpa only [map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply] using hr α

/-- A monomial in a single adapted direction gives a valid orbit. -/
def shift (F : NilpotentLieFiltration M s) (w : σ → ℕ) (α : σ →₀ ℕ)
    (v : M) (h : v ∈ F.layer (Finsupp.weight w α)) : F.PolynomialOrbit w :=
  polynomialOrbitOfLog (monomial α v)
    ((F.mem_adaptedSubmodule w _).mp (F.monomial_mem_adaptedSubmodule w α h))

@[simp] theorem shift_log (α : σ →₀ ℕ) (v : M)
    (h : v ∈ F.layer (Finsupp.weight w α)) :
    (shift F w α v h).log = monomial α v := rfl

theorem eval_shift (α : σ →₀ ℕ) (v : M)
    (h : v ∈ F.layer (Finsupp.weight w α)) (x : σ → ℤ) :
    (F.polynomialOrbitEval w x (shift F w α v h)).coord =
      (α.prod fun i n => x i ^ n) • v := by
  rw [polynomialOrbitEval_coord, shift_log, eval_monomial]
  simp only [Finsupp.prod, ← Int.cast_pow, ← Int.cast_prod, Int.cast_smul_eq_zsmul]

end Chowla.OrbitReduction
end
end

-- Chowla.OrbitReduction.Axis
/-! # Reducing one coordinate without changing earlier coordinates -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.VectorPolynomial
namespace Chowla.OrbitReduction

variable {M σ : Type*} [LieRing M] [LieAlgebra ℚ M] [Module ℝ M] {s d : ℕ}
  {F : NilpotentLieFiltration M s} {w : σ → ℕ}
  {b : Basis (Fin d) ℝ M} {Γ : Subgroup F.Group} {ω : Fin d → ℕ} {B : ℝ}

/-- A sorted basis indexed by layer, with a common step along all axes
contained in the given subgroup. -/
structure Grid (F : NilpotentLieFiltration M s) (b : Basis (Fin d) ℝ M)
    (Γ : Subgroup F.Group) (ω : Fin d → ℕ) (B : ℝ) : Prop where
  pos : 0 < B
  sorted : Monotone ω
  enters : ∀ j (t : ℝ), t • b j ∈ F.layer (ω j)
  zero : ∀ k j, ω j < k → ∀ v ∈ F.layer k, b.repr v j = 0
  step : ∀ (j : Fin d) (n : ℤ), (⟨((n:ℝ)*B) • b j⟩ : F.Group) ∈ Γ

def Same (Γ : Subgroup F.Group) (p q : F.PolynomialOrbit w) : Prop :=
  ∀ x : σ → ℤ, (QuotientGroup.mk (F.polynomialOrbitEval w x p) : F.Group ⧸ Γ) =
    QuotientGroup.mk (F.polynomialOrbitEval w x q)

def coord (b : Basis (Fin d) ℝ M) (p : F.PolynomialOrbit w) (α : σ →₀ ℕ) (j : Fin d) :=
  b.repr (coefficients p.log α) j

omit [Module ℝ M] in
theorem Same.trans {p q r : F.PolynomialOrbit w} (h : Same Γ p q) (h' : Same Γ q r) :
    Same Γ p r := fun x => (h x).trans (h' x)

omit [Module ℝ M] in
theorem Same.refl (Γ : Subgroup F.Group) (p : F.PolynomialOrbit w) :
    Same Γ p p := fun _ => rfl

theorem round_coeff (hB : 0 < B) (t : ℝ) : ∃ z : ℤ, |t + (z:ℝ) * B| ≤ B := by
  refine ⟨-⌊t/B⌋,?_⟩
  rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg]
  have h := (le_div_iff₀ hB).mp (Int.floor_le (t/B))
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith [(div_lt_iff₀ hB).mp (Int.lt_floor_add_one (t/B))]

namespace Grid

theorem coord_mul (H : Grid F b Γ ω B) (p q : F.PolynomialOrbit w)
    {j i : Fin d} (h : ∀ α, coefficients q.log α ∈ F.layer (ω j))
    (hi : i ≤ j) (α : σ →₀ ℕ) :
    coord b (p*q) α i = coord b p α i + coord b q α i := by
  have hz := H.zero (ω j + 1) i (Nat.lt_succ_of_le (H.sorted hi))
    _ (log_mul_remainder p q h α)
  rw [map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply] at hz
  exact sub_eq_zero.mp hz

theorem same_shift (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w)
    (j : Fin d) (z : ℤ) (α : σ →₀ ℕ)
    (hv : ((z:ℝ)*B) • b j ∈ F.layer (Finsupp.weight w α)) :
    Same Γ (p * shift F w α (((z:ℝ)*B) • b j) hv) p := by
  intro x
  rw [map_mul]
  apply QuotientGroup.mk_mul_of_mem
  let m := α.prod fun i n => x i ^ n
  have he : F.polynomialOrbitEval w x (shift F w α (((z:ℝ)*B) • b j) hv) =
      (⟨(((m*z:ℤ):ℝ)*B) • b j⟩ : F.Group) := by
    apply NilpotentLieBCHGroup.ext
    rw [eval_shift]
    change m • (((z:ℝ)*B) • b j) = (((m*z:ℤ):ℝ)*B) • b j
    rw [← Int.cast_smul_eq_zsmul ℝ m, Int.cast_mul, mul_assoc, mul_smul (m:ℝ)]
  rw [he]
  exact H.step _ _

/-- One correction controls one monomial in a chosen coordinate.
It preserves all earlier coordinates and all other monomials in this one. -/
theorem move (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w)
    (j : Fin d) (α : σ →₀ ℕ) :
    ∃ q : F.PolynomialOrbit w, Same Γ q p ∧ |coord b q α j| ≤ B ∧
      ∀ β i, i ≤ j → (i ≠ j ∨ β ≠ α) → coord b q β i = coord b p β i := by
  classical
  by_cases hw : Finsupp.weight w α ≤ ω j
  · obtain ⟨z,hz⟩ := round_coeff H.pos (coord b p α j)
    let v := ((z:ℝ)*B) • b j
    have hv : v ∈ F.layer (ω j) := H.enters j _
    let r := shift F w α v (F.antitone hw hv)
    have hr : ∀ β, coefficients r.log β ∈ F.layer (ω j) :=
      F.monomial_mem_polynomialLayer _ α hv
    refine ⟨p*r,H.same_shift p j z α _,?_,?_⟩
    · rw [H.coord_mul p r hr le_rfl α]
      simpa [coord,r,v] using hz
    · intro β i hi h
      rw [H.coord_mul p r hr hi β]
      suffices hzero : coord b r β i = 0 by rw [hzero,add_zero]
      by_cases hβ : β = α
      · have hij := h.resolve_right (not_not.mpr hβ)
        simp [coord,r,v,hβ,hij]
      · simp [coord,r,hβ]
  · refine ⟨p,Same.refl Γ p,?_,fun _ _ _ _ => rfl⟩
    have h := (F.adapted_iff_coefficients w p.log).mp p.adapted α
    rw [coord,H.zero _ _ (lt_of_not_ge hw) _ h,abs_zero]
    exact H.pos.le

end Grid
end Chowla.OrbitReduction
end
end

-- Chowla.OrbitReduction.Reduce
/-! # Simultaneous reduction of all polynomial coefficients

At each basis index we correct the finite support of the current logarithm.
The support can change after a correction. The triangular identities show
that earlier basis indices stay fixed and that no new monomials appear at
the current index.
-/

noncomputable section
noncomputable section
open Module Finset OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.VectorPolynomial
namespace Chowla.OrbitReduction.Grid

variable {M σ : Type*} [LieRing M] [LieAlgebra ℚ M] [Module ℝ M] {s d : ℕ}
  {F : NilpotentLieFiltration M s} {w : σ → ℕ}
  {b : Basis (Fin d) ℝ M} {Γ : Subgroup F.Group} {ω : Fin d → ℕ} {B : ℝ}

theorem adjust (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w)
    (j : Fin d) (S : Finset (σ →₀ ℕ)) :
    ∃ q : F.PolynomialOrbit w, Same Γ q p ∧ (∀ α ∈ S, |coord b q α j| ≤ B) ∧
      ∀ β i, i ≤ j → (i ≠ j ∨ β ∉ S) → coord b q β i = coord b p β i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨p,Same.refl Γ p,by simp,fun _ _ _ _ => rfl⟩
  | @insert α S hα ih =>
    obtain ⟨p',hp',ha,hb⟩ := ih
    obtain ⟨q,hq,hqα,hq'⟩ := H.move p' j α
    refine ⟨q,hq.trans hp',?_,?_⟩
    · intro β hβ
      rcases mem_insert.mp hβ with h | h
      · exact h.symm ▸ hqα
      · rw [hq' _ _ le_rfl (.inr (fun he => hα (he ▸ h)))]
        exact ha β h
    · intro β i hi h
      rw [hq' _ _ hi (h.imp_right (fun hn he => hn (mem_insert.mpr (.inl he))))]
      exact hb _ _ hi (h.imp_right (fun hn he => hn (mem_insert.mpr (.inr he))))

theorem adjust_row (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w) (j : Fin d) :
    ∃ q : F.PolynomialOrbit w, Same Γ q p ∧ (∀ α, |coord b q α j| ≤ B) ∧
      ∀ β i, i < j → coord b q β i = coord b p β i := by
  classical
  obtain ⟨q,hq,hb,hu⟩ := H.adjust p j (coefficients p.log).support
  refine ⟨q,hq,?_,fun β i hi => hu _ _ hi.le (.inl hi.ne)⟩
  intro α
  by_cases ha : α ∈ (coefficients p.log).support
  · exact hb _ ha
  · rw [hu _ _ le_rfl (.inr ha),coord,Finsupp.notMem_support_iff.mp ha]
    simpa only [map_zero,Finsupp.zero_apply,abs_zero] using H.pos.le

theorem adjust_first (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w)
    (n : ℕ) (hn : n ≤ d) :
    ∃ q : F.PolynomialOrbit w, Same Γ q p ∧
      ∀ α (j : Fin d), j.val < n → |coord b q α j| ≤ B := by
  induction n with
  | zero => exact ⟨p,Same.refl Γ p,fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨p',hp',h⟩ := ih (Nat.le_of_succ_le hn)
    let j : Fin d := ⟨n,hn⟩
    obtain ⟨q,hq,hj,he⟩ := H.adjust_row p' j
    refine ⟨q,hq.trans hp',?_⟩
    intro α i hi
    rcases (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)) with hlt | hr
    · rw [he _ _ (show i < j from hlt)]
      exact h α i hlt
    · rw [show i = j from Fin.ext hr]
      exact hj α

theorem reduce (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w) :
    ∃ q : F.PolynomialOrbit w, Same Γ q p ∧ ∀ α j, |coord b q α j| ≤ B := by
  obtain ⟨q,hq,h⟩ := H.adjust_first p d le_rfl
  exact ⟨q,hq,fun α j => h α j j.isLt⟩

end Chowla.OrbitReduction.Grid
end
end

-- Chowla.OrbitReduction.Integral
/-! # A common integral step along every adapted basis direction

When replacing the given rational basis by an adapted one, clear the finitely
many rational change-of-basis entries with one positive integer. Only the
inner grid of the input lattice is needed.
-/

noncomputable section
noncomputable section
open Module OAI.Erdos3
open scoped TensorProduct
namespace Chowla.OrbitReduction

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s d l : ℕ} (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L)
  (Γ : Subgroup F.Group)

def gridStep (b : Basis (Fin d) ℚ L) (l : ℕ) : ℕ :=
  l * arrayDenominator (fun ji : Fin d × ι => e.repr (b ji.1) ji.2)

theorem axes (hl : 0 < l) (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (b : Basis (Fin d) ℚ L) :
    let B := gridStep e b l
    0 < B ∧ ∀ (j : Fin d) (n : ℤ), (⟨((n:ℚ) * (B:ℚ)) • b j⟩ : F.Group) ∈ Γ := by
  classical
  let q : Fin d × ι → ℚ := fun ji => e.repr (b ji.1) ji.2
  refine ⟨Nat.mul_pos hl (arrayDenominator_pos q),?_⟩
  intro j n
  apply (bchSubgroupCoordinates_repr e Γ _).mp
  apply hin
  refine ⟨fun i => n * clearedArray q (j,i),?_⟩
  funext i
  change e.equivFun (((n:ℚ) * ((l * arrayDenominator q : ℕ):ℚ)) • b j) i = _
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, Basis.equivFun_apply,
    Int.cast_mul, clearedArray_cast, Nat.cast_mul]
  change _ = l * ((n:ℚ) * ((arrayDenominator q:ℚ) * e.repr (b j) i))
  ring

theorem real_axes (hl : 0 < l) (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (b : Basis (Fin d) ℚ L) :
    let B : ℝ := gridStep e b l
    0 < B ∧ ∀ (j : Fin d) (n : ℤ),
      (⟨((n:ℝ) * B) • (b.baseChange ℝ) j⟩ : F.realification.Group) ∈
        Γ.map NilpotentLieBCHGroup.realificationHom := by
  let B := gridStep e b l
  obtain ⟨hB,h⟩ := axes F e Γ hl hin b
  refine ⟨Nat.cast_pos.mpr hB, ?_⟩
  intro j n
  refine ⟨_, h j n, ?_⟩
  apply NilpotentLieBCHGroup.ext
  change rationalLieInclusion (((n:ℚ) * (B:ℚ)) • b j) = ((n:ℝ) * (B:ℝ)) • (b.baseChange ℝ) j
  rw [map_smul, ← algebraMap_smul ℝ ((n:ℚ) * (B:ℚ))]
  simp only [map_mul, map_intCast, map_natCast, rationalLieInclusion_apply,
    Basis.baseChange_apply]

omit [Fintype ι] in
theorem real_layer (b : Basis (Fin d) ℚ L) (ω : Fin d → ℕ)
    (h : ∀ k, F.layer k = Submodule.span ℚ (b '' {j | k ≤ ω j})) (k : ℕ) :
    (F.realLayer k).toSubmodule = Submodule.span ℝ ((b.baseChange ℝ) '' {j | k ≤ ω j}) := by
  change (F.layer k).baseChange ℝ = _
  rw [h, Submodule.baseChange_span, Set.image_image]
  congr 2
  funext j
  exact (Basis.baseChange_apply ℝ b j).symm

theorem grid_for_basis (hl : 0 < l) (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (b : Basis (Fin d) ℚ L) (ω : Fin d → ℕ) (hsort : Monotone ω)
    (h : ∀ k, F.layer k = Submodule.span ℚ (b '' {j | k ≤ ω j})) :
    Grid F.realification (b.baseChange ℝ) (Γ.map NilpotentLieBCHGroup.realificationHom)
      ω (gridStep e b l) := by
  obtain ⟨hB,hstep⟩ := real_axes F e Γ hl hin b
  refine ⟨hB,hsort,?_,?_,hstep⟩
  · intro j t
    change t • (b.baseChange ℝ) j ∈ (F.realLayer (ω j)).toSubmodule
    rw [real_layer F b ω h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,by simp,rfl⟩)
  · intro k j hj v hv
    change v ∈ (F.realLayer k).toSubmodule at hv
    rw [real_layer F b ω h, (b.baseChange ℝ).mem_span_image] at hv
    by_contra hne
    exact (not_le_of_gt hj) (hv (Finsupp.mem_support_iff.mpr hne))

theorem exists_grid (hl : 0 < l) (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) :
    ∃ (b : Basis (Fin (finrank ℚ L)) ℚ L) (ω : Fin (finrank ℚ L) → ℕ) (B : ℝ),
      Grid F.realification (b.baseChange ℝ)
        (Γ.map NilpotentLieBCHGroup.realificationHom) ω B := by
  let : FiniteDimensional ℚ L := Module.Finite.of_basis e
  obtain ⟨b,ω,hsort,_,h⟩ := F.exists_sorted_adapted_basis
  exact ⟨b,ω,_,grid_for_basis F e Γ hl hin b ω hsort h⟩

end Chowla.OrbitReduction
end
end

-- Chowla.OrbitReduction.Bounded
/-! # Uniform reduction for polynomial orbits in a rational filtered group

The bound depends only on the original rational model and its inner grid.
It is independent of the number of parameters and their weights.
-/

noncomputable section
noncomputable section
open Module Finset OAI.Erdos3 OAI.Erdos3.VectorPolynomial
namespace Chowla.OrbitReduction

theorem basis_transfer {ι κ M : Type*} [Fintype ι] [Fintype κ] [AddCommGroup M]
    [Module ℝ M] (b : Basis κ ℝ M) (e : Basis ι ℝ M) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : M, (∀ j, |b.repr v j| ≤ B) → ∀ i, |e.repr v i| ≤ C := by
  classical
  let f : ι → ℝ := fun i => ∑ j, B * |e.repr (b j) i|
  have hp (i : ι) : 0 ≤ f i :=
    sum_nonneg (fun j _ => mul_nonneg hB.le (abs_nonneg _))
  have hsum := sum_nonneg (s := univ) (fun i _ => hp i)
  refine ⟨1 + ∑ i, f i, by linarith, ?_⟩
  intro v h i
  have hu : f i ≤ ∑ k, f k := single_le_sum (fun k _ => hp k) (mem_univ i)
  refine le_trans ?_ (show f i ≤ 1 + ∑ k, f k by linarith)
  change |e.coord i v| ≤ f i
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h j) (abs_nonneg _)

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s l : ℕ} (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L)
  (Γ : Subgroup F.Group)

/-- Right multiplication by integer-valued polynomial corrections produces
a representative with every logarithmic coefficient in a fixed box. -/
theorem exists_bounded_representative (hl : 0 < l)
    (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ : Type*} (w : σ → ℕ) (p : F.realification.PolynomialOrbit w),
      ∃ q : F.realification.PolynomialOrbit w,
        Same (Γ.map NilpotentLieBCHGroup.realificationHom) q p ∧
          ∀ α i, |(e.baseChange ℝ).repr (coefficients q.log α) i| ≤ C := by
  obtain ⟨b,ω,B,h⟩ := exists_grid F e Γ hl hin
  obtain ⟨C,hC,hv⟩ := basis_transfer (b.baseChange ℝ) (e.baseChange ℝ) h.pos
  refine ⟨C,hC,?_⟩
  intro σ w p
  obtain ⟨q,hq,hq'⟩ := h.reduce p
  exact ⟨q,hq,fun α => hv _ (hq' α)⟩

end Chowla.OrbitReduction
end
end

-- Chowla.OrbitReduction.Net
/-! # The coefficient reduction input for polynomial wave nets -/

noncomputable section
noncomputable section
open Module OAI.Erdos3
namespace Chowla.OrbitReduction

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s l : ℕ} (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L)
  (Γ : Subgroup F.Group)

theorem reduction (hl : 0 < l) (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) :
    OrbitNet.Reduction F.realification (Γ.map NilpotentLieBCHGroup.realificationHom)
      (e.baseChange ℝ) := by
  obtain ⟨C,hC,h⟩ := exists_bounded_representative F e Γ hl hin
  refine ⟨C,hC,?_⟩
  intro g
  obtain ⟨g',hg',hb⟩ := h (fun _ : Unit => 1) g
  exact ⟨g',fun t => hg' (fun _ => t),hb⟩

end Chowla.OrbitReduction
end
end

-- Chowla.OrbitNet.Reduced
/-! # Entropy for a fixed rational polynomial-orbit family

A single inner lattice grid is enough to bound the coefficients.
The dimensions, basis, and observable remain fixed. -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.OrbitNet

variable {L ι : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s l : ℕ}
  (G : NilpotentLieFiltration L s) (e : Module.Basis ι ℚ L) (Λ : Subgroup G.Group)

/-- A logarithmic bound in the word length and reciprocal accuracy, for
the right-translation estimate on a fixed quotient. -/
theorem grid_labels (hl : 0 < l)
    (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Λ)
    (F : G.realification.Group ⧸ (Λ.map NilpotentLieBCHGroup.realificationHom) → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ a b : G.realification.Group,
      ‖F (QuotientGroup.mk a) - F (QuotientGroup.mk b)‖ ≤ K * relativeSize G e a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1/η)) ∧
        ∃ code : Orbit G.realification → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h →
            ‖F (point G.realification (Λ.map NilpotentLieBCHGroup.realificationHom) x t) - F (point G.realification (Λ.map NilpotentLieBCHGroup.realificationHom) y t)‖ ≤ η :=
  coordinate_labels G (Λ.map NilpotentLieBCHGroup.realificationHom) e F (OrbitReduction.reduction G e Λ hl hin) hK hF

end Chowla.OrbitNet
end
end

-- Chowla.OrbitNet.Metric
/-! # Passing from the quotient metric to the polynomial coordinates -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal

namespace Chowla.OrbitNet

variable {L ι : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s l : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (G : NilpotentLieFiltration L s) (e : Module.Basis ι ℚ L)

theorem translated_bound (Γ : Subgroup G.realification.Group)
    (hΓ : IsClosed (Γ : Set G.realification.Group)) (F : G.realification.Group ⧸ Γ → ℂ)
    {K : ℝ≥0} (hF : letI := quotientMetricSpace (e.baseChange ℝ) Γ hΓ; LipschitzWith K F)
    (a b : G.realification.Group) :
    ‖F (QuotientGroup.mk a) - F (QuotientGroup.mk b)‖ ≤ (K:ℝ)*relativeSize G e a b := by
  let := rightMetricSpace (hnil := G.realification.lowerCentralSeries_eq_bot) (e.baseChange ℝ)
  let := quotientMetricSpace (e.baseChange ℝ) Γ hΓ
  have hmk := quotientMetricSpace_lipschitz_mk (e.baseChange ℝ) Γ hΓ
  have hl : LipschitzWith K (fun x : G.realification.Group => F (QuotientGroup.mk x)) := by
    simpa only [mul_one, Function.comp_def] using hF.comp hmk
  rw [← dist_eq_norm]
  exact (hl.dist_le_mul a b).trans (mul_le_mul_of_nonneg_left
    (dist_le_coordinateL2Norm_mul_inv (e.baseChange ℝ) a b) K.coe_nonneg)

variable (Λ : Subgroup G.Group)

theorem metric_labels (hl : 0 < l)
    (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Λ)
    (hout : bchSubgroupCoordinates e Λ ⊆ denominatorGrid l)
    (F : G.realification.Group ⧸ (Λ.map NilpotentLieBCHGroup.realificationHom) → ℂ) {K : ℝ≥0}
    (hF : letI := realificationQuotientMetricSpace e Λ l hl hout; LipschitzWith K F) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1/η)) ∧
        ∃ code : Orbit G.realification → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h →
            ‖F (point G.realification (Λ.map NilpotentLieBCHGroup.realificationHom) x t) - F (point G.realification (Λ.map NilpotentLieBCHGroup.realificationHom) y t)‖ ≤ η :=
  grid_labels G e Λ hl hin F K.coe_nonneg
    (translated_bound G e (Λ.map NilpotentLieBCHGroup.realificationHom) (realification_subgroup_closed_discrete e Λ l hl hout).1 F hF)

end Chowla.OrbitNet
end
end

-- Chowla.OrbitNet.Native
/-! # Entropy of the univariate orbits on a fixed rational nilmanifold -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct NNReal

namespace Chowla.OrbitNet

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

/-- One Lipschitz observable on the fixed space gives a family over all
polynomial orbits, with a logarithmic bound on the number of bits needed
to specify any initial segment up to uniform error η. -/
theorem orbit_labels (D : RationalFilteredNilmanifold L s d)
    (F : D.Space → ℂ) {K : ℝ≥0} (hF : letI := D.metricSpace; LipschitzWith K F) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1/η)) ∧
        ∃ code : Orbit D.filtration.realification → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h →
            ‖F (point D.filtration.realification D.realLattice x t) -
              F (point D.filtration.realification D.realLattice y t)‖ ≤ η :=
  metric_labels D.filtration D.basis D.lattice D.grid_pos D.inner_grid D.outer_grid F hF

end Chowla.OrbitNet
end
end

-- Chowla.Abelian.Parts
/-! # A initial segment form of discrete summation by parts

A smooth multiplier of bounded variation can be removed on one initial segment.
We use the same estimate both for the recursive inverse Weyl bound and
to remove the smooth remainder from a synchronized logarithmic phase.
-/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Abelian

theorem prefix_of_variation (a v : ℕ → ℂ) (N : ℕ) {V : ℝ}
    (hv : ∀ n, ‖v n‖ ≤ 1)
    (hV : ∑ i ∈ range N, ‖v (i+1) - v i‖ ≤ V) :
    ∃ m ≤ N, ‖∑ i ∈ range N, v i * a i‖ ≤
      (1+V) * ‖∑ i ∈ range m, a i‖ := by
  let A (m : ℕ) := ∑ i ∈ range m, a i
  obtain ⟨m,hm,hmax⟩ := exists_max_image (range (N+1)) (fun m => ‖A m‖)
    (nonempty_range_iff.mpr (by omega))
  have hbound (j : ℕ) (hj : j ≤ N) : ‖A j‖ ≤ ‖A m‖ :=
    hmax j (mem_range.mpr (by omega))
  refine ⟨m,Nat.le_of_lt_succ (mem_range.mp hm),?_⟩
  have hparts := sum_range_by_parts v a N
  simp only [smul_eq_mul] at hparts
  rw [hparts, add_mul, one_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hv _)).trans (hbound N le_rfl)
  calc
    _ ≤ ∑ i ∈ range (N-1), ‖(v (i+1)-v i) * A (i+1)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range (N-1), ‖v (i+1)-v i‖ * ‖A m‖ := by
      refine sum_le_sum fun i hi => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbound _ (by have := mem_range.mp hi; omega))
        (norm_nonneg _)
    _ ≤ V * ‖A m‖ := by
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hV) (norm_nonneg _)
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => norm_nonneg _

theorem prefix_interval (a v : ℕ → ℂ) {l r : ℕ} {V : ℝ} (hl : l ≤ r)
    (hv : ∀ n, ‖v n‖ ≤ 1)
    (hV : ∑ i ∈ range (r-l), ‖v (l+(i+1)) - v (l+i)‖ ≤ V) :
    ∃ t, l ≤ t ∧ t ≤ r ∧ ‖∑ i ∈ Ico l r, v i * a i‖ ≤
      (1+V) * ‖∑ i ∈ Ico l t, a i‖ := by
  obtain ⟨m,hm,he⟩ := prefix_of_variation (fun i => a (l+i)) (fun i => v (l+i))
    (r-l) (fun i => hv _) hV
  refine ⟨l+m,by omega,by omega,?_⟩
  rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  exact he

end Chowla.Abelian
end
end

-- Chowla.Abelian.Residues
/-! # Choosing a large residue sum

Reducing a weighted sum to one progression costs at most its period.
Keeping the initial point of the progression explicit lets the inverse
Weyl estimate control the leading coefficient without interpolation.
-/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Abelian

def runs (N d a : ℕ) := if a < N then (N-1-a)/d + 1 else 0

variable {N d a j : ℕ} {B : ℝ} {ψ f : ℕ → ℂ}

lemma mem_runs (hd : 0 < d) :
    j < runs N d a ↔ a + d*j < N := by
  rw [runs]
  split
  · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd,Nat.mul_comm j]
    omega
  · omega

lemma runs_le (hd : 0 < d) : runs N d a ≤ N := by
  by_contra! h
  have hm := (mem_runs hd).mp h
  have ht := Nat.le_mul_of_pos_left N hd
  omega

lemma class_eq (hd : 0 < d) (ha : a < d) (hp : Function.Periodic ψ d) (f : ℕ → ℂ) :
    (∑ n ∈ range N with n % d = a, ψ n * f n) =
      ψ a * ∑ j ∈ range (runs N d a), f (a+d*j) := by
  rw [mul_sum]
  symm
  refine sum_bij (fun j _ => a+d*j) ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_runs hd).mp (mem_range.mp hj)),
      by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he)
  · intro n hn
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
    have he : a + d*(n/d) = n := by rw [← h₂,Nat.mod_add_div]
    exact ⟨n/d,mem_range.mpr ((mem_runs hd).mpr (by rw [he];exact mem_range.mp h₁)),he⟩
  · intro j _
    have hp' : ψ (a+d*j) = ψ a := by
      simpa only [nsmul_eq_mul,Nat.cast_id,Nat.mul_comm j] using hp.nsmul j a
    rw [hp']

theorem norm_unit_sum (hf : ∀ i, ‖f i‖ ≤ 1) (N : ℕ) : ‖∑ n ∈ range N, f n‖ ≤ N := by
  calc
    _ ≤ ∑ n ∈ range N, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ range N, (1:ℝ) := sum_le_sum fun n _ => hf n
    _ = _ := by simp

theorem large_class (hd : 0 < d) (hdB : (d:ℝ) ≤ B)
    (hp : Function.Periodic ψ d) (hu : ∀ n, ‖ψ n‖ ≤ 1) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hs : (N:ℝ) ≤ B * ‖∑ n ∈ range N, ψ n * f n‖) :
    ∃ a < d, ∃ L ≤ N, (N:ℝ) ≤ B^2 * L ∧
      (L:ℝ) ≤ B^2 * ‖∑ j ∈ range L, f (a+d*j)‖ := by
  have hb := (Nat.cast_nonneg d : (0:ℝ) ≤ d).trans hdB
  let G (a : ℕ) := ‖∑ j ∈ range (runs N d a), f (a+d*j)‖
  obtain ⟨a,ha,hmax⟩ := exists_max_image (range d) G (nonempty_range_iff.mpr hd.ne')
  have hs' : (N:ℝ) ≤ B^2 * G a := by
    have he := sum_fiberwise_of_maps_to (s := range N) (t := range d)
      (g := fun n => n % d) (fun n _ => mem_range.mpr (Nat.mod_lt n hd))
      (fun n => ψ n * f n)
    refine hs.trans ?_
    rw [← he,sq,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hb
    calc
      _ ≤ ∑ t ∈ range d, ‖∑ n ∈ range N with n % d = t, ψ n * f n‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _t ∈ range d, G a := by
        refine sum_le_sum fun t ht => ?_
        rw [class_eq hd (mem_range.mp ht) hp,norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hu t)).trans (hmax t ht)
      _ = (d:ℝ) * G a := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hdB (norm_nonneg _)
  exact ⟨a,mem_range.mp ha,_,runs_le hd,hs'.trans (mul_le_mul_of_nonneg_left
    (norm_unit_sum (fun n => hf (a+d*n)) _) (sq_nonneg B)),(Nat.cast_le.mpr
      (runs_le hd)).trans hs'⟩

end Chowla.Abelian
end
end
