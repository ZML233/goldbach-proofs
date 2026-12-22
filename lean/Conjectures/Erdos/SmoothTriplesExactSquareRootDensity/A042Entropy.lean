import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A020Law
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A021Entropy
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A026Sieve

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Entropy.Haar
/-! # Residue averages over a complete period -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Erase
open scoped BigOperators
namespace ArrayChowla.Entropy.Haar

/-- The value depends only on the residue class modulo q. -/
def Depends (q : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ x y, x ≡ y [MOD q] → f x = f y

variable {ι : Type*} {m n : ℕ} {f g : ℕ → ℝ}

theorem Depends.of_dvd (h : Depends m f) (hd : m ∣ n) : Depends n f :=
  fun x y he => h x y (he.of_dvd hd)

theorem Depends.const (q : ℕ) (c : ℝ) : Depends q (fun _ => c) :=
  fun _ _ _ => rfl

theorem Depends.mul (h : Depends m f) (h' : Depends m g) :
    Depends m (fun z => f z * g z) := by
  intro x y he
  exact congrArg₂ (· * ·) (h x y he) (h' x y he)

theorem Depends.map (h : Depends m f) (F : ℝ → ℝ) :
    Depends m (fun z => F (f z)) := fun x y he => congrArg F (h x y he)

theorem Depends.shift (h : Depends m f) (v : ℕ) : Depends m (fun z => f (z + v)) :=
  fun _ _ he => h _ _ (he.add_right v)

theorem Depends.prod (S : Finset ι) {q : ι → ℕ} {F : ι → ℕ → ℝ}
    (h : ∀ i ∈ S, Depends (q i) (F i)) : Depends (∏ i ∈ S, q i) (fun z => ∏ i ∈ S, F i z) :=
  fun x y he => prod_congr rfl fun i hi => h i hi x y (he.of_dvd (dvd_prod_of_mem _ hi))

theorem Depends.mark (q : ℕ) : Depends q (Erase.mark q) := by
  intro x y he
  simp only [Erase.mark, Nat.dvd_iff_mod_eq_zero, show x % q = y % q from he]

theorem Depends.exclusion (q : ℕ) : Depends q (Entropy.exclusion q) := by
  intro x y he
  simp only [Entropy.exclusion, Nat.dvd_iff_mod_eq_zero, show x % q = y % q from he]

/-- Uniform residue average at a positive period. -/
def mean (M : ℕ) [NeZero M] (F : ℕ → ℝ) : ℝ := 𝔼 z : ZMod M, F z.val

variable (M : ℕ) [NeZero M]

@[simp] theorem mean_const (c : ℝ) : mean M (fun _ => c) = c :=
  Fintype.expect_const _

theorem mean_add (f g : ℕ → ℝ) :
    mean M (fun z => f z + g z) = mean M f + mean M g := expect_add_distrib _ _ _

theorem mean_sub (f g : ℕ → ℝ) :
    mean M (fun z => f z - g z) = mean M f - mean M g := expect_sub_distrib _ _ _

theorem mean_mul_const (f : ℕ → ℝ) (c : ℝ) :
    mean M (fun z => f z * c) = mean M f * c := (expect_mul _ _ _).symm

theorem mean_const_mul (c : ℝ) (f : ℕ → ℝ) :
    mean M (fun z => c * f z) = c * mean M f := (mul_expect _ _ _).symm

theorem mean_sum (S : Finset ι) (F : ι → ℕ → ℝ) :
    mean M (fun z => ∑ i ∈ S, F i z) = ∑ i ∈ S, mean M (F i) :=
  expect_sum_comm _ _ _

theorem mean_mono (h : ∀ z, f z ≤ g z) : mean M f ≤ mean M g :=
  expect_le_expect (fun z _ => h z.val)

theorem mean_nonneg (h : ∀ z, 0 ≤ f z) : 0 ≤ mean M f :=
  (mean_const M 0).symm.le.trans (mean_mono M h)

theorem mean_shift (h : Depends M f) (v : ℕ) :
    mean M (fun z => f (z + v)) = mean M f := by
  apply Fintype.expect_equiv (Equiv.addRight (v : ZMod M))
  intro z
  refine h _ _ ((ZMod.natCast_eq_natCast_iff _ _ _).mp ?_)
  simp

theorem mean_mark {p : ℕ} (hd : p ∣ M) : mean M (mark p) = 1 := by
  have hp : 0 < p := Nat.pos_of_dvd_of_pos hd (NeZero.pos _)
  let : NeZero p := ⟨hp.ne'⟩
  let L := (ZMod.castHom hd (ZMod p)).toAddMonoidHom
  have hm (z : ZMod M) : mark p z.val = (if L z = 0 then (1 : ℝ) else 0) * p := by
    have he : p ∣ z.val ↔ L z = 0 := by
      rw [← ZMod.natCast_eq_zero_iff]
      change ((z.val : ZMod p) = 0) ↔ (ZMod.castHom hd (ZMod p) z = 0)
      simp only [ZMod.castHom_apply, ZMod.cast_eq_val]
    simp only [mark, he, ite_mul, one_mul, zero_mul]
  simp only [mean, hm, ← expect_mul, Sieve.expect_hom_value L (ZMod.castHom_surjective hd)
    (0 : ZMod p), ZMod.card]
  exact inv_mul_cancel₀ (by positivity)

theorem mean_exclusion {p : ℕ} (hp : p.Prime) (hd : p ∣ M) :
    mean M (exclusion p) = 1 := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpos : (0 : ℝ) < p := by positivity
  have hm : exclusion p = fun z =>
      (1 - mark p z * (p : ℝ)⁻¹) * (1 - (p : ℝ)⁻¹)⁻¹ := by
    funext z
    by_cases h : p ∣ z <;> simp [exclusion, mark, h, hpos.ne']
  rw [hm, mean_mul_const, mean_sub, mean_const, mean_mul_const, mean_mark M hd, one_mul]
  exact mul_inv_cancel₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp')).ne'

private theorem cast_agree {p : ℕ} (hd : p ∣ M) {x y : ZMod M}
    (he : ZMod.castHom hd (ZMod p) x = ZMod.castHom hd (ZMod p) y) :
    x.val ≡ y.val [MOD p] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa only [ZMod.castHom_apply, ZMod.cast_eq_val] using he

/-- Use the CRT idempotent to translate just one block of residues. -/
theorem mean_mul (hm : m ∣ M) (hn : n ∣ M) (hc : m.Coprime n)
    (hf : Depends m f) (hg : Depends n g) :
    mean M (fun z => f z * g z) = mean M f * mean M g := by
  obtain ⟨d, h1, h0⟩ := Nat.chineseRemainder hc 1 0
  have h1' : (d : ZMod m) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
  have h0' : (d : ZMod n) = 0 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h0
  have hf' (x y : ZMod M) : f (x + d • y).val = f (x + y).val := by
    apply hf
    apply cast_agree M hm
    simp only [nsmul_eq_mul, map_add, map_mul, map_natCast, h1', one_mul]
  have hg' (x y : ZMod M) : g (x + d • y).val = g x.val := by
    apply hg
    apply cast_agree M hn
    simp only [nsmul_eq_mul, map_add, map_mul, map_natCast, h0', zero_mul, add_zero]
  have h (y : ZMod M) :
      (𝔼 x, f (x+y).val * g x.val) = 𝔼 x : ZMod M, f x.val * g x.val := by
    simpa only [hf', hg'] using
      Sieve.expect_translate (fun x : ZMod M => f x.val * g x.val) (d • y)
  unfold mean
  calc
    _ = 𝔼 y : ZMod M, 𝔼 x, f (x+y).val * g x.val := by simp only [h, Fintype.expect_const]
    _ = 𝔼 x : ZMod M, 𝔼 y, f (x+y).val * g x.val := expect_comm _ _ _
    _ = _ := by
      have ht (x : ZMod M) : (𝔼 y, f (x+y).val) = 𝔼 y : ZMod M, f y.val :=
        Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
      simp only [← expect_mul, ht, ← mul_expect]

omit [NeZero M] in
theorem prod_dvd {q : ι → ℕ} (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hd : ∀ i, q i ∣ M) (S : Finset ι) : (∏ i ∈ S, q i) ∣ M := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi]
    have hcop : (q i).Coprime (∏ j ∈ S, q j) :=
      Nat.Coprime.prod_right (fun j hj => hc (fun he => hi (he ▸ hj)))
    exact hcop.mul_dvd_of_dvd_of_dvd (hd i) ih

theorem mean_prod {q : ι → ℕ} {F : ι → ℕ → ℝ}
    (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hd : ∀ i, q i ∣ M) (hf : ∀ i, Depends (q i) (F i)) (S : Finset ι) :
    mean M (fun z => ∏ i ∈ S, F i z) = ∏ i ∈ S, mean M (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hcop : (q i).Coprime (∏ j ∈ S, q j) :=
      Nat.Coprime.prod_right (fun j hj => hc (fun he => hi (he ▸ hj)))
    simp only [prod_insert hi]
    rw [mean_mul M (hd i) (prod_dvd M hc hd S) hcop (hf i)
      (Depends.prod S (fun j _ => hf j)), ih]

end ArrayChowla.Entropy.Haar
end
end

-- Chowla.Entropy.Period
/-! # Transfer of complete-period expectations to the ordinary law -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Entropy.Haar

theorem Depends.bdd {M : ℕ} [NeZero M] {f : ℕ → ℝ} (hf : Depends M f) :
    Bdd fun _ n => f n := by
  refine ⟨∑ z : ZMod M, |f z.val|, fun _ n => ?_⟩
  have h : f n = f (n : ZMod M).val := hf _ _ (by simp [Nat.ModEq, ZMod.val_natCast])
  dsimp only
  rw [h]
  exact single_le_sum (f := fun z : ZMod M => |f z.val|) (fun _ _ => abs_nonneg _)
    (mem_univ (n : ZMod M))

/-- Shift invariance averages the original function over a complete period. -/
theorem I_eq_mean (u : Cut) (k M : ℕ) [NeZero M] {f : ℕ → ℝ} (hf : Depends M f) :
    I u k (fun _ n => f n) = k * mean M f := by
  have he (n : ℕ) : (𝔼 z : ZMod M, f (n + z.val)) = mean M f := by
    simpa only [mean, Nat.add_comm n] using (mean_shift M hf n)
  calc
    _ = 𝔼 z : ZMod M, I u k (fun _ n => f (n+z.val)) := by
      simp only [I_shift u k hf.bdd, Fintype.expect_const]
    _ = I u k (fun _ n => 𝔼 z : ZMod M, f (n+z.val)) :=
      (I_expect u k univ (fun z : ZMod M => fun _ n => f (n+z.val))
        (fun z _ => (hf.shift z.val).bdd)).symm
    _ = _ := by simp only [he, I_const]

theorem mean_of_dvd {m M : ℕ} [NeZero m] [NeZero M] {f : ℕ → ℝ}
    (hd : m ∣ M) (hf : Depends m f) : mean M f = mean m f := by
  let L := (ZMod.castHom hd (ZMod m)).toAddMonoidHom
  have he (z : ZMod M) : f z.val = f (L z).val := by
    apply hf
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
    change (z.val : ZMod m) = ZMod.castHom hd (ZMod m) z
    simp only [ZMod.castHom_apply, ZMod.cast_eq_val]
  unfold mean
  rw [← Sieve.expect_hom L (ZMod.castHom_surjective hd) (fun z => f z.val)]
  exact expect_congr rfl fun z _ => he z

end ArrayChowla.Entropy.Haar
end
end

-- Chowla.Entropy.BinMean
/-! # Arithmetic of a single bin -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Erase ArrayChowla.Rows
open scoped BigOperators
namespace ArrayChowla.Entropy

variable {T : Type*} [Fintype T] [DecidableEq T] {r : T → ℕ}

theorem extra_flags (r : T → ℕ) (t : T) :
    Flags ((univ.erase t).image r) (fun z => extra r z t) := by
  intro x y h
  have he (s : T) (hs : s ∈ univ.erase t) : r s ∣ x ↔ r s ∣ y :=
    h (r s) (mem_image_of_mem _ hs)
  unfold extra extraMark
  refine congrArg (_ * ·) <| sum_congr rfl fun s hs => ?_
  have hm : mark (r s) x = mark (r s) y := by simp only [mark, he s hs]
  dsimp only
  rw [hm]
  refine congrArg (_ * ·) <| prod_congr rfl fun j hj => ?_
  simp only [exclusion, he j (mem_erase.mp hj).2]

theorem binWeight_flags (r : T → ℕ) :
    Flags (univ.image r) (binWeight r) := by
  intro x y h
  unfold binWeight
  refine congrArg (_ * ·) <| sum_congr rfl fun t ht => ?_
  have he : extra r x t = extra r y t :=
    extra_flags r t _ _ fun p hp => h p (image_mono r (erase_subset _ _) hp)
  simp only [he, mark, h (r t) (mem_image_of_mem _ ht)]

namespace Haar

theorem of_flags {S : Finset ℕ} {F : ℕ → ℝ} {m : ℕ}
    (h : Flags S F) (hd : ∀ p ∈ S, p ∣ m) : Depends m F := by
  intro x y he
  refine h x y fun p hp => ?_
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
    show x % p = y % p from he.of_dvd (hd p hp)]

theorem depends_extra (r : T → ℕ) (t : T) :
    Depends (∏ i ∈ univ.erase t, r i) (fun z => extra r z t) := by
  refine of_flags (extra_flags r t) (fun p hp => ?_)
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
  exact dvd_prod_of_mem _ hi

theorem depends_binWeight (r : T → ℕ) : Depends (∏ i, r i) (binWeight r) := by
  refine of_flags (binWeight_flags r) (fun p hp => ?_)
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
  exact dvd_prod_of_mem _ hi

variable (M : ℕ) [NeZero M]

theorem mean_extra (hp : ∀ i, (r i).Prime) (hi : Function.Injective r)
    (hd : ∀ i, r i ∣ M) (hm : 2 ≤ Fintype.card T) (t : T) :
    mean M (fun z => extra r z t) = 1 := by
  have hc : Pairwise (fun i j => (r i).Coprime (r j)) :=
    fun i j h => (Nat.coprime_primes (hp i) (hp j)).mpr (hi.ne h)
  have hmain (s : T) :
      mean M (fun z => mark (r s) z * ∏ j ∈ (univ.erase t).erase s, exclusion (r j) z) = 1 := by
    let S := (univ.erase t).erase s
    have hcop : (r s).Coprime (∏ j ∈ S, r j) :=
      Nat.Coprime.prod_right fun _ hj => hc (Ne.symm (mem_erase.mp hj).1)
    have he := Depends.prod (q := r) (F := fun i => exclusion (r i)) S
      (fun i _ => Depends.exclusion (r i))
    rw [mean_mul M (hd s) (prod_dvd M hc hd S) hcop (Depends.mark _) he,
      mean_mark M (hd s), mean_prod M hc hd (fun i => Depends.exclusion (r i))]
    simp only [mean_exclusion M (hp _) (hd _), prod_const_one, one_mul]
  have hcard : (1 : ℝ) < Fintype.card T := by
    exact_mod_cast (show 1 < Fintype.card T by omega)
  unfold extra extraMark
  rw [mean_const_mul, mean_sum M _ (fun s z => mark (r s) z *
    ∏ j ∈ (univ.erase t).erase s, exclusion (r j) z)]
  simp only [hmain, sum_const, card_erase_of_mem (mem_univ t), card_univ,
    nsmul_eq_mul, mul_one, Nat.cast_sub (show 1 ≤ Fintype.card T by omega), Nat.cast_one]
  exact inv_mul_cancel₀ (sub_pos.mpr hcard).ne'

theorem mean_binWeight (hp : ∀ i, (r i).Prime) (hi : Function.Injective r)
    (hd : ∀ i, r i ∣ M) (hm : 2 ≤ Fintype.card T) :
    mean M (binWeight r) = 1 := by
  have hc : Pairwise (fun i j => (r i).Coprime (r j)) :=
    fun i j h => (Nat.coprime_primes (hp i) (hp j)).mpr (hi.ne h)
  have hmain (t : T) : mean M (fun z => mark (r t) z * extra r z t) = 1 := by
    have hcop : (r t).Coprime (∏ j ∈ univ.erase t, r j) :=
      Nat.Coprime.prod_right fun _ hj => hc (Ne.symm (mem_erase.mp hj).1)
    rw [mean_mul M (hd t) (prod_dvd M hc hd _) hcop (Depends.mark _) (depends_extra r t),
      mean_mark M (hd t), mean_extra M hp hi hd hm t, one_mul]
  unfold binWeight
  rw [mean_const_mul, mean_sum M _ (fun t z => mark (r t) z * extra r z t)]
  simp only [hmain, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast (show Fintype.card T ≠ 0 by omega))

end Haar
end ArrayChowla.Entropy
end
end

-- Chowla.Entropy.Density
/-! # Weighted mixtures and products of independent residue densities -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Erase
open scoped BigOperators
namespace ArrayChowla.Entropy.Haar

variable {M : ℕ} [NeZero M] {ι : Type*} [Fintype ι]

/-- A nonnegative function of a residue class with integral one. -/
structure Density (M q : ℕ) [NeZero M] (f : ℕ → ℝ) : Prop where
  divides : q ∣ M
  depends : Depends q f
  nonneg : ∀ z, 0 ≤ f z
  integral : mean M f = 1

/-- Second moment on the complete period M. -/
def second (M : ℕ) [NeZero M] (f : ℕ → ℝ) : ℝ :=
  mean M (fun z => (f z)^2)

theorem second_nonneg (M : ℕ) [NeZero M] (f : ℕ → ℝ) : 0 ≤ second M f :=
  mean_nonneg M (fun _ => sq_nonneg _)

theorem mark_density {p : ℕ} (hd : p ∣ M) : Density M p (mark p) :=
  ⟨hd, Depends.mark p, mark_nonneg p, mean_mark M hd⟩

theorem Density.second_le {q : ℕ} {f : ℕ → ℝ} (h : Density M q f)
    {R : ℝ} (hR : ∀ z, f z ≤ R) : second M f ≤ R := by
  have hs (z : ℕ) : (f z)^2 ≤ f z * R := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hR z) (h.nonneg z)
  exact (mean_mono M hs).trans_eq (by rw [mean_mul_const, h.integral, one_mul])

/-- An arbitrary convex combination of residue densities. -/
def mixture (w : ι → ℝ) (F : ι → ℕ → ℝ) (z : ℕ) : ℝ :=
  ∑ i, w i * F i z

theorem mean_mixture (M : ℕ) [NeZero M] (w : ι → ℝ) (F : ι → ℕ → ℝ) :
    mean M (mixture w F) = ∑ i, w i * mean M (F i) := by
  unfold mixture
  rw [mean_sum M _ (fun i z => w i * F i z)]
  simp only [mean_const_mul]

variable {q : ι → ℕ} {F : ι → ℕ → ℝ} {w : ι → ℝ}

theorem density_mixture {m : ℕ} (hd : m ∣ M) (hqm : ∀ i, q i ∣ m)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (hf : ∀ i, Density M (q i) (F i)) :
    Density M m (mixture w F) := by
  refine ⟨hd, ?_, fun z => sum_nonneg (fun i _ => mul_nonneg (hw i) ((hf i).nonneg z)), ?_⟩
  · intro x y he
    exact sum_congr rfl (fun i _ => congrArg (w i * ·) ((hf i).depends x y (he.of_dvd (hqm i))))
  · rw [mean_mixture]
    simp only [(hf _).integral, mul_one, hn]

private theorem mean_row (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hn : ∑ i, w i = 1) (hf : ∀ i, Density M (q i) (F i)) (j : ι) :
    mean M (fun z => F j z * mixture w F z) = 1 + w j * (second M (F j) - 1) := by
  classical
  have hx (i : ι) (hi : i ≠ j) : mean M (fun z => F j z * F i z) = 1 := by
    rw [mean_mul M (hf j).divides (hf i).divides (hc (Ne.symm hi))
      (hf j).depends (hf i).depends, (hf j).integral, (hf i).integral, one_mul]
  have hprod : (fun z => F j z * mixture w F z) =
      mixture w (fun i z => F j z * F i z) := by
    funext z
    simp only [mixture, mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [hprod, mean_mixture, ← sum_erase_add _ _ (mem_univ j)]
  have he : ∑ i ∈ univ.erase j, w i * mean M (fun z => F j z * F i z) =
      ∑ i ∈ univ.erase j, w i := sum_congr rfl fun i hi => by rw [hx i (mem_erase.mp hi).1, mul_one]
  rw [he]
  rw [← sum_erase_add _ _ (mem_univ j)] at hn
  simp only [second, sq]
  linarith

/-- The excess second moment of the mixture only sees the diagonal.
This also allows the moduli to involve different sets of primes. -/
theorem second_mixture_le (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (hf : ∀ i, Density M (q i) (F i))
    {δ : ℝ} (hδ : ∀ i, w i * (second M (F i) - 1) ≤ δ) :
    second M (mixture w F) ≤ 1 + δ := by
  have hprod : (fun z => (mixture w F z)^2) =
      mixture w (fun i z => F i z * mixture w F z) := by
    funext z
    simp only [mixture, sq, ← mul_assoc, ← sum_mul]
  rw [second, hprod, mean_mixture]
  calc
    _ ≤ ∑ i, w i * (1 + δ) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
      rw [mean_row hc hn hf i]
      exact add_le_add le_rfl (hδ i)
    _ = _ := by rw [← sum_mul, hn, one_mul]

theorem density_prod (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hf : ∀ i, Density M (q i) (F i)) :
    Density M (∏ i, q i) (fun z => ∏ i, F i z) := by
  refine ⟨prod_dvd M hc (fun i => (hf i).divides) _,
    Depends.prod _ (fun i _ => (hf i).depends),
    (fun z => prod_nonneg fun i _ => (hf i).nonneg z), ?_⟩
  rw [mean_prod M hc (fun i => (hf i).divides) (fun i => (hf i).depends)]
  exact prod_eq_one fun i _ => (hf i).integral

theorem second_prod (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hf : ∀ i, Density M (q i) (F i)) :
    second M (fun z => ∏ i, F i z) = ∏ i, second M (F i) := by
  simp only [second, ← prod_pow]
  exact mean_prod M hc (fun i => (hf i).divides)
    (fun i => (hf i).depends.map (fun a => a^2)) univ

theorem Density.variance {k : ℕ} {f : ℕ → ℝ} (h : Density M k f) :
    mean M (fun z => (f z - 1)^2) = second M f - 1 := by
  simp only [sub_sq, one_pow, mul_one]
  rw [mean_add, mean_sub, mean_const, mean_const_mul, h.integral, second]
  ring

theorem variance_prod_le (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hf : ∀ i, Density M (q i) (F i))
    {δ : ι → ℝ} (hδ : ∀ i, second M (F i) ≤ 1 + δ i) :
    mean M (fun z => ((∏ i, F i z) - 1)^2) ≤ Real.exp (∑ i, δ i) - 1 := by
  rw [(density_prod hc hf).variance, second_prod hc hf, Real.exp_sum]
  refine sub_le_sub ?_ le_rfl
  exact prod_le_prod₀ (fun i _ => second_nonneg _ _)
    (fun i _ => (hδ i).trans (by rw [add_comm]; exact Real.add_one_le_exp _))

end ArrayChowla.Entropy.Haar
end
end

-- Chowla.Entropy.Bin
/-! # The residue densities attached to one prime bin -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Erase
open scoped BigOperators
namespace ArrayChowla.Entropy.Bin
open Haar

variable (b : Bin)

instance : Nonempty b.Letter :=
  Set.Nonempty.to_subtype (show (b.S : Set ℕ).Nonempty from
    card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) b.hm))

def K (t : b.Letter) : ℕ → ℝ := mark t.val
def U (t : b.Letter) (z : ℕ) : ℝ := extra (fun i : b.Letter => i.val) z t
def L : ℕ → ℝ := binWeight (fun i : b.Letter => i.val)
def V (z : ℕ) : ℝ := 𝔼 t : b.Letter, b.K t z
def A (z : ℕ) : ℝ := 𝔼 t : b.Letter, b.U t z

theorem card : Fintype.card b.Letter = b.m := Fintype.card_coe _
theorem m_pos : 0 < b.m := lt_of_lt_of_le (by decide : 0 < 2) b.hm
theorem q_pos : 0 < b.q := modulus_pos b.hp
theorem x_pos : 0 < b.x := zero_lt_one.trans_le b.hx
theorem mass_pos : 0 < b.mass := div_pos (by exact_mod_cast b.m_pos) b.x_pos
theorem cap_pos : 0 < b.cap :=
  div_pos (mul_pos (by norm_num) b.x_pos) (by exact_mod_cast b.m_pos)

theorem q_eq : b.q = ∏ t : b.Letter, t.val := (prod_coe_sort b.S id).symm
theorem prime (t : b.Letter) : t.val.Prime := b.hp _ t.property
theorem coprime : Pairwise (fun i j : b.Letter => i.val.Coprime j.val) :=
  fun i j h => (Nat.coprime_primes (b.prime i) (b.prime j)).mpr (fun he => h (Subtype.ext he))
theorem dvd_q (t : b.Letter) : t.val ∣ b.q := dvd_modulus t.property
theorem small' : ∑ t : b.Letter, (t.val : ℝ)⁻¹ ≤ 1/2 :=
  (sum_coe_sort b.S (fun p => (p : ℝ)⁻¹)).le.trans b.small
theorem hm' : 2 ≤ Fintype.card b.Letter := b.card.symm ▸ b.hm

theorem U_le (t : b.Letter) (z : ℕ) : b.U t z ≤ b.cap := by
  rw [cap, ← b.card]
  exact extra_le b.x_pos.le b.hm' b.prime (fun i => b.hi _ i.property) b.small' z t

theorem L_le (z : ℕ) : b.L z ≤ b.cap^2 := by
  rw [cap, ← b.card]
  exact binWeight_le b.x_pos.le b.hm' b.prime (fun i => b.hi _ i.property) b.small' z

theorem A_le (z : ℕ) : b.A z ≤ b.cap :=
  (expect_le_expect (s := univ) (f := fun i => b.U i z)
    (g := fun _ => b.cap) (fun i _ => b.U_le i z)).trans_eq (Fintype.expect_const _)

theorem mass_cap : b.mass * b.cap = 8 := by
  have h : 0 < (b.m : ℝ) := by exact_mod_cast b.m_pos
  have hx := b.x_pos
  unfold mass cap
  field_simp

theorem mass_le_one : b.mass ≤ 1 := by
  have h : ∑ _t : b.Letter, 1 / (2*b.x) ≤ 1/2 :=
    (sum_le_sum (fun t _ => one_div_le_one_div_of_le
      (show 0 < (t.val : ℝ) by exact_mod_cast (b.prime t).pos) (b.hi _ t.property))).trans
      (by simpa only [one_div] using b.small')
  rw [sum_const, card_univ, b.card, nsmul_eq_mul, ← mul_div_assoc, mul_one,
    div_le_iff₀ (mul_pos (by norm_num) b.x_pos)] at h
  exact div_le_one_of_le₀ (by linarith) b.x_pos.le

theorem cap_big : 8 ≤ b.cap := by
  rw [← b.mass_cap]
  exact mul_le_of_le_one_left b.cap_pos.le b.mass_le_one

theorem L_eq (z : ℕ) : b.L z = 𝔼 t : b.Letter, b.K t z * b.U t z := by
  rw [expect_eq_sum_div_card, card_univ, div_eq_inv_mul]
  rfl

variable {M : ℕ} [NeZero M] (hd : b.q ∣ M)
include hd

theorem K_density (t : b.Letter) : Density M t.val (b.K t) :=
  mark_density ((b.dvd_q t).trans hd)

theorem U_density (t : b.Letter) : Density M b.q (b.U t) := by
  refine ⟨hd, ?_, fun z => extra_nonneg b.prime z t,
    mean_extra M b.prime Subtype.val_injective (fun i => (b.dvd_q i).trans hd) b.hm' t⟩
  rw [b.q_eq]
  exact (depends_extra _ t).of_dvd (prod_dvd_prod_of_subset _ _ _ (erase_subset _ _))

theorem L_density : Density M b.q b.L := by
  refine ⟨hd, ?_, binWeight_nonneg b.prime,
    mean_binWeight M b.prime Subtype.val_injective (fun i => (b.dvd_q i).trans hd) b.hm'⟩
  rw [b.q_eq]
  exact depends_binWeight _

omit hd in
private theorem uniform_sum : ∑ _t : b.Letter, (b.m : ℝ)⁻¹ = 1 := by
  rw [sum_const, card_univ, b.card, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast b.m_pos.ne')

omit hd in
theorem V_eq : b.V = mixture (fun _ => (b.m : ℝ)⁻¹) b.K := by
  funext z
  simp only [V, mixture, ← mul_sum, expect_eq_sum_div_card, card_univ, b.card, div_eq_inv_mul]

omit hd in
theorem A_eq : b.A = mixture (fun _ => (b.m : ℝ)⁻¹) b.U := by
  funext z
  simp only [A, mixture, ← mul_sum, expect_eq_sum_div_card, card_univ, b.card, div_eq_inv_mul]

theorem V_density : Density M b.q b.V := by
  rw [b.V_eq]
  exact density_mixture hd b.dvd_q (fun _ => by positivity) b.uniform_sum (b.K_density hd)

theorem A_density : Density M b.q b.A := by
  rw [b.A_eq]
  exact density_mixture hd (fun _ => dvd_refl _) (fun _ => by positivity)
    b.uniform_sum (b.U_density hd)

theorem second_A : second M b.A ≤ b.cap := (b.A_density hd).second_le b.A_le

theorem second_V : second M b.V ≤ b.cap := by
  rw [b.V_eq]
  have h := second_mixture_le b.coprime (fun _ => by positivity) b.uniform_sum (b.K_density hd)
    (δ := b.cap / 4) (by
      intro i
      have hi := ((b.K_density hd i).second_le (mark_le i.val)).trans (b.hi _ i.property)
      have hm : (0 : ℝ) < b.m := by exact_mod_cast b.m_pos
      unfold cap
      field_simp
      linarith)
  exact h.trans (by linarith [b.cap_big])

end ArrayChowla.Entropy.Bin
end
end

-- Chowla.Entropy.Slot
/-! # A slot of disjoint bins

Both choices of letter weight, a single mark or its extra mark,
have mean one. Averaging over the bin prior gives excess second
moment at most eight divided by the slot mass.
-/

noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.Entropy

theorem Bin.coprime_of_disjoint {a b : Bin} (hd : Disjoint a.S b.S) : a.q.Coprime b.q := by
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq =>
    (Nat.coprime_primes (a.hp p hp) (b.hp q hq)).mpr ?_
  intro he
  subst q
  exact disjoint_left.mp hd hp hq

namespace Slot
open Haar

variable (s : Slot)

instance : Nonempty s.Label := ⟨⟨0, s.pos⟩⟩

theorem V_pos : 0 < s.V :=
  sum_pos (fun i _ => (s.bin i).mass_pos) univ_nonempty

theorem prior_pos (i : s.Label) : 0 < s.prior i :=
  div_pos (s.bin i).mass_pos s.V_pos

theorem prior_nonneg (i : s.Label) : 0 ≤ s.prior i := (s.prior_pos i).le

theorem prior_sum : ∑ i, s.prior i = 1 := by
  unfold prior
  rw [← sum_div]
  exact div_self s.V_pos.ne'

theorem prior_cap (i : s.Label) : s.prior i * (s.bin i).cap = 8 / s.V := by
  rw [prior, div_mul_eq_mul_div, (s.bin i).mass_cap]

theorem coprime : Pairwise (fun i j => (s.bin i).q.Coprime (s.bin j).q) :=
  fun i j h => Bin.coprime_of_disjoint (s.disj i j h)

theorem bin_subset (i : s.Label) : (s.bin i).S ⊆ s.S :=
  fun _ hp => mem_biUnion.mpr ⟨i, mem_univ _, hp⟩

theorem coprime_of_disjoint {s t : Slot} (hd : Disjoint s.S t.S) : s.q.Coprime t.q := by
  refine Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_right fun j _ =>
    Bin.coprime_of_disjoint (hd.mono (s.bin_subset i) (t.bin_subset j))

theorem dvd_q (i : s.Label) : (s.bin i).q ∣ s.q :=
  dvd_prod_of_mem (fun j => (s.bin j).q) (mem_univ i)

theorem q_pos : 0 < s.q := prod_pos fun i _ => (s.bin i).q_pos

/-- Mark averaged over the bin and its uniform letter. -/
def markMean : ℕ → ℝ := mixture s.prior fun i => (s.bin i).V

/-- Extra mark averaged over the same distribution. -/
def extraMean : ℕ → ℝ := mixture s.prior fun i => (s.bin i).A

variable {M : ℕ} [NeZero M] (hd : s.q ∣ M)
include hd

theorem markMean_density : Density M s.q s.markMean :=
  density_mixture hd s.dvd_q s.prior_nonneg s.prior_sum
    (fun i => (s.bin i).V_density ((s.dvd_q i).trans hd))

theorem extraMean_density : Density M s.q s.extraMean :=
  density_mixture hd s.dvd_q s.prior_nonneg s.prior_sum
    (fun i => (s.bin i).A_density ((s.dvd_q i).trans hd))

theorem second_markMean : second M s.markMean ≤ 1 + 8 / s.V := by
  refine second_mixture_le s.coprime s.prior_nonneg s.prior_sum
    (fun i => (s.bin i).V_density ((s.dvd_q i).trans hd)) (fun i => ?_)
  rw [← s.prior_cap i]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans
    ((s.bin i).second_V ((s.dvd_q i).trans hd))) (s.prior_nonneg i)

theorem second_extraMean : second M s.extraMean ≤ 1 + 8 / s.V := by
  refine second_mixture_le s.coprime s.prior_nonneg s.prior_sum
    (fun i => (s.bin i).A_density ((s.dvd_q i).trans hd)) (fun i => ?_)
  rw [← s.prior_cap i]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans
    ((s.bin i).second_A ((s.dvd_q i).trans hd))) (s.prior_nonneg i)

end Slot
end ArrayChowla.Entropy
end
end

-- Chowla.Entropy.Fixed
/-! # A fixed tuple of prime bins -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Erase
open scoped BigOperators
namespace ArrayChowla.Entropy

variable {ι : Type*} [Fintype ι]

/-- The uniform mean on a product is the product of the means. -/
theorem expect_prod_letters [DecidableEq ι] {T : ι → Type*} [∀ i, Fintype (T i)]
    (F : ∀ i, T i → ℝ) :
    (𝔼 d : ∀ i, T i, ∏ i, F i (d i)) = ∏ i, 𝔼 t, F i t := by
  simp only [expect_eq_sum_div_card, card_univ, Fintype.card_pi, Nat.cast_prod,
    prod_div_distrib, Fintype.prod_sum]

namespace Fixed
open Haar
variable (b : ι → Bin)

/-- One choice of a prime in each bin. -/
abbrev Choice := ∀ i, (b i).Letter

def r (i : ι) (t : (b i).Letter) : ℕ := t.val
def d (c : Choice b) : ℕ := step (r b) c
def U (c : Choice b) (z : ℕ) : ℝ := ∏ i, (b i).U (c i) z
def L (z : ℕ) : ℝ := ∏ i, (b i).L z
def V [DecidableEq ι] (z : ℕ) : ℝ := 𝔼 c : Choice b, mark (d b c) z
def A [DecidableEq ι] (z : ℕ) : ℝ := 𝔼 c : Choice b, U b c z
def q : ℕ := ∏ i, (b i).q
def S : Finset ℕ := univ.biUnion (fun i => (b i).S)
def off (c : Choice b) : Finset ℕ :=
  univ.biUnion (fun i => (b i).S.erase (c i).val)
def cap : ℝ := ∏ i, (b i).cap
def X : ℝ := ∏ i, (b i).x
def Separate : Prop := Pairwise (fun i j => Disjoint (b i).S (b j).S)

theorem q_pos : 0 < q b := prod_pos fun i _ => (b i).q_pos
theorem cap_pos : 0 < cap b := prod_pos fun i _ => (b i).cap_pos
theorem X_pos : 0 < X b := prod_pos fun i _ => (b i).x_pos
theorem d_pos (c : Choice b) : 0 < d b c := prod_pos fun i _ => ((b i).prime (c i)).pos

theorem X_le (c : Choice b) : X b ≤ d b c := by
  unfold d step
  rw [Nat.cast_prod]
  exact prod_le_prod₀ (fun i _ => (b i).x_pos.le) (fun i _ => (b i).lo _ (c i).property)

theorem U_nonneg (c : Choice b) (z : ℕ) : 0 ≤ U b c z :=
  prod_nonneg fun i _ => extra_nonneg (b i).prime _ _

theorem U_le (c : Choice b) (z : ℕ) : U b c z ≤ cap b :=
  prod_le_prod₀ (fun i _ => extra_nonneg (b i).prime _ _) (fun i _ => (b i).U_le _ _)

theorem L_nonneg (z : ℕ) : 0 ≤ L b z :=
  prod_nonneg fun i _ => binWeight_nonneg (b i).prime _

theorem L_le (z : ℕ) : L b z ≤ (cap b)^2 := by
  rw [cap, ← prod_pow]
  exact prod_le_prod₀ (fun i _ => binWeight_nonneg (b i).prime _) (fun i _ => (b i).L_le z)

theorem dvd_q (i : ι) : (b i).q ∣ q b :=
  dvd_prod_of_mem (fun i => (b i).q) (mem_univ i)

theorem U_flags (c : Choice b) : Rows.Flags (off b c) (U b c) := by
  intro x y he
  refine prod_congr rfl fun i _ => extra_flags _ (c i) x y fun p hp => he p ?_
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
  exact mem_biUnion.mpr ⟨i, mem_univ _, mem_erase.mpr
    ⟨fun h => (mem_erase.mp ht).1 (Subtype.ext h), t.property⟩⟩

theorem L_flags : Rows.Flags (S b) (L b) := by
  intro x y he
  refine prod_congr rfl fun i _ => binWeight_flags _ x y fun p hp => he p ?_
  obtain ⟨t, _, rfl⟩ := mem_image.mp hp
  exact mem_biUnion.mpr ⟨i, mem_univ _, t.property⟩

theorem off_subset (c : Choice b) : off b c ⊆ S b :=
  biUnion_mono fun _ _ => erase_subset _ _

theorem prime {p : ℕ} (hp : p ∈ S b) : p.Prime := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  exact (b i).hp p hi

theorem prime_dvd_q {p : ℕ} (hp : p ∈ S b) : p ∣ q b := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  exact (dvd_modulus hi).trans (dvd_q b i)

theorem L_dep : Depends (q b) (L b) := of_flags (L_flags b) (fun _ h => prime_dvd_q b h)

theorem U_dep (c : Choice b) : Depends (q b) (U b c) :=
  of_flags (U_flags b c) (fun _ h => prime_dvd_q b (off_subset b c h))

variable {b} (hs : Separate b)
include hs

omit [Fintype ι] in
theorem Separate.disjoint (i j : ι) (h : i ≠ j) :
    Disjoint (b i).S (b j).S := hs h

omit [Fintype ι] in
theorem Separate.coprime : Pairwise (fun i j => (b i).q.Coprime (b j).q) :=
  fun _ _ h => Bin.coprime_of_disjoint (hs h)

omit [Fintype ι] in
theorem Separate.sep (i j : ι) (t : (b i).Letter) (u : (b j).Letter)
    (he : r b i t = r b j u) : i = j := by
  by_contra h
  exact disjoint_left.mp (hs h) t.property (show t.val ∈ (b j).S by
    rw [show t.val = u.val from he]; exact u.property)

theorem Separate.off_coprime (c : Choice b) {p : ℕ} (hp : p ∈ off b c) :
    p.Coprime (d b c) := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  obtain ⟨hne, hi⟩ := mem_erase.mp hi
  refine Nat.Coprime.prod_right fun j _ =>
    (Nat.coprime_primes ((b i).hp _ hi) ((b j).prime (c j))).mpr ?_
  intro he
  by_cases h : i = j
  · subst j
    exact hne he
  exact disjoint_left.mp (hs h) hi (he.symm ▸ (c j).property)

theorem Separate.U_mul (c : Choice b) (n : ℕ) : U b c (d b c * n) = U b c n :=
  (U_flags b c).mul (fun _ hp => hs.off_coprime c hp) n

theorem Separate.q_dvd {M : ℕ} (hd : ∀ p ∈ S b, p ∣ M) : q b ∣ M := by
  refine prod_dvd M hs.coprime (fun i => ?_) univ
  rw [(b i).q_eq]
  exact prod_dvd M (b i).coprime
    (fun t => hd _ (mem_biUnion.mpr ⟨i, mem_univ i, t.property⟩)) univ

theorem Separate.mark_d (c : Choice b) (z : ℕ) :
    mark (d b c) z = ∏ i, (b i).K (c i) z :=
  mark_step (r b) (fun i => (b i).prime) hs.sep c z

variable {M : ℕ} [NeZero M] (hd : q b ∣ M)
include hd

theorem Separate.L_density : Density M (q b) (L b) :=
  density_prod hs.coprime fun i => (b i).L_density ((dvd_q b i).trans hd)

theorem Separate.U_density (c : Choice b) : Density M (q b) (U b c) :=
  density_prod hs.coprime fun i => (b i).U_density ((dvd_q b i).trans hd) (c i)

variable [DecidableEq ι]
omit hd in
theorem Separate.V_eq (z : ℕ) : V b z = ∏ i, (b i).V z := by
  simp only [V, hs.mark_d]
  exact expect_prod_letters (fun i t => (b i).K t z)

omit hs hd in
theorem A_eq (b : ι → Bin) (z : ℕ) : A b z = ∏ i, (b i).A z :=
  expect_prod_letters (fun i t => (b i).U t z)

omit hd in
theorem Separate.L_eq (z : ℕ) :
    L b z = 𝔼 c : Choice b, mark (d b c) z * U b c z := by
  simp only [L, Bin.L_eq, hs.mark_d, U, ← prod_mul_distrib]
  exact (expect_prod_letters (fun i t => (b i).K t z * (b i).U t z)).symm

theorem Separate.V_density : Density M (q b) (V b) := by
  rw [funext hs.V_eq]
  exact density_prod hs.coprime fun i => (b i).V_density ((dvd_q b i).trans hd)

theorem Separate.second_V : second M (V b) ≤ cap b := by
  rw [funext hs.V_eq, second_prod hs.coprime
    (fun i => (b i).V_density ((dvd_q b i).trans hd))]
  exact prod_le_prod₀ (fun i _ => second_nonneg _ _)
    (fun i _ => (b i).second_V ((dvd_q b i).trans hd))

omit hd in
theorem Separate.V_flags : Rows.Flags (S b) (V b) := by
  intro x y he
  rw [hs.V_eq x, hs.V_eq y]
  refine prod_congr rfl fun i _ => expect_congr rfl fun t _ => ?_
  have hp : t.val ∈ S b := mem_biUnion.mpr ⟨i, mem_univ i, t.property⟩
  simp only [Bin.K, mark, he _ hp]

end Fixed
end ArrayChowla.Entropy
end
end

-- Chowla.Entropy.StageBins
/-! # Averaging over the bins in a set of slots

The two estimates apply to any number of slots. In particular they
hold for each of the initial segment, the suffix and one individual stage.
-/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators
namespace ArrayChowla.Entropy.StageBins
open Haar

variable {ι : Type*} [Fintype ι] (s : ι → Slot)

/-- One bin label for each slot. -/
abbrev Label := ∀ i, (s i).Label
def chosen (a : Label s) (i : ι) := (s i).bin (a i)
def prior (a : Label s) : ℝ := ∏ i, (s i).prior (a i)
def q : ℕ := ∏ i, (s i).q
def S : Finset ℕ := univ.biUnion (fun i => (s i).S)
def Separate : Prop := Pairwise (fun i j => Disjoint (s i).S (s j).S)
def budget : ℝ := ∑ i, 8 / (s i).V

theorem q_pos : 0 < q s := prod_pos fun i _ => (s i).q_pos

theorem prior_nonneg (a : Label s) : 0 ≤ prior s a :=
  prod_nonneg fun i _ => (s i).prior_nonneg _

theorem prior_sum [DecidableEq ι] : ∑ a, prior s a = 1 := by
  unfold prior
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun i _ => (s i).prior_sum

theorem subset (a : Label s) : Fixed.S (chosen s a) ⊆ S s :=
  biUnion_mono fun i _ => (s i).bin_subset _

theorem chosen_q_dvd (a : Label s) : Fixed.q (chosen s a) ∣ q s :=
  prod_dvd_prod_of_dvd _ _ fun i _ => (s i).dvd_q _

theorem dvd_q (i : ι) : (s i).q ∣ q s :=
  dvd_prod_of_mem (fun j => (s j).q) (mem_univ i)

theorem prime {p : ℕ} (hp : p ∈ S s) : p.Prime := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  obtain ⟨a, _, ha⟩ := mem_biUnion.mp hi
  exact ((s i).bin a).hp p ha

theorem prime_dvd_q {p : ℕ} (hp : p ∈ S s) : p ∣ q s := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  obtain ⟨a, _, ha⟩ := mem_biUnion.mp hi
  exact ((Erase.dvd_modulus ha).trans ((s i).dvd_q a)).trans (dvd_q s i)

variable {s} (hs : Separate s)
include hs

omit [Fintype ι] in
theorem Separate.fixed (a : Label s) : Fixed.Separate (chosen s a) :=
  fun i j h => (hs h).mono ((s i).bin_subset (a i)) ((s j).bin_subset (a j))

omit [Fintype ι] in
theorem Separate.coprime : Pairwise (fun i j => (s i).q.Coprime (s j).q) :=
  fun _ _ h => Slot.coprime_of_disjoint (hs h)

theorem Separate.q_dvd {M : ℕ} (hd : ∀ p ∈ S s, p ∣ M) : q s ∣ M := by
  refine prod_dvd M hs.coprime (fun i => ?_) univ
  refine prod_dvd M (s i).coprime (fun j => ?_) univ
  rw [((s i).bin j).q_eq]
  exact prod_dvd M ((s i).bin j).coprime (fun t =>
    hd _ (mem_biUnion.mpr ⟨i, mem_univ i, (s i).bin_subset j t.property⟩)) univ

variable [DecidableEq ι]

omit hs in
theorem A_eq (s : ι → Slot) (n : ℕ) :
    (∑ a, prior s a * Fixed.A (chosen s a) n) = ∏ i, (s i).extraMean n := by
  simp only [Fixed.A_eq, prior, chosen, ← prod_mul_distrib, Slot.extraMean, mixture,
    Fintype.prod_sum]

theorem Separate.V_eq (n : ℕ) :
    (∑ a, prior s a * Fixed.V (chosen s a) n) = ∏ i, (s i).markMean n := by
  have he (a : Label s) := (hs.fixed a).V_eq n
  simp only [he, prior, chosen, ← prod_mul_distrib, Slot.markMean, mixture, Fintype.prod_sum]

variable {M : ℕ} [NeZero M] (hd : q s ∣ M)
include hd

theorem Separate.A_density :
    Density M (q s) (fun n => ∑ a, prior s a * Fixed.A (chosen s a) n) := by
  simp only [A_eq]
  exact density_prod hs.coprime (fun i => (s i).extraMean_density ((dvd_q s i).trans hd))

theorem Separate.V_density :
    Density M (q s) (fun n => ∑ a, prior s a * Fixed.V (chosen s a) n) := by
  simp only [hs.V_eq]
  exact density_prod hs.coprime (fun i => (s i).markMean_density ((dvd_q s i).trans hd))

/-- Squared L² bound for the mixture of extra marks. -/
theorem Separate.variance_A :
    Haar.mean M (fun n => ((∑ a, prior s a * Fixed.A (chosen s a) n) - 1)^2) ≤
      Real.exp (budget s) - 1 := by
  simp only [A_eq]
  exact variance_prod_le hs.coprime
    (fun i => (s i).extraMean_density ((dvd_q s i).trans hd))
    (fun i => (s i).second_extraMean ((dvd_q s i).trans hd))

/-- Squared L² bound for the mixture of divisibility marks. -/
theorem Separate.variance_V :
    Haar.mean M (fun n => ((∑ a, prior s a * Fixed.V (chosen s a) n) - 1)^2) ≤
      Real.exp (budget s) - 1 := by
  simp only [hs.V_eq]
  exact variance_prod_le hs.coprime
    (fun i => (s i).markMean_density ((dvd_q s i).trans hd))
    (fun i => (s i).second_markMean ((dvd_q s i).trans hd))

end ArrayChowla.Entropy.StageBins
end
end

-- Chowla.Entropy.Average
/-! # Passing from second moments to weighted first moments -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Erase
open scoped BigOperators
namespace ArrayChowla.Entropy.Haar

variable (M : ℕ) [NeZero M] {f : ℕ → ℝ}

theorem mean_abs_sq_le (f : ℕ → ℝ) : (mean M (fun z => |f z|))^2 ≤ second M f := by
  let c := mean M (fun z => |f z|)
  have h := mean_nonneg M (fun z => sq_nonneg (|f z| - c))
  simp only [sub_sq, sq_abs] at h
  rw [mean_add, mean_sub, mean_mul_const, mean_const_mul, mean_const] at h
  unfold second
  unfold c at h
  linarith

theorem mean_abs_le {R : ℝ} (h : mean M (fun z => (f z)^2) ≤ R) :
    mean M (fun z => |f z|) ≤ √R :=
  Real.le_sqrt_of_sq_le ((mean_abs_sq_le M f).trans h)

/-- A weight on a coprime period of mass at most one can be inserted
without loss. -/
theorem mean_mul_abs_le {m n : ℕ} {w : ℕ → ℝ}
    (hm : m ∣ M) (hn : n ∣ M) (hc : m.Coprime n)
    (hw : Depends m w) (hf : Depends n f)
    (hW : mean M w ≤ 1) {R : ℝ} (h : mean M (fun z => (f z)^2) ≤ R) :
    mean M (fun z => w z * |f z|) ≤ √R := by
  rw [mean_mul M hm hn hc hw (hf.map abs)]
  exact (mul_le_of_le_one_left (mean_nonneg M (fun z => abs_nonneg (f z))) hW).trans
    (mean_abs_le M h)

/-- Second moment for an arbitrary prior on primes. -/
theorem variance_primes {P : Finset ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p) (hd : ∀ p ∈ P, p ∣ M)
    {w : P → ℝ} (hw : ∀ p, 0 ≤ w p) (hn : ∑ p, w p = 1)
    {δ : ℝ} (hδ : ∀ p, w p * p.val ≤ δ) :
    mean M (fun z => ((∑ p, w p * mark p.val z) - 1)^2) ≤ δ := by
  have hc : Pairwise (fun p q : P => p.val.Coprime q.val) :=
    fun p q h => (Nat.coprime_primes (hp _ p.property) (hp _ q.property)).mpr
      (fun he => h (Subtype.ext he))
  have hF (p : P) := mark_density (hd _ p.property)
  have hv := (density_mixture (dvd_refl M) (fun p => hd _ p.property) hw hn hF).variance
  change mean M (fun z => (mixture w (fun p => mark p.val) z - 1)^2) ≤ δ
  rw [hv, sub_le_iff_le_add, add_comm]
  refine second_mixture_le hc hw hn hF (fun p => ?_)
  exact le_trans (mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans
    ((hF p).second_le (mark_le _))) (hw p)) (hδ p)

end ArrayChowla.Entropy.Haar
end
end

-- Chowla.Rows.Product
/-! # Row products over many primes

One prime is averaged out at a time by CRT translations. No independence
is needed between positions, or between tests picked at different rows.
-/

noncomputable section
noncomputable section
open Finset Real ArrayChowla.Entropy ArrayChowla.Entropy.Haar
open scoped BigOperators
namespace ArrayChowla.Rows

variable {ι : Type*} {M p : ℕ} {S : Finset ℕ} {f : ℕ → ℝ}

theorem Flags.depends (hf : Flags S f) (hd : ∀ p ∈ S, p ∣ M) : Depends M f :=
  fun _ _ h => hf _ _ fun p hp => h.dvd_iff (hd p hp)

theorem Flags.modulus (hf : Flags S f) : Depends (Erase.modulus S) f :=
  fun _ _ h => hf _ _ fun _ hp => h.dvd_iff (Erase.dvd_modulus hp)

private def rep (hc : p.Coprime (Erase.modulus S)) (b x : ℕ) :=
  (Nat.chineseRemainder hc b x).val

private theorem rep_old {q : ℕ} (hc : p.Coprime (Erase.modulus S))
    (hq : q ∈ S) (b x : ℕ) : q ∣ rep hc b x ↔ q ∣ x :=
  (Nat.chineseRemainder hc b x).prop.2.dvd_iff (Erase.dvd_modulus hq)

private theorem rep_new (hc : p.Coprime (Erase.modulus S)) (b x : ℕ) :
    p ∣ rep hc b x ↔ p ∣ b :=
  (Nat.chineseRemainder hc b x).prop.1.dvd_iff (dvd_refl _)

private def omitFlag (hc : p.Coprime (Erase.modulus S)) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  f (rep hc 1 x) + (f (rep hc 0 x) - f (rep hc 1 x))/p

private theorem omit_flags (hc : p.Coprime (Erase.modulus S))
    (hf : Flags (insert p S) f) : Flags S (omitFlag hc f) := by
  intro x y h
  have hh (b : ℕ) : f (rep hc b x) = f (rep hc b y) := by
    refine hf _ _ fun q hq => ?_
    rcases mem_insert.mp hq with rfl | hq
    · rw [rep_new, rep_new]
    · rw [rep_old hc hq, rep_old hc hq, h q hq]
  unfold omitFlag
  rw [hh, hh]

private theorem rep_shift (hc : p.Coprime (Erase.modulus S))
    (hp : 8 ≤ p) (hf : Flags (insert p S) f) (x j : ℕ) :
    f (x + rep hc 1 0 * j) =
      if p ∣ x+j then f (rep hc 0 x) else f (rep hc 1 x) := by
  have he : p ∣ x + rep hc 1 0 * j ↔ p ∣ x + j := by
    have h := (((Nat.chineseRemainder hc 1 0).prop.1.mul_right j).add_left x)
    rw [one_mul] at h
    exact h.dvd_iff (dvd_refl _)
  have hold (q : ℕ) (hq : q ∈ S) (b : ℕ) :
      q ∣ x + rep hc 1 0 * j ↔ q ∣ rep hc b x := by
    rw [rep_old hc hq]
    exact Nat.dvd_add_left (dvd_mul_of_dvd_left ((rep_old hc hq _ _).mpr (dvd_zero q)) j)
  split
  · rename_i ha
    refine hf _ _ fun q hq => ?_
    rcases mem_insert.mp hq with rfl | hq
    · rw [he, rep_new]
      simp [ha]
    exact hold _ hq _
  · rename_i ha
    refine hf _ _ fun q hq => ?_
    rcases mem_insert.mp hq with rfl | hq
    · rw [he, rep_new]
      simp [ha, show q ≠ 1 by omega]
    exact hold _ hq _

private theorem omit_expect (hc : p.Coprime (Erase.modulus S))
    (hp : 8 ≤ p) (hf : Flags (insert p S) f) (x : ℕ) :
    omitFlag hc f x = 𝔼 j ∈ range p, f (x + rep hc 1 0 * j) := by
  have he (j : ℕ) : f (x + rep hc 1 0 * j) =
      f (rep hc 1 x) + (if p ∣ x+j then f (rep hc 0 x) - f (rep hc 1 x) else 0) := by
    rw [rep_shift hc hp hf]
    split <;> simp
  simp_rw [he]
  rw [expect_add_distrib, expect_const (nonempty_range_iff.mpr (by omega)),
    mean_hit (by omega : 0 < p)]
  rfl

private theorem translate_average (M : ℕ) [NeZero M]
    (hf : Depends M f) (d : ℕ) (hp : 0 < p) :
    Haar.mean M (fun x => 𝔼 j ∈ range p, f (x + d * j)) = Haar.mean M f := by
  rw [show Haar.mean M (fun x => 𝔼 j ∈ range p, f (x + d * j)) =
      𝔼 j ∈ range p, Haar.mean M (fun x => f (x + d * j)) from expect_comm univ (range p) (fun z : ZMod M => fun j => f (z.val+d*j))]
  simp only [mean_shift M hf, expect_const (nonempty_range_iff.mpr hp.ne')]

private theorem omit_mean (M : ℕ) [NeZero M] (hc : p.Coprime (Erase.modulus S))
    (hp : 8 ≤ p) (hd : ∀ q ∈ insert p S, q ∣ M) (hf : Flags (insert p S) f) :
    Haar.mean M (omitFlag hc f) = Haar.mean M f := by
  rw [funext (omit_expect hc hp hf)]
  exact translate_average M (hf.depends hd) _ (by omega)

private theorem omit_bounds (hc : p.Coprime (Erase.modulus S)) (hp : 8 ≤ p)
    (hf : Flags (insert p S) f) (hb : ∀ x, 1/2 ≤ f x ∧ f x ≤ 2) (x : ℕ) :
    1/2 ≤ omitFlag hc f x ∧ omitFlag hc f x ≤ 2 := by
  rw [omit_expect hc hp hf]
  have hn : (range p).Nonempty := nonempty_range_iff.mpr (by omega)
  constructor
  · exact (expect_const hn _).symm.le.trans (expect_le_expect fun _ _ => (hb _).1)
  · exact (expect_le_expect fun _ _ => (hb _).2).trans (expect_const hn _).le

/-- Upper bound for a product along sites distinct modulo all contributing primes. -/
theorem product_moment (M : ℕ) [NeZero M] (s : Finset ι) (v : ι → ℕ)
    (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) (hl : ∀ p ∈ S, 8 ≤ p)
    (hd : ∀ p ∈ S, p ∣ M)
    (hu : ∀ p ∈ S, ∀ j, ∀ i ∈ s, p ∣ v i+j → ∀ k ∈ s, p ∣ v k+j → k = i)
    (F : ι → ℕ → ℝ) (hf : ∀ i ∈ s, Flags S (F i))
    (hb : ∀ i ∈ s, ∀ x, 1/2 ≤ F i x ∧ F i x ≤ 2) :
    Haar.mean M (fun n => ∏ i ∈ s, F i (n + v i)) ≤
      exp (s.card * ∑ p ∈ S, 18/(p : ℝ)^2) * ∏ i ∈ s, Haar.mean M (F i) := by
  induction S using Finset.induction_on generalizing F with
  | empty =>
    have he (i) (hi : i ∈ s) (n) : F i n = Haar.mean M (F i) := by
      have hh : F i = fun _ => F i n :=
        funext fun x => hf i hi x n (by simp)
      exact (congrArg (Haar.mean M) hh).trans (mean_const _ _) |>.symm
    have eq (n) : (∏ i ∈ s, F i (n + v i)) = ∏ i ∈ s, Haar.mean M (F i) :=
      prod_congr rfl fun i hi => he i hi _
    simp only [eq, sum_empty, mul_zero, exp_zero, one_mul, mean_const, le_refl]
  | @insert p S hps ih =>
    have hp8 := hl p (mem_insert_self _ _)
    have hc : p.Coprime (Erase.modulus S) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes (hp p (mem_insert_self _ _)) (hp q (mem_insert_of_mem hq))).mpr
        (by rintro rfl; contradiction)
    let G (i) := omitFlag hc (F i)
    have hg (i) (hi : i ∈ s) : Flags S (G i) := omit_flags hc (hf i hi)
    have hgb (i) (hi : i ∈ s) := omit_bounds hc hp8 (hf i hi) (hb i hi)
    have hstep := ih (fun _ h => hp _ (mem_insert_of_mem h))
      (fun _ h => hl _ (mem_insert_of_mem h)) (fun _ h => hd _ (mem_insert_of_mem h))
      (fun _ h => hu _ (mem_insert_of_mem h)) G hg hgb
    have hmean : (∏ i ∈ s, Haar.mean M (G i)) = ∏ i ∈ s, Haar.mean M (F i) :=
      prod_congr rfl fun i hi => omit_mean M hc hp8 hd (hf i hi)
    rw [hmean] at hstep
    have hm : Depends M (fun n => ∏ i ∈ s, F i (n + v i)) :=
      fun x y h => prod_congr rfl fun i hi => (hf i hi).depends hd _ _ (h.add_right _)
    let d := rep hc 1 0
    let C := exp (s.card * (18/(p:ℝ)^2))
    have hx (n) : (𝔼 j ∈ range p, ∏ i ∈ s, F i (n+d*j+v i)) ≤
        C * ∏ i ∈ s, G i (n + v i) := by
      have he (j) : (∏ i ∈ s, F i (n+d*j+v i)) =
          ∏ i ∈ s, if p ∣ n+v i+j then F i (rep hc 0 (n+v i)) else F i (rep hc 1 (n+v i)) := by
        refine prod_congr rfl fun i hi => ?_
        rw [Nat.add_right_comm]
        exact rep_shift hc hp8 (hf i hi) _ _
      simp_rw [he]
      refine single_moment hp8 (fun i => n+v i) ?_
        (fun i => F i (rep hc 0 (n+v i))) (fun i => F i (rep hc 1 (n+v i)))
        (fun i hi => hb i hi _) (fun i hi => hb i hi _)
      intro j i hi hei k hk hek
      exact hu p (mem_insert_self _ _) (n+j) i hi (by simpa [add_assoc, add_comm, add_left_comm] using hei)
        k hk (by simpa [add_assoc, add_comm, add_left_comm] using hek)
    rw [← translate_average M hm d (by omega : 0 < p)]
    apply le_trans (mean_mono M hx)
    rw [mean_const_mul]
    apply le_trans (mul_le_mul_of_nonneg_left hstep (exp_pos _).le)
    rw [← mul_assoc, ← exp_add, sum_insert hps, mul_add]

end ArrayChowla.Rows
end
end

-- Chowla.Rows.Sites
/-! # Integer sites on a divisibility row -/

noncomputable section
noncomputable section
open Finset Real ArrayChowla.Entropy ArrayChowla.Entropy.Haar
open scoped BigOperators
namespace ArrayChowla.Rows

variable {N H e p : ℕ}

def sites (N e n : ℕ) : Finset (Fin N) := univ.filter (fun i => e ∣ n+i.val)

@[simp] theorem mem_sites {n : ℕ} {i : Fin N} : i ∈ sites N e n ↔ e ∣ n+i.val := by
  simp [sites]

theorem modEq_sites {n : ℕ} {i j : Fin N} (hi : i ∈ sites N e n) (hj : j ∈ sites N e n) :
    i.val ≡ j.val [MOD e] :=
  Nat.ModEq.add_left_cancel' n ((Nat.modEq_zero_iff_dvd.mpr (mem_sites.mp hi)).trans
    (Nat.modEq_zero_iff_dvd.mpr (mem_sites.mp hj)).symm)

theorem quotient_lt (he : 0 < e) (hn : N ≤ e*H) (i : Fin N) : i.val/e < H :=
  (Nat.div_lt_iff_lt_mul he).mpr ((i.isLt.trans_le hn).trans_eq (Nat.mul_comm _ _))

def index (he : 0 < e) (hn : N ≤ e*H) (i : Fin N) : Fin H :=
  ⟨i.val/e, quotient_lt he hn i⟩

theorem injOn_index (he : 0 < e) (hn : N ≤ e*H) (n) :
    Set.InjOn (index he hn) (sites N e n) := by
  intro i hi j hj heq
  apply Fin.ext
  have ha : i.val/e = j.val/e := congrArg Fin.val heq
  have hb : i.val % e = j.val % e := modEq_sites hi hj
  exact (Nat.mod_add_div i.val e).symm.trans (by rw [ha, hb, Nat.mod_add_div])

theorem card_sites (he : 0 < e) (hn : N ≤ e*H) (n) : (sites N e n).card ≤ H := by
  simpa using card_le_card_of_injOn (t := (univ : Finset (Fin H))) (index he hn)
    (fun i _ => mem_univ _) (injOn_index he hn n)

theorem distinct_sites (hn : N ≤ e*H) (hp : H ≤ p) (hc : e.Coprime p)
    (n j : ℕ) (i : Fin N) (hi : i ∈ sites N e n) (hei : p ∣ i.val+j)
    (k : Fin N) (hk : k ∈ sites N e n) (hek : p ∣ k.val+j) : k = i := by
  have h : k.val ≡ i.val [MOD p] := Nat.ModEq.add_right_cancel' j
    ((Nat.modEq_zero_iff_dvd.mpr hek).trans (Nat.modEq_zero_iff_dvd.mpr hei).symm)
  have hm := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨modEq_sites hk hi, h⟩
  have hl := hn.trans (Nat.mul_le_mul_left e hp)
  exact Fin.ext (hm.eq_of_lt_of_lt (k.isLt.trans_le hl) (i.isLt.trans_le hl))

theorem sites_congr {x y : ℕ} (h : x ≡ y [MOD e]) :
    sites N e x = sites N e y := by
  ext i
  simp only [mem_sites]
  exact (h.add_right i.val).dvd_iff (dvd_refl _)

theorem expect_mark {N : ℕ} (e n : ℕ) (F : Fin N → ℝ) :
    (𝔼 i : Fin N, Erase.mark e (n+i.val) * F i) =
      ((e:ℝ)/N) * ∑ i ∈ sites N e n, F i := by
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fin, sites, sum_filter]
  simp only [Erase.mark, ite_mul, zero_mul]
  rw [div_mul_eq_mul_div, mul_sum]
  simp only [mul_ite, mul_zero]

theorem inv_square_tail (S : Finset ℕ) (hH : 0 < H) (hp : ∀ p ∈ S, H < p) :
    ∑ p ∈ S, 18/(p:ℝ)^2 ≤ 18/(H:ℝ) := by
  induction S using Finset.induction_on_max_value (fun n : ℕ => -(n:ℤ)) generalizing H with
  | empty => simp; positivity
  | insert p S hps hm ih =>
    have hh := hp p (mem_insert_self _ _)
    have hlt (q) (hq : q ∈ S) : p < q := by
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      have := hm q hq
      omega
    rw [sum_insert hps]
    apply le_trans (add_le_add le_rfl (ih (hH.trans hh) hlt))
    have h : (H:ℝ) + 1 ≤ p := by exact_mod_cast hh
    have hp' : (0:ℝ) < p := by exact_mod_cast hH.trans hh
    have hH' : (0:ℝ) < H := by exact_mod_cast hH
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h hp'.le]

theorem cost_sites {S : Finset ℕ} (hH : 0 < H) (he : 0 < e) (hn : N ≤ e*H)
    (hp : ∀ p ∈ S, H < p) (n : ℕ) :
    ((sites N e n).card:ℝ) * (∑ p ∈ S, 18/(p:ℝ)^2) ≤ 18 := by
  have hc : ((sites N e n).card:ℝ) ≤ H := by exact_mod_cast card_sites he hn n
  apply le_trans (mul_le_mul hc (inv_square_tail S hH hp) (by positivity) (by positivity))
  rw [mul_div_cancel₀ _ (show (H:ℝ) ≠ 0 by positivity)]

end ArrayChowla.Rows
end
end

-- Chowla.Rows.Moment
/-! # Compensated single-site exponential moments -/

noncomputable section
noncomputable section
open Finset Real ArrayChowla.Entropy ArrayChowla.Entropy.Haar
open scoped BigOperators
namespace ArrayChowla.Rows

/-- Parameters for simultaneous row comparisons, before choosing the dictionary. -/
structure Rate (B R δ D t : ℝ) : Prop where
  small : 0 < δ
  unit : δ ≤ 1
  cutoff : 1 ≤ D
  tail : R ≤ D * δ
  pos : 0 < t
  slope : 160 * t * B * D ≤ δ

/-- The untruncated one-site estimates. A missing prime in the top row
may decrease the mean by at most δ. -/
structure Marginal (M : ℕ) [NeZero M] (Z : ℕ → ℝ) (R δ : ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ Z n
  lower : 1 - δ ≤ Haar.mean M Z
  upper : Haar.mean M Z ≤ 1
  second : Haar.mean M (fun n => Z n ^ 2) ≤ R

def clip (D : ℝ) (Z : ℕ → ℝ) (n : ℕ) := min (Z n) D

def payoff (δ t w f z : ℝ) := t*w*(f*(z-1) - 16*δ)

variable {M : ℕ} [NeZero M] {Z : ℕ → ℝ} {B R δ D t w f : ℝ}

theorem Marginal.clip_tail (hZ : Marginal M Z R δ) (hr : Rate B R δ D t) :
    Haar.mean M (fun n => Z n - clip D Z n) ≤ δ := by
  have hD : 0 < D := by linarith [hr.cutoff]
  rw [← mul_le_mul_iff_right₀ hD, ← mean_const_mul]
  refine (mean_mono M (g := fun n => Z n ^ 2) ?_).trans (hZ.second.trans hr.tail)
  intro n
  unfold clip
  rcases le_total (Z n) D with h | h
  · rw [min_eq_left h, sub_self, mul_zero]
    exact sq_nonneg _
  rw [min_eq_right h]
  nlinarith [sq_nonneg (Z n - D)]

theorem Marginal.clip_mean (hZ : Marginal M Z R δ) (hr : Rate B R δ D t) :
    |Haar.mean M (clip D Z) - 1| ≤ 2 * δ := by
  have ha := hZ.clip_tail hr
  rw [mean_sub] at ha
  have hb : Haar.mean M (clip D Z) ≤ Haar.mean M Z :=
    mean_mono M fun _ => min_le_left _ _
  rw [abs_le]
  constructor <;> linarith [hZ.lower, hZ.upper, hr.small]

private theorem payoff_abs (hδ : 0 < δ) (ht : 0 < t) (hw : 0 ≤ w)
    (hf : |f| ≤ 4) (z : ℝ) :
    |payoff δ t w f z| ≤ t*w*(4*|z-1| + 16*δ) := by
  unfold payoff
  rw [abs_mul, abs_of_nonneg (show 0 ≤ t*w by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 16*δ by positivity)]
  exact add_le_add (mul_le_mul_of_nonneg_right hf (abs_nonneg _)) le_rfl

omit [NeZero M] in
theorem payoff_small (hr : Rate B R δ D t) (hw : 0 ≤ w) (hb : w ≤ B)
    (hf : |f| ≤ 4) {z : ℝ} (hz : 0 ≤ z) (hd : z ≤ D) :
    |payoff δ t w f z| ≤ δ / 8 := by
  have ht := hr.pos
  have hD := hr.cutoff
  have hx : |z-1| ≤ D := by rw [abs_le]; constructor <;> linarith
  apply le_trans (payoff_abs hr.small ht hw hf z)
  calc
    _ ≤ t*B*(20*D) := mul_le_mul (mul_le_mul_of_nonneg_left hb ht.le)
      (by linarith [hr.unit]) (by have := hr.small; positivity) (by have := hw.trans hb; positivity)
    _ ≤ _ := by linarith only [hr.slope]

private theorem exp_bounds {x : ℝ} (hx : |x| ≤ 1/8) :
    1/2 ≤ exp x ∧ exp x ≤ 2 := by
  have hm := (abs_le.mp (abs_exp_sub_one_sub_id_le (hx.trans (by norm_num)))).2
  have hv := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hv
  constructor <;> linarith [(abs_le.mp hx).1, (abs_le.mp hx).2, add_one_le_exp x]

theorem Marginal.exp_bounds (hZ : Marginal M Z R δ) (hr : Rate B R δ D t)
    (hw : 0 ≤ w) (hb : w ≤ B) (hf : |f| ≤ 4) (n : ℕ) :
    1/2 ≤ exp (payoff δ t w f (clip D Z n)) ∧ exp (payoff δ t w f (clip D Z n)) ≤ 2 :=
  Rows.exp_bounds <| (payoff_small hr hw hb hf
    (le_min (hZ.nonneg n) (zero_le_one.trans hr.cutoff)) (min_le_right _ _)).trans
      (by linarith [hr.unit])

/-- The compensation is proportional to the actual old weight at a site,
so taking out a deterministic upper bound for the entire row is unnecessary. -/
theorem Marginal.exp_mean (hZ : Marginal M Z R δ) (hr : Rate B R δ D t)
    (hw : 0 ≤ w) (hb : w ≤ B) (hf : |f| ≤ 4) :
    Haar.mean M (fun n => exp (payoff δ t w f (clip D Z n))) ≤ 1 := by
  let F (n) := payoff δ t w f (clip D Z n)
  have hδ := hr.small
  have ht := hr.pos
  have hu (n) : exp (F n) ≤ F n + 1 + (δ/8) * |F n| := by
    have hs : |F n| ≤ δ/8 := payoff_small hr hw hb hf
      (le_min (hZ.nonneg n) (zero_le_one.trans hr.cutoff)) (min_le_right _ _)
    have hx := (abs_le.mp (abs_exp_sub_one_sub_id_le (hs.trans (by linarith [hr.unit])))).2
    have hg := mul_le_mul_of_nonneg_right hs (abs_nonneg (F n))
    rw [← sq, sq_abs] at hg
    linarith only [hx, hg]
  have hmean : Haar.mean M F ≤ t*w*(-8*δ) := by
    unfold F payoff
    rw [mean_const_mul, mean_sub, mean_const_mul, mean_sub, mean_const, mean_const]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have he := mul_le_mul hf (hZ.clip_mean hr) (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at he
    linarith only [(le_abs_self _).trans he]
  have hma : Haar.mean M (fun n => |F n|) ≤ t*w*24 := by
    have hg : Haar.mean M (fun n => |clip D Z n - 1|) ≤ 2 := by
      have he (n) : |clip D Z n - 1| ≤ Z n + 1 := by
        have hlo : 0 ≤ clip D Z n := le_min (hZ.nonneg _) (zero_le_one.trans hr.cutoff)
        have hhi : clip D Z n ≤ Z n := min_le_left _ _
        rw [abs_le]; constructor <;> linarith [hZ.nonneg n]
      refine (mean_mono M he).trans ?_
      rw [mean_add, mean_const]
      linarith [hZ.upper]
    refine (mean_mono M (fun n => payoff_abs hδ ht hw hf (clip D Z n))).trans ?_
    rw [mean_const_mul, mean_add, mean_const_mul, mean_const]
    exact mul_le_mul_of_nonneg_left (by linarith [hr.unit]) (by positivity)
  refine (mean_mono M hu).trans ?_
  rw [mean_add, mean_add, mean_const, mean_const_mul]
  linarith only [hmean, mul_le_mul_of_nonneg_left hma hδ.le,
    show 0 ≤ δ * t * w by positivity]

end ArrayChowla.Rows
end
end

-- Chowla.Rows.Separate
/-! # Separating public row data from auxiliary flags -/

noncomputable section
noncomputable section
open Finset Real ArrayChowla.Entropy ArrayChowla.Entropy.Haar
open scoped BigOperators
namespace ArrayChowla.Rows

/-- The old weight may have arbitrary dependence within its residue modulus. -/
structure Geometry (M N H e m : ℕ) [NeZero M] (W : ℕ → ℝ) (B : ℝ) : Prop where
  positive : 0 < N
  divisor : 0 < e
  length : 0 < H
  short : N ≤ e*H
  long : e*H ≤ 3*N
  base : m ∣ M
  step : e ∣ M
  coprime : e.Coprime m
  depends : Depends m W
  nonneg : ∀ x, 0 ≤ W x
  bound : ∀ x, W x ≤ B
  average : Haar.mean M W ≤ 1

/-- The auxiliary measure need only involve primes strictly above H and at least 8. -/
structure Auxiliary (M H e m : ℕ) [NeZero M] (Z : ℕ → ℝ) (R δ : ℝ) : Prop
    extends Marginal M Z R δ where
  support : ∃ S : Finset ℕ, Flags S Z ∧
    (∀ p ∈ S, p.Prime) ∧ (∀ p ∈ S, H < p) ∧ (∀ p ∈ S, 8 ≤ p) ∧
    (∀ p ∈ S, e.Coprime p) ∧ (∀ p ∈ S, m.Coprime p) ∧ (∀ p ∈ S, p ∣ M)

variable {M N H e m : ℕ} [NeZero M] {W Z : ℕ → ℝ} {B R δ D t : ℝ}

omit [NeZero M] in
theorem modulus_dvd {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime)
    (hd : ∀ p ∈ S, p ∣ M) : Erase.modulus S ∣ M := by
  unfold Erase.modulus
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hps ih =>
    rw [prod_insert hps]
    have hc : p.Coprime (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes (hp p (mem_insert_self _ _)) (hp q (mem_insert_of_mem hq))).mpr
        (by rintro rfl; contradiction)
    exact hc.mul_dvd_of_dvd_of_dvd (hd p (mem_insert_self _ _))
      (ih (fun _ h => hp _ (mem_insert_of_mem h)) (fun _ h => hd _ (mem_insert_of_mem h)))

theorem Auxiliary.depends (hz : Auxiliary M H e m Z R δ) : Depends M Z := by
  obtain ⟨_, hf, _, _, _, _, _, hd⟩ := hz.support
  exact hf.depends hd

theorem Geometry.period (g : Geometry M N H e m W B) : e*m ∣ M :=
  g.coprime.mul_dvd_of_dvd_of_dvd g.step g.base

theorem Geometry.marked (g : Geometry M N H e m W B) :
    Depends (e*m) (fun n => Erase.mark e n * W n) :=
  ((Depends.mark e).of_dvd (dvd_mul_right _ _)).mul (g.depends.of_dvd (dvd_mul_left _ _))

theorem Geometry.mass (g : Geometry M N H e m W B) :
    Haar.mean M (fun n => Erase.mark e n * W n) ≤ 1 := by
  rw [mean_mul M g.step g.base g.coprime (Depends.mark e) g.depends, mean_mark M g.step, one_mul]
  exact g.average

theorem Geometry.tail (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ)
    (hr : Rate B R δ D t) :
    Haar.mean M (fun n => Erase.mark e n * W n * (Z n - clip D Z n)) ≤ δ := by
  obtain ⟨S, hf, hp, _, _, he, hm, hd⟩ := hz.support
  have hc : (e*m).Coprime (Erase.modulus S) := Nat.Coprime.prod_right fun p h =>
    (he p h).mul_left (hm p h)
  have hh : Depends (Erase.modulus S) (fun n => Z n - clip D Z n) :=
    hf.modulus.map (fun z => z - min z D)
  rw [mean_mul M g.period (modulus_dvd hp hd) hc g.marked hh]
  have hr' := hz.toMarginal.clip_tail hr
  exact (mul_le_mul g.mass hr' (mean_nonneg M (fun _ => sub_nonneg.mpr (min_le_left _ _)))
    zero_le_one).trans_eq (one_mul δ)

private theorem active_sum (L : ℕ) (hL : 0 < L) (F : ℕ → ℕ → ℝ)
    (hx : ∀ z, Depends L (fun x => F x z)) (n : ℕ) :
    F n n = ∑ c ∈ range L, (if n % L = c then 1 else 0) * F c n := by
  rw [sum_eq_single_of_mem (n % L) (mem_range.mpr (Nat.mod_lt _ hL))]
  · simp only [ite_true, one_mul]
    exact hx n _ _ (by simp [Nat.ModEq])
  intro c _ hc
  simp [Ne.symm hc]

/-- Complete-residue conditioning. -/
theorem separate_mean {L Q : ℕ} (hL : L ∣ M) (hQ : Q ∣ M) (hc : L.Coprime Q)
    (F : ℕ → ℕ → ℝ) (hx : ∀ z, Depends L (fun x => F x z))
    (hz : ∀ x, Depends Q (F x)) {C : ℝ} (h : ∀ x, Haar.mean M (F x) ≤ C) :
    Haar.mean M (fun n => F n n) ≤ C := by
  have hl := Nat.pos_of_dvd_of_pos hL (NeZero.pos _)
  let I (c n : ℕ) := if n % L = c then (1:ℝ) else 0
  have hi (c) : Depends L (I c) := by
    intro x y he
    simp only [I, show x % L = y % L from he]
  have hsum (n) : ∑ c ∈ range L, I c n = 1 := by
    simp [I, Nat.mod_lt n hl]
  have hs : ∑ c ∈ range L, Haar.mean M (I c) = 1 := by
    rw [← mean_sum M _ I]
    simp only [hsum, mean_const]
  let G (c n : ℕ) := I c n * F c n
  have he (n) : F n n = ∑ c ∈ range L, G c n := active_sum L hl F hx n
  simp only [he]
  rw [mean_sum M _ G]
  calc
    _ = ∑ c ∈ range L, Haar.mean M (I c) * Haar.mean M (F c) :=
      sum_congr rfl fun c _ => mean_mul M hL hQ hc (hi c) (hz c)
    _ ≤ ∑ c ∈ range L, Haar.mean M (I c) * C := by
      refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h c) (mean_nonneg M ?_)
      intro n; unfold I; split <;> simp
    _ = _ := by rw [← sum_mul, hs, one_mul]

/-- Sum of the compensated payoffs on the actual hits. -/
def score (e : ℕ) (W Z : ℕ → ℝ) (δ D t : ℝ) (f : Fin N → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ sites N e n, payoff δ t (W (n+i.val)) (f i) (clip D Z (n+i.val))

theorem Geometry.score_period (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (D t : ℝ) (f : Fin N → ℝ) :
    Depends M (score e W Z δ D t f) := by
  intro x y h
  unfold score
  refine sum_congr (sites_congr (h.of_dvd g.step)) fun i _ => ?_
  unfold clip
  rw [g.depends _ _ ((h.of_dvd g.base).add_right i.val), hz.depends _ _ (h.add_right i.val)]

theorem Geometry.score_moment (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (hr : Rate B R δ D t)
    (f : Fin N → ℝ) (hf : ∀ i, |f i| ≤ 4) :
    Haar.mean M (fun n => exp (score e W Z δ D t f n)) ≤ exp 18 := by
  obtain ⟨S, hflags, hp, hH, h8, he, hm, hd⟩ := hz.support
  have hc : (e*m).Coprime (Erase.modulus S) := Nat.Coprime.prod_right fun p h =>
    (he p h).mul_left (hm p h)
  let G (x) (i : Fin N) (z) := exp (payoff δ t (W (x+i.val)) (f i) (clip D Z z))
  have hg (x i) : Flags S (G x i) :=
    hflags.map (fun z => exp (payoff δ t (W (x+i.val)) (f i) (min z D)))
  let F (x z : ℕ) := ∏ i ∈ sites N e x, G x i (z+i.val)
  have hf' (n) : exp (score e W Z δ D t f n) = F n n := by unfold score F G; rw [exp_sum]
  simp only [hf']
  apply separate_mean g.period (modulus_dvd hp hd) hc F
  · intro z x y h
    unfold F
    refine prod_congr (sites_congr (h.of_dvd (dvd_mul_right e m))) fun i _ => ?_
    unfold G
    rw [g.depends _ _ ((h.of_dvd (dvd_mul_left m e)).add_right i.val)]
  · exact fun x a b h => prod_congr rfl fun i _ =>
      (hg x i).modulus _ _ (h.add_right i.val)
  intro x
  have hprod := product_moment M (sites N e x) Fin.val S hp h8 hd
    (fun p h => distinct_sites g.short (hH p h).le (he p h) x) (G x)
    (fun i _ => hg x i) (fun i _ =>
      hz.toMarginal.exp_bounds hr (g.nonneg _) (g.bound _) (hf i))
  refine hprod.trans ?_
  have hcost := exp_le_exp.mpr (cost_sites g.length g.divisor g.short hH x)
  have hle : (∏ i ∈ sites N e x, Haar.mean M (G x i)) ≤ 1 :=
    prod_le_one₀ (fun i _ => mean_nonneg M fun _ => (exp_pos _).le)
      (fun i _ => hz.toMarginal.exp_mean hr (g.nonneg _) (g.bound _) (hf i))
  exact (mul_le_of_le_one_right (exp_pos _).le hle).trans hcost

end ArrayChowla.Rows
end
end
