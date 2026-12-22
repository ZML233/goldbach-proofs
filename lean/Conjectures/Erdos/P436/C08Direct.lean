import Mathlib
import Conjectures.Erdos.P436.C07LinearForms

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

-- Chowla.Sample.Variance
/-! # Variance of sampled query sums -/

noncomputable section
open Finset Chowla.Law
noncomputable section
namespace Chowla.Sample

variable {θ : ℝ} {S : Finset ℤ} {R : Finset ℕ} {k : ℕ}
  {q : ℕ → Finset ℤ} {v : ℕ → ℝ}

private theorem avg_pair_le (hθ : 0 < θ) (hθ' : θ ≤ 1)
    {T T' : Finset ℤ} (ht : T ⊆ S) (ht' : T' ⊆ S)
    (hT : T.card = k) (hT' : T'.card = k)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    avg θ S (fun M => (x * (probe θ k T M - 1)) * (y * (probe θ k T' M - 1))) ≤
      if ¬ Disjoint T T' then 1/θ^k else 0 := by
  rw [show (fun M => (x * (probe θ k T M - 1)) * (y * (probe θ k T' M - 1))) =
        (fun M => (x * y) * ((probe θ k T M - 1) * (probe θ k T' M - 1))) from
          funext fun _ => mul_mul_mul_comm .., avg_mul]
  apply (le_abs_self _).trans
  rw [abs_mul, abs_mul, ite_not]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left (abs_nonneg _) hx).trans hy)).trans
    (abs_cov_le hθ hθ' ht hT ht' hT')

theorem avg_noise_le (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hq : ∀ d ∈ R, q d ⊆ S) (hk : ∀ d ∈ R, (q d).card = k)
    (hd : ∀ d ∈ R, (R.filter (fun e => ¬ Disjoint (q d) (q e))).card ≤ k^2)
    (hv : ∀ d ∈ R, |v d| ≤ 1) :
    avg θ S (fun M => (∑ d ∈ R, v d * (probe θ k (q d) M - 1))^2) ≤
      R.card * ((k : ℝ)^2 / θ^k) := by
  let a := fun (d : ℕ) M => v d * (probe θ k (q d) M - 1)
  have expand : (fun M => (∑ d ∈ R, a d M)^2) =
      (fun M => ∑ d ∈ R, ∑ e ∈ R, a d M * a e M) := by
    funext M
    rw [sq, sum_mul]
    exact sum_congr rfl fun d _ => mul_sum _ _ _
  change avg θ S (fun M => (∑ d ∈ R, a d M)^2) ≤ _
  rw [expand, avg_sum _ _ _ (fun d M => ∑ e ∈ R, a d M * a e M)]
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d hrd => ?_
  rw [avg_sum _ _ _ (fun e M => a d M * a e M)]
  refine (sum_le_sum fun e hre => avg_pair_le hθ hθ' (hq d hrd) (hq e hre)
    (hk d hrd) (hk e hre) (hv d hrd) (hv e hre)).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hd d hrd) (pow_pos hθ _).le

theorem abs_average_le {w : ℝ} (hw : (R.card : ℝ) ≤ w) (hv : ∀ d ∈ R, |v d| ≤ 1) :
    |(∑ d ∈ R, v d) / w| ≤ 1 := by
  rcases eq_or_lt_of_le ((Nat.cast_nonneg R.card).trans hw) with he | he
  · simp [← he]
  rw [abs_div, abs_of_pos he, div_le_one he]
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_card_nsmul R _ 1 hv).trans (by simpa using hw)

theorem avg_clipped_le (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hq : ∀ d ∈ R, q d ⊆ S) (hk : ∀ d ∈ R, (q d).card = k)
    (hd : ∀ d ∈ R, (R.filter (fun e => ¬ Disjoint (q d) (q e))).card ≤ k^2)
    (hv : ∀ d ∈ R, |v d| ≤ 1)
    {w U : ℝ} (hw : (R.card : ℝ) ≤ w) (hU : 0 < U) (hUw : U ≤ w) :
    avg θ S (fun M => ((∑ d ∈ R, v d) / w -
        clip ((∑ d ∈ R, v d * probe θ k (q d) M) / w))^2) ≤
      (k : ℝ)^2 / (U * θ^k) := by
  have hp := hU.trans_le hUw
  calc
    _ ≤ avg θ S (fun M => (∑ d ∈ R, v d * (probe θ k (q d) M - 1))^2 / w^2) := by
      apply sum_le_sum
      intro M _
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (pow_nonneg hθ.le _) (pow_nonneg (sub_nonneg.mpr hθ') _))
      simp only [mul_sub, mul_one, sum_sub_distrib, ← div_pow, sub_div]
      rw [← sq_abs, ← sq_abs (_ / _ - _ / _), abs_sub_comm (_ / _) (_ / _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (clip_dist (abs_average_le hw hv) _) _
    _ ≤ w * ((k : ℝ)^2 / θ^k) / w^2 := by
      rw [avg_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact (avg_noise_le hθ hθ' hq hk hd hv).trans (mul_le_mul_of_nonneg_right hw (by positivity))
    _ = (k : ℝ)^2 / (w * θ^k) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_right hUw (by positivity))

end Chowla.Sample
end
end

-- Chowla.Sample.Queries
/-! # Query sites for a fixed rational exterior list

Distinct queries of one divisor are distinct integer sites. A collision
between two divisors identifies their ratio, with only k² possible ratios.
-/

noncomputable section
open Finset Chowla.Divisors
noncomputable section
namespace Chowla.Sample

def offset (d : ℕ) (s : ℚ) : ℤ := ⌊(d:ℚ)*s⌋

def Clears (J : Finset ℚ) (d : ℕ) : Prop :=
  ∀ s ∈ J, (offset d s : ℚ) = d*s

def queries (J : Finset ℚ) (i d : ℕ) : Finset ℤ :=
  J.image (fun s => (i:ℤ) + offset d s)

def sites (H : ℕ) : Finset ℤ :=
  (range (3*H)).image (fun j : ℕ => (j:ℤ) - H)

def eligible (A : Finset ℕ) (D H : ℕ) (U : ℝ) (n : ℕ) : Finset ℤ :=
  (sites H).filter fun j => U ≤ wPlus A D ((n:ℤ) + j)

def divisors (A : Finset ℕ) (n : ℕ) : Finset ℕ :=
  A.filter (· ∣ n)

def kept (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U : ℝ) (n : ℕ) : Finset ℕ :=
  (divisors A n).filter fun d => ∀ s ∈ J, U ≤ wPlus A D ((n:ℤ) + offset d s)

variable {J : Finset ℚ} {A R : Finset ℕ} {d i H Q D : ℕ} {U : ℝ}

theorem Clears.of_dvd (h : Clears J D) (hd : D ∣ d) : Clears J d := by
  obtain ⟨a,rfl⟩ := hd
  intro s hs
  have e : ((D*a:ℕ):ℚ)*s = (((a:ℤ) * offset D s : ℤ):ℚ) := by
    rw [Int.cast_mul, Int.cast_natCast, h s hs, Nat.cast_mul]
    ring
  unfold offset
  rw [e, Int.floor_intCast]

theorem queries_card (h : Clears J d) (hd : 0 < d) (i : ℕ) :
    (queries J i d).card = J.card := by
  refine card_image_of_injOn fun s hs t ht he => ?_
  have eq : offset d s = offset d t := add_left_cancel he
  apply mul_left_cancel₀ (show (d:ℚ) ≠ 0 by positivity)
  rw [← h s hs, ← h t ht, eq]

theorem overlap_bound (hJ : 0 ∉ J) (hd : Clears J d)
    (hr : ∀ e ∈ R, Clears J e) (i : ℕ) :
    (R.filter (fun e => ¬ Disjoint (queries J i d) (queries J i e))).card ≤ J.card^2 := by
  let ratio := fun st : ℚ × ℚ => ⌊(d:ℚ) * st.1 / st.2⌋₊
  have sub : (R.filter (fun e => ¬ Disjoint (queries J i d) (queries J i e))) ⊆
      (J ×ˢ J).image ratio := by
    intro e he
    obtain ⟨her,hx⟩ := mem_filter.mp he
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hx
    obtain ⟨s,hs,es⟩ := mem_image.mp hx
    obtain ⟨t,ht,et⟩ := mem_image.mp hx'
    refine mem_image.mpr ⟨(s,t), mem_product.mpr ⟨hs,ht⟩, ?_⟩
    have ht0 : t ≠ 0 := fun h => hJ (h ▸ ht)
    have eq : offset d s = offset e t := add_left_cancel (es.trans et.symm)
    dsimp only [ratio]
    rw [← hd s hs, eq, hr e her t ht, mul_div_cancel_right₀ _ ht0, Nat.floor_natCast]
  exact (card_le_card sub).trans (card_image_le.trans (by rw [card_product, sq]))

theorem queries_subset (h : Clears J d)
    (hsize : ∀ s ∈ J, |(d:ℚ) * s| ≤ H) (hi : i < H) :
    queries J i d ⊆ sites H := by
  intro j hj
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hj
  have he := hsize s hs
  rw [← h s hs] at he
  have ho : |offset d s| ≤ (H:ℤ) := by exact_mod_cast he
  obtain ⟨lo,up⟩ := abs_le.mp ho
  refine mem_image.mpr ⟨((i:ℤ) + offset d s + H).toNat,
    mem_range.mpr ?_, ?_⟩ <;> omega

theorem kept_subset (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U : ℝ) (n : ℕ) :
    kept A D J U n ⊆ A := (filter_subset _ _).trans (filter_subset _ _)

theorem divisors_card (A : Finset ℕ) (n : ℕ) :
    ((divisors A n).card:ℝ) = w A n := by
  simp only [divisors, w_nat, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem kept_card_le (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U : ℝ) (n : ℕ) :
    ((kept A D J U n).card:ℝ) ≤ w A n := by
  rw [← divisors_card]
  exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))

theorem sites_card (H : ℕ) : (sites H).card = 3*H := by
  rw [sites, card_image_of_injective, card_range]
  intro a b h
  dsimp at h
  omega

theorem kept_eligible {n : ℕ} (hd : d ∈ kept A D J U (n+i)) (hc : Clears J d)
    (hsize : ∀ s ∈ J, |(d:ℚ) * s| ≤ H) (hi : i < H) :
    queries J i d ⊆ eligible A D H U n := by
  intro j hj
  refine mem_filter.mpr ⟨queries_subset hc hsize hi hj, ?_⟩
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hj
  simpa only [Int.natCast_add, add_assoc] using (mem_filter.mp hd).2 s hs

theorem kept_of_eligible {n : ℕ} {M : Finset ℤ} (hd : d ∈ divisors A (n+i))
    (hM : M ⊆ eligible A D H U n) (hq : queries J i d ⊆ M) :
    d ∈ kept A D J U (n+i) := by
  refine mem_filter.mpr ⟨hd, fun s hs => ?_⟩
  have h : (i:ℤ) + offset d s ∈ queries J i d := mem_image.mpr ⟨s, hs, rfl⟩
  simpa only [Int.natCast_add, add_assoc] using (mem_filter.mp (hM (hq h))).2

theorem eligible_card_le (hQ : 0 < Q) (ha : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    (hD : 0 < D) (hd : ∀ d ∈ A, D ∣ d) (hU : 0 < U) (hH : 2*Q ≤ H) (n : ℕ) :
    ((eligible A D H U n).card:ℝ) ≤ (3*D+1:ℝ) * H * mass A / U := by
  rw [le_div_iff₀ hU]
  calc
    _ = ∑ _j ∈ eligible A D H U n, U := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ eligible A D H U n, wPlus A D ((n:ℤ) + j) :=
      sum_le_sum fun _ hj => (mem_filter.mp hj).2
    _ ≤ ∑ j ∈ sites H, wPlus A D ((n:ℤ) + j) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => wPlus_nonneg ..
    _ = ∑ j ∈ range (3*H), wPlus A D ((n:ℤ)-H+j) := by
      rw [sites, sum_image]
      · exact sum_congr rfl fun _ _ => congrArg _ (by omega)
      · intro a _ b _ he
        dsimp at he
        omega
    _ ≤ _ := by
      apply (sum_wPlus_le _ _ _ _ hQ ha hD hd).trans
      apply mul_le_mul_of_nonneg_right _ (mass_nonneg _)
      have e : 2*(Q:ℝ) ≤ H := by exact_mod_cast hH
      push_cast
      linarith only [e]

end Chowla.Sample
end
end

-- Chowla.Direct.Unit
/-! # Unit bounds on normalized Gowers norms -/

noncomputable section

open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Direct

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype B] [DecidableEq B]
  {φ : A →+ B} {Q : Finset A}

/-- Unit-bounded entries give a unit-bounded normalized Gowers power.
The interval or finite support may be empty. -/
theorem finiteSupportGowersNorm_pow_le_one_of_embedding
    (hφ : ReflectsPairSums φ (Q : Set A)) (j : ℕ) (f : A → ℂ)
    (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1) :
    finiteSupportGowersNorm (j + 1) Q f ^ (2 ^ (j + 1)) ≤ 1 := by
  rw [finiteSupportGowersNorm_eq_restricted hφ, restrictedGowersNorm_imageExtension_pow hφ]
  let X := SupportedCube (j + 1) (Q : Set A)
  by_cases hX : Nat.card X = 0
  · rw [hX, Nat.cast_zero, div_zero]
    exact zero_le_one
  have hpos : (0 : ℝ) < Nat.card X := by exact_mod_cast Nat.pos_of_ne_zero hX
  rw [div_le_iff₀ hpos, one_mul]
  apply (Complex.re_le_norm _).trans
  unfold supportedCubeSum
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _p : X, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro p _
      simp only [mixedCubeProduct, norm_prod, conjugationPower_norm]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun ω _ => hf _ (p.property ω))
    _ = _ := by simp [Nat.card_eq_fintype_card]

/-- The normalized Gowers norm of a one-bounded sequence is at most one. -/
theorem finiteSupportGowersNorm_le_one_of_embedding
    (hφ : ReflectsPairSums φ (Q : Set A)) (j : ℕ) (f : A → ℂ)
    (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1) :
    finiteSupportGowersNorm (j + 1) Q f ≤ 1 := by
  apply le_of_pow_le_pow_left₀ (pow_ne_zero (j + 1) (by decide : (2 : ℕ) ≠ 0)) zero_le_one
  rw [one_pow]
  exact finiteSupportGowersNorm_pow_le_one_of_embedding hφ j f hf

end Chowla.Direct
end

-- Chowla.Direct.Padding
/-! # From cyclic detection to detection on a cut interval

The correlation uses the uniform measure of the full interval even when
the test has a shorter support. Move the cut to the zero-extended input,
then remove it inside the cyclic Gowers norm.
-/

noncomputable section

open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Direct

variable {N M a b : ℕ} [NeZero N] [NeZero M]

/-- The only loss in the pairing is the density of the original interval
inside the padded group. The indicator is transferred to the first slot. -/
theorem norm_padded_correlation (hMN : M ≤ N) (hab : a ≤ b) (hb : b ≤ M)
    (v u : ℤ → ℂ) :
    ‖finiteCorrelation Finset.univ
      (fun y : ZMod N =>
        imageExtension (integerCyclicMap N) (Finset.Ico 0 (M : ℤ)) v y *
        finiteIndicator (cyclicInterval (a : ZMod N) (b - a)) y)
      (fun y => u y.val)‖ =
    ((M : ℝ) / N) * ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
      (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x)‖ := by
  let Q := Finset.Ico 0 (M : ℤ)
  let I := cyclicInterval (a : ZMod N) (b - a)
  let J := Finset.Ico (a : ℤ) (b : ℤ)
  let φ := integerCyclicMap N
  have hQ : Q.Nonempty :=
    ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast NeZero.pos M⟩⟩
  have hcard : Q.card = M := by simp [Q]
  have hpair : (𝔼 x ∈ Q, v x * (finiteIndicator I (φ x) * star (u (φ x).val))) =
      finiteCorrelation Q v (fun x => u x * finiteIndicator J x) := by
    apply Finset.expect_congr rfl
    intro x hx
    obtain ⟨hx0, hxm⟩ := Finset.mem_Ico.mp hx
    have hval : ((φ x).val : ℤ) = x := by
      change (((x : ZMod N).val : ℕ) : ℤ) = x
      rw [ZMod.val_intCast, Int.emod_eq_of_lt hx0 (by omega)]
    have hmem : φ x ∈ I ↔ x ∈ J := by
      rw [mem_cyclicInterval_representatives a b hab (hb.trans hMN), Finset.mem_Ico]
      omega
    rw [hval]
    by_cases hxJ : x ∈ J <;> simp [finiteIndicator, hmem, hxJ]
  have he := expect_imageExtension_mul φ Q hQ v
    (fun y => finiteIndicator I y * star (u y.val))
  rw [hpair, hcard, ZMod.card] at he
  unfold finiteCorrelation
  simp only [mul_assoc]
  rw [he, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  rfl

/-- Quantitative detector transfer for an arbitrary word. The loss in
the output is polynomial in the cyclic lower bound, with exponent
depending only on the Gowers order. -/
theorem interval_cut_of_cyclic (s : ℕ) (hMN : 2 * M ≤ N) (hab : a ≤ b) (hb : b ≤ M)
    (v u : ℤ → ℂ) (hv : ∀ x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ≤ 1)
    {ρ η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : ρ ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
      (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x)‖)
    (hdet : ∀ f : ZMod N → ℂ, (∀ y, ‖f y‖ ≤ 1) →
      ((M : ℝ) / N) * ρ ≤ ‖finiteCorrelation Finset.univ f (fun y => u y.val)‖ →
      η ≤ gowersNorm (s + 2) f) :
    (η / 2) ^ (2 ^ (s + 2) + 1) / 4 ≤
      finiteSupportGowersNorm (s + 2) (Finset.Ico 0 (M : ℤ)) v := by
  let Q := Finset.Ico 0 (M : ℤ)
  let I := cyclicInterval (a : ZMod N) (b - a)
  let φ := integerCyclicMap N
  let g := imageExtension φ Q v
  have hQ : Q.Nonempty :=
    ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast NeZero.pos M⟩⟩
  have hφ : ReflectsPairSums φ (Q : Set ℤ) :=
    integerInterval_reflectsPairSums N 0 M (by omega)
  have hg (y : ZMod N) : ‖g y‖ ≤ 1 := imageExtension_norm_le_one φ Q v hφ.injOn hv y
  have hcut : η ≤ gowersNorm (s + 2) (fun y => g y * finiteIndicator I y) := by
    apply hdet
    · intro y
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (finiteIndicator_norm_le_one I y)).trans (hg y)
    · rw [norm_padded_correlation (by omega : M ≤ N) hab hb v u]
      exact mul_le_mul_of_nonneg_left hc (by positivity)
  exact (gowersNorm_transfer_cyclicInterval s g hg (a : ZMod N) (b - a) hη hη1 hcut).trans
    (gowersNorm_imageExtension_le_finiteSupport (s + 1) φ Q hQ hφ v)

end Chowla.Direct
end

-- Chowla.Direct.Transfer
/-! # A uniform quantitative bound for the interval detector -/

noncomputable section

open OAI.Erdos3

namespace Chowla.Direct

/-- A test for which one has a cyclic Gowers lower bound. The extra
eight units in the input budget cover the density lost by padding. -/
def CyclicWitness (d c : ℕ) (p : ℝ) (u : ℤ → ℂ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (f : ZMod N → ℂ), (∀ x, ‖f x‖ ≤ 1) →
    Real.exp (-(p + 8)) ≤ ‖finiteCorrelation Finset.univ f (fun x => u x.val)‖ →
    Real.exp (-((p + 8 + c) ^ c)) ≤ gowersNorm (d + 1) f

private theorem padded_threshold (M : ℕ) [NeZero M] (p : ℝ) :
    Real.exp (-(p + 8)) ≤ ((M : ℝ) / ((2 * M : ℕ) : ℝ)) * Real.exp (-p) := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  calc
    _ = Real.exp (-p - 8) := by congr 1; ring
    _ ≤ Real.exp (-p) / 8 := exp_sub_eight_le_eighth_exp _
    _ ≤ Real.exp (-p) / 2 := by gcongr; norm_num
    _ = _ := by push_cast; field_simp

private theorem cutoff_threshold (s c : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    Real.exp (-cyclicCutoffBudget s c p) ≤ Real.exp (-((p + 8 + c) ^ c)) := by
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  have hfac : (1 : ℝ) ≤ ((2 ^ (s + 2) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_two_pow
  unfold cyclicCutoffBudget
  exact (le_mul_of_one_le_left (by positivity) hfac).trans (le_add_of_nonneg_left (by positivity))

/-- Degree at least one is essential for removing an interval cutoff.
The resulting exponent is uniform in the test, the cut, and the length. -/
theorem exists_cut_transfer (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      ∀ u : ℤ → ℂ, CyclicWitness d c p u →
      ∀ (M : ℕ) [NeZero M] (a b : ℕ), a ≤ b → b ≤ M →
      ∀ v : ℤ → ℂ, (∀ x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ≤ 1) →
      Real.exp (-p) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
        (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x)‖ →
      Real.exp (-((p + C) ^ C)) ≤
        finiteSupportGowersNorm (d + 1) (Finset.Ico 0 (M : ℤ)) v := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨C, hC, hbound⟩ := exists_cyclicDetectionBudget_bound s c
  refine ⟨C, hC, ?_⟩
  intro p hp u hu M _ a b hab hb v hv hc
  refine (Real.exp_le_exp.mpr (neg_le_neg (hbound p hp))).trans
    ((cyclic_transfer_exponential s c p).trans ?_)
  apply interval_cut_of_cyclic s (le_refl (2 * M)) hab hb v u hv (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (cyclicCutoffBudget_nonneg s c hp))) hc
  intro f hf h
  exact (cutoff_threshold s c hp).trans (hu (2 * M) f hf ((padded_threshold M p).trans h))

end Chowla.Direct
end

-- Chowla.Direct.Moments
/-! # Controlling discarded entries by high moments

This comparison permits a large pointwise input in a direct test when
its values above the chosen truncation level have a small moment.
-/

noncomputable section

open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Direct

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A moment bound without any supremum assumption. -/
theorem norm_gowersMoment_le_moment (s : ℕ) (v : G → ℂ) :
    ‖gowersMoment s v‖ ≤ 𝔼 x, ‖v x‖ ^ (2 ^ s) := by
  induction s generalizing v with
  | zero =>
    simp only [gowersMoment, pow_zero, pow_one]
    exact RCLike.norm_expect_le (K := ℂ)
  | succ s ih =>
    let a (x : G) := ‖v x‖ ^ (2 ^ s)
    have hstep (h : G) : (𝔼 x, a x * a (x + h)) ≤ 𝔼 x, a x ^ 2 := by
      have he : (𝔼 x, a (x + h) ^ 2) = 𝔼 x, a x ^ 2 :=
        Fintype.expect_equiv (Equiv.addRight h) _ _ (fun _ => rfl)
      have hcs := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ a (fun x => a (x + h))
      rw [he, ← pow_two] at hcs
      exact le_of_sq_le_sq hcs (Finset.expect_nonneg fun x _ => sq_nonneg (a x))
    calc
      _ ≤ 𝔼 h, ‖gowersMoment s (multiplicativeDerivative v h)‖ :=
        RCLike.norm_expect_le (K := ℂ)
      _ ≤ 𝔼 _h : G, 𝔼 x, a x ^ 2 := by
        apply Finset.expect_le_expect
        intro h _
        apply (ih _).trans
        simpa only [a, multiplicativeDerivative, norm_mul, norm_star, mul_pow] using hstep h
      _ = _ := by simp only [a, Fintype.expect_const, pow_succ (2 : ℕ) s, pow_mul]

theorem gowersNorm_pow_le_moment (s : ℕ) (v : G → ℂ) :
    gowersNorm (s + 1) v ^ (2 ^ (s + 1)) ≤ 𝔼 x, ‖v x‖ ^ (2 ^ (s + 1)) := by
  rw [gowersNorm_pow, ← norm_gowersMoment]
  exact norm_gowersMoment_le_moment _ v

/-- An embedding into a larger group preserves unnormalized moments. -/
theorem sum_imageExtension_norm_pow {A : Type*} [AddCommGroup A]
    [DecidableEq G] (φ : A →+ G) (Q : Finset A) (hφ : Set.InjOn φ (Q : Set A))
    (v : A → ℂ) {k : ℕ} (hk : k ≠ 0) :
    ∑ y, ‖imageExtension φ Q v y‖ ^ k = ∑ x ∈ Q, ‖v x‖ ^ k := by
  calc
    _ = ∑ y ∈ Q.image φ, ‖imageExtension φ Q v y‖ ^ k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ hy
      rw [imageExtension_eq_zero v (by simpa using hy), norm_zero, zero_pow hk]
    _ = _ := by
      rw [Finset.sum_image hφ]
      exact Finset.sum_congr rfl fun x hx => by rw [imageExtension_apply hφ _ hx]

/-- Uniformly over all positive interval lengths, the normalized Gowers
norm is at most twice the normalized moment norm. -/
theorem finiteSupportGowersNorm_le_of_moment (s : ℕ) {M : ℕ} [NeZero M] (v : ℤ → ℂ)
    {η : ℝ} (hη : 0 ≤ η)
    (h : (𝔼 x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ^ (2 ^ (s + 1))) ≤ η ^ (2 ^ (s + 1))) :
    finiteSupportGowersNorm (s + 1) (Finset.Ico 0 (M : ℤ)) v ≤ 2 * η := by
  let Q := Finset.Ico 0 (M : ℤ)
  let φ := integerCyclicMap (2 * M)
  let k := 2 ^ (s + 1)
  have hk : k ≠ 0 := pow_ne_zero _ (by decide)
  have hQ : Q.Nonempty :=
    ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast NeZero.pos M⟩⟩
  have hcard : Q.card = M := by simp [Q]
  have hφ : ReflectsPairSums φ (Q : Set ℤ) :=
    integerInterval_reflectsPairSums (2 * M) 0 M (by omega)
  have hp : (𝔼 y, ‖imageExtension φ Q v y‖ ^ k) ≤ η ^ k := by
    refine le_trans ?_ h
    rw [Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
      sum_imageExtension_norm_pow φ Q hφ.injOn v hk, ZMod.card]
    apply div_le_div_of_nonneg_left
    · exact Finset.sum_nonneg fun _ _ => by positivity
    · exact_mod_cast hQ.card_pos
    · exact_mod_cast hcard.trans_le (by omega : M ≤ 2 * M)
  have hg := le_of_pow_le_pow_left₀ hk hη
    ((gowersNorm_pow_le_moment s (imageExtension φ Q v)).trans hp)
  have hden := (density_mul_finiteSupportGowersNorm_le s φ Q hQ hφ v).trans hg
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hratio : (Q.card : ℝ) / Fintype.card (ZMod (2 * M)) = 1 / 2 := by
    rw [hcard, ZMod.card]
    push_cast
    field_simp
  rw [hratio] at hden
  change finiteSupportGowersNorm (s + 1) Q v ≤ 2 * η
  linarith

end Chowla.Direct
end

-- Chowla.Direct.Periodic
/-! # Periodic factors in the direct estimate

A mask on a residue class contracts the normalized interval Gowers norm.
Take a cyclic model with modulus divisible by the period and reflecting
all additive quadruples in the interval. The support normalization in
the model cancels, even for a very large modulus.
-/

noncomputable section

open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Direct

/-- A multiplier factoring through a finite quotient is bounded on
Gowers norms of order at least two, with cost at most its ℓ¹ norm. -/
theorem gowersNorm_mul_pullback {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [Fintype K] [DecidableEq K]
    (s : ℕ) (φ : G →+ K) (w : K → ℂ) (f : G → ℂ) :
    gowersNorm (s + 2) (fun x => f x * w (φ x)) ≤
      (∑ a, ‖w a‖) * gowersNorm (s + 2) f := by
  let g (a : K) (x : G) := w a * (f x * finiteIndicator {a} (φ x))
  have he : (fun x => f x * w (φ x)) = (fun x => ∑ a, g a x) := by
    funext x
    rw [Finset.sum_eq_single (φ x)]
    · simp [g, finiteIndicator, mul_comm]
    · intro a _ h
      simp [g, finiteIndicator, Ne.symm h]
    · simp
  rw [he, Finset.sum_mul]
  apply (gowersNorm_sum (s + 1) g).trans
  apply Finset.sum_le_sum
  intro a _
  unfold g
  rw [gowersNorm_const_mul]
  exact mul_le_mul_of_nonneg_left (gowersNorm_mul_fiber s φ a f) (norm_nonneg _)

/-- Periodic multiplication on the integers. The embedding has no effect
on the normalized estimate, so the interval can have any length. -/
theorem finiteSupportGowersNorm_mul_periodic (s : ℕ) {q : ℕ} [NeZero q]
    (w : ZMod q → ℂ) (v : ℤ → ℂ) (a b : ℤ) :
    finiteSupportGowersNorm (s + 2) (Finset.Ico a b)
      (fun x => v x * w (x : ZMod q)) ≤
      (∑ j, ‖w j‖) * finiteSupportGowersNorm (s + 2) (Finset.Ico a b) v := by
  let M := 2 * (b - a).toNat + 1
  have hM : 0 < M := Nat.succ_pos _
  let N := M * q
  have hN : M ≤ N := Nat.le_mul_of_pos_right M (NeZero.pos q)
  let : NeZero N := ⟨(hM.trans_le hN).ne'⟩
  let φ := integerCyclicMap N
  let ψ := (ZMod.castHom (dvd_mul_left q M) (ZMod q)).toAddMonoidHom
  let I := Finset.Ico a b
  have hφ : ReflectsPairSums φ (I : Set ℤ) :=
    integerInterval_reflectsPairSums N a b (by unfold M at hN; omega)
  have he : imageExtension φ I (fun x => v x * w (x : ZMod q)) =
      fun y => imageExtension φ I v y * w (ψ y) := by
    funext y
    by_cases hy : y ∈ φ '' (I : Set ℤ)
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [imageExtension_apply hφ.injOn _ hx, imageExtension_apply hφ.injOn _ hx]
      have hcast : ψ (φ x) = (x : ZMod q) := by
        change (ZMod.castHom (dvd_mul_left q M) (ZMod q)) (x : ZMod N) = _
        rw [map_intCast]
      rw [hcast]
    · rw [imageExtension_eq_zero _ hy, imageExtension_eq_zero _ hy, zero_mul]
  rw [finiteSupportGowersNorm_eq_restricted hφ, finiteSupportGowersNorm_eq_restricted hφ,
    restrictedGowersNorm, restrictedGowersNorm, restrictTo_imageExtension,
    restrictTo_imageExtension, he, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (gowersNorm_mul_pullback s ψ w _)
    (gowersNorm_nonneg (s + 1) _)

/-- Interval detection with a periodic weight. A bound by exp(B) on
the sum of the absolute weights costs B in the final exponent.
For a single residue class one can take B = 0. -/
theorem exists_periodic_cut_transfer (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      ∀ u : ℤ → ℂ, CyclicWitness d c p u →
      ∀ (q : ℕ) [NeZero q] (w : ZMod q → ℂ) (B : ℝ),
      (∀ j, ‖w j‖ ≤ 1) → (∑ j, ‖w j‖) ≤ Real.exp B →
      ∀ (M : ℕ) [NeZero M] (a b : ℕ), a ≤ b → b ≤ M →
      ∀ v : ℤ → ℂ, (∀ x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ≤ 1) →
      Real.exp (-p) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
        (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x * w (x : ZMod q))‖ →
      Real.exp (-((p + C) ^ C + B)) ≤
        finiteSupportGowersNorm (d + 1) (Finset.Ico 0 (M : ℤ)) v := by
  obtain ⟨C, hC, htr⟩ := exists_cut_transfer d hd c
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  refine ⟨C, hC, ?_⟩
  intro p hp u hu q _ w B hw hB M _ a b hab hb v hv hc
  let g : ℤ → ℂ := fun x => v x * star (w (x : ZMod q))
  have hg (x) (hx : x ∈ Finset.Ico 0 (M : ℤ)) : ‖g x‖ ≤ 1 := by
    dsimp only [g]
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw _)).trans (hv x hx)
  have hcorr : Real.exp (-p) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) g
      (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x)‖ := by
    simpa only [g, finiteCorrelation, star_mul, mul_assoc] using hc
  have hdet := htr p hp u hu M a b hab hb g hg hcorr
  have hnorm := finiteSupportGowersNorm_mul_periodic s (fun j => star (w j)) v 0 M
  simp only [norm_star] at hnorm
  have hn : 0 ≤ finiteSupportGowersNorm (s + 2) (Finset.Ico 0 (M : ℤ)) v := by
    rw [finiteSupportGowersNorm_eq_restricted
      (integerInterval_reflectsPairSums (2 * M) 0 M (by omega))]
    exact restrictedGowersNorm_nonneg (s + 1) _ _
  rw [show -((p + C) ^ C + B) = -(p + C) ^ C - B by ring,
    Real.exp_sub, div_le_iff₀ (Real.exp_pos _), mul_comm]
  exact hdet.trans (hnorm.trans (mul_le_mul_of_nonneg_right hB hn))

end Chowla.Direct
end

-- Chowla.Direct.Truncation
/-! # A direct estimate under a high moment hypothesis

A bounded-input detector can be applied to a truncated and rescaled
input. A single higher moment controls both the error in the correlation
and the error in the normalized Gowers norm.
-/

noncomputable section

open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Direct

/-- Scalar homogeneity with the supported-cube normalization. -/
theorem finiteSupportGowersNorm_const_mul {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype B] [DecidableEq B] {φ : A →+ B} {Q : Finset A}
    (hφ : ReflectsPairSums φ (Q : Set A)) (s : ℕ) (c : ℂ) (v : A → ℂ) :
    finiteSupportGowersNorm (s + 1) Q (fun x => c * v x) =
      ‖c‖ * finiteSupportGowersNorm (s + 1) Q v := by
  have he : imageExtension φ Q (fun x => c * v x) = fun y => c * imageExtension φ Q v y := by
    funext y
    by_cases hy : y ∈ φ '' (Q : Set A)
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [imageExtension_apply hφ.injOn _ hx, imageExtension_apply hφ.injOn _ hx]
    · rw [imageExtension_eq_zero _ hy, imageExtension_eq_zero _ hy, mul_zero]
  rw [finiteSupportGowersNorm_eq_restricted hφ, finiteSupportGowersNorm_eq_restricted hφ,
    restrictedGowersNorm, restrictedGowersNorm, restrictTo_imageExtension,
    restrictTo_imageExtension, he, gowersNorm_const_mul, mul_div_assoc]

/-- Signed correction which deletes all entries of modulus greater
than the cap. -/
noncomputable def correction (A : ℝ) (v : ℤ → ℂ) (x : ℤ) :=
  if ‖v x‖ ≤ A then 0 else -v x

theorem correction_moment {A R : ℝ} (hA : 1 ≤ A) (Q : Finset ℤ) (v : ℤ → ℂ)
    {k D : ℕ} (hm : (𝔼 x ∈ Q, ‖v x‖ ^ (D + k)) ≤ R * A ^ k)
    {j : ℕ} (hj : j ≠ 0) (hjD : j ≤ D) :
    (𝔼 x ∈ Q, ‖correction A v x‖ ^ j) ≤ R := by
  have hpos : 0 < A := zero_lt_one.trans_le hA
  apply le_of_mul_le_mul_right _ (pow_pos hpos k)
  rw [Finset.expect_mul]
  apply le_trans _ hm
  apply Finset.expect_le_expect
  intro x _
  unfold correction
  split_ifs with hx
  · rw [norm_zero, zero_pow hj, zero_mul]
    positivity
  · rw [norm_neg, pow_add]
    exact mul_le_mul (pow_le_pow_right₀ (hA.trans ((lt_of_not_ge hx).le)) hjD)
      (pow_le_pow_left₀ hpos.le ((lt_of_not_ge hx).le) k) (by positivity) (by positivity)

/-- Transfer a bounded detector to inputs controlled only in a higher
moment. The final error is independent of the length. -/
theorem detector_of_moment (s : ℕ) {M : ℕ} [NeZero M] (u v : ℤ → ℂ)
    {A ε δ η : ℝ} {k : ℕ} (hA : 1 ≤ A) (hε : 0 ≤ ε)
    (hu : ∀ x ∈ Finset.Ico 0 (M : ℤ), ‖u x‖ ≤ 1)
    (hm : (𝔼 x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ^ (2 ^ (s + 1) + k)) ≤
      ε ^ (2 ^ (s + 1)) * A ^ k)
    (hc : A * δ + ε ^ (2 ^ (s + 1)) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v u‖)
    (hdet : ∀ g : ℤ → ℂ, (∀ x ∈ Finset.Ico 0 (M : ℤ), ‖g x‖ ≤ 1) →
      δ ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) g u‖ →
      η ≤ finiteSupportGowersNorm (s + 1) (Finset.Ico 0 (M : ℤ)) g) :
    A * η ≤ finiteSupportGowersNorm (s + 1) (Finset.Ico 0 (M : ℤ)) v + 2 * ε := by
  let Q := Finset.Ico 0 (M : ℤ)
  let t := correction A v
  let f (x : ℤ) := v x + t x
  let g (x : ℤ) := (A : ℂ)⁻¹ * f x
  have hpos : 0 < A := zero_lt_one.trans_le hA
  have hscale : ‖(A : ℂ)⁻¹‖ = A⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  have hg (x) (_hx : x ∈ Q) : ‖g x‖ ≤ 1 := by
    unfold g
    rw [norm_mul, hscale, inv_mul_le_iff₀ hpos, mul_one]
    unfold f t correction
    split_ifs with h
    · simpa using h
    · simpa using hpos.le
  have ht : ‖finiteCorrelation Q t u‖ ≤ ε ^ (2 ^ (s + 1)) := by
    have h1 := correction_moment hA Q v hm (one_ne_zero : (1 : ℕ) ≠ 0) Nat.one_le_two_pow
    simp only [pow_one] at h1
    apply le_trans _ h1
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le_expect
    intro x hx
    rw [norm_mul, norm_star]
    exact mul_le_of_le_one_right (norm_nonneg _) (hu x hx)
  have he : finiteCorrelation Q v u = finiteCorrelation Q f u - finiteCorrelation Q t u := by
    simp only [finiteCorrelation, f, add_mul, Finset.expect_add_distrib, add_sub_cancel_right]
  have hc' : δ ≤ ‖finiteCorrelation Q g u‖ := by
    have hcg : finiteCorrelation Q g u = (A : ℂ)⁻¹ * finiteCorrelation Q f u := by
      simp only [finiteCorrelation, g, mul_assoc, Finset.mul_expect]
    rw [hcg, norm_mul, hscale, le_inv_mul_iff₀ hpos]
    rw [he] at hc
    linarith [norm_sub_le (finiteCorrelation Q f u) (finiteCorrelation Q t u)]
  have hdet' := hdet g hg hc'
  have hφ := integerInterval_reflectsPairSums (2 * M) 0 M (by omega)
  rw [finiteSupportGowersNorm_const_mul hφ s (A : ℂ)⁻¹ f, hscale, le_inv_mul_iff₀ hpos] at hdet'
  have ht' : finiteSupportGowersNorm (s + 1) Q t ≤ 2 * ε :=
    finiteSupportGowersNorm_le_of_moment s t hε
      (correction_moment hA Q v hm (pow_ne_zero _ (by decide)) le_rfl)
  exact hdet'.trans ((finiteSupportGowersNorm_add_of_embedding hφ s v t).trans
    (add_le_add le_rfl ht'))

end Chowla.Direct
end

-- Chowla.Direct.Weighted
/-! # A detector with periodic weights and high moments

This variant is useful when the tested sequence is an unbounded
sieve weight. The cap, moment, and tolerance may all vary with the
length. The detector exponent is independent of these parameters.
-/

noncomputable section

open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Direct

/-- Take a periodic and interval cut of the test, and truncate the input
using one higher moment. This result also applies when the period is
longer than the interval. -/
theorem exists_weighted_cut_transfer (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      ∀ u : ℤ → ℂ, CyclicWitness d c p u → (∀ x, ‖u x‖ ≤ 1) →
      ∀ (q : ℕ) [NeZero q] (w : ZMod q → ℂ) (B : ℝ),
      (∀ j, ‖w j‖ ≤ 1) → (∑ j, ‖w j‖) ≤ Real.exp B →
      ∀ (M : ℕ) [NeZero M] (a b : ℕ), a ≤ b → b ≤ M →
      ∀ (v : ℤ → ℂ) (A ε : ℝ) (k : ℕ), 1 ≤ A → 0 ≤ ε →
      (𝔼 x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ^ (2 ^ (d + 1) + k)) ≤
        ε ^ (2 ^ (d + 1)) * A ^ k →
      A * Real.exp (-p) + ε ^ (2 ^ (d + 1)) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
        (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x * w (x : ZMod q))‖ →
      A * Real.exp (-((p + C) ^ C + B)) ≤
        finiteSupportGowersNorm (d + 1) (Finset.Ico 0 (M : ℤ)) v + 2 * ε := by
  obtain ⟨C, hC, hdet⟩ := exists_periodic_cut_transfer d hd c
  refine ⟨C, hC, ?_⟩
  intro p hp u hu hunit q _ w B hw hB M _ a b hab hb v A ε k hA hε hm hc
  refine detector_of_moment d _ v hA hε ?_ hm hc (hdet p hp u hu q w B hw hB M a b hab hb)
  intro x _
  rw [norm_mul, norm_mul]
  apply (mul_le_of_le_one_right (by positivity) (hw _)).trans
  exact (mul_le_of_le_one_right (norm_nonneg _) (finiteIndicator_norm_le_one _ x)).trans (hunit x)

end Chowla.Direct
end

-- Chowla.Direct.Cyclic
/-! # Using a high-moment detector with an ambient cyclic cube estimate -/

noncomputable section

open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Direct

variable {D M : ℕ} [NeZero D] [NeZero M]

/-- Zero extension via canonical nonnegative representatives. -/
noncomputable def padded (D M : ℕ) (v : ℤ → ℂ) (x : ZMod D) : ℂ :=
  if x.val < M then v (x.val : ℤ) else 0

omit [NeZero M] in
theorem padded_eq_imageExtension (hMD : 2 * M ≤ D) (v : ℤ → ℂ) :
    padded D M v = imageExtension (integerCyclicMap D) (Finset.Ico 0 (M : ℤ)) v := by
  have hφ := integerInterval_reflectsPairSums D 0 M (by omega)
  have hv (y : ℤ) (hy : y ∈ Finset.Ico 0 (M : ℤ)) :
      (((integerCyclicMap D y).val : ℕ) : ℤ) = y := by
    obtain ⟨hy0, hyM⟩ := Finset.mem_Ico.mp hy
    change (((y : ZMod D).val : ℕ) : ℤ) = y
    rw [ZMod.val_intCast, Int.emod_eq_of_lt hy0 (by omega)]
  funext x
  by_cases h : x.val < M
  · have hx : (x.val : ℤ) ∈ Finset.Ico 0 (M : ℤ) := Finset.mem_Ico.mpr (by omega)
    have he := imageExtension_apply hφ.injOn v hx
    have he' : integerCyclicMap D (x.val : ℤ) = x := by
      change ((x.val : ℤ) : ZMod D) = x
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [he'] at he
    rw [padded, ite_eq_left h, he]
  · rw [padded, ite_eq_right h]
    symm
    apply imageExtension_eq_zero
    rintro ⟨y,hy,rfl⟩
    have := hv y hy
    have := (Finset.mem_Ico.mp hy).2
    omega

/-- Comparison with a cube average on any sufficiently large cyclic group. -/
theorem density_mul_norm_le_padded (hMD : 2 * M ≤ D) (s : ℕ) (v : ℤ → ℂ) :
    ((M : ℝ) / D) * finiteSupportGowersNorm (s + 1) (Finset.Ico 0 (M : ℤ)) v ≤
      gowersNorm (s + 1) (padded D M v) := by
  rw [padded_eq_imageExtension hMD]
  have hQ : (Finset.Ico 0 (M : ℤ)).Nonempty :=
    ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast NeZero.pos M⟩⟩
  have hφ := integerInterval_reflectsPairSums D 0 M (by omega)
  simpa using density_mul_finiteSupportGowersNorm_le s _ _ hQ hφ v

/-- The weighted direct proof can end with a cyclic Gowers norm.
No compatibility between the period q and the modulus D is required. -/
theorem exists_weighted_cyclic_transfer (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      ∀ u : ℤ → ℂ, CyclicWitness d c p u → (∀ x, ‖u x‖ ≤ 1) →
      ∀ (q : ℕ) [NeZero q] (w : ZMod q → ℂ) (B : ℝ),
      (∀ j, ‖w j‖ ≤ 1) → (∑ j, ‖w j‖) ≤ Real.exp B →
      ∀ (D M : ℕ) [NeZero D] [NeZero M] (a b : ℕ), 2 * M ≤ D → a ≤ b → b ≤ M →
      ∀ (v : ℤ → ℂ) (A ε : ℝ) (k : ℕ), 1 ≤ A → 0 ≤ ε →
      (𝔼 x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ^ (2 ^ (d + 1) + k)) ≤
        ε ^ (2 ^ (d + 1)) * A ^ k →
      A * Real.exp (-p) + ε ^ (2 ^ (d + 1)) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
        (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x * w (x : ZMod q))‖ →
      ((M : ℝ) / D) * (A * Real.exp (-((p + C) ^ C + B)) - 2 * ε) ≤
        gowersNorm (d + 1) (padded D M v) := by
  obtain ⟨C, hC, hdet⟩ := exists_weighted_cut_transfer d hd c
  refine ⟨C, hC, ?_⟩
  intro p hp u hu hunit q _ w B hw hB D M _ _ a b hMD hab hb v A ε k hA hε hm hc
  have hh := hdet p hp u hu hunit q w B hw hB M a b hab hb v A ε k hA hε hm hc
  exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hh)
    (by positivity : 0 ≤ (M : ℝ) / D)).trans (density_mul_norm_le_padded hMD d v)

end Chowla.Direct
end

-- Chowla.Direct.Niltest
/-! # Direct estimate for a nilsequence on a subinterval

This is the interval-cut direct estimate of Appendix A.8 for the
rational filtered nilmanifolds in the Progressions library. It uses the
library's cyclic niltest detector, with the cut removed by the preceding
transfer theorem. The estimate is uniform in the dimension, the
polynomial orbit, and the location of the cut.
-/

noncomputable section

open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

/-- A correlation of size at least exp(−p) with an interval-cut niltest
of degree s and log-complexity at most p gives a quantitative lower
bound for the normalized Gowers norm of order s + 1. -/
theorem exists_cut_niltest_detection.{u} (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (p : ℝ),
      0 ≤ p → ∀ w : Fin 1 → ℕ, (∀ i, 0 < w i) →
      ∀ T : D.Niltest w, T.ComplexityLE p →
      ∀ (M : ℕ) [NeZero M] (a b : ℕ), a ≤ b → b ≤ M →
      ∀ v : ℤ → ℂ, (∀ x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ≤ 1) →
      Real.exp (-p) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
        (fun x => T.eval (fun _ => x) * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x)‖ →
      Real.exp (-((p + C) ^ C)) ≤
        finiteSupportGowersNorm (s + 1) (Finset.Ico 0 (M : ℤ)) v := by
  obtain ⟨c, _, hdet⟩ := exists_cyclicNiltestDetection.{u} s
  obtain ⟨C, hC, htransfer⟩ := exists_cut_transfer s hs c
  refine ⟨C, hC, ?_⟩
  intro L _ _ d _ _ _ _ D p hp w hw T hT
  apply htransfer p hp (fun x => T.eval (fun _ => x))
  exact hdet D (p + 8) (by linarith) w hw T (hT.mono (by linarith))

end Chowla.Direct
end

-- Chowla.Direct.Geometry
/-! # Bounded one-variable tests on a bundled rational nilmanifold

Dimensions and Lie algebras are allowed to vary across models. The
ambient topology and all instances are the ones used by the intrinsic
inverse theorem, so a test can be passed through without recoding its
orbit.
-/

noncomputable section

open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

/-- A rational filtered nilmanifold with its own ambient Lie algebra. -/
structure Geometry (s d : ℕ) where
  L : Type
  [lie : LieRing L]
  [algebra : LieAlgebra ℚ L]
  [topology : TopologicalSpace (ℝ ⊗[ℚ] L)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] L)]
  model : RationalFilteredNilmanifold L s d

instance instGeometryLie {s d : ℕ} (B : Geometry s d) :
    LieRing B.L := B.lie

instance instGeometryAlgebra {s d : ℕ} (B : Geometry s d) :
    LieAlgebra ℚ B.L := B.algebra

instance instGeometryTopology {s d : ℕ} (B : Geometry s d) :
    TopologicalSpace (ℝ ⊗[ℚ] B.L) := B.topology

instance instGeometryTopologicaladd {s d : ℕ} (B : Geometry s d) :
    IsTopologicalAddGroup (ℝ ⊗[ℚ] B.L) := B.topologicalAdd

instance instGeometryContinuoussmul {s d : ℕ} (B : Geometry s d) :
    ContinuousSMul ℝ (ℝ ⊗[ℚ] B.L) := B.continuousSMul

instance instGeometryHausdorff {s d : ℕ} (B : Geometry s d) :
    T2Space (ℝ ⊗[ℚ] B.L) := B.hausdorff

/-- A one-variable polynomial orbit tested against a function of
supremum norm at most one and prescribed log-complexity budget. -/
def NativeWord (s : ℕ) (q : ℝ) (u : ℤ → ℂ) : Prop :=
  ∃ d, ∃ D : Geometry s d, ∃ T : D.model.Niltest (fun _ : Unit => 1),
    T.ComplexityLE q ∧ T.normBound ≤ 1 ∧ (fun x : ℤ => T.eval (fun _ => x)) = u

namespace NativeWord

variable {s : ℕ} {q q' : ℝ} {u : ℤ → ℂ}

theorem bound (hu : NativeWord s q u) (x : ℤ) : ‖u x‖ ≤ 1 := by
  obtain ⟨_,_,T,_,hT,rfl⟩ := hu
  exact (T.norm_eval_le _).trans (by exact_mod_cast hT)

theorem mono (hu : NativeWord s q u) (hq : q ≤ q') : NativeWord s q' u := by
  obtain ⟨d,D,T,hT,hb,he⟩ := hu
  exact ⟨d,D,T,hT.mono hq,hb,he⟩

end NativeWord

namespace Geometry

variable {s d : ℕ} (D : Geometry s d)

/-- The original orbit stored in the observable is immaterial. It is
kept only to make the complexity predicate literal. -/
abbrev Observable (q : ℝ) :=
  {T : D.model.Niltest (fun _ : Unit => 1) // T.ComplexityLE q ∧ T.normBound ≤ 1}

abbrev Orbit := D.model.filtration.realification.PolynomialOrbit (fun _ : Unit => 1)

variable {D} {q : ℝ}

def retest (a : D.Observable q) (g : D.Orbit) :
    D.model.Niltest (fun _ : Unit => 1) :=
  {a.val with orbit := g}

noncomputable def word (a : D.Observable q) (g : D.Orbit) (n : ℤ) : ℂ :=
  (retest a g).eval (fun _ => n)

theorem intrinsic_word (a : D.Observable q) (g : D.Orbit) :
    NativeWord s q (word a g) :=
  ⟨d,D,retest a g,a.property.1,a.property.2,rfl⟩

theorem word_bound (a : D.Observable q) (g : D.Orbit) (n : ℤ) :
    ‖word a g n‖ ≤ 1 := (intrinsic_word a g).bound n

end Geometry
end Chowla.Direct
end

-- Chowla.Direct.Roster
/-! # A finite list of models with controlled geometry -/

noncomputable section

open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

/-- A grid lattice makes the lattice itself recoverable from its scale
and the rational coordinate arrays of the space. -/
structure Grid (s d : ℕ) (q : ℝ) where
  base : Geometry s d
  budget : base.model.GeometryComplexityLE q
  lattice : bchSubgroupCoordinates base.model.basis base.model.lattice =
    scaledIntegerGrid base.model.grid

/-- The grid lattice is recorded explicitly because the rational
bracket and layer arrays alone would not determine it. -/
structure Roster (s : ℕ) (q : ℝ) where
  I : Type 1
  [fin : Fintype I]
  dim : I → ℕ
  space : ∀ i, Geometry s (dim i)
  bound : ∀ i, (space i).model.GeometryComplexityLE q
  grid : ∀ i, bchSubgroupCoordinates (space i).model.basis (space i).model.lattice =
    scaledIntegerGrid (space i).model.grid

instance instRosterFin {s : ℕ} {q : ℝ} (B : Roster s q) : Fintype B.I := B.fin

namespace Roster

variable {s : ℕ} {q : ℝ} (B : Roster s q)

/-- Exact realization on a member of the list, before any observables
are frozen. -/
def Realizes (u : ℤ → ℂ) : Prop :=
  ∃ i : B.I, ∃ a : (B.space i).Observable q, ∃ g : (B.space i).Orbit,
    Geometry.word a g = u

theorem Realizes.intrinsicWord {B : Roster s q} {u : ℤ → ℂ}
    (hu : B.Realizes u) : NativeWord s q u := by
  obtain ⟨i,a,g,rfl⟩ := hu
  exact Geometry.intrinsic_word a g

end Roster
end Chowla.Direct
end

-- Chowla.Direct.Grid
/-! # Passing every intrinsic word to a grid lattice -/

noncomputable section

open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

theorem exists_grid (s : ℕ) :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ p : ℝ, 0 ≤ p →
      let q := p + (p + c)^c
      ∀ u, NativeWord s p u → ∃ d, ∃ D : Grid s d q, ∃ a : D.base.Observable q,
        (fun n : ℤ => a.val.eval (fun _ => n)) = u := by
  obtain ⟨c,hc,hcover⟩ :=
    RationalFilteredNilmanifold.exists_intrinsic_integral_model_cover.{0} s
  refine ⟨c,hc,?_⟩
  rintro p hp q _ ⟨d,D,T,hT,hb,rfl⟩
  obtain ⟨B,Λ,hB,hin,hout,_,hΛ,he,hD⟩ := hcover D.model hp hT.1
  let E : Geometry s d := { L := D.L, model := D.model.withLattice Λ B hB hin hout }
  have hE : E.model.GeometryComplexityLE q :=
    hD.mono E.model (le_add_of_nonneg_left hp)
  let G : Grid s d q := ⟨E,hE,he⟩
  let T' := T.onSublattice Λ B hB hin hout hΛ
  have hT' : T'.ComplexityLE q := T.onSublattice_complexity Λ B hB hin hout hΛ
    (hT.mono (le_add_of_nonneg_right (by positivity))) hE
  exact ⟨d,G,⟨T',hT',hb⟩,rfl⟩

end Chowla.Direct
end

-- Chowla.Direct.Operations
/-! # Elementary operations preserving the intrinsic word budget -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct.NativeWord

variable {s : ℕ} {p : ℝ} {u : ℤ → ℂ}

theorem conj (hu : NativeWord s p u) : NativeWord s p (fun x => star (u x)) := by
  obtain ⟨d,D,T,hT,hb,rfl⟩ := hu
  exact ⟨d,D,T.conjugate,hT,hb,rfl⟩

/-- On the progression where the input is integral, the rational
affine substitution agrees with the original integer word. -/
theorem rationalAffine (hu : NativeWord s p u) (a b c : ℤ) (hc : c ≠ 0) :
    ∃ v : ℤ → ℂ, NativeWord s p v ∧ ∀ x y : ℤ, c*y = a*x+b → v x = u y := by
  obtain ⟨d,D,T,hT,hb,rfl⟩ := hu
  let f (i : Unit) : MvPolynomial Unit ℚ :=
    MvPolynomial.C ((b:ℚ) / c) + MvPolynomial.C ((a:ℚ) / c) * MvPolynomial.X i
  have hf (i) : f i ∈ weightedSupportLE (fun _ : Unit => 1) 1 := by
    apply Submodule.add_mem
    · exact weightedSupportLE_C _ _ _
    · simpa only [zero_add] using weightedSupportLE_mul
        (weightedSupportLE_C (fun _ : Unit => 1) 0 ((a:ℚ)/c)) (weightedSupportLE_X _ i)
  let F := D.model.filtration.realification
  let g := F.polynomialOrbitSubstitute f hf T.orbit
  let A : D.Observable p := ⟨T,hT,hb⟩
  refine ⟨Geometry.word A g,Geometry.intrinsic_word A g,?_⟩
  intro x y he
  refine congrArg (fun z : F.Group => T.observable (QuotientGroup.mk z))
    (F.polynomialOrbitSubstitute_eval f hf T.orbit (fun _ => x) (fun _ => y) ?_)
  intro i
  have hc' : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  have h : (c:ℚ)*y = (a:ℚ)*x+b := by exact_mod_cast he
  simp only [f, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_add, map_mul]
  change (b:ℚ) / c + (a:ℚ) / c * x = y
  field_simp
  linarith

theorem affine (hu : NativeWord s p u) (a b : ℤ) :
    NativeWord s p (fun x => u (a*x+b)) := by
  obtain ⟨v,hv,e⟩ := hu.rationalAffine a b 1 one_ne_zero
  have h : v = fun x => u (a*x+b) := funext fun x => e x _ (one_mul _)
  exact h ▸ hv

theorem phase (hu : NativeWord s p u) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    NativeWord s p (fun x => z * u x) := by
  obtain ⟨d,D,T,hT,hb,rfl⟩ := hu
  let S : D.model.Niltest (fun _ : Unit => 1) := {
    T with
    observable := fun x => z * T.observable x
    norm_le := fun x => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (T.norm_le x)
    lipschitz := by
      let := D.model.metricSpace
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm,← mul_sub,norm_mul,← dist_eq_norm]
      exact (mul_le_of_le_one_left dist_nonneg hz).trans (T.lipschitz.dist_le_mul x y) }
  exact ⟨d,D,S,hT,hb,rfl⟩

end Chowla.Direct.NativeWord
end
end

-- Chowla.Direct.Observable
/-! # Freezing a bounded equicontinuous family

At each fixed tolerance we retain actual observables from a compact
model. This keeps all their Lipschitz and pointwise bounds.
-/

noncomputable section

open Finset
open scoped Classical

namespace Chowla.Direct

/-- One representative of every occupied label, allowing an empty domain. -/
theorem finite_representatives {X Y : Type*} [Fintype Y] (label : X → Y) :
    ∃ D : Finset X, D.card ≤ Fintype.card Y ∧ ∀ x, ∃ z ∈ D, label z = label x := by
  choose f hf using fun y : Set.range label => y.property
  refine ⟨univ.image f, ?_, fun x => ?_⟩
  · exact card_image_le.trans (by
      rw [card_univ]
      exact Fintype.card_subtype_le _)
  · exact ⟨f ⟨_,x,rfl⟩, mem_image_of_mem _ (mem_univ _), hf ⟨_,x,rfl⟩⟩

/-- The closed unit disk admits a finite labeling with mesh η/2. -/
theorem disk_labels {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ 9 / η ∧
      ∃ label : {z : ℂ // ‖z‖ ≤ 1} → Fin n × Fin n,
        ∀ x y, label x = label y → ‖x.val - y.val‖ ≤ η / 2 := by
  let r := η / 4
  have hr : 0 < r := by unfold r; positivity
  let n := ⌊2 / r⌋₊ + 1
  have hn : (n : ℝ) ≤ 9 / η := by
    dsimp only [n]
    rw [Nat.cast_add, Nat.cast_one]
    refine (add_le_add_left (Nat.floor_le (by positivity : 0 ≤ 2 / r)) 1).trans ?_
    unfold r
    field_simp
    linarith
  let f (x : ℝ) (hx : |x| ≤ 1) : Fin n :=
    ⟨⌊(x + 1) / r⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith [(abs_le.mp hx).2]) hr.le))⟩
  have hstep (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (he : f x hx = f y hy) :
      |x - y| ≤ r := by
    have hb (z : ℝ) (hz : |z| ≤ 1) :
        (f z hz : ℝ) * r ≤ z + 1 ∧ z + 1 < ((f z hz : ℝ) + 1) * r :=
      ⟨(le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg (by linarith [(abs_le.mp hz).1]) hr.le)),
        (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)⟩
    have h₁ := hb x hx
    have h₂ := hb y hy
    rw [he] at h₁
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let tag (z : {z : ℂ // ‖z‖ ≤ 1}) :=
    (f z.val.re ((Complex.abs_re_le_norm _).trans z.property),
      f z.val.im ((Complex.abs_im_le_norm _).trans z.property))
  refine ⟨n, Nat.succ_pos _, hn, tag, ?_⟩
  intro x y he
  have h₁ := hstep x.val.re y.val.re
    ((Complex.abs_re_le_norm _).trans x.property) ((Complex.abs_re_le_norm _).trans y.property) (congrArg Prod.fst he)
  have h₂ := hstep x.val.im y.val.im
    ((Complex.abs_im_le_norm _).trans x.property) ((Complex.abs_im_le_norm _).trans y.property) (congrArg Prod.snd he)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  exact (add_le_add h₁ h₂).trans_eq (by unfold r; ring)

/-- A fixed finite family suffices at any fixed positive tolerance. -/
theorem finite_observables {X A : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (F : A → X → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hunit : ∀ a x, ‖F a x‖ ≤ 1)
    (hlip : ∀ a x y, ‖F a x - F a y‖ ≤ K * dist x y)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ D : Finset A, ∀ a, ∃ b ∈ D, ∀ x, ‖F a x - F b x‖ ≤ η := by
  let r := η / (4 * (K + 1))
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨S,_,hfin,hcov⟩ := finite_cover_balls_of_compact (X := X) isCompact_univ hr
  let : Fintype S := hfin.fintype
  obtain ⟨n,_,_,lab,hlabel⟩ := disk_labels hη hη1
  let tag (a : A) (y : S) := lab ⟨F a y.val, hunit a y.val⟩
  obtain ⟨D,_,hD⟩ := finite_representatives tag
  refine ⟨D, fun a => ?_⟩
  obtain ⟨b,hb,he⟩ := hD a
  refine ⟨b,hb,fun x => ?_⟩
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
  have ht : ∀ i, ‖F i x - F i y‖ ≤ η / 4 := by
    intro i
    refine (hlip i x y).trans ?_
    have hdist : dist x y < η / (4 * (K + 1)) := Metric.mem_ball.mp hxy
    have hh := (lt_div_iff₀ (by positivity : 0 < 4 * (K + 1))).mp hdist
    linarith [dist_nonneg (x := x) (y := y)]
  have hh : ‖F a y - F b y‖ ≤ η / 2 :=
    hlabel ⟨_,hunit a y⟩ ⟨_,hunit b y⟩ (congrFun he.symm ⟨y,hy⟩)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (F a y) _).trans
  have hlast := norm_sub_le_norm_sub_add_norm_sub (F a y) (F b y) (F b x)
  rw [norm_sub_rev (F b y)] at hlast
  linarith [ht a, ht b]

end Chowla.Direct
end

-- Chowla.Direct.GeometricFreeze
/-! # Freezing the observable on one intrinsic model -/

noncomputable section

open OAI.Erdos3 Real
open scoped TensorProduct

namespace Chowla.Direct.Geometry

variable {s d : ℕ} (D : Geometry s d) (q : ℝ)

/-- The finite set of actual observables approximates uniformly at
every group point, hence along every polynomial orbit simultaneously. -/
theorem freeze (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ S : Finset (D.Observable q),
      ∀ a : D.Observable q, ∃ b ∈ S, ∀ g n, ‖word a g n - word b g n‖ ≤ ε := by
  let := D.model.metricSpace
  let F (a : D.Observable q) := a.val.observable
  have hunit (a : D.Observable q) (x : D.model.Space) : ‖F a x‖ ≤ 1 :=
    (a.val.norm_le x).trans (by exact_mod_cast a.property.2)
  have hlip (a : D.Observable q) (x y : D.model.Space) :
      ‖F a x - F a y‖ ≤ exp q * dist x y := by
    rw [← dist_eq_norm]
    have hb := RationalFilteredNilmanifold.Niltest.observable_budget a.property.1
    have hK : (a.val.lipBound : ℝ) ≤ exp q :=
      (le_add_of_nonneg_left (by positivity)).trans hb
    exact (a.val.lipschitz.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right hK dist_nonneg)
  obtain ⟨S,hS⟩ := @finite_observables D.model.Space (D.Observable q)
    D.model.metricSpace.toPseudoMetricSpace D.model.space_compact F (exp q)
    (exp_pos _).le hunit hlip ε hε hε1
  refine ⟨S, fun a => ?_⟩
  obtain ⟨b,hb,he⟩ := hS a
  exact ⟨b,hb,fun g n => he (QuotientGroup.mk
    (D.model.filtration.realification.polynomialOrbitEval
      (fun _ : Unit => 1) (fun _ => n) g))⟩

end Chowla.Direct.Geometry
end

-- Chowla.Direct.Classes
/-! # Finite coding of the grid models at fixed complexity

The code records the lattice scale, all bracket coefficients and all
the filtration layers. Labels are finite because every entry has bounded
rational height. The representatives are actual admissible models.
-/

noncomputable section

open OAI.Erdos3
open scoped TensorProduct Classical

namespace Chowla.Direct

namespace Grid

variable {s d : ℕ} {q : ℝ}

def Same (D E : Grid s d q) : Prop :=
  D.base.model.grid = E.base.model.grid ∧
    D.base.model.rationalModelCoordinates = E.base.model.rationalModelCoordinates

theorem exists_representatives (s d : ℕ) (hq : 0 ≤ q) :
    ∃ S : Finset (Grid s d q), ∀ D, ∃ E ∈ S, Same D E := by
  let T : Set (RationalModelCoordinateIndex s d → ℚ) :=
    {c | ∀ z, rationalLogHeight (c z) ≤ q}
  obtain ⟨hfin,_⟩ := finite_card_bounded_height_arrays T ⌈Real.exp q⌉₊
    (fun _ hc z => rationalHeightLE_ceil_exp (hc z))
  let : Fintype T := hfin.fintype
  let code (D : Grid s d q) : Fin (⌈Real.exp q⌉₊ + 1) × T :=
    (⟨D.base.model.grid, Nat.lt_succ_of_le
      (Nat.cast_le.mp (D.budget.2.1.trans (Nat.le_ceil _)))⟩,
      ⟨D.base.model.rationalModelCoordinates,
        D.base.model.rationalModelCoordinates_height hq D.budget⟩)
  obtain ⟨S,_,hS⟩ := finite_representatives code
  refine ⟨S, fun D => ?_⟩
  obtain ⟨E,hE,he⟩ := hS D
  exact ⟨E,hE,congrArg Fin.val (congrArg Prod.fst he.symm),
    congrArg Subtype.val (congrArg Prod.snd he.symm)⟩

end Grid

/-- The dimension is itself bounded by the budget, so the lists in all
dimensions combine to give a single finite list. -/
theorem exists_grid_roster (s : ℕ) {q r : ℝ} (hq : 0 ≤ q) (hr : q ≤ r) :
    ∃ B : Roster s r, ∀ d (D : Grid s d q),
      ∃ E : Grid s d q, Grid.Same D E ∧
        ∀ a : E.base.Observable r, B.Realizes (fun n => a.val.eval (fun _ => n)) := by
  choose S hS using fun d => Grid.exists_representatives s d hq
  let I := Σ d : Fin (⌈q⌉₊ + 1), ↥(S d.val)
  let B : Roster s r := {
    I := I
    dim := fun i => i.1.val
    space := fun i => i.2.val.base
    bound := fun i => i.2.val.budget.mono i.2.val.base.model hr
    grid := fun i => i.2.val.lattice }
  refine ⟨B, fun d D => ?_⟩
  obtain ⟨E,hE,he⟩ := hS d D
  have hd : d ≤ ⌈q⌉₊ := Nat.cast_le.mp (D.budget.1.trans (Nat.le_ceil _))
  let i : I := ⟨⟨d,Nat.lt_succ_of_le hd⟩,⟨E,hE⟩⟩
  exact ⟨E,he,fun a => ⟨i,a,a.val.orbit,rfl⟩⟩

end Chowla.Direct
end

-- Chowla.Direct.Models
/-! # Representing every test on one common finite list of models

Every original word is realized exactly. The only approximation in the
eventual inverse statement comes later, from freezing the observables.
-/

noncomputable section

open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

/-- The integral grid lets equality of the finite codes induce an
isomorphism, preserving the observable values exactly. -/
theorem Grid.Same.transport {s d : ℕ} {q r : ℝ} {D E : Grid s d q} (h : Grid.Same D E)
    (hq : 0 ≤ q) (hr : q + (q + 2)^2 ≤ r) (a : D.base.Observable q) :
    ∃ b : E.base.Observable r, ∀ n : ℤ, b.val.eval (fun _ => n) = a.val.eval (fun _ => n) := by
  have hD : bchSubgroupCoordinates D.base.model.basis D.base.model.lattice =
      scaledIntegerGrid E.base.model.grid := by rw [D.lattice,h.1]
  let e := RationalFilteredNilmanifold.intrinsicModelEquivOfCoordinates D.base.model
    E.base.model h.2 E.base.model.grid hD E.lattice
  exact ⟨⟨e.transport a.val,
    (e.transport_complexity a.val hq a.property.1 E.budget).mono hr, a.property.2⟩,
    fun n => e.transport_eval a.val (fun _ => n)⟩

/-- The same finite family works for all lengths, input words and
shifts. The complexity exponent depends only on the filtration degree. -/
theorem exists_roster (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → ∃ B : Roster s ((p + C)^C),
      ∀ u, NativeWord s p u → B.Realizes u := by
  obtain ⟨c,_,hgrid⟩ := exists_grid s
  let X : Polynomial ℕ := Polynomial.X
  let Q := X + (X + Polynomial.C c)^c
  obtain ⟨C,hC,hbudget⟩ := exists_natPolynomial_eval_budget (Q + (Q + 2)^2)
  refine ⟨C,hC,?_⟩
  intro p hp
  let q := p + (p + c)^c
  have hq : 0 ≤ q := by unfold q; positivity
  have hr : q + (q + 2)^2 ≤ (p + C)^C := by
    simpa [q,Q,X,Polynomial.eval₂_pow] using hbudget p hp
  have hqr : q ≤ (p + C)^C := (le_add_of_nonneg_right (sq_nonneg _)).trans hr
  obtain ⟨B,hB⟩ := exists_grid_roster s hq hqr
  refine ⟨B,fun u hu => ?_⟩
  obtain ⟨d,D,a,rfl⟩ := hgrid p hp u hu
  obtain ⟨E,he,hE⟩ := hB d D
  obtain ⟨b,hb⟩ := he.transport hq hr a
  rw [← show (fun n : ℤ => b.val.eval (fun _ => n)) =
    (fun n : ℤ => a.val.eval (fun _ => n)) from funext hb]
  exact hE b

end Chowla.Direct
end

-- Chowla.Paths.Cross
/-! # A rectangular upper bound from the quadratic error estimate -/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] {w ε C : ℝ} {E T : α → α → ℝ}

theorem form_add (E : α → α → ℝ) (f g : α → ℝ) (w : ℝ) :
    form w E univ univ (fun x => f x + g x) (fun x => f x + g x) =
      form w E univ univ f f + form w E univ univ f g +
        (form w E univ univ g f + form w E univ univ g g) := by
  simp only [form, add_mul, mul_add, avg_add]
  ring

theorem form_diff (E : α → α → ℝ) (f g : α → ℝ) (w : ℝ) :
    form w E univ univ (fun x => f x - g x) (fun x => f x - g x) =
      form w E univ univ f f - form w E univ univ f g -
        (form w E univ univ g f - form w E univ univ g g) := by
  simp only [form, sub_mul, mul_sub, avg_sub]
  ring

theorem dot_parallelogram (f g : α → ℝ) (w : ℝ) :
    dot w univ (fun x => f x + g x) (fun x => f x + g x) +
      dot w univ (fun x => f x - g x) (fun x => f x - g x) =
      2 * (dot w univ f f + dot w univ g g) := by
  simp only [dot, add_mul, mul_add, sub_mul, mul_sub, avg_add, avg_sub]
  ring

/-- Polarization without a symmetry assumption on the error kernel. -/
theorem SmallForm.cross (he : SmallForm w ε E) (f g : α → ℝ) :
    form w E univ univ f g + form w E univ univ g f ≤
      ε * (dot w univ f f + dot w univ g g) := by
  have h1 := (abs_le.mp (he (fun x => f x + g x))).2
  have h2 := (abs_le.mp (he (fun x => f x - g x))).1
  rw [form_add] at h1
  rw [form_diff] at h2
  have h3 := congrArg (ε * ·) (dot_parallelogram f g w)
  linarith

theorem Majorant.rect (h : Majorant w C ε T) (ht : Bounds w T) (s t : Finset α) :
    edges w T s t ≤ C * mass w s * mass w t + ε * (mass w s + mass w t) / 2 := by
  classical
  obtain ⟨E,he,hs⟩ := h.error
  have hr := hs.cross (ind s) (ind t)
  rw [form_ind, form_ind, dot_ind, dot_ind] at hr
  have hb (a b : Finset α) :
      edges w T a b ≤ mass w a * (mass w b * C) + edges w E a b := by
    have hle : edges w T a b ≤ total w (fun x y => C + E x y) a b :=
      edges_le ht.hw fun _ _ _ _ => he _ _
    rw [total_add w a b (fun _ _ => C) E, total_const] at hle
    exact hle
  linarith [hb s t, hb t s, edges_swap ht.symm w s t]

end Chowla.Paths
end
end

-- Chowla.Paths.Unreached
/-! # Counting vertices left outside the strong and weak walks -/

noncomputable section
noncomputable section
open Finset
open scoped Classical
namespace Chowla.Paths

variable {α : Type*}
  {S A B : Finset α} {Ts Tw T : α → α → ℝ} {n : ℕ} {x y : α}

/-- Four strong steps followed by at most n weak steps. -/
def Arrives (Ts Tw : α → α → ℝ) (S : Finset α) (n : ℕ) (x : α) : Prop :=
  ∃ y, Reaches Ts S 4 y ∧ Reaches Tw {y} n x

def missing (Ts Tw : α → α → ℝ) (S : Finset α) (n : ℕ) (A : Finset α) : Finset α :=
  A.filter fun x => ¬ Arrives Ts Tw S n x

theorem mem_missing :
    x ∈ missing Ts Tw S n A ↔ x ∈ A ∧ ¬ Arrives Ts Tw S n x := mem_filter

theorem missing_subset (Ts Tw : α → α → ℝ) (S : Finset α) (n : ℕ) (A : Finset α) :
    missing Ts Tw S n A ⊆ A := filter_subset _ _

theorem Arrives.more (h : Arrives Ts Tw S n x) : Arrives Ts Tw S (n+1) x := by
  obtain ⟨z,hz,hx⟩ := h
  exact ⟨z,hz,hx.more⟩

theorem Arrives.step (h : Arrives Ts Tw S n x) (he : 0 < Tw x y) :
    Arrives Ts Tw S (n+1) y := by
  obtain ⟨z,hz,hx⟩ := h
  exact ⟨z,hz,hx.step he⟩

theorem Arrives.strong (Tw : α → α → ℝ) (h : Reaches Ts S 4 x) :
    Arrives Ts Tw S 0 x :=
  ⟨x,h,Reaches.start _ (mem_singleton_self _)⟩

variable [Fintype α] {w e t σ β : ℝ}

/-- The strong phase of propagation. -/
theorem missing_strong (h : Bounds w T) (hs : Bounds w Ts) (hle : ∀ x y, Ts x y ≤ T x y)
    (hp : PathBound w T A σ β)
    (hloss : edges w T univ univ - edges w Ts univ univ < β / 4)
    (hS : S ⊆ A) (hSm : σ ≤ mass w S) (Tw : α → α → ℝ) :
    mass w (missing Ts Tw S 0 A) < σ := by
  by_contra! hm
  let R := missing Ts Tw S 0 A
  have hq : 0 < quad w Ts S R := by
    linarith [hp S hS R (missing_subset _ _ _ _ _) hSm hm, quad_loss h hs hle S R]
  obtain ⟨a,ha,b,c,d,x,hx,hab,hbc,hcd,hdx⟩ := exists_path hs hq
  exact (mem_missing.mp hx).2
    (Arrives.strong Tw (((((Reaches.start Ts ha).step hab).step hbc).step hcd).step hdx))

theorem no_edges_arrived (hw : Bounds w Tw) (hx : x ∈ missing Ts Tw S (n+1) B)
    (A : Finset α) : deg w Tw x A = deg w Tw x (missing Ts Tw S n A) := by
  unfold deg missing
  rw [avg_filter]
  apply avg_congr
  intro y _
  split
  · rfl
  · rename_i h
    have ha := Classical.byContradiction h
    refine le_antisymm (le_of_not_gt ?_) (hw.nonneg _ _)
    intro he
    exact (mem_missing.mp hx).2 (ha.step (he.trans_eq (hw.symm x y)))

/-- At the next step every unavailable edge either has already been
deleted, or points to a vertex missed at the previous step. -/
theorem missing_edges (h : Bounds w T) (hw : Bounds w Tw) (hle : ∀ x y, Tw x y ≤ T x y)
    (hloss : edges w T univ univ - edges w Tw univ univ ≤ e)
    (hd : ∀ x ∈ B, t ≤ deg w T x A) (Ts : α → α → ℝ) (S : Finset α) (n : ℕ) :
    t * mass w (missing Ts Tw S (n+1) B) ≤
      e + edges w T (missing Ts Tw S (n+1) B) (missing Ts Tw S n A) := by
  let R := missing Ts Tw S (n+1) B
  let P := missing Ts Tw S n A
  have h1 (x : α) (hx : x ∈ R) :
      t ≤ (deg w T x univ - deg w Tw x univ) + deg w T x P := by
    have hd' := hd x (mem_missing.mp hx).1
    have hh : deg w Tw x P ≤ deg w T x P := avg_le h.hw fun y _ => hle x y
    have he : deg w Tw x A = deg w Tw x P := no_edges_arrived hw hx A
    linarith [deg_loss h.hw hle x A]
  have h2 := avg_le h.hw (s := R) (f := fun _ => t)
    (g := fun x => (deg w T x univ - deg w Tw x univ) + deg w T x P) h1
  rw [avg_const, avg_add, mul_comm] at h2
  refine h2.trans (add_le_add ?_ le_rfl)
  refine le_trans (avg_mono h.hw (subset_univ R) (fun x _ =>
    sub_nonneg.mpr (show deg w Tw x univ ≤ deg w T x univ from avg_le h.hw fun y _ => hle x y))) ?_
  rw [avg_sub]
  exact hloss

variable [DecidableEq α]

theorem missing_new (h : Bounds w T) (hw : Bounds w Tw) (hle : ∀ x y, Tw x y ≤ T x y)
    (hloss : edges w T univ univ - edges w Tw univ univ ≤ e)
    (hd : ∀ x ∈ B \ A, t ≤ deg w T x A) (Ts : α → α → ℝ) (S : Finset α) (n : ℕ) :
    t * mass w (missing Ts Tw S (n+1) (B \ A)) ≤ e + mass w (missing Ts Tw S n A) := by
  refine (missing_edges h hw hle hloss hd Ts S n).trans (add_le_add le_rfl ?_)
  rw [edges_swap h.symm]
  exact h.edges_mass _ _

omit [Fintype α] in
theorem missing_union (hw : 0 ≤ w) (Ts Tw : α → α → ℝ) (S A B : Finset α) (n : ℕ) :
    mass w (missing Ts Tw S (n+1) B) ≤
      mass w (missing Ts Tw S n A) + mass w (missing Ts Tw S (n+1) (B \ A)) := by
  have hs : missing Ts Tw S (n+1) B ⊆
      missing Ts Tw S n A ∪ missing Ts Tw S (n+1) (B \ A) := by
    intro x hx
    obtain ⟨hb, hn⟩ := mem_missing.mp hx
    by_cases ha : x ∈ A
    · exact mem_union.mpr (.inl (mem_missing.mpr ⟨ha,fun h => hn h.more⟩))
    · exact mem_union.mpr (.inr (mem_missing.mpr ⟨mem_sdiff.mpr ⟨hb,ha⟩,hn⟩))
  refine (mass_mono hw hs).trans ?_
  unfold mass
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_union_le _ _) hw

theorem missing_step (h : Bounds w T) (hw : Bounds w Tw) (hle : ∀ x y, Tw x y ≤ T x y)
    (hloss : edges w T univ univ - edges w Tw univ univ ≤ e) (he : 0 ≤ e)
    (ht : 0 < t) (ht' : t ≤ 1) (hd : ∀ x ∈ B \ A, t ≤ deg w T x A)
    (Ts : α → α → ℝ) (S : Finset α) (n : ℕ) :
    e + mass w (missing Ts Tw S (n+1) B) ≤ (e + mass w (missing Ts Tw S n A)) * (2 / t) := by
  rw [← mul_div_assoc, le_div_iff₀ ht]
  have h1 := mul_le_mul_of_nonneg_left (missing_union h.hw Ts Tw S A B n) ht.le
  have h2 := mul_le_of_le_one_right (add_nonneg he
    (mass_nonneg h.hw (missing Ts Tw S n A))) ht'
  linarith [missing_new h hw hle hloss hd Ts S n]

end Chowla.Paths
end
end
