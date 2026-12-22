import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A046Divisors
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A061Waves
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A065Sieve
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A067Prefix

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Prefix.Seed
/-! # The prior of the initial divisor

The full initial count is exactly the mixture of divisibility marks with
probabilities proportional to the reciprocal divisor. The mass deficit in
the ordinary initial estimate transfers to any common multiple of its period.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Prefix

open ArrayChowla.Entropy ArrayChowla.Divisors

/-- The initial divisor data from the first dictionary construction. -/
structure Seed (Q : ℕ) where
  A : Finset ℕ
  U : ℝ
  V : ℝ
  pos : 0 < Q
  window : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q
  positive : 0 < mass A

namespace Seed

variable {Q : ℕ} (S : Seed Q)

abbrev Letter := ↥S.A
def prior (d : S.Letter) : ℝ := (d.val : ℝ)⁻¹ / mass S.A
def weight (n : ℕ) : ℝ := W S.A S.U S.V n
def uncut (n : ℕ) : ℝ := w S.A n / mass S.A

theorem d_pos (d : S.Letter) : 0 < d.val := S.pos.trans_le (S.window _ d.property).1

theorem d_dvd (d : S.Letter) : d.val ∣ (2*Q).factorial :=
  Nat.dvd_factorial (S.d_pos d) (S.window _ d.property).2.le

theorem prior_nonneg (d : S.Letter) : 0 ≤ S.prior d :=
  div_nonneg (by positivity) S.positive.le

theorem prior_sum : ∑ d, S.prior d = 1 := by
  unfold prior
  rw [← sum_div, sum_coe_sort S.A (fun d => (d:ℝ)⁻¹)]
  exact div_self S.positive.ne'

theorem weight_period : Haar.Depends (2*Q).factorial S.weight :=
  fun _ _ h => W_modEq S.pos S.window S.U S.V h

theorem uncut_period : Haar.Depends (2*Q).factorial S.uncut :=
  fun _ _ h => congrArg (· / mass S.A) (w_modEq S.pos S.window h)

theorem weight_nonneg (n : ℕ) : 0 ≤ S.weight n := W_nonneg _ _ _ _

theorem weight_le (n : ℕ) : S.weight n ≤ S.uncut n := W_le _ _ _ _

theorem weight_mul {d : ℕ} (hd : d.Coprime (2*Q).factorial) (n : ℕ) :
    S.weight (d*n) = S.weight n := W_coprime S.pos S.window S.U S.V hd n

theorem uncut_eq (n : ℕ) :
    S.uncut n = ∑ d : S.Letter, S.prior d * Erase.mark d.val n := by
  rw [uncut, w_nat, ← sum_coe_sort S.A (fun d => if d ∣ n then (1:ℝ) else 0), sum_div]
  refine sum_congr rfl fun d _ => ?_
  have hd := S.d_pos d
  have hm := S.positive
  by_cases h : d.val ∣ n
  · simp only [prior, Erase.mark, ite_eq_left h]
    field_simp
  · simp [prior, Erase.mark, h]

variable {M : ℕ} [NeZero M]

theorem uncut_mean (hd : (2*Q).factorial ∣ M) : Haar.mean M S.uncut = 1 := by
  have he (d : S.Letter) := Haar.mean_mark M ((S.d_dvd d).trans hd)
  rw [show S.uncut = (fun n => ∑ d : S.Letter, S.prior d * Erase.mark d.val n)
    from funext S.uncut_eq, Haar.mean_sum M _ (fun d n => S.prior d * Erase.mark d.val n)]
  simp only [Haar.mean_const_mul, he, mul_one, S.prior_sum]

/-- Only the initial loss estimate on the unit grid is needed. -/
theorem weight_mass {u : Cut} {ε : ℝ} (hd : (2*Q).factorial ∣ M)
    (hloss : I u 1 (fun _ n => S.uncut n - S.weight n) ≤ ε) :
    1 - ε ≤ Haar.mean M S.weight := by
  have hp : Haar.Depends M (fun n => S.uncut n - S.weight n) := fun x y h =>
    congrArg₂ (· - ·) (S.uncut_period.of_dvd hd x y h) (S.weight_period.of_dvd hd x y h)
  rw [Haar.I_eq_mean u 1 M hp, Nat.cast_one, one_mul, Haar.mean_sub, S.uncut_mean hd] at hloss
  linarith only [hloss]

end Seed

end ArrayChowla.Prefix
end
end

-- Chowla.Prefix.Scale
/-! # Bounding the number and period of the initial segment labels

Every label determines a nonempty set of possible prime products. Different
labels have disjoint sets of products. Their common length bound therefore
controls both the number of labels and every prime that can be chosen.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Prefix

open ArrayChowla.Entropy
open ArrayChowla.Entropy.StageBins (Label chosen)

/-- The length comparisons needed before selecting the suffix prime.
They allow nonintegral bin endpoints and rounding in earlier stages. -/
structure Scale {ι : Type*} [Fintype ι] (s : ι → Slot) (Q P K : ℕ) where
  H : Label s → ℕ
  T : Label s → ℕ
  separate : StageBins.Separate s
  start : 2 ≤ Q
  lower : ∀ p ∈ StageBins.S s, 2*Q < p
  top : 3*K < P
  time_pos : ∀ a, 0 < T a
  time_le : ∀ a, T a ≤ H a
  length : ∀ a, H a ≤ K
  lo : ∀ a c, T a ≤ Q * Fixed.d (chosen s a) c
  hi : ∀ a c, 2*Q * Fixed.d (chosen s a) c ≤ 3*T a

namespace Scale

variable {ι : Type*} [Fintype ι] {s : ι → Slot} {Q P K : ℕ}
  (G : Scale s Q P K)

include G

theorem prod_le (a : Label s) (c : Fixed.Choice (chosen s a)) :
    Fixed.d (chosen s a) c ≤ K := by
  have hQ := G.start
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 by decide)
  exact (Nat.mul_le_mul_right _ (show 3 ≤ 2*Q by omega)).trans
    ((G.hi a c).trans (Nat.mul_le_mul_left _ ((G.time_le a).trans (G.length a))))

theorem start_le : 2*Q ≤ 3*K := by
  obtain ⟨a⟩ := (inferInstance : Nonempty (Label s))
  obtain ⟨c⟩ := (inferInstance : Nonempty (Fixed.Choice (chosen s a)))
  exact (Nat.le_mul_of_pos_right _ (Fixed.d_pos _ c)).trans
    ((G.hi a c).trans (Nat.mul_le_mul_left _ ((G.time_le a).trans (G.length a))))

theorem upper {p : ℕ} (hp : p ∈ StageBins.S s) : p ≤ K := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp hi
  have hx (k : ι) : ∃ (a : (s k).Label) (r : ((s k).bin a).Letter), k = i → r.val = p := by
    by_cases h : k = i
    · subst k
      exact ⟨j, ⟨p, hj⟩, fun _ => rfl⟩
    · obtain ⟨a⟩ := (inferInstance : Nonempty (s k).Label)
      obtain ⟨r⟩ := (inferInstance : Nonempty ((s k).bin a).Letter)
      exact ⟨a, r, fun h' => (h h').elim⟩
  choose a c hc using hx
  have hd : p ∣ Fixed.d (chosen s a) c := by
    rw [← hc i rfl]
    exact dvd_prod_of_mem (fun k => (c k).val) (mem_univ i)
  exact (Nat.le_of_dvd (Fixed.d_pos _ c) hd).trans (G.prod_le a c)

/-- Recovering the bin label from any prime product uses only disjointness. -/
theorem label_eq {a a' : Label s} (c : Fixed.Choice (chosen s a))
    (c' : Fixed.Choice (chosen s a'))
    (he : Fixed.d (chosen s a) c = Fixed.d (chosen s a') c') : a = a' := by
  funext i
  by_contra h
  have hp := (chosen s a i).prime (c i)
  have hd : (c i).val ∣ Fixed.d (chosen s a') c' :=
    he ▸ (show (c i).val ∣ Fixed.d (chosen s a) c from
      dvd_prod_of_mem (fun j => (c j).val) (mem_univ i))
  refine (hp.coprime_iff_not_dvd.mp ?_) hd
  refine Nat.Coprime.prod_right fun j _ =>
    (Nat.coprime_primes hp ((chosen s a' j).prime (c' j))).mpr ?_
  intro heq
  by_cases hij : i = j
  · subst j
    exact disjoint_left.mp ((s i).disj (a i) (a' i) h) (c i).property
      (heq.symm ▸ (c' i).property)
  exact disjoint_left.mp (G.separate hij) ((s i).bin_subset (a i) (c i).property)
    (heq.symm ▸ (s j).bin_subset (a' j) (c' j).property)

theorem card_labels [DecidableEq ι] : Fintype.card (Label s) ≤ K := by
  let c (a : Label s) := Classical.choice (inferInstance : Nonempty (Fixed.Choice (chosen s a)))
  let index (a : Label s) : Fin K := ⟨Fixed.d (chosen s a) (c a) - 1, by
    have := G.prod_le a (c a)
    have := Fixed.d_pos _ (c a)
    omega⟩
  have hinj : Function.Injective index := by
    intro a a' h
    have hv := congrArg Fin.val h
    dsimp only [index] at hv
    apply G.label_eq (c a) (c a')
    have := Fixed.d_pos _ (c a)
    have := Fixed.d_pos _ (c a')
    omega
  exact (Fintype.card_le_of_injective index hinj).trans_eq (Fintype.card_fin _)

theorem q_dvd : StageBins.q s ∣ (3*K).factorial :=
  G.separate.q_dvd <| fun p hp => Nat.dvd_factorial (StageBins.prime s hp).pos
    ((G.upper hp).trans (by omega))

theorem seed_dvd : (2*Q).factorial ∣ (3*K).factorial :=
  Nat.factorial_dvd_factorial G.start_le

theorem seed_coprime : (2*Q).factorial.Coprime (StageBins.q s) := by
  refine Nat.Coprime.prod_right fun i _ => Nat.Coprime.prod_right fun j _ =>
    Nat.Coprime.prod_right fun p hp => ?_
  have hs : p ∈ StageBins.S s :=
    mem_biUnion.mpr ⟨i, mem_univ i, (s i).bin_subset j hp⟩
  exact ((StageBins.prime s hs).coprime_factorial_of_lt (G.lower p hs)).symm

theorem top_coprime {p : ℕ} (hp : p ∈ primes P) (r : ℕ) (hr : r ∈ StageBins.S s) :
    r.Coprime p := by
  obtain ⟨⟨hp', _⟩, hprime⟩ := mem_primes.mp hp
  exact (Nat.coprime_primes (StageBins.prime s hr) hprime).mpr
    (show r < p from by have := G.top; have := G.upper hr; omega).ne

end Scale

end ArrayChowla.Prefix
end
end

-- Chowla.Prefix.Bridge
/-! # Combining the initial divisor prior with the initial segment slots

The conditional labels are pairs of an initial divisor and a uniformly
sampled prime tuple. The product of the initial mark and the new prime
marks is the mark of their product. In the averaged extra weight the
initial divisor prior sums out completely.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Prefix

open ArrayChowla.Entropy
open ArrayChowla.Entropy.StageBins (Label chosen)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → Slot} {Q P K : ℕ}

/-- The hidden initial divisor and one prime from each selected bin. -/
abbrev Hidden (Z : Seed Q) (s : ι → Slot) (a : Label s) :=
  Z.Letter × Fixed.Choice (chosen s a)

/-- The product of the initial prior and the conditional uniform law. -/
def joint (Z : Seed Q) (s : ι → Slot) (a : Label s) (z : Hidden Z s a) : ℝ :=
  Z.prior z.1 / (Fintype.card (Fixed.Choice (chosen s a)) : ℝ)

theorem joint_mul (Z : Seed Q) (s : ι → Slot) (a : Label s) (f : Z.Letter → ℝ)
    (g : Fixed.Choice (chosen s a) → ℝ) :
    ∑ z, joint Z s a z * (f z.1 * g z.2) =
      (∑ d, Z.prior d * f d) * (𝔼 c, g c) := by
  rw [Fintype.sum_prod_type, Fintype.expect_eq_sum_div_card, sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_div_assoc, mul_sum, sum_div]
  refine sum_congr rfl fun c _ => ?_
  dsimp only [joint]
  ring

theorem joint_extra (Z : Seed Q) (s : ι → Slot) (a : Label s)
    (g : Fixed.Choice (chosen s a) → ℝ) :
    ∑ z, joint Z s a z * g z.2 = 𝔼 c, g c := by
  simpa only [one_mul, mul_one, Z.prior_sum] using joint_mul Z s a (fun _ => 1) g

theorem joint_sum (Z : Seed Q) (s : ι → Slot) (a : Label s) :
    ∑ z, joint Z s a z = 1 := by
  simpa only [mul_one, Fintype.expect_const] using joint_extra Z s a (fun _ => 1)

namespace Scale

variable (G : Scale s Q P K)
include G

omit [DecidableEq ι] in
theorem letter_coprime (Z : Seed Q) (d : Z.Letter) {r : ℕ} (hr : r ∈ StageBins.S s) :
    r.Coprime d.val :=
  ((G.seed_coprime.of_dvd_left (Z.d_dvd d)).of_dvd_right
    (StageBins.prime_dvd_q s hr)).symm

omit [DecidableEq ι] in
theorem product_coprime (Z : Seed Q) (a : Label s) (z : Hidden Z s a) :
    z.1.val.Coprime (Fixed.d (chosen s a) z.2) :=
  Nat.Coprime.prod_right fun i _ =>
    (G.letter_coprime Z z.1 (StageBins.subset s a
      (mem_biUnion.mpr ⟨i, mem_univ _, (z.2 i).property⟩))).symm

theorem full_eq (Z : Seed Q) (a : Label s) (n : ℕ) :
    (∑ z, joint Z s a z *
      (Erase.mark (z.1.val * Fixed.d (chosen s a) z.2) n * Fixed.U (chosen s a) z.2 n)) =
      Z.uncut n * Fixed.L (chosen s a) n := by
  rw [Z.uncut_eq, (G.separate.fixed a).L_eq, ← joint_mul Z s a
    (fun d => Erase.mark d.val n)
    (fun c => Erase.mark (Fixed.d (chosen s a) c) n * Fixed.U (chosen s a) c n)]
  exact sum_congr rfl fun z _ => by rw [mark_mul_of_coprime (G.product_coprime Z a z), mul_assoc]

omit [DecidableEq ι] in
theorem chosen_dvd (a : Label s) : Fixed.q (chosen s a) ∣ (3*K).factorial :=
  (StageBins.chosen_q_dvd s a).trans G.q_dvd

omit [DecidableEq ι] in
theorem extra_mul (Z : Seed Q) (a : Label s) (z : Hidden Z s a) (n : ℕ) :
    Fixed.U (chosen s a) z.2 (z.1.val * Fixed.d (chosen s a) z.2 * n) =
      Fixed.U (chosen s a) z.2 n := by
  have h (r : ℕ) (hr : r ∈ Fixed.off (chosen s a) z.2) : r.Coprime z.1.val :=
    G.letter_coprime Z z.1 (StageBins.subset s a (Fixed.off_subset _ _ hr))
  rw [Nat.mul_assoc, (Fixed.U_flags _ _).mul h, (G.separate.fixed a).U_mul]

omit [DecidableEq ι] in
theorem extra_prime {p : ℕ} (hp : p ∈ primes P) (a : Label s)
    (c : Fixed.Choice (chosen s a)) (n : ℕ) :
    Fixed.U (chosen s a) c (p*n) = Fixed.U (chosen s a) c n :=
  (Fixed.U_flags _ _).mul
    (fun r hr => G.top_coprime hp r (StageBins.subset s a (Fixed.off_subset _ _ hr))) n

/-- Concrete initial segment data formed from the output of the initial construction
and the slots through the end of the initial segment. -/
def family (Z : Seed Q) : Family (Label s) (Hidden Z s) P where
  q := StageBins.prior s
  w := joint Z s
  H := G.H
  T := G.T
  d a z := z.1.val * Fixed.d (chosen s a) z.2
  U a z := Fixed.U (chosen s a) z.2
  W a n := Z.weight n * Fixed.L (chosen s a) n
  M := (3*K).factorial
  hM := Nat.factorial_pos _
  q_nonneg := StageBins.prior_nonneg s
  w_nonneg _ _ := div_nonneg (Z.prior_nonneg _) (Nat.cast_nonneg _)
  q_sum := StageBins.prior_sum s
  w_sum := joint_sum Z s
  T_pos := G.time_pos
  T_le := G.time_le
  d_lo a z := (G.lo a z.2).trans
    (Nat.mul_le_mul_right _ (Z.window z.1.val z.1.property).1)
  d_hi a z := (Nat.mul_le_mul_right _ (Z.window z.1.val z.1.property).2.le).trans (G.hi a z.2)
  U_nonneg _ _ _ := Fixed.U_nonneg _ _ _
  U_mod a z := (Fixed.U_dep _ z.2).of_dvd (G.chosen_dvd a)
  U_d := G.extra_mul Z
  U_p _ hp a z := G.extra_prime hp a z.2
  W_nonneg _ _ := mul_nonneg (Z.weight_nonneg _) (Fixed.L_nonneg _ _)
  W_le a n := (mul_le_mul_of_nonneg_right (Z.weight_le n) (Fixed.L_nonneg _ _)).trans_eq
    (G.full_eq Z a n).symm

theorem W_prime (Z : Seed Q) {p : ℕ} (hp : p ∈ primes P) (a : Label s) (n : ℕ) :
    (G.family Z).W a (p*n) = (G.family Z).W a n := by
  have h := (mem_primes.mp hp).2.coprime_factorial_of_lt
    ((G.start_le.trans_lt G.top).trans_le (mem_primes.mp hp).1.1)
  exact congrArg₂ (· * ·) (Z.weight_mul h n)
    ((Fixed.L_flags (chosen s a)).mul
      (fun r hr => G.top_coprime hp r (StageBins.subset s a hr)) n)

theorem R_eq (Z : Seed Q) (n : ℕ) :
    (G.family Z).R n = ∑ a, StageBins.prior s a * Fixed.A (chosen s a) n := by
  unfold Family.R
  refine sum_congr rfl fun a _ => congrArg (StageBins.prior s a * ·) ?_
  exact joint_extra Z s a (fun c => Fixed.U (chosen s a) c n)

/-- All mass hypotheses are consequences of the seed loss and the
reciprocal prime budget of the initial segment slots. -/
theorem mass (Z : Seed Q) {u : Cut} {ε : ℝ}
    (hloss : I u 1 (fun _ n => Z.uncut n - Z.weight n) ≤ ε)
    (hbudget : Real.exp (StageBins.budget s) - 1 ≤ ε^2) : (G.family Z).Mass ε := by
  let : NeZero (3*K).factorial := ⟨(Nat.factorial_pos _).ne'⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a z
    exact ((G.separate.fixed a).U_density (G.chosen_dvd a) z.2).integral
  · intro a
    exact (Z.weight_period.of_dvd G.seed_dvd).mul
      ((Fixed.L_dep (chosen s a)).of_dvd (G.chosen_dvd a))
  · intro a
    have h := Haar.mean_mul (3*K).factorial G.seed_dvd (G.chosen_dvd a)
      (G.seed_coprime.of_dvd_right (StageBins.chosen_q_dvd s a)) Z.weight_period
      (Fixed.L_dep (chosen s a))
    rw [((G.separate.fixed a).L_density (G.chosen_dvd a)).integral, mul_one] at h
    exact (Z.weight_mass G.seed_dvd hloss).trans_eq h.symm
  · simp only [G.R_eq Z]
    exact (G.separate.variance_A G.q_dvd).trans hbudget

end Scale

end ArrayChowla.Prefix
end
end

-- Chowla.Prefix.Block
/-! # Multiplying the rounded stage lengths

The time parameter is built out of the integer parts of the individual
stages. Rounding is taken before multiplying across stages. The same
calculation applies to an initial segment or a suffix of any number of stages.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Prefix

open ArrayChowla.Entropy
open ArrayChowla.Entropy.StageBins (Label chosen)

namespace Block

variable {r k Q P K : ℕ}

/-- The product of the rounded stage multipliers. -/
def step (b : Fin r × Fin k → Bin) : ℕ :=
  ∏ j : Fin r, ⌊Fixed.X (fun i => b (j,i))⌋₊

theorem step_pos (b : Fin r × Fin k → Bin) : 0 < step b := by
  refine prod_pos fun j _ => Nat.floor_pos.mpr ?_
  exact one_le_prod₀ fun i _ => (b (j,i)).hx

theorem step_le_X (b : Fin r × Fin k → Bin) : (step b : ℝ) ≤ Fixed.X b := by
  rw [step, Nat.cast_prod, Fixed.X, Fintype.prod_prod_type]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j _ =>
    Nat.floor_le (Fixed.X_pos (fun i => b (j,i))).le

theorem d_eq (b : Fin r × Fin k → Bin) (c : Fixed.Choice b) :
    Fixed.d b c = ∏ j, Fixed.d (fun i => b (j,i)) (fun i => c (j,i)) :=
  Fintype.prod_prod_type (fun a => (c a).val)

theorem step_le_d (b : Fin r × Fin k → Bin) (c : Fixed.Choice b) : step b ≤ Fixed.d b c :=
  Nat.cast_le (α := ℝ) |>.mp ((step_le_X b).trans (Fixed.X_le b c))

theorem d_le_step {L : ℝ} (b : Fin r × Fin k → Bin) (c : Fixed.Choice b)
    (h : ∀ j : Fin r, (Fixed.d (fun i => b (j,i)) (fun i => c (j,i)) : ℝ) ≤
      L * ⌊Fixed.X (fun i => b (j,i))⌋₊) :
    (Fixed.d b c : ℝ) ≤ L^r * (step b : ℝ) := by
  rw [d_eq, Nat.cast_prod]
  refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => h j)).trans_eq ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, step, Nat.cast_prod]

theorem budget_le {v : ℝ} (s : Fin r × Fin k → Slot)
    (hv : 0 < v) (h : ∀ i, v ≤ (s i).V) :
    StageBins.budget s ≤ 8 * r * k / v := by
  refine (sum_le_sum (s := univ) (fun i _ =>
    div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8) hv (h i))).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul]
  ring

theorem step_upper {L : ℝ} (hL : L^r ≤ 3/2) (Q : ℕ)
    (b : Fin r × Fin k → Bin) (c : Fixed.Choice b)
    (h : ∀ j : Fin r, (Fixed.d (fun i => b (j,i)) (fun i => c (j,i)) : ℝ) ≤
      L * ⌊Fixed.X (fun i => b (j,i))⌋₊) :
    2*Q * Fixed.d b c ≤ 3 * (Q * step b) := by
  have hd := (d_le_step b c h).trans
    (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (step b)))
  have he : 2*(Q : ℝ) * Fixed.d b c ≤ 3 * (Q * (step b : ℝ)) := by
    linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg Q : (0:ℝ) ≤ Q)]
  exact_mod_cast he

theorem length_le {y z : ℝ} (b : Fin r × Fin k → Bin)
    (hQ : (Q:ℝ)^2 ≤ y) (hX : y * Fixed.X b ≤ z) :
    Q^2 * step b ≤ ⌊z⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_mul, Nat.cast_pow]
  exact (mul_le_mul hQ (step_le_X b) (Nat.cast_nonneg _) ((sq_nonneg _).trans hQ)).trans hX

/-- The initial segment scale with sharp integer stage lengths. -/
def scale (s : Fin r × Fin k → Slot) {L : ℝ} (hL : L^r ≤ 3/2)
    (hs : StageBins.Separate s) (hQ : 2 ≤ Q)
    (hl : ∀ p ∈ StageBins.S s, 2*Q < p) (ht : 3*K < P)
    (hH : ∀ a, Q^2 * step (chosen s a) ≤ K)
    (h : ∀ (a : Label s) (c : Fixed.Choice (chosen s a)) (j : Fin r),
      (Fixed.d (fun i => chosen s a (j,i)) (fun i => c (j,i)) : ℝ) ≤
      L * ⌊Fixed.X (fun i => chosen s a (j,i))⌋₊) : Scale s Q P K where
  H a := Q^2 * step (chosen s a)
  T a := Q * step (chosen s a)
  separate := hs
  start := hQ
  lower := hl
  top := ht
  time_pos a := Nat.mul_pos (by omega) (step_pos _)
  time_le a := Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.le_mul_self _)
  length := hH
  lo a c := Nat.mul_le_mul_left Q (step_le_d _ c)
  hi a c := step_upper hL Q _ c (h a c)

end Block

end ArrayChowla.Prefix
end
end

-- Chowla.Witness.Gain
/-! # From prime progression energies to full-interval Gowers norms -/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 ArrayChowla.Extract ArrayChowla.Reverse ArrayChowla.Law

namespace ArrayChowla.Witness

variable {N P s M : ℕ} {f : ℤ → ℂ} {ε : ℝ}

/-- The gain after averaging over the whole dyadic prime band. -/
def joinedGain (s : ℕ) (ε : ℝ) : ℝ := ε ^ joinPower s / (2 * joinLoss s)

/-- A sufficient error budget at a given prime scale, with no unknown
    prime-count constants. -/
def joinError (s N P : ℕ) : ℝ :=
  cost s * (32 * (P : ℝ)^2 / N + 8 * Real.log P / P)

theorem joinedGain_pos (s : ℕ) (hε : 0 < ε) : 0 < joinedGain s ε := by
  have h := joinLoss_pos s
  unfold joinedGain
  positivity

theorem joinedGain_mono (s : ℕ) {δ : ℝ} (hε : 0 ≤ ε) (h : ε ≤ δ) :
    joinedGain s ε ≤ joinedGain s δ :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ hε h _)
    (mul_nonneg (by norm_num) (joinLoss_pos _).le)

theorem band_card (hP : 200^4 ≤ P) :
    (1 : ℝ) / (primes P).card ≤ 8 * Real.log P / P := by
  have h₀ : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have h₁ : (0 : ℝ) < (primes P).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (band_nonempty hP))
  rw [div_le_div_iff₀ h₁ h₀, one_mul]
  exact Sieve.prime_count hP

theorem prime_coprime (P : ℕ) (p : ℕ) (hp : p ∈ primes P) (q : ℕ) (hq : q ∈ primes P)
    (hn : p ≠ q) : p.Coprime q :=
  (Nat.coprime_primes (mem_primes.mp hp).2 (mem_primes.mp hq).2).mpr hn

theorem window_gowers_le_one (hs : 0 < s) (N : ℕ) (hu : ∀ x, ‖f x‖ ≤ 1) :
    finiteSupportGowersNorm s (window N) f ≤ 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have h := window_fits (show 10 * N ≤ 10 * N + 1 by omega)
  exact Direct.finiteSupportGowersNorm_le_one_of_embedding h.reflects j f (fun x _ => hu x)

theorem join_gain (s : ℕ) {u e : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (h : ε ^ joinPower s ≤ joinLoss s * (u ^ (2 ^ joinOrder s) + e))
    (he : e ≤ joinedGain s ε) :
    joinedGain s ε ≤ u := by
  have hl := joinLoss_pos s
  have hm : u ^ (2 ^ joinOrder s) ≤ u := by
    simpa only [pow_one] using pow_le_pow_of_le_one hu hu'
      (show 1 ≤ (2 : ℕ) ^ joinOrder s from Nat.succ_le_of_lt (by positivity))
  have h₁ := h.trans (mul_le_mul_of_nonneg_left (add_le_add hm he) hl.le)
  unfold joinedGain at *
  rw [div_le_iff₀ (by positivity : 0 < 2 * joinLoss s)]
  have h₂ : joinLoss s * (ε ^ joinPower s / (2 * joinLoss s)) =
      ε ^ joinPower s / 2 := by field_simp
  rw [mul_add, h₂] at h₁
  linarith

/-- One full dyadic prime band with arbitrary common padding. -/
theorem high_rows (hs : 0 < s) (hP : 200^4 ≤ P) (hN : 4 * P ≤ N)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (hM : 0 < M) (hMN : M ≤ N) (hcover : N ≤ P * M)
    (hε : 0 ≤ ε) (hrow : ε ≤ rows s M (primes P) f)
    (he : joinError s N P ≤ joinedGain s ε) :
    joinedGain s ε ≤ finiteSupportGowersNorm (joinOrder s) (window N) f := by
  have h := join_rows hs (by omega : 0 < P) hN (band_nonempty hP)
    (fun _ h => (mem_primes.mp h).1) (prime_coprime P) hf hu hM hMN hcover
  refine join_gain s (window_gowers_nonneg (joinOrder_pos hs) N f)
    (window_gowers_le_one (joinOrder_pos hs) N hu) ((pow_le_pow_left₀ hε hrow _).trans h) ?_
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (band_card hP)) (cost_nonneg _)) he

/-- Specialization to the least common row length covering all classes. -/
theorem high_padded (hs : 0 < s) (hP : 200^4 ≤ P) (hN : 4 * P ≤ N)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (hε : 0 ≤ ε) (hrow : ε ≤ rows s (padded N P) (primes P) f)
    (he : joinError s N P ≤ joinedGain s ε) :
    joinedGain s ε ≤ finiteSupportGowersNorm (joinOrder s) (window N) f := by
  have hp : 0 < P := by omega
  have heq : padded N P = rowLength N P 0 := by simp [padded, rowLength]
  obtain ⟨hM, hMN, hcover⟩ := rowLength_spec hp (by omega : P ≤ N) (by omega : 0 < P)
  rw [← heq] at hM hMN hcover
  rw [zero_add] at hcover
  exact high_rows hs hP hN hf hu hM hMN hcover hε hrow he

end ArrayChowla.Witness
end
end

-- Chowla.Witness.Budget
/-! # A dyadic budget for concatenation

A lower bound of 2^(-u) on the mean row energy yields a full-interval
norm at least 2^(-A (u+1)), as soon as the prime scale and the ratio
N/P² are sufficiently large. Here A depends only on the order.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 ArrayChowla.Extract ArrayChowla.Reverse ArrayChowla.Law

namespace ArrayChowla.Witness

variable {N P s M b : ℕ} {f : ℤ → ℂ}

private theorem log_ratio (hP : 2 ^ (2*b) ≤ P) :
    8 * Real.log P / P ≤ 16 * (2⁻¹ : ℝ) ^ b := by
  let x := (2 : ℝ)^b
  have hx : 0 < x := by unfold x; positivity
  have h : x^2 ≤ (P : ℝ) := by
    rw [Nat.mul_comm, pow_mul] at hP
    unfold x
    exact_mod_cast hP
  have hp : (0 : ℝ) < P := lt_of_lt_of_le (by positivity) h
  have hx' : x ≤ (P : ℝ) / x := (le_div_iff₀ hx).mpr (by rwa [← pow_two])
  have hl := Real.log_le_sub_one_of_pos (div_pos hp hx)
  rw [Real.log_div hp.ne' hx.ne'] at hl
  have hl' : Real.log P ≤ 2 * ((P : ℝ) / x) := by
    linarith [Real.log_le_sub_one_of_pos hx]
  rw [inv_pow, ← div_eq_mul_inv]
  change 8 * Real.log P / P ≤ 16 / x
  rw [div_le_iff₀ hp]
  exact le_trans (mul_le_mul_of_nonneg_left hl' (by norm_num : (0:ℝ) ≤ 8))
    (le_of_eq (by ring))

private theorem square_ratio (hp : 0 < P) (hN : 2 ^ b * P^2 ≤ N) :
    32 * (P : ℝ)^2 / N ≤ 32 * (2⁻¹ : ℝ)^b := by
  have h : (2 : ℝ)^b * P^2 ≤ N := by exact_mod_cast hN
  have hn : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) h
  rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ hn (by positivity)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 32))

theorem error_dyadic (s : ℕ) (hP : 2 ^ (2*b) ≤ P) (hN : 2 ^ b * P^2 ≤ N) :
    joinError s N P ≤ (48 * cost s) * (2⁻¹ : ℝ)^b := by
  have hp : 0 < P := lt_of_lt_of_le (by positivity) hP
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (square_ratio hp hN) (log_ratio hP)) (cost_nonneg s)) ?_
  exact le_of_eq (by ring)

theorem gain_dyadic (s : ℕ) :
    ∃ A : ℕ, 34 ≤ A ∧ ∀ u : ℕ,
      (1 + 48 * cost s) * (2⁻¹ : ℝ) ^ (A*(u+1)) ≤ joinedGain s ((2⁻¹ : ℝ)^u) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((1 + 48 * cost s) * (2 * joinLoss s))
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨k+joinPower s+34, by omega, ?_⟩
  intro u
  have h : k + u * joinPower s ≤ (k+joinPower s+34)*(u+1) := by nlinarith
  have hc := cost_nonneg s
  have hl := joinLoss_pos s
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
      (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num) h) (by positivity : 0 ≤ 1 + 48 * cost s)).trans ?_
  rw [joinedGain, le_div_iff₀ (by positivity), pow_add, inv_pow 2 k, pow_mul]
  calc
    _ = ((1 + 48 * cost s) * (2 * joinLoss s) / (2:ℝ)^k) *
          (((2⁻¹ : ℝ)^u) ^ joinPower s) := by rw [div_eq_mul_inv]; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr hk.le)

/-- Error absorption and the full Gowers norm, uniformly over the signal
    precision and all admissible lengths. -/
theorem join_dyadic (hs : 0 < s) :
    ∃ A : ℕ, 34 ≤ A ∧ ∀ {u N P M : ℕ} {f : ℤ → ℂ},
      2^(2*(A*(u+1))) ≤ P → 2^(A*(u+1)) * P^2 ≤ N →
      Supported N f → (∀ x, ‖f x‖ ≤ 1) → 0 < M → M ≤ N → N ≤ P*M →
      (2⁻¹ : ℝ)^u ≤ rows s M (primes P) f →
      (2⁻¹ : ℝ)^(A*(u+1)) ≤ finiteSupportGowersNorm (joinOrder s) (window N) f := by
  obtain ⟨A,hA,h⟩ := gain_dyadic s
  refine ⟨A,hA,?_⟩
  intro u N P M f hp hn hf hu hM hMN hcover hrow
  have hb : 34 ≤ A*(u+1) := hA.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hp' : 200^4 ≤ P := (show 200^4 ≤ (2:ℕ)^34 by decide).trans
    ((Nat.pow_le_pow_right (by decide) (by omega : 34 ≤ 2*(A*(u+1)))).trans hp)
  have hn' : 4 * P ≤ N := by
    have h₁ : 4 ≤ (2:ℕ)^(A*(u+1)) := (show 4 ≤ (2:ℕ)^2 by decide).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    have h₂ : P ≤ P^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
    exact (Nat.mul_le_mul h₁ h₂).trans hn
  have hc := cost_nonneg s
  have hgain := h u
  rw [add_mul, one_mul] at hgain
  refine (le_trans (le_add_of_nonneg_right (by positivity)) hgain).trans
    (high_rows hs hp' hn' hf hu hM hMN hcover (by positivity) hrow ?_)
  exact (error_dyadic s hp hn).trans ((le_add_of_nonneg_left (by positivity)).trans hgain)

end ArrayChowla.Witness
end
end

-- Chowla.Sieve.Endpoint
/-! # From ordinary windows to the wave detection criterion

A window threshold works for every sufficiently large prime scale. No
prime-counting hypothesis is needed. The order of the starting norm can
be increased to suit the choice of inverse theorem. -/

noncomputable section
noncomputable section
open Finset Filter OAI.Erdos3
open scoped BigOperators

namespace ArrayChowla.Sieve
open ArrayChowla.Law

variable {s : Finset ℕ} {j P : ℕ} {ε δ κ : ℝ} {C : Obs}

theorem elementary_prime_count : PrimeCount := eventually_prime_count

theorem unmarked_uniform_of_order (hs : 0 ∈ s) (hj : s.card ≤ j) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ P : ℕ in atTop,
      ∀ {C : Obs}, UnitBound C → ∀ X n,
        wordNorm j P C X n ≤ δ → |unmarked P s C X n| ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := unmarked_small_of_order hs hj 8 hε
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h, eventually_prime_count] with P hP hc
  exact fun hC => hP hc hC

/-- The ordinary sample bound, with all time and observation parameters
quantified after the lower cutoff on P. -/
theorem unmarked_uniform (hs : 0 ∈ s) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ P : ℕ in atTop,
      ∀ {C : Obs}, UnitBound C → ∀ X n,
        finiteSupportGowersNorm (max s.card 2) (Ico 0 (P : ℤ))
          (fun v => (C X (n+v.toNat) : ℂ)) ≤ δ → |unmarked P s C X n| ≤ ε :=
  unmarked_uniform_of_order hs (le_max_left _ _) hε

private lemma abs_mean_le_one {ι : Type*} (T : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ T, |f i| ≤ 1) : |𝔼 i ∈ T, f i| ≤ 1 := by
  by_cases h : T.Nonempty
  · exact (abs_expect_le T f).trans ((expect_le_expect
      (g := fun _ => (1:ℝ)) hf).trans_eq (expect_const h _))
  simp [not_nonempty_iff_eq_empty.mp h]

theorem unit_unmarked (P : ℕ) (s : Finset ℕ) (hC : UnitBound C) :
    UnitBound (unmarked P s C) := by
  intro X n
  refine abs_mean_le_one _ _ fun p hp => abs_mean_le_one _ _ fun v _ => ?_
  exact ((unit_factor hp).mul (hC.step s p v)) X n

/-- A pointwise inverse theorem only needs to exhibit a large wave sum
on the words above the threshold. -/
theorem unmarked_wave_bound {J : Type*} [Fintype J] [Nonempty J]
    (hP : 0 < P) (hC : UnitBound C) (hε : 0 < ε) (hκ : 0 < κ)
    (hsmall : ∀ X n, wordNorm j P C X n ≤ δ → |unmarked P s C X n| ≤ ε)
    (W : J → Fin P → ℂ)
    (hlarge : ∀ X n, δ < wordNorm j P C X n →
      κ * P ≤ waveMax W (fun _ _ => 1) C X n) :
    ∀ X n, |unmarked P s C X n| ≤ ε + κ⁻¹/P * waveMax W (fun _ _ => 1) C X n := by
  intro X n
  rcases le_or_gt (wordNorm j P C X n) δ with h | h
  · exact (hsmall X n h).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (waveMax_nonneg _ _ _ _ _)))
  · apply (unit_unmarked P s hC X n).trans
    apply le_add_of_nonneg_of_le hε.le
    calc
      (1:ℝ) = κ⁻¹/P * (κ * P) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlarge X n h) (by positivity)

/-- A large word norm forces a wave from a finite family. The family
can depend on the sliding dictionary. The marked pairing uses the same
family in the fixed law u. -/
def WaveDetection (u : Cut) (j : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ κ : ℝ, 0 < κ ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ P : ℕ in atTop,
      ∀ (C : Obs) (D : Finset (Fin P → ℝ)), UnitBound C → Slides P C D →
        ∃ (d : ℕ) (W : Fin (d+1) → Fin P → ℂ),
          (∀ i m, ‖W i m‖ ≤ 1) ∧
          I u (2*P) (waveMax W (markMean P) u.y) ≤ η * P^2 ∧
          ∀ X n, δ < wordNorm j P C X n → κ * P ≤ waveMax W (fun _ _ => 1) C X n

theorem detection_of_waves {u : Cut} (hs : 0 ∈ s) (hj : s.card ≤ j)
    (hw : WaveDetection u j) : Detection u s := by
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := unmarked_uniform_of_order hs hj hε
  obtain ⟨κ, hκ, h⟩ := hw δ hδ
  refine ⟨κ⁻¹, inv_pos.mpr hκ, fun η hη => ?_⟩
  filter_upwards [eventually_gt_atTop 0, hsmall, h η hη] with P hP hlow hhigh
  intro C D hC hD
  obtain ⟨d, W, hW, hI, hlarge⟩ := hhigh C D hC hD
  exact ⟨d, W, hW, hI, unmarked_wave_bound hP hC hε hκ (hlow hC) W hlarge⟩

theorem shifted_of_recovery_waves (u : Cut) (hr : Recovery u)
    (hw : ∀ j : ℕ, 2 ≤ j → WaveDetection u j) :
    ∀ s : Finset ℕ, s.Nonempty → correlation u s = 0 :=
  shifted_of_recovery_detection u elementary_prime_count hr fun s hs =>
    detection_of_waves hs (le_max_left s.card 2) (hw _ (le_max_right _ _))

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Selection
/-! # Selecting one inverse-theorem witness per observed word

The witness family has at most one more member than the sliding
dictionary. A single marked bound valid for arbitrary finite families of
good tests gives the law's detection conclusion. This interface keeps
the test class independent of P and the dictionary. -/

noncomputable section
noncomputable section
open Finset Filter OAI.Erdos3
open scoped BigOperators

namespace ArrayChowla.Sieve
open ArrayChowla.Law

variable {s : Finset ℕ} {P j : ℕ} {u : Cut} {δ κ : ℝ} {C : Obs}
  {D : Finset (Fin P → ℝ)} {Good : (ℤ → ℂ) → Prop}

/-- OAI finite correlations conjugate the test. -/
def sampleWave (P : ℕ) (U : ℤ → ℂ) (i : Fin P) : ℂ := star (U i.val)

theorem finiteCorrelation_word (P : ℕ) (C : Obs) (X n : ℕ) (U : ℤ → ℂ) :
    finiteCorrelation (Ico 0 (P : ℤ)) (fun x => (C X (n+x.toNat) : ℂ)) U =
      waveSum (sampleWave P U) (word P C X n) / (P:ℂ) := by
  rw [finiteCorrelation, expect_eq_sum_div_card]
  have hcard : (Ico 0 (P : ℤ)).card = P := by simp [Int.card_Ico]
  rw [hcard]
  congr 1
  symm
  unfold waveSum
  refine sum_bij (fun i _ => (i.val : ℤ)) ?_ ?_ ?_ ?_
  · intro i _
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro i _ i' _ he
    exact Fin.ext (by omega)
  · intro x hx
    obtain ⟨hl, hh⟩ := mem_Ico.mp hx
    exact ⟨⟨x.toNat, by omega⟩, mem_univ _, by simpa only using Int.toNat_of_nonneg hl⟩
  · intro i _
    simp [word, sampleWave]

/-- Qualitative inverse statement at a single interval length. -/
def InverseOn (j P : ℕ) (δ κ : ℝ) (Good : (ℤ → ℂ) → Prop) : Prop :=
  ∀ f : ℤ → ℂ, (∀ x ∈ Ico 0 (P : ℤ), ‖f x‖ ≤ 1) →
    δ < finiteSupportGowersNorm j (Ico 0 (P : ℤ)) f →
      ∃ U, Good U ∧ κ ≤ ‖finiteCorrelation (Ico 0 (P : ℤ)) f U‖

/-- Quantifiers over the family come after the length threshold in the
marked estimate. -/
def MarkedTests (u : Cut) (Good : (ℤ → ℂ) → Prop) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ P : ℕ in atTop,
    ∀ (d : ℕ) (U : Fin (d+1) → ℤ → ℂ), (∀ i, Good (U i)) →
      I u (2*P) (waveMax (fun i => sampleWave P (U i)) (markMean P)
        u.y) ≤ η * P^2

/-- Select only witnesses at observed words. In particular, arbitrary
extra members of the dictionary need no boundedness assumption. -/
theorem select_inverse_waves (hP : 0 < P) (hC : UnitBound C) (hD : Slides P C D)
    (hbase : ∃ U, Good U) (hinv : InverseOn j P δ κ Good) :
    ∃ U : Fin (D.card+1) → ℤ → ℂ, (∀ i, Good (U i)) ∧
      ∀ X n, δ < wordNorm j P C X n →
        κ * P ≤ waveMax (fun i => sampleWave P (U i)) (fun _ _ => 1) C X n := by
  classical
  obtain ⟨U₀, h₀⟩ := hbase
  have each (v : D) : ∃ U, Good U ∧
      (∀ X n, word P C X n = v.val → δ < wordNorm j P C X n →
        κ * P ≤ ‖waveSum (sampleWave P U) v.val‖) := by
    by_cases hv : ∃ X n, word P C X n = v.val ∧ δ < wordNorm j P C X n
    · obtain ⟨X, n, heq, hlarge⟩ := hv
      let f (x : ℤ) := (C X (n+x.toNat) : ℂ)
      have hf : ∀ x ∈ Ico 0 (P : ℤ), ‖f x‖ ≤ 1 := by
        intro x _
        rw [show f x = (C X (n+x.toNat) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs]
        exact hC _ _
      obtain ⟨U, hU, hu⟩ := hinv f hf hlarge
      refine ⟨U, hU, fun _ _ _ _ => ?_⟩
      unfold f at hu
      rw [finiteCorrelation_word, heq, norm_div, Complex.norm_natCast] at hu
      exact (le_div_iff₀ (Nat.cast_pos.mpr hP)).mp hu
    · exact ⟨U₀, h₀, fun X n heq hh => False.elim (hv ⟨X, n, heq, hh⟩)⟩
  choose U hU hu using each
  let V : Fin (D.card+1) → ℤ → ℂ := Fin.cons U₀ fun i => U (D.equivFin.symm i)
  refine ⟨V, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact h₀
    | succ i => exact hU _
  intro X n hw
  let v : D := ⟨word P C X n, hD X n⟩
  have h := norm_waveSum_le_waveMax (fun i => sampleWave P (V i))
    (fun _ _ => 1) C X n (D.equivFin v).succ
  simp only [V, Fin.cons_succ, Equiv.symm_apply_apply, one_mul] at h
  exact (hu v X n rfl hw).trans h

/-- Inverse and marked bounds at each fixed complexity suffice. The
test class and correlation strength are fixed before the marked
tolerance and the lower cutoff on P. -/
theorem waveDetection_of_inverse
    (hall : ∀ δ : ℝ, 0 < δ → ∃ (κ : ℝ) (Good : (ℤ → ℂ) → Prop),
      0 < κ ∧ (∃ U, Good U) ∧ (∀ U, Good U → ∀ x, ‖U x‖ ≤ 1) ∧
      (∀ᶠ P : ℕ in atTop, InverseOn j P δ κ Good) ∧ MarkedTests u Good) :
    WaveDetection u j := by
  intro δ hδ
  obtain ⟨κ, G, hκ, hbase, hb, hinv, hm⟩ := hall δ hδ
  refine ⟨κ, hκ, fun η hη => ?_⟩
  filter_upwards [eventually_gt_atTop 0, hinv, hm η hη] with P hP hI hM
  intro C D hC hD
  obtain ⟨U, hU, hlarge⟩ := select_inverse_waves hP hC hD hbase hI
  refine ⟨D.card, fun i => sampleWave P (U i), ?_, hM D.card U hU, hlarge⟩
  intro i m
  simpa only [sampleWave, norm_star] using hb _ (hU i) (m.val : ℤ)

end ArrayChowla.Sieve
end
end

-- Chowla.Direct.Inverse
/-! # The intrinsic inverse theorem as a witness on a zero-based interval -/

noncomputable section

open OAI.Erdos3 Real
open scoped TensorProduct

namespace ArrayChowla.Direct

local instance instNativeSampleCorrelationLieInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    LieRing B.L := B.lie

local instance instNativeSampleCorrelationAlgebraInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    LieAlgebra ℚ B.L := B.algebra

local instance instNativeSampleCorrelationTopologyInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    TopologicalSpace (ℝ ⊗[ℚ] B.L) := B.topology

local instance instNativeSampleCorrelationTopologicaladdInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    IsTopologicalAddGroup (ℝ ⊗[ℚ] B.L) := B.topologicalAdd

local instance instNativeSampleCorrelationContinuoussmulInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    ContinuousSMul ℝ (ℝ ⊗[ℚ] B.L) := B.continuousSMul

local instance instNativeSampleCorrelationHausdorffInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    T2Space (ℝ ⊗[ℚ] B.L) := B.hausdorff

/-- The complexity budget for every detected test is the same as the
exponent in its correlation lower bound. -/
theorem exists_intrinsic_inverse (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 2 ≤ p → ∀ M : ℕ, 0 < M →
      Sieve.InverseOn (s + 1) M (exp (-p)) (exp (-((p + C)^C)))
        (NativeWord s ((p + C)^C)) := by
  obtain ⟨C,hC,hinv⟩ := exists_intrinsic_integer_interval_inverse s hs
  refine ⟨C,hC,?_⟩
  intro p hp M hM f hf hG
  let : NeZero M := ⟨hM.ne'⟩
  have h := hinv 0 M hp f
  rw [zero_add] at h
  obtain ⟨V,hV⟩ := h hf hG.le
  let D : Geometry s V.dim := { L := V.L, model := V.model }
  exact ⟨fun x => V.test.eval (fun _ => x),
    ⟨V.dim,D,V.test,V.complexity,hV,rfl⟩, V.correlation⟩

end ArrayChowla.Direct
end

-- Chowla.Waves.Detection
/-! # The two independent inputs to ordinary ArrayChowla -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace ArrayChowla.Wave
open Levels Levels.Harmonic Raise


open Law Sieve

theorem MarkedDecay.tests {A : Source} {u : Cut} (h : MarkedDecay u A) :
    Sieve.MarkedTests u (fun U => U ∈ A.tests) := h.maximal u

/-- The interval inverse theorem with the harmonic estimate for each fixed witness class. -/
def Detectors (u : Cut) : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ δ : ℝ, 0 < δ →
    ∃ (κ : ℝ) (A : Source), 0 < κ ∧
      (∀ᶠ P : ℕ in atTop, InverseOn j P δ κ (fun U => U ∈ A.tests)) ∧ MarkedDecay u A

theorem Detectors.waveDetection {u : Cut} (hd : Detectors u) (j : ℕ) (hj : 2 ≤ j) :
    Sieve.WaveDetection u j := by
  refine Sieve.waveDetection_of_inverse fun δ hδ => ?_
  obtain ⟨κ,A,hκ,hinv,hm⟩ := hd j hj δ hδ
  exact ⟨κ, (fun U => U ∈ A.tests), hκ, ⟨_,A.zero⟩, fun _ h => A.bound h,hinv,hm.tests⟩

theorem shifted (u : Cut) (hr : Recovery u) (hd : Detectors u) :
    ∀ s : Finset ℕ, s.Nonempty → correlation u s = 0 :=
  shifted_of_recovery_waves u hr hd.waveDetection

end ArrayChowla.Wave
end
end
