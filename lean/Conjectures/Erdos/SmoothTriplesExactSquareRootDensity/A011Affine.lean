import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.MRTBoundaryMean

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- AffineElliott.Model
/-! # Affine correlations, the simultaneous inverse assertion and strong aperiodicity -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


/-- An integral affine form, with arguments outside the positive integers
sent to zero. Every correlation below gives these terms weight zero. -/
def lin (a : ℕ) (b : ℤ) (n : ℕ) : ℕ := ((a:ℤ)*n+b).toNat

/-- The translation parameter of a form, so its root is the negative of this number. -/
def beta {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (j : Fin k) : ℝ := b j / (a j:ℝ)

/-- A fixed nonempty list of positive-slope affine forms with distinct roots. -/
def Forms {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) :=
  0 < k ∧ (∀ j, 0 < a j) ∧ Function.Injective (beta a b)

/-- One-bounded multiplicativity on positive integers. No complete
multiplicativity and no restriction at zero are imposed. -/
def MultiplicativeDisk (f : ℕ → ℂ) :=
  f 1 = 1 ∧ (∀ n, 0 < n → ‖f n‖ ≤ 1) ∧
    ∀ m n, 0 < m → 0 < n → m.Coprime n → f (m*n) = f m*f n

/-- A periodic complex weight on nonnegative integers. A restriction of
any integer-periodic weight suffices because only positive n occur. -/
def Weight (M : ℕ) (w : ℕ → ℂ) := Function.Periodic w M ∧ ∀ n, ‖w n‖ ≤ 1

/-- Full small-prime part, retaining the exact valuations. -/
def smooth (y : ℝ) (m : ℕ) :=
  ∏ p ∈ m.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ y), p ^ m.factorization p

/-- Full large-prime part, also with multiplicity. -/
def rough (y : ℝ) (m : ℕ) :=
  ∏ p ∈ m.primeFactors.filter (fun p : ℕ => y < (p:ℝ)), p ^ m.factorization p

/-- At zero the term is omitted by setting it to zero. -/
def positivePart (f : ℕ → ℂ) (m : ℕ) := if m = 0 then 0 else f m

/-- Each large-prime part is tested by an arbitrary disk-valued function. -/
def marked (y : ℝ) (f B : ℕ → ℂ) :=
  positivePart (fun m => f (smooth y m) * B (rough y m))

/-- The pointwise product in the unmarked mean. -/
def entry {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ)
    (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ) (n : ℕ) :=
  w n * ∏ j, positivePart (f j) (lin (a j) (b j) n)

/-- Prefix sum up to an integer cutoff. -/
def partialSum (g : ℕ → ℂ) (N : ℕ) := ∑ n ∈ Icc 1 N, g n

/-- Unnormalized correlation on the chosen set of integers. -/
def markedSum {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ)
    (f B : Fin k → ℕ → ℂ) (y : Fin k → ℝ) (w : ℕ → ℂ) (I : Finset ℕ) :=
  ∑ n ∈ I, w n * ∏ j, marked (y j) (f j) (B j) (lin (a j) (b j) n)

/-- All integer intervals contained in the specified dyadic range, with
either choice of real endpoint convention allowed. -/
def InScale (X : ℝ) (I : Finset ℕ) :=
  Set.OrdConnected (I : Set ℕ) ∧ ∀ n ∈ I, X ≤ n ∧ (n:ℝ) ≤ 2*X

/-- The archimedean twist on the positive integers. -/
def twist {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :=
  χ n * (n:ℂ)^((t:ℂ)*Complex.I)

/-- Sum over positive rational primes, including equality at the cutoff. -/
def primes (Y : ℝ) := (range (⌊Y⌋₊+1)).filter Nat.Prime

/-- Squared pretentious distance. -/
def distSq (f g : ℕ → ℂ) (Y : ℝ) :=
  ∑ p ∈ primes Y, (1 - (f p * conj (g p)).re)/(p:ℝ)

/-- Strong nonpretentiousness in the precise fixed-function form of
Corollary 1.3. Divergence of the square is equivalent to divergence
of the distance. The height cutoff and the prime cutoff are the same. -/
def Strong (f : ℕ → ℂ) :=
  ∀ (q : ℕ), 0 < q → ∀ (χ : DirichletCharacter ℂ q) (C : ℝ),
    ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, |t| ≤ T → C < distSq f (twist χ t) T

/-- Moments in the translation parameters. -/
def moment {k : ℕ} (v t : Fin k → ℝ) (l : Fin k) :=
  ∑ j, (v j)^l.val * t j

/-- Simultaneous moment bounds with the scales appropriate to the full interval. -/
def Resonance {k : ℕ} (v t : Fin k → ℝ) (X K : ℝ) :=
  ∀ l : Fin k, |moment v t l| ≤ K * X^l.val

/-- The character is taken at its conductor, which may be one. -/
def Close (f : ℕ → ℂ) (Y K t : ℝ) :=
  ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ K ∧ ∃ χ : DirichletCharacter ℂ q,
    χ.IsPrimitive ∧ distSq f (twist χ t) Y ≤ K

/-- The principal conclusion before extracting the individual heights. -/
def Simultaneous {k : ℕ} (v : Fin k → ℝ) (f : Fin k → ℕ → ℂ) (y : Fin k → ℝ)
    (X K : ℝ) :=
  ∃ t : Fin k → ℝ, Resonance v t X K ∧ ∀ j, Close (f j) (y j) K (t j)

/-- The dyadic inverse theorem at fixed forms and period, for all admissible
variable choices, with marks. The large-mean threshold is unnormalized by X
on both sides of the comparison. -/
def InverseAt {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (α : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 1 ≤ K ∧
    ∀ᶠ X : ℝ in atTop, ∀ (I : Finset ℕ), InScale X I →
      ∀ f B : Fin k → ℕ → ℂ, (∀ j, MultiplicativeDisk (f j)) →
      (∀ j n, 0 < n → ‖B j n‖ ≤ 1) → ∀ w : ℕ → ℂ, Weight M w →
      ∀ y : Fin k → ℝ, (∀ j, exp ((log X)^α) ≤ y j ∧ y j ≤ X) →
      δ * X ≤ ‖markedSum a b f B y w I‖ → Simultaneous (beta a b) f y X K

/-- Theorem 1.1 of the source. This declaration is a proposition, with no
proof or assumption asserting its truth. -/
def SimultaneousInverse :=
  ∀ (k : ℕ) (a : Fin k → ℕ) (b : Fin k → ℤ), Forms a b →
    ∀ M : ℕ, 0<M → ∀ α : ℝ, 0<α → α ≤ 1 → InverseAt a b M α

/-- Failure of approximation by all characters at a variable threshold.
Here imprimitive characters are included. -/
def Far (f : ℕ → ℂ) (A T : ℝ) :=
  ∀ q : ℕ, 0 < q → (q:ℝ) ≤ A → ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
    |t| ≤ T → A ≤ distSq f (twist χ t) T

end
end ShiftAffine
end

-- AffineElliott.Factors
/-! # The original product is an allowed observation -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


theorem parts_mul (y : ℝ) {m : ℕ} (hm : 0 < m) : smooth y m * rough y m = m := by
  unfold smooth rough
  simpa only [not_le] using (prod_filter_mul_prod_filter_not m.primeFactors
    (fun p : ℕ => (p:ℝ) ≤ y) (fun p => p ^ m.factorization p)).trans
    (Nat.prod_primeFactors_pow_factorization hm.ne').symm

theorem parts_pos (y : ℝ) {m : ℕ} (hm : 0 < m) : 0 < smooth y m ∧ 0 < rough y m := by
  have ht : 0 < smooth y m * rough y m := by rwa [parts_mul y hm]
  exact ⟨Nat.pos_of_mul_pos_right ht, Nat.pos_of_mul_pos_left ht⟩

theorem parts_coprime (y : ℝ) (m : ℕ) : (smooth y m).Coprime (rough y m) := by
  refine Nat.coprime_prod_left_iff.mpr fun p hp => Nat.coprime_prod_right_iff.mpr fun q hq => ?_
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  obtain ⟨g1,g2⟩ := mem_filter.mp hq
  apply Nat.Coprime.pow
  apply (Nat.coprime_primes (Nat.mem_primeFactors.mp h1).1 (Nat.mem_primeFactors.mp g1).1).mpr
  rintro rfl
  exact not_lt_of_ge h2 g2

/-- The two factors use disjoint prime sets. Ordinary multiplicativity
therefore suffices even when some prime occurs with high multiplicity. -/
theorem split_input {f : ℕ → ℂ} (hf : MultiplicativeDisk f) (y : ℝ) {m : ℕ} (hm : 0 < m) :
    f (smooth y m) * f (rough y m) = f m := by
  obtain ⟨u,v⟩ := parts_pos y hm
  rw [← hf.2.2 _ _ u v (parts_coprime y m),parts_mul _ hm]

theorem unmarked {f : ℕ → ℂ} (hf : MultiplicativeDisk f) (y : ℝ) :
    marked y f f = positivePart f := by
  funext m
  by_cases hm : m=0
  · simp [marked,positivePart,hm]
  simp [marked,positivePart,hm,split_input hf y (Nat.pos_of_ne_zero hm)]

theorem weight_one (M : ℕ) : Weight M (fun _ => 1) :=
  ⟨fun _ => rfl,fun _ => by simp⟩

theorem bounded_entry {k M : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ)
    {f : Fin k → ℕ → ℂ} {w : ℕ → ℂ} (hf : ∀ j, MultiplicativeDisk (f j)) (hw : Weight M w)
    (n : ℕ) : ‖entry a b f w n‖ ≤ 1 := by
  rw [entry,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hw.2 n)).trans ?_
  refine (Finset.norm_prod_le _ _).trans (prod_le_one₀ (fun _ _ => norm_nonneg _) ?_)
  intro i _
  rw [positivePart]
  split
  · simp
  · exact (hf i).2.1 _ (by omega)

/-- The unmarked and marked means agree exactly, including all omissions. -/
theorem plain_sum {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ)
    {f : Fin k → ℕ → ℂ} (hf : ∀ j, MultiplicativeDisk (f j))
    (y : Fin k → ℝ) (w : ℕ → ℂ) (I : Finset ℕ) :
    markedSum a b f f y w I = ∑ n ∈ I, entry a b f w n := by
  simp only [markedSum,entry,unmarked (hf _)]

end
end ShiftAffine
end

-- AffineElliott.PrimeBudget
/-! # An elementary prime budget for changing the cutoff -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


theorem primes_mem {p : ℕ} {Y : ℝ} (hY : 0 ≤ Y) :
    p ∈ primes Y ↔ p.Prime ∧ (p:ℝ) ≤ Y := by
  simp only [primes,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff hY,and_comm]

theorem primes_mono {X Y : ℝ} (h : X ≤ Y) : primes X ⊆ primes Y :=
  filter_subset_filter _ (range_mono (Nat.succ_le_succ (Nat.floor_mono h)))

theorem sum_factor_log {m : ℕ} (hm : 0 < m) :
    (∑ p ∈ m.primeFactors, (m.factorization p:ℝ)*log p) = log m := by
  have he : ∏ p ∈ m.primeFactors, (p:ℝ)^m.factorization p = (m:ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hm.ne').symm
  have hn (p : ℕ) (hp : p ∈ m.primeFactors) : (p:ℝ)^m.factorization p ≠ 0 := by
    have h := (Nat.mem_primeFactors.mp hp).1.pos
    positivity
  simpa only [Real.log_pow] using (Real.log_prod hn).symm.trans (congrArg Real.log he)

theorem factorial_charge {p N : ℕ} (hp : p.Prime) (hle : p≤N) :
    (N:ℝ) ≤ 2 * N.factorial.factorization p * (p:ℝ) := by
  have hdiv : N/p ≤ N.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (Nat.lt_add_of_pos_right (by decide : 0<2))]
    have hi : 1 ∈ Ico 1 (Nat.log p N+2) := mem_Ico.mpr ⟨le_rfl,by omega⟩
    simpa using single_le_sum (s:=Ico 1 (Nat.log p N+2)) (f:=fun i => N / p^i)
      (fun _ _ => Nat.zero_le _) hi
  have h1 : 0<N/p := Nat.div_pos hle hp.pos
  have hw := Nat.lt_mul_div_succ N hp.pos
  exact_mod_cast (show N ≤ 2 * N.factorial.factorization p * p from
    hw.le.trans (by rw [mul_comm _ p]; exact Nat.mul_le_mul_left p (by omega)))

/-- A uniform finite substitute for the Mertens estimate in Section 1.
The proof uses only the valuations of a factorial. -/
theorem log_prime_budget {Y : ℝ} (hY : 1≤Y) :
    ∑ p ∈ primes Y, log p / (p:ℝ) ≤ 2*log Y := by
  let N := ⌊Y⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by simpa)
  have hy : (N:ℝ) ≤ Y := Nat.floor_le (by linarith)
  have hN' : 0 < (N:ℝ) := by positivity
  have sub : primes Y ⊆ N.factorial.primeFactors := by
    intro p hp
    obtain ⟨h,hp⟩ := (primes_mem (by linarith : 0 ≤ Y)).mp hp
    exact Nat.mem_primeFactors.mpr ⟨h,Nat.dvd_factorial h.pos (Nat.le_floor hp),N.factorial_ne_zero⟩
  apply le_of_mul_le_mul_left _ hN'
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ primes Y, 2*((N.factorial.factorization p:ℝ)*log p) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨h,hp⟩ := (primes_mem (by linarith : 0 ≤ Y)).mp hp
      have h1 : 1≤(p:ℝ) := by exact_mod_cast h.one_le
      rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0<(p:ℝ))]
      exact (mul_le_mul_of_nonneg_right (factorial_charge h (Nat.le_floor hp)) (log_nonneg h1)).trans_eq
        (by ring)
    _ ≤ ∑ p ∈ N.factorial.primeFactors, 2*((N.factorial.factorization p:ℝ)*log p) := by
      refine sum_le_sum_of_subset_of_nonneg sub fun p hp _ => ?_
      have hu := (Nat.mem_primeFactors.mp hp).1.one_le
      have := log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast hu)
      positivity
    _ = 2*log N.factorial := by rw [← mul_sum,sum_factor_log N.factorial_pos]
    _ ≤ 2*log ((N:ℝ)^N) := by
      have h := N.factorial_pos
      gcongr
      exact_mod_cast Nat.factorial_le_pow N
    _ ≤ _ := by
      rw [log_pow]
      nlinarith [mul_le_mul_of_nonneg_left (log_le_log hN' hy) hN'.le]

/-- The reciprocal mass in a polynomial range is bounded without a limit
formula. The polynomial exponent is an explicit parameter. -/
theorem reciprocal_budget {Y Z : ℝ} {d : ℕ} (hY : 1<Y) (hyz : Y≤Z) (hz : Z≤Y^d) :
    (∑ p ∈ primes Z \ primes Y, (1:ℝ)/p) ≤ 2*d := by
  have h := log_pos hY
  have e : 0≤Y := by linarith
  have g : 0≤Z := e.trans hyz
  apply le_of_mul_le_mul_left _ h
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ primes Z \ primes Y, log p / (p:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨ht,hn⟩ := mem_sdiff.mp hp
      have hpr := ((primes_mem g).mp ht).1
      have hpy : Y < p := lt_of_not_ge fun w => hn ((primes_mem e).mpr ⟨hpr,w⟩)
      rw [← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (log_le_log (by linarith) hpy.le) (by positivity)
    _ ≤ ∑ p ∈ primes Z, log p / (p:ℝ) := by
      refine sum_le_sum_of_subset_of_nonneg sdiff_subset fun p hp _ => ?_
      exact div_nonneg (log_nonneg (by exact_mod_cast ((primes_mem g).mp hp).1.one_le)) (by positivity)
    _ ≤ 2*log Z := log_prime_budget (by linarith)
    _ ≤ _ := by
      have hh := log_le_log (by linarith : 0<Z) hz
      rw [log_pow] at hh
      linarith

end
end ShiftAffine
end

-- AffineElliott.Slices
/-! # From tests of a single residue to finitely many moving cuts -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


/-- The public information available at x is its residue and the answers
to the threshold questions in D. -/
def sameSlice (P : ℕ) (D : Finset ℕ) (x y : ℕ) :=
  x ≡ y [MOD P] ∧ ∀ d ∈ D, x ≤ d ↔ y ≤ d

theorem sameSlice_mono {P x y : ℕ} {D E : Finset ℕ} (h : sameSlice P D x y)
    (he : E ⊆ D) : sameSlice P E x y :=
  ⟨h.1,fun d hd => h.2 d (he hd)⟩

/-- A uniform bound on all residue-class prefixes through L. -/
def residueBound (g : ℕ → ℂ) (P L : ℕ) (b : ℝ) :=
  ∀ m ≤ L, ∀ a < P, ‖∑ x ∈ Ioc 0 m with x % P = a, g x‖ ≤ b

variable {g w : ℕ → ℂ} {P L l r : ℕ} {b : ℝ}

theorem residue_subinterval (hg : residueBound g P L b) (hl : l ≤ r) (hr : r ≤ L)
    {a : ℕ} (ha : a < P) : ‖∑ x ∈ Ioc l r with x % P = a, g x‖ ≤ 2*b := by
  have he := sum_Ioc_consecutive (fun x => if x % P = a then g x else 0) (Nat.zero_le l) hl
  have hu := hg r hr a ha
  have hv := hg l (hl.trans hr) a ha
  simp only [sum_filter] at hu hv ⊢
  rw [eq_sub_of_add_eq' he,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hu hv)

theorem residue_weighted (hP : 0 < P) (hg : residueBound g P L b) (hl : l ≤ r)
    (hr : r ≤ L) (hw : ∀ x, ‖w x‖ ≤ 1)
    (hw' : ∀ x ∈ Ioc l r, ∀ y ∈ Ioc l r, x ≡ y [MOD P] → w x = w y) :
    ‖∑ x ∈ Ioc l r, g x * w x‖ ≤ P * (2*b) := by
  have hm : ∀ x ∈ Ioc l r, x % P ∈ range P := fun _ _ => mem_range.mpr (Nat.mod_lt _ hP)
  rw [← sum_fiberwise_of_maps_to hm]
  refine (norm_sum_le _ _).trans ?_
  suffices ∀ a ∈ range P, ‖∑ x ∈ Ioc l r with x % P = a, g x * w x‖ ≤ 2*b by
    simpa [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ this
  intro a ha
  have hh := residue_subinterval hg hl hr (mem_range.mp ha)
  by_cases hz : ((Ioc l r).filter (fun x => x % P = a)).Nonempty
  · obtain ⟨y,hy⟩ := hz
    have he : (∑ x ∈ Ioc l r with x % P = a, g x * w x) =
        (∑ x ∈ Ioc l r with x % P = a, g x) * w y := by
      rw [sum_mul]
      refine sum_congr rfl (fun x hx => ?_)
      obtain ⟨hxl,hxa⟩ := mem_filter.mp hx
      obtain ⟨hyl,hya⟩ := mem_filter.mp hy
      rw [hw' x hxl y hyl (hxa.trans hya.symm)]
    rw [he,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw y)).trans hh
  · rw [not_nonempty_iff_eq_empty.mp hz,sum_empty,norm_zero]
    exact (norm_nonneg _).trans hh

/-- A fixed number of cuts suffices, independently of where they move.
The coarse factor exponential in their number is harmless in this limit. -/
theorem slice_bound (hP : 0 < P) (hg : residueBound g P L b)
    (hw : ∀ x, ‖w x‖ ≤ 1) (D : Finset ℕ) (hl : l ≤ r) (hr : r ≤ L)
    (hw' : ∀ x ∈ Ioc l r, ∀ y ∈ Ioc l r, sameSlice P D x y → w x = w y) :
    ‖∑ x ∈ Ioc l r, g x * w x‖ ≤ 2^D.card * (P * (2*b)) := by
  induction D using Finset.induction_on generalizing l r with
  | empty =>
    rw [card_empty,pow_zero,one_mul]
    exact residue_weighted hP hg hl hr hw (fun x hx y hy h =>
      hw' x hx y hy ⟨h,by simp⟩)
  | @insert d D hd ih =>
    let m := max l (min d r)
    have hm : l ≤ m := le_max_left _ _
    have hn : m ≤ r := max_le hl (min_le_right _ _)
    have h₁ := ih hm (hn.trans hr) (by
      intro x hx y hy he
      simp only [mem_Ioc] at hx hy
      apply hw' x (mem_Ioc.mpr ⟨hx.1,hx.2.trans hn⟩) y (mem_Ioc.mpr ⟨hy.1,hy.2.trans hn⟩)
      refine ⟨he.1,?_⟩
      rw [forall_mem_insert]
      refine ⟨?_,he.2⟩
      unfold m at *
      omega)
    have h₂ := ih hn hr (by
      intro x hx y hy he
      simp only [mem_Ioc] at hx hy
      apply hw' x (mem_Ioc.mpr ⟨hm.trans_lt hx.1,hx.2⟩) y (mem_Ioc.mpr ⟨hm.trans_lt hy.1,hy.2⟩)
      refine ⟨he.1,?_⟩
      rw [forall_mem_insert]
      refine ⟨?_,he.2⟩
      unfold m at *
      omega)
    rw [← sum_Ioc_consecutive _ hm hn, card_insert_of_notMem hd,pow_succ]
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (by linarith))

end
end ShiftAffine
end

-- AffineElliott.Ink
/-! # A four-letter randomization with an exact complex first moment -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


/-- Four possible signs at a letter position. -/
def ink : Fin 4 → ℂ := ![1,-1,Complex.I,-Complex.I]

theorem ink_norm (b : Fin 4) : ‖ink b‖ = 1 := by
  fin_cases b <;> simp [ink]

/-- Tilt of the uniform law towards the disk value z. -/
def inkLaw (ρ : ℝ) (z : ℂ) (b : Fin 4) : ℝ :=
  (1 + 2 * ρ * (z * conj (ink b)).re) / 4

theorem inkLaw_pos {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : ρ ≤ 1/4)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (b : Fin 4) : 0 < inkLaw ρ z b := by
  have h := Complex.abs_re_le_norm (z * conj (ink b))
  rw [norm_mul,RCLike.norm_conj,ink_norm,mul_one] at h
  have he := (abs_le.mp (h.trans hz)).1
  unfold inkLaw
  nlinarith

theorem inkLaw_sum (ρ : ℝ) (z : ℂ) : ∑ b, inkLaw ρ z b = 1 := by
  simp [Fin.sum_univ_succ,inkLaw,ink,Complex.mul_re]
  ring

theorem inkLaw_mean (ρ : ℝ) (z : ℂ) :
    ∑ b, (inkLaw ρ z b:ℂ) * ink b = (ρ:ℂ) * z := by
  apply Complex.ext <;>
    simp [Fin.sum_univ_succ,inkLaw,ink,Complex.mul_re,Complex.mul_im] <;> ring

theorem inkLaw_cost {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : ρ ≤ 1/4)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (b : Fin 4) :
    log (inkLaw ρ z b / inkLaw 0 z b) ≤ 2*ρ*‖z‖ := by
  have h := (Complex.re_le_norm (z * conj (ink b)))
  rw [norm_mul,RCLike.norm_conj,ink_norm,mul_one] at h
  have h0 : 0 < inkLaw 0 z b := by simp [inkLaw]
  apply (log_le_sub_one_of_pos (div_pos (inkLaw_pos hρ hu hz b) h0)).trans
  simp only [inkLaw,mul_zero,zero_mul,add_zero,div_div_eq_mul_div,div_one]
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*ρ by positivity)]

/-- Joint probability of the finite sign vector. -/
def inkWeight {P : Type*} [Fintype P] (ρ : ℝ) (f : P → ℂ) (σ : P → Fin 4) :=
  ∏ p, inkLaw ρ (f p) (σ p)

variable {P : Type*} [Fintype P]

theorem inkWeight_pos {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : ρ ≤ 1/4)
    {f : P → ℂ} (hf : ∀ p, ‖f p‖ ≤ 1) (σ : P → Fin 4) : 0 < inkWeight ρ f σ :=
  prod_pos fun p _ => inkLaw_pos hρ hu (hf p) _

theorem inkWeight_sum [DecidableEq P] (ρ : ℝ) (f : P → ℂ) :
    ∑ σ, inkWeight ρ f σ = 1 := by
  unfold inkWeight
  rw [← Fintype.prod_sum]
  simp [inkLaw_sum]

/-- The reference distribution does not read any letter values. -/
theorem inkWeight_zero (f : P → ℂ) : inkWeight 0 f = inkWeight 0 (fun _ : P => 0) := by
  ext σ
  simp [inkWeight,inkLaw]

theorem inkWeight_cost {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : ρ ≤ 1/4)
    {f : P → ℂ} (hf : ∀ p, ‖f p‖ ≤ 1) (σ : P → Fin 4) :
    log (inkWeight ρ f σ / inkWeight 0 f σ) ≤ 2*ρ * ∑ p, ‖f p‖ := by
  have he (p : P) : inkLaw ρ (f p) (σ p) / inkLaw 0 (f p) (σ p) ≠ 0 :=
    (div_pos (inkLaw_pos hρ hu (hf p) _) (by simp [inkLaw])).ne'
  unfold inkWeight
  rw [← prod_div_distrib,log_prod (fun p _ => he p),mul_sum]
  exact sum_le_sum fun p _ => inkLaw_cost hρ hu (hf p) _

theorem ink_factor [DecidableEq P] (ρ : ℝ) (f : P → ℂ) (h : P → Fin 4 → ℂ) :
    (∑ σ, (inkWeight ρ f σ:ℂ) * ∏ p, h p (σ p)) =
      ∏ p, ∑ b, (inkLaw ρ (f p) b:ℂ) * h p b := by
  simp only [inkWeight,Complex.ofReal_prod,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun p b => (inkLaw ρ (f p) b:ℂ) * h p b)).symm

/-- Product of the signed readings over one query, including an empty query. -/
def inkRead (B : Finset P) (σ : P → Fin 4) := ∏ p ∈ B, ink (σ p)

omit [Fintype P] in
theorem inkRead_norm (B : Finset P) (σ : P → Fin 4) : ‖inkRead B σ‖ = 1 := by
  simp [inkRead,norm_prod,ink_norm]

theorem ink_read_average [DecidableEq P] (ρ : ℝ) (f : P → ℂ) (B : Finset P) :
    (∑ σ, (inkWeight ρ f σ:ℂ) * inkRead B σ) =
      (ρ:ℂ)^B.card * ∏ p ∈ B, f p := by
  let h := fun (p : P) (b : Fin 4) => if p ∈ B then ink b else (1:ℂ)
  have hh (σ : P → Fin 4) : (∏ p, h p (σ p)) = inkRead B σ := by
    simp [h,prod_ite_mem,inkRead]
  simp_rw [← hh]
  rw [ink_factor ρ f h,← prod_const,← prod_mul_distrib]
  conv_rhs => rw [← univ_inter B,← prod_ite_mem]
  apply prod_congr rfl
  intro p _
  by_cases hp : p ∈ B
  · simp [h,hp,inkLaw_mean]
  · simp only [h,hp,ite_false,mul_one,← Complex.ofReal_sum,inkLaw_sum,Complex.ofReal_one]

end
end ShiftAffine
end

-- AffineElliott.SmallPart
/-! # Prime support, products and uniqueness of the small part -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {y z : ℝ} {n m : ℕ}

theorem factor_smooth (y : ℝ) (n p : ℕ) :
    (smooth y n).factorization p = if (p:ℝ) ≤ y then n.factorization p else 0 := by
  unfold smooth
  rw [Nat.factorization_prod (fun q hq => pow_ne_zero _
    (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1.ne_zero)]
  change Finsupp.applyAddHom p _ = _
  rw [map_sum]
  simp only [Finsupp.applyAddHom_apply]
  by_cases h : p ∈ n.primeFactors.filter (fun q : ℕ => (q:ℝ) ≤ y)
  · rw [sum_eq_single_of_mem p h]
    · have hp := (Nat.mem_primeFactors.mp (mem_filter.mp h).1).1
      simp [Nat.factorization_pow,hp.factorization_self,(mem_filter.mp h).2]
    · intro q hq hne
      have e := (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1
      simp [Nat.factorization_pow,e.factorization,Ne.symm hne]
  · rw [sum_eq_zero]
    · split
      · rename_i hle
        have hp : p ∉ n.primeFactors := fun hp => h (mem_filter.mpr ⟨hp,hle⟩)
        symm
        rw [Nat.factorization_eq_zero_iff]
        rw [Nat.mem_primeFactors] at hp
        tauto
      · rfl
    · intro q hq
      have e := (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1
      have hne : q ≠ p := by rintro rfl; contradiction
      simp [Nat.factorization_pow,e.factorization,Ne.symm hne]

theorem factor_rough (y : ℝ) (n p : ℕ) :
    (rough y n).factorization p = if (p:ℝ) ≤ y then 0 else n.factorization p := by
  by_cases h : 0 < n
  · have e := congrArg (fun u : ℕ => u.factorization p) (parts_mul y h)
    obtain ⟨hs,hr⟩ := parts_pos y h
    simp only [Nat.factorization_mul hs.ne' hr.ne',Finsupp.add_apply,factor_smooth] at e
    by_cases hp : (p:ℝ) ≤ y <;> simp [hp] at e ⊢ <;> exact e
  · simp [show n = 0 by omega,rough]

theorem smooth_mul (y : ℝ) (hn : 0 < n) (hm : 0 < m) :
    smooth y (n*m) = smooth y n * smooth y m := by
  have hu := (parts_pos y hn).1
  have hv := (parts_pos y hm).1
  apply Nat.eq_of_factorization_eq (parts_pos y (Nat.mul_pos hn hm)).1.ne'
    (Nat.mul_pos hu hv).ne'
  intro p
  rw [factor_smooth,Nat.factorization_mul hn.ne' hm.ne',Nat.factorization_mul hu.ne' hv.ne',
    Finsupp.add_apply,Finsupp.add_apply,factor_smooth,factor_smooth]
  split <;> simp

theorem rough_mul (y : ℝ) (hn : 0 < n) (hm : 0 < m) :
    rough y (n*m) = rough y n * rough y m := by
  apply Nat.eq_of_mul_eq_mul_left (parts_pos y (Nat.mul_pos hn hm)).1
  rw [parts_mul _ (Nat.mul_pos hn hm),smooth_mul _ hn hm,mul_mul_mul_comm,
      parts_mul _ hn,parts_mul _ hm]

theorem smooth_of_le (hn : 0 < n) (h : (n:ℝ) ≤ y) : smooth y n = n := by
  refine Nat.eq_of_factorization_eq (parts_pos y hn).1.ne' hn.ne' fun p => ?_
  rw [factor_smooth]
  split
  · rfl
  · rename_i hp
    exact (Nat.factorization_eq_zero_of_not_dvd
      (fun hd => hp ((Nat.cast_le.mpr (Nat.le_of_dvd hn hd)).trans h))).symm

theorem smooth_smooth (y z : ℝ) (hn : 0 < n) :
    smooth y (smooth z n) = smooth (min y z) n := by
  refine Nat.eq_of_factorization_eq (parts_pos y (parts_pos z hn).1).1.ne'
    (parts_pos _ hn).1.ne' fun p => ?_
  simp only [factor_smooth,le_min_iff]
  split_ifs <;> tauto

theorem smooth_rough (y : ℝ) (hn : 0 < n) : smooth y (rough y n) = 1 := by
  refine Nat.eq_of_factorization_eq (parts_pos y (parts_pos y hn).2).1.ne' one_ne_zero fun p => ?_
  simp only [factor_smooth,factor_rough,Nat.factorization_one,Finsupp.zero_apply]
  split <;> rfl

theorem rough_of_small (hn : 0 < n) (hs : smooth y n = n) : rough y n = 1 := by
  apply Nat.eq_of_mul_eq_mul_left hn
  simpa [hs] using parts_mul y hn

theorem rough_of_large (hn : 0 < n) (hs : smooth y n = 1) : rough y n = n := by
  simpa [hs] using parts_mul y hn

theorem smooth_dvd (hn : 0 < n) (y : ℝ) : smooth y n ∣ n :=
  ⟨_, (parts_mul y hn).symm⟩

theorem nat_mul_one_iff : n*m = 1 ↔ n=1 ∧ m=1 :=
  ⟨fun h => ⟨Nat.eq_one_of_mul_eq_one_right h,Nat.eq_one_of_mul_eq_one_left h⟩,
    fun h => by rw [h.1,h.2,one_mul]⟩

theorem smooth_mul_eq_one (hn : 0 < n) (hm : 0 < m) :
    smooth y (n*m) = 1 ↔ smooth y n = 1 ∧ smooth y m = 1 := by
  rw [smooth_mul y hn hm,nat_mul_one_iff]

theorem smooth_mul_eq_self (hn : 0 < n) (hm : 0 < m) :
    smooth y (n*m) = n*m ↔ smooth y n = n ∧ smooth y m = m := by
  constructor
  · intro h
    have e := rough_of_small (Nat.mul_pos hn hm) h
    rw [rough_mul y hn hm,nat_mul_one_iff] at e
    exact ⟨by simpa [e.1] using parts_mul y hn, by simpa [e.2] using parts_mul y hm⟩
  · rintro ⟨h,k⟩
    rw [smooth_mul _ hn hm,h,k]

end
end ShiftAffine
end

-- AffineElliott.Cutoff
/-! # Uniform transfer of the prime cutoff and bounded conductors -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


theorem phase_norm {n : ℕ} (hn : 0 < n) (t : ℝ) : ‖(n:ℂ)^((t:ℂ)*Complex.I)‖ = 1 := by
  have h := Complex.norm_cpow_eq_rpow_re_of_pos (show (0:ℝ) < n by exact_mod_cast hn) ((t:ℂ)*Complex.I)
  simpa using h

/-- The conductor may divide n. In this case the twisted value can vanish. -/
theorem twist_norm {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖twist χ t n‖ ≤ 1 := by
  rw [twist,norm_mul,phase_norm hn,mul_one]
  exact χ.norm_le_one _

theorem summand_budget {f : ℕ → ℂ} (hf : MultiplicativeDisk f)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {p : ℕ} (hp : p.Prime) :
    0 ≤ 1-(f p * conj (twist χ t p)).re ∧ 1-(f p * conj (twist χ t p)).re ≤ 2 := by
  have hw := Complex.abs_re_le_norm (f p * conj (twist χ t p))
  rw [norm_mul, RCLike.norm_conj] at hw
  have hh := hw.trans (mul_le_of_le_one_right (norm_nonneg _) (twist_norm χ t hp.pos))
  obtain ⟨l,r⟩ := abs_le.mp (hh.trans (hf.2.1 p hp.pos))
  constructor <;> linarith

theorem distance_mono {f : ℕ → ℂ} (hf : MultiplicativeDisk f)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {Y Z : ℝ} (h : Y≤Z) :
    distSq f (twist χ t) Y ≤ distSq f (twist χ t) Z :=
  sum_le_sum_of_subset_of_nonneg (primes_mono h) fun _ hp _ =>
    div_nonneg (summand_budget hf χ t (mem_filter.mp hp).2).1 (Nat.cast_nonneg _)

/-- Finite cap on the increase of the squared distance. The estimate
is uniform even in the function, character, frequency and conductor. -/
theorem raise_cutoff {f : ℕ → ℂ} (hf : MultiplicativeDisk f)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {Y Z : ℝ} {d : ℕ}
    (hy : 1<Y) (h : Z≤Y^d) : distSq f (twist χ t) Z ≤ distSq f (twist χ t) Y + 4*d := by
  rcases le_total Z Y with h₁|h₁
  · exact (distance_mono hf χ t h₁).trans (le_add_of_nonneg_right (by positivity))
  rw [add_comm,← sub_le_iff_le_add,distSq,distSq,← sum_sdiff_eq_sub (primes_mono h₁)]
  calc
    _ ≤ ∑ p ∈ primes Z \ primes Y, 2*((1:ℝ)/p) := by
      refine sum_le_sum fun p hp => ?_
      rw [← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right
        (summand_budget hf χ t (mem_filter.mp (mem_sdiff.mp hp).1).2).2 (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      linarith [reciprocal_budget hy h₁ h]

theorem close_move {f : ℕ → ℂ} (hf : MultiplicativeDisk f) {Y Z K t : ℝ} {d : ℕ}
    (hy : 1<Y) (h : Z ≤ Y^d) (hc : Close f Y K t) : Close f Z (K+4*d) t := by
  obtain ⟨q,hq,hk,χ,hχ,hf'⟩ := hc
  exact ⟨q,hq,hk.trans (le_add_of_nonneg_right (by positivity)),χ,hχ,
    (raise_cutoff hf χ t hy h).trans (add_le_add_left hf' _)⟩

/-- A fixed strongly aperiodic input defeats every bounded range of
moduli simultaneously. No uniform divergence rate in the character is assumed. -/
theorem strong_uniform {f : ℕ → ℂ} (hs : Strong f) (A C : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ A →
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ T → C < distSq f (twist χ t) T := by
  let R := Icc 1 ⌊A⌋₊
  have h : ∀ᶠ T : ℝ in atTop, ∀ q ∈ R,
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ T → C < distSq f (twist χ t) T := by
    apply (Finset.eventually_all R).mpr
    intro q hq
    have hp : 0 < q := (mem_Icc.mp hq).1
    let _ : NeZero q := ⟨hp.ne'⟩
    apply Filter.eventually_all.mpr
    intro χ
    exact hs q hp χ C
  exact h.mono fun _ ht q hq ha => ht q (mem_Icc.mpr ⟨hq,Nat.le_floor ha⟩)

theorem strong_excludes {f : ℕ → ℂ} (hs : Strong f) (C : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, |t| ≤ T → ¬Close f T C t := by
  filter_upwards [strong_uniform hs C C] with T h t ht
  rintro ⟨q,hq,hk,χ,_,hu⟩
  exact not_lt_of_ge hu (h _ hq hk χ t ht)

end
end ShiftAffine
end

-- AffineElliott.InkPairs
/-! # Exact mixed moments for disjoint sign queries -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {P : Type*} [Fintype P] [DecidableEq P]

theorem ink_independent (ρ : ℝ) (f : P → ℂ) {B C : Finset P} (hBC : Disjoint B C) :
    (∑ σ, (inkWeight ρ f σ:ℂ) * (inkRead B σ * conj (inkRead C σ))) =
      (∑ σ, (inkWeight ρ f σ:ℂ) * inkRead B σ) *
        conj (∑ σ, (inkWeight ρ f σ:ℂ) * inkRead C σ) := by
  let h := fun (B : Finset P) (p : P) (b : Fin 4) => if p ∈ B then ink b else (1:ℂ)
  let g := fun (p : P) (b : Fin 4) => conj (h C p b)
  have hh (A : Finset P) (σ : P → Fin 4) : inkRead A σ = ∏ p, h A p (σ p) := by
    simp [h,prod_ite_mem,inkRead]
  have hg (σ : P → Fin 4) : conj (inkRead C σ) = ∏ p, g p (σ p) := by
    rw [hh,map_prod]
  rw [map_sum]
  simp only [map_mul,Complex.conj_ofReal,hg,hh B,← prod_mul_distrib]
  rw [ink_factor ρ f (fun p b => h B p b * g p b),ink_factor ρ f (h B),
    ink_factor ρ f g,← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  have hl : ∑ b, (inkLaw ρ (f p) b:ℂ) = 1 := by
    rw [← Complex.ofReal_sum,inkLaw_sum,Complex.ofReal_one]
  by_cases hp : p ∈ B
  · have he : ∀ b, g p b = 1 := fun b => by
      simp [g,h,Finset.disjoint_left.mp hBC hp]
    simp only [he,mul_one,hl]
  · have he : ∀ b, h B p b = 1 := fun b => by simp [h,hp]
    simp only [he,mul_one,one_mul,hl]

theorem ink_read_pair {ρ : ℝ} (hρ : 0 ≤ ρ) {f : P → ℂ} (hf : ∀ p, ‖f p‖ ≤ 1)
    {B C : Finset P} (hBC : Disjoint B C) :
    ‖∑ σ, (inkWeight ρ f σ:ℂ) * (inkRead B σ * conj (inkRead C σ))‖ ≤
      ρ^B.card * ρ^C.card := by
  rw [ink_independent ρ f hBC,ink_read_average,ink_read_average,norm_mul,RCLike.norm_conj]
  have h (D : Finset P) : ‖(ρ:ℂ)^D.card * ∏ p ∈ D, f p‖ ≤ ρ^D.card := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hρ,norm_prod]
    exact mul_le_of_le_one_right (by positivity)
      (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun p _ => hf p))
  exact mul_le_mul (h B) (h C) (norm_nonneg _) (by positivity)

theorem ink_diagonal (ρ : ℝ) (f : P → ℂ) (B : Finset P) :
    (∑ σ, (inkWeight ρ f σ:ℂ) * (inkRead B σ * conj (inkRead B σ))) = 1 := by
  simp only [Complex.mul_conj',inkRead_norm,Complex.ofReal_one,one_pow,mul_one,
    ← Complex.ofReal_sum,inkWeight_sum]

/-- The weighted squared norm is a sum of cross terms. -/
theorem weighted_sq_expansion {Ω D : Type*} [Fintype Ω] (w : Ω → ℝ) (A : Finset D)
    (a : D → ℂ) (r : D → Ω → ℂ) :
    (∑ σ, w σ * ‖∑ d ∈ A, a d * r d σ‖^2) =
      ∑ d ∈ A, ∑ e ∈ A, (a d * conj (a e) *
        ∑ σ, (w σ:ℂ) * (r d σ * conj (r e σ))).re := by
  have he (z : ℂ) : ‖z‖^2 = (z * conj z).re := by
    rw [Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]
  simp_rw [he,map_sum,map_mul,sum_mul_sum,Complex.re_sum,mul_sum,Complex.re_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  refine sum_congr rfl (fun e _ => sum_congr rfl (fun σ _ => ?_))
  rw [← Complex.re_ofReal_mul]
  congr 1
  ring

end
end ShiftAffine
end

-- AffineElliott.MomentGrid
/-! # Uniform residue estimates from fixed real cutoffs along arbitrary scales -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


/-- Unnormalized o(X) along a sequence. -/
def negligible {E : Type*} [NormedAddCommGroup E] (X : ℕ → ℝ) (F : ℕ → E) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ‖F l‖ ≤ ε * X l

variable {E : Type*} [NormedAddCommGroup E] {X : ℕ → ℝ}

theorem negligible_zero (hX : Tendsto X atTop atTop) : negligible X (fun _ => (0:E)) := by
  intro ε hε
  filter_upwards [hX.eventually_ge_atTop 0] with l hl
  rw [norm_zero]
  exact mul_nonneg hε.le hl

theorem negligible_add {F G : ℕ → E} (hf : negligible X F) (hg : negligible X G) :
    negligible X (fun l => F l + G l) := by
  intro ε hε
  filter_upwards [hf (ε/2) (by positivity),hg (ε/2) (by positivity)] with l h₁ h₂
  exact (norm_add_le _ _).trans (by linarith)

theorem negligible_sum {ι : Type*} (hX : Tendsto X atTop atTop) (J : Finset ι)
    (f : ι → ℕ → E) (hf : ∀ i ∈ J, negligible X (f i)) :
    negligible X (fun l => ∑ i ∈ J, f i l) := by
  induction J using Finset.induction_on with
  | empty => simpa using (negligible_zero (E:=E) hX)
  | @insert i J hi ih =>
    rw [forall_mem_insert] at hf
    simp_rw [sum_insert hi]
    exact negligible_add hf.1 (ih hf.2)

theorem negligible_mul {F : ℕ → ℝ} (c : ℝ) (hf : negligible X F)
    (hX : Tendsto X atTop atTop) : negligible X (fun l => c * F l) := by
  intro ε hε
  filter_upwards [hf (ε / (‖c‖+1)) (by positivity),hX.eventually_ge_atTop 0] with l hl hxl
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left hl (norm_nonneg c)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hxl
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

theorem negligible_of_tendsto {f : ℕ → ℂ} (hX : Tendsto X atTop atTop)
    (hf : Tendsto (fun l => f l / (X l:ℂ)) atTop (𝓝 0)) : negligible X f := by
  intro ε hε
  filter_upwards [hX.eventually_gt_atTop 0,(Metric.tendsto_nhds.mp hf ε hε)] with l hl he
  rw [dist_zero_right,norm_div,Complex.norm_real,Real.norm_of_nonneg hl.le,div_lt_iff₀ hl] at he
  exact he.le

theorem negligible_limit {f : ℕ → ℂ} (hX : Tendsto X atTop atTop) (hf : negligible X f) :
    Tendsto (fun l => f l / (X l:ℂ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hX.eventually_gt_atTop 0,hf (ε/2) (by positivity)] with l hl he
  rw [dist_zero_right,norm_div,Complex.norm_real,Real.norm_of_nonneg hl.le,div_lt_iff₀ hl]
  nlinarith

/-- Fixed nonnegative shift moments with independently chosen conjugations. -/
def mixedTerm (r : ℕ → ℂ) (J C : Finset ℕ) (x : ℕ) :=
  ∏ j ∈ J, if j ∈ C then conj (r (x+j)) else r (x+j)

/-- Only the u = 0, nonnegative-shift instances of (moment) in
Proposition 2.1. The conjugated coordinates are the elements of C. -/
def PrefixMoments (X : ℕ → ℝ) (r : ℕ → ℕ → ℂ) :=
  ∀ J : Finset ℕ, J.Nonempty → ∀ C : Finset ℕ, ∀ P : ℕ, 0 < P →
    ∀ a < P, ∀ t : ℝ, 0 < t →
      negligible X (fun l => ∑ x ∈ Ioc 0 ⌊t * X l⌋₊ with x % P = a, mixedTerm (r l) J C x)

theorem mixedTerm_bound {r : ℕ → ℂ} (hr : ∀ n, ‖r n‖ ≤ 1)
    (J C : Finset ℕ) (x : ℕ) : ‖mixedTerm r J C x‖ ≤ 1 := by
  rw [mixedTerm,norm_prod]
  apply prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro j _
  split
  · rw [RCLike.norm_conj]; exact hr _
  · exact hr _

theorem residue_increment {g : ℕ → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    {m n : ℕ} (hmn : m ≤ n) (P a : ℕ) :
    ‖∑ x ∈ Ioc 0 n with x % P = a, g x‖ ≤
      ‖∑ x ∈ Ioc 0 m with x % P = a, g x‖ + ((n:ℝ)-m) := by
  let h := fun x => if x % P = a then g x else 0
  simp only [sum_filter]
  rw [← sum_Ioc_consecutive h (Nat.zero_le m) hmn]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  have hh : ∀ x ∈ Ioc m n, ‖h x‖ ≤ 1 := by
    intro x _
    unfold h
    split
    · exact hg _
    · simp
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ hh).trans ?_)
  simp [nsmul_eq_mul,Nat.card_Ioc,Nat.cast_sub hmn]

theorem pick_grid {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    {m T : ℕ} (hm : m ≤ T * ⌊x⌋₊) :
    ∃ j ≤ ⌊(T:ℝ) / δ⌋₊, ⌊(j * δ) * x⌋₊ ≤ m ∧
      (m:ℝ) - ⌊(j * δ) * x⌋₊ ≤ δ*x + 1 := by
  have hdx := mul_pos hδ hx
  let j := ⌊(m:ℝ)/(δ*x)⌋₊
  have h₁ : (j:ℝ) * (δ*x) ≤ m :=
    (le_div_iff₀ hdx).mp (Nat.floor_le (by positivity))
  have h₂ : (m:ℝ) < ((j:ℝ)+1)*(δ*x) :=
    (div_lt_iff₀ hdx).mp (Nat.lt_floor_add_one _)
  have h₃ : (m:ℝ) ≤ T*x := calc
    _ ≤ (T:ℝ) * (⌊x⌋₊:ℝ) := by exact_mod_cast hm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.floor_le hx.le) (by positivity)
  refine ⟨j,Nat.le_floor ((le_div_iff₀ hδ).mpr ?_),?_,?_⟩
  · apply le_of_mul_le_mul_right _ hx
    rw [mul_assoc]
    exact h₁.trans h₃
  · rw [mul_assoc]
    exact (Nat.floor_mono h₁).trans_eq (Nat.floor_natCast _)
  · linarith [Nat.lt_floor_add_one ((j:ℝ)*δ*x)]

end
end ShiftAffine
end

-- AffineElliott.Cofactors
/-! # Exact regrouping by the full rough cofactor -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {N n m d : ℕ} {y : ℝ}

/-- The rough integers up to N, including one as soon as N is positive. -/
def largeParts (y : ℝ) (N : ℕ) := (Ioc 0 N).filter fun n => smooth y n = 1

/-- The smooth integers up to N. -/
def smallParts (y : ℝ) (N : ℕ) := (Ioc 0 N).filter fun n => smooth y n = n

theorem mem_large : d ∈ largeParts y N ↔ (0 < d ∧ d ≤ N) ∧ smooth y d = 1 := by
  simp only [largeParts,mem_filter,mem_Ioc]

theorem mem_small : n ∈ smallParts y N ↔ (0 < n ∧ n ≤ N) ∧ smooth y n = n := by
  simp only [smallParts,mem_filter,mem_Ioc]

theorem parts_pair (hd : 0 < d) (hn : 0 < n) (h : smooth y d = 1) (k : smooth y n = n) :
    rough y (d*n) = d ∧ smooth y (d*n) = n := by
  rw [rough_mul _ hd hn,rough_of_large hd h,rough_of_small hn k,mul_one,
    smooth_mul _ hd hn,h,k,one_mul]
  exact ⟨rfl,rfl⟩

/-- A hyperbola identity, with no growth or multiplicativity assumptions. -/
theorem cofactor_sum {E : Type*} [AddCommMonoid E] (y : ℝ) (N : ℕ) (F : ℕ → ℕ → E) :
    ∑ n ∈ Ioc 0 N, F (rough y n) (smooth y n) =
      ∑ d ∈ largeParts y N, ∑ u ∈ smallParts y (N/d), F d u := by
  let S := (largeParts y N).sigma fun d => smallParts y (N/d)
  have aux (a : Σ _ : ℕ, ℕ) (ha : a ∈ S) :
      a.1 * a.2 ∈ Ioc 0 N ∧ rough y (a.1*a.2) = a.1 ∧ smooth y (a.1*a.2) = a.2 := by
    obtain ⟨h,k⟩ := mem_sigma.mp ha
    obtain ⟨⟨hd,_⟩,h₁⟩ := mem_large.mp h
    obtain ⟨⟨hn,he⟩,h₂⟩ := mem_small.mp k
    exact ⟨mem_Ioc.mpr ⟨Nat.mul_pos hd hn,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp he⟩,
      parts_pair hd hn h₁ h₂⟩
  symm
  rw [sum_sigma']
  refine sum_bij (fun a _ => a.1 * a.2) (fun a ha => (aux a ha).1) ?_ ?_ ?_
  · intro a ha b hb e
    have h := (aux a ha).2
    rw [e,(aux b hb).2.1,(aux b hb).2.2] at h
    obtain ⟨a₁,a₂⟩ := a
    obtain ⟨b₁,b₂⟩ := b
    simp only at h
    rw [h.1,h.2]
  · intro n hn
    obtain ⟨h,l⟩ := mem_Ioc.mp hn
    obtain ⟨hs,hr⟩ := parts_pos y h
    have he : rough y n * smooth y n = n := (mul_comm _ _).trans (parts_mul _ h)
    refine ⟨⟨rough y n,smooth y n⟩,mem_sigma.mpr ⟨mem_large.mpr
      ⟨⟨hr,(Nat.le_of_dvd h ⟨_,he.symm⟩).trans l⟩,smooth_rough y h⟩,mem_small.mpr ?_⟩,he⟩
    exact ⟨⟨hs,(Nat.le_div_iff_mul_le hr).mpr ((parts_mul y h).le.trans l)⟩,
      (smooth_smooth _ _ h).trans (by rw [min_self])⟩
  · intro a ha
    rw [(aux a ha).2.1,(aux a ha).2.2]

theorem group_marked (y : ℝ) (f B w : ℕ → ℂ) (N : ℕ)
    (hw : ∀ n m, 0 < n → 0 < m → w (n*m) = w n * w m) :
    ∑ n ∈ Ioc 0 N, marked y f B n * w n =
      ∑ d ∈ largeParts y N, B d * w d * ∑ u ∈ smallParts y (N/d), f u * w u := by
  apply Eq.trans _ (cofactor_sum y N (fun d u => B d * w d * (f u * w u)) |>.trans
    (sum_congr rfl fun d _ => (mul_sum _ _ _).symm))
  refine sum_congr rfl fun n hn => ?_
  have h := (mem_Ioc.mp hn).1
  have hm := hw _ _ (parts_pos y h).1 (parts_pos y h).2
  rw [parts_mul _ h] at hm
  simp only [marked,positivePart,ite_eq_right h.ne',hm]
  ring

theorem sum_cofactors (y : ℝ) (N : ℕ) :
    ∑ d ∈ largeParts y N, ((smallParts y (N/d)).card:ℝ) = N := by
  simpa using (cofactor_sum y N (fun _ _ => (1:ℝ))).symm

end
end ShiftAffine
end

-- AffineElliott.Halasz
/-! # A uniform Halász bound at the integer cutoff and Mertens in bands -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open OAI.TwoPointCorrelations

/-- Complete multiplicativity on positive arguments with values in the closed disk. -/
def CompleteDisk (f : ℕ → ℂ) : Prop :=
  f 1 = 1 ∧ (∀ n, 0 < n → ‖f n‖ ≤ 1) ∧
    ∀ n m, 0 < n → 0 < m → f (n*m) = f n*f m

/-- A phase function is required to be unimodular on the positive integers only. -/
def Phase (f : ℕ → ℂ) : Prop :=
  CompleteDisk f ∧ ∀ n, 0 < n → ‖f n‖ = 1

def arch (t : ℝ) (n : ℕ) := Complex.exp (↑(t * log (n:ℝ)) * Complex.I)

theorem CompleteDisk.disk {f : ℕ → ℂ} (hf : CompleteDisk f) : MultiplicativeDisk f :=
  ⟨hf.1,hf.2.1,fun n m hn hm _ => hf.2.2 n m hn hm⟩

theorem CompleteDisk.mul {f g : ℕ → ℂ} (hf : CompleteDisk f) (hg : CompleteDisk g) :
    CompleteDisk (fun n => f n * g n) := by
  refine ⟨by simp [hf.1,hg.1],fun n hn => ?_,fun n m hn hm => ?_⟩
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hg.2.1 n hn)).trans (hf.2.1 n hn)
  · simp only [hf.2.2 n m hn hm,hg.2.2 n m hn hm]
    ring

theorem arch_eq {n : ℕ} (hn : 0 < n) (t : ℝ) :
    arch t n = (n:ℂ)^((t:ℂ)*Complex.I) := by
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero h,← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg n),arch,Complex.ofReal_mul]
  congr 1
  ring

theorem arch_phase (t : ℝ) : Phase (arch t) := by
  have hu (n : ℕ) : ‖arch t n‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  refine ⟨⟨by simp [arch],fun n _ => (hu n).le,fun n m hn hm => ?_⟩,fun n _ => hu n⟩
  simp only [arch,Nat.cast_mul,log_mul (by positivity : (n:ℝ) ≠ 0)
    (by positivity : (m:ℝ) ≠ 0),mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem twist_disk {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℝ) :
    CompleteDisk (twist χ s) := by
  refine ⟨by simp [twist],fun n hn => twist_norm χ s hn,fun n m hn hm => ?_⟩
  unfold twist
  rw [← arch_eq (Nat.mul_pos hn hm),← arch_eq hn,← arch_eq hm,
    (arch_phase s).1.2.2 n m hn hm,Nat.cast_mul,map_mul]
  ring

theorem twist_dist {q : ℕ} (χ : DirichletCharacter ℂ q) (s t : ℝ) (f : ℕ → ℂ) (Y : ℝ) :
    distSq (fun n => f n * twist χ s n) (arch t) Y =
    distSq f (twist (χ.ringHomComp (starRingEnd ℂ)) (t-s)) Y := by
  refine sum_congr rfl fun p hp => ?_
  have h := (mem_filter.mp hp).2.pos
  have e : arch s p * conj (arch t p) = conj (arch (t-s) p) := by
    simp only [arch,← Complex.exp_conj,← Complex.exp_add,map_mul,
      Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_mul,Complex.ofReal_sub,map_sub]
    congr 1
    ring
  simp only [twist,← arch_eq h,MulChar.ringHomComp_apply,starRingEnd_self_apply,
    map_mul,starRingEnd_self_apply,← e]
  ring_nf

theorem primes_sieve (Y : ℝ) : primes Y = sievePrimesUpTo Y := by
  ext p
  simp only [primes,sievePrimesUpTo,mem_filter,mem_range,mem_Iic,Nat.lt_succ_iff]

theorem band_mertens : ∃ C : ℝ, 0 ≤ C ∧ ∀ P Q : ℝ, 2 ≤ P → P ≤ Q →
    |(∑ p ∈ primes Q \ primes P, 1 / (p:ℝ)) - (log (log Q) - log (log P))| ≤ C := by
  simpa only [primes_sieve,mrtPrimeBand] using mrt_prime_band_mertens

/-- The height (log N)^8 comes from the proved two-point estimate. The coefficient
and starting threshold are uniform in the function. -/
theorem complete_halasz : ∃ C N₀ : ℝ, 0 < C ∧
    ∀ N : ℕ, N₀ ≤ N → ∀ f, CompleteDisk f → ∀ M : ℝ, 0 ≤ M →
      (∀ t : ℝ, |t| ≤ (log N)^8 → M ≤ distSq f (arch t) N) →
      ‖∑ n ∈ Ioc 0 N, f n‖ ≤ C * N *
        ((M+1) * exp (-M) + log (log N) / log N) := by
  obtain ⟨C,N₀,hC,h⟩ := halasz_mean_value
  refine ⟨C,N₀,hC,fun N hN f hf M hM hd => ?_⟩
  rw [show Ioc 0 N = Icc 1 N by ext n; simp; omega]
  apply h N hN f hf.1 hf.2.2 hf.2.1 M hM
  intro t ht
  have e := hd t (abs_le.mpr ht)
  simpa only [distSq,primes,Nat.floor_natCast,squaredDistance,primesUpTo,arch,mrtArchimedeanTwist] using e

end
end ShiftAffine
end

-- AffineElliott.InkRows
/-! # First and second moments for a row of disjoint letter queries -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {P : Type*}

/-- Each active d is a query of a set of positions. -/
def readRow (A : Finset ℕ) (B : ℕ → Finset P) (a : ℕ → ℂ) (f : P → ℂ) :=
  ∑ d ∈ A, a d * ∏ p ∈ B d, f p

/-- Evaluate the queries in the reference alphabet. -/
def signRow (A : Finset ℕ) (B : ℕ → Finset P) (a : ℕ → ℂ) (σ : P → Fin 4) :=
  ∑ d ∈ A, a d * inkRead (B d) σ

variable [Fintype P] [DecidableEq P] {s : ℕ} {A : Finset ℕ} {B : ℕ → Finset P}
    {a : ℕ → ℂ} {ρ V : ℝ} {f : P → ℂ}

theorem signRow_mean (ρ : ℝ) (f : P → ℂ) (a : ℕ → ℂ)
    (hB : ∀ d ∈ A, #(B d) = s) :
    ∑ σ, (inkWeight ρ f σ:ℂ) * signRow A B a σ = (ρ:ℂ)^s * readRow A B a f := by
  unfold signRow readRow
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun d hd => ?_)
  calc
    _ = a d * ∑ σ, (inkWeight ρ f σ:ℂ) * inkRead (B d) σ := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = _ := by rw [ink_read_average,hB d hd]; ring

theorem signRow_mean_re (ρ : ℝ) (f : P → ℂ) (a : ℕ → ℂ)
    (hB : ∀ d ∈ A, #(B d) = s) (z : ℂ) :
    ∑ σ, inkWeight ρ f σ * (z * signRow A B a σ).re = ρ^s * (z * readRow A B a f).re := by
  simp_rw [← Complex.re_ofReal_mul,← Complex.re_sum]
  have he : ∀ σ, (inkWeight ρ f σ:ℂ) * (z * signRow A B a σ) =
      z * ((inkWeight ρ f σ:ℂ) * signRow A B a σ) := fun _ => mul_left_comm _ _ _
  simp_rw [he,← mul_sum,signRow_mean ρ f a hB]
  rw [mul_left_comm,← Complex.ofReal_pow,Complex.re_ofReal_mul]

theorem signRow_energy (hρ : 0 ≤ ρ) (hf : ∀ p, ‖f p‖ ≤ 1)
    (ha : ∀ d ∈ A, ‖a d‖ ≤ 1) (hB : ∀ d ∈ A, #(B d) = s)
    (hd : ∀ d ∈ A, ∀ e ∈ A, d ≠ e → Disjoint (B d) (B e))
    (hV : (#A:ℝ) ≤ V) :
    ∑ σ, inkWeight ρ f σ * ‖signRow A B a σ‖^2 ≤ (1 + (ρ^s)^2 * V) * #A := by
  unfold signRow
  rw [weighted_sq_expansion (inkWeight ρ f) A a (fun d => inkRead (B d)),mul_comm _ (#A:ℝ),
    ← nsmul_eq_mul,← sum_const]
  refine sum_le_sum (fun d hda => ?_)
  calc
    _ ≤ ∑ e ∈ A, ((if d = e then 1 else 0) + (ρ^s)^2) := by
      refine sum_le_sum (fun e hea => ?_)
      have hc : ‖a d * conj (a e)‖ ≤ 1 := by
        rw [norm_mul,RCLike.norm_conj]
        exact (mul_le_of_le_one_left (norm_nonneg _) (ha d hda)).trans (ha e hea)
      apply (Complex.re_le_norm _).trans
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans ?_
      by_cases he : d = e
      · subst e
        rw [ite_eq_left rfl,ink_diagonal,norm_one]
        exact le_add_of_nonneg_right (sq_nonneg _)
      · rw [ite_eq_right he,zero_add,pow_two,← hB d hda]
        have ht := ink_read_pair hρ hf (hd d hda e hea he)
        rwa [hB e hea,← hB d hda] at ht
    _ ≤ _ := by
      rw [sum_add_distrib,sum_ite_eq_of_mem _ _ (fun _ => 1) hda,sum_const,nsmul_eq_mul,
        mul_comm (#A:ℝ)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hV (sq_nonneg _))

end
end ShiftAffine
end

-- AffineElliott.Likelihood
/-! # A finite change of measure using only first mixed products -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


/-- The cutoff depends on the score only, never on the unknown observation. -/
def capScore (τ : ℝ) (t : ℂ) : ℂ :=
  if τ * ‖t‖ ≤ 1/2 then (τ:ℂ) * t else 0

theorem capScore_norm {τ : ℝ} (hτ : 0 ≤ τ) (t : ℂ) : ‖capScore τ t‖ ≤ 1/2 := by
  unfold capScore
  split
  · rwa [norm_mul,Complex.norm_real,Real.norm_of_nonneg hτ]
  · norm_num

theorem log_small {x : ℝ} (hx : |x| ≤ 1/2) : x ≤ 2*x^2 + log (1+x) := by
  have hl := (abs_le.mp hx).1
  have h0 : 0 < 1+x := by linarith
  have hu : x - 2*x^2 ≤ 1 - (1+x)⁻¹ := by
    rw [← one_div, le_sub_comm, div_le_iff₀ h0]
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ 1+2*x)]
  linarith [one_sub_inv_le_log_of_pos h0]

theorem capScore_pos {τ : ℝ} (hτ : 0 ≤ τ) {z : ℂ} (hz : ‖z‖ ≤ 1) (t : ℂ) :
    0 < 1 + (z * capScore τ t).re := by
  have he := Complex.abs_re_le_norm (z * capScore τ t)
  rw [norm_mul] at he
  have h := (abs_le.mp (he.trans
    ((mul_le_of_le_one_left (norm_nonneg _) hz).trans (capScore_norm hτ t)))).1
  linarith

theorem capScore_bound {τ : ℝ} (hτ : 0 ≤ τ) {z : ℂ} (hz : ‖z‖ ≤ 1) (t : ℂ) :
    τ * (z*t).re ≤ 2*τ^2*‖t‖^2 + log (1 + (z * capScore τ t).re) := by
  have h : |τ * (z*t).re| ≤ τ * ‖t‖ := by
    rw [abs_mul,abs_of_nonneg hτ]
    apply mul_le_mul_of_nonneg_left _ hτ
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hz
  unfold capScore
  split
  next ht =>
    rw [mul_left_comm,Complex.re_ofReal_mul]
    have hs := sq_le_sq.mpr (h.trans (le_abs_self _))
    rw [mul_pow τ ‖t‖] at hs
    linarith [log_small (h.trans ht)]
  next ht =>
    rw [mul_zero,Complex.zero_re,add_zero,log_one,add_zero]
    nlinarith [(le_abs_self _).trans h, mul_nonneg (mul_nonneg hτ (norm_nonneg t))
      (show 0 ≤ 2*(τ*‖t‖)-1 by linarith)]

/-- Multilinearity in the observations lets distinct-shift moments evaluate
the reference prediction exactly in the limit. -/
def trial (H : ℕ) (S K : ℕ → ℂ) := ∏ i ∈ range H, (1 + (S i * K i).re)

theorem trial_bound (H : ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    {S : ℕ → ℂ} (hs : ∀ i ∈ range H, ‖S i‖ ≤ 1) (T : ℕ → ℂ) :
    τ * (∑ i ∈ range H, (S i * T i).re) ≤ 2*τ^2 * (∑ i ∈ range H, ‖T i‖^2) +
      log (trial H S (fun i => capScore τ (T i))) := by
  unfold trial
  rw [log_prod (fun i hi => (capScore_pos hτ (hs i hi) _).ne'),
    mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i hi => capScore_bound hτ (hs i hi) _

theorem likelihood_row {p q x a b C : ℝ} (hp : 0 < p) (hq : 0 < q) (hx : 0 < x)
    (h : a ≤ b + log x) (hc : log (p/q) ≤ C) :
    p*a ≤ p*b + p*C + q*x - p := by
  have hlog := log_le_sub_one_of_pos (div_pos (mul_pos hq hx) hp)
  rw [log_div (by positivity) hp.ne', log_mul hq.ne' hx.ne'] at hlog
  rw [log_div hp.ne' hq.ne'] at hc
  have hh : a - b - C + 1 ≤ q*x / p := by linarith
  linarith [(le_div_iff₀ hp).mp hh]

/-- Entropy-free comparison of two strictly positive finite distributions. -/
theorem likelihood_sum {Ω : Type*} [Fintype Ω] (p q x a b : Ω → ℝ) {C : ℝ}
    (hp : ∀ ω, 0 < p ω) (hq : ∀ ω, 0 < q ω) (hx : ∀ ω, 0 < x ω)
    (hs : ∑ ω, p ω = 1) (h : ∀ ω, a ω ≤ b ω + log (x ω))
    (hc : ∀ ω, log (p ω / q ω) ≤ C) :
    ∑ ω, p ω * a ω ≤ (∑ ω, p ω * b ω) + C + (∑ ω, q ω * x ω) - 1 := by
  have he := sum_le_sum (s:=univ)
    (fun ω _ => likelihood_row (hp ω) (hq ω) (hx ω) (h ω) (hc ω))
  rwa [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← sum_mul,hs,one_mul] at he

end
end ShiftAffine
end

-- AffineElliott.MomentSlices
/-! # Uniform mixed moments with bounded coefficients that read only public data -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {X : ℕ → ℝ} {r : ℕ → ℕ → ℂ} {P : ℕ} {J : Finset ℕ}

/-- A disk-bounded array can be tested on a finite grid of fixed prefixes. -/
theorem residue_grid (hX : Tendsto X atTop atTop) (hr : ∀ l n, ‖r l n‖ ≤ 1)
    (hm : ∀ a < P, ∀ t : ℝ, 0 < t →
      negligible X (fun l => ∑ x ∈ Ioc 0 ⌊t*X l⌋₊ with x % P = a, r l x))
    (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l in atTop, residueBound (r l) P (T * ⌊X l⌋₊) (ε * X l) := by
  let δ := ε/4
  have hδ : 0 < δ := by unfold δ; positivity
  have h : ∀ᶠ l in atTop, ∀ a ∈ range P, ∀ j ∈ range (⌊(T:ℝ)/δ⌋₊+1),
      ‖∑ x ∈ Ioc 0 ⌊(j*δ)*X l⌋₊ with x % P = a, r l x‖ ≤ δ * X l := by
    apply (eventually_all_finset _).mpr
    intro a ha
    apply (eventually_all_finset _).mpr
    intro j _
    rcases j.eq_zero_or_pos with hj|hj
    · subst j
      filter_upwards [hX.eventually_ge_atTop 0] with l hl
      simpa using mul_nonneg hδ.le hl
    exact hm a (mem_range.mp ha) (j*δ) (by positivity) δ hδ
  filter_upwards [h,hX.eventually_gt_atTop 0,hX.eventually_ge_atTop (1/δ)]
    with l hl hx hx'
  intro m hm' a ha
  obtain ⟨j,hj,he,he'⟩ := pick_grid hx hδ hm'
  refine (residue_increment (hr l) he P a).trans ?_
  have h₁ := hl a (mem_range.mpr ha) j (mem_range.mpr (Nat.lt_succ_of_le hj))
  have h₂ := (div_le_iff₀ hδ).mp hx'
  unfold δ at *
  linarith

/-- Uniformity in the two moving endpoints follows from the initialSegment
moments and the disk bound. -/
theorem moment_grid (hX : Tendsto X atTop atTop) (hr : ∀ l n, ‖r l n‖ ≤ 1)
    (hm : PrefixMoments X r) (hJ : J.Nonempty) (C : Finset ℕ) (hP : 0 < P)
    (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l in atTop, residueBound (mixedTerm (r l) J C) P (T * ⌊X l⌋₊) (ε * X l) := by
  exact residue_grid hX (fun l => mixedTerm_bound (hr l) J C) (hm J hJ C P hP) T hε

/-- Any bounded test with a fixed period and a fixed budget of moving
cuts can multiply the mixed moment. The cuts can depend on the scale. -/
theorem moment_slices (hX : Tendsto X atTop atTop) (hr : ∀ l n, ‖r l n‖ ≤ 1)
    (hm : PrefixMoments X r) (hJ : J.Nonempty) (C : Finset ℕ) (hP : 0 < P)
    (T K : ℕ) (D : ℕ → Finset ℕ) (hD : ∀ l, #(D l) ≤ K)
    (w : ℕ → ℕ → ℂ) (hw : ∀ l x, ‖w l x‖ ≤ 1)
    (hfree : ∀ l x y, sameSlice P (D l) x y → w l x = w l y) :
    negligible X (fun l => ∑ x ∈ Ioc 0 (T * ⌊X l⌋₊), mixedTerm (r l) J C x * w l x) := by
  intro ε hε
  let c : ℝ := 2^K * P * 2
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [moment_grid hX hr hm hJ C hP T (div_pos hε hc),hX.eventually_gt_atTop 0]
    with l he hl
  refine (slice_bound hP he (hw l) (D l) (Nat.zero_le _) le_rfl
    (fun x _ y _ => hfree l x y)).trans ?_
  calc
    _ ≤ 2^K * (P * (2*(ε/c * X l))) := by
      gcongr
      · norm_num
      · exact hD l
    _ = c * (ε/c) * X l := by unfold c; ring
    _ = _ := by rw [mul_div_cancel₀ _ hc.ne']

end
end ShiftAffine
end

-- AffineElliott.Hyperbola
/-! # Finite divisor convolutions and rough harmonic mass -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {N : ℕ} {y : ℝ}

/-- Finite Dirichlet convolution summed on a initialSegment. -/
theorem hyperbola {E : Type*} [AddCommMonoid E] (N : ℕ) (F : ℕ → ℕ → E) :
    ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, F d (n/d) =
      ∑ d ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N/d), F d m := by
  rw [sum_sigma',sum_sigma']
  symm
  refine sum_bij (fun a _ => ⟨a.1*a.2,a.1⟩) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨hd,hm⟩ := mem_sigma.mp ha
    obtain ⟨h,_⟩ := mem_Ioc.mp hd
    obtain ⟨l,r⟩ := mem_Ioc.mp hm
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos h l, by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le h).mp r⟩,Nat.mem_divisors.mpr
        ⟨dvd_mul_right _ _,(Nat.mul_pos h l).ne'⟩⟩
  · rintro ⟨a,u⟩ ha ⟨b,v⟩ _ h
    have h₀ := (mem_Ioc.mp (mem_sigma.mp ha).1).1
    have h₁ := congrArg Sigma.fst h
    have h₂ := congrArg (fun i : Σ _ : ℕ, ℕ => i.snd) h
    change 0 < a at h₀
    change a*u = b*v at h₁
    change a = b at h₂
    subst b
    rw [Nat.eq_of_mul_eq_mul_left h₀ h₁]
  · rintro ⟨n,d⟩ hn
    obtain ⟨e,g⟩ := mem_sigma.mp hn
    obtain ⟨h,l⟩ := mem_Ioc.mp e
    have hd := Nat.pos_of_mem_divisors g
    have hdvd := (Nat.mem_divisors.mp g).1
    have he := Nat.le_of_dvd h hdvd
    refine ⟨⟨d,n/d⟩,mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hd,he.trans l⟩,
      mem_Ioc.mpr ⟨Nat.div_pos he hd,Nat.div_le_div_right l⟩⟩,?_⟩
    simp [Nat.mul_div_cancel' hdvd]
  · intro a ha
    have h := (mem_Ioc.mp (mem_sigma.mp ha).1).1
    simp only [Nat.mul_div_cancel_left _ h]

theorem harmonic_prefix (N : ℕ) : ∑ n ∈ Ioc 0 N, 1 / (n:ℝ) = harmonic N := by
  rw [show Ioc 0 N = Icc 1 N by ext n; simp; omega]
  simp [harmonic_eq_sum_Icc]

theorem large_harmonic_aux (y : ℝ) (N : ℕ) :
    (∑ d ∈ largeParts y N, 1 / (d:ℝ)) * (harmonic ⌊y⌋₊ : ℝ) ≤ harmonic (N*⌊y⌋₊) := by
  let M := N*⌊y⌋₊
  have h (d : ℕ) (hd : d ∈ largeParts y N) :
      Ioc 0 ⌊y⌋₊ ⊆ smallParts y (M/d) := by
    obtain ⟨⟨e,l⟩,_⟩ := mem_large.mp hd
    intro n hn
    obtain ⟨r,s⟩ := mem_Ioc.mp hn
    refine mem_small.mpr ⟨⟨r,(Nat.le_div_iff_mul_le e).mpr ?_⟩,smooth_of_le r ?_⟩
    · rw [mul_comm]; exact Nat.mul_le_mul l s
    · exact (Nat.le_floor_iff (Nat.floor_pos.mp (r.trans_le s) |>.trans' zero_le_one)).mp s
  have hmass := cofactor_sum y M (fun d m => 1 / ((d:ℝ)*m))
  simp only [← Nat.cast_mul,mul_comm (rough y _) (smooth y _)] at hmass
  have e : ∑ n ∈ Ioc 0 M, 1 / ((smooth y n * rough y n : ℕ):ℝ) = harmonic M :=
    (sum_congr rfl fun n hn => by rw [parts_mul y (mem_Ioc.mp hn).1]).trans (harmonic_prefix M)
  rw [e] at hmass
  rw [hmass,← harmonic_prefix,sum_mul]
  by_cases hy : 1 ≤ ⌊y⌋₊
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show largeParts y N ⊆ largeParts y M from fun d hd => mem_large.mpr
      ⟨⟨(mem_large.mp hd).1.1,(mem_large.mp hd).1.2.trans (Nat.le_mul_of_pos_right N hy)⟩,
        (mem_large.mp hd).2⟩) (fun d _ _ => by positivity))
    refine sum_le_sum fun d hd => ?_
    rw [mul_sum]
    simp only [Nat.cast_mul,one_div,mul_inv_rev,mul_comm (d:ℝ)⁻¹]
    exact sum_le_sum_of_subset_of_nonneg (h d hd) (fun _ _ _ => by positivity)
  · simp [show ⌊y⌋₊ = 0 by omega,M,largeParts]

/-- Every rough d pairs injectively with each m ≤ y. No Euler product is needed. -/
theorem large_harmonic (hy : 1 ≤ y) (hN : y ≤ N) (hl : 1 ≤ log y) :
    (∑ d ∈ largeParts y N, 1 / (d:ℝ)) * log y ≤ 3 * log N := by
  have hk : (0:ℝ) < N := zero_lt_one.trans_le (hy.trans hN)
  have hq : (0:ℝ) < ⌊y⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hy
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (log_le_harmonic_floor y (by linarith)) (by positivity)
    _ ≤ _ := large_harmonic_aux y N
    _ ≤ _ := harmonic_le_one_add_log _
    _ ≤ _ := by
      rw [Nat.cast_mul,log_mul hk.ne' hq.ne']
      linarith [log_le_log hq (Nat.floor_le (zero_le_one.trans hy)),
        log_le_log (zero_lt_one.trans_le hy) hN]

end
end ShiftAffine
end

-- AffineElliott.Prediction
/-! # A finite prediction inequality for complex data with overlapping queries -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {P : Type*} [Fintype P] [DecidableEq P]
    {ρ τ V : ℝ} {H s : ℕ}
    {A : ℕ → Finset ℕ} {B : ℕ → ℕ → Finset P} {a : ℕ → ℕ → ℂ}
    {f : P → ℂ} {S : ℕ → ℂ}

/-- Reference excess. Only the coefficients and the list of queried
positions enter the reference predictor. The letters do not enter. -/
def reference (H : ℕ) (τ : ℝ) (A : ℕ → Finset ℕ) (B : ℕ → ℕ → Finset P)
    (a : ℕ → ℕ → ℂ) (S : ℕ → ℂ) :=
  (∑ σ, inkWeight 0 (fun _ : P => 0) σ *
    trial H S (fun i => capScore τ (signRow (A i) (B i) (a i) σ))) - 1

theorem prediction_mean (ρ τ : ℝ) (f : P → ℂ) (S : ℕ → ℂ)
    (a : ℕ → ℕ → ℂ) (hB : ∀ i ∈ range H, ∀ d ∈ A i, #(B i d) = s) :
    (∑ σ, inkWeight ρ f σ * (τ * ∑ i ∈ range H, (S i * signRow (A i) (B i) (a i) σ).re)) =
    τ * ρ^s * ∑ i ∈ range H, (S i * readRow (A i) (B i) (a i) f).re := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun i hi => ?_)
  simp_rw [mul_left_comm (inkWeight ρ f _) τ]
  rw [← mul_sum,signRow_mean_re ρ f (a i) (hB i hi),mul_assoc]

theorem prediction_energy (hρ : 0 ≤ ρ) (τ : ℝ) (hf : ∀ p, ‖f p‖ ≤ 1)
    (ha : ∀ i ∈ range H, ∀ d ∈ A i, ‖a i d‖ ≤ 1)
    (hB : ∀ i ∈ range H, ∀ d ∈ A i, #(B i d) = s)
    (hd : ∀ i ∈ range H, ∀ d ∈ A i, ∀ e ∈ A i, d ≠ e → Disjoint (B i d) (B i e))
    (hV : ∀ i ∈ range H, (#(A i):ℝ) ≤ V) :
    (∑ σ, inkWeight ρ f σ * (2*τ^2 * ∑ i ∈ range H, ‖signRow (A i) (B i) (a i) σ‖^2)) ≤
    2 * τ^2 * (1+(ρ^s)^2*V) * (∑ i ∈ range H, (#(A i):ℝ)) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum (fun i hi => ?_)
  simp_rw [mul_left_comm (inkWeight ρ f _) (2*τ^2)]
  rw [← mul_sum,mul_assoc (2*τ^2)]
  exact mul_le_mul_of_nonneg_left
    (signRow_energy hρ hf (ha i hi) (hB i hi) (hd i hi) (hV i hi)) (by positivity)

/-- Finite prediction bound. Positions may repeat across rows. Within
one row the active queries must be pairwise disjoint and have length s.
This works for disk-valued observations and letters, including s = 0. -/
theorem prediction (hρ : 0 ≤ ρ) (hu : ρ ≤ 1/4) (hτ : 0 ≤ τ)
    (hf : ∀ p, ‖f p‖ ≤ 1) (hs : ∀ i ∈ range H, ‖S i‖ ≤ 1)
    (ha : ∀ i ∈ range H, ∀ d ∈ A i, ‖a i d‖ ≤ 1)
    (hB : ∀ i ∈ range H, ∀ d ∈ A i, #(B i d) = s)
    (hd : ∀ i ∈ range H, ∀ d ∈ A i, ∀ e ∈ A i, d ≠ e → Disjoint (B i d) (B i e))
    (hV : ∀ i ∈ range H, (#(A i):ℝ) ≤ V) :
    τ * ρ^s * (∑ i ∈ range H, (S i * readRow (A i) (B i) (a i) f).re) ≤
    2 * τ^2 * (1+(ρ^s)^2*V) * (∑ i ∈ range H, (#(A i):ℝ)) +
    2*ρ * (∑ p, ‖f p‖) + reference H τ A B a S := by
  let T := fun σ i => signRow (A i) (B i) (a i) σ
  have hp (σ) : 0 < trial H S (fun i => capScore τ (T σ i)) :=
    prod_pos fun i hi => capScore_pos hτ (hs i hi) _
  have h := likelihood_sum (inkWeight ρ f) (inkWeight 0 f)
    (fun σ => trial H S (fun i => capScore τ (T σ i)))
    (fun σ => τ * ∑ i ∈ range H, (S i * T σ i).re)
    (fun σ => 2 * τ^2 * ∑ i ∈ range H, ‖T σ i‖^2)
    (inkWeight_pos hρ hu hf) (inkWeight_pos le_rfl (by norm_num) hf) hp
    (inkWeight_sum ρ f) (fun σ => trial_bound H hτ hs (T σ)) (inkWeight_cost hρ hu hf)
  unfold T at h
  rw [prediction_mean ρ τ f S a hB,inkWeight_zero f,add_sub_assoc] at h
  exact h.trans (add_le_add (add_le_add (prediction_energy hρ τ hf ha hB hd hV) le_rfl) le_rfl)

end
end ShiftAffine
end

-- AffineElliott.TrialExpansion
/-! # Distinct shifts suffice to evaluate the reference product -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


/-- Coefficient in the expansion of a product of real parts. -/
def splitCoefficient (K : ℕ → ℂ) (J C : Finset ℕ) :=
  (∏ i ∈ C, conj (K i)/2) * (∏ i ∈ J \ C, K i/2)

theorem split_norm {K : ℕ → ℂ} {J C : Finset ℕ} (hc : C ⊆ J)
    (hk : ∀ i ∈ J, ‖K i‖ ≤ 1) : ‖splitCoefficient K J C‖ ≤ 1 := by
  rw [splitCoefficient,norm_mul,norm_prod,norm_prod]
  have h₁ : (∏ i ∈ C, ‖conj (K i)/2‖) ≤ 1 := by
    apply prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro i hi
    rw [norm_div,RCLike.norm_conj,Complex.norm_ofNat]
    linarith [hk i (hc hi)]
  refine (mul_le_of_le_one_left (prod_nonneg fun _ _ => norm_nonneg _) h₁).trans ?_
  apply prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro i hi
  rw [norm_div,Complex.norm_ofNat]
  linarith [hk i (mem_sdiff.mp hi).1]

theorem split_congr {K L : ℕ → ℂ} {J C : Finset ℕ} (hc : C ⊆ J)
    (he : ∀ i ∈ J, K i = L i) : splitCoefficient K J C = splitCoefficient L J C := by
  unfold splitCoefficient
  congr 1
  · exact prod_congr rfl fun i hi => by rw [he i (hc hi)]
  · exact prod_congr rfl fun i hi => by rw [he i (mem_sdiff.mp hi).1]

theorem split_product (r K : ℕ → ℂ) (J : Finset ℕ) (x : ℕ) :
    ((∏ i ∈ J, (r (x+i) * K i).re : ℝ):ℂ) =
      ∑ C ∈ J.powerset, mixedTerm r J C x * splitCoefficient K J C := by
  have he (z k : ℂ) : ((z*k).re:ℂ) = conj z * (conj k/2) + z*(k/2) := by
    rw [Complex.re_eq_add_conj,map_mul]
    ring
  simp_rw [Complex.ofReal_prod,he]
  rw [prod_add]
  apply sum_congr rfl
  intro C hC
  have hsub := mem_powerset.mp hC
  have hh : mixedTerm r J C x = (∏ i ∈ C, conj (r (x+i))) * ∏ i ∈ J \ C, r (x+i) := by
    unfold mixedTerm
    rw [← prod_sdiff hsub, mul_comm]
    congr 1
    · exact prod_congr rfl fun i hi => ite_eq_left hi
    · exact prod_congr rfl fun i hi => ite_eq_right (mem_sdiff.mp hi).2
  rw [hh,splitCoefficient,prod_mul_distrib,prod_mul_distrib]
  ring

variable {X : ℕ → ℝ} {r : ℕ → ℕ → ℂ} {P H : ℕ} {J : Finset ℕ}

theorem mixed_real_product (hX : Tendsto X atTop atTop) (hr : ∀ l n, ‖r l n‖ ≤ 1)
    (hm : PrefixMoments X r) (hJ : J.Nonempty) (hP : 0 < P)
    (T M : ℕ) (D : ℕ → Finset ℕ) (hD : ∀ l, #(D l) ≤ M)
    (K : ℕ → ℕ → ℕ → ℂ) (hk : ∀ l x, ∀ i ∈ J, ‖K l x i‖ ≤ 1)
    (hfree : ∀ l x y, sameSlice P (D l) x y → ∀ i ∈ J, K l x i = K l y i) :
    negligible X (fun l => ∑ x ∈ Ioc 0 (T * ⌊X l⌋₊),
      ∏ i ∈ J, (r l (x+i) * K l x i).re) := by
  let f := fun C l => ∑ x ∈ Ioc 0 (T * ⌊X l⌋₊),
    mixedTerm (r l) J C x * splitCoefficient (K l x) J C
  have hn : negligible X (fun l => ∑ C ∈ J.powerset, f C l) := by
    refine negligible_sum hX _ _ (fun C hC => ?_)
    exact moment_slices hX hr hm hJ C hP T M D hD
      (fun l x => splitCoefficient (K l x) J C)
      (fun l x => split_norm (mem_powerset.mp hC) (hk l x))
      (fun l x y h => split_congr (mem_powerset.mp hC) (hfree l x y h))
  intro ε hε
  filter_upwards [hn ε hε] with l hl
  rw [← Complex.norm_real,Complex.ofReal_sum]
  simp_rw [split_product]
  rwa [sum_comm]

theorem trial_excess (H : ℕ) (S K : ℕ → ℂ) :
    trial H S K - 1 =
      ∑ J ∈ (range H).powerset.erase ∅, ∏ i ∈ J, (S i * K i).re := by
  rw [trial, prod_one_add,sum_erase_eq_sub (by simp),prod_empty]

/-- In the original law, each factor reads a distinct nonnegative shift.
No claim of independence of the complex letters is needed. -/
theorem trial_average (hX : Tendsto X atTop atTop) (hr : ∀ l n, ‖r l n‖ ≤ 1)
    (hm : PrefixMoments X r) (hP : 0 < P)
    (T M : ℕ) (D : ℕ → Finset ℕ) (hD : ∀ l, #(D l) ≤ M)
    (K : ℕ → ℕ → ℕ → ℂ) (hk : ∀ l x, ∀ i ∈ range H, ‖K l x i‖ ≤ 1)
    (hfree : ∀ l x y, sameSlice P (D l) x y → ∀ i ∈ range H, K l x i = K l y i) :
    negligible X (fun l => ∑ x ∈ Ioc 0 (T * ⌊X l⌋₊),
      (trial H (fun i => r l (x+i)) (K l x) - 1)) := by
  simp_rw [trial_excess,sum_comm (s:=Ioc 0 _)]
  refine negligible_sum hX _ (fun J l => ∑ x ∈ Ioc 0 (T * ⌊X l⌋₊),
    ∏ i ∈ J, (r l (x+i) * K l x i).re) (fun J hJ => ?_)
  have hsub := mem_powerset.mp (mem_erase.mp hJ).2
  exact mixed_real_product hX hr hm (Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hJ).1) hP T M D hD K
    (fun l x i hi => hk l x i (hsub hi))
    (fun l x y he i hi => hfree l x y he i (hsub hi))

end
end ShiftAffine
end
