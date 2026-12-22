import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A016Subdirect
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A029StepDrop
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A037Raising
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A053Mellin
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A059Ladder
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A065Sieve

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Terminal.Rate
/-! # Losses at the last length -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace ArrayChowla.Terminal
open Ladder

open Real

def rate (x : ℝ) (k : ℕ) := exp ((log (R x))^k)

variable {x : ℝ} {k m : ℕ}

@[simp] theorem rate_pos (x : ℝ) (k : ℕ) : 0 < rate x k := exp_pos _

theorem rate_one (hx : 0 < R x) : rate x 1 = R x := by
  rw [rate,pow_one,exp_log hx]

theorem rate_ge_one (hx : 1 ≤ R x) (k : ℕ) : 1 ≤ rate x k :=
  Real.one_le_exp_iff.mpr (pow_nonneg (Real.log_nonneg hx) _)

theorem rate_mono (hx : 1 ≤ log (R x)) (hm : k ≤ m) :
    rate x k ≤ rate x m :=
  exp_le_exp.mpr (pow_le_pow_right₀ hx hm)

theorem tendsto_log_R : Tendsto (fun x : ℝ => log (R x)) atTop atTop :=
  Real.tendsto_log_atTop.comp Ladder.R_tendsto

theorem rate_pow {A : ℝ} (ha : A ≤ log (R x)) (hx : 0 ≤ log (R x)) (k : ℕ) :
    rate x k ^ A ≤ rate x (k+1) := by
  rw [rate, rate, ← exp_mul, exp_le_exp, pow_succ]
  exact mul_le_mul_of_nonneg_left ha (pow_nonneg hx _)

theorem rate_nat_pow {A : ℕ} (ha : (A:ℝ) ≤ log (R x))
    (hx : 0 ≤ log (R x)) (k : ℕ) :
    rate x k ^ A ≤ rate x (k+1) := by
  rw [← Real.rpow_natCast]
  exact rate_pow ha hx k

theorem rate_max_mul (hx : 2 ≤ log (R x)) (a b : ℕ) :
    rate x a * rate x b ≤ rate x (max a b + 1) := by
  have hx' : 1 ≤ log (R x) := by linarith
  have h₁ := rate_mono hx' (le_max_left a b)
  have h₂ := rate_mono hx' (le_max_right a b)
  refine (mul_le_mul h₁ h₂ (rate_pos ..).le (rate_pos ..).le).trans ?_
  rw [← sq]
  exact rate_nat_pow (by simpa using hx) (by linarith) _

theorem rate_lt_exp (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, rate x k < exp (a * R x) := by
  have ho := (isLittleO_log_rpow_rpow_atTop (k:ℝ) (by norm_num : (0:ℝ) < 1)).def
    (show 0 < a/2 by positivity)
  filter_upwards [R_tendsto.eventually ho,R_tendsto.eventually_ge_atTop 1]
    with x hx hr
  have hp : 0 < R x := by linarith
  have hl := Real.log_nonneg hr
  change ‖log (R x) ^ (k:ℝ)‖ ≤ a/2 * ‖R x ^ (1:ℝ)‖ at hx

  rw [Real.rpow_natCast,Real.rpow_one,norm_of_nonneg (by positivity),
    norm_of_nonneg hp.le] at hx
  exact exp_lt_exp.mpr (by linarith [mul_pos ha hp])

theorem rate_atTop (k : ℕ) (hk : 0 < k) :
    Tendsto (fun x => rate x k) atTop atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop hk.ne').comp tendsto_log_R)

theorem rate_comp (k m : ℕ) :
    ∀ᶠ x : ℝ in atTop, (log (rate x k) + m)^m ≤ log (rate x ((k+1)*m)) := by
  filter_upwards [tendsto_log_R.eventually_ge_atTop ((m:ℝ)+1)] with x hx
  simp only [rate,Real.log_exp,pow_mul,pow_succ]
  have hl : 1 ≤ log (R x) := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hl' : 0 ≤ log (R x) := by linarith
  exact pow_le_pow_left₀ (by positivity)
    (by nlinarith [one_le_pow₀ (n:=k) hl]) _

end ArrayChowla.Terminal
end
end

-- Chowla.Ladder.Array
/-! # Arrays with uniform local control of twisted means

The signal is fixed within each argument but may vary with the outer
scale. This filter records joint uniformity without requiring coherence
between signals at different scales. -/

noncomputable section
open Filter Finset Real
namespace ArrayChowla.Ladder

/-- The outer parameter for the array and the reference scale. -/
structure Spot where
  sig : Signal 0
  x : ℝ

/-- Test one signal at one base. Frequencies range up to any fixed power
of the base. The savings required at a fixed index are subpowers of log x. -/
structure TestsAt {rowTag : ℕ} [σ₀ : Signal rowTag] (A : ℕ) (x : ℝ) : Prop where
  acts : ∀ p : ℕ, p.Prime → log p ≤ A * R x → ∀ n, signalAt (p*n) = rot p * signalAt n
  twist : ∀ (k : ℕ), k ≤ A → ∀ q : ℕ, [NeZero q] → log q ≤ A * R x →
    ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ x^A →
    ∀ y : ℝ, 0 < y → |log y - log x| ≤ A * R x →
    ‖∑ n ∈ Ioc 0 ⌊y⌋₊, signalAt n * χ n * (n:ℂ)^((t:ℂ)*Complex.I)‖ *
      Terminal.rate x k ≤ y

/-- Uniformity in a range of log-lengths around the reference scale. -/
def Zone (A : ℕ) (d : Spot) : Prop :=
  ∀ x : ℝ, 1 < x → 0 ≤ R x → |log x - log d.x| ≤ A * R d.x → @TestsAt _ d.sig A x

/-- We take finite intersections of these conditions, so there is no
monotonicity requirement for the tests at small values of x. -/
def Budget (A : ℕ) (d : Spot) : Prop :=
  A ≤ d.x ∧ ∀ a ≤ A, Zone a d

theorem Budget.weaken {A B : ℕ} {d : Spot} (h : Budget A d) (hab : B ≤ A) :
    Budget B d := ⟨(Nat.cast_le.mpr hab).trans h.1,fun a ha => h.2 a (ha.trans hab)⟩

/-- Simultaneous limits of outer scale and quality of the twist estimates. -/
def arrays : Filter Spot where
  sets := {s | ∃ A : ℕ, ∀ d, Budget A d → d ∈ s}
  univ_sets := ⟨0,fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro s t ⟨a,ha⟩ h
    exact ⟨a,fun d hd => h (ha d hd)⟩
  inter_sets := by
    rintro s t ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨max a b,fun d hd =>
      ⟨ha d (hd.weaken (le_max_left ..)),hb d (hd.weaken (le_max_right ..))⟩⟩

theorem arrays_iff {p : Spot → Prop} :
    (∀ᶠ d in arrays, p d) ↔ ∃ A : ℕ, ∀ d, Budget A d → p d := Iff.rfl

theorem base_large : Tendsto Spot.x arrays atTop := by
  refine tendsto_atTop.2 fun b => arrays_iff.mpr ⟨⌈b⌉₊,fun d hd => ?_⟩
  exact (Nat.le_ceil b).trans hd.1

theorem zone_eventually (A : ℕ) : ∀ᶠ d in arrays, Zone A d :=
  arrays_iff.mpr ⟨A,fun _ hd => hd.2 A le_rfl⟩

theorem tests_eventually (A : ℕ) : ∀ᶠ d in arrays, @TestsAt _ d.sig A d.x := by
  filter_upwards [zone_eventually A,base_large.eventually (eventually_gt_atTop 1),
    (R_tendsto.comp base_large).eventually_ge_atTop 0] with d h hx hr
  exact h _ hx hr (by rw [sub_self, abs_zero]; exact mul_nonneg (Nat.cast_nonneg _) hr)

/-- Extending any uniform conclusion to nearby bases for the *same* signal. -/
theorem shift_arrays_range {p : Spot → Prop} (hp : ∀ᶠ d in arrays, p d) (B : ℝ)
    {C : ℝ} (hC : 0 < C) :
    ∀ᶠ d in arrays, ∀ x : ℝ, d.x/C ≤ x → R x ≤ 2 * R d.x →
      |log x - log d.x| ≤ B * R d.x → p ⟨d.sig,x⟩ := by
  obtain ⟨A,hA⟩ := arrays_iff.mp hp
  let K := 2*A + ⌈B⌉₊
  filter_upwards [base_large.eventually (eventually_ge_atTop ((A:ℝ)*C)),
      (R_tendsto.comp base_large).eventually_ge_atTop 0, zone_eventually K] with d hl hr hz
  have hr : 0 ≤ R d.x := hr
  let _ : Signal 0 := d.sig
  intro x hx hx' hnearBase
  refine hA _ ⟨le_of_mul_le_mul_right (hl.trans ((div_le_iff₀ hC).mp hx)) hC,?_⟩
  intro a ha y hy hy' hs
  have h1 : (a:ℝ) ≤ K := by exact_mod_cast (show a ≤ K by unfold K; omega)
  have h2 : 2*(a:ℝ)+B ≤ K := by
    unfold K
    push_cast
    linarith [Nat.le_ceil B, (Nat.cast_le (α := ℝ)).mpr ha]
  change |log y - log x| ≤ (a:ℝ) * R x at hs
  have he : |log y - log d.x| ≤ K * R d.x := by
    refine (abs_sub_le _ (log x) _).trans ?_
    linarith [mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg (α := ℝ) a),
      mul_le_mul_of_nonneg_right h2 hr]
  have htest := hz y hy hy' he
  change TestsAt a y
  have h3 := mul_le_mul_of_nonneg_right h1 hy'
  refine ⟨fun p hpri hlog => htest.acts p hpri (hlog.trans h3),?_⟩
  intro k hk q hq hlog χ t ht v hv hnear
  exact htest.twist k (hk.trans (by exact_mod_cast h1)) q (hlog.trans h3) χ t
    (ht.trans (pow_le_pow_right₀ hy.le (by exact_mod_cast h1))) v hv (hnear.trans h3)

/-- The lower bound used in the dyadic covering at the last level. -/
theorem shift_arrays {p : Spot → Prop} (hp : ∀ᶠ d in arrays, p d) (B : ℝ) :
    ∀ᶠ d in arrays, ∀ x : ℝ, d.x/8 ≤ x → R x ≤ 2 * R d.x →
      |log x - log d.x| ≤ B * R d.x → p ⟨d.sig,x⟩ :=
  shift_arrays_range hp B (by norm_num)

end ArrayChowla.Ladder
end

-- Chowla.Ladder.Marked
/-! # Terminal ranges including the squared logarithmic length exponent

Only one dyadic interval of starts, a fixed number J of ordered
prime factors and a saving of one factor of log log x are required.
-/

noncomputable section
noncomputable section
open Filter

namespace ArrayChowla.Ladder
open Levels Levels.Harmonic Levels.Band

structure TerminalWindow (x : ℝ) (P Q h : ℕ) (S : Finset ℕ)
    (a B₀ B C₁ : ℝ) : Prop where
  large : 1 < x
  scale : 1 ≤ R x
  posP : 2 ≤ P
  posQ : 2 ≤ Q
  lowerP : a * R x ≤ Real.log P
  upperP : Real.log P ≤ 2 * R x
  lowerQ : B₀ * R x ≤ Real.log Q
  upperQ : Real.log Q ≤ B * R x
  length : Q^20 ≤ h
  upper : Real.log h ≤ C₁ * (R x)^2
  primes : S ⊆ Law.primes P
  massP : 1/(R x)^5 ≤ mass S
  massQ : 1/(R x)^5 ≤ mass (Law.primes Q)

/-- A single local estimate on the starts in [x,2x). -/
def OnDyadic (W : Waves) (f : Word) (x : ℝ) (h : ℕ) : Prop :=
  ∃ M : ℕ → ℝ, (∀ u ∈ points x (2*x), 0 ≤ M u) ∧
    (∀ u ∈ points x (2*x), Sliding.Envelope W f u h (M u)) ∧
    ∑ u ∈ points x (2*x), M u ≤ x * h * (1/R x)

/-- The upper exponent for the length may depend on J. -/
def Marked (W : Waves) : Prop :=
  ∃ B₀ : ℝ, 2 ≤ B₀ ∧ ∀ a B : ℝ, 0 < a → B₀ ≤ B →
    ∀ᶠ J : ℕ in atTop, ∀ C₁ : ℝ, 0 < C₁ →
      ∀ᶠ d in arrays, ∀ (P Q h : ℕ) (S : Finset ℕ),
        TerminalWindow d.x P Q h S a B₀ B C₁ →
        OnDyadic W (fun n => (@F _ d.sig S (mark (Law.primes Q)) J n : ℂ)) d.x h

end ArrayChowla.Ladder
end
end

-- Chowla.Terminal.Test
/-! # Local tests in the terminal estimate -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace ArrayChowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph


/-- A class of uncut scalar sequences on the integers. -/
abbrev Family := Set (ℤ → ℂ)

/-- A test chosen separately for one interval of starts, including
the phase and complex conjugation from the harmonic pairing. -/
structure Test (T : Family) (h u : ℕ) (f : Word) : Prop where
  support : MarkedGraph.Supported u h f
  unit : UnitTest f
  shape : f = 0 ∨ ∃ w ∈ T, ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ I : Set ℤ, I.OrdConnected ∧
    ∀ n : ℕ, f n = if (n:ℤ) ∈ I then c * conj (w n) else 0

variable {T : Family} {S U : Finset ℕ} {h u j X : ℕ} {A : Wave.Source}

theorem Test.zero (T : Family) (h u : ℕ) : Test T h u 0 :=
  ⟨fun n hn => (hn rfl).elim,fun _ => by simp,Or.inl rfl⟩

variable {rowTag : ℕ} [σ₀ : Signal rowTag]

def tests (T : Family) (S U : Finset ℕ) (j h u : ℕ) : Set ℝ :=
  {x | ∃ f : Word, Test T h u f ∧ ‖score S U j h u f‖ = x}

def bound (T : Family) (S U : Finset ℕ) (j h u : ℕ) : ℝ :=
  sSup (tests T S U j h u)

theorem zero_mem (T : Family) (S U : Finset ℕ) (j h u : ℕ) :
    0 ∈ tests T S U j h u := ⟨0, Test.zero .., by simp [score]⟩


theorem upper (T : Family) (S U : Finset ℕ) (j h u : ℕ) :
    BddAbove (tests T S U j h u) := by
  refine ⟨∑ n ∈ Ico u (u+h), ‖(Band.F S (Band.mark U) j n:ℂ)‖,?_⟩
  rintro x ⟨f,hf,rfl⟩
  unfold score
  exact (norm_sum_le _ _).trans (sum_le_sum fun n _ => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hf.unit n))

theorem bound_nonneg (T : Family) (S U : Finset ℕ) (j h u : ℕ) :
    0 ≤ bound T S U j h u := le_csSup (upper ..) (zero_mem ..)

theorem Test.le {f : Word} (hf : Test T h u f) (S U : Finset ℕ) (j : ℕ) :
    ‖score S U j h u f‖ ≤ bound T S U j h u :=
  le_csSup (upper ..) ⟨f,hf,rfl⟩

theorem Test.of_atom (A : Wave.Source) {a : Word} (ha : a ∈ A.system.atoms)
    {l r : ℕ} (hl : u ≤ l+1) (hr : r < u+h) :
    Test A.tests h u (fun n => conj (cut l r a n)) := by
  refine ⟨?_,?_,?_⟩
  · intro n hn
    simp [cut] at hn
    omega
  · intro n
    rw [Complex.norm_conj]
    exact A.system.bound (A.system.restrict l r ha) n

  · obtain ⟨b,⟨w,hw,c,hc,I,hI,he⟩,rfl⟩ := ha
    refine Or.inr ⟨w,hw,conj c, by simpa using hc,Set.Ioc (l:ℤ) r ∩ I,
      Set.ordConnected_Ioc.inter hI, fun n => ?_⟩
    dsimp only [cut]
    rw [he,Set.mem_inter_iff,Set.mem_Ioc]
    simp only [Int.ofNat_lt,Int.ofNat_le]
    split_ifs <;> simp_all

theorem envelope (A : Wave.Source) (h u j : ℕ) (S U : Finset ℕ) :
    Sliding.Envelope A.system (fun n => (Band.F S (Band.mark U) j n : ℂ))
      u h (bound A.tests S U j h u) := by
  intro a ha l r hl hr
  have ht := (Test.of_atom A ha hl hr).le S U j
  refine le_trans (le_of_eq ?_) ht
  congr 1
  unfold corr score
  rw [← sum_subset (s₁ := Ioc l r) (s₂ := Ico u (u+h)) (by
    intro n hn
    rw [mem_Ioc] at hn
    rw [mem_Ico]
    omega) (fun n _ hn => by simp [cut,show ¬(l < n ∧ n ≤ r) from mt mem_Ioc.mpr hn])]
  exact sum_congr rfl fun n hn => by simp [cut,mem_Ioc.mp hn]


theorem sum_bound (s : Finset ℕ) {M : ℝ}
    (hm : ∀ f : ℕ → Word, (∀ u ∈ s, Test T h u (f u)) →
      ∑ u ∈ s, ‖score S U j h u (f u)‖ ≤ M) :
    ∑ u ∈ s, bound T S U j h u ≤ M := by
  induction s using Finset.induction_on generalizing M with
  | empty => simpa using hm 0 (by simp)
  | @insert i s hi ih =>
    rw [sum_insert hi, ← le_sub_iff_add_le]
    refine csSup_le ⟨0,zero_mem ..⟩ ?_
    rintro x ⟨g,hg,rfl⟩
    rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
    apply ih
    intro f hf
    have hz := hm (Function.update f i g) (by
      intro v hv
      rcases mem_insert.mp hv with rfl|h
      · simpa using hg
      · simpa only [Function.update_of_ne (show v ≠ i from by rintro rfl; exact hi h)]
          using hf v h)
    rw [sum_insert hi,Function.update_self] at hz
    rw [le_sub_iff_add_le,add_comm]
    exact le_trans (le_of_eq (congrArg (_ + ·) (sum_congr rfl fun v hv => by
      rw [Function.update_of_ne (show v ≠ i from by rintro rfl; exact hi hv)]))) hz

end ArrayChowla.Terminal
end
end

-- Chowla.Terminal.Reduction
/-! # From a fixed model to the terminal estimate -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace ArrayChowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph


variable {ι : Type*} [Fintype ι] {S U : Finset ℕ} {j h u P Q X : ℕ}
  {T : Family} {x a b B C : ℝ} {A : Wave.Source}

/-- A roster of models suffices if every nonzero basic wave belongs to a model.
The number of models may depend on the inverse threshold. -/
def Covers (T : Family) (V : ι → Family) : Prop := ∀ w ∈ T, w = 0 ∨ ∃ i, w ∈ V i

section
variable {rowTag : ℕ} [σ₀ : Signal rowTag]

theorem split_models {V : ι → Family} (hc : Covers T V) :
    bound T S U j h u ≤ ∑ i, bound (V i) S U j h u := by
  refine csSup_le ⟨0,zero_mem ..⟩ ?_
  rintro x ⟨f,hf,rfl⟩
  have hn (i : ι) (_ : i ∈ (univ:Finset ι)) := bound_nonneg (V i) S U j h u
  have hz (hf₀ : f = 0) : ‖score S U j h u f‖ ≤ ∑ i, bound (V i) S U j h u := by
    subst f
    simpa [score] using sum_nonneg hn
  rcases hf.shape with h|⟨w,hw,c,hu,I,hI,hf'⟩
  · exact hz h
  rcases hc w hw with rfl|⟨i,hi⟩
  · apply hz
    funext n
    simp [hf']
  have hi' : Test (V i) h u f := ⟨hf.support,hf.unit,Or.inr ⟨w,hi,c,hu,I,hI,hf'⟩⟩
  exact (hi'.le S U j).trans (single_le_sum hn (mem_univ i))


def LocalSum (T : Family) (S U : Finset ℕ) (j h X : ℕ) (η : ℝ) : Prop :=
  ∀ f : ℕ → Word, (∀ u ∈ Ico X (2*X), Test T h u (f u)) →
    ∑ u ∈ Ico X (2*X), ‖score S U j h u (f u)‖ ≤ η*X*h

theorem combine {V : ι → Family} (hc : Covers A.tests V)
    (hx : 1 < x) (hr : 1 ≤ R x) (hi : 2*(Fintype.card ι:ℝ) ≤ R x)
    (hV : ∀ i, LocalSum (V i) S U j h ⌈x⌉₊ (1/(R x)^2)) :
    OnDyadic A.system (fun n => (Band.F S (Band.mark U) j n:ℂ)) x h := by
  refine ⟨bound A.tests S U j h,fun u _ => bound_nonneg ..,
    fun u _ => envelope A h u j S U,?_⟩
  let X := ⌈x⌉₊
  have hsub : points x (2*x) ⊆ Ico X (2*X) :=
    Ico_subset_Ico le_rfl (Nat.ceil_le.mpr (by
      push_cast
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil x) (by norm_num)))

  have h₀ : (X:ℝ) ≤ 2*x := by
    unfold X
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => bound_nonneg ..)).trans ?_
  refine (sum_le_sum (fun _ _ => split_models hc)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (fun i _ => sum_bound _ (hV i))).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  have hx' : 0 < x := by linarith
  have hr' : 0 < R x := by linarith
  calc
    _ ≤ (R x/2)*((1/(R x)^2)*(2*x)*h) := by
      gcongr
      linarith
    _ = _ := by field_simp


end

/-- Fixed parameters can be chosen in advance of the number of prime slots.
The length range may be chosen afterwards. -/
def ModelEstimate (T : Family) (b : ℝ) : Prop :=
  ∀ a B : ℝ, 0 < a → b ≤ B →
    ∀ᶠ j : ℕ in atTop, ∀ C : ℝ, 0 < C →
      ∀ᶠ d in arrays, ∀ P Q h : ℕ, ∀ S : Finset ℕ,
        TerminalWindow d.x P Q h S a b B C →
        @LocalSum _ d.sig T S (primes Q) j h ⌈d.x⌉₊ (1/(R d.x)^2)

theorem marked {V : ι → Family} (hc : Covers A.tests V) (hb : 2 ≤ b)
    (hV : ∀ i, ModelEstimate (V i) b) : Ladder.Marked A.system := by
  refine ⟨b,hb,fun a B ha hB => ?_⟩
  have hj := (eventually_all (ι:=ι)).mpr (fun i => hV i a B ha hB)
  filter_upwards [hj] with j hj
  intro C hC
  have hx := (eventually_all (ι:=ι)).mpr (fun i => hj i C hC)
  filter_upwards [hx, (Ladder.R_tendsto.comp base_large).eventually_ge_atTop (2*(Fintype.card ι:ℝ))]
    with x hx hr
  let _ : Signal 0 := x.sig
  intro P Q h S hs
  exact combine hc hs.large hs.scale hr (fun i => hx i P Q h S hs)

end ArrayChowla.Terminal
end
end

-- Chowla.Terminal.Locations
/-! # Selection of many disjoint intervals with large correlation -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace ArrayChowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph


/-- Data held fixed through the descent in dimension. -/
structure Scene where
  sig : Signal 0
  x : ℝ
  P : ℕ
  Q : ℕ
  h : ℕ
  S : Finset ℕ
  j : ℕ

namespace Scene

variable (D : Scene)

def X := ⌈D.x⌉₊
def U := primes D.Q
def Y := MarkedGraph.height D.X D.h
def sizeAt (u : ℕ) (f : Word) := ‖@score _ D.sig D.S D.U D.j D.h u f‖
def massAt (u : ℕ) := blockMass D.S D.U D.j D.h u

def Window (a b B C : ℝ) : Prop :=
  TerminalWindow D.x D.P D.Q D.h D.S a b B C

def MassError (ε : ℝ) : Prop :=
  (∑ u ∈ Ico D.X (2*D.X), |D.massAt u - D.h|) ≤ ε * D.X * D.h / 8

/-- A large individual block. Both thresholds are explicit. -/
structure Large (T : ℝ) (u : ℕ) (f : Word) : Prop where
  support : MarkedGraph.Supported u D.h f
  bounded : UnitTest f
  mass : D.massAt u ≤ 2*D.h
  corr : (D.h:ℝ) ≤ T * D.sizeAt u f

/-- The same test model works on all retained blocks. The polynomial
and observable parameters may depend on the block. -/
structure Many (T : ℝ) (M : ℕ → Word → Prop) : Prop where
  one : 1 ≤ T
  data : ∃ V : Finset ℕ, Blocks D.X D.h (fun x : V => x.val) ∧
    D.Y ≤ T * V.card ∧ ∀ u ∈ V, ∃ f, M u f ∧ D.Large T u f


variable {D : Scene} {M M' : ℕ → Word → Prop} {T T' : ℝ} {V : Finset ℕ}
  {f : Word} {u : ℕ} {A : Family}

theorem size_nonneg (D : Scene) (u : ℕ) (f : Word) : 0 ≤ D.sizeAt u f := norm_nonneg _

theorem Large.mono (h : D.Large T u f) (ht : T ≤ T') : D.Large T' u f :=
  {h with corr := h.corr.trans (mul_le_mul_of_nonneg_right ht (size_nonneg ..))}

theorem Many.transfer (h : D.Many T M) (ht : T ≤ T')
    (hf : ∀ u f, D.Large T u f → M u f → ∃ g, M' u g ∧ D.Large T' u g) :
    D.Many T' M' := by
  obtain ⟨V,hV,hd,hg⟩ := h.data
  refine ⟨h.one.trans ht,V,hV,hd.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)),
    fun u hu => ?_⟩
  obtain ⟨f,hm,hl⟩ := hg u hu
  exact hf u f hl hm

theorem many_of_large (hh : 0 < D.h) (hr : 1 ≤ R D.x)
    (he : D.MassError (1/(R D.x)^2))
    (hf : ¬ @LocalSum _ D.sig A D.S D.U D.j D.h D.X (1/(R D.x)^2)) :
    D.Many (4*(R D.x)^2) (Test A D.h) := by
  let _ : Signal 0 := D.sig
  unfold LocalSum at hf
  push Not at hf
  obtain ⟨f,hf,hb⟩ := hf
  have hr' : 0 < R D.x := by linarith

  obtain ⟨V,hV,hd,hv,hg⟩ := select_blocks hh (by positivity)
    (fun u hu => (hf u hu).unit) hb.le he
  refine ⟨by nlinarith,V,hv,?_,fun u hu => ?_⟩
  · change (1/(R D.x)^2/4) * D.Y ≤ (V.card:ℝ) at hd
    field_simp at hd
    linarith
  · obtain ⟨h₁,h₂⟩ := hg u hu
    refine ⟨f u,hf u (hV hu),(hf u (hV hu)).support,(hf u (hV hu)).unit,h₂,?_⟩
    change 1/(R D.x)^2/4 * D.h ≤ D.sizeAt u (f u) at h₁
    field_simp at h₁
    linarith
end Scene
end ArrayChowla.Terminal
end
end

-- Chowla.Terminal.Limits
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # Uniform parameters for the marked estimate -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace ArrayChowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph


open Real

/-- The dyadic scale tends to infinity with fixed prime exponents and
a fixed number of slots. All other parameters are uniform. -/
def scenes (a b B C : ℝ) (j : ℕ) : Filter Scene :=
  comap (fun D : Scene => (⟨D.sig,D.x⟩ : Spot)) arrays ⊓ 𝓟 {D | D.Window a b B C ∧ D.j = j}

variable {a b B C : ℝ} {j : ℕ}

theorem along_iff {p : Scene → Prop} :
    (∀ᶠ D in scenes a b B C j, p D) ↔
      ∀ᶠ d in arrays, ∀ P Q h S, TerminalWindow d.x P Q h S a b B C →
        p ⟨d.sig,d.x,P,Q,h,S,j⟩ := by
  rw [scenes, eventually_inf_principal, eventually_comap]
  constructor
  · intro h
    filter_upwards [h] with x hx
    intro P Q H S h'
    exact hx ⟨x.sig,x.x,P,Q,H,S,j⟩ rfl ⟨h',rfl⟩
  intro h
  filter_upwards [h] with x hx
  rintro ⟨s,y,P,Q,H,S,i⟩ he ⟨hw,hj⟩
  change (⟨s,y⟩ : Spot) = x at he
  change i = j at hj
  subst x i
  exact hx P Q H S hw

theorem window : ∀ᶠ D in scenes a b B C j, D.Window a b B C ∧ D.j = j :=
  along_iff.mpr (Eventually.of_forall fun _ _ _ _ _ h => ⟨h,rfl⟩)

theorem large_spot :
    Tendsto (fun D => (⟨D.sig,D.x⟩ : Spot)) (scenes a b B C j) arrays :=
  tendsto_comap.mono_left inf_le_left

theorem large_x : Tendsto Scene.x (scenes a b B C j) atTop :=
  base_large.comp large_spot

theorem rad_tendsto : Tendsto (fun D => R D.x) (scenes a b B C j) atTop :=
  Ladder.R_tendsto.comp large_x

theorem log_rad_tendsto : Tendsto (fun D => log (R D.x)) (scenes a b B C j) atTop :=
  tendsto_log_R.comp large_x

theorem rate_tendsto {k : ℕ} (hk : 0 < k) :
    Tendsto (fun D => rate D.x k) (scenes a b B C j) atTop :=
  (rate_atTop k hk).comp large_x

theorem X_tendsto : Tendsto (fun D => (D.X:ℝ)) (scenes a b B C j) atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_ceil _) large_x

theorem lower_exp :
    ∀ᶠ D in scenes a b B C j, exp (a*R D.x) ≤ D.P := by
  filter_upwards [window] with D hw
  have h := hw.1
  exact (Real.exp_le_exp.mpr h.lowerP).trans_eq
    (Real.exp_log (by exact_mod_cast (show 0 < D.P by linarith [h.posP])))

theorem rate_lt_P (ha : 0 < a) (k : ℕ) :
    ∀ᶠ D in scenes a b B C j, rate D.x k < D.P := by
  filter_upwards [large_x.eventually (rate_lt_exp k ha), lower_exp (a:=a)] with D h h'
  exact h.trans_le h'

/-- A second loss parameter. The default is the one used by the original
descent. The bound on every fixed power admits a diagonal argument. -/
class Pace where
  size : ℝ → ℝ
  major : ∀ x, log (R x) ≤ size x
  slow : ∀ n : ℕ, ∀ᶠ x in atTop, size x ^ n < R x

instance (priority := low) basePace : Pace where
  size x := log (R x)
  major _ := le_rfl
  slow n := by
    filter_upwards [rate_lt_exp n (by norm_num : (0:ℝ) < 1)] with x hx
    simpa using exp_lt_exp.mp hx

section


def tempo (x : ℝ) := Pace.size x

theorem tempo_large : Tendsto tempo atTop atTop :=
  tendsto_atTop_mono (fun x => Pace.major x) tendsto_log_R

def boost (x : ℝ) (k : ℕ) := exp ((tempo x)^k)

variable {x : ℝ} {k m : ℕ}

@[simp] theorem boost_pos (x : ℝ) (k : ℕ) : 0 < boost x k := exp_pos _

theorem boost_first (hx : 0 < R x) : R x ≤ boost x 1 := by
  rw [boost,pow_one]
  exact (log_le_iff_le_exp hx).mp (Pace.major x)

theorem boost_ge_one (hx : 1 ≤ R x) (k : ℕ) : 1 ≤ boost x k :=
  Real.one_le_exp_iff.mpr (pow_nonneg ((Real.log_nonneg hx).trans (Pace.major x)) _)

theorem boost_mono (hx : 1 ≤ tempo x) (hm : k ≤ m) :
    boost x k ≤ boost x m :=
  exp_le_exp.mpr (pow_le_pow_right₀ hx hm)

theorem boost_pow {A : ℝ} (ha : A ≤ tempo x) (hx : 0 ≤ tempo x) (k : ℕ) :
    boost x k ^ A ≤ boost x (k+1) := by
  rw [boost, boost, ← exp_mul, exp_le_exp, pow_succ]
  exact mul_le_mul_of_nonneg_left ha (pow_nonneg hx _)


theorem boost_nat_pow {A : ℕ} (ha : (A:ℝ) ≤ tempo x)
    (hx : 0 ≤ tempo x) (k : ℕ) :
    boost x k ^ A ≤ boost x (k+1) := by
  rw [← Real.rpow_natCast]
  exact boost_pow ha hx k

theorem boost_max_mul (hx : 2 ≤ tempo x) (a b : ℕ) :
    boost x a * boost x b ≤ boost x (max a b + 1) := by
  have hx' : 1 ≤ tempo x := by linarith
  have h₁ := boost_mono hx' (le_max_left a b)
  have h₂ := boost_mono hx' (le_max_right a b)
  refine (mul_le_mul h₁ h₂ (boost_pos ..).le (boost_pos ..).le).trans ?_
  rw [← sq]
  exact boost_nat_pow (by simpa using hx) (by linarith) _

theorem boost_lt_exp (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, boost x k < exp (a*R x) := by
  filter_upwards [Pace.slow (k+1), tempo_large.eventually_ge_atTop (1/a)] with x hx ht
  change tempo x ^ (k+1) < R x at hx
  have h₀ := (by positivity : 0 < 1/a).trans_le ht
  rw [div_le_iff₀ ha] at ht
  apply exp_lt_exp.mpr
  rw [pow_succ] at hx
  linarith only [mul_lt_mul_of_pos_left hx ha,
    mul_le_mul_of_nonneg_left ht (pow_nonneg h₀.le k)]

theorem boost_atTop (k : ℕ) (hk : 0 < k) :
    Tendsto (fun x => boost x k) atTop atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop hk.ne').comp tempo_large)

theorem boost_comp (k m : ℕ) :
    ∀ᶠ x : ℝ in atTop, (log (boost x k) + m)^m ≤ log (boost x ((k+1)*m)) := by
  filter_upwards [tempo_large.eventually_ge_atTop ((m:ℝ)+1)] with x hx
  simp only [boost,Real.log_exp,pow_mul,pow_succ]
  have hl : 1 ≤ tempo x := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hl' : 0 ≤ tempo x := by linarith
  exact pow_le_pow_left₀ (by positivity)
    (by nlinarith [one_le_pow₀ (n:=k) hl]) _

theorem tempo_tendsto : Tendsto (fun D => tempo D.x) (scenes a b B C j) atTop :=
  tempo_large.comp large_x

theorem boost_tendsto {k : ℕ} (hk : 0 < k) :
    Tendsto (fun D => boost D.x k) (scenes a b B C j) atTop :=
  (boost_atTop k hk).comp large_x

theorem boost_lt_P (ha : 0 < a) (k : ℕ) :
    ∀ᶠ D in scenes a b B C j, boost D.x k < D.P := by
  filter_upwards [large_x.eventually (boost_lt_exp k ha), lower_exp] with D h h'
  exact h.trans_le h'

end

end ArrayChowla.Terminal
end
end

-- Chowla.Terminal.Partition
/-! # Passing to a common bounded parameter on many blocks -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace ArrayChowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

namespace Scene

variable {D : Scene} {T U : ℝ} {M N : ℕ → Word → Prop} {ι : Type*}

theorem Many.mono (h : D.Many T M) (ht : T ≤ U) : D.Many U M :=
  h.transfer ht (fun _ f hl hf => ⟨f,hf,hl.mono ht⟩)

theorem Many.map (h : D.Many T M)
    (hf : ∀ u f, D.Large T u f → M u f → N u f) : D.Many T N :=
  h.transfer le_rfl (fun u f hl hm => ⟨f,hf u f hl hm,hl⟩)

theorem Blocks_subset {V W : Finset ℕ} (h : Blocks D.X D.h (fun v : V => v.val))
    (hs : W ⊆ V) : Blocks D.X D.h (fun w : W => w.val) where
  extent w := h.extent ⟨w.val,hs w.property⟩
  sep w z hn := h.sep ⟨w.val,hs w.property⟩ ⟨z.val,hs z.property⟩
    (fun h => hn (Subtype.ext (congrArg (fun v : V => v.val) h)))

theorem y_pos {a b B C : ℝ} (h : D.Window a b B C) : 0 < D.Y := by
  have hx : 0 < D.x := zero_lt_one.trans h.large
  have hX : 0 < D.X := Nat.ceil_pos.mpr hx
  have hh : 0 < D.h := (pow_pos (by linarith [h.posQ]) _).trans_le h.length
  unfold Y MarkedGraph.height position
  positivity

/-- The same rational relation or vertical frequency may be retained
on a positive proportion of the original separated blocks. -/
theorem Many.partition (h : D.Many T M) (hy : 0 < D.Y)
    {A : Finset ι} {F : ι → ℕ → Word → Prop}
    (hT : T ≤ U) (hA : T * A.card ≤ U)
    (step : ∀ u, D.X ≤ u → u < 2*D.X → ∀ f, D.Large T u f → M u f →
      ∃ i ∈ A, ∃ g, F i u g ∧ D.Large U u g) :
    ∃ i ∈ A, D.Many U (F i) := by
  obtain ⟨V,hV,hc,hg⟩ := h.data
  have ht := zero_lt_one.trans_le h.one
  have hu := ht.trans_le hT
  have hv : V.Nonempty := by
    by_contra hv
    rw [not_nonempty_iff_eq_empty.mp hv,card_empty,Nat.cast_zero,mul_zero] at hc
    exact hy.not_ge hc
  have hs : ∀ u ∈ V, ∃ i ∈ A, ∃ g, F i u g ∧ D.Large U u g := by
    intro u hu
    obtain ⟨f,hm,hl⟩ := hg u hu
    exact step u (hV.extent ⟨u,hu⟩).1 (hV.extent ⟨u,hu⟩).2 f hl hm
  obtain ⟨u,hu'⟩ := hv
  obtain ⟨i,hi,_⟩ := hs u hu'
  let _ : Nonempty ι := ⟨i⟩
  choose! p hp hw using hs
  have hi' : A.card • (D.Y/U) ≤ (V.card:ℝ) := by
    rw [nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hu]
    calc
      _ ≤ (A.card:ℝ)*(T*V.card) := by gcongr
      _ = (V.card:ℝ)*(T*A.card) := by ring
      _ ≤ _ := by gcongr
  obtain ⟨r,hr,hr'⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hp ⟨i,hi⟩ hi'
  refine ⟨r,hr,h.one.trans hT,V.filter (fun u => p u = r),
    Blocks_subset hV (filter_subset _ _),?_,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hu).mp hr'
  · intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    rw [← he]
    exact hw v hv
end Scene
end ArrayChowla.Terminal
end
end

-- Chowla.Terminal.Native
/-! # Polynomial orbit tests with a periodic multiplier -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace ArrayChowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

open OAI.Erdos3 Real Direct
open scoped TensorProduct

variable {s d : ℕ} {G : Geometry s d} {h u : ℕ} {p p' : ℝ} {f : Word}

abbrev Nil (G : Geometry s d) := G.model.Niltest (fun _ : Unit => 1)

/-- A bounded periodic multiple of an orbit, restricted to a
subinterval of the block. The complexity parameter is logarithmic. -/
structure Native (G : Geometry s d) (h : ℕ) (p : ℝ) (u : ℕ) (f : Word)
    (T : Nil G) : Prop where
  complexity : T.ComplexityLE p
  norm : T.normBound ≤ 1
  data : ∃ l r m : ℕ, u ≤ l ∧ l ≤ r ∧ r ≤ u+h ∧ 0 < m ∧ (m:ℝ) ≤ exp p ∧
    ∃ ψ : Word, Function.Periodic ψ m ∧ (∀ n, ‖ψ n‖ ≤ 1) ∧
      ∀ n, f n = if n ∈ Ico l r then ψ n * T.eval (fun _ => n) else 0

def NativeTest (G : Geometry s d) (h : ℕ) (p : ℝ) (u : ℕ) (f : Word) : Prop :=
  ∃ T : Nil G, Native G h p u f T

variable {T : Nil G}

theorem Native.mono (hf : Native G h p u f T) (hp : p ≤ p') :
    Native G h p' u f T := by
  obtain ⟨l,r,m,hl,hr,ht,hm,hb,hw⟩ := hf.data
  exact ⟨hf.complexity.mono hp,hf.norm,l,r,m,hl,hr,ht,hm,hb.trans (exp_le_exp.mpr hp),hw⟩
end ArrayChowla.Terminal
end
end

-- Chowla.Terminal.Descent
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # Descent in dimension with variable degree and complexity -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace ArrayChowla.Terminal

open Levels Levels.Harmonic Ladder Law MarkedGraph


open OAI.Erdos3 Real Direct
open scoped TensorProduct


variable {s d : ℕ} {G : Geometry s d} {h u : ℕ} {p q : ℝ} {f : Word} {D : Scene}

/-- A single common geometry, with potentially different orbits, periods,
cutoffs and observables at different vertices. -/
def Bad (D : Scene) (G : Geometry s d) (k : ℕ) : Prop :=
  D.Many (boost D.x k) (NativeTest G D.h (log (boost D.x k)))

variable {k l S K : ℕ} {a b B C : ℝ} {j : ℕ}

theorem Bad.mono (h : Bad D G k) (hx : 1 ≤ tempo D.x) (hk : k ≤ l) :
    Bad D G l := by
  have hr := boost_mono hx hk
  refine Scene.Many.transfer h hr ?_
  rintro u f hl ⟨T,hT⟩
  exact ⟨f,⟨T,hT.mono (log_le_log (boost_pos ..) hr)⟩,hl.mono hr⟩

/-- Each possible new dimension is smaller. The degree and the
exponent of the loss range over a fixed finite set. -/
def Drop (D : Scene) (d S K : ℕ) : Prop :=
  ∃ (s' d' : ℕ), s' ≤ S ∧ d' < d ∧ ∃ G' : Geometry s' d', Bad D G' K

theorem Drop.mono (h : Drop D d S K) {S' K' : ℕ}
    (hx : 1 ≤ tempo D.x) (hs : S ≤ S') (hk : K ≤ K') :
    Drop D d S' K' := by
  obtain ⟨s',d',h₁,h₂,G',hG⟩ := h
  exact ⟨s',d',h₁.trans hs,h₂,G',hG.mono hx hk⟩

def Descent (f : Filter Scene) : Prop :=
  ∀ s d k : ℕ, 1 ≤ k → ∃ S K : ℕ, 1 ≤ K ∧
    ∀ᶠ D in f, ∀ G : Geometry s d, Bad D G k → Drop D d S K


theorem Descent.exclude {f : Filter Scene} (h : Descent f)
    (s d k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ D in f, ∀ G : Geometry s d, ¬ Bad D G k := by
  induction d using Nat.strong_induction_on generalizing s k with
  | ind d ih =>
    obtain ⟨S,K,hK,he⟩ := h s d k hk
    have hall : ∀ᶠ D in f, ∀ e ∈ range d, ∀ t ∈ range (S+1),
        ∀ G : Geometry t e, ¬ Bad D G K := by
      refine (eventually_all_finset _).mpr fun e he =>
        (eventually_all_finset _).mpr fun t _ => ?_
      exact ih e (mem_range.mp he) t K hK
    filter_upwards [hall,he] with D hsmall hstep
    intro G hG
    obtain ⟨t,e,ht,he,G',hG'⟩ := hstep G hG
    exact hsmall e (mem_range.mpr he) t (mem_range.mpr (by omega)) G' hG'

end ArrayChowla.Terminal
end
end

-- Chowla.Terminal.Initial
/-! # From a selected wave to a single bounded polynomial test -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace ArrayChowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

open OAI.Erdos3 Real Direct
open scoped TensorProduct

variable {s d : ℕ} {G : Geometry s d} {h u : ℕ} {p q : ℝ} {f : Word} {D : Scene}

def intrinsicFamily (G : Geometry s d) (q : ℝ) : Family :=
  {w | ∃ T : Nil G, T.ComplexityLE q ∧ T.normBound ≤ 1 ∧
    (fun n : ℤ => T.eval (fun _ => n)) = w}

def conjugate (T : Nil G) : Nil G where
  observable x := conj (T.observable x)
  orbit := T.orbit
  normBound := T.normBound
  lipBound := T.lipBound
  norm_le x := by simpa using T.norm_le x
  lipschitz := by
    let _ := G.model.metricSpace
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [Complex.dist_conj_conj]
    exact T.lipschitz.dist_le_mul x y

theorem Scene.Large.ne_zero {B : ℝ} (hl : D.Large B u f) (hh : 0 < D.h) :
    f ≠ 0 := by
  intro hf
  have h₀ : 0 < (D.h:ℝ) := by exact_mod_cast hh
  have h := hl.corr
  rw [hf] at h
  exact h₀.not_ge (by simpa [Scene.sizeAt,score] using h)

theorem Test.intrinsic (hf : Test (intrinsicFamily G q) h u f) (hn : f ≠ 0)
    (hp : 0 ≤ p) (hq : q ≤ p) :
    NativeTest G h p u f := by
  obtain ⟨w,⟨T,hT,hb,rfl⟩,c,hc,I,hI,he⟩ := hf.shape.resolve_left hn
  let A := fun n : ℕ => (n:ℤ) ∈ I
  obtain ⟨l,r,hl,hr,hi⟩ := Abelian.clip h (fun n => A (u+n)) (by
    intro i j k hij hjk hi hk
    exact hI.out hi hk ⟨by exact_mod_cast Nat.add_le_add_left hij u,
      by exact_mod_cast Nat.add_le_add_left hjk u⟩)

  refine ⟨conjugate T,hT.mono hq,hb,u+l,u+r,1,by omega,by omega,by omega,
    one_pos,by simpa using Real.one_le_exp_iff.mpr hp,
    fun _ => c,fun _ => rfl,fun _ => hc.le,?_⟩
  intro n
  by_cases hm : u ≤ n ∧ n < u+h
  · have hn' : n ∈ Ico (u+l) (u+r) ↔ (n:ℤ) ∈ I := by
      have h₁ := hi (n-u)
      rw [show u + (n-u) = n by omega, and_iff_right (by omega : n-u < h)] at h₁
      rw [← show (n-u) ∈ Ico l r ↔ (n:ℤ) ∈ I from h₁]
      simp only [mem_Ico]
      omega
    rw [he]
    by_cases h : (n:ℤ) ∈ I
    · rw [ite_eq_left h,ite_eq_left (hn'.mpr h)]
      rfl
    · rw [ite_eq_right h,ite_eq_right (mt hn'.mp h)]
  · have hn' : n ∉ Ico (u+l) (u+r) := by simp only [mem_Ico]; omega
    rw [ite_eq_right hn']
    exact by_contra (fun hn => hm (hf.support n hn))

end ArrayChowla.Terminal
end
end

-- Chowla.MarkedArithmetic.SceneBounds
noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.MarkedArithmetic

open Real Filter
open ArrayChowla.Terminal ArrayChowla.Ladder ArrayChowla.MarkedGraph

variable {a b B C : ℝ} {D : Scene} {j : ℕ}

/-- Numerical conditions extracted from a terminal window, uniformly in all
data which may vary along a scene. -/
structure SceneBounds (D : Scene) (j : ℕ) : Prop where
  large : 100 ≤ log (R D.x)
  rad : 1 ≤ R D.x
  slots : (j:ℝ)+1 ≤ log (R D.x)
  inner : BandBounds D.S D.P D.P ((R D.x)^5)
  outer : BandBounds D.U D.P D.Q ((R D.x)^5)
  separate : Disjoint D.S D.U
  psave : exp (exp (log (R D.x))/log (R D.x)) ≤ D.P
  order : D.P ≤ D.Q
  width : D.Q ≤ D.h
  capQ : 2*(D.Q:ℝ) ≤ exp (exp (4*log (R D.x)))
  capH : (D.h:ℝ) ≤ exp (exp (4*log (R D.x)))
  volume : exp (exp (7*log (R D.x))) * D.Q ≤ D.X

lemma triangle_volume {r : ℝ} (hr : 100 ≤ r) :
    exp (7*r) + exp (2*r) ≤ exp (exp r) := by
  have h₁ : 7*r+1 ≤ exp r := by
    have he := add_one_le_exp (r/2)
    have h' := mul_self_le_mul_self (by linarith only [hr]) he
    rw [← exp_add,add_halves] at h'
    nlinarith only [h',hr]
  have h₂ := exp_le_exp.mpr (show 2*r ≤ 7*r by linarith)
  have h₃ := exp_le_exp.mpr h₁
  rw [exp_add] at h₃
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (7*r)).le]

lemma prime_separation (w : D.Window a b B C) (hb : 1000000 ≤ b) :
    2*D.P ≤ D.Q := by
  have hp : 0 < (D.P:ℝ) := Nat.cast_pos.mpr (by have := w.posP; omega)
  have hq : 0 < (D.Q:ℝ) := Nat.cast_pos.mpr (by have := w.posQ; omega)
  have hl := mul_le_mul_of_nonneg_right hb (zero_le_one.trans w.scale)
  suffices (2:ℝ)*D.P ≤ D.Q by exact_mod_cast this
  rw [← log_le_log_iff (by positivity) hq,log_mul (by positivity) hp.ne']
  linarith only [hl,w.lowerQ,w.upperP,w.scale,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma of_window (w : D.Window a b B C) (hb : 1000000 ≤ b)
    (hr : 100 ≤ log (R D.x)) (hj : (j:ℝ)+1 ≤ log (R D.x))
    (ha : 1 ≤ a*log (R D.x)) (hB : B ≤ R D.x) (hC : C ≤ R D.x) :
    SceneBounds D j := by
  let R₀ := R D.x
  let r := log R₀
  have hR : 1 ≤ R₀ := w.scale
  have hR0 : 0 < R₀ := zero_lt_one.trans_le hR
  have hr0 : 0 < r := by change 100 ≤ r at hr; linarith only [hr]
  have hp : 0 < (D.P:ℝ) := Nat.cast_pos.mpr (by have := w.posP; omega)
  have hq : 0 < (D.Q:ℝ) := Nat.cast_pos.mpr (by have := w.posQ; omega)
  have hP : 1 ≤ (D.P:ℝ) := by exact_mod_cast (show 1 ≤ D.P by have := w.posP; omega)
  have hH : 1 ≤ R₀^5 := one_le_pow₀ hR
  have hsep := prime_separation w hb
  have hpq : D.P ≤ D.Q := by omega
  have hlen : D.Q ≤ D.h := by
    have he := le_self_pow₀ (show 1 ≤ D.Q by have := w.posQ; omega)
      (show (20:ℕ) ≠ 0 by decide)
    exact he.trans w.length
  have hh : 0 < (D.h:ℝ) := hq.trans_le (Nat.cast_le.mpr hlen)
  have hnorm : R₀*R₀ = exp (2*r) := by
    rw [two_mul,exp_add]
    unfold r
    rw [exp_log hR0]
  have hlogQ : log D.Q ≤ exp (2*r) := by
    rw [← hnorm]
    exact w.upperQ.trans (mul_le_mul_of_nonneg_right hB hR0.le)
  have hlogH : log D.h ≤ exp (3*r) := by
    rw [show 3*r = r + 2*r by ring,exp_add,← hnorm,← sq,show exp r = R₀ from exp_log hR0]
    exact w.upper.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
  refine ⟨hr,hR,hj,?_,?_,?_,?_,hpq,hlen,?_,?_,?_⟩
  · refine ⟨fun p hp => (Law.mem_primes.mp (w.primes hp)).2,?_,w.massP,hP,le_rfl,hH⟩
    intro p hp
    exact_mod_cast (Law.mem_primes.mp (w.primes hp)).1
  · refine ⟨fun p hp => (Law.mem_primes.mp hp).2,?_,w.massQ,hP,Nat.cast_le.mpr hpq,hH⟩
    intro p hp
    exact_mod_cast (Law.mem_primes.mp hp).1
  · apply disjoint_left.mpr
    intro p hp hq
    exact (Law.mem_primes.mp (w.primes hp)).1.2.not_ge
      (hsep.trans (Law.mem_primes.mp hq).1.1)

  · rw [exp_log hR0,← le_log_iff_exp_le hp]
    apply le_trans _ w.lowerP
    rw [div_le_iff₀ hr0]
    linarith only [mul_le_mul_of_nonneg_left ha hR0.le]
  · rw [← log_le_iff_le_exp (by positivity),log_mul (by norm_num) hq.ne']
    have he : exp (2*r) + 1 ≤ exp (4*r) := by
      have h0 : 1 ≤ exp (2*r) := one_le_exp_iff.mpr (by positivity)
      have h1 : 2 ≤ exp (2*r) := by change 100 ≤ r at hr; linarith only [add_one_le_exp (2*r),hr]
      rw [show 4*r=2*r+2*r by ring,exp_add]
      linarith only [h0,mul_le_mul_of_nonneg_right h1 (exp_pos (2*r)).le]
    change log 2+log D.Q ≤ exp (4*r)
    linarith only [he,hlogQ,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  · rw [← log_le_iff_le_exp hh]
    exact hlogH.trans (exp_le_exp.mpr (by change 3*r ≤ 4*r; linarith))
  · apply le_trans _ (Nat.le_ceil D.x)
    have hx := w.large
    rw [← log_le_log_iff (by positivity) (by linarith only [hx]),log_mul
      (by positivity) hq.ne',log_exp]
    have hX : exp (exp r) = log D.x := by
      unfold r R₀
      rw [exp_log hR0]
      exact exp_log (log_pos hx)
    rw [← hX]
    exact (add_le_add le_rfl hlogQ).trans (triangle_volume hr)

theorem scene_bounds (ha : 0 < a) (hb : 1000000 ≤ b) (_hB : b ≤ B)
    (_hC : 0 < C) (j : ℕ) :
    ∀ᶠ D in scenes a b B C j, SceneBounds D j := by
  filter_upwards [window,log_rad_tendsto.eventually_ge_atTop 100,
    log_rad_tendsto.eventually_ge_atTop ((j:ℝ)+1),
    (log_rad_tendsto.const_mul_atTop ha).eventually_ge_atTop 1,
    rad_tendsto.eventually_ge_atTop B,rad_tendsto.eventually_ge_atTop C] with D hw hr hj h₁ h₂ h₃
  exact of_window hw.1 hb hr hj h₁ h₂ h₃

end ArrayChowla.MarkedArithmetic
end
end

-- Chowla.Vertical.Test
/-! # A central character visible in a terminal niltest -/

noncomputable section
noncomputable section
open OAI.Erdos3
open scoped TensorProduct
namespace ArrayChowla.Terminal
open Direct

/-- The central action is nontrivial on the observable. No chosen
presentation of the character is required in subsequent steps. -/
def VerticalTest {s d : ℕ} {G : Geometry s d} (T : Nil G) : Prop :=
  ∃ z : G.model.RealGroup,
    z.coord ∈ (LieAlgebra.center ℚ G.L).toSubmodule.baseChange ℝ ∧
    (∀ x, Commute z x) ∧ ∃ c : ℂ, c ≠ 1 ∧
      ∀ x, T.observable (z • x) = c * T.observable x

end ArrayChowla.Terminal
end
end

-- Chowla.Mellin.Dilation
/-! # Dilation by products of controlled primes -/
noncomputable section
open Finset Real
namespace ArrayChowla

variable {rowTag : ℕ} [σ₀ : Signal rowTag]

/-- Existence of a common scalar on every multiple. No choice of its
representation by prime factors is made. -/
def Dilates (d : ℕ) : Prop :=
  ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ n, signalAt (d*n) = w * signalAt n

theorem dilates_one : Dilates 1 :=
  ⟨1, norm_one, fun _ => by simp⟩

theorem Dilates.mul {a b : ℕ} (ha : Dilates a) (hb : Dilates b) : Dilates (a*b) := by
  obtain ⟨u,hu,ha⟩ := ha
  obtain ⟨v,hv,hb⟩ := hb
  exact ⟨u*v, by rw [norm_mul,hu,hv,one_mul],
    fun n => by rw [Nat.mul_assoc, ha, hb, mul_assoc]⟩

theorem Acts.prod {P : Finset ℕ} (h : Acts P) {α : Type*} (I : Finset α)
    (v : α → ↥P) : Dilates (∏ i ∈ I, (v i : ℕ)) :=
  prod_induction _ Dilates (fun _ _ => Dilates.mul) dilates_one
    (fun i _ => ⟨rot (v i), norm_rot _, h _ (v i).property⟩)

theorem Ladder.TestsAt.dilates {A : ℕ} {X : ℝ} (h : Ladder.TestsAt A X)
    (d : ℕ) (hd : 0 < d) (hl : log d ≤ A * Ladder.R X) : Dilates d := by
  induction d using Nat.recOnMul with
  | zero => omega
  | one => exact dilates_one
  | prime p hp => exact ⟨rot p,norm_rot _,h.acts p hp hl⟩
  | mul a b ha hb =>
    have ha' := Nat.pos_of_mul_pos_right hd
    have hb' := Nat.pos_of_mul_pos_left hd
    exact (ha ha' ((log_le_log (by positivity)
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hb'))).trans hl)).mul
        (hb hb' ((log_le_log (by positivity)
          (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ ha'))).trans hl))

end ArrayChowla
end

-- Chowla.Pair.Statement
noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.Pair

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open Levels Direct StepDrop Terminal MarkedGraph Real
open scoped TensorProduct BigOperators ComplexConjugate

variable {s d : ℕ}

abbrev square (G : Geometry s d) := RationalFilteredNilmanifold.pi (fun _ : Bool => G.model)

abbrev JointPath (G : Geometry s d) := PolyGroup (square G).filtration.realification

/-- The projected polynomial logarithm is the specified one, including
its constant term.  The center b is in cofactor coordinates. -/
def Aligned (G : Geometry s d) (g : JointPath G) (i : Bool) (b q : ℕ) (A : Nil G) : Prop :=
  VectorPolynomial.map
    ((realificationLieHom (liePiEval (M := fun _ : Bool => G.L) i)).toLinearMap.restrictScalars ℚ)
      g.coord.val = (pull G.model.filtration.realification (↑(q*b) : ℚ) q
        (traj G.model A)).coord.val

def Excludes {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (K : LieSubalgebra ℚ (Bool → L)) : Prop :=
  ∀ i : Bool, ¬∀ x : L, x ∈ LieAlgebra.center ℚ L → (Pi.single i x : Bool → L) ∈ K

/-- A comparison on one edge. The first endpoint is the false coordinate
at q(b+t), the second the true coordinate at p(b+t). -/
def Compared (G : Geometry s d) (h u v p q : ℕ) (A D : Nil G) (H R : ℝ) : Prop :=
  ∃ b : ℕ, u ≤ q*b ∧ q*b < u+h ∧ v ≤ p*b ∧ p*b < v+h ∧
    ∃ (K : LieSubalgebra ℚ (Bool → G.L)) (g : JointPath G),
      Small (square G) K R ∧ Excludes K ∧ Split (square G) g K H R ∧
      Aligned G g false b q A ∧ Aligned G g true b p D

theorem Compared.mono {G : Geometry s d} {h u v p q : ℕ} {A D : Nil G} {H R R' : ℝ}
    (ha : Compared G h u v p q A D H R) (hH : 0 < H) (hR : R ≤ R') :
    Compared G h u v p q A D H R' := by
  obtain ⟨b,h₁,h₂,h₃,h₄,K,g,hK,hE,hS,hA,hD⟩ := ha
  exact ⟨b,h₁,h₂,h₃,h₄,K,g,hK.mono _ hR,hE,hS.mono _ hH hR,hA,hD⟩

def Comparison (s C : ℕ) : Prop :=
  ∀ {d h u v N p q : ℕ} {Q r δ : ℝ} {G : Geometry s d} {f g : Word} {A D : Nil G},
    ∀ (w : Fin d → ℕ),
    (∀ j, G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})) →
    Native G h r u f A → Native G h r v g D → VerticalTest A → VerticalTest D →
    0 < Q → Q ≤ q → 2 ≤ r → exp (-r) ≤ δ → exp ((r+C)^C) ≤ width h Q →
    δ * width h Q ≤ ‖overlap N f g p q‖ →
    Compared G h u v p q A D (width h Q) ((r+C)^C)

end ArrayChowla.Pair
end
end

-- Chowla.Terminal.Coordinate
/-! # Projecting the two factors of a polynomial comparison -/

noncomputable section

noncomputable section
namespace ArrayChowla.Terminal
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop ArrayChowla.Pair
open scoped TensorProduct Classical

variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

def slot (d : ℕ) (i : Bool) (j : Fin d) :
    Fin (Fintype.card (Σ _ : Bool, Fin d)) :=
  Fintype.equivFin _ ⟨i,j⟩

theorem proj_rat (G : Geometry s d) (x : Bool → G.L) (i : Bool) (j : Fin d) :
    (square G).basis.repr x (slot d i j) = G.model.basis.repr (x i) j := by
  change (productFinBasis (fun _ : Bool => G.model)).repr x (slot d i j) = _
  rw [productFinBasis,Basis.repr_reindex_apply,slot,Equiv.symm_apply_apply,Pi.basis_repr]

theorem proj_real (G : Geometry s d) (x : ℝ ⊗[ℚ] (Bool → G.L)) (i : Bool) (j : Fin d) :
    ((square G).basis.baseChange ℝ).repr x (slot d i j) =
      (G.model.basis.baseChange ℝ).repr
        (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i) x) j := by
  induction x using TensorProduct.inductionOn with
  | tmul t x =>
    rw [realificationLieHom_tmul,Basis.baseChange_repr_tmul,Basis.baseChange_repr_tmul,
      proj_rat]
    rfl
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]

theorem proj_slow {E : JointPath G} (hH : 0 < H)
    (hE : (square G).filtration.PolynomialSlowBound (square G).basis wt (fun _ => H)
      (exp p) E) (i : Bool) (j : Fin d) (n : ℕ) :
    |(G.model.basis.baseChange ℝ).repr
      (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i)
        (coefficients E.coord.val (Finsupp.single () n))) j| * H^n ≤ exp p := by
  have ht := hE (Finsupp.single () n) (slot d i j)
  have hs : monomialScale (fun _ : Unit => H) (Finsupp.single () n) = H^n := by
    simp [monomialScale,Finsupp.prod_single_index]
  rw [proj_real,hs] at ht
  exact (le_div_iff₀ (pow_pos hH n)).mp ht

theorem proj_grid {V : JointPath G} (hm : 0 < m)
    (hV : (square G).filtration.PolynomialRationalGrid (square G).basis wt m V)
    (i : Bool) (j : Fin d) (n : ℕ) :
    ∃ a : ℤ, (G.model.basis.baseChange ℝ).repr
      (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i)
        (coefficients V.coord.val (Finsupp.single () n))) j = (a:ℝ) / m := by
  obtain ⟨z,hz⟩ := hV
  let t := (Finsupp.single () n, slot d i j)
  refine ⟨z t, (eq_div_iff (by positivity : (m:ℝ) ≠ 0)).mpr ?_⟩
  rw [mul_comm,← proj_real]
  exact (congrFun hz t).symm

end ArrayChowla.Terminal
end
end

-- Chowla.Terminal.Pair
/-! # Choices for the subgroup on a compared edge -/

noncomputable section

noncomputable section
namespace ArrayChowla.Terminal
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop ArrayChowla.Pair
open scoped TensorProduct Classical

variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

open Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {K : LieSubalgebra ℚ (Bool → L)}

abbrev evaluate (L : Type*) [LieRing L] [LieAlgebra ℚ L] (i : Bool) :
    (Bool → L) →ₗ⁅ℚ⁆ L :=
  liePiEval (M:=fun _ : Bool => L) i

def pair (L : Type*) [LieRing L] [LieAlgebra ℚ L] :
    (Bool → L) →ₗ⁅ℚ⁆ (L × L) :=
  LieHom.prod (evaluate L false) (evaluate L true)

theorem pair_inj : Function.Injective (pair L) := by
  intro x y h
  funext i
  cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

theorem mem_pair (x : Bool → L) : (x false, x true) ∈ K.map (pair L) ↔ x ∈ K := by
  constructor
  · rintro ⟨y,hy,hxy⟩
    exact (show y = x from pair_inj (show pair L y = pair L x from hxy)) ▸ hy
  · exact fun h => ⟨x,h,rfl⟩

theorem no_left (h : Excludes K) : ¬ LeftCenter (K.map (pair L)) := by
  intro hl
  apply h false
  intro x hx
  apply (mem_pair _).mp
  simpa using hl x hx

theorem no_right (h : Excludes K) : ¬ RightCenter (K.map (pair L)) := by
  intro hr
  apply h true
  intro x hx
  apply (mem_pair _).mp
  simpa using hr x hx

def Kills (K : LieSubalgebra ℚ (Bool → L)) (i : Bool) (χ : L →ₗ[ℚ] ℚ) : Prop :=
  ∀ x ∈ realificationLieSubalgebra K,
    realForm χ (realificationLieHom (evaluate L i) x) = 0

def Identifies (K : LieSubalgebra ℚ (Bool → L)) (φ : L ≃ₗ⁅ℚ⁆ L) : Prop :=
  ∀ x ∈ realificationLieSubalgebra K,
    realificationLieHom (evaluate L false) x =
      realificationLieHom φ.toLieHom (realificationLieHom (evaluate L true) x)

theorem kills_of_zero {i : Bool} {χ : L →ₗ[ℚ] ℚ} (h : ∀ x ∈ K, χ (x i) = 0) :
    Kills K i χ := by
  intro x hx
  obtain ⟨u,rfl⟩ := hx
  induction u using TensorProduct.inductionOn with
  | tmul r x =>
    change realForm χ (r ⊗ₜ[ℚ] x.val i) = 0
    rw [realForm_tmul,h _ x.property,Rat.cast_zero,mul_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,add_zero]

theorem identifies_of_graph {φ : L ≃ₗ⁅ℚ⁆ L}
    (h : Subdirect.Graph (K.map (pair L)) φ) : Identifies K φ := by
  intro x hx
  obtain ⟨u,rfl⟩ := hx
  induction u using TensorProduct.inductionOn with
  | tmul r x =>
    exact congrArg (fun z => r ⊗ₜ[ℚ] z)
      ((h _ _).mp ((mem_pair x.val).mpr x.property))
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

theorem pair_choices (G : Geometry s d)
    (hcent : Module.finrank ℚ (LieAlgebra.center ℚ G.L) = 1)
    (hp : 0 ≤ p) (hg : G.model.GeometryComplexityLE p)
    {K : LieSubalgebra ℚ (Bool → G.L)}
    (hK : Small (square G) K p) (he : Excludes K) :
    (∃ (i : Bool) (χ : G.L →ₗ[ℚ] ℚ), χ ≠ 0 ∧ Horizontal χ ∧
      (∀ j, rationalLogHeight (χ (G.model.basis j)) ≤ (p+2)^30) ∧ Kills K i χ) ∨
    (∃ φ : G.L ≃ₗ⁅ℚ⁆ G.L, Identifies K φ ∧
      (∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j) ≤ (p+2)^8) ∧
      (∀ i j, rationalLogHeight (G.model.basis.repr (φ.symm (G.model.basis i)) j) ≤ (p+2)^8)) := by
  obtain ⟨v,hv,hv'⟩ := hK
  have hs : Submodule.span ℚ (Set.range ((pair G.L).toLinearMap ∘ v)) =
      (K.map (pair G.L)).toSubmodule := by
    rw [Set.range_comp, ← Submodule.map_span,hv]
    rfl
  have hh (i : Bool) (l) (j : Fin d) :
      rationalLogHeight (G.model.basis.repr (v l i) j) ≤ p := by
    rw [← proj_rat G]
    exact hv' _ _
  rcases log_choices (e:=G.model.basis) G.model.filtration.lowerCentralSeries_eq_bot
      hcent hp hg.1 hg.2.2.1 _ hs (hh false) (hh true) with
    ⟨χ,⟨hne,hhor,hk⟩,hχ⟩ | hl | hr | ⟨φ,hφ,h₁,h₂⟩
  · left
    rcases hk with h|h
    · exact ⟨false,χ,hne,hhor,hχ,kills_of_zero fun x hx => h _ _ ((mem_pair x).mpr hx)⟩
    · exact ⟨true,χ,hne,hhor,hχ,kills_of_zero fun x hx => h _ _ ((mem_pair x).mpr hx)⟩
  · exact (no_left he hl).elim
  · exact (no_right he hr).elim
  · exact Or.inr ⟨φ,identifies_of_graph hφ,h₁,h₂⟩

end ArrayChowla.Terminal
end
end

-- Chowla.Mellin.BlockTwists
/-! # Removing a prescribed divisor and both sharp endpoints

The chosen unit scalar can depend on the whole product, including all
its repeated prime factors. -/
noncomputable section
open Finset
namespace ArrayChowla.Mellin
variable {rowTag : ℕ} [σ₀ : Signal rowTag] {Y U : ℝ} {q d : ℕ}

/-- Twisted array at one height. -/
def twisted (χ : DirichletCharacter ℂ q) (s : ℝ) (n : ℕ) : ℂ :=
  signalAt n * χ n * (n:ℂ)^((s:ℂ)*Complex.I)

theorem multiples_block (χ : DirichletCharacter ℂ q) (s : ℝ) (hd : 0 < d)
    (act : Dilates d) (hY : 0 < Y) :
    ‖∑ n ∈ block Y 4 with d ∣ n, twisted χ s n‖ ≤
      ‖∑ n ∈ block (Y/d) 4, twisted χ s n‖ := by
  obtain ⟨w,hw,ha⟩ := act
  let b := w * χ d * (d:ℂ)^((s:ℂ)*Complex.I)
  have hd' : 0 < (d:ℝ) := by positivity
  have hb : ‖b‖ ≤ 1 := by
    unfold b
    rw [norm_mul,norm_mul,hw,one_mul,
      ← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hd']
    simpa using χ.norm_le_one d
  refine le_trans ?_ (mul_le_of_le_one_left (norm_nonneg _) hb)
  rw [← norm_mul, mul_sum]
  apply le_of_eq
  congr 1
  symm
  have he (n : ℕ) : n ∈ block (Y/d) 4 ↔ d*n ∈ block Y 4 := by
    rw [mem_block (by positivity), mem_block (by positivity), Nat.cast_mul,
      div_right_comm, ← mul_div_assoc,div_le_iff₀ hd',le_div_iff₀ hd',mul_comm _ (d:ℝ)]
  refine sum_bij (fun n _ => d*n) (fun n hn => mem_filter.mpr ⟨(he _).mp hn,
    dvd_mul_right _ _⟩) (fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left hd) ?_ ?_
  · intro n hn
    obtain ⟨hn',hdn⟩ := mem_filter.mp hn
    exact ⟨_, (he (n/d)).mpr ((Nat.mul_div_cancel' hdn).symm ▸ hn'), Nat.mul_div_cancel' hdn⟩
  intro n _
  have hp := Complex.natCast_mul_natCast_cpow d n ((s:ℂ)*Complex.I)
  simp only [twisted,b,ha,Nat.cast_mul,map_mul,hp]
  ring

omit σ₀ in
theorem block_of_prefix (f : ℕ → ℂ) (hY : 8 ≤ Y) (hu : 0 < U)
    (h : ∀ y : ℝ, Y/8 ≤ y → y ≤ 4*Y →
      ‖∑ n ∈ Ioc 0 ⌊y⌋₊, f n‖ * U ≤ y) :
    ‖∑ n ∈ block Y 4, f n‖ ≤ 8*Y / U := by
  have hy : 0 < Y := by linarith
  let a := ⌈Y/4⌉₊ - 1
  have ha : a + 1 = ⌈Y/4⌉₊ := Nat.sub_add_cancel (Nat.ceil_pos.mpr (by positivity))
  have hh : (a:ℝ) + 1 = (⌈Y/4⌉₊:ℝ) := by exact_mod_cast ha
  have hl : Y/8 ≤ a := by linarith [Nat.le_ceil (Y/4)]
  have hr : (a:ℝ) ≤ 4*Y := by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ Y/4)]
  have hab := Nat.le_floor hr
  have he : (∑ n ∈ block Y 4, f n) =
      (∑ n ∈ Ioc 0 ⌊4*Y⌋₊, f n) - ∑ n ∈ Ioc 0 a, f n := by
    rw [block, ← ha, show Icc (a+1) ⌊4*Y⌋₊ = Ioc a ⌊4*Y⌋₊ by
      ext n; simp, ← sum_Ioc_consecutive f (Nat.zero_le a) hab]
    abel
  have ha' := h a hl hr
  rw [Nat.floor_natCast] at ha'
  rw [he, le_div_iff₀ hu]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) hu.le).trans ?_
  linarith [h (4*Y) (by linarith) le_rfl]

end ArrayChowla.Mellin
end

-- Chowla.LogWeight.Tuples
/-! # Ordered tuple marks and the sharp Dirichlet polynomial

Repeated primes are retained. After removing the full tuple product,
the reciprocal weights sum to the exact normalizing factor.
-/

noncomputable section
open Finset Filter Complex
open ArrayChowla.Mellin
namespace ArrayChowla.LogWeight


open ArrayChowla.Levels
variable {rowTag : ℕ} [σ₀ : Signal rowTag] {q j : ℕ} {S : Finset ℕ} {U Y : ℝ}

def divisor (v : Fin j → ↥S) : ℕ := ∏ i, (v i : ℕ)

omit σ₀ in
theorem reciprocal (S : Finset ℕ) (j : ℕ) :
    (∑ v : Fin j → ↥S, (divisor v : ℝ)⁻¹) = Band.mass S ^ j := by
  have he : Band.mass S = ∑ p : ↥S, ((p:ℕ):ℝ)⁻¹ := by
    rw [Band.mass, ← sum_attach, attach_eq_univ]
    simp only [one_div]
  calc
    _ = ∏ _i : Fin j, ∑ p : ↥S, ((p:ℕ):ℝ)⁻¹ := by
      rw [Fintype.prod_sum]
      simp only [divisor, Nat.cast_prod, prod_inv_distrib]
    _ = _ := by rw [← he, prod_const, card_univ, Fintype.card_fin]

theorem expansion (χ : DirichletCharacter ℂ q) (s : ℝ) (S : Finset ℕ) (j a b : ℕ) :
    (∑ n ∈ Icc a b, signalAt n * χ n * (Band.ν S j n:ℂ) * (n:ℂ)^((s:ℂ)*I)) =
    (((Band.mass S)⁻¹ ^ j : ℝ):ℂ) *
      ∑ v : Fin j → ↥S, ∑ n ∈ Icc a b with divisor v ∣ n, twisted χ s n := by
  simp_rw [sum_filter]
  rw [sum_comm (s := (univ : Finset (Fin j → ↥S))), mul_sum]
  refine sum_congr rfl fun n _ => ?_
  have he : (Band.count S j n : ℂ) * twisted χ s n =
      ∑ v : Fin j → ↥S, if divisor v ∣ n then twisted χ s n else 0 := by
    rw [Band.count, ofReal_sum, sum_mul]
    refine sum_congr rfl fun v _ => ?_
    unfold divisor
    split <;> simp
  rw [← he, Band.ν, ofReal_mul]
  unfold twisted
  ring

theorem marked (χ : DirichletCharacter ℂ q) (s : ℝ) (hY : 0 < Y) (hU : 0 < U)
    (act : Acts S)
    (hd : ∀ v : Fin j → ↥S, 0 < divisor v)
    (hx : ∀ v : Fin j → ↥S, 8 ≤ Y / divisor v)
    (h : ∀ v : Fin j → ↥S, ∀ y : ℝ, Y/divisor v/8 ≤ y → y ≤ 4*(Y/divisor v) →
      ‖∑ n ∈ Ioc 0 ⌊y⌋₊, twisted χ s n‖ * U ≤ y) :
    ‖Mellin.cofactor S Y j χ s‖ ≤ 8*Y/U := by
  have hdv (v : Fin j → ↥S) :
      ‖∑ n ∈ block Y 4 with divisor v ∣ n, twisted χ s n‖ ≤
        (divisor v:ℝ)⁻¹ * (8*Y/U) := by
    refine (multiples_block χ s (hd v) (act.prod univ v) hY).trans ?_
    exact (block_of_prefix _ (hx v) hU (h v)).trans_eq (by ring)
  have he : cofactor S Y j χ s = ∑ n ∈ block Y 4,
      signalAt n * χ n * (Band.ν S j n:ℂ) * (n:ℂ)^((s:ℂ)*I) :=
    sum_congr rfl fun n hn => by
      rw [Mellin.coeff, PrimeTwist.Spectrum.osc_log_nat s (block_pos hY hn).ne']
  have hm : 0 ≤ Band.mass S := sum_nonneg fun i _ => by positivity
  have hm' : ((Band.mass S)⁻¹)^j * Band.mass S ^ j ≤ 1 := by
    rw [inv_pow]
    by_cases h₀ : Band.mass S ^ j = 0
    · simp [h₀]
    exact (inv_mul_cancel₀ h₀).le
  rw [he, block, expansion, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left
    (norm_sum_le_of_le _ (fun v _ => hdv v))
    (by positivity)).trans ?_
  rw [← sum_mul, reciprocal, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hm'

end ArrayChowla.LogWeight
end

-- Chowla.Archimedean.Estimate
/-! # Archimedean twists on a separated family of terminal intervals -/

noncomputable section
noncomputable section
open Finset

namespace ArrayChowla.Terminal.Scene
open MarkedGraph Levels.Band

/-- The frequency is shared by all intervals. The subinterval, period
and multiplier are allowed to depend on the interval. -/
def Archimedean (D : Scene) (k : ℕ) : Prop :=
  ∀ V : Finset ℕ, Blocks D.X D.h (fun x : V => x.val) →
    ∀ t : ℝ, |t| ≤ (D.X:ℝ)^k →
    ∀ (l r q : ℕ → ℕ) (ψ : ℕ → ℕ → ℂ),
    (∀ u ∈ V, u ≤ l u ∧ r u ≤ u+D.h) →
    (∀ u ∈ V, 0 < q u ∧ (q u:ℝ) ≤ rate D.x k) →
    (∀ u ∈ V, Function.Periodic (ψ u) (q u)) →
    (∀ u ∈ V, ∀ n, ‖ψ u n‖ ≤ 1) →
    ∑ u ∈ V, ‖∑ n ∈ Ico (l u) (r u),
      (@F _ D.sig D.S (mark D.U) D.j n : ℂ) * ψ u n * (n:ℂ)^((t:ℂ)*Complex.I)‖ ≤
      (D.X:ℝ) / rate D.x k

end ArrayChowla.Terminal.Scene
end
end

-- Chowla.PeriodicTwists.Marks
/-! # The effect of dividing by a small common divisor

The marks on the prime bands are unchanged. Both the signal
and the imaginary power change by unit scalars. -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace ArrayChowla.PeriodicTwists
variable {rowTag : ℕ} [σ₀ : ArrayChowla.Signal rowTag]
open Mellin Levels.Band

variable {S T : Finset ℕ} {g : ℕ} {K : ℝ}

def LargePrimes (S : Finset ℕ) (K : ℝ) : Prop :=
  ∀ p ∈ S, p.Prime ∧ K < p

omit σ₀ in
theorem LargePrimes.coprime (h : LargePrimes S K) (hg : 0 < g) (hg' : (g:ℝ) ≤ K)
    {p : ℕ} (hp : p ∈ S) : Nat.Coprime p g := by
  obtain ⟨hprime,hgt⟩ := h p hp
  have hpg : g < p := by exact_mod_cast hg'.trans_lt hgt
  exact hprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hg hpg)

omit σ₀ in
theorem LargePrimes.mark_eq (h : LargePrimes S K) (hg : 0 < g) (hg' : (g:ℝ) ≤ K)
    (n : ℕ) : mark S (g*n) = mark S n := by
  unfold mark
  congr 1
  refine sum_congr rfl fun p hp => ?_
  simp only [(h.coprime hg hg' hp).dvd_mul_left]

omit σ₀ in
theorem LargePrimes.nu_eq (h : LargePrimes S K) (hg : 0 < g) (hg' : (g:ℝ) ≤ K)
    (j n : ℕ) : ν S j (g*n) = ν S j n := by
  unfold ν Levels.Band.count
  congr 1
  refine sum_congr rfl fun v _ => ?_
  have hc : Nat.Coprime (∏ i, (v i : ℕ)) g :=
    Nat.Coprime.prod_left fun i _ => h.coprime hg hg' (v i).property
  simp only [hc.dvd_mul_left]

def wave (S T : Finset ℕ) (j : ℕ) (τ : ℝ) (n : ℕ) : ℂ :=
  tagged S T j n * (n:ℂ)^((τ:ℂ)*Complex.I)

private def factor (w : ℂ) (g : ℕ) (τ : ℝ) : ℂ := w * (g:ℂ)^((τ:ℂ)*Complex.I)

omit σ₀ in
private theorem factor_norm {w : ℂ} (hw : ‖w‖ = 1) (hg : 0 < g) (τ : ℝ) :
    ‖factor w g τ‖ = 1 := by
  have hg' : (0:ℝ) < g := Nat.cast_pos.mpr hg
  rw [factor,norm_mul,hw,one_mul,
    ← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hg']
  simp

private theorem wave_mul {w : ℂ} (he : ∀ n, signalAt (g*n) = w * signalAt n)
    (hS : LargePrimes S K) (hT : LargePrimes T K) (hg : 0 < g)
    (hg' : (g:ℝ) ≤ K) (j : ℕ) (τ : ℝ) (n : ℕ) :
    wave S T j τ (g*n) = factor w g τ * wave S T j τ n := by
  have hp := Complex.natCast_mul_natCast_cpow g n ((τ:ℂ)*Complex.I)
  simp only [wave, factor, tagged, he, hS.nu_eq hg hg', hT.mark_eq hg hg',
    Nat.cast_mul, hp]
  ring

theorem residue_wave_norm (act : Dilates g) (hS : LargePrimes S K) (hT : LargePrimes T K) (hg : 0 < g)
    (hg' : (g:ℝ) ≤ K) (D : Finset ℕ) (m r j : ℕ) (τ : ℝ) :
    ‖residueSum D (g*m) (g*r) (wave S T j τ)‖ =
      ‖residueSum (scaled g D) m r (wave S T j τ)‖ := by
  obtain ⟨w,hw,he⟩ := act
  rw [residue_scale D hg]
  have he : residueSum (scaled g D) m r (fun n => wave S T j τ (g*n)) =
      factor w g τ * residueSum (scaled g D) m r (wave S T j τ) := by
    simp only [residueSum,mul_sum,mul_ite,mul_zero,wave_mul he hS hT hg hg']
  rw [he,norm_mul,factor_norm hw hg,one_mul]

end ArrayChowla.PeriodicTwists
end
end

-- Chowla.Archimedean.Margins
/-! # The logarithmic factors in the terminal Mellin estimate -/

noncomputable section
noncomputable section
open Real Filter

namespace ArrayChowla.Terminal
open Ladder

/-- Every fixed power of log x is eventually below x, in logarithms. -/
theorem log_room (C : ℝ) : ∀ᶠ x : ℝ in atTop, C * R x ≤ log x := by
  have h := (Real.tendsto_exp_div_pow_atTop 1).comp R_tendsto
  filter_upwards [h.eventually_ge_atTop C,R_tendsto.eventually_gt_atTop 0,
    eventually_gt_atTop (1:ℝ)] with x hu hr hx
  change C ≤ exp (R x) / R x ^ 1 at hu
  rwa [pow_one, le_div_iff₀ hr,show exp (R x) = log x from exp_log (log_pos hx)] at hu

/-- The polynomial moment loss in the Mellin estimate. -/
theorem moment_room (j k : ℕ) :
    ∀ᶠ x : ℝ in atTop,
    3*((R x)^5*(2+2*((j:ℝ)+1)))^(j+1) ≤ rate x (k+2) := by
  let c : ℝ := 3 * (2+2*((j:ℝ)+1))^(j+1)
  let d : ℕ := 5*(j+1)
  filter_upwards [R_tendsto.eventually_ge_atTop c,R_tendsto.eventually_gt_atTop 0,
    tendsto_log_R.eventually_ge_atTop ((d+1:ℕ):ℝ),tendsto_log_R.eventually_ge_atTop 1] with x h₁ hr h₂ h₃
  have h₄ : 0 ≤ log (R x) := (Nat.cast_nonneg _).trans h₂
  calc
    _ = c * R x ^ d := by unfold c d; rw [pow_mul,mul_pow]; ring
    _ ≤ R x ^ (d+1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ ≤ rate x 2 := by
      rw [← rate_one hr]
      exact rate_nat_pow h₂ h₄ 1
    _ ≤ _ := rate_mono h₃ (by omega)

/-- Two factors of K in the periodic reduction and another K for the
desired final saving. -/
theorem period_room (k : ℕ) :
    ∀ᶠ x : ℝ in atTop,
    10^20 * rate x k ^ 3 ≤ rate x (k+2) := by
  filter_upwards [R_tendsto.eventually_ge_atTop (10^20),tendsto_log_R.eventually_ge_atTop 3] with x h₁ h₂
  have hr : 0 < R x := lt_of_lt_of_le (by norm_num) h₁
  calc
    _ ≤ rate x 1 * rate x (k+1) := mul_le_mul
      (h₁.trans_eq (rate_one hr).symm)
      (rate_nat_pow (by simpa using h₂) (by linarith) k) (pow_nonneg (rate_pos _ _).le _) (rate_pos ..).le
    _ ≤ _ := by simpa [max_eq_right (show 1 ≤ k + 1 by omega)] using
      rate_max_mul (show 2 ≤ log (R x) by linarith) 1 (k+1)

structure ArchSpace (x : ℝ) (j k : ℕ) (a B C : ℝ) : Prop where
  start : 2 ≤ x
  scale : 1 ≤ R x
  power : 20*(j:ℝ)*R x ≤ log x
  upper : 10*B*R x ≤ log x
  length : C*(R x)^2 ≤ log x
  period : rate x k < exp (a*R x)
  coeff : 3*((R x)^5*(2+2*((j:ℝ)+1)))^(j+1) ≤ rate x (k+2)
  saving : 10^20 * rate x k ^ 3 ≤ rate x (k+2)

theorem length_room (C : ℝ) : ∀ᶠ x : ℝ in atTop, C * (R x)^2 ≤ log x := by
  have h := (Real.tendsto_exp_div_pow_atTop 2).comp R_tendsto
  filter_upwards [h.eventually_ge_atTop C,R_tendsto.eventually_gt_atTop 0,
    eventually_gt_atTop (1:ℝ)] with x hu hr hx
  change C ≤ exp (R x) / R x ^ 2 at hu
  rwa [le_div_iff₀ (pow_pos hr 2),show exp (R x) = log x from exp_log (log_pos hx)] at hu

theorem arch_space {a : ℝ} (ha : 0 < a) (B C : ℝ) (j k : ℕ) :
    ∀ᶠ x : ℝ in atTop, ArchSpace x j k a B C := by
  filter_upwards [eventually_ge_atTop (2:ℝ),R_tendsto.eventually_ge_atTop 1,
    log_room (20*j),log_room (10*B),length_room C,rate_lt_exp k ha,
    moment_room j k,period_room k] with x h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

end ArrayChowla.Terminal
end
end
