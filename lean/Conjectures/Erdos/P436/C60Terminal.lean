import Mathlib
import Conjectures.Erdos.P436.C59Mellin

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

-- Chowla.Terminal.Test
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

abbrev Family := Set (ℤ → ℂ)

structure Test (T : Family) (h u : ℕ) (f : Word) : Prop where
  support : MarkedGraph.Supported u h f
  unit : UnitTest f
  shape : f = 0 ∨ ∃ w ∈ T, ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ I : Set ℤ, I.OrdConnected ∧
    ∀ n : ℕ, f n = if (n:ℤ) ∈ I then c * conj (w n) else 0

variable {T : Family} {S U : Finset ℕ} {h u j X : ℕ} {A : Wave.Source}

theorem Test.zero (T : Family) (h u : ℕ) : Test T h u 0 :=
  ⟨fun n hn => (hn rfl).elim,fun _ => by simp,Or.inl rfl⟩

variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]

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

end Chowla.Terminal
end
end

-- Chowla.Terminal.Reduction
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

variable {ι : Type*} [Fintype ι] {S U : Finset ℕ} {j h u P Q X : ℕ}
  {T : Family} {x a b B C : ℝ} {A : Wave.Source}

def Covers (T : Family) (V : ι → Family) : Prop := ∀ w ∈ T, w = 0 ∨ ∃ i, w ∈ V i

section
variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]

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

def ModelEstimate (T : Family) (b : ℝ) : Prop :=
  ∀ a B : ℝ, 0 < a → b ≤ B →
    ∀ᶠ j : ℕ in atTop, ∀ C : ℝ, 0 < C →
      ∀ᶠ d in arrays, ∀ P Q h : ℕ, ∀ S : Finset ℕ,
        TerminalWindow d.x P Q h S a b B C →
        @LocalSum _ (Chowla.Signal.profile d.sig) T S (primes Q) j h ⌈d.x⌉₊ (1/(R d.x)^2)

theorem marked {V : ι → Family} (hc : Covers A.tests V) (hb : 2 ≤ b)
    (hV : ∀ i, ModelEstimate (V i) b) : Ladder.Marked A.system := by
  refine ⟨b,hb,fun a B ha hB => ?_⟩
  have hj := (eventually_all (ι:=ι)).mpr (fun i => hV i a B ha hB)
  filter_upwards [hj] with j hj
  intro C hC
  have hx := (eventually_all (ι:=ι)).mpr (fun i => hj i C hC)
  filter_upwards [hx, (Ladder.R_tendsto.comp base_large).eventually_ge_atTop (2*(Fintype.card ι:ℝ))]
    with x hx hr
  let _ := Chowla.Signal.profile (x.sig)
  intro P Q h S hs
  exact combine hc hs.large hs.scale hr (fun i => hx i P Q h S hs)

end Chowla.Terminal
end
end

-- Chowla.Terminal.Locations
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

structure Scene where
  sig : Signal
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
def sizeAt (u : ℕ) (f : Word) := ‖@score _ (Chowla.Signal.profile D.sig) D.S D.U D.j D.h u f‖
def massAt (u : ℕ) := blockMass D.S D.U D.j D.h u

def Window (a b B C : ℝ) : Prop :=
  TerminalWindow D.x D.P D.Q D.h D.S a b B C

def MassError (ε : ℝ) : Prop :=
  (∑ u ∈ Ico D.X (2*D.X), |D.massAt u - D.h|) ≤ ε * D.X * D.h / 8

structure Large (T : ℝ) (u : ℕ) (f : Word) : Prop where
  support : MarkedGraph.Supported u D.h f
  bounded : UnitTest f
  mass : D.massAt u ≤ 2*D.h
  corr : (D.h:ℝ) ≤ T * D.sizeAt u f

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
    (hf : ¬ @LocalSum _ (Chowla.Signal.profile D.sig) A D.S D.U D.j D.h D.X (1/(R D.x)^2)) :
    D.Many (4*(R D.x)^2) (Test A D.h) := by
  let _ := Chowla.Signal.profile (D.sig)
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
end Chowla.Terminal
end
end

-- Chowla.Terminal.Limits
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

open Real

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

end Chowla.Terminal
end
end

-- Chowla.Terminal.Partition
/-! # Passing to a common bounded parameter on many blocks -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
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
end Chowla.Terminal
end
end

-- Chowla.Terminal.Native
/-! # Polynomial orbit tests with a periodic multiplier -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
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
end Chowla.Terminal
end
end

-- Chowla.Terminal.Descent
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal


open Levels Levels.Harmonic Ladder Law MarkedGraph

open OAI.Erdos3 Real Direct
open scoped TensorProduct

variable {s d : ℕ} {G : Geometry s d} {h u : ℕ} {p q : ℝ} {f : Word} {D : Scene}

def Bad (D : Scene) (G : Geometry s d) (k : ℕ) : Prop :=
  D.Many (boost D.x k) (NativeTest G D.h (log (boost D.x k)))

variable {k l S K : ℕ} {a b B C : ℝ} {j : ℕ}

theorem Bad.mono (h : Bad D G k) (hx : 1 ≤ tempo D.x) (hk : k ≤ l) :
    Bad D G l := by
  have hr := boost_mono hx hk
  refine Scene.Many.transfer h hr ?_
  rintro u f hl ⟨T,hT⟩
  exact ⟨f,⟨T,hT.mono (log_le_log (boost_pos ..) hr)⟩,hl.mono hr⟩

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

end Chowla.Terminal
end
end

-- Chowla.Terminal.Initial
/-! # From a selected wave to a single bounded polynomial test -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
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

end Chowla.Terminal
end
end

-- Chowla.Archimedean.Estimate
noncomputable section
noncomputable section
open Finset

namespace Chowla.Terminal.Scene
open MarkedGraph Levels.Band

def Archimedean (D : Scene) (k : ℕ) : Prop :=
  ∀ V : Finset ℕ, Blocks D.X D.h (fun x : V => x.val) →
    ∀ t : ℝ, |t| ≤ (D.X:ℝ)^k →
    ∀ (l r q : ℕ → ℕ) (ψ : ℕ → ℕ → ℂ),
    (∀ u ∈ V, u ≤ l u ∧ r u ≤ u+D.h) →
    (∀ u ∈ V, 0 < q u ∧ (q u:ℝ) ≤ rate D.x k) →
    (∀ u ∈ V, Function.Periodic (ψ u) (q u)) →
    (∀ u ∈ V, ∀ n, ‖ψ u n‖ ≤ 1) →
    ∑ u ∈ V, ‖∑ n ∈ Ico (l u) (r u),
      (@F _ (Chowla.Signal.profile D.sig) D.S (mark D.U) D.j n : ℂ) * ψ u n * (n:ℂ)^((t:ℂ)*Complex.I)‖ ≤
      (D.X:ℝ) / rate D.x k

end Chowla.Terminal.Scene
end
end

-- Chowla.Archimedean.Scales
noncomputable section
noncomputable section
open Real

namespace Chowla.Terminal.ArchSpace
open Scene Ladder

variable {D : Scene} {a b B C : ℝ} {k : ℕ}
  (h : ArchSpace D.x D.j k a B C)
include h

theorem positive : 1 < (D.X:ℝ) :=
  lt_of_lt_of_le (by linarith [h.start] : 1 < D.x) (Nat.le_ceil _)

theorem log_lower : log D.x ≤ log (D.X:ℝ) :=
  log_le_log (by linarith [h.start]) (Nat.le_ceil _)

theorem r_lower : R D.x ≤ R D.X :=
  log_le_log (log_pos (by linarith [h.start])) h.log_lower

theorem r_upper : R D.X ≤ 2*R D.x := by
  have hx : 1 < D.x := by linarith [h.start]
  have h₁ : (D.X:ℝ) ≤ 2*D.x := by
    unfold X
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ D.x)]
  have h₂ := log_le_log (zero_lt_one.trans h.positive) h₁
  rw [log_mul (by norm_num) (by linarith)] at h₂
  have h₃ : log (D.X:ℝ) ≤ 2*log D.x := by
    linarith [log_le_log (by norm_num) h.start]
  have h₄ := log_le_log (log_pos h.positive) h₃
  rw [log_mul (by norm_num) (log_pos hx).ne'] at h₄
  change R D.X ≤ log 2 + R D.x at h₄
  linarith [h.scale,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem save : rate D.x (k+2) ≤ rate D.X (k+2) :=
  exp_le_exp.mpr (pow_le_pow_left₀ (log_nonneg h.scale)
    (log_le_log (by linarith [h.scale]) h.r_lower) _)

theorem period_le : rate D.x k ≤ rate D.X (k+2) := by
  have he := rate_ge_one h.scale k
  exact (le_self_pow₀ he (by decide : 3 ≠ 0)).trans
    ((le_mul_of_one_le_left (pow_nonneg (rate_pos _ _).le _) (by norm_num)).trans
     (h.saving.trans h.save))

theorem budget :
    (D.X:ℝ)*(10^20 / rate D.X (k+2))*rate D.x k ^ 2 ≤ D.X / rate D.x k := by
  have he : 0 < rate D.X (k+2) := rate_pos ..
  have ht := rate_pos D.x k
  field_simp
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h.saving.trans h.save) (Nat.cast_nonneg _)

variable (hw : D.Window a b B C)
include hw

omit h in
theorem posP : 0 < (D.P:ℝ) := by exact_mod_cast (show 0 < D.P by have := hw.posP; omega)
omit h in
theorem posQ : 0 < (D.Q:ℝ) := by exact_mod_cast (show 0 < D.Q by have := hw.posQ; omega)

theorem small : D.h ≤ D.X := by
  have hh : 0 < D.h := lt_of_lt_of_le (by have : 0 < D.Q := Nat.cast_pos.mp (posQ hw); positivity) hw.length
  have ht : log (D.h:ℝ) ≤ log (D.X:ℝ) :=
    hw.upper.trans (h.length.trans h.log_lower)
  exact_mod_cast (log_le_log_iff (by positivity) (zero_lt_one.trans h.positive)).mp ht

theorem period_lt : rate D.x k < D.P :=
  h.period.trans_le ((exp_le_exp.mpr hw.lowerP).trans_eq (exp_log (posP hw)))

theorem q_upper : (D.Q:ℝ) ≤ (D.X:ℝ)^((1:ℝ)/10) := by
  have hp := zero_lt_one.trans h.positive
  apply (log_le_log_iff (posQ hw) (by positivity)).mp
  rw [log_rpow hp]
  linarith [hw.upperQ,h.upper,h.log_lower]

theorem q_lower (hb : 100 ≤ b) : (log (D.X:ℝ))^44 ≤ D.Q := by
  have hl := log_pos h.positive
  apply (log_le_log_iff (by positivity) (posQ hw)).mp
  rw [log_pow]
  norm_num
  change 44*R D.X ≤ log D.Q
  linarith [h.r_upper,hw.lowerQ,mul_le_mul_of_nonneg_right hb
    (show 0 ≤ R D.x by linarith [h.scale]),h.scale]

theorem gap (hb : 100 ≤ b) : 2*(D.P:ℝ) ≤ D.Q := by
  have hp := posP hw
  apply (log_le_log_iff (by positivity) (posQ hw)).mp
  rw [log_mul (by norm_num) hp.ne']
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),h.scale,
    hw.upperP,hw.lowerQ,mul_le_mul_of_nonneg_right hb
      (show 0 ≤ R D.x by linarith [h.scale])]

end Chowla.Terminal.ArchSpace
end
end

-- Chowla.Archimedean.Blocks
/-! # Separation and the Mellin interval budget -/

noncomputable section
noncomputable section
open Finset

namespace Chowla.MarkedGraph.Blocks

variable {X h : ℕ} {V : Finset ℕ} {l r : ℕ → ℕ} {Q K : ℝ}
  (b : Blocks X h (fun x : V => x.val))
include b

theorem endpoints {i : ℕ} (hi : i ∈ V) : X ≤ i ∧ i < 2*X :=
  b.extent ⟨i,hi⟩

theorem separate_windows {i j : ℕ} (hi : i ∈ V) (hj : j ∈ V) (hij : i ≠ j) :
    Disjoint (Ico i (i+h)) (Ico j (j+h)) := by
  have hs : i+100*h ≤ j ∨ j+100*h ≤ i :=
    b.sep ⟨i,hi⟩ ⟨j,hj⟩ (fun e => hij (congrArg Subtype.val e))
  intro t ht ht' n hn
  have h₁ := mem_Ico.mp (ht hn)
  have h₂ := mem_Ico.mp (ht' hn)
  omega

theorem volume (hh : h ≤ X) : V.card*h ≤ 2*X := by
  have hd : Set.PairwiseDisjoint (↑V) (fun i => Ico i (i+h)) :=
    fun _ hi _ hj hij => b.separate_windows hi hj hij
  have hu : V.biUnion (fun i => Ico i (i+h)) ⊆ Ico X (3*X) := by
    intro n hn
    obtain ⟨i,hi,hni⟩ := mem_biUnion.mp hn
    obtain ⟨hi₁,hi₂⟩ := b.endpoints hi
    rw [mem_Ico] at hni ⊢
    omega
  have hcard := card_le_card hu
  rw [card_biUnion hd] at hcard
  simpa [Nat.card_Ico, show 3*X-X = 2*X by omega] using hcard

theorem windows (hh : h ≤ X) (hr : ∀ i ∈ V, i ≤ l i ∧ r i ≤ i+h) :
    Mellin.Windows V (fun i => Ico (l i) (r i)) X := by
  constructor
  · intro i hi j hj hij
    exact Disjoint.mono (Ico_subset_Ico (hr i hi).1 (hr i hi).2)
      (Ico_subset_Ico (hr j hj).1 (hr j hj).2) (b.separate_windows hi hj hij)
  · intro i _
    simpa only [coe_Ico] using (Set.ordConnected_Ico (a := l i) (b := r i))
  · intro i hi n hn
    have h₁ := b.endpoints hi
    have h₂ := hr i hi
    rw [mem_Ico] at hn
    exact ⟨by exact_mod_cast (show X ≤ n by omega),by exact_mod_cast (show n ≤ 3*X by omega)⟩

theorem volume_mul (hh : h ≤ X) (hq : 2 ≤ Q) (hk : K ≤ Q) (hl : Q^20 ≤ h) :
    V.card * Q^5 * K ≤ (X:ℝ) := by
  have h₁ : 2 * (Q^5 * K) ≤ (h:ℝ) := by
    have h₀ : 1 ≤ Q := by linarith
    have h₂ : Q^5*K ≤ Q^6 := by rw [pow_succ Q 5]; gcongr
    calc
      _ ≤ 2*Q^6 := by gcongr
      _ ≤ Q*Q^6 := by gcongr
      _ = Q^7 := (pow_succ' Q 6).symm
      _ ≤ Q^20 := pow_le_pow_right₀ h₀ (by decide)
      _ ≤ _ := hl
  have h₂ : (V.card:ℝ)*h ≤ 2*X := by exact_mod_cast b.volume hh
  linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg V.card)]

end Chowla.MarkedGraph.Blocks
end
end

-- Chowla.Archimedean.Transfer
noncomputable section
noncomputable section
open Filter Finset

namespace Chowla.Terminal
open Ladder Levels.Band PrimeTwist MarkedArithmetic

variable {a b B C : ℝ} {D : Scene} {j k : ℕ}

theorem outer_band (D : Scene) : D.U = dyadicPrimes D.Q := by
  ext p
  rw [Scene.U,Law.mem_primes,mem_dyadicPrimes]
  exact ⟨fun ⟨⟨hl,hu⟩,hp⟩ => ⟨by exact_mod_cast hl,by exact_mod_cast hu,hp⟩,
    fun ⟨hl,hu,hp⟩ => ⟨⟨by exact_mod_cast hl,by exact_mod_cast hu⟩,hp⟩⟩

theorem dyadic_bounds {P Q : ℕ} {H : ℝ} {S : Finset ℕ}
    (hp : 2 ≤ P) (hpq : (P:ℝ) ≤ Q) (hh : 1 ≤ H)
    (hs : S ⊆ Law.primes Q) (hm : 1/H ≤ mass S) :
    BandBounds S P Q H := by
  refine ⟨fun _ hv => (Law.mem_primes.mp (hs hv)).2,?_,hm,
    by exact_mod_cast (show 1 ≤ P by omega),hpq,hh⟩
  intro p hv
  obtain ⟨hl,hu⟩ := (Law.mem_primes.mp (hs hv)).1
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

theorem tagged_eq (D : Scene) :
    @Mellin.tagged _ (Chowla.Signal.profile D.sig) D.S (dyadicPrimes D.Q) D.j =
    fun n => (@F _ (Chowla.Signal.profile D.sig) D.S (mark D.U) D.j n : ℂ) := by
  let _ := Chowla.Signal.profile (D.sig)
  ext1 n
  rw [← outer_band, Mellin.tagged, F, mul_right_comm]

theorem terminal_archimedean (hw : D.Window a b B C)
    (h : ArchSpace D.x D.j k a B C) (hb : 100 ≤ b)
    (ht : @Mellin.Target _ (Chowla.Signal.profile D.sig) ℕ D.X k |B| (rate D.X (k+2)) D.j) :
    D.Archimedean k := by
  have hpg := ArchSpace.posP hw
  have hgap := h.gap hw hb
  have hpq : (D.P:ℝ) ≤ D.Q := by linarith
  have hH : 1 ≤ (R D.x)^5 := one_le_pow₀ hw.scale
  have h₁ := dyadic_bounds hw.posP le_rfl hH hw.primes hw.massP
  have h₂ : BandBounds (dyadicPrimes D.Q) D.P D.Q ((R D.x)^5) := by
    rw [← outer_band]
    exact dyadic_bounds hw.posP hpq hH (Finset.Subset.refl _) hw.massQ
  have hd : Disjoint D.S (dyadicPrimes D.Q) := by
    apply disjoint_left.mpr
    intro p hp hq
    have hl := (Law.mem_primes.mp (hw.primes hp)).1.2
    have hu := (mem_dyadicPrimes.mp hq).1
    exact (show (p:ℝ) < 2*D.P by exact_mod_cast hl).not_ge (hgap.trans hu)
  intro V hv t ht' l r q ψ hl hq hψ hf
  have hht := h.small hw
  have ht'' : |t| ≤ (D.X:ℝ)^(k:ℝ) := by rwa [Real.rpow_natCast]
  have hm := hv.volume_mul hht (by exact_mod_cast hw.posQ)
    ((h.period_lt hw).le.trans hpq) (by exact_mod_cast hw.length)
  have hlog : Real.log D.Q ≤ |B| * R D.X :=
    hw.upperQ.trans (mul_le_mul (le_abs_self _) h.r_lower (by linarith [hw.scale]) (abs_nonneg _))
  have hi := ht h₁ h₂ hpq hd (h.q_lower hw hb) (h.q_upper hw)
    hlog (h.coeff.trans h.save) (rate_ge_one h.scale k)
    (h.period_lt hw) h.period_le ht'' (hv.windows hht hl) hm q ψ hq hψ hf
  rw [tagged_eq D] at hi
  exact hi.trans h.budget

theorem archimedean_of_target (ha : 0 < a) (hb : 100 ≤ b)
    (ht : ∀ᶠ d in arrays, @Mellin.Target _ (Chowla.Signal.profile d.sig) ℕ d.x k |B| (rate d.x (k+2)) j) :
    ∀ᶠ D in scenes a b B C j, D.Archimedean k := by
  filter_upwards [window,large_x.eventually (arch_space ha B C j k),
    large_spot.eventually (shift_arrays ht 1)] with D hw h hu
  have hh : ArchSpace D.x D.j k a B C := hw.2.symm ▸ h
  have hx := hw.1.large
  have hX : D.x ≤ D.X := Nat.le_ceil _
  have hx' : (D.X:ℝ) ≤ 2*D.x := by
    unfold Scene.X
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ D.x)]
  have hlog : |Real.log D.X - Real.log D.x| ≤ 1 * R D.x := by
    have h₁ := Real.log_le_log (zero_lt_one.trans hh.positive) hx'
    rw [Real.log_mul (by norm_num) (by linarith)] at h₁
    rw [abs_of_nonneg (sub_nonneg.mpr hh.log_lower)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),hh.scale]
  refine terminal_archimedean hw.1 hh hb ?_
  rw [hw.2]
  exact hu D.X (show D.x/8 ≤ D.X by linarith) hh.r_upper hlog

end Chowla.Terminal
end
end

-- Chowla.Terminal.Twist
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

variable {a b B C : ℝ} {j : ℕ}

theorem archimedean (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (ha : 0 < a) (hb : 100 ≤ b) (k : ℕ) :
    ∀ᶠ D in scenes a b B C j, D.Archimedean k :=
  archimedean_of_target ha hb (Mellin.eventually_target hGRH ℕ k |B| (Nat.cast_nonneg _) j (k+2))

end Chowla.Terminal
end
end

-- Chowla.MarkedGraph.Scales
noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal


open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

theorem Scene.Window.Q_two (w : D.Window a b B C) : 2 ≤ (D.Q:ℝ) := by
  exact_mod_cast w.posQ

theorem Scene.Window.Q_pos (w : D.Window a b B C) : 0 < (D.Q:ℝ) := by linarith [w.Q_two]

theorem Scene.Window.long (w : D.Window a b B C) : (D.Q:ℝ)^20 ≤ D.h := by
  exact_mod_cast w.length

theorem Scene.Window.h_pos (w : D.Window a b B C) : 0 < D.h :=
  (pow_pos (zero_lt_two.trans_le w.posQ) 20).trans_le w.length

theorem Scene.Window.Qh (w : D.Window a b B C) : (D.Q:ℝ) ≤ D.h :=
  (le_self_pow₀ (show 1 ≤ (D.Q:ℝ) by linarith only [w.Q_two])
    (by decide : 20 ≠ 0)).trans w.long

theorem scene_long :
    ∀ᶠ D in scenes a b B C j, (D.Q:ℝ)^20 ≤ D.h :=
  window.mono fun _ hw => hw.1.long


theorem height_power (K : ℕ) :
    ∀ᶠ D in scenes a b B C j, (D.h:ℝ)^K ≤ D.Y := by
  have ht := (Real.tendsto_exp_div_pow_atTop 2).comp
    (rad_tendsto (a:=a) (b:=b) (B:=B) (C:=C) (j:=j))
  filter_upwards [window, ht.eventually_ge_atTop (100+((K:ℝ)+1)*C)] with D hw hl
  have w := hw.1
  have hR := w.scale
  change 100+((K:ℝ)+1)*C ≤ exp (R D.x) / (R D.x)^2 at hl
  rw [le_div_iff₀ (pow_pos (zero_lt_one.trans_le hR) 2),
    show exp (R D.x) = log D.x from Real.exp_log (Real.log_pos w.large)] at hl
  have hh : 0 < (D.h:ℝ) := Nat.cast_pos.mpr w.h_pos
  apply (le_div_iff₀ (show 0 < 100*(D.h:ℝ) by positivity)).mpr
  refine le_trans ?_ (Nat.le_ceil D.x)
  apply (Real.log_le_log_iff (by positivity) (zero_lt_one.trans w.large)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by norm_num) hh.ne']
  linarith only [one_le_pow₀ hR (n:=2),hl,Real.log_le_self (show 0 ≤ (100:ℝ) by norm_num),
    mul_le_mul_of_nonneg_left w.upper (show 0 ≤ (K:ℝ)+1 by positivity)]

theorem rate_lt_Q (hb : 0 < b) (l : ℕ) :
    ∀ᶠ D in scenes a b B C j, boost D.x l < D.Q := by
  filter_upwards [window,large_x.eventually (boost_lt_exp l hb)] with D hw hl
  exact hl.trans_le ((Real.exp_le_exp.mpr hw.1.lowerQ).trans_eq
    (Real.exp_log hw.1.Q_pos))

theorem rate_pow_Q (hb : 0 < b) (l K : ℕ) :
    ∀ᶠ D in scenes a b B C j, (boost D.x l)^K ≤ D.Q := by
  filter_upwards [rate_lt_Q hb (l+1), tempo_tendsto.eventually_ge_atTop (K:ℝ)]
    with D hl hk
  exact (boost_nat_pow hk ((Nat.cast_nonneg _).trans hk) l).trans hl.le

theorem scene_scale :
    ∀ᶠ D in scenes a b B C j, MarkedGraph.Scale D.X D.h D.Q := by
  filter_upwards [window,height_power 1] with D hw hy
  have w := hw.1
  rw [pow_one] at hy
  have hq : 1 ≤ (D.Q:ℝ) := by linarith only [w.Q_two]
  refine ⟨w.h_pos,hq,?_,w.Qh.trans hy⟩
  have hh : 8 ≤ (D.Q:ℝ)^19 :=
    le_trans (by norm_num : (8:ℝ) ≤ 2^19) (pow_le_pow_left₀ (by norm_num) w.Q_two _)
  exact (mul_le_mul_of_nonneg_right hh w.Q_pos.le).trans ((pow_succ _ 19).symm.le.trans w.long)

end Chowla.Terminal
end
end

-- Chowla.MarkedGraph.Rates
noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal


open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

theorem rate_width (hb : 0 < b) (k : ℕ) :
    ∀ᶠ D in scenes a b B C j, boost D.x k ≤ MarkedGraph.width D.h D.Q := by
  filter_upwards [window, rate_lt_Q hb k] with D hw ht
  have hq := hw.1.Q_pos
  refine (le_div_iff₀ hq).mpr ?_
  exact (mul_le_mul_of_nonneg_right ht.le hq.le).trans
    ((sq (D.Q:ℝ)).symm.le.trans
      ((pow_le_pow_right₀ (by linarith only [hw.1.Q_two] : 1 ≤ (D.Q:ℝ))
        (by decide : 2 ≤ 20)).trans hw.1.long))

theorem comparison_budget (hb : 0 < b) (A k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j,
      2 ≤ log (boost D.x k) ∧ exp (-log (boost D.x k)) ≤ 1/boost D.x k ∧
      exp ((log (boost D.x k)+A)^A) ≤ MarkedGraph.width D.h D.Q ∧
      (log (boost D.x k)+A)^A ≤ log (boost D.x ((k+1)*A)) := by
  filter_upwards [tempo_tendsto.eventually_ge_atTop 2, large_x.eventually (boost_comp k A),
    rate_width hb ((k+1)*A)] with D hr hc hw
  refine ⟨?_,?_,?_,hc⟩
  · rw [boost,Real.log_exp]
    exact hr.trans (le_self_pow₀ (by linarith only [hr]) (by omega))
  · rw [Real.exp_neg,Real.exp_log (boost_pos ..),one_div]
  · exact (Real.exp_le_exp.mpr hc).trans ((Real.exp_log (boost_pos ..)).le.trans hw)

end Chowla.Terminal
end
end

-- Chowla.MarkedGraph.PrimeRange
noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal


open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

theorem Scene.Window.PQ (w : D.Window a b B C) (hb : 4 ≤ b) :
    2 * D.P ≤ D.Q := by
  have hp : 2 ≤ (D.P:ℝ) := by exact_mod_cast w.posP
  have hpp : 0 < (D.P:ℝ) := by linarith
  have hle : (D.P:ℝ)^2 ≤ D.Q := by
    apply (Real.log_le_log_iff (by positivity) w.Q_pos).mp
    rw [Real.log_pow]
    push_cast
    linarith only [w.upperP,w.lowerQ,mul_le_mul_of_nonneg_right hb
      (show 0 ≤ R D.x from zero_le_one.trans w.scale)]
  have hle' : 2*(D.P:ℝ) ≤ D.Q := by nlinarith only [hle,hp]
  exact_mod_cast hle'

theorem Scene.Window.card_bound (w : D.Window a b B C) :
    (D.Q:ℝ) ≤ D.U.card * (R D.x)^5 := by
  have hq := w.Q_pos
  have hr := zero_lt_one.trans_le w.scale
  have hu : 1 / (R D.x)^5 ≤ (D.U.card:ℝ)/D.Q := by
    refine w.massQ.trans ?_
    calc
      _ ≤ ∑ _p ∈ D.U, 1 / (D.Q:ℝ) :=
        sum_le_sum fun p hp => one_div_le_one_div_of_le hq
          (by exact_mod_cast (Law.mem_primes.mp hp).1.1)
      _ = _ := by rw [sum_const,nsmul_eq_mul,one_div,div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) hq,one_mul] at hu
  exact hu

theorem Scene.Window.graph_primes (w : D.Window a b B C) (hb : 4 ≤ b) :
    MarkedGraph.Primes D.S D.U D.Q := by
  have hc : 0 < (D.U.card:ℝ) * (R D.x)^5 := w.Q_pos.trans_le w.card_bound
  have hr := zero_lt_one.trans_le w.scale
  refine ⟨fun p hp => (Law.mem_primes.mp (w.primes hp)).2,
    fun p hp => (Law.mem_primes.mp hp).2, disjoint_left.mpr ?_, ?_, ?_⟩
  · intro p hp hq
    exact ((Law.mem_primes.mp (w.primes hp)).1.2.not_ge)
      ((w.PQ hb).trans (Law.mem_primes.mp hq).1.1)
  · intro p hp
    obtain ⟨⟨hl,hu⟩,_⟩ := Law.mem_primes.mp hp
    exact ⟨by exact_mod_cast hl,by exact_mod_cast hu.le⟩
  · exact Finset.card_pos.mp (Nat.cast_pos.mp (pos_of_mul_pos_left hc (by positivity)))

theorem Scene.Window.step_ge (w : D.Window a b B C) (hb : 4 ≤ b) :
    (D.P:ℝ) ≤ step D.h D.Q := by
  have hPQ := w.PQ hb
  have hPQ' : (D.P:ℝ) ≤ D.Q := by exact_mod_cast (show D.P ≤ D.Q by omega)
  suffices D.Q ≤ step D.h D.Q by exact_mod_cast (show D.P ≤ step D.h D.Q by omega)
  apply Nat.le_floor
  apply (le_div_iff₀ (by have := w.Q_pos; positivity)).mpr
  have ht : 8 ≤ (D.Q:ℝ)^18 :=
    le_trans (by norm_num : (8:ℝ) ≤ 2^18) (pow_le_pow_left₀ (by norm_num) w.Q_two _)
  calc
    _ = 8 * (D.Q:ℝ)^2 := by ring
    _ ≤ (D.Q:ℝ)^18 * (D.Q:ℝ)^2 := mul_le_mul_of_nonneg_right ht (sq_nonneg _)
    _ = (D.Q:ℝ)^20 := by ring
    _ ≤ _ := w.long

theorem scene_step : ∀ᶠ D in scenes a b B C j, (step D.h D.Q:ℝ) ≤ exp (log D.h) := by
  filter_upwards [window,scene_scale] with D hw hs
  rw [Real.exp_log (Nat.cast_pos.mpr hw.1.h_pos)]
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (show 1 ≤ 8*(D.Q:ℝ) by
    linarith only [hw.1.Q_two])).trans hs.step_le

theorem rate_pow_card (hb : 0 < b) (l K : ℕ) :
    ∀ᶠ D in scenes a b B C j, (boost D.x l)^K ≤ D.U.card := by
  filter_upwards [window,rate_pow_Q hb (max l 1) (K+5),
    tempo_tendsto.eventually_ge_atTop 1] with D hw hq hr
  have hp := zero_lt_one.trans_le hw.1.scale
  have h₁ := boost_mono hr (le_max_left l 1)
  have h₂ := boost_mono hr (le_max_right l 1)
  have h₂ := (boost_first hp).trans h₂
  refine le_of_mul_le_mul_right (le_trans ?_ (hq.trans hw.1.card_bound)) (by positivity)
  rw [pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (boost_pos ..).le h₁ _) (pow_le_pow_left₀ hp.le h₂ _)
    (by positivity) (pow_nonneg (boost_pos ..).le _)
end Chowla.Terminal
end
end

-- Chowla.Bipartition.Budget
noncomputable section
noncomputable section
open Finset Module Filter

namespace Chowla.Bipartition


open Lift Lift.Poly PrimeTwist.Spectrum MarkedGraph Terminal Ladder

structure Room (x : ℝ) (m d k : ℕ) : Prop where
  lower : 6 ≤ boost x k
  large : 1 ≤ tempo x
  width : ((3*(m*m)+3:ℕ):ℝ) ≤ tempo x
  inverse : reverseCost d 1 ≤ boost x k

variable {x p : ℝ} {m d k : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem eventually_room (m d : ℕ) (hk : 0 < k) :
    ∀ᶠ x : ℝ in atTop, Room x m d k := by
  filter_upwards [(boost_atTop k hk).eventually_ge_atTop 6,
    tempo_large.eventually_ge_atTop 1,
    tempo_large.eventually_ge_atTop ((3*(m*m)+3:ℕ):ℝ),
    (boost_atTop k hk).eventually_ge_atTop (reverseCost d 1)] with x h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem Room.period (h : Room x m d k) (e : Basis (Fin m) ℚ L)
    (hp : p ≤ Real.log (boost x k)) :
    2*((palette e p).card:ℝ)*boost x k ≤ boost x (k+1) := by
  have hc := palette_cost e h.lower
    ((Real.exp_le_exp.mpr hp).trans_eq (Real.exp_log (boost_pos ..)))
  refine (mul_le_mul_of_nonneg_right hc (boost_pos ..).le).trans ?_
  rw [← pow_succ]
  exact boost_nat_pow h.width (by linarith [h.large]) k

theorem Room.reverse (h : Room x m d k) :
    reverseCost d (boost x k) ≤ boost x (k+1) := by
  have hu := mul_le_mul_of_nonneg_right h.inverse (boost_pos x k).le
  have hq : (2:ℝ) ≤ tempo x := by
    have hw := h.width
    push_cast at hw
    linarith [sq_nonneg (m:ℝ)]
  exact le_trans (b := boost x k ^ 2) (by unfold reverseCost at *; linarith)
    (boost_nat_pow (by simpa using hq) (by linarith) k)

variable {α ι : Type*} [Fintype α] [Fintype ι] {E : Edges α} {z : α → ℕ}
    {f : α → ℕ → ℂ} {U : Finset ℕ} {X h : ℕ} {Q H : ℝ} {B : Bracket ι}
    {v : (L ≃ₗ⁅ℚ⁆ L) → Bool → α → ℕ → ι → ℝ}
    {w : (L ≃ₗ⁅ℚ⁆ L) → Bool → α → ℕ → ℝ}

theorem Room.select (u : Room x m d k) (e : Basis (Fin m) ℚ L)
    (hp : p ≤ Real.log (boost x k))
    (hg : Graph E z f U X h Q (1/boost x k)) (hU : 0 < U.card) (hh : 0 < H)
    (hedge : ∀ ⦃i l r s⦄, (r,s) ∈ E i l → ∃ φ b, (φ,b) ∈ palette e p ∧
      DirectedEdge B d b (v φ) (w φ) (fun i => position h (z i)) Q H (boost x k) i l r s) :
    ∃ φ b, (φ,b) ∈ palette e p ∧ ∃ σ : α → Bool, ∃ D : Edges α, D ≤ E ∧
      Graph D z f U X h Q (1/boost x (k+1)) ∧
      Raw B d b D (fun i => position h (z i))
        (fun i => v φ (σ i) i) (fun i => w φ (σ i) i) Q H (boost x (k+1)) := by
  let T := boost x (k+1) / boost x k
  have ht := boost_mono u.large (Nat.le_succ k)
  have hc : 2*((palette e p).card:ℝ) ≤ T :=
    (le_div_iff₀ (boost_pos ..)).mpr (u.period e hp)
  have ht' : 1 ≤ T := (one_le_div (boost_pos ..)).mpr ht
  have he : ∀ ⦃i l r s⦄, (r,s) ∈ E i l → ∃ a ∈ palette e p,
      DirectedEdge B d a.2 (v a.1) (w a.1) (fun i => position h (z i)) Q H (boost x k)
      i l r s := by
    intro i l r s he
    obtain ⟨φ,b,hb,hw⟩ := hedge he
    exact ⟨(φ,b),hb,hw⟩
  obtain ⟨⟨φ,b⟩,ha,σ,D,hs,hd,hr⟩ := selectGraph (b := Prod.snd)
    (v := fun a => v a.1) (w := fun a => w a.1) hg
    (one_div_pos.mpr (boost_pos ..)) hU ht' hc hh (boost_pos ..).le ht u.reverse he
  have heq : 1 / boost x k / T = 1 / boost x (k+1) := by
    have hk := boost_pos x k
    have hk' := boost_pos x (k+1)
    unfold T
    field_simp
  rw [heq] at hd
  exact ⟨φ,b,ha,σ,D,hs,hd,hr⟩

end Chowla.Bipartition
end
end

-- Chowla.Abelian.Local
noncomputable section
noncomputable section
open Finset Polynomial

namespace Chowla.Abelian

open Sieve (ePhase norm_ePhase)
open Lift.Poly (integerPart Local)
open MarkedGraph (score)
open Levels.Band (F mark)

variable {k h z l r b : ℕ} {B M T : ℝ} {P : ℝ[X]} {f : ℕ → ℂ}

def frequency (T : ℝ) := 2 * Real.pi * T

lemma frequency_bound (T : ℝ) : |frequency T| ≤ 8 * |T| := by
  rw [frequency,abs_mul,abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

lemma center_mem (h₁ : z ≤ l) (h₂ : l ≤ z+h) :
    |(l:ℝ) - z| ≤ 100*h := by
  have hl : (z:ℝ) ≤ l := by exact_mod_cast h₁
  have hu : (l:ℝ) ≤ (z:ℝ) + h := by exact_mod_cast h₂
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith [Nat.cast_nonneg (α := ℝ) h]

lemma variation_local (hh : 0 < h) (hl : z ≤ l) (hr : r ≤ z+h)
    (hM : 0 ≤ M) (g : ℝ → ℝ)
    (hg : ∀ u v : ℝ, |u-z| ≤ 100*h → |v-z| ≤ 100*h →
      |g v-g u| ≤ M * |v-u| / (100*h)) :
    ∑ i ∈ range (r-l), ‖ePhase (g (↑(l+(i+1):ℕ))) - ePhase (g (↑(l+i:ℕ)))‖ ≤ 8*M := by
  have hp : 0 < (h:ℝ) := by positivity
  calc
    _ ≤ ∑ _i ∈ range (r-l), 8 * (M/(100*h)) := by
      refine sum_le_sum fun i hi => (phase_lip _ _).trans ?_
      have hi' := mem_range.mp hi
      have hc := hg (l+i:ℕ) (l+(i+1):ℕ) (center_mem (by omega) (by omega))
        (center_mem (by omega) (by omega))
      rw [show (↑(l+(i+1):ℕ):ℝ)-↑(l+i:ℕ) = 1 by push_cast;ring, abs_one,mul_one] at hc
      exact mul_le_mul_of_nonneg_left hc (by norm_num)
    _ = (↑(r-l:ℕ):ℝ) * (8 * (M/(100*h))) := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ (100*h:ℝ) * (8 * (M/(100*h))) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (show r-l ≤ 100*h by omega)
    _ = _ := by field_simp

lemma local_identity (hz : 0 < z) (hn : z ≤ l) (c t : ℝ) (R : ℤ[X]) (g : ℝ → ℝ)
    (he : P.eval (l:ℝ) = c + (integerPart R).eval (l:ℝ) / b +
      t * Real.log ((l:ℝ)/z) + g l) :
    ePhase (P.eval (l:ℝ)) = ePhase (g l) *
      (ePhase (c - t * Real.log z) * ePhase ((integerPart R).eval (l:ℝ) / b)) *
      (l:ℂ)^(((frequency t):ℂ)*Complex.I) := by
  have hl := hz.trans_le hn
  have h : P.eval (l:ℝ) = g l + (c - t * Real.log z) +
      (integerPart R).eval (l:ℝ) / b + t * Real.log l := by
    rw [he,Real.log_div (by positivity) (by positivity)]
    ring
  rw [h,phase_add,phase_add,phase_add,log_phase t hl,frequency]
  ring

theorem Test.local_score {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (hf : Test k h z B P f) (hz : 0 < z) (hh : 0 < h)
    (hb : 0 < b) (hM : 0 ≤ M)
    (hloc : Local P k b z (100*h) T M) (S U : Finset ℕ) (j : ℕ) :
    ∃ (l r d : ℕ) (ψ : ℕ → ℂ), z ≤ l ∧ r ≤ z+h ∧ 0 < d ∧ (d:ℝ) ≤ B*b ∧
      Function.Periodic ψ d ∧ (∀ n, ‖ψ n‖ ≤ 1) ∧
      ‖score S U j h z f‖ ≤ (1+8*M) * ‖∑ n ∈ Ico l r,
        (F S (mark U) j n : ℂ) * ψ n * (n:ℂ)^(((frequency T):ℂ)*Complex.I)‖ := by
  obtain ⟨l,r,d,hl,hlr,hr,hd,hdB,φ,hper,hu,he⟩ := hf.data
  obtain ⟨c,R,g,_,hdec,hg⟩ := hloc
  let ψ (n : ℕ) := φ n * (ePhase (c-T * Real.log z) *
    ePhase ((integerPart R).eval (n:ℝ) / b))
  let v (n : ℕ) := ePhase (g n)
  let a (n : ℕ) := (F S (mark U) j n : ℂ) * ψ n * (n:ℂ)^(((frequency T):ℂ)*Complex.I)
  have hs : score S U j h z f = ∑ n ∈ Ico l r, v n * a n := by
    have hcut : score S U j h z f = ∑ n ∈ Ico l r, (F S (mark U) j n : ℂ)*f n := by
      symm
      refine sum_subset (Ico_subset_Ico hl hr) fun n _ hn => ?_
      rw [he,ite_eq_right hn,mul_zero]
    rw [hcut]
    refine sum_congr rfl fun n hn => ?_
    have h₁ := hl.trans (mem_Ico.mp hn).1
    have h₂ := (mem_Ico.mp hn).2.le.trans hr
    have hid := local_identity (P := P) (b := b) hz h₁ c T R g
      (hdec n (center_mem h₁ h₂)).1
    rw [he,ite_eq_left hn,hid]
    unfold v a ψ
    ring
  obtain ⟨r',_,hr',hp⟩ := prefix_interval a v hlr (fun n => (norm_ePhase _).le)
    (variation_local hh hl hr hM g hg)
  rw [← hs] at hp
  refine ⟨l,r',d*b,ψ,hl,hr'.trans hr,Nat.mul_pos hd hb,?_,?_,?_,hp⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hdB (Nat.cast_nonneg _)
  · have h₁ := periodic_multiple hper (dvd_mul_right d b)
    have h₂ := periodic_multiple (periodic_rational R hb) (dvd_mul_left b d)
    intro n
    unfold ψ integerPart
    rw [h₁ n]
    exact congrArg (fun u => φ n * (ePhase (c-T*Real.log z) * u)) (h₂ n)
  · intro n
    simp only [ψ,norm_mul,norm_ePhase,mul_one]
    exact hu n

end Chowla.Abelian

end

noncomputable section
open Finset Polynomial
open scoped Classical

namespace Chowla.Abelian
open MarkedGraph
open Lift (Edges Positions countEdges)
open Lift.Poly (LipschitzConclusion Local)
open Terminal (Scene rate)
open Levels (Word)
open Levels.Band (F mark)

variable {D : Scene} {V : Finset ℕ} {k s b : ℕ} {B M R T : ℝ}
  {P : V → ℝ[X]} {f : V → Word} {E : Edges V}

lemma count_vertices (hp : 0 < D.U.card)
    (hpos : Positions E (fun x => position D.h x.val) D.U D.Y D.Q)
    {S : Finset V} (he : D.Y*(D.U.card:ℝ)^2/M ≤ countEdges E S S) :
    D.Y/M ≤ S.card := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (D.U.card:ℝ)^2)
  rw [div_mul_eq_mul_div]
  refine he.trans ?_
  rw [Lift.count_rows]
  calc
    _ ≤ ∑ _i ∈ S, (D.U.card:ℝ)^2 :=
      sum_le_sum fun i _ => by exact_mod_cast hpos.labelling.row_le S i
    _ = _ := by simp

lemma blocks_subset {W : Finset ℕ} (hv : Blocks D.X D.h (fun x : V => x.val))
    (hw : W ⊆ V) : Blocks D.X D.h (fun x : W => x.val) := by
  let g : W → V := fun u => ⟨u.val,hw u.property⟩
  refine ⟨fun u => hv.extent (g u),fun u v huv => hv.sep (g u) (g v) ?_⟩
  exact fun he => huv (Subtype.ext (congrArg (fun i : V => i.val) he))

theorem synchronized_impossible
    (ha : Scale D.X D.h D.Q) (har : D.Archimedean s) (hp : 0 < D.U.card)
    (hv : Blocks D.X D.h (fun x : V => x.val))
    (hf : ∀ i, Test k D.h i.val B (P i) (f i))
    (hlarge : ∀ i, D.Large B i.val (f i))
    (hpos : Positions E (fun x => position D.h x.val) D.U D.Y D.Q)
    (hB : 1 ≤ B) (hM : 1 ≤ M) (hR : 1 ≤ R)
    (hfreq : 8*(M*R*D.Y^(k+1)) ≤ (D.X:ℝ)^s)
    (hloss : 100*B*M*(1+8*(M*R)) < rate D.x s)
    (h : LipschitzConclusion E (fun x => position D.h x.val) P D.U k D.Y
      (100*D.h) R M) : False := by
  let _ := Chowla.Signal.profile (D.sig)
  obtain ⟨S,b,T,he,hb,hbM,hT,hloc⟩ := h
  let W := S.image fun i => i.val
  have hsub : W ⊆ V := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact i.property
  have hc : D.Y/M ≤ W.card := by
    rw [show W.card = S.card from card_image_of_injective S Subtype.val_injective]
    exact count_vertices hp hpos he
  have hperiod : B*M ≤ rate D.x s := by
    have h₁ := one_le_mul_of_one_le_of_one_le hM hR
    nlinarith only [hloss, h₁, one_le_mul_of_one_le_of_one_le hB hM,
      mul_le_mul_of_nonneg_left h₁ (show 0 ≤ B*M by positivity)]
  have hdata : ∀ u ∈ W, ∃ (l r d : ℕ) (ψ : ℕ → ℂ),
      u ≤ l ∧ r ≤ u+D.h ∧ 0 < d ∧ (d:ℝ) ≤ rate D.x s ∧
      Function.Periodic ψ d ∧ (∀ n, ‖ψ n‖ ≤ 1) ∧
      (D.h:ℝ) ≤ B*(1+8*(M*R)) * ‖∑ n ∈ Ico l r,
        (F D.S (mark D.U) D.j n : ℂ) * ψ n * (n:ℂ)^(((frequency T):ℂ)*Complex.I)‖ := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have hz := ha.xpos.trans_le (hv.extent i).1
    have hl : Local (P i) k b i.val (100*D.h) T (M*R) := by
      have h' := hloc i hi
      have h₁ : 0 < (D.h:ℝ) := ha.hpos
      change Local (P i) k b ((100*D.h:ℝ)*position D.h i.val) (100*D.h) T (M*R) at h'
      rw [position,mul_div_cancel₀ _ (by positivity : (100:ℝ)*D.h ≠ 0)] at h'
      exact h'
    obtain ⟨l,r,d,ψ,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ :=
      (hf i).local_score hz ha.pos hb (by positivity) hl D.S D.U D.j
    refine ⟨l,r,d,ψ,h₁,h₂,h₃,(h₄.trans
      (mul_le_mul_of_nonneg_left hbM (by positivity))).trans hperiod,h₅,h₆,?_⟩
    rw [mul_assoc]
    exact (hlarge i).corr.trans (mul_le_mul_of_nonneg_left h₇ (by positivity))
  choose! l r q ψ h₁ h₂ h₃ h₄ h₅ h₆ h₇ using hdata
  have ht := (frequency_bound T).trans ((mul_le_mul_of_nonneg_left hT
    (by norm_num : (0:ℝ) ≤ 8)).trans hfreq)
  have hu := har W (blocks_subset (D := D) hv hsub) (frequency T) ht l r q ψ
    (fun u hu => ⟨h₁ u hu,h₂ u hu⟩) (fun u hu => ⟨h₃ u hu,h₄ u hu⟩) h₅ h₆
  have hl := sum_le_sum h₇
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hl
  have hn : 0 < (D.h:ℝ) := ha.hpos
  have hX : 0 < (D.X:ℝ) := by exact_mod_cast ha.xpos
  have hend : (D.X:ℝ)/(100*M) ≤ B*(1+8*(M*R))*(D.X/rate D.x s) := by
    calc
      _ = D.Y/M*(D.h:ℝ) := by rw [Scene.Y,height,position];field_simp
      _ ≤ W.card*(D.h:ℝ) := mul_le_mul_of_nonneg_right hc hn.le
      _ ≤ _ := hl.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (Terminal.rate_pos ..)] at hend
  linarith only [mul_lt_mul_of_pos_left hloss hX,hend]

end Chowla.Abelian
end
end

-- Chowla.Vertical.Test
/-! # A central character visible in a terminal niltest -/

noncomputable section
noncomputable section
open OAI.Erdos3
open scoped TensorProduct
namespace Chowla.Terminal
open Direct

/-- The central action is nontrivial on the observable. No chosen
presentation of the character is required in subsequent steps. -/
def VerticalTest {s d : ℕ} {G : Geometry s d} (T : Nil G) : Prop :=
  ∃ z : G.model.RealGroup,
    z.coord ∈ (LieAlgebra.center ℚ G.L).toSubmodule.baseChange ℝ ∧
    (∀ x, Commute z x) ∧ ∃ c : ℂ, c ≠ 1 ∧
      ∀ x, T.observable (z • x) = c * T.observable x

end Chowla.Terminal
end
end

-- Chowla.Vertical.Selection
noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

variable {s d : ℕ} {G : Geometry s d} {D : Scene} {u : ℕ}
  {p q T U M : ℝ} {f : Word} {J : Type*} [Fintype J]

theorem mass_bound (D : Scene) (u : ℕ) :
    (∑ n ∈ Ico u (u+D.h), ‖(@Band.F _ (Chowla.Signal.profile D.sig) D.S (Band.mark D.U) D.j n : ℂ)‖) ≤ D.massAt u := by
  apply sum_le_sum
  intro n _
  let _ := Chowla.Signal.profile (D.sig)
  rw [Band.F,mul_assoc,← Complex.ofReal_mul,mul_comm (Band.mark D.U n),← weight,
    norm_mul,Complex.norm_of_nonneg (weight_nonneg D.S D.U D.j n)]
  exact mul_le_of_le_one_left (weight_nonneg ..) (signalAt_bound n)

theorem large_component (hd : 0 < D.h) (ht : 1 ≤ T) (hm : 0 < M)
    (hj : (Fintype.card J:ℝ) ≤ M) (hu : 2 * T * M ≤ U)
    (hl : D.Large T u f) (g : J → Word)
    (he : ∀ n, ‖(∑ j, g j n) - f n‖ ≤ 1/(2*T)/2)
    (hs : ∀ j, Supported u D.h (g j)) (hb : ∀ j, UnitTest (g j)) :
    ∃ j, D.Large U u (g j) := by
  have ht' := zero_lt_one.trans_le ht
  have hδ : 0 < 1/(2*T) := by positivity
  have hB : 0 < 2*(D.h:ℝ) := by positivity
  have heq : 1/(2*T) * (2*D.h) = (D.h:ℝ)/T := by field_simp
  have h₁ : 1/(2*T) * (2*D.h) ≤ D.sizeAt u f := by
    rw [heq, div_le_iff₀ ht',mul_comm]
    exact hl.corr
  obtain ⟨j,hj'⟩ := weighted_component (Ico u (u+D.h))
    (fun n => (@Band.F _ (Chowla.Signal.profile D.sig) D.S (Band.mark D.U) D.j n : ℂ)) f g hδ hB hm hj
      ((mass_bound D u).trans hl.mass) (fun n _ => he n) h₁
  refine ⟨j,hs j,hb j,hl.mass,?_⟩
  rw [heq, div_div, div_le_iff₀ (by positivity), mul_comm, show T * (2*M) = 2*T*M by ring] at hj'
  exact hj'.trans (mul_le_mul_of_nonneg_right hu (Scene.size_nonneg D u (g j)))

theorem many_component (hd : 0 < D.h) (hy : 0 < D.Y)
    (h : D.Many T (NativeTest G D.h p)) (hTU : T ≤ U) (hpq : p ≤ q)
    (hm : 0 < M) (hj : (Fintype.card J:ℝ) ≤ M) (hu : 2*T*M ≤ U)
    (P : J → Nil G → Prop)
    (hv : ∀ t : Nil G, t.ComplexityLE p → t.normBound ≤ 1 →
      ∃ V : J → Nil G, (∀ j, (V j).ComplexityLE q ∧ (V j).normBound ≤ 1 ∧ P j (V j)) ∧
        ∀ x, ‖(∑ j, (V j).eval x) - t.eval x‖ ≤ 1/(2*T)/2) :
    ∃ j : J, D.Many U (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ P j t) := by
  classical
  have hT := zero_lt_one.trans_le h.one
  have hA : T * (univ : Finset J).card ≤ U := by
    rw [card_univ]
    exact (mul_le_mul_of_nonneg_left hj hT.le).trans
      ((by nlinarith only [mul_pos hT hm] : T*M ≤ 2*T*M).trans hu)
  have hm' := h.partition (F:=fun j u f => ∃ t : Nil G, Native G D.h q u f t ∧ P j t)
    hy hTU hA
  suffices H : ∀ u, D.X ≤ u → u < 2*D.X → ∀ f, D.Large T u f → NativeTest G D.h p u f →
      ∃ j ∈ (univ:Finset J), ∃ g, (∃ t : Nil G, Native G D.h q u g t ∧ P j t) ∧
        D.Large U u g by
    obtain ⟨j,_,h'⟩ := hm' H
    exact ⟨j,h'⟩
  rintro u _ _ f hl ⟨t,ht⟩
  obtain ⟨V,hV,herr⟩ := hv t ht.complexity ht.norm
  obtain ⟨a,b,m,ha,hab,hb,hm₀,hmp,ψ,hψ,hψ',hf⟩ := ht.data
  let g (j : J) (n : ℕ) : ℂ := if n ∈ Ico a b then ψ n * (V j).eval (fun _ => n) else 0
  have hnorm (j : J) (n : ℕ) : ‖ψ n * (V j).eval (fun _ => n)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hψ' n)).trans (((V j).norm_eval_le _).trans
      (by simpa using NNReal.coe_le_coe.mpr (hV j).2.1))
  have hs (j : J) : Supported u D.h (g j) := by
    intro n hn
    have h₁ : n ∈ Ico a b := by by_contra h₁; exact hn (ite_eq_right h₁)
    exact ⟨ha.trans (mem_Ico.mp h₁).1,(mem_Ico.mp h₁).2.trans_le hb⟩
  have hunit (j : J) : UnitTest (g j) := by
    intro n
    simp only [g]
    split
    · exact hnorm _ _
    · simp
  have he (n : ℕ) : ‖(∑ j, g j n) - f n‖ ≤ 1/(2*T)/2 := by
    by_cases hn : n ∈ Ico a b
    · simp only [g,hf n,ite_eq_left hn,← mul_sum, ← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hψ' n)).trans (herr _)
    · simp only [g,hf n,ite_eq_right hn, sum_const_zero, sub_zero, norm_zero]
      positivity
  obtain ⟨j,hj'⟩ := large_component hd h.one hm hj hu hl g he hs hunit
  exact ⟨j,mem_univ _,g j,⟨V j,⟨(hV j).1,(hV j).2.1,a,b,m,ha,hab,hb,hm₀,
    hmp.trans (exp_le_exp.mpr hpq),ψ,hψ,hψ',fun _ => rfl⟩,(hV j).2.2⟩,hj'⟩

end Chowla.Vertical
end
end
