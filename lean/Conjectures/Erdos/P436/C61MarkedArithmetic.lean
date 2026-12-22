import Mathlib
import Conjectures.Erdos.P436.C58Gram
import Conjectures.Erdos.P436.C60Terminal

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

-- Chowla.MarkedArithmetic.SceneBounds
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real Filter
open Chowla.Terminal Chowla.Ladder Chowla.MarkedGraph

variable {a b B C : ℝ} {D : Scene} {j : ℕ}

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

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.SceneRange
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real Filter
open Chowla.Terminal Chowla.Ladder Chowla.MarkedGraph

variable {a b B C : ℝ} {D : Scene} {i j n : ℕ}

lemma SceneBounds.ranges (h : SceneBounds D j) (hi : i ≤ j+1)
    (hn : exp (exp (7*log (R D.x))) ≤ n)
    {N : ℝ} (hn₀ : 1 ≤ N) (hn₁ : N ≤ 2*D.Q) :
    Range i n D.P 2 ((R D.x)^5) N (log D.h) (log (R D.x)) := by
  have hr : 0 < R D.x := zero_lt_one.trans_le h.rad
  have hp : 1 ≤ (D.P:ℝ) := h.inner.ppos
  have hpq : (D.P:ℝ) ≤ D.Q := Nat.cast_le.mpr h.order
  have hh : 1 ≤ (D.h:ℝ) := hp.trans (hpq.trans (Nat.cast_le.mpr h.width))
  have hi' : (i:ℝ) ≤ (j:ℝ)+1 := by exact_mod_cast hi
  refine ⟨h.large,?_,hp,?_,by norm_num,le_rfl,h.inner.hpos,?_,hn₀,hn₁.trans h.capQ,
    log_nonneg hh,?_,hn⟩
  · linarith only [hi',h.slots,h.large]
  · exact (show (D.P:ℝ) ≤ 2*D.Q by linarith only [hp,hpq]).trans h.capQ
  · have he : (R D.x)^5 = exp (5*log (R D.x)) := by
      rw [show (5:ℝ)=↑(5:ℕ) by norm_num,exp_nat_mul,exp_log hr]
    rw [he]
    exact exp_le_exp.mpr (by linarith only [h.large])
  · exact (log_le_iff_le_exp (zero_lt_one.trans_le hh)).mpr h.capH

lemma SceneBounds.cofactor (h : SceneBounds D j) :
    Range j (length D.X D.Q) D.P 2 ((R D.x)^5) (2*D.P) (log D.h) (log (R D.x)) := by
  have hp := h.inner.ppos
  have hpq : (D.P:ℝ) ≤ D.Q := Nat.cast_le.mpr h.order
  apply h.ranges (by omega) _ (by linarith only [hp]) (by linarith only [hpq])
  have hq : 0 < (D.Q:ℝ) := by linarith only [hp,hpq]
  apply le_trans _ (Nat.le_ceil _)
  rw [le_div_iff₀ hq]
  exact h.volume.trans (by linarith only [Nat.cast_nonneg D.X (α:=ℝ)])

lemma SceneBounds.joint (h : SceneBounds D j) :
    Range (j+1) D.X D.P 2 ((R D.x)^5) (2*D.Q) (log D.h) (log (R D.x)) := by
  have hq := h.inner.ppos.trans (Nat.cast_le.mpr h.order)
  apply h.ranges le_rfl _ (by linarith only [hq]) le_rfl
  exact (le_mul_of_one_le_right (exp_pos _).le hq).trans h.volume

theorem scene_nu (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C) (j : ℕ) :
    ∀ᶠ D in scenes a b B C j, BandBounds D.S D.P D.P ((R D.x)^5) ∧
      exp (exp (log (R D.x))/log (R D.x)) ≤ D.P ∧
      Range j (length D.X D.Q) D.P 2 ((R D.x)^5) (2*D.P) (log D.h) (log (R D.x)) := by
  filter_upwards [scene_bounds ha hb hB hC j] with D h
  exact ⟨h.inner,h.psave,h.cofactor⟩

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Scene
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real Filter
open Chowla.Terminal Chowla.Ladder Chowla.MarkedGraph Chowla.Levels

variable {a b B C : ℝ} {D : Scene} {j : ℕ}

lemma massAt_sub (D : Scene) (u : ℕ) :
    D.massAt u - D.h = ∑ i ∈ range D.h,
      (Band.ν D.S D.j (u+i)*Band.mark D.U (u+i)-1) := by
  rw [Scene.massAt,blockMass,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,
    sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  rfl

/-- The global mass discrepancy is negligible on every terminal scene. -/
theorem massError (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (_hj : 1 ≤ j) :
    ∀ᶠ D in scenes a b B C j, D.MassError (1/(R D.x)^2) := by
  obtain ⟨F,hF,hslide⟩ := uniform_joint
  filter_upwards [scene_bounds ha hb hB hC j,window,
    log_rad_tendsto.eventually (tests_pow 4 F 3 (by norm_num) hF le_rfl)] with D h hw ht
  have hh : 0 < (D.h:ℝ) := zero_lt_one.trans_le
    (h.inner.ppos.trans (Nat.cast_le.mpr (h.order.trans h.width)))
  have he := hslide h.inner h.outer (Nat.cast_le.mpr h.order) h.separate j h.joint
    ht.zero_period h.psave (Nat.cast_le.mpr (h.order.trans h.width)) (exp_log hh).ge D.X
  unfold Scene.MassError
  simp only [massAt_sub,hw.2]
  rw [two_mul D.X]
  apply he.trans
  have hsmall := exp_saving _ h.large
  rw [exp_log (zero_lt_one.trans_le h.rad)] at hsmall
  linarith only [mul_le_mul_of_nonneg_right hsmall
    (show (0:ℝ) ≤ D.X * (D.h:ℝ) by positivity)]

end Chowla.MarkedArithmetic
end
end

-- Chowla.Horizontal.Approx
/-! # A rational horizontal approximation on the original interval -/

noncomputable section

open OAI.Erdos3 Finset
open scoped TensorProduct

namespace Chowla.Horizontal
open Direct Terminal PrimeTwist.Spectrum

variable {s d : ℕ} {G : Geometry s d}

/-- A rational polynomial of degree at most A approximates the
horizontal component of the original orbit throughout the block.
Only the common denominator needs bounding. -/
def Approx (χ : G.L →ₗ[ℚ] ℚ) (T : Nil G) (A u h : ℕ) (V : ℝ) : Prop :=
  ∃ D : ℕ → ℤ, ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ V ∧
    ∀ n ∈ Ico u (u+h), |(m : ℝ) *
      Subdirect.realForm χ (G.model.filtration.realification.polynomialOrbitEval
        (fun _ : Unit => 1) (fun _ => (n : ℤ)) T.orbit).coord - rightEval A D n| ≤ V

theorem Approx.mono {χ : G.L →ₗ[ℚ] ℚ} {T : Nil G} {A u h : ℕ} {V W : ℝ}
    (hA : Approx χ T A u h V) (hVW : V ≤ W) :
    Approx χ T A u h W := by
  obtain ⟨D,m,hm,hv,he⟩ := hA
  exact ⟨D,m,hm,hv.trans hVW,fun n hn => (he n hn).trans hVW⟩

end Chowla.Horizontal
end

-- Chowla.Forbidden.Native
/-! # Forbidden labels for the polynomial orbits of the selected tests -/

noncomputable section
noncomputable section
open Finset Module OAI.Erdos3
open scoped TensorProduct
namespace Chowla.Forbidden
open Direct Terminal Lift MarkedGraph

variable {s d A : ℕ} {G : Geometry s d} {ι : Type*}

/-- Real interpolation of the original orbit evaluated by a horizontal form. -/
def orbit (χ : G.L →ₗ[ℚ] ℚ) (T : Nil G) (t : ℝ) : ℝ :=
  Subdirect.realForm χ (G.model.filtration.realification.polynomialOrbitRealEval
    (fun _ : Unit => 1) (fun _ => t) T.orbit).coord

theorem orbit_nat (χ : G.L →ₗ[ℚ] ℚ) (T : Nil G) (n : ℕ) :
    orbit χ T n = Subdirect.realForm χ
      (G.model.filtration.realification.polynomialOrbitEval
        (fun _ : Unit => 1) (fun _ => (n:ℤ)) T.orbit).coord := by
  unfold orbit
  rw [← NilpotentLieFiltration.polynomialOrbitRealEval_integer]
  simp only [Int.cast_natCast]

theorem Approx.horizontal {χ : G.L →ₗ[ℚ] ℚ} {T : Nil G} {z h : ℕ} {K : ℝ}
    (a : Approx A (orbit χ T) z h K) :
    Horizontal.Approx χ T A z h K := by
  obtain ⟨D,m,hm,hk,ht⟩ := a.on_block
  exact ⟨D,m,hm,hk,fun n hn => by rw [← orbit_nat]; exact ht n hn⟩

variable [Fintype ι] {E : Edges ι} {z : ι → ℕ}
  {f : ι → ℕ → ℂ} {U : Finset ℕ} {X h : ℕ} {Q δ K : ℝ}

/-- Every bounded nonzero horizontal character is excluded from the
cofactor comparison on both sides of a retained edge. -/
def Safe (E : Edges ι) (z : ι → ℕ) (T : ι → Nil G) (A h : ℕ) (K Q : ℝ) : Prop :=
  ∀ ⦃i l p q⦄, (p,q) ∈ E i l → ∀ χ ∈ forms G.model.basis ⌊K⌋₊,
    ¬Cofactor A (orbit χ (T i)) (z i) h K Q q ∧
    ¬Cofactor A (orbit χ (T l)) (z l) h K Q p

theorem intrinsic (a : Graph E z f U X h Q δ) (hδ : 0 ≤ δ) (T : ι → Nil G)
    (hK : 0 ≤ K)
    (hr : (2*Q)^4 * max 1 (Poly.interpolation A * (2*K)) < h)
    (hc : 32 * (labelBound d ⌊K⌋₊ : ℝ) ≤ δ * U.card) :
    (∃ χ ∈ forms G.model.basis ⌊K⌋₊, ∃ V : Finset ι,
      δ * height X h < 16 * (formBound d ⌊K⌋₊ : ℝ) * V.card ∧
      ∀ i ∈ V, Horizontal.Approx χ (T i) A (z i) h K) ∨
    (∃ E' : Edges ι, E' ≤ E ∧ Graph E' z f U X h Q (δ/2) ∧
      Safe E' z T A h K Q) := by
  rcases dichotomy a hδ G.model.basis (fun χ i => orbit χ (T i)) hK hr hc with
    ⟨χ,hχ,V,hv,hV⟩ | ⟨E',hs,hg,he⟩
  · exact .inl ⟨χ,hχ,V,hv,fun i hi => (hV i hi).horizontal⟩
  right
  refine ⟨E',hs,hg,?_⟩
  intro i l p q hm χ hχ
  exact ⟨(he hm χ hχ).2.2,(he (hg.balanced hm) χ hχ).2.2⟩

end Chowla.Forbidden
end
end

-- Chowla.Pair.Statement
noncomputable section
noncomputable section
open Finset
namespace Chowla.Pair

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

end Chowla.Pair
end
end

-- Chowla.Forbidden.Statement
/-! # The single-edge obstruction required by the terminal descent -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Real
open scoped TensorProduct
namespace Chowla.Forbidden
open Direct Terminal StepDrop Pair MarkedGraph

/-- A horizontal character annihilating the middle factor of a projected
comparison approximates the corresponding orbit throughout its cofactor window. -/
def AlignedBound (s C : ℕ) : Prop :=
  ∀ {d : ℕ} {G : Geometry s d} {u h b q : ℕ} {Q p : ℝ}
    {i : Bool} {T : Nil G} {χ : G.L →ₗ[ℚ] ℚ}
    {K : LieSubalgebra ℚ (Bool → G.L)} {g : JointPath G},
    0 ≤ p → (d:ℝ) ≤ p → 0 < Q → Q ≤ (q:ℝ) → 0 < h →
    u ≤ q*b → q*b < u+h → Subdirect.Horizontal χ →
    (∀ j, rationalLogHeight (χ (G.model.basis j)) ≤ (p+2)^30) →
    (∀ x ∈ realificationLieSubalgebra K, Subdirect.realForm χ
      (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i) x) = 0) →
    Split (square G) g K (width h Q) p → Aligned G g i b q T →
    Cofactor s (orbit χ T) u h (exp ((p+C)^C)) Q q

end Chowla.Forbidden
end
end

-- Chowla.PrimeTwist.NormalizedGeometry
/-!
# The geometric assertion in normalized coordinates

All hypotheses are on the original balanced graph and explicit
polynomial comparisons. The coefficient corrections, successive
lifts and final rational approximants are constructed internally.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift Chowla ErdosGRH

universe u v

theorem eventually_normalized_geometry (hGRH : DirichletLNonvanishingRightOfHalf)
    (r N b : ℕ) (hb : 1 ≤ b) :
    ∃ (C : ℕ) (c : ℝ), 1 ≤ C ∧ 0 < c ∧
    ∀ᶠ Y : ℝ in atTop,
    ∀ {α : Type u} {ι : Type v} [Fintype α] [Fintype ι] [DecidableEq ι]
      (B : Bracket α) (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ)
      (W : α → ℝ) (Q h D K T : ℝ) (E : Edges ι),
      Fintype.card α = r →
      Real.log Y ^ 1000000 ≤ Q → Q^3 ≤ Y → Q^20 ≤ h → h ≤ Y →
      2 ≤ T → T ≤ ((dyadicPrimes Q).card:ℝ)^c →
      1 ≤ K → K ≤ T → B.Bounded D → D ≤ T → (∀ t, |W t| ≤ Y^b) →
      Positions E X (dyadicPrimes Q) Y Q → Balanced E →
      Y * ((dyadicPrimes Q).card:ℝ)^2 ≤ T * countEdges E univ univ →
      (∀ i, HorizontalControl W N (sampleDegree N b) K h Y (X i) (v i)) →
      (∀ ⦃i j p q⦄, (p,q) ∈ E i j → ∃ c A,
        Nonempty (PolynomialEdge B N (v i) (v j) (z i) (z j) p q c A K (h*X i/q) (h/Q))) →
      LocalForm N h X v (T^C) ∧ max 1 (Poly.interpolation N * T^C) < h := by
  obtain ⟨A,hA,ha⟩ := CentralLift.Charts.polynomial_inputs.{v,u} r N
  obtain ⟨L,hL⟩ := local_form_bound.{u,v} r N b
  let C := A * (L+1)
  have hac : A ≤ C := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hc : 1 ≤ C := by omega
  refine ⟨C,geometryCut r C,hc,geometryCut_pos r hc,?_⟩
  filter_upwards [eventually_concrete_geometry.{u,v} hGRH r N b hb,
    eventually_scale hGRH, Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (Poly.interpolation N))] with Y hg hs hi
  intro α ι _ _ _ B X v z W Q h D K T E hr hQ₁ hQ₂ hh hh' ht hT hK hk hB hD hW
    hp hsym hm hv he
  have hs := hs Q hQ₁ hQ₂
  have hh₁ : Q ≤ h := (le_self_pow₀ hp.hQ (show 20 ≠ 0 by decide)).trans hh
  have h₀ := hp.qpos.trans_le hh₁
  let G := initialCharts N v z hp hB h₀
  let _ := nonempty_positions hp hs.npos hm
  have htc := geometryCut_power hs hc ht hT
  obtain ⟨h₁,h₂,h₃⟩ := power_inputs hs hc hb ht htc
  have ht₁ : 1 ≤ T := by linarith
  have hta : T ≤ T^A := le_self_pow₀ ht₁ (by omega)
  have hAc := pow_le_pow_right₀ ht₁ hac
  have hK₀ := zero_le_one.trans hK
  specialize ha G E K T Y hr rfl ht hK₀ hk hD hs (hAc.trans h₁) hh hp hm
  obtain ⟨hd,hd',hj,hl,hm',hlong,hload,hheight,hacc⟩ := ha
  have hG : G.Input K E := he
  refine ⟨?_,output_radius hs N (hi.trans hs.log_q) hh htc⟩
  by_contra hn
  have hex := local_or_excludes (hheight.trans hAc) (hacc.trans hAc) hn
  obtain ⟨V,hV⟩ := hg G W _ K E hr rfl rfl rfl hQ₁ hQ₂ hd hd' hj hl hp hsym hm'
    hh₁ hh' hK (hk.trans h₂) (hD.trans h₃) hW hG hlong hload hex hv
  have hform := hL D K h _ Y (T^A) X v V (ht.trans hta) hB.nonneg (hD.trans hta) hK₀
    (hk.trans hta) hd hd' (inv_inv _).le hp.ypos hV
  apply hn
  apply hform.mono
  rw [← pow_mul]
  exact pow_le_pow_right₀ ht₁ (Nat.mul_le_mul_left A (Nat.le_succ _))

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.SupportedGeometry
/-!
# Recovering the unnormalized form on a prescribed vertex set

The ambient graph may contain arbitrary other vertices. Only comparisons
and chart bounds on the specified subset enter the argument.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift Chowla ErdosGRH

variable {ι : Type*} {E : Edges ι} {P : Finset ℕ} {Y Q : ℝ} {X : ι → ℝ}

def supportedEdges (E : Edges ι) (S : Finset ι) : Edges (↥S) :=
  fun i j => E i j

theorem supported_mass (E : Edges ι) (S : Finset ι) :
    countEdges (supportedEdges E S) univ univ = countEdges E S S := by
  unfold countEdges supportedEdges
  rw [sum_coe_sort S (fun i => ∑ j : ↥S, (E i j).card)]
  congr 1
  exact sum_congr rfl fun i _ => sum_coe_sort S (fun j => (E i j).card)

theorem supported_positions (hp : Positions E X P Y Q) (S : Finset ι) :
    Positions (supportedEdges E S) (fun i => X i) P Y Q :=
  ⟨hp.hY, hp.hQ, fun i => hp.scale i, fun i j hij =>
    hp.sep i j (fun h => hij (Subtype.ext h)), hp.primes, hp.band,
    fun {_ _ _ _} he => hp.labels he, fun {_ _ _ _} he => hp.loc he⟩

theorem supported_balanced (hb : Balanced E) (S : Finset ι) :
    Balanced (supportedEdges E S) := fun {_ _ _ _} he => hb he

universe u v

theorem eventually_supported_geometry (hGRH : DirichletLNonvanishingRightOfHalf)
    (r d b : ℕ) (hb : 1 ≤ b) :
    ∃ (C : ℕ) (c : ℝ), 1 ≤ C ∧ 0 < c ∧
    ∀ᶠ Y : ℝ in atTop,
    ∀ {α : Type u} {ι : Type v} [Fintype α]
      (B : Bracket α) (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ)
      (a : ℕ) (R : ι → ℕ → α → ℤ) (W : α → ℝ) (Q h D K T : ℝ)
      (E : Edges ι) (S : Finset ι),
      Fintype.card α = r →
      Real.log Y ^ 1000000 ≤ Q → Q^3 ≤ Y → Q^20 ≤ h → h ≤ Y →
      2 ≤ T → T ≤ ((dyadicPrimes Q).card:ℝ)^c →
      1 ≤ K → K ≤ T → B.Bounded D → D ≤ T → (∀ t, |W t| ≤ Y^b) →
      Positions E X (dyadicPrimes Q) Y Q → Balanced E →
      Y * ((dyadicPrimes Q).card:ℝ)^2 ≤ T * countEdges E S S →
      (∀ i ∈ S, HorizontalControl W (2*d) (sampleDegree (2*d) b) K h Y (X i)
        (Poly.normalVector d a (v i) (R i))) →
      (∀ ⦃i j p q⦄, i ∈ S → j ∈ S → (p,q) ∈ E i j → ∃ c A,
        Nonempty (PolynomialEdge B (2*d) (Poly.normalVector d a (v i) (R i))
          (Poly.normalVector d a (v j) (R j)) (z i) (z j) p q c A K (h*X i/q) (h/Q))) →
      ∃ i ∈ S, ∃ m : α → ℤ, m ≠ 0 ∧ (∀ t, |(m t : ℝ)| ≤ T^C) ∧
        ∃ D : ℕ → ℤ, ∀ s : ℝ, |s - h * X i| ≤ h →
          |(a:ℝ) * (∑ t, (m t : ℝ) * vectorEval d (v i) s t) - rightEval d D s| ≤ T^C := by
  obtain ⟨C,c,hC,hc,h⟩ := eventually_normalized_geometry.{u,v} hGRH r (2*d) b hb
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [h] with Y hg
  intro α ι _ B X v z a R W Q h D K T E S hr hQ₁ hQ₂ hh hh' ht hT hK hk hB hD hW
    hp hsym hm hv he
  rw [← supported_mass] at hm
  let v' := fun i : ↥S => Poly.normalVector d a (v i) (R i)
  obtain ⟨hf,hs⟩ := hg B (fun i : ↥S => X i) v' (fun i => z i) W Q h D K T
    (supportedEdges E S) hr hQ₁ hQ₂ hh hh' ht hT hK hk hB hD hW (supported_positions hp S)
    (supported_balanced hsym S) hm (fun i => hv _ i.property)
    (fun {i j _ _} h => he i.property j.property h)
  obtain ⟨i,m,hm⟩ := LocalForm.recover (v := fun i : ↥S => v i)
    (R := fun i => R i) (b := a) hf hs
  exact ⟨i,i.property,m,hm⟩

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Frequent
/-!
# From normalized comparisons to many raw horizontal obstructions

Normalize once. Every remaining dense induced graph then has a local
obstruction with the very same clearing multiplier. Delete all vertices
carrying one of these obstructions, and count the possible integral forms.
-/

noncomputable section
open Filter Finset Chowla.Lift Chowla.Lift.Poly ErdosGRH
namespace Chowla.PrimeTwist.Spectrum

universe u v

theorem eventually_frequent (hGRH : DirichletLNonvanishingRightOfHalf) (r d : ℕ)
    (hn : Normalization.{u,v} r d (sampleDegree (2*d) (d+3))) :
    Frequent.{u,v} r d := by
  obtain ⟨A,a,hA,ha,hn⟩ := hn
  obtain ⟨C,c,_,hc,hg⟩ :=
    eventually_supported_geometry.{v,u} hGRH r d (d+3) (by omega)
  let L := 4 + 2*C + (2*C+3)*r
  have hL : 0 < L := by unfold L; omega
  have hal : 0 < ((A*2 : ℕ):ℝ) := by positivity
  refine ⟨A*L,min a (c / ((A*2 : ℕ):ℝ)),Nat.mul_pos hA hL,
    lt_min ha (div_pos hc hal),?_⟩
  filter_upwards [hn,hg,eventually_scale hGRH] with Y hn hg hscale
  intro Q hQ₁ hQ₂ α ι _ _ _ _ B b₀ E x v z h T hr hp hb ht hT hh hh' hm hb₀ hb₁ hB he
  have hN : 1 ≤ ((dyadicPrimes Q).card:ℝ) := by linarith [(hscale Q hQ₁ hQ₂).n16]
  have hT' := hT.trans (Real.rpow_le_rpow_of_exponent_le hN (min_le_left _ _))
  obtain ⟨S,b,R,W,hb',hbk,hdiv,hsize,hW,hv,he'⟩ :=
    hn Q hQ₁ hQ₂ hr hp hb ht hT' hh hm hb₀ hb₁ he
  let K := T^A
  have ht₁ : 1 ≤ T := by linarith
  have htk : T ≤ K := le_self_pow₀ ht₁ hA.ne'
  have hk := ht.trans htk
  have hk₁ := ht₁.trans htk
  have hk₂ : K ≤ K^2 := le_self_pow₀ hk₁ (by norm_num)
  have hk' : K^2 ≤ ((dyadicPrimes Q).card:ℝ)^c := by
    have hT'' := hT.trans (Real.rpow_le_rpow_of_exponent_le hN (min_le_right _ _))
    have ht₂ := pow_le_pow_left₀ (zero_le_one.trans ht₁) hT'' (A*2)
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hN),div_mul_cancel₀ _ hal.ne',
      pow_mul] at ht₂
    exact ht₂
  let H := fun (i : α) (m : ι → ℤ) => ∃ D : ℕ → ℤ, ∀ s : ℝ, |s - h*x i| ≤ h →
    |(b:ℝ) * (∑ t, (m t:ℝ) * vectorEval d (v i) s t) - rightEval d D s| ≤ K^(2*C)
  have hs : ∀ U ⊆ S, Y * ((dyadicPrimes Q).card:ℝ)^2 ≤ K^2 * countEdges E U U →
      ∃ i ∈ U, ∃ m : ι → ℤ, m ≠ 0 ∧ (∀ t, |(m t:ℝ)| ≤ K^(2*C)) ∧ H i m := by
    intro U hU hu
    have hw := hg B x v (fun i => normalCenter B d b (v i) (z i) (R i)) b R W Q h T K (K^2)
      E U hr hQ₁ hQ₂ hh hh' (hk.trans hk₂) hk' hk₁ hk₂ hB (htk.trans hk₂) hW hp hb hu
      (fun i hi => hv i (hU hi)) (fun {_ _ _ _} hi hj h => he' (hU hi) (hU hj) h)
    simpa only [H,pow_mul] using hw
  obtain ⟨U,m,_,hu,hm₀,hmt,hmH⟩ :=
    common_of_supported hp.labelling hb hk hsize (2*C) H hs
  have hmass : K^(3+(2*C+3)*Fintype.card ι) ≤ T^(A*L) := by
    rw [hr,pow_mul T A L]
    exact pow_le_pow_right₀ hk₁ (by unfold L; omega)
  have hheight : K^(2*C) ≤ T^(A*L) := by
    rw [pow_mul T A L]
    exact pow_le_pow_right₀ hk₁ (by unfold L; omega)
  have hcost : K ≤ T^(A*L) := by
    rw [pow_mul T A L]
    exact le_self_pow₀ hk₁ hL.ne'
  refine ⟨U,b,m,hu.trans (mul_le_mul_of_nonneg_right hmass (Nat.cast_nonneg _)),
    hb',hbk.trans hcost,hdiv,hm₀,fun t => (hmt t).trans hheight,?_⟩
  intro i hi
  obtain ⟨D,hD⟩ := hmH i hi
  exact ⟨D,fun s hs => (hD s hs).trans hheight⟩

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.Prefix.Pooling
/-! # Pooling on one period for every suffix

The period below is used for integration only. In particular, no residue
from the other suffixes occurs in the stored word at a selected suffix.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Scheduled

variable {Q N : ℕ} {δ ξ ε : ℝ} {cut : Cut}
    {s : Bins.Supply Q} (a : Ready N Q ε) (x : Ascent.Books s cut δ)

theorem suffix_coprime (hQ : Large Q) (s : Bins.Supply Q) :
    (3 * cutoff Q).factorial.Coprime (StageBins.q (later s)) := by
  refine Nat.Coprime.prod_right fun i _ => Nat.Coprime.prod_right fun l _ =>
    Nat.Coprime.prod_right fun p hp => ?_
  obtain ⟨j⟩ := (inferInstance : Nonempty (Ascent.Post s))
  let j' : Ascent.Post s := Function.update j i l
  have hmem : p ∈ (chosen (later s) j' i).S := by
    have he : j' i = l := Function.update_self _ _ _
    rw [chosen, he]
    exact hp
  have hn := suffix_large hQ s j' p (mem_biUnion.mpr ⟨i,mem_univ i,hmem⟩)
  exact ((((later s i).bin l).hp p hp).coprime_factorial_of_lt hn).symm

/-- There is a common multiple of the old modulus, all suffix moduli and
all the prime bands. Sharing this multiple does not require the bands
for different suffixes to be disjoint. -/
theorem common_period (s : Bins.Supply Q) :
    ∃ M : ℕ, 0 < M ∧ (3*cutoff Q).factorial ∣ M ∧ StageBins.q (later s) ∣ M ∧
    ∀ j, ∀ p ∈ primes (Ascent.P s j), p ∣ M := by
  let D := (3*cutoff Q).factorial * StageBins.q (later s)
  let F := fun j => (2 * Ascent.P s j).factorial
  have hd : 0 < D := Nat.mul_pos (Nat.factorial_pos _) (StageBins.q_pos _)
  refine ⟨D * ∏ j, F j, Nat.mul_pos hd (prod_pos (fun j _ => Nat.factorial_pos _)),
    (dvd_mul_right _ _).trans (dvd_mul_right D _),
    (dvd_mul_left _ _).trans (dvd_mul_right D _), ?_⟩
  intro j p hp
  have hf : p ∣ F j :=
    Nat.dvd_factorial (mem_primes.mp hp).2.pos (mem_primes.mp hp).1.2.le
  exact (hf.trans (dvd_prod_of_mem F (mem_univ _))).trans (dvd_mul_left _ D)

include a x in
theorem Ready.band_ne (j : Ascent.Post s) : (primes (Ascent.P s j)).Nonempty := by
  have hc := a.comparison _ _ x.seed.capLo x.seed.capHi (cutoff_band a.large s j)
    (a.large.suffix_max s j)
  have hk : 0 < cutoff Q := (show 0 < 200 by decide).trans_le hc.length
  exact card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) hc.band_card))

include a in
theorem Ready.pool_prefix (hξ : 0 < ξ) (hu : 1 / u Q ≤ ξ^2)
    {Y : Obs} (hy : UnitBound Y) (b : Ascent.Pre s) :
    (∑ j, prior (later s) j * Ascent.err cut (128*Ascent.T s b) Y
      (Rows.lowerW (chosen (later s) j) (Ascent.old s x.A x.U x.V b) (Ascent.P s j))
      (x.lower b)) ≤
    4 * Ascent.err cut (128*Ascent.T s b) Y (Ascent.old s x.A x.U x.V b) (x.lower b) +
      12 * ξ := by
  obtain ⟨M,hM,hm,hq,hd⟩ := common_period s
  have : NeZero M := ⟨hM.ne'⟩
  have hc (j) (p) (hp : p ∈ primes (Ascent.P s j)) : (3*cutoff Q).factorial.Coprime p :=
    ((mem_primes.mp hp).2.coprime_factorial_of_lt
      ((top a.large.ranges (cutoff_band a.large s j)).trans_le (mem_primes.mp hp).1.1)).symm
  have htop := a.large.suffix_variance s hd (a.band_ne x)
  obtain ⟨j⟩ := (inferInstance : Nonempty (Ascent.Post s))
  let G := scale a.large s (cutoff_band a.large s j)
  have ht : 0 < 128 * Ascent.T s b := Nat.mul_pos (by decide) (G.time_pos b)
  have hh : 0 < Ascent.H s b := (G.time_pos b).trans_le (G.time_le b)
  have h := Rows.pooled_lower cut (Ascent.P s) (a.large.suffix_separate s) hm hq
    (suffix_coprime a.large s) (G.W_period (ofWeights x.seed) b)
    ((G.family (ofWeights x.seed)).W_nonneg b) (G.W_mean_le (ofWeights x.seed) hm b)
    hd hc (a.large.suffix_error s) htop hy ht hh (x.lower b)
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_iff).mpr ⟨hξ.le,hu⟩) (by norm_num)))

include a x in
theorem Ready.books_candidate {τ : ℝ} (hε : 0 < ε) (hδ : δ ≤ ε)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hK : 1 / (cutoff Q:ℝ) ≤ ξ)
    (hu : 1 / u Q ≤ ξ^2) (hs : 480 * rho Q (h Q) * radius Q ≤ ξ^3) (hτ : 0 < τ)
    (he : 250000 * (128 * (4 * ((e Q δ (h Q))^2 + τ) + 12*ξ) +
      128 * ((e Q δ (m Q))^2 + τ) + ξ) ≤ ε^2 / 8192) :
    Combine.Candidate cut ε N (ε^2/8192) := by
  apply a.select_books x hε hδ hξ hξ' hK hs
  filter_upwards [Ascent.eventually_unit cut, x.lower_err τ hτ, x.upper_err τ hτ]
    with Y hy hl hr
  exact (Rows.pooled_prices x Y ξ (a.pool_prefix x hξ hu hy) hl hr).trans he

end Scheduled

end Chowla.Prefix
end
end

-- Chowla.Prefix.Ordinary
/-! # Recovery on ordinary cutoffs

At each target accuracy choose the initial scale, then the two simultaneous
dictionaries, then a single prime band. The resulting ordinary prediction
has an unweighted sliding dictionary of the required size.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

theorem common_band (cut : Cut) : Combine.Supply cut := by
  intro ε hε N
  obtain ⟨Q, ξ, δ, τ, a, hξ, hξ', hK, hu, hs, _, hδ, hseed, hτ, he⟩ :=
    Sample.Schedule.select cut N hε
  obtain ⟨s⟩ := Bins.Supply.exists_supply a.large.ranges
  obtain ⟨x⟩ := Ascent.books s cut a.large hseed
  exact a.books_candidate x hε hδ hξ hξ' hK hu hs hτ he

theorem ordinary_recovery (u : Cut) : Law.Recovery u :=
  Combine.recovery (common_band u)

end Chowla.Prefix
end
end

-- Chowla.Projection.Stability
noncomputable section
open Filter Finset Real
open scoped ComplexConjugate
namespace Chowla

abbrev mirror (s : Signal) : Signal where
  value n := conj (@Signal.value s n)
  phase p := conj (@rot _ (Chowla.Signal.profile s) p)
  bound n := by rw [Complex.norm_conj]; exact @Signal.bound s n
  unit p := by rw [Complex.norm_conj]; exact @norm_rot _ (Chowla.Signal.profile s) p

lemma mirror_at (s : Signal) (n : ℕ) :
    @signalAt _ (Chowla.Signal.profile (mirror s)) n = conj (@signalAt _ (Chowla.Signal.profile s) n) := by
  change (if n = 0 then 0 else conj (@Signal.value s n)) =
    conj (if n = 0 then 0 else s.value n)
  by_cases hn : n = 0 <;> simp [hn]

namespace Ladder
open PrimeTwist.Spectrum

lemma mirror_tests {s : Signal} {A : ℕ} {x : ℝ} (h : @TestsAt _ (Chowla.Signal.profile s) A x) :
    @TestsAt _ (Chowla.Signal.profile (mirror s)) A x := by
  let _ := s.profile
  refine @TestsAt.mk _ (Chowla.Signal.profile (mirror s)) A x ?_ ?_
  · intro p hp hlog n
    rw [mirror_at,mirror_at,h.acts p hp hlog n,map_mul]
  intro k hk q hq hl χ t ht y hy hxy
  have hh := h.twist k hk q hl (χ.ringHomComp (starRingEnd ℂ)) (-t) (by simpa using ht)
    y hy hxy
  refine le_trans (le_of_eq (congrArg (fun r : ℝ => r * Terminal.rate x k) ?_)) hh
  rw [← Complex.norm_conj (∑ n ∈ Ioc 0 ⌊y⌋₊, @signalAt _ (Chowla.Signal.profile s) n *
    χ.ringHomComp (starRingEnd ℂ) n * (n:ℂ)^(((↑(-t):ℂ))*Complex.I)),map_sum]
  apply congrArg (fun z : ℂ => ‖z‖)
  refine sum_congr rfl fun n hn => ?_
  have h₀ : n ≠ 0 := (mem_Ioc.mp hn).1.ne'
  rw [mirror_at,← osc_log_nat t h₀,← osc_log_nat (-t) h₀,map_mul,map_mul,
    MulChar.ringHomComp_apply,starRingEnd_self_apply]
  simp only [osc,← Complex.exp_conj, map_mul,map_neg, Complex.conj_I,Complex.conj_ofReal,
    mul_neg,Complex.ofReal_neg,neg_mul,neg_neg]

theorem mirror_tendsto {X : ℕ → ℝ} {s : ℕ → Signal}
    (h : Tendsto (fun i => (⟨s i,X i⟩ : Spot)) atTop arrays) :
    Tendsto (fun i => (⟨mirror (s i),X i⟩ : Spot)) atTop arrays := by
  apply tendsto_iff_forall_eventually_mem.mpr
  intro S hS
  obtain ⟨A,hA⟩ := arrays_iff.mp (show ∀ᶠ d in arrays, d ∈ S from hS)
  have he : ∀ᶠ d in arrays, Budget A d := arrays_iff.mpr ⟨A,fun _ hh => hh⟩
  filter_upwards [h.eventually he] with i hi
  exact hA _ ⟨hi.1,fun a ha x hx hr hl => mirror_tests (hi.2 a ha x hx hr hl)⟩

theorem comparable {p : Spot → Prop} (hp : ∀ᶠ d in arrays, p d)
    {a b : ℝ} (ha : 0 < a) (_hb : 0 < b) :
    ∀ᶠ d in arrays, ∀ x : ℝ, a*d.x ≤ x → x ≤ b*d.x → p ⟨d.sig,x⟩ := by
  let C := max 1 (max a⁻¹ b)
  have hC : 1 ≤ C := le_max_left ..
  have hc := zero_lt_one.trans_le hC
  have he := shift_arrays_range hp 1 hc
  filter_upwards [he,base_large.eventually_gt_atTop C,
    (R_tendsto.comp base_large).eventually_ge_atTop (log C),
    (R_tendsto.comp base_large).eventually_ge_atTop (log 2)] with d hd hx hr hs x hl hu
  have hx' : C < d.x := hx
  have h₀ := hc.trans hx'
  have h₁ : d.x/C ≤ x := by
    apply le_trans _ hl
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right
      ((inv_le_comm₀ hc ha).mpr ((le_max_left ..).trans (le_max_right ..))) h₀.le
  have h₂ := hu.trans (mul_le_mul_of_nonneg_right
    ((le_max_right ..).trans (le_max_right ..) : b ≤ C) h₀.le)
  have ht := ((one_lt_div hc).mpr hx').trans_le h₁
  have h₃ := log_le_log (div_pos h₀ hc) h₁
  have h₄ := log_le_log (zero_lt_one.trans ht) h₂
  rw [log_div h₀.ne' hc.ne'] at h₃
  rw [log_mul hc.ne' h₀.ne'] at h₄
  change log C ≤ R d.x at hr
  change log 2 ≤ R d.x at hs
  apply hd _ h₁
  · have h₅ : log x ≤ 2*log d.x := by linarith [log_le_log hc hx'.le]
    have h₆ := log_le_log (log_pos ht) h₅
    rw [log_mul (by norm_num) (log_pos (hC.trans_lt hx')).ne'] at h₆
    unfold R at *
    linarith
  · rw [abs_le]; constructor <;> linarith

end Ladder
end Chowla
end

-- Chowla.LocalLift.Subgroup
/-! # One finite branch for a subgroup avoiding the kernel line

The subgroup is given by a small rational spanning family. The fixed
intrinsic model it determines supplies simultaneous projection bounds
and the initial lattice for every subsequent refinement. The global
pair list is selected before the local factorization is known.
-/

noncomputable section
noncomputable section

open OAI.Erdos3
open Real (exp exp_le_exp exp_lt_exp)
open scoped TensorProduct
namespace Chowla.LocalLift

open Transport (progression Quality cap cap_upper)
variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s d e k P H₀ H Q t C : ℕ} {p q ε : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

def latticeExponent (s : ℕ) := Classical.choose (lattice_children s)

lemma latticeExponent_two (s : ℕ) : 2 ≤ latticeExponent s :=
  (Classical.choose_spec (lattice_children s)).1

abbrev Table (hs : 1 ≤ s) (C : ℕ) (p q : ℝ) :=
  Limits s C (moveExponent hs) (affineExponent s) (latticeExponent s) p q

variable {hs : 1 ≤ s}

lemma Table.wy' (b : Table hs C p q) : b.w ≤ b.y :=
  (le_add_of_nonneg_right zero_le_one).trans b.wy

lemma Table.uz (b : Table hs C p q) : b.u ≤ b.z :=
  ((b.uw.trans (Table.wy' b)).trans b.yz)

lemma Table.uf (b : Table hs C p q) : b.u ≤ b.f :=
  ((Table.uz b).trans b.zj).trans b.jf

lemma Table.ux (b : Table hs C p q) : b.u ≤ b.x :=
  ((Table.uf b).trans b.fl).trans b.lx

lemma Table.wq (b : Table hs C p q) : b.w ≤ q :=
  (((((((Table.wy' b).trans b.yz).trans b.zj).trans b.jf).trans b.fl).trans b.lx).trans b.xq.le)

lemma Table.scales (b : Table hs C p q) (sc : Scales P H₀ H p) (hr : exp q ≤ H₀) :
    2 ≤ H ∧ 0 < P ∧ exp b.x < P := by
  have h₂ := (sc.ge.trans b.start).trans (Table.ux b)
  have h₀ : (2:ℝ) ≤ H₀ := by linarith [Real.add_one_le_exp q,b.xq]
  have hm : 2 ≤ H₀ := by exact_mod_cast h₀
  have hn : H₀ ≤ P := (Nat.le_self_pow (by decide : 2 ≠ 0) H₀).trans sc.prime
  exact ⟨hm.trans sc.length,by omega,((exp_lt_exp.mpr b.xq).trans_le hr).trans_le
    (Nat.cast_le.mpr hn)⟩


theorem subgroup_branch (b : Table hs C p q)
    (sc : Scales P H₀ H p) (hr : exp q ≤ H₀)
    (A : Data D B π (k+1) b.u)
    (hQ : 1 ≤ Q) (hq : (Q:ℝ) ≤ exp b.u) (ht : (t:ℝ) ≤ exp b.z)
    (hε : 0 ≤ ε) (g : Paths B.filtration)
    (K : LieSubalgebra ℚ L) {v : L} (hK : StepDrop.Small D K b.w)
    (hv : v ∉ K) (hπ : π v = 0) :
    let l := progression B.filtration.realification
    (A.orbit.problem l g (P*H) Q).Branch P (P*H) ε t 1
      (cap (moveExponent hs) b.j * ⌈exp b.x⌉₊) (Ranked s k P H q)
      (A.orbit.factors l g (P*H) Q (subgroupPaths D K)
        (Quality D.filtration D.basis H ⌈exp b.w⌉₊)) := by
  have hu := sc.ge.trans b.start
  have hu₁ : 1 ≤ b.u := by linarith
  have hu₀ := zero_le_one.trans hu₁
  have hw := hu₀.trans b.uw
  have hy := hw.trans (Table.wy' b)
  have hz := hy.trans b.yz
  have hj := hz.trans b.zj
  have hf := hj.trans b.jf
  have hx := hf.trans (b.fl.trans b.lx)
  have hzf := b.zj.trans b.jf
  have hyf := b.yz.trans hzf
  have hfx := b.fl.trans b.lx
  have hyx := hyf.trans hfx
  obtain ⟨hH,hP,hroom⟩ := Table.scales b sc hr
  have hH' : 0 < H := by omega
  have hh : 0 < (H:ℝ) := Nat.cast_pos.mpr hH'
  have hX : (⌈exp b.w⌉₊:ℝ) ≤ exp b.z :=
    (ceil_exp_le_exp_add_one hw).trans (exp_le_exp.mpr (b.wy.trans b.yz))
  have hbase : (cap (mapExponent s) b.z : ℝ) ≤ exp b.j :=
    (cap_upper (mapExponent s) hz).trans (exp_le_exp.mpr b.image)
  have hmove : (cap (moveExponent hs) b.j : ℝ) ≤ exp b.f :=
    (cap_upper (moveExponent hs) hj).trans (exp_le_exp.mpr b.move)
  have hadj : (cap (productExponent s) (pushedHeight s b.f) : ℝ) ≤ exp b.l :=
    (cap_upper (productExponent s) (hf.trans (pushedHeight_ge s hf))).trans
      (exp_le_exp.mpr b.correction)
  have hc : exp (power (moveExponent hs) b.j) ≤ H₀ :=
    (exp_le_exp.mpr ((((le_add_of_nonneg_right zero_le_one).trans b.move).trans
      hfx).trans b.xq.le)).trans hr
  obtain ⟨w,hs',hw'⟩ := hK
  obtain ⟨E,hfil,_,hE,he⟩ := Freeze.restricted_model D K w hs' hw
    (A.source.mono _ b.uw) hw'
  obtain ⟨F,eb,el,eg,em,ep,ei,eo⟩ := E
  change F = _ at hfil
  subst F
  let E : RationalFilteredNilmanifold K s (Module.finrank ℚ K) :=
    ⟨D.filtration.restrictLieSubalgebra K,eb,el,eg,em,ep,ei,eo⟩
  have hE' : E.GeometryComplexityLE b.y := hE.mono _ b.model
  have he' (i j) : rationalLogHeight (D.basis.repr (K.incl (E.basis i)) j) ≤ b.y :=
    (he i j).trans b.wy
  let A₀ := A.mono le_rfl (b.uw.trans (Table.wy' b))
  let A' := (A₀.restrict hy K hv hπ E rfl hE' he').mono le_rfl b.restriction
  let A₁ := A.mono le_rfl (Table.uz b)
  let A₂ := A₁.mono le_rfl hzf
  have hi : ∀ j, ∀ x ∈ E.filtration.layer j, K.incl x ∈ D.filtration.layer j :=
    fun _ _ h => h
  have comp : A.orbit.π.comp (subgroupPaths D K) =
      Direct.projectOrbit E.filtration B.filtration (π.comp K.incl) A'.layers :=
    projection_comp E.filtration D.filtration B.filtration K.incl π hi A.layers A'.layers
      (fun _ => rfl)
  have hctrl := Data.controlled hs (A'.mono le_rfl b.zj) sc.length sc.lower hc
    (ht.trans (exp_le_exp.mpr b.zj)) hbase
  rw [← comp] at hctrl
  have hcorrect := A₂.adjusts (A'.mono le_rfl hzf) (fun i j => (he' i j).trans hyf)
    hi hh (hX.trans (exp_le_exp.mpr hzf)) hmove
  refine Orbit.factor_branch (D := A.orbit) (ι := subgroupPaths D K) hctrl
    (fun _ _ h => quality_project A₁.source A₁.target (fun i j => A₁.height j i)
      A.layers hh.le hX h) hcorrect ?_
  intro z hout hz'
  have hrz := realizes_global A₂ (hu₁.trans (Table.uf b)) b.fl b.lift b.extend b.lx
    hH' hroom hmove hadj z hout
  exact (Classical.choose_spec (lattice_children s)).2 (A₂.mono le_rfl hfx)
    (hu₁.trans (Table.ux b)) hP hH' hQ (hq.trans (exp_le_exp.mpr (Table.ux b))) hε
    K hv hπ E rfl (hE'.mono _ hyx) (fun i j => (he' i j).trans hyx) g z hz'
    _ hrz q b.lattice

end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Positive
/-! # Positive-kernel induction for the intrinsic lift comparison

For a fixed ambient trajectory, the induction creates at most one
central quotient child and a finite family of children indexed by
small rational subgroups, projected pairs and lattice refinements.
Their exceptional sets are fixed before any row or test is specified.
-/

noncomputable section
noncomputable section

open OAI.Erdos3
open Real (exp exp_le_exp exp_lt_exp)
open scoped TensorProduct
namespace Chowla.LocalLift

open Transport (progression Quality cap)
open Law (primes)
open Minimax (subgroupBudget subgroup_step)
variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s d e k P H₀ H Q C t : ℕ} {p q T : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M} {hs : 1 ≤ s} {g : Paths B.filtration}


theorem adapted_node (crit : StepDrop.Criterion.{0} s C) (b : Table hs C p q)
    (sc : Scales P H₀ H p) (hr : exp q ≤ H₀)
    (A : Data D B π (k+1) b.u)
    (w : Fin d → ℕ) (hw : ∀ j, D.filtration.layer j =
      Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    (v : L) (hne : v ≠ 0) (hv : π v = 0) (hz : ∀ y : L, ⁅v,y⁆ = 0)
    (hsize : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ b.u)
    (hQ : 1 ≤ Q) (hq : (Q:ℝ) ≤ exp b.u) (hT : 1 ≤ T) (ht : T ≤ exp b.u)
    (hg : g ∈ A.orbit.π.range) :
    ∃ m : ℕ, 2*T*(m+1) ≤ exp q ∧
      (A.orbit.problem (progression B.filtration.realification) g (P*H) Q).Step
        (primes P) (P*H) (1/(2*T)) (1/(2*T)) m (Ranked s k P H q) := by
  let := D.metricSpace
  have hu := sc.ge.trans b.start
  have hu₀ : 0 ≤ b.u := by linarith
  have hj := hu₀.trans ((Table.uz b).trans b.zj)
  have hx := hu₀.trans (Table.ux b)
  have hsmall : (verticalSize b.u+C)^C = b.w := b.small
  have hroom : exp ((verticalSize b.u+C)^C) ≤ H := by
    rw [hsmall]
    exact ((exp_le_exp.mpr (Table.wq b)).trans hr).trans (Nat.cast_le.mpr sc.length)
  obtain ⟨hH,_,_⟩ := Table.scales b sc hr
  obtain ⟨t,ht₀,he,hbound,hcount⟩ :=
    charging (c := moveExponent hs) (w := b.w) hu₀ hj hx hT ht
  refine ⟨_,hcount.trans (exp_le_exp.mpr b.count),?_⟩
  have hT' := zero_lt_one.trans_le hT
  have hT₀ : 0 ≤ 1/(2*T) := by positivity
  have hmean := A.mean_branch (P := P) (H := H) (ε := 1/(2*T)) (T := t) hu₀
    hz hne hv hsize hQ hq hg b.mean
  let R (K : LieSubalgebra ℚ L) :=
    A.orbit.factors (progression B.filtration.realification) g (P*H) Q
      (subgroupPaths D K) (Quality D.filtration D.basis H ⌈exp b.w⌉₊)
  have hall := Minimax.dichotomy (P := P) crit A w hw v hz hu hsize hq hT ht hroom hH g
  dsimp only at hall
  rw [hsmall] at hall
  exact subgroup_step D v (hu.trans b.uw) (A.source.1.trans b.uw) R hmean
    (fun K hK hvK => subgroup_branch b sc hr A hQ hq
      (hbound.trans (exp_le_exp.mpr b.prime)) hT₀ g K hK hvK hv)
    hT' ht₀ he hall

theorem positive_node (crit : StepDrop.Criterion.{0} s C) (b : Table hs C p q)
    (sc : Scales P H₀ H p) (hr : exp q ≤ H₀)
    (A : Data D B π (k+1) p) (hinj : ¬Function.Injective π)
    (hQ : 1 ≤ Q) (hq : (Q:ℝ) ≤ exp p) (hT : 1 ≤ T) (ht : T ≤ exp p)
    (hg : g ∈ A.orbit.π.range) :
    ∃ m : ℕ, 2*T*(m+1) ≤ exp q ∧
      (A.orbit.problem (progression B.filtration.realification) g (P*H) Q).Step
        (primes P) (P*H) (1/(2*T)) (1/(2*T)) m (Ranked s k P H q) := by
  obtain ⟨D',w,hw,A',Q',hQ',hq',hg',hstep⟩ := Minimax.rebase A sc.ge hg hQ hq P H
  have hp : 0 ≤ p := by linarith [sc.ge]
  obtain ⟨v,hne,hv,hz,hsize⟩ := A'.central (by positivity) hinj
  obtain ⟨m,hm,hm'⟩ := adapted_node crit b sc hr (A'.mono le_rfl b.basis)
    w hw v hne hv hz (fun i => (hsize i).trans b.line) hQ'
    (hq'.trans (exp_le_exp.mpr b.basis)) hT (ht.trans (exp_le_exp.mpr b.start)) hg'
  exact ⟨m,hm,hstep _ _ _ _ hm'⟩

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] in
theorem Data.rank_zero (A : Data D B π k p) (hi : Function.Injective π) :
    Data D B π 0 p := by
  refine ⟨A.source,A.target,A.height,A.layers,?_⟩
  rw [LinearMap.ker_eq_bot.mpr (show Function.Injective π.toLinearMap from hi)]
  simp

theorem reduction (hs : 1 ≤ s) (hC : 2 ≤ C) (crit : StepDrop.Criterion.{0} s C)
    (k : ℕ) : ∃ m, 2 ≤ m ∧ Reduces s k m := by
  obtain ⟨t,ht,hzero⟩ := Comparison.zero s
  obtain ⟨m,hm,hbudget⟩ := limits s t C (moveExponent hs) (affineExponent s)
    (latticeExponent s) ht hC (moveExponent_two hs) (affineExponent_two s)
    (latticeExponent_two s)
  refine ⟨m,hm,?_⟩
  intro P H₀ H p T sc hT hT' hr E hE
  obtain ⟨hle,⟨b⟩⟩ := hbudget p sc.ge
  cases hE with
  | @intrinsic L M _ _ _ _ _ _ _ _ d e D B π A Q hQ hq g hg =>
    by_cases hi : Function.Injective π
    · exact Or.inl (Ranked.holds (.intrinsic (A.rank_zero hi) hQ hq hg) hzero sc hT hT'
        ((exp_le_exp.mpr hle).trans hr))
    exact Or.inr (positive_node crit b sc hr A hi hQ hq hT hT' hg)

theorem comparison_degree_zero (k : ℕ) :
    ∃ m, 2 ≤ m ∧ Comparison 0 k m := by
  obtain ⟨m,hm,h⟩ := Comparison.zero 0
  refine ⟨m,hm,?_⟩
  intro L M _ _ _ _ _ _ _ _ d e D B π p hp A P H₀ H Q T
    hP hH hQ hT hq ht hi lo hroom g hg
  have hzero (x : L) : x = 0 := by
    have hx : x ∈ D.filtration.layer 1 := by rw [D.filtration.one_eq_top]; exact Submodule.mem_top
    rw [show D.filtration.layer 1 = ⊥ from D.filtration.terminal] at hx
    simpa using hx
  have hπ : Function.Injective π := fun x y _ => (hzero x).trans (hzero y).symm
  exact h D B π p hp (A.rank_zero hπ) P H₀ H Q T hP hH hQ hT hq ht hi lo hroom g hg

theorem comparison_of_criterion (s k : ℕ)
    (h : ∃ C, 2 ≤ C ∧ StepDrop.Criterion.{0} s C) :
    ∃ m, 2 ≤ m ∧ Comparison s k m := by
  obtain ⟨C,hC,crit⟩ := h
  rcases Nat.eq_zero_or_pos s with rfl|hs
  · exact comparison_degree_zero k
  exact kernel_induction s (reduction hs hC crit) k

end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Theorem
/-! # Simultaneous comparison of actual residue averages with global lifts

The base trajectory is fixed in the image of a filtered homomorphism.
The simultaneous exceptions are uniform over the admissible tests,
the residue-wise polynomial lifts and the upper bound on the global
average. The exponent depends only on the step and a bound for the
dimension of the kernel.
-/

noncomputable section

namespace Chowla.LocalLift

theorem comparison (s k : ℕ) : ∃ m, 2 ≤ m ∧ Comparison s k m :=
  comparison_of_criterion s k (StepDrop.criterion.{0} s)

end Chowla.LocalLift
end

-- Chowla.Vertical.Statement
/-! # The three outcomes of vertical frequency extraction -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

/-- The original model is retained in the third branch. The smaller
model in the second branch is common to all retained locations. -/
def Reduction (s C : ℕ) : Prop :=
  ∀ {d : ℕ} {G : Geometry s d} {D : Scene} {p : ℝ},
    1 ≤ p → 0 < D.h → 0 < D.Y → G.model.GeometryComplexityLE p →
    D.Many (exp p) (NativeTest G D.h p) →
    let q := (p+C)^C
    D.Many (exp q) (fun u f => ∃ P, Chowla.Abelian.Test s D.h u (exp q) P f) ∨
    (∃ n < d, ∃ E : Geometry s n, E.model.GeometryComplexityLE q ∧
      D.Many (exp q) (NativeTest E D.h q)) ∨
    (¬(∀ x y : G.L, ⁅x,y⁆ = 0) ∧ Module.finrank ℚ (LieAlgebra.center ℚ G.L) = 1 ∧
      D.Many (exp q) (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ Terminal.VerticalTest t))

end Chowla.Vertical
end
end

-- Chowla.Waves.Plain
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Ladder

theorem Source.phased (A : Source) : Phased A.system := by
  rintro a ⟨w,hw,rfl⟩ t ht
  exact A.mem_system (Source.Piece.phase hw ht)

variable {W : Waves} {u h H x : ℕ} {b X : ℝ}

section
variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]

theorem peak_envelope (W : Waves) (u h : ℕ) :
    Sliding.Envelope W plain u h (peak W u h) := by
  intro a ha l r hl hr
  let f := cut l r a
  have hf : On u h f := by
    intro n hn
    have hv : l < n ∧ n ≤ r := by
      by_contra! hv
      simp [f,cut] at hn
      omega
    omega
  have he : corr plain a (Ioc l r) = corr plain f (Ico u (u+h)) := by
    unfold corr
    rw [← sum_subset (s₁:=Ioc l r) (s₂:=Ico u (u+h)) (by
      intro n hn
      rw [mem_Ioc] at hn
      rw [mem_Ico]
      omega) (fun n _ hn => by simp [f,cut,show ¬(l < n ∧ n ≤ r) from mt mem_Ioc.mpr hn])]
    exact sum_congr rfl fun n hn => by simp [f,cut,mem_Ioc.mp hn]
  rw [he]
  refine le_csSup ?_ ⟨f,W.restrict l r ha,hf,rfl⟩
  refine ⟨(h:ℝ),?_⟩
  rintro v ⟨g,hg,-,rfl⟩
  refine (norm_sum_le _ _).trans ?_

  refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun n _ => ?_).trans (by simp)
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (W.bound hg n)).trans (by
    exact signalAt_bound n)

theorem sum_peak_nat (hx : 0 < x) (hh : 0 < h) (hm : Ladder.mean W x h ≤ b) :
    ∑ u ∈ Ico x (2*x), peak W u h ≤ (x:ℝ)*h*b := by
  unfold Ladder.mean at hm
  rw [div_le_iff₀ (by positivity),mul_comm b] at hm
  exact hm

theorem sum_peak_real (hx : (h:ℝ) ≤ X) (hh : 0 < h) (hb : 0 ≤ b)
    (hm : Ladder.mean W ⌈X⌉₊ h ≤ b) :
    ∑ u ∈ points X (2*X), peak W u h ≤ X*h*(2*b) := by
  let x := ⌈X⌉₊
  have hX : (1:ℝ) ≤ X := by
    exact (show (1:ℝ) ≤ h by exact_mod_cast hh).trans hx
  have hx' : h ≤ x := by exact_mod_cast hx.trans (Nat.le_ceil X)
  have hi : ⌈2*X⌉₊ ≤ 2*x :=
    Nat.ceil_le.mpr (by push_cast; exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num))
  refine (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (le_refl x) hi)
    (fun i _ _ => peak_nonneg W i h)).trans ?_
  refine (sum_peak_nat (hh.trans_le hx') hh hm).trans ?_

  have hu : (x:ℝ) ≤ 2*X := by
    unfold x
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ X)]
  rw [show X * h * (2*b) = 2*X * h * b by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg h)) hb

theorem plain_best (hh : 0 < H) (hb : 0 ≤ b) {Y : ℝ} (hy : 48*(H:ℝ) ≤ Y)
    (hm : ∀ X : ℝ, Y/16 ≤ X → X ≤ 4*Y → Ladder.mean W ⌈X⌉₊ (3*H) ≤ b) :
    best W plain Y H 3 ≤ 768*b := by
  have he : Sliding.Estimate W plain Y (3*H) (2*b) := by
    refine ⟨fun u => peak W u (3*H),fun u => peak_nonneg ..,
      fun u _ => peak_envelope W u (3*H), fun X hx hx' => ?_⟩
    exact sum_peak_real (by push_cast; linarith) (by positivity) hb (hm X hx hx')
  refine best_le fun a ha hw => (Complex.re_le_norm _).trans ?_
  have h := he.aligned hh (by linarith) (by positivity) hw le_rfl ha
  linarith

end

def Local (u : Law.Cut) (W : Waves) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ᶠ h : ℕ in atTop,
    Across fun N X => @Ladder.mean _ (Chowla.Signal.profile (u.sig N)) W ⌈X⌉₊ h ≤ b

theorem plain_of_local {u : Law.Cut} {A : Source} (h : Local u A.system) : PlainDecay u A := by
  intro ε hε
  obtain ⟨D,hd⟩ := eventually_atTop.mp (h (ε/768) (by positivity))
  let H := D+1
  have hh : 0 < H := Nat.succ_pos D
  refine ⟨H,hh, ?_⟩
  intro a b ha hb
  filter_upwards [hd (3*H) (by unfold H; omega) (a/16) (4*b) (by positivity) (by positivity),
      Across.of_eventually (eventually_ge_atTop (48*(H:ℝ))) a b ha hb] with N hm ht Y hy hy'
  let _ := Chowla.Signal.profile (u.sig N)
  refine (plain_best (W := A.system) hh (by positivity : 0 ≤ ε/768) (ht Y hy hy') ?_).trans
    (by linarith)
  intro X hx hx'
  exact hm X (by linarith) (by linarith)

end Chowla.Wave
end
end
