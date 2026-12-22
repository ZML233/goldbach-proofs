import Mathlib
import Conjectures.Erdos.P436.C05Paths
import Conjectures.Erdos.P436.C10PrimeTwist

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

-- Chowla.OrbitNet.Grid
/-! # Covering a polynomially sensitive family of sequences

A bounded finite array of real parameters can be rounded simultaneously.
Polynomial growth of the coordinate sensitivity up to time h then costs
only logarithmically many bits in h and the target accuracy. -/

noncomputable section

noncomputable section
open Real
open scoped Classical

namespace Chowla.OrbitNet

variable {X ι : Type*} [Fintype ι] {M δ : ℝ}

omit [Fintype ι] in
private theorem scalar_labels (hδ : 0 < δ)
    (f : X → ℝ) (hf : ∀ x, |f x| ≤ M) :
    ∃ code : X → Fin (⌊2*M/δ⌋₊+1), ∀ x y, code x = code y → |f x - f y| ≤ δ := by
  let r (x : X) := (f x + M) / δ
  have hr (x : X) : 0 ≤ r x := div_nonneg (by linarith [(abs_le.mp (hf x)).1]) hδ.le
  have hu (x : X) : r x ≤ 2*M/δ := by
    refine div_le_div_of_nonneg_right ?_ hδ.le
    linarith [(abs_le.mp (hf x)).2]
  let c (x : X) : Fin (⌊2*M/δ⌋₊+1) := ⟨⌊r x⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (hu x))⟩
  have hd (x y : X) (h : c x = c y) : f x - f y ≤ δ := by
    have he : ⌊r x⌋₊ = ⌊r y⌋₊ := congrArg Fin.val h
    have hh := Nat.lt_floor_add_one (r x)
    rw [he] at hh
    have ht : r x - r y ≤ 1 := by linarith [Nat.floor_le (hr y)]
    rw [show r x - r y = (f x - f y)/δ by unfold r; rw [← sub_div]; ring,
      div_le_one hδ] at ht
    exact ht
  exact ⟨c,fun x y h => abs_le.mpr ⟨by linarith [hd y x h.symm], hd x y h⟩⟩

theorem array_labels (hM : 0 < M) (hδ : 0 < δ)
    (f : X → ι → ℝ) (hf : ∀ x i, |f x i| ≤ M) :
    ∃ n : ℕ, log n ≤ Fintype.card ι * log (2*M/δ+1) ∧
      ∃ code : X → Fin n, ∀ x y, code x = code y → ∀ i, |f x i - f y i| ≤ δ := by
  choose c hc using fun i => scalar_labels hδ (fun x => f x i) (fun x => hf x i)
  let N := ⌊2*M/δ⌋₊+1
  let tag (x : X) : ι → Fin N := fun i => c i x
  refine ⟨Fintype.card (ι → Fin N),?_,(Fintype.equivFin _) ∘ tag,?_⟩
  · have hn : 0 < N := Nat.succ_pos _
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log_pow]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply log_le_log (by positivity)
    unfold N
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  · intro x y h i
    have ht : tag x = tag y := (Fintype.equivFin _).injective h
    exact hc i x y (congrFun ht i)

/-- Parameter differences at scale δ permit an error A h^k δ in each
of the first h observations. -/
theorem polynomial_labels (v : X → ℤ → ℂ) (f : X → ι → ℝ)
    (hM : 0 < M) (hf : ∀ x i, |f x i| ≤ M) {A : ℝ} (hA : 1 ≤ A) (k : ℕ)
    (hs : ∀ (h : ℕ), 2 ≤ h → ∀ δ : ℝ, 0 < δ → ∀ x y,
      (∀ i, |f x i - f y i| ≤ δ) →
      ∀ t : ℕ, t < h → ‖v x t - v y t‖ ≤ A * (h:ℝ)^k * δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, log n ≤ C * (1 + log h + log (1/η)) ∧
        ∃ code : X → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h → ‖v x t - v y t‖ ≤ η := by
  let B := 2*M*A+1
  have ha := zero_lt_one.trans_le hA
  have hb : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have hb' := zero_lt_one.trans_le hb
  have hbl := log_nonneg hb
  let d := (Fintype.card ι : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨d*(log B + k + 1)+1,by positivity,?_⟩
  intro h hh η hη hη1
  have h1 : 1 ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
  have hh' := zero_lt_one.trans_le h1
  have hh1 : 1 ≤ 1/η := (one_le_div hη).mpr hη1
  let δ := η/(A*h^k)
  have hδ : 0 < δ := by unfold δ; positivity
  have ht : 2*M/δ+1 ≤ B*h^k*(1/η) := by
    calc
      _ ≤ 2*M/δ + (h:ℝ)^k*(1/η) := add_le_add le_rfl
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) hh1)
      _ = _ := by unfold B δ; field_simp
  obtain ⟨n,hn,c,hc⟩ := array_labels hM hδ f hf
  refine ⟨n,hn.trans ?_,c,?_⟩
  · refine (mul_le_mul_of_nonneg_left (log_le_log (by positivity) ht) hd).trans ?_
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow]
    have hhl := log_nonneg h1
    have hηl := log_nonneg hh1
    have he : log B + (k:ℝ) * log h + log (1/η) ≤
        (log B + k + 1) * (1 + log h + log (1/η)) := by
      nlinarith [mul_nonneg hbl hhl, mul_nonneg hbl hηl,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hηl]
    exact (mul_le_mul_of_nonneg_left he hd).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  · intro x y he t ht'
    refine (hs _ hh δ hδ x y (hc _ _ he) t ht').trans_eq ?_
    exact mul_div_cancel₀ η (by positivity)

end Chowla.OrbitNet
end
end

-- Chowla.OrbitNet.Trajectory
/-! # Polynomial trajectories in real coordinates

Here the dependence of the observable on the radius of the coordinate
box is allowed to be polynomial. This accommodates the BCH metric. -/

noncomputable section

noncomputable section
open Real Finset
open scoped BigOperators

namespace Chowla.OrbitNet

variable {X ι : Type*} [Fintype ι] {M : ℝ} {s h t : ℕ}

def trajectory (f : Fin (s+1) × ι → ℝ) (t : ℕ) (i : ι) :=
  ∑ j : Fin (s+1), (t:ℝ)^j.val * f (j,i)

omit [Fintype ι] in
theorem trajectory_bound (hh : 2 ≤ h) (ht : t < h)
    {f : Fin (s+1) × ι → ℝ} (hf : ∀ j, |f j| ≤ M) (i : ι) :
    |trajectory f t i| ≤ (s+1:ℝ)*(h:ℝ)^s*M := by
  have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin (s+1), (h:ℝ)^s*M := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t:ℝ)^j.val)]
      have hj : j.val ≤ s := by omega
      exact mul_le_mul ((pow_le_pow_left₀ (by positivity) (by exact_mod_cast ht.le) _).trans
        (pow_le_pow_right₀ hh' hj)) (hf _) (abs_nonneg _) (by positivity)
    _ = _ := by simp [mul_assoc]

omit [Fintype ι] in
theorem trajectory_close (hh : 2 ≤ h) (ht : t < h) {δ : ℝ}
    {f g : Fin (s+1) × ι → ℝ} (hf : ∀ j, |f j - g j| ≤ δ) (i : ι) :
    |trajectory f t i - trajectory g t i| ≤ (s+1:ℝ)*(h:ℝ)^s*δ := by
  have hfg := trajectory_bound hh ht (f := fun j => f j - g j) hf i
  simpa only [trajectory,mul_sub,sum_sub_distrib] using hfg

/-- A box of radius B contributes a factor of at most A B^r to the
observable error. Both the dimension and the degree are fixed. -/
theorem trajectory_labels (v : X → ℤ → ℂ) (f : X → Fin (s+1) × ι → ℝ)
    (hM : 0 < M) (hf : ∀ x j, |f x j| ≤ M) {A : ℝ} (hA : 0 ≤ A) (r : ℕ)
    (hv : ∀ x y (t : ℕ) (B ε : ℝ), 1 ≤ B → 0 < ε →
      (∀ i, |trajectory (f x) t i| ≤ B) → (∀ i, |trajectory (f y) t i| ≤ B) →
      (∀ i, |trajectory (f x) t i - trajectory (f y) t i| ≤ ε) →
      ‖v x t - v y t‖ ≤ A * B^r * ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, log n ≤ C * (1 + log h + log (1/η)) ∧
        ∃ code : X → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h → ‖v x t - v y t‖ ≤ η := by
  let L : ℝ := (s+1:ℝ)*M + 1
  have hL : 1 ≤ L := le_add_of_nonneg_left (by positivity)
  let A' := A*L^r*(s+1)
  have hL' := zero_lt_one.trans_le hL
  have ha : 0 ≤ A' := by unfold A'; positivity
  refine polynomial_labels v f hM hf (A := A'+1)
    (le_add_of_nonneg_left ha) (s*r+s) ?_
  intro h hh δ hδ x y hxy t ht
  have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
  have hh₀ := zero_lt_one.trans_le hh'
  have hb : 1 ≤ L*(h:ℝ)^s := one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ hh')
  have hu (z : X) (i : ι) : |trajectory (f z) t i| ≤ L*(h:ℝ)^s := by
    refine (trajectory_bound hh ht (hf z) i).trans ?_
    unfold L
    linarith only [pow_nonneg hh₀.le s]
  refine (hv x y t _ _ hb (by positivity : 0 < (s+1:ℝ) * (h:ℝ)^s * δ)
    (hu x) (hu y) (trajectory_close hh ht hxy)).trans ?_
  calc
    _ = A' * (h:ℝ)^(s*r+s) * δ := by
      unfold A'
      rw [pow_add, pow_mul, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)) hδ.le

end Chowla.OrbitNet
end
end

-- Chowla.OrbitNet.Coefficient
/-! # The real coordinate array of a vector polynomial -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial Finset
open scoped BigOperators Classical

namespace Chowla.OrbitNet

variable {V ι X : Type*} [AddCommGroup V] [Module ℚ V] {s : ℕ}

private theorem unit_single (α : Unit →₀ ℕ) : Finsupp.single () (α ()) = α := by
  apply Finsupp.ext
  intro i
  cases i
  simp

theorem univariate_sum (p : VectorPolynomial Unit ℚ V)
    (hp : DegreeLE (fun _ => 1) s p) :
    p = ∑ j : Fin (s+1), monomial (R := ℚ) (Finsupp.single () j.val)
      (coefficients p (Finsupp.single () j.val)) := by
  apply coefficients.injective
  rw [map_sum]
  ext α
  simp only [coefficients_monomial, Finsupp.finsetSum_apply]
  have hne (j : Fin (s+1)) (hj : j.val ≠ α ()) : Finsupp.single () j.val ≠ α := by
    intro h
    exact hj (by simpa using DFunLike.congr_fun h ())
  by_cases h : α () ≤ s
  · let i : Fin (s+1) := ⟨α (),by omega⟩
    rw [sum_eq_single i]
    · change coefficients p α = Finsupp.single (Finsupp.single () (α ()))
        (coefficients p (Finsupp.single () (α ()))) α
      rw [unit_single, Finsupp.single_eq_same]
    · intro j _ hj
      exact Finsupp.single_eq_of_ne (hne j (fun e => hj (Fin.ext e))).symm
    · simp
  · have hw : s < Finsupp.weight (fun _ : Unit => 1) α := by
      conv_rhs => rw [← unit_single α, Finsupp.weight_single]
      simpa using lt_of_not_ge h
    rw [hp _ hw]
    symm
    exact sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (hne j (by omega)).symm

variable [Module ℝ V]

def coeffArray (s : ℕ) (e : Module.Basis ι ℝ V) (p : VectorPolynomial Unit ℚ V)
    (j : Fin (s+1) × ι) : ℝ :=
  e.repr (coefficients p (Finsupp.single () j.1.val)) j.2

theorem eval_coordinates (e : Module.Basis ι ℝ V) (p : VectorPolynomial Unit ℚ V)
    (hp : DegreeLE (fun _ => 1) s p) (t : ℕ) (i : ι) :
    e.repr (eval (fun _ => ((t:ℤ):ℚ)) p) i = trajectory (coeffArray s e p) t i := by
  conv_lhs => rw [univariate_sum p hp]
  simp only [map_sum,Finsupp.finsetSum_apply,trajectory,coeffArray]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_monomial, Finsupp.prod_single_index (by simp), map_rat_smul, Finsupp.smul_apply,
    Rat.smul_def, Rat.cast_pow, Rat.cast_intCast, Int.cast_natCast]

/-- Sequence families represented by one polynomially Lipschitz
observable and uniformly bounded univariate vector polynomials. The
representatives can be chosen separately for every parameter. -/
theorem labels_of_representatives [Fintype ι] (e : Module.Basis ι ℝ V)
    (v : X → ℤ → ℂ) (F : V → ℂ) {A : ℝ} (hA : 0 ≤ A) (r : ℕ)
    (hF : ∀ x y : V, ∀ B ε : ℝ, 1 ≤ B → 0 < ε →
      (∀ i, |e.repr x i| ≤ B) → (∀ i, |e.repr y i| ≤ B) →
      (∀ i, |e.repr x i - e.repr y i| ≤ ε) → ‖F x - F y‖ ≤ A * B^r * ε)
    {M : ℝ} (hM : 0 < M)
    (hp : ∀ x : X, ∃ p : VectorPolynomial Unit ℚ V,
      DegreeLE (fun _ => 1) s p ∧ (∀ t : ℤ, v x t = F (eval (fun _ => (t:ℚ)) p)) ∧
      ∀ α : Unit →₀ ℕ, ∀ i : ι, |e.repr (coefficients p α) i| ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1/η)) ∧
        ∃ code : X → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h → ‖v x t - v y t‖ ≤ η := by
  choose p hdeg hval hcoeff using hp
  refine trajectory_labels v (fun x => coeffArray s e (p x)) hM
    (fun x j => hcoeff x _ _) hA r ?_
  intro x y t B ε hB hε hx hy hxy
  rw [hval, hval]
  refine hF _ _ _ _ hB hε ?_ ?_ ?_
  · intro i
    rw [eval_coordinates _ _ (hdeg x)]
    exact hx i
  · intro i
    rw [eval_coordinates _ _ (hdeg y)]
    exact hy i
  · intro i
    rw [eval_coordinates _ _ (hdeg x), eval_coordinates _ _ (hdeg y)]
    exact hxy i

end Chowla.OrbitNet
end
end

-- Chowla.OrbitNet.Orbit
/-! # Polynomial sequences on an arbitrary fixed filtered quotient -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial

namespace Chowla.OrbitNet

variable {V ι : Type*} [LieRing V] [LieAlgebra ℚ V] [Module ℝ V] {s : ℕ}
  (G : NilpotentLieFiltration V s) (Γ : Subgroup G.Group)

abbrev Orbit := G.PolynomialOrbit (fun _ : Unit => 1)

def point (g : Orbit G) (t : ℤ) : G.Group ⧸ Γ :=
  QuotientGroup.mk (G.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => t) g)

/-- The quotient has a bounded representative in polynomial coefficient
coordinates, with the same values at all integer times. -/
def Reduction (e : Module.Basis ι ℝ V) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ g : Orbit G, ∃ g' : Orbit G,
      (∀ t : ℤ, point G Γ g' t = point G Γ g t) ∧
      ∀ α : Unit →₀ ℕ, ∀ i : ι, |e.repr (coefficients g'.log α) i| ≤ M

/-- Pullback of the observable along the exponential chart followed by
the quotient projection. -/
def chart (F : G.Group ⧸ Γ → ℂ) (x : V) : ℂ :=
  F (QuotientGroup.mk (⟨x⟩ : G.Group))

theorem chart_labels [Fintype ι] (e : Module.Basis ι ℝ V) (F : G.Group ⧸ Γ → ℂ)
    (hr : Reduction G Γ e) {A : ℝ} (hA : 0 ≤ A) (r : ℕ)
    (hF : ∀ x y : V, ∀ B ε : ℝ, 1 ≤ B → 0 < ε →
      (∀ i, |e.repr x i| ≤ B) → (∀ i, |e.repr y i| ≤ B) →
      (∀ i, |e.repr x i - e.repr y i| ≤ ε) →
      ‖chart G Γ F x - chart G Γ F y‖ ≤ A * B^r * ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1/η)) ∧
        ∃ code : Orbit G → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h → ‖F (point G Γ x t) - F (point G Γ y t)‖ ≤ η := by
  obtain ⟨M,hM,hrep⟩ := hr
  refine labels_of_representatives (s := s) e (fun g t => F (point G Γ g t))
    (chart G Γ F) hA r hF hM ?_
  intro g
  obtain ⟨g',he,hcoeff⟩ := hrep g
  refine ⟨g'.log,g'.degreeLE,?_,hcoeff⟩
  intro t
  exact congrArg F (he t).symm

end Chowla.OrbitNet
end
end

-- Chowla.OrbitNet.Coordinates
/-! # Polynomial sensitivity on a rational BCH quotient

Right translation reduces the distance estimate to the group identity.
The degree of the bound in the size of the coordinate box is fixed, so
it contributes linearly to the logarithm of the number of labels. -/

noncomputable section

noncomputable section
open OAI.Erdos3 Finset
open scoped TensorProduct Classical

namespace Chowla.OrbitNet

variable {L ι : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

private lemma finite_height (c : ι → ι → ι → ℚ) :
    ∃ H : ℕ, ∀ i j k, RationalHeightLE (c i j k) H := by
  let h (a : ι × ι × ι) := max (c a.1 a.2.1 a.2.2).num.natAbs (c a.1 a.2.1 a.2.2).den
  refine ⟨univ.sup h,?_⟩
  intro i j k
  exact max_le_iff.mp (le_sup (f := h) (mem_univ (i,j,k)))

variable (G : NilpotentLieFiltration L s) (Γ : Subgroup G.realification.Group)
  (e : Module.Basis ι ℚ L)

def relativeSize (a b : G.realification.Group) : ℝ :=
  coordinateL2Norm ((e.baseChange ℝ).equivFun (a * b⁻¹).coord)

private theorem size_control :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : G.realification.Group, ∀ B ε : ℝ, 1 ≤ B → 0 < ε →
      (∀ i, |(e.baseChange ℝ).repr a.coord i| ≤ B) →
      (∀ i, |(e.baseChange ℝ).repr b.coord i| ≤ B) →
      (∀ i, |(e.baseChange ℝ).repr a.coord i - (e.baseChange ℝ).repr b.coord i| ≤ ε) →
      relativeSize G e a b ≤ C * B^(s*(2*Fintype.card ι+1)) * ε := by
  obtain ⟨H,hH⟩ := finite_height (lieStructureConstants e)
  let d := Fintype.card ι
  refine ⟨(d + 1:ℝ) * bchBoxCoordinateBound s d H 1,
    mul_nonneg (by positivity) (bchBoxCoordinateBound_nonneg _ _ _ zero_le_one),?_⟩
  intro a b B ε hB hε ha hb hab
  have hcoord := lieBCH_sub_coordinates_bound (e.baseChange ℝ) (lieStructureConstants e)
    (fun i j k => (realLieBasis_structure e i j k).symm) hH
    G.realification.lowerCentralSeries_eq_bot a.coord b.coord hB hε.le ha hb hab
  refine (coordinateL2Norm_le_card_bound ((e.baseChange ℝ).equivFun (a * b⁻¹).coord)
    (mul_nonneg (bchBoxCoordinateBound_nonneg s d H (zero_le_one.trans hB)) hε.le)
    hcoord).trans_eq ?_
  simp only [bchBoxCoordinateBound, one_pow, mul_one, mul_assoc, d]

/-- The only metric input is the bound at the identity for the
right-translated difference of two points. -/
theorem coordinate_labels (F : G.realification.Group ⧸ Γ → ℂ)
    (hr : Reduction G.realification Γ (e.baseChange ℝ))
    {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ a b : G.realification.Group,
      ‖F (QuotientGroup.mk a) - F (QuotientGroup.mk b)‖ ≤ K * relativeSize G e a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1/η)) ∧
        ∃ code : Orbit G.realification → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h →
            ‖F (point G.realification Γ x t) - F (point G.realification Γ y t)‖ ≤ η := by
  obtain ⟨C,hC,hbound⟩ := size_control G e
  refine chart_labels G.realification Γ (e.baseChange ℝ) F hr
    (mul_nonneg hK hC) (s*(2*Fintype.card ι+1)) ?_
  intro x y B ε hB hε hx hy hxy
  refine (hF ⟨x⟩ ⟨y⟩).trans ?_
  rw [mul_assoc K C, mul_assoc K]
  exact mul_le_mul_of_nonneg_left (hbound _ _ _ _ hB hε hx hy hxy) hK

end Chowla.OrbitNet
end
end

-- Chowla.Lift.Expansion
/-! # The two mixing inputs on the terminal lifted graph -/

noncomputable section

namespace Chowla.Lift

open Finset Filter ErdosGRH Chowla.PrimeTwist Chowla.PrimeTwist.Spectrum
noncomputable section

variable {α : Type*} {E : Edges α} {P : Finset ℕ}
  {Y Q D : ℝ} {X : α → ℝ} {d : ℕ}

def residueError (N : ℕ) : ℝ := discrepancyConst * 2 * (N : ℝ)^(-(2:ℝ)/3)

def residueCost (d : ℕ) : ℝ := 2 * arithmeticConst * rootLoss d

def locationError (D : ℝ) (N : ℕ) : ℝ :=
  2 * (discrepancyConst * (4 * (2 * D + 1) + 1) * (N : ℝ)^(-(2:ℝ)/3))

def locationCost : ℝ := 4 * arithmeticConst

theorem residueCost_pos (hd : 0 < d) : 0 < residueCost d := by
  have := arithmeticConst_pos
  unfold residueCost rootLoss
  positivity

theorem locationCost_pos : 0 < locationCost :=
  mul_pos (by norm_num) arithmeticConst_pos

theorem Positions.configuration (h : Positions E X P Y Q) (S : Finset α) :
    Configuration S X Y 2 := by
  refine ⟨?_,h.unit_bound S⟩
  intro x _
  constructor <;> linarith [(h.scale x).1,(h.scale x).2,h.hY]

theorem Positions.located (h : Positions E X (dyadicPrimes Q) Y Q)
    (S : Finset α) (F : Edges α) (hF : ∀ x ∈ S, ∀ y ∈ S, F x y ⊆ E x y) :
    Located S S F X X Q 1 := by
  intro x hx y hy p q hpq
  have h' := hF x hx y hy hpq
  exact ⟨(h.labels h').1,(h.labels h').2,(h.loc h').trans (by linarith [h.hQ])⟩

def reverse (E : Edges α) : Edges α := fun x y => (E x y).image Prod.swap

@[simp] theorem mem_reverse {x y : α} {p q : ℕ} :
    (p,q) ∈ reverse E x y ↔ (q,p) ∈ E x y := by
  simp [reverse, Prod.ext_iff, and_comm]

theorem reverse_card (E : Edges α) (x y : α) : (reverse E x y).card = (E x y).card :=
  card_image_of_injective _ Prod.swap_injective

theorem eventually_twisted (hGRH : DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y →
      0 < (dyadicPrimes Q).card → ∀ {α : Type*} (E : Edges α) (X : α → ℝ),
      Positions E X (dyadicPrimes Q) Y Q → ∀ (V : Finset α) (d : ℕ), 0 < d →
      TwistedMix E V (dyadicPrimes Q) d (Y ^ C)
        (residueError (dyadicPrimes Q).card) (residueCost d) := by
  filter_upwards [eventually_self_mixing hGRH C hC] with Y hmix
  intro Q hQ hQY hN α E X h V d hd b hb hR S _ f F hf hF
  let : NeZero b := ⟨hb.ne'⟩
  have hc : Compatible S S F f f d := by
    intro i hi j hj p q hpq
    obtain ⟨_,hp,hq,he⟩ := hF i hi j hj hpq
    exact ⟨(ZMod.isUnit_iff_coprime _ _).mpr hp,(ZMod.isUnit_iff_coprime _ _).mpr hq,he⟩
  have hl := h.located S F (by
    rintro x hx y hy ⟨p,q⟩ hpq
    exact (hF _ hx _ hy hpq).1)
  have H := hmix Q 1 2 hQ hQY (inv_le_one_of_one_le₀ h.hY) le_rfl b hR d hd S X f F
    (h.configuration S) hf hl hc
  apply (div_le_iff₀ (by positivity : (0:ℝ) < ((dyadicPrimes Q).card:ℝ)^2)).mp
  apply H.trans
  unfold residueError residueCost
  have hY := h.ypos
  have hroot : 0 ≤ rootLoss d := by unfold rootLoss; positivity
  have ha := arithmeticConst_pos
  calc
    _ ≤ discrepancyConst * 2 * ((dyadicPrimes Q).card : ℝ)^(-(2:ℝ)/3) * S.card +
        arithmeticConst * (rootLoss d / Real.sqrt b) * (1 * (2*Y) * S.card / Y) := by
      gcongr
      exact h.card_bound S
    _ = _ := by field_simp

theorem eventually_spatial (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y →
      0 < (dyadicPrimes Q).card → ∀ {α : Type*} (E : Edges α) (X : α → ℝ),
      Positions E X (dyadicPrimes Q) Y Q → ∀ (V : Finset α) (D : ℝ), 0 ≤ D →
      SpatialMix E V X (dyadicPrimes Q) Y Q D
        (locationError D (dyadicPrimes Q).card) locationCost := by
  filter_upwards [eventually_location_self hGRH] with Y hmix
  intro Q hQ hQY hN α E X h V D hD S _ v s hs hs' hv hloc
  let M := 4 * (2 * D + 1) + 1
  have hc : Configuration S v Y M :=
    ⟨fun x hx => ⟨(hv x hx).1,(hv x hx).2.1⟩,
      h.inverse_unit_bound S hD (fun x hx => (hv x hx).2.2)⟩
  have hl : Located S S (reverse E) v v Q s := by
    intro i hi j hj p q hpq
    have he := mem_reverse.mp hpq
    exact ⟨(h.labels he).2,(h.labels he).1,hloc i hi j hj he⟩
  have H := hmix Q s M hQ hQY hs hs' S v (reverse E) hc hl
  simp only [reverse_card] at H
  apply (div_le_iff₀ (by positivity : (0:ℝ) < ((dyadicPrimes Q).card:ℝ)^2)).mp
  apply H.trans
  have hY := h.ypos
  have hs0 := (inv_pos.mpr hY).trans_le hs
  have hM : 0 < M := by unfold M; positivity
  have ha := arithmeticConst_pos
  have hd := discrepancyConst_pos
  calc
    _ ≤ discrepancyConst * M * ((dyadicPrimes Q).card : ℝ)^(-(2:ℝ)/3) * (2*Y) +
        arithmeticConst * (s * (2*Y) * (2*Y) / Y) := by
      gcongr <;> exact h.card_bound S
    _ = _ := by unfold locationError locationCost M; field_simp; ring

end
end Chowla.Lift
end

-- Chowla.Lift.Scale
/-! # Numerical scales for the terminal walks -/

noncomputable section

namespace Chowla.Lift

open Finset
noncomputable section

/-- The dyadic prime count enters via these inequalities only. -/
structure Scale (Y Q : ℝ) (N : ℕ) : Prop where
  large : 16 ≤ Real.log Y
  lower : Real.log Y ^ 44 ≤ Q
  upper : Q ≤ Y
  many : Real.log Y ^ 16 ≤ (N : ℝ)
  size : (N : ℝ) ≤ Y
  prime_bound : 2 * Q ≤ (N : ℝ)^2
  count : (N : ℝ) ≤ 3*Q

variable {Y Q t : ℝ} {N k : ℕ}

def length (Y : ℝ) (N : ℕ) : ℕ := ⌈2 * Real.log Y / Real.log N⌉₊

def rounds (Y : ℝ) := ⌈Real.log Y ^ 10⌉₊

def exponent (k : ℕ) := 12 * k

theorem half_log_two : (1:ℝ)/2 ≤ Real.log 2 := by
  rw [show (1:ℝ)/2 = 1 - 2⁻¹ by norm_num]
  exact Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)

namespace Scale

theorem log_one (h : Scale Y Q N) : 1 ≤ Real.log Y := by linarith [h.large]

theorem log_q (h : Scale Y Q N) : Real.log Y ≤ Q := by
  exact (show Real.log Y ≤ Real.log Y ^ 44 by
    simpa only [pow_one] using pow_le_pow_right₀ h.log_one (show 1 ≤ 44 by decide)).trans h.lower

theorem log_n (h : Scale Y Q N) : Real.log Y ≤ (N : ℝ) := by
  exact (show Real.log Y ≤ Real.log Y ^ 16 by
    simpa only [pow_one] using pow_le_pow_right₀ h.log_one (show 1 ≤ 16 by decide)).trans h.many

theorem y16 (h : Scale Y Q N) : 16 ≤ Y := (h.large.trans h.log_q).trans h.upper

theorem q16 (h : Scale Y Q N) : 16 ≤ Q := h.large.trans h.log_q

theorem n16 (h : Scale Y Q N) : 16 ≤ (N : ℝ) := h.large.trans h.log_n

theorem ypos (h : Scale Y Q N) : 0 < Y := by linarith [h.y16]

theorem qpos (h : Scale Y Q N) : 0 < Q := by linarith [h.q16]

theorem npos (h : Scale Y Q N) : (0:ℝ) < N := by linarith [h.n16]

theorem logN (h : Scale Y Q N) : (1:ℝ)/2 ≤ Real.log N :=
  half_log_two.trans (Real.log_le_log (by norm_num) (by linarith [h.n16]))

theorem logQ (h : Scale Y Q N) : (1:ℝ)/2 ≤ Real.log Q :=
  half_log_two.trans (Real.log_le_log (by norm_num) (by linarith [h.q16]))

theorem len (h : Scale Y Q N) : (length Y N : ℝ) ≤ 5 * Real.log Y := by
  have hn : 0 < Real.log N := by linarith [h.logN]
  have hy : 0 ≤ Real.log Y := zero_le_one.trans h.log_one
  apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Real.log Y / Real.log N)).le.trans
  have hq : 2 * Real.log Y / Real.log N ≤ 4 * Real.log Y := by
    rw [div_le_iff₀ hn]
    linarith [mul_le_mul_of_nonneg_left h.logN hy]
  linarith [h.large]

theorem length_lo (h : Scale Y Q N) : Y^2 ≤ (N : ℝ)^(length Y N) := by
  have hY := h.ypos
  have hN := h.npos
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  exact (div_le_iff₀ (by linarith [h.logN] : 0 < Real.log N)).mp (Nat.le_ceil _)

theorem length_hi (h : Scale Y Q N) : (N : ℝ)^(length Y N) ≤ Y^3 := by
  have hY := h.ypos
  have hN := h.npos
  have hn : 0 < Real.log N := by linarith [h.logN]
  have hy : 0 ≤ Real.log Y := zero_le_one.trans h.log_one
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  apply (mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Real.log Y / Real.log N)).le hn.le).trans
  rw [add_mul,div_mul_cancel₀ _ hn.ne']
  linarith [Real.log_le_log hN h.size]

theorem power_bound (h : Scale Y Q N) (k : ℕ) :
    (((2*Q)^k)^(length Y N))^2 ≤ Y^(exponent k) := by
  have hQ := h.qpos
  have hN := h.npos
  calc
    _ ≤ ((((N:ℝ)^2)^k)^(length Y N))^2 := by gcongr; exact h.prime_bound
    _ = ((N:ℝ)^(length Y N))^(4*k) := by
      simp only [← pow_mul]
      congr 1
      ring
    _ ≤ (Y^3)^(4*k) := pow_le_pow_left₀ (by positivity) h.length_hi _
    _ = _ := by rw [← pow_mul,exponent]; congr 1; ring

theorem walk_size (h : Scale Y Q N) (v : ℕ) (hv : (v:ℝ) ≤ 2*Y) :
    v < N ^ length Y N := by
  have hlt : (v:ℝ) < (N:ℝ) ^ length Y N := hv.trans_lt
    ((by nlinarith [h.y16] : 2*Y < Y^2).trans_le h.length_lo)
  exact_mod_cast hlt

theorem reserve (h : Scale Y Q N) (ht : (N:ℝ)^(-(1:ℝ)/10) ≤ t) :
    Real.log Y ^ 4 ≤ t * N := by
  have hy : 0 ≤ Real.log Y := zero_le_one.trans h.log_one
  have hn := h.npos
  have h1 := Real.rpow_le_rpow (pow_nonneg hy 16) h.many (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← Real.rpow_natCast_mul hy, show ((16:ℕ):ℝ)*(1/4) = (4:ℕ) by norm_num,
    Real.rpow_natCast] at h1
  apply h1.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right ht hn.le)
  rw [← Real.rpow_add_one hn.ne']
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [h.n16]) (by norm_num)

theorem degree (h : Scale Y Q N) (ht : (N:ℝ)^(-(1:ℝ)/10) ≤ t)
    {v : ℕ} (hv : t * (N : ℝ)^2 ≤ v) : capacity (length Y N) N ≤ v := by
  have hy : 0 ≤ Real.log Y := zero_le_one.trans h.log_one
  have h1 : (length Y N : ℝ)+1 ≤ 6 * Real.log Y := by linarith [h.len,h.large]
  have h2 : ((length Y N : ℝ)+1)^2 + (length Y N + (length Y N : ℝ) + 1) ≤
      72 * (Real.log Y)^2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) h1 2,
      mul_le_mul_of_nonneg_left h.log_one hy, h.len, h.log_one]
  have h3 : 72 * (Real.log Y)^2 ≤ (Real.log Y)^4 := by
    have hh : 72 ≤ (Real.log Y)^2 := by nlinarith [h.large]
    exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans (le_of_eq (by ring))
  have hle : (capacity (length Y N) N : ℝ) ≤ v := by
    unfold capacity
    push_cast
    apply (mul_le_mul_of_nonneg_right (h2.trans (h3.trans (h.reserve ht))) h.npos.le).trans
    rwa [mul_assoc,← sq]
  exact_mod_cast hle

theorem factors (h : Scale Y Q N) (ht : (N:ℝ)^(-(1:ℝ)/10) ≤ t)
    (hk : 16 * (exponent k : ℝ) ≤ Real.log Y)
    (b : ℕ) (hb : 0 < b) (hb' : (b:ℝ) ≤ Y^(exponent k)) :
    2 * (b.primeFactors.card : ℝ) ≤ (t/4) * N := by
  have hlo : (2:ℝ)^b.primeFactors.card ≤ (b:ℝ) := by exact_mod_cast few_factors hb
  have hle := Real.log_le_log (by positivity) (hlo.trans hb')
  rw [Real.log_pow,Real.log_pow] at hle
  have hy : 0 ≤ Real.log Y := zero_le_one.trans h.log_one
  have h2 : Real.log Y^2 ≤ Real.log Y^4 :=
    pow_le_pow_right₀ h.log_one (show 2 ≤ 4 by decide)
  linarith only [h2,h.reserve ht,hle,mul_le_mul_of_nonneg_left half_log_two
    (Nat.cast_nonneg b.primeFactors.card),mul_le_mul_of_nonneg_right hk hy]

end Scale
end
end Chowla.Lift
end

-- Chowla.Lift.Loss
/-! # Absorbing the two mixing errors with a uniform polynomial density loss -/

noncomputable section

namespace Chowla.Lift

open Filter Chowla.PrimeTwist.Spectrum
noncomputable section

def maxDen (k : ℕ) (t : ℝ) := (2 * residueCost k / t)^2

def retained (k : ℕ) (t : ℝ) := t^2 / maxDen k t

def errorBound (k : ℕ) (t : ℝ) := errorCost k locationCost (retained k t)

variable {Y Q t : ℝ} {k N : ℕ}

theorem maxDen_pos (hk : 0 < k) (ht : 0 < t) : 0 < maxDen k t := by
  have := residueCost_pos hk
  unfold maxDen
  positivity

theorem retained_pos (hk : 0 < k) (ht : 0 < t) : 0 < retained k t :=
  div_pos (pow_pos ht _) (maxDen_pos hk ht)

theorem errorBound_pos (hk : 0 < k) (ht : 0 < t) : 0 < errorBound k t := by
  have := retained_pos hk ht
  have := locationCost_pos
  have := zero_lt_one.trans_le (cost_pos k)
  unfold errorBound errorCost gain
  positivity

theorem retained_eq (k : ℕ) (t : ℝ) :
    retained k t = t^4 / (2*residueCost k)^2 := by
  unfold retained maxDen
  rw [div_pow,div_div_eq_mul_div]
  ring

/-- Numerical conditions at the last height. No condition here depends on
the graph, frequency values, initial height, or prescribed density. -/
structure MixingSize (N : ℝ) (k : ℕ) : Prop where
  residue : 4 * (discrepancyConst * 2) * N^(-(2:ℝ)/3) ≤ N^(-(1:ℝ)/10)
  modulus : 4 * (2 * residueCost k)^2 * N^((1:ℝ)/5) ≤ N^((1:ℝ))
  location : (2 * (2 * residueCost k)^2 *
    (2 * (discrepancyConst * (4*(2*width k+1)+1)) + locationCost)) * N^(-(2:ℝ)/3) ≤
      N^(-(2:ℝ)/5)

theorem eventually_mixing_size (k : ℕ) : ∀ᶠ N : ℝ in atTop, MixingSize N k := by
  filter_upwards [Paths.absorb (by norm_num : -(2:ℝ)/3 < -1/10)
    (4 * (discrepancyConst * 2)),
    Paths.absorb (by norm_num : (1:ℝ)/5 < 1) (4 * (2 * residueCost k)^2),
    Paths.absorb (by norm_num : -(2:ℝ)/3 < -2/5)
      (2 * (2 * residueCost k)^2 *
        (2 * (discrepancyConst * (4*(2*width k+1)+1)) + locationCost))] with N h1 h2 h3
  exact ⟨h1,h2,h3⟩

theorem MixingSize.residue_le (h : MixingSize N k)
    (ht : (N:ℝ)^(-(1:ℝ)/10) ≤ t) : residueError N ≤ t/4 := by
  unfold residueError
  linarith only [h.residue,ht]

theorem MixingSize.den_lt (h : MixingSize N k) (hs : Scale Y Q N)
    (ht : (N:ℝ)^(-(1:ℝ)/10) ≤ t) : maxDen k t < Q := by
  have hn := hs.npos
  have ht0 := (Real.rpow_pos_of_pos hn _).trans_le ht
  have h1 : t⁻¹ ≤ (N:ℝ)^((1:ℝ)/10) := by
    rw [neg_div,Real.rpow_neg hn.le] at ht
    exact inv_le_of_inv_le₀ (by positivity) ht
  have h2 : (t⁻¹)^2 ≤ (N:ℝ)^((1:ℝ)/5) := by
    apply (pow_le_pow_left₀ (by positivity) h1 2).trans
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num
  have hm := h.modulus
  rw [Real.rpow_one] at hm
  unfold maxDen
  rw [div_eq_mul_inv,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg (2 * residueCost k)),
    hm,hs.count,hs.qpos]

theorem MixingSize.location_le (h : MixingSize N k) (hs : Scale Y Q N) (hk : 0 < k)
    (ht : (N:ℝ)^(-(1:ℝ)/10) ≤ t) :
    locationError (width k) N + locationCost / Y ≤ retained k t / 2 := by
  have hn := hs.npos
  have hY := hs.ypos
  have ha := residueCost_pos hk
  have hb := locationCost_pos
  have hu : Y⁻¹ ≤ (N:ℝ)^(-(2:ℝ)/3) := by
    have hdiv := one_div_le_one_div_of_le hn hs.size
    rw [one_div,one_div] at hdiv
    apply hdiv.trans
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [hs.n16]) (by norm_num)
  have h4 : (N:ℝ)^(-(2:ℝ)/5) ≤ t^4 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) ht 4)
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num
  have hε := h.location.trans h4
  have hcost := mul_le_mul_of_nonneg_left hu hb.le
  rw [retained_eq, le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
  unfold locationError
  rw [div_eq_mul_inv locationCost Y]
  linarith only [hε,mul_le_mul_of_nonneg_right hcost (sq_nonneg (2*residueCost k))]

end
end Chowla.Lift
end

-- Chowla.Lift.Height
/-! # Separation of rational and residual equations at the final height -/

noncomputable section

namespace Chowla.Lift

noncomputable section
namespace Scale

variable {Y Q H : ℝ} {N k m : ℕ}

/-- A polynomial bound for every single prime power. -/
theorem prime_power (h : Scale Y Q N) (k : ℕ) : (2*Q)^k ≤ Y^(exponent k) := by
  have hQ := h.qpos
  have hY := h.ypos
  have h1 : 2 * Q ≤ Y^2 := h.prime_bound.trans (pow_le_pow_left₀ h.npos.le h.size 2)
  apply (pow_le_pow_left₀ (by positivity) h1 k).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith [h.y16]) (by unfold exponent; omega)

/-- Rounding up the number of lifts gives more than enough precision. -/
theorem multiplier (h : Scale Y Q N) (hk : 16 * (exponent k : ℝ) ≤ Real.log Y)
    (hm : Q^(rounds Y) ≤ (m : ℝ)) : Y^(4 * exponent k + 2) ≤ (m : ℝ) := by
  have hQ := h.qpos
  have hY := h.ypos
  have hy : 0 ≤ Real.log Y := zero_le_one.trans h.log_one
  apply le_trans _ hm
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  have hin : Real.log Y^2 ≤ (rounds Y : ℝ) :=
    (pow_le_pow_right₀ h.log_one (show 2 ≤ 10 by decide)).trans (Nat.le_ceil _)
  have he : 4 * (exponent k : ℝ) + 2 ≤ Real.log Y / 2 := by linarith [h.large]
  linarith only [hin,mul_le_mul_of_nonneg_right he hy,
    mul_le_mul_of_nonneg_left h.logQ (Nat.cast_nonneg (rounds Y))]

theorem small_error (h : Scale Y Q N) (hk : 16 * (exponent k : ℝ) ≤ Real.log Y)
    (hm : Q^(rounds Y) ≤ (m : ℝ)) (hH : 1 ≤ H) :
    let R := Y^(exponent k)
    let ε := 1 / (10 * ((m:ℝ) * H))
    R^2 * (ε + 2 * (2*Q)^k * (2 * length Y N * R * ε)) < 1 := by
  let R := Y^(exponent k)
  have hQ := h.qpos
  have hY := h.ypos
  have hm' := (pow_pos hQ (rounds Y)).trans_le hm
  have hH' := zero_lt_one.trans_le hH
  have hR : 1 ≤ R := one_le_pow₀ (by linarith [h.y16])
  have hR' := zero_lt_one.trans_le hR
  have hl : (length Y N : ℝ) ≤ 5 * Y :=
    h.len.trans (mul_le_mul_of_nonneg_left (h.log_q.trans h.upper) (by norm_num))
  have hmR : R^4 * Y^2 ≤ (m : ℝ) * H := by
    apply le_trans _ (le_mul_of_one_le_right hm'.le hH)
    unfold R
    rw [← pow_mul, ← pow_add, Nat.mul_comm (exponent k)]
    exact h.multiplier hk hm
  have hsmall : R^2 + 4*(2*Q)^k * length Y N * R^3 < 10 * ((m:ℝ)*H) := by
    calc
      _ ≤ R^4 + 4 * R * (5 * Y) * R^3 := by
        apply add_le_add (pow_le_pow_right₀ hR (by decide))
        have hp : (2*Q)^k ≤ R := h.prime_power k
        gcongr
      _ = (1 + 20*Y) * R^4 := by ring
      _ < (10 * Y^2) * R^4 :=
        mul_lt_mul_of_pos_right (by nlinarith [h.y16]) (by positivity)
      _ = 10 * (R^4 * Y^2) := by ring
      _ ≤ _ := by gcongr
  change R^2 * (1 / (10 * ((m:ℝ) * H)) + 2 * (2*Q)^k *
    (2 * length Y N * R * (1 / (10 * ((m:ℝ) * H))))) < 1
  field_simp
  linarith only [hsmall]

end Scale
end
end Chowla.Lift
end

-- Chowla.Lift.Series
/-! # Converting finite coefficient arrays to polynomials -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Chowla.PrimeTwist.Spectrum

def series (d : ℕ) (v : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ range (d+1), C (v j) * X^j

variable {d i : ℕ} {v w : ℕ → ℝ}

theorem series_degree (d : ℕ) (v : ℕ → ℝ) : (series d v).natDegree ≤ d := by
  exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ (mem_range.mp hi))

theorem series_eval (d : ℕ) (v : ℕ → ℝ) (t : ℝ) :
    (series d v).eval t = coeffEval d v t := by simp [series,coeffEval,eval_finsetSum]

theorem series_coeff (hi : i ≤ d) (v : ℕ → ℝ) : (series d v).coeff i = v i := by
  rw [series,finsetSum_coeff,sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le hi))]
  · simp [coeff_C_mul]
  intro j _ hj
  simp [coeff_C_mul, coeff_X_pow, hj.symm]

theorem series_coeff_all (d : ℕ) (v : ℕ → ℝ) (i : ℕ) :
    (series d v).coeff i = if i ≤ d then v i else 0 := by
  split
  · exact series_coeff ‹_› _
  exact coeff_eq_zero_of_natDegree_lt ((series_degree _ _).trans_lt (by omega))

theorem series_of_coeff {p : ℝ[X]} (hp : p.natDegree ≤ d) : series d p.coeff = p := by
  ext i
  rw [series_coeff_all]
  split
  · rfl
  exact (coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by omega))).symm

theorem eval_of_coeff {p : ℝ[X]} (hp : p.natDegree ≤ d) (t : ℝ) :
    coeffEval d p.coeff t = p.eval t := by rw [← series_eval,series_of_coeff hp]

theorem compare_integer {a b : ℕ} {c R K : ℝ} (ha : 0 < a) (hb : 0 < b)
    (v w : ℕ → ℤ) (d : ℕ)
    (h : ∀ t : ℝ, |t-c| ≤ R →
      |coeffEval d (fun i => v i) (t/a) - coeffEval d (fun i => w i) (t/b)| ≤ K)
    (hr : ((a:ℝ)*b) * max 1 (interpolation d * K) < R) (hi : 0 < i) (hid : i ≤ d) :
    (v i : ℝ) * b^i = (w i : ℝ) * a^i := by
  let p := (series d (fun i => v i)).comp (C (a:ℝ)⁻¹ * X) -
    (series d (fun i => w i)).comp (C (b:ℝ)⁻¹ * X)
  have hp : p.natDegree ≤ d := (natDegree_sub_le _ _).trans (max_le
    ((dilation_degree _ _).trans (series_degree _ _))
    ((dilation_degree _ _).trans (series_degree _ _)))
  have he (j) (hj : j ≤ d) :
      p.coeff j * ((a:ℝ)*b)^j = (v j:ℝ)*b^j - (w j:ℝ)*a^j := by
    rw [show p = _ from rfl,coeff_sub,comp_C_mul_X_coeff,comp_C_mul_X_coeff,
      series_coeff hj,series_coeff hj,inv_pow,inv_pow,mul_pow]
    field_simp
  have hv (t : ℝ) (ht : |t-c| ≤ R) : |p.eval t| ≤ K := by
    simp only [p,eval_sub,eval_comp,eval_mul,eval_X,eval_C,series_eval]
    simpa only [div_eq_inv_mul] using h t ht
  have hc : ∀ j, 0 < j → j ≤ d → ∃ z : ℤ, p.coeff j * ((a:ℝ)*b)^j = z := by
    intro j _ hj
    rw [he j hj]
    exact ⟨v j*b^j - w j*a^j,by push_cast; rfl⟩
  have h0 := pos_coeff_zero hp (by positivity : 0 < (a:ℝ)*b) hc hv hr hi
  rw [← sub_eq_zero,← he i hid,h0,zero_mul]

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Stage
/-! # Transferring edge hypotheses to one lower degree -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

def expense (d : ℕ) : ℝ :=
  10 + d + localCost d + 2 * interpolation d * localCost d

def price (d : ℕ) (M : ℝ) := expense d * M^2

variable {α : Type*} [DecidableEq α] {S : Finset α} {E : Edges α}
  {f g : α → ℝ[X]} {x : α → ℝ} {P : Finset ℕ} {k b : ℕ}
  {Y Q h L T M : ℝ}

theorem expense_lb (d : ℕ) :
    10 ≤ expense d ∧ (d:ℝ) ≤ expense d ∧ localCost d ≤ expense d ∧
      1 + 2 * interpolation d * localCost d ≤ expense d := by
  have hi := zero_lt_one.trans_le (interpolation_ge d)
  have hf := localCost_pos d
  have hp := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hi) hf
  have hd := Nat.cast_nonneg (α := ℝ) d
  unfold expense
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

theorem price_ge (k : ℕ) (hm : 1 ≤ M) : 10*M ≤ price k M := by
  have hm0 := zero_le_one.trans hm
  exact (mul_le_mul (expense_lb k).1 (by nlinarith : M ≤ M^2) hm0
    ((by norm_num : (0:ℝ) ≤ 10).trans (expense_lb k).1))

theorem price_le (d : ℕ) (hm : 1 ≤ M) : M ≤ price d M :=
  (le_mul_of_one_le_left (zero_le_one.trans hm) (by norm_num : (1:ℝ) ≤ 10)).trans
    (price_ge _ hm)

theorem price_scale (d : ℕ) (hm : 1 ≤ M) :
    (d:ℝ) * M ≤ price d M ∧ localCost d * M ≤ price d M := by
  have hle : M ≤ M^2 := by nlinarith
  have h0 := zero_le_one.trans hm
  have he := (by norm_num : (0:ℝ) ≤ 10).trans (expense_lb d).1
  exact ⟨mul_le_mul (expense_lb d).2.1 hle h0 he,mul_le_mul (expense_lb d).2.2.1 hle h0 he⟩

theorem price_bound (d : ℕ) (hm : 1 ≤ M) (hb : (b:ℝ) ≤ M) (hL : 0 < L) :
    (b:ℝ) * (L + interpolation d * (2 * (localCost d * M * L))) ≤ price d M * L := by
  have hi := zero_lt_one.trans_le (interpolation_ge d)
  have hf := localCost_pos d
  have hm0 := zero_lt_one.trans_le hm
  calc
    _ ≤ M * (M*L + interpolation d * (2 * (localCost d * M * L))) :=
      mul_le_mul hb (add_le_add (le_mul_of_one_le_left hL.le hm) le_rfl)
        (by positivity) hm0.le
    _ = (1 + 2 * interpolation d * localCost d) * M^2 * L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (expense_lb d).2.2.2 (sq_nonneg _)) hL.le

theorem compatible_reduced (hp : Positions E x P Y Q)
    (hy : 12 ≤ Y) (hh : 0 < h) (hL : 0 < L) (hm : 1 ≤ M) (hb : (b:ℝ) ≤ M)
    (hc : Compatible E x f (k+1) 1 Q h L)
    (hg : ∀ r, (g r).natDegree ≤ k+1)
    (he : ∀ r ∈ S, ∀ t : ℝ, |t-h*x r| ≤ 6*h →
      |(g r).eval t - T*Real.log (t/(h*x r))| ≤ localCost (k+1) * M * L)
    (a : α → ℤ) :
    Compatible (induced E S) x (reduced S (k+1) b f g a) k 1 Q h (price (k+1) M * L) := by
  intro u v p q huv
  obtain ⟨hu,hv,hpq⟩ := mem_induced.mp huv
  obtain ⟨m,h1,h2⟩ := hc hpq
  refine ⟨m,h1,?_⟩
  intro i hi hik
  have hik' := hik.trans (Nat.le_succ k)
  have h₁ := h2 i hi hik'
  have h₂ := error_edge hp hpq hy hh hg (he u hu) (he v hv) h1 hi hik'
  rw [Nat.cast_one,one_mul] at h₁ ⊢
  apply (reduced_near hu hv (k+1) b a h₁ h₂).mono
  rw [← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (price_bound _ hm hb hL)
    (pow_nonneg (div_pos hp.qpos hh).le _)

/-- All algebraic and metric data for one step of degree descent. -/
structure Descends (S : Finset α) (E : Edges α) (x : α → ℝ) (f g : α → ℝ[X]) (a : α → ℤ)
    (k b : ℕ) (Y Q h L M T : ℝ) : Prop where
  bpos : 0 < b
  ble : (b:ℝ) ≤ M
  size : |T| ≤ price (k+1) M * L * Y^((k+1)+1)
  degree : ∀ r, (reduced S (k+1) b f g a r).natDegree ≤ k
  comparison : Compatible (induced E S) x (reduced S (k+1) b f g a) k 1 Q h (price (k+1) M * L)
  correction : ∀ r ∈ S, ∀ t : ℝ, |t-h*x r| ≤ 6*h →
    |(g r).eval t - T * Real.log (t/(h*x r))| ≤ price (k+1) M * L

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Descend
/-! # From a synchronized leading frequency to one lower degree -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

variable {α : Type*} [DecidableEq α] {S : Finset α} {E : Edges α}
  {f : α → ℝ[X]} {x : α → ℝ} {P : Finset ℕ} {k b : ℕ}
  {Y Q h L τ M : ℝ}

theorem descend_of_scalar (hp : Positions E x P Y Q)
    (hy : 12 ≤ Y) (hh : 0 < h) (hL : 0 < L) (hm : 1 ≤ M)
    (hf : ∀ r, (f r).natDegree ≤ k+1)
    (hc : Compatible E x f (k+1) 1 Q h L)
    (hb : 0 < b) (hle : (b:ℝ) ≤ M)
    (hτ : |τ| ≤ M * Y^((k+1)+1) * (L/h^(k+1)))
    (hs : ∀ r ∈ S, ∃ a : ℤ,
      |(f r).coeff (k+1) - ((a:ℝ)/b + τ/(x r)^(k+1))| ≤ M * (L/h^(k+1))) :
    ∃ g a T, Descends S E x f g a k b Y Q h L M T := by
  classical
  have aux (r) : ∃ a : ℤ, r ∈ S →
      |(f r).coeff (k+1) - ((a:ℝ)/b + τ/(x r)^(k+1))| ≤ M * (L/h^(k+1)) := by
    by_cases h : r ∈ S
    · obtain ⟨a,ha⟩ := hs r h
      exact ⟨a,fun _ => ha⟩
    exact ⟨0,fun hr => (h hr).elim⟩
  choose a ha using aux
  let T := drift k τ h
  let e := fun r => (f r).coeff (k+1) - ((a r:ℝ)/b + τ/(x r)^(k+1))
  let g := fun r => correction (k+1) (h*x r) T (e r)
  have hg (r) : (g r).natDegree ≤ k+1 := correction_degree _ _ _ _
  have hT : |T| ≤ ((k+1:ℕ):ℝ) * M * L * Y^((k+1)+1) := by
    rw [Nat.cast_succ]
    exact drift_bound hh hτ
  have he (r) (hr : r ∈ S) (t : ℝ) (ht : |t-h*x r| ≤ 6*h) :
      |(g r).eval t - T*Real.log (t/(h*x r))| ≤ localCost (k+1) * M * L :=
    correction_bound hh hy (hp.scale _).1 (zero_lt_one.trans_le hm) hL hT (ha r hr) ht
  obtain ⟨h1,h2⟩ := price_scale (k+1) hm
  refine ⟨g,a,T,hb,hle,hT.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1 hL.le) (pow_nonneg hp.ypos.le _)),?_,
    compatible_reduced hp hy hh hL hm hle hc hg he a,?_⟩
  · apply reduced_degree hf hg
    intro r _
    unfold g T e
    rw [correction_top _ _ _ hh (hp.xpos r)]
    field_simp
    ring
  exact fun r hr t ht => (he r hr t ht).trans (mul_le_mul_of_nonneg_right h2 hL.le)

end Poly
end
end Chowla.Lift
end

-- Chowla.Join.CRT
/-! # Differences of uniform multiples in a cyclic group

For coprime steps the representatives need not form subgroups. Place
each pair in a slot indexed by its difference and a quotient, allowing
one extra slot for the change from a wrapped to an ordinary difference.
Centering the test bounds the error by the number of empty slots.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace Chowla.Join

/-- Residues whose canonical representatives are divisible by the step. -/
def multiples (L p : ℕ) [NeZero L] : Finset (ZMod L) :=
  univ.filter fun x => p ∣ x.val

@[simp] theorem mem_multiples {L p : ℕ} [NeZero L] {x : ZMod L} :
    x ∈ multiples L p ↔ p ∣ x.val := by
  simp [multiples]

theorem multiples_nonempty (L p : ℕ) [NeZero L] : (multiples L p).Nonempty :=
  ⟨0, by simp⟩

variable {L P p q : ℕ} [NeZero L]

/-- Rounding the representative down to a multiple and retaining the
remainder gives this lower bound even if the step does not divide L. -/
theorem le_card_multiples_mul (L : ℕ) [NeZero L] (hp : 0 < p) :
    L ≤ (multiples L p).card * p := by
  let f : ZMod L → ZMod L × ℕ := fun x => (↑(p * (x.val / p)), x.val % p)
  have hval (x : ZMod L) : (f x).1.val = p * (x.val / p) :=
    ZMod.val_natCast_of_lt ((Nat.mul_div_le x.val p).trans_lt x.val_lt)
  have hmap : Set.MapsTo f (↑(univ : Finset (ZMod L))) (↑(multiples L p ×ˢ range p)) := by
    intro x _
    exact mem_product.mpr ⟨mem_multiples.mpr ((hval x).symm ▸ dvd_mul_right p _),
      mem_range.mpr (Nat.mod_lt x.val hp)⟩
  have hinj : Set.InjOn f (↑(univ : Finset (ZMod L))) := by
    intro x _ y _ hxy
    have hrecon (z : ZMod L) : (f z).2 + (f z).1.val = z.val := by
      rw [hval]
      exact Nat.mod_add_div _ _
    exact ZMod.val_injective L ((hrecon x).symm.trans (by rw [hxy, hrecon]))
  simpa only [card_univ, ZMod.card, card_product, card_range] using
    card_le_card_of_injOn f hmap hinj

/-- On a fixed difference the representative of the second coordinate has
one possible jump. Increment the quotient at this jump. -/
private def slot (p q : ℕ) (z : ZMod L × ZMod L) : ℕ × ZMod L :=
  (z.1.val / (p * q) + (if z.2.val ≤ z.1.val then 1 else 0), z.1 - z.2)

private theorem slot_inj_ordered (hpq : p.Coprime q) {x y z w : ZMod L}
    (hx : p ∣ x.val) (hy : q ∣ y.val) (hz : p ∣ z.val) (hw : q ∣ w.val)
    (hxz : x.val ≤ z.val) (he : slot p q (x,y) = slot p q (z,w)) :
    (x,y) = (z,w) := by
  change (x.val / (p*q) + (if y.val ≤ x.val then 1 else 0), x - y) =
    (z.val / (p*q) + (if w.val ≤ z.val then 1 else 0), z - w) at he
  obtain ⟨hk, hd⟩ := Prod.mk.inj he
  have hh : x.val / (p*q) = z.val / (p*q) ∧ z.val - x.val = w.val - y.val := by
    by_cases hxy : y.val ≤ x.val
    · by_cases hzw : w.val ≤ z.val
      · rw [ite_eq_left hxy, ite_eq_left hzw] at hk
        have h := congrArg ZMod.val hd
        rw [ZMod.val_sub hxy, ZMod.val_sub hzw] at h
        omega
      · have hyw : y.val ≤ w.val := by omega
        have h := congrArg ZMod.val (sub_eq_sub_iff_sub_eq_sub.mp hd.symm)
        rw [ZMod.val_sub hxz, ZMod.val_sub hyw] at h
        omega
    · by_cases hzw : w.val ≤ z.val
      · rw [ite_eq_right hxy, ite_eq_left hzw] at hk
        have h := Nat.div_le_div_right (c := p*q) hxz
        omega
      · rw [ite_eq_right hxy, ite_eq_right hzw] at hk
        have h := congrArg ZMod.val (show y - x = w - z by
          rw [← neg_sub, hd, neg_sub])
        rw [ZMod.val_sub (not_le.mp hxy).le, ZMod.val_sub (not_le.mp hzw).le] at h
        omega
  have hmod : x.val % (p*q) = z.val % (p*q) :=
    (Nat.modEq_iff_dvd' hxz).mpr
      (hpq.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub hz hx) (hh.2.symm ▸ Nat.dvd_sub hw hy))
  have h : x = z := ZMod.val_injective L (by
    calc
      x.val = x.val % (p*q) + p*q * (x.val / (p*q)) := (Nat.mod_add_div _ _).symm
      _ = z.val := by rw [hmod, hh.1, Nat.mod_add_div])
  subst z
  exact Prod.ext rfl (sub_right_inj.mp hd)

private theorem slot_inj (L : ℕ) [NeZero L] (hpq : p.Coprime q) :
    Set.InjOn (slot (L := L) p q) ↑((multiples L p ×ˢ multiples L q) : Finset _) := by
  rintro ⟨x,y⟩ hxy ⟨z,w⟩ hzw he
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  obtain ⟨hz,hw⟩ := mem_product.mp hzw
  simp only [mem_multiples] at hx hy hz hw
  rcases le_total x.val z.val with h | h
  · exact slot_inj_ordered hpq hx hy hz hw h he
  · exact (slot_inj_ordered hpq hz hw hx hy h he.symm).symm

/-- A centered bounded function on a rectangle sums to zero. An injective
sample of the rectangle thus has discrepancy controlled by its complement. -/
private theorem expect_slot_bound {α β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]
    (S : Finset α) (f : α → ℕ × β) (k : ℕ) (hi : Set.InjOn f (↑S))
    (hf : ∀ z ∈ S, (f z).1 < k) (B : β → ℂ) (hB : ∀ t, ‖B t‖ ≤ 1) :
    (S.card : ℝ) * ‖(𝔼 z ∈ S, B (f z).2) - 𝔼 t, B t‖ ≤
      ((k * Fintype.card β - S.card : ℕ) : ℝ) * 2 := by
  let T := range k ×ˢ (univ : Finset β)
  have hsub : S.image f ⊆ T := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    exact mem_product.mpr ⟨mem_range.mpr (hf z hz), mem_univ _⟩
  let m : ℂ := 𝔼 t, B t
  let g : ℕ × β → ℂ := fun z => m - B z.2
  have hm : ‖m‖ ≤ 1 := (RCLike.norm_expect_le (K := ℂ)).trans
    (expect_le univ_nonempty (fun t _ => hB t))
  have hzero : ∑ z ∈ T, g z = 0 := by
    unfold T
    rw [sum_product]
    apply sum_eq_zero
    intro i _
    simp only [g, m, sum_sub_distrib, sum_const, card_smul_expect, sub_self]
  have hsum : ∑ z ∈ T \ S.image f, g z =
      (S.card : ℂ) * ((𝔼 z ∈ S, B (f z).2) - m) := by
    rw [sum_sdiff_eq_sub hsub, hzero, sum_image hi, zero_sub]
    simp only [g, sum_sub_distrib, sum_const, nsmul_eq_mul, neg_sub, mul_sub, card_mul_expect]
  have hg (z : ℕ × β) : ‖g z‖ ≤ 2 :=
    (norm_sub_le m (B z.2)).trans ((add_le_add hm (hB z.2)).trans_eq one_add_one_eq_two)
  have h := norm_sum_le_of_le (T \ S.image f) (n := fun _ => 2) (fun z _ => hg z)
  rw [hsum, norm_mul, Complex.norm_natCast, sum_const, nsmul_eq_mul,
    card_sdiff_of_subset hsub, card_image_of_injOn hi] at h
  simpa only [T, card_product, card_range, card_univ] using h

/-- The product of the two progression cardinalities is at least L²/(pq). -/
private theorem pair_count_lower (L : ℕ) [NeZero L] (hp : 0 < p) (hq : 0 < q) :
    L * L ≤ (multiples L p ×ˢ multiples L q).card * (p * q) := by
  rw [card_product, mul_mul_mul_comm]
  exact Nat.mul_le_mul (le_card_multiples_mul L hp) (le_card_multiples_mul L hq)

/-- The first two samples have total discrepancy at most 4L before
normalization. This does not require any coprimality with the group order. -/
theorem crt_sum_bound (hp : 0 < p) (hq : 0 < q) (hpq : p.Coprime q)
    (B : ZMod L → ℂ) (hB : ∀ x, ‖B x‖ ≤ 1) :
    ((multiples L p ×ˢ multiples L q).card : ℝ) *
      ‖(𝔼 x ∈ multiples L p, 𝔼 y ∈ multiples L q, B (x - y)) - 𝔼 u, B u‖ ≤
        4 * (L : ℝ) := by
  let S := multiples L p ×ˢ multiples L q
  let k := L / (p*q) + 2
  have hslot (z : ZMod L × ZMod L) (_ : z ∈ S) : (slot p q z).1 < k := by
    have h := Nat.div_le_div_right (c := p*q) z.1.val_lt.le
    simp only [slot, k]
    split <;> omega
  have hcard : L / (p*q) * L ≤ S.card := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp hq)
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans (pair_count_lower L hp hq)
  have hmiss : (k * L - S.card) * 2 ≤ 4 * L := by
    unfold k
    rw [Nat.add_mul]
    omega
  have h := expect_slot_bound S (slot p q) k (slot_inj L hpq) hslot B hB
  rw [ZMod.card] at h
  rw [← expect_product' (multiples L p) (multiples L q) (fun x y => B (x - y))]
  exact h.trans (by exact_mod_cast hmiss)

/-- Uniform difference estimate for two coprime steps in the same dyadic
band, tested against any one-bounded complex function. -/
theorem crt_mean_sub (hP : 0 < P) (hL : 4 * P ≤ L)
    (hp : P ≤ p) (hp' : p < 2 * P) (hq : P ≤ q) (hq' : q < 2 * P)
    (hpq : p.Coprime q) (B : ZMod L → ℂ) (hB : ∀ x, ‖B x‖ ≤ 1) :
    ‖(𝔼 x ∈ multiples L p, 𝔼 y ∈ multiples L q, B (x - y)) - 𝔼 u, B u‖ ≤
      32 * (P : ℝ)^2 / L := by
  let S := multiples L p ×ˢ multiples L q
  have hpos : 0 < S.card :=
    card_pos.mpr ((multiples_nonempty L p).product (multiples_nonempty L q))
  have hsize : 4 * L * L ≤ S.card * (32 * P^2) := by
    calc
      4 * L * L = 4 * (L * L) := mul_assoc _ _ _
      _ ≤ 4 * (S.card * (p * q)) :=
        Nat.mul_le_mul_left _ (pair_count_lower L (hP.trans_le hp) (hP.trans_le hq))
      _ ≤ 4 * (S.card * (2 * P * (2 * P))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp'.le hq'.le))
      _ = S.card * (16 * P^2) := by ring
      _ ≤ S.card * (32 * P^2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide : 16 ≤ 32))
  have hL' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hpos
  apply (le_div_iff₀ hL').mpr
  apply le_of_mul_le_mul_left _ hs
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right
    (crt_sum_bound (hP.trans_le hp) (hP.trans_le hq) hpq B hB) hL'.le).trans
      (by exact_mod_cast hsize)

end Chowla.Join
end

-- Chowla.Join.Measure
/-! # Small differences of two uniform multiples

In the central window, a difference that changes by a period when lifted
to the integers must connect two endpoints. We count those pairs before
normalizing, so no divisibility of the period is needed.
-/

noncomputable section

noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Join

/-- Distribution of the cyclic difference between two uniform multiples. -/
def mu (L p : ℕ) [NeZero L] (x : ZMod L) : ℝ :=
  𝔼 a ∈ multiples L p, 𝔼 b ∈ multiples L p, if b - a = x then (1 : ℝ) else 0

/-- Main term on signed differences that are ordinary multiples. -/
def ideal (L p : ℕ) [NeZero L] (x : ZMod L) : ℝ :=
  if (p : ℤ) ∣ x.valMinAbs then (p : ℝ) / L else 0

theorem mu_expect (L p : ℕ) [NeZero L] (F : ZMod L → ℝ) :
    (𝔼 a ∈ multiples L p, 𝔼 b ∈ multiples L p, F (b - a)) =
      ∑ x : ZMod L, mu L p x * F x := by
  simp only [mu, expect_mul, ite_mul, one_mul, zero_mul]
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro a _
  rw [← expect_sum_comm]
  simp

/-- A set of distinct multiples in an interval of length d has at most
one more element than the integer part of d / p. -/
private theorem count_residue {α : Type*} (S : Finset α) (f : α → ℤ) {p d : ℕ} {c : ℤ}
    (hf : ∀ z ∈ S, (p : ℤ) ∣ f z) (hinj : Function.Injective f)
    (h : ∀ z ∈ S, c ≤ f z ∧ f z < c + d) :
    S.card * p ≤ d + p := by
  let g := fun z => (f z - c).toNat
  have hg (z : α) (hz : z ∈ S) : (g z : ℤ) = f z - c :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (h z hz).1)
  have hmap : Set.MapsTo (fun z => g z / p) (↑S) (↑(range (d / p + 1))) := by
    intro z hz
    have hz' := (h z hz).2
    have hg' := hg z hz
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (show g z ≤ d by omega)))
  have hi : Set.InjOn (fun z => g z / p) (↑S) := by
    intro x hx y hy hxy
    change g x / p = g y / p at hxy
    have hmod : g x % p = g y % p := by
      apply Nat.modEq_iff_dvd.mpr
      rw [hg x hx, hg y hy, sub_sub_sub_cancel_right]
      exact dvd_sub (hf y hy) (hf x hx)
    have he : g x = g y := by
      calc
        g x = g x % p + p * (g x / p) := (Nat.mod_add_div _ _).symm
        _ = g y := by rw [hmod, hxy, Nat.mod_add_div]
    have he' := congrArg (fun n : ℕ => (n : ℤ)) he
    change (g x : ℤ) = g y at he'
    rw [hg x hx, hg y hy] at he'
    exact hinj (sub_left_inj.mp he')
  have hc := card_le_card_of_injOn _ hmap hi
  rw [card_range] at hc
  apply (Nat.mul_le_mul_right p hc).trans
  rw [Nat.add_mul, one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

private def window (L N : ℕ) [NeZero L] : Finset (ZMod L) :=
  univ.filter fun x => |x.valMinAbs| < (N : ℤ)

private def aligned (L p N : ℕ) [NeZero L] : Finset (ZMod L) :=
  (window L N).filter fun x => (p : ℤ) ∣ x.valMinAbs

private def ends (L p N : ℕ) [NeZero L] : Finset (ZMod L) :=
  (multiples L p).filter fun x => x.val < N ∨ L ≤ x.val + N

variable {L p N : ℕ} [NeZero L]

private theorem count_vals (S : Finset (ZMod L)) (hS : S ⊆ multiples L p)
    {d : ℕ} {c : ℤ} (h : ∀ z ∈ S, c ≤ z.val ∧ (z.val : ℤ) < c + d) :
    S.card * p ≤ d + p := by
  refine count_residue S (fun z => (z.val : ℤ)) ?_ ?_ h
  · intro z hz
    exact_mod_cast mem_multiples.mp (hS hz)
  · intro x y hxy
    change (x.val : ℤ) = y.val at hxy
    exact ZMod.val_injective L (by exact_mod_cast hxy)

private theorem count_all (L p : ℕ) [NeZero L] : (multiples L p).card * p ≤ L + p := by
  refine count_vals (c := 0) _ (Subset.refl _) ?_
  intro z _
  have := z.val_lt
  omega

private theorem count_aligned (L : ℕ) [NeZero L] (hpn : p ≤ N) :
    (aligned L p N).card * p ≤ 3 * N := by
  have hi : (aligned L p N).card * p ≤ 2*N + p := by
    refine count_residue (c := -(N : ℤ)) _ ZMod.valMinAbs
      (fun _ hz => (mem_filter.mp hz).2) ZMod.injective_valMinAbs ?_
    intro z hz
    have hx : |z.valMinAbs| < (N : ℤ) := (mem_filter.mp (mem_filter.mp hz).1).2
    obtain ⟨_,_⟩ := abs_lt.mp hx
    omega
  omega

private theorem count_ends (L : ℕ) [NeZero L] (hpn : p ≤ N) :
    (ends L p N).card * p ≤ 4 * N := by
  let A := (multiples L p).filter fun x => x.val < N
  let B := (multiples L p).filter fun x => L ≤ x.val + N
  have ha : A.card * p ≤ N + p := by
    refine count_vals (c := 0) _ (filter_subset _ _) ?_
    intro z hz
    have hz' : z.val < N := (mem_filter.mp hz).2
    omega
  have hb : B.card * p ≤ N + p := by
    refine count_vals (c := (L : ℤ) - N) _ (filter_subset _ _) ?_
    intro z hz
    have hz' : L ≤ z.val + N := (mem_filter.mp hz).2
    have := z.val_lt
    omega
  have he : ends L p N = A ∪ B := by
    ext x
    simp only [ends, A, B, mem_filter, mem_union, and_or_left]
  rw [he]
  apply (Nat.mul_le_mul_right p (card_union_le A B)).trans
  rw [Nat.add_mul]
  omega

/-- Ordered pairs in a set with a fixed difference. -/
private def hits (S : Finset (ZMod L)) (x : ZMod L) : ℝ :=
  ((S.filter fun a => x + a ∈ S).card : ℝ)

omit [NeZero L] in
private theorem hits_eq (S : Finset (ZMod L)) (x : ZMod L) :
    hits S x = ∑ a ∈ S, ∑ b ∈ S, if b - a = x then (1 : ℝ) else 0 := by
  simp [hits, sub_eq_iff_eq_add]

private theorem mul_mu (L p : ℕ) [NeZero L] (x : ZMod L) :
    ((multiples L p).card : ℝ)^2 * mu L p x = hits (multiples L p) x := by
  rw [mu, ← expect_product' (multiples L p) (multiples L p)
    (fun a b => if b - a = x then (1 : ℝ) else 0), sq, ← Nat.cast_mul,
    ← card_product, card_mul_expect, sum_product, hits_eq]

private theorem sum_hits_le (S D : Finset (ZMod L)) :
    (∑ x ∈ D, hits S x) ≤ (S.card : ℝ)^2 := by
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ D)
    (f := hits S) (fun x _ _ => by unfold hits; positivity)).trans
  simp only [hits_eq]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (ZMod L))) (t := S)]
  simp [sq]

private theorem wrap {x : ZMod L} (hx : |x.valMinAbs| < (N : ℤ)) (a : ZMod L) :
    ((x + a).val : ℤ) - a.val = x.valMinAbs ∨
      ((a.val < N ∨ L ≤ a.val + N) ∧ ((x + a).val < N ∨ L ≤ (x + a).val + N)) := by
  have hw := x.val_eq_ite_valMinAbs
  have ha := a.val_lt
  have hv := x.val_lt
  obtain ⟨hd1,hd2⟩ := abs_lt.mp hx
  by_cases hc : x.val + a.val < L
  · have h := ZMod.val_add_of_lt hc
    split at hw <;> omega
  · have h := ZMod.val_add_val_of_le (not_lt.mp hc)
    split at hw <;> omega

private theorem hits_lower {x : ZMod L} (hx : |x.valMinAbs| < (N : ℤ))
    (hp : (p : ℤ) ∣ x.valMinAbs) :
    ((multiples L p).card : ℝ) ≤ hits (multiples L p) x + (ends L p N).card := by
  let Q := multiples L p
  let A := ends L p N
  have hA : A ⊆ Q := filter_subset _ _
  have hs : Q \ A ⊆ Q.filter fun a => x + a ∈ Q := by
    intro a ha
    obtain ⟨ha,ha'⟩ := mem_sdiff.mp ha
    refine mem_filter.mpr ⟨ha, mem_multiples.mpr ?_⟩
    have hd : (p : ℤ) ∣ a.val := by exact_mod_cast mem_multiples.mp ha
    rcases wrap hx a with h | h
    · have he : ((x + a).val : ℤ) = x.valMinAbs + a.val := sub_eq_iff_eq_add.mp h
      have h' : (p : ℤ) ∣ (x + a).val := he.symm ▸ dvd_add hp hd
      exact_mod_cast h'
    · exact (ha' (mem_filter.mpr ⟨ha,h.1⟩)).elim
  have h := card_le_card hs
  rw [card_sdiff_of_subset hA] at h
  unfold hits
  exact_mod_cast Nat.sub_le_iff_le_add.mp h

private theorem hits_unaligned {x : ZMod L} (hx : |x.valMinAbs| < (N : ℤ))
    (hp : ¬ (p : ℤ) ∣ x.valMinAbs) :
    hits (multiples L p) x ≤ hits (ends L p N) x := by
  unfold hits
  apply Nat.cast_le.mpr
  apply card_le_card
  intro a ha
  obtain ⟨ha,hb⟩ := mem_filter.mp ha
  rcases wrap hx a with h | h
  · have hd : (p : ℤ) ∣ a.val := by exact_mod_cast mem_multiples.mp ha
    have he : (p : ℤ) ∣ (x + a).val := by exact_mod_cast mem_multiples.mp hb
    exact (hp (h ▸ dvd_sub he hd)).elim
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha,h.1⟩, mem_filter.mpr ⟨hb,h.2⟩⟩

private theorem scaled_ideal (hp : 0 < p) (hpl : p ≤ L) :
    ((multiples L p).card : ℝ) ≤ ((multiples L p).card : ℝ)^2 * ((p : ℝ)/L) ∧
    ((multiples L p).card : ℝ)^2 * ((p : ℝ)/L) ≤ ((multiples L p).card : ℝ) + 2 := by
  let M := ((multiples L p).card : ℝ)
  have hm : 0 ≤ M := by unfold M; positivity
  have hl : (0 : ℝ) < L := by exact_mod_cast hp.trans_le hpl
  have hlo : (L : ℝ) ≤ M*p := by unfold M; exact_mod_cast le_card_multiples_mul L hp
  have hhi : M*p ≤ (L : ℝ)+p := by unfold M; exact_mod_cast count_all L p
  have hp' : (p : ℝ) ≤ L := by exact_mod_cast hpl
  change M ≤ M^2 * ((p : ℝ)/L) ∧ M^2 * ((p : ℝ)/L) ≤ M + 2
  rw [← mul_div_assoc, le_div_iff₀ hl, div_le_iff₀ hl]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hlo hm]
  · linarith only [mul_le_mul_of_nonneg_left hhi hm, hhi, hp']

private theorem scaled_error (hp : 0 < p) (hpl : p ≤ L)
    {x : ZMod L} (hx : |x.valMinAbs| < (N : ℤ)) :
    ((multiples L p).card : ℝ)^2 * |mu L p x - ideal L p x| ≤
      (if (p : ℤ) ∣ x.valMinAbs then ((ends L p N).card : ℝ) + 2 else 0) +
      hits (ends L p N) x := by
  have habs (a b : ℝ) : a^2 * |b| = |a^2 * b| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
  rw [habs, mul_sub, mul_mu, ideal]
  split
  next hd =>
    have h := hits_lower hx hd
    have hu : hits (multiples L p) x ≤ ((multiples L p).card : ℝ) :=
      Nat.cast_le.mpr (card_filter_le _ _)
    obtain ⟨hl,hr⟩ := scaled_ideal hp hpl
    have h₀ : 0 ≤ hits (ends L p N) x := by unfold hits; positivity
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hu.trans hl))]
    linarith only [h,hr,h₀]
  next hd =>
    rw [mul_zero, sub_zero, zero_add, abs_of_nonneg (by unfold hits; positivity)]
    exact hits_unaligned hx hd

private theorem sum_scaled_error (hp : 0 < p) (hpl : p ≤ L) (N : ℕ) :
    ((multiples L p).card : ℝ)^2 * (∑ x ∈ window L N, |mu L p x - ideal L p x|) ≤
      ((aligned L p N).card : ℝ) * (((ends L p N).card : ℝ) + 2) +
      ((ends L p N).card : ℝ)^2 := by
  rw [mul_sum]
  apply (sum_le_sum (fun x hx => scaled_error hp hpl
    (show |x.valMinAbs| < (N : ℤ) from (mem_filter.mp hx).2))).trans
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  exact add_le_add le_rfl (sum_hits_le _ _)

/-- The integer main term on the short window has mass at most 3N/L. -/
theorem ideal_mass (hp : 0 < p) (hpn : p ≤ N) (hl : 10*N ≤ L) :
    (∑ x : ZMod L with |x.valMinAbs| < (N : ℤ), ideal L p x) ≤ 3 * ((N : ℝ)/L) := by
  have hl' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  change (∑ x ∈ window L N, ideal L p x) ≤ _
  unfold ideal
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast count_aligned L hpn) hl'.le

/-- The total error on small differences is quadratic in the relative length
of the window, including the contribution from pairs crossing the period. -/
theorem mu_distance (hp : 0 < p) (hpn : p ≤ N) (hl : 10*N ≤ L) :
    (∑ x : ZMod L with |x.valMinAbs| < (N : ℤ), |mu L p x - ideal L p x|) ≤
      100 * ((N : ℝ)/L)^2 := by
  let A := ((ends L p N).card : ℝ)
  let I := ((aligned L p N).card : ℝ)
  let M := ((multiples L p).card : ℝ)
  let S := ∑ x ∈ window L N, |mu L p x - ideal L p x|
  have hA : A*p ≤ 4*(N : ℝ) := by unfold A; exact_mod_cast count_ends L hpn
  have hI : I*p ≤ 3*(N : ℝ) := by unfold I; exact_mod_cast count_aligned L hpn
  have hM : (L : ℝ) ≤ M*p := by unfold M; exact_mod_cast le_card_multiples_mul L hp
  have hS : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  have hA' : 0 ≤ A := by unfold A; positivity
  have hpn' : (p : ℝ) ≤ N := by exact_mod_cast hpn
  have hL : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have ha : (A+2)*p ≤ 6*(N : ℝ) := by linarith only [hA, hpn']
  change S ≤ _
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hL 2)]
  calc
    S * (L : ℝ)^2 ≤ S * (M*p)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hM _) hS
    _ = (M^2 * S) * p^2 := by ring
    _ ≤ (I*(A+2) + A^2) * p^2 :=
      mul_le_mul_of_nonneg_right (sum_scaled_error hp (by omega : p ≤ L) N) (by positivity)
    _ = (I*p) * ((A+2)*p) + (A*p)^2 := by ring
    _ ≤ (3*(N : ℝ)) * (6*(N : ℝ)) + (4*(N : ℝ))^2 :=
      (add_le_add) (mul_le_mul hI ha (by positivity) (by positivity))
        (pow_le_pow_left₀ (by positivity) hA _)
    _ ≤ 100 * (N : ℝ)^2 := by linarith only [sq_nonneg (N : ℝ)]

end Chowla.Join
end
end
