import Mathlib
import Conjectures.Erdos.P436.C52LocalSieve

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

-- Chowla.Transport.ReverseAffine
/-! # Reversing a progression in the smooth factor -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct

namespace Chowla.Transport
open Chowla.Law

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s p P D : ℕ} {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {a : Orbit F.realification} {N M : ℝ}

def ratSub (r c : ℚ) (i : Unit) : MvPolynomial Unit ℚ :=
  MvPolynomial.C c + MvPolynomial.C r * MvPolynomial.X i

lemma rat_degree (r c : ℚ) (i : Unit) :
    ratSub r c i ∈ weightedSupportLE (fun _ : Unit => 1) 1 := by
  apply Submodule.add_mem
  · exact weightedSupportLE_C _ _ _
  · simpa only [zero_add] using weightedSupportLE_mul
      (weightedSupportLE_C (fun _ : Unit => 1) 0 r) (weightedSupportLE_X _ i)

def ratAffine (F : NilpotentLieFiltration L s) (r c : ℚ) : Orbit F →* Orbit F :=
  F.polynomialOrbitSubstitute (ratSub r c) (rat_degree r c)

lemma ratAffine_log (r c : ℚ) (g : Orbit F) :
    (ratAffine F r c g).log = substitute (ratSub r c) g.log := rfl

lemma ratAffine_comp (r c t z : ℚ) (g : Orbit F) :
    ratAffine F r c (ratAffine F t z g) = ratAffine F (t*r) (z+t*c) g := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero
  intro x
  change eval x ((ratAffine F r c (ratAffine F t z g)).log -
    (ratAffine F (t*r) (z+t*c) g).log) = 0
  rw [map_sub, ratAffine_log, ratAffine_log, ratAffine_log, eval_substitute,
    eval_substitute, eval_substitute, sub_eq_zero]
  apply congrArg (fun y => eval y g.log)
  funext i
  simp [ratSub]
  ring

@[simp] lemma ratAffine_id (g : Orbit F) : ratAffine F 1 0 g = g := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero
  intro x
  change eval x ((ratAffine F 1 0 g).log - g.log) = 0
  rw [map_sub, ratAffine_log, eval_substitute]
  simp [ratSub]

def reverse (F : NilpotentLieFiltration L s) (p : ℕ) (b : Fin p) : Orbit F →* Orbit F :=
  ratAffine F (1/(p:ℚ)) (-(b.val:ℚ)/p)

@[simp] lemma progression_reverse (b : Fin p) (g : Orbit F) :
    progression F p b (reverse F p b g) = g := by
  have hp : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt b.isLt))
  change ratAffine F (p:ℚ) (b.val:ℚ) (ratAffine F _ _ g) = g
  rw [ratAffine_comp, show 1/(p:ℚ)*p = 1 by field_simp, show -(b.val:ℚ)/p + 1/p*b.val = 0 by ring,
    ratAffine_id]

@[simp] lemma reverse_progression (b : Fin p) (g : Orbit F) :
    reverse F p b (progression F p b g) = g := by
  have hp : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt b.isLt))
  change ratAffine F (1/(p:ℚ)) (-(b.val:ℚ)/p) (ratAffine F (p:ℚ) (b.val:ℚ) g) = g
  rw [ratAffine_comp, show (p:ℚ)*(1/p) = 1 by field_simp, show (b.val:ℚ) + p*(-(b.val:ℚ)/p) = 0 by
    field_simp; ring, ratAffine_id]

lemma progression_injective (F : NilpotentLieFiltration L s) (p : ℕ) (b : Fin p) :
    Function.Injective (progression F p b) :=
  Function.LeftInverse.injective (reverse_progression b)

private lemma eval_rat (r c : ℚ) (z : Unit → ℝ) (f : Poly (ℝ ⊗[ℚ] L)) :
    eval₂ z (substitute (ratSub r c) f) =
      eval₂ (fun i => (c:ℝ) + (r:ℝ) * z i) f := by
  induction f using TensorProduct.inductionOn with
  | tmul q v =>
      simp only [substitute_tmul, eval₂_tmul]
      rw [MvPolynomial.comp_aeval_apply]
      simp [ratSub]
  | add f g hf hg => simp only [map_add, hf, hg]

lemma coordinate_ratAffine (r c : ℚ) (a : Orbit F.realification) (j : ι) :
    coordinate ((e.baseChange ℝ).coord j).toAddMonoidHom
      (ratAffine F.realification r c a).log =
      realAxisAffinePullback (fun _ => (c:ℝ)) (fun _ => (r:ℝ))
        (coordinate ((e.baseChange ℝ).coord j).toAddMonoidHom a.log) := by
  apply MvPolynomial.funext
  intro x
  rw [ratAffine_log, ← coordinate_eval₂, eval_rat, coordinate_eval₂, realAxisAffinePullback_eval]

lemma Slow.ratAffine (h : Slow F e N D a) (hN : 0 < N) (hM : 0 < M) (r c : ℚ)
    (hphys : |(c:ℝ)| + |(r:ℝ)| * M ≤ 4*N) :
    Slow F e M (affineCost s D) (Transport.ratAffine F.realification r c a) := by
  have hs := (slow_iff hN).mp h
  apply (slow_iff hM).mpr
  intro α j
  let Q := coordinate ((e.baseChange ℝ).coord j).toAddMonoidHom a.log
  have hdeg : Q.totalDegree ≤ s :=
    (degreeLE_one_iff_basis_totalDegree (e.baseChange ℝ) s a.log).mp a.degreeLE j
  have hcoeff (β) : |Q.coeff β| ≤ D / monomialScale (fun _ : Unit => N) β := by
    unfold Q
    rw [coeff_coordinate]
    exact hs β j
  have hcard : (Q.support.card:ℝ) ≤ ((s:ℝ)+1)*2^s := by
    have hx := polynomial_support_card_le Q hdeg
    rw [Fintype.card_unit] at hx
    exact_mod_cast hx
  have hl := realAxisAffinePullback_coeff_bound (fun _ => N) (fun _ => M)
    (fun _ => (c:ℝ)) (fun _ => (r:ℝ)) (fun _ => hN) (fun _ => hM) Q
    (by norm_num : (1:ℝ) ≤ 4) hcoeff (fun _ => hphys) hdeg α
  have he := congrArg (fun v : MvPolynomial Unit ℝ => v.coeff α)
    (coordinate_ratAffine (e := e) r c a j)
  rw [coeff_coordinate] at he
  change |((e.baseChange ℝ).coord j).toAddMonoidHom (coefficients _ α)| ≤ _
  rw [he]
  apply hl.trans
  apply div_le_div_of_nonneg_right _ (monomialScale_pos _ (fun _ => hM) α).le
  unfold affineCost
  push_cast
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard
    (Nat.cast_nonneg _)) (by positivity)

lemma Slow.inverse_progression (h : Slow F e N D a) (hN : 1 ≤ N)
    (hP : 0 < P) (hp : p ∈ primes P) (b : Fin p) :
    Slow F e (P*N) (affineCost s D) (reverse F.realification p b a) := by
  have hN' := zero_lt_one.trans_le hN
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (mem_primes.mp hp).2.pos
  have hl : (P:ℝ) ≤ p := Nat.cast_le.mpr (mem_primes.mp hp).1.1
  have hb : (b.val:ℝ) ≤ p := Nat.cast_le.mpr b.isLt.le
  unfold reverse
  apply h.ratAffine hN' (mul_pos (Nat.cast_pos.mpr hP) hN')
  push_cast
  rw [abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hp',
    abs_of_pos (by positivity : 0 < 1/(p:ℝ))]
  field_simp
  nlinarith only [hb, mul_le_mul_of_nonneg_right hl hN'.le,
    mul_le_mul_of_nonneg_right hN hp'.le,hp']

end Chowla.Transport
end
end

-- Chowla.Transport.Reindex
/-! # Independent affine changes of the two factors -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial

namespace Chowla.Transport
open Chowla.Law

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s p P D q : ℕ} {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {r a : Orbit F.realification} {N : ℝ}

lemma Gridded.reindex (h : Gridded F e q r) (u v : ℕ) :
    Gridded F e q (F.realification.polynomialOrbitSubstitute
      (affineSub u v) (affine_degree u v) r) := by
  intro α i
  rw [F.realification.polynomialOrbitSubstitute_log, coefficients_substitute]
  simp only [realCoords, map_sum, Finsupp.finsetSum_apply, Finset.mul_sum]
  apply Whole.sum
  intro β _
  rw [map_rat_smul, Finsupp.smul_apply, Rat.smul_def, mul_left_comm]
  exact (affine_integral u v α β).mul (h β i)

theorem Quality.extend (h : Quality F e N D a r) (hN : 1 ≤ N)
    (hP : 0 < P) (hp : p ∈ primes P) (b : Fin p) (u v : ℕ) :
    Quality F e (P*N) (affineCost s D)
      (reverse F.realification p b a)
      (F.realification.polynomialOrbitSubstitute (affineSub u v) (affine_degree u v) r) := by
  obtain ⟨ha,q,hq,hd,hr⟩ := h
  exact ⟨ha.inverse_progression hN hP hp b,q,hq,hd.trans (affineCost_ge s D),hr.reindex u v⟩

end Chowla.Transport
end
end

-- Chowla.Pair.LatticeModel
noncomputable section
noncomputable section
open Finset
namespace Chowla.LocalLift

open OAI.Erdos3
open scoped TensorProduct
open Transport (rem progression Quality)
open Orbit.Affine (Pulls)

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s d e n k P H Q Q' m : ℕ} {u q ε : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

/-- The source of the child trajectories is specified by its filtration.
The readout, metric and lattice come from E and are allowed to vary. -/
theorem lattice_of_model (A : Data D B π (k+1) u)
    (K : LieSubalgebra ℚ L) [TopologicalSpace (ℝ ⊗[ℚ] K)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)] [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)]
    [T2Space (ℝ ⊗[ℚ] K)]
    (F : NilpotentLieFiltration K s)
    (hF : ∀ j, ∀ x ∈ F.layer j, K.incl x ∈ D.filtration.layer j)
    (E : RationalFilteredNilmanifold K s n) (he : E.filtration = F)
    (R : Data E B (π.comp K.incl) k q)
    (g : Paths B.filtration)
    (hg : g ∈ (A.orbit.π.comp (Direct.projectOrbit F D.filtration K.incl hF)).range)
    (hQ' : 1 ≤ Q') (hq' : (Q':ℝ) ≤ Real.exp q) {t W : ℕ}
    (ht : 0 < t) (ht' : Q*t ≤ Q') (hW : Q*(W+1) ≤ Q')
    (hpull : ∀ hι : ∀ j x, x ∈ E.filtration.layer j → K.incl x ∈ D.filtration.layer j,
      ∀ a r : Paths D.filtration,
      D.filtration.PolynomialSlowBound D.basis Freeze.wt (fun _ => (↑(P*H))) (Real.exp u)
        (Freeze.orbitCoord D a) →
      D.filtration.PolynomialRationalGrid D.basis Freeze.wt m (Freeze.orbitCoord D r) →
      Freeze.Pullback E D K.incl hι (P*H) t W a r) :
    LatticeChild A (Direct.projectOrbit F D.filtration K.incl hF) g P H Q Q' m q := by
  subst F
  let ι := Direct.projectOrbit E.filtration D.filtration K.incl hF
  have hπ : A.orbit.π.comp ι = R.orbit.π :=
    projection_comp E.filtration D.filtration B.filtration K.incl π
      hF A.layers R.layers (fun _ => rfl)
  have hr : g ∈ R.orbit.π.range := by rw [← hπ]; exact hg
  refine ⟨E.Space,R.orbit,?_,?_,.intrinsic R hQ' hq' hr,?_⟩
  · exact fun x => (DFunLike.congr_fun hπ x).symm
  · intro p b x
    refine ⟨Transport.reverse E.filtration.realification p b x,?_,?_⟩
    · change progression D.filtration.realification p b
        (Direct.projectOrbit E.filtration D.filtration K.incl hF
          (Transport.reverse E.filtration.realification p b x)) = _
      rw [← Direct.projectOrbit_progression,Transport.progression_reverse]
    · intro i
      rw [← R.progression_read,Transport.progression_reverse]
  · intro a r hs hgrid
    exact ⟨t,W,ht,ht',hW,hpull hF a r hs hgrid⟩

theorem lattice_budget (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ u : ℝ, 1 ≤ u →
      let v := (u+c)^c
      u+v+2 ≤ (u+C)^C ∧ (v+2)^4 ≤ (u+C)^C := by
  let X : Polynomial ℕ := Polynomial.X
  let V := (X + Polynomial.C c)^c
  obtain ⟨C,hC,h⟩ := exists_natPolynomial_eval_budget
    (X+V+2+(V+2)^4)
  refine ⟨C,hC,fun u hu => ?_⟩
  let v := (u+c)^c
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have h₁ : u+v+2+(v+2)^4 ≤ (u+C)^C := by
    simpa [X,V,v,Polynomial.eval₂_pow] using h u hu₀
  have hv : 0 ≤ v := by unfold v; positivity
  exact ⟨(le_add_of_nonneg_right (by positivity : 0 ≤ (v+2)^4)).trans h₁,
    (le_add_of_nonneg_left (by positivity : 0 ≤ u+v+2)).trans h₁⟩

theorem lattice_size {v : ℝ} (hv : 0 ≤ v) (hQ : (Q:ℝ) ≤ Real.exp u)
    {y : ℕ} (hy : (y:ℝ) ≤ Real.exp v) :
    Q*(y+1) ≤ ⌈Real.exp (u+v+1)⌉₊ := by
  have h₁ : (y:ℝ)+1 ≤ Real.exp v * Real.exp 1 := by
    calc
      _ ≤ Real.exp v * 2 := by linarith [Real.one_le_exp hv]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1])
        (Real.exp_pos _).le
  apply (Nat.cast_le (α := ℝ)).mp
  refine le_trans ?_ (Nat.le_ceil _)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Real.exp_add,Real.exp_add,mul_assoc]
  exact mul_le_mul hQ h₁ (by positivity) (Real.exp_pos _).le

end Chowla.LocalLift
end
end

-- Chowla.Transport.NativeOperations
/-! # Multiplication in a rational basis not adapted to the layers -/

noncomputable section
noncomputable section
open Module OAI.Erdos3

namespace Chowla.Transport

lemma Cost.mapCap {f : Data → ℕ} (h : Cost f) (s : ℕ) :
    Cost (fun u => Transport.mapCap s u.d u.d u.H (f u)) := by
  unfold Transport.mapCap
  simp only [pow_mul]
  exact ((dim.mul height).mul h).sup (((height.pow (s+1)).dim_pow.dim_pow).mul h)

lemma product_rebased (s C K : ℕ) :
    ∃ B, ∀ d H D, mapCap s d d H (productCap C K d H (mapCap s d d H D)) ≤
      productCap B B d H D := by
  obtain ⟨B,_,h⟩ := (((Cost.input.mapCap s).product C K).mapCap s).bound
  refine ⟨B,?_⟩
  intro d H D
  obtain ⟨hp,hd,hh,_,hb⟩ := parameter_bounds d H D
  have he := h ⟨d,H,D,parameter d H D,zero_le_one.trans hp,hd,hh,hb⟩
  exact (Nat.cast_le.mp (he.trans (Nat.le_ceil _))).trans
    ((le_max_left _ _).trans (le_max_right _ _))

def intrinsicHeight (p : ℝ) := ⌈Real.exp ((p+3)^11)⌉₊

lemma intrinsicHeight_le {p : ℝ} (hp : 0 ≤ p) :
    (intrinsicHeight p : ℝ) ≤ Real.exp ((p+3)^11 + 1) :=
  ceil_exp_le_exp_add_one (pow_nonneg (by linarith) _)

lemma intrinsicHeight_ge {p : ℝ} (hp : 0 ≤ p) :
    ⌈Real.exp p⌉₊ ≤ intrinsicHeight p ∧ ⌈Real.exp ((p+2)^4)⌉₊ ≤ intrinsicHeight p := by
  have hq : 1 ≤ p+3 := by linarith
  refine ⟨Nat.ceil_mono (Real.exp_le_exp.mpr ?_),Nat.ceil_mono (Real.exp_le_exp.mpr ?_)⟩
  · exact (show p ≤ p+3 by linarith).trans (le_self_pow₀ hq (by decide))
  · exact (pow_le_pow_left₀ (by linarith : 0 ≤ p+2) (by linarith : p+2 ≤ p+3) 4).trans
      (pow_le_pow_right₀ hq (by decide))

theorem intrinsic_operations_exist (s : ℕ) :
    ∃ B : ℕ, ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) (p : ℝ),
      D.GeometryComplexityLE p →
      Operations D.filtration D.basis (productCap B B d (intrinsicHeight p)) := by
  obtain ⟨C,K,ho⟩ := operations_exist s
  obtain ⟨B,hB⟩ := product_rebased s C K
  refine ⟨B,?_⟩
  intro L _ _ d D p hD
  have hp := (Nat.cast_nonneg (α := ℝ) d).trans hD.1
  have hq : 1 ≤ p+3 := by linarith
  have hd : (Fintype.card (Fin d):ℝ) ≤ p := by simpa using hD.1
  obtain ⟨b,w,_,_,_,hf,hb,hi,hbr⟩ :=
    D.filtration.exists_bounded_sorted_adapted_basis_logHeight D.basis
      (fun i => D.layerBasis i) (fun i => (D.layerBasis i).span_eq)
      hp hd hD.2.2.2 hD.2.2.1
  have hH : 1 ≤ intrinsicHeight p := one_le_ceil_exp _
  have hbe (i j) : RationalHeightLE (D.basis.repr (b i) j) (intrinsicHeight p) :=
    rationalHeightLE_ceil_exp ((hb i j).trans ((show p+1 ≤ p+3 by linarith).trans
      (le_self_pow₀ hq (by decide))))
  have hei (i j) : RationalHeightLE (b.repr (D.basis i) j) (intrinsicHeight p) :=
    rationalHeightLE_ceil_exp ((hi i j).trans (pow_le_pow_right₀ hq (by decide)))
  have hcard : Fintype.card (Fin (finrank ℚ L)) = d := by
    simp only [Fintype.card_fin, finrank_eq_card_basis D.basis]
  have h' := ho D.filtration b w hf _ hH
    (fun i j k => rationalHeightLE_ceil_exp (hbr i j k))
  rw [hcard] at h'
  refine ⟨fun X => le_max_left _ _, ?_, ?_⟩
  · intro N X a r x y hN ha hx
    have ha' := ha.rebase hN.le b hei
    have hx' := hx.rebase hN.le b hei
    rw [hcard, Fintype.card_fin] at ha' hx'
    have hxy := (h'.prod hN ha' hx').rebase hN.le D.basis hbe
    rw [hcard, Fintype.card_fin] at hxy
    exact hxy.mono (hB d _ X)
  · intro N X P p x y hN hP hp b h
    exact h.progression hN hP hp b

end Chowla.Transport
end
end

-- Chowla.Transport.Native
/-! # Uniform progression transport in the original nilmanifold basis -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 Filter

namespace Chowla.Transport
open Chowla.Sieve

lemma intrinsic_envelope_bound (s C : ℕ) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ p : ℝ, 0 ≤ p → ∀ d D : ℕ, (d:ℝ) ≤ p → (D:ℝ) ≤ Real.exp p →
      envelope s C C d (intrinsicHeight p) D ≤ cap B p := by
  obtain ⟨K,_,h⟩ := envelope_bound s C C
  let R : Polynomial ℕ :=
    ((Polynomial.X + Polynomial.C 3)^11 + 1 + Polynomial.C K)^K
  obtain ⟨B,hB,hR⟩ := exists_natPolynomial_eval_budget R
  refine ⟨B,hB,?_⟩
  intro p hp d D hd hb
  have hq : 1 ≤ p+3 := by linarith
  have hl : p ≤ (p+3)^11+1 :=
    (show p ≤ p+3 by linarith).trans ((le_self_pow₀ hq (by decide)).trans
      (le_add_of_nonneg_right zero_le_one))
  have he := h _ (hp.trans hl) d _ D (hd.trans hl) (intrinsicHeight_le hp)
    (hb.trans (Real.exp_le_exp.mpr hl))
  have hR' := hR p hp
  simp only [R, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Nat.coe_castRingHom, Nat.cast_ofNat] at hR'
  exact Nat.cast_le.mp (he.trans ((Real.exp_le_exp.mpr hR').trans (Nat.le_ceil _)))

/-- The input has no requirement that its rational basis be adapted.
The target subspaces may be images of filtration layers in another
nilmanifold of the same complexity, via intrinsic_image_spanned. -/
theorem intrinsic_factor_uniform {s : ℕ} (hs : 1 ≤ s) :
    ∃ B w : ℕ, 2 ≤ B ∧ 0 < w ∧ ∀ᶠ T : ℕ in atTop,
      ∀ (u : ℝ), 0 ≤ u → ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) (A : Target D.filtration),
      D.GeometryComplexityLE u →
      ∀ X : ℕ, (X:ℝ) ≤ Real.exp u →
      (∀ j, Spanned D.basis ⌈Real.exp ((u+2)^4)⌉₊ (A.space j)) →
      ∀ (P : ℕ) (N : ℝ), 2^((T*cap B u)^w) ≤ P → 1 ≤ N →
        ((2:ℝ)^s+1)*((T*cap B u : ℕ):ℝ)^w*(cap B u:ℝ)^2 < N →
        Controlled (progression D.filtration.realification) A.real.group
          (Quality D.filtration D.basis N X)
          (Quality D.filtration D.basis (P*N) (cap B u))
          (Quality D.filtration D.basis N (cap B u)) P T 1 (cap B u) := by
  obtain ⟨C,hC⟩ := intrinsic_operations_exist s
  obtain ⟨B,hB,he⟩ := intrinsic_envelope_bound s C
  obtain ⟨w,hw,hrec⟩ := prime_recurrence_uniform s
  obtain ⟨T₀,h₀⟩ := eventually_atTop.mp hrec
  refine ⟨B,w,hB,hw,?_⟩
  filter_upwards [eventually_ge_atTop T₀] with T hT
  intro u hu L _ _ d D A hD X hX hA P N hp hN hsml
  have hH : 1 ≤ intrinsicHeight u := one_le_ceil_exp _
  have hF (j : ℕ) := (intrinsic_spanned D hD j).mono (intrinsicHeight_ge hu).1
  have hA' (j : ℕ) := (hA j).mono (intrinsicHeight_ge hu).2
  have h : Operations D.filtration D.basis (productCap C C (Fintype.card (Fin d)) (intrinsicHeight u)) := by
    simpa only [Fintype.card_fin] using hC D u hD
  have hen : envelope s C C (Fintype.card (Fin d)) (intrinsicHeight u) X ≤ cap B u := by
    simpa only [Fintype.card_fin] using he u hu d X hD.1 hX
  have hr := h₀ _ (hT.trans (Nat.le_mul_of_pos_right _ (cap_pos B u))) P hp
  exact A.factor_of_operations hs hH hF hA' h hr (cap_pos B u) hen hN
    (Nat.lt_two_pow_self.trans_le hp) (by rwa [Nat.cast_pow])

end Chowla.Transport
end
end

-- Chowla.Transport.Finite
/-! # Finite transport at the scales of the lift comparison -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 Filter

namespace Chowla.Transport

lemma controlled_weaken {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s P T T' X Y Z : ℕ} {N : ℝ} {F : NilpotentLieFiltration L s}
    {G : Subgroup (Orbit F.realification)} {e : Basis ι ℚ L}
    (h : Controlled (progression F.realification) G (Quality F e N X)
      (Quality F e (P*N) Y) (Quality F e N Y) P T 1 Y)
    (ht : T' ≤ T) (hy : Y ≤ Z) :
    Controlled (progression F.realification) G (Quality F e N X)
      (Quality F e (P*N) Z) (Quality F e N Z) P T' 1 Z := by
  intro g
  obtain ⟨E,hE,he,S,hS,hs,hrow⟩ := h g
  refine ⟨E,hE,(Nat.mul_le_mul_right _ ht).trans he,S,hS.trans hy,?_,?_⟩
  · intro z hz
    exact ⟨(hs z hz).1.mono hy, (hs z hz).2⟩
  · intro p hp he b a r har hg
    obtain ⟨z,hz,hl,hr,hres⟩ := hrow p hp he b a r har hg
    exact ⟨z,hz,hl,hr,hres.mono hy⟩

theorem intrinsic_factor_finite {s : ℕ} (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → ∀ P H₀ H : ℕ, H₀ ≤ H →
      (H₀:ℝ)^(1/20:ℝ) ≤ Real.log P → Real.exp ((u+C)^C) ≤ H₀ →
      ∀ T : ℕ, (T:ℝ) ≤ Real.exp u →
      ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) (A : Target D.filtration),
      D.GeometryComplexityLE u →
      ∀ X : ℕ, (X:ℝ) ≤ Real.exp u →
      (∀ j, Spanned D.basis ⌈Real.exp ((u+2)^4)⌉₊ (A.space j)) →
      Controlled (progression D.filtration.realification) A.real.group
        (Quality D.filtration D.basis H X)
        (Quality D.filtration D.basis ((P:ℝ)*H) (cap C u))
        (Quality D.filtration D.basis H (cap C u)) P T 1 (cap C u) := by
  obtain ⟨B,w,_,_,h⟩ := intrinsic_factor_uniform hs
  obtain ⟨R,hR⟩ := eventually_atTop.mp h
  obtain ⟨C,hC,hroom⟩ := finite_room s w R B
  refine ⟨C,hC,?_⟩
  intro u hu P H₀ H hH hl he T hT L _ _ d D A hD X hX hA
  obtain ⟨hy,hp,hn,hsmall⟩ := hroom u hu P H₀ H hH hl he
  have ht : T ≤ repeatCount R u :=
    (Nat.cast_le.mp (hT.trans (Nat.le_ceil _))).trans (Nat.le_add_left _ _)
  exact controlled_weaken (hR (repeatCount R u) (Nat.le_add_right _ _) u hu D A hD X hX hA
    P H hp hn hsmall) ht hy

end Chowla.Transport
end
end

-- Chowla.Transport.UniformMaps
/-! # Uniform height costs for coefficientwise maps and product pairs -/

noncomputable section
noncomputable section
open Module OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Transport

theorem cap_upper (B : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (cap B u : ℝ) ≤ Real.exp ((u+B)^B + 1) :=
  ceil_exp_le_exp_add_one (by positivity)

lemma mapCap_dim_le (s d m H D : ℕ) (hh : 1 ≤ H) :
    mapCap s d m H D ≤ mapCap s (max d m) (max d m) H D := by
  apply max_le_max
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))
  · apply Nat.mul_le_mul_right
    exact Nat.pow_le_pow_right hh (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)))

lemma mapCap_uniform (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → ∀ d m D : ℕ, (d:ℝ) ≤ u →
      (m:ℝ) ≤ u → (D:ℝ) ≤ Real.exp u →
      mapCap s d m ⌈Real.exp u⌉₊ D ≤ cap C u := by
  obtain ⟨B,_,h⟩ := (Cost.input.mapCap s).bound
  let Q : Polynomial ℕ := (Polynomial.X + 1 + Polynomial.C B)^B
  obtain ⟨C,hC,hQ⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C,hC,?_⟩
  intro u hu d m D hd hm hb
  have hu' : u ≤ u+1 := le_add_of_nonneg_right zero_le_one
  have hdm : (↑(max d m):ℝ) ≤ u+1 := by
    rw [Nat.cast_max]
    exact (max_le hd hm).trans hu'
  have hv := h ⟨max d m,⌈Real.exp u⌉₊,D,u+1,hu.trans hu',hdm,
    ceil_exp_le_exp_add_one hu,hb.trans (Real.exp_le_exp.mpr hu')⟩
  have hq := hQ u hu
  simp only [Q, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Nat.coe_castRingHom] at hq
  apply (mapCap_dim_le _ _ _ _ _ (one_le_ceil_exp u)).trans
  exact Nat.cast_le.mp (hv.trans ((Real.exp_le_exp.mpr hq).trans (Nat.le_ceil _)))

theorem Quality.by_degree_uniform (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M] [Fintype ι] [Fintype κ]
      {t D : ℕ} {F : NilpotentLieFiltration L s} {B : NilpotentLieFiltration M t}
      {e : Basis ι ℚ L} {f : Basis κ ℚ M} {N u : ℝ}
      {a r : Orbit F.realification} {x y : Orbit B.realification},
      0 ≤ N → 0 ≤ u → (Fintype.card ι:ℝ) ≤ u → (Fintype.card κ:ℝ) ≤ u →
      (D:ℝ) ≤ Real.exp u → Quality F e N D a r →
      ∀ S : ℕ → L →ₗ[ℚ] M,
      (∀ j, j ≤ s → ∀ i k, rationalLogHeight (f.repr (S j (e i)) k) ≤ u) →
      ByDegree S a x → ByDegree S r y → Quality B f N (cap C u) x y := by
  obtain ⟨C,hC,h⟩ := mapCap_uniform s
  refine ⟨C,hC,?_⟩
  intro L M ι κ _ _ _ _ _ _ t D F B e f N u a r x y hN hu hd hm hb ha S hs hx hy
  exact (ha.by_degree hN S (fun j hj i k => rationalHeightLE_ceil_exp (hs j hj i k))
    hx hy).mono (h u hu _ _ _ hd hm hb)

lemma productCap_uniform (C K : ℕ) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ u : ℝ, 0 ≤ u → ∀ d D : ℕ, (d:ℝ) ≤ u → (D:ℝ) ≤ Real.exp u →
      productCap C K d (intrinsicHeight u) D ≤ cap B u := by
  obtain ⟨J,_,h⟩ := (Cost.input.product C K).bound
  let Q : Polynomial ℕ := ((Polynomial.X + Polynomial.C 3)^11 + 1 + Polynomial.C J)^J
  obtain ⟨B,hB,hQ⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨B,hB,?_⟩
  intro u hu d D hd hb
  have hq : 1 ≤ u+3 := by linarith
  have hl : u ≤ (u+3)^11+1 :=
    (show u ≤ u+3 by linarith).trans ((le_self_pow₀ hq (by decide)).trans
      (le_add_of_nonneg_right zero_le_one))
  have hv := h ⟨d,intrinsicHeight u,D,(u+3)^11+1,hu.trans hl,hd.trans hl,intrinsicHeight_le hu,
    hb.trans (Real.exp_le_exp.mpr hl)⟩
  have hq' := hQ u hu
  simp only [Q, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Nat.coe_castRingHom, Nat.cast_ofNat] at hq'
  exact Nat.cast_le.mp (hv.trans ((Real.exp_le_exp.mpr hq').trans (Nat.le_ceil _)))

theorem Quality.product_uniform (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) {N u : ℝ} {X : ℕ}
      {a r x y : Orbit D.filtration.realification},
      0 < N → D.GeometryComplexityLE u → (X:ℝ) ≤ Real.exp u →
      Quality D.filtration D.basis N X a r → Quality D.filtration D.basis N X x y →
      Quality D.filtration D.basis N (cap C u) (a*x) (r*y) := by
  obtain ⟨K,hK⟩ := intrinsic_operations_exist s
  obtain ⟨C,hC,h⟩ := productCap_uniform K K
  refine ⟨C,hC,?_⟩
  intro L _ _ d D N u X a r x y hN hD hx h₁ h₂
  have h₁' : Quality D.filtration D.basis N X a y := ⟨h₁.1,h₂.2⟩
  have h₂' : Quality D.filtration D.basis N X x r := ⟨h₂.1,h₁.2⟩
  exact ((hK D u hD).prod hN h₁' h₂').mono
    (h u ((Nat.cast_nonneg d).trans hD.1) d X hD.1 hx)

end Chowla.Transport
end
end

-- Chowla.Transport.Period
/-! # Quantitative rational extension of a residual coset -/

noncomputable section
noncomputable section
open Module OAI.Erdos3

namespace Chowla.Transport

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s d p q : ℕ}
    {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {r : Orbit F.realification} {u v : ℝ}

def SmallGrid (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (u : ℝ)
    (r : Orbit F.realification) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ Real.exp u ∧ Gridded F e q r

lemma SmallGrid.mono (h : SmallGrid F e u r) (h' : u ≤ v) : SmallGrid F e v r := by
  obtain ⟨q,hq,hb,hr⟩ := h
  exact ⟨q,hq,hb.trans (Real.exp_le_exp.mpr h'),hr⟩

lemma SmallGrid.reindex (h : SmallGrid F e u r) (a c : ℕ) :
    SmallGrid F e u (F.realification.polynomialOrbitSubstitute
      (affineSub a c) (affine_degree a c) r) := by
  obtain ⟨q,hq,hb,hr⟩ := h
  exact ⟨q,hq,hb,hr.reindex a c⟩

lemma SmallGrid.progression_inv (h : SmallGrid F e u r) (b : Fin p) :
    SmallGrid F e u (progression F.realification p b r)⁻¹ := by
  obtain ⟨q,hq,hb,hr⟩ := h
  exact ⟨q,hq,hb,(hr.progression b).inv⟩

lemma SmallGrid.quality (h : SmallGrid F e u r) :
    Quality F e 1 ⌈Real.exp u⌉₊ 1 r := by
  obtain ⟨q,hq,hb,hr⟩ := h
  exact ⟨(quality_one F e 1 (one_le_ceil_exp _)).1,q,hq,
    Nat.cast_le.mp (hb.trans (Nat.le_ceil _)),hr⟩

def gridLoss (C : ℕ) (u : ℝ) := (u+1+C)^C + 1

lemma gridLoss_ge {C : ℕ} (hC : 2 ≤ C) (hu : 0 ≤ u) : u ≤ gridLoss C u := by
  have h₁ : u ≤ u+1+C := by linarith [Nat.cast_nonneg (α := ℝ) C]
  have h₂ : 1 ≤ u+1+C := by linarith [Nat.cast_nonneg (α := ℝ) C]
  exact h₁.trans ((le_self_pow₀ h₂ (by omega)).trans (le_add_of_nonneg_right zero_le_one))

theorem grid_product_uniform (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    (D : RationalFilteredNilmanifold L s d) {u : ℝ}
    {r y : Orbit D.filtration.realification},
    D.GeometryComplexityLE u →
    SmallGrid D.filtration D.basis u r → SmallGrid D.filtration D.basis u y →
    SmallGrid D.filtration D.basis (gridLoss C u) (r*y) := by
  obtain ⟨C,hC,h⟩ := Quality.product_uniform s
  refine ⟨C,hC,?_⟩
  intro L _ _ d D u r y hD hr hy
  have hu := (Nat.cast_nonneg (α := ℝ) d).trans hD.1
  have hu' : u ≤ u+1 := le_add_of_nonneg_right zero_le_one
  have hx := h D zero_lt_one (hD.mono _ hu') (ceil_exp_le_exp_add_one hu)
    hr.quality hy.quality
  obtain ⟨q,hq,hb,ht⟩ := hx.2
  exact ⟨q,hq,(Nat.cast_le.mpr hb).trans (cap_upper C (hu.trans hu')),ht⟩

theorem period_extension (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    (D : RationalFilteredNilmanifold L s d) {u : ℝ}
    {R₀ r : Orbit D.filtration.realification},
    D.GeometryComplexityLE u →
    SmallGrid D.filtration D.basis u R₀ → SmallGrid D.filtration D.basis u r →
    ∀ {p : ℕ} (b : Fin p),
      let z := (progression D.filtration.realification p b R₀)⁻¹ * r
      SmallGrid D.filtration D.basis ((u+C)^C) z ∧
        ∀ a c : ℕ, SmallGrid D.filtration D.basis ((u+C)^C)
          (R₀ * D.filtration.realification.polynomialOrbitSubstitute
            (affineSub a c) (affine_degree a c) z) := by
  obtain ⟨K,hK,h⟩ := grid_product_uniform s
  let R : Polynomial ℕ := ((Polynomial.X + 1 + Polynomial.C K)^K + 1 + 1 + Polynomial.C K)^K + 1
  obtain ⟨C,hC,hR⟩ := exists_natPolynomial_eval_budget R
  refine ⟨C,hC,?_⟩
  intro L _ _ d D u R₀ r hD h₀ hr p b
  have hu := (Nat.cast_nonneg (α := ℝ) d).trans hD.1
  have h₁ := gridLoss_ge hK hu
  have h₂ : gridLoss K (gridLoss K u) ≤ (u+C)^C := by
    simpa only [R, gridLoss, Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Nat.coe_castRingHom] using hR u hu
  have hz := h D hD (h₀.progression_inv b) hr
  refine ⟨hz.mono ((gridLoss_ge hK (hu.trans h₁)).trans h₂),?_⟩
  intro a c
  exact (h D (hD.mono _ h₁) (h₀.mono h₁) (hz.reindex a c)).mono h₂

end Chowla.Transport
end
end

-- Chowla.MarkedGraph.Affine
/-! # Extending a local pair along an affine prime row -/

noncomputable section
noncomputable section

open OAI.Erdos3
open Real (exp exp_pos exp_le_exp exp_add add_one_le_exp)
open scoped TensorProduct
namespace Chowla.LocalLift
open Transport (Quality Slow SmallGrid affineCost progression)

private lemma wrapped_read {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (z : Transport.Orbit D.filtration.realification)
    (i : ℕ) :
    (QuotientGroup.mk (Freeze.valAt D i (Transport.wrap D.filtration z)) : D.Space) =
      OrbitNet.point D.filtration.realification D.realLattice z i := by
  simp only [Freeze.valAt,Transport.wrap,MonoidHom.comp_apply,
    MulEquiv.toMonoidHom_eq_coe,MonoidHom.coe_ofClass,MulEquiv.symm_apply_apply,OrbitNet.point]

/-- Extend the slow factor by inverse substitution. For the rational factor only
the residual in the projection kernel is reindexed modulo its short period. -/
theorem affine_extension (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d e k : ℕ} {D : RationalFilteredNilmanifold L s d}
      {B : RationalFilteredNilmanifold M s e} {π : L →ₗ⁅ℚ⁆ M} {u : ℝ},
      1 ≤ u → ∀ (A : Data D B π k u) (P H p : ℕ), 0 < H → exp ((u+C)^C) < P →
      p ∈ Law.primes P → ∀ (b : Fin p) (a r : Transport.Orbit D.filtration.realification)
      (Y : ℕ), (Y:ℝ) ≤ exp u → Quality D.filtration D.basis H Y a r →
      ∀ (x y : Transport.Orbit B.filtration.realification),
      A.orbit.π a = progression B.filtration.realification p b x →
      A.orbit.π r = progression B.filtration.realification p b y →
      ∀ r₀ : Transport.Orbit D.filtration.realification, A.orbit.π r₀ = y →
      SmallGrid D.filtration D.basis u r₀ →
      ∃ a' r', A.orbit.π a' = x ∧ A.orbit.π r' = y ∧ A.affine.line b a' = a ∧
      (∀ i, A.orbit.read (A.affine.line b r') i = A.orbit.read r i) ∧ ∃ X : ℕ,
      (X:ℝ) ≤ exp ((u+C)^C) ∧ Quality D.filtration D.basis (↑(P*H):ℝ) X a' r' := by
  obtain ⟨K,hK,hgrid⟩ := Transport.period_extension s
  obtain ⟨J,hJ,hperiod⟩ := Freeze.exists_period s
  let W := (s+1)*2^s*4^s
  let R : Polynomial ℕ := ((Polynomial.X + Polynomial.C K)^K + Polynomial.C J)^J +
    Polynomial.C W + Polynomial.X
  obtain ⟨C,hC,hbud⟩ := exists_natPolynomial_eval_budget R
  refine ⟨C,hC,?_⟩
  intro L M _ _ _ _ _ _ _ _ d e k D B π u hu A P H p hH hP hp b a r Y hY hQ x y ha hr r₀ hr₀ h₀
  have hu₀ := zero_le_one.trans hu
  have hbig : ((u+K)^K + J)^J + W + u ≤ (u+C)^C := by
    simpa only [R,Polynomial.eval₂_add,Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C,
      Nat.coe_castRingHom] using hbud u hu₀
  have hKbig : u ≤ (u+K)^K :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
      (le_self_pow₀ (hu.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))) (by omega))
  have hJbig : (u+K)^K ≤ ((u+K)^K + J)^J :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
      (le_self_pow₀ ((hu.trans hKbig).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))) (by omega))
  have hcost : ((u+K)^K + J)^J ≤ (u+C)^C := by linarith [Nat.cast_nonneg (α := ℝ) W]
  have hP' : 0 < P := Nat.cast_pos.mp ((exp_pos _).trans hP)
  obtain ⟨hs,q,hq,hqY,hg⟩ := hQ
  obtain ⟨a',hax,ha',hs'⟩ := A.affine.smooth b
    (bound := Slow D.filtration D.basis ((P:ℝ)*H) (affineCost s Y))
    ha (Transport.progression_injective B.filtration.realification p b)
    ⟨Transport.reverse D.filtration.realification p b a, Transport.progression_reverse b a,
      hs.inverse_progression (Nat.one_le_cast.mpr hH) hP' hp b⟩
  have hsmall : SmallGrid D.filtration D.basis u r :=
    ⟨q,hq,(Nat.cast_le.mpr hqY).trans hY,hg⟩
  let z := (progression D.filtration.realification p b r₀)⁻¹ * r
  obtain ⟨⟨m,hm,hmB,hmz⟩,hres⟩ := hgrid D A.source h₀ hsmall b
  obtain ⟨t,ht,htB,hcos⟩ := hperiod D ((u+K)^K) (hu.trans hKbig)
    (A.source.mono _ hKbig) m hm hmB
  have htp : t < p := Nat.cast_lt.mp <| htB.trans_lt <| (exp_le_exp.mpr hcost).trans_lt
    (hP.trans_le (Nat.cast_le.mpr (Law.mem_primes.mp hp).1.1))
  have hread : ∀ n m, n ≡ m [MOD t] → A.orbit.read z n = A.orbit.read z m := by
    intro n m hnm
    have he := hcos (Transport.wrap D.filtration z) (Transport.wrapped_grid.mp hmz) n m hnm
    rw [wrapped_read,wrapped_read] at he
    exact he
  obtain ⟨r',hry,hr',q',hq',hqB,hg'⟩ := A.affine.rational b
    (bound := SmallGrid D.filtration D.basis ((u+K)^K))
    (Law.mem_primes.mp hp).2 hr r₀ hr₀ z rfl ht htp hread (fun a _ c _ => hres a c)
  refine ⟨a',r',hax,hry,ha',hr',max (affineCost s Y) q',?_,?_,q',hq',le_max_right _ _,hg'⟩
  · rw [Nat.cast_max]
    refine max_le ?_ (hqB.trans (exp_le_exp.mpr (hJbig.trans hcost)))
    have hW : (W:ℝ) + u ≤ (u+C)^C := by linarith
    apply le_trans _ (exp_le_exp.mpr hW)
    have he : affineCost s Y = W*Y := by unfold affineCost W; rw [mul_right_comm _ Y]
    rw [he,Nat.cast_mul,exp_add]
    exact mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) hY
      (Nat.cast_nonneg _) (exp_pos _).le
  · rw [Nat.cast_mul]
    exact hs'.mono (le_max_left _ _)

end Chowla.LocalLift
end
end

-- Chowla.Charges.Charging
/-! # Counting subgroups and charging the individual bad-prime lists -/

noncomputable section

open OAI.Erdos3 Real

namespace Chowla.LocalLift

theorem charging {u w T j x : ℝ} {c : ℕ} (hu : 0 ≤ u) (hj : 0 ≤ j)
    (hx : 0 ≤ x) (ht : 1 ≤ T) (hT : T ≤ Real.exp u) :
    ∃ t : ℕ, 0 < t ∧
      2 * T * ((Minimax.subgroupBudget w : ℝ) * (1 : ℕ)) ≤ t ∧
      (t : ℝ) ≤ Real.exp (u + 2 + (w+4)^4) ∧
      2 * T * (((1 + Minimax.subgroupBudget w *
        (Transport.cap c j * ⌈Real.exp x⌉₊) : ℕ) : ℝ) + 1) ≤
        Real.exp (u + 3 + (w+4)^4 + ((j+c)^c+1) + (x+1)) := by
  have h₂ : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  have h₆ : 6 ≤ exp 3 := by
    rw [show (3:ℝ) = 1+1+1 by norm_num, exp_add, exp_add]
    exact (by norm_num : (6:ℝ) ≤ 2*2*2).trans
      (mul_le_mul (mul_le_mul h₂ h₂ (by norm_num) (exp_pos _).le) h₂
        (by norm_num) (by positivity))
  have hT₀ : 0 ≤ T := zero_le_one.trans ht
  have hw : 0 ≤ (w+4)^4 := by positivity
  let y := u + 1 + (w+4)^4
  let t := ⌈exp y⌉₊
  refine ⟨t, Nat.ceil_pos.mpr (exp_pos _), ?_, ?_, ?_⟩
  · rw [Nat.cast_one, mul_one]
    calc
      _ ≤ exp 1 * exp u * exp ((w+4)^4) :=
        mul_le_mul (mul_le_mul h₂ hT hT₀ (exp_pos _).le) (Minimax.subgroupBudget_le w)
          (Nat.cast_nonneg _) (by positivity)
      _ = exp y := by rw [← exp_add, ← exp_add, add_comm 1 u]
      _ ≤ (t:ℝ) := Nat.le_ceil _
  · have hy : 0 ≤ y := add_nonneg (add_nonneg hu zero_le_one) hw
    exact (ceil_exp_le_exp_add_one hy).trans (exp_le_exp.mpr (by unfold y; linarith))
  · let z := (w+4)^4 + ((j+c)^c+1) + (x+1)
    have hz : 0 ≤ z := by unfold z; positivity
    have hL : (Minimax.subgroupBudget w : ℝ) *
        ((Transport.cap c j : ℝ) * (⌈exp x⌉₊ : ℝ)) ≤ exp z := by
      unfold z
      rw [exp_add, exp_add, mul_assoc (exp _)]
      exact mul_le_mul (Minimax.subgroupBudget_le w)
        (mul_le_mul (Transport.cap_upper c hj) (ceil_exp_le_exp_add_one hx)
          (Nat.cast_nonneg _) (exp_pos _).le) (by positivity) (exp_pos _).le
    push_cast
    calc
      _ ≤ 2 * exp u * (3 * exp z) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hT (by norm_num))
          (by linarith [one_le_exp hz]) (by positivity) (by positivity)
      _ = 6 * exp u * exp z := by ring
      _ ≤ exp 3 * exp u * exp z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₆ (exp_pos _).le)
          (exp_pos _).le
      _ = _ := by rw [← exp_add, ← exp_add]; congr 1; unfold z; ring

end Chowla.LocalLift
end

-- Chowla.Rows.Fits
/-! # The fitted composite and prime rows -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows
open Combine (otherMark)

variable {J α β : Type*} [Fintype J] [Fintype α] [Nonempty α]
variable {M P H m p k l F : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ D t τ : ℝ} {u : Cut} {Y : Obs}

namespace Setting
variable (s : Setting M P H m b W B R δ)
variable {A : α → Fin H → ℝ} {U : β → Fin (P*H) → ℝ}
variable (ha : ∀ a i, |A a i| ≤ 1) (hu : ∀ a i, |U a i| ≤ 1)
variable (a : ℕ → ℕ → α) (z : ℕ → ℕ → β)
include s ha

theorem one_D (U : β → Fin (P*H) → ℝ) (z : ℕ → ℕ → β) (c : Fixed.Choice b) :
    One (s.Dblock A U z c) :=
  fun _ _ _ => lift_one ha (s.composite c).divisor (s.composite c).short _ _

include hu in
theorem train_composite (u : Cut) (k : ℕ) (hy : UnitBound Y) (c : Fixed.Choice b) :
    err u k (trainD b W c) (s.Dblock A U z c)
        (pull (s.composite c).divisor (s.composite c).short (select A a)) ≤
      8 * err u k (trainD b W c)
        (pull (s.composite c).divisor (s.composite c).short (select A a)) (view (P*H) Y) +
      8 * err u k (trainD b W c) (view (P*H) Y) (select U z) := by
  have h := train u k (β := Unit) (Ω := fun _ => trainD b W c)
    (W := trainD b W c) (Q := fun _ => select U z)
    (fun _ => s.trainD_bdd c) (fun _ => s.trainD_nonneg c)
    (fun _ => Fintype.expect_const _) (s.one_D ha U z c)
    (one_pull (s.composite c).divisor (s.composite c).short (one_select ha a))
    (fun _ => one_select hu z) (one_view hy (P*H))
  simp only [objective, Fintype.expect_const] at h
  exact h fun X n => s.Dbest U z A X n c (a X (origin (Fixed.d b c) n))

include hu in
theorem composite_fit (hy : Fit u F Y τ) (hr : Rate B R δ D t)
    (hc : log (Fintype.card (α × α)) + 18 ≤ t*H*δ) (c : Fixed.Choice b)
    (hkl : k ≤ Fixed.d b c*l) (hl : Fixed.d b c*l ≤ F) :
    err u k (out (Fixed.d b c) W (top P)) (s.Dblock A U z c) (view (P*H) Y) ≤
      32 * (6 * (Fixed.d b c:ℝ) * (err u l (full W (Fixed.U b c) (top P))
        (select A a) (view H Y) + maxWeight P B R * (4*τ)) +
        err u k (trainD b W c) (view (P*H) Y) (select U z)) + 138*k*δ :=
  (s.composite c).fit (s.U_aux c) (s.top_aux c) hr hc ha
    (fun X n => s.Dletter A U (s.record z X n) c) a hy hkl hl
    (s.fullD_mul c) s.cap_nonneg (s.fullD_bound c)
    (s.train_composite ha hu a z u k hy.bound c)

variable [DecidableEq J]

theorem one_P (U : β → Fin (P*H) → ℝ) (z : ℕ → ℕ → β) (hp : p ∈ primes P) :
    One (s.Pblock A U z hp) :=
  fun _ _ _ => lift_one ha (s.prime hp).divisor (s.prime hp).short _ _

theorem train_prime (U : β → Fin (P*H) → ℝ) (u : Cut) (k : ℕ) (hy : UnitBound Y)
    (hp : p ∈ primes P) :
    err u k (tilt p W (Fixed.V b)) (s.Pblock A U z hp)
        (pull (s.prime hp).divisor (s.prime hp).short (select A a)) ≤
      8 * err u k (tilt p W (Fixed.V b))
        (pull (s.prime hp).divisor (s.prime hp).short (select A a)) (view (P*H) Y) +
      8 * (𝔼 c, err u k (trainP b W p c) (view (P*H) Y) (s.Dblock A U z c)) := by
  refine train u k (s.trainP_bdd hp) (s.trainP_nonneg hp) (trainP_avg p)
    (s.one_P ha U z hp)
    (one_pull (s.prime hp).divisor (s.prime hp).short (one_select ha a))
    (s.one_D ha U z) (one_view hy (P*H)) ?_
  intro X n
  exact best_le (fun j => objective (trainP b W p) n (s.Dword A U (s.record z X n))
    (s.Pwords A hp j)) (a X (origin p n))

theorem prime_fit (U : β → Fin (P*H) → ℝ) (hy : Fit u F Y τ)
    (hr : Rate B R δ D t) (hc : log (Fintype.card (α × α)) + 18 ≤ t*H*δ)
    (hp : p ∈ primes P) (hkl : k ≤ p*l) (hl : p*l ≤ F) :
    err u k (out p W (otherMark P p)) (s.Pblock A U z hp) (view (P*H) Y) ≤
      32 * (6 * (p:ℝ) * (err u l (full W (Fixed.V b) (otherMark P p))
        (select A a) (view H Y) + maxWeight P B R * (4*τ)) +
        (𝔼 c, err u k (trainP b W p c) (view (P*H) Y) (s.Dblock A U z c))) + 138*k*δ :=
  (s.prime hp).fit (s.V_aux hp) (s.other_aux hp) hr hc ha
    (fun X n => s.Pletter A U (s.record z X n) hp n) a hy hkl hl
    (s.fullP_mul hp) s.cap_nonneg (s.fullP_bound hp)
    (s.train_prime ha a z U u k hy.bound hp)

end Setting
end Chowla.Rows
end
end

-- Chowla.Rows.Insert
/-! # Inserting the top prime by averaging the composite rows -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

/-- The cost of one fitting operation, before time normalization. -/
def charge (P k : ℕ) (δ E₀ E₁ : ℝ) : ℝ :=
  32 * (18 * P * E₀ + E₁) + 138*k*δ

theorem charge_mono {P k : ℕ} {δ a b x y : ℝ} (ha : a ≤ b) (hx : x ≤ y) :
    charge P k δ a x ≤ charge P k δ b y :=
  (add_le_add) (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity)) hx) (by norm_num)) le_rfl

theorem charge_avg {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (P k : ℕ) (δ : ℝ)
    (a b : ι → ℝ) :
    (𝔼 i ∈ s, charge P k δ (a i) (b i)) =
      charge P k δ (𝔼 i ∈ s, a i) (𝔼 i ∈ s, b i) := by
  simp only [charge, expect_add_distrib, ← mul_expect, expect_const hs]

theorem charge_limit {P e k : ℕ} {x : ℝ} (he : e ≤ 3*P) (hx : 0 ≤ x) (δ y : ℝ) :
    32 * (6 * (e:ℝ) * x + y) + 138*k*δ ≤ charge P k δ x y := by
  have hh : (e:ℝ) ≤ 3*P := by exact_mod_cast he
  unfold charge
  linarith only [mul_le_mul_of_nonneg_right hh hx]

variable {J α β : Type*} [Fintype J] [DecidableEq J] [Fintype α] [Nonempty α]
variable {M P H m p k l F : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ D t τ : ℝ} {u : Cut} {Y : Obs}

namespace Setting
variable (s : Setting M P H m b W B R δ)
variable {A : α → Fin H → ℝ} {U : β → Fin (P*H) → ℝ}
variable (ha : ∀ a i, |A a i| ≤ 1) (hu : ∀ a i, |U a i| ≤ 1)
variable (a : ℕ → ℕ → α) (z : ℕ → ℕ → β)
include s

theorem lowerD_err (u : Cut) (l : ℕ) {a Y : Block H} (ha : One a) (hy : One Y) :
    (𝔼 c, err u l (full W (Fixed.U b c) (top P)) a Y) ≤ err u l (lowerW b W P) a Y := by
  have hh (c : Fixed.Choice b) (_ : c ∈ univ) :=
    (s.composite c).full_bdd (s.U_aux c) (s.top_aux c)
  have hm := bdd_expect univ (fun c _ n => full W (Fixed.U b c) (top P) n) hh
  rw [← err_avg u l (Ω := fun c => full W (Fixed.U b c) (top P)) (fun c => hh c (mem_univ c))
    ha hy]
  exact err_mono u l hm s.lower_bdd ha hy s.lowerD

theorem upperD_err (u : Cut) (k : ℕ) {a Y : Block (P*H)} (ha : One a) (hy : One Y) :
    (𝔼 c, err u k (trainD b W c) Y a) = err u k (upperW b W) a Y := by
  rw [← err_avg u k s.trainD_bdd hy ha, funext s.upperD, err_comm]

omit [DecidableEq J] in
theorem swapped_err (u : Cut) (k : ℕ) (c : Fixed.Choice b)
    {a Y : Block (P*H)} (ha : One a) (hy : One Y) :
    (𝔼 p ∈ primes P, err u k (trainP b W p c) Y a) ≤
      err u k (out (Fixed.d b c) W (top P)) a Y := by
  rw [← err_average_over u k (primes P) (Ω := fun p => trainP b W p c)
    (fun _ h => s.trainP_bdd h c) hy ha, funext (prime_swap (W := W) (P := P) c),
    err_comm u k _ Y a, (s.composite c).err_out (s.top_aux c) u k ha hy]
  exact le_add_of_nonneg_left <| err_nonneg u k (s.composite c).mark_bdd
    (s.composite c).mark_nonneg ha hy

include ha hu in
theorem insert_prime (hy : Fit u F Y τ) (hr : Rate B R δ D t)
    (hc : log (Fintype.card (α × α)) + 18 ≤ t*H*δ)
    (hkl : k ≤ P*l) (hl : 3*P*l ≤ F) :
    (𝔼 p ∈ primes P, 𝔼 c, err u k (trainP b W p c) (view (P*H) Y) (s.Dblock A U z c)) ≤
      charge P k δ
        (err u l (lowerW b W P) (select A a) (view H Y) + maxWeight P B R * (4*τ))
        (err u k (upperW b W) (select U z) (view (P*H) Y)) := by
  let X (c : Fixed.Choice b) := err u l (full W (Fixed.U b c) (top P)) (select A a)
    (view H Y) + maxWeight P B R * (4*τ)
  let Z (c : Fixed.Choice b) := err u k (trainD b W c) (view (P*H) Y) (select U z)
  have hx (c) : 0 ≤ X c :=
    (add_nonneg) (err_nonneg u l ((s.composite c).full_bdd (s.U_aux c) (s.top_aux c))
      ((s.composite c).full_nonneg (s.U_aux c) (s.top_aux c))
      (one_select ha a) (one_view hy.bound H))
      (mul_nonneg s.cap_nonneg (mul_nonneg (by norm_num) hy.nonneg))
  rw [expect_comm]
  refine le_trans (b := 𝔼 c, charge P k δ (X c) (Z c)) ?_ ?_
  · refine expect_le_expect fun c _ => ?_
    refine (s.swapped_err u k c (s.one_D ha U z c) (one_view hy.bound _)).trans ?_
    refine (s.composite_fit ha hu a z hy hr hc c
      (hkl.trans (Nat.mul_le_mul_right _ (s.lo c)))
      ((Nat.mul_le_mul_right _ (s.hi c)).trans hl)).trans ?_
    exact charge_limit (s.hi c) (hx c) _ _
  rw [charge_avg univ univ_nonempty]
  unfold X Z
  rw [expect_add_distrib, Fintype.expect_const,
    s.upperD_err u k (one_select hu z) (one_view hy.bound _)]
  exact charge_mono (add_le_add (s.lowerD_err u l (one_select ha a)
    (one_view hy.bound _)) le_rfl) le_rfl

end Setting
end Chowla.Rows
end
end

-- Chowla.Rows.Before
/-! # Fitting the prime rows on the common public record -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows
open Combine (before otherMark)

variable {J α β : Type*} [Fintype J] [DecidableEq J] [Fintype α] [Nonempty α]
variable {M P H m p k l F : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ D t τ : ℝ} {u : Cut} {Y : Obs}

namespace Setting
variable (s : Setting M P H m b W B R δ)
variable {A : α → Fin H → ℝ} {U : β → Fin (P*H) → ℝ}
variable (ha : ∀ a i, |A a i| ≤ 1) (hu : ∀ a i, |U a i| ≤ 1)
variable (a : ℕ → ℕ → α) (z : ℕ → ℕ → β)
include s
theorem decode_err (U : β → Fin (P*H) → ℝ) (u : Cut) (k : ℕ)
    (hp : p ∈ primes P) (Y : Obs) :
    err u k (out p W (otherMark P p))
      (fun X n => s.decode A U (s.record z X n) p) (view (P*H) Y) =
      err u k (out p W (otherMark P p)) (s.Pblock A U z hp) (view (P*H) Y) := by
  refine I_congr u k fun X n _ _ => expect_congr rfl fun v _ => ?_
  by_cases h : p ∣ n + v.val
  · simp only [s.decode_hit U z A X n hp v h]
  simp [out, rowWeight, Erase.mark, h]

include ha

theorem before_eq (U : β → Fin (P*H) → ℝ) (u : Cut) (T : ℕ) (hy : UnitBound Y) :
    before u T P H W (s.record z) (s.decode A U) Y =
    1 / (T*P:ℝ) * (𝔼 p ∈ primes P, err u (T*P*32) (out p W (otherMark P p))
      (fun X n => s.decode A U (s.record z X n) p) (view (P*H) Y)) := by
  have hd := s.decodes U z ha
  unfold before
  congr 1
  refine I_expect u (T*P*32) (primes P)
    (fun p X n => distance (out p W (otherMark P p)) n
      (s.decode A U (s.record z X n) p) (view (P*H) Y X n)) ?_
  intro p hp
  exact bdd_distance ((s.prime hp).out_bdd (s.other_aux hp))
    (a := fun X n => s.decode A U (s.record z X n) p)
    (fun _ _ _ => hd.bound _ _ hp _) (one_view hy _)

theorem prime_one_err (U : β → Fin (P*H) → ℝ) (hy : Fit u F Y τ) (hr : Rate B R δ D t)
    (hc : log (Fintype.card (α × α)) + 18 ≤ t*H*δ)
    (hkl : k ≤ P*l) (hl : 3*P*l ≤ F) (hp : p ∈ primes P) :
    err u k (out p W (otherMark P p))
      (fun X n => s.decode A U (s.record z X n) p) (view (P*H) Y) ≤
    charge P k δ
      (err u l (lowerW b W P) (select A a) (view H Y) + maxWeight P B R * (4*τ))
      (𝔼 c, err u k (trainP b W p c) (view (P*H) Y) (s.Dblock A U z c)) := by
  rw [s.decode_err z U u k hp]
  have hp₁ := (mem_primes.mp hp).1.1
  have hp₂ : p ≤ 3*P := by have := (mem_primes.mp hp).1.2; omega
  have hW := (s.prime hp).full_bdd (s.V_aux hp) (s.other_aux hp)
  have hN := (s.prime hp).full_nonneg (s.V_aux hp) (s.other_aux hp)
  have hlo := one_select ha a
  have hv := one_view hy.bound H
  have h0 := add_nonneg (err_nonneg u l hW hN hlo hv)
    (mul_nonneg s.cap_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hy.nonneg))
  refine (s.prime_fit ha a z U hy hr hc hp
    (hkl.trans (Nat.mul_le_mul_right _ hp₁))
    ((Nat.mul_le_mul_right _ hp₂).trans hl)).trans ?_
  refine (charge_limit hp₂ h0 _ _).trans ?_
  exact charge_mono (add_le_add (err_mono u l hW s.lower_bdd hlo hv (s.lowerP p))
    le_rfl) le_rfl

include hu in
theorem before_raw {T : ℕ} (hy : Fit u F Y τ) (hr : Rate B R δ D t)
    (hc : log (Fintype.card (α × α)) + 18 ≤ t*H*δ) (hl : 3*P*(T*128) ≤ F) :
    before u T P H W (s.record z) (s.decode A U) Y ≤
      (1/(T*P:ℝ)) * charge P (T*P*32) δ
        (err u (T*128) (lowerW b W P) (select A a) (view H Y) + maxWeight P B R * (4*τ))
        (charge P (T*P*32) δ
          (err u (T*128) (lowerW b W P) (select A a) (view H Y) + maxWeight P B R * (4*τ))
          (err u (T*P*32) (upperW b W) (select U z) (view (P*H) Y))) := by
  have hkl : T*P*32 ≤ P*(T*128) := by
    rw [Nat.mul_comm T P, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [s.before_eq ha z U u T hy.bound]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let X := err u (T*128) (lowerW b W P) (select A a) (view H Y) + maxWeight P B R * (4*τ)
  let E (p) := 𝔼 c, err u (T*P*32) (trainP b W p c) (view (P*H) Y) (s.Dblock A U z c)
  refine le_trans (b := 𝔼 p ∈ primes P, charge P (T*P*32) δ X (E p)) ?_ ?_
  · exact expect_le_expect (fun _ hp => s.prime_one_err ha a z U hy hr hc hkl hl hp)
  rw [charge_avg _ s.band, expect_const s.band]
  exact charge_mono le_rfl (s.insert_prime ha hu a z hy hr hc hkl hl)

end Setting
end Chowla.Rows
end
end

-- Chowla.Rows.Normalized
/-! # The normalized fixed-bin estimate -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

theorem charge_twice {T P : ℕ} {δ x y c : ℝ} (hT : 0 < T) (hP : 0 < P)
    (hd : 0 ≤ δ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : c ≤ δ) :
    (1/(T*P:ℝ)) * charge P (T*P*32) δ (x + 4*c)
      (charge P (T*P*32) δ (x + 4*c) y) ≤
      250000 * (x/T + y/(T*P) + δ) := by
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hp : (0:ℝ) < P := by positivity
  have h₁ := mul_le_mul_of_nonneg_right (hc.trans (le_mul_of_one_le_left hd ht)) hp.le
  unfold charge
  push_cast
  field_simp
  linarith only [h₁, mul_nonneg hx hp.le, hy,
    mul_nonneg (mul_nonneg hp.le (zero_le_one.trans ht)) hd]

/-- Rates admitting a fixed dictionary. The cost includes the square of the
number of words because the two selected labels can depend on the same data. -/
def FitsCost (B R δ : ℝ) (H L : ℕ) : Prop :=
  160 * B * R * (log ((L*L:ℕ):ℝ) + 18) ≤ δ^3 * H

theorem rate_of_cost {B R δ : ℝ} {H L : ℕ} (hB : 0 < B) (hR : 1 ≤ R)
    (hd : 0 < δ) (h1 : δ ≤ 1) (h : FitsCost B R δ H L) :
    ∃ D t, Rate B R δ D t ∧ log ((L*L:ℕ):ℝ) + 18 ≤ t*H*δ := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  refine ⟨R / δ, δ^2 / (160 * B * R), ⟨hd, h1, ?_, ?_, by positivity, ?_⟩, ?_⟩
  · exact (one_le_div hd).mpr (h1.trans hR)
  · rw [div_mul_cancel₀ _ hd.ne']
  · field_simp
    exact le_rfl
  unfold FitsCost at h
  field_simp
  linarith only [h]

variable {J α β : Type*} [Fintype J] [DecidableEq J] [Fintype α] [Nonempty α]
variable {M P H m p k l F : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ D t τ : ℝ} {u : Cut} {Y : Obs}

namespace Setting
variable (s : Setting M P H m b W B R δ)
variable {A : α → Fin H → ℝ} {U : β → Fin (P*H) → ℝ}
variable (ha : ∀ a i, |A a i| ≤ 1) (hu : ∀ a i, |U a i| ≤ 1)
variable (a : ℕ → ℕ → α) (z : ℕ → ℕ → β)
include s
include ha hu

theorem before_rate {T : ℕ} (hT : 0 < T) (hy : Fit u F Y τ)
    (hr : Rate B R δ D t) (hcost : log (Fintype.card (α × α)) + 18 ≤ t*H*δ)
    (hl : 3*P*(T*128) ≤ F) (hc : maxWeight P B R * τ ≤ δ) :
    Combine.before u T P H W (s.record z) (s.decode A U) Y ≤ 250000 *
      (err u (T*128) (lowerW b W P) (select A a) (view H Y) / T +
       err u (T*P*32) (upperW b W) (select U z) (view (P*H) Y) / (T*P) + δ) := by
  have h := s.before_raw ha hu a z hy hr hcost hl
  rw [mul_left_comm (maxWeight P B R) 4 τ] at h
  exact h.trans <| charge_twice hT s.P_pos hr.small.le
    (err_nonneg _ _ s.lower_bdd s.lower_nonneg (one_select ha a) (one_view hy.bound H))
    (err_nonneg _ _ s.upper_bdd s.upper_nonneg (one_select hu z) (one_view hy.bound _)) hc

theorem before_bound {T : ℕ} (hT : 0 < T) (hy : Fit u F Y τ) (hd : 0 < δ)
    (h1 : δ ≤ 1) (hB : 0 < B) (hcost : FitsCost B R δ H (Fintype.card α))
    (hl : 3*P*(T*128) ≤ F) (hc : maxWeight P B R * τ ≤ δ) :
    Combine.before u T P H W (s.record z) (s.decode A U) Y ≤ 250000 *
      (err u (T*128) (lowerW b W P) (select A a) (view H Y) / T +
       err u (T*P*32) (upperW b W) (select U z) (view (P*H) Y) / (T*P) + δ) := by
  have hR : 1 ≤ R := (le_add_of_nonneg_right (by positivity)).trans s.band_bound
  obtain ⟨D, t, hr, ht⟩ := rate_of_cost hB hR hd h1 hcost
  rw [← Fintype.card_prod] at ht
  exact s.before_rate ha hu a z hT hy hr ht hl hc

end Setting

theorem ascent_err (u : Cut) (k : ℕ) (a : Ascent.Code H) (hy : UnitBound Y)
    (hw : Bdd fun _ n => W n) :
    err u k W a.read (view H Y) = k * Ascent.err u k Y W a := by
  have hb := Ascent.blockLoss_bdd a hy.bdd hw
  rw [err_comm]
  unfold err distance Ascent.err
  simp only [expect_eq_sum_div_card, card_univ, Fintype.card_fin]
  change I u k (fun X n => Ascent.blockLoss Y W a X n / (H:ℝ)) = _
  simp only [div_eq_mul_inv]
  rw [I_mul_const u k hb]
  by_cases hk : k = 0
  · subst k
    obtain ⟨C,hc⟩ := hb
    have hz := I_abs_bound u 0 hc
    rw [Nat.cast_zero, zero_mul, abs_nonpos_iff] at hz
    simp [hz]
  rw [mul_inv_rev]
  have hk' : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  field_simp

end Chowla.Rows
end
end

-- Chowla.Rows.Pooling
/-! # Averaging the suffix before evaluating the lower error

The lower code can depend on all residues. We use bounded loss, complete
periods and a coprime old weight to discard the three averaged marks.
-/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

variable {M m H q k : ℕ} [NeZero M] {W G : ℕ → ℝ} {r : ℝ}
variable {J : Type*} [Fintype J] [DecidableEq J]
open StageBins (Label chosen prior)

private theorem err_perturb (u : Cut) (k : ℕ) (hH : 0 < H)
    (hm : m ∣ M) (hq : q ∣ M) (hc : m.Coprime q)
    (hw : Depends m W) (h0 : ∀ n, 0 ≤ W n) (hmass : Haar.mean M W ≤ 1)
    (hg : Depends q G) (hvar : Haar.mean M (fun n => (G n - 1)^2) ≤ r)
    {a b : Block H} (ha : One a) (hb : One b) :
    err u k (fun n => W n * G n) a b ≤ err u k W a b + 4*k*√r := by
  let F (n) := W n * |G n - 1|
  have hw' := hw.of_dvd hm
  have hg' : Depends q (fun n => G n - 1) := hg.map (· - 1)
  have hf : Depends M F := hw'.mul ((hg'.of_dvd hq).map abs)
  have hL : Haar.mean M F ≤ √r := mean_mul_abs_le M hm hq hc hw hg' hmass hvar
  let U (n) := 𝔼 i : Fin H, F (n+i.val)
  have hu : Depends M U := fun _ _ h => expect_congr rfl fun i _ => hf _ _ (h.add_right i.val)
  have hmean : Haar.mean M U ≤ √r := (mean_slide H hH hf).le.trans hL
  have hx := bdd_distance (hw'.mul (hg.of_dvd hq)).bdd ha hb
  have hy := bdd_distance hw'.bdd ha hb
  have hz := (bdd_const 4).mul hu.bdd
  refine (I_mono u k hx (hy.add hz) ?_).trans ?_
  · intro X n
    unfold distance U
    rw [mul_expect, ← expect_add_distrib]
    refine expect_le_expect fun i _ => ?_
    let x := n+i.val
    have ht := (le_abs_self _).trans (sq_test (ha X n i) (hb X n i))
    have hs : W x * (G x - 1) * (a X n i - b X n i)^2 ≤ F x * 4 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self _) (h0 x)) ht (sq_nonneg _)
        (mul_nonneg (h0 x) (abs_nonneg _))
    unfold x at hs
    linarith only [hs]
  rw [I_add _ _ hy hz, I_const_mul _ _ _ hu.bdd, I_eq_mean u k M hu]
  unfold err
  linarith only [mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

omit [NeZero M] in
theorem top_period {ι : Type*} [Fintype ι] (w : ι → ℝ) (P : ι → ℕ)
    (hd : ∀ i, ∀ p ∈ primes (P i), p ∣ M) (hc : ∀ i, ∀ p ∈ primes (P i), m.Coprime p) :
    ∃ q, q ∣ M ∧ m.Coprime q ∧ Depends q (fun n => ∑ i, w i * top (P i) n) := by
  let S := univ.biUnion (fun i => primes (P i))
  have hsub (i) : primes (P i) ⊆ S := fun _ h => mem_biUnion.mpr ⟨i, mem_univ _, h⟩
  refine ⟨Erase.modulus S, modulus_dvd ?_ ?_, Nat.Coprime.prod_right ?_, ?_⟩
  · intro p hp
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hp
    exact (mem_primes.mp h).2
  · intro p hp
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hp
    exact hd i p h
  · intro p hp
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hp
    exact hc i p h
  intro x y he
  refine sum_congr rfl fun i _ => congrArg (w i * ·) ?_
  exact top_flags _ x y fun _ hp => he.dvd_iff (Erase.dvd_modulus (hsub i hp))

private theorem mix_lower (s : J → Slot) (P : Label s → ℕ) (W : ℕ → ℝ) (x : ℕ) :
    (∑ i, prior s i * lowerW (chosen s i) W (P i) x) =
      W x + W x * (∑ i, prior s i * Fixed.A (chosen s i) x) +
        W x * (∑ i, prior s i * Fixed.V (chosen s i) x) +
        W x * (∑ i, prior s i * top (P i) x) := by
  simp only [lowerW, mul_left_comm (prior s _) (W x), ← mul_sum, mul_add,
    mul_one, sum_add_distrib, ← sum_mul, StageBins.prior_sum, one_mul]

/-- Pooled lower error. All active slot primes and top primes must be units
for the old weight. No independent sampling of the selected lower code is used. -/
theorem pooled_lower (u : Cut) {s : J → Slot} (P : Label s → ℕ)
    (hs : StageBins.Separate s) (hm : m ∣ M) (hq : StageBins.q s ∣ M)
    (hc : m.Coprime (StageBins.q s)) (hw : Depends m W)
    (h0 : ∀ n, 0 ≤ W n) (hmass : Haar.mean M W ≤ 1)
    (hd : ∀ i, ∀ p ∈ primes (P i), p ∣ M)
    (hp : ∀ i, ∀ p ∈ primes (P i), m.Coprime p)
    (hbudget : exp (StageBins.budget s) - 1 ≤ r)
    (htop : Haar.mean M (fun n => ((∑ i, prior s i * top (P i) n)-1)^2) ≤ r)
    {Y : Obs} (hy : UnitBound Y) (hk : 0 < k) (hH : 0 < H)
    (a : Ascent.Code H) :
    (∑ i, prior s i * Ascent.err u k Y (lowerW (chosen s i) W (P i)) a) ≤
      4 * Ascent.err u k Y W a + 12 * √r := by
  obtain ⟨q', hq', hc', ht⟩ := top_period (prior s) P hd hp
  have hA := (hs.A_density hq).depends
  have hV := (hs.V_density hq).depends
  have hw' := hw.of_dvd hm
  have hb (i) (_ : i ∈ univ) : Bdd fun _ n => lowerW (chosen s i) W (P i) n := by
    have hq₁ := (StageBins.chosen_q_dvd s i).trans hq
    have hA₁ := bdd_expect univ (fun c _ n => Fixed.U (chosen s i) c n)
      (fun c _ => ((hs.fixed i).U_density hq₁ c).depends.of_dvd hq₁ |>.bdd)
    have hV₁ := (((hs.fixed i).V_density hq₁).depends.of_dvd hq₁).bdd
    exact hw'.bdd.mul ((((bdd_const _).add hA₁).add hV₁).add ((top_flags _).depends (hd i)).bdd)
  have ha : One a.read := a.abs_le
  have hv := one_view hy H
  have h₁ := err_perturb u k hH hm hq hc hw h0 hmass hA ((hs.variance_A hq).trans hbudget) ha hv
  have h₂ := err_perturb u k hH hm hq hc hw h0 hmass hV ((hs.variance_V hq).trans hbudget) ha hv
  have h₃ := err_perturb u k hH hm hq' hc' hw h0 hmass ht htop ha hv
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hk : (0:ℝ) < k)
  rw [mul_sum]
  simp only [mul_left_comm (k:ℝ) (prior s _)]
  have he (i) : k * Ascent.err u k Y (lowerW (chosen s i) W (P i)) a =
      err u k (lowerW (chosen s i) W (P i)) a.read (view H Y) :=
    (ascent_err u k a hy (hb i (mem_univ i))).symm
  simp_rw [he]
  rw [← err_weighted u k univ (prior s)
    (Ω := fun i => lowerW (chosen s i) W (P i)) hb ha hv, funext (mix_lower s P W)]
  have hW := hw'.bdd
  have hWA := (hw'.mul (hA.of_dvd hq)).bdd
  have hWV := (hw'.mul (hV.of_dvd hq)).bdd
  have hWt := (hw'.mul (ht.of_dvd hq')).bdd
  let A := fun n => W n * ∑ i, prior s i * Fixed.A (chosen s i) n
  let V := fun n => W n * ∑ i, prior s i * Fixed.V (chosen s i) n
  let Z := fun n => W n * ∑ i, prior s i * top (P i) n
  rw [err_add u k (W := fun n => W n + A n + V n) (Z := Z)
      ((hW.add hWA).add hWV) hWt ha hv,
    err_add u k (W := fun n => W n + A n) (Z := V) (hW.add hWA) hWV ha hv,
    err_add u k (W := W) (Z := A) hW hWA ha hv]
  unfold A V Z
  linarith only [h₁,h₂,h₃,ascent_err u k a hy hW]

end Chowla.Rows
end
end
