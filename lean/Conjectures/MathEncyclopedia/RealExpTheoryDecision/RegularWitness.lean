import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Finite
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.RegularReal

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- WitnessFlow.lean
section
noncomputable section
namespace TarskiLift.Witness
open MvPolynomial Filter
open scoped Topology
variable {n : ℕ}

abbrev Poly (n : ℕ) := MvPolynomial (Coordinates n n) ℚ

def ev (p : Poly n) (x : Fin n → ℝ) : ℝ := aeval (graph Real.exp id x) p

theorem smooth (p : Poly n) : ContDiff ℝ 1 (ev p) := by
  unfold ev
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [aeval_C]
    exact contDiff_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    apply hp.mul
    cases i <;> simp only [graph, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, id_eq] <;>
      fun_prop

theorem path_unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {H : E → E} (hH : ContDiff ℝ 1 H)
    (hf : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (H (f t)) t)
    (hg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (H (g t)) t) (he : f 0 = g 0) :
    f =ᶠ[𝓝 (0 : ℝ)] g := by
  obtain ⟨k,U,hU,hl⟩ := (hH.contDiffAt (x := f 0)).exists_lipschitzOnWith
  have hfU : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ U :=
    hf.self_of_nhds.continuousAt.eventually hU
  have hgU : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ U :=
    hg.self_of_nhds.continuousAt.eventually (he ▸ hU)
  exact ODE_solution_unique_of_eventually (v := fun _ ↦ H) (s := fun _ ↦ U)
    (Eventually.of_forall fun _ ↦ hl) (hf.and hfU) (hg.and hgU) he

theorem preserving_curve (x : Fin n → ℝ) (F : (Fin n → ℝ) → Fin n → ℝ)
    (hF : ContDiff ℝ 1 F) (D : Poly n → Poly n)
    (hd : ∀ (p : Poly n) (γ : ℝ → Fin n → ℝ) (t : ℝ), HasDerivAt γ (F (γ t)) t →
      HasDerivAt (fun s ↦ ev p (γ s)) (ev (D p) (γ t)) t)
    (htan : ∀ p : Poly n, ev p x = 0 → ev (D p) x = 0) :
    ∃ γ : ℝ → Fin n → ℝ, γ 0 = x ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt γ (F (γ t)) t ∧ ∀ p : Poly n, ev p x = 0 → ev p (γ t) = 0 := by
  let I : Ideal (Poly n) := RingHom.ker (aeval (graph Real.exp id x)).toRingHom
  have hI (p : Poly n) : p ∈ I ↔ ev p x = 0 := Iff.rfl
  obtain ⟨m,q,hq⟩ := Submodule.fg_iff_exists_fin_generating_family.mp I.fg_of_isNoetherianRing
  have qzero (i) : ev (q i) x = 0 := by
    rw [← hI, ← hq]
    exact Submodule.subset_span (Set.mem_range_self i)
  have repr (p : Poly n) (hp : ev p x = 0) : ∃ c : Fin m → Poly n, ∑ j, c j * q j = p := by
    rw [← hI, ← hq] at hp
    exact (Submodule.mem_span_range_iff_exists_fun _).mp hp
  choose c hc using fun i ↦ repr (D (q i)) (htan _ (qzero i))
  obtain ⟨γ,h0,ε,hε,hflow⟩ :=
    (hF.contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hγ : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt γ (F (γ t)) t :=
    mem_of_superset (Ioo_mem_nhds (by linarith : (0 : ℝ) - ε < 0)
      (by linarith : (0 : ℝ) < 0 + ε)) hflow
  let H : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ) :=
    fun z ↦ (F z.1, fun i ↦ ∑ j, ev (c i j) z.1 * z.2 j)
  have hH : ContDiff ℝ 1 H := by
    have hsm := fun i j ↦ smooth (c i j)
    unfold H
    fun_prop
  let u := fun t i ↦ ev (q i) (γ t)
  let f := fun t ↦ (γ t,u t)
  let g := fun t ↦ (γ t,(0 : Fin m → ℝ))
  have hf : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (H (f t)) t := by
    filter_upwards [hγ] with t ht
    apply ht.prodMk
    apply hasDerivAt_pi.mpr
    intro i
    have h := hd (q i) γ t ht
    rw [← hc i] at h
    simp only [ev, map_sum, map_mul] at h
    exact h
  have hg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (H (g t)) t := by
    filter_upwards [hγ] with t ht
    apply ht.prodMk
    apply hasDerivAt_pi.mpr
    intro i
    simp only [g, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    exact hasDerivAt_const _ _
  have he : f 0 = g 0 := by
    refine Prod.ext rfl ?_
    funext i
    change ev (q i) (γ 0) = 0
    rw [h0,qzero]
  refine ⟨γ,h0,?_⟩
  filter_upwards [hγ, path_unique hH hf hg he] with t ht het
  refine ⟨ht,fun p hp ↦ ?_⟩
  have hu (i) : ev (q i) (γ t) = 0 := congrFun (congrArg Prod.snd het) i
  obtain ⟨d,hd'⟩ := repr p hp
  rw [← hd']
  unfold ev at hu ⊢
  simp [map_sum,hu]

end TarskiLift.Witness
end
end

-- WitnessJacobian.lean
section
noncomputable section
namespace TarskiLift.Witness
open MvPolynomial
variable {n : ℕ}

abbrev jac (P : Equations n n) (x : Fin n → ℝ) :=
  expJac id P (graph Real.exp id x)

def detPoly (P : Equations n n) : Poly n :=
  (expJac id P (X : Coordinates n n → Poly n)).det

theorem ev_detPoly (P : Equations n n) (x : Fin n → ℝ) :
    ev (detPoly P) x = (jac P x).det := by
  unfold ev detPoly
  rw [map_expJac_det]
  simp [Function.comp_def, jac]

def grad (p : Poly n) (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  ev (pderiv (.inl j) p) x + ev (pderiv (.inr j) p) x * Real.exp (x j)

theorem jac_row (P : Equations n n) (x : Fin n → ℝ) (k : Fin n) :
    jac P x k = grad (P k) x := by
  funext j
  simp [jac, expJac, grad, ev, graph]

theorem jac_replace (P : Equations n n) (x : Fin n → ℝ) (k : Fin n) (p : Poly n) :
    jac (Function.update P k p) x = (jac P x).updateRow k (grad p x) := by
  ext i j
  by_cases hi : i = k
  · subst i
    rw [jac_row, Function.update_self, Matrix.updateRow_self]
  · rw [jac_row, Function.update_of_ne hi, Matrix.updateRow_ne hi, jac_row]

theorem grad_coord (x : Fin n → ℝ) (i : Fin n) :
    grad (X (.inl i)) x = Pi.single i 1 := by
  funext j
  simp [grad,ev,Pi.single_apply,eq_comm]

def D (P : Equations n n) (k : Fin n) (p : Poly n) : Poly n :=
  detPoly (Function.update P k p)

def field (P : Equations n n) (k : Fin n) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ ev (D P k (X (.inl i))) x

theorem field_cofactor (P : Equations n n) (k : Fin n) (x : Fin n → ℝ) (i : Fin n) :
    field P k x i = (jac P x).adjugate i k := by
  unfold field D
  rw [ev_detPoly,jac_replace,grad_coord,Matrix.adjugate_apply]

theorem ev_D (P : Equations n n) (k : Fin n) (p : Poly n) (x : Fin n → ℝ) :
    ev (D P k p) x = ∑ j, grad p x j * field P k x j := by
  unfold D
  rw [ev_detPoly, jac_replace, ← Matrix.cramer_transpose_apply,
    Matrix.cramer_eq_adjugate_mulVec, ← Matrix.adjugate_transpose]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, field_cofactor]
  exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)

theorem deriv_along_field (P : Equations n n) (k : Fin n) (p : Poly n) (γ : ℝ → Fin n → ℝ)
    (t : ℝ) (hγ : HasDerivAt γ (field P k (γ t)) t) :
    HasDerivAt (fun s ↦ ev p (γ s)) (ev (D P k p) (γ t)) t := by
  let z := graph Real.exp (id : Fin n → Fin n)
  let d : Coordinates n n → (Fin n → ℝ) →L[ℝ] ℝ :=
    Sum.elim (fun j ↦ ContinuousLinearMap.proj j)
      (fun i ↦ Real.exp (γ t i) • ContinuousLinearMap.proj i)
  have hd : ∀ i, HasStrictFDerivAt (fun y ↦ z y i) (d i) (γ t) := by
    rintro (j|i)
    · exact hasStrictFDerivAt_apply j (γ t)
    · exact (hasStrictFDerivAt_apply i (γ t)).exp
  have h := (hasStrictFDerivAt_aeval (γ t) z d hd p).hasFDerivAt.comp_hasDerivAt t hγ
  apply h.congr_deriv
  rw [ev_D, Fintype.sum_sum_type]
  simp [sum_apply, smul_apply, d, z, grad, ev, add_mul, Finset.sum_add_distrib, mul_assoc]

end TarskiLift.Witness
end
end

-- RegularWitness.lean
section
noncomputable section
namespace TarskiLift
open MvPolynomial Filter
open scoped Topology
variable {n : ℕ}
namespace Witness

theorem move_to_rational (x : Fin n → ℝ) (P : Equations n n) (k : Fin n)
    (hreg : (jac P x).det ≠ 0) (htan : ∀ p : Poly n, ev p x = 0 → ev (D P k p) x = 0)
    {s : Set (Fin n → ℝ)} (hs : s ∈ 𝓝 x) :
    ∃ y ∈ s, (jac P y).det ≠ 0 ∧ (∀ p, ev p x = 0 → ev p y = 0) ∧
      ∃ q : ℚ, ev (P k) y = (q : ℝ) := by
  have hF : ContDiff ℝ 1 (field P k) :=
    contDiff_pi.mpr fun i ↦ smooth (D P k (X (.inl i)))
  obtain ⟨γ,h0,hγ⟩ :=
    preserving_curve x (field P k) hF (D P k) (deriv_along_field P k) htan
  have hcont := hγ.self_of_nhds.1.continuousAt
  let f := fun t ↦ ev (P k) (γ t)
  let f' := fun t ↦ ev (D P k (P k)) (γ t)
  have hf : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (f' t) t :=
    hγ.mono fun t ht ↦ deriv_along_field P k (P k) γ t ht.1
  have hc : ContinuousAt f' 0 :=
    (smooth (D P k (P k))).continuous.continuousAt.comp hcont
  have hd := hasStrictDerivAt_of_hasDerivAt_of_continuousAt hf hc
  have hn : f' 0 ≠ 0 := by
    unfold f' D
    rw [h0, Function.update_eq_self, ev_detPoly]
    exact hreg
  let U := {t | γ t ∈ s ∧ (jac P (γ t)).det ≠ 0 ∧
    ∀ p : Poly n, ev p x = 0 → ev p (γ t) = 0}
  have hU : U ∈ 𝓝 (0 : ℝ) := by
    have h₁ := hcont.eventually (show ∀ᶠ y in 𝓝 (γ 0), y ∈ s from by rw [h0]; exact hs)
    have h₂ : ∀ᶠ t in 𝓝 (0 : ℝ), ev (detPoly P) (γ t) ≠ 0 :=
      ((smooth (detPoly P)).continuous.continuousAt.comp hcont).eventually
        (eventually_ne_nhds (by rw [Function.comp_apply, h0, ev_detPoly]; exact hreg))
    filter_upwards [h₁,h₂,hγ] with t ht1 ht2 ht
    exact ⟨ht1,by rwa [ev_detPoly] at ht2,ht.2⟩
  have him : f '' U ∈ 𝓝 (f 0) := by
    rw [← hd.map_nhds_eq hn]
    exact image_mem_map hU
  obtain ⟨q,t,ht,he⟩ := Rat.denseRange_cast.mem_nhds him
  exact ⟨γ t,ht.1,ht.2.1,ht.2.2,q,he⟩

theorem extend_one (x : Fin n → ℝ) (P : Equations n n) (k : Fin n)
    (hreg : (jac P x).det ≠ 0) {s : Set (Fin n → ℝ)} (hs : s ∈ 𝓝 x) :
    ∃ y ∈ s, (∀ p, ev p x = 0 → ev p y = 0) ∧ ∃ p : Poly n, ev p y = 0 ∧
      (jac (Function.update P k p) y).det ≠ 0 := by
  by_cases ht : ∀ p : Poly n, ev p x = 0 → ev (D P k p) x = 0
  · obtain ⟨y,hy,hr,hrel,q,hq⟩ := move_to_rational x P k hreg ht hs
    refine ⟨y,hy,hrel,P k - C q,?_,?_⟩
    · unfold ev at hq ⊢
      simp [hq]
    · have hg : grad (P k - C q) y = jac P y k := by
        rw [jac_row]
        funext j
        simp [grad,ev]
      rw [jac_replace,hg,Matrix.updateRow_eq_self]
      exact hr
  · push Not at ht
    obtain ⟨p,hp,hp'⟩ := ht
    refine ⟨x,mem_of_mem_nhds hs,fun _ h ↦ h,p,hp,?_⟩
    rwa [D,ev_detPoly] at hp'

end Witness

open Witness

theorem exists_regular_near (a : Fin n → ℝ) {s : Set (Fin n → ℝ)} (hs : s ∈ 𝓝 a) :
    ∃ x ∈ s, RegularTuple x ∧ ∀ p : MvPolynomial (Coordinates n n) ℚ,
      aeval (graph Real.exp id a) p = 0 → aeval (graph Real.exp id x) p = 0 := by
  have aux (S : Finset (Fin n)) :
      ∃ x ∈ interior s, (∀ p, ev p a = 0 → ev p x = 0) ∧
        ∃ P : Equations n n, (jac P x).det ≠ 0 ∧ ∀ i ∈ S, ev (P i) x = 0 := by
    induction S using Finset.induction_on with
    | empty =>
      let P : Equations n n := fun i ↦ X (.inl i)
      have hJ : jac P a = 1 := by
        ext i j
        rw [jac_row]
        simp [P,grad_coord,Pi.single_apply,Matrix.one_apply,eq_comm]
      exact ⟨a,mem_interior_iff_mem_nhds.mpr hs,fun _ h ↦ h,P,by simp [hJ],by simp⟩
    | @insert k S hk ih =>
      obtain ⟨x,hx,hx',P,hreg,hP⟩ := ih
      obtain ⟨y,hy,hrel,p,hp,hp'⟩ :=
        extend_one x P k hreg (isOpen_interior.mem_nhds hx)
      refine ⟨y,hy,fun p h ↦ hrel _ (hx' p h),Function.update P k p,hp',?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · rw [Function.update_self]
        exact hp
      · rw [Function.update_of_ne (show i ≠ k from fun he ↦ hk (he ▸ hi))]
        exact hrel _ (hP i hi)
  obtain ⟨x,hx,hrel,P,hreg,hP⟩ := aux Finset.univ
  exact ⟨x,interior_subset hx,⟨P,fun i ↦ hP i (Finset.mem_univ i),hreg⟩,hrel⟩

theorem finite_witness (a : Fin n → ℝ) (S : Finset (MvPolynomial (Coordinates n n) ℚ)) :
    ∃ x, RegularTuple x ∧ ∀ p ∈ S,
      (aeval (graph Real.exp id x) p = 0 ↔ aeval (graph Real.exp id a) p = 0) ∧
      (aeval (graph Real.exp id x) p ≤ 0 ↔ aeval (graph Real.exp id a) p ≤ 0) := by
  have hopen (p : Poly n) : ∀ᶠ x in 𝓝 a,
      (ev p a < 0 → ev p x < 0) ∧ (0 < ev p a → 0 < ev p x) := by
    have hc : ContinuousAt (ev p) a := (smooth p).continuous.continuousAt
    exact ((eventually_all).mpr fun h ↦ hc.eventually (gt_mem_nhds h)).and
      ((eventually_all).mpr fun h ↦ hc.eventually (lt_mem_nhds h))
  have hS : ∀ᶠ x in 𝓝 a, ∀ p ∈ S,
      (ev p a < 0 → ev p x < 0) ∧ (0 < ev p a → 0 < ev p x) :=
    (eventually_all_finite S.finite_toSet).mpr (fun p _ ↦ hopen p)
  obtain ⟨x,hx,hreg,hrel⟩ := exists_regular_near a hS
  refine ⟨x,hreg,fun p hp ↦ ?_⟩
  change (ev p x = 0 ↔ ev p a = 0) ∧ (ev p x ≤ 0 ↔ ev p a ≤ 0)
  rcases lt_trichotomy (ev p a) 0 with h|h|h
  · exact ⟨iff_of_false ((hx p hp).1 h).ne h.ne,iff_of_true ((hx p hp).1 h).le h.le⟩
  · have h' : ev p x = 0 := hrel p h
    simp [h,h']
  · exact ⟨iff_of_false ((hx p hp).2 h).ne' h.ne',iff_of_false ((hx p hp).2 h).not_ge h.not_ge⟩

end TarskiLift
end
end
