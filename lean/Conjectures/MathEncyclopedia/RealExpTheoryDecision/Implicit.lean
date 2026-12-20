import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Estimate
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.GeneralPath

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- Solve.lean
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiLift TarskiContract
open MvPolynomial Filter Topology Matrix
namespace TarskiDC.Reg
variable {M K : Type} [Field M] [Field K] [LinearOrder K] [IsOrderedRing K]
  {n : ℕ} {F : (Fin n → K) → Fin n → K} {B : Square K n} {x : Fin n → K}
  {r : K}

theorem Estimate.close (h : Estimate F B x r)
    {z w : Fin n → K} (hz : z ∈ cube x r) (hw : w ∈ cube x r) {ε : K}
    (he : ∀ i, |B.mulVec (F z - F w) i| ≤ ε) (i : Fin n) :
    |z i - w i| ≤ 2 * ε := by
  obtain ⟨j,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun l => |z l - w l|)
    ⟨i,Finset.mem_univ _⟩
  have hle (l) := hmax l (Finset.mem_univ l)
  have hj := h z hz w hw _ (abs_nonneg _) hle j
  change |z j - w j - B.mulVec (F z - F w) j| ≤ |z j - w j| / 2 at hj
  have ht := abs_add_le (z j - w j - B.mulVec (F z - F w) j) (B.mulVec (F z - F w) j)
  rw [sub_add_cancel] at ht
  exact (hle i).trans (by linarith only [hj,ht,he j])

theorem Estimate.inj (h : Estimate F B x r)
    {z w : Fin n → K} (hz : z ∈ cube x r) (hw : w ∈ cube x r) (he : F z = F w) :
    z = w := by
  funext i
  have hi := h.close hz hw (ε := 0) (by intro l; rw [he]; simp) i
  simpa [sub_eq_zero] using hi

variable [L.Structure K]

theorem solve_near (f : M →+* K) (a : Agrees K) (dc : DC K) (P : Fin n → Poly M n)
    (hr : (jac f E P x).det ≠ 0) (hp : 0 < r)
    (h : Estimate (systemAt f E P) (jac f E P x)⁻¹ x r)
    (y : Fin n → K)
    (hy : ∀ i, |((jac f E P x)⁻¹).mulVec (y - systemAt f E P x) i| ≤ r / 2) :
    ∃ z ∈ cube x r, systemAt f E P z = y := by
  let J := jac f E P x
  let B := J⁻¹
  let F := systemAt f E P
  let T := fun z => z - B.mulVec (F z - y)
  have htd : Defs.CoordinatesDef T := by
    intro α u i
    apply Defs.sub a (Defs.var (u i))
    refine Defs.sum a (u := fun v j => B i j * (F (v ∘ u) j - y j)) Finset.univ ?_
    intro j
    exact Defs.mul a (Defs.const _) (Defs.sub a (ev_term f a (P j) u) (Defs.const _))
  have hc : ∀ z ∈ cube x r, ∀ w ∈ cube x r, ∀ d : K, 0 ≤ d →
      (∀ i, |z i - w i| ≤ d) → ∀ i, |T z i - T w i| ≤ d / 2 := by
    intro z hz w hw d hd hd' i
    have heq : T z - T w = z-w - B.mulVec (F z - F w) := by
      simp only [T,mulVec_sub]
      abel
    change |(T z - T w) i| ≤ d / 2
    rw [heq]
    exact h z hz w hw d hd hd' i
  have hx : x ∈ cube x r := fun i => by simp [hp.le]
  have htx : T x - x = B.mulVec (y - F x) := by
    simp only [T,mulVec_sub]
    abel
  have hm (z) (hz : z ∈ cube x r) : T z ∈ cube x r := by
    intro i
    have h1 := hc z hz x hx r hp.le hz i
    have h2 : |T x i - x i| ≤ r / 2 := by
      change |(T x - x) i| ≤ r / 2
      rw [htx]
      exact hy i
    have ht := abs_add_le (T z i - T x i) (T x i - x i)
    rw [sub_add_sub_cancel] at ht
    linarith
  obtain ⟨z,hz,he⟩ := Defs.definable_fixed a dc htd hp.le hm hc
  have hz' : B.mulVec (F z - y) = 0 := sub_eq_self.mp he
  have hz'' := congrArg (J.mulVec) hz'
  rw [mulVec_mulVec, show J * B = 1 from J.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hr),
    one_mulVec,mulVec_zero] at hz''
  exact ⟨z,hz,sub_eq_zero.mp hz''⟩

end TarskiDC.Reg
end
end

-- PathInverse.lean
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiLift TarskiContract
open MvPolynomial Filter Topology Matrix
namespace TarskiDC.Reg
variable {M K : Type} [Field M] [Field K] [LinearOrder K] [IsOrderedRing K]
  {n : ℕ} {F : (Fin n → K) → Fin n → K} {B : Square K n}
  {x : Fin n → K} {r : K}

omit [LinearOrder K] [IsOrderedRing K] in
theorem single_apply_mul (B : Square K n) (k i : Fin n) (t : K) :
    B.mulVec (Pi.single k t) i = B i k * t := by
  rw [Matrix.mulVec_single]
  rfl

omit [LinearOrder K] [IsOrderedRing K] in
theorem shift_sub (x : Fin n → K) (k : Fin n) (u t : K) :
    x + Pi.single k u - (x + Pi.single k t) = Pi.single k (u-t) := by
  funext i
  by_cases h : i = k
  · simp [h]
  · simp [h]

variable [L.Structure K]

omit [IsOrderedRing K] in
theorem defeq_term {α : Type} {p q : (α → K) → K} (a : Agrees K)
    (hp : Defs.Td p) (hq : Defs.Td q) : Defs.D fun v => p v = q v := by
  simp only [le_antisymm_iff]
  exact Defs.conj (Defs.le a hp hq) (Defs.le a hq hp)

theorem path_def (f : M →+* K) (a : Agrees K) (P : Fin n → Poly M n)
    (h : Estimate (systemAt f E P) B x r) (k : Fin n) (s : K) (γ : K → Fin n → K)
    (hg : ∀ t, |t| ≤ s → γ t ∈ cube x r ∧
      systemAt f E P (γ t) = systemAt f E P x + Pi.single k t)
    (ho : ∀ t, ¬ |t| ≤ s → γ t = x) (i : Fin n) : Unary (fun t => γ t i) := by
  let p (v : Option (Fin 1) → K) := |v (some 0)| ≤ s
  let q (v : Option (Fin 1) → K) (z : Fin n → K) :=
    z ∈ cube x r ∧ (∀ j, ev f E (P j) z = ev f E (P j) x + (Pi.single k (v (some 0)) : Fin n → K) j) ∧
      z i = v none
  have hp : Defs.D p := Defs.absle a (Defs.var (some 0)) (Defs.const s)
  have hq : Defs.D (fun v => ∃ z, q v z) := by
    apply Defs.someVec q
    apply Defs.conj
    · apply Defs.allIdx
      intro j
      exact Defs.absle a (Defs.sub a (Defs.var (Sum.inr j)) (Defs.const (x j))) (Defs.const r)
    apply Defs.conj
    · apply Defs.allIdx
      intro j
      refine defeq_term a (ev_term f a (P j) Sum.inr) (Defs.add a (Defs.const _) ?_)
      by_cases hj : j = k
      · subst j
        simp only [Pi.single_eq_same]
        exact Defs.var (Sum.inl (some 0))
      · simp only [Pi.single_eq_of_ne hj]
        exact Defs.const 0
    · exact defeq_term a (Defs.var (Sum.inr i)) (Defs.var (Sum.inl none))
  have hxo : Defs.D (fun v : Option (Fin 1) → K => x i = v none) :=
    defeq_term a (Defs.const _) (Defs.var none)
  unfold Unary Set.DefinableFun
  convert (hp.inter hq).union (hp.compl.inter hxo) using 1
  ext v
  change γ (v (some 0)) i = v none ↔
    (p v ∧ ∃ z, q v z) ∨ ¬p v ∧ x i = v none
  by_cases hv : p v
  · simp only [hv, true_and, not_true_eq_false,false_and,or_false]
    obtain ⟨hm,he⟩ := hg _ hv
    constructor
    · exact fun hi => ⟨_,hm,fun j => congrFun he j,hi⟩
    · rintro ⟨z,hz,heq,hi⟩
      rwa [h.inj hm hz (he.trans (funext heq).symm)]
  · simp only [hv,false_and,not_false_eq_true,true_and,false_or,ho _ hv]

variable [TopologicalSpace K] [OrderTopology K]

omit [L.Structure K] in
theorem shift_small (B : Square K n) (k : Fin n) (t : K) {ε : K} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 t, ∀ i, |B.mulVec (Pi.single k (u-t)) i| ≤ ε := by
  apply eventually_all.mpr
  intro i
  simp only [single_apply_mul]
  have h : Continuous (fun u => |B i k * (u-t)|) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).abs
  exact ((tendsto_order.mp (h.tendsto t)).2 ε (by simpa using hε)).mono fun _ hl => hl.le

omit [L.Structure K] in
theorem Estimate.path_continuous (h : Estimate F B x r) (k : Fin n) (γ : K → Fin n → K)
    (t : K) (hg : ∀ᶠ u in 𝓝 t, γ u ∈ cube x r ∧ F (γ u) = F x + Pi.single k u) :
    ContinuousAt γ t := by
  obtain ⟨ht,he⟩ := hg.self_of_nhds
  apply tendsto_pi_nhds.mpr
  intro i
  have hb (ε : K) (hε : 0 < ε) : ∀ᶠ u in 𝓝 t, |γ u i - γ t i| < ε := by
    filter_upwards [hg,shift_small B k t (ε := ε/4) (by positivity)] with u hu hs
    have hw := h.close hu.1 ht (ε := ε / 4) (by rw [hu.2,he,shift_sub]; exact hs) i
    linarith only [hw,hε]
  apply tendsto_order.mpr
  constructor
  · intro l hl
    filter_upwards [hb _ (sub_pos.mpr hl)] with u hu
    linarith only [(abs_lt.mp hu).1]
  · intro l hl
    filter_upwards [hb _ (sub_pos.mpr hl)] with u hu
    linarith only [(abs_lt.mp hu).2]

theorem inverse_path (f : M →+* K) (a : Agrees K) (dc : DC K) (he : ExpLaws (E : K → K))
    (P : Fin n → Poly M n) (k : Fin n) (x : Fin n → K) (hr : (jac f E P x).det ≠ 0) :
    ∃ γ : K → Fin n → K, γ 0 = x ∧ (∀ i, Unary (fun t => γ t i)) ∧
      ∀ᶠ t in 𝓝 (0 : K), ContinuousAt γ t ∧ (jac f E P (γ t)).det ≠ 0 ∧
        systemAt f E P (γ t) = systemAt f E P x + Pi.single k t := by
  obtain ⟨r,rp,h,hr'⟩ := inverse_estimate f he P x (Fin.pos k) hr
  let F := systemAt f E P
  let B := (jac f E P x)⁻¹
  obtain ⟨s,sp,hs⟩ := interval_small (shift_small B k 0 (half_pos rp))
  simp only [sub_zero] at hs
  have hf (t : K) : ∃ z, (|t| ≤ s → z ∈ cube x r ∧ F z = F x + Pi.single k t) ∧
      (¬|t| ≤ s → z = x) := by
    by_cases ht : |t| ≤ s
    · obtain ⟨z,hz,hfz⟩ := solve_near f a dc P hr rp h (F x + Pi.single k t)
        (by change ∀ i, |B.mulVec (F x + Pi.single k t - F x) i| ≤ r/2
            rw [add_sub_cancel_left]
            exact hs t ht)
      exact ⟨z,fun _ => ⟨hz,hfz⟩,fun h' => (h' ht).elim⟩
    · exact ⟨x,fun h' => (ht h').elim,fun _ => rfl⟩
  choose γ hg ho using hf
  have hn : ∀ᶠ t in 𝓝 (0 : K), γ t ∈ cube x r ∧ F (γ t) = F x + Pi.single k t := by
    filter_upwards [eventually_abs_sub_lt 0 sp] with t ht
    exact hg t (by simpa using ht.le)
  refine ⟨γ,?_,path_def f a P h k s γ hg ho,?_⟩
  · obtain ⟨hz,hf'⟩ := hn.self_of_nhds
    exact h.inj hz (fun i => by simp [rp.le]) (by simpa using hf')
  · filter_upwards [hn,hn.eventually_nhds] with t ht hn'
    exact ⟨h.path_continuous k γ t hn',hr' _ ht.1,ht.2⟩

end TarskiDC.Reg
end
end

-- Implicit.lean
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiLift TarskiContract
open MvPolynomial Filter Topology Matrix
namespace TarskiDC.Reg
variable {M K : Type} [Field M] [Field K] [LinearOrder K] [IsOrderedRing K]
  {n : ℕ} {e : K → K}

omit [LinearOrder K] [IsOrderedRing K] in
theorem solve_column (A : Square K n) (v : Fin n → K) (k : Fin n) (u : K)
    (ha : A.det ≠ 0) (h : A.mulVec v = Pi.single k u) (i : Fin n) :
    v i = (A.adjugate i k / A.det) * u := by
  have he := congrArg (A.adjugate.mulVec) h
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec] at he
  have hi := congrFun he i
  rw [Pi.smul_apply,smul_eq_mul,single_apply_mul] at hi
  rw [div_mul_eq_mul_div,eq_div_iff ha,mul_comm]
  exact hi

variable [TopologicalSpace K] [OrderTopology K]

theorem deriv_of_secant {F G : K → K} {t : K} (hc : ContinuousAt G t)
    (hf : ∀ᶠ u in 𝓝 t, F u - F t = G u * (u-t)) : Deriv F t (G t) := by
  intro ε hε
  have he : ∀ᶠ u in 𝓝 t, |G u - G t| < ε :=
    hc.tendsto.eventually (eventually_abs_sub_lt (G t) hε)
  obtain ⟨r,rp,h⟩ := interval_small (hf.and he)
  refine ⟨r,rp,fun u hu => ?_⟩
  obtain ⟨heq,hlt⟩ := h u hu.le
  rw [heq,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right hlt.le (abs_nonneg _)

theorem path_deriv (f : M →+* K) (he : ExpLaws e) (P : Fin n → Poly M n)
    (k : Fin n) (γ : K → Fin n → K) (x : Fin n → K) (t : K) (hc : ContinuousAt γ t)
    (hr : (jac f e P (γ t)).det ≠ 0)
    (hg : ∀ᶠ u in 𝓝 t, systemAt f e P (γ u) = systemAt f e P x + Pi.single k u)
    (p : Poly M n) :
    Deriv (fun s => ev f e p (γ s)) t (ev f e (D P k p) (γ t) / (jac f e P (γ t)).det) := by
  obtain ⟨A,ha,hd,hs⟩ := secant_matrix f he P
  obtain ⟨c,hc',hcd,hcs⟩ := secants f he p
  let g := fun u => (γ u,γ t)
  let G := fun u => ∑ j, c (g u) j * ((A (g u)).adjugate j k / (A (g u)).det)
  have hgc : ContinuousAt g t := hc.prodMk continuousAt_const
  have hdt : (A (g t)).det ≠ 0 := by rw [show g t = (γ t,γ t) from rfl,hd]; exact hr
  have hg' : ContinuousAt (fun u => (A (g u)).det) t := ha.matrix_det.continuousAt.comp hgc
  have hG : ContinuousAt G t := by
    unfold ContinuousAt G
    refine tendsto_finsetSum _ fun j _ => ?_
    have hj : ContinuousAt (fun u => c (g u) j) t :=
      ((continuous_apply j).comp hc').continuousAt.comp hgc
    have hk : ContinuousAt (fun u => (A (g u)).adjugate j k) t :=
      (ha.matrix_adjugate.matrix_elem j k).continuousAt.comp hgc
    exact hj.mul (hk.div hg' hdt)
  have hval : ev f e (D P k p) (γ t) / (jac f e P (γ t)).det = G t := by
    simp only [ev_D_div,G,g,hcd,hd]
  rw [hval]
  apply deriv_of_secant hG
  filter_upwards [hg,hg'.eventually_ne hdt] with u hu hd'
  have hua : (A (g u)).mulVec (γ u - γ t) = Pi.single k (u-t) := by
    rw [show (A (g u)).mulVec (γ u - γ t) =
      systemAt f e P (γ u) - systemAt f e P (γ t) from (hs _ _).symm,
      hu,hg.self_of_nhds,shift_sub]
  rw [hcs]
  unfold G
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc]
  exact congrArg (c (g u) j * ·) (solve_column _ _ k _ hd' hua j)

theorem implicit_curve [L.Structure K] (f : M →+* K) (a : Agrees K) (dc : DC K)
    (he : ExpLaws (E : K → K)) : ImplicitLaw f E := by
  intro n P k x hk hr
  obtain ⟨γ,h0,hg,h⟩ := inverse_path f a dc he P k x hr
  refine ⟨γ,h0,h.self_of_nhds.1,hg,?_⟩
  filter_upwards [h,h.eventually_nhds] with t ht hn
  refine ⟨?_,path_deriv f he P k γ x t ht.1 ht.2.1 (hn.mono fun _ hu => hu.2.2)⟩
  simpa [systemAt,hk,ev,graph] using congrFun ht.2.2 k

end TarskiDC.Reg
end
end
