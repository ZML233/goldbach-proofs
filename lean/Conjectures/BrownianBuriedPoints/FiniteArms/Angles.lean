import Conjectures.BrownianBuriedPoints.FiniteArms.Criterion

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community modules BrownianBuriedPoints.InfiniteArms,
FiniteContact, Excursions, FrozenTargets and Avoidance (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceAnnulusExit AvoidanceRotationalTube
noncomputable section

namespace Cuts
variable {ι : Type} (p : ι → ℂ →L[ℝ] ℝ)
  {c ε a b d : ℝ} {f g : Ω} {P : Measure F} [IsProbabilityMeasure P]

def prism (v : ℝ) : ℂ →L[ℝ] ℝ := Complex.reCLM + v • Complex.imCLM

lemma prism_eq (v : ℝ) (z : ℂ) : prism v z = z.re + v*z.im := rfl

def small := Icc (0:ℝ) (1/100)
def ray (v c : ℝ) := {f : Ω | 6 ≤ prism v (X f 1) ∧ ∀ t ∈ I_unit, -c ≤ prism v (X f t)}
def straight (v c : ℝ) := ray v c ∩
  {f | ∀ t ∈ I_unit, |(X f t).im - v*(X f t).re| ≤ 10}

lemma straight_meas (v c : ℝ) : MeasurableSet (straight v c) := by
  have h (t : ℝ) : Continuous (fun f => X f t) :=
    continuous_X_uncurry.comp (continuous_id.prodMk continuous_const)
  apply IsClosed.measurableSet
  simp only [straight,ray,ofPred_and,ofPred_forall]
  exact ((isClosed_le continuous_const ((prism v).continuous.comp (h 1))).inter
    (isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((prism v).continuous.comp (h t)))).inter
    (isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_le (((Complex.continuous_im.comp (h t)).sub (continuous_const.mul (Complex.continuous_re.comp (h t)))).abs) continuous_const)

lemma slope_bound {v w : ℝ} (hv : v ∈ small) (hw : w ∈ small) {z : ℂ}
    (hy : |z.im-v*z.re| ≤ 10) :
    (-(1/4:ℝ) ≤ prism v z → -1 ≤ prism w z) ∧
    (6 ≤ prism v z → 4 ≤ prism w z) := by
  have h1 := hv.1
  have h2 := hv.2
  have h3 := hw.1
  have h4 := hw.2
  have h5 : |w-v| ≤ 1/100 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h6 := (abs_le.mp (show |(w-v)*(z.im-v*z.re)| ≤ 1/100*10 by
    rw [abs_mul]; exact mul_le_mul h5 hy (abs_nonneg _) (by norm_num))).1
  have h7 : (1+v^2)*prism w z = (1+w*v)*prism v z + (w-v)*(z.im-v*z.re) := by
    simp only [prism_eq]; ring
  have h8 : 1 + w*v ≤ 2 := by nlinarith
  have h9 : 1+v^2 ≤ 11/10 := by nlinarith
  have h10 := mul_nonneg h1 h3
  constructor
  · intro h
    apply le_of_mul_le_mul_left _ (show 0 < 1+v^2 by positivity)
    rw [h7]
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 1+w*v by nlinarith)]
  intro h
  apply le_of_mul_le_mul_left _ (show 0 < 1+v^2 by positivity)
  rw [h7]
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 1+w*v by nlinarith)]

lemma side_of_straight {v : ι → ℝ} (hv : ∀ i, v i ∈ small)
    (hc : c ≤ 1/4) {j : ι} (h : f ∈ straight (v j) c) :
    side (fun i => prism (v i)) c j f := by
  refine ⟨fun i => (slope_bound (hv j) (hv i) (h.2 1 ⟨zero_le_one,le_rfl⟩)).2 h.1.1,
    fun t ht => ⟨h.1.2 t ht,fun i => ?_⟩⟩
  exact (slope_bound (hv j) (hv i) (h.2 t ht)).1 ((neg_le_neg hc).trans (h.1.2 t ht))

def δ (n : ℕ) := ρ (n+1)
lemma mass (n : ℕ) : ((4^n:ℕ):ℝ)*(δ n)^2 = 1/64 := by
  rw [δ,ρ,show n+1+2 = n+3 by omega,pow_add,mul_pow,← pow_mul,mul_comm n, pow_mul,
    Nat.cast_pow, Nat.cast_ofNat,← mul_assoc,← mul_pow]
  norm_num

def LinearChance (μ : Measure Ω) := ∃ u : ℝ, 0 < u ∧ ∀ v ∈ small,
    ∀ᶠ n in atTop, u * δ n ≤ μ.real (straight v (δ n))

def WedgeEstimate (μ : Measure Ω) := ∀ v ∈ small, ∀ w ∈ small, v ≠ w →
  ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop,
    μ.real (ray v (δ n) ∩ ray w (δ n)) ≤ e * δ n

set_option maxHeartbeats 1000000 in
lemma many_angles (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hl : LinearChance (P.prod P)) (hw : WedgeEstimate (P.prod P)) :
    ∃ v : ℕ → ℝ, ok (P.prod P) v := by
  let μ := P.prod P
  obtain ⟨u,hu,h⟩ := hl
  obtain ⟨m,hm⟩ := exists_nat_gt (65/u^2)
  have hm' : 0 < (m:ℝ) := (by positivity : 0 < 65/u^2).trans hm
  have hm0 : 0 < m := by exact_mod_cast hm'
  let _ : NeZero m := ⟨hm0.ne'⟩
  let v (i : Fin m) := (i.val:ℝ)/(100*m)
  have hv (i) : v i ∈ small := by
    have hi : (i.val:ℝ) < m := by exact_mod_cast i.isLt
    exact ⟨by unfold v; positivity,(div_le_iff₀ (by positivity : (0:ℝ) < 100*m)).mpr (by linarith)⟩
  have hi : Function.Injective v := by
    intro i j he
    apply Fin.ext
    exact_mod_cast (div_left_inj₀ (show (100:ℝ)*m ≠ 0 by positivity)).mp he
  let e := (m:ℝ)⁻¹
  have he : 0 < e := by unfold e; positivity
  have hs : ∀ᶠ n in atTop, ∀ i, u * δ n ≤ μ.real (straight (v i) (δ n)) :=
    eventually_all.mpr fun i => h _ (hv i)
  have ht : ∀ᶠ n in atTop, ∀ i j, i ≠ j →
      μ.real (ray (v i) (δ n) ∩ ray (v j) (δ n)) ≤ e * δ n :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun hij =>
      hw _ (hv i) _ (hv j) (hi.ne hij) e he
  obtain ⟨n,hs',ht'⟩ := (hs.and ht).exists
  let D (i) := straight (v i) (δ n)
  let E (i) := D i ×ˢ D i
  have hc : 0 < δ n := rho_pos _
  have hc' : δ n ≤ 1/4 := (rho_anti.antitone (Nat.zero_le (n+1))).trans (by norm_num [ρ])
  have h1 : (m:ℝ)*(u*δ n)^2 - (m:ℝ)^2*(e*δ n)^2 ≤
      chance (fun i => prism (v i)) μ (δ n) := by
    have hmE (i) : MeasurableSet (E i) := (straight_meas _ _).prod (straight_meas _ _)
    have he1 (i) : (u*δ n)^2 ≤ (μ.prod μ).real (E i) := by
      unfold E; rw [measureReal_prod_prod,sq]
      exact mul_self_le_mul_self (by positivity) (hs' i)
    have he2 (i j) (hij : i ≠ j) : (μ.prod μ).real (E i ∩ E j) ≤ (e*δ n)^2 := by
      unfold E; rw [prod_inter_prod,measureReal_prod_prod,sq]
      exact mul_self_le_mul_self measureReal_nonneg ((measureReal_mono
        (inter_subset_inter inter_subset_left inter_subset_left)).trans (ht' i j hij))
    have h' := bonferroni (μ.prod μ) Finset.univ E (sq_nonneg (e*δ n))
      (fun i _ => hmE i) (fun i _ => he1 i) (fun i _ j _ => he2 i j)
    rw [Finset.card_univ,Fintype.card_fin] at h'
    refine h'.trans (measureReal_mono ?_)
    exact iUnion₂_subset fun i _ _ hq =>
      ⟨i,side_of_straight hv hc' hq.1,side_of_straight hv hc' hq.2⟩
  have h2 : 64*(δ n)^2 < chance (fun i => prism (v i)) μ (δ n) := by
    have hm1 := (div_lt_iff₀ (by positivity : 0 < u^2)).mp hm
    have hm2 : (m:ℝ)^2 * e^2 = 1 := by unfold e; field_simp
    apply lt_of_lt_of_le _ h1
    linarith only [mul_lt_mul_of_pos_right hm1 (sq_pos_of_pos hc),
      congrArg (fun x => x * (δ n)^2) hm2]
  apply criterion (fun i => prism (v i)) hB (N := 4^n) (d := (3*δ n)^2)
    (by positivity) (by positivity) _ hc (Real.sqrt_sq (by positivity)).ge
  · have H := mul_lt_mul_of_pos_left h2 (by positivity : (0:ℝ) < (↑(4^n:ℕ):ℝ))
    change 1 < ((4^n:ℕ):ℝ) * chance _ μ _
    linarith only [H,mass n]
  linarith only [mass n]

end Cuts

end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
