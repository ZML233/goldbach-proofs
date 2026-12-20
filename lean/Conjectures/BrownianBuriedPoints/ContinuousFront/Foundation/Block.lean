import Conjectures.BrownianBuriedPoints.FiniteArms.WedgeProof

/-
SPDX-License-Identifier: Apache-2.0
The second moment and directional estimates below are adapted from the
Goldbach community FiniteArms modules Span, Criterion and Angles (Apache-2.0).
We keep the positive-probability cut with its end clearances.
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceAnnulusExit AvoidanceRotationalTube FiniteArmsAux FiniteArmsAux.Cuts
noncomputable section

def block (r t : ℝ) (f : Ω) := ∃ z ∈ Icc (0:ℝ) t,
  (∀ x ∈ Icc 0 z, ∀ y ∈ Icc z t, X f x = X f y → x = z ∧ y = z) ∧
  (∀ x ∈ Icc 0 z, (X f x).re + r ≤ (X f t).re) ∧
  (∀ y ∈ Icc z t, r ≤ (X f y).re)

variable {ι : Type} (p : ι → ℂ →L[ℝ] ℝ) {c d : ℝ} {f : Ω}
    {P : Measure F} [IsProbabilityMeasure P]

lemma retain [Fintype ι] (i₀ : ι) (heq : ∀ z, p i₀ z = z.re)
    (hc : 0 < c) (hf : X f 0 = 0) (h : f ∈ ⋂ n : ℕ, near p c (ρ n)) :
    block 1 1 f := by
  let S (n : ℕ) := {z : I_unit | spans p c (ρ n) f z}
  have hclosed (n : ℕ) : IsClosed (S n) :=
    (spans_closed p c _).preimage (continuous_const.prodMk continuous_id)
  let _ : CompactSpace I_unit := isCompact_iff_compactSpace.mp isCompact_Icc
  have hn (n : ℕ) : (S n).Nonempty := by
    obtain ⟨z,hz,h'⟩ := mem_iInter.mp h n
    exact ⟨⟨z,hz⟩,h'⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun i _ h' => spans_mono p (rho_anti.antitone (Nat.le_succ i)) h')
    hn (hclosed 0).isCompact hclosed
  have ha (n) : spans p c (ρ n) f z := mem_iInter.mp hz n
  refine ⟨z,z.property,?_,?_,?_⟩
  · intro x hx y hy he
    by_cases hxy : x < y
    · obtain ⟨k,hk⟩ := exists_rho (sub_pos.mpr hxy)
      obtain ⟨i,hi⟩ := (ha k x hx y hy).2 hk
      rw [he,sub_self,map_zero] at hi
      exact ((mul_pos hc (sub_pos.mpr hxy)).not_ge hi).elim
    exact ⟨le_antisymm hx.2 (hy.1.trans (not_lt.mp hxy)),
      le_antisymm ((not_lt.mp hxy).trans hx.2) hy.1⟩
  · intro x hx
    have hi := (ha 0 x hx z ⟨le_rfl,z.property.2⟩).1 i₀
    rw [heq,heq,Complex.sub_re,Complex.sub_re] at hi
    linarith [hi.2]
  · intro y hy
    have hi := (ha 0 z ⟨z.property.1,le_rfl⟩ y hy).1 i₀
    rw [heq,hf,sub_zero] at hi
    exact hi.1

theorem block_criterion [Fintype ι] (i₀ : ι) (heq : ∀ z, p i₀ z = z.re) (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {N : ℕ} (hn : 0 < N) (hd : 0 < d) (hnd : (N:ℝ)*d ≤ 1/2)
    (hc : 0 < c) (hcd : 3*c ≤ Real.sqrt d)
    (h : 1 < N * chance p (P.prod P) c) :
    0 < (P.prod P).real {f | block 1 1 f} := by
  let μ := P.prod P
  have hb := hB.toIsPreBrownianReal
  have hp : 0 < chance p μ c := pos_of_mul_pos_right (zero_lt_one.trans h) (by positivity)
  have pos (ε) (he : 0 < ε) (hq : 0 < μ.real (near p c ε)) :
      0 < μ.real (near p c (ε/2)) :=
    lt_of_lt_of_le (mul_pos hp hq) ((grow p hb (a := 1/4) le_rfl hd
      (by nlinarith [show (1:ℝ) ≤ N by exact_mod_cast hn])
      (by nlinarith [show (1:ℝ) ≤ N by exact_mod_cast hn]) hc hcd he).trans
        (measureReal_mono inter_subset_left))
  have hq (n : ℕ) : 0 < μ.real (near p c (ρ n)) := by
    induction n with
    | zero =>
      rw [show ρ 0 = 1/2/2 by norm_num [ρ]]
      exact pos _ (by norm_num) (pos _ zero_lt_one (hp.trans_le (seed p hb hc)))
    | succ n ih => rw [rho_succ]; exact pos _ (rho_pos _) ih
  have lb (n : ℕ) : N * chance p μ c - 1 ≤ (N:ℝ)^2 * μ.real (near p c (ρ n)) := by
    have hi := recurrence p hb hn hd hnd hc hcd (rho_pos n)
    have hu := measureReal_mono (μ := μ) (near_mono p c (half_le_self (rho_pos n).le))
    apply le_of_mul_le_mul_right _ (hq n)
    dsimp only at hi
    change N * (chance p μ c * μ.real _) - _ ≤ μ.real _ at hi
    linarith only [hi,hu]
  let S (n : ℕ) := near p c (ρ n)
  have ht := tendsto_measure_iInter_atTop (μ := μ) (s := S)
    (fun _ => (near_meas p _ _).nullMeasurableSet) ((near_mono p c).comp_antitone rho_anti.antitone)
    ⟨0,measure_ne_top _ _⟩
  have ht' := ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht).const_mul ((N:ℝ)^2)
  have hh : 0 < (N:ℝ)^2 * μ.real (⋂ n, S n) :=
    (sub_pos.mpr h).trans_le (ge_of_tendsto' ht' lb)
  have hm := pos_of_mul_pos_right hh (sq_nonneg _)
  refine hm.trans_le (outer_mono ?_)
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hg hh'
  exact retain p i₀ heq hc hg hh'

set_option maxHeartbeats 1000000 in
lemma block_positive (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hl : LinearChance (P.prod P)) (hw : WedgeEstimate (P.prod P)) :
    0 < (P.prod P).real {f | block 1 1 f} := by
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
  apply block_criterion (fun i => prism (v i)) (0 : Fin m) (by intro z; simp [v,prism_eq]) hB (N := 4^n) (d := (3*δ n)^2)
    (by positivity) (by positivity) _ hc (Real.sqrt_sq (by positivity)).ge
  · have H := mul_lt_mul_of_pos_left h2 (by positivity : (0:ℝ) < (↑(4^n:ℕ):ℝ))
    change 1 < ((4^n:ℕ):ℝ) * chance _ μ _
    linarith only [H,mass n]
  linarith only [mass n]

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
