import Mathlib
import Conjectures.Bsd.ClosureEntireSplit
import Conjectures.Bsd.ClosureLogDerivDist
import Conjectures.Bsd.ClosureLaplaceTsum

namespace ZR
open Metric Set Filter Topology

lemma growthBound {X g : ℂ → ℂ} {S : Finset ℂ} {k : ℂ → ℕ} {R δ M : ℝ}
    (hR : 1 < R) (hS : ∀ a ∈ S, dist a 1 < 4 * R)
    (h1 : X 1 ≠ 0) (hg : Differentiable ℂ g)
    (hfac : ∀ z, X z = (∏ a ∈ S, (z - a) ^ k a) * g z)
    (hX : ∀ z, ‖X z‖ ≤ Real.exp (M + δ * ‖z‖ ^ 2)) (hd : 0 < δ)
    (hc : M - Real.log ‖X 1‖ ≤ δ * R ^ 2) :
    ∀ z ∈ ball (1 : ℂ) (4 * R), ‖g z‖ ≤ ‖g 1‖ * Real.exp (82 * δ * R ^ 2) := by
  let P (w : ℂ) := ∏ a ∈ S, (w - a) ^ k a
  have hp : 0 < ‖P 1‖ := norm_pos_iff.mpr (fun h => h1 ((hfac 1).trans (by change P 1 * _ = _; rw [h,zero_mul])))
  have hh (w : ℂ) (hw : w ∈ frontier (ball (1 : ℂ) (8 * R))) :
      ‖g w‖ ≤ ‖g 1‖ * Real.exp (82 * δ * R ^ 2) := by
    have hw' : dist w 1 = 8 * R := mem_sphere.mp (frontier_ball_subset_sphere hw)
    have hwp : ‖P 1‖ ≤ ‖P w‖ := by
      simp only [P, norm_prod, norm_pow]
      apply Finset.prod_le_prod₀ (fun i hi => by positivity)
      intro a ha
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [← dist_eq_norm, ← dist_eq_norm]
      have hl := dist_triangle w a 1
      rw [dist_comm 1 a]
      linarith [hS a ha]
    have hb : ‖w‖ ≤ 9 * R := by
      have h := dist_triangle w 1 0
      rw [dist_zero_right,dist_zero_right,norm_one] at h
      linarith
    have hbw : δ * ‖w‖ ^ 2 ≤ δ * (9 * R) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb _) hd.le
    apply le_of_mul_le_mul_left _ hp
    calc
      ‖P 1‖ * ‖g w‖ ≤ ‖P w‖ * ‖g w‖ := mul_le_mul_of_nonneg_right hwp (norm_nonneg _)
      _ = ‖X w‖ := by rw [← norm_mul, hfac w]
      _ ≤ Real.exp (M + δ * ‖w‖ ^ 2) := hX w
      _ ≤ Real.exp (Real.log ‖X 1‖ + 82 * δ * R ^ 2) := by
        apply Real.exp_le_exp.mpr
        linarith
      _ = ‖P 1‖ * (‖g 1‖ * Real.exp (82 * δ * R ^ 2)) := by
        rw [Real.exp_add, Real.exp_log (norm_pos_iff.mpr h1), hfac 1, norm_mul, mul_assoc]
  intro z hz
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hg.diffContOnCl) hh (subset_closure (ball_subset_ball (by linarith : 4 * R ≤ 8 * R) hz))
end ZR

namespace ZR
open Metric

lemma err {g : ℂ → ℂ} {R δ : ℝ} (hR : 1 < R) (hd : 0 < δ)
    (hg : Differentiable ℂ g)
    (hn : ∀ z ∈ ball (1 : ℂ) (4 * R), g z ≠ 0)
    (hb : ∀ z ∈ ball (1 : ℂ) (4 * R), ‖g z‖ ≤ ‖g 1‖ * Real.exp (82 * δ * R ^ 2))
    (z : ℂ) (hz : dist z 1 < R) :
    |(logDeriv g z).re - (logDeriv g 1).re| ≤ 656 * δ * dist z 1 := by
  have hl := Conjectures.Bsd.ClosureLogDerivDist
    (R := R) (M := 82 * δ * R ^ 2) (by linarith) (by positivity)
    hg.differentiableOn hn hb hz
  rw [show 8 * (82 * δ * R ^ 2) / R ^ 2 = 656 * δ by field_simp; ring,
      dist_eq_norm] at hl
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans hl

lemma errPair {g : ℂ → ℂ} {R δ ε : ℝ} (hR : 1 < R) (hd : 0 < δ)
    (hg : Differentiable ℂ g)
    (hn : ∀ z ∈ ball (1 : ℂ) (4 * R), g z ≠ 0)
    (hb : ∀ z ∈ ball (1 : ℂ) (4 * R), ‖g z‖ ≤ ‖g 1‖ * Real.exp (82 * δ * R ^ 2))
    (z : ℂ) (hz : dist z 1 + dist (-z) 1 + 1 < R)
    (he : 656 * δ * (dist z 1 + dist (-z) 1 + 1) = ε) :
    |((logDeriv g z).re - (logDeriv g (-z)).re) / 2| ≤ ε := by
  have h := abs_le.mp (err hR hd hg hn hb z (by linarith [dist_nonneg (x := -z) (y := (1 : ℂ))]))
  have h' := abs_le.mp (err hR hd hg hn hb (-z) (by linarith [dist_nonneg (x := z) (y := (1 : ℂ))]))
  have hε : 0 < ε := he ▸ (by positivity : 0 < 656 * δ * (dist z 1 + dist (-z) 1 + 1))
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end ZR

namespace ZR

lemma logPair (X g : ℂ → ℂ) (S : Finset ℂ) (k : ℂ → ℕ)
    (_hX : Differentiable ℂ X) (hg : Differentiable ℂ g)
    (hx : ∀ z, X z = (∏ a ∈ S, (z - a) ^ k a) * g z)
    (he : ∃ e : ℂ, e ≠ 0 ∧ ∀ z, X (-z) = e * X z)
    (hz : ∀ z, X z = 0 → z.re = 0) (hS : ∀ a ∈ S, X a = 0)
    (s : ℝ) (hs : 1 < s) :
    (logDeriv X (s : ℂ)).re =
      (∑ a ∈ S, (k a : ℝ) * (s / (s ^ 2 + a.im ^ 2))) +
      ((logDeriv g (s : ℂ)).re - (logDeriv g (-(s : ℂ))).re) / 2 := by
  classical
  let f := fun a z : ℂ => (z - a) ^ k a
  have hp : X = (∏ a ∈ S, f a) * g := by
    funext z
    rw [hx, Pi.mul_apply, Finset.prod_apply]
  have aux (t : ℝ) (ht : t ≠ 0) :
      (logDeriv X (t : ℂ)).re =
        (∑ a ∈ S, (k a : ℝ) * (t / (t ^ 2 + a.im ^ 2))) + (logDeriv g (t : ℂ)).re := by
    have hn : X (t : ℂ) ≠ 0 := fun h => ht (hz _ h)
    rw [hp, Pi.mul_apply] at hn
    have hne (a : ℂ) (ha : a ∈ S) : f a (t : ℂ) ≠ 0 := by
      apply pow_ne_zero
      apply sub_ne_zero.mpr
      intro hat
      exact ht (by simpa [← hat] using hz a (hS a ha))
    have hd : ∀ a ∈ S, DifferentiableAt ℂ (f a) (t : ℂ) := by
      intro a _
      unfold f
      fun_prop
    rw [hp, logDeriv_mul _ (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
      (.finsetProd hd) (hg _), logDeriv_prod hne hd, Complex.add_re, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro a ha
    have ha' := hz a (hS a ha)
    unfold f
    rw [logDeriv_fun_pow (f := fun z : ℂ => z - a) (by fun_prop), logDeriv_apply,
      ((hasDerivAt_id' (t : ℂ)).sub_const a).deriv, mul_one_div]
    simp [Complex.div_re, Complex.normSq_apply, ha', sq, mul_div_assoc]
  obtain ⟨e, he, hE⟩ := he
  have heq : -logDeriv X (-(s : ℂ)) = logDeriv X (s : ℂ) := by
    rw [← logDeriv_comp_neg X, show (fun z => X (-z)) = (fun z => e * X z) from funext hE,
      logDeriv_const_mul _ _ he]
  have heq' := congrArg Complex.re heq
  rw [Complex.neg_re] at heq'
  have hpos := aux s (by linarith)
  have hneg := aux (-s) (by linarith)
  simp only [Complex.ofReal_neg, neg_sq, neg_div, mul_neg, Finset.sum_neg_distrib] at hneg
  linarith only [heq', hpos, hneg]

end ZR

namespace ZR
open Finset

private lemma peel (X : ℂ → ℂ) (hX : Differentiable ℂ X ∧ ∃ z : ℂ, X z ≠ 0)
    (a : ℂ) :
    ∃ g : ℂ → ℂ, (Differentiable ℂ g ∧ ∃ z : ℂ, g z ≠ 0) ∧
      (∀ z, X z = (z - a) ^ analyticOrderNatAt X a * g z) ∧ g a ≠ 0 ∧
      ∀ z, a ≠ z → analyticOrderNatAt X z = analyticOrderNatAt g z := by
  by_cases ha : X a = 0
  · have hs : ∀ {f : ℂ → ℂ} {w : ℂ}, (Differentiable ℂ f ∧ ∃ z : ℂ, f z ≠ 0) →
        f w = 0 → ∃ g : ℂ → ℂ, (Differentiable ℂ g ∧ ∃ z : ℂ, g z ≠ 0) ∧
        (∀ z : ℂ, f z = (z - w) * g z) ∧ ∀ z : ℂ, analyticOrderNatAt f z =
          (if w = z then 1 else 0) + analyticOrderNatAt g z := Conjectures.Bsd.ClosureEntireSplit
    obtain ⟨f,hf,he,ho⟩ := hs hX ha
    have hd : analyticOrderNatAt X a = 1 + analyticOrderNatAt f a := by
      simpa using ho a
    obtain ⟨g,hg,he',ha',ho'⟩ := peel f hf a
    refine ⟨g,hg,?_,ha',?_⟩
    · intro z
      rw [he z, he' z, hd, pow_add, pow_one, mul_assoc]
    · intro z hz
      rw [ho z, ite_eq_right hz, zero_add, ho' z hz]
  · have hz : analyticOrderAt X a = 0 := (hX.1.analyticAt a).analyticOrderAt_eq_zero.mpr ha
    refine ⟨X,hX,?_,ha,fun _ _ => rfl⟩
    intro z
    simp [analyticOrderNatAt,hz]
termination_by analyticOrderNatAt X a
decreasing_by omega

lemma factor (X : ℂ → ℂ) (hX : Differentiable ℂ X) (h1 : X 1 ≠ 0)
    (S : Finset ℂ) (hS : ∀ a ∈ S, X a = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ z, X z = (∏ a ∈ S, (z - a) ^ analyticOrderNatAt X a) * g z) ∧
      (∀ a ∈ S, g a ≠ 0) := by
  classical
  induction S using Finset.induction_on generalizing X with
  | empty => exact ⟨X,hX, by simp, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨f,hf,he,hfa,ho⟩ := peel X ⟨hX,1,h1⟩ a
    have hf1 : f 1 ≠ 0 := fun h => h1 (by rw [he 1,h,mul_zero])
    have hne (z : ℂ) (hz : z ∈ S) : a ≠ z := fun h => ha (h.symm ▸ hz)
    have hfS (z : ℂ) (hz : z ∈ S) : f z = 0 := by
      have hz' := hS z (mem_insert_of_mem hz)
      rw [he z] at hz'
      exact (mul_eq_zero.mp hz').resolve_left (pow_ne_zero _
        (sub_ne_zero.mpr (hne z hz).symm))
    obtain ⟨g,hg,hfg,hgS⟩ := ih f hf.1 hf1 hfS
    refine ⟨g,hg,?_,?_⟩
    · intro z
      have eq : (∏ b ∈ S, (z - b) ^ analyticOrderNatAt X b) =
          ∏ b ∈ S, (z - b) ^ analyticOrderNatAt f b :=
        prod_congr rfl fun b hb => by rw [ho b (hne b hb)]
      rw [he z,hfg z,prod_insert ha,eq,mul_assoc]
    · intro z hz
      rcases mem_insert.mp hz with hza|hz
      · subst z
        exact fun h => hfa (by rw [hfg a,h,mul_zero])
      · exact hgS z hz

end ZR

namespace ZR

abbrev Zero (X : ℂ → ℂ) := {z : ℂ // X z = 0}

lemma finiteZero (X : ℂ → ℂ) (hX : Differentiable ℂ X) (h1 : X 1 ≠ 0) (r : ℝ) :
    {z : Zero X | dist (z : ℂ) 1 < r}.Finite := by
  have ha : AnalyticOnNhd ℂ X Set.univ :=
    hX.differentiableOn.analyticOnNhd isOpen_univ
  have hc : X ⁻¹' {0}ᶜ ∈ Filter.codiscreteWithin (Metric.closedBall (1 : ℂ) r) :=
    Filter.codiscreteWithin_mono (Set.subset_univ _) (ha.preimage_zero_mem_codiscrete h1)
  have hf := (isCompact_closedBall (1 : ℂ) r).finite_sdiff_of_mem_codiscreteWithin hc
  refine (hf.preimage (f := fun z : Zero X => z.val) Subtype.val_injective.injOn).subset ?_
  intro z hz
  exact ⟨Metric.mem_closedBall.mpr (le_of_lt hz), fun h => h z.property⟩

lemma countZero (X : ℂ → ℂ) (hX : Differentiable ℂ X) (h1 : X 1 ≠ 0) :
    Countable (Zero X) := by
  apply Set.countable_univ_iff.mp
  refine (Set.countable_iUnion (fun n : ℕ => (finiteZero X hX h1 n).countable)).mono ?_
  intro z _
  obtain ⟨n, hn⟩ := exists_nat_gt (dist z.val 1)
  exact Set.mem_iUnion.mpr ⟨n, hn⟩

lemma largeZero (X : ℂ → ℂ) (hX : Differentiable ℂ X) (h1 : X 1 ≠ 0)
    (hz : ∀ z, X z = 0 → z.re = 0) :
    ∀ᶠ i : Zero X in Filter.cofinite, 1 ≤ (i.val.im)^2 := by
  apply Filter.mem_cofinite.mpr
  refine (finiteZero X hX h1 2).subset ?_
  intro z h
  have h' : z.val.im^2 < 1 := lt_of_not_ge h
  change dist z.val 1 < 2
  rw [dist_eq_norm]
  have he := Complex.sq_norm (z.val - 1)
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, hz z.val z.property] at he
  nlinarith

end ZR

namespace ZR
open Set Metric

lemma chooseR {X : ℂ → ℂ} (T : Finset (Zero X)) (D M δ : ℝ)
    (hD : 1 ≤ D) (hd : 0 < δ) :
    ∃ R : ℝ, 1 < R ∧ D < R ∧ M ≤ δ * R ^ 2 ∧ ∀ a ∈ T, dist a.val 1 < 4 * R := by
  obtain ⟨B,hB⟩ := (T.finite_toSet.image (fun i : Zero X => dist i.val 1)).bddAbove
  obtain ⟨R,h⟩ := exists_gt (max D (max (M / δ) B))
  obtain ⟨h1,h2,h3⟩ := (max_lt_iff.mp h).imp_right max_lt_iff.mp
  have hR := hD.trans_lt h1
  refine ⟨R,hR,h1,?_,?_⟩
  · rw [mul_comm, ← div_le_iff₀ hd]
    exact h2.le.trans (by nlinarith)
  · intro i hi
    have hi' : dist i.val 1 ≤ B := hB ⟨i,hi,rfl⟩
    linarith

lemma approx (X : ℂ → ℂ) (hX : Differentiable ℂ X) (h1 : X 1 ≠ 0)
    (he : ∃ e : ℂ, e ≠ 0 ∧ ∀ z, X (-z) = e * X z)
    (hz : ∀ z, X z = 0 → z.re = 0)
    (hx : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, ‖X z‖ ≤ Real.exp (C + ε * ‖z‖ ^ 2))
    (s : ℝ) (hs : 1 < s) (T : Finset (Zero X)) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Finset (Zero X), T ⊆ U ∧
       |(logDeriv X (s : ℂ)).re - ∑ i ∈ U, (analyticOrderNatAt X i.val : ℝ) *
          (s / (s ^ 2 + i.val.im ^ 2))| ≤ ε := by
  classical
  let D := dist (s : ℂ) 1 + dist (-(s : ℂ)) 1 + 1
  have hD : 1 ≤ D := le_add_of_nonneg_left (add_nonneg dist_nonneg dist_nonneg)
  have hD0 : 0 < D := by linarith
  let δ := ε / (656 * D)
  have hd : 0 < δ := by unfold δ; positivity
  have hδε : 656 * δ * D = ε := by unfold δ; field_simp
  obtain ⟨M,hM⟩ := hx δ hd
  obtain ⟨R,hR,hDR,hc,ht⟩ := chooseR T D (M - Real.log ‖X 1‖) δ hD hd
  let U := (finiteZero X hX h1 (4 * R)).toFinset
  have hu (i : Zero X) : i ∈ U ↔ dist i.val 1 < 4 * R := by simp [U]
  refine ⟨U,fun i hi => (hu i).mpr (ht i hi),?_⟩
  let emb : Zero X ↪ ℂ := ⟨Subtype.val,Subtype.val_injective⟩
  let S := U.map emb
  have hS (a : ℂ) (ha : a ∈ S) : X a = 0 ∧ dist a 1 < 4 * R := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
    exact ⟨i.property,(hu i).mp hi⟩
  obtain ⟨g,hg,hfac,hn⟩ := factor X hX h1 S (fun a ha => (hS a ha).1)
  have hn' (z : ℂ) (h : z ∈ ball (1 : ℂ) (4 * R)) : g z ≠ 0 := by
    intro h0
    have hzero : X z = 0 := by rw [hfac z,h0,mul_zero]
    exact hn z (Finset.mem_map.mpr ⟨⟨z,hzero⟩,(hu _).mpr h,rfl⟩) h0
  have hbound := growthBound hR (fun a ha => (hS a ha).2) h1 hg hfac hM hd hc
  have herr := errPair hR hd hg hn' hbound (s : ℂ) hDR hδε
  have hl := logPair X g S _ hX hg hfac he hz (fun a ha => (hS a ha).1) s hs
  unfold S at hl
  rw [Finset.sum_map] at hl
  simp only [emb, Function.Embedding.coeFn_mk] at hl
  rw [hl,add_sub_cancel_left]
  exact herr
end ZR

namespace ZR
open scoped Classical

lemma removeZero (X : ℂ → ℂ) (hX : Differentiable ℂ X) (s : ℝ) (hs : 1 < s)
    (w : ℝ) (hw : HasSum (fun i : {z : ℂ // X z = 0} =>
      (analyticOrderNatAt X i.val : ℝ) * (s / (s ^ 2 + i.val.im ^ 2))) w) :
    HasSum (fun i : {z : ℂ // X z = 0} =>
      (↑(if i.val = 0 then 0 else analyticOrderNatAt X i.val) : ℝ) *
        (s / (s ^ 2 + (if i.val = 0 then 1 else i.val.im) ^ 2)))
      (w - (analyticOrderNatAt X 0 : ℝ) / s) := by
  classical
  by_cases h : X 0 = 0
  · let o : {z : ℂ // X z = 0} := ⟨0,h⟩
    have hsub := hw.sub (hasSum_ite_eq o ((analyticOrderNatAt X 0 : ℝ) / s))
    convert hsub using 1
    funext i
    by_cases hi : i = o
    · subst i
      have hs' : s ≠ 0 := by linarith
      simp only [o, ite_true, Nat.cast_zero, zero_mul,
        Complex.zero_im, zero_pow (by decide : 2 ≠ 0), add_zero]
      field_simp
      ring
    · have hn : i.val ≠ 0 := fun he => hi (Subtype.ext he)
      simp [hi, hn]
  · have ho : analyticOrderAt X 0 = 0 := (hX.analyticAt 0).analyticOrderAt_eq_zero.mpr h
    have hz : analyticOrderNatAt X 0 = 0 := by simp [analyticOrderNatAt,ho]
    rw [hz,Nat.cast_zero,zero_div,sub_zero]
    convert hw using 1
    funext i
    have hn : i.val ≠ 0 := fun he => h ((congrArg X he).symm.trans i.property)
    simp [hn]

end ZR

namespace ZR
open MeasureTheory

lemma cosTerm (s t : ℝ) (hs : 1 < s) (ht : t ≠ 0) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ => ((1 - Real.cos (t * x)) / t ^ 2) * Real.exp (-s * x)) (Set.Ioi 0) ∧
    (∫ x in Set.Ioi (0 : ℝ), ((1 - Real.cos (t * x)) / t ^ 2) * Real.exp (-s * x)) =
      (s / (s ^ 2 + t ^ 2)) / s ^ 2 := by
  let a : ℂ := ⟨-s,t⟩
  have hneg : -s < 0 := by linarith
  have ha : a.re < 0 := hneg
  have hi := integrableOn_exp_mul_complex_Ioi ha 0
  have hr := integrableOn_exp_mul_Ioi hneg 0
  have hi' : IntegrableOn (fun x : ℝ => (Complex.exp (a * x)).re) (Set.Ioi 0) := hi.re
  have hfun (x : ℝ) : ((1 - Real.cos (t*x)) / t^2) * Real.exp (-s*x) =
      (Real.exp (-s*x) - (Complex.exp (a*x)).re) / t^2 := by
    rw [Complex.exp_re]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,zero_add,a]
    ring
  simp only [hfun]
  constructor
  · exact (hr.sub hi').div_const _
  · have hc : (∫ x in Set.Ioi (0:ℝ), (Complex.exp (a*x)).re) =
        s / (s^2 + t^2) := by
      rw [show (∫ x in Set.Ioi (0:ℝ), (Complex.exp (a*x)).re) =
          (∫ x in Set.Ioi (0:ℝ), Complex.exp (a*x)).re from integral_re hi,
        integral_exp_mul_complex_Ioi ha]
      simp [Complex.div_re,Complex.normSq_apply,a,sq]
    rw [integral_div,integral_sub hr hi',hc,integral_exp_mul_Ioi hneg]
    simp only [mul_zero,Real.exp_zero,neg_div_neg_eq]
    have hsp : 0 < s := by linarith
    have hst : 0 < s^2 + t^2 := by positivity
    field_simp
    ring

end ZR

namespace ZR
open MeasureTheory Filter

lemma lap {ι : Type} [Countable ι] (k : ι → ℕ) (t : ι → ℝ) (w : ℝ → ℝ)
    (ht : ∀ i, t i ≠ 0) (hlarge : ∀ᶠ i in Filter.cofinite, 1 ≤ (t i)^2)
    (hw : ∀ s : ℝ, 1 < s → HasSum (fun i => (k i : ℝ) * (s / (s ^ 2 + (t i)^2))) (w s)) :
    ∃ (f : ℝ → ℝ) (B : ℝ), Continuous f ∧ (∀ x, |f x| ≤ B) ∧ ∀ s : ℝ, 1 < s →
      MeasureTheory.IntegrableOn (fun x => f x * Real.exp (-s * x)) (Set.Ioi 0) ∧
      (∫ x in Set.Ioi (0 : ℝ), f x * Real.exp (-s * x)) = w s / s ^ 2 := by
  let b := fun i => (k i : ℝ) * (2 / (t i)^2)
  let F := fun i (x : ℝ) => (k i : ℝ) * ((1 - Real.cos (t i * x)) / (t i)^2)
  have hnonneg (i) : 0 ≤ b i := by unfold b; positivity
  have hsum : Summable b := by
    apply Summable.of_norm_bounded_eventually ((hw 2 (by norm_num)).summable.mul_right 5)
    filter_upwards [hlarge] with i hi
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg i), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (k i))
    have hp := sq_pos_of_ne_zero (ht i)
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hp (by positivity)]
    linarith
  have hdom (i : ι) (x : ℝ) : |F i x| ≤ b i := by
    have hcos : 0 ≤ 1 - Real.cos (t i * x) := sub_nonneg.mpr (Real.cos_le_one _)
    have hpos : 0 ≤ F i x := by unfold F; positivity
    rw [abs_of_nonneg hpos]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (k i))
    exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (t i * x)]) (sq_nonneg _)
  have hcont (i : ι) : Continuous (F i) := by
    unfold F
    fun_prop
  refine ⟨fun x => ∑' i, F i x, ∑' i, b i, ?_, ?_, ?_⟩
  · refine continuous_tsum hcont hsum fun i x => ?_
    rw [Real.norm_eq_abs]
    exact hdom i x
  · intro x
    rw [← Real.norm_eq_abs]
    exact tsum_of_norm_bounded hsum.hasSum fun i => by
      rw [Real.norm_eq_abs]
      exact hdom i x
  · intro s hs
    refine (Conjectures.Bsd.ClosureLaplaceTsum hs F b _ ?_ hsum ?_ (hw s hs)).2
    · intro i
      obtain ⟨hi,he⟩ := cosTerm s (t i) hs (ht i)
      refine ⟨hcont i,?_,?_⟩
      · simp only [F, mul_assoc]
        exact hi.const_mul (k i : ℝ)
      · simp only [F, mul_assoc]
        rw [integral_const_mul, he, mul_div_assoc]
    · intro i x
      exact (hdom i x).trans (le_mul_of_one_le_right (hnonneg i) (Real.one_le_exp (abs_nonneg x)))

end ZR

namespace ZR

lemma fromApprox {ι : Type} (f : ι → ℝ) (v : ℝ) (hf : ∀ i, 0 ≤ f i)
    (h : ∀ T : Finset ι, ∀ ε : ℝ, 0 < ε → ∃ U : Finset ι, T ⊆ U ∧ |v - ∑ i ∈ U, f i| ≤ ε) :
    HasSum f v := by
  apply hasSum_of_isLUB_of_nonneg v hf
  constructor
  · rintro _ ⟨T,rfl⟩
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨U,hsub,hu⟩ := h T ε hε
    apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hf i)).trans
    linarith [(abs_le.mp hu).1]
  · intro y hy
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨U,_,hu⟩ := h ∅ ε hε
    have hb : ∑ i ∈ U, f i ≤ y := hy ⟨U,rfl⟩
    linarith [(abs_le.mp hu).2]

end ZR

theorem Conjectures.Bsd.ClosureZerosRemainder : (by
  classical
  exact
    ∀ (X : ℂ → ℂ) (m : ℕ), Differentiable ℂ X →
      (∃ e : ℂ, e ≠ 0 ∧ ∀ z, X (-z) = e * X z) →
      (∀ z, X z = 0 → z.re = 0) →
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, ‖X z‖ ≤ Real.exp (C + ε * ‖z‖ ^ 2)) →
      analyticOrderNatAt X 0 = m →
      ∃ (f : ℝ → ℝ) (B : ℝ), Continuous f ∧ (∀ x, |f x| ≤ B) ∧
        ∀ n : ℕ, let s := 2 * ((n : ℝ) + 1)
                 MeasureTheory.IntegrableOn (fun x => f x * Real.exp (-s * x)) (Set.Ioi 0) ∧
                 (∫ x in Set.Ioi (0 : ℝ), f x * Real.exp (-s * x)) =
                   ((logDeriv X (s : ℂ)).re - (m : ℝ) / s) / s ^ 2) := by
  classical
  intro X m hX he hz hbound hord
  have h1 : X 1 ≠ 0 := fun h => by simpa using hz 1 h
  letI : Countable (ZR.Zero X) := ZR.countZero X hX h1
  let t : ZR.Zero X → ℝ := fun i => if i.val = 0 then 1 else i.val.im
  let k : ZR.Zero X → ℕ := fun i => if i.val = 0 then 0 else analyticOrderNatAt X i.val
  let w : ℝ → ℝ := fun s => (logDeriv X (s : ℂ)).re - (m : ℝ) / s
  have ht (i : ZR.Zero X) : t i ≠ 0 := by
    unfold t
    split
    · exact one_ne_zero
    · rename_i h
      exact fun h0 => h (Complex.ext (hz _ i.property) h0)
  have hlarge : ∀ᶠ i in Filter.cofinite, 1 ≤ (t i)^2 := by
    filter_upwards [ZR.largeZero X hX h1 hz] with i hi
    unfold t
    split
    · simp
    · exact hi
  have hw (s : ℝ) (hs : 1 < s) :
      HasSum (fun i => (k i : ℝ) * (s / (s ^ 2 + (t i)^2))) (w s) := by
    unfold w
    rw [← hord]
    apply ZR.removeZero X hX s hs
    apply ZR.fromApprox
    · intro i
      positivity
    · exact ZR.approx X hX h1 he hz hbound s hs
  obtain ⟨f,B,hf,hB,hl⟩ := ZR.lap k t w ht hlarge hw
  exact ⟨f,B,hf,hB,fun n => hl (2 * ((n : ℝ) + 1)) (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
