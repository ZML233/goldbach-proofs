import Mathlib

namespace BsdClosureZeroNe

open Filter Topology
open scoped ComplexOrder

private abbrev Ray : Type := Set.Ioi (1 : ℝ)

private noncomputable def term (c : ℂ) (q : ℝ) : Ray → ℂ :=
  fun x => c * ((q ^ (-(x : ℝ)) : ℝ) : ℂ)

private def gens : Set (Ray → ℂ) :=
  {f : Ray → ℂ | ∃ (c : ℂ) (q : ℝ), 0 ≤ c.re ∧ c.im = 0 ∧ 1 ≤ q ∧ term c q = f}

private noncomputable def cone : AddSubmonoid (Ray → ℂ) :=
  AddSubmonoid.topologicalClosure (AddSubmonoid.closure gens)

private lemma cone_closed : IsClosed (cone : Set (Ray → ℂ)) :=
  AddSubmonoid.isClosed_topologicalClosure _

private lemma term_mem {c : ℂ} {q : ℝ} (hc1 : 0 ≤ c.re) (hc2 : c.im = 0) (hq : 1 ≤ q) :
    term c q ∈ cone :=
  AddSubmonoid.le_topologicalClosure _ (AddSubmonoid.subset_closure ⟨c, q, hc1, hc2, hq, rfl⟩)

private lemma cone_zero : (0 : Ray → ℂ) ∈ cone := by
  have h : term 0 1 = 0 := by ext x; simp [term]
  rw [← h]
  exact term_mem (by simp) (by simp) (by norm_num)

private lemma cone_add {f g : Ray → ℂ} (hf : f ∈ cone) (hg : g ∈ cone) : f + g ∈ cone := by
  simpa using ((⟨f, hf⟩ : cone) + (⟨g, hg⟩ : cone)).2

private lemma cone_induction (P : (Ray → ℂ) → Prop)
    (hclosed : IsClosed {f : Ray → ℂ | P f})
    (h0 : P 0)
    (hadd : ∀ f g, P f → P g → P (f + g))
    (hterm : ∀ (c : ℂ) (q : ℝ), 0 ≤ c.re → c.im = 0 → 1 ≤ q → P (term c q))
    {f : Ray → ℂ} (hf : f ∈ cone) : P f := by
  have hle : (AddSubmonoid.closure gens : Set (Ray → ℂ)) ⊆ {g | P g} := by
    intro g (hg : g ∈ AddSubmonoid.closure gens)
    refine AddSubmonoid.closure_induction (motive := fun x _ => P x) ?_ h0 ?_ hg
    · rintro _ ⟨c, q, hc1, hc2, hq, rfl⟩
      exact hterm c q hc1 hc2 hq
    · intro x y _ _ hx hy
      exact hadd x y hx hy
  exact closure_minimal hle hclosed hf

private lemma cone_nonneg_re_im {f : Ray → ℂ} (hf : f ∈ cone) (x : Ray) :
    0 ≤ (f x).re ∧ (f x).im = 0 := by
  refine cone_induction (fun g => 0 ≤ (g x).re ∧ (g x).im = 0) ?_ ?_ ?_ ?_ hf
  · exact (isClosed_le continuous_const (Complex.continuous_re.comp (continuous_apply x))).inter
      (isClosed_eq (Complex.continuous_im.comp (continuous_apply x)) continuous_const)
  · simp
  · intro g₁ g₂ hg₁ hg₂
    exact ⟨by simp [add_nonneg hg₁.1 hg₂.1], by simp [hg₁.2, hg₂.2]⟩
  · intro c q hc1 hc2 hq
    have hq0 : 0 ≤ q := by linarith
    have hrpow : 0 ≤ q ^ (-(x : ℝ)) := Real.rpow_nonneg hq0 _
    simp only [term, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
               Complex.mul_im, hc2, zero_mul, add_zero]
    exact ⟨mul_nonneg hc1 hrpow, trivial⟩

private lemma cone_nonneg {f : Ray → ℂ} (hf : f ∈ cone) (x : Ray) :
    (0 : ℂ) ≤ f x := by
  have h := cone_nonneg_re_im hf x
  rw [Complex.le_def]
  exact ⟨by simpa using h.1, by simpa using h.2.symm⟩

private lemma cone_smul {r : ℝ} (hr : 0 ≤ r) {f : Ray → ℂ} (hf : f ∈ cone) :
    (r • f) ∈ cone := by
  refine cone_induction (fun g => (r • g) ∈ cone) ?_ ?_ ?_ ?_ hf
  · have hcont : Continuous (fun g : Ray → ℂ => r • g) := by
      refine continuous_pi (fun x => ?_)
      have h1 : (fun g : Ray → ℂ => (r • g) x) = (fun g : Ray → ℂ => (r : ℂ) * g x) := by
        ext g
        simp only [Pi.smul_apply, Complex.real_smul]
      rw [h1]
      exact continuous_const.mul (continuous_apply x)
    exact cone_closed.preimage hcont
  · rw [smul_zero]; exact cone_zero
  · intro g₁ g₂ hg₁ hg₂
    rw [smul_add]; exact cone_add hg₁ hg₂
  · intro c q hc1 hc2 hq
    have heq : r • term c q = term ((r : ℂ) * c) q := by
      ext x
      simp [term, Complex.real_smul, mul_assoc]
    rw [heq]
    apply term_mem
    · simp [hc2, mul_nonneg hr hc1]
    · simp [hc2]
    · exact hq

private def shift (h : ℝ) (hh : 0 ≤ h) (x : Ray) : Ray :=
  ⟨(x : ℝ) + h, by
    have hx : (1 : ℝ) < (x : ℝ) := x.2
    simp only [Set.mem_Ioi]
    linarith⟩

private lemma cone_diff {h : ℝ} (hh : 0 ≤ h) {f : Ray → ℂ} (hf : f ∈ cone) :
    (fun x : Ray => f x - f (shift h hh x)) ∈ cone := by
  refine cone_induction (fun g => (fun x : Ray => g x - g (shift h hh x)) ∈ cone) ?_ ?_ ?_ ?_ hf
  · have hcont : Continuous (fun g : Ray → ℂ => fun x : Ray => g x - g (shift h hh x)) :=
      continuous_pi (fun x => (continuous_apply x).sub (continuous_apply (shift h hh x)))
    exact cone_closed.preimage hcont
  · have hz : (fun x : Ray => (0 : Ray → ℂ) x - (0 : Ray → ℂ) (shift h hh x)) = 0 := by
      ext x; simp
    rw [hz]
    exact cone_zero
  · intro g₁ g₂ hg₁ hg₂
    have heq : (fun x : Ray => (g₁ + g₂) x - (g₁ + g₂) (shift h hh x)) =
        (fun x : Ray => g₁ x - g₁ (shift h hh x)) + (fun x : Ray => g₂ x - g₂ (shift h hh x)) := by
      ext x
      simp only [Pi.add_apply]
      ring
    rw [heq]
    exact cone_add hg₁ hg₂
  · intro c q hc1 hc2 hq
    have hq_pos : 0 < q := by linarith
    have hrpow_le : q ^ (-h) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq (by linarith)
    have h1_nonneg : 0 ≤ 1 - q ^ (-h) := by linarith
    have heq : (fun x : Ray => term c q x - term c q (shift h hh x)) =
        term (c * ((1 - q ^ (-h) : ℝ) : ℂ)) q := by
      ext x
      simp only [term, shift]
      have hadd_exp : -((x : ℝ) + h) = -(x : ℝ) + (-h) := by ring
      rw [hadd_exp, Real.rpow_add hq_pos]
      push_cast
      ring
    rw [heq]
    apply term_mem
    · simp [hc2, mul_nonneg hc1 h1_nonneg]
    · simp [hc2]
    · exact hq

private lemma cone_neg_deriv {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hmem : (fun x : Ray => G x) ∈ cone) :
    (fun x : Ray => - deriv G x) ∈ cone := by
  let step : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hstep_pos : ∀ n : ℕ, 0 < step n := fun n => by positivity
  have hstep_nonneg : ∀ n : ℕ, 0 ≤ step n := fun n => le_of_lt (hstep_pos n)
  have hstep_inv_nonneg : ∀ n : ℕ, 0 ≤ (step n)⁻¹ := fun n => inv_nonneg.mpr (hstep_nonneg n)
  let seq : ℕ → Ray → ℂ :=
    fun n => (step n)⁻¹ • (fun x : Ray => G x - G (shift (step n) (hstep_nonneg n) x))
  have hseq_mem : ∀ n : ℕ, seq n ∈ cone := fun n =>
    cone_smul (hstep_inv_nonneg n) (cone_diff (hstep_nonneg n) hmem)
  have htend_step : Tendsto step atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within step
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall (fun n => hstep_pos n))
  have htend : Tendsto seq atTop (𝓝 (fun x : Ray => - deriv G x)) := by
    rw [tendsto_pi_nhds]
    intro x
    have hslope := ((hG (x : ℂ)).hasDerivAt.comp_ofReal.tendsto_slope_zero_right.neg).comp htend_step
    refine hslope.congr (fun n => ?_)
    dsimp [seq, Function.comp, shift]
    ring
  exact cone_closed.mem_of_tendsto htend (Eventually.of_forall hseq_mem)

private lemma differentiable_iteratedDeriv_all {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    ∀ n : ℕ, Differentiable ℂ (iteratedDeriv n F) := by
  intro n
  have hc : ContDiff ℂ ((n + 1 : ℕ)) F := hF.contDiff
  exact hc.differentiable_iteratedDeriv n (by norm_cast; omega)

private lemma cone_alternating {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hmem : (fun x : Ray => F x) ∈ cone) :
    ∀ n : ℕ, (fun x : Ray => (-1 : ℂ) ^ n * iteratedDeriv n F x) ∈ cone := by
  intro n
  induction n with
  | zero =>
    simpa [iteratedDeriv_zero] using hmem
  | succ n ih =>
    let G : ℂ → ℂ := fun z => (-1 : ℂ) ^ n * iteratedDeriv n F z
    have hG_diff : Differentiable ℂ G :=
      (differentiable_iteratedDeriv_all hF n).const_mul ((-1 : ℂ) ^ n)
    have hneg : (fun x : Ray => - deriv G x) ∈ cone := cone_neg_deriv hG_diff ih
    convert hneg using 1
    ext x
    have hderivG : deriv G (x : ℂ) = (-1 : ℂ) ^ n * deriv (iteratedDeriv n F) (x : ℂ) := by
      simpa [G] using deriv_const_mul ((-1 : ℂ) ^ n) (differentiable_iteratedDeriv_all hF n (x : ℂ))
    rw [iteratedDeriv_succ, hderivG, pow_succ']
    ring

end BsdClosureZeroNe

theorem Conjectures.Bsd.ClosureZeroNe : (by classical exact let Ray : Type := Set.Ioi (1 : ℝ); let C : AddSubmonoid (Ray → ℂ) := AddSubmonoid.topologicalClosure (AddSubmonoid.closure {f : Ray → ℂ | ∃ (c : ℂ) (q : ℝ), 0 ≤ c.re ∧ c.im = 0 ∧ 1 ≤ q ∧ (fun x : Ray => c * ((q ^ (-(x : ℝ)) : ℝ) : ℂ)) = f}); ∀ (F : ℂ → ℂ), (fun x : Ray => F x) ∈ C → Differentiable ℂ F → F 2 ≠ 0 → F 0 ≠ 0) := by
  open scoped ComplexOrder in
  dsimp only
  intro F hmem hF hF2
  let two : BsdClosureZeroNe.Ray := ⟨2, by norm_num⟩
  have hmem' : (fun x : BsdClosureZeroNe.Ray => F x) ∈ BsdClosureZeroNe.cone := hmem
  have halt : ∀ n : ℕ, (0 : ℂ) ≤ (-1 : ℂ) ^ n * iteratedDeriv n F (2 : ℂ) := by
    intro n
    simpa [two] using BsdClosureZeroNe.cone_nonneg (BsdClosureZeroNe.cone_alternating hF hmem' n) two
  have hF2_nonneg : (0 : ℂ) ≤ F 2 := by
    simpa [two] using BsdClosureZeroNe.cone_nonneg hmem' two
  have hF2_pos : (0 : ℂ) < F 2 := lt_of_le_of_ne hF2_nonneg (Ne.symm hF2)
  have h02 : (0 : ℂ) ≤ (2 : ℂ) := by
    rw [Complex.le_def]
    norm_num
  have hle : F 2 ≤ F 0 :=
    hF.apply_le_of_iteratedDeriv_alternating (fun n _ => halt n) h02
  exact ne_of_gt (lt_of_lt_of_le hF2_pos hle)
