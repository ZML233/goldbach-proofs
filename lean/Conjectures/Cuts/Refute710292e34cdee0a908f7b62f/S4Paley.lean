import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Tilt
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.B16Twist
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Grid
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.B16Avg
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Phase
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Moment
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Geom

section
noncomputable section
open Finset MeasureTheory Filter V17 ProbabilityTheory
open scoped Classical
namespace SM4
namespace PhaseTail

variable {K : ℕ}

def weighted (K : ℕ) (P : Finset ℕ) (w : ℕ → ℝ) (x : X K) :=
  ∑ p ∈ P, (w p : ℂ) * ph K x p

theorem cts (K : ℕ) (P : Finset ℕ) (w : ℕ → ℝ) :
    Continuous (weighted K P w) := by
  unfold weighted ph e
  fun_prop

theorem re_eq (P : Finset ℕ) (w : ℕ → ℝ) (x : X K) :
    (weighted K P w x).re = ∑ p ∈ P, w p * (ph K x p).re := by
  simp [weighted, Complex.re_sum]

def subtotal (K : ℕ) (P : Finset ℕ) (w : ℕ → ℝ) (x : ↥(Narrow.idx K P) → ℝ) :=
  ∑ i, (w i.val.val : ℂ) * e (2 * Real.pi * x i)

theorem sub_cts (K : ℕ) (P : Finset ℕ) (w : ℕ → ℝ) :
    Continuous (subtotal K P w) := by
  unfold subtotal e
  fun_prop

theorem subtotal_eq {P : Finset ℕ} (hP : ∀ p ∈ P, p ≤ K) (w : ℕ → ℝ) (x : X K) :
    subtotal K P w (fun i => x i.val) = weighted K P w x := by
  unfold subtotal
  rw [Finset.sum_coe_sort (Narrow.idx K P) (fun i => (w i.val : ℂ) * e (2 * Real.pi * x i))]
  unfold Narrow.idx
  rw [Finset.sum_image]
  · refine sum_congr rfl fun p hp => ?_
    rw [Am16Twist.idx_val (hP p hp)]
    rfl
  · intro n hn j hj he
    simpa only [Am16Twist.idx_val (hP n hn), Am16Twist.idx_val (hP j hj)] using congrArg Fin.val he

theorem indep {P Q : Finset ℕ} (hP : ∀ p ∈ P, p ≤ K) (hQ : ∀ p ∈ Q, p ≤ K)
    (hd : Disjoint P Q) (w : ℕ → ℝ) :
    IndepFun (weighted K P w) (weighted K Q w) (μ K) := by
  have := Narrow.uni_prob
  have di : Disjoint (Narrow.idx K P) (Narrow.idx K Q) := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hi
    obtain ⟨j, hj, he⟩ := mem_image.mp hj
    have he' : j = n := by
      simpa only [Am16Twist.idx_val (hP n hn), Am16Twist.idx_val (hQ j hj)] using congrArg Fin.val he
    exact Finset.disjoint_left.mp hd hn (he' ▸ hj)
  have hh : iIndepFun (fun (i : Fin (K+1)) (x : X K) => x i) (μ K) := by
    rw [Narrow.cube]
    exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have h1 := (hh.indepFun_finset _ _ di (fun i => measurable_pi_apply i)).comp
    (sub_cts K P w).measurable (sub_cts K Q w).measurable
  simpa only [Function.comp_def, subtotal_eq hP, subtotal_eq hQ] using h1

theorem norm_moments (P : Finset ℕ) (w : ℕ → ℝ) (hP : ∀ p ∈ P, p ≤ K) :
    (∫ x, ‖weighted K P w x‖^2 ∂μ K) = ∑ p ∈ P, (w p)^2 ∧
    (∫ x, ‖weighted K P w x‖^4 ∂μ K) ≤ 2 * (∑ p ∈ P, (w p)^2)^2 := by
  induction P using Finset.induction_on with
  | empty => simp [weighted]
  | @insert p P hp ih =>
    have hs : ∀ n ∈ ({p} : Finset ℕ), n ≤ K := by
      simpa using hP p (mem_insert_self _ _)
    have ht : ∀ n ∈ P, n ≤ K := fun n hn => hP n (mem_insert_of_mem hn)
    have hi := indep hs ht (Finset.disjoint_singleton_left.mpr hp) w
    have hv : ∀ x, ‖weighted K {p} w x‖^2 = (w p)^2 := by
      intro x
      simp [weighted, ph, e, Complex.norm_exp, Real.norm_eq_abs]
    have hm : ∀ m : ℕ, m ≠ 0 → (∫ x, weighted K {p} w x ^ m ∂μ K) = 0 := by
      intro m hm
      simp only [weighted, sum_singleton, mul_pow, integral_const_mul]
      have hz := Narrow.coordinate_zero (K := K) (Fin.ofNat (K+1) p) 1 0 m hm
      simp only [Narrow.term, zero_mul, sub_zero, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, div_one] at hz
      unfold ph
      rw [hz, mul_zero]
    have hadd : ∀ x, weighted K (insert p P) w x = weighted K {p} w x + weighted K P w x := by
      intro x
      simp only [weighted, sum_insert hp, sum_singleton]
    obtain ⟨h2,h4⟩ := Narrow.increment (cts K {p} w) (cts K P w) hi hv hm
    obtain ⟨i2,i4⟩ := ih ht
    simp_rw [hadd, h2, h4, i2, sum_insert hp]
    exact ⟨True.intro, by nlinarith [sq_nonneg ((w p)^2)]⟩

def turn (K : ℕ) := Am16Twist.rotate (K := K) (range (K+1)) (fun _ => 1/4)

theorem turn_mp (K : ℕ) : MeasurePreserving (turn K) (μ K) (μ K) :=
  Am16Twist.rotate_mp _ _

theorem turn_ph (x : X K) (p : ℕ) : ph K (turn K x) p = Complex.I * ph K x p := by
  let i := Fin.ofNat (K+1) p
  have hi : i.val ∈ range (K+1) := mem_range.mpr i.isLt
  change e (2 * Real.pi * (turn K x i)) = Complex.I * e (2 * Real.pi * x i)
  have hf : e (2 * Real.pi * Int.fract (1/4 + x i)) = e (2 * Real.pi * (1/4 + x i)) := by
    simpa only [sub_zero] using Am16Twist.e_fract_sub (1/4 + x i) 0
  rw [turn, Am16Twist.rotate, ite_eq_left hi, hf]
  unfold e
  rw [show Complex.I * ((2 * Real.pi * (1/4 + x i) : ℝ) : ℂ) =
    Real.pi / 2 * Complex.I + Complex.I * ((2 * Real.pi * x i : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_div_two_mul_I]

theorem turn_sum (P : Finset ℕ) (w : ℕ → ℝ) (x : X K) :
    weighted K P w (turn K x) = Complex.I * weighted K P w x := by
  unfold weighted
  rw [Finset.mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [turn_ph, mul_left_comm]

theorem turn_twice (P : Finset ℕ) (w : ℕ → ℝ) (x : X K) :
    weighted K P w (turn K (turn K x)) = -weighted K P w x := by
  rw [turn_sum, turn_sum, ← mul_assoc, Complex.I_mul_I, neg_one_mul]

theorem turn_integral {f : X K → ℝ} (hf : Continuous f) :
    (∫ x, f (turn K x) ∂μ K) = ∫ x, f x ∂μ K := by
  rw [← integral_map (turn_mp K).aemeasurable hf.aestronglyMeasurable, (turn_mp K).map_eq]

theorem symmetric (P : Finset ℕ) (w : ℕ → ℝ) (b : ℝ) :
    (μ K).real {x | -(weighted K P w x).re ≤ b} =
    (μ K).real {x | (weighted K P w x).re ≤ b} := by
  let E : Set (X K) := {x | (weighted K P w x).re ≤ b}
  have hE : MeasurableSet E := measurableSet_le (Complex.continuous_re.comp (cts K P w)).measurable measurable_const
  have heq : {x | -(weighted K P w x).re ≤ b} = (turn K ∘ turn K) ⁻¹' E := by
    ext x
    simp only [E, Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply, turn_twice, Complex.neg_re]
  rw [heq]
  exact ((turn_mp K).comp (turn_mp K)).measureReal_preimage hE.nullMeasurableSet

theorem real_moments (P : Finset ℕ) (w : ℕ → ℝ) (hP : ∀ p ∈ P, p ≤ K) :
    (∫ x, (weighted K P w x).re ∂μ K) = 0 ∧
    (∫ x, (weighted K P w x).re^2 ∂μ K) = (∑ p ∈ P, (w p)^2) / 2 ∧
    (∫ x, (weighted K P w x).re^4 ∂μ K) ≤ 2 * (∑ p ∈ P, (w p)^2)^2 := by
  have hc := cts K P w
  have hr : Continuous (fun x => (weighted K P w x).re) := Complex.continuous_re.comp hc
  have him : Continuous (fun x => (weighted K P w x).im) := Complex.continuous_im.comp hc
  obtain ⟨h2,h4⟩ := norm_moments P w hP
  refine ⟨?_, ?_, ?_⟩
  · have h := turn_integral (f := fun x => (weighted K P w x).re) hr
    have g := turn_integral (f := fun x => (weighted K P w x).im) him
    simp only [turn_sum, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, zero_add, integral_neg] at h g
    linarith
  · have h := turn_integral (f := fun x => (weighted K P w x).re^2) (hr.pow 2)
    simp only [turn_sum, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, neg_sq] at h
    have hsq (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    simp_rw [hsq] at h2
    have hir : Integrable (fun x => (weighted K P w x).re^2) (μ K) := Narrow.ci (hr.pow 2)
    have hii : Integrable (fun x => (weighted K P w x).im^2) (μ K) := Narrow.ci (him.pow 2)
    rw [integral_add hir hii] at h2
    linarith
  · refine le_trans (integral_mono (Narrow.ci (hr.pow 4)) (Narrow.ci (hc.norm.pow 4)) ?_) h4
    intro x
    change (weighted K P w x).re ^ 4 ≤ ‖weighted K P w x‖ ^ 4
    simpa only [Even.pow_abs (show Even 4 by decide)] using
      pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (weighted K P w x)) 4

theorem majorant {V : ℝ} (hV : 0 < V) (Y : X K → ℝ) (x : X K) :
    8*V*(Y x)^2 ≤ (Y x)^4 + V^2/2 +
      {y | Y y ≤ -Real.sqrt V / 4}.indicator (fun _ => 16*V^2) x +
      {y | -Y y ≤ -Real.sqrt V / 4}.indicator (fun _ => 16*V^2) x := by
  have hmain : 8*V*(Y x)^2 ≤ (Y x)^4 + V^2/2 + 16*V^2 := by
    nlinarith only [sq_nonneg ((Y x)^2 - 4*V), sq_nonneg V]
  simp only [Set.indicator, Set.mem_ofPred_eq]
  split_ifs with h1 h2
  · linarith only [hmain, sq_nonneg V]
  · linarith only [hmain]
  · linarith only [hmain]
  · have hlo : 0 ≤ Y x + Real.sqrt V / 4 := by linarith
    have hhi : 0 ≤ Real.sqrt V / 4 - Y x := by linarith
    have hs : (Y x)^2 ≤ V/16 := by
      nlinarith only [mul_nonneg hlo hhi, Real.sq_sqrt hV.le]
    nlinarith only [mul_le_mul_of_nonneg_left hs hV.le, sq_nonneg ((Y x)^2)]

end PhaseTail

theorem ph_re_moments {K : ℕ} (P : Finset ℕ) (w : ℕ → ℝ)
    (hP : ∀ p ∈ P, p ≤ K) :
    (∫ x, (∑ p ∈ P, w p * (ph K x p).re) ∂μ K) = 0 ∧
    (∫ x, (∑ p ∈ P, w p * (ph K x p).re)^2 ∂μ K) = (∑ p ∈ P, (w p)^2) / 2 ∧
    (∫ x, (∑ p ∈ P, w p * (ph K x p).re)^4 ∂μ K) ≤ 2 * (∑ p ∈ P, (w p)^2)^2 := by
  simpa only [PhaseTail.re_eq] using PhaseTail.real_moments P w hP

open PhaseTail in
theorem ph_re_lower_tail {K : ℕ} (P : Finset ℕ) (w : ℕ → ℝ)
    (hP : ∀ p ∈ P, p ≤ K) (hV : 0 < ∑ p ∈ P, (w p)^2) :
    1 / 50 ≤ (μ K).real {x | (∑ p ∈ P, w p * (ph K x p).re) ≤
      -Real.sqrt (∑ p ∈ P, (w p)^2) / 4} := by
  let V := ∑ p ∈ P, (w p)^2
  let Y := fun x => (weighted K P w x).re
  let L : Set (X K) := {x | Y x ≤ -Real.sqrt V / 4}
  let R : Set (X K) := {x | -Y x ≤ -Real.sqrt V / 4}
  have hc : Continuous Y := (Complex.continuous_re.comp (cts K P w))
  have hL : MeasurableSet L := measurableSet_le hc.measurable measurable_const
  have hR : MeasurableSet R := measurableSet_le hc.neg.measurable measurable_const
  have he : (μ K).real R = (μ K).real L := symmetric P w _
  have h2 : (∫ x, (Y x)^2 ∂μ K) = V / 2 := (real_moments P w hP).2.1
  have h4 : (∫ x, (Y x)^4 ∂μ K) ≤ 2 * V^2 := (real_moments P w hP).2.2
  have hi4 : Integrable (fun x => (Y x)^4) (μ K) := Narrow.ci (hc.pow 4)
  have hI : Integrable (fun x => (Y x)^4 + V^2/2) (μ K) := Narrow.ci (by fun_prop)
  have hIL := (integrable_const (μ := μ K) (16*V^2)).indicator hL
  have hIR := (integrable_const (μ := μ K) (16*V^2)).indicator hR
  have hsum : Integrable (fun x => (Y x)^4 + V^2/2 +
      L.indicator (fun _ => 16*V^2) x) (μ K) := hI.add hIL
  have h := integral_mono (μ := μ K)
    (f := fun x => 8*V*(Y x)^2)
    (g := fun x => (Y x)^4 + V^2/2 + L.indicator (fun _ => 16*V^2) x +
      R.indicator (fun _ => 16*V^2) x)
    (Narrow.ci (by fun_prop)) ((hI.add hIL).add hIR) (majorant hV Y)
  rw [integral_const_mul, h2, integral_add hsum hIR, integral_add hI hIL,
    integral_add hi4 (integrable_const _), integral_const,
    integral_indicator_const _ hL, integral_indicator_const _ hR, he] at h
  simp only [smul_eq_mul, probReal_univ, one_mul] at h
  simp_rw [← re_eq P w]
  change 1 / 50 ≤ (μ K).real L
  have hpos : 0 < V^2 := pow_pos hV 2
  apply le_of_mul_le_mul_right _ hpos
  linarith only [h, h4, hpos]

end SM4
end
end

section
noncomputable section
open V17 Finset MeasureTheory Filter
open scoped Classical
namespace SM4

theorem eventually_fine : ∀ᶠ K : ℕ in atTop, ∃ m : ℕ, Fine K m := by
  filter_upwards [eventually_big_grid] with K hK
  obtain ⟨m, hm, hlo, hhi, hmass⟩ := hK
  refine ⟨m, hm, hlo, hhi, fun i hi => ?_⟩
  simpa only [mass, bucket, knot, Nat.cast_add, Nat.cast_one] using hmass i hi

variable {K m l : ℕ}

private lemma sample_bucket_disjoint (K m : ℕ) :
    Set.PairwiseDisjoint (↑(range m) : Set ℕ) (bucket K m) := by
  have aux (i j : ℕ) (hij : i < j) : Disjoint (bucket K m i) (bucket K m j) := by
    apply Finset.disjoint_left.mpr
    intro p hi hj
    have hle : knot m (i+1) ≤ knot m j :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)
    exact (not_lt_of_ge (hle.trans (mem_filter.mp hj).2.1)) (mem_filter.mp hi).2.2
  intro i _ j _ hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact aux i j hlt
  · exact (aux j i hgt).symm

private lemma sample_bucket_bound (hK : 2 ≤ K) (hf : Fine K m) (x : X K)
    (i : ℕ) (hi : i ∈ range m) :
    ‖meanPre K m i x‖^2 ≤ 4*h K *
      ∑ p ∈ bucket K m i, ‖pre K x (1-y K p)‖^2 / (p:ℝ) := by
  have hh : 0 < h K := Real.log_pos (by exact_mod_cast (show 1 < K from hK))
  have hlo := hf.2.2.2 i hi
  have hm : 0 < mass K m i := lt_of_lt_of_le (by positivity) hlo
  have hmul : 1 ≤ 4*h K * mass K m i := by
    have := (div_le_iff₀ hh).mp hlo
    linarith
  let z := fun p : ℕ => pre K x (1-y K p)
  let E := ∑ p ∈ bucket K m i, ‖z p‖^2 / (p:ℝ)
  have hcs : ‖∑ p ∈ bucket K m i, z p / (p:ℂ)‖^2 ≤ mass K m i * E := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    unfold mass E
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun p _ => by positivity)
      (fun p _ => by positivity) ?_
    intro p _
    rw [norm_div, Complex.norm_natCast, div_pow]
    exact le_of_eq (by ring)
  rw [meanPre, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm, div_pow,
    div_le_iff₀ (by positivity : 0 < mass K m i ^ 2)]
  refine hcs.trans ?_
  have hE : 0 ≤ E := sum_nonneg fun p _ => by positivity
  calc
    mass K m i * E ≤ mass K m i * E * (4*h K * mass K m i) :=
      le_mul_of_one_le_right (by positivity) hmul
    _ = 4*h K * E * mass K m i ^ 2 := by ring

theorem meanPre_energy (hK : 2 ≤ K) (hf : Fine K m) (x : X K) :
    ∑ i ∈ range m, ‖meanPre K m i x‖^2 ≤ 400*(m:ℝ)*(S K x)^2 := by
  have hh : 0 < h K := Real.log_pos (by exact_mod_cast (show 1 < K from hK))
  have hs : (range m).biUnion (bucket K m) ⊆ big K := by
    intro p hp
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hi).1
  have hv : 0 ≤ varS K x := sum_nonneg fun p _ => by positivity
  rw [S, Real.sq_sqrt hv]
  refine (sum_le_sum (sample_bucket_bound hK hf x)).trans ?_
  rw [← mul_sum, ← sum_biUnion (sample_bucket_disjoint K m)]
  have hc : 4*h K ≤ 400*(m:ℝ) := by linarith [hf.2.1]
  refine mul_le_mul hc ?_ (sum_nonneg fun p _ => by positivity) (by positivity)
  exact sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => by positivity)

private lemma sample_phase_eq (a : ℝ) (m i : ℕ) (k : ℤ) (w : ℂ) :
    Complex.exp (-((a:ℂ) + Complex.I * (tau k:ℂ)) * (knot m i:ℂ)) * w =
    (Complex.exp (-(a:ℂ) * (knot m i:ℂ)) * w) *
      e (((-(i:ℤ)):ℝ) * (2*Real.pi*k/m)) := by
  have he : -((a:ℂ) + Complex.I * (tau k:ℂ)) * (knot m i:ℂ) =
      -(a:ℂ) * (knot m i:ℂ) + Complex.I *
        ((((-(i:ℤ)):ℝ) * (2*Real.pi*k/m) : ℝ):ℂ) := by
    unfold knot tau
    push_cast
    ring
  rw [he, Complex.exp_add, e]
  ring

theorem sample_grid_energy (hK : 2 ≤ K) (hf : Fine K m) (x : X K)
    (a : ℝ) (ha : 0 ≤ a) :
    ∑ k ∈ grid m, ‖sample K m x ((a:ℂ) + Complex.I * (tau k:ℂ))‖^2 ≤
      25*(S K x)^2 := by
  let f := fun i : ℕ => -(i:ℤ)
  let v := fun i : ℕ => Complex.exp (-(a:ℂ) * (knot m i:ℂ)) * meanPre K m i x
  have hdiff : ∀ i ∈ range m, ∀ j ∈ range m, |f i - f j| < (m:ℤ) := by
    simp only [mem_range, f, abs_lt]
    omega
  have hinj : Set.InjOn f (range m) := by
    intro i _ j _ heq
    unfold f at heq
    omega
  have hv : ∑ i ∈ range m, ‖v i‖^2 ≤ 400*(m:ℝ)*(S K x)^2 := by
    refine le_trans (sum_le_sum ?_) (meanPre_energy hK hf x)
    intro i _
    apply pow_le_pow_left₀ (norm_nonneg _)
    unfold v
    rw [norm_mul, Complex.norm_exp]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Real.exp_le_one_iff]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (by unfold knot; positivity)
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hf.1)
  simp only [sample, sample_phase_eq, norm_div, norm_mul, Complex.norm_ofNat,
    Complex.norm_natCast, div_pow, ← sum_div]
  have he := A16.grid_energy (range m) m f hdiff hinj v
  simp only [f, v, Int.cast_neg] at he
  rw [he, div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hv hm.le).trans (le_of_eq (by ring))

theorem sample_bessel (hK : 2 ≤ K) (hf : Fine K m) (hl : 0 < l)
    (hm : 2*N l+1 ≤ m) (x : X K) :
    ∑ k ∈ modes l, ‖sample K m x (zetaPt l k)‖^2 ≤ 100*(S K x)^2 := by
  have hs : modes l ⊆ grid m := by
    intro k hk
    rw [modes, mem_Icc] at hk
    rw [grid, mem_Ico]
    omega
  have ha : 0 < A l := by unfold A; positivity
  unfold zetaPt
  refine (sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => sq_nonneg _)).trans ?_
  exact (sample_grid_energy hK hf x (A l) ha.le).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

theorem sample_real_le (hK : 2 ≤ K) (hf : Fine K m) (x : X K)
    (a : ℝ) (ha : 1 ≤ a) :
    ‖sample K m x (a:ℂ)‖ ≤ 10*S K x := by
  have hz : (0:ℤ) ∈ grid m := by
    have := hf.1
    rw [grid, mem_Ico]
    omega
  have hb := (single_le_sum (f := fun k : ℤ =>
    ‖sample K m x ((a:ℂ) + Complex.I * (tau k:ℂ))‖^2)
    (fun k _ => sq_nonneg _) hz).trans (sample_grid_energy hK hf x a (by linarith))
  simp only [tau, Int.cast_zero, mul_zero, Complex.ofReal_zero, add_zero] at hb
  have hs : 0 ≤ S K x := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (S K x)]

end SM4
end
end

section
noncomputable section
open MeasureTheory Filter Finset V17
open scoped Classical ComplexConjugate
namespace SM4

private lemma dist_fac_pair (K p : ℕ) (s t : ℂ) :
    (fac K p s * conj (fac K p t)).re =
      (Complex.exp (-(s + conj t) * (y K p : ℂ))).re / (p : ℝ) := by
  rw [fac, fac, map_div₀, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    map_neg, Complex.conj_ofReal, div_mul_div_comm, ← Complex.exp_add,
    ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (Nat.cast_nonneg p),
    Complex.div_ofReal_re, neg_add, add_mul]

private lemma dist_fac_square (K p : ℕ) (s : ℂ) :
    Complex.normSq (fac K p s) =
      (Complex.exp (-(s + conj s) * (y K p : ℂ))).re / (p : ℝ) := by
  rw [← dist_fac_pair, Complex.mul_conj, Complex.ofReal_re]

private def dist_sum (K : ℕ) (w : ℂ) : ℝ :=
  ∑ p ∈ Nat.primesLE K, (Complex.exp (-w * (y K p : ℂ))).re / (p : ℝ)

private lemma distSq_expand (K : ℕ) (z : ℂ) :
    distSq K z = dist_sum K (z + conj z) + dist_sum K 2 - 2 * dist_sum K (z + 1) := by
  unfold distSq dist_sum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.sq_norm, Complex.normSq_sub, dist_fac_square, dist_fac_square,
    dist_fac_pair, map_one, one_add_one_eq_two]

theorem distEst_of_zetaEst (hZ : ZetaEst) : DistEst := by
  obtain ⟨C, hC, c, hc, hZ⟩ := hZ
  refine ⟨4 * C, c / 2, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with K hK
  intro z hz hzK
  have hzn : 1 ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have hr : 2 * ‖z‖ ≤ c * h K := by linarith
  have ha : 2 ≤ (z + conj z).re := by rw [Complex.add_re, Complex.conj_re]; linarith
  have hb : 2 ≤ (z + 1).re := by rw [Complex.add_re, Complex.one_re]; linarith
  have han : ‖z + conj z‖ ≤ c * h K := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_conj]
    linarith
  have hbn : ‖z + 1‖ ≤ 1 + ‖z‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, add_comm]
  have htwo : 2 ≤ (2 : ℂ).re := by norm_num
  have htwoN : ‖(2 : ℂ)‖ ≤ c * h K := by
    rw [Complex.norm_ofNat]
    linarith
  have hbound (w : ℂ) (hw : 2 ≤ w.re) (hwn : ‖w‖ ≤ c * h K) :
      |dist_sum K w - (Real.log (h K) - Real.log ‖w‖)| ≤ C :=
    hZ K hK w hw hwn
  have hup (w : ℂ) (hw : 2 ≤ w.re) (hwn : ‖w‖ ≤ c * h K) :
      dist_sum K w ≤ Real.log (h K) + C := by
    have hlog := Real.log_nonneg (show 1 ≤ ‖w‖ by linarith [Complex.re_le_norm w])
    linarith [(abs_le.mp (hbound w hw hwn)).2]
  have hlo := (abs_le.mp (hbound (z + 1) hb (by linarith))).1
  have hlog := Real.log_le_log (show 0 < ‖z + 1‖ by linarith [Complex.re_le_norm (z + 1)]) hbn
  rw [distSq_expand]
  linarith only [hup _ ha han, hup _ htwo htwoN, hlo, hlog]

theorem integral_D_div_prodL_le_of_distEst (hd : DistEst) (hp : ProductEst) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ K in atTop, ∀ z : ℂ,
      1 ≤ z.re → ‖z‖ ≤ 1000 * Real.log (h K) →
      (∫ x, ‖D K x / prodL K x z‖ ∂μ K) ≤ C * (1 + ‖z‖) := by
  obtain ⟨B, c, hB, hc, hd⟩ := hd
  obtain ⟨A, hA, hp⟩ := hp
  refine ⟨A * Real.exp (B / 4), by positivity, ?_⟩
  have ht := h_tendsto.eventually (Real.isLittleO_log_id_atTop.bound
    (show 0 < c / 1000 by positivity))
  filter_upwards [hd, hp, ht, h_tendsto.eventually_ge_atTop 1] with K hdK hpK htK hK
  intro z hz hzK
  change ‖Real.log (h K)‖ ≤ c / 1000 * ‖h K‖ at htK
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hK),
    abs_of_nonneg (zero_le_one.trans hK)] at htK
  have hdZ := hdK z hz (by linarith)
  have hl := Real.log_nonneg (show 1 ≤ 1 + ‖z‖ by linarith [norm_nonneg z])
  refine ((hpK.2 z hz).2).trans ?_
  rw [mul_assoc, ← Real.exp_log (show 0 < 1 + ‖z‖ by positivity), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hdZ, hl])) hA.le

end SM4
end
end
