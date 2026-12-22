import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A100Affine
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A119PrimeTwist

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- AffineElliott.Carrier
/-! # An exact, slowly varying change to the real sign action -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ArrayChowla (Signal signalAt)
open ArrayChowla.Ladder (Spot arrays)
open ArrayChowla.Projection (Dilates read)

variable {X : ℕ → ℝ} {s : ℕ → Signal 0} {z : ℕ → ℕ → ℂ}

/-- The signal and the scale converge together through all the finite tests. -/
def ArrayLimit (X : ℕ → ℝ) (s : ℕ → Signal 0) :=
  Tendsto (fun i => (⟨s i,X i⟩ : Spot)) atTop arrays

theorem ArrayLimit.large (hs : ArrayLimit X s) : Tendsto X atTop atTop :=
  ArrayChowla.Ladder.base_large.comp hs

theorem ArrayLimit.mirror (hs : ArrayLimit X s) :
    ArrayLimit X (fun i => ArrayChowla.mirror (s i)) :=
  ArrayChowla.Ladder.mirror_tendsto hs

theorem ArrayLimit.prime (hs : ArrayLimit X s) {p : ℕ} (hp : p.Prime) :
    ∀ᶠ i in atTop, ∀ n, @signalAt _ (s i) (p*n) = (s i).phase p * @signalAt _ (s i) n := by
  filter_upwards [hs.eventually (ArrayChowla.Ladder.tests_eventually 1),
    (ArrayChowla.Ladder.R_tendsto.comp hs.large).eventually_ge_atTop (log p)] with i h hr
  let _ : Signal 0 := s i
  exact h.acts p hp (by simpa using hr)

theorem ArrayLimit.fixed (hs : ArrayLimit X s) :
    ∃ ω, FixedDilations (fun i => (s i).value) ω := by
  apply fixed_action_of_primes
  intro p hp
  refine ⟨fun i => (s i).phase p,?_⟩
  filter_upwards [hs.prime hp] with i hi
  refine ⟨@Signal.unit _ (s i) p,fun n hn => ?_⟩
  simpa only [signalAt,ite_eq_right hn.ne',ite_eq_right (Nat.mul_pos hp.pos hn).ne'] using hi n

/-- A unit multiplier with exact eventual prime action and small mean
variation under each fixed translation. -/
structure Carrier (X : ℕ → ℝ) (s : ℕ → Signal 0) (z : ℕ → ℕ → ℂ) : Prop where
  unit : ∀ i n, ‖z i n‖ = 1
  prime : ∀ p : ℕ, p.Prime → ∀ᶠ i in atTop, ∀ n, 0 < n →
    z i (p*n) = ((ArrayChowla.L p:ℂ) / (s i).phase p) * z i n
  slow : ArrayChowla.Tuning.Slow X z

theorem phase_unit (σ : Signal 0) {p : ℕ} (hp : p.Prime) :
    ‖(ArrayChowla.L p:ℂ) / σ.phase p‖ = 1 := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,ArrayChowla.Law.abs_L_eq hp.pos,
    @Signal.unit _ σ p,div_one]

theorem ArrayLimit.carrier (hs : ArrayLimit X s) : ∃ z, Carrier X s z := by
  obtain ⟨w,hw,hp,hv⟩ := ArrayChowla.Tuning.slow_solution hs.large
    (fun i p => (ArrayChowla.L p:ℂ) / (s i).phase p) (fun i _ => phase_unit (s i))
  exact ⟨w,hw,hp,hv⟩

theorem Carrier.fixed (h : Carrier X s z) : ∃ ψ, FixedDilations z ψ := by
  apply fixed_action_of_primes
  intro p hp
  refine ⟨fun i => (ArrayChowla.L p:ℂ) / (s i).phase p,?_⟩
  filter_upwards [h.prime p hp] with i hi
  exact ⟨phase_unit _ hp,hi⟩

theorem Carrier.rotate (h : Carrier X s z) {c : ℂ} (hc : ‖c‖ = 1) :
    Carrier X s (fun i n => c * z i n) := by
  refine ⟨fun i n => by rw [norm_mul,hc,h.unit,one_mul],?_,?_⟩
  · intro p hp
    filter_upwards [h.prime p hp] with i hi n hn
    rw [hi n hn,mul_left_comm]
  · intro j B hb ε he
    filter_upwards [h.slow j _ hb _ he] with i hi M hm
    simpa only [← mul_sub,norm_mul,hc,one_mul] using hi M hm

theorem Carrier.read_prime (h : Carrier X s z) (hs : ArrayLimit X s) {p : ℕ} (hp : p.Prime) :
    ∀ᶠ i in atTop, ∀ n, read (s i) (z i) (p*n) = ArrayChowla.L p * read (s i) (z i) n := by
  filter_upwards [h.prime p hp,hs.prime hp] with i hz hi n
  by_cases hn : n = 0
  · simp [hn,ArrayChowla.Projection.read,signalAt]
  have h₀ : (s i).phase p ≠ 0 := norm_ne_zero_iff.mp (by rw [@Signal.unit _ (s i) p]; simp)
  have e : z i (p*n) * @signalAt _ (s i) (p*n) =
      (ArrayChowla.L p:ℂ) * (z i n * @signalAt _ (s i) n) := by
    rw [hz n (Nat.pos_of_ne_zero hn),hi n]
    field_simp
  rw [ArrayChowla.Projection.read,ArrayChowla.Projection.read,e,Complex.re_ofReal_mul]

theorem Carrier.dilates (h : Carrier X s z) (hs : ArrayLimit X s) :
    Dilates (fun i => read (s i) (z i)) := by
  intro d
  induction d using Nat.recOnMul with
  | zero => simp
  | one => simp [ArrayChowla.L,ArithmeticFunction.liouville_apply]
  | prime p hp => exact fun _ => h.read_prime hs hp
  | mul a b ha hb =>
    intro hd
    obtain ⟨ha',hb'⟩ := show 0 < a ∧ 0 < b from by
      constructor <;> by_contra! hz <;> simp [show _ = 0 from Nat.eq_zero_of_le_zero hz] at hd
    filter_upwards [ha ha',hb hb'] with i h₁ h₂ n
    rw [Nat.mul_assoc,h₁,h₂,ArrayChowla.Law.L_mul,mul_assoc]

end
end ShiftAffine
end

-- AffineElliott.RealMoments
/-! # The scalar projections satisfy the input of the sampling theorem -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ArrayChowla (Signal)
open ArrayChowla.Projection (moment projected_moment read_unit)

variable {X : ℕ → ℝ} {s : ℕ → Signal 0} {z : ℕ → ℕ → ℂ}

/-- A real projection, viewed as complex-valued for the sampling step. -/
def projected (s : ℕ → Signal 0) (z : ℕ → ℕ → ℂ) (i n : ℕ) : ℂ :=
  ArrayChowla.Projection.read (s i) (z i) n

theorem Carrier.projected_bound (hz : Carrier X s z) (i n : ℕ) :
    ‖projected s z i n‖ ≤ 1 := by
  rw [projected,Complex.norm_real,Real.norm_eq_abs]
  exact read_unit (s i) (hz.unit i) n

theorem Carrier.projected_fixed (hz : Carrier X s z) (hs : ArrayLimit X s) :
    FixedDilations (projected s z) (fun _ d => (ArrayChowla.L d:ℂ)) := by
  intro d hd
  filter_upwards [hz.dilates hs d hd] with i hi
  refine ⟨by rw [Complex.norm_real,Real.norm_eq_abs,ArrayChowla.Law.abs_L_eq hd],fun n _ => ?_⟩
  rw [projected,projected,hi,Complex.ofReal_mul]

theorem projected_sum (s : ℕ → Signal 0) (z : ℕ → ℕ → ℂ) (i N P a : ℕ)
    (J C : Finset ℕ) :
    (∑ x ∈ Ioc 0 N with x % P = a, mixedTerm (projected s z i) J C x) =
      ((∑ x ∈ Ioc 0 N, (if x % P = a then (1:ℝ) else 0) *
        ∏ j ∈ J, ArrayChowla.Projection.read (s i) (z i) (x+j):ℝ):ℂ) := by
  rw [sum_filter,Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [mixedTerm,projected,Complex.conj_ofReal,ite_self,Complex.ofReal_mul,
    Complex.ofReal_prod]
  split <;> simp

/-- Orthogonality on the real row gives all initialSegment moments even with
arbitrary independent conjugations, since its values are real. -/
theorem Carrier.projected_moments (hz : Carrier X s z) (hs : ArrayLimit X s)
    (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf) :
    PrefixMoments X (projected s z) := by
  intro J hJ C P hP a _ t ht ε he
  let g : ℕ → ℝ := fun n => if n % P = a then 1 else 0
  have hg : ∀ n, |g n| ≤ 1 := by intro n; unfold g; split <;> simp
  have hp : ∀ n j, g (n+j*P) = g n := by intro n j; simp [g,Nat.add_mul_mod_self_right]
  have h := projected_moment hGRH hs hz.unit hz.slow (hz.dilates hs) ht hJ hg hP hp
  have he' : 0 < ε/t := div_pos he ht
  have ht' := hs.large.const_mul_atTop ht
  filter_upwards [Metric.tendsto_nhds.mp h _ he',ht'.eventually_ge_atTop 1] with i hi hX
  change 1 ≤ t * X i at hX
  have hn : 0 < ⌊t * X i⌋₊ := Nat.floor_pos.mpr hX
  dsimp only [ArrayChowla.Projection.moment] at hi
  rw [Real.dist_eq,sub_zero,abs_div,Nat.abs_cast,
    div_lt_iff₀ (by positivity : 0 < (⌊t * X i⌋₊:ℝ))] at hi
  rw [projected_sum,Complex.norm_real,Real.norm_eq_abs]
  refine hi.le.trans ((mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) he'.le).trans_eq ?_)
  field_simp

end
end ShiftAffine
end

-- AffineElliott.Extend
/-! # Adding an auxiliary phase at a neighboring site -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ArrayChowla (Signal)
variable {d C M : ℕ} {h : Fin d → ℤ} {X : ℕ → ℝ} {l r : ℕ → ℕ}
    {w f ω z q : ℕ → ℕ → ℂ} {F ψ : ℕ → Fin d → ℕ → ℂ} {s : ℕ → Signal 0}

theorem FixedDilations.conjugate (h : FixedDilations f ω) :
    FixedDilations (fun i n => conj (f i n)) (fun i n => conj (ω i n)) := by
  intro a ha
  filter_upwards [h a ha] with i hi
  exact ⟨(Complex.norm_conj _).trans hi.1,fun n hn => by rw [hi.2 n hn,map_mul]⟩

theorem add_site {N l r : ℕ} (hN : 0 < N) (hr : SampleRange h C N l r) :
    SampleRange (Fin.cons 1 h) (C+1) N l r := by
  intro n hn
  obtain ⟨⟨hp,hb⟩,hj⟩ := hr n hn
  rw [Nat.add_mul,one_mul]
  refine ⟨⟨hp,by omega⟩,?_⟩
  intro j
  cases j using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero,translateN]
    omega
  | succ j =>
    rw [Fin.cons_succ]
    exact ⟨(hj j).1,(hj j).2.trans (by omega)⟩

/-- The extra factor has the same analytic status as any other
undistinguished site. It can share a shift with one of them. -/
theorem Carrier.sampling_phase (hz : Carrier X s z) (hs : ArrayLimit X s)
    (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hq : ∀ i n, ‖q i n‖ ≤ 1) (he : FixedDilations q ω)
    (hM : 0 < M) (hw : ∀ k, Weight M (w k)) (hF : ∀ k j n, ‖F k j n‖ ≤ 1)
    (he' : ∀ j, FixedDilations (fun k => F k j) (fun k => ψ k j))
    (hn : ∀ j, h j ≠ 0) (hh : ∀ j, (h j).natAbs ≤ C)
    (hr : ∀ᶠ k in atTop, SampleRange h C ⌊X k⌋₊ (l k) (r k)) :
    negligible X (fun k => ∑ n ∈ Ioc (l k) (r k),
      q k (n+1) * shiftEntry h (projected s z k) (F k) (w k) n) := by
  let H : Fin (d+1) → ℤ := Fin.cons 1 h
  let G : ℕ → Fin (d+1) → ℕ → ℂ := fun i => Fin.cons (q i) (F i)
  let φ : ℕ → Fin (d+1) → ℕ → ℂ := fun i => Fin.cons (ω i) (ψ i)
  have hg (i j n) : ‖G i j n‖ ≤ 1 := by
    cases j using Fin.cases with
    | zero => simpa [G] using hq i n
    | succ j => simpa [G] using hF i j n
  have hg' (j) : FixedDilations (fun i => G i j) (fun i => φ i j) := by
    cases j using Fin.cases with
    | zero => simpa only [G,φ,Fin.cons_zero] using he
    | succ j => simpa only [G,φ,Fin.cons_succ] using he' j
  have hH (j) : H j ≠ 0 := by
    cases j using Fin.cases with
    | zero => simp [H]
    | succ j => simpa [H] using hn j
  have hC (j) : (H j).natAbs ≤ C+1 := by
    cases j using Fin.cases with
    | zero => simp [H]
    | succ j => simpa [H] using (hh j).trans (Nat.le_succ C)
  have hR : ∀ᶠ k in atTop, SampleRange H (C+1) ⌊X k⌋₊ (l k) (r k) := by
    filter_upwards [hr,hs.large.eventually_ge_atTop 1] with k hk hX
    exact add_site (Nat.floor_pos.mpr hX) hk
  have hmain := shifted_sampling hs.large hz.projected_bound (hz.projected_moments hs hGRH)
    hM hw (hz.projected_fixed hs) hg hg' hH hC hR
  have heq (k n : ℕ) : q k (n+1) * shiftEntry h (projected s z k) (F k) (w k) n =
      shiftEntry H (projected s z k) (G k) (w k) n := by
    unfold shiftEntry
    rw [Fin.prod_univ_succ (n := d)]
    have h₁ : translateN 1 n = n+1 := by unfold translateN; omega
    simp only [H,G,Fin.cons_zero,Fin.cons_succ,h₁]
    ring
  simp_rw [heq]
  exact hmain

end
end ShiftAffine
end

-- AffineElliott.Recombine
/-! # Recovering complex correlations from the two projected sums -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ArrayChowla (Signal signalAt)
variable {d C M : ℕ} {h : Fin d → ℤ} {X : ℕ → ℝ} {l r : ℕ → ℕ}
    {w z : ℕ → ℕ → ℂ} {F ψ : ℕ → Fin d → ℕ → ℂ} {s : ℕ → Signal 0}

theorem negligible_times_I {g : ℕ → ℂ} (h : negligible X g) :
    negligible X (fun i => Complex.I * g i) := by
  intro ε he
  filter_upwards [h ε he] with i hi
  rw [norm_mul,Complex.norm_I,one_mul]
  exact hi

theorem read_recombine (z : ℕ → ℕ → ℂ) (s : ℕ → Signal 0) (i n : ℕ) (hn : 0 < n) :
    projected s z i n + Complex.I * projected s (fun j m => -Complex.I * z j m) i n =
      z i n * (s i).value n := by
  simp only [projected,ArrayChowla.Projection.read,signalAt,ite_eq_right hn.ne',
    mul_assoc Complex.I, neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg]
  rw [mul_comm Complex.I,Complex.re_add_im]

theorem Carrier.error (hz : Carrier X s z) (hX : Tendsto X atTop atTop)
    (hw : ∀ k, Weight M (w k)) (hF : ∀ k j n, ‖F k j n‖ ≤ 1)
    (hr : ∀ᶠ k in atTop, SampleRange h C ⌊X k⌋₊ (l k) (r k)) :
    negligible X (fun k => ∑ n ∈ Ioc (l k) (r k),
      (conj (z k n) - conj (z k (n+1))) * z k n *
        shiftEntry h (s k).value (F k) (w k) n) := by
  intro ε he
  filter_upwards [hX.eventually_ge_atTop 1,hr,hz.slow 1 (C+1) (by positivity) ε he]
    with k hx hk ht
  have h₀ := zero_le_one.trans hx
  have hb : ((C*⌊X k⌋₊:ℕ):ℝ) ≤ (C+1)*X k := by
    rw [Nat.cast_mul]
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (Nat.floor_le h₀)
      (by positivity) (by positivity)
  have hsub : Ioc (l k) (r k) ⊆ Ioc 0 (C*⌊X k⌋₊) :=
    fun n hn => mem_Ioc.mpr (hk n hn).1
  refine (norm_sum_le ..).trans (le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => norm_nonneg _)).trans (ht _ hb)))
  apply sum_le_sum
  intro n _
  rw [norm_mul,norm_mul,hz.unit,mul_one,← map_sub,Complex.norm_conj,norm_sub_rev]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (shift_bound h (@Signal.bound _ (s k)) (hF k) (hw k) n)

/-- Direct vanishing with a distinguished complex signal. Only this
signal needs the uniform twisted-sum hypothesis. The other sites need
boundedness and eventual fixed dilations and may share a shift. -/
theorem ArrayLimit.shifted (hs : ArrayLimit X s)
    (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hM : 0 < M) (hw : ∀ k, Weight M (w k)) (hF : ∀ k j n, ‖F k j n‖ ≤ 1)
    (he' : ∀ j, FixedDilations (fun k => F k j) (fun k => ψ k j))
    (hn : ∀ j, h j ≠ 0) (hh : ∀ j, (h j).natAbs ≤ C)
    (hr : ∀ᶠ k in atTop, SampleRange h C ⌊X k⌋₊ (l k) (r k)) :
    negligible X (fun k => ∑ n ∈ Ioc (l k) (r k),
      shiftEntry h (s k).value (F k) (w k) n) := by
  obtain ⟨z,hz⟩ := hs.carrier
  obtain ⟨φ,hφ⟩ := hz.fixed
  let z' := fun i n => -Complex.I * z i n
  have hz' : Carrier X s z' := hz.rotate (by simp)
  have hq (i n) : ‖conj (z i n)‖ ≤ 1 := by rw [Complex.norm_conj,hz.unit]
  have h₁ := hz.sampling_phase hs hGRH hq hφ.conjugate hM hw hF he' hn hh hr
  have h₂ := hz'.sampling_phase hs hGRH hq hφ.conjugate hM hw hF he' hn hh hr
  have h₃ := hz.error hs.large hw hF hr
  intro ε he
  filter_upwards [negligible_add h₃ (negligible_add h₁ (negligible_times_I h₂)) ε he] with k hk
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib] at hk
  refine le_trans (le_of_eq (congrArg (fun x : ℂ => ‖x‖) (sum_congr rfl ?_))) hk
  intro n hnk
  have h₀ := (Nat.zero_le _).trans_lt (mem_Ioc.mp hnk).1
  have hv : projected s z k n + Complex.I * projected s z' k n =
      z k n * (s k).value n := read_recombine z s k n h₀
  have hu : z k n * conj (z k n) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz.unit]
    simp
  unfold shiftEntry
  linear_combination -(conj (z k (n+1)) * w k n *
    ∏ j, F k j (translateN (h j) n)) * hv -
    (w k n * (s k).value n * ∏ j, F k j (translateN (h j) n)) * hu

end
end ShiftAffine
end

-- AffineElliott.Translate
/-! # Recentering arbitrary integral shifts -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ArrayChowla (Signal)
variable {d C M H l r : ℕ} {b₀ : ℤ} {b : Fin d → ℤ} {X : ℕ → ℝ}
    {w : ℕ → ℕ → ℂ} {F ψ : ℕ → Fin d → ℕ → ℂ} {s : ℕ → Signal 0}

/-- Reindex after avoiding the finite initial segment where an argument
can be nonpositive. The formula also covers empty intervals. -/
theorem translated_sum {w : ℕ → ℂ} (hw : Weight M w)
    (hb : b₀.natAbs ≤ l) (f : ℕ → ℂ) (G : Fin d → ℕ → ℂ) (b : Fin d → ℤ) :
    (∑ x ∈ Ioc (translateN b₀ l) (translateN b₀ r),
      shiftEntry (fun j => b j-b₀) f G (progressionWeight 1 b₀ M w) x) =
    ∑ n ∈ Ioc l r, w n * f (translateN b₀ n) * ∏ j, G j (translateN (b j) n) := by
  symm
  refine sum_bij (fun n _ => translateN b₀ n) ?_ ?_ ?_ ?_
  · intro n hn
    rw [mem_Ioc] at hn ⊢
    unfold translateN
    omega
  · intro i hi j hj he
    rw [mem_Ioc] at hi hj
    unfold translateN at he
    omega
  · intro x hx
    rw [mem_Ioc] at hx
    refine ⟨translateN (-b₀) x,mem_Ioc.mpr ?_,?_⟩ <;> unfold translateN at * <;> omega
  · intro n hn
    have hp : 0 < lin 1 b₀ n := by
      rw [mem_Ioc] at hn
      simp only [lin,Nat.cast_one,one_mul]
      omega
    have hv : progressionWeight 1 b₀ M w (translateN b₀ n) = w n := by
      simpa only [lin,Nat.cast_one,one_mul,translateN] using progression_value one_pos hw hp
    rw [shiftEntry,hv]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    rw [mem_Ioc] at hn
    congr 1
    unfold translateN
    omega

theorem translated_range (hX : Tendsto X atTop atTop) {L R : ℕ → ℕ}
    (hb₀ : b₀.natAbs ≤ H) (hb : ∀ j, (b j).natAbs ≤ H)
    (hl : ∀ i, H ≤ L i) (v : ℝ) (hv : 0 < v) (hr : ∀ i, R i ≤ ⌊v*X i⌋₊) :
    ∃ C : ℕ, (∀ j, (b j-b₀).natAbs ≤ C) ∧
      ∀ᶠ i in atTop, SampleRange (fun j => b j-b₀) C ⌊X i⌋₊
        (translateN b₀ (L i)) (translateN b₀ (R i)) := by
  refine ⟨⌈2*v⌉₊ + 3*H,fun j => by have := hb j; omega,?_⟩
  filter_upwards [hX.eventually_ge_atTop 2] with i hi x hx
  have h₁ : 1 ≤ ⌊X i⌋₊ := Nat.floor_pos.mpr (by linarith)
  have h₂ : X i ≤ 2*⌊X i⌋₊ := by linarith [Nat.lt_floor_add_one (X i)]
  have h₃ : R i ≤ ⌈2*v⌉₊ * ⌊X i⌋₊ := by
    have h₄ : (R i:ℝ) ≤ v * X i := (Nat.cast_le.mpr (hr i)).trans
      (Nat.floor_le (mul_nonneg hv.le (by linarith)))
    have h₅ := mul_le_mul_of_nonneg_right (Nat.le_ceil (2*v)) (Nat.cast_nonneg ⌊X i⌋₊)
    have ht : (R i:ℝ) ≤ ⌈2*v⌉₊ * (⌊X i⌋₊:ℝ) := by
      linarith [mul_le_mul_of_nonneg_left h₂ hv.le]
    exact_mod_cast ht
  have h₄ := Nat.le_mul_of_pos_right (3*H) h₁
  have h₅ := hl i
  rw [mem_Ioc] at hx
  unfold translateN at hx
  rw [add_mul]
  refine ⟨by omega,fun j => ?_⟩
  have := hb j
  dsimp only [translateN]
  omega

/-- Recentering the sampling conclusion at an arbitrary shift. -/
theorem ArrayLimit.translated (hs : ArrayLimit X s)
    (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hM : 0 < M) (hw : ∀ k, Weight M (w k)) (hF : ∀ k j n, ‖F k j n‖ ≤ 1)
    (he' : ∀ j, FixedDilations (fun k => F k j) (fun k => ψ k j))
    (hn : ∀ j, b j ≠ b₀)
    {L R : ℕ → ℕ} (hb₀ : b₀.natAbs ≤ H) (hb : ∀ j, (b j).natAbs ≤ H)
    (hl : ∀ i, H ≤ L i) {v : ℝ} (hv : 0 < v) (hr : ∀ i, R i ≤ ⌊v*X i⌋₊) :
    negligible X (fun i => ∑ n ∈ Ioc (L i) (R i),
      w i n * (s i).value (translateN b₀ n) * ∏ j, F i j (translateN (b j) n)) := by
  obtain ⟨C,hC,hR⟩ := translated_range hs.large hb₀ hb hl v hv hr
  have h₁ := hs.shifted hGRH (Nat.mul_pos one_pos hM)
    (fun i => progression_weight one_pos b₀ (hw i)) hF he' (fun j => sub_ne_zero.mpr (hn j)) hC hR
  intro ε he
  filter_upwards [h₁ ε he] with i hi
  rwa [translated_sum (hw i) (hb₀.trans (hl i))] at hi

end
end ShiftAffine
end

-- AffineElliott.MixedArrays
/-! # Products of separate arrays at distinct integer sites -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ArrayChowla (Signal)
variable {ι : Type*} {J : Finset ι} {b : ι → ℤ} {f : ι → ℕ → Signal 0}
    {M H : ℕ} {X : ℕ → ℝ} {L R : ℕ → ℕ} {v : ℝ} {w : ℕ → ℕ → ℂ}

theorem negligible_restore {g : ℕ → ℕ → ℂ} (hX : Tendsto X atTop atTop)
    (hg : ∀ i n, ‖g i n‖ ≤ 1)
    (h : negligible X (fun i => ∑ n ∈ Ioc (max H (L i)) (R i), g i n)) :
    negligible X (fun i => ∑ n ∈ Ioc (L i) (R i), g i n) := by
  intro ε he
  have he' : 0 < ε/2 := by positivity
  filter_upwards [h _ he',(hX.const_mul_atTop he').eventually_ge_atTop (H:ℝ)] with i hi hx
  let T := Ioc (L i) (R i) \ Ioc (max H (L i)) (R i)
  have ht : T ⊆ Ioc 0 H := by
    intro n hn
    obtain ⟨hu,hv⟩ := Finset.mem_sdiff.mp hn
    rw [Finset.mem_Ioc] at hu hv
    exact mem_Ioc.mpr (by omega)
  have hT : ‖∑ n ∈ T, g i n‖ ≤ H := by
    apply (norm_sum_le ..).trans
    apply (sum_le_sum (g := fun _ => (1:ℝ)) (fun n _ => hg i n)).trans
    exact (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => zero_le_one)).trans_eq (by simp)
  have hsub : Ioc (max H (L i)) (R i) ⊆ Ioc (L i) (R i) :=
    Ioc_subset_Ioc (le_max_right ..) le_rfl
  rw [← sum_sdiff hsub]
  change (H:ℝ) ≤ ε/2 * X i at hx
  exact (norm_add_le ..).trans ((add_le_add (hT.trans hx) hi).trans_eq (by ring))

theorem mixed_late (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hJ : J.Nonempty) (hb : Set.InjOn b (J : Set ι)) (hs : ∀ j ∈ J, ArrayLimit X (f j))
    (hM : 0 < M) (hw : ∀ i, Weight M (w i))
    (hH : ∀ j ∈ J, (b j).natAbs ≤ H) (hl : ∀ i, H ≤ L i)
    (hv : 0 < v) (hr : ∀ i, R i ≤ ⌊v*X i⌋₊) :
    negligible X (fun i => ∑ n ∈ Ioc (L i) (R i),
      w i n * ∏ j ∈ J, (f j i).value (translateN (b j) n)) := by
  classical
  obtain ⟨j₀,h₀⟩ := hJ
  let E := J.erase j₀
  let e := E.equivFin.symm
  let B := fun k => b (e k).val
  let F := fun i k => (f (e k).val i).value
  have he (k) := mem_erase.mp (show (e k).val ∈ J.erase j₀ from (e k).property)
  have hF (i k n) : ‖F i k n‖ ≤ 1 := @Signal.bound _ (f (e k).val i) n
  have hsep (k) : B k ≠ b j₀ := fun h => (he k).1 (hb (he k).2 h₀ h)
  choose ψ hψ using fun k => (hs _ (he k).2).fixed
  have hm := (hs _ h₀).translated hGRH hM hw hF
    (ψ := fun i k => ψ k i) hψ hsep (hH j₀ h₀) (fun k => hH _ (he k).2) hl hv hr
  intro ε hε
  filter_upwards [hm ε hε] with i hi
  refine le_trans (le_of_eq (congrArg (fun x : ℂ => ‖x‖) (sum_congr rfl ?_))) hi
  intro n _
  let A := fun j => (f j i).value (translateN (b j) n)
  have hA : (∏ j ∈ E, A j) = ∏ k, F i k (translateN (B k) n) := by
    rw [← prod_attach E A]
    exact (e.prod_comp (fun j : E => A j)).symm
  change w i n * (∏ j ∈ J, A j) = w i n * A j₀ * _
  rw [← mul_prod_erase J A h₀,mul_assoc,← hA]

/-- Separate rows, arbitrary conjugations absorbed in the rows, and any
bounded periodic weight, varying with the index. -/
theorem mixed_arrays (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hJ : J.Nonempty) (hb : Set.InjOn b (J : Set ι)) (hs : ∀ j ∈ J, ArrayLimit X (f j))
    (hM : 0 < M) (hw : ∀ i, Weight M (w i))
    (L : ℕ → ℕ) (hv : 0 < v) (hr : ∀ i, R i ≤ ⌊v*X i⌋₊) :
    negligible X (fun i => ∑ n ∈ Ioc (L i) (R i),
      w i n * ∏ j ∈ J, (f j i).value (translateN (b j) n)) := by
  let H := J.sup fun j => (b j).natAbs
  obtain ⟨j₀,h₀⟩ := hJ
  refine negligible_restore (H := H) (hs j₀ h₀).large ?_
    (mixed_late hGRH ⟨j₀,h₀⟩ hb hs hM hw (fun _ hj => le_sup (f := fun j => (b j).natAbs) hj)
      (fun _ => le_max_left ..) hv hr)
  intro i n
  rw [norm_mul,norm_prod]
  exact (mul_le_of_le_one_left (by positivity) ((hw i).2 n)).trans
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => @Signal.bound _ (f j i) _))

end
end ShiftAffine
end

-- AffineElliott.OneArray
/-! # Proposition 2.1 on any fixed compact interval and residue class -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ArrayChowla (Signal)
variable {ι : Type*} [DecidableEq ι] {J : Finset ι} {b : ι → ℤ} {X : ℕ → ℝ} {s : ℕ → Signal 0}
    {M : ℕ} {u v : ℝ}

/-- Selecting the conjugate row preserves every finite collection of tests. -/
abbrev selectedRow (s : ℕ → Signal 0) (C : Finset ι) (j : ι) (i : ℕ) : Signal 0 :=
  if j ∈ C then ArrayChowla.mirror (s i) else s i

theorem selected_limit (hs : ArrayLimit X s) (C : Finset ι) (j : ι) :
    ArrayLimit X (selectedRow s C j) := by
  unfold selectedRow
  by_cases hj : j ∈ C
  · simpa only [ite_eq_left hj] using hs.mirror
  simpa only [ite_eq_right hj] using hs

theorem selected_value (s : ℕ → Signal 0) (C : Finset ι) (j : ι) (i n : ℕ) :
    (selectedRow s C j i).value n =
      if j ∈ C then conj ((s i).value n) else (s i).value n := by
  by_cases hj : j ∈ C <;> unfold selectedRow
  · rw [ite_eq_left hj,ite_eq_left hj]
    rfl
  · rw [ite_eq_right hj,ite_eq_right hj]

theorem residue_weight (M a : ℕ) :
    Weight M (fun n => if n % M = a then 1 else 0) := by
  constructor
  · intro n
    simp [Nat.add_mod_right]
  intro n
  dsimp only
  split <;> simp

/-- The finite-set version also allows a moving lower endpoint. -/
theorem ArrayLimit.mixed (hs : ArrayLimit X s)
    (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hJ : J.Nonempty) (hb : Set.InjOn b (J : Set ι)) (C : Finset ι)
    (hM : 0 < M) (a : ℕ) (L : ℕ → ℕ) (hv : 0 < v) :
    negligible X (fun i => ∑ n ∈ Ioc (L i) ⌊v*X i⌋₊ with n % M = a,
      ∏ j ∈ J, if j ∈ C then conj ((s i).value (translateN (b j) n))
        else (s i).value (translateN (b j) n)) := by
  have hm := mixed_arrays (f := selectedRow s C) hGRH hJ hb (fun j _ => selected_limit hs C j)
    hM (fun _ => residue_weight M a) L hv (R := fun i => ⌊v*X i⌋₊) (fun _ => le_rfl)
  intro ε he
  filter_upwards [hm ε he] with i hi
  rw [sum_filter]
  refine le_trans (le_of_eq (congrArg (fun x : ℂ => ‖x‖) (sum_congr rfl ?_))) hi
  intro n _
  simp only [selected_value]
  split <;> simp

/-- Proposition 2.1. For a nonempty list of pairwise distinct integral
shifts, with an independent choice of conjugation at each site, the
correlation on each residue class in the interval (uX,vX] is o(X).
Values at nonpositive arguments are sent to the value at zero. Only
boundedly many summands can be affected by this convention. -/
theorem one_array (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hs : ArrayControl X s) {m : ℕ} (hm : 0 < m) {h : Fin m → ℤ}
    (hh : Function.Injective h) (C : Finset (Fin m))
    (hM : 0 < M) (a : ℕ) (hu : 0 ≤ u) (hv : u < v) :
    Tendsto (fun i => (∑ n ∈ Ioc ⌊u*X i⌋₊ ⌊v*X i⌋₊ with n % M = a,
      ∏ j : Fin m, if j ∈ C then conj ((s i).value (translateN (h j) n))
        else (s i).value (translateN (h j) n)) / (X i:ℂ)) atTop (𝓝 0) := by
  have ht : ArrayLimit X s := tendsto_arrays hs
  exact negligible_limit ht.large (ht.mixed (ι := Fin m) (J := univ) (b := h) hGRH ⟨⟨0,hm⟩,mem_univ _⟩ hh.injOn
    C hM a (fun i => ⌊u*X i⌋₊) (hu.trans_lt hv))

/-- Precisely the input of Proposition 2.2, with every possible conjugation. -/
theorem ArrayLimit.initialSegment (hs : ArrayLimit X s)
    (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf) :
    PrefixMoments X (fun i => (s i).value) := by
  intro J hJ C P hp a _ t ht
  have hm := hs.mixed (ι := ℕ) (J := J) hGRH hJ (b := fun j => (j:ℤ))
    (by intro x _ y _ he; exact Int.ofNat_inj.mp he) C hp a (fun _ => 0) ht
  simpa only [translateN,← Int.natCast_add,Int.toNat_natCast,mixedTerm] using hm

end
end ShiftAffine
end

-- AffineElliott.WeakInverse
/-! # A simultaneous first inverse theorem for unrestricted phase sites -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ErdosGRH

variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α ε δ : ℝ}

/-- A single instance of a large marked phase correlation. -/
structure PhaseInstance (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (α δ X : ℝ) where
  site : Fin k → PhaseSite
  admissible : ∀ j, (site j).admissible X α
  I : Finset ℕ
  interval : InScale X I
  w : ℕ → ℂ
  periodic : Weight M w
  large : δ*X ≤ ‖joint a b (fun j => (site j).value) w I‖

theorem PhaseInstance.fits (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hδ : 0 < δ) (hε : 0 < ε)
    (j : Fin k) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ X : ℝ in atTop, ∀ s : PhaseInstance a b M α δ X,
      HasFit (s.site j).f X (s.site j).cutoff A ε := by
  by_contra h
  have bad (i : ℕ) : ∃ X : ℝ, i ≤ X ∧ ∃ s : PhaseInstance a b M α δ X,
      ¬ HasFit (s.site j).f X (s.site j).cutoff (i+1) ε := by
    by_contra! hn
    exact h ⟨i+1,by simp,eventually_atTop.mpr ⟨i,hn⟩⟩
  choose X hX s hn using bad
  have ht : Tendsto X atTop atTop := tendsto_atTop_mono hX tendsto_natCast_atTop_atTop
  have he : ∀ A : ℝ, 1 ≤ A → ∀ᶠ i in atTop,
      ¬ HasFit ((s i).site j).f (X i) ((s i).site j).cutoff A ε := by
    intro A _
    filter_upwards [(tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
      ht.eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually_ge_atTop A]
      with i hl hx hi hh
    exact hn i (hh.enlarge hl hx (by linarith) le_rfl)
  have hr (j : Fin k) : ∀ᶠ i in atTop, ((s i).site j).admissible (X i) α :=
    Eventually.of_forall (fun i => (s i).admissible j)
  have hm := ArrayLimit.initialSegment (s:=fun i => ((s i).site j).signal) (X:=X)
    (tendsto_arrays (no_fit_array ht hα hε (hr j) he)) hGRH
  have hv := joint_vanish ha hM ht (fun i => (s i).interval) (fun i => (s i).periodic)
    (fun i l => ((s i).site l).bound) (fun l => PhaseSite.fixed ht hα (hr l)) j hm
  obtain ⟨i,hi,hi'⟩ := ((ht.eventually_gt_atTop 0).and
    (hv.norm.eventually_lt_const (by simpa using hδ : ‖(0:ℂ)‖ < δ))).exists
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hi,div_lt_iff₀ hi] at hi'
  exact hi'.not_ge (s i).large

/-- At every positive threshold ε, a large phase correlation forces fits at
all sites in one fixed box with squared distance at most ε log log X. This
is the initial inverse step. It does not yet bound the resonance moments. -/
theorem weak_phase_inverse (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ X : ℝ in atTop, ∀ s : PhaseInstance a b M α δ X,
      ∀ j, HasFit (s.site j).f X (s.site j).cutoff A ε := by
  choose D hD ht using fun j => PhaseInstance.fits hGRH ha hM hα hδ hε j
  have hn (j) : 0 ≤ D j := zero_le_one.trans (hD j)
  refine ⟨1+∑ j, D j,le_add_of_nonneg_right (sum_nonneg fun j _ => hn j),?_⟩
  filter_upwards [eventually_all.mpr ht,tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with X h hl hx s j
  apply (h j s).enlarge hl hx _ le_rfl
  linarith [single_le_sum (f:=D) (fun l _ => hn l) (mem_univ j)]

end
end ShiftAffine
end

-- AffineElliott.Telescope
/-! # Replacing one or more sites using initialSegment moments -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ}
    {w : ℕ → ℕ → ℂ} {I : ℕ → Finset ℕ}

/-- Replace the entries in S by the entries of G. -/
def hybrid (S : Finset (Fin k)) (F G : Fin k → ℕ → ℂ) (j : Fin k) :=
  if j ∈ S then G j else F j

def stepEntry (S : Finset (Fin k)) (j : Fin k) (F G : Fin k → ℕ → ℂ)
    (l : Fin k) (n : ℕ) :=
  if l = j then (F l n - G l n)/2 else hybrid S F G l n

theorem joint_step (a : Fin k → ℕ) (b : Fin k → ℤ) (w : ℕ → ℂ) (I : Finset ℕ)
    (S : Finset (Fin k)) (j : Fin k) (hj : j ∉ S) (F G : Fin k → ℕ → ℂ) :
    joint a b (hybrid S F G) w I - joint a b (hybrid (insert j S) F G) w I =
      2*joint a b (stepEntry S j F G) w I := by
  unfold joint
  rw [← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  let x (l : Fin k) := lin (a l) (b l) n
  have he : ∏ l ∈ univ.erase j, hybrid (insert j S) F G l (x l) =
      ∏ l ∈ univ.erase j, hybrid S F G l (x l) := by
    exact prod_congr rfl fun l hl => by simp [hybrid,(mem_erase.mp hl).1]
  have he' : ∏ l ∈ univ.erase j, stepEntry S j F G l (x l) =
      ∏ l ∈ univ.erase j, hybrid S F G l (x l) := by
    exact prod_congr rfl fun l hl => by simp [stepEntry,(mem_erase.mp hl).1]
  rw [← prod_erase_mul _ _ (mem_univ j),← prod_erase_mul _ (fun l => hybrid (insert j S) F G l (x l))
    (mem_univ j),← prod_erase_mul _ (fun l => stepEntry S j F G l (x l)) (mem_univ j),he,he']
  simp only [stepEntry,hybrid,hj,mem_insert,true_or,ite_true,ite_false,x]
  ring

theorem replace_sites (ha : Forms a b) (hM : 0 < M) (hX : Tendsto X atTop atTop)
    (hI : ∀ i, InScale (X i) (I i)) (hw : ∀ i, Weight M (w i))
    {F G ω : ℕ → Fin k → ℕ → ℂ}
    (hF : ∀ i j n, ‖F i j n‖ ≤ 1) (hG : ∀ i j n, ‖G i j n‖ ≤ 1)
    (hf : ∀ j, FixedDilations (fun i => F i j) (fun i => ω i j))
    (hg : ∀ j, FixedDilations (fun i => G i j) (fun i => ω i j))
    (hm : ∀ j, PrefixMoments X (fun i n => (F i j n - G i j n)/2)) :
    Tendsto (fun i => (joint a b (F i) (w i) (I i) - joint a b (G i) (w i) (I i)) /
      (X i:ℂ)) atTop (𝓝 0) := by
  have aux (S : Finset (Fin k)) : Tendsto (fun i => (joint a b (F i) (w i) (I i) -
      joint a b (hybrid S (F i) (G i)) (w i) (I i)) / (X i:ℂ)) atTop (𝓝 0) := by
    induction S using Finset.induction_on with
    | empty =>
      have he (i : ℕ) : hybrid ∅ (F i) (G i) = F i := by ext; simp [hybrid]
      simp [he]
    | @insert j S hj ih =>
      let B (i : ℕ) := stepEntry S j (F i) (G i)
      have hb (i l n) : ‖B i l n‖ ≤ 1 := by
        by_cases h : l = j
        · simp only [B,stepEntry,h,ite_true]
          exact tested_bound (v:=F i j n) (a:=1) (w:=G i j n)
            (by rw [one_mul]) norm_one.le (hF _ _ _) (hG _ _ _)
        by_cases e : l ∈ S
        · simpa only [B,stepEntry,hybrid,ite_eq_right h,ite_eq_left e] using hG i l n
        simpa only [B,stepEntry,hybrid,ite_eq_right h,ite_eq_right e] using hF i l n
      have he (l) : FixedDilations (fun i => B i l) (fun i => ω i l) := by
        intro d hd
        filter_upwards [hf l d hd,hg l d hd] with i h₁ h₂
        refine ⟨h₁.1,fun n hn => ?_⟩
        simp only [B,stepEntry,hybrid]
        split
        · rw [h₁.2 _ hn,h₂.2 _ hn]; ring
        split
        · exact h₂.2 _ hn
        exact h₁.2 _ hn
      have ht : PrefixMoments X (fun i => B i j) := by
        have h : (fun i => B i j) = (fun i n => (F i j n - G i j n)/2) := by
          funext i n
          simp [B,stepEntry]
        rw [h]
        exact hm j
      have hv := joint_vanish ha hM hX hI hw hb he j ht
      have hh := ih.add (hv.const_mul 2)
      rw [mul_zero,add_zero] at hh
      refine hh.congr' (Eventually.of_forall fun i => ?_)
      dsimp only [B]
      rw [← mul_div_assoc,← joint_step a b (w i) (I i) S j hj]
      ring
  have he (i : ℕ) : hybrid univ (F i) (G i) = G i := by ext; simp [hybrid]
  simpa only [he] using aux univ

end
end ShiftAffine
end

-- AffineElliott.Replacement
/-! # The model replacement formula for phases -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ}
    {w : ℕ → ℕ → ℂ} {I : ℕ → Finset ℕ} {α D δ : ℝ}

/-- The discrete model correlation, including the whole product of amplitudes. -/
def modelJoint (a : Fin k → ℕ) (b : Fin k → ℤ) (X α : ℝ)
    (s : Fin k → PhaseSite) (c : Fin k → Candidate) (w : ℕ → ℂ) (I : Finset ℕ) :=
  (∏ j, (s j).amplitude X (splitScale X α) (c j).H) *
    joint a b (fun j => positivePart ((s j).model (splitScale X α) (c j).H)) w I

theorem approx_joint (a : Fin k → ℕ) (b : Fin k → ℤ) (x α : ℝ)
    (s : Fin k → PhaseSite) (c : Fin k → Candidate) (w : ℕ → ℂ) (I : Finset ℕ) :
    joint a b (fun j => (s j).approx x (splitScale x α) (c j).H) w I =
    modelJoint a b x α s c w I := by
  rw [modelJoint,joint,joint,mul_sum]
  exact sum_congr rfl fun n _ => by simp only [PhaseSite.approx,prod_mul_distrib]; ring

theorem split_grows (hα : 0 < α) : Tendsto (fun x => splitScale x α) atTop atTop :=
  tendsto_exp_atTop.comp (log_power_grows (show 0 < α/3 by positivity))

theorem PhaseSite.fixed_model {s : ℕ → PhaseSite} (c : ℕ → Candidate)
    (hX : Tendsto X atTop atTop) (hα : 0 < α) :
    FixedDilations (fun i => (s i).approx (X i) (splitScale (X i) α) (c i).H)
      (fun i => (s i).f) := by
  intro d hd
  filter_upwards [((split_grows hα).comp hX).eventually_ge_atTop d] with i hi
  exact ⟨(s i).phase.2 d hd,fun n hn => (s i).approx_acts _ (c i).phase hd hi hn⟩

/-- Equation (replace) in the phase case, before splitting the periodic and real factors. -/
theorem phase_replacement (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hX : Tendsto X atTop atTop)
    (hI : ∀ i, InScale (X i) (I i)) (hw : ∀ i, Weight M (w i))
    (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D)
    {s : ℕ → Fin k → PhaseSite} {c : ℕ → Fin k → Candidate}
    (hs : ∀ j, ∀ᶠ i in atTop, (s i j).admissible (X i) α)
    (hc : ∀ j, ∀ᶠ i in atTop, (c i j).fits (s i j) (X i) D (fitCost α)) :
    Tendsto (fun i => (joint a b (fun j => (s i j).value) (w i) (I i) -
      modelJoint a b (X i) α (s i) (c i) (w i) (I i)) / (X i:ℂ)) atTop (𝓝 0) := by
  simp_rw [← approx_joint]
  refine replace_sites ha hM hX hI hw (fun i j => (s i j).bound)
    (fun i j => (s i j).approx_bound _ _ (c i j).phase)
    (fun j => PhaseSite.fixed hX hα (hs j))
    (fun j => PhaseSite.fixed_model (fun i => c i j) hX hα) ?_
  intro j
  have e := subtraction_control hGRH (s:=fun i => s i j) (c:=fun i => c i j)
    hX hα hu hD (hs j) (hc j)
  have ht : ArrayControl X (fun i => (s i j).remainder (c i j) (X i) α) :=
    ⟨hX,⟨α/3,by positivity,e.1⟩,⟨subtractRate α,(subtraction_parameters hα hu).1,e.2⟩⟩
  exact ArrayLimit.initialSegment (s:=fun i => (s i j).remainder (c i j) (X i) α) (X:=X)
    (tendsto_arrays ht) hGRH

theorem phase_replacement_uniform (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D)
    (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ (s : Fin k → PhaseSite) (c : Fin k → Candidate),
    (∀ j, (s j).admissible x α) → (∀ j, (c j).fits (s j) x D (fitCost α)) →
    ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale x I →
    ‖joint a b (fun j => (s j).value) w I - modelJoint a b x α s c w I‖ ≤ δ*x := by
  by_contra h
  have bad (i : ℕ) : ∃ x : ℝ, i ≤ x ∧ ∃ (s : Fin k → PhaseSite) (c : Fin k → Candidate),
      (∀ j, (s j).admissible x α) ∧ (∀ j, (c j).fits (s j) x D (fitCost α)) ∧
      ∃ w : ℕ → ℂ, Weight M w ∧ ∃ I : Finset ℕ, InScale x I ∧
        δ*x < ‖joint a b (fun j => (s j).value) w I - modelJoint a b x α s c w I‖ := by
    by_contra! he
    exact h (eventually_atTop.mpr ⟨i,he⟩)
  choose X hX s c hs hc w hw I hI he using bad
  have ht : Tendsto X atTop atTop := tendsto_atTop_mono hX tendsto_natCast_atTop_atTop
  have hv := phase_replacement hGRH ha hM ht hI hw hα hu hD (s:=s) (c:=c)
    (fun j => Eventually.of_forall fun i => hs i j)
    (fun j => Eventually.of_forall fun i => hc i j)
  obtain ⟨i,hi,hi'⟩ := ((ht.eventually_gt_atTop 0).and
    (hv.norm.eventually_lt_const (by simpa using hδ : ‖(0:ℂ)‖ < δ))).exists
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hi,div_lt_iff₀ hi] at hi'
  exact hi'.not_ge (he i).le

end
end ShiftAffine
end

-- AffineElliott.FastParity
/-! # Centered mixed moments for every site in the main cutoff range -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ErdosGRH
variable {X : ℕ → ℝ} {s : ℕ → PhaseSite} {e : Bool} {α : ℝ}

def trivialFit : Candidate := ⟨1,one_pos,1,DirichletCharacter.isPrimitive_one_level_one,0⟩

theorem trivial_height : trivialFit.H = fun _ => 1 := by
  funext n
  change fullTwist (1:DirichletCharacter ℂ 1) 0 n = 1
  have he : ∀ d : ZMod 1, (1 : DirichletCharacter ℂ 1) d = 1 := fun d => by
    rw [Subsingleton.elim (d:ZMod 1) 1,map_one]
  simp [fullTwist,arch,extendedChar,fromPrimes,Finsupp.prod,he]

theorem trivial_fits {s : PhaseSite} (hf : s.f = parityPhase false)
    {x : ℝ} (hl : 1 ≤ log x) (hx : 0 < x) (α : ℝ) : trivialFit.fits s x 1 (fitCost α) := by
  rw [Candidate.fits]
  refine ⟨by simpa [trivialFit],by simpa [trivialFit] using hx.le,?_⟩
  rw [hf]
  change distSq _ (twist (1:DirichletCharacter ℂ 1) 0) _ ≤ _
  rw [level_one_distance]
  have hd : distSq (parityPhase false) (arch 0) s.cutoff = 0 := by
    simp [parityPhase,distSq,arch]
  rw [hd]
  exact mul_nonneg (sq_nonneg _) (log_nonneg hl)

theorem trivial_predict {s : PhaseSite} (hf : s.f = parityPhase false) (X z : ℝ) :
    s.approx X z trivialFit.H = s.predict false X := by
  rw [trivial_height]
  have hm : s.middle z (fun _ => 1) = observe s.cutoff s.B := by
    funext n
    simp [PhaseSite.middle,middlePart,ratio,observe,hf,parityPhase]
  funext n
  rw [PhaseSite.approx,PhaseSite.amplitude,hm]
  by_cases hn : n = 0 <;> simp [PhaseSite.model,ratio,lowPart,hf,parityPhase,
    PhaseSite.predict,PhaseSite.parityMean,positivePart,hn]

theorem fast_unsigned (hGRH : DirichletLNonvanishingRightOfHalf)
    (hX : Tendsto X atTop atTop) (hα : 0 < α) (hu : α ≤ 1)
    (hs : ∀ᶠ i in atTop, (s i).admissible (X i) α)
    (hf : ∀ i, (s i).f = parityPhase false) :
    PrefixMoments X (fun i => (s i).noise false (X i)) := by
  have he := subtraction_control hGRH (c:=fun _ => trivialFit) hX hα hu le_rfl hs (by
    filter_upwards [hX.eventually_gt_atTop 0,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1]
      with i hx hl
    exact trivial_fits (hf i) hl hx α)
  have ht : ArrayControl X (fun i => (s i).remainder trivialFit (X i) α) :=
    ⟨hX,⟨α/3,by positivity,he.1⟩,⟨subtractRate α,(subtraction_parameters hα hu).1,he.2⟩⟩
  have hh := ArrayLimit.initialSegment (s:=fun i => (s i).remainder trivialFit (X i) α) (X:=X)
    (tendsto_arrays ht) hGRH
  change PrefixMoments X (fun i => (s i).residual (X i) (splitScale (X i) α) trivialFit.H) at hh
  have he' (i : ℕ) : (s i).residual (X i) (splitScale (X i) α) trivialFit.H =
      (s i).noise false (X i) := by
    funext n
    rw [PhaseSite.residual,trivial_predict (hf i),PhaseSite.noise]
  simpa only [he'] using hh

theorem PrefixMoments.half {f : ℕ → ℕ → ℂ} (h : PrefixMoments X f) :
    PrefixMoments X (fun i n => f i n / 2) := by
  intro J hJ C P hP a ha t ht
  apply ((h J hJ C P hP a ha t ht).scale (2⁻¹ ^ J.card)).congr
  refine Eventually.of_forall fun i => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  have he : ∀ j : ℕ, (if j ∈ C then conj (f i (n+j) / 2) else f i (n+j) / 2) =
      (2:ℂ)⁻¹ * (if j ∈ C then conj (f i (n+j)) else f i (n+j)) := by
    intro j
    split <;> simp [div_eq_inv_mul,map_ofNat]
  simp only [mixedTerm,he,prod_mul_distrib,prod_const]

theorem prefix_zero (hX : Tendsto X atTop atTop) :
    PrefixMoments X (fun _ _ => 0) := by
  intro J hJ C P hP a ha t ht
  simpa [mixedTerm,hJ.card_pos.ne'] using (negligible_zero (E:=ℂ) hX)

theorem fast_signed (hGRH : DirichletLNonvanishingRightOfHalf)
    (hX : Tendsto X atTop atTop) (hα : 0 < α)
    (hs : ∀ᶠ i in atTop, (s i).admissible (X i) α)
    (hf : ∀ i, (s i).f = parityPhase true) :
    PrefixMoments X (fun i => (s i).noise true (X i)) := by
  have hm : ∀ A : ℝ, 1 ≤ A → ∀ᶠ i in atTop,
      ¬ HasFit (s i).f (X i) (s i).cutoff A (α/4) := by
    intro A hA
    have hA' := zero_le_one.trans hA
    filter_upwards [hs,hX.eventually (liouville_distance hGRH hA' hα (half_pos hα)),
      (tendsto_log_atTop.comp hX).eventually_gt_atTop 1,hX.eventually_gt_atTop 1] with i hi hh hl hx
    rintro ⟨q,hq,hb,χ,_,t,ht,hd⟩
    let _ : NeZero q := ⟨hq.ne'⟩
    have hb' := hb.trans (rpow_le_rpow (log_nonneg hx.le)
      ((log_le_sub_one_of_pos (zero_lt_one.trans hx)).trans (sub_le_self _ zero_le_one)) hA')
    have hu := hh _ hi.1 hi.2 q hb' χ t ht
    rw [hf] at hd
    change distSq liou (twist χ t) _ ≤ _ at hd
    linarith [mul_pos hα (log_pos (show 1 < log (X i) from hl))]
  have ha := ArrayLimit.initialSegment (s:=fun i => (s i).signal) (X:=X)
    (tendsto_arrays (no_fit_array hX hα (by positivity : 0 < α/4) hs hm)) hGRH
  have he (i : ℕ) : (s i).noise true (X i) = fun n => (s i).value n / 2 := by
    funext n
    simp [PhaseSite.noise,PhaseSite.predict,PhaseSite.parityMean,positivePart]
  simp_rw [he]
  exact ha.half

theorem fast_noise (hGRH : DirichletLNonvanishingRightOfHalf)
    (hX : Tendsto X atTop atTop) (hα : 0 < α) (hu : α ≤ 1)
    (hs : ∀ᶠ i in atTop, (s i).admissible (X i) α)
    (hf : ∀ i, (s i).f = parityPhase e) :
    PrefixMoments X (fun i => (s i).noise e (X i)) := by
  cases e
  · exact fast_unsigned hGRH hX hα hu hs hf
  exact fast_signed hGRH hX hα hs hf

end
end ShiftAffine
end

-- AffineElliott.OneSlow
/-! # The product estimate with one unrestricted growing cutoff -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ}
    {w : ℕ → ℕ → ℂ} {I : ℕ → Finset ℕ} {α : ℝ}
    {s : ℕ → Fin k → PhaseSite} {e : Fin k → Bool} {j : Fin k}

def keepOne (j : Fin k) (s : Fin k → PhaseSite) (e : Fin k → Bool) (x : ℝ) (l : Fin k) :=
  if l = j then (s l).value else (s l).predict (e l) x

theorem replace_fast (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hX : Tendsto X atTop atTop)
    (hI : ∀ i, InScale (X i) (I i)) (hw : ∀ i, Weight M (w i))
    (hα : 0 < α) (hu : α ≤ 1)
    (hs : ∀ l, l ≠ j → ∀ᶠ i in atTop, (s i l).admissible (X i) α)
    (hy : Tendsto (fun i => (s i j).cutoff) atTop atTop)
    (hf : ∀ l i, (s i l).f = parityPhase (e l)) :
    negligible X (fun i => joint a b (fun l => (s i l).value) (w i) (I i) -
      joint a b (keepOne j (s i) e (X i)) (w i) (I i)) := by
  have hd (l : Fin k) : FixedDilations (fun i => (s i l).value) (fun i => (s i l).f) := by
    by_cases h : l = j
    · subst l
      exact value_fixed (s:=fun i => s i j) hy
    exact PhaseSite.fixed (s:=fun i => s i l) hX hα (hs l h)
  apply negligible_of_tendsto hX
  refine replace_sites ha hM hX hI hw (F:=fun i l => (s i l).value)
    (G:=fun i => keepOne j (s i) e (X i)) (ω:=fun i l => (s i l).f)
    (fun i l => (s i l).bound) ?_ hd ?_ ?_
  · intro i l n
    unfold keepOne
    split
    · exact (s i l).bound _
    exact (s i l).predict_bound _ _ _
  · intro l
    by_cases h : l = j
    · simpa only [keepOne,ite_eq_left h] using hd l
    simp only [keepOne,ite_eq_right h]
    exact predict_fixed (s:=fun i => s i l) (hf l)
  intro l
  by_cases h : l = j
  · simpa only [keepOne,ite_eq_left h,sub_self,zero_div] using prefix_zero hX
  simp only [keepOne,ite_eq_right h]
  exact fast_noise hGRH (s:=fun i => s i l) hX hα hu (hs l h) (hf l)

theorem keep_sum (s : Fin k → PhaseSite) (e : Fin k → Bool) (x : ℝ) (j : Fin k)
    (w : ℕ → ℂ) {I : Finset ℕ} (hp : ∀ l, ∀ n ∈ I, 0 < lin (a l) (b l) n) :
    joint a b (keepOne j s e x) w I - (∑ n ∈ I, w n) * (∏ l, (s l).parityMean (e l) x) =
      2 * (∏ l ∈ univ.erase j, (s l).parityMean (e l) x) *
        ∑ n ∈ I, w n * (s j).noise (e j) x (lin (a j) (b j) n) := by
  rw [joint,sum_mul,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have h : ∏ l ∈ univ.erase j, keepOne j s e x l (lin (a l) (b l) n) =
      ∏ l ∈ univ.erase j, (s l).parityMean (e l) x := by
    exact prod_congr rfl fun l hl => by rw [keepOne,ite_eq_right (mem_erase.mp hl).1,
      PhaseSite.predict,positivePart,ite_eq_right (hp l n hn).ne']
  rw [← prod_erase_mul _ _ (mem_univ j),h,
    ← prod_erase_mul univ (fun l => (s l).parityMean (e l) x) (mem_univ j),
    keepOne,ite_eq_left rfl,PhaseSite.noise,PhaseSite.predict,positivePart,
    ite_eq_right (hp j n hn).ne']
  ring

theorem parity_mean_product (s : Fin k → PhaseSite) (e : Fin k → Bool) (x : ℝ)
    (J : Finset (Fin k)) : ‖∏ l ∈ J, (s l).parityMean (e l) x‖ ≤ 1 := by
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => PhaseSite.parity_bound _ _ _

theorem one_slow (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hX : Tendsto X atTop atTop)
    (hI : ∀ i, InScale (X i) (I i)) (hw : ∀ i, Weight M (w i))
    (hα : 0 < α) (hu : α ≤ 1)
    (hs : ∀ l, l ≠ j → ∀ᶠ i in atTop, (s i l).admissible (X i) α)
    (hy : Tendsto (fun i => (s i j).cutoff) atTop atTop)
    (hy' : ∀ᶠ i in atTop, (s i j).cutoff ≤ X i)
    (hf : ∀ l i, (s i l).f = parityPhase (e l)) :
    negligible X (fun i => joint a b (fun l => (s i l).value) (w i) (I i) -
      (∑ n ∈ I i, w i n) * (∏ l, (s i l).parityMean (e l) (X i))) := by
  have h₁ := replace_fast hGRH ha hM hX hI hw hα hu hs hy hf
  have h₂ := slow_classes hGRH (s:=fun i => s i j) hX hy hy' (hf j)
  have h₃ := h₂.affine hX (fun i => (s i j).noise_bound _ _) (ha.2.1 j) (b j) hM hw hI
  have h₄ := h₃.mul_bound (G:=fun i => 2 * ∏ l ∈ univ.erase j, (s i l).parityMean (e l) (X i))
    (K:=2) (Eventually.of_forall fun i => by
      rw [norm_mul,Complex.norm_ofNat]
      exact mul_le_of_le_one_right (by norm_num) (parity_mean_product _ _ _ _))
  have hp : ∀ᶠ i in atTop, ∀ l, ∀ n ∈ I i, 0 < lin (a l) (b l) n :=
    eventually_all.mpr fun l => scale_positive hX hI (ha.2.1 l) (b l)
  apply (negligible_add h₁ h₄).congr
  filter_upwards [hp] with i hi
  rw [← keep_sum _ _ _ _ _ hi,sub_add_sub_cancel]

end
end ShiftAffine
end

-- AffineElliott.Separate
/-! # Theorem 1.4, uniform product law with one arbitrarily slow cutoff -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α δ : ℝ}

theorem observation_sequence (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) {X : ℕ → ℝ} (hX : Tendsto X atTop atTop)
    {I : ℕ → Finset ℕ} (hI : ∀ i, InScale (X i) (I i))
    {w : ℕ → ℕ → ℂ} (hw : ∀ i, Weight M (w i)) (hα : 0 < α) (hu : α ≤ 1)
    {j : Fin k} {y : ℕ → Fin k → ℝ} (hy : Tendsto (fun i => y i j) atTop atTop)
    (hs : ∀ i l, l ≠ j → exp ((log (X i))^α) ≤ y i l)
    (hy' : ∀ i l, y i l ≤ X i) (A : ℕ → Fin k → Observation) :
    negligible X (fun i => joint a b (fun l => (A i l).value (y i l)) (w i) (I i) -
      (∑ n ∈ I i, w i n) * (∏ l, (A i l).mean (X i) (y i l))) := by
  let s (e : Fin k → Bool) (i : ℕ) (l : Fin k) := (A i l).site (y i l) (e l)
  have h (e : Fin k → Bool) := one_slow hGRH (s:=s e) (e:=e) (j:=j)
    ha hM hX hI hw hα hu
    (fun l hl => Eventually.of_forall fun i => ⟨hs i l hl,hy' i l⟩) hy
    (Eventually.of_forall fun i => hy' i j) (fun _ _ => rfl)
  apply (negligible_sum hX univ (fun e i =>
    joint a b (fun l => (s e i l).value) (w i) (I i) -
      (∑ n ∈ I i, w i n) * (∏ l, (s e i l).parityMean (e l) (X i))) (fun e _ => h e)).congr
  refine Eventually.of_forall fun i => ?_
  rw [sum_sub_distrib,← mul_sum,expand_observations,expand_means]

theorem observation_uniform (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hδ : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, ∀ j : Fin k, ∀ X : ℝ, Y ≤ X → ∀ y : Fin k → ℝ, Y ≤ y j →
      (∀ l, l ≠ j → exp ((log X)^α) ≤ y l) → (∀ l, y l ≤ X) →
      ∀ (A : Fin k → Observation) (w : ℕ → ℂ), Weight M w → ∀ I : Finset ℕ, InScale X I →
      ‖joint a b (fun l => (A l).value (y l)) w I -
        (∑ n ∈ I, w n) * (∏ l, (A l).mean X (y l))‖ ≤ δ*X := by
  apply eventually_all.mpr
  intro j
  by_contra h
  have bad (i : ℕ) : ∃ X : ℝ, i ≤ X ∧ ∃ y : Fin k → ℝ, i ≤ y j ∧
      (∀ l, l ≠ j → exp ((log X)^α) ≤ y l) ∧ (∀ l, y l ≤ X) ∧
      ∃ (A : Fin k → Observation) (w : ℕ → ℂ), Weight M w ∧
      ∃ I : Finset ℕ, InScale X I ∧ δ*X <
      ‖joint a b (fun l => (A l).value (y l)) w I - (∑ n ∈ I, w n) * (∏ l, (A l).mean X (y l))‖ := by
    by_contra! he
    apply h
    filter_upwards [eventually_ge_atTop (i:ℝ)] with Y hi X hx y hy
    exact he X (hi.trans hx) y (hi.trans hy)
  choose X hX y hy hs hy' A w hw I hI he using bad
  have ht := tendsto_atTop_mono hX tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun i => y i j) atTop atTop :=
    tendsto_atTop_mono hy tendsto_natCast_atTop_atTop
  obtain ⟨i,hi⟩ := (observation_sequence hGRH ha hM ht hI hw hα hu ht' hs hy' A δ hδ).exists
  exact (he i).not_ge hi

/-- Equation (rough). A common lower bound Y on X and a single exceptional
cutoff suffices. All parameters following Y can vary, even the exceptional
index and the tests. The cycle over 0,...,M-1 equals that over 1,...,M. -/
theorem separate_observations (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hδ : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, ∀ j : Fin k, ∀ X : ℝ, Y ≤ X → ∀ y : Fin k → ℝ, Y ≤ y j →
      (∀ l, l ≠ j → exp ((log X)^α) ≤ y l) → (∀ l, y l ≤ X) →
      ∀ (A : Fin k → Observation) (w : ℕ → ℂ), Weight M w →
      ∀ u v : ℝ, X ≤ u → u ≤ v → v ≤ 2*X → ∀ I : Finset ℕ, IntervalPoints u v I →
      ‖joint a b (fun l => (A l).value (y l)) w I / (X:ℂ) -
        ((v-u:ℝ):ℂ) / X * cycle M w * (∏ l, (A l).mean X (y l))‖ ≤ δ := by
  filter_upwards [observation_uniform hGRH ha hM hα hu (half_pos hδ),
    eventually_gt_atTop 0,eventually_ge_atTop ((4*M+2)/(δ/2))]
    with Y h hp hY j X hx y hy hs hy' A w hw u v hl huv hr I hi
  have hx' := hp.trans_le hx
  have h₁ := h j X hx y hy hs hy' A w hw I (hi.inScale hl hr)
  have h₂ := periodic_window hM hw hx'.le hl hr huv hi
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← sub_div,norm_div,Complex.norm_real,
    Real.norm_of_nonneg hx'.le,div_le_iff₀ hx']
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ ?_).trans
    (show δ/2*X + (4*M+2) ≤ δ*X by linarith [(div_le_iff₀ (half_pos hδ)).mp (hY.trans hx)]))
  rw [← sub_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (by
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => Observation.mean_bound _ _ _)).trans h₂

end
end ShiftAffine
end
