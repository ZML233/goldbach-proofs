import Mathlib
import Conjectures.Erdos.P436.A11Outer
import Conjectures.Erdos.P436.C67Projection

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

-- AffineElliott.Carrier
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open Chowla (Signal signalAt)
open Chowla.Ladder (Spot arrays)
open Chowla.Projection (Dilates read)

variable {X : ℕ → ℝ} {s : ℕ → Signal} {z : ℕ → ℕ → ℂ}

def ArrayLimit (X : ℕ → ℝ) (s : ℕ → Signal) :=
  Tendsto (fun i => (⟨s i,X i⟩ : Spot)) atTop arrays

theorem ArrayLimit.large (hs : ArrayLimit X s) : Tendsto X atTop atTop :=
  Chowla.Ladder.base_large.comp hs

theorem ArrayLimit.mirror (hs : ArrayLimit X s) :
    ArrayLimit X (fun i => Chowla.mirror (s i)) :=
  Chowla.Ladder.mirror_tendsto hs

theorem ArrayLimit.prime (hs : ArrayLimit X s) {p : ℕ} (hp : p.Prime) :
    ∀ᶠ i in atTop, ∀ n, @signalAt _ (Chowla.Signal.profile (s i)) (p*n) = (s i).phase p * @signalAt _ (Chowla.Signal.profile (s i)) n := by
  filter_upwards [hs.eventually (Chowla.Ladder.tests_eventually 1),
    (Chowla.Ladder.R_tendsto.comp hs.large).eventually_ge_atTop (log p)] with i h hr
  let _ := Chowla.Signal.profile (s i)
  exact h.acts p hp (by simpa using hr)

theorem ArrayLimit.fixed (hs : ArrayLimit X s) :
    ∃ ω, FixedDilations (fun i => (s i).value) ω := by
  apply fixed_action_of_primes
  intro p hp
  refine ⟨fun i => (s i).phase p,?_⟩
  filter_upwards [hs.prime hp] with i hi
  refine ⟨@Signal.unit (s i) p,fun n hn => ?_⟩
  have h := hi n
  simp only [signalAt,ite_eq_right hn.ne',ite_eq_right (Nat.mul_pos hp.pos hn).ne'] at h
  exact h

structure Carrier (X : ℕ → ℝ) (s : ℕ → Signal) (z : ℕ → ℕ → ℂ) : Prop where
  unit : ∀ i n, ‖z i n‖ = 1
  prime : ∀ p : ℕ, p.Prime → ∀ᶠ i in atTop, ∀ n, 0 < n →
    z i (p*n) = ((Chowla.L p:ℂ) / (s i).phase p) * z i n
  slow : Chowla.Tuning.Slow X z

theorem phase_unit (σ : Signal) {p : ℕ} (hp : p.Prime) :
    ‖(Chowla.L p:ℂ) / σ.phase p‖ = 1 := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,Chowla.Law.abs_L_eq hp.pos,
    @Signal.unit σ p,div_one]

theorem ArrayLimit.carrier (hs : ArrayLimit X s) : ∃ z, Carrier X s z := by
  obtain ⟨w,hw,hp,hv⟩ := Chowla.Tuning.slow_solution hs.large
    (fun i p => (Chowla.L p:ℂ) / (s i).phase p) (fun i _ => phase_unit (s i))
  exact ⟨w,hw,hp,hv⟩

theorem Carrier.fixed (h : Carrier X s z) : ∃ ψ, FixedDilations z ψ := by
  apply fixed_action_of_primes
  intro p hp
  refine ⟨fun i => (Chowla.L p:ℂ) / (s i).phase p,?_⟩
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
    ∀ᶠ i in atTop, ∀ n, read (s i) (z i) (p*n) = Chowla.L p * read (s i) (z i) n := by
  filter_upwards [h.prime p hp,hs.prime hp] with i hz hi n
  by_cases hn : n = 0
  · simp [hn,Chowla.Projection.read,signalAt]
  have h₀ : (s i).phase p ≠ 0 := norm_ne_zero_iff.mp (by rw [@Signal.unit (s i) p]; simp)
  have e : z i (p*n) * @signalAt _ (Chowla.Signal.profile (s i)) (p*n) =
      (Chowla.L p:ℂ) * (z i n * @signalAt _ (Chowla.Signal.profile (s i)) n) := by
    rw [hz n (Nat.pos_of_ne_zero hn),hi n]
    field_simp
  rw [Chowla.Projection.read,Chowla.Projection.read,e,Complex.re_ofReal_mul]

theorem Carrier.dilates (h : Carrier X s z) (hs : ArrayLimit X s) :
    Dilates (fun i => read (s i) (z i)) := by
  intro d
  induction d using Nat.recOnMul with
  | zero => simp
  | one => simp [Chowla.L,ArithmeticFunction.liouville_apply]
  | prime p hp => exact fun _ => h.read_prime hs hp
  | mul a b ha hb =>
    intro hd
    obtain ⟨ha',hb'⟩ := show 0 < a ∧ 0 < b from by
      constructor <;> by_contra! hz <;> simp [show _ = 0 from Nat.eq_zero_of_le_zero hz] at hd
    filter_upwards [ha ha',hb hb'] with i h₁ h₂ n
    rw [Nat.mul_assoc,h₁,h₂,Chowla.Law.L_mul,mul_assoc]

end
end AffineElliott
end

-- AffineElliott.RealMoments
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open Chowla (Signal)
open Chowla.Projection (moment projected_moment read_unit)

variable {X : ℕ → ℝ} {s : ℕ → Signal} {z : ℕ → ℕ → ℂ}

def projected (s : ℕ → Signal) (z : ℕ → ℕ → ℂ) (i n : ℕ) : ℂ :=
  Chowla.Projection.read (s i) (z i) n

theorem Carrier.projected_bound (hz : Carrier X s z) (i n : ℕ) :
    ‖projected s z i n‖ ≤ 1 := by
  rw [projected,Complex.norm_real,Real.norm_eq_abs]
  exact read_unit (s i) (hz.unit i) n

theorem Carrier.projected_fixed (hz : Carrier X s z) (hs : ArrayLimit X s) :
    FixedDilations (projected s z) (fun _ d => (Chowla.L d:ℂ)) := by
  intro d hd
  filter_upwards [hz.dilates hs d hd] with i hi
  refine ⟨by rw [Complex.norm_real,Real.norm_eq_abs,Chowla.Law.abs_L_eq hd],fun n _ => ?_⟩
  rw [projected,projected,hi,Complex.ofReal_mul]

theorem projected_sum (s : ℕ → Signal) (z : ℕ → ℕ → ℂ) (i N P a : ℕ)
    (J C : Finset ℕ) :
    (∑ x ∈ Ioc 0 N with x % P = a, mixedTerm (projected s z i) J C x) =
      ((∑ x ∈ Ioc 0 N, (if x % P = a then (1:ℝ) else 0) *
        ∏ j ∈ J, Chowla.Projection.read (s i) (z i) (x+j):ℝ):ℂ) := by
  rw [sum_filter,Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [mixedTerm,projected,Complex.conj_ofReal,ite_self,Complex.ofReal_mul,
    Complex.ofReal_prod]
  split <;> simp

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
  dsimp only [Chowla.Projection.moment] at hi
  rw [Real.dist_eq,sub_zero,abs_div,Nat.abs_cast,
    div_lt_iff₀ (by positivity : 0 < (⌊t * X i⌋₊:ℝ))] at hi
  rw [projected_sum,Complex.norm_real,Real.norm_eq_abs]
  refine hi.le.trans ((mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) he'.le).trans_eq ?_)
  field_simp

end
end AffineElliott
end

-- AffineElliott.Extend
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open Chowla (Signal)
variable {d C M : ℕ} {h : Fin d → ℤ} {X : ℕ → ℝ} {l r : ℕ → ℕ}
    {w f ω z q : ℕ → ℕ → ℂ} {F ψ : ℕ → Fin d → ℕ → ℂ} {s : ℕ → Signal}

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
end AffineElliott
end

-- AffineElliott.Recombine
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open Chowla (Signal signalAt)
variable {d C M : ℕ} {h : Fin d → ℤ} {X : ℕ → ℝ} {l r : ℕ → ℕ}
    {w z : ℕ → ℕ → ℂ} {F ψ : ℕ → Fin d → ℕ → ℂ} {s : ℕ → Signal}

theorem negligible_times_I {g : ℕ → ℂ} (h : negligible X g) :
    negligible X (fun i => Complex.I * g i) := by
  intro ε he
  filter_upwards [h ε he] with i hi
  rw [norm_mul,Complex.norm_I,one_mul]
  exact hi

theorem read_recombine (z : ℕ → ℕ → ℂ) (s : ℕ → Signal) (i n : ℕ) (hn : 0 < n) :
    projected s z i n + Complex.I * projected s (fun j m => -Complex.I * z j m) i n =
      z i n * (s i).value n := by
  simp only [projected,Chowla.Projection.read,signalAt,ite_eq_right hn.ne',
    mul_assoc Complex.I, neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg]
  rw [mul_comm Complex.I,Complex.re_add_im]
  rfl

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
    (shift_bound h (@Signal.bound (s k)) (hF k) (hw k) n)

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
end AffineElliott
end

-- AffineElliott.Translate
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open Chowla (Signal)
variable {d C M H l r : ℕ} {b₀ : ℤ} {b : Fin d → ℤ} {X : ℕ → ℝ}
    {w : ℕ → ℕ → ℂ} {F ψ : ℕ → Fin d → ℕ → ℂ} {s : ℕ → Signal}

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
end AffineElliott
end
