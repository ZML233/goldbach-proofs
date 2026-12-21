import Conjectures.Erdos.Oai14OrderTriple.Kummer
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Log

/-
SPDX-License-Identifier: Apache-2.0
Estimates for a tail of a bounded test.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
lemma rho_integral (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, rho t) = a⁻¹ - b⁻¹ := by
  have he (t : ℝ) (h : t ∈ [[a,b]]) :
      HasDerivAt (fun x : ℝ => -x⁻¹) (rho t) t := by
    rw [Set.uIcc_of_le hab] at h
    have hh := ((hasDerivAt_id' t).inv (ha.trans_le h.1).ne').neg
    simp only [neg_div,neg_neg,one_div] at hh
    exact hh
  rw [integral_eq_sub_of_hasDerivAt he (rho_smooth ha hab).continuousOn.intervalIntegrable]
  ring

lemma Test.against_le (hg : Test g) (ha : 0 < a) (hab : a ≤ b) (hd : 0 ≤ d)
    (hf : ∀ t ∈ Set.Ioc a b, |f t| ≤ d) :
    |against g f a b| ≤ d/a := by
  have h : ∀ᵐ t : ℝ, t ∈ Set.Ioc a b → ‖g t * (f t * rho t)‖ ≤ d*rho t := by
    refine ae_of_all _ fun t ht => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (rho_nonneg t)]
    exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (rho_nonneg _))
      (hg.bound t (ha.trans ht.1))).trans (mul_le_mul_of_nonneg_right (hf t ht) (rho_nonneg _))
  have hi := norm_integral_le_of_norm_le hab h
    ((rho_smooth ha hab).continuousOn.intervalIntegrable.const_mul d)
  rw [Real.norm_eq_abs,intervalIntegral.integral_const_mul,rho_integral ha hab] at hi
  rw [against,div_eq_mul_inv]
  exact hi.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (inv_nonneg.mpr (ha.trans_le hab).le)) hd)

lemma Test.atom_le (hg : Test g) (ha : 0 < a) (hab : a ≤ b) (c u : ℝ) (n : ℕ) :
    |against g (atom c u n) a b| ≤ (Λ n/n)/a := by
  have hd : 0 ≤ Λ n/n := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  refine hg.against_le ha hab hd fun t _ => ?_
  rw [atom,abs_mul,abs_of_nonneg hd]
  exact mul_le_of_le_one_right hd (tooth_bound _)

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Passing the moving cutoff through the sum over prime powers.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
def tail (g : ℝ → ℝ) (c u a b : ℝ) (n : ℕ) :=
  against g (atom c u n) (max a (b/n)) b

lemma tail_le (ha : 0 < a) (hab : a ≤ b) (n : ℕ) : max a (b/n) ≤ b := by
  by_cases hn : n = 0
  · simpa [hn] using And.intro hab (ha.trans_le hab).le
  exact max_le hab (div_le_self (ha.trans_le hab).le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))

lemma tail_each (hg : Test g) (ha : 0 < a) (c u : ℝ) (n : ℕ) :
    Tendsto (fun b => tail g c u a b n) atTop (𝓝 0) := by
  by_cases hn : n=0
  · subst n
    simp [tail,against,atom]
  have ht : Tendsto (fun b : ℝ => b/n) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  have ht' : Tendsto (fun b : ℝ => max a (b/n)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right ..) ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero,Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
      ((tendsto_const_nhds (x:=Λ n/n)).div_atTop ht')
  filter_upwards [eventually_ge_atTop a] with b hab
  exact hg.atom_le (lt_max_of_lt_left ha) (tail_le ha hab n) c u n

lemma tail_limit (hg : Test g) (ha : 0 < a) (hc : 0 < c) (u : ℝ) :
    Tendsto (fun b => ∑' n, tail g c u a b n) atTop (𝓝 0) := by
  obtain ⟨d,hs,hd⟩ := hg.var.bound hc u
  rw [← tsum_zero (α:=ℝ) (β:=ℕ)]
  refine tendsto_tsum_of_dominated_convergence hs (tail_each hg ha c u) ?_
  filter_upwards [eventually_ge_atTop a] with b hab n
  rw [Real.norm_eq_abs]
  exact hd n _ _ (lt_max_of_lt_left ha) (tail_le ha hab n)

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Exact interval decomposition at a moving integral cutoff.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
def clipped (b : ℝ) (n : ℕ) (f : ℝ → ℝ) := (Set.Iic (b/n)).indicator f

lemma clip_inside (ha : 0 < a) (hab : a ≤ b) (hn : n ∈ Ioc 0 ⌊b/a⌋₊) :
    b/n ∈ Set.Icc a b := by
  obtain ⟨hn,h⟩ := mem_Ioc.mp hn
  have hb := ha.trans_le hab
  rw [Nat.le_floor_iff (by positivity),le_div_iff₀ ha] at h
  refine ⟨?_,(le_max_right ..).trans (tail_le ha hab n)⟩
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)),mul_comm]
  exact h

lemma clipped_mul (g f : ℝ → ℝ) (b : ℝ) (n : ℕ) :
    (fun t => g t * (clipped b n f t * rho t)) =
      clipped b n (fun t => g t * (f t * rho t)) := by
  funext t
  simp only [clipped,Set.indicator]
  split <;> simp

lemma cut_tail (hg : Test g) (hc : 0 < c) (u : ℝ) (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    tail g c u a b n =
      against g (atom c u n) a b - if n ∈ Ioc 0 ⌊b/a⌋₊ then
        against g (clipped b n (atom c u n)) a b else 0 := by
  split_ifs with hn
  · have h := clip_inside ha hab hn
    unfold tail against
    rw [max_eq_right h.1,clipped_mul]
    have he := hg.var.ii ha hab (weighted_int ha hab (atom_piece hc u a b n).ii)
    rw [clipped,show Set.Iic (b/n) = {t | t ≤ b/n} by rfl,intervalIntegral.integral_indicator h,eq_sub_iff_add_eq,add_comm]
    refine integral_add_adjacent_intervals (he.mono_set ?_) (he.mono_set ?_)
    · rw [Set.uIcc_of_le h.1,Set.uIcc_of_le hab]
      exact Set.Icc_subset_Icc_right h.2
    · rw [Set.uIcc_of_le h.2,Set.uIcc_of_le hab]
      exact Set.Icc_subset_Icc_left h.1
  · have h : b/n ≤ a := by
      by_cases hz : n=0
      · simpa [hz] using ha.le
      have hb := ha.trans_le hab
      rw [mem_Ioc,Nat.le_floor_iff (by positivity),le_div_iff₀ ha] at hn
      rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)),mul_comm]
      exact (lt_of_not_ge (fun he => hn ⟨Nat.pos_of_ne_zero hz,he⟩)).le
    rw [tail,max_eq_left h,sub_zero]

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Clipping equivalence and integrability for a finite prime sum.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
variable {p : ℕ → ℝ → ℝ}
def moving (p : ℕ → ℝ → ℝ) (b t : ℝ) := ∑ n ∈ Ioc 0 ⌊b/t⌋₊, p n t

lemma moving_eq (p : ℕ → ℝ → ℝ) (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b) :
    moving p b t = ∑ n ∈ Ioc 0 ⌊b/a⌋₊, clipped b n (p n) t := by
  have ht := ha.trans_le hat
  have hb := ht.trans_le htb
  have h (n : ℕ) (hn : 0 < n) : t ≤ b/n ↔ n ≤ ⌊b/t⌋₊ := by
    rw [Nat.le_floor_iff (by positivity),le_div_iff₀ ht,
      le_div_iff₀ (by positivity : 0 < (n:ℝ)),mul_comm t]
  have e : (Ioc 0 ⌊b/a⌋₊).filter (fun n : ℕ => t ≤ b/n) = Ioc 0 ⌊b/t⌋₊ := by
    have he := Nat.floor_mono (div_le_div_of_nonneg_left hb.le ha hat)
    ext n
    simp only [mem_filter,mem_Ioc]
    by_cases hn : 0 < n
    · rw [h n hn];omega
    · tauto
  simp only [clipped,Set.indicator,Set.mem_Iic,← sum_filter,e,moving]

lemma moving_int (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ n ∈ Ioc 0 ⌊b/a⌋₊, IntervalIntegrable (p n) volume a b) :
    IntervalIntegrable (moving p b) volume a b := by
  refine (ii_of_sum (p:=fun n => clipped b n (p n)) (s:=Ioc 0 ⌊b/a⌋₊)
    (fun n hn => ii_ind (h n hn) measurableSet_Iic)).congr ?_
  rw [Set.uIoc_of_le hab]
  exact fun t ht => (moving_eq p ha ht.1.le ht.2).symm

lemma moving_integral (hg : Test g) (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ n ∈ Ioc 0 ⌊b/a⌋₊, IntervalIntegrable (p n) volume a b) :
    against g (moving p b) a b =
      ∑ n ∈ Ioc 0 ⌊b/a⌋₊, against g (clipped b n (p n)) a b := by
  unfold against
  rw [← integral_finsetSum (f:=fun n t => g t * (clipped b n (p n) t * rho t))
    (fun n hn => hg.var.ii ha hab (weighted_int ha hab
      (ii_ind (h n hn) measurableSet_Iic)))]
  refine int_congr hab fun t ht => ?_
  simp only [moving_eq p ha ht.1.le ht.2,sum_mul,mul_sum]

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
The Kummer approximation with the exact moving prime cutoff.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
def vibration (c u b t : ℝ) := kernel (c*t+u) - moving (atom c u) b t

lemma vibration_identity (hg : Test g) (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (u : ℝ) :
    (∑' n, tail g c u a b n) = against g (vibration c u b) a b := by
  let s := Ioc 0 ⌊b/a⌋₊
  have h (n : ℕ) (_ : n ∈ s) := (atom_piece hc u a b n).ii
  have hr : HasSum (fun n => if n ∈ s then
      against g (clipped b n (atom c u n)) a b else 0)
      (against g (moving (atom c u) b) a b) := by
    rw [moving_integral hg ha hab h]
    have he := hasSum_sum_of_ne_finset_zero (s:=s) (L:=SummationFilter.unconditional ℕ)
      (f:=fun n => if n ∈ s then against g (clipped b n (atom c u n)) a b else 0)
      (fun n hn => ite_eq_right_iff.mpr (fun h => (hn h).elim))
    convert he using 1
    exact sum_congr rfl fun _ hn => (ite_eq_left_iff.mpr (fun h => (h hn).elim)).symm
  unfold vibration
  rw [against_sub hg ha hab (kernel_scaled hc.ne' u a b).ii (moving_int ha hab h)]
  exact (((hg.var.series hc u ha hab).sub hr).congr_fun
    (fun n => cut_tail hg hc u ha hab n)).tsum_eq

lemma weak_vibration (hc : 0 < c) (u : ℝ) : Weak (vibration c u) where
  ii {a b} ha hab := (kernel_scaled hc.ne' u a b).ii.sub
    (moving_int ha hab (fun n _ => (atom_piece hc u a b n).ii))
  lim {_g} hg {a} ha := (tail_limit hg ha hc u).congr'
    ((eventually_ge_atTop a).mono fun _ => fun hb => vibration_identity hg ha hb hc u)

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Cesàro majorants for errors expressed in the ratio of the two frequencies.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
lemma Fades.ii_div (hf : Fades f) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => f (b/t)) volume a b := by
  refine reciprocal_int ha hab (ha.trans_le hab) ?_
  rw [div_self (ha.trans_le hab).ne']
  exact hf.ii le_rfl ((one_le_div ha).mpr hab)

lemma Fades.vanish (hf : Fades f) (ha : 0 < a) :
    Tendsto (fun b => ∫ t in a..b, f (b/t) * rho t) atTop (𝓝 0) := by
  have h := (hf.avg.comp (tendsto_id.atTop_div_const ha)).div_const a
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop a] with b hb
  rw [reciprocal ha hb (ha.trans_le hb),div_self (ha.trans_le hb).ne']
  simp only [Function.comp_apply,id_eq,div_div_eq_mul_div]
  rw [div_right_comm,mul_div_cancel_right₀ _ ha.ne']

lemma weak_bound (p : ℝ → ℝ → ℝ) (hf : Fades f)
    (hp : ∀ ⦃a b⦄, 0 < a → a ≤ b → IntervalIntegrable (p b) volume a b)
    (he : ∀ a, 0 < a → ∀ᶠ b in atTop, ∀ᵐ t : ℝ, t ∈ Set.Ioc a b → |p b t| ≤ f (b/t)) :
    Weak p where
  ii := hp
  lim {g} hg {a} ha := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (hf.vanish ha)
    filter_upwards [eventually_ge_atTop a,he a ha] with b hab hb
    refine norm_integral_le_of_norm_le hab ?_ (weighted_int ha hab (hf.ii_div ha hab))
    filter_upwards [hb] with t ht ht'
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (rho_nonneg t)]
    refine (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (rho_nonneg t))
      (hg.bound t (ha.trans ht'.1))).trans ?_
    exact mul_le_mul_of_nonneg_right (ht ht') (rho_nonneg t)

lemma Fades.weak (hf : Fades f) : Weak (fun b t => f (b/t)) :=
  weak_bound _ hf.abs (fun _ _ ha hab => hf.ii_div ha hab)
    (fun _ _ => Eventually.of_forall fun _ => ae_of_all _ fun _ _ => le_rfl)

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Constant and linear errors from the floor moments.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
lemma weak_constant (hf : Tendsto f atTop (𝓝 0)) : Weak (fun b _ => f b) where
  ii {_ _} _ _ := intervalIntegrable_const
  lim {g} hg {a} ha := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h := hf.abs.div_const a
    rw [abs_zero,zero_div] at h
    simp only [sub_zero,Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h
    filter_upwards [eventually_ge_atTop a] with b hab
    exact hg.against_le ha hab (abs_nonneg _) (fun _ _ => le_rfl)

lemma weak_linear (hf : ∀ᶠ b in atTop, |f b| ≤ c/b) :
    Weak (fun b t => f b*t) := by
  have h : Fades (fun x : ℝ => c/x) :=
    ⟨fun {_ _} ha hab => (div_smooth (zero_lt_one.trans_le ha) hab c).intervalIntegrable,
     tendsto_const_nhds.div_atTop tendsto_id⟩
  refine weak_bound _ h (fun _ _ _ _ => (continuous_const.mul continuous_id').intervalIntegrable ..)
    (fun a ha => ?_)
  filter_upwards [hf] with b hb
  refine ae_of_all _ fun t ht => ?_
  rw [abs_mul,abs_of_pos (ha.trans ht.1),div_div_eq_mul_div,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hb (ha.trans ht.1).le

lemma mass_mono : Monotone Mertens.mass := by
  intro a b h
  rw [← sub_nonneg,Mertens.mass_diff h]
  exact sum_nonneg fun _ _ => mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg

lemma fades_mass : Fades (fun x => Mertens.mass x - log x + eulerMascheroniConstant) where
  ii {_ _} ha hab := by
    refine (mass_mono.intervalIntegrable.sub ?_).add intervalIntegrable_const
    exact ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hab]
      exact continuousOn_id.log (fun _ ht => (zero_lt_one.trans_le (ha.trans ht.1)).ne'))
  lim := by simpa using Mertens.mass_limit.add_const eulerMascheroniConstant

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
An integrable majorant for both signs of the logarithmic cutoff error.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
lemma ratio_log_int (a b x : ℝ) :
    IntervalIntegrable (fun t => log (1+x/t)) volume a b := by
  have h : IntervalIntegrable (fun t => log (t+x)) volume a b := by
    simpa only [add_sub_cancel_right] using
      (intervalIntegrable_log' (a:=a+x) (b:=b+x)).comp_add_right x
  refine (h.sub intervalIntegrable_log').congr_ae ?_
  have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  have h1 : ∀ᵐ t : ℝ, t ≠ -x := by simp [ae_iff]
  filter_upwards [ae_restrict_of_ae h0,ae_restrict_of_ae h1] with t ht hn
  have hp : t+x ≠ 0 := by simpa only [ne_eq,← eq_neg_iff_add_eq_zero] using hn
  simp only [← log_div hp ht,add_div,div_self ht]

lemma ratio_log (x : ℝ) : Fades (fun t => |log (1+x/t)|) := by
  refine Fades.abs ⟨fun {_ _} _ _ => ratio_log_int _ _ x,?_⟩
  have h := (tendsto_const_nhds (x:=x)).div_atTop (show Tendsto (fun t : ℝ => t)
    atTop atTop from tendsto_id)
  simpa using (h.const_add 1).log (by norm_num : (1:ℝ)+0 ≠ 0)

def edge (x : ℝ) := (|log (1 - 1/x)| + |log (1+1/x)|)/2

lemma edge_fades : Fades edge := by
  have hn : Fades (fun t => |log (1-1/t)|) := by
    simpa only [neg_div,sub_eq_add_neg] using ratio_log (-1)
  exact ⟨fun {_ _} ha hab => ((hn.ii ha hab).add ((ratio_log 1).ii ha hab)).div_const 2,
    by simpa only [zero_add,zero_div] using! (hn.lim.add (ratio_log 1).lim).div_const 2⟩

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Harmonic and logarithmic sums for a finite collection of rays.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
lemma harmonic_sum (n : ℕ) : ∑ i ∈ Ioc 0 n, (i:ℝ)⁻¹ = (harmonic n:ℝ) := by
  rw [harmonic_eq_sum_Icc,show Icc 1 n = Ioc 0 n by ext i; simp [Nat.succ_le_iff] ]
  simp

lemma factorial_sum (n : ℕ) : ∑ i ∈ Ioc 0 n, log i = log (n.factorial:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le _),ih,Nat.factorial_succ,Nat.cast_mul,
      log_mul (by positivity) (by positivity),add_comm]

def logMoment (c b : ℝ) := Mertens.cost (c*b)
def targetB (c b : ℝ) := c*b - log (c*b)/2 - log (2*π)/2

lemma weak_logmoment (hc : 0 < c) :
    Weak (fun b _ => logMoment c b-targetB c b) := by
  apply weak_constant
  have ht : Tendsto (fun b : ℝ => c*b) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  have he := (Mertens.cost_limit.comp ht).add_const (log (2*π)/2)
  rw [neg_add_cancel] at he
  refine he.congr (fun b => ?_)
  simp only [Function.comp_apply,logMoment,targetB]
  ring

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Quantitative remainder of the first floor moment.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
lemma harmonic_error (hx : 2 ≤ x) :
    |(harmonic ⌊x⌋₊ : ℝ) - log x - eulerMascheroniConstant| ≤ 2/x := by
  let n := ⌊x⌋₊
  have hx' : 0 < x := by linarith
  have hn : 0 < n := Nat.floor_pos.mpr (by linarith)
  have hn' : 0 < (n:ℝ) := by positivity
  have h1 := eulerMascheroniSeq_lt_eulerMascheroniConstant n
  have h2 := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  simp only [eulerMascheroniSeq] at h1
  simp only [eulerMascheroniSeq',hn.ne',ite_false] at h2
  have hl : (n:ℝ) ≤ x := Nat.floor_le hx'.le
  have hu : x < (n:ℝ)+1 := Nat.lt_floor_add_one x
  have hb : log ((n:ℝ)+1) - log n ≤ 2/x := by
    have hw := log_le_sub_one_of_pos (div_pos (by positivity : 0 < (n:ℝ)+1) hn')
    rw [log_div (by positivity) hn'.ne',add_div,div_self hn'.ne',add_sub_cancel_left] at hw
    exact hw.trans ((div_le_div_iff₀ hn' hx').mpr (by linarith))
  change |(harmonic n : ℝ) - log x - eulerMascheroniConstant| ≤ _
  rw [abs_le]
  constructor <;> linarith [log_le_log hn' hl,log_le_log hx' hu.le]

def lengthMoment (c b : ℝ) := c * (harmonic ⌊c*b⌋₊:ℝ) - ⌊c*b⌋₊/b
def targetR (c b : ℝ) := c*(log (c*b) + eulerMascheroniConstant - 1)

lemma length_error (hc : 0 < c) (hb : 0 < b) (h : 2 ≤ c*b) :
    |lengthMoment c b - targetR c b| ≤ 3/b := by
  have h1 := mul_le_mul_of_nonneg_left (harmonic_error h) hc.le
  rw [← abs_of_pos hc,← abs_mul] at h1
  simp only [abs_of_pos hc] at h1
  have h2 : |c*((harmonic ⌊c*b⌋₊:ℝ)-log (c*b)-eulerMascheroniConstant)| ≤ 2/b := by
    convert h1 using 1
    field_simp
  have h3 : ⌊c*b⌋₊/b ≤ c := (div_le_iff₀ hb).mpr (Nat.floor_le (by positivity))
  have h4 : c < (⌊c*b⌋₊:ℝ)/b + 1/b := by
    rw [← add_div,lt_div_iff₀ hb];exact Nat.lt_floor_add_one _
  rw [lengthMoment,targetR,abs_le]
  rw [abs_le] at h2
  have he : 0 ≤ 1/b := by positivity
  simp only [div_eq_mul_inv] at h2 h3 h4 he ⊢
  constructor <;> linarith

lemma weak_length (hc : 0 < c) :
    Weak (fun b t => (lengthMoment c b-targetR c b)*t) := by
  refine weak_linear (c:=3) ?_
  filter_upwards [eventually_gt_atTop (2/c)] with b hb
  exact length_error hc (lt_trans (by positivity) hb)
    (by rw [mul_comm];exact ((div_lt_iff₀ hc).mp hb).le)

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Exact moment formulae including the terminal jump.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
lemma simple_floor_int (hc : 0 < c) (ha : 0 < a) (hab : a ≤ b)
    (hl : a ≤ 1/c) (hf : IntervalIntegrable f volume a b) :
    (∫ t in a..b, stair c 0 t * f t) =
      ∑ n ∈ Ioc 0 ⌊c*b⌋₊, ∫ t in (n:ℝ)/c..b, f t := by
  have he := (stair_expansion hc (u:=0) ⟨le_rfl,zero_lt_one⟩
    (ha.trans_le hab)).integral ha.le hab hf
  refine he.trans ?_
  let s := Ioc 0 ⌊c*b+0⌋₊
  change (∑ n : ↥s, (1:ℝ) * ∫ t in max a (jump c 0 n.val)..b, f t) = _
  simp only [one_mul,jump,sub_zero]
  rw [Finset.sum_coe_sort s (fun n => ∫ t in max a (n/c)..b, f t)]
  unfold s
  rw [add_zero]
  refine sum_congr rfl fun n hn => ?_
  have hp : (1:ℝ) ≤ n := by exact_mod_cast (mem_Ioc.mp hn).1
  rw [max_eq_right (hl.trans (div_le_div_of_nonneg_right hp hc.le))]

lemma length_formula (hc : 0 < c) (ha : 0 < a) (hab : a ≤ b) (hl : a ≤ 1/c) :
    (∫ t in a..b, stair c 0 t * rho t) = lengthMoment c b := by
  rw [simple_floor_int hc ha hab hl (rho_smooth ha hab).continuousOn.intervalIntegrable]
  calc
    _ = ∑ i ∈ Ioc 0 ⌊c*b⌋₊, (c * (i:ℝ)⁻¹ - b⁻¹) := by
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨h1,h2⟩ := mem_Ioc.mp hi
      have hb := ha.trans_le hab
      rw [Nat.le_floor_iff (by positivity),mul_comm] at h2
      rw [rho_integral (div_pos (by positivity) hc) ((div_le_iff₀ hc).mpr h2),inv_div,
        div_eq_mul_inv]
    _ = _ := by
      rw [sum_sub_distrib,← mul_sum,harmonic_sum,sum_const,Nat.card_Ioc,tsub_zero,
        nsmul_eq_mul,lengthMoment,div_eq_mul_inv]

lemma log_formula (hc : 0 < c) (ha : 0 < a) (hab : a ≤ b) (hl : a ≤ 1/c) :
    (∫ t in a..b, stair c 0 t * t⁻¹) = logMoment c b := by
  rw [simple_floor_int hc ha hab hl (Mertens.inv_int ha hab)]
  calc
    _ = ∑ i ∈ Ioc 0 ⌊c*b⌋₊, (log (c*b) - log i) := by
      refine sum_congr rfl fun i hi => ?_
      have h1 := (mem_Ioc.mp hi).1
      have hb := ha.trans_le hab
      rw [integral_inv_of_pos (div_pos (by positivity) hc) hb,div_div_eq_mul_div,mul_comm b c,
        log_div (by positivity) (by positivity)]
    _ = _ := by
      rw [sum_sub_distrib,factorial_sum,sum_const,Nat.card_Ioc,tsub_zero,nsmul_eq_mul]
      rfl

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Logarithmic products on either side of a nonintegral frequency.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
lemma frac_sub (hx : 0 ≤ x) : Int.fract x = x - (⌊x⌋₊:ℝ) := by
  rw [Int.fract,← Int.natCast_floor_eq_floor hx,Int.cast_natCast]

lemma frac_pos (hx : 0 ≤ x) (hf : 0 < Int.fract x) : (⌊x⌋₊:ℝ) < x := by
  simpa only [frac_sub hx,sub_pos] using hf

lemma sum_rising (hmn : m ≤ n) (hx : x < (m:ℝ)+1) :
    ∑ j ∈ Ioc m n, log (j-x) = lg (n+1-x) - lg (m+1-x) := by
  induction n,hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have h : (m:ℝ) ≤ n := by exact_mod_cast hmn
    rw [Finset.sum_Ioc_succ_top hmn,ih,Nat.cast_add_one,
      show (n:ℝ)+1+1-x = (n+1-x)+1 by ring,lg_step (by linarith : 0 < n+1-x)]
    ring

lemma sum_falling (hx : (n:ℝ) < x) :
    ∑ j ∈ Ioc 0 n, log (x-j) = lg x - lg (x-n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add_one] at hx
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le _),ih (by linarith),Nat.cast_add_one,
      show x-n = x-(n+1)+1 by ring,lg_step (sub_pos.mpr hx)]
    ring

def fac (u : ℝ) (m : ℕ) := lg (m+1-u) - lg (1-u)

lemma fac_sum (hu : u < 1) (m : ℕ) :
    (∑ j ∈ Ioc 0 m, log (j-u)) = fac u m := by
  simpa [fac] using sum_rising (Nat.zero_le m) (x:=u) (by simpa)

lemma fac_zero (m : ℕ) : fac 0 m = log (m.factorial : ℝ) := by
  rw [← fac_sum zero_lt_one]
  simp only [sub_zero,factorial_sum]

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Separating the two signs at the test frequency.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
def pm (m j : ℕ) : ℝ := if j ≤ m then 1 else -1

lemma signed_split (h : m ≤ n) (f : ℕ → ℝ) :
    ∑ j ∈ Ioc 0 n, pm m j * f j = (∑ j ∈ Ioc 0 m, f j) - ∑ j ∈ Ioc m n, f j := by
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) h,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  · exact sum_congr rfl fun _ hj => by simp [pm,(mem_Ioc.mp hj).2]
  · exact sum_congr rfl fun _ hj => by simp [pm,not_le.mpr (mem_Ioc.mp hj).1]

lemma signed_alt (h : m ≤ n) (f : ℕ → ℝ) :
    ∑ j ∈ Ioc 0 n, pm m j * f j = 2*(∑ j ∈ Ioc 0 m, f j) - ∑ j ∈ Ioc 0 n, f j := by
  rw [signed_split h,← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) h]
  ring

lemma signed_count (h : m ≤ n) (x : ℝ) :
    (∑ j ∈ Ioc 0 n, pm m j * x) = (2*m-n)*x := by
  rw [signed_alt h (fun _ => x)]
  simp only [sum_const,Nat.card_Ioc,tsub_zero,nsmul_eq_mul]
  ring

lemma signed_logs (hx : 0 ≤ x) (hf : 0 < Int.fract x) (hn : ⌊x⌋₊ ≤ n) :
    (∑ j ∈ Ioc 0 n, pm ⌊x⌋₊ j * log (x-j)) =
      lg x-lg (Int.fract x) - lg (n+1-x) + lg (1-Int.fract x) := by
  rw [signed_split hn (fun j => log (x-j)),sum_falling (frac_pos hx hf)]
  have e : ∀ j : ℕ, log (x-j) = log (j-x) := fun j => by rw [← neg_sub,log_neg_eq_log]
  simp only [e]
  rw [sum_rising hn (Nat.lt_floor_add_one x),frac_sub hx,show 1-(x-⌊x⌋₊) =
    (⌊x⌋₊:ℝ)+1-x by ring]
  ring

lemma signed_fac (h : m ≤ n) (hu : u < 1) :
    (∑ j ∈ Ioc 0 n, pm m j * log (j-u)) = 2 * fac u m - fac u n := by
  rw [signed_alt h (fun j => log (j-u)),fac_sum hu,fac_sum hu]

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
The endpoint derivative of the even logarithmic kernel.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
def slopeLog (x : ℝ) := if 0 < x then 1+log x else -(1+log x)

lemma slope_pos (hx : 0 < x) : slopeLog x = 1+log x := by simp [slopeLog,hx]
lemma slope_neg (hx : x < 0) : slopeLog x = -(1+log x) := by
  simp [slopeLog,not_lt.mpr hx.le]

lemma slope_ratio (ht : 0 < t) (hx : 0 < x) (hy : y ≠ 0) :
    slopeLog (y / (x*t)) =
      (if 0 < y then 1 else -1 : ℝ) * (1+log t⁻¹ + log y - log x) := by
  have h : 0 < x*t := by positivity
  simp only [slopeLog,lt_div_iff₀ h,zero_mul,log_div hy h.ne',log_mul hx.ne' ht.ne',log_inv]
  split <;> ring

lemma sign_frequency (hx : 0 ≤ x) (hf : 0 < Int.fract x) (j : ℕ) :
    x-j ≠ 0 ∧ (if 0 < x-j then 1 else -1 : ℝ) = pm ⌊x⌋₊ j := by
  by_cases hj : j ≤ ⌊x⌋₊
  · have h := sub_pos.mpr ((Nat.cast_le.mpr hj).trans_lt (frac_pos hx hf))
    simp [h.ne',h,pm,hj]
  · have h := sub_neg.mpr ((Nat.floor_lt hx).mp (not_le.mp hj))
    simp [h.ne,not_lt.mpr h.le,pm,hj]

lemma face_forward (hc : 0 < c) (hu : u ∈ Set.Ico (0:ℝ) 1)
    (ht : 0 < t) (hf : 0 < Int.fract (c*t+u)) (hj : 0 < j) :
    slopeLog ((jump c u j)⁻¹ - t⁻¹) =
      pm ⌊c*t+u⌋₊ j * (1+log t⁻¹ + log (c*t+u-j) - log (j-u)) := by
  have h := sign_frequency (show 0 ≤ c*t+u from add_nonneg (by positivity) hu.1) hf j
  have hj' : 0 < (j:ℝ)-u := sub_pos.mpr (hu.2.trans_le (by exact_mod_cast hj))
  rw [show (jump c u j)⁻¹ - t⁻¹ = (c*t+u-j)/((j-u)*t) by
    rw [jump,inv_div];field_simp;ring,slope_ratio ht hj' h.1,h.2]

lemma face_reverse (hc : 0 < c) (hv : v < 1) (ht : 0 < t) (hj : 0 < j) :
    slopeLog ((jump c v j)⁻¹ + t⁻¹) =
      1+log t⁻¹ + log (j-(v-c*t)) - log (j-v) := by
  have h : 0 < (j:ℝ)-v := sub_pos.mpr (hv.trans_le (by exact_mod_cast hj))
  have hy : 0 < (j:ℝ)-(v-c*t) := by linarith [mul_pos hc ht]
  rw [show (jump c v j)⁻¹ + t⁻¹ = (j-(v-c*t))/((j-v)*t) by
    rw [jump,inv_div];field_simp;ring,slope_ratio ht h hy.ne']
  simp [hy]

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Endpoint sums over all rays under a floor.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
def fore (c u b t : ℝ) :=
  ∑ j ∈ Ioc 0 ⌊c*b+u⌋₊, slopeLog ((jump c u j)⁻¹ - t⁻¹)

def aft (c v b t : ℝ) :=
  ∑ j ∈ Ioc 0 ⌊c*b+v⌋₊, slopeLog ((jump c v j)⁻¹ + t⁻¹)

lemma fore_eq (hc : 0 < c) (hu : u ∈ Set.Ico (0:ℝ) 1) (ht : 0 < t) (htb : t ≤ b)
    (hf : 0 < Int.fract (c*t+u)) :
    fore c u b t = (2*stair c u t - stair c u b)*(1+log t⁻¹) +
      (lg (c*t+u)-lg (Int.fract (c*t+u))-lg (stair c u b+1-(c*t+u))+
      lg (1-Int.fract (c*t+u))) - (2*fac u ⌊c*t+u⌋₊ - fac u ⌊c*b+u⌋₊) := by
  have he : ⌊c*t+u⌋₊ ≤ ⌊c*b+u⌋₊ := Nat.floor_mono (by gcongr)
  have hx : 0 ≤ c*t+u := add_nonneg (by positivity) hu.1
  calc
    _ = ∑ j ∈ Ioc 0 ⌊c*b+u⌋₊,
        pm ⌊c*t+u⌋₊ j * (1+log t⁻¹ + log (c*t+u-j) - log (j-u)) :=
          sum_congr rfl (fun _ hj => face_forward hc hu ht hf (mem_Ioc.mp hj).1)
    _ = _ := by
      simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
      rw [signed_count he,signed_count he,signed_logs hx hf he,signed_fac he hu.2]
      unfold stair
      ring

lemma aft_eq (hc : 0 < c) (hv : v < 1) (ht : 0 < t) (b : ℝ) :
    aft c v b t = stair c v b * (1+log t⁻¹) +
      fac (v-c*t) ⌊c*b+v⌋₊ - fac v ⌊c*b+v⌋₊ := by
  calc
    _ = ∑ j ∈ Ioc 0 ⌊c*b+v⌋₊,
        (1+log t⁻¹ + log (j-(v-c*t)) - log (j-v)) :=
          sum_congr rfl (fun _ hj => face_reverse hc hv ht (mem_Ioc.mp hj).1)
    _ = _ := by
      rw [sum_sub_distrib,sum_add_distrib,fac_sum (by linarith [mul_pos hc ht] : v-c*t < 1),
        fac_sum hv,sum_const,Nat.card_Ioc,tsub_zero,nsmul_eq_mul]
      rfl

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Linear endpoint terms, including the reflected side.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
def mirror (u : ℝ) := if u=0 then 0 else 1-u
lemma mirror_mem (hu : u ∈ Set.Ico (0:ℝ) 1) : mirror u ∈ Set.Ico (0:ℝ) 1 := by
  rcases hu with ⟨h,k⟩
  unfold mirror
  split
  · exact ⟨le_rfl,zero_lt_one⟩
  · rename_i hn
    exact ⟨(sub_nonneg.mpr k.le),sub_lt_self _ (h.lt_of_ne (Ne.symm hn))⟩
lemma mirror_zero : mirror 0 = 0 := by simp [mirror]

lemma near_slope (ht : 0 < t) (htb : t < b) :
    slopeLog (b⁻¹ - t⁻¹) = -(1 + log t⁻¹ + log (1-t/b)) := by
  have hb := ht.trans htb
  have he : 0 < 1-t/b := sub_pos.mpr ((div_lt_one hb).mpr htb)
  have hi : b⁻¹ < t⁻¹ := by simpa only [one_div] using one_div_lt_one_div_of_lt ht htb
  rw [slope_neg (sub_neg.mpr hi),show b⁻¹ - t⁻¹ = - (t⁻¹*(1-t/b)) by field_simp;ring,
    log_neg_eq_log,log_mul (by positivity) he.ne',add_assoc]

lemma far_slope (ht : 0 < t) (hb : 0 < b) :
    slopeLog (b⁻¹ + t⁻¹) = 1 + log t⁻¹ + log (1+t/b) := by
  rw [slope_pos (by positivity : 0 < b⁻¹+t⁻¹),
    show b⁻¹+t⁻¹ = t⁻¹*(1+t/b) by field_simp;ring,log_mul (by positivity) (by positivity), add_assoc]

def rowJ (c u b t : ℝ) :=
  (log t⁻¹ + 1 - offset) * stair c u t -
    (fore c u b t - stair c u b * slopeLog (b⁻¹-t⁻¹) +
      aft c (mirror u) b t - stair c (mirror u) b * slopeLog (b⁻¹+t⁻¹))/2

def lowJ (u y : ℝ) :=
  (lg (1-u) - lg (y+u) + lg (1-(mirror u-y)) - lg (1-mirror u))/2

def fringe (c u b t : ℝ) :=
  (-stair c u b * log (1-t/b) + stair c (mirror u) b * log (1+t/b))/2

def upperJ (c u b t : ℝ) :=
  (lg (stair c u b+1-(c*t+u)) - lg (stair c u b+1-u) -
    lg (stair c (mirror u) b+1-(mirror u-c*t)) +
    lg (stair c (mirror u) b+1-mirror u))/2

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Identity for the archimedean contribution of a single shifted floor.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
lemma kernel_split (hx : 0 ≤ x) :
    kernel x = (lg (Int.fract x) - lg (1-Int.fract x))/2 -
      offset*(1/2-x+⌊x⌋₊) := by
  unfold kernel oddPart
  rw [frac_sub hx]
  ring

def basisJ (c u t : ℝ) :=
  -offset * (c*t+u-1/2) + fac u ⌊c*t+u⌋₊ + kernel (c*t+u) + lowJ u (c*t)

lemma row_formula (hc : 0 < c) (hu : u ∈ Set.Ico (0:ℝ) 1)
    (ht : 0 < t) (htb : t < b) (hf : 0 < Int.fract (c*t+u)) :
    rowJ c u b t = basisJ c u t + upperJ c u b t + fringe c u b t := by
  have hx : 0 ≤ c*t+u := add_nonneg (by positivity) hu.1
  rw [rowJ,fore_eq hc hu ht htb.le hf,aft_eq hc (mirror_mem hu).2 ht,
    near_slope ht htb,far_slope ht (ht.trans htb),basisJ,kernel_split hx]
  unfold lowJ upperJ fringe fac stair
  ring

lemma low_zero (hy : 0 < y) : lowJ 0 y = log y / 2 := by
  rw [lowJ,mirror_zero,sub_zero,add_zero,show 1-(0-y) = y+1 by ring,lg_step hy]
  ring

lemma low_ne (hu : u ≠ 0) (y : ℝ) :
    lowJ u y = (lg (1-u) - lg u)/2 := by
  simp only [lowJ,mirror,hu,ite_false,sub_sub_cancel, show 1-(1-u-y) = y+u by ring]
  ring

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
A common logarithmic majorant for the two remainder terms.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
def netJ (c u b t : ℝ) :=
  (defectJ c u b t - defectJ c (mirror u) b (-t))/2

lemma net_bound (hc : 0 < c) (hu : u ∈ Set.Ico (0:ℝ) 1)
    (ht : 0 < t) (htb : t < b) : |netJ c u b t| ≤ edge (b/t) := by
  rw [netJ,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),edge,one_div,inv_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (abs_sub ..).trans (add_le_add (defect_bound hc (ht.trans htb) hu.1 htb)
    (defect_other hc (ht.trans htb) (mirror_mem hu).1 ht))

def smoothJ (c b t : ℝ) :=
  c*(entropy (b-t)-entropy (b+t))/2 - c*t*log c

lemma upperJ_eq (hc : 0 < c) (u : ℝ) (ht : 0 < t) (htb : t < b) :
    upperJ c u b t = smoothJ c b t + netJ c u b t := by
  have hb := ht.trans htb
  unfold upperJ smoothJ netJ defectJ
  rw [sub_neg_eq_add,entropy_scale hc (sub_pos.mpr htb),entropy_scale hc (add_pos hb ht),
    mul_neg,← sub_eq_add_neg,add_comm u (c*t)]
  ring

lemma final_row (hc : 0 < c) (hu : u ∈ Set.Ico (0:ℝ) 1)
    (ht : 0 < t) (htb : t < b) (hf : 0 < Int.fract (c*t+u)) :
    rowJ c u b t = basisJ c u t + smoothJ c b t + netJ c u b t + fringe c u b t := by
  rw [row_formula hc hu ht htb hf,upperJ_eq hc _ ht htb]; ring

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
The absolute logarithmic kernel as a primitive across the origin.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
def hinge (x : ℝ) := |x| * log x

lemma slope_piece_zero (x : ℝ) : Piece slopeLog hinge 0 x := by
  have h (a b : ℝ) : IntervalIntegrable (fun t => 1+log t) volume a b :=
    intervalIntegrable_const.add intervalIntegrable_log'
  rcases le_total 0 x with hx|hx
  · have e : Set.EqOn (fun t => 1+log t) slopeLog (Ι 0 x) := by
      rw [Set.uIoc_of_le hx]
      exact fun t ht => (slope_pos ht.1).symm
    refine ⟨(h _ _).congr e,?_⟩
    rw [← int_congr hx (f:=fun t => 1+log t)
      (fun t ht => (slope_pos ht.1).symm),intervalIntegral.integral_add
      intervalIntegrable_const intervalIntegrable_log',intervalIntegral.integral_const,
      integral_log,smul_eq_mul,hinge,hinge,abs_of_nonneg hx]
    ring
  · have e : Set.EqOn (fun t => -(1+log t)) slopeLog (Ι x 0) := by
      rw [Set.uIoc_of_le hx]
      intro t ht
      simp [slopeLog,not_lt.mpr ht.2]
    apply Piece.symm
    refine ⟨(h _ _).neg.congr e,?_⟩
    rw [← int_congr hx (f:=fun t => -(1+log t))
      (fun t ht => by simp [slopeLog,not_lt.mpr ht.2]),intervalIntegral.integral_neg,
      intervalIntegral.integral_add intervalIntegrable_const intervalIntegrable_log',
      intervalIntegral.integral_const,integral_log,smul_eq_mul,hinge,hinge,abs_of_nonpos hx]
    ring

lemma slope_piece (a b : ℝ) : Piece slopeLog hinge a b :=
  (slope_piece_zero a).symm.trans (slope_piece_zero b)

lemma slope_plus (x a b : ℝ) : IntervalIntegrable
    (fun t => slopeLog (x+t)) volume a b := by
  simpa only [add_sub_cancel_left] using ((slope_piece (x+a) (x+b)).ii.comp_add_left x)

lemma slope_minus (x a b : ℝ) : IntervalIntegrable
    (fun t => slopeLog (x-t)) volume a b := by
  simpa only [sub_sub_cancel] using ((slope_piece (x-a) (x-b)).ii.comp_sub_left x)

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Integrability of the endpoint representation before cancellation.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
lemma inv_int (ha : 0 < a) (hab : a ≤ b)
    (hf : ∀ a b, IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => f t⁻¹) volume a b := by
  simpa only [one_div] using reciprocal_int ha hab zero_lt_one (hf _ _)

lemma slope_plus_inv (ha : 0 < a) (hab : a ≤ b) (x : ℝ) :
    IntervalIntegrable (fun t => slopeLog (x + t⁻¹)) volume a b :=
  inv_int ha hab (slope_plus x)

lemma slope_minus_inv (ha : 0 < a) (hab : a ≤ b) (x : ℝ) :
    IntervalIntegrable (fun t => slopeLog (x - t⁻¹)) volume a b :=
  inv_int ha hab (slope_minus x)

lemma log_inv_int (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => log t⁻¹) volume a b :=
  inv_int ha hab (fun _ _ => intervalIntegrable_log')

lemma rowJ_int (hc : 0 < c) (hu : u ∈ Set.Ico (0:ℝ) 1) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (rowJ c u b) volume a b := by
  have h := (stair_var hc hu).ii ha hab (((log_inv_int ha hab).add
    (intervalIntegrable_const (c:=(1:ℝ)))).sub (intervalIntegrable_const (c:=offset)))
  have h' : IntervalIntegrable (fun t => (log t⁻¹+1-offset) * stair c u t) volume a b :=
    h.congr (fun _ _ => mul_comm ..)
  have hf : IntervalIntegrable (fore c u b) volume a b :=
    ii_of_sum (s:=Ioc 0 ⌊c*b+u⌋₊) fun i _ => slope_minus_inv ha hab (jump c u i)⁻¹
  have hk : IntervalIntegrable (aft c (mirror u) b) volume a b :=
    ii_of_sum (s:=Ioc 0 ⌊c*b+mirror u⌋₊) fun i _ => slope_plus_inv ha hab (jump c (mirror u) i)⁻¹
  exact h'.sub ((((hf.sub ((slope_minus_inv ha hab _).const_mul _)).add hk).sub
    ((slope_plus_inv ha hab _).const_mul _)).div_const _)

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Local integrability of the gamma terms and exclusion of jump points.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
lemma fac_int (hc : 0 < c) (hu : u ∈ Set.Ico (0:ℝ) 1) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => fac u ⌊c*t+u⌋₊) volume a b := by
  have h (j : ℕ) : IntervalIntegrable (fun t => ray (jump c u j) t * log (j-u)) volume a b :=
    ray_int intervalIntegrable_const _
  refine (ii_of_sum (s:=Ioc 0 ⌊c*b+u⌋₊) (fun j _ => h j)).congr ?_
  rw [Set.uIoc_of_le hab]
  intro t ht
  have ht' := (ha.trans ht.1).le
  have e : (Ioc 0 ⌊c*b+u⌋₊).filter (fun j => j ≤ ⌊c*t+u⌋₊) = Ioc 0 ⌊c*t+u⌋₊ := by
    have he := Nat.floor_mono (show c*t+u ≤ c*b+u from by gcongr;exact ht.2)
    ext j
    simp only [mem_Ioc,mem_filter]
    omega
  simp only [ray,jump_le hc hu.1 ht',ite_mul,one_mul,zero_mul,← sum_filter,e,fac_sum hu.2]

lemma low_int (hc : 0 < c) (u : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => lowJ u (c*t)) volume a b := by
  by_cases h : u = 0
  · subst u
    have h' : IntervalIntegrable (fun t => log (c*t)/2) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      exact (((continuous_const.mul continuous_id').continuousOn (s:=Set.Icc a b)).log
        (fun _ ht => (mul_pos hc (ha.trans_le ht.1)).ne')).div_const _
    refine h'.congr ?_
    rw [Set.uIoc_of_le hab]
    exact fun _ ht => (low_zero (mul_pos hc (ha.trans ht.1))).symm
  simp only [low_ne h]
  exact intervalIntegrable_const

lemma basis_int (hc : 0 < c) (hu : u ∈ Set.Ico (0:ℝ) 1) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (basisJ c u) volume a b := by
  have h : Continuous (fun t => -offset*(c*t+u-1/2)) := by fun_prop
  exact (((h.intervalIntegrable ..).add (fac_int hc hu ha hab)).add
    (kernel_scaled hc.ne' u a b).ii).add (low_int hc u ha hab)

lemma ae_jump (hc : 0 < c) (u : ℝ) : ∀ᵐ t : ℝ, 0 < Int.fract (c*t+u) := by
  have h : ∀ᵐ t : ℝ, ∀ n : ℤ, t ≠ (n-u)/c := ae_all_iff.mpr fun n => by simp [ae_iff]
  filter_upwards [h] with t ht
  apply lt_of_le_of_ne (Int.fract_nonneg _)
  intro he
  apply ht ⌊c*t+u⌋
  rw [eq_div_iff hc.ne']
  rw [Int.fract] at he
  linarith

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
The signed three-floor combination and cancellation of linear endpoint terms.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
def archJ (u v x b t : ℝ) :=
  rowJ (u+v) x b t - rowJ u x b t - rowJ v 0 b t

def fuel (u v : ℝ) := (u+v)*log (u+v) - u*log u - v*log v

def archMain (u v x t : ℝ) :=
  basisJ (u+v) x t - basisJ u x t - basisJ v 0 t - fuel u v * t

lemma archJ_int (hu : 0 < u) (hv : 0 < v) (hx : x ∈ Set.Ico (0:ℝ) 1)
    (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable (archJ u v x b) volume a b :=
  ((rowJ_int (add_pos hu hv) hx ha hab).sub (rowJ_int hu hx ha hab)).sub
    (rowJ_int hv ⟨le_rfl,zero_lt_one⟩ ha hab)

lemma archMain_int (hu : 0 < u) (hv : 0 < v) (hx : x ∈ Set.Ico (0:ℝ) 1)
    (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable (archMain u v x) volume a b :=
  (((basis_int (add_pos hu hv) hx ha hab).sub (basis_int hu hx ha hab)).sub
    (basis_int hv ⟨le_rfl,zero_lt_one⟩ ha hab)).sub
      ((continuous_const.mul continuous_id').intervalIntegrable ..)

lemma fringe_bound (hu : 0 < u) (hv : 0 < v) (hx : x ∈ Set.Ico (0:ℝ) 1)
    (hb : 0 < b) (t : ℝ) :
    |fringe (u+v) x b t - fringe u x b t - fringe v 0 b t| ≤ edge (b/t) := by
  have he : fringe (u+v) x b t - fringe u x b t - fringe v 0 b t =
      (digit u v (mirror x) b * log (1+t/b) - digit u v x b * log (1-t/b))/2 := by
    unfold fringe digit
    rw [mirror_zero]
    ring
  rw [he,edge,one_div,inv_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_sub_comm]
  refine div_le_div_of_nonneg_right ((abs_sub ..).trans ?_) (by norm_num)
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ((test_digit hu hv hx).bound _ hb))
    (mul_le_of_le_one_left (abs_nonneg _) ((test_digit hu hv (mirror_mem hx)).bound _ hb))

lemma archJ_split (hu : 0 < u) (hv : 0 < v) (hx : x ∈ Set.Ico (0:ℝ) 1)
    (ht : 0 < t) (htb : t < b)
    (h0 : 0 < Int.fract ((u+v)*t+x)) (h1 : 0 < Int.fract (u*t+x))
    (h2 : 0 < Int.fract (v*t+0)) :
    archJ u v x b t - archMain u v x t =
      (netJ (u+v) x b t - netJ u x b t - netJ v 0 b t) +
        (fringe (u+v) x b t - fringe u x b t - fringe v 0 b t) := by
  rw [archJ,archMain,final_row (add_pos hu hv) hx ht htb h0,final_row hu hx ht htb h1,
    final_row hv ⟨le_rfl,zero_lt_one⟩ ht htb h2]
  unfold smoothJ fuel
  ring

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Testing the archimedean cutoff uniformly against another carry.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
lemma arch_pointwise (hu : 0 < u) (hv : 0 < v) (hx : x ∈ Set.Ico (0:ℝ) 1)
    (ht : 0 < t) (htb : t < b)
    (h0 : 0 < Int.fract ((u+v)*t+x)) (h1 : 0 < Int.fract (u*t+x))
    (h2 : 0 < Int.fract (v*t+0)) :
    |archJ u v x b t - archMain u v x t| ≤ 4*edge (b/t) := by
  rw [archJ_split hu hv hx ht htb h0 h1 h2]
  apply (abs_add_le ..).trans
  apply (add_le_add ((abs_sub ..).trans (add_le_add
    ((abs_sub ..).trans (add_le_add (net_bound (add_pos hu hv) hx ht htb)
      (net_bound hu hx ht htb)))
    (net_bound hv ⟨le_rfl,zero_lt_one⟩ ht htb)))
    (fringe_bound hu hv hx (ht.trans htb) t)).trans
  exact le_of_eq (by ring)

lemma weak_arch (hu : 0 < u) (hv : 0 < v) (hx : x ∈ Set.Ico (0:ℝ) 1) :
    Weak (fun b t => archJ u v x b t - archMain u v x t) := by
  have he : Fades (fun y => 4*edge y) := ⟨fun {_ _} ha hab =>
    (edge_fades.ii ha hab).const_mul _,by simpa using edge_fades.lim.const_mul 4⟩
  refine weak_bound _ he (fun _ _ ha hab => (archJ_int hu hv hx ha hab).sub
    (archMain_int hu hv hx ha hab)) ?_
  intro a ha
  refine Eventually.of_forall fun b => ?_
  filter_upwards [ae_jump (add_pos hu hv) x,ae_jump hu x,ae_jump hv 0,
    show ∀ᵐ t : ℝ, t ≠ b from by simp [ae_iff] ] with t h0 h1 h2 hn ht
  exact arch_pointwise hu hv hx (ha.trans ht.1) (ht.2.lt_of_ne hn) h0 h1 h2

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Support of the von Mangoldt weights at the auxiliary prime.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
variable {M N : ℕ} [Fact M.Prime]
lemma aux_prime (M : ℕ) [Fact M.Prime] : M.Prime := Fact.out
lemma aux_pos (M : ℕ) [Fact M.Prime] : 0 < M := (aux_prime M).pos
lemma aux_one (M : ℕ) [Fact M.Prime] : (1:ℝ) < M := by
  exact_mod_cast (aux_prime M).one_lt
lemma aux_real (M : ℕ) [Fact M.Prime] : 0 < (M:ℝ) := zero_lt_one.trans (aux_one M)

lemma mangoldt_power (h : M ∣ n) (hn : Λ n ≠ 0) :
    ∃ i : ℕ, n = M^(i+1) := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn)
  have he := (Nat.prime_dvd_prime_iff_eq (aux_prime M) hp).mp
    ((aux_prime M).dvd_of_dvd_pow h)
  subst p
  exact ⟨k-1,by rw [Nat.sub_add_cancel hk]⟩

lemma ram_sum (M : ℕ) [Fact M.Prime] (hN : 0 < N) (f : ℕ → ℝ) :
    (∑ n ∈ Ioc 0 N, if M ∣ n then Λ n * f n else 0) =
      log M * ∑ j ∈ range (Nat.log M N), f (M^(j+1)) := by
  let I := range (Nat.log M N)
  let g (j : ℕ) := M^(j+1)
  have hl (j : ℕ) : j ∈ I ↔ M^(j+1) ≤ N := by
    rw [← Nat.le_log_iff_pow_le (aux_prime M).one_lt hN.ne']
    exact mem_range
  have hsub : I.image g ⊆ Ioc 0 N := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    exact mem_Ioc.mpr ⟨pow_pos (aux_pos M) _,(hl j).mp hj⟩
  rw [← sum_subset hsub (f:=fun n => if M ∣ n then Λ n * f n else 0) ?_,
    sum_image,mul_sum]
  · refine sum_congr rfl fun j _ => ?_
    have h : M ∣ M^(j+1) := dvd_pow_self _ (Nat.succ_ne_zero _)
    simp only [g,h,ite_true,ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero j),
      ArithmeticFunction.vonMangoldt_apply_prime (aux_prime M)]
  · intro i _ j _ he
    exact Nat.succ.inj ((pow_right_strictMono₀ (aux_prime M).one_lt).injective he)
  · intro n hn hn'
    split_ifs with hm
    · by_cases hz : Λ n = 0
      · rw [hz,zero_mul]
      obtain ⟨i,rfl⟩ := mangoldt_power hm hz
      exact False.elim (hn' (mem_image.mpr ⟨i,(hl i).mpr (mem_Ioc.mp hn).2,rfl⟩))
    · rfl

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Shifted floors count positive integers in one residue class.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
variable {M N : ℕ} [Fact M.Prime]
variable {z₀ z₁ : ZMod M}
def phase (z₀ : ZMod M) := (z₀.val:ℝ) / M
def tick (z₀ : ZMod M) (j : ℕ) := M*j - z₀.val
def setOfTicks (z₀ : ZMod M) (y : ℝ) :=
  (Ioc 0 ⌊(M:ℝ)*y⌋₊).filter (fun k : ℕ => (k:ZMod M) = -z₀)

lemma phase_mem (z₀ : ZMod M) : phase z₀ ∈ Set.Ico (0:ℝ) 1 := by
  rw [phase]
  exact ⟨div_nonneg (by positivity) (aux_real M).le,
    (div_lt_one (aux_real M)).mpr (by exact_mod_cast z₀.val_lt)⟩

lemma phase_zero (M : ℕ) [Fact M.Prime] : phase (0:ZMod M) = 0 := by simp [phase]

lemma tick_lt (z₀ : ZMod M) (hj : 0 < j) : z₀.val < M*j :=
  z₀.val_lt.trans_le (Nat.le_mul_of_pos_right _ hj)

lemma tick_pos (z₀ : ZMod M) (hj : 0 < j) : 0 < tick z₀ j :=
  Nat.sub_pos_of_lt (tick_lt z₀ hj)

lemma tick_cast (z₀ : ZMod M) (hj : 0 < j) : (tick z₀ j : ZMod M) = -z₀ := by
  rw [tick,Nat.cast_sub (tick_lt z₀ hj).le,Nat.cast_mul,ZMod.natCast_self,
    zero_mul,zero_sub,ZMod.natCast_zmod_val]

lemma tick_real (z₀ : ZMod M) (hj : 0 < j) :
    (tick z₀ j : ℝ) = M*(j-phase z₀) := by
  rw [tick,Nat.cast_sub (tick_lt z₀ hj).le,Nat.cast_mul,phase,mul_sub,
    mul_div_cancel₀ _ (aux_real M).ne']

lemma tick_inj (z₀ : ZMod M) : Function.Injective (tick z₀) := by
  suffices h : StrictMono (tick z₀) from h.injective
  intro j k hjk
  have hl := tick_lt z₀ (Nat.zero_lt_of_lt hjk)
  have ht := Nat.mul_lt_mul_of_pos_left hjk (aux_pos M)
  unfold tick
  omega

lemma tick_le (hy : 0 ≤ y) (z₀ : ZMod M) (hj : 0 < j) :
    tick z₀ j ≤ ⌊(M:ℝ)*y⌋₊ ↔ j ≤ ⌊y+phase z₀⌋₊ := by
  have hp := aux_real M
  rw [Nat.le_floor_iff (mul_nonneg hp.le hy),tick_real z₀ hj,
    Nat.le_floor_iff (add_nonneg hy (phase_mem z₀).1),mul_le_mul_iff_right₀ hp,
    sub_le_iff_le_add]

lemma tick_exists (hk : 0 < k) (hz : (k:ZMod M) = -z₀) : ∃ j, 0 < j ∧ tick z₀ j = k := by
  have h : M ∣ k + z₀.val := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,ZMod.natCast_zmod_val,hz,neg_add_cancel]
  obtain ⟨j,hj⟩ := h
  refine ⟨j,?_,?_⟩
  · by_contra! he
    rw [Nat.eq_zero_of_le_zero he,mul_zero] at hj
    omega
  · rw [tick,← hj,Nat.add_sub_cancel]

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Exact tick counts, weighted logarithmic sums and divisibility.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
variable {M N : ℕ} [Fact M.Prime]
variable {z₀ z₁ : ZMod M}
lemma ticks_image (hy : 0 ≤ y) (z₀ : ZMod M) :
    setOfTicks z₀ y = (Ioc 0 ⌊y+phase z₀⌋₊).image (tick z₀) := by
  ext k
  rw [setOfTicks,mem_filter,mem_Ioc,mem_image]
  constructor
  · rintro ⟨⟨hk,hl⟩,hz⟩
    obtain ⟨j,hj,rfl⟩ := tick_exists hk hz
    exact ⟨j,mem_Ioc.mpr ⟨hj,(tick_le hy z₀ hj).mp hl⟩,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨h,he⟩ := mem_Ioc.mp hj
    exact ⟨⟨tick_pos z₀ h,(tick_le hy z₀ h).mpr he⟩,tick_cast z₀ h⟩

lemma ticks_card (hy : 0 ≤ y) (z₀ : ZMod M) : #(setOfTicks z₀ y) = ⌊y+phase z₀⌋₊ := by
  rw [ticks_image hy z₀,card_image_of_injective _ (tick_inj z₀),Nat.card_Ioc,tsub_zero]

lemma ticks_log (hy : 0 ≤ y) (z₀ : ZMod M) :
    (∑ n ∈ setOfTicks z₀ y, log n) =
      (⌊y+phase z₀⌋₊:ℝ) * log M + fac (phase z₀) ⌊y+phase z₀⌋₊ := by
  rw [ticks_image hy z₀,sum_image (tick_inj z₀).injOn,← fac_sum (phase_mem z₀).2]
  calc
    _ = ∑ i ∈ Ioc 0 ⌊y+phase z₀⌋₊, (log M + log (i-phase z₀)) := by
      refine sum_congr rfl fun i hi => ?_
      have hp := (mem_Ioc.mp hi).1
      rw [tick_real z₀ hp,log_mul (aux_real M).ne'
        (sub_pos.mpr ((phase_mem z₀).2.trans_le (by exact_mod_cast hp))).ne']
    _ = _ := by rw [sum_add_distrib,sum_const,Nat.card_Ioc,tsub_zero,nsmul_eq_mul]

lemma ticks_mem (hy : 0 ≤ y) :
    k ∈ setOfTicks z₀ y ↔ 0 < k ∧ (k:ℝ) ≤ M*y ∧ (k:ZMod M) = -z₀ := by
  rw [setOfTicks,mem_filter,mem_Ioc,Nat.le_floor_iff (mul_nonneg (aux_real M).le hy),and_assoc]

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Counting divisible jumps by pulling back through an unramified multiplication.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
variable {M N : ℕ} [Fact M.Prime]
variable {z₀ z₁ : ZMod M}
lemma mul_tick_set (hy : 0 ≤ y) (z₀ : ZMod M) (hn : 0 < n) (hm : ¬M ∣ n) :
    (setOfTicks z₀ y).filter (fun k => n ∣ k) =
      (setOfTicks (z₀/(n:ZMod M)) (y/n)).image (fun j => j*n) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hz : (n:ZMod M) ≠ 0 := by simpa only [ne_eq,ZMod.natCast_eq_zero_iff] using hm
  have hd (j : ℕ) : j*n ∈ setOfTicks z₀ y ↔ j ∈ setOfTicks (z₀/(n:ZMod M)) (y/n) := by
    rw [ticks_mem hy,ticks_mem (div_nonneg hy hp.le),Nat.cast_mul,Nat.cast_mul,show 0 < j*n ↔ 0 < j from ⟨fun hj => Nat.pos_of_ne_zero (fun he => by simp [he] at hj),fun hj => Nat.mul_pos hj hn⟩,
      ← mul_div_assoc,le_div_iff₀ hp,← neg_div,eq_div_iff hz]
  ext k
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨hk,h⟩
    exact ⟨k/n,(hd _).mp (by rwa [Nat.div_mul_cancel h]),Nat.div_mul_cancel h⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨(hd _).mpr hj,dvd_mul_left ..⟩

lemma div_tick_count (hy : 0 ≤ y) (hz : z₀ ≠ 0) (hn : 0 < n) :
    #((setOfTicks z₀ y).filter (fun k => n ∣ k)) =
      if M ∣ n then 0 else ⌊y/n+phase (z₀/(n:ZMod M))⌋₊ := by
  split_ifs with h
  · rw [card_eq_zero,eq_empty_iff_forall_notMem]
    intro k hk
    obtain ⟨hi,hd⟩ := mem_filter.mp hk
    have h0 := (ZMod.natCast_eq_zero_iff k M).mpr (dvd_trans h hd)
    rw [((ticks_mem hy).mp hi).2.2,neg_eq_zero] at h0
    exact hz h0
  · rw [mul_tick_set hy z₀ hn h,card_image_of_injective _ (fun _ _ he =>
      Nat.eq_of_mul_eq_mul_right hn he),ticks_card (div_nonneg hy (by positivity))]

lemma tick_log_sum (hy : 0 ≤ y) (hN : ⌊(M:ℝ)*y⌋₊ ≤ N) (hz : z₀ ≠ 0) :
    (∑ n ∈ Ioc 0 N, if M ∣ n then 0 else Λ n * (⌊y/n+phase (z₀/(n:ZMod M))⌋₊:ℝ)) =
      (⌊y+phase z₀⌋₊:ℝ)*log M + fac (phase z₀) ⌊y+phase z₀⌋₊ := by
  rw [← ticks_log hy z₀]
  calc
    _ = ∑ n ∈ Ioc 0 N, ∑ k ∈ setOfTicks z₀ y, if n ∣ k then Λ n else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,div_tick_count hy hz (mem_Ioc.mp hn).1]
      split_ifs <;> simp [mul_comm]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨h,kN⟩ := mem_Ioc.mp (mem_filter.mp hk).1
      have he : (Ioc 0 N).filter (fun n => n ∣ k) = k.divisors := by
        ext n
        rw [mem_filter,mem_Ioc,Nat.mem_divisors]
        exact ⟨fun h' => ⟨h'.2,h.ne'⟩,fun h' =>
          ⟨⟨Nat.pos_of_dvd_of_pos h'.1 h,(Nat.le_of_dvd h h'.1).trans (kN.trans hN)⟩,h'.1⟩⟩
      rw [← sum_filter,he,ArithmeticFunction.vonMangoldt_sum]

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Averaging the shifted floor over nonzero residue classes.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
variable {M N : ℕ} [Fact M.Prime]
variable {z₀ z₁ : ZMod M}
def averaged (z₀ : ZMod M) (y : ℝ) : ℝ :=
  if z₀ = 0 then ⌊y⌋₊ else ((⌊(M:ℝ)*y⌋₊:ℝ)-⌊y⌋₊)/((M:ℝ)-1)

lemma all_phases (M : ℕ) [Fact M.Prime] (hy : 0 ≤ y) :
    ∑ z₀ : ZMod M, (⌊y+phase z₀⌋₊:ℝ) = (⌊(M:ℝ)*y⌋₊:ℝ) := by
  let s := Ioc 0 ⌊(M:ℝ)*y⌋₊
  have h (z₀ : ZMod M) :
      (⌊y+phase z₀⌋₊:ℝ) = ∑ _i ∈ s.filter (fun n : ℕ => -(n:ZMod M) = z₀), (1:ℝ) := by
    rw [← ticks_card hy z₀,sum_const,nsmul_eq_mul,mul_one]
    simp only [setOfTicks,s,neg_eq_iff_eq_neg]
  simp_rw [h]
  rw [Finset.sum_fiberwise s (fun n : ℕ => -(n:ZMod M)),sum_const,nsmul_eq_mul,mul_one]
  simp [s]

lemma unit_image (hz : z₀ ≠ 0) :
    (univ : Finset (ZMod M)ˣ).image (fun h : (ZMod M)ˣ => z₀*(h:ZMod M)) = univ.erase 0 := by
  ext x
  rw [mem_image,mem_erase]
  simp only [mem_univ,and_true,true_and]
  constructor
  · rintro ⟨h,rfl⟩
    exact mul_ne_zero hz h.ne_zero
  · intro hx
    exact ⟨Units.mk0 (x/z₀) (div_ne_zero hx hz),
      show z₀*(x/z₀) = x from mul_div_cancel₀ _ hz⟩

lemma unit_total (hz : z₀ ≠ 0) (f : ZMod M → ℝ) :
    ∑ h : (ZMod M)ˣ, f (z₀*(h:ZMod M)) = (∑ x, f x) - f 0 := by
  have hi : Function.Injective (fun h : (ZMod M)ˣ => z₀*(h:ZMod M)) :=
    fun _ _ he => Units.val_injective (mul_left_cancel₀ hz he)
  rw [eq_sub_iff_add_eq]
  rw [← sum_image hi.injOn,unit_image hz,sum_erase_add _ _ (mem_univ _)]

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
The averaging, reflection and multiplication laws of the cyclotomic phase.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
variable {M N : ℕ} [Fact M.Prime]
variable {z₀ z₁ : ZMod M}
lemma units_real (M : ℕ) [Fact M.Prime] :
    (Fintype.card (ZMod M)ˣ:ℝ) = (M:ℝ)-1 := by
  rw [ZMod.card_units,Nat.cast_sub (aux_pos M),Nat.cast_one]

lemma averaged_eq (hy : 0 ≤ y) (z₀ : ZMod M) :
    ∑ h : (ZMod M)ˣ, (⌊y+phase (z₀*(h:ZMod M))⌋₊:ℝ) =
      ((M:ℝ)-1)*averaged z₀ y := by
  by_cases hz : z₀ = 0
  · subst z₀
    simp only [zero_mul,phase_zero,add_zero,averaged,ite_true,sum_const,card_univ,nsmul_eq_mul,units_real]
  rw [unit_total hz (fun w => (⌊y+phase w⌋₊:ℝ)),all_phases M hy,phase_zero,add_zero]
  simp only [averaged,hz,ite_false]
  exact (mul_div_cancel₀ _ (sub_pos.mpr (aux_one M)).ne').symm

lemma phase_ne (hz : z₀ ≠ 0) : phase z₀ ≠ 0 := by
  have h : z₀.val ≠ 0 := fun he => hz (by rw [← ZMod.natCast_zmod_val z₀,he,Nat.cast_zero])
  exact div_ne_zero (Nat.cast_ne_zero.mpr h) (aux_real M).ne'

lemma phase_neg (z₀ : ZMod M) : phase (-z₀) = mirror (phase z₀) := by
  by_cases hz : z₀=0
  · simp [hz,phase_zero,mirror_zero]
  have : NeZero z₀ := ⟨hz⟩
  simp only [mirror,phase_ne hz,ite_false]
  rw [phase,phase,ZMod.val_neg_of_ne_zero,Nat.cast_sub z₀.val_lt.le,sub_div,
    div_self (aux_real M).ne']

lemma phase_nat (n : ℕ) (z₀ : ZMod M) :
    phase ((n:ZMod M)*z₀) = Int.fract (n*phase z₀) := by
  have h : (((n:ZMod M)*z₀).val : ℕ) = (n*z₀.val) % M := by
    rw [ZMod.val_mul,ZMod.val_natCast,Nat.mod_mul_mod]
  have e : (n:ℝ)*phase z₀ =
      phase ((n:ZMod M)*z₀) + ((n*z₀.val/M : ℕ):ℝ) := by
    rw [phase,phase,h,← mul_div_assoc,div_eq_iff (aux_real M).ne',add_mul,
      div_mul_cancel₀ _ (aux_real M).ne',mul_comm _ (M:ℝ)]
    exact_mod_cast (Nat.mod_add_div (n*z₀.val) M).symm
  rw [e,Int.fract_add_natCast,Int.fract_eq_self.mpr (phase_mem _)]

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Telescoping contribution of powers of the auxiliary prime at lower frequencies.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
variable {M N : ℕ} [Fact M.Prime]
variable {z₀ z₁ : ZMod M}
def ratio (M : ℕ) := log M / ((M:ℝ)-1)
lemma ratio_nonneg (M : ℕ) [Fact M.Prime] : 0 ≤ ratio M :=
  div_nonneg (log_nonneg (aux_one M).le) (sub_nonneg.mpr (aux_one M).le)

lemma terminal_power (M : ℕ) [Fact M.Prime] (hN : (M:ℝ)*y ≤ N) :
    ⌊y / (M:ℝ)^(Nat.log M N)⌋₊ = 0 := by
  have hn : (N:ℝ) < (M:ℝ)^(Nat.log M N+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (aux_prime M).one_lt N
  have hm := hN.trans_lt hn
  rw [pow_succ',mul_lt_mul_iff_right₀ (aux_real M)] at hm
  exact Nat.floor_eq_zero.mpr ((div_lt_one (pow_pos (aux_real M) _)).mpr hm)

lemma down_term (hz : z₀ ≠ 0) (y : ℝ) (i : ℕ) :
    log M * averaged z₀ (y / (↑(M^(i+1):ℕ) : ℝ)) =
      ratio M * (⌊y/(M:ℝ)^i⌋₊:ℝ) - ratio M * (⌊y/(M:ℝ)^(i+1)⌋₊:ℝ) := by
  have he : (M:ℝ)*(y/(M:ℝ)^(i+1)) = y/(M:ℝ)^i := by
    have hp := aux_real M
    rw [pow_succ]
    field_simp
  simp only [Nat.cast_pow,averaged,hz,ite_false,he,ratio]
  ring

lemma ram_down (hz : z₀ ≠ 0) (h : 0 < N) (hN : (M:ℝ)*y ≤ N) :
    (∑ n ∈ Ioc 0 N, if M ∣ n then Λ n*averaged z₀ (y/n) else 0) =
      ratio M*(⌊y⌋₊:ℝ) := by
  rw [ram_sum M h (fun n : ℕ => averaged z₀ (y/n)),mul_sum]
  simp only [down_term hz y]
  rw [Finset.sum_range_sub' (fun i => ratio M*(⌊y/(M:ℝ)^i⌋₊:ℝ)),terminal_power M hN]
  simp

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
The lower prime sum with its conductor correction.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
variable {M N : ℕ} [Fact M.Prime]
variable {z₀ z₁ : ZMod M}
def descend (z₀ : ZMod M) (y : ℝ) (n : ℕ) : ℝ :=
  if M ∣ n then averaged z₀ (y/n) else ⌊y/n+phase (z₀/(n:ZMod M))⌋₊
def salt (z₀ : ZMod M) := if z₀ = 0 then 0 else ratio M
def principal (z₀ : ZMod M) (y : ℝ) := log M * ((⌊y+phase z₀⌋₊:ℝ) - averaged z₀ y)

lemma salt_zero (M : ℕ) [Fact M.Prime] : salt (0:ZMod M) = 0 := by simp [salt]
lemma salt_nonneg (z₀ : ZMod M) : 0 ≤ salt z₀ := by
  unfold salt
  split
  · exact le_rfl
  · exact ratio_nonneg M

lemma descend_zero (M : ℕ) [Fact M.Prime] (y : ℝ) (n : ℕ) :
    descend (0:ZMod M) y n = (⌊y⌋₊ / n : ℕ) := by
  simp [descend,averaged,phase_zero,Nat.floor_div_natCast]

lemma lower_formula (hy : 0 ≤ y) (hn : 0 < N) (hN : (M:ℝ)*y ≤ N) (z₀ : ZMod M) :
    (∑ n ∈ Ioc 0 N, Λ n * descend z₀ y n) =
      principal z₀ y + fac (phase z₀) ⌊y+phase z₀⌋₊ + salt z₀ * ⌊M*y⌋₊ := by
  by_cases hz : z₀ = 0
  · have h : y ≤ N := (le_mul_of_one_le_left hy (aux_one M).le).trans hN
    subst z₀
    simp only [descend_zero,principal,phase_zero,salt_zero,averaged,ite_true, add_zero,sub_self,mul_zero,zero_add,zero_mul,fac_zero]
    exact (Mertens.log_fact (Nat.floor_le_of_le h)).symm
  · have he := congrArg₂ (· + ·) (tick_log_sum hy (Nat.floor_le_of_le hN) hz)
      (ram_down hz hn hN)
    rw [← sum_add_distrib] at he
    refine Eq.trans ?_ (he.trans ?_)
    · refine sum_congr rfl fun n _ => ?_
      unfold descend
      split_ifs <;> simp
    · simp only [principal,averaged,salt,hz,ite_false,ratio]
      ring

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
The upper-frequency term splits into a linear trend, a sawtooth and a ramified correction.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
variable {M N : ℕ} [Fact M.Prime]
variable {z₀ z₁ : ZMod M}
def ascend (z₀ : ZMod M) (y : ℝ) (n : ℕ) : ℝ :=
  if M ∣ n then averaged z₀ (n*y) else ⌊n*y+phase ((n:ZMod M)*z₀)⌋₊

def drift (z₀ : ZMod M) (y : ℝ) := averaged z₀ y - (⌊y⌋₊:ℝ)
def liftTerm (z₀ : ZMod M) (y : ℝ) (n : ℕ) :=
  if M ∣ n then drift z₀ (n*y) else 0

lemma ascend_eq (z₀ : ZMod M) (y : ℝ) (n : ℕ) :
    ascend z₀ y n =
      (⌊n*y+phase ((n:ZMod M)*z₀)⌋₊:ℝ) + liftTerm z₀ y n := by
  unfold ascend liftTerm
  split_ifs with h
  · rw [(ZMod.natCast_eq_zero_iff n M).mpr h,zero_mul,phase_zero,add_zero,drift]
    ring
  · rw [add_zero]

lemma phase_floor (z₀ : ZMod M) (hy : 0 ≤ y) (n : ℕ) :
    (⌊n*y+phase ((n:ZMod M)*z₀)⌋₊:ℝ) =
    n*y + phase ((n:ZMod M)*z₀) - 1/2 + tooth (n*(y+phase z₀)) := by
  have he := frac_sub (add_nonneg (mul_nonneg (Nat.cast_nonneg n) hy)
    (phase_mem ((n:ZMod M)*z₀)).1)
  rw [phase_nat,Int.fract_add_fract] at he
  rw [phase_nat,tooth,mul_add (n:ℝ) y,he]
  ring

lemma ascend_term (z₀ : ZMod M) (hy : 0 ≤ y) (n : ℕ) :
    ascend z₀ y n =
      n*y + phase ((n:ZMod M)*z₀) - 1/2 + tooth (n*(y+phase z₀)) + liftTerm z₀ y n := by
  rw [ascend_eq,phase_floor z₀ hy]

lemma drift_zero (M : ℕ) [Fact M.Prime] (y : ℝ) : drift (0:ZMod M) y = 0 := by
  simp [drift,averaged]

lemma drift_fract (hy : 0 ≤ y) (hz : z₀ ≠ 0) :
    drift z₀ y = ((M:ℝ)*Int.fract y - Int.fract (M*y))/((M:ℝ)-1) := by
  have h := (sub_pos.mpr (aux_one M)).ne'
  simp only [drift,averaged,hz,ite_false,frac_sub hy,frac_sub (mul_nonneg (aux_real M).le hy)]
  field_simp
  ring

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Telescoping the upper correction through the last power of the auxiliary prime.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
variable {M N : ℕ} [Fact M.Prime]
variable {z₀ z₁ : ZMod M}
def limitTail (z₀ : ZMod M) (y : ℝ) (i : ℕ) :=
  salt z₀ * Int.fract ((M:ℝ)^(i+1)*y) / (M:ℝ)^i

lemma up_term (z₀ : ZMod M) (hy : 0 ≤ y) (i : ℕ) :
    log M * (drift z₀ ((↑(M^(i+1) : ℕ):ℝ)*y) / (↑(M^(i+1) : ℕ):ℝ)) =
      limitTail z₀ y i - limitTail z₀ y (i+1) := by
  by_cases hz : z₀=0
  · simp [hz,drift_zero,limitTail,salt_zero]
  have pm := aux_real M
  have hm := sub_pos.mpr (aux_one M)
  rw [Nat.cast_pow,drift_fract (mul_nonneg (pow_pos pm _).le hy) hz]
  simp only [limitTail,salt,hz,ite_false,ratio,pow_succ']
  rw [← mul_assoc (M:ℝ) _ y]
  field_simp

lemma ram_up (z₀ : ZMod M) (hy : 0 ≤ y) (hn : 0 < N) :
    (∑ n ∈ Ioc 0 N, Λ n / n * liftTerm z₀ y n) =
      salt z₀ * Int.fract (M*y) - limitTail z₀ y (Nat.log M N) := by
  let f (n : ℕ) := drift z₀ (n*y)/n
  calc
    _ = ∑ n ∈ Ioc 0 N, if M ∣ n then Λ n*f n else 0 := by
      refine sum_congr rfl fun n _ => ?_
      unfold liftTerm f
      split <;> ring
    _ = _ := by
      rw [ram_sum M hn,mul_sum]
      simp only [f,up_term z₀ hy]
      rw [sum_range_sub' (limitTail z₀ y)]
      simp only [limitTail,zero_add,pow_one,pow_zero,div_one]

lemma last_power (M : ℕ) [Fact M.Prime] (_hx : 1 ≤ x) :
    x ≤ (M:ℝ)^(Nat.log M ⌊x⌋₊ + 1) := by
  have ht : ⌊x⌋₊ + 1 ≤ M^(Nat.log M ⌊x⌋₊ + 1) :=
    Nat.lt_pow_succ_log_self (aux_prime M).one_lt _
  exact (Nat.lt_floor_add_one x).le.trans (by exact_mod_cast ht)

lemma tail_rate (z₀ : ZMod M) (y : ℝ) (hx : 1 ≤ x) :
    |limitTail z₀ y (Nat.log M ⌊x⌋₊)| ≤ salt z₀*M/x := by
  let j := Nat.log M ⌊x⌋₊
  have hp := aux_real M
  have hs := salt_nonneg z₀
  have hh := last_power M hx
  rw [pow_succ] at hh
  rw [limitTail,abs_div,abs_mul,abs_of_nonneg hs,abs_of_nonneg (Int.fract_nonneg _),
    abs_of_pos (pow_pos hp _),div_le_div_iff₀ (pow_pos hp _) (by linarith)]
  have hy := Int.fract_lt_one ((M:ℝ)^(j+1)*y)
  apply (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hs hy.le)
    (zero_le_one.trans hx)).trans
  rw [mul_assoc (salt z₀),mul_comm (M:ℝ)]
  exact mul_le_mul_of_nonneg_left hh hs

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
The terminal correction is weakly negligible for the moving prime cutoff.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
variable {M N : ℕ} [Fact M.Prime]
variable {z₀ z₁ : ZMod M}
lemma nat_floor_int (h : Monotone f) (a b : ℝ) :
    IntervalIntegrable (fun x => (⌊f x⌋₊:ℝ)) volume a b := by
  have hm : Monotone (fun x => (⌊f x⌋₊:ℝ)) :=
    fun _ _ hxy => Nat.cast_le.mpr (Nat.floor_mono (h hxy))
  exact hm.intervalIntegrable

lemma lift_int (z₀ : ZMod M) (hc : 0 < c) (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t => Λ n/n*liftTerm z₀ (c*t) n) volume a b := by
  have hm : Monotone (fun x : ℝ => n*(c*x)) := by intro x y h;dsimp;gcongr
  have hm' : Monotone (fun x : ℝ => M*(n*(c*x))) := by intro x y h;dsimp;gcongr
  unfold liftTerm drift averaged
  split_ifs
  · simp
  · exact (((nat_floor_int hm' a b).sub (nat_floor_int hm a b)).div_const _
      |>.sub (nat_floor_int hm a b)).const_mul _
  · simp

def upperLift (z₀ : ZMod M) (c : ℝ) :=
  moving (fun n t => Λ n/n * liftTerm z₀ (c*t) n)
def liftError (z₀ : ZMod M) (c b t : ℝ) :=
  salt z₀ * (M*(c*t)) - salt z₀ * ⌊M*(c*t)⌋₊ - upperLift z₀ c b t

lemma liftError_formula (z₀ : ZMod M) (hc : 0 < c) (ht : 0 < t) (htb : t ≤ b) :
    liftError z₀ c b t = limitTail z₀ (c*t) (Nat.log M ⌊b/t⌋₊) := by
  have ht' := mul_pos hc ht
  have hn : 0 < ⌊b/t⌋₊ := Nat.floor_pos.mpr ((one_le_div ht).mpr htb)
  rw [liftError,upperLift,moving,ram_up z₀ ht'.le hn,
    frac_sub (mul_pos (aux_real M) ht').le]
  ring

lemma weak_lift (z₀ : ZMod M) (hc : 0 < c) : Weak (liftError z₀ c) := by
  let d := salt z₀ * (M:ℝ)
  have h : Fades (fun x : ℝ => d/x) :=
    ⟨fun {_ _} ha hab => (div_smooth (zero_lt_one.trans_le ha) hab d).intervalIntegrable,
     tendsto_const_nhds.div_atTop tendsto_id⟩
  refine weak_bound _ h (fun a b ha hab => ?_) ?_
  · have hm : Monotone (fun x : ℝ => M*(c*x)) := by intro x y hxy;dsimp;gcongr
    have hi : Continuous (fun t : ℝ => salt z₀ * (M*(c*t))) := by fun_prop
    exact ((hi.intervalIntegrable ..).sub ((nat_floor_int hm a b).const_mul _)).sub
      (moving_int ha hab (fun n _ => lift_int z₀ hc n a b))
  · intro a ha
    refine Eventually.of_forall fun b => ae_of_all _ fun t ht => ?_
    rw [liftError_formula z₀ hc (ha.trans ht.1) ht.2]
    exact tail_rate _ _ ((one_le_div (ha.trans ht.1)).mpr ht.2)

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Prime powers acting in the increasing direction on a binary carry.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
variable {M N : ℕ} [Fact M.Prime]
variable {z₀ z₁ : ZMod M}
def raised (u v : ℝ) (z₀ : ZMod M) (n : ℕ) (t : ℝ) :=
  ascend z₀ ((u+v)*t) n - ascend z₀ (u*t) n - ascend (0:ZMod M) (v*t) n

def upper (u v : ℝ) (z₀ : ZMod M) :=
  moving (fun n t => Λ n/n * raised u v z₀ n t)

def oscillation (c : ℝ) (z₀ : ZMod M) (b t : ℝ) :=
  moving (atom c (phase z₀)) b t + upperLift z₀ c b t

lemma raised_formula (hu : 0 < u) (hv : 0 < v) (z₀ : ZMod M) (n : ℕ) (ht : 0 < t) :
    Λ n/n * raised u v z₀ n t = Λ n/n/2 +
      (atom (u+v) (phase z₀) n t + Λ n/n * liftTerm z₀ ((u+v)*t) n) -
      (atom u (phase z₀) n t + Λ n/n * liftTerm z₀ (u*t) n) -
      (atom v (phase (0:ZMod M)) n t + Λ n/n * liftTerm (0:ZMod M) (v*t) n) := by
  rw [raised,ascend_term z₀ (mul_pos (add_pos hu hv) ht).le,
    ascend_term z₀ (mul_pos hu ht).le,ascend_term _ (mul_pos hv ht).le,mul_zero,phase_zero]
  unfold atom
  ring

lemma upper_eq (hu : 0 < u) (hv : 0 < v) (z₀ : ZMod M) (b : ℝ) (ht : 0 < t) :
    upper u v z₀ b t = Mertens.mass (b/t)/2 + oscillation (u+v) z₀ b t -
      oscillation u z₀ b t - oscillation v (0:ZMod M) b t := by
  unfold upper oscillation upperLift moving Mertens.mass
  simp only [raised_formula hu hv z₀ _ ht,sum_sub_distrib,sum_add_distrib,sum_div]

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
The conductor contributions to the averaged floor moments.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
variable {M N : ℕ} [Fact M.Prime]
variable {z₀ z₁ : ZMod M}
def bar (z₀ : ZMod M) (f : ℝ → ℝ → ℝ) (c b : ℝ) :=
  if z₀ = 0 then f c b else (f (M*c) b - f c b)/((M:ℝ)-1)

def modelR (z₀ : ZMod M) (c b : ℝ) := targetR c b + salt z₀ * M * c
def modelB (z₀ : ZMod M) (c b : ℝ) :=
  if z₀ = 0 then targetB c b else c*b - salt z₀/2

lemma bar_R (z₀ : ZMod M) (hc : 0 < c) (hb : 0 < b) :
    bar z₀ targetR c b = modelR z₀ c b := by
  have hm := aux_real M
  have h := sub_pos.mpr (aux_one M)
  unfold bar modelR salt
  split
  · ring
  · unfold targetR ratio
    rw [mul_assoc (M:ℝ) c b,log_mul hm.ne' (mul_pos hc hb).ne']
    field_simp
    ring

lemma bar_B (z₀ : ZMod M) (hc : 0 < c) (hb : 0 < b) :
    bar z₀ targetB c b = modelB z₀ c b := by
  have hm := aux_real M
  have h := sub_pos.mpr (aux_one M)
  unfold bar modelB salt
  split
  · rfl
  · unfold targetB ratio
    rw [mul_assoc (M:ℝ) c b,log_mul hm.ne' (mul_pos hc hb).ne']
    field_simp
    ring

lemma weak_R (z₀ : ZMod M) (hc : 0 < c) :
    Weak (fun b t => (bar z₀ lengthMoment c b - modelR z₀ c b)*t) := by
  by_cases hz : z₀ = 0
  · simpa [bar,hz,modelR,salt_zero] using weak_length hc
  refine (((weak_length (mul_pos (aux_real M) hc)).sub
    (weak_length hc)).smul (1/((M:ℝ)-1))).congr ?_
  intro a b ha hab
  refine Eventually.of_forall fun t => ?_
  rw [← bar_R z₀ hc (ha.trans_le hab)]
  simp only [bar,hz,ite_false]
  ring

lemma weak_B (z₀ : ZMod M) (hc : 0 < c) :
    Weak (fun b _ => bar z₀ logMoment c b - modelB z₀ c b) := by
  by_cases hz : z₀ = 0
  · simpa [bar,hz,modelB] using weak_logmoment hc
  refine (((weak_logmoment (mul_pos (aux_real M) hc)).sub
    (weak_logmoment hc)).smul (1/((M:ℝ)-1))).congr ?_
  intro a b ha hab
  refine Eventually.of_forall fun t => ?_
  rw [← bar_B z₀ hc (ha.trans_le hab)]
  simp only [bar,hz,ite_false]
  ring

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Cancellation of the Kummer kernel and the terms from the conductor.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
variable {M N : ℕ} [Fact M.Prime]
variable {z₀ z₁ : ZMod M}
def paid (z₀ : ZMod M) (y : ℝ) :=
  fac (phase z₀) ⌊y+phase z₀⌋₊ + salt z₀ * ⌊(M:ℝ)*y⌋₊

def balance (z₀ : ZMod M) (c b t : ℝ) :=
  basisJ c (phase z₀) t - paid z₀ (c*t) - oscillation c z₀ b t +
    Mertens.mass (b/t)/2 + bar z₀ logMoment c b + bar z₀ lengthMoment c b * t

def pole (z₀ : ZMod M) (c b t : ℝ) :=
  -offset * (c*t+phase z₀-1/2) + lowJ (phase z₀) (c*t) -
    salt z₀ * (M*(c*t)) + (log (b/t)-eulerMascheroniConstant)/2 +
    modelB z₀ c b + modelR z₀ c b * t

lemma weak_pole (z₀ : ZMod M) (hc : 0 < c) :
    Weak (fun b t => balance z₀ c b t - pole z₀ c b t) := by
  have he := ((((weak_vibration hc (phase z₀)).add
    (weak_lift z₀ hc)).add (fades_mass.weak.smul (1/2))).add (weak_B z₀ hc)).add (weak_R z₀ hc)
  refine he.congr fun _ _ _ _ => Eventually.of_forall fun t => ?_
  unfold balance basisJ paid oscillation vibration liftError pole
  ring

def constantPole (z₀ : ZMod M) (b t : ℝ) :=
  if z₀=0 then 0 else
    -offset*(phase z₀-1/2) + (lg (1-phase z₀) - lg (phase z₀))/2 +
      (log (b/t)-eulerMascheroniConstant)/2 - salt z₀/2

lemma pole_eq (z₀ : ZMod M) (hc : 0 < c) (hb : 0 < b) (ht : 0 < t) :
    pole z₀ c b t =
      constantPole z₀ b t + c*b + c*t*(log c + log b + eulerMascheroniConstant - 1 - offset) := by
  unfold pole modelB modelR constantPole targetR
  by_cases hz : z₀ = 0
  · subst z₀
    simp only [phase_zero,salt_zero,ite_true,low_zero (mul_pos hc ht),targetB,offset,
      log_mul hc.ne' hb.ne',log_mul hc.ne' ht.ne',log_div hb.ne' ht.ne']
    ring
  · simp only [hz,ite_false,low_ne (phase_ne hz),log_mul hc.ne' hb.ne']
    ring

lemma pole_combined (z₀ : ZMod M) (hu : 0 < u) (hv : 0 < v)
    (hb : 0 < b) (ht : 0 < t) :
    pole z₀ (u+v) b t - pole z₀ u b t - pole (0:ZMod M) v b t = fuel u v*t := by
  rw [pole_eq z₀ (add_pos hu hv) hb ht,pole_eq z₀ hu hb ht,pole_eq _ hv hb ht,
    show constantPole (0:ZMod M) b t = 0 by simp [constantPole],fuel]
  ring

end OrderTriple.Carry
end

/-
SPDX-License-Identifier: Apache-2.0
Nullity of the complete kernel on the cyclotomic quotient.
-/
noncomputable section
namespace OrderTriple.Carry
open Real Finset Filter MeasureTheory Kummer
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {n m k j : ℕ} {a b c d t x y z r u v ε : ℝ}
variable {f g F G : ℝ → ℝ}
open intervalIntegral
variable {M N : ℕ} [Fact M.Prime]
variable {z₀ z₁ : ZMod M}
def moment (u v : ℝ) (z₀ : ZMod M) (f : ℝ → ℝ → ℝ) (b : ℝ) :=
  bar z₀ f (u+v) b - bar z₀ f u b - bar (0:ZMod M) f v b

def price (u v : ℝ) (z₀ : ZMod M) (t : ℝ) :=
  paid z₀ ((u+v)*t) - paid z₀ (u*t) - paid (0:ZMod M) (v*t)

def density (u v : ℝ) (z₀ : ZMod M) (b t : ℝ) :=
  archJ u v (phase z₀) b t +
    moment u v z₀ logMoment b + moment u v z₀ lengthMoment b * t -
      price u v z₀ t - upper u v z₀ b t

lemma combine (hu : 0 < u) (hv : 0 < v) (z₀ : ZMod M) (hb : 0 < b) (ht : 0 < t) :
    (archJ u v (phase z₀) b t - archMain u v (phase z₀) t) +
      ((balance z₀ (u+v) b t - pole z₀ (u+v) b t) -
       (balance z₀ u b t - pole z₀ u b t) -
       (balance (0:ZMod M) v b t - pole (0:ZMod M) v b t)) =
    density u v z₀ b t := by
  rw [density,upper_eq hu hv z₀ b ht]
  unfold balance archMain moment price
  rw [phase_zero]
  linarith only [pole_combined z₀ hu hv hb ht]

theorem weak_density (hu : 0 < u) (hv : 0 < v) (z₀ : ZMod M) :
    Weak (density u v z₀) := by
  have h := (weak_arch hu hv (phase_mem z₀)).add
    (((weak_pole z₀ (add_pos hu hv)).sub (weak_pole z₀ hu)).sub (weak_pole (0:ZMod M) hv))
  refine h.congr ?_
  intro a b ha hab
  rw [Set.uIoc_of_le hab]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact combine hu hv z₀ (ha.trans_le hab) (ha.trans ht.1)

theorem limit_carries (hu : 0 < u) (hv : 0 < v) (z₀ : ZMod M)
    (hx : 0 < x) (hy : 0 < y) (z₁ : ZMod M) (ha : 0 < a) :
    Tendsto (fun b => against (digit x y (phase z₁)) (density u v z₀ b) a b)
      atTop (𝓝 0) :=
  (weak_density hu hv z₀).lim (test_digit hx hy (phase_mem z₁)) ha

end OrderTriple.Carry
end
