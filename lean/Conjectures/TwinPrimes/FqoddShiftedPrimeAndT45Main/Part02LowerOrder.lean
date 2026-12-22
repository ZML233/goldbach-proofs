import Conjectures.TwinPrimes.FqoddShiftedPrimeAndT45Main.Part01Sheet
-- SPDX-License-Identifier: Apache-2.0

-- LowerOrder
namespace ShiftFactor.Bonferroni
open Finset Sieve
open scoped Classical ComplexConjugate
noncomputable section

variable {ι X : Type*} {I V : Finset ι} {s : Finset X} {v : X → Finset ι}
  {f : X → ℝ} {w : ι → ℝ} {r : ℕ} {A B : ℝ}

lemma cardinal_sum (V : Finset ι) (r : ℕ) :
    (∑ S ∈ support V r, (-1:ℝ)^S.card) =
    ∑ i ∈ range (r+1), (-1:ℝ)^i*V.card.choose i := by
  trans ∑ i ∈ range (r+1), ∑ S ∈ support V r with S.card = i, (-1:ℝ)^S.card
  · refine (sum_fiberwise_of_maps_to ?_ _).symm
    intro S hS
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_support.mp hS).2)
  refine sum_congr rfl fun i hi => ?_
  have he : (support V r).filter (fun S => S.card = i) = V.powersetCard i := by
    ext S
    rw [mem_filter,mem_support,mem_powersetCard]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_le
      (Nat.le_of_lt_succ (mem_range.mp hi))⟩,h.2⟩⟩
  rw [he]
  calc
    _ = ∑ _S ∈ V.powersetCard i, (-1:ℝ)^i :=
      sum_congr rfl fun _ h => by rw [(mem_powersetCard.mp h).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard,mul_comm]

lemma point [DecidableEq ι] (V : Finset ι) (r : ℕ) :
    |(if V=∅ then 1 else 0) - ∑ S ∈ support V r, (-1:ℝ)^S.card| ≤
      ((V.powersetCard r).card:ℝ) := by
  by_cases h : V=∅
  · subst V
    simp [support,sum_filter]
  rw [ite_eq_right h,zero_sub,abs_neg,card_powersetCard,cardinal_sum]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (mt card_eq_zero.mp h)
  rw [hk]
  have ht := congrArg (Int.cast : ℤ → ℝ)
    (Int.alternating_sum_range_choose_eq_choose (n:=k) (m:=r))
  push_cast at ht
  rw [ht,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (by positivity)]
  exact_mod_cast Nat.choose_le_choose r k.le_succ

lemma translate [DecidableEq ι] (hv : V ⊆ I) (r : ℕ) :
    support V r = (support I r).filter (· ⊆ V) ∧
      V.powersetCard r = (I.powersetCard r).filter (· ⊆ V) := by
  constructor
  · ext S
    simp only [mem_support,mem_filter]
    exact ⟨fun h => ⟨⟨h.1.trans hv,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  ext S
  simp only [mem_powersetCard,mem_filter]
  exact ⟨fun h => ⟨⟨h.1.trans hv,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

end
end ShiftFactor.Bonferroni

-- SieveSwap
namespace ShiftFactor.Bonferroni
open Finset Sieve
open scoped Classical ComplexConjugate
noncomputable section

variable {ι X : Type*} [DecidableEq ι] {I V : Finset ι} {s : Finset X} {v : X → Finset ι}
  {f : X → ℝ} {w : ι → ℝ} {r : ℕ} {A B : ℝ}

lemma swap (hv : ∀ x ∈ s, v x ⊆ I) (r : ℕ) (f : X → ℝ) :
    (∑ x ∈ s, (∑ S ∈ support (v x) r, (-1:ℝ)^S.card)*f x) =
      ∑ S ∈ support I r, (-1:ℝ)^S.card*∑ x ∈ s with S ⊆ v x, f x := by
  simp_rw [sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm (s:=support I r)]
  refine sum_congr rfl fun x hx => ?_
  rw [(translate (hv x hx) r).1,sum_mul,sum_filter]

lemma exchange (hv : ∀ x ∈ s, v x ⊆ I) (r : ℕ) :
    (∑ x ∈ s, (((v x).powersetCard r).card:ℝ)) =
      ∑ S ∈ I.powersetCard r, ((s.filter (fun x => S ⊆ v x)).card:ℝ) := by
  simp_rw [←sum_boole]
  rw [sum_comm (s:=I.powersetCard r)]
  exact sum_congr rfl fun x hx => by rw [(translate (hv x hx) r).2,sum_boole]

lemma remainder (hv : ∀ x ∈ s, v x ⊆ I) (hf : ∀ x ∈ s, |f x| ≤ 1) (r : ℕ) :
    |(∑ x ∈ s with v x=∅, f x) -
      ∑ S ∈ support I r, (-1:ℝ)^S.card*∑ x ∈ s with S ⊆ v x, f x| ≤
      ∑ S ∈ I.powersetCard r, ((s.filter (fun x => S ⊆ v x)).card:ℝ) := by
  rw [←exchange hv,←swap hv,sum_filter,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  rw [show (if v x=∅ then f x else 0) = (if v x=∅ then 1 else 0)*f x by
    rw [ite_mul,one_mul,zero_mul],←sub_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hf x hx)).trans (point _ _)

theorem control (hv : ∀ x ∈ s, v x ⊆ I) (hf : ∀ x ∈ s, |f x| ≤ 1)
    (hp : ∀ S ∈ support I r, |∑ x ∈ s with S ⊆ v x, f x| ≤ B)
    (hc : ∀ S ∈ I.powersetCard r, ((s.filter (fun x => S ⊆ v x)).card:ℝ) ≤ A*∏ i ∈ S, w i) :
    |∑ x ∈ s with v x=∅, f x| ≤
      ((support I r).card:ℝ)*B + A*∑ S ∈ I.powersetCard r, ∏ i ∈ S, w i := by
  have he := remainder hv hf r
  rw [mul_sum]
  have tri (x y : ℝ) : |x| ≤ |y| + |x-y| := by
    simpa only [add_sub_cancel] using abs_add_le y (x-y)
  refine (tri _ _).trans (add_le_add ?_ (he.trans (sum_le_sum hc)))
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun S hS => ?_
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact hp S hS

end
end ShiftFactor.Bonferroni

-- SieveTail
namespace ShiftFactor.Bonferroni
open Finset Sieve
open scoped Classical ComplexConjugate
noncomputable section

variable {ι X : Type*} {I V : Finset ι} {s : Finset X} {v : X → Finset ι}
  {f : X → ℝ} {w : ι → ℝ} {r : ℕ} {A B : ℝ}

lemma bound_all (hw : ∀ i ∈ I, 0 ≤ w i) {U : Finset (Finset ι)} (hu : U ⊆ I.powerset) :
    (∑ S ∈ U, ∏ i ∈ S, 2*w i) ≤ Real.exp (2*∑ i ∈ I, w i) := by
  refine (sum_le_sum_of_subset_of_nonneg hu
    (fun S hs _ => prod_nonneg_sub (fun i hi => mul_nonneg (by norm_num) (hw i hi)) hs)).trans ?_
  rw [mass_expansion,mul_sum,Real.exp_sum]
  exact prod_le_prod₀ (fun i hi => add_nonneg (mul_nonneg (by norm_num) (hw i hi)) zero_le_one)
    (fun i _ => Real.add_one_le_exp _)

lemma tail (hw : ∀ i ∈ I, 0 ≤ w i) (r : ℕ) :
    (2:ℝ)^r * (∑ S ∈ I.powersetCard r, ∏ i ∈ S, w i) ≤ Real.exp (2*∑ i ∈ I, w i) := by
  rw [mul_sum]
  refine le_trans (sum_le_sum fun S hS => le_of_eq ?_) (bound_all hw
    (U:=I.powersetCard r) (fun S h => mem_powerset.mpr (mem_powersetCard.mp h).1))
  rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp hS).2]

lemma count (hw : ∀ i ∈ I, 0 ≤ w i) {T : ℝ} (ht : 1 ≤ T)
    (hc : ∀ i ∈ I, 1 ≤ T*w i) (r : ℕ) :
    ((support I r).card:ℝ) ≤ T^r * Real.exp (2*∑ i ∈ I, w i) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (bound_all hw (show support I r ⊆ I.powerset from filter_subset _ _)) (by positivity))
  rw [mul_sum,←mul_one (((support I r).card):ℝ),←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun S hS => ?_
  obtain ⟨h1,h2⟩ := mem_support.mp hS
  calc
    _ ≤ ∏ i ∈ S, T*(2*w i) := by
      refine one_le_prod₀ (fun i hi => ?_)
      exact (hc i (h1 hi)).trans (mul_le_mul_of_nonneg_left (by linarith [hw i (h1 hi)])
        (by positivity))
    _ ≤ _ := by
      rw [prod_mul_distrib,prod_const]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht h2)
        (prod_nonneg fun i hi => mul_nonneg (by norm_num) (hw i (h1 hi)))

end
end ShiftFactor.Bonferroni

-- TestCount
namespace ShiftFactor.Avoid
open Polynomial Finset Sieve
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {I J : Finset (K[X])} {P M H F G D : K[X]} {d j a l t b : ℕ}
  {v : Bool × K[X]} {S : Finset (Bool × K[X])} {f : K[X] → ℝ}

lemma Rules.exact_cost (h : Rules H I J) (hs : S ⊆ indices I J) :
    ∏ v ∈ S, cost v = 1/normP (modulus S) := by
  unfold cost normP modulus
  rw [prod_div_distrib,prod_const_one,prod_pow_eq_pow_sum,
    natDegree_prod S Prod.snd (fun _ hv => (h.prime (hs hv)).2.ne_zero)]

lemma Rules.card (h : Rules H I J) (hs : S ⊆ indices I J)
    (hj : (modulus S).natDegree ≤ j) (l : ℕ) (D G M : K[X]) :
    (((classSet D G j l).filter (fun x => S ⊆ faults I J M H x)).card:ℝ) ≤
      (Fintype.card K:ℝ)^j * ∏ v ∈ S, cost v := by
  rw [h.exact_cost hs,mul_one_div,normP,le_div_iff₀ (by positivity)]
  have hc : ((classSet D G j l).filter (fun x => S ⊆ faults I J M H x)).card ≤
      Fintype.card K^(j-(modulus S).natDegree) := by
    refine class_bound_count (h.monic hs).ne_zero
      ((filter_subset _ _).trans (filter_subset _ _)) fun _ hx _ hy =>
      (h.residue (mem_filter.mp hy).2).mp (mem_filter.mp hx).2
  exact_mod_cast (Nat.mul_le_mul_right (Fintype.card K^(modulus S).natDegree) hc).trans_eq
    (by rw [←pow_add,Nat.sub_add_cancel hj])

lemma Rules.survey (h : Rules H I J) (hi : ∀ P ∈ I, P.natDegree ≤ d)
    {R : ℝ} (hr : 0 ≤ R) (hm : Uniform f j b R)
    (hf : ∀ x ∈ monics K j, |f x| ≤ 1)
    (hj : t*d ≤ j) (hd : D ≠ 0) (hl : D.natDegree+l+t*d ≤ b) (G M : K[X]) :
    |∑ x ∈ classSet D G j l with Rough I x ∧ Rough J (M*x-H), f x| ≤
      ((support (indices I J) t).card:ℝ)*R +
      (Fintype.card K:ℝ)^j * ∑ S ∈ (indices I J).powersetCard t, ∏ v ∈ S, cost v := by
  have he : (classSet D G j l).filter (fun x => Rough I x ∧ Rough J (M*x-H)) =
      (classSet D G j l).filter (fun x => faults I J M H x = ∅) :=
    filter_congr fun _ _ => no_fault.symm
  rw [he]
  refine Bonferroni.control (v:=faults I J M H) (s:=classSet D G j l) (I:=indices I J)
    (r:=t) (w:=cost) (A:=(Fintype.card K:ℝ)^j) (B:=R) (f:=f)
    (fun _ _ => filter_subset _ _)
    (fun _ hx => hf _ (mem_class.mp hx).1) ?_ ?_
  · intro S hS
    obtain ⟨hs,hc⟩ := mem_support.mp hS
    exact h.twist hm hr hd hs ((Nat.add_le_add_left (h.degree hs hc hi) _).trans hl) G M
  intro S hS
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
  exact h.card hs ((h.degree hs hc.le hi).trans hj) l D G M

end
end ShiftFactor.Avoid
