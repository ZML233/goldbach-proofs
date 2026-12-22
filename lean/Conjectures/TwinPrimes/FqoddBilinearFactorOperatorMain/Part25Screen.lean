import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part24Matching
-- SPDX-License-Identifier: Apache-2.0

-- Screen
namespace ShiftFactor
open Polynomial FqMonicThree.Jet
open Finset hiding dvd_gcd_iff
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F G D : K[X]} {v : ℕ}
  {S T : Finset (K[X])}

def cuts (K : Type) [Field K] [Fintype K] [DecidableEq K] (v : ℕ) :=
  (smallPrimes K v).powerset.filter (fun S => (block S).natDegree ≤ v)

lemma cut_prime (hs : S ∈ cuts K v) : PrimeSet S :=
  (small_primeSet K v).sub (mem_powerset.mp (mem_filter.mp hs).1)

lemma cut_mem (hs : S ∈ cuts K v) : block S ∈ upto K v :=
  mem_upto.mpr ⟨(cut_prime hs).monic,(mem_filter.mp hs).2⟩

lemma cut_count (K : Type) [Field K] [Fintype K] [DecidableEq K] (v : ℕ) :
    (cuts K v).card ≤ (v+1)*Fintype.card K^v := by
  refine le_trans ?_ (upto_bound K v)
  exact card_le_card_of_injOn block (fun _ hs => cut_mem hs)
    (fun _ hs _ ht he => (cut_prime hs).inj (cut_prime ht) he)

def mark (S : Finset (K[X])) := (-1:ℂ)^S.card

omit [Fintype K] [DecidableEq K] in
lemma mark_norm (S : Finset (K[X])) : ‖mark S‖ = 1 := by simp [mark]

def screen (v : ℕ) (F G : K[X]) :=
  ∑ S ∈ cuts K v, if block S ∣ F ∧ block S ∣ G then mark S else 0

lemma screen_exact (hf : F ≠ 0) (hh : ∀ P : K[X], P.Monic → P ∣ F → P ∣ G → P.natDegree ≤ v) :
    screen v F G = if IsCoprime F G then (1:ℂ) else 0 := by
  have h : avoidsPowers (smallPrimes K v) 1 (GCDMonoid.gcd F G) ↔ IsCoprime F G := by
    simp only [avoidsPowers,pow_one,dvd_gcd_iff]
    refine ⟨fun h => coprime_by_prime hf (fun P hp h1 h2 =>
      h P (mem_smallPrimes.mpr ⟨hp,hh P hp.1 h1 h2⟩) ⟨h1,h2⟩),?_⟩
    exact fun he P hp hd => (mem_smallPrimes.mp hp).1.2.not_isUnit
      ((he.of_isCoprime_of_dvd_left hd.1).isUnit_of_dvd hd.2)
  rw [←h,exclusion (small_primeSet K v)]
  simp only [screen,cuts,pow_one,dvd_gcd_iff,mark]
  refine sum_subset (filter_subset _ _) fun S hs hn => ite_eq_right ?_
  intro hd
  exact hn (mem_filter.mpr ⟨hs,hh _ ((small_primeSet K v).sub (mem_powerset.mp hs)).monic hd.1 hd.2⟩)

lemma screen_bound (hd : D ≠ 0)
    (hh : ∀ P : K[X], P ∣ F → P ∣ G → P ∣ D) (v : ℕ) :
    ‖screen v F G‖ ≤ tau D := by
  rw [screen,←sum_filter]
  refine (norm_sum_le _ _).trans ?_
  simp only [mark_norm,sum_const,nsmul_eq_mul,mul_one,tau,Nat.cast_le]
  apply card_le_card_of_injOn block
  · intro S hs
    obtain ⟨hs,h1,h2⟩ := mem_filter.mp hs
    exact (mem_divs hd).mpr ⟨(cut_prime hs).monic,hh _ h1 h2⟩
  exact fun _ hs _ ht he => (cut_prime (mem_filter.mp hs).1).inj
    (cut_prime (mem_filter.mp ht).1) he

lemma tau_one (hd : D ≠ 0) : 1 ≤ tau D := by
  have h : (divs D).Nonempty := ⟨1,(mem_divs hd).mpr ⟨monic_one,one_dvd _⟩⟩
  unfold tau;exact_mod_cast (card_pos.mpr h : 1 ≤ (divs D).card)

end
end ShiftFactor

-- Regular
namespace ShiftFactor.Batch
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)
  {A B F G P : K[X]} {z : Node K} {x y : Point K}

def exactFee (A B : K[X]) (x y : Point K) : ℂ :=
  if IsCoprime A B ∧ valid A B x y then b.pairFee x y else 0

def modelFee (x y : Point K) : ℂ :=
  b.pairFee x y * (screen (r.cut n) x.1 y.2 * screen (r.cut n) y.1 x.2)

lemma rep_left (hx : x ∈ b.reps F) : x.1 ∣ F := by
  rw [←(mem_filter.mp hx).2,input]
  exact dvd_mul_of_dvd_left (dvd_mul_left ..) _

lemma rep_right (hx : x ∈ b.reps F) : x.2 ∣ F := by
  rw [←(mem_filter.mp hx).2,input]
  exact dvd_mul_left ..

lemma regular_nonzero (ha : A ∈ b.S) (hy : 0 < b.y) (hv : IsCoprime A B)
    (hz : z ∈ b.links A B) (hu : ¬b.forbidden A B z) : z.1 ≠ 0 := by
  intro h
  have he := (b.mem_links.mp hz).2.2.2
  rw [h,mul_zero,sub_eq_zero] at he
  have hc : IsCoprime A z.2.1 := by_contra fun hn => hu (Or.inl hn)
  have ht : A ∣ z.2.1 := hv.dvd_of_dvd_mul_left (by rw [he];exact dvd_mul_right ..)
  have hm := (mem_monics.mp (b.mem_pick ha).1).1.eq_one_of_isUnit (hc.isUnit_of_dvd ht)
  have hj := b.pick_degree ha
  rw [hm,natDegree_one] at hj
  omega

lemma regular_small (hz : z ∈ b.links A B) (hu : ¬b.forbidden A B z)
    (ht : z.1 ≠ 0) (hp : P.Monic) (h1 : P ∣ z.2.1) (h2 : P ∣ z.2.2)
    (hc : IsCoprime P b.H) : P.natDegree ≤ r.cut n := by
  have hd : P ∣ z.1 := by
    apply hc.dvd_of_dvd_mul_left
    rw [←(b.mem_links.mp hz).2.2.2]
    exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  have he := mem_ball.mp (b.mem_links.mp hz).1
  rw [degree_eq_natDegree ht] at he
  norm_cast at he
  have ha : IsCoprime A z.2.1 := by_contra fun hn => hu (Or.inl hn)
  by_contra! h
  exact hu (Or.inr (Or.inr ⟨P,hp,h,(natDegree_le_of_dvd hd ht).trans he.le,
    ha.of_isCoprime_of_dvd_right h1,h1,hd⟩))

lemma regular_eq (ha : A ∈ b.S) (hy : 0 < b.y)
    (hz : z ∈ b.links A B) (hu : z ∉ b.defects A B)
    (hx : x ∈ b.reps z.2.1) (hy' : y ∈ b.reps z.2.2) :
    b.exactFee A B x y = b.modelFee x y := by
  have hc : IsCoprime A B := by_contra fun h => hu (by rwa [defects,ite_eq_right h])
  rw [defects,ite_eq_left hc,rare,mem_filter,and_iff_right hz] at hu
  have h1 : IsCoprime A x.2 := (show IsCoprime A z.2.1 from
    by_contra fun hn => hu (Or.inl hn)).of_isCoprime_of_dvd_right (b.rep_right hx)
  have h2 : IsCoprime B y.2 := (show IsCoprime B z.2.2 from
    by_contra fun hn => hu (Or.inr (Or.inl hn))).of_isCoprime_of_dvd_right (b.rep_right hy')
  by_cases h : b.pairFee x y=0
  · simp [exactFee,modelFee,h]
  have ht := b.regular_nonzero ha hy hc hz hu
  have h3 := (b.rough_right (left_ne_zero_of_mul (show fee b.α b.β x * fee b.α b.β y ≠ 0 from h))).shift_unit b.shift_ne
  have h4 := (b.rough_right (right_ne_zero_of_mul (show fee b.α b.β x * fee b.α b.β y ≠ 0 from h))).shift_unit b.shift_ne
  have he := screen_exact (G:=y.2) (b.left_monic (mem_filter.mp hx).1).ne_zero
    (fun _ hp hf hg => b.regular_small hz hu ht hp (hf.trans (b.rep_left hx))
      (hg.trans (b.rep_right hy')) (h4.of_isCoprime_of_dvd_left hg))
  have hf := screen_exact (G:=x.2) (b.left_monic (mem_filter.mp hy').1).ne_zero
    (fun _ hp hf hg => b.regular_small hz hu ht hp (hg.trans (b.rep_right hx))
      (hf.trans (b.rep_left hy')) (h3.of_isCoprime_of_dvd_left hg))
  simp only [exactFee,modelFee,he,hf,hc,true_and,valid,h1,h2,and_true,cleanPair]
  split_ifs <;> simp_all

end
end ShiftFactor.Batch

-- FeeError
namespace ShiftFactor.Batch
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)
  {A B F G : K[X]} {z : Node K} {x y : Point K}

lemma fee_error (A B : K[X]) (hf : F ≠ 0) (hg : G ≠ 0)
    (hx : x ∈ b.reps F) (hy : y ∈ b.reps G) :
    ‖b.exactFee A B x y-b.modelFee x y‖ ≤ 2*(tau F*tau G) := by
  have h1 : ‖(b.pairFee x y:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs];exact b.pairFee_le x y
  have h2 : ‖b.exactFee A B x y‖ ≤ 1 := by unfold exactFee;split;exact h1;simp
  have h3 : ‖b.modelFee x y‖ ≤ tau F*tau G := by
    rw [modelFee,norm_mul,norm_mul]
    refine (mul_le_of_le_one_left (by positivity) h1).trans ?_
    exact mul_le_mul (screen_bound hf (fun _ hd _ => hd.trans (b.rep_left hx)) _)
      (screen_bound hg (fun _ hd _ => hd.trans (b.rep_left hy)) _) (norm_nonneg _) (tau_pos _)
  rw [two_mul]
  exact (norm_sub_le ..).trans (add_le_add
    (h2.trans (one_le_mul_of_one_le_of_one_le (tau_one hf) (tau_one hg))) h3)

abbrev Pay (K : Type) [Field K] := K[X] → K[X] → Point K → Point K → ℂ

def approximate (_ _ : K[X]) := b.modelFee

def nodePay (ω : Freq K b.y) (w : Pay K) (A B : K[X]) (z : Node K) :=
  wave ω (z.1-(B-A)) * ∑ x ∈ b.reps z.2.1, ∑ y ∈ b.reps z.2.2, w A B x y

lemma node_regular (ω : Freq K b.y) (ha : A ∈ b.S) (hy : 0 < b.y)
    (hz : z ∈ b.links A B) (hu : z ∉ b.defects A B) :
    b.nodePay ω b.exactFee A B z = b.nodePay ω b.approximate A B z := by
  unfold nodePay
  exact congrArg (_ * ·) (sum_congr rfl fun _ hx => sum_congr rfl fun _ ht =>
    b.regular_eq ha hy hz hu hx ht)

lemma node_error (ω : Freq K b.y) (hz : z ∈ b.links A B) :
    ‖b.nodePay ω b.exactFee A B z-b.nodePay ω b.approximate A B z‖ ≤ 2*charge z := by
  obtain ⟨_,hf,hg,_⟩ := b.mem_links.mp hz
  rw [nodePay,nodePay,←mul_sub,norm_mul,wave_norm,one_mul,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  let C := 2*(tau z.2.1*tau z.2.2)
  have hc : 0 ≤ C := by unfold C;exact mul_nonneg (by norm_num) (mul_nonneg (tau_pos _) (tau_pos _))
  calc
    _ ≤ ∑ _x ∈ b.reps z.2.1, ∑ _y ∈ b.reps z.2.2, C := by
      refine sum_le_sum fun x hx => ?_
      rw [←sum_sub_distrib]
      exact (norm_sum_le _ _).trans (sum_le_sum fun y hy =>
        b.fee_error A B (mem_monics.mp hf).1.ne_zero (mem_monics.mp hg).1.ne_zero hx hy)
    _ ≤ tau z.2.1*(tau z.2.2*C) := by
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul (b.reps_le _ hf) (mul_le_mul_of_nonneg_right (b.reps_le _ hg) hc)
        (by positivity) (tau_pos _)
    _ = _ := by unfold charge C; ring

lemma defects_sub (A B : K[X]) : b.defects A B ⊆ b.links A B := by
  unfold defects
  split
  · exact filter_subset _ _
  exact Subset.rfl

end
end ShiftFactor.Batch

-- Wide
namespace ShiftFactor.Batch
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)
  {A B F G : K[X]} {z : Node K} {x y : Point K}

def pulse (ω : Freq K b.y) (w : Pay K) (A B t : K[X]) (x y : Point K) :=
  if tie b.H b.D A B x y t then wave ω (t-(B-A))*w A B x y else 0

def wide (ω : Freq K b.y) (w : Pay K) :=
  ∑ A ∈ b.S, ∑ B ∈ b.S, ∑ t ∈ ball K b.y, ∑ x ∈ b.X, ∑ y ∈ b.X, b.pulse ω w A B t x y

lemma fiber_pulse (ω : Freq K b.y) (w : Pay K) (A B t F G : K[X]) :
    (if B*F-A*G=b.H*t then b.nodePay ω w A B (t,F,G) else 0) =
      ∑ x ∈ b.reps F, ∑ y ∈ b.reps G, b.pulse ω w A B t x y := by
  have he (x) (hx : x ∈ b.reps F) (y) (hy : y ∈ b.reps G) :
      tie b.H b.D A B x y t ↔ B*F-A*G=b.H*t := by
    rw [tie,(mem_filter.mp hx).2,(mem_filter.mp hy).2]
  split <;> rename_i h
  · simp only [nodePay,mul_sum]
    exact sum_congr rfl fun x hx => sum_congr rfl fun y hy =>
      (ite_eq_left ((he x hx y hy).mpr h)).symm
  symm
  exact sum_eq_zero fun x hx => sum_eq_zero fun y hy => ite_eq_right (mt (he x hx y hy).mp h)

lemma wide_eq (ω : Freq K b.y) (w : Pay K) : b.wide ω w =
    ∑ A ∈ b.S, ∑ B ∈ b.S, ∑ z ∈ b.links A B, b.nodePay ω w A B z := by
  refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
  rw [links,sum_filter,sum_product]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_product,←sum_fiberwise_of_maps_to b.input_mem]
  refine sum_congr rfl fun F _ => ?_
  simp_rw [b.fiber_pulse]
  rw [sum_comm (s:=monics K n)]
  exact sum_congr rfl fun x _ => (sum_fiberwise_of_maps_to b.input_mem _).symm

lemma wide_error (hs : Stage r n) (hy : 2*b.y ≤ n) (ω : Freq K b.y) :
    ‖b.wide ω b.exactFee-b.wide ω b.approximate‖ ≤
      (Fintype.card K:ℝ)^n*b.Y^2/r.factor n^388 := by
  rw [b.wide_eq,b.wide_eq,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h := mul_le_mul_of_nonneg_left (b.total_charge hs hy) (by norm_num : (0:ℝ) ≤ 2)
  refine le_trans ?_ (h.trans (trade hs.factor_one (by positivity) (i:=1)
    (by rw [pow_one];exact hs.factor_big) (by decide)))
  rw [mul_sum]
  refine sum_le_sum fun A ha => ?_
  rw [←sum_sub_distrib,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun B _ => ?_)
  rw [←sum_sub_distrib,←sum_subset (b.defects_sub A B) (fun _ hz hu =>
    sub_eq_zero.mpr (b.node_regular ω ha (b.y_pos hs.one) hz hu)),mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ hz => b.node_error ω (b.defects_sub A B hz))

end
end ShiftFactor.Batch

-- RawFee
namespace ShiftFactor.Batch
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)

def rawFee (Q P _ _ : K[X]) (x y : Point K) : ℂ :=
  if (Q ∣ x.1 ∧ Q ∣ y.2) ∧ (P ∣ y.1 ∧ P ∣ x.2) then b.pairFee x y else 0

lemma raw_product (Q P A B : K[X]) (x y : Point K) :
    b.rowProduct Q (b.long P) x * b.rowProduct P (b.long Q) y = b.rawFee Q P A B x y := by
  unfold rowProduct long short rawFee
  by_cases h1 : Q ∣ x.1
  · by_cases h2 : P ∣ x.2
    · by_cases h3 : P ∣ y.1
      · by_cases h4 : Q ∣ y.2 <;> simp [h1,h2,h3,h4,pairFee,fee]
      simp [h3]
    simp [h2]
  simp [h1]

lemma tranche_pulse (ω : Freq K b.y) (Q P A B t : K[X]) (x y : Point K) :
    b.tranche ω Q P t (B,x) (A,y) = b.pulse ω (b.rawFee Q P) A B t x y := by
  simp only [tranche,item,wleft,wright,weights,pulse,tie]
  by_cases h : B*input b.D x-A*input b.D y=b.H*t
  · simp only [h,ite_true];rw [show t-(B-A)=t+(-B)+A by abel,wave_add,wave_add,←b.raw_product]
    ring
  simp [h]

lemma raw_eq (ω : Freq K b.y) (Q P : K[X]) :
    b.raw ω Q P = b.wide ω (b.rawFee Q P) := by
  unfold raw wide boxes
  simp_rw [sum_product,b.tranche_pulse]
  rw [sum_comm]
  conv => lhs;arg 2;ext;arg 2;ext;rw [sum_comm]
  conv => lhs;arg 2;ext;rw [sum_comm]
  rw [sum_comm]

lemma expansion (A B : K[X]) (x y : Point K) :
    b.approximate A B x y =
      ∑ Q ∈ cuts K (r.cut n), ∑ P ∈ cuts K (r.cut n),
        (mark Q*mark P)*b.rawFee (block Q) (block P) A B x y := by
  rw [approximate,modelFee,screen,screen,sum_mul_sum,mul_sum]
  refine sum_congr rfl fun Q _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun P _ => ?_
  unfold rawFee
  by_cases h : block Q ∣ x.1 ∧ block Q ∣ y.2
  · by_cases h' : block P ∣ y.1 ∧ block P ∣ x.2
    · rw [ite_eq_left h,ite_eq_left h',ite_eq_left (And.intro h h'),mul_comm]
    rw [ite_eq_right h',ite_eq_right (mt And.right h')];simp
  rw [ite_eq_right h,ite_eq_right (mt And.left h)];simp

lemma pulse_expand (ω : Freq K b.y) (A B t : K[X]) (x y : Point K) :
    b.pulse ω b.approximate A B t x y =
      ∑ Q ∈ cuts K (r.cut n), ∑ P ∈ cuts K (r.cut n),
        (mark Q*mark P)*b.pulse ω (b.rawFee (block Q) (block P)) A B t x y := by
  unfold pulse
  split
  · rw [b.expansion]
    simp_rw [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm .. 
  simp

end
end ShiftFactor.Batch

-- ModelPay
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

lemma sum_two_out {I J R : Type*} [AddCommMonoid R] (A : Finset I) (B : Finset J) (f : I → J → J → R) :
    ∑ i ∈ A, ∑ j ∈ B, ∑ k ∈ B, f i j k = ∑ j ∈ B, ∑ k ∈ B, ∑ i ∈ A, f i j k := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ}

lemma Stage.cut_size (hs : Stage r n) :
    ((cuts K (r.cut n)).card:ℝ) ≤ r.factor n^2001 := by
  have ht := hs.ap_room.trans (Nat.sub_le _ _)
  have ha : (r.cut n:ℝ)+1 ≤ r.factor n :=
    (by exact_mod_cast (Nat.succ_le_succ (show r.cut n ≤ n by omega)) :
        (r.cut n:ℝ)+1 ≤ (n:ℝ)+1).trans hs.n_size
  refine (Nat.cast_le.mpr (cut_count K (r.cut n))).trans ?_
  push_cast
  rw [Regime.cut,r.factor_pow,pow_succ' (r.factor n) 2000]
  have := hs.factor_pos
  exact mul_le_mul_of_nonneg_right ha (by positivity)

namespace Batch
variable (b : Batch r c n) {ω : Freq K b.y}

lemma wide_expansion (ω : Freq K b.y) :
    b.wide ω b.approximate = ∑ Q ∈ cuts K (r.cut n), ∑ P ∈ cuts K (r.cut n),
      mark Q*mark P*b.raw ω (block Q) (block P) := by
  simp only [b.raw_eq,wide,b.pulse_expand,mul_sum]
  simp_rw [sum_two_out b.X (cuts K (r.cut n)),sum_two_out (ball K b.y) (cuts K (r.cut n)),
    sum_two_out b.S (cuts K (r.cut n))]

lemma wide_model (hs : Stage r n) (hm : ω ∈ majors K b.y (r.span n)) :
    ‖b.wide ω b.approximate‖ ≤ (Fintype.card K:ℝ)^n*b.Y^2/r.factor n^388 := by
  let M := (Fintype.card K:ℝ)^n*b.Y^2
  have hn : 0 ≤ M := by unfold M;positivity
  have := hs.factor_pos
  rw [b.wide_expansion]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => M/r.factor n^10000) ?_).trans ?_
  · intro Q hQ
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (g:=fun _ => M/r.factor n^20000) ?_).trans ?_
    · intro P hP
      rw [norm_mul,norm_mul,mark_norm,mark_norm,one_mul,one_mul]
      exact b.raw_bound hs hm (cut_mem hQ) (cut_mem hP)
    rw [sum_const,nsmul_eq_mul]
    exact trade hs.factor_one hn hs.cut_size (by decide)
  rw [sum_const,nsmul_eq_mul]
  exact trade hs.factor_one hn hs.cut_size (by decide)

theorem wide_bound (hs : Stage r n) (hy : 2*b.y ≤ n) (hm : ω ∈ majors K b.y (r.span n)) :
    ‖b.wide ω b.exactFee‖ ≤ (Fintype.card K:ℝ)^n*b.Y^2/r.factor n^387 := by
  have h := norm_add_le (b.wide ω b.exactFee-b.wide ω b.approximate) (b.wide ω b.approximate)
  rw [sub_add_cancel] at h
  exact h.trans ((add_le_add (b.wide_error hs hy ω) (b.wide_model hs hm)).trans
    (add_save (by positivity) hs.factor_big le_rfl))

end Batch

end
end ShiftFactor

-- Aggregate
namespace ShiftFactor
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

namespace Batch
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)

lemma pulse_project (M : Finset (Freq K b.y)) (A B t : K[X]) (x y : Point K) :
    (∑ ω ∈ M, (b.pulse ω b.exactFee A B t x y).re) / b.Y =
      if IsCoprime A B then
        weigh (b.edge A B x y t) (b.pairFee x y*project M (t-(B-A))) else 0 := by
  by_cases hc : IsCoprime A B
  · by_cases hv : valid A B x y
    · by_cases ht : tie b.H b.D A B x y t
      · simp only [pulse,ht,ite_true,exactFee,hc,hv,and_self,edge,weigh,Complex.mul_re,
          Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,←sum_mul,project,Y]
        rw [mul_comm _ (b.pairFee x y),mul_div_assoc]
      simp [pulse,edge,weigh,hc,ht]
    simp [pulse,edge,weigh,exactFee,hc,hv]
  simp [pulse,exactFee,hc]

lemma aggregate (M : Finset (Freq K b.y)) :
    b.arcs (project M) = (∑ ω ∈ M, (b.wide ω b.exactFee).re)/b.Y := by
  simp only [wide,Complex.re_sum]
  simp_rw [sum_comm (s:=M)]
  simp only [sum_div,b.pulse_project]
  unfold arcs separate along
  refine sum_congr rfl fun A _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun B _ => ?_
  by_cases hc : IsCoprime A B
  · simp only [hc,ite_true]
    rw [sum_comm (s:=ball K b.y)]
    exact sum_congr rfl fun _ _ => sum_comm
  simp [hc]

lemma major_size (hs : Stage r n) :
    ((majors K b.y (r.span n)).card:ℝ) ≤ r.factor n^61 := by
  have ht : r.span n ≤ b.y := by
    have := hs.room.trans (b.y_large hs.one)
    unfold Regime.span;omega
  have hh : (r.span n:ℝ)+1 ≤ r.factor n :=
    (by exact_mod_cast Nat.succ_le_succ (ht.trans b.limit) :
      (r.span n:ℝ)+1 ≤ (n:ℝ)+1).trans hs.n_size
  have := hs.factor_pos
  refine (Nat.cast_le.mpr (majors_count K b.y (r.span n) ht)).trans ?_
  push_cast
  rw [show 3*r.span n=60*r.quad n by unfold Regime.span;omega,r.factor_pow,pow_succ' (r.factor n) 60]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

theorem major_bound (hs : Stage r n) (hy : 2*b.y ≤ n) : |b.arcs b.phase| ≤ b.budget := by
  have hz := hs.factor_pos
  have hu := b.Y_pos
  rw [phase,major,b.aggregate,abs_div,abs_of_pos hu,div_le_iff₀ hu]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun ω h => (Complex.abs_re_le_norm _).trans (b.wide_bound hs hy h)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (trade hs.factor_one (by positivity) (b.major_size hs) (j:=5) (k:=387)
    (by decide)).trans_eq ?_
  rw [budget,pow_add,r.factor_pow,Y,sq,div_mul_eq_mul_div,mul_assoc]

end Batch

theorem major_complete : ArcBound false := by
  intro p K _ _ _ r c _ hc _
  filter_upwards [r.ready,Batch.degree_room r hc 2] with n hs hy b
  have h : 2*b.y ≤ n := by rw [mul_comm];have := (hy b).1;have := b.limit;have := b.profile.sizes;omega
  exact b.major_bound hs h

end
end ShiftFactor

-- Remaining
namespace ShiftFactor

theorem pair_of_minor (hi : ArcBound true) : MainGoal ∧ SplitGoal :=
  pair_of_arcs major_complete hi

end ShiftFactor
