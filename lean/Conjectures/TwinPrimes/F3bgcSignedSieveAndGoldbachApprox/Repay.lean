import Conjectures.TwinPrimes.F3bgcSignedSieveAndGoldbachApprox.Profiles

/-
SPDX-License-Identifier: Apache-2.0
Repayment at complementary levels for the pair and triple profiles.
-/
namespace Paired
open Polynomial Finset Chowla02 Chowla05 UniqueFactorizationMonoid Digits Tail Reference
open scoped Classical
noncomputable section

variable {n m j k l r b i x y z t d D A p B : ℕ}
variable {f g a P : R3} {S T U : Batch} {lam : Field3} {e : Bool}

namespace Marks

def container (z n k : ℕ) (a : R3) :=
  ((whole n).powersetCard k).filter (fun T => size T < third n ∧ avoids T a ∧
    ∀ P ∈ T, z < P.natDegree)

theorem mem : S ∈ container z n k a ↔
    S ⊆ whole n ∧ S.card = k ∧ size S < third n ∧ avoids S a ∧
      ∀ P ∈ S, z < P.natDegree := by
  rw [container,mem_filter,mem_powersetCard];tauto

theorem listed (hS : S ∈ container z n k a) : PList S :=
  p_sub (whole_list n) (mem.mp hS).1

theorem short (hS : S ∈ container z n k a) : size S < third n := (mem.mp hS).2.2.1
theorem compatible (hS : S ∈ container z n k a) : avoids S a := (mem.mp hS).2.2.2.1
theorem large (hS : S ∈ container z n k a) :
    ∀ P ∈ S, z < P.natDegree := (mem.mp hS).2.2.2.2

theorem separate (hS : S ∈ container z n k a) : Disjoint S (screen z a) := by
  exact disjoint_left.mpr fun P hp hu => (large hS P hp).not_ge (screen_deg P hu)

theorem lower (hS : S ∈ container z n k a) : k*(z+1) ≤ size S := by
  have ht : rough z (combined S) := by
    intro P hp
    have hs := (fac_mem (combined_monic (listed hS))).mpr hp
    rw [factors_combined (listed hS)] at hs
    exact large hS _ hs
  have he := rough_deg (combined_monic (listed hS)) ht
  rwa [degree_combined (listed hS),combined_card (listed hS),(mem.mp hS).2.1] at he

theorem large_prime (hS : S ∈ container z n k a) : rough z (combined S) := by
  intro P hp
  have hs := (fac_mem (combined_monic (listed hS))).mpr hp
  rw [factors_combined (listed hS)] at hs
  exact large hS _ hs

def useMark (z : ℕ) (a : R3) (S : Batch) (g : R3) :=
  tests S g * hits (screen z a) g

theorem test_nn (S : Batch) (g : R3) : 0 ≤ tests S g := by
  rw [tests];split <;> norm_num

theorem use_nn (z : ℕ) (a : R3) (S : Batch) (g : R3) : 0 ≤ useMark z a S g :=
  mul_nonneg (test_nn S g) (hits_bounds _ _).1

theorem use_real (H : Shifted n lam a) (hf : f ∈ box n) (hi : Irreducible f)
    (ht : S ∈ (factors (shift lam a f)).powersetCard k)
    (hs : Squarefree (shift lam a f)) (hr : rough z (shift lam a f)) (h₀ : size S < third n) :
    S ∈ container z n k a ∧ useMark z a S (shift lam a f) = 1 := by
  obtain ⟨ht,hc⟩ := mem_powersetCard.mp ht
  obtain ⟨hg,he⟩ := box_spec.mp (H.2.2 f hf)
  have hP := p_sub (p_factors hg) ht
  have hn (P : R3) (hp : P ∈ S) : P.natDegree < n := by
    have := size_mem hp
    unfold third at h₀;omega
  refine ⟨mem.mpr ⟨ht.trans (subset_whole hg he.le),hc,h₀,
    fun P hp => shared_prime H hf hi ((fac_mem hg).mp (ht hp)) (hn _ hp),
    fun P hp => hr _ ((fac_mem hg).mp (ht hp))⟩,?_⟩
  rw [useMark,tests,ite_eq_left ((fac_subset_iff hg hs hP).mpr ht),hits_mem hr,mul_one]

theorem cover (H : Shifted n lam a) (hf : f ∈ box n) (hi : Irreducible f)
    (z k : ℕ) :
    Tail.marked z n k (shift lam a f) ≤ ∑ S ∈ container z n k a, useMark z a S (shift lam a f) := by
  rw [Tail.marked]
  split
  next hs =>
    rw [pick_fac (box_spec.mp (H.2.2 f hf)).1 hs.1]
    unfold belowCut
    rw [← sum_filter]
    let I := ((factors (shift lam a f)).powersetCard k).filter (fun S => size S < third n)
    have hh (S) (hS : S ∈ I) :=
      use_real H hf hi (mem_filter.mp hS).1 hs.1 hs.2 (mem_filter.mp hS).2
    have ht : I ⊆ container z n k a := fun S hS => (hh S hS).1
    exact (sum_le_sum (fun S hS => (hh S hS).2.symm.le)).trans
      (sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => use_nn _ _ _ _)
  exact sum_nonneg fun _ _ => use_nn _ _ _ _

theorem total_cover (H : Shifted n lam a) (z k : ℕ) :
    measured n lam a primeFlag (Tail.marked z n k) ≤
      ∑ S ∈ container z n k a, measured n lam a primeFlag (useMark z a S) := by
  unfold measured
  rw [← mul_sum,← joint_sum_right n lam a _ (useMark z a)]
  apply mul_le_mul_of_nonneg_left _ (normal_nn _ _)
  refine mean_mono fun f hf => ?_
  rw [primeFlag]
  split
  next hi => rw [one_mul,one_mul];exact cover H hf hi z k
  rw [zero_mul,zero_mul]

theorem tax_discount (hn : 1000000000 ≤ n) : 1/tax n 20 ≤ 0.000000001 := by
  refine (one_div_le_one_div_of_le (tax_pos _ _) (tax_mono n (by decide : 1 ≤ 20))).trans ?_
  rw [tax,pow_one,div_le_iff₀ (by positivity)]
  linarith [show (1000000000:ℝ) ≤ n by exact_mod_cast hn]

theorem gmass_formula (hs : PList S) :
    gmass S * 3^(size S) = ∏ P ∈ S, (1+density P) := by
  rw [gmass,← order_prod,← prod_mul_distrib]
  refine prod_congr rfl fun P hp => ?_
  have hq : 0 < orderP P - 1 := by linarith [order_ge (hs P hp).2]
  change (1/(orderP P-1))*orderP P = 1+1/(orderP P-1)
  field_simp
  ring

theorem gmass_bound (R : Plan n p A D B) (H : Shifted n lam a)
    (hS : S ∈ container (6*D) n k a) (hk : k ≤ 17) :
    gmass S * 3^(size S) ≤ 1.000000001 := by
  have hs := listed hS
  have hz : B ≤ 6*D := by have := R.sub; have := R.small;have := R.floorD;omega
  have hc : S.card ≤ 17 := (mem.mp hS).2.1.le.trans hk
  have hv (P) (hp : P ∈ S) : 0 ≤ density P ∧ density P ≤ 3/(3:ℝ)^(6*D) := by
    obtain ⟨h₀,hb⟩ := density_bound (hs P hp).1 (hs P hp).2
    refine ⟨h₀.le,(le_div_iff₀ (by positivity)).mpr ?_⟩
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
      (large hS P hp).le) h₀.le).trans (hb.trans (by norm_num))
  rw [gmass_formula hs]
  refine ((R.window H).large_weight hz hc hv).2.trans ?_
  linarith [tax_discount (by have := R.huge;omega : 1000000000 ≤ n)]

theorem test_upper (_H : Shifted n lam a) (S : Batch) (hm : 2*z < m) :
    measured n lam a primeFlag (useMark z a S) ≤
    measured n lam a primeFlag (fun G => tests S G * rule m true (screen z a) G) := by
  refine mul_le_mul_of_nonneg_left (mean_mono fun f _ =>
    mul_le_mul_of_nonneg_left ?_ (prime_flag_bounds f).1) (normal_nn _ _)
  exact mul_le_mul_of_nonneg_left (screen_upper hm _ _) (test_nn _ _)

def price (D d : ℕ) := 4.0002 * due D d + 0.00000001

theorem price_nonneg (D d : ℕ) : 0 ≤ price D d := add_nonneg
  (mul_nonneg (by norm_num) (due_nn _ _)) (by norm_num)

theorem per_batch (R : Plan n p A D B) (H : Shifted n lam a)
    (hk : 2 ≤ k) (hk' : k ≤ 17) (hS : S ∈ container (6*D) n k a) :
    measured n lam a primeFlag (useMark (6*D) a S) ≤ price D (size S)/3^(size S) := by
  have hs : 2*(6*D) ≤ size S :=
    (Nat.mul_le_mul hk (Nat.le_succ (6*D))).trans (lower hS)
  obtain ⟨m,hm,hd,hb⟩ := R.pay_level H hs (short hS)
  have hp := R.prime_dist H
  let U := screen (6*D) a
  let Y := fun G => tests S G * rule m true U G
  have h₀ := hp.marked (by unfold reach;omega) hd (listed hS) (compatible hS)
    (screen_list (6*D) a) (screen_avoids _ _) (separate hS) true
  have hn := R.huge
  have hx := scale_small (by omega) h₀ (by decide) a
  have eq : normal n a * ((joint n lam a primeFlag Y -
      1/(n:ℝ) * gmass S * mainTerm m true U)*3^(size S)) =
      measured n lam a primeFlag Y * 3^(size S) -
      mainScale n a m (6*D) true * (gmass S * 3^(size S)) := by
    have hn' : 0 < n := by omega
    unfold measured normal mainScale U
    field_simp
  rw [eq] at hx
  refine (test_upper H S hm).trans ((le_div_iff₀ (by positivity)).mpr ?_)
  have hh := gmass_bound R H hS hk'
  have hv := mul_le_mul hb hh (mul_nonneg (gmass_pos (listed hS)).le (by positivity))
    (by linarith [due_nn D (size S)])
  change measured n lam a primeFlag Y * _ ≤ _
  unfold price
  linarith only [hv,(abs_le.mp hx).2,due_nn D (size S)]

def batches (z n k : ℕ) (a : R3) (d : ℕ) := (container z n k a).filter (fun S => size S = d)

theorem batches_bound (z n k d : ℕ) (a : R3) :
    ((batches z n k a d).card:ℝ)/(3:ℝ)^d ≤ mean d (rowWeight z k unweighted) := by
  let I := batches z n k a d
  let w := rowWeight z k unweighted
  have he (S) (hS : S ∈ I) : w (combined S) = 1 := by
    have hs := (mem_filter.mp hS).1
    have hv := listed hs
    have hj := (combined_card hv).trans (mem.mp hs).2.1
    exact row_sf (combined_monic hv) (combined_sf hv) hj (large_prime hs) unweighted
  have hI : I.image combined ⊆ box d := by
    refine image_subset_iff.mpr fun S hS => ?_
    obtain ⟨hS,h⟩ := mem_filter.mp hS
    exact box_spec.mpr ⟨combined_monic (listed hS),(degree_combined (listed hS)).trans h⟩
  have hi : Set.InjOn combined I := by
    intro S hS T hT he
    have h := congrArg factors he
    rwa [factors_combined (listed (mem_filter.mp hS).1),factors_combined (listed (mem_filter.mp hT).1)] at h
  have hs : ∑ F ∈ I.image combined, w F = I.card := by
    rw [sum_image hi,sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one]
  rw [mean]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine hs.symm.le.trans (sum_le_sum_of_subset_of_nonneg hI ?_)
  intro F _ _
  unfold w
  rw [rowWeight]
  split
  · exact mul_nonneg (census_nonneg _ _) zero_le_one
  exact le_rfl

theorem batches_le (R : Plan n p A D B) (H : Shifted n lam a) (hk : 2 ≤ k) (hk' : k ≤ 17)
    (hd : d < third n) :
    ((batches (6*D) n k a d).card:ℝ)/(3:ℝ)^d ≤ shellMass (6*D) k d + 1/tax n 20 := by
  have hn : d ≤ n := by unfold third at hd;omega
  by_cases h₀ : 1 ≤ d
  · have hz : 2*B ≤ 6*D := by have := R.sub;have := R.small;have := R.floorD;omega
    have he := ((R.window H).main_row hn h₀ hz hk' (w := unweighted) (by
      intro s _;simp [unweighted])).upper
    exact (batches_bound _ _ _ _ _).trans (sub_le_iff_le_add'.mp he)
  have he : batches (6*D) n k a d = ∅ := by
    ext S
    simp only [batches,mem_filter,notMem_empty,iff_false]
    rintro ⟨hs,ht⟩
    have := lower hs
    have := Nat.mul_le_mul_left k (by omega : 1 ≤ 6*D+1)
    omega
  rw [he,card_empty,Nat.cast_zero,zero_div]
  exact add_nonneg (shell_nonneg _ _ _) (div_nonneg zero_le_one (tax_pos _ _).le)

theorem price_bound (D d : ℕ) (hD : 0 < D) : price D d ≤ 200 := by
  have hz : 0 < 6*D := by omega
  have hs (j : ℕ) (hj : 1 ≤ j) :
      ((51*D:ℕ):ℝ)*shellMass (6*D) j (51*D-d) ≤ 9 := by
    refine (mul_le_mul_of_nonneg_left (shell_upper hz hj _) (Nat.cast_nonneg _)).trans ?_
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    exact_mod_cast (show 51*D ≤ 9*(6*D) by omega)
  unfold price due
  linarith [hs 1 (by decide),hs 3 (by decide),hs 5 (by decide)]

theorem sum_aux (R : Plan n p A D B) :
    ∑ d ∈ range (third n), (1/tax n 20)*price D d ≤ 0.000000001 := by
  have hn := R.huge
  have hx : (200:ℝ) ≤ n+1 := by exact_mod_cast (show 200 ≤ n+1 by omega)
  have hi : (third n:ℝ) ≤ n+1 := by exact_mod_cast (show third n ≤ n+1 by unfold third;omega)
  have h₀ : 0 ≤ 1/tax n 20 := div_nonneg zero_le_one (tax_pos _ _).le
  refine (sum_le_card_nsmul _ _ (1/tax n 20*200)
    (fun d _ => mul_le_mul_of_nonneg_left (price_bound D d R.bigD.pos) h₀)).trans ?_
  rw [nsmul_eq_mul,card_range,← mul_assoc,mul_one_div,div_mul_eq_mul_div,div_le_iff₀ (tax_pos _ _)]
  have hh : (third n:ℝ) * 200 * (1000000000:ℝ) ≤ tax n 20 := by
    have hl : 1000000000 ≤ (n:ℝ)+1 := by exact_mod_cast (show 1000000000 ≤ n+1 by omega)
    refine (mul_le_mul (mul_le_mul hi hx (by norm_num) (by positivity)) hl
      (by norm_num) (by positivity)).trans ?_
    exact (by unfold tax;ring : (n+1:ℝ)*(n+1)*(n+1) = tax n 3).le.trans (tax_mono _ (by decide))
  linarith

theorem sum_batches (z n k : ℕ) (a : R3) (u : ℕ → ℝ) :
    ∑ S ∈ container z n k a, u (size S)/3^(size S) =
    ∑ d ∈ range (third n), ((batches z n k a d).card:ℝ)/3^d*u d := by
  have hh (S : Batch) (hS : S ∈ container z n k a) : size S ∈ range (third n) :=
    mem_range.mpr (short hS)
  rw [← sum_fiberwise_of_maps_to hh]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_congr rfl (fun S hS => congrArg (fun x => u x/3^x) (mem_filter.mp hS).2),sum_const,
    nsmul_eq_mul,batches];ring

theorem fee_bound (R : Plan n p A D B) (H : Shifted n lam a) (hk : 2 ≤ k) (hk' : k ≤ 17) :
    measured n lam a primeFlag (Tail.marked (6*D) n k) ≤
      4.0002*repay (6*D) k (51*D) (cut D 68) + 0.000001 := by
  refine (total_cover H _ _).trans ((sum_le_sum (fun S hS => per_batch R H hk hk' hS)).trans ?_)
  rw [sum_batches (6*D) n k a (price D)]
  have hw := sum_le_sum (s := range (third n)) fun d hd =>
    mul_le_mul_of_nonneg_right (batches_le R H hk hk' (mem_range.mp hd)) (price_nonneg D d)
  refine hw.trans ?_
  simp only [add_mul,sum_add_distrib]
  have hh := R.floorD
  have he := R.evenD
  have ht : third n ≤ cut D 68 := by unfold third cut;omega
  have hd : cut D 68 ≤ 20*(6*D) := by unfold cut;omega
  have hv : ∑ d ∈ range (third n), shellMass (6*D) k d*price D d ≤
      ∑ d ∈ range (cut D 68), shellMass (6*D) k d*price D d :=
    sum_le_sum_of_subset_of_nonneg (range_mono ht) fun _ _ _ =>
      mul_nonneg (shell_nonneg _ _ _) (price_nonneg _ _)
  refine (add_le_add hv (sum_aux R)).trans ?_
  simp only [price,mul_add,sum_add_distrib,mul_left_comm (shellMass _ _ _) (4.0002:ℝ)]
  rw [← mul_sum,due_total,← sum_mul]
  linarith [shell_total (by have := R.bigD.pos;omega) (by omega : 1 ≤ k) hd]

def allowance (e : Bool) : ℝ := if e then 8.6 else 1.412

theorem paid (R : Plan n p A D B) (H : Shifted n lam a) (e : Bool) :
    measured n lam a primeFlag (Tail.marked (6*D) n (slots e)) ≤ allowance e := by
  have hc := slot_range e
  refine (fee_bound R H hc.1 (by omega)).trans ?_
  cases e
  · norm_num [slots,allowance];linarith [repay_three R.bigD R.evenD]
  norm_num [slots,allowance];linarith [repay_two R.bigD R.evenD]

end Marks

def result (e : Bool) : ℝ := if e then 0.0168 else 1.813

theorem Plan.estimate_all (R : Plan n p A D B) (H : Shifted n lam a) (e : Bool) :
    Paired.result e ≤ measured n lam a primeFlag (goalRow (6*D) e) := by
  have ha := R.remove_tail H e
  have hb := Marks.paid R H e
  cases e <;> norm_num [Paired.result,maxLoss,quota,Marks.allowance] at ha hb ⊢ <;> linarith

theorem shifts
    (hc : (lam = 1 ∧ a ≠ 0 ∧ a.natDegree < n) ∨
      (lam = -1 ∧ a.natDegree ≤ n ∧ a.coeff n = 2)) :
    Shifted n lam a ∧ a.natDegree ≤ n := by
  have hl := hc.imp And.left And.left
  have hd := hc.elim (fun h => h.2.2.le) (fun h => h.2.1)
  refine ⟨⟨hl,?_,?_⟩,hd⟩
  · rcases hc with h|h
    · exact h.2.1
    intro hz
    have := h.2.2
    rw [hz,coeff_zero] at this
    exact (by decide : (0:Field3) ≠ 2) this
  intro f hf
  obtain ⟨hm,hn⟩ := box_spec.mp hf
  have he : (shift lam a f).coeff n = 1 := by
    rw [shift,coeff_add,coeff_C_mul,show f.coeff n = 1 by rw [← hn,hm.coeff_natDegree]]
    rcases hc with h|h
    · rw [h.1,coeff_eq_zero_of_natDegree_lt h.2.2];simp
    rw [h.1,h.2.2];decide
  have hb := natDegree_add_le_of_le (show (C lam*f).natDegree ≤ n by
    rw [natDegree_C_mul (sign_ne hl),hn]) hd
  rw [max_self] at hb
  exact box_spec.mpr ⟨monic_of_natDegree_le_of_coeff_eq_one _ hb he,
    natDegree_eq_of_le_of_coeff_ne_zero hb (he ▸ one_ne_zero)⟩

def entryPrimes (d : ℕ) : Finset R3 :=
  @Finset.filter R3 Irreducible (Classical.decPred _)
    (@Finset.image (Fin d → ZMod 3) R3 (Classical.decEq _) (HayesSets.monic3 d) univ)

theorem entry_eq : entryPrimes = primes := by
  funext d
  have hx : @Finset.image (Fin d → ZMod 3) R3 (Classical.decEq _) (HayesSets.monic3 d) univ =
      HayesSets.monicSet3 d := by
    unfold HayesSets.monicSet3
    congr 1
    exact Subsingleton.elim _ _
  ext f
  rw [entryPrimes,hx,mem_filter,HayesSets.mem_monicSet3_iff,prime_mem]
  tauto

def wanted (n : ℕ) (lam : Field3) (a : R3) (J : Finset ℕ) : ℕ :=
  (@Finset.filter R3 (fun f =>
    let g := C lam * f + a
    Squarefree g ∧ (normalizedFactors g).card ∈ J ∧
      ∀ q : R3, q.Monic → Irreducible q → q ∣ g → (n:ℝ)/17 < (q.natDegree:ℝ))
      (Classical.decPred _) (primes n)).card

theorem Plan.goals (R : Plan n p A D B) (lam : Field3) (a : R3) (e : Bool) :
    measured n lam a primeFlag (goalRow (6*D) e) ≤
      normal n a * ((wanted n lam a (capSet e):ℝ)/3^n) := by
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) (normal_nn _ _)
  simp only [primeFlag,ite_mul,one_mul,zero_mul,← sum_filter,goalRow,sum_const,nsmul_eq_mul,mul_one]
  apply Nat.cast_le.mpr
  refine card_le_card ?_
  intro f hf
  obtain ⟨hp,hs,ho,hr⟩ := mem_filter.mp hf
  apply (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
  refine ⟨hp,hs,ho,?_⟩
  intro q hq hi hd
  have := hr q ⟨hq,hi,hd⟩
  have := R.floorD
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 17)]
  exact_mod_cast (show n < q.natDegree*17 by omega)

theorem Plan.finish (R : Plan n p A D B) (H : Shifted n lam a)
    {σ ε : ℝ} (hs : 0 ≤ σ) (hk : K a n*σ ≤ 1) (hε : 0 < ε) (e : Bool) :
    (result e-ε)*(((primes n).card:ℝ)/n*σ) ≤ (wanted n lam a (capSet e):ℝ) := by
  have hn : 0 < n := by have := R.huge;omega
  have hn' : (0:ℝ) < n := by positivity
  have hg : 0 < normal n a := mul_pos (by positivity) (K_pos _ _)
  have hf : normal n a*(((primes n).card:ℝ)/n*σ) ≤ 3^n := by
    calc
      _ = (n*(primes n).card:ℝ)*(K a n*σ) := by
        unfold normal;field_simp
      _ ≤ n*(primes n).card := mul_le_of_le_one_right (by positivity) hk
      _ ≤ _ := by exact_mod_cast prime_mass hn
  have he := (R.estimate_all H e).trans (R.goals lam a e)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at he
  refine (mul_le_mul_of_nonneg_right (sub_le_self _ hε.le) (by positivity)).trans ?_
  apply le_of_mul_le_mul_left _ hg
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hf (show 0 ≤ result e by cases e <;> norm_num [result])).trans he

end
end Paired
