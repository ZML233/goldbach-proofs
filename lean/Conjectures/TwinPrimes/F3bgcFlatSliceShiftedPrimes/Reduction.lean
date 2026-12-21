import Conjectures.TwinPrimes.F3bgcFlatSliceTypeOneAndPnt

/-
SPDX-License-Identifier: Apache-2.0
Moments at a single squarefree modulus. A singleton in the moment
expansion lets us charge collisions to independent gcd sums.
-/
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace SliceShift
open FlatThree

variable {n k m r h j D i : ℕ} {Q p d u v : R}

def weight (Q u v : R) : ℝ :=
  if v = u then 0 else 3^(GCDMonoid.gcd Q (v-u)).natDegree

theorem weight_pos (Q u v : R) : 0 ≤ weight Q u v := by
  unfold weight
  split <;> positivity

theorem single_class (hu : u ∈ V h) :
    (∑ v ∈ V h, if GCDMonoid.gcd Q (v-u) = d then weight Q u v else 0) ≤ (3:ℝ)^h := by
  let s := (V h).filter fun v => GCDMonoid.gcd Q (v-u) = d
  rw [← sum_filter]
  have he (v : R) (hv : v ∈ s) : d ∣ v-u := (mem_filter.mp hv).2 ▸ gcd_dvd_right _ _
  by_cases hh : d.natDegree ≤ h
  · have hc : s.card ≤ 3^(h-d.natDegree) := by
      refine packV (filter_subset _ _) ?_
      intro v hv w hw h'
      by_contra hn
      have ha := dvd_sub (he _ hv) (he _ hw)
      rw [sub_sub_sub_cancel_right] at ha
      have hz := sub_ne_zero.mpr hn
      exact (vLt h' hz).not_ge (natDegree_le_of_dvd ha hz)
    refine (sum_le_card_nsmul _ _ ((3:ℝ)^d.natDegree) ?_).trans ?_
    · intro v hv
      unfold weight
      rw [(mem_filter.mp hv).2]
      split <;> simp
    · rw [nsmul_eq_mul]
      have hc' : (s.card:ℝ) ≤ 3^(h-d.natDegree) := by exact_mod_cast hc
      refine (mul_le_mul_of_nonneg_right hc' (by positivity)).trans ?_
      rw [← pow_add,Nat.sub_add_cancel hh]
  · have hz : ∀ v ∈ s, weight Q u v = 0 := by
      intro v hv
      have hh' : v = u :=
        sub_smol (he v hv) (vMono (mem_filter.mp hv).1 (by omega)) (vMono hu (by omega))
      rw [weight,ite_eq_left hh']
    rw [sum_eq_zero hz]
    positivity

theorem weight_sum (hs : Small n k) (hQ : Q.Monic) (hq : Q.natDegree ≤ 20*n) (hu : u ∈ V h) :
    ∑ v ∈ V h, weight Q u v ≤ (3:ℝ)^(k+h) := by
  have hmap (v : R) (_ : v ∈ V h) : GCDMonoid.gcd Q (v-u) ∈ divs Q :=
    (div_mem hQ.ne_zero).mpr ⟨overlap_monic hQ _,gcd_dvd_left _ _⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  refine (sum_le_card_nsmul _ _ ((3:ℝ)^h) ?_).trans ?_
  · intro d _
    rw [sum_filter]
    exact single_class hu
  · have h : ((divs Q).card:ℝ) ≤ 3^k := by exact_mod_cast hs.div _ hQ.ne_zero hq
    rw [nsmul_eq_mul,pow_add]
    exact mul_le_mul_of_nonneg_right h (by positivity)

theorem gcd_prod_deg {I : Type} (hQ : Q ≠ 0) (s : Finset I) (a : I → R) :
    (GCDMonoid.gcd Q (∏ i ∈ s, a i)).natDegree ≤
      ∑ i ∈ s, (GCDMonoid.gcd Q (a i)).natDegree := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty]
    exact (natDegree_le_of_dvd (gcd_dvd_right _ _) (one_ne_zero : (1:R) ≠ 0)).trans natDegree_one.le
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have h₁ : GCDMonoid.gcd Q (a i) ≠ 0 := gcd_ne_zero_of_left hQ
    have h₂ : GCDMonoid.gcd Q (∏ i ∈ s, a i) ≠ 0 := gcd_ne_zero_of_left hQ
    refine (natDegree_le_of_dvd (gcd_mul_dvd_mul_gcd _ _ _) (mul_ne_zero h₁ h₂)).trans ?_
    rw [natDegree_mul h₁ h₂]
    exact Nat.add_le_add_left ih _

abbrev Ix (r : ℕ) := Fin (2*r)
def delta (b : Ix r → R) (i : Ix r) := ∏ j ∈ univ.erase i, (b j-b i)

theorem prime_sum (b : Ix r → R) (i : Ix r) (hp : p.Monic) (hi : Irreducible p)
    (h : ¬p ∣ delta b i) :
    |FullMoment.symSum b p| ≤ 33*(r:ℝ)*(3:ℝ)^((p.natDegree:ℝ)/2) := by
  have : Fact (Irreducible p) := ⟨hi⟩
  let : Fintype (AdjoinRoot p) := Fintype.ofEquiv _ (FullMoment.vecAdjoin p hp)
  let : DecidableEq (AdjoinRoot p) := Classical.decEq _
  have hchar : ringChar (AdjoinRoot p) = 3 := by
    have : CharP (AdjoinRoot p) 3 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 3) (AdjoinRoot p)).injective 3
    exact ringChar.eq (AdjoinRoot p) 3
  have hcard : Fintype.card (AdjoinRoot p) = 3^p.natDegree := by
    rw [← Fintype.card_congr (FullMoment.vecAdjoin p hp), Fintype.card_coe, FullMoment.vec_card]
  have hn : ¬∀ y, Even ((univ.filter fun j => AdjoinRoot.mk p (b j) = y).card) := by
    intro he
    have hs : (univ.filter fun j => AdjoinRoot.mk p (b j) = AdjoinRoot.mk p (b i)) = {i} := by
      ext j
      rw [mem_filter,mem_singleton]
      refine ⟨fun h' => ?_,fun hj => ⟨mem_univ _,by rw [hj]⟩⟩
      by_contra hne
      exact h ((AdjoinRoot.mk_eq_mk.mp h'.2).trans
        (dvd_prod_of_mem (fun j => b j-b i) (mem_erase.mpr ⟨hne,mem_univ _⟩)))
    have hh := he (AdjoinRoot.mk p (b i))
    rw [hs,card_singleton] at hh
    exact (by decide : ¬Even (1:ℕ)) hh
  rw [FullMoment.symSum,FullMoment.jacobi_prime_moment_eq p hp b]
  refine (Chowla02.moment_local hchar (fun i => AdjoinRoot.mk p (b i)) hn).trans ?_
  rw [hcard,Nat.cast_pow,Nat.cast_ofNat,Real.sqrt_eq_rpow,← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num),mul_one_div]

def cost (r : ℕ) (Q : R) := (33*(r:ℝ))^(normalizedFactors Q).toFinset.card

theorem singleton_bound (hr : 1 ≤ r) (hQ : Q.Monic) (hsq : Squarefree Q)
    (hc : cost r Q ≤ (3:ℝ)^k) (hq : Q.natDegree ≤ 2*m)
    (b : Ix r → R) (i : Ix r) (hi : ∀ j, j ≠ i → b j ≠ b i) :
    |FullMoment.symSum b Q| ≤ (3:ℝ)^(k+m) * ∏ j ∈ univ.erase i, weight Q (b i) (b j) := by
  have hs := FullMoment.symSum_bound b (delta b i) (33*(r:ℝ))
    (by have : (1:ℝ) ≤ r := by exact_mod_cast hr
        linarith) (fun _ hp hi => prime_sum b i hp hi) Q hQ hsq
  have hd : (3:ℝ)^(((GCDMonoid.gcd Q (delta b i)).natDegree:ℝ)/2) ≤
      ∏ j ∈ univ.erase i, weight Q (b i) (b j) := by
    have he (j : Ix r) (hj : j ∈ univ.erase i) :
        weight Q (b i) (b j) = (3:ℝ)^(GCDMonoid.gcd Q (b j-b i)).natDegree :=
      ite_eq_right (hi j (mem_erase.mp hj).1)
    rw [prod_congr rfl he,prod_pow_eq_pow_sum,← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hh := gcd_prod_deg hQ.ne_zero (univ.erase i) (fun j => b j-b i)
    exact (half_le_self (by positivity)).trans (by exact_mod_cast hh)
  have ht : (3:ℝ)^((Q.natDegree:ℝ)/2) ≤ 3^m := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [div_le_iff₀ (by norm_num),mul_comm]
    exact_mod_cast hq
  rw [pow_add,mul_right_comm]
  exact hs.trans (mul_le_mul (mul_le_mul hc hd (by positivity) (by positivity))
    ht (by positivity) (mul_nonneg (by positivity) (le_trans (by positivity) hd)))

abbrev Letter (h : ℕ) := ↥(V h)
abbrev Word (r h : ℕ) := Ix r → Letter h

def val (b : Word r h) : Ix r → R := fun j => b j
def charge (Q : R) (i : Ix r) (u : Letter h) (j : Ix r) (v : Letter h) : ℝ :=
  if j = i then (if v = u then 1 else 0) else weight Q u v

theorem charge_nn (Q : R) (i : Ix r) (u : Letter h) (j : Ix r) (v : Letter h) :
    0 ≤ charge Q i u j v := by
  unfold charge
  split
  · split <;> simp
  exact weight_pos _ _ _

def pivotWeight (Q : R) (b : Word r h) (i : Ix r) (u : Letter h) :=
  ∏ j, charge Q i u j (b j)

theorem pivotWeight_nn (Q : R) (b : Word r h) (i : Ix r) (u : Letter h) :
    0 ≤ pivotWeight Q b i u := prod_nonneg fun _ _ => charge_nn _ _ _ _ _

theorem pivotWeight_sum (hs : Small n k) (hQ : Q.Monic) (hq : Q.natDegree ≤ 20*n)
    (hr : 1 ≤ r) (i : Ix r) :
    ∑ b : Word r h, ∑ u : Letter h, pivotWeight Q b i u ≤ (3:ℝ)^((k+h)*(2*r)) := by
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ ((3:ℝ)^((k+h)*(2*r-1))) ?_).trans ?_
  · intro u _
    unfold pivotWeight
    rw [← Fintype.prod_sum (charge Q i u),← mul_prod_erase _ _ (mem_univ i)]
    have he : ∑ v, charge Q i u i v = 1 := by simp [charge]
    rw [he,one_mul]
    have hh (j : Ix r) (hj : j ∈ univ.erase i) : ∑ v, charge Q i u j v ≤ (3:ℝ)^(k+h) := by
      simp only [charge,ite_eq_right (mem_erase.mp hj).1]
      exact (sum_coe_sort (V h) (weight Q u)).le.trans (weight_sum hs hQ hq u.property)
    refine (prod_le_prod₀ (fun j _ => sum_nonneg (fun _ _ => charge_nn _ _ _ _ _)) hh).trans ?_
    rw [prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,← pow_mul]
  · rw [nsmul_eq_mul,card_univ,Fintype.card_coe,vCard,Nat.cast_pow,Nat.cast_ofNat,← pow_add]
    apply rPow
    rw [Nat.mul_sub,mul_one]
    have := Nat.le_mul_of_pos_right (k+h) (show 0 < 2*r by omega)
    omega

theorem singleton_exists {X : Type} [DecidableEq X] (a : Ix r → X) (ha : r < (univ.image a).card) :
    ∃ i, ∀ j, j ≠ i → a j ≠ a i := by
  by_contra! h
  have ht : (univ.image a).card*2 ≤ 2*r := by
    calc
      _ = ∑ _y ∈ univ.image a, 2 := by rw [sum_const,Nat.nsmul_eq_mul]
      _ ≤ ∑ y ∈ univ.image a, (univ.filter fun i => a i = y).card := by
        refine sum_le_sum fun y hy => ?_
        obtain ⟨i,_,rfl⟩ := mem_image.mp hy
        obtain ⟨j,hj,he⟩ := h i
        by_contra! hc
        exact hj (card_le_one.mp (Nat.le_of_lt_succ hc) j (mem_filter.mpr ⟨mem_univ _,he⟩)
          i (mem_filter.mpr ⟨mem_univ _,rfl⟩))
      _ = _ := by rw [← card_eq_sum_card_image,card_univ,Fintype.card_fin]
  omega

theorem pivotWeight_bound (hr : 1 ≤ r) (hQ : Q.Monic) (hsq : Squarefree Q)
    (hc : cost r Q ≤ (3:ℝ)^k) (hq : Q.natDegree ≤ 2*m)
    (b : Word r h) (hb : r < (univ.image b).card) :
    |FullMoment.symSum (val b) Q| ≤
      (3:ℝ)^(k+m) * (∑ i : Ix r, ∑ u : Letter h, pivotWeight Q b i u) := by
  obtain ⟨i,hi⟩ := singleton_exists b hb
  refine (singleton_bound hr hQ hsq hc hq (val b) i
    (fun j hj he => hi j hj (Subtype.ext he))).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine le_trans ?_ (single_le_sum (f := fun i => ∑ u : Letter h, pivotWeight Q b i u)
    (fun _ _ => sum_nonneg (fun _ _ => pivotWeight_nn _ _ _ _)) (mem_univ i))
  refine le_trans ?_ (single_le_sum (f := pivotWeight Q b i)
    (fun _ _ => pivotWeight_nn _ _ _ _) (mem_univ (b i)))
  rw [pivotWeight,← mul_prod_erase _ _ (mem_univ i)]
  simp only [charge,↓reduceIte,one_mul]
  exact le_of_eq (prod_congr rfl fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1]; rfl)

theorem expand_moment (r h : ℕ) (Q : R) (hQ : Q.Monic) :
    (3:ℝ)^(h*(2*r)) * ∑ z ∈ V Q.natDegree, amp h Q z ^(2*r) =
      ∑ b : Word r h, FullMoment.symSum (val b) Q := by
  unfold FullMoment.symSum
  rw [mul_sum,sum_comm]
  change _ = ∑ z ∈ V Q.natDegree, ∑ b : Word r h,
    ∏ i, (FullMoment.jacobi3 (z+val b i) Q : ℝ)
  refine sum_congr rfl fun z _ => ?_
  let f (_i : Ix r) (u : Letter h) : ℝ := EEJ.Jc (z+u.val) Q
  simp only [jc_eq _ _ hQ.ne_zero]
  have he := Fintype.prod_sum f
  refine Eq.trans ?_ he
  have hf (i : Ix r) : ∑ u, f i u = ∑ x ∈ V h, (EEJ.Jc (z+x) Q : ℝ) :=
    sum_coe_sort (V h) (fun x => (EEJ.Jc (z+x) Q : ℝ))
  rw [prod_congr rfl (fun i _ => hf i),prod_const,card_univ,Fintype.card_fin,amp,div_pow,
    pow_mul,mul_div_cancel₀ _ (by positivity),Even.pow_abs (even_two_mul _)]

/-- Conditions for all moduli of degree at most 2m, where m=n/3. -/
structure FixedHyp (n k r h : ℕ) : Prop where
  small : Small n k
  pos : 1 ≤ r
  len : n ≤ h*r
  indices : 2*r ≤ 3^k
  tables : r^(2*r) ≤ 3^k
  distinct : ∀ Q : R, Q ≠ 0 → Q.natDegree ≤ n → cost r Q ≤ (3:ℝ)^k

theorem few_terms (hl : FixedHyp n k r h) (Q : R) (hq : Q.natDegree ≤ 2*(n/3)) :
    ∑ b ∈ univ.filter (fun b : Word r h => (univ.image b).card ≤ r),
      FullMoment.symSum (val b) Q ≤ (3:ℝ)^(h*(2*r)+(n/3+5*(r*k))) := by
  let S := univ.filter (fun b : Word r h => (univ.image b).card ≤ r)
  have hc : S.card ≤ 3^(k+h*r) := by
    have he := Chowla02.moment_support_card (Letter h) r
    rw [Fintype.card_coe,vCard,← pow_mul] at he
    rw [pow_add]
    exact he.trans (Nat.mul_le_mul_right _ hl.tables)
  refine (sum_le_card_nsmul _ _ ((3:ℝ)^Q.natDegree)
    (fun b _ => (le_abs_self _).trans (FullMoment.symSum_triv (val b) Q))).trans ?_
  rw [nsmul_eq_mul]
  have hc' : (S.card:ℝ) ≤ 3^(k+h*r) := by exact_mod_cast hc
  refine (mul_le_mul_of_nonneg_right hc' (by positivity)).trans ?_
  rw [← pow_add,show h*(2*r) = 2*(h*r) by ring]
  exact rPow (by have := hl.len; have := Nat.le_mul_of_pos_left k hl.pos; omega)

theorem many_terms (hl : FixedHyp n k r h) (hQ : Q.Monic)
    (hsq : Squarefree Q) (hq : Q.natDegree ≤ 2*(n/3)) :
    ∑ b ∈ univ.filter (fun b : Word r h => ¬ (univ.image b).card ≤ r),
      FullMoment.symSum (val b) Q ≤ (3:ℝ)^(h*(2*r)+(n/3+5*(r*k))) := by
  have hc := hl.distinct Q hQ.ne_zero (by omega)
  have hsum : ∑ b : Word r h, ∑ i, ∑ u, pivotWeight Q b i u ≤
      (3:ℝ)^(k+(k+h)*(2*r)) := by
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ _ (fun i _ =>
      pivotWeight_sum (h := h) hl.small hQ (by omega) hl.pos i)).trans ?_
    rw [card_univ,Fintype.card_fin,nsmul_eq_mul,pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl.indices) (by positivity)
  have hnon (b : Word r h) : 0 ≤ ∑ i, ∑ u, pivotWeight Q b i u :=
    sum_nonneg fun i _ => sum_nonneg fun u _ => pivotWeight_nn _ _ _ _
  refine (sum_le_sum fun b hb => (le_abs_self _).trans
    (pivotWeight_bound hl.pos hQ hsq hc hq b (lt_of_not_ge (mem_filter.mp hb).2))).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun b _ _ => hnon b)).trans hsum) (by positivity)).trans ?_
  rw [← pow_add,add_mul k h,show k*(2*r) = 2*(r*k) by ring]
  exact rPow (by have := Nat.le_mul_of_pos_left k hl.pos; omega)

theorem fixed_moment (hl : FixedHyp n k r h) (hQ : Q.Monic)
    (hsq : Squarefree Q) (hq : Q.natDegree ≤ 2*(n/3)) :
    ∑ z ∈ V Q.natDegree, amp h Q z^(2*r) ≤ (3:ℝ)^(n/3+6*(r*k)) := by
  apply (mul_le_mul_iff_right₀ (show 0 < (3:ℝ)^(h*(2*r)) by positivity)).mp
  rw [expand_moment _ _ _ hQ,← pow_add,← sum_filter_add_sum_filter_not univ
    (fun b : Word r h => (univ.image b).card ≤ r)]
  refine (add_le_add (few_terms hl Q hq) (many_terms hl hQ hsq hq)).trans ?_
  exact double_rPow (by have := Nat.le_mul_of_pos_left k hl.pos; have := hl.small.big; omega)

def peaks (h k : ℕ) (Q : R) : Finset R :=
  (V Q.natDegree).filter fun z => 1 < (3:ℝ)^(20*k) * amp h Q z

theorem peaks_bound (hl : FixedHyp n k r h) (hQ : Q.Monic)
    (hsq : Squarefree Q) (hq : Q.natDegree ≤ 2*(n/3)) :
    (peaks h k Q).card ≤ 3^(n/3+46*(r*k)) := by
  have he (z : R) (hz : z ∈ peaks h k Q) :
      (1:ℝ) ≤ (3:ℝ)^(40*(r*k)) * amp h Q z^(2*r) := by
    rw [show 40*(r*k) = 20*k*(2*r) by ring,pow_mul,← mul_pow]
    exact one_le_pow₀ (mem_filter.mp hz).2.le
  have ht := sum_le_sum he
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at ht
  have hh := ht.trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun z _ _ => pow_nonneg (amp_nonneg _ _ _) _)).trans (fixed_moment hl hQ hsq hq))
    (by positivity))
  rw [← pow_add,show 40*(r*k)+(n/3+6*(r*k)) = n/3+46*(r*k) by omega] at hh
  exact_mod_cast hh

theorem off_peak (hz : v ∈ V Q.natDegree) (hn : v ∉ peaks h k Q) :
    (3:ℝ)^(20*k) * |∑ b ∈ V h, (EEJ.Jc (v+b) Q : ℝ)| ≤ 3^h := by
  have he : (3:ℝ)^(20*k) * amp h Q v ≤ 1 :=
    le_of_not_gt (fun hg => hn (mem_filter.mpr ⟨hz,hg⟩))
  rwa [amp,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at he

end SliceShift
end

/-
SPDX-License-Identifier: Apache-2.0
The incidence estimate for a fixed character denominator.
We retain the divisor in the projection. On one side of Cauchy it
costs only a divisor bound, on the other it gives extra separation.
-/

open Polynomial Finset
open scoped Classical
noncomputable section
namespace SliceShift
open FlatThree

variable {n k D A l r m : ℕ} {c Q E θ x y d a v S W : R}

structure Band (n k r l D : ℕ) : Prop where
  fixed : FixedHyp n k r (2*(r*k))
  large : 10 ≤ r
  width : l ≤ k
  gap : D+100000*(r*k) ≤ n/3

theorem Band.mul (hl : Band n k r l D) : k ≤ r*k :=
  Nat.le_mul_of_pos_left _ hl.fixed.pos

theorem Band.slack (hl : Band n k r l D) : D+100000*k ≤ n/3 :=
  by have := hl.gap; have := hl.mul; omega

theorem Band.big (hl : Band n k r l D) : 10 ≤ k := hl.fixed.small.big

def pair (f : Bool) (x u : R) : Pt := if f then (u,x) else (x,u)
def form (f : Bool) (x u : R) := G (pair f x u)

theorem form_ne (f : Bool) (x : R) (hv : v ≠ 0) : form f x v ≠ 0 := by
  apply G_ne
  cases f
  · exact fun he => hv (congrArg Prod.snd he)
  · exact fun he => hv (congrArg Prod.fst he)

theorem form_deg (f : Bool) (hx : x.natDegree ≤ m) (hv : v.natDegree ≤ m) :
    (form f x v).natDegree ≤ 3*m+1 := by
  refine (G_degree _).trans ?_
  have he : height (pair f x v) ≤ m := by
    cases f <;> simp [height,pair,hx,hv]
  omega

theorem form_scale (f : Bool) (c x v : R) :
    form f (c*x) (c*v) = c^3*form f x v := by
  unfold form
  rw [← G_scale]
  cases f <;> rfl

theorem form_diff (f : Bool) (x y v : R) :
    form f x v - form f y v = (x-y)^3 * (if f then X else 1) := by
  unfold form
  rw [← G_sub]
  cases f <;> simp [G,pair,mul_comm]

theorem form_move (f : Bool) (h : d ∣ form f x v) (hy : d ∣ y-x) :
    d ∣ form f y v := by
  have he : d ∣ form f y v - form f x v := by
    rw [form_diff]
    exact dvd_mul_of_dvd_left (hy.trans (dvd_pow_self _ (by decide))) _
  simpa using dvd_add he h

structure Row (n : ℕ) where
  flip : Bool
  c : R
  w : R
  v : R
  mon : c.Monic
  vn : v ≠ 0
  dc : c.natDegree ≤ n
  dw : w.natDegree ≤ n
  dv : v.natDegree ≤ n

variable {g : Row n}

def Row.eval (g : Row n) (x : R) := form g.flip (g.c*x-g.w) g.v

theorem Row.ne (g : Row n) (x : R) : g.eval x ≠ 0 := form_ne _ _ g.vn

theorem Row.deg (g : Row n) (hx : x ∈ V (n/3+1)) (hn : 0 < n) :
    (g.eval x).natDegree ≤ 20*n := by
  refine (form_deg (m := 3*n) _ ((natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le.trans (Nat.add_le_add g.dc (vLe hx) |>.trans ?_))
      (g.dw.trans ?_))) (g.dv.trans ?_)).trans ?_ <;> omega

theorem Row.move (hd : d ∣ g.eval x) (h : d ∣ y-x) : d ∣ g.eval y := by
  apply form_move _ hd
  rw [sub_sub_sub_cancel_right,← mul_sub]
  exact dvd_mul_of_dvd_right h _

theorem Row.sep (hs : Squarefree d) (hc : IsCoprime d g.c)
    (hx : d ∣ g.eval x) (hy : d ∣ g.eval y) : d ∣ X*(x-y) := by
  have h := dvd_sub hx hy
  rw [Row.eval,Row.eval,form_diff,sub_sub_sub_cancel_right,← mul_sub] at h
  have he := sf_pow_dvd hs h
  rw [mul_assoc] at he
  have hz := hc.dvd_of_dvd_mul_left he
  split at hz
  · rwa [mul_comm]
  · rw [mul_one] at hz
    exact dvd_mul_of_dvd_right hz _

def Row.det (g : Row n) (S W : R) := form g.flip (g.c*W-S*g.w) (S*g.v)

theorem Row.det_ne (g : Row n) (hS : S ≠ 0) (W : R) : g.det S W ≠ 0 :=
  form_ne _ _ (mul_ne_zero hS g.vn)

theorem Row.det_deg (g : Row n) (hS : S.natDegree ≤ n) (hW : W.natDegree ≤ 2*n)
    (hn : 0 < n) : (g.det S W).natDegree ≤ 20*n := by
  have h₁ := (natDegree_mul_le (p := g.c) (q := W)).trans (Nat.add_le_add g.dc hW)
  have h₂ := (natDegree_mul_le (p := S) (q := g.w)).trans (Nat.add_le_add hS g.dw)
  have h₃ := (natDegree_mul_le (p := S) (q := g.v)).trans (Nat.add_le_add hS g.dv)
  exact (form_deg (m := 3*n) _ ((natDegree_sub_le _ _).trans (max_le (by omega) (by omega)))
    (by omega)).trans (by omega)

theorem Row.det_dvd (hx : d ∣ g.eval x) (h : d ∣ S*x-W) : d ∣ g.det S W := by
  have ht : d ∣ form g.flip (S*(g.c*x-g.w)) (S*g.v) := by
    rw [form_scale]
    exact dvd_mul_of_dvd_right hx _
  apply form_move _ ht
  rw [show g.c*W-S*g.w-S*(g.c*x-g.w) = -g.c*(S*x-W) by ring]
  exact dvd_mul_of_dvd_right h _

theorem linear_separation (hd : d.natDegree = D) (h : d ∣ X*(x-y))
    (hv : x-y ∈ V (D-1)) : x = y := by
  by_contra he
  have hn := sub_ne_zero.mpr he
  have ht := natDegree_le_of_dvd h (mul_ne_zero X_ne_zero hn)
  rw [hd,natDegree_mul X_ne_zero hn,natDegree_X] at ht
  have := vLt hv hn
  omega

theorem linear_pack {T : Type} {s : Finset T} (f : T → R)
    (hm : ∀ t ∈ s, f t ∈ V (m+1)) (hd : d.natDegree = D)
    (sep : ∀ t ∈ s, ∀ u ∈ s, d ∣ X*(f t-f u))
    (inj : ∀ t ∈ s, ∀ u ∈ s, f t = f u → t = u) :
    s.card ≤ 3^(m+2-D) := by
  have h : (s.image f).card ≤ 3^(m+1-(D-1)) := by
    apply packV (image_subset_iff.mpr hm)
    intro x hx y hy hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    exact linear_separation hd (sep t ht u hu) hv
  rw [← card_image_of_injOn (f := f) (fun _ ht _ hu => inj _ ht _ hu)]
  exact h.trans (nPow (by omega))

structure Node where
  z : R
  d : R
  x : R
  a : R

def Node.mark (t : Node) : Pt := (t.z,t.d)
def Node.horiz (t : Node) : R := t.d*t.a

theorem Node.eq {t u : Node} (hz : t.z = u.z) (hd : t.d = u.d) (hx : t.x = u.x)
    (ha : t.a = u.a) : t = u := by
  cases t; cases u; congr

structure Link (g : Row n) (D A : ℕ) (Q E θ : R) (t : Node) : Prop where
  hd : t.d ∈ sfM D
  cop : IsCoprime t.d g.c
  hx : t.x ∈ V (n/3+1)
  div : t.d ∣ g.eval t.x
  ha : t.a ∈ M A
  prime : Irreducible t.a
  acop : IsCoprime t.a t.d
  hz : t.z ∈ V Q.natDegree
  inv : IsCoprime Q (t.horiz*E)
  fit : Q ∣ t.x+θ-t.horiz*E*t.z

variable {t u w b : Node}

theorem Link.md (h : Link g D A Q E θ t) : t.d ∈ M D := (sfMem.mp h.hd).1

theorem Link.mon (h : Link g D A Q E θ t) : t.d.Monic := (mMem.mp h.md).1

theorem Link.deg (h : Link g D A Q E θ t) : t.d.natDegree = D := (mMem.mp h.md).2

theorem Link.horiz_mem (h : Link g D A Q E θ t) : t.horiz ∈ M (D+A) := by
  obtain ⟨ha,he⟩ := mMem.mp h.ha
  exact mMem.mpr ⟨h.mon.mul ha,by rw [Node.horiz,natDegree_mul h.mon.ne_zero ha.ne_zero,h.deg,he]⟩

theorem Link.ext (h : Link g D A Q E θ t) (h' : Link g D A Q E θ u)
    (hd : t.d = u.d) (ha : t.a = u.a) (hx : t.x = u.x) : t = u := by
  apply Node.eq _ hd hx ha
  have he := dvd_sub h'.fit h.fit
  rw [hx,sub_sub_sub_cancel_left,Node.horiz,Node.horiz,← hd,← ha,← mul_sub] at he
  exact sub_smol (h.inv.dvd_of_dvd_mul_left he) h.hz h'.hz

theorem Link.sep (h : Link g D A Q E θ t) (h' : Link g D A Q E θ u)
    (hd : t.d = u.d) : t.d ∣ X*(t.x-u.x) :=
  Row.sep (sfMem.mp h.hd).2 h.cop h.div (hd.symm ▸ h'.div)

theorem Link.line (h : Link g D A Q E θ t) (h' : Link g D A Q E θ u)
    (hz : t.z = u.z) : Q ∣ t.x-u.x-(t.horiz-u.horiz)*E*t.z := by
  have he := dvd_sub h.fit h'.fit
  rw [← hz] at he
  convert he using 1
  ring

theorem Link.det (h : Link g D A Q E θ t) (h' : Link g D A Q E θ u)
    (h'' : Link g D A Q E θ w) (hz : t.z = u.z) (hz' : t.z = w.z)
    (hq : D+A+n/3+1 ≤ Q.natDegree) :
    (t.horiz-u.horiz)*(t.x-w.x) = (t.horiz-w.horiz)*(t.x-u.x) := by
  have hs := h.line h' hz
  have ht := h.line h'' hz'
  apply sub_smol (d := Q)
  · have he := dvd_sub (dvd_mul_of_dvd_right ht (t.horiz-u.horiz))
      (dvd_mul_of_dvd_right hs (t.horiz-w.horiz))
    convert he using 1
    ring
  · exact vMul (vLe (mSub h.horiz_mem h'.horiz_mem)) (vSub h.hx h''.hx) (by omega)
  · exact vMul (vLe (mSub h.horiz_mem h''.horiz_mem)) (vSub h.hx h'.hx) (by omega)

theorem Link.det_proj (h : Link g D A Q E θ t) (h' : Link g D A Q E θ u)
    (h'' : Link g D A Q E θ w) (hz : t.z = u.z) (hz' : t.z = w.z)
    (hq : D+A+n/3+1 ≤ Q.natDegree) :
    w.d ∣ g.det (t.horiz-u.horiz) (t.horiz*u.x-u.horiz*t.x) := by
  apply Row.det_dvd h''.div
  have he := h.det h' h'' hz hz' hq
  rw [show (t.horiz-u.horiz)*w.x-(t.horiz*u.x-u.horiz*t.x) =
    w.horiz*(t.x-u.x) by linear_combination -he]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem proj_divisor {s : Finset Node} (hs : ∀ t ∈ s, Link g D A Q E θ t)
    (hz : ∀ t ∈ s, ∀ w ∈ s, t.z = w.z)
    (hd : D+A ≤ n) (hq : D+A+n/3+1 ≤ Q.natDegree) (hn : 0 < n) :
    ∃ p : R, p ≠ 0 ∧ p.natDegree ≤ 20*n ∧ ∀ t ∈ s, t.d ∣ p := by
  by_cases he : ∃ t ∈ s, ∃ u ∈ s, t.horiz ≠ u.horiz
  · obtain ⟨t,ht,u,hu,hne⟩ := he
    have h₁ := hs t ht
    have h₂ := hs u hu
    have hdeg : ∀ a ∈ s, a.horiz.natDegree ≤ n :=
      fun a ha => (mMem.mp (hs _ ha).horiz_mem).2.le.trans hd
    have hx : ∀ a ∈ s, a.x.natDegree ≤ n :=
      fun a ha => (vLe (hs _ ha).hx).trans (by omega)
    refine ⟨_,g.det_ne (sub_ne_zero.mpr hne) (t.horiz*u.x-u.horiz*t.x),g.det_deg
      ((natDegree_sub_le _ _).trans (max_le (hdeg _ ht) (hdeg _ hu))) ?_ hn,
      fun w hw => h₁.det_proj h₂ (hs _ hw) (hz _ ht _ hu) (hz _ ht _ hw) hq⟩
    exact (natDegree_sub_le _ _).trans (max_le
      ((natDegree_mul_le.trans (Nat.add_le_add (hdeg _ ht) (hx _ hu))).trans (by omega))
      ((natDegree_mul_le.trans (Nat.add_le_add (hdeg _ hu) (hx _ ht))).trans (by omega)))
  · push Not at he
    by_cases h : s.Nonempty
    · obtain ⟨t,ht⟩ := h
      obtain ⟨hp,hp'⟩ := mMem.mp (hs _ ht).horiz_mem
      exact ⟨_,hp.ne_zero,by omega,fun u hu => by rw [he _ ht _ hu]; exact dvd_mul_right _ _⟩
    · exact ⟨1,one_ne_zero,by simp,fun t ht => (h ⟨t,ht⟩).elim⟩

theorem projected (hl : Band n k r l D) (hQ : Q.Monic) (hsq : Squarefree Q)
    (hq : D+A+n/3+1 ≤ Q.natDegree) (ht : Q.natDegree ≤ 2*(n/3))
    {s : Finset Node} (hs : ∀ t ∈ s, Link g D A Q E θ t)
    (hp : ∀ t ∈ s, t.z ∈ peaks (2*(r*k)) k Q) :
    (s.image Node.mark).card ≤ 3^(n/3+46*(r*k)+k) := by
  refine packStep (j := k) Prod.fst ?_ (peaks_bound hl.fixed hQ hsq ht) ?_ le_rfl
  · intro a ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    exact hp _ ht
  intro z _ u hu
  let v := s.filter fun t => t.z = z
  have hv : ∀ t ∈ v, Link g D A Q E θ t := fun t ht => hs _ (mem_filter.mp ht).1
  obtain ⟨p,hn,hd,hdiv⟩ := proj_divisor hv
    (fun t ht w hw => (mem_filter.mp ht).2.trans (mem_filter.mp hw).2.symm)
    (by omega) hq hl.fixed.small.pos
  refine packRange Prod.snd ?_ (hl.fixed.small.div p hn hd) ?_
  · intro a ha
    obtain ⟨ha',ha''⟩ := hu _ ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha'
    exact (div_mem hn).mpr ⟨(hs _ ht).mon,hdiv t (mem_filter.mpr ⟨ht,ha''⟩)⟩
  · exact fun a ha b hb he => Prod.ext ((hu _ ha).2.trans (hu _ hb).2.symm) he

theorem Link.equal_x (h : Link g D A Q E θ t) (h' : Link g D A Q E θ u)
    (hm : t.mark = u.mark) (ha : t.a = u.a) (hq : n/3+1 ≤ Q.natDegree) :
    t = u := by
  have hz : t.z = u.z := congrArg Prod.fst hm
  have hd : t.d = u.d := congrArg Prod.snd hm
  have hh := h.line h' hz
  simp only [Node.horiz,hd,ha,sub_self,zero_mul,sub_zero] at hh
  exact h.ext h' hd ha (sub_smol hh (vMono h.hx hq) (vMono h'.hx hq))

theorem Link.cross (h : Link g D A Q E θ t) (h' : Link g D A Q E θ u)
    (hm : t.mark = u.mark) :
    Q ∣ u.a*(t.x+θ)-t.a*(u.x+θ) := by
  have hz : t.z = u.z := congrArg Prod.fst hm
  have hd : t.d = u.d := congrArg Prod.snd hm
  have he := dvd_sub (dvd_mul_of_dvd_right h.fit u.a) (dvd_mul_of_dvd_right h'.fit t.a)
  rw [Node.horiz,Node.horiz,hd,hz] at he
  convert he using 1
  ring

theorem Link.compare (h : Link g D A Q E θ t) (h' : Link g D A Q E θ u)
    (h₁ : Link g D A Q E θ w) (h₂ : Link g D A Q E θ b)
    (hm : t.mark = u.mark) (hm' : w.mark = b.mark)
    (ha : t.a = w.a) (hb : u.a = b.a) (hq : A+n/3+1 ≤ Q.natDegree) :
    u.a*(t.x-w.x) = t.a*(u.x-b.x) := by
  apply sub_smol (d := Q)
  · have he := dvd_sub (h.cross h' hm) (h₁.cross h₂ hm')
    rw [← ha,← hb] at he
    convert he using 1
    ring
  · exact vMul (mMem.mp h'.ha).2.le (vSub h.hx h₁.hx) (by omega)
  · exact vMul (mMem.mp h.ha).2.le (vSub h'.hx h₂.hx) (by omega)

theorem Link.separated (h : Link g D A Q E θ t) (h' : Link g D A Q E θ u)
    (h₁ : Link g D A Q E θ w) (h₂ : Link g D A Q E θ b)
    (hm : t.mark = u.mark) (hm' : w.mark = b.mark) (hne : t.a ≠ u.a)
    (hd : t.d = w.d) (ha : t.a = w.a) (hb : u.a = b.a) (hq : A+n/3+1 ≤ Q.natDegree) :
    t.d*t.a ∣ X*(t.x-w.x) := by
  have he := h.compare h' h₁ h₂ hm hm' ha hb hq
  have hc : IsCoprime t.a u.a := h.prime.coprime_iff_not_dvd.mpr fun he =>
    hne (eq_of_monic_of_dvd_of_natDegree_le (mMem.mp h.ha).1 (mMem.mp h'.ha).1 he
      ((mMem.mp h'.ha).2.trans (mMem.mp h.ha).2.symm).le).symm
  exact h.acop.symm.mul_dvd (h.sep h₁ hd)
    (dvd_mul_of_dvd_right (hc.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_right t.a (u.x-b.x))) X)

theorem Link.same_pair (h : Link g D A Q E θ t) (h' : Link g D A Q E θ u)
    (h₁ : Link g D A Q E θ w) (h₂ : Link g D A Q E θ b)
    (hm : t.mark = u.mark) (hm' : w.mark = b.mark)
    (hd : t.d = w.d) (ha : t.a = w.a) (hb : u.a = b.a) (hq : A+n/3+1 ≤ Q.natDegree)
    (hx : t.x = w.x) : (t,u) = (w,b) := by
  have he := h.compare h' h₁ h₂ hm hm' ha hb hq
  rw [hx,sub_self,mul_zero] at he
  have hx' := sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left h.prime.ne_zero)
  have hd' : u.d = b.d :=
    (congrArg Prod.snd hm.symm).trans (hd.trans (congrArg Prod.snd hm'))
  exact Prod.ext (h.ext h₁ hd ha hx) (h'.ext h₂ hd' hb hx')

def twins {T Y : Type} (s : Finset T) (f : T → Y) [DecidableEq Y] :=
  (s ×ˢ s).filter fun p => f p.1 = f p.2

theorem cs_card {T Y : Type} (s : Finset T) (f : T → Y) [DecidableEq Y] :
    s.card^2 ≤ (s.image f).card * (twins s f).card := by
  have hc := sum_mul_sq_le_sq_mul_sq (s.image f) (fun _ => (1:ℕ))
    (fun y => (s.filter fun t => f t = y).card)
  simp only [one_mul,one_pow,sum_const,Nat.nsmul_eq_mul,mul_one,← card_eq_sum_card_image] at hc
  refine hc.trans (Nat.mul_le_mul_left _ ?_)
  have hm : ∀ p ∈ twins s f, f p.1 ∈ s.image f :=
    fun p hp => mem_image_of_mem _ (mem_product.mp (mem_filter.mp hp).1).1
  rw [card_eq_sum_card_fiberwise hm]
  exact sum_le_sum fun y _ => by
    rw [pow_two,← card_product]
    apply card_le_card
    intro p hp
    obtain ⟨ht,hu⟩ := mem_product.mp hp
    obtain ⟨ht',he⟩ := mem_filter.mp ht
    obtain ⟨hu',he'⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ht',hu'⟩,he.trans he'.symm⟩,he⟩

theorem count_links {s : Finset Node} (hs : ∀ t ∈ s, Link g D A Q E θ t)
    (hd : D ≤ n/3) : s.card ≤ 3^(n/3+A+2) := by
  have ht : (M D ×ˢ M A).card ≤ 3^(D+A) := by rw [card_product,mCard,mCard,pow_add]
  refine packStep (j := n/3+2-D) (fun t => (t.d,t.a))
    (fun t h => mem_product.mpr ⟨(hs t h).md,(hs t h).ha⟩) ht ?_ (by omega)
  rintro ⟨d,a⟩ h v hv
  have h₁ (t : Node) (ht : t ∈ v) : Link g D A Q E θ t := hs _ (hv _ ht).1
  have h₂ (t : Node) (ht : t ∈ v) : t.d = d := congrArg Prod.fst (hv _ ht).2
  have h₃ (t : Node) (ht : t ∈ v) : t.a = a := congrArg Prod.snd (hv _ ht).2
  refine linear_pack Node.x (fun t ht => (h₁ _ ht).hx) (mMem.mp (mem_product.mp h).1).2 ?_ ?_
  · intro t ht u hu
    rw [← h₂ t ht]
    exact (h₁ _ ht).sep (h₁ _ hu) ((h₂ _ ht).trans (h₂ _ hu).symm)
  · exact fun t ht u hu => (h₁ _ ht).ext (h₁ _ hu) ((h₂ _ ht).trans (h₂ _ hu).symm)
      ((h₃ _ ht).trans (h₃ _ hu).symm)

theorem count_equal {s : Finset Node} (hs : ∀ t ∈ s, Link g D A Q E θ t)
    (hd : D ≤ n/3) (hq : n/3+1 ≤ Q.natDegree) :
    ((twins s Node.mark).filter fun p => p.1.a = p.2.a).card ≤ 3^(n/3+A+2) := by
  have he (p : Node × Node) (hp : p ∈ (twins s Node.mark).filter fun p => p.1.a = p.2.a) :
      p.1 = p.2 := by
    obtain ⟨ht,ha⟩ := mem_filter.mp hp
    obtain ⟨hm,he⟩ := mem_filter.mp ht
    obtain ⟨h,h'⟩ := mem_product.mp hm
    exact (hs _ h).equal_x (hs _ h') he ha hq
  exact packRange Prod.fst
    (fun p hp => (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1)
    (count_links hs hd) (fun p hp q hq h => Prod.ext h ((he _ hp).symm.trans (h.trans (he _ hq))))

theorem count_distinct {s : Finset Node} (hs : ∀ t ∈ s, Link g D A Q E θ t)
    (hd : D+A ≤ n/3) (hq : A+n/3+1 ≤ Q.natDegree) :
    ((twins s Node.mark).filter fun p => ¬p.1.a = p.2.a).card ≤ 3^(n/3+A+2) := by
  have ht : (M D ×ˢ M A ×ˢ M A).card ≤ 3^(D+(A+A)) := by
    rw [card_product,card_product,mCard,mCard,pow_add,pow_add]
  refine packStep (j := n/3+2-(D+A)) (fun p => (p.1.d,p.1.a,p.2.a)) ?_ ht ?_ (by omega)
  · intro p hp
    obtain ⟨h,h'⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
    exact mem_product.mpr ⟨(hs _ h).md,mem_product.mpr ⟨(hs _ h).ha,(hs _ h').ha⟩⟩
  rintro ⟨d,a,b⟩ hh v hv
  obtain ⟨hd',he⟩ := mMem.mp (mem_product.mp hh).1
  obtain ⟨ha',he'⟩ := mMem.mp (mem_product.mp (mem_product.mp hh).2).1
  have hdeg : (d*a).natDegree = D+A := by rw [natDegree_mul hd'.ne_zero ha'.ne_zero,he,he']
  have h₁ (p : Node × Node) (hp : p ∈ v) : Link g D A Q E θ p.1 :=
    hs _ (mem_product.mp (mem_filter.mp (mem_filter.mp (hv _ hp).1).1).1).1
  have h₂ (p : Node × Node) (hp : p ∈ v) : Link g D A Q E θ p.2 :=
    hs _ (mem_product.mp (mem_filter.mp (mem_filter.mp (hv _ hp).1).1).1).2
  have hm (p : Node × Node) (hp : p ∈ v) : p.1.mark = p.2.mark :=
    (mem_filter.mp (mem_filter.mp (hv _ hp).1).1).2
  have hdv (p : Node × Node) (hp : p ∈ v) : p.1.d = d := congrArg Prod.fst (hv _ hp).2
  have hav (p : Node × Node) (hp : p ∈ v) : p.1.a = a :=
    congrArg Prod.fst (congrArg Prod.snd (hv _ hp).2)
  have hbv (p : Node × Node) (hp : p ∈ v) : p.2.a = b :=
    congrArg Prod.snd (congrArg Prod.snd (hv _ hp).2)
  refine linear_pack (fun p => p.1.x) (fun p hp => (h₁ _ hp).hx) hdeg ?_ ?_
  · intro p hp q hq'
    rw [← hdv p hp,← hav p hp]
    exact (h₁ _ hp).separated (h₂ _ hp) (h₁ _ hq') (h₂ _ hq') (hm _ hp) (hm _ hq')
      (mem_filter.mp (hv _ hp).1).2 ((hdv _ hp).trans (hdv _ hq').symm)
      ((hav _ hp).trans (hav _ hq').symm) ((hbv _ hp).trans (hbv _ hq').symm) hq
  · exact fun p hp q hq' => (h₁ _ hp).same_pair (h₂ _ hp) (h₁ _ hq') (h₂ _ hq')
      (hm _ hp) (hm _ hq') ((hdv _ hp).trans (hdv _ hq').symm)
      ((hav _ hp).trans (hav _ hq').symm) ((hbv _ hp).trans (hbv _ hq').symm) hq

def boost (r k : ℕ) := 10000*(r*k)

theorem incidence (hl : Band n k r l D) (hQ : Q.Monic) (hsq : Squarefree Q)
    (hq : 2*(n/3) ≤ Q.natDegree+3000*k) (ht : Q.natDegree ≤ 2*(n/3))
    {s : Finset Node} (hs : ∀ t ∈ s, Link g D (boost r k) Q E θ t)
    (hp : ∀ t ∈ s, t.z ∈ peaks (2*(r*k)) k Q) :
    s.card ≤ 3^(n/3+boost r k-100*k) := by
  have := hl.gap
  have := hl.mul
  have := hl.big
  have h₁ := projected hl hQ hsq (by unfold boost; omega) ht hs hp
  have h₂ : (twins s Node.mark).card ≤ 3^(n/3+boost r k+3) := by
    rw [← card_filter_add_card_filter_not (s := twins s Node.mark) (fun p => p.1.a = p.2.a)]
    refine (Nat.add_le_add (count_equal hs (by omega) (by omega))
      (count_distinct hs (by unfold boost; omega) (by unfold boost; omega))).trans ?_
    rw [show n/3+boost r k+3 = n/3+boost r k+2+1 by omega,pow_succ _ (n/3+boost r k+2)]
    omega
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  refine (cs_card _ _).trans ((Nat.mul_le_mul h₁ h₂).trans ?_)
  rw [← pow_add,← pow_mul]
  exact nPow (by unfold boost; omega)

end SliceShift
end

/-
SPDX-License-Identifier: Apache-2.0
Squarefree denominators and the character of a short translate.
-/
open Polynomial Finset EEJ
open scoped Classical
noncomputable section
namespace SliceShift
open FlatThree

variable {n k D l r m H : ℕ} {c Q E z θ x y d a v S W u b Z p q i j : R} {g : Row n}

theorem cop_of_common (ha : a ≠ 0) (h : IsCoprime p (GCDMonoid.gcd a b))
    (hp : p ∣ a) : IsCoprime p b := by
  refine isCoprime_of_prime_dvd (fun he => ne_zero_of_dvd_ne_zero ha hp he.1) ?_
  intro f hf h₁ h₂
  exact hf.not_isUnit (h.isUnit_of_dvd' h₁ (dvd_gcd (h₁.trans hp) h₂))

theorem clean_denom (hu : u ≠ 0) (hn : ¬heavy k u)
    (ha : a ≠ 0) (hd : a.natDegree ≤ 201*k) :
    ∃ p i : R, p.Monic ∧ Squarefree p ∧ i ≠ 0 ∧ IsCoprime p a ∧ IsCoprime p i ∧
      i.natDegree ≤ 1101*k ∧ u = p*i := by
  obtain ⟨s,v,hs,hv,hsv⟩ := square_part hu
  have h : s.natDegree < 300*k := lt_of_not_ge fun h =>
    hn ⟨s,hs,h,⟨v,hsv⟩⟩
  obtain ⟨p,c,hp,hsq,hpc,hc,hc',he⟩ := strip_coprime hv (mul_ne_zero ha hs.ne_zero)
  have hcn := right_ne_zero_of_mul (he ▸ hv.ne_zero : p*c ≠ 0)
  refine ⟨p,s^2*c,hp,hsq,mul_ne_zero (pow_ne_zero 2 hs.ne_zero) hcn,hpc.of_mul_right_left,
    hpc.of_mul_right_right.pow_right.mul_right hc,?_,?_⟩
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_pow]
    rw [natDegree_mul ha hs.ne_zero] at hc'
    omega
  · rw [hsv,he]; ring

structure ClearRow (g : Row n) (u : R) (k : ℕ) : Prop where
  un : u ≠ 0
  ud : u.natDegree ≤ n/3
  vd : g.v.natDegree ≤ n/3
  uh : ¬heavy k u
  vh : ¬heavy k g.v
  low : n/3 ≤ u.natDegree + 110*k
  low' : n/3 ≤ g.v.natDegree + 110*k
  cross : (GCDMonoid.gcd u g.v).natDegree ≤ 100*k
  dc : g.c.natDegree ≤ k

structure Split (g : Row n) (u : R) (k : ℕ) (Q : R) where
  p : R
  q : R
  i : R
  j : R
  shift : R
  mon : Q.Monic
  sf : Squarefree Q
  pq : Q = p*q
  pi : u = p*i
  qj : g.v = q*j
  clean : IsCoprime Q (i*j)
  left : p ∣ shift
  right : q ∣ g.c*shift+g.w
  short : (i*j).natDegree ≤ 2300*k
  low : 2*(n/3) ≤ Q.natDegree+3000*k
  high : Q.natDegree ≤ 2*(n/3)

def Split.res (s : Split g u k Q) := s.i*s.j

theorem Split.factor (s : Split g u k Q) : u*g.v = Q*s.res := by
  simp only [s.pi,s.qj,s.pq,Split.res]
  ring

theorem Split.res_ne (s : Split g u k Q) (hu : u ≠ 0) : s.res ≠ 0 :=
  right_ne_zero_of_mul (s.factor ▸ mul_ne_zero hu g.vn : Q*s.res ≠ 0)

theorem Split.pn (s : Split g u k Q) : s.p ≠ 0 :=
  left_ne_zero_of_mul (s.pq ▸ s.mon.ne_zero : s.p*s.q ≠ 0)

theorem Split.qn (s : Split g u k Q) : s.q ≠ 0 :=
  right_ne_zero_of_mul (s.pq ▸ s.mon.ne_zero : s.p*s.q ≠ 0)

theorem get_split (h : ClearRow g u k) (hd : (GCDMonoid.gcd (u*g.v) d).natDegree ≤ 100*k) :
    ∃ Q ∈ divs (u*g.v), Nonempty (Split g u k Q) ∧ IsCoprime Q d := by
  let a := g.c * GCDMonoid.gcd u g.v * GCDMonoid.gcd (u*g.v) d
  have hn := mul_ne_zero h.un g.vn
  have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero g.mon.ne_zero (gcd_ne_zero_of_left h.un))
    (gcd_ne_zero_of_left hn)
  have hda : a.natDegree ≤ 201*k := by
    refine natDegree_mul_le.trans ((Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add h.dc h.cross)) hd).trans ?_)
    omega
  obtain ⟨p,i,hp,hps,hi,hpa,hpi,hid,hup⟩ := clean_denom h.un h.uh ha hda
  obtain ⟨q,j,hq,hqs,hj,hqa,hqj,hjd,hvq⟩ := clean_denom g.vn h.vh ha hda
  have hpv := cop_of_common h.un hpa.of_mul_right_left.of_mul_right_right (show p ∣ u from ⟨i,hup⟩)
  have hqu : IsCoprime q u := cop_of_common g.vn
    (by rw [gcd_comm]; exact hqa.of_mul_right_left.of_mul_right_right) ⟨j,hvq⟩
  rw [hvq] at hpv
  rw [hup] at hqu
  have hpc := hpv.of_mul_right_left
  have hcq := hqa.of_mul_right_left.of_mul_right_left.mul_right hpc.symm
  obtain ⟨t,_,ht⟩ := residue_inverse hq hcq (-g.w)
  have hrt : q ∣ g.c*(p*t)+g.w := by
    rw [show g.c*(p*t)+g.w = -(-g.w-g.c*p*t) by ring]
    exact dvd_neg.mpr ht
  have hdiv : p*q ∣ u*g.v := mul_dvd_mul ⟨i,hup⟩ ⟨j,hvq⟩
  have hs := (hp.mul hq).ne_zero
  have hd' : (i*j).natDegree ≤ 2300*k := natDegree_mul_le.trans
    ((Nat.add_le_add hid hjd).trans (by omega))
  have hdeg : u.natDegree+g.v.natDegree = (p*q).natDegree+(i*j).natDegree := by
    rw [← natDegree_mul h.un g.vn,← natDegree_mul hs (mul_ne_zero hi hj),hup,hvq]
    ring_nf
  refine ⟨p*q,(div_mem hn).mpr ⟨hp.mul hq,hdiv⟩,⟨⟨p,q,i,j,p*t,hp.mul hq,
    squarefree_mul_iff.mpr ⟨hpc.isRelPrime,hps,hqs⟩,rfl,hup,hvq,
    (hpi.mul_right hpv.of_mul_right_right).mul_left (hqu.of_mul_right_right.mul_right hqj),
    dvd_mul_right _ _,hrt,hd',?_,?_⟩⟩,
    cop_of_common hn (hpa.of_mul_right_right.mul_left hqa.of_mul_right_right) hdiv⟩
  · have := h.low
    have := h.low'
    omega
  · have := h.ud
    have := h.vd
    omega

theorem Split.inverse (s : Split g u k Q) (hd : IsCoprime Q d)
    (ha : IsCoprime a (u*g.v)) : IsCoprime Q (d*a*s.res) := by
  have hc : IsCoprime Q a :=
    ha.symm.of_isCoprime_of_dvd_left (show Q ∣ u*g.v from ⟨_,s.factor⟩)
  exact (hd.mul_right hc).mul_right s.clean

theorem Split.symbol (s : Split g u k Q) (hu : u ≠ 0)
    (hz : Q ∣ x+s.shift-d*s.res*z) :
    ∃ w : ℝ, |w| ≤ 1 ∧ ∀ b : R,
      (Jc (x+d*s.res*b) u : ℝ) * (Jc (g.c*(x+d*s.res*b)-g.w) g.v : ℝ) =
      w * (Jc (z+b) Q : ℝ) := by
  have hi := left_ne_zero_of_mul (s.res_ne hu)
  have hj := right_ne_zero_of_mul (s.res_ne hu)
  have hp : s.p ∣ x-d*s.res*z := by
    have ht := dvd_sub ((show s.p ∣ Q from ⟨_,s.pq⟩).trans hz) s.left
    convert ht using 1
    ring
  have hq : s.q ∣ g.c*x-g.w-g.c*(d*s.res)*z := by
    have ht := dvd_sub (dvd_mul_of_dvd_right ((show s.q ∣ Q from ⟨_,s.pq.trans (mul_comm _ _)⟩).trans hz)
      g.c) s.right
    convert ht using 1
    ring
  let L := (Jc (d*s.res) s.p : ℝ) * (Jc x s.i : ℝ)
  let T := (Jc (g.c*(d*s.res)) s.q : ℝ) * (Jc (g.c*x-g.w) s.j : ℝ)
  refine ⟨L*T,prod_small (prod_small (Jc_small ..) (Jc_small ..))
    (prod_small (Jc_small ..) (Jc_small ..)),?_⟩
  intro b
  have h₁ : Jc (x+d*s.res*b) u = (Jc (d*s.res) s.p * Jc x s.i)*Jc (z+b) s.p := by
    have he : d*s.res = d*s.j*s.i := by unfold Split.res; ring
    rw [he] at hp
    simp only [s.pi,he]
    exact Jc_line s.pn hi hp b
  have h₂ : Jc (g.c*(x+d*s.res*b)-g.w) g.v =
      (Jc (g.c*(d*s.res)) s.q * Jc (g.c*x-g.w) s.j)*Jc (z+b) s.q := by
    have he : g.c*(d*s.res) = (g.c*d*s.i)*s.j := by unfold Split.res; ring
    rw [he] at hq
    rw [s.qj,show g.c*(x+d*s.res*b)-g.w = g.c*x-g.w+g.c*(d*s.res)*b by ring,he]
    exact Jc_line s.qn hj hq b
  unfold L T
  simp only [h₁,h₂,s.pq,J_mul_right s.pn s.qn]
  push_cast
  ring

theorem same_move (hx : x ≠ 0) (hy : y ∈ V x.natDegree) :
    x+y ≠ 0 ∧ sameTop (x+y) x := by
  rcases vIff.mp hy with hh|hh
  · rw [hh,add_zero]; exact ⟨hx,rfl,rfl⟩
  have hc := leadingCoeff_add_of_degree_lt (degree_lt_degree hh)
  rw [add_comm] at hc
  exact ⟨leadingCoeff_ne_zero.mp (hc.symm ▸ leadingCoeff_ne_zero.mpr hx),
    natDegree_add_eq_left_of_natDegree_lt hh,hc⟩

theorem same_mul (hn : Z ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (h : sameTop x y) :
    sameTop (Z*x) (Z*y) := by
  unfold sameTop
  rw [natDegree_mul hn hx,natDegree_mul hn hy,leadingCoeff_mul,leadingCoeff_mul,h.1,h.2]
  exact ⟨rfl,rfl⟩

theorem pellet_le (p q : R) : |(pelletCoeff p q : ℝ)| ≤ 1 := by
  suffices |pelletCoeff p q| ≤ 1 by exact_mod_cast this
  exact int_small (int_small (by rw [abs_pow]; simp) (chi_small _)) (rho_small _ _)

theorem pellet_same {a' b' : R} (h : sameTop a a') (h' : sameTop b b') :
    pelletCoeff a b = pelletCoeff a' b' := by
  rw [pelletCoeff,pelletCoeff,h.1,h.rho_left,h'.rho_right]

theorem same_monic {x y : R} (h : x ∈ M n) (h' : y ∈ M n) : sameTop x y :=
  ⟨(mMem.mp h).2.trans (mMem.mp h').2.symm,
    (mMem.mp h).1.leadingCoeff.trans (mMem.mp h').1.leadingCoeff.symm⟩

theorem form_coeff (f : Bool) (_hx : x ≠ 0) (hu : u ≠ 0) (hm : form f x u ∈ M n) :
    ∃ w : ℝ, |w| ≤ 1 ∧ ∀ y, y ≠ 0 → sameTop y x → form f y u ∈ M n →
      mu (form f y u) = w * (Jc y u : ℝ) := by
  cases f
  · refine ⟨_,pellet_le (form false x u) u,?_⟩
    intro y _ _ h
    have ht := pellet_same (same_monic h hm) (show sameTop u u from ⟨rfl,rfl⟩)
    have he := pellet_G (p := pair false y u) (mMem.mp h).1 hu
    change mu (form false y u) = ((pelletCoeff (form false y u) u * Jc y u : ℤ) : ℝ) at he
    rw [he,ht,Int.cast_mul]
  · refine ⟨_,prod_small (pellet_le (form true x u) x)
      (show |(rho x u : ℝ)| ≤ 1 by exact_mod_cast rho_small x u),?_⟩
    intro y hy hs h
    have ht := pellet_same (same_monic h hm) hs
    have he := pellet_G (p := pair true y u) (mMem.mp h).1 hy
    change mu (form true y u) = ((pelletCoeff (form true y u) y * Jc u y : ℤ) : ℝ) at he
    rw [he,ht,J_recip hu hy,hs.rho_left,Int.cast_mul,Int.cast_mul,mul_assoc]

theorem scalar_coeff (f : Bool) (hx : x ≠ 0) (hu : u ≠ 0)
    (hn : Z ≠ 0) (hz : Z.natDegree = 0) (hm : Z^3*form f x u ∈ M n) :
    ∃ w : ℝ, |w| ≤ 1 ∧ ∀ y, y ≠ 0 → sameTop y x → Z^3*form f y u ∈ M n →
      mu (Z^3*form f y u) = w * (Jc y u : ℝ) := by
  rw [← form_scale] at hm
  obtain ⟨w,hw,he⟩ := form_coeff f (mul_ne_zero hn hx) (mul_ne_zero hn hu) hm
  refine ⟨_,prod_small hw (Jc_small Z u),?_⟩
  intro y hy hs h
  rw [← form_scale] at h ⊢
  rw [he _ (mul_ne_zero hn hy) (same_mul hn hy hx hs) h,J_mul_right hn hu,
    jac_deg0 hn ((nm_natDegree hn).trans hz),one_mul,J_mul_left hu,Int.cast_mul,mul_assoc]

def term (g : Row n) (u Z x : R) : ℝ := mu (form g.flip x u)*mu (Z^3*g.eval x)

theorem term_le (g : Row n) (u Z x : R) : |term g u Z x| ≤ 1 :=
  prod_small (mu_le _) (mu_le _)

structure Strip (g : Row n) (u Z : R) (B : Finset R) (k l : ℕ) : Prop where
  row : ClearRow g u k
  zn : Z ≠ 0
  zd : Z.natDegree = 0
  sub : B ⊆ V (n/3+1)
  add : ∀ x ∈ B, ∀ b ∈ V (n/3-l), x+b ∈ B
  left : ∀ x ∈ B, form g.flip x u ∈ M (n-3*l)
  right : ∀ x ∈ B, Z^3*g.eval x ∈ M n

variable {B : Finset R}

def high (g : Row n) (k : ℕ) (x : R) : Prop :=
  x ∉ V (n/3-100*k) ∧ g.c*x-g.w ∉ V (n/3-100*k)

def step (s : Split g u k Q) (d a b : R) := d*a*s.res*b

theorem step_low (hl : Band n k r l D) (s : Split g u k Q)
    (hd : d ∈ M D) (ha : a ∈ M (boost r k)) (hb : b ∈ V (2*(r*k))) :
    step s d a b ∈ V (n/3-110*k) := by
  have hs : s.res.natDegree ≤ 2300*k := s.short
  have hdeg := natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add (mMem.mp hd).2.le (mMem.mp ha).2.le)) hs)
  exact vMul hdeg hb (by have := hl.gap; have := hl.mul; unfold boost; omega)

theorem step_mem (hl : Band n k r l D) (ht : Strip g u Z B k l) (s : Split g u k Q)
    (hd : d ∈ M D) (ha : a ∈ M (boost r k)) (hb : b ∈ V (2*(r*k)))
    (hx : x ∈ B) : x+step s d a b ∈ B :=
  ht.add _ hx _ (vMono (step_low hl s hd ha hb) (by have := hl.width; omega))

theorem high_move (hl : Band n k r l D) (ht : Strip g u Z B k l) (s : Split g u k Q)
    (hd : d ∈ M D) (ha : a ∈ M (boost r k)) (hb : b ∈ V (2*(r*k)))
    (hh : high g k x) :
    (x+step s d a b ≠ 0 ∧ sameTop (x+step s d a b) x) ∧
    (g.c*(x+step s d a b)-g.w ≠ 0 ∧ sameTop (g.c*(x+step s d a b)-g.w) (g.c*x-g.w)) := by
  have h₁ := not_or.mp (mt vIff.mpr hh.1)
  have h₂ := not_or.mp (mt vIff.mpr hh.2)
  have hd' := step_low hl s hd ha hb
  rw [show g.c*(x+step s d a b)-g.w = (g.c*x-g.w)+g.c*step s d a b by ring]
  exact ⟨same_move h₁.1 (vMono hd' (by have := h₁.2; omega)),
    same_move h₂.1 (vMul ht.row.dc hd' (by have := hl.slack; have := h₂.2; omega))⟩

theorem term_formula (hl : Band n k r l D) (ht : Strip g u Z B k l) (s : Split g u k Q)
    (hd : d ∈ M D) (ha : a ∈ M (boost r k)) (hx : x ∈ B) (hh : high g k x)
    (hz : Q ∣ x+s.shift-d*a*s.res*z) :
    ∃ w : ℝ, |w| ≤ 1 ∧ ∀ b ∈ V (2*(r*k)),
      term g u Z (x+step s d a b) = w*(Jc (z+b) Q : ℝ) := by
  have h₁ := (not_or.mp (mt vIff.mpr hh.1)).1
  have h₂ := (not_or.mp (mt vIff.mpr hh.2)).1
  obtain ⟨w,hw,he⟩ := form_coeff _ h₁ ht.row.un (ht.left _ hx)
  obtain ⟨w',hw',he'⟩ := scalar_coeff _ h₂ g.vn ht.zn ht.zd (ht.right _ hx)
  obtain ⟨f,hf,heq⟩ := s.symbol ht.row.un hz
  refine ⟨_,prod_small (prod_small hw hw') hf,?_⟩
  intro b hb
  obtain ⟨⟨hy,hs⟩,⟨hy',hs'⟩⟩ := high_move hl ht s hd ha hb hh
  have ht' := step_mem hl ht s hd ha hb hx
  rw [term,he _ hy hs (ht.left _ ht'),Row.eval,he' _ hy' hs' (ht.right _ ht'),mul_assoc (w*w'),
    ← heq b,step]
  ring

end SliceShift
