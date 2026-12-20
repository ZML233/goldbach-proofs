import Mathlib
import Conjectures.TwinPrimes.ChangingOneSmallFactorAndReversingTheProductivePrimeClass.Parameters

open Filter Finset Topology
noncomputable section
namespace ProductiveT70


variable {m : ℕ} {L : ℝ} {a : Fin m → ℕ}

lemma width_bounds (hm : 1 ≤ m) : 1 < width m ∧ width m ≤ 2 := by
  have hmR : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  unfold width
  have h : (0:ℝ) < 1 / (100 * (m:ℝ)) := by positivity
  have h' : (1:ℝ) / (100 * (m:ℝ)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  constructor <;> linarith

lemma lam_mono (hL : 2 ≤ L) : Monotone (lam m L) := by
  intro i j hij
  refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by linarith))
  exact Nat.cast_le.mpr (Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide)
    (Nat.sub_le_sub_right hij 1)))

lemma lam_growth (hL : 2 ≤ L) (i : ℕ) (hi : 1 ≤ i) :
    7 * lam m L i ≤ lam m L (i+1) := by
  obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
  have : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  simp only [lam, exponent, Nat.add_sub_cancel, pow_succ, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [show (m:ℝ) * (16^k*16) * Real.log L = 16 * ((m:ℝ) * 16^k * Real.log L) by ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma sum_lam (m : ℕ) (L : ℝ) :
    (∑ i ∈ Icc 1 m, lam m L i) = (total m:ℝ) * Real.log L := by
  rw [show Icc 1 m = Ico 1 (m+1) by ext i; simp, sum_Ico_eq_sum_range,
    Nat.add_sub_cancel, total, Fin.sum_univ_eq_sum_range (exponent m)]
  simp [lam, Nat.cast_sum, sum_mul]

lemma exp_lam (hL : 2 ≤ L) (i : Fin m) :
    Real.exp (lam m L (i.val+1)) = Y m L i := by
  simp only [lam, Nat.add_sub_cancel, Real.exp_nat_mul,
    Real.exp_log (by linarith : 0 < L), Y]

lemma le_Y (hm : 1 ≤ m) (hL : 2 ≤ L) (i : Fin m) :
    2 ≤ Y m L i :=
  hL.trans (le_self_pow₀ (by linarith) (by unfold exponent; positivity))

lemma prod_Y (m : ℕ) (L : ℝ) : (∏ i, Y m L i) = L ^ total m :=
  Finset.prod_pow_eq_pow_sum _ (fun i : Fin m => exponent m i.val) _

lemma box_props (hm : 1 ≤ m) (hL : 2 ≤ L) (ha : a ∈ box m L) (i : Fin m) :
    (a i).Prime ∧ a i % 3 = 1 ∧ Y m L i < (a i:ℝ) ∧ (a i:ℝ) ≤ 2 * Y m L i := by
  obtain ⟨hp,hr⟩ := mem_filter.mp (Fintype.mem_piFinset.mp ha i)
  obtain ⟨hb,hprime⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hb
  have hY : 0 ≤ Y m L i := (by linarith [le_Y hm hL i])
  obtain ⟨hw,hw'⟩ := width_bounds hm
  refine ⟨hprime,hr,(Nat.floor_lt hY).mp hl,?_⟩
  exact (Nat.cast_le.mpr hu).trans
    ((Nat.floor_le (mul_nonneg (by linarith) hY)).trans (mul_le_mul_of_nonneg_right hw' hY))

lemma mem_marks (hm : 1 ≤ m) (hL : 2 ≤ L) (ha : a ∈ box m L) (i : Fin m) :
    a i ∈ marks m (lam m L) i := by
  obtain ⟨hp,_,hl,hu⟩ := box_props hm hL ha i
  have hu' : (a i:ℝ) ≤ Real.exp (2 * lam m L (i.val+1)) := by
    rw [two_mul, Real.exp_add, exp_lam hL]
    exact hu.trans (mul_le_mul_of_nonneg_right (le_Y hm hL i) (by linarith [le_Y hm hL i]))
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,?_⟩,hp,by rwa [exp_lam hL],hu'⟩
  apply (Nat.cast_le (α:=ℝ)).mp
  refine hu'.trans (le_trans ?_ (Nat.le_ceil _))
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (lam_mono hL (Nat.succ_le_of_lt i.isLt)) (by norm_num))

lemma marks_sep (hL : 2 ≤ L) {i j : Fin m} (hij : i < j) {p : ℕ}
    (hi : p ∈ marks m (lam m L) i) (hj : p ∈ marks m (lam m L) j) : False := by
  have hh := Real.exp_lt_exp.mp (((mem_filter.mp hj).2.2.1).trans_le
    (mem_filter.mp hi).2.2.2)
  have hm := (lam_growth (m:=m) hL (i.val+1) (by omega)).trans
    (lam_mono hL (show i.val+1+1 ≤ j.val+1 by omega))
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hn : 0 ≤ lam m L (i.val+1) := by unfold lam; positivity
  linarith

lemma marks_unique (hL : 2 ≤ L) {i j : Fin m} {p : ℕ}
    (hi : p ∈ marks m (lam m L) i) (hj : p ∈ marks m (lam m L) j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (marks_sep hL h hi hj).elim
  · exact h
  · exact (marks_sep hL h hj hi).elim

lemma box_inj (hm : 1 ≤ m) (hL : 2 ≤ L) (ha : a ∈ box m L) : Function.Injective a := by
  intro i j hij
  apply marks_unique hL (mem_marks hm hL ha i)
  rw [hij]
  exact mem_marks hm hL ha j

lemma mult_pos (hm : 1 ≤ m) (hL : 2 ≤ L) (ha : a ∈ box m L) : 0 < mult a :=
  prod_pos fun i _ => (box_props hm hL ha i).1.pos

lemma mult_mod (hm : 1 ≤ m) (hL : 2 ≤ L) (ha : a ∈ box m L) : mult a % 3 = 1 := by
  rw [mult, prod_nat_mod]
  simp only [fun i => (box_props hm hL ha i).2.1, prod_const_one]
  decide

lemma mult_le (hm : 1 ≤ m) (hL : 2 ≤ L) (ha : a ∈ box m L) :
    (mult a:ℝ) ≤ 2^m * L^(total m) := by
  rw [mult,Nat.cast_prod]
  calc
    _ ≤ ∏ i : Fin m, 2 * Y m L i := prod_le_prod₀ (by intros; positivity)
      (fun i _ => (box_props hm hL ha i).2.2.2)
    _ = _ := by rw [prod_mul_distrib,prod_Y,prod_const,card_univ,Fintype.card_fin]

lemma mult_factors (hm : 1 ≤ m) (hL : 2 ≤ L) (ha : a ∈ box m L) :
    (mult a).primeFactors = univ.image a := by
  have he : mult a = ∏ p ∈ univ.image a, p := by
    rw [prod_image (box_inj hm hL ha).injOn]
    rfl
  rw [he]
  apply Nat.primeFactors_prod
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact (box_props hm hL ha i).1

lemma marked_factor (hm : 1 ≤ m) (hL : 2 ≤ L) (ha : a ∈ box m L) (i : Fin m) :
    ((mult a).primeFactors.filter fun p => p ∈ marks m (lam m L) i) = {a i} := by
  rw [mult_factors hm hL ha]
  ext p
  simp only [mem_filter,mem_image,mem_univ,true_and,mem_singleton]
  constructor
  · rintro ⟨⟨j,rfl⟩,hp⟩
    exact congrArg a (marks_unique hL (mem_marks hm hL ha j) hp)
  · rintro rfl
    exact ⟨⟨i,rfl⟩,mem_marks hm hL ha i⟩

lemma mult_inj (hm : 1 ≤ m) (hL : 2 ≤ L) : Set.InjOn mult (box m L : Set (Fin m → ℕ)) := by
  intro a ha b hb he
  funext i
  have hu := marked_factor hm hL ha i
  rw [he,marked_factor hm hL hb] at hu
  simpa using hu.symm

lemma mult_mem (hm : 1 ≤ m) (hL : 2 ≤ L) (ha : a ∈ box m L) :
    mult a ∈ kset m (lam m L) := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨mult_pos hm hL ha,?_⟩,?_,?_,?_⟩
  · apply (Nat.cast_le (α:=ℝ)).mp
    refine le_trans ?_ (Nat.le_ceil _)
    rw [mult, Nat.cast_prod]
    have he : (∑ i ∈ Icc 1 m, lam m L i) = ∑ i : Fin m, lam m L (i.val+1) := by
      rw [sum_lam,total,Nat.cast_sum,sum_mul]
      simp [lam]
    rw [he, mul_sum, Real.exp_sum]
    exact prod_le_prod₀ (by intros; positivity)
      (fun i _ => (mem_filter.mp (mem_marks hm hL ha i)).2.2.2)
  · have hf := Nat.squarefree_prod_primeFactors (mult a)
    rw [mult_factors hm hL ha, prod_image (box_inj hm hL ha).injOn] at hf
    exact hf
  · rw [mult_factors hm hL ha, card_image_of_injOn (box_inj hm hL ha).injOn,
      card_univ,Fintype.card_fin]
  · intro i
    rw [marked_factor hm hL ha]
    exact card_singleton _

lemma badMult_card (hm : 1 ≤ m) {X : ℕ} (hL : 2 ≤ Real.log X) (v : Bool) :
    (badMult m X v).card = (bad m X v).card := by
  apply Finset.card_image_of_injOn
  exact (mult_inj hm hL).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))

lemma badMult_sub (hm : 1 ≤ m) {X : ℕ} (hL : 2 ≤ Real.log X) (v : Bool) :
    badMult m X v ⊆ kset m (lam m (Real.log X)) := by
  intro p hp
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  exact mult_mem hm hL (mem_filter.mp ha).1

end ProductiveT70
