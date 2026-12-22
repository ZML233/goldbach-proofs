import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part11Ball
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part13Goals
-- SPDX-License-Identifier: Apache-2.0

-- Affine
namespace ShiftFactor
open Finset Polynomial Filter ExtractAux
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {D F G A h : K[X]} {s : K} {n j a l : ℕ} {c : ℝ}

lemma shape.monic (h0 : shape c n a s h) (hf : F ∈ monics K n) :
    C s*F+h ∈ monics K n := by
  rcases h0.2.2.2 with ⟨rfl,_,hd⟩|⟨_,hd,he⟩
  · simpa only [map_one,one_mul,monics_add hd] using hf
  obtain ⟨hm,hn⟩ := mem_monics.mp hf
  have hx : (C s*F+h).natDegree ≤ n :=
    natDegree_add_le_of_degree_le (by rw [natDegree_C_mul h0.2.2.1,hn]) hd
  have hy : (C s*F+h).coeff n = 1 := by
    rw [coeff_add,coeff_C_mul,he,←hn,hm.coeff_natDegree]
    ring
  exact mem_monics.mpr ⟨monic_of_degree_le _ (degree_le_natDegree.trans (by exact_mod_cast hx)) hy,
    natDegree_eq_of_le_of_coeff_ne_zero hx (hy.symm ▸ one_ne_zero)⟩

lemma change_class (hd : D ≠ 0) (hg : G ∈ monics K j) (ha : A ≠ 0)
    (hj : A.natDegree+j=n) (hy : A*G+h ∈ monics K n) :
    (classSet D G j l).image (fun F => A*F+h) = classSet (A*D) (A*G+h) n l := by
  rw [class_image hd hg,class_image (mul_ne_zero ha hd) hy,image_image,natDegree_mul ha hd,
    show n-l-(A.natDegree+D.natDegree) = j-l-D.natDegree by omega]
  exact image_congr fun t _ => by simp only [Function.comp_apply]; ring

lemma class_normalize (D G : K[X]) (n l : ℕ) :
    classSet (normalize D) G n l = classSet D G n l := by
  unfold classSet
  ext F
  rw [mem_filter,mem_filter]
  exact and_congr_right fun _ => and_congr normalize_dvd_iff Iff.rfl

omit [Fintype K] in
lemma signs_eq (lam : Bool) (hm : F.Monic) : signs lam F = value lam F := by
  simp [signs,value_eq,hm]


theorem row_progression (K : Type) [Field K] [Fintype K] [DecidableEq K] {T : ℝ} (ht : 1 < T) :
    ∀ᶠ n : ℕ in atTop, ∀ (a j : ℕ) (s : K) (h A D G : K[X]) (l : ℕ) (lam : Bool),
      shape c n a s h → A.Monic → A.natDegree+j=n → D ≠ 0 → G ∈ monics K j →
      D.natDegree+l ≤ n →
      |∑ F ∈ classSet D G j l, kernel lam s h A F| ≤ charBudget K n T := by
  filter_upwards [progression K ht] with n hn a j s h A D G l lam h0 ha hj hd hg hl
  have hs := h0.2.2.1
  let U := C s*A
  have hu : U ≠ 0 := mul_ne_zero (C_ne_zero.mpr hs) ha.ne_zero
  have hu' : U.natDegree = A.natDegree := natDegree_C_mul hs
  have hy : ∀ F ∈ monics K j, U*F+h ∈ monics K n := by
    intro F hf
    unfold U
    rw [mul_assoc]
    exact h0.monic (mon_product (mem_monics.mpr ⟨ha,rfl⟩) hf hj)
  have hk := hn (normalize (U*D)) (U*G+h) l lam (monic_normalize (mul_ne_zero hu hd)) (hy G hg)
    (by rw [natDegree_normalize,natDegree_mul hu hd,hu'];omega)
  rw [class_normalize,←change_class hd hg hu (by omega) (hy G hg),
    sum_image (fun _ _ _ _ he => mul_left_cancel₀ hu (add_right_cancel he))] at hk
  rw [←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sum]
  refine le_trans (le_of_eq (congrArg Norm.norm (sum_congr rfl ?_))) hk
  intro F hF
  rw [kernel,←mul_assoc,signs_eq lam (mem_monics.mp (hy F (mem_filter.mp hF).1)).1]

end
end ShiftFactor

-- Smooth
namespace ShiftFactor
open Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {U : Finset (K[X])} {P F G A B : K[X]}

def Smooth (U : Finset (K[X])) (F : K[X]) := ∀ P, primeP P → P ∣ F → P ∈ U
def Rough (U : Finset (K[X])) (F : K[X]) := ∀ P ∈ U, ¬P ∣ F

lemma rough_iff : Rough U F ↔ avoidsPowers U 1 F := by simp [Rough,avoidsPowers]

lemma Smooth.of_dvd (h : Smooth U F) (hd : G ∣ F) : Smooth U G :=
  fun P hp hP => h P hp (hP.trans hd)

lemma Smooth.mul (h : Smooth U F) (h' : Smooth U G) : Smooth U (F*G) :=
  fun _ hp hd => (hp.2.prime.dvd_or_dvd hd).elim (h _ hp) (h' _ hp)

lemma smooth_one : Smooth U (1:K[X]) :=
  fun _ hp hd => (hp.2.not_isUnit (isUnit_of_dvd_one hd)).elim

lemma PrimeSet.smooth (hu : PrimeSet U) (hp : P ∈ U) : Smooth U P :=
  fun _ hQ hd => (ExtractAux.eq_of_prime_dvd hQ.1 (hu _ hp).1 (hu _ hp).2
    hQ.2.not_isUnit hd).symm ▸ hp

lemma PrimeSet.block_smooth (hu : PrimeSet U) : Smooth U (block U) :=
  fun _ hp hd => (hu.dvd_block hp).mp hd

lemma prime_factor (hf : F ≠ 0) (hn : ¬IsUnit F) : ∃ P : K[X], primeP P ∧ P ∣ F := by
  obtain ⟨p,hp,hd⟩ := WfDvdMonoid.exists_irreducible_factor hn hf
  exact ⟨normalize p,⟨monic_normalize hp.ne_zero,
    (normalize_associated p).irreducible_iff.mpr hp⟩,normalize_dvd_iff.mpr hd⟩

lemma coprime_by_prime (hf : F ≠ 0) (hh : ∀ P, primeP P → P ∣ F → ¬ P ∣ G) :
    IsCoprime F G := by
  apply IsRelPrime.isCoprime
  intro d hd he
  by_contra hn
  obtain ⟨P,hp,hP⟩ := prime_factor (ne_zero_of_dvd_ne_zero hf hd) hn
  exact hh P hp (hP.trans hd) (hP.trans he)

lemma Smooth.coprime (hf : Smooth U F) (hg : Rough U G) (h0 : F ≠ 0) : IsCoprime F G :=
  coprime_by_prime h0 fun P hp hd => hg P (hf P hp hd)

lemma smooth_unique (hf : F.Monic) (ha : A.Monic) (hF : Smooth U F)
    (hG : Rough U G) (hA : Smooth U A) (hB : Rough U B) (he : F*G=A*B) : F=A := by
  have hd : F ∣ A := (hF.coprime hB hf.ne_zero).dvd_of_dvd_mul_right (he ▸ dvd_mul_right _ _)
  have hd' : A ∣ F := (hA.coprime hG ha.ne_zero).dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right _ _)
  exact eq_of_monic_of_associated hf ha (associated_of_dvd_dvd hd hd')

lemma smooth_split (hu : PrimeSet U) (hf : F.Monic) :
    ∃ A B, A.Monic ∧ B.Monic ∧ Smooth U A ∧ Rough U B ∧ F=A*B := by
  induction F using WellFounded.induction (measure (@natDegree K _)).wf with
  | h F ih =>
    by_cases he : Rough U F
    · exact ⟨1,F,monic_one,hf,smooth_one,he,(one_mul _).symm⟩
    unfold Rough at he
    push Not at he
    obtain ⟨P,hp,G,rfl⟩ := he
    have hg := (hu _ hp).1.of_mul_monic_left hf
    have hl : G.natDegree < (P*G).natDegree := by
      rw [natDegree_mul (hu _ hp).2.ne_zero hg.ne_zero]
      exact Nat.lt_add_of_pos_left (hu _ hp).2.natDegree_pos
    obtain ⟨A,B,ha,hb,hA,hB,rfl⟩ := ih G hl hg
    exact ⟨P*A,B,(hu _ hp).1.mul ha,hb,(hu.smooth hp).mul hA,hB,(mul_assoc ..).symm⟩

end
end ShiftFactor

-- Part
namespace ShiftFactor
open Polynomial Finset
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {U : Finset (K[X])} {n : ℕ} {F : K[X]}

def upto (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ) :=
  (range (n+1)).biUnion (monics K)

lemma mem_upto : F ∈ upto K n ↔ F.Monic ∧ F.natDegree ≤ n := by
  rw [upto,mem_biUnion]
  simp only [mem_monics,mem_range,Nat.lt_succ_iff]
  exact ⟨fun ⟨_,hl,hm,hd⟩ => ⟨hm,hd.le.trans hl⟩,fun h => ⟨_,h.2,h.1,rfl⟩⟩

def soft (U : Finset (K[X])) (n : ℕ) := (upto K n).filter (Smooth U)
def hard (U : Finset (K[X])) (n : ℕ) := (monics K n).filter (Rough U)

lemma mem_soft : F ∈ soft U n ↔ F.Monic ∧ F.natDegree ≤ n ∧ Smooth U F := by
  rw [soft,mem_filter,mem_upto,and_assoc]

lemma mem_hard : F ∈ hard U n ↔ F.Monic ∧ F.natDegree = n ∧ Rough U F := by
  rw [hard,mem_filter,mem_monics,and_assoc]

lemma sum_parts {R : Type*} [AddCommMonoid R] (hu : PrimeSet U) (n : ℕ) (f : K[X] → R) :
    ∑ F ∈ monics K n, f F = ∑ A ∈ soft U n, ∑ B ∈ hard U (n-A.natDegree), f (A*B) := by
  symm
  rw [sum_sigma' (σ:=fun _ : K[X] => K[X])]
  refine sum_bij (fun x _ => x.1*x.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_sigma.mp hx
    obtain ⟨hm,hd,_⟩ := mem_soft.mp ha
    exact mon_product (mem_monics.mpr ⟨hm,rfl⟩) (mem_filter.mp hb).1 (Nat.add_sub_of_le hd)
  · rintro ⟨A,B⟩ h ⟨F,G⟩ k he
    obtain ⟨ha,hb⟩ := mem_sigma.mp h
    obtain ⟨hf,hg⟩ := mem_sigma.mp k
    obtain ⟨hma,_,hsa⟩ := mem_soft.mp ha
    obtain ⟨hmf,_,hsf⟩ := mem_soft.mp hf
    have eq := smooth_unique hma hmf hsa (mem_filter.mp hb).2 hsf (mem_filter.mp hg).2 he
    change A = F at eq
    subst F
    have eg := mul_left_cancel₀ hma.ne_zero (show A*B=A*G from he)
    subst G
    rfl
  intro F hf
  obtain ⟨hm,hd⟩ := mem_monics.mp hf
  obtain ⟨A,B,ha,hb,hA,hB,rfl⟩ := smooth_split hu hm
  rw [natDegree_mul ha.ne_zero hb.ne_zero] at hd
  exact ⟨⟨A,B⟩,mem_sigma.mpr ⟨mem_soft.mpr ⟨ha,by dsimp;omega,hA⟩,
    mem_hard.mpr ⟨hb,by dsimp;omega,hB⟩⟩,rfl⟩

end
end ShiftFactor

-- Series
namespace ShiftFactor
open Polynomial Finset
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {U : Finset (K[X])}
  {n : ℕ} {P : K[X]} {x : ℝ}

def softMass (U : Finset (K[X])) (n : ℕ) (x : ℝ) :=
  ∑ A ∈ soft U n, x^A.natDegree

lemma softMass_empty (K : Type) [Field K] [DecidableEq K] [Fintype K] (n : ℕ) (x : ℝ) :
    softMass (K:=K) ∅ n x = 1 := by
  have he : soft (K:=K) ∅ n = {1} := by
    ext A
    rw [mem_soft,mem_singleton]
    constructor
    · rintro ⟨ha,_,hh⟩
      apply ha.eq_one_of_isUnit
      by_contra hn
      obtain ⟨P,hp,hd⟩ := prime_factor ha.ne_zero hn
      exact notMem_empty P (hh P hp hd)
    rintro rfl
    exact ⟨monic_one,by simp,smooth_one⟩
  simp [softMass,he]

lemma softMass_step (hp : primeP P) (hx : 0 ≤ x) (U : Finset (K[X])) (n : ℕ) :
    softMass (insert P U) n x ≤ x^P.natDegree * softMass (insert P U) n x + softMass U n x := by
  let S := soft (insert P U) n
  unfold softMass
  conv => lhs;rw [←sum_filter_add_sum_filter_not _ (P ∣ ·)]
  apply add_le_add
  · have hs : S.filter (P ∣ ·) ⊆ S.image (P*·) := by
      intro A ha
      obtain ⟨hA,B,rfl⟩ := mem_filter.mp ha
      obtain ⟨hm,hd,hU⟩ := mem_soft.mp hA
      exact mem_image.mpr ⟨B,mem_soft.mpr ⟨hp.1.of_mul_monic_left hm,
        (natDegree_le_of_dvd (dvd_mul_left B P) hm.ne_zero).trans hd,
        hU.of_dvd (dvd_mul_left B P)⟩,rfl⟩
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans_eq ?_
    rw [sum_image (mul_right_injective₀ hp.2.ne_zero).injOn,mul_sum]
    exact sum_congr rfl fun A ha => by
      rw [natDegree_mul hp.2.ne_zero (mem_soft.mp ha).1.ne_zero,pow_add]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro A ha
  obtain ⟨hA,hn⟩ := mem_filter.mp ha
  obtain ⟨hm,hd,hU⟩ := mem_soft.mp hA
  exact mem_soft.mpr ⟨hm,hd,fun Q hq hdv => (mem_insert.mp (hU Q hq hdv)).resolve_left
    (fun he => hn (he ▸ hdv))⟩

lemma factor_step {x y z : ℝ} (hx : 0 ≤ x) (h : x ≤ 3/4) (hy : 0 ≤ y) (hz : z ≤ x*z+y) :
    z ≤ y*Real.exp (4*x) := by
  refine le_trans (b:=y*(4*x+1)) ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hy)
  apply le_of_mul_le_mul_right _ (by linarith : 0 < 1-x)
  nlinarith [mul_nonneg (mul_nonneg hy hx) (show 0 ≤ 3-4*x by linarith)]

theorem softMass_bound (hu : PrimeSet U) (hx : 0 ≤ x) (hx' : x ≤ 3/4) (n : ℕ) :
    softMass U n x ≤ Real.exp (4*∑ P ∈ U, x^P.natDegree) := by
  induction U using Finset.induction_on with
  | empty => simp [softMass_empty]
  | @insert P U hn ih =>
    have hp := hu P (mem_insert_self P U)
    have ht : x^P.natDegree ≤ 3/4 := (pow_le_of_le_one hx (by linarith)
      hp.2.natDegree_pos.ne').trans hx'
    rw [sum_insert hn, mul_add,Real.exp_add,mul_comm]
    refine (factor_step (by positivity) ht (sum_nonneg fun _ _ => by positivity)
      (softMass_step hp hx U n)).trans ?_
    exact mul_le_mul_of_nonneg_right (ih (hu.sub (subset_insert _ _))) (by positivity)

end
end ShiftFactor

-- Obstacle
namespace ShiftFactor
open Polynomial Finset
open scoped Classical
noncomputable section

variable {K : Type} [Field K] {S : Finset (K[X])} {P H F : K[X]} {d z : ℕ}

lemma PrimeSet.card_le (hs : PrimeSet S) (h : H ≠ 0) (hd : ∀ P ∈ S, P ∣ H) :
    S.card ≤ H.natDegree := by
  have he : block S ∣ H := by
    simpa using (hs.power_dvd (f:=H) 1).mpr (by simpa using hd)
  refine le_trans ?_ (natDegree_le_of_dvd he h)
  rw [block,natDegree_prod S (fun t => t) (fun P hp => (hs P hp).2.ne_zero)]
  simpa using (sum_le_sum fun P hp => (show 1 ≤ P.natDegree from (hs P hp).2.natDegree_pos))

variable [Fintype K] [DecidableEq K]

def obstacle (H : K[X]) (z : ℕ) :=
  (smallPrimes K (max z H.natDegree)).filter fun P => P.natDegree ≤ z ∨ P ∣ H

lemma mem_obstacle (hh : H ≠ 0) :
    P ∈ obstacle H z ↔ primeP P ∧ (P.natDegree ≤ z ∨ P ∣ H) := by
  rw [obstacle,mem_filter,mem_smallPrimes]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.elim
    (fun hl => hl.trans (le_max_left ..))
    (fun hd => (natDegree_le_of_dvd hd hh).trans (le_max_right ..))⟩,h.2⟩⟩

lemma obstacle_set (H : K[X]) (z : ℕ) : PrimeSet (obstacle H z) :=
  (small_primeSet _ _).sub (filter_subset _ _)

lemma Rough.shift_unit (h : Rough (obstacle H z) F) (hh : H ≠ 0) : IsCoprime F H :=
  (coprime_by_prime hh fun _ hp hd => h _ ((mem_obstacle hh).mpr ⟨hp,Or.inr hd⟩)).symm

lemma Rough.large (h : Rough (obstacle H z) F) (hh : H ≠ 0) (hp : primeP P) (hd : P ∣ F) :
    z < P.natDegree := lt_of_not_ge fun he => h P ((mem_obstacle hh).mpr ⟨hp,Or.inl he⟩) hd

lemma smooth_bound_layer {R : ℝ} (hr : 1 ≤ R) (hd : 1 ≤ d) (hl : d ≤ z) :
    ∑ P ∈ freeLayer (1:K[X]) d, (R / Fintype.card K)^P.natDegree ≤ R^z*(d:ℝ)⁻¹ := by
  calc
    _ = ∑ _P ∈ freeLayer (1:K[X]) d, (R / Fintype.card K)^d :=
      sum_congr rfl fun _ hp => by rw [(mem_freeLayer.mp hp).2.1]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,div_pow,←mul_div_assoc,div_le_iff₀ (by positivity),
        mul_right_comm,←div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast hd : 0 < (d:ℝ)),
        mul_right_comm]
      exact (mul_le_mul (free_upper (1:K[X]) hd) (pow_le_pow_right₀ hr hl) (by positivity)
        (by positivity)).trans_eq (mul_comm _ _)

lemma small_prime_bound (K : Type) [Field K] [Fintype K] [DecidableEq K] {R : ℝ} (hr : 1 ≤ R) (z : ℕ) :
    ∑ P ∈ smallPrimes K z, (R/Fintype.card K)^P.natDegree ≤ R^z*(1+Real.log z) := by
  have hs : smallPrimes K z = (Icc 1 z).biUnion (freeLayer (1:K[X])) := by
    ext P
    rw [mem_biUnion,mem_smallPrimes]
    constructor
    · rintro ⟨hp,hd⟩
      exact ⟨_,mem_Icc.mpr ⟨hp.2.natDegree_pos,hd⟩,mem_freeLayer.mpr
        ⟨hp,rfl,fun he => hp.2.not_isUnit (isUnit_of_dvd_one he)⟩⟩
    rintro ⟨i,hi,hp⟩
    obtain ⟨hh,rfl,_⟩ := mem_freeLayer.mp hp
    exact ⟨hh,(mem_Icc.mp hi).2⟩
  have hh := harmonic_le_one_add_log z
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (show 0 ≤ R^z by positivity))
  rw [mul_sum,hs,sum_biUnion]
  · exact sum_le_sum fun _ hd =>
      smooth_bound_layer hr (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
  exact fun i _ j _ hn => disjoint_left.mpr fun P hi hj => hn
    ((mem_freeLayer.mp hi).2.1.symm.trans (mem_freeLayer.mp hj).2.1)

end
end ShiftFactor

-- Tilt
namespace ShiftFactor
open Polynomial Finset
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {H : K[X]}
  {U : Finset (K[X])} {R : ℝ} {z n : ℕ}

lemma tilt_le (K : Type) [Field K] [Fintype K] (hr : R ≤ 3/2) :
    R / (Fintype.card K:ℝ) ≤ 3/4 := by
  have hq : (2:ℝ) ≤ Fintype.card K := by exact_mod_cast (Fintype.one_lt_card (α:=K))
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma tilted_sum (hh : H ≠ 0) (hn : H.natDegree ≤ n)
    (hr : 1 ≤ R) (hr' : R ≤ 3/2) (hz : (n:ℝ)*(3/4:ℝ)^z ≤ 1) :
    ∑ P ∈ obstacle H z, (R/Fintype.card K)^P.natDegree ≤ R^z*(1+Real.log z)+1 := by
  rw [←sum_filter_add_sum_filter_not _ (fun P => P.natDegree ≤ z)]
  apply add_le_add
  · refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      (small_prime_bound K hr z)
    intro P hp
    obtain ⟨ho,hd⟩ := mem_filter.mp hp
    exact mem_smallPrimes.mpr ⟨obstacle_set _ _ _ ho,hd⟩
  let S := (obstacle H z).filter (fun P => ¬ P.natDegree ≤ z)
  have hs : PrimeSet S := (obstacle_set _ _).sub (filter_subset _ _)
  have hS : S.card ≤ n := (hs.card_le hh (fun P hp =>
    ((mem_obstacle hh).mp (mem_filter.mp hp).1).2.resolve_left (mem_filter.mp hp).2)).trans hn
  calc
    _ ≤ ∑ _P ∈ S, (3/4:ℝ)^z := by
      exact sum_le_sum fun P hp => (pow_le_pow_left₀ (by positivity) (tilt_le K hr') _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_not_ge (mem_filter.mp hp).2))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)).trans hz

lemma tilted_bound (hh : H ≠ 0) (hn : H.natDegree ≤ n)
    (hr : 1 ≤ R) (hr' : R ≤ 3/2) (hz : (n:ℝ)*(3/4:ℝ)^z ≤ 1) (d : ℕ) :
    softMass (obstacle H z) d (R/Fintype.card K) ≤ Real.exp (4*(R^z*(1+Real.log z)+1)) :=
  (softMass_bound (obstacle_set H z) (by positivity) (tilt_le K hr') d).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (tilted_sum hh hn hr hr' hz) (by norm_num)))

def tailMass (U : Finset (K[X])) (d e : ℕ) :=
  ∑ A ∈ (soft U d).filter (fun F => e < F.natDegree), 1 / normP A

lemma tail_le (hr : 1 ≤ R) (U : Finset (K[X])) (d e : ℕ) :
    R^e * tailMass U d e ≤ softMass U d (R/Fintype.card K) := by
  rw [tailMass,mul_sum,softMass]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun F : K[X] => e < F.natDegree) _)
    (fun _ _ _ => by positivity))
  refine sum_le_sum fun A ha => ?_
  rw [normP,div_pow,←mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hr (mem_filter.mp ha).2.le) (by positivity)

lemma tail_scaled {v : ℕ} (hr : 1 ≤ R) (U : Finset (K[X])) (d e : ℕ)
    (hb : (Fintype.card K:ℝ)^v * softMass U d (R/Fintype.card K) ≤ R^e) :
    (Fintype.card K:ℝ)^v * tailMass U d e ≤ 1 := by
  apply le_of_mul_le_mul_left _ (show 0 < R^e by positivity)
  rw [mul_left_comm,mul_one]
  exact (mul_le_mul_of_nonneg_left (tail_le hr U d e) (by positivity)).trans hb

end
end ShiftFactor
