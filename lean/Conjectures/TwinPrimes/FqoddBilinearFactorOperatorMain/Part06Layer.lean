import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part05Powers
-- SPDX-License-Identifier: Apache-2.0

-- Layer
namespace ShiftFactor
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {P H : K[X]} {d : ℕ}

def freeLayer (H : K[X]) (d : ℕ) :=
  (primeLayer K d).filter (fun P => ¬ P ∣ H)

lemma mem_freeLayer : P ∈ freeLayer H d ↔ primeP P ∧ P.natDegree = d ∧ ¬ P ∣ H := by
  simp only [freeLayer,mem_filter,mem_primeLayer,primeP]
  tauto

lemma missing_degree (h : H ≠ 0) (d : ℕ) :
    ((primeLayer K d).filter (· ∣ H)).card*d ≤ H.natDegree := by
  let S := (primeLayer K d).filter (· ∣ H)
  have hs : ∀ P ∈ S, primeP P ∧ P.natDegree = d := by
    intro P hp
    obtain ⟨hm,he,hi⟩ := mem_primeLayer.mp (mem_filter.mp hp).1
    exact ⟨⟨hm,hi⟩,he⟩
  have hd : (∏ P ∈ S, P) ∣ H := by
    refine prod_dvd_of_coprime ?_ fun P hp => (mem_filter.mp hp).2
    exact fun P hp Q hq hn => (hs P hp).1.coprime (hs Q hq).1 hn
  have he : (∏ P ∈ S, P).natDegree = S.card*d := by
    rw [natDegree_prod S (fun t => t) (fun P hp => (hs P hp).1.2.ne_zero)]
    exact (sum_congr rfl fun P hp => (hs P hp).2).trans (by simp)
  exact he.symm.le.trans (natDegree_le_of_dvd hd h)

lemma prime_weight (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ) :
    ∑ P ∈ primeLayer K d, Λ P = (primeLayer K d).card*(d:ℝ) :=
  (sum_congr rfl fun P hp => lambda_prime hp).trans (by simp)

lemma free_upper (H : K[X]) (hd : 1 ≤ d) :
    ((freeLayer H d).card:ℝ)*d ≤ (Fintype.card K:ℝ)^d := by
  rw [←sum_lambda_monic K hd]
  have hs : freeLayer H d ⊆ primeLayer K d := filter_subset _ _
  have h : ((freeLayer H d).card:ℝ)*d ≤ ((primeLayer K d).card:ℝ)*d := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hs) (by positivity)
  rw [←prime_weight] at h
  exact h.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => lambda_nonneg _)

lemma composites_weight (K : Type) [Field K] [Fintype K] [DecidableEq K] (hd : 1 ≤ d) :
    ∑ P ∈ (monics K d).filter (fun P => ¬Irreducible P), Λ P ≤
      (d:ℝ)^2*(Fintype.card K:ℝ)^(d/2) := by
  let S := (monics K d).filter (fun P => ¬Irreducible P)
  let T := S.filter (fun P => Λ P ≠ 0)
  have he : ∀ P ∈ T, P ∈ powBoxes K d ∧ Λ P ≤ d := by
    intro P h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    exact in_boxes (mem_filter.mp h1).1 hd h2 (mem_filter.mp h1).2
  have hc : (T.card:ℝ) ≤ d*(Fintype.card K:ℝ)^(d/2) := by
    exact_mod_cast (card_le_card (show T ⊆ powBoxes K d from fun P h =>
      (he P h).1)).trans (card_powBoxes K d)
  change S.sum Λ ≤ _
  have hw : T.sum Λ = S.sum Λ := by
    exact sum_subset (filter_subset _ _) fun P hp hP =>
      by_contra fun h => hP (mem_filter.mpr ⟨hp,h⟩)
  rw [←hw]
  refine (sum_le_sum (fun P hp => (he P hp).2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg d)).trans_eq (by ring)

lemma free_lower (h : H ≠ 0) (hd : 1 ≤ d) :
    (Fintype.card K:ℝ)^d ≤ ((freeLayer H d).card:ℝ)*d + H.natDegree +
      (d:ℝ)^2*(Fintype.card K:ℝ)^(d/2) := by
  rw [←sum_lambda_monic K hd,←sum_filter_add_sum_filter_not (monics K d) Irreducible]
  apply add_le_add _ (composites_weight K hd)
  change (primeLayer K d).sum Λ ≤ _
  rw [prime_weight,←card_filter_add_card_filter_not (fun P => P ∣ H),
    Nat.cast_add,add_mul,add_comm]
  exact add_le_add le_rfl (by exact_mod_cast missing_degree h d)

end
end ShiftFactor

-- PrimeSet
namespace ShiftFactor
open Polynomial Finset
open scoped Classical
noncomputable section

variable {K : Type} [Field K] {U S T : Finset (K[X])} {P f : K[X]}

def PrimeSet (U : Finset (K[X])) := ∀ P ∈ U, primeP P

def block (S : Finset (K[X])) := ∏ P ∈ S, P

lemma PrimeSet.sub (h : PrimeSet U) (hs : S ⊆ U) : PrimeSet S :=
  fun P hp => h P (hs hp)

lemma PrimeSet.monic (h : PrimeSet S) : (block S).Monic :=
  monic_prod_of_monic _ _ fun P hp => (h P hp).1

lemma PrimeSet.power_dvd (h : PrimeSet S) (k : ℕ) :
    block S ^ k ∣ f ↔ ∀ P ∈ S, P^k ∣ f := by
  unfold block
  rw [←prod_pow]
  refine ⟨fun he P hp => (dvd_prod_of_mem _ hp).trans he,fun hh => prod_dvd_of_coprime ?_ hh⟩
  exact fun P hp Q hq hn => ((h P hp).coprime (h Q hq) hn).pow

lemma PrimeSet.dvd_block (h : PrimeSet S) (hp : primeP P) : P ∣ block S ↔ P ∈ S := by
  refine ⟨fun hd => ?_,fun hs => dvd_prod_of_mem _ hs⟩
  by_contra hn
  have hc : IsCoprime P (block S) :=
    IsCoprime.prod_right fun Q hq => hp.coprime (h _ hq) (fun he => hn (he.symm ▸ hq))
  exact hp.2.not_isUnit (hc.isUnit_of_dvd hd)

lemma PrimeSet.inj (h : PrimeSet S) (h' : PrimeSet T) (he : block S = block T) : S = T := by
  apply Subset.antisymm
  · exact fun P hp => (h'.dvd_block (h P hp)).mp (he ▸ (h.dvd_block (h P hp)).mpr hp)
  · exact fun P hp => (h.dvd_block (h' P hp)).mp (he.symm ▸ (h'.dvd_block (h' P hp)).mpr hp)

def subblocks (U : Finset (K[X])) (d : ℕ) :=
  U.powerset.filter fun S => (block S).natDegree = d

variable [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
lemma PrimeSet.count (h : PrimeSet U) (d : ℕ) : (subblocks U d).card ≤ (Fintype.card K)^d := by
  let _ := Classical.decEq K
  rw [←monics_card K d]
  apply card_le_card_of_injOn block
  · intro S hs
    obtain ⟨hS,hD⟩ := mem_filter.mp hs
    exact mem_monics.mpr ⟨(h.sub (mem_powerset.mp hS)).monic,hD⟩
  · intro S hs T ht he
    exact (h.sub (mem_powerset.mp (mem_filter.mp hs).1)).inj
      (h.sub (mem_powerset.mp (mem_filter.mp ht).1)) he

def smallPrimes (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ) :=
  (range (n+1)).biUnion (primeLayer K)

lemma mem_smallPrimes {n : ℕ} : P ∈ smallPrimes K n ↔ primeP P ∧ P.natDegree ≤ n := by
  constructor
  · intro he
    obtain ⟨d,hd,hp⟩ := mem_biUnion.mp he
    obtain ⟨hm,rfl,hi⟩ := mem_primeLayer.mp hp
    exact ⟨⟨hm,hi⟩,Nat.le_of_lt_succ (mem_range.mp hd)⟩
  · rintro ⟨⟨hm,hi⟩,hle⟩
    exact mem_biUnion.mpr ⟨P.natDegree,mem_range.mpr (Nat.lt_succ_of_le hle),
      mem_primeLayer.mpr ⟨hm,rfl,hi⟩⟩

lemma small_primeSet (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ) :
    PrimeSet (smallPrimes K n) := fun _ h => (mem_smallPrimes.mp h).1

lemma squarefree_test {n : ℕ} (hf : f ∈ monics K n) :
    Squarefree f ↔ ∀ P ∈ smallPrimes K n, ¬ P^2 ∣ f := by
  have hm := (mem_monics.mp hf).1
  rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hm.ne_zero]
  constructor
  · exact fun h P hp => by rw [sq];exact h P (mem_smallPrimes.mp hp).1.2
  intro h P hp hd
  have hP : primeP (normalize P) :=
    ⟨monic_normalize hp.ne_zero,(normalize_associated P).irreducible_iff.mpr hp⟩
  have hD : (normalize P)^2 ∣ f := by
    rw [sq]
    exact (mul_dvd_mul (normalize_associated P).dvd (normalize_associated P).dvd).trans hd
  have hle := natDegree_le_of_dvd ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans hD)
    hm.ne_zero
  exact h _ (mem_smallPrimes.mpr ⟨hP,hle.trans_eq (mem_monics.mp hf).2⟩) hD

end
end ShiftFactor

-- Exclusion
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section

variable {K : Type} [Field K] {U : Finset (K[X])}

def avoidsPowers (U : Finset (K[X])) (k : ℕ) (f : K[X]) :=
  ∀ P ∈ U, ¬ P^k ∣ f

theorem exclusion (h : PrimeSet U) (k : ℕ) (f : K[X]) :
    (if avoidsPowers U k f then (1:ℂ) else 0) =
    ∑ S ∈ U.powerset, if block S ^ k ∣ f then (-1:ℂ)^S.card else 0 := by
  let z := fun P : K[X] => if P^k ∣ f then (-1:ℂ) else 0
  have he : (if avoidsPowers U k f then (1:ℂ) else 0) = ∏ P ∈ U, (z P + 1) := by
    by_cases ht : avoidsPowers U k f
    · rw [ite_eq_left ht]
      exact (prod_eq_one fun P hp => by simp [z,ht P hp]).symm
    rw [ite_eq_right ht]
    unfold avoidsPowers at ht
    push Not at ht
    obtain ⟨P,hp,hd⟩ := ht
    exact (prod_eq_zero hp (by simp [z,hd])).symm
  rw [he,prod_add z (fun _ => 1)]
  refine sum_congr rfl fun S hs => ?_
  rw [prod_const_one,mul_one]
  by_cases hd : block S ^ k ∣ f
  · have hv := ((h.sub (mem_powerset.mp hs)).power_dvd k).mp hd
    rw [ite_eq_left hd,←prod_const]
    exact prod_congr rfl fun P hp => ite_eq_left (hv _ hp)
  rw [ite_eq_right hd]
  rw [(h.sub (mem_powerset.mp hs)).power_dvd k] at hd
  push Not at hd
  obtain ⟨P,hp,hP⟩ := hd
  exact prod_eq_zero hp (ite_eq_right hP)

theorem exclusion_sum (h : PrimeSet U) (k : ℕ) (X : Finset (K[X])) (W : K[X] → ℂ) :
    ∑ f ∈ X, (if avoidsPowers U k f then W f else 0) =
      ∑ S ∈ U.powerset, (-1:ℂ)^S.card * ∑ f ∈ X.filter (block S ^ k ∣ ·), W f := by
  rw [show (fun f => if avoidsPowers U k f then W f else 0) =
      (fun f => (if avoidsPowers U k f then (1:ℂ) else 0) * W f)
    by funext f;split <;>simp]
  simp_rw [exclusion h,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_filter,mul_sum]
  exact sum_congr rfl fun f _ => by split <;> simp

end
end ShiftFactor

-- Multiple
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {U : Finset (K[X])} {P F : K[X]} {n d : ℕ}

lemma mon_product {u v t : ℕ} {x y : K[X]} (hx : x ∈ monics K u) (hy : y ∈ monics K v)
    (he : u+v=t) : x*y ∈ monics K t := by
  obtain ⟨mx,rfl⟩ := mem_monics.mp hx
  obtain ⟨my,rfl⟩ := mem_monics.mp hy
  exact mem_monics.mpr ⟨mx.mul my,(natDegree_mul mx.ne_zero my.ne_zero).trans he⟩

lemma monic_mul_filter (hp : P.Monic) (hd : P.natDegree ≤ n) :
    ((monics K n).filter (P ∣ ·)) = (monics K (n-P.natDegree)).image (P*·) := by
  ext f
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨hf,y,rfl⟩
    obtain ⟨hm,hn⟩ := mem_monics.mp hf
    have hy := hp.of_mul_monic_left hm
    rw [natDegree_mul hp.ne_zero hy.ne_zero] at hn
    exact ⟨y,mem_monics.mpr ⟨hy,by omega⟩,rfl⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨mon_product (mem_monics.mpr ⟨hp,rfl⟩) hx (Nat.add_sub_of_le hd),dvd_mul_right _ _⟩

lemma empty_multiples (K : Type) [Field K] [Fintype K] [DecidableEq K] {P : K[X]}
    (hd : n < P.natDegree) : ((monics K n).filter (P ∣ ·)) = ∅ := by
  refine eq_empty_of_forall_notMem fun F hf => ?_
  obtain ⟨hm,hD⟩ := mem_filter.mp hf
  obtain ⟨h1,h2⟩ := mem_monics.mp hm
  exact hd.not_ge ((natDegree_le_of_dvd hD h1.ne_zero).trans_eq h2)

lemma sum_multiple {α : Type*} [AddCommMonoid α] (hp : P.Monic) (hd : P.natDegree ≤ n)
    (w : K[X] → α) :
    ∑ f ∈ (monics K n).filter (P ∣ ·), w f = ∑ g ∈ monics K (n-P.natDegree), w (P*g) := by
  rw [monic_mul_filter hp hd,sum_image (fun x _ y _ he => mul_left_cancel₀ hp.ne_zero he)]

lemma count_multiple (hp : P.Monic) (hd : P.natDegree ≤ n) :
    ((monics K n).filter (P ∣ ·)).card = Fintype.card K ^ (n-P.natDegree) := by
  rw [monic_mul_filter hp hd,card_image_of_injective _ (mul_right_injective₀ hp.ne_zero),
    monics_card]

omit [DecidableEq K] in
lemma block_sum_le (hu : PrimeSet U) (f : Finset (K[X]) → ℝ)
    {R : ℕ → ℝ} (hr : ∀ d, 0 ≤ R d)
    (h1 : ∀ S ∈ U.powerset, n < (block S).natDegree → f S = 0)
    (h2 : ∀ d ≤ n, ∀ S ∈ subblocks U d, f S ≤ R d) :
    ∑ S ∈ U.powerset, f S ≤ ∑ d ∈ range (n+1), (Fintype.card K:ℝ)^d * R d := by
  let T := U.powerset.filter fun S => (block S).natDegree ≤ n
  have ht : ∑ S ∈ T, f S = ∑ S ∈ U.powerset, f S := by
    refine sum_subset (filter_subset _ _) fun S hs hn => h1 S hs ?_
    exact lt_of_not_ge fun hh => hn (mem_filter.mpr ⟨hs,hh⟩)
  have hh : ∀ S ∈ T, (block S).natDegree ∈ range (n+1) :=
    fun S hS => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hS).2)
  rw [←ht,←sum_fiberwise_of_maps_to hh]
  refine sum_le_sum fun d hd => ?_
  have hnd : d ≤ n := Nat.le_of_lt_succ (mem_range.mp hd)
  have he : T.filter (fun S => (block S).natDegree = d) = subblocks U d := by
    ext S
    simp only [subblocks,T,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le.trans hnd⟩,h.2⟩⟩
  rw [he]
  refine (sum_le_sum (h2 d hnd)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu.count d) (hr d)

end
end ShiftFactor
