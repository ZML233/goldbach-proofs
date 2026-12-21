import Conjectures.TwinPrimes.OddtwinLowHalfCountSwap.Band
import Conjectures.Goldbach.DswCubic.RoughDiscrepancy
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Linear

section
namespace ClosedLow
open Hat EightSecondProof Finset
open scoped Classical
noncomputable section

/-- A selected mark with the closed half endpoint counted with half weight.
    Its coefficient may inspect all selected degrees, including their multiplicities. -/
def full (φ : ℕ → Multiset ℕ → ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(mLabels m),
    if mass n m S ≤ 1/2 then
      (-1:ℝ)^S.card * (if mass n m S = 1/2 then (1:ℝ)/2 else 1) *
        φ n (S.val.map fun x => x.1.1)
    else 0

end
end ClosedLow
end

section
/- The splitting argument and bounds adapt OddtwinHalfSelectedSwitch.Defs
   and .Bind (goldbach-proofs, Apache-2.0) to degree multisets and ties. -/
namespace ClosedLow
open Hat EightSecondProof Finset
open scoped Classical
noncomputable section

def lower (φ : ℕ → Multiset ℕ → ℝ) (κ : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(mLabels m),
    if mass n m S ≤ 1/2-κ^256 then
      (-1:ℝ)^S.card * φ n (S.val.map fun x => x.1.1)
    else 0

def rim (φ : ℕ → Multiset ℕ → ℝ) (κ : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(mLabels m),
    if 1/2-κ^256 < mass n m S ∧ mass n m S ≤ 1/2 then
      (-1:ℝ)^S.card * (if mass n m S = 1/2 then (1:ℝ)/2 else 1) *
        φ n (S.val.map fun x => x.1.1)
    else 0

private lemma term_le {j : ℕ} {x : ℝ} (hx : |x| ≤ 1) {t : ℝ} :
    |(-1:ℝ)^j * (if t = 1/2 then (1:ℝ)/2 else 1) * x| ≤ 1 := by
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact (mul_le_of_le_one_left (abs_nonneg x) (by split <;> norm_num)).trans hx

lemma full_bound (φ : ℕ → Multiset ℕ → ℝ) (hp : ∀ n t, |φ n t| ≤ 1)
    (n : ℕ) (m : Multiset ℕ) : |full φ n m| ≤ (2:ℝ)^m.card := by
  unfold full
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun S _ => ?_).trans_eq ?_
  · split
    · exact term_le (hp n _)
    · norm_num
  · rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_coe, card_mLabels,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]

lemma rim_bound (φ : ℕ → Multiset ℕ → ℝ) (hp : ∀ n t, |φ n t| ≤ 1)
    (κ : ℝ) (n : ℕ) (m : Multiset ℕ) : |rim φ κ n m| ≤ (2:ℝ)^m.card := by
  unfold rim
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun S _ => ?_).trans_eq ?_
  · split
    · exact term_le (hp n _)
    · norm_num
  · rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_coe, card_mLabels,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]

lemma lower_bound (φ : ℕ → Multiset ℕ → ℝ) (hp : ∀ n t, |φ n t| ≤ 1)
    (κ : ℝ) (n : ℕ) (m : Multiset ℕ) : |lower φ κ n m| ≤ (2:ℝ)^m.card := by
  unfold lower
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun S _ => ?_).trans_eq ?_
  · split
    · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hp n _
    · norm_num
  · rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_coe, card_mLabels,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]

lemma rim_support (φ : ℕ → Multiset ℕ → ℝ) (κ : ℝ) (n : ℕ) (m : Multiset ℕ)
    (h : rim φ κ n m ≠ 0) : ∃ S : Finset ↥(mLabels m),
      1/2 - κ^256 < mass n m S ∧ mass n m S ≤ 1/2 := by
  by_contra hs
  apply h
  unfold rim
  exact sum_eq_zero fun S _ => ite_eq_right (fun ht => hs ⟨S,ht⟩)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
lemma split_full (φ : ℕ → Multiset ℕ → ℝ) (κ : ℝ) (hk : 0 < κ)
    (n : ℕ) (m : Multiset ℕ) : lower φ κ n m + rim φ κ n m = full φ n m := by
  unfold lower rim full
  rw [← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  have hk' : 0 < κ^256 := pow_pos hk _
  by_cases hl : mass n m S ≤ 1/2 - κ^256
  · have hu : mass n m S < 1/2 := by linarith only [hk', hl]
    simp only [hl, hu.le, hu.ne, not_lt.mpr hl, false_and, ↓reduceIte, mul_one, add_zero]
  · simp only [hl, lt_of_not_ge hl, true_and, ↓reduceIte, zero_add]

lemma split_emp {F : Type} [Field F] [Fintype F] (φ : ℕ → Multiset ℕ → ℝ)
    (κ : ℝ) (hk : 0 < κ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (g : Multiset ℕ → ℝ) :
    emp κ n s h (lower φ κ n) g + emp κ n s h (rim φ κ n) g =
      emp κ n s h (full φ n) g := by
  unfold emp
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [ite_add_ite, ← add_mul, split_full φ κ hk, zero_add]

end
end ClosedLow
end

section
open scoped Classical
open Polynomial Filter
open DswCubicOT DswCubicOT.AsymmetricRough
open DswCubicOT.RoughDiscrepancy DswCubicOT.Char3ClosureAssembly

noncomputable section
namespace ClosedLow
open Hat

private def hatEncoding (F : Type) [Field F] (n : ℕ) : (Fin n → F) ≃ M F n :=
  (Polynomial.degreeLTEquiv F n).symm.toEquiv.trans (Polynomial.monicEquivDegreeLT (R := F) n).symm

private theorem hatEncoding_apply {F : Type} [Field F] (n : ℕ) (x : Fin n → F) :
    (hatEncoding F n x).val = enc n x := by
  change X ^ n + ∑ i : Fin n, monomial i.val (x i) = _
  simp only [enc, C_mul_X_pow_eq_monomial]

private theorem hatSingular {F : Type} [Field F] [Fintype F] (h : Polynomial F) :
    sing h = singularSeries F h := by
  unfold sing singularSeries
  refine tprod_congr fun π => ?_
  simp only [singularLocalFactor, polyNorm, ite_eq_right π.property.1.ne_zero, Nat.cast_pow]

private theorem hatRough {F : Type} [Field F] {n t : ℕ} {P : Polynomial F}
    (hP : P ∈ M F n) (hs : Squarefree P) (ht : ∀ j ∈ typ P, t < j) :
    P ∈ Rough F n t := by
  refine (mem_rough_iff_factors n t).mpr ⟨hP, hs, fun p hp => ?_⟩
  exact ht _ (Multiset.mem_map.mpr ⟨p, Multiset.mem_toFinset.mp hp, rfl⟩)

private theorem hatCondition {F : Type} [Field F] [Fintype F] {n t : ℕ} {P : Polynomial F}
    (hP : P ∈ M F n) (Q : Polynomial F) :
    (Q.Monic ∧ Q.natDegree = n ∧ Squarefree (P * Q) ∧
      (∀ j ∈ typ P, t < j) ∧ (∀ j ∈ typ Q, t < j)) ↔
    (P ∈ Rough F n t ∧ Q ∈ Rough F n t ∧ Squarefree (P * Q)) := by
  constructor
  · rintro ⟨hm, hd, hs, hp, hq⟩
    exact ⟨hatRough hP hs.of_mul_left hp, hatRough ⟨hm, hd⟩ hs.of_mul_right hq, hs⟩
  · rintro ⟨hp, hq, hs⟩
    exact ⟨hq.1.1, hq.1.2, hs, factorDegreeType_gt_of_rough hp, factorDegreeType_gt_of_rough hq⟩

theorem hatJoint {F : Type} [Field F] [Fintype F] (κ : ℝ) (n : ℕ)
    (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) :
    emp κ n s h f g = empiricalPairMeasure F κ n s h f g := by
  unfold emp empiricalPairMeasure pairSum
  rw [hatSingular]
  congr 1
  rw [← (hatEncoding F n).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  rw [hatEncoding_apply]
  have hx := (hatEncoding F n x).property
  rw [hatEncoding_apply] at hx
  exact if_congr (hatCondition (t := y κ n) hx (affine F s h (enc n x))) rfl rfl

theorem hatModel (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) :
    model κ n f = modelMeasure κ n f := by
  unfold model modelMeasure
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_roughPartitions]
  rfl

end ClosedLow
end
end

section
namespace ClosedLow
open Hat LowBandAux EightSecondProof Finset
open scoped Classical
noncomputable section

def cntPhi (_ : ℕ) (m : Multiset ℕ) : ℝ :=
  if m.card = 0 then 1 else if m.card = 1 then 1/2 else if m.card = 2 then -(1/2) else 0

def cnt (n j : ℕ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(mLabels m), if S.card = j ∧ mass n m S ≤ 1/2 then
    (if mass n m S = 1/2 then (1:ℝ)/2 else 1) else 0

def cntQ (n : ℕ) (m : Multiset ℕ) : ℝ :=
  (2 - (-1:ℝ)^m.card - cnt n 1 m - cnt n 2 m)/3

def cntZ (n : ℕ) (c : ℝ) (I : Set ℝ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(mLabels m), if mass n m S ∈ I then
    (if mass n m S = 1/2 then (1:ℝ)/2 else 1) * (mass n m S-c) * (-1:ℝ)^Sᶜ.card else 0

theorem cntPhi_bound (n : ℕ) (m : Multiset ℕ) : |cntPhi n m| ≤ 1 := by
  unfold cntPhi
  split_ifs <;> norm_num

theorem cnt_full (n : ℕ) (m : Multiset ℕ) :
    2 * full cntPhi n m + cnt n 1 m + cnt n 2 m = 2 := by
  unfold full cnt
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  trans ∑ S : Finset ↥(mLabels m), if S = ∅ then (2:ℝ) else 0
  · apply sum_congr rfl
    intro S _
    simp only [cntPhi,Multiset.card_map,← Finset.card_def]
    by_cases h : S = ∅
    · subst S
      norm_num [mass]
    have hn : S.card ≠ 0 := mt card_eq_zero.mp h
    by_cases h1 : S.card = 1
    · simp [h,h1]
      split_ifs <;> norm_num
    by_cases h2 : S.card = 2
    · simp [h,h2]
      split_ifs <;> norm_num
    simp [hn,h1,h2,h]
  · simp

theorem cnt_zero {n : ℕ} (hn : 0 < n) (c : ℝ) (m : Multiset ℕ)
    (hm : ∀ i ∈ m, 0 < i) : cntZ n c {0} m = -c * (-1:ℝ)^m.card := by
  unfold cntZ
  rw [sum_eq_single (∅ : Finset ↥(mLabels m))]
  · norm_num [mass,card_mLabels]
  · intro S _ hs
    have hp : 0 < mass n m S := by
      apply sum_pos _ (nonempty_iff_ne_empty.mpr hs)
      intro x _
      have hx := (mem_mLabels m x.1).mp x.property
      exact div_pos (Nat.cast_pos.mpr (hm _ (Multiset.count_pos.mp (Nat.zero_le _ |>.trans_lt hx))))
        (Nat.cast_pos.mpr hn)
    exact ite_eq_right (show mass n m S ∉ ({0} : Set ℝ) from hp.ne')
  · simp

theorem cnt_comb {n : ℕ} (hn : 0 < n) (c : ℝ) (m : Multiset ℕ)
    (hm : ∀ i ∈ m, 0 < i) :
    3*c * cntQ n m - cntZ n c {0} m = 2*c * full cntPhi n m := by
  rw [cntQ,cnt_zero hn _ _ hm]
  linear_combination -c * cnt_full n m

def cntG (c t : ℝ) := (t-c)/(1+c)

theorem cnt_low {c : ℝ} (hc : 0 < c) (n : ℕ) (m : Multiset ℕ) :
    cntZ n c (Set.Ico 0 (6/25)) m = (1+c) * raw (Set.Ico 0 (6/25)) (cntG c) n m := by
  unfold cntZ raw
  rw [mul_sum]
  apply sum_congr rfl
  intro S _
  by_cases hs : mass n m S ∈ Set.Ico (0:ℝ) (6/25)
  · have hne : mass n m S ≠ 1/2 := by linarith [hs.2]
    rw [ite_eq_left hs,ite_eq_right hne,ite_eq_left hs,cntG]
    field_simp
  · simp [hs]

set_option maxHeartbeats 1000000 in
theorem combine_D {F : Type} [Field F] [Fintype F]
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (a b c : ℝ) (u v w f g : Multiset ℕ → ℝ)
    (hu : ∀ m : Multiset ℕ, (∀ i ∈ m, 0 < i) → a*u m - v m = b*f m)
    (hw : ∀ m, w m = c*g m) :
    a * D κ n s h u w - D κ n s h v w = b*c * D κ n s h g f := by
  have hm1 : a * model κ n u - model κ n v = b * model κ n f := by
    unfold model
    rw [mul_sum,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro t _
    linear_combination
      ((n:ℝ) * ∏ j ∈ t.parts.toFinset,
        ((j:ℝ)^(t.parts.count j) * ((t.parts.count j).factorial:ℝ))⁻¹) *
        hu t.parts (fun i hi => t.parts_pos hi)
  have hm2 : model κ n w = c * model κ n g := by
    unfold model
    rw [mul_sum]
    apply sum_congr rfl
    intro t _
    rw [hw,mul_left_comm]
  have he1 : a * emp κ n s h u w - emp κ n s h v w = b*c * emp κ n s h f g := by
    unfold emp
    rw [mul_left_comm a,mul_left_comm (b*c),← mul_sub]
    congr 1
    rw [mul_sum,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro x _
    dsimp only
    split
    next ht =>
      have hv := hu _ (fun i hi => (Nat.zero_le _).trans_lt (ht.2.2.2.1 i hi))
      rw [hw,← mul_assoc a,← sub_mul,hv]
      ring
    · simp
  have he2 : a * emp κ n s h w u - emp κ n s h w v = b*c * emp κ n s h g f := by
    unfold emp
    rw [mul_left_comm a,mul_left_comm (b*c),← mul_sub]
    congr 1
    rw [mul_sum,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro x _
    dsimp only
    split
    next ht =>
      have hv := hu _ (fun i hi => (Nat.zero_le _).trans_lt (ht.2.2.2.2 i hi))
      rw [hw,mul_left_comm a,← mul_sub,hv]
      ring
    · simp
  unfold D dir
  rw [hm2]
  linear_combination he1 / 2 + he2 / 2 - c * model κ n g * hm1

set_option maxHeartbeats 1000000 in
theorem count_swap (hswap : ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    ∀ (I : Set ℝ) (g : ℝ → ℝ) (φ : ℕ → Multiset ℕ → ℝ),
    (∀ t ∈ I, 0 ≤ t ∧ t ≤ 9/20) → (∀ t ∈ I, |g t| ≤ 1) → (∀ n t, |φ n t| ≤ 1) →
    Hat.Vanish (F:=F) (fun κ n s h => Hat.D κ n s h (LowBandAux.raw I g n) (full φ n))) :
    (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    ∀ c : ℝ, 0 < c →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let Z := fun (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := (∑ a ∈ S, wt n m a)
        if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0
    let Zc := fun (n : ℕ) (c : ℝ) (I : Set ℝ) => Z n I (fun t => t-c)
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let L := fun (n : ℕ) => Zc n c (Set.Ico 0 (6/25))
    let count := fun (n j : ℕ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := ∑ x ∈ S, wt n m x
        if S.card = j ∧ t ≤ 1/2 then (if t = 1/2 then (1:ℝ)/2 else 1) else 0
    let Q := fun (n : ℕ) (m : Multiset ℕ) =>
      (2 - (-1:ℝ)^m.card - count n 1 m - count n 2 m)/3
    let E0 := fun (n : ℕ) => Zc n c ({0} : Set ℝ)
    vanish (fun κ n s h => 3 * c * D κ n s h (Q n) (L n) - D κ n s h (E0 n) (L n))) := by
  intro F _ _ h2 c hc
  let I := Set.Ico (0:ℝ) (6/25)
  change Hat.Vanish (F:=F) (fun κ n s h =>
    3 * c * Hat.D κ n s h (cntQ n) (cntZ n c I) -
      Hat.D κ n s h (cntZ n c {0}) (cntZ n c I))
  have hI (t) (ht : t ∈ I) : 0 ≤ t ∧ t ≤ 9/20 :=
    ⟨ht.1,ht.2.le.trans (by norm_num)⟩
  have hg (t) (ht : t ∈ I) : |cntG c t| ≤ 1 := by
    rw [cntG,abs_div,abs_of_pos (show 0 < 1+c by positivity),
      div_le_one (by positivity),abs_le]
    constructor <;> linarith [(hI t ht).1,(hI t ht).2]
  have hv := Hat.van_mul (2*c*(1+c)) (hswap F h2 I (cntG c) cntPhi hI hg cntPhi_bound)
  intro ε hε
  obtain ⟨k,hk,H⟩ := hv ε hε
  refine ⟨k,hk,fun κ hκ hκk => ?_⟩
  filter_upwards [H κ hκ hκk,Filter.eventually_gt_atTop (0:ℕ)] with n h hn
  intro s P hp
  rw [combine_D κ n s P (3*c) (2*c) (1+c) _ _ _ (full cntPhi n) (raw I (cntG c) n)
    (cnt_comb hn c) (cnt_low hc n)]
  exact h s P hp

end
end ClosedLow
end
