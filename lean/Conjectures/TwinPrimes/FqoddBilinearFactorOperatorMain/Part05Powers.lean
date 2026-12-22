import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part02Monic
import Conjectures.TwinPrimes.FqtBezoutUnitsAndProgressionAvg
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part03Count
-- SPDX-License-Identifier: Apache-2.0

-- Powers
/-! Prime polynomial counting via the verified polynomial von Mangoldt identity
in FqtBezoutUnitsAndProgressionAvg by susuqqim. -/
namespace ShiftFactor
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {P f : K[X]} {d : ℕ}

def primeLayer (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ) :=
  (monics K d).filter Irreducible

def powBoxes (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ) :=
  (Icc 2 d).biUnion fun j => (monics K (d/j)).image (fun P => P^j)

lemma mem_primeLayer : P ∈ primeLayer K d ↔ P.Monic ∧ P.natDegree = d ∧ Irreducible P := by
  simp only [primeLayer,mem_filter,mem_monics,and_assoc]

lemma card_powBoxes (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ) :
    (powBoxes K d).card ≤ d*(Fintype.card K)^(d/2) := by
  have h : (Icc 2 d).card ≤ d := by rw [Nat.card_Icc];omega
  refine (card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ _j ∈ Icc 2 d, (Fintype.card K)^(d/2) := by
      refine sum_le_sum fun j hj => card_image_le.trans ?_
      rw [monics_card]
      exact Nat.pow_le_pow_right Fintype.card_pos (Nat.div_le_div_left (mem_Icc.mp hj).1 (by decide))
    _ ≤ _ := by rw [sum_const,smul_eq_mul];gcongr

lemma sum_lambda_monic (K : Type) [Field K] [Fintype K] [DecidableEq K] (hd : 1 ≤ d) :
    ∑ P ∈ monics K d, Λ P = (Fintype.card K : ℝ)^d := by
  have he : monics K d = mon (F:=K) d := by ext x;rw [mem_mon_iff,mem_monics]
  rw [he,sum_mon_lambda hd]

lemma lambda_nonneg (P : K[X]) : 0 ≤ Λ P := by
  unfold Λ
  exact sum_nonneg fun x _ => by split <;> positivity

lemma lambda_prime (hp : P ∈ primeLayer K d) : Λ P = d := by
  obtain ⟨hm,he,hi⟩ := mem_primeLayer.mp hp
  simpa [he] using lambda_pow hm hi (a:=1) le_rfl

lemma power_data (hf : f ∈ monics K d) (hd : 1 ≤ d) (hw : Λ f ≠ 0) :
    ∃ (P : K[X]) (a : ℕ), P.Monic ∧ Irreducible P ∧ 1 ≤ a ∧
      f = P^a ∧ P.natDegree = d/a ∧ a ≤ d := by
  obtain ⟨P,hm,hi,a,ha,h⟩ := of_not_not (mt lambda_eq_zero_of_not_prime_pow hw)
  refine ⟨P,a,hm,hi,ha,h,?_⟩
  have he : a * P.natDegree = d := by
    rw [←natDegree_pow,←h]
    exact (mem_monics.mp hf).2
  have hp : 0 < P.natDegree := Nat.pos_of_ne_zero (fun hz => by rw [hz,mul_zero] at he;omega)
  exact ⟨by rw [←he,Nat.mul_div_cancel_left _ ha], by rw [←he];exact Nat.le_mul_of_pos_right _ hp⟩

lemma in_boxes (hf : f ∈ monics K d) (hd : 1 ≤ d) (hw : Λ f ≠ 0)
    (hne : ¬Irreducible f) : f ∈ powBoxes K d ∧ Λ f ≤ d := by
  obtain ⟨P,a,hm,hi,ha,h,he,hle⟩ := power_data hf hd hw
  have hn : a ≠ 1 := by rintro rfl;rw [pow_one] at h;exact hne (h.symm ▸ hi)
  constructor
  · exact mem_biUnion.mpr ⟨a,mem_Icc.mpr ⟨by omega,hle⟩,
      mem_image.mpr ⟨P,mem_monics.mpr ⟨hm,he⟩,h.symm⟩⟩
  rw [h,lambda_pow hm hi ha,he]
  exact_mod_cast Nat.div_le_self d a

end
end ShiftFactor

-- Lift
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section
variable {K : Type} [Field K]

def clear {E : Type} [Ring E] (t : E) (z : Quad E) :=
    z.1.1 = 0 ∨ z.1.2 = 0 ∨ z.1.1 = z.1.2 ∨
    (z.1.1*z.2.1 ≠ t ∧ z.1.2*z.2.1 ≠ t) ∧ (z.1.1*z.2.2 ≠ t ∧ z.1.2*z.2.2 ≠ t)

lemma clear_eq (t : K) (z : Quad K) : clear t z ↔ Local.allow t z := by
  by_cases h1 : z.1.1 = 0
  · simp [clear,Local.allow,h1]
  by_cases h2 : z.1.2 = 0
  · simp [clear,Local.allow,h2]
  have hc (x y : K) (hy : y ≠ 0) : x = t / y ↔ y*x = t := by
    rw [eq_div_iff hy,mul_comm]
  simp [clear,Local.allow,h1,h2,hc _ _ h1,hc _ _ h2]

variable [Fintype K]

def localZ (H P : K[X]) (x : Quad (K[X])) :=
  Sieve.whiten (Local.weight (normP P)) (clear (AdjoinRoot.mk P H) (quadProj P x))

lemma localZ_shift (H P : K[X]) {z : Quad (K[X])} (h : quadProj P z = 0) (x : Quad (K[X])) :
    localZ H P (x+z) = localZ H P x := by
  rw [localZ,localZ,quadProj_add,h,add_zero]

lemma localZ_value (H : K[X]) {P : K[X]} {x : Quad (K[X])}
    (h₁ : ¬P ∣ x.1.1 * x.2.1 - H) (h₂ : ¬P ∣ x.1.1 * x.2.2 - H)
    (h₃ : ¬P ∣ x.1.2 * x.2.1 - H) (h₄ : ¬P ∣ x.1.2 * x.2.2 - H) :
    localZ H P x = Local.weight (normP P) := by
  have ha : clear (AdjoinRoot.mk P H) (quadProj P x) := by
    rw [←AdjoinRoot.mk_eq_zero,map_sub,map_mul,sub_eq_zero] at h₁ h₂ h₃ h₄
    exact Or.inr (Or.inr (Or.inr ⟨⟨h₁,h₃⟩,h₂,h₄⟩))
  simp [localZ,Sieve.whiten,ha]

variable [DecidableEq K]

def space (K : Type) [Field K] [Fintype K] [DecidableEq K] (a b : ℕ) : Finset (Quad (K[X])) :=
    (monics K a ×ˢ monics K a) ×ˢ (monics K b ×ˢ monics K b)

lemma space_card (a b : ℕ) :
    ((space K a b).card : ℝ) = (Fintype.card K:ℝ)^(2*(a+b)) := by
  simp only [space,card_product,monics_card,Nat.cast_mul,Nat.cast_pow,two_mul,pow_add]
  ring

lemma lift_quad {a b : ℕ} {P D : K[X]} (hp : primeP P) (hD : IsCoprime D P)
    (hle : D.natDegree + P.natDegree ≤ min a b) (v : Quad (AdjoinRoot P)) :
    ∃ z : Quad (K[X]), (∀ x, x ∈ space K a b ↔ x+z ∈ space K a b) ∧
      quadProj P z = v ∧ ∀ Q : K[X], Q ∣ D → quadProj Q z = 0 := by
  obtain ⟨x,hx,hdx,hex⟩ := lift_one hp hD v.1.1
  obtain ⟨y,hy,hdy,hey⟩ := lift_one hp hD v.1.2
  obtain ⟨u,hu,hdu,heu⟩ := lift_one hp hD v.2.1
  obtain ⟨w,hw,hdw,hew⟩ := lift_one hp hD v.2.2
  obtain ⟨ha,hb⟩ := le_min_iff.mp hle
  refine ⟨((x,y),u,w),?_,?_,?_⟩
  · intro t
    simp only [space,mem_product,Prod.fst_add,Prod.snd_add,monics_add (hx.trans_le ha),
      monics_add (hy.trans_le ha),monics_add (hu.trans_le hb),monics_add (hw.trans_le hb)]
  · simp [quadProj,hex,hey,heu,hew]
  · intro Q hq
    simp [quadProj,AdjoinRoot.mk_eq_zero.mpr (hq.trans hdx),AdjoinRoot.mk_eq_zero.mpr (hq.trans hdy),
      AdjoinRoot.mk_eq_zero.mpr (hq.trans hdu),AdjoinRoot.mk_eq_zero.mpr (hq.trans hdw)]

end
end ShiftFactor

-- Move
namespace ShiftFactor
open Polynomial Finset Sieve
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K]

structure SieveBox (H : K[X]) (I : Finset (K[X])) (a b d r : ℕ) : Prop where
  prime : ∀ P ∈ I, primeP P
  unramified : ∀ P ∈ I, ¬P ∣ H
  big : ∀ P ∈ I, 8 ≤ normP P
  small : ∀ P ∈ I, P.natDegree ≤ d
  fits : (2*r+1)*d ≤ min a b

variable [DecidableEq K] {a b d r : ℕ} {H P : K[X]} {I S T : Finset (K[X])}

theorem SieveBox.mobile (box : SieveBox H I a b d r) (hp : P ∈ I)
    (hs : S ∈ support I r) (ht : T ∈ support I r) (hps : P ∉ S) (hpt : P ∉ T) :
    Mobile (space K a b) (quadProj P)
      (fun x => component (localZ H) S x*component (localZ H) T x) := by
  obtain ⟨h1,h2⟩ := mem_support.mp hs
  obtain ⟨h3,h4⟩ := mem_support.mp ht
  have hI := union_subset h1 h3
  let D := ∏ Q ∈ S ∪ T, Q
  have hc : IsCoprime D P := by
    apply IsCoprime.prod_left
    intro Q hq
    apply (box.prime _ (hI hq)).coprime (box.prime _ hp)
    rintro rfl
    exact (mem_union.mp hq).elim hps hpt
  have hd : D.natDegree ≤ (2*r)*d := by
    unfold D
    rw [natDegree_prod _ (fun x => x) (fun _ h => (box.prime _ (hI h)).2.ne_zero)]
    refine (sum_le_sum fun _ h => box.small _ (hI h)).trans ?_
    rw [sum_const,smul_eq_mul,two_mul]
    exact Nat.mul_le_mul_right _ ((card_union_le _ _).trans (Nat.add_le_add h2 h4))
  have he : D.natDegree + P.natDegree ≤ min a b :=
    (Nat.add_le_add hd (box.small P hp)).trans (by rw [←Nat.succ_mul];exact box.fits)
  intro t
  obtain ⟨z,hz,hl,hw⟩ := lift_quad (box.prime _ hp) hc he t
  refine ⟨Equiv.addRight z,hz,fun x => (quadProj_add P x z).trans (by rw [hl]),?_⟩
  intro x
  have h (U : Finset (K[X])) (hu : U ⊆ S ∪ T) :
      component (localZ H) U (x+z) = component (localZ H) U x :=
    prod_congr rfl fun Q hq => localZ_shift H Q (hw Q (dvd_prod_of_mem _ (hu hq))) x
  exact congrArg₂ (·*·) (h S subset_union_left) (h T subset_union_right)

end
end ShiftFactor

-- CRT
namespace ShiftFactor
open Finset Polynomial Sieve
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {a b d r : ℕ} {I : Finset (K[X])} {H : K[X]}

theorem SieveBox.independent (box : SieveBox H I a b d r) :
    Independent (space K a b) I r (localZ H) (fun P => Local.weight (normP P)) := by
  intro P hp S hs T ht hps hpt
  have hm := box.mobile hp hs ht hps hpt
  let _ : Fact (Irreducible P) := ⟨(box.prime P hp).2⟩
  let _ : Module.Finite K (AdjoinRoot P) := (box.prime P hp).1.finite_adjoinRoot
  let _ := Module.finite_of_finite K (M:=AdjoinRoot P)
  let _ := Fintype.ofFinite (AdjoinRoot P)
  let t := AdjoinRoot.mk P H
  have ht0 : t ≠ 0 := fun he => box.unramified P hp (AdjoinRoot.mk_eq_zero.mp he)
  have he := normP_eq (box.prime P hp)
  have hq : 8 ≤ (Fintype.card (AdjoinRoot P) : ℝ) := (box.big P hp).trans_eq he
  have hw := Local.weight_eq ht0 hq
  rw [←he] at hw
  let W := Local.weight (normP P)
  let A := Local.allow t
  let U := fun y => whiten W (A y)
  have h0 : ∑ y, U y = (Fintype.card (Quad (AdjoinRoot P)):ℝ)*0 :=
    whiten_mean (A:=A) hw
  have h2 : ∑ y, U y * U y = (Fintype.card (Quad (AdjoinRoot P)):ℝ)*W :=
    whiten_second (A:=A) hw
  have hZ : localZ H P = fun x => U (quadProj P x) := by
    funext x
    unfold localZ
    rw [clear_eq]
  constructor
  · rw [hZ]
    exact (hm.average h0).trans (zero_mul _)
  · rw [hZ]
    exact hm.average (U:=fun y => U y * U y) h2

def avoids (H : K[X]) (I : Finset (K[X])) (x : Quad (K[X])) :=
  ∀ P ∈ I, (¬P ∣ x.1.1*x.2.1-H) ∧ (¬P ∣ x.1.1*x.2.2-H) ∧
    (¬P ∣ x.1.2*x.2.1-H) ∧ ¬P ∣ x.1.2*x.2.2-H

def rare (H : K[X]) (I : Finset (K[X])) (a b : ℕ) :=
  (space K a b).filter (avoids H I)

def primeMass (I : Finset (K[X])) := ∑ P ∈ I, 1 / normP P

theorem SieveBox.sift (box : SieveBox H I a b d r) (hr : 16 * primeMass I ≤ r) :
    ((rare H I a b).card:ℝ) * ∏ P ∈ I, (Local.weight (normP P) + 1) ≤
      2*(Fintype.card K:ℝ)^(2*(a+b)) := by
  rw [←space_card]
  apply sieve box.independent.moments (fun P h => Local.weight_nonneg (box.big P h)) _
    (filter_subset _ _)
  · intro x hx P hP
    obtain ⟨h1,h2,h3,h4⟩ := (mem_filter.mp hx).2 P hP
    exact localZ_value H h1 h2 h3 h4
  · have hle : ∑ P ∈ I, Local.weight (normP P) ≤ 8*primeMass I := by
      unfold primeMass
      rw [mul_sum]
      refine sum_le_sum fun P hP => (Local.weight_le (box.big P hP)).trans_eq ?_
      rw [←mul_div_assoc,mul_one]
    linarith

end
end ShiftFactor

-- Saving
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {a b d r : ℕ} {I : Finset (K[X])} {H : K[X]}

theorem SieveBox.saving (box : SieveBox H I a b d r) {ε : ℝ}
    (hr : 16 * primeMass I ≤ r) (he : ∀ P ∈ I, 16 ≤ ε * normP P) :
    ((rare H I a b).card:ℝ) ≤ 2*(Fintype.card K:ℝ)^(2*(a+b)) *
      Real.exp (-(4-ε)*primeMass I) := by
  have hl : Real.exp ((4-ε)*primeMass I) ≤ ∏ P ∈ I, (Local.weight (normP P) + 1) := by
    have hp : ∀ P ∈ I, 0 < Local.weight (normP P) + 1 :=
      fun P h => by linarith [Local.weight_nonneg (box.big P h)]
    rw [←Real.log_le_log_iff (Real.exp_pos _) (prod_pos hp),Real.log_exp,
      Real.log_prod (fun P h => (hp P h).ne')]
    unfold primeMass
    rw [mul_sum]
    refine sum_le_sum fun P hP => ?_
    rw [←mul_div_assoc,mul_one]
    exact Local.weight_log (box.big P hP) (he P hP)
  rw [neg_mul,Real.exp_neg,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans (box.sift hr)

omit [DecidableEq K] in
theorem SieveBox.sub (box : SieveBox H I a b d r) {J : Finset (K[X])} (h : J ⊆ I) :
    SieveBox H J a b d r :=
  ⟨fun p hp => box.prime p (h hp),fun p hp => box.unramified p (h hp),
    fun p hp => box.big p (h hp),fun p hp => box.small p (h hp),box.fits⟩

end
end ShiftFactor
