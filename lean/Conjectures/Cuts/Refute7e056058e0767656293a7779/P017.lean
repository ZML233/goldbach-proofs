import Conjectures.Cuts.Refute7e056058e0767656293a7779.P007
import Conjectures.Cuts.Refute7e056058e0767656293a7779.P015

/-!
Finite copying estimates for the promotion and the first arrival.
Based on Sections 9 and 10 of Hexagon 2612.02598v2. Both applications
use a single weighted duplication argument on unnormalized backgrounds.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion

variable {Z V I : Type} [Fintype Z] [Fintype V] [Fintype I] [DecidableEq I]

theorem tangent (n : ℕ) {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    (n+1:ℝ)*a^n*x ≤ x^(n+1) + n*a^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have h := mul_le_mul_of_nonneg_left ih hx
    have h' := mul_nonneg (show 0 ≤ (n+1:ℝ)*a^n by positivity) (sq_nonneg (x-a))
    rw [pow_succ _ (n+1),pow_succ _ (n+1),pow_succ a n]
    rw [pow_succ x n,pow_succ a n] at h
    rw [pow_succ x n]
    linarith only [h,h']

theorem copy_power (μ : Prob Z) (g f : Z → ℝ) (hg : ∀ z, 0 ≤ g z) (hf : ∀ z, 0 ≤ f z)
    (hbase : μ.avg g ≤ 2) (n : ℕ) (hn : 0 < n) {r : ℝ}
    (hr : 0 ≤ r) (h : r ≤ μ.avg (fun z => g z * f z)) :
    2 * (r/2)^n ≤ μ.avg (fun z => g z * f z ^ n) := by
  cases n with
  | zero => omega
  | succ n =>
    let a := r/2
    have ha : 0 ≤ a := by unfold a; positivity
    have ht : μ.avg (fun z => ((n+1:ℝ)*a^n)*(g z*f z)) ≤
        μ.avg (fun z => g z*f z^(n+1) + (n*a^(n+1))*g z) := by
      apply μ.avg_mono
      intro z
      have hz := mul_le_mul_of_nonneg_left (tangent n ha (hf z)) (hg z)
      linarith only [hz]
    rw [μ.avg_const_mul,μ.avg_add,μ.avg_const_mul] at ht
    have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ (n+1:ℝ)*a^n by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hbase (show 0 ≤ (n:ℝ)*a^(n+1) by positivity)
    have he : 2*a^(n+1) = (n+1:ℝ)*a^n*r - n*a^(n+1)*2 := by
      rw [pow_succ]
      unfold a
      ring
    change 2*a^(n+1) ≤ _
    linarith only [ht,h₁,h₂,he]

def iid (μ : Prob V) (I : Type) [Fintype I] [DecidableEq I] : Prob (I → V) :=
  Prob.pi fun _ => μ

theorem iid_prod (μ : Prob V) (s : Finset I) (f : V → ℝ) :
    (iid μ I).avg (fun x => ∏ i ∈ s, f (x i)) = (μ.avg f)^s.card := by
  rw [iid, Prob.avg_pi_prod (fun _ => μ) s (fun _ => f), prod_const]

theorem repeat_one (μ : Prob Z) (ν : Prob V) (g : Z → ℝ) (f : Z → V → ℝ)
    (hg : ∀ z, 0 ≤ g z) (hf : ∀ z x, 0 ≤ f z x)
    (hbase : μ.avg g ≤ 2) (J : Finset I) (hj : J.Nonempty) {r : ℝ}
    (hr : 0 ≤ r) (h : r ≤ μ.avg (fun z => g z * ν.avg (f z))) :
    2 * (r/2)^J.card ≤ μ.avg (fun z => g z * (iid ν I).avg
      (fun x => ∏ j ∈ J, f z (x j))) := by
  simp_rw [iid_prod]
  exact copy_power μ g (fun z => ν.avg (f z)) hg (fun z => ν.avg_nonneg (hf z))
    hbase _ hj.card_pos hr h

def mass (μ : Prob Z) (ν σ : Prob V) (G : Z → ℝ)
    (U : Z → V → ℝ) (H : Z → V → V → ℝ) : ℝ :=
  μ.avg fun z => G z * σ.avg (fun y => U z y * ν.avg (fun x => U z x * H z x y))

def expanded (μ : Prob Z) (ν σ : Prob V) (G : Z → ℝ)
    (U : Z → V → ℝ) (H : Z → V → V → ℝ) (J K : Finset I) : ℝ :=
  μ.avg fun z => G z * (iid ν I).avg fun x => (∏ j ∈ J, U z (x j)) *
    (iid σ I).avg fun y => ∏ k ∈ K, (U z (y k) * ∏ j ∈ J, H z (x j) (y k))

theorem cross_mass (μ : Prob Z) (ν σ : Prob V) (G : Z → ℝ)
    (U : Z → V → ℝ) (H : Z → V → V → ℝ) (J K : Finset I)
    (hj : J.Nonempty) (hk : K.Nonempty)
    (hg : ∀ z, 0 ≤ G z) (hu : ∀ z x, 0 ≤ U z x) (hh : ∀ z x y, 0 ≤ H z x y)
    (h₁ : μ.avg (fun z => G z * σ.avg (U z)) ≤ 2)
    (h₂ : μ.avg (fun z => G z * (ν.avg (U z))^J.card) ≤ 2)
    {r : ℝ} (hr : 0 ≤ r) (h : r ≤ mass μ ν σ G U H) :
    2 * (r/2)^(J.card*K.card) ≤ expanded μ ν σ G U H J K := by
  let B₁ (a : Z × V) := G a.1 * U a.1 a.2
  let f₁ (a : Z × V) (x : V) := U a.1 x * H a.1 x a.2
  have hb₁ : (μ.prod σ).avg B₁ ≤ 2 := by
    rw [Prob.avg_prod]
    simpa only [B₁,Prob.avg_const_mul] using h₁
  have ha₁ : r ≤ (μ.prod σ).avg (fun a => B₁ a * ν.avg (f₁ a)) := by
    rw [Prob.avg_prod]
    simpa only [B₁,f₁,mul_assoc,Prob.avg_const_mul,mass] using h
  have hrep := repeat_one (μ.prod σ) ν B₁ f₁ (fun a => mul_nonneg (hg _) (hu _ _))
    (fun a x => mul_nonneg (hu _ _) (hh _ _ _)) hb₁ J hj hr ha₁
  let B₂ (a : Z × (I → V)) := G a.1 * ∏ j ∈ J, U a.1 (a.2 j)
  let f₂ (a : Z × (I → V)) (y : V) := U a.1 y * ∏ j ∈ J, H a.1 (a.2 j) y
  have hb₂ : (μ.prod (iid ν I)).avg B₂ ≤ 2 := by
    rw [Prob.avg_prod]
    simpa only [B₂,Prob.avg_const_mul,iid_prod] using h₂
  have ha₂ : 2*(r/2)^J.card ≤ (μ.prod (iid ν I)).avg
      (fun a => B₂ a * σ.avg (f₂ a)) := by
    apply hrep.trans_eq
    rw [Prob.avg_prod,Prob.avg_prod]
    unfold B₁ f₁ B₂ f₂
    simp only [← Prob.avg_const_mul,prod_mul_distrib]
    congr 1
    funext z
    rw [Prob.avg_comm]
    congr 1
    funext x
    congr 1
    funext y
    ring
  have ht := repeat_one (μ.prod (iid ν I)) σ B₂ f₂
    (fun a => mul_nonneg (hg _) (prod_nonneg fun _ _ => hu _ _))
    (fun a y => mul_nonneg (hu _ _) (prod_nonneg fun _ _ => hh _ _ _))
    hb₂ K hk (by positivity) ha₂
  rw [show 2*(r/2)^J.card/2 = (r/2)^J.card by ring,← pow_mul, Prob.avg_prod] at ht
  simpa only [B₂,f₂,expanded,mul_assoc,Prob.avg_const_mul] using ht

/- Pair events are saved with a lower bound on every surviving fiber.
This pointwise property is what allows the two future laws to be
different when the orientation is reversed. -/
def eventWeight (D : Z → V → V → Prop) (C : V → V → ℝ) (z : Z) (x y : V) : ℝ :=
  if D z x y then C x y else 0

def fiberMass (μ : Prob Z) (G : Z → ℝ) (U : Z → V → ℝ)
    (D : Z → V → V → Prop) (x y : V) : ℝ :=
  μ.avg (fun z => if D z x y then G z * U z x * U z y else 0)

theorem disintegrate (μ : Prob Z) (ν σ : Prob V) (G : Z → ℝ) (U : Z → V → ℝ)
    (D : Z → V → V → Prop) (C : V → V → ℝ) :
    mass μ ν σ G U (eventWeight D C) =
    (ν.prod σ).avg (fun z => C z.1 z.2 * fiberMass μ G U D z.1 z.2) := by
  rw [mass,Prob.avg_prod]
  unfold fiberMass
  simp only [← Prob.avg_const_mul]
  rw [μ.avg_comm σ,ν.avg_comm σ]
  congr 1
  funext y
  rw [μ.avg_comm ν]
  congr 1
  funext x
  congr 1
  funext z
  unfold eventWeight
  by_cases h : D z x y
  · simp only [h,↓reduceIte]; ring
  · simp [h]

def birthSupport (μ : Prob Z) (ξ : Prob V) (G : Z → ℝ) (U : Z → V → ℝ)
    (D : Z → V → V → Prop) (A : ℝ) (x y : V) : Prop :=
  0 < ξ.w x ∧ 0 < ξ.w y ∧ Real.exp (-A)/10 ≤ fiberMass μ G U D x y

def retain (D : Z → V → V → Prop) (S : V → V → Prop) (z : Z) (x y : V) : Prop :=
  S x y ∧ D z x y

omit [Fintype V] in
theorem fiber_retain (μ : Prob Z) (G : Z → ℝ) (U : Z → V → ℝ)
    (D : Z → V → V → Prop) (S : V → V → Prop) (x y : V) :
    fiberMass μ G U (retain D S) x y = if S x y then fiberMass μ G U D x y else 0 := by
  by_cases h : S x y <;> simp [fiberMass,retain,h,Prob.avg_zero]

theorem birth_symm (μ : Prob Z) (ξ : Prob V) (G : Z → ℝ) (U : Z → V → ℝ)
    (D : Z → V → V → Prop) (A : ℝ) (h : ∀ z x y, D z x y → D z y x) :
    ∀ x y, birthSupport μ ξ G U D A x y → birthSupport μ ξ G U D A y x := by
  rintro x y ⟨hx,hy,ht⟩
  refine ⟨hy,hx,ht.trans_eq ?_⟩
  unfold fiberMass
  congr 1
  funext z
  have he : D z x y ↔ D z y x := ⟨h z x y,h z y x⟩
  simp only [he,mul_right_comm (G z) (U z x)]

theorem save_birth (μ : Prob Z) (ξ : Prob V) (G : Z → ℝ) (U : Z → V → ℝ)
    (D : Z → V → V → Prop) (A : ℝ)
    (h : Real.exp (-A) ≤ (ξ.prod ξ).avg (fun z => fiberMass μ G U D z.1 z.2)) :
    Real.exp (-A)/2 ≤ (ξ.prod ξ).avg (fun z =>
      fiberMass μ G U (retain D (birthSupport μ ξ G U D A)) z.1 z.2) := by
  let C := Real.exp (-A)/10
  let D' := retain D (birthSupport μ ξ G U D A)
  have hl : (ξ.prod ξ).avg (fun z => fiberMass μ G U D z.1 z.2) ≤
      (ξ.prod ξ).avg (fun z => fiberMass μ G U D' z.1 z.2 + C) := by
    apply Prob.avg_mono_w
    rintro ⟨x,y⟩ hw
    have hp : 0 < ξ.w x * ξ.w y := hw
    have hx : 0 < ξ.w x := pos_of_mul_pos_left hp (ξ.nn _)
    have hy : 0 < ξ.w y := pos_of_mul_pos_right hp (ξ.nn _)
    change fiberMass μ G U D x y ≤ fiberMass μ G U D' x y + C
    unfold D'
    rw [fiber_retain]
    split
    · exact le_add_of_nonneg_right (by unfold C; positivity)
    · next ht =>
      rw [zero_add]
      exact le_of_not_ge fun hg => ht ⟨hx,hy,hg⟩
  rw [Prob.avg_add,Prob.avg_const] at hl
  unfold D' C at hl
  linarith [Real.exp_pos (-A)]

theorem enter_mass (μ : Prob Z) (ν σ : Prob V) (G : Z → ℝ) (U : Z → V → ℝ)
    (D : Z → V → V → Prop) (C : V → V → ℝ) (A : ℝ)
    (hc : ∀ x y, 0 ≤ C x y)
    (hw : 4/5 ≤ (ν.prod σ).avg (fun z => C z.1 z.2))
    (hD : ∀ x y, 0 < C x y → Real.exp (-A)/10 ≤ fiberMass μ G U D x y) :
    Real.exp (-(A+3)) ≤ mass μ ν σ G U (eventWeight D C) := by
  rw [disintegrate]
  have h3 : (25:ℝ)/2 ≤ Real.exp 3 := by
    have h' : (5:ℝ)/2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h'' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/2) h' 3
    rw [← Real.exp_nat_mul] at h''
    norm_num at h''
    linarith
  calc
    _ ≤ 4/5 * (Real.exp (-A)/10) := by
      rw [neg_add, Real.exp_add, Real.exp_neg (3:ℝ)]
      have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 25/2) h3
      rw [one_div, one_div] at hi
      linarith only [mul_le_mul_of_nonneg_left hi (Real.exp_pos (-A)).le]
    _ ≤ (ν.prod σ).avg (fun z => C z.1 z.2) * (Real.exp (-A)/10) :=
      mul_le_mul_of_nonneg_right hw (by positivity)
    _ ≤ _ := by
      rw [← Prob.avg_mul]
      apply Prob.avg_mono
      rintro ⟨x,y⟩
      rcases (hc x y).eq_or_lt with h|h
      · simp [← h]
      exact mul_le_mul_of_nonneg_left (hD x y h) h.le

theorem expanded_lower (μ : Prob Z) (ν σ : Prob V) (G : Z → ℝ)
    (U : Z → V → ℝ) (D : Z → V → V → Prop) (C : V → V → ℝ) (J K : Finset I)
    (hj : J.Nonempty) (hk : K.Nonempty)
    (hg : ∀ z, 0 ≤ G z) (hu : ∀ z x, 0 ≤ U z x) (hc : ∀ x y, 0 ≤ C x y)
    (h₁ : μ.avg (fun z => G z * σ.avg (U z)) ≤ 2)
    (h₂ : μ.avg (fun z => G z * (ν.avg (U z))^J.card) ≤ 2)
    (A : ℝ) (h : Real.exp (-(A+3)) ≤ mass μ ν σ G U (eventWeight D C)) :
    Real.exp (-((J.card:ℝ) * K.card * (A+4))) ≤
      expanded μ ν σ G U (eventWeight D C) J K := by
  have hh : ∀ z x y, 0 ≤ eventWeight D C z x y := by
    intro z x y
    unfold eventWeight
    split
    · exact hc x y
    · exact le_rfl
  apply le_trans _ (cross_mass μ ν σ G U _ J K hj hk hg hu hh h₁ h₂ (Real.exp_pos _).le h)
  have he : Real.exp (-(A+4)) ≤ Real.exp (-(A+3))/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    have h₂' : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    apply le_trans (mul_le_mul_of_nonneg_left h₂' (Real.exp_pos _).le)
    rw [← Real.exp_add,show -(A+4)+1 = -(A+3) by ring]
  have ht := pow_le_pow_left₀ (Real.exp_pos _).le he (J.card*K.card)
  rw [← Real.exp_nat_mul, Nat.cast_mul, mul_neg] at ht
  exact ht.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem continuing_lower (μ : Prob Z) (ξ : Prob V) (G : Z → ℝ) (U : Z → V → ℝ)
    (D : Z → V → V → Prop) (J K : Finset I) (hj : J.Nonempty) (hk : K.Nonempty)
    (hg : ∀ z, 0 ≤ G z) (hu : ∀ z x, 0 ≤ U z x)
    (h₁ : μ.avg (fun z => G z * ξ.avg (U z)) ≤ 2)
    (h₂ : μ.avg (fun z => G z * (ξ.avg (U z))^J.card) ≤ 2)
    (A : ℝ) (h : Real.exp (-A) ≤ (ξ.prod ξ).avg (fun z => fiberMass μ G U D z.1 z.2)) :
    Real.exp (-((J.card:ℝ) * K.card * (A+4))) ≤ expanded μ ξ ξ G U
      (eventWeight (retain D (birthSupport μ ξ G U D A)) (fun _ _ => 1)) J K := by
  apply expanded_lower _ _ _ _ _ _ _ _ _ hj hk hg hu (fun _ _ => zero_le_one) h₁ h₂
  rw [disintegrate]
  simp only [one_mul]
  apply le_trans _ (save_birth μ ξ G U D A h)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  have h₃ : 2 ≤ Real.exp 3 := by linarith [Real.add_one_le_exp 3]
  apply le_trans (mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le)
  rw [← Real.exp_add,show -(A+3)+3 = -A by ring]

theorem reversed_lower (μ : Prob Z) (ξ ν σ : Prob V) (G : Z → ℝ) (U : Z → V → ℝ)
    (D : Z → V → V → Prop) (C : V → V → ℝ) (J K : Finset I)
    (hj : J.Nonempty) (hk : K.Nonempty)
    (hg : ∀ z, 0 ≤ G z) (hu : ∀ z x, 0 ≤ U z x) (hc : ∀ x y, 0 ≤ C x y)
    (h₁ : μ.avg (fun z => G z * σ.avg (U z)) ≤ 2)
    (h₂ : μ.avg (fun z => G z * (ν.avg (U z))^J.card) ≤ 2)
    (A : ℝ) (hw : 4/5 ≤ (ν.prod σ).avg (fun z => C z.1 z.2))
    (hD : ∀ x y, 0 < C x y → birthSupport μ ξ G U D A x y) :
    Real.exp (-((J.card:ℝ) * K.card * (A+4))) ≤ expanded μ ν σ G U
      (eventWeight (retain D (birthSupport μ ξ G U D A)) C) J K := by
  apply expanded_lower _ _ _ _ _ _ _ _ _ hj hk hg hu hc h₁ h₂
  apply enter_mass μ ν σ G U _ C A hc hw
  intro x y hpos
  rw [fiber_retain]
  split
  · exact (hD x y hpos).2.2
  · next h => exact (h (hD x y hpos)).elim

end R3.Promotion

end

/-! The representative chosen in each selected role. A class which
has not been selected remains unchanged. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure

variable {I : Type} [Fintype I] [DecidableEq I]

def collapse (χ : I → I) (U : Finset I) (i : I) : I :=
  if h : ∃ j ∈ U, χ j = χ i then Classical.choose h else i

omit [Fintype I] in
theorem collapse_eq_of_mark {χ : I → I} {U : Finset I} (hu : Set.InjOn χ U)
    {i j : I} (hj : j ∈ U) (heq : χ j = χ i) : collapse χ U i = j := by
  have h : ∃ k ∈ U, χ k = χ i := ⟨j,hj,heq⟩
  rw [collapse,dite_eq_left h]
  exact hu (Classical.choose_spec h).1 hj ((Classical.choose_spec h).2.trans heq.symm)

omit [Fintype I] in
theorem collapse_mem_or (χ : I → I) (U : Finset I) (i : I) :
    (collapse χ U i ∈ U ∧ χ (collapse χ U i) = χ i) ∨ collapse χ U i = i := by
  unfold collapse
  split
  next h => exact Or.inl (Classical.choose_spec h)
  exact Or.inr rfl

omit [Fintype I] in
theorem collapse_fixed {χ : I → I} {U : Finset I} (hu : Set.InjOn χ U)
    {i : I} (hi : i ∈ U) : collapse χ U i = i := collapse_eq_of_mark hu hi rfl

omit [Fintype I] in
theorem collapse_idem {χ : I → I} {U : Finset I} (hu : Set.InjOn χ U)
    (i : I) : collapse χ U (collapse χ U i) = collapse χ U i := by
  rcases collapse_mem_or χ U i with ⟨hm,_⟩|he
  · exact collapse_fixed hu hm
  · rw [he]; exact he

def evalScore (D : Finset (Finset I)) (z : Finset I → ℝ) (m : I → I) :=
  ∑ S ∈ D, Copies.mult m S * z S

end R3.Pressure

end

/-! In the score estimate of §8 of Hexagon 2612.02598v2, the random
representatives are independent at distinct classes. Only the marked
classes have to hit a prescribed representative simultaneously. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure
open Copies

section
variable {I : Type} {χ : I → I} {S U : Finset I}

variable [DecidableEq I]
private lemma col_role (χ : I → I) (U : Finset I) (i : I) :
    χ (collapse χ U i) = χ i := by
  rcases collapse_mem_or χ U i with h|h
  · exact h.2
  · rw [h]


private lemma col_same (hu : Set.InjOn χ U) (A S : Finset I) (i : I) (hi : i ∈ S)
    (j : I) (hj : χ j = χ i) :
    collapse χ (A ∩ U) j = collapse χ ((A ∩ S.image (collapse χ U)) ∩ U) j := by
  let B := (A ∩ S.image (collapse χ U)) ∩ U
  have h₁ : Set.InjOn χ ((A ∩ U : Finset I) : Set I) :=
    hu.mono (fun _ h => (mem_inter.mp h).2)
  have h₂ : Set.InjOn χ B := hu.mono (fun _ h => (mem_inter.mp h).2)
  by_cases h : ∃ k ∈ A ∩ U, χ k = χ j
  · obtain ⟨k,hk,he⟩ := h
    have ht := mem_inter.mp hk
    have hm : k ∈ S.image (collapse χ U) :=
      mem_image.mpr ⟨i,hi,collapse_eq_of_mark hu ht.2 (he.trans hj)⟩
    exact (collapse_eq_of_mark h₁ hk he).trans
      (collapse_eq_of_mark h₂ (mem_inter.mpr ⟨mem_inter.mpr ⟨ht.1,hm⟩,ht.2⟩) he).symm
  have h' : ¬∃ k ∈ B, χ k = χ j := by
    rintro ⟨k,hk,hk'⟩
    exact h ⟨k,mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hk).1).1,(mem_inter.mp hk).2⟩,hk'⟩
  change _ = collapse χ B j
  rw [collapse,collapse,dite_eq_right h,dite_eq_right h']

variable [Fintype I]

private lemma col_local (hu : Set.InjOn χ U) (A S : Finset I) :
    mult (collapse χ (A ∩ U)) S =
      mult (collapse χ ((A ∩ S.image (collapse χ U)) ∩ U)) S := by
  refine prod_congr rfl fun i hi => ?_
  have he : fiber (collapse χ (A ∩ U)) i =
      fiber (collapse χ ((A ∩ S.image (collapse χ U)) ∩ U)) i := by
    ext j
    rw [fiber_iff,fiber_iff]
    constructor
    · intro hj
      have ht := (col_role χ (A ∩ U) j).symm.trans (congrArg χ hj)
      exact (col_same hu _ _ _ hi j ht).symm.trans hj
    · intro hj
      have ht := (col_role χ ((A ∩ S.image (collapse χ U)) ∩ U) j).symm.trans (congrArg χ hj)
      exact (col_same hu _ _ _ hi j ht).trans hj
  rw [he]

variable [Nonempty I] {m r : I → I}

private lemma col_lift (h : 0 < (Prob.pi (selector m)).w r) (i : I) :
    m (r (m i)) = m i := selector_lifts m r h (m i) ⟨i,fiber_iff.mpr rfl⟩

private lemma col_fixed (h : 0 < (Prob.pi (selector (collapse χ U))).w r)
    (hf : ∀ j ∈ U, r j = j) : r ∘ collapse χ U = collapse χ U := by
  funext i
  have ht := col_lift h i
  rcases collapse_mem_or χ U (r (collapse χ U i)) with hz|hz
  · exact hf _ (ht ▸ hz.1)
  exact hz.symm.trans ht

private lemma col_rand (hu : Set.InjOn χ U)
    (h : 0 < (Prob.pi (selector (collapse χ U))).w r) :
    Set.InjOn χ (U.image r) ∧ r ∘ collapse χ U = collapse χ (U.image r) := by
  have hχ (i : I) (hi : i ∈ U) : χ (r i) = χ i := by
    have he := col_lift h i
    rw [collapse_fixed hu hi] at he
    exact (col_role _ U _).symm.trans (congrArg χ he)
  have hj : Set.InjOn χ (U.image r) := by
    intro x hx y hy he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact congrArg r (hu hi hj ((hχ i hi).symm.trans (he.trans (hχ j hj))))
  refine ⟨hj,?_⟩
  funext i
  by_cases hm : collapse χ U i ∈ U
  · exact (collapse_eq_of_mark hj (mem_image_of_mem r hm)
      ((hχ _ hm).trans (col_role _ _ _))).symm
  have ht := col_lift h i
  have ht' : r (collapse χ U i) = collapse χ U i := by
    rcases collapse_mem_or χ U (r (collapse χ U i)) with he|he
    · exact (hm (ht ▸ he.1)).elim
    exact he.symm.trans ht
  have hi : collapse χ U i = i := (collapse_mem_or χ U i).resolve_left (fun h => hm h.1)
  have hnone : ¬∃ j ∈ U.image r, χ j = χ i := by
    rintro ⟨j,hj,hj'⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact hm ((collapse_eq_of_mark hu hk ((hχ k hk).symm.trans hj')).symm ▸ hk)
  exact (ht'.trans hi).trans (by rw [collapse,dite_eq_right hnone])

private lemma col_fiber (h : 0 < (Prob.pi (selector m)).w r) (i : I) :
    (fiber (r ∘ m) i).card =
      if r (m i) = i then (fiber m (m i)).card else 0 := by
  by_cases hi : r (m i) = i
  · rw [ite_eq_left hi]
    congr 1
    ext j
    rw [fiber_iff,fiber_iff,Function.comp_apply]
    exact ⟨fun h' => (col_lift h j).symm.trans (congrArg m h'),
      fun h' => by rw [h',hi]⟩
  rw [ite_eq_right hi,card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  have h' := fiber_iff.mp hj
  rw [Function.comp_apply] at h'
  have h'' := (col_lift h j).symm.trans (congrArg m h')
  exact hi ((congrArg r h'').symm.trans h')

private lemma pick_avg (m : I → I) (i : I) :
    (selector m (m i)).avg (fun x => if x = i then ((fiber m (m i)).card : ℝ) else 0) = 1 := by
  have hi : (fiber m (m i)).Nonempty := ⟨i,fiber_iff.mpr rfl⟩
  have hv : ((fiber m (m i)).card : ℝ) ≠ 0 := by exact_mod_cast hi.card_pos.ne'
  simp [Prob.avg,selector_at m _ hi,hv]

private lemma mult_hit (m : I → I) (S : Finset I) (hS : Set.InjOn m S) :
    (Prob.pi (selector m)).avg (fun r => mult (r ∘ m) S) = 1 := by
  let g := fun (k x : I) =>
    if x = Function.invFunOn m (S : Set I) k then ((fiber m k).card : ℝ) else 0
  have hm (i : I) (hi : i ∈ S) (x : I) :
      g (m i) x = if x = i then ((fiber m (m i)).card : ℝ) else 0 := by
    unfold g
    rw [hS.leftInvOn_invFunOn hi]
  calc
    _ = (Prob.pi (selector m)).avg (fun r => ∏ k ∈ S.image m, g k (r k)) := by
      apply Prob.avg_congr_w
      intro r hr
      rw [prod_image hS]
      exact prod_congr rfl fun i hi => by rw [col_fiber hr,hm i hi];simp
    _ = _ := by
      rw [Prob.avg_pi_prod]
      refine prod_eq_one fun k hk => ?_
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      rw [show g (m i) = _ from funext (hm i hi)]
      exact pick_avg _ _

private lemma mult_miss (m : I → I) (S : Finset I) (hS : ¬Set.InjOn m S) :
    (Prob.pi (selector m)).avg (fun r => mult (r ∘ m) S) = 0 := by
  rw [← (Prob.pi (selector m)).avg_zero]
  apply Prob.avg_congr_w
  intro r hr
  have hs : ∃ i ∈ S, r (m i) ≠ i := by
    by_contra! h
    exact hS fun i hi j hj h' => (h i hi).symm.trans ((congrArg r h').trans (h j hj))
  obtain ⟨i,hi,hne⟩ := hs
  exact prod_eq_zero hi (by rw [col_fiber hr,ite_eq_right hne,Nat.cast_zero])

private lemma score_mean (m : I → I) (D : Finset (Finset I)) (z : Finset I → ℝ)
    (J : ℝ) (hJ : 0 ≤ J) (hfloor : ∀ S ∈ D, -J ≤ z S) :
    (Prob.pi (selector m)).avg (fun r => evalScore D z (r ∘ m)) ≤
      (∑ S ∈ D, z S) + D.card * J := by
  unfold evalScore
  rw [Prob.avg_sum _ _ (fun S r => mult (r ∘ m) S * z S)]
  have he : D.card * J = ∑ _S ∈ D, J := by rw [sum_const,nsmul_eq_mul]
  rw [he,← sum_add_distrib]
  refine sum_le_sum fun S hS => ?_
  rw [Prob.avg_mul]
  by_cases hs : Set.InjOn m S
  · rw [mult_hit _ _ hs,one_mul]
    exact le_add_of_nonneg_right hJ
  rw [mult_miss _ _ hs,zero_mul]
  linarith only [hfloor S hS]

private def matchU (U : Finset I) (r : I → I) : ℝ :=
  ∏ i ∈ U, if r i = i then (1:ℝ) else 0

omit [Nonempty I] in
private lemma match_exact (U : Finset I) (r : I → I) :
    matchU U r = if ∀ i ∈ U, r i = i then 1 else 0 := by
  unfold matchU
  split
  next h => exact prod_eq_one fun i hi => ite_eq_left (h i hi)
  next h =>
    push Not at h
    obtain ⟨i,hi,hne⟩ := h
    exact prod_eq_zero hi (ite_eq_right hne)

private lemma match_large (U : Finset I) (hu : Set.InjOn χ U)
    (h3 : U.card ≤ 3) (t : ℕ) (ht : Fintype.card I ≤ t) :
    1 ≤ (t:ℝ)^3 * (Prob.pi (selector (collapse χ U))).avg (matchU U) := by
  let m := collapse χ U
  let a (i : I) := (selector m i).avg (fun v => if v = i then 1 else 0)
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast (Fintype.card_pos (α:=I)).trans_le ht
  have hi (i : I) (h : i ∈ U) : 1 ≤ (t:ℝ)*a i := by
    have hm : m i = i := collapse_fixed hu h
    have hn : (fiber m i).Nonempty := ⟨i,fiber_iff.mpr hm⟩
    have hh : 0 < ((fiber m i).card:ℝ) := by exact_mod_cast hn.card_pos
    have he : a i = ((fiber m i).card:ℝ)⁻¹ := by
      simp [a,Prob.avg,selector_at m _ hn,hm]
    rw [he,← div_eq_mul_inv]
    exact (one_le_div hh).mpr (by exact_mod_cast (card_le_univ _).trans ht)
  have h0 (i : I) : 0 ≤ a i := (selector m i).avg_nonneg fun _ => by split <;> norm_num
  have hm : (Prob.pi (selector m)).avg (matchU U) = ∏ i ∈ U, a i :=
    Prob.avg_pi_prod _ _ (fun i x => if x = i then 1 else 0)
  calc
    _ ≤ ∏ i ∈ U, (t:ℝ)*a i := one_le_prod₀ (fun i hi' => hi i hi')
    _ = (t:ℝ)^U.card * (Prob.pi (selector m)).avg (matchU U) := by
      rw [prod_mul_distrib,prod_const,hm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht' h3)
      (hm.symm ▸ prod_nonneg fun i _ => h0 i)


private lemma small_marks
    (D : Finset (Finset I)) (z : Finset I → ℝ)
    (t : ℕ) (ht : Fintype.card I ≤ t)
    (e A J H₂ H₃ : ℝ) (hA : 1 ≤ A) (hJ : 0 ≤ J) (h₂ : 0 ≤ H₂) (h₃ : 0 ≤ H₃)
    (hfloor : ∀ S ∈ D, -J ≤ z S)
    (htotal : ∑ S ∈ D, z S ≤ e+H₃)
    (hsmall : ∀ U : Finset I, U.card ≤ 3 → Set.InjOn χ U →
      e - A - H₂ ≤ evalScore D z (collapse χ U)) (hu : Set.InjOn χ U) (h3 : U.card ≤ 3) :
    |evalScore D z (collapse χ U) - (e-A)| ≤
      (t:ℝ)^3 * (A+H₂+H₃+(D.card:ℝ)*J) := by
  let m := collapse χ U
  let μ := Prob.pi (selector m)
  let c := e - A - H₂
  let G (r : I → I) := evalScore D z (r ∘ m)
  let y := evalScore D z m - c
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast (Fintype.card_pos (α:=I)).trans_le ht
  have hy : 0 ≤ y := sub_nonneg.mpr (hsmall U h3 hu)
  have hs (r : I → I) (hr : 0 < μ.w r) : matchU U r * y ≤ G r - c := by
    rw [match_exact]
    split
    next h =>
      have he : r ∘ m = m := col_fixed hr h
      unfold G
      rw [one_mul,he]
    next =>
      obtain ⟨hi,he⟩ := col_rand hu hr
      unfold G
      rw [zero_mul,show r ∘ m = _ from he]
      exact sub_nonneg.mpr (hsmall _ (card_image_le.trans h3) hi)
  have h1 : μ.avg (matchU U) * y ≤ A+H₂+H₃+(D.card:ℝ)*J := by
    have h := μ.avg_mono_w hs
    rw [μ.avg_mul,μ.avg_sub,μ.avg_const] at h
    have hg : μ.avg G ≤ (∑ S ∈ D, z S) + D.card * J := score_mean m D z J hJ hfloor
    unfold c at h
    linarith
  have hu' : y ≤ (t:ℝ)^3 * (A+H₂+H₃+(D.card:ℝ)*J) := by
    calc
      y ≤ ((t:ℝ)^3 * μ.avg (matchU U)) * y :=
        le_mul_of_one_le_left hy (match_large U hu h3 t ht)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hH := mul_nonneg (Nat.cast_nonneg (α:=ℝ) D.card) hJ
  have h2 : H₂ ≤ (t:ℝ)^3 * (A+H₂+H₃+(D.card:ℝ)*J) :=
    le_mul_of_one_le_left (by linarith : 0 ≤ A+H₂+H₃+(D.card:ℝ)*J) (one_le_pow₀ ht')
      |>.trans' (by linarith)
  change |evalScore D z m - (e-A)| ≤ _
  unfold y c at hy hu'
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end

theorem score_upper {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (χ : I → I) (D : Finset (Finset I)) (z : Finset I → ℝ)
    (t : ℕ) (ht : Fintype.card I ≤ t)
    (e A J H₂ H₃ : ℝ) (hA : 1 ≤ A) (hJ : 0 ≤ J) (h₂ : 0 ≤ H₂) (h₃ : 0 ≤ H₃)
    (hdeg : ∀ S ∈ D, S.card ≤ 3)
    (hfloor : ∀ S ∈ D, -J ≤ z S)
    (htotal : ∑ S ∈ D, z S ≤ e+H₃)
    (hsmall : ∀ U : Finset I, U.card ≤ 3 → Set.InjOn χ U →
      e - A - H₂ ≤ evalScore D z (collapse χ U)) :
    ∀ U : Finset I, Set.InjOn χ U →
      |evalScore D z (collapse χ U) - (e-A)| ≤
        8 * (1+(t:ℝ))^3 * ((t:ℝ)^3 * (A+H₂+H₃+(D.card:ℝ)*J)) := by
  intro U hu
  let dom (S : Finset I) := S.image (collapse χ U)
  let term (S B : Finset I) := mult (collapse χ (B ∩ U)) S * z S
  let H := (t:ℝ)^3 * (A+H₂+H₃+(D.card:ℝ)*J)
  have ha : 0 ≤ A := zero_le_one.trans hA
  have hh : 0 ≤ H := by unfold H; positivity
  have hloc (S : Finset I) (_h : S ∈ D) (B : Finset I) :
      term S B = term S (B ∩ dom S) :=
    congrArg (· * z S) (col_local hu B S)
  have htiny (B : Finset I) (hB : B.card ≤ 3) :
      |(∑ S ∈ D, term S B) - (e-A)| ≤ H := by
    have hbu : Set.InjOn χ ((B ∩ U : Finset I) : Set I) :=
      hu.mono (fun _ h => (mem_inter.mp h).2)
    exact small_marks D z t ht e A J H₂ H₃ hA hJ h₂ h₃ hfloor htotal hsmall hbu
      (card_le_card inter_subset_left |>.trans hB)
  have he := score_extrapolate D dom term (fun S hs =>
    card_image_le.trans (hdeg S hs)) hloc (e-A) H hh htiny
  simp only [term,univ_inter] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ hh)
  have hcard : (Fintype.card I:ℝ) ≤ t := by exact_mod_cast ht
  gcongr

end R3.Pressure

end

/-! A copy of one role with one chosen slot and one chosen future.
Projection from the original and the replicated pattern to the same
coordinates transfers the estimate for failure of a profile. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure.Ins
open Params PacketAttach

variable {q n a : ℕ} {L : Finset (Role q n)} {r : Role q n}
  {i₀ : Fin a} {u y : Pos q n a} {V : Type}

def leavesOf (r : Role q n) (a : ℕ) := univ.image (slot (a:=a) r)

def one (r : Role q n) (i₀ : Fin a) := insert (slot r i₀) (leavesOf r a)ᶜ

def keep (L : Finset (Role q n)) (r : Role q n) (i₀ : Fin a) (y : Pos q n a) :=
  insert y (one r i₀ ∩ old a L)

lemma slot_inj (r : Role q n) : Function.Injective (slot (a:=a) r) := by
  intro i j h
  simpa [slot] using h

lemma slot_in (r : Role q n) (j : Fin a) : slot r j ∈ leavesOf r a :=
  mem_image_of_mem _ (mem_univ _)

lemma leaf_old (hr : r ∈ L) : leavesOf r a ⊆ old a L := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact (mem_old_inl L _).mpr hr

lemma not_leaf (hr : r ∈ L) (hy : y ∈ future a L) : y ∉ leavesOf r a :=
  fun h => (mem_sdiff.mp hy).2 (leaf_old hr h)

lemma future_one (hr : r ∈ L) (hy : y ∈ future a L) : y ∈ one r i₀ :=
  mem_insert_of_mem (mem_compl.mpr (not_leaf hr hy))

lemma slot_unique {j : Fin a} (h : slot r j ∈ one r i₀) : j = i₀ :=
  slot_inj r ((mem_insert.mp h).resolve_right (fun h' => (mem_compl.mp h') (slot_in ..)))

lemma slot_old (hr : r ∈ L) (j : Fin a) : slot r j ∈ old a L :=
  leaf_old hr (slot_in ..)

lemma map_future (hy : y ∈ future a L) : insertMap L r i₀ y = fstY q n a := by
  simp [insertMap,relabel,hy]

lemma map_old (hu : u ∈ old a L) (hx : u ∉ leavesOf r a) : insertMap L r i₀ u = u := by
  have h : u ∉ future a L := fun h' => (mem_sdiff.mp h').2 hu
  cases u with
  | inl x =>
    rcases x with ⟨s,j⟩
    have hs : s ≠ r := by
      rintro rfl
      exact hx (slot_in ..)
    simp [insertMap,relabel,h,copy,hs]
  | inr l => exact False.elim (h (mem_future_inr ..))

lemma map_fixed (hr : r ∈ L) (hu : u ∈ old a L) (hx : u ∈ one r i₀) :
    insertMap L r i₀ u = u := by
  rcases mem_insert.mp hx with rfl|h
  · exact on_slot hr _
  · exact map_old hu (mem_compl.mp h)

lemma map_eq_slot (hr : r ∈ L) (hx : u ∈ one r i₀) :
    insertMap L r i₀ u = slot r i₀ ↔ u = slot r i₀ := by
  by_cases hu : u ∈ future a L
  · have h : u ≠ slot r i₀ := fun e => (mem_sdiff.mp hu).2 (e ▸ slot_old hr i₀)
    simp [map_future hu,fstY,slot]; exact h
  have ho : u ∈ old a L := by
    by_contra hn
    exact hu (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
  rw [map_fixed hr ho hx]

lemma keep_one (hr : r ∈ L) (hy : y ∈ future a L) : keep L r i₀ y ⊆ one r i₀ :=
  Finset.insert_subset (future_one hr hy) inter_subset_left

lemma keep_inj (hr : r ∈ L) (hy : y ∈ future a L) :
    Set.InjOn (insertMap L r i₀) (keep L r i₀ y) := by
  have hn : fstY q n a ∉ old a L := (mem_sdiff.mp (fstY_mem a L)).2
  intro u hu v hv he
  rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with hv|hv
  · exact hv.symm
  · obtain ⟨hx,ho⟩ := mem_inter.mp hv
    rw [map_future hy,map_fixed hr ho hx] at he
    exact False.elim (hn (he.symm ▸ ho))
  · obtain ⟨hx,ho⟩ := mem_inter.mp hu
    rw [map_fixed hr ho hx,map_future (hv.symm ▸ hy)] at he
    exact False.elim (hn (he ▸ ho))
  · obtain ⟨hx,ho⟩ := mem_inter.mp hu
    obtain ⟨hx',ho'⟩ := mem_inter.mp hv
    rwa [map_fixed hr ho hx,map_fixed hr ho' hx'] at he

lemma carrier (hr : r ∈ L) :
    univ.image (insertMap L r i₀) =
      insert (fstY q n a) (one r i₀ ∩ old a L) := by
  ext u
  constructor
  · intro hu
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    by_cases hf : x ∈ future a L
    · rw [map_future hf]
      exact mem_insert_self ..
    by_cases hx : x ∈ leavesOf r a
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      rw [on_slot hr]
      exact mem_insert_of_mem (mem_inter.mpr ⟨mem_insert_self ..,slot_old hr i₀⟩)
    have ho : x ∈ old a L := by
      by_contra hn
      exact hf (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
    rw [map_old ho hx]
    exact mem_insert_of_mem (mem_inter.mpr
      ⟨mem_insert_of_mem (mem_compl.mpr hx),ho⟩)
  · intro hu
    rcases mem_insert.mp hu with rfl|hu
    · exact mem_image.mpr ⟨_,mem_univ _,map_future (fstY_mem ..)⟩
    obtain ⟨hx,ho⟩ := mem_inter.mp hu
    exact mem_image.mpr ⟨u,mem_univ _,map_fixed hr ho hx⟩

lemma keep_image (hr : r ∈ L) (hy : y ∈ future a L) :
    (keep L r i₀ y).image (insertMap L r i₀) = univ.image (insertMap L r i₀) := by
  rw [keep,image_insert,map_future hy,carrier hr]
  congr 1
  have he : (one r i₀ ∩ old a L).image (insertMap L r i₀) =
      (one r i₀ ∩ old a L).image id := by
    apply image_congr
    intro i hi
    exact map_fixed hr (mem_inter.mp hi).2 (mem_inter.mp hi).1
  rw [he,image_id]

lemma oldAt_self (x : Pos q n a → V) :
    oldAt r i₀ i₀ y x = Function.update x (fstY q n a) (x y) := by
  ext i
  by_cases hi : i = slot r i₀
  · subst i
    simp [oldAt,slot,fstY]
  · simp [oldAt,show i ≠ Sum.inl (r,i₀) from hi]

lemma oldAt_agree (hr : r ∈ L) {x x' : Pos q n a → V}
    (hx : ∀ j ∈ keep L r i₀ y, x j = x' j) (u : Pos q n a)
    (hu : u ∈ univ.image (insertMap L r i₀)) :
    oldAt r i₀ i₀ y x u = oldAt r i₀ i₀ y x' u := by
  rw [oldAt_self,oldAt_self]
  rw [carrier hr] at hu
  rcases mem_insert.mp hu with rfl|hu
  · simpa using hx y (mem_insert_self ..)
  · have hne : u ≠ fstY q n a :=
      fun e => (mem_sdiff.mp (fstY_mem a L)).2 (e ▸ (mem_inter.mp hu).2)
    rw [Function.update_of_ne hne, Function.update_of_ne hne]
    exact hx u (mem_insert_of_mem hu)

lemma oldAt_lift (hr : r ∈ L) (hy : y ∈ future a L) (x : Pos q n a → V)
    (u : Pos q n a) (hu : u ∈ univ.image (insertMap L r i₀)) :
    oldAt r i₀ i₀ y (x ∘ insertMap L r i₀) u = x u := by
  rw [oldAt_self]
  rw [carrier hr] at hu
  rcases mem_insert.mp hu with rfl|hu
  · simp [map_future hy]
  · obtain ⟨hx,ho⟩ := mem_inter.mp hu
    have hne : u ≠ fstY q n a := fun e => (mem_sdiff.mp (fstY_mem a L)).2 (e ▸ ho)
    rw [Function.update_of_ne hne,Function.comp_apply,map_fixed hr ho hx]


section
variable {I : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
  {p : ℕ} {ν : I → Prob V} {K F : Fac I V} {E T : Finset (Finset I)}

omit [Fintype I] in
lemma trim_twice {S U : Finset I} (h : S ⊆ U) (E : Finset (Finset I)) :
    trim S (trim U E) = trim S E := by
  ext e
  simp only [trim,mem_filter]
  exact ⟨fun h' => ⟨h'.1.1,h'.2⟩,fun h' => ⟨⟨h'.1,h'.2.trans h⟩,h'.2⟩⟩

lemma move_test (hp : Scale p) (hP : ProductEstimate p)
    (h : Family p ν K F E T) {m : I → I} {S O D : Finset I}
    (hD : D ⊆ S) (hm : Set.InjOn m D) (hO : D.image m ⊆ O)
    {M M₀ : (I → V) → ℝ} (hM : Mask M) (hM₀ : Mask M₀)
    (hd : Depends D M) (hd₀ : Depends (D.image m) M₀) (he : ∀ x, M (x ∘ m) = M₀ x)
    {r : ℝ} (hb : masked ν K F (trim O E) (trim O T) M₀ ≤ r) :
    masked (ν ∘ m) (relabelFac m K) (relabelFac m F)
      (trim S (Copies.retained m E)) (trim S (Copies.retained m T)) M ≤ r + 10*ρ p := by
  have h₁ := ((h.retain m h.size).trimmed S).project hp hP hd hM
  have h₂ := (h.trimmed O).recover hp hP hd₀ hM₀
  rw [trim_twice hD,trim_twice hD,replay h hm hd he] at h₁
  rw [trim_twice hO,trim_twice hO] at h₂
  linarith only [h₁,h₂,hb]

end

def pattern (L : Finset (Role q n)) (r : Role q n) (i₀ : Fin a)
    (E : Finset (Finset (Pos q n a))) : Finset (Finset (Pos q n a)) :=
  trim (one r i₀) (Copies.retained (insertMap L r i₀) E)

variable [Fintype V] [Nonempty V] {p k : ℕ} {A : OptProblem (Pos q n a) V}

def pass (p k : ℕ) (Z : OptResult A) (L : Finset (Role q n)) (r : Role q n) (i₀ : Fin a)
    (x : Pos q n a → V) : Prop :=
  profile Z (energy p k) (floorCost p) 1 (spread p 1) (insertMap L r i₀) x

def fail (p k : ℕ) (Z : OptResult A) (L : Finset (Role q n)) (r : Role q n) (i₀ : Fin a)
    (y : Pos q n a) (x : Pos q n a → V) : ℝ :=
  if pass p k Z L r i₀ (oldAt r i₀ i₀ y x) then 0 else 1

lemma fail_bound (hp : Scale p) (hP : ProductEstimate p)
    {Z : OptResult A} (hz : Family p Z.ν Z.K (Z.F (energy p k)) A.edges A.faces)
    (hr : r ∈ L) (hA : A.future = future a L) (hgood : GoodMass p k Z L {r} 1)
    (i₀ : Fin a) (hy : y ∈ A.future) :
    let m := insertMap L r i₀
    masked (Z.ν ∘ m) (relabelFac m Z.K) (relabelFac m (Z.F (energy p k)))
      (pattern L r i₀ A.edges) (pattern L r i₀ A.faces) (fail p k Z L r i₀ y)
      ≤ 2 * tol p + 10 * ρ p := by
  let m := insertMap L r i₀
  let O := insert (fstY q n a) A.old
  let M₀ := fun x => if pass p k Z L r i₀ x then (0:ℝ) else 1
  have hfull : masked Z.ν Z.K (Z.F (energy p k))
      (trim O A.edges) (trim O A.faces) M₀ ≤ 2*tol p := by
    obtain ⟨h₁,h₂⟩ := old_trim A (fstY q n a)
    unfold O
    rw [h₁,h₂]
    refine le_trans ?_ (rep_mass Z L {r} 1 hgood (fun _ => i₀))
    apply Prob.avg_mono
    intro x
    unfold M₀ pass insertMap oneProduct density kg
    split <;> simp_all only [mul_zero,mul_one,le_refl]
  have hdep : Depends (univ.image m) (pass p k Z L r i₀) := profile_depends Z _ _ _ _ m
  have hmask : Mask (fail p k Z L r i₀ y) := by
    intro x
    unfold fail
    split <;> norm_num
  have hmask₀ : Mask M₀ := by intro x; unfold M₀; split <;> norm_num
  have hy' : y ∈ future a L := hA ▸ hy
  have hO : (keep L r i₀ y).image m ⊆ O := by
    unfold m O
    rw [keep_image hr hy', carrier hr]
    have he : A.old = old a L := by rw [OptProblem.old,hA,future,Finset.sdiff_sdiff_eq_self (subset_univ _)]
    rw [he]
    exact Finset.insert_subset_insert _ inter_subset_right
  refine move_test hp hP hz (keep_one hr hy') (keep_inj hr hy') hO hmask hmask₀ ?_ ?_ ?_ hfull
  · intro x x' hx
    unfold fail
    simp only [hdep _ _ (oldAt_agree hr hx)]
  · unfold m at hdep
    rw [keep_image hr hy']
    intro x x' hx
    unfold M₀
    simp only [hdep _ _ hx]
  · intro x
    unfold fail M₀
    simp only [hdep _ _ (oldAt_lift hr hy' x)]


lemma shifted_tests {I : Type} [Fintype I] [DecidableEq I]
    {ν : I → Prob V} {K F : Fac I V} {E T : Finset (Finset I)} {S : Finset I}
    {i : I} (h : Family p ν K F E T) (m : I → I)
    (hi : ∀ x ∈ S, m x = i ↔ x = i) {ξ : Prob V}
    (hξ : Tests p (Function.update ν i ξ) K F E T) :
    Tests p (Function.update (ν ∘ m) i ξ) (relabelFac m K) (relabelFac m F)
      (trim S (Copies.retained m E)) (trim S (Copies.retained m T)) := by
  have htest := retain_tests h hξ m
  have heq (x : I) (hx : x ∈ S) :
      (Function.update ν i ξ ∘ m) x = Function.update (ν ∘ m) i ξ x := by
    by_cases ha : x=i
    · have := (hi x hx).mpr ha
      rw [Function.comp_apply,this,ha, Function.update_self,Function.update_self]
    have hb : m x ≠ i := mt (hi x hx).mp ha
    simp [hb,ha]
  constructor
  · intro e he
    obtain ⟨h₁,h₂⟩ := mem_filter.mp he
    exact ku_same (fun j hj => heq j (h₂ hj)) (relabel_depends _ _ _) (htest.ku _ h₁)
  · intro e he
    obtain ⟨h₁,h₂⟩ := mem_filter.mp he
    exact fu_same (fun j hj => heq j (h₂ hj)) (fun _ _ => relabel_depends _ _ _)
      (relabel_depends _ _ _) (htest.fu _ h₁)

omit [Nonempty V] in
lemma tag_scope (hr : r ∈ L) (hA : A.future = future a L) (hy : y ∈ A.future)
    (i₀ : Fin a) :
    y ≠ slot r i₀ ∧ {slot r i₀,y} ∈ pattern L r i₀ A.edges := by
  have hy' : y ∈ future a L := hA ▸ hy
  have hne : y ≠ slot r i₀ := fun e => not_leaf hr hy' (e ▸ slot_in ..)
  refine ⟨hne,mem_filter.mpr ⟨Copies.retained_iff.mpr ⟨?_,?_⟩,?_⟩⟩
  · rw [image_insert,image_singleton,on_slot hr,map_future hy']
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by simp [slot,fstY]⟩,?_⟩
    have hs : ({slot r i₀,fstY q n a} : Finset _) ∩ A.future ⊆ {fstY q n a} := by
      rw [hA]
      intro i hi
      obtain ⟨hm,hf⟩ := mem_inter.mp hi
      rcases mem_insert.mp hm with rfl|h
      · exact False.elim (not_leaf hr hf (slot_in ..))
      exact h
    exact (card_le_card hs).trans (card_singleton _).le
  · refine (keep_inj (i₀:=i₀) hr hy').mono ?_
    intro j hj
    rcases mem_insert.mp hj with rfl|h
    · exact mem_insert_of_mem (mem_inter.mpr ⟨mem_insert_self ..,slot_old hr _⟩)
    rw [mem_singleton.mp h]
    exact mem_insert_self ..
  · exact Finset.insert_subset (mem_insert_self ..) (singleton_subset_iff.mpr (future_one hr hy'))

lemma tag_price (hr : r ∈ L) (hA : A.future = future a L) (hy : y ∈ A.future)
    (Z : OptResult A) (i₀ : Fin a) (B : V → V → V → ℝ) :
    response ((Z.ν ∘ insertMap L r i₀) y)
      (pairAt (relabelFac (insertMap L r i₀) Z.K) (slot r i₀) y) B =
    response (Z.ν (fstY q n a)) (pairAt Z.K (slot r i₀) (fstY q n a)) B := by
  have hy' : y ∈ future a L := hA ▸ hy
  have hi := (Copies.retained_iff.mp (mem_filter.mp (tag_scope hr hA hy i₀).2).1).2
  rw [Function.comp_apply,map_future hy']
  congr 1
  funext x w
  unfold pairAt
  let x' := fun l => if l=slot r i₀ then x else w
  have he : ∀ j ∈ ({slot r i₀,y}:Finset _), x' (insertMap L r i₀ j) = x' j := by
    intro j hj
    rcases mem_insert.mp hj with rfl|h
    · rw [on_slot hr]
    rw [mem_singleton.mp h,map_future hy']
    have hn := (tag_scope hr hA hy i₀).1
    simp [x',hn,show fstY q n a ≠ slot r i₀ by simp [slot,fstY]]
  rw [relabel_eq (K_dep Z _) hi x' x' he,image_insert,image_singleton,on_slot hr,map_future hy']

end R3.Pressure.Ins

end

/-! Multiplying a role while imposing a test on every choice of one
representative. All measures live on a fixed ambient space. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure
open Promotion

variable {I V : Type} [Fintype I] [DecidableEq I] [Nonempty V]

def sectionsThrough (m : I → I) (S : Finset I) (r : I → I) : Prop :=
  ∀ i ∈ univ.image m, r i ∈ S ∧ m (r i) = i

def allTests (m : I → I) (S : Finset I) (D : (I → V) → Prop) (x : I → V) : Prop :=
  ∀ r, sectionsThrough m S r → D (x ∘ r)

def tested (m : I → I) (S : Finset I) (E T : Finset (Finset I)) (K F : Fac I V)
    (D : (I → V) → Prop) (x : I → V) : ℝ :=
  if allTests m S D x then view m S E T K F x else 0

omit [Nonempty V] in
theorem allTests_depends (m : I → I) (S : Finset I) (D : (I → V) → Prop)
    (hd : Depends (univ.image m) D) : Depends S (allTests m S D) := by
  intro x y h
  apply propext
  have hh (r : I → I) (hr : sectionsThrough m S r) : D (x ∘ r) = D (y ∘ r) :=
    hd _ _ fun i hi => h (r i) (hr i hi).1
  exact ⟨fun h r hr => (hh r hr).mp (h r hr),fun h r hr => (hh r hr).mpr (h r hr)⟩

theorem tested_depends (m : I → I) (S : Finset I) (E T : Finset (Finset I)) (K F : Fac I V)
    (D : (I → V) → Prop) (hd : Depends (univ.image m) D) :
    Depends S (tested m S E T K F D) := by
  intro x y h
  simp only [tested,allTests_depends m S D hd x y h,view_dep m S E T K F x y h]

variable {m : I → I} {S J : Finset I} {c : I}

omit [Nonempty V] in
private theorem test_iff (d : (I → V) → Prop) (x : I → V)
    (hj : J.Nonempty) (h : ∀ j ∈ J, m j = c) :
    allTests m (S ∪ J) d x ↔ ∀ j ∈ J, allTests m (insert j S) d x := by
  constructor
  · intro hg j hJ r hr
    apply hg r
    intro i hi
    obtain ⟨hs,he⟩ := hr i hi
    exact ⟨(Finset.insert_subset (mem_union_right S hJ) subset_union_left) hs,he⟩
  · intro hg r hr
    obtain ⟨j,hJ⟩ := hj
    obtain ⟨a,ha,himp⟩ : ∃ a ∈ J, r c ∈ J → r c = a := by
      by_cases ht : r c ∈ J
      · exact ⟨r c, ht, fun _ => rfl⟩
      · exact ⟨j,hJ,fun h => (ht h).elim⟩
    apply hg a ha r
    intro i hi
    obtain ⟨hs,he⟩ := hr i hi
    refine ⟨?_,he⟩
    rcases mem_union.mp hs with hs|hs
    · exact mem_insert_of_mem hs
    · have hci : i = c := he.symm.trans (h (r i) hs)
      exact mem_insert.mpr (Or.inl (by subst i;exact himp hs))

private def twig (m : I → I) (S : Finset I) (E : Finset (Finset I)) (i : I) :=
  (slots m (insert i S) E).filter fun e => i ∈ e

omit [Nonempty V] in
private theorem twig_disjoint (m : I → I) (S : Finset I) (E : Finset (Finset I))
    {U : Finset I} {i : I} (hi : i ∉ U) :
    Disjoint (slots m U E) (twig m S E i) := by
  rw [Finset.disjoint_left]
  intro e he hh
  exact hi ((slot_iff.mp he).2.2 (mem_filter.mp hh).2)

omit [Nonempty V] in
private theorem twig_union (E : Finset (Finset I)) {i : I}
    (hi : i ∉ J) (h : ∀ j ∈ J, m j = m i) :
    slots m (S ∪ insert i J) E = slots m (S ∪ J) E ∪ twig m S E i := by
  ext e
  constructor
  · intro he
    obtain ⟨hE,hinj,hs⟩ := slot_iff.mp he
    by_cases hm : i ∈ e
    · apply mem_union_right
      refine mem_filter.mpr ⟨slot_iff.mpr ⟨hE,hinj,?_⟩,hm⟩
      intro j hj
      rcases mem_union.mp (hs hj) with hj'|hj'
      · exact mem_insert_of_mem hj'
      rcases mem_insert.mp hj' with hji|hJ
      · exact mem_insert.mpr (Or.inl hji)
      exact (hi ((hinj hj hm (h j hJ)) ▸ hJ)).elim
    apply mem_union_left
    refine slot_iff.mpr ⟨hE,hinj,?_⟩
    intro j hj
    rcases mem_union.mp (hs hj) with hj'|hj'
    · exact mem_union_left _ hj'
    rcases mem_insert.mp hj' with hji|hJ
    · exact (hm (hji ▸ hj)).elim
    exact mem_union_right _ hJ
  · intro he
    rcases mem_union.mp he with h'|h'
    · exact slots_mono m (union_subset_union (Subset.refl _) (subset_insert _ _)) E h'
    · exact slots_mono m (Finset.insert_subset (mem_union_right _ (mem_insert_self ..))
        subset_union_left) E (mem_filter.mp h').1

private theorem twig_prod (K : Fac I V) (E : Finset (Finset I)) (x : I → V)
    (hdis : Disjoint S J) (h : ∀ j ∈ J, m j = c) :
    mulF (relabelFac m K) (slots m (S ∪ J) E) x =
     mulF (relabelFac m K) (slots m S E) x *
       ∏ j ∈ J, mulF (relabelFac m K) (twig m S E j) x := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    obtain ⟨his,hdis⟩ := disjoint_insert_right.mp hdis
    have ha := h i (mem_insert_self ..)
    have hb (j) (hj : j ∈ J) := h j (mem_insert_of_mem hj)
    have he : i ∉ S ∪ J := by simp [hi,his]
    rw [twig_union E hi (fun j hj => (hb j hj).trans ha.symm)]
    unfold mulF
    rw [prod_union (twig_disjoint m S E he),prod_insert hi]
    unfold mulF at ih
    rw [ih hdis hb]
    ring

private def branch (m : I → I) (S : Finset I) (E T : Finset (Finset I))
    (K F : Fac I V) (D : (I → V) → Prop) (j : I) (x : I → V) : ℝ :=
  if allTests m (insert j S) D x then
    mulF (relabelFac m K) (twig m S E j) x * mulF (relabelFac m F) (twig m S T j) x
  else 0

private theorem product_test (D : (I → V) → Prop) (E T : Finset (Finset I))
    (K F : Fac I V) (x : I → V) (hdis : Disjoint S J) (hj : J.Nonempty)
    (h : ∀ j ∈ J, m j = c) :
    tested m (S ∪ J) E T K F D x =
      view m S E T K F x * ∏ j ∈ J, branch m S E T K F D j x := by
  by_cases h0 : allTests m (S ∪ J) D x
  · have hh := (test_iff D x hj h).mp h0
    rw [tested,ite_eq_left h0]
    have he (j) (hJ : j ∈ J) : branch m S E T K F D j x =
        mulF (relabelFac m K) (twig m S E j) x * mulF (relabelFac m F) (twig m S T j) x :=
      ite_eq_left (hh j hJ)
    rw [prod_congr rfl he,prod_mul_distrib,view,view,twig_prod K E x hdis h,
      twig_prod F T x hdis h]
    ring
  · have hout := mt (test_iff D x hj h).mpr h0
    push Not at hout
    obtain ⟨j,hj,hh⟩ := hout
    have hzero : branch m S E T K F D j x = 0 := ite_eq_right hh
    rw [prod_eq_zero hj hzero,mul_zero,tested,ite_eq_right h0]

omit [Nonempty V] in
private theorem test_reindex {u : I → I} (hu : Function.Involutive u) (hm : m ∘ u = m)
    (D : (I → V) → Prop) (x : I → V) :
    allTests m (S.image u) D x ↔ allTests m S D (x ∘ u) := by
  constructor
  · intro ht r hr
    apply ht (u ∘ r)
    intro i hi
    have h := hr i hi
    exact ⟨mem_image_of_mem u h.1,(congrFun hm (r i)).trans h.2⟩
  · intro ht r hr
    have he : x ∘ r = (x ∘ u) ∘ (u ∘ r) :=
      funext fun j => congrArg x (hu (r j)).symm
    rw [he]
    apply ht (u ∘ r)
    intro i hi
    obtain ⟨h0,h1⟩ := hr i hi
    refine ⟨?_,(congrFun hm (r i)).trans h1⟩
    obtain ⟨j,hj,he'⟩ := mem_image.mp h0
    change u (r i) ∈ S
    rwa [← he',hu j]

private theorem tested_swap {E T : Finset (Finset I)} {K F : Fac I V} {L H : ℝ}
    (hK : BoundedFac K E L) (hF : BoundedFac F T H)
    (D : (I → V) → Prop) (x : I → V) {i j : I}
    (hi : i ∉ S) (hj : j ∉ S) (hij : m i = m j) :
    tested m (insert j S) E T K F D x =
    tested m (insert i S) E T K F D (x ∘ Equiv.swap i j) := by
  let u := Equiv.swap i j
  have hm : m ∘ u = m := by
    funext a
    by_cases ha : a = i
    · subst a;simpa [u] using hij.symm
    by_cases hb : a = j
    · subst a;simpa [u] using hij
    simp [u,Equiv.swap_apply_of_ne_of_ne ha hb]
  have hs : S.image u = S := by
    have hc : S.image u = S.image id := by
      apply Finset.image_congr
      intro a ha
      change Equiv.swap i j a = a
      exact Equiv.swap_apply_of_ne_of_ne (fun e => hi (e ▸ ha)) (fun e => hj (e ▸ ha))
    exact hc.trans image_id
  have hu : Function.Involutive u := Equiv.swap_apply_self _ _
  have hu' := u.injective.injOn (s := (insert i S : Finset I))
  have h0 : (insert i S).image u = insert j S := by rw [image_insert,hs];simp [u]
  unfold tested view
  rw [← h0,test_reindex hu hm,slot_factors m hu' E K (fun _ h => (hK _ h).1),
      slot_factors m hu' T F (fun _ h => (hF _ h).1),hm]

private def quotient (m : I → I) (S : Finset I) (E T : Finset (Finset I))
    (K F : Fac I V) (D : (I → V) → Prop) (i : I) (x : I → V) (a : V) : ℝ :=
  tested m (insert i S) E T K F D (Function.update x i a) / view m S E T K F x

private theorem quotient_dep {E T : Finset (Finset I)} {K F : Fac I V}
    {D : (I → V) → Prop} (hd : Depends (univ.image m) D) (i : I) (v : V) :
    Depends S (fun x => quotient m S E T K F D i x v) := by
  intro x y h
  dsimp only [quotient]
  rw [view_dep m S E T K F x y h]
  apply congrArg (· / _)
  refine tested_depends _ _ _ _ _ _ _ hd _ _ ?_
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · simp
  by_cases hi : j = i
  · simp [hi]
  simp [hi,h j hj]

private theorem sampled {E T : Finset (Finset I)} {K F : Fac I V} {L H : ℝ}
    (hK : BoundedFac K E L) (hF : BoundedFac F T H)
    (D : (I → V) → Prop) (hd : Depends (univ.image m) D)
    (x : I → V) {i j : I} (hi : i ∉ S) (hj : j ∉ S) (hij : m i = m j) :
    tested m (insert j S) E T K F D x =
    tested m (insert i S) E T K F D (Function.update x i (x j)) := by
  rw [tested_swap hK hF D x hi hj hij]
  apply tested_depends _ _ _ _ _ _ _ hd
  intro l hl
  rcases mem_insert.mp hl with rfl|hl
  · simp
  have hi' : l ≠ i := fun h => hi (h ▸ hl)
  have hj' : l ≠ j := fun h => hj (h ▸ hl)
  simp [Equiv.swap_apply_of_ne_of_ne hi' hj',hi']

private theorem test_expand {E T : Finset (Finset I)} {K F : Fac I V} {L H : ℝ}
    (hK : BoundedFac K E L) (hF : BoundedFac F T H)
    (D : (I → V) → Prop) (hd : Depends (univ.image m) D) (x : I → V)
    (hi : c ∉ S) (hdis : Disjoint S J) (hj : J.Nonempty) (h : ∀ j ∈ J, m j = m c) :
    tested m (S ∪ J) E T K F D x =
      view m S E T K F x * ∏ j ∈ J, quotient m S E T K F D c x (x j) := by
  rw [product_test D E T K F x hdis hj h]
  by_cases hg : view m S E T K F x = 0
  · rw [hg,zero_mul,zero_mul]
  congr 1
  refine prod_congr rfl ?_
  intro j hJ
  have hj' : j ∉ S := fun h' => disjoint_left.mp hdis h' hJ
  unfold quotient
  rw [← sampled hK hF D hd x hi hj' (h j hJ).symm]
  have he := product_test D E T K F x
    (show Disjoint S {j} by simp [hj']) (singleton_nonempty j)
    (show ∀ a ∈ ({j} : Finset I), m a = m j by simp)
  rw [union_singleton,prod_singleton] at he
  rw [he,mul_div_cancel_left₀ _ hg]



variable [Fintype V]

def chargedMass (ν : I → Prob V) (m : I → I) (S : Finset I)
    (E T : Finset (Finset I)) (K F : Fac I V) (D : (I → V) → Prop) : ℝ :=
  (Prob.pi (ν ∘ m)).avg (tested m S E T K F D)

omit [Nonempty V] in
private theorem splice_product (ν : I → Prob V) (J S : Finset I)
    (c : I) (hdis : Disjoint S J) (h : ∀ j ∈ J, m j = m c)
    (g : (I → V) → ℝ) (hg : Depends S g)
    (q : (I → V) → V → ℝ) (hq : ∀ v, Depends S (fun x => q x v)) :
    (Prob.pi (ν ∘ m)).avg (fun x => g x * ∏ j ∈ J, q x (x j)) =
    (Prob.pi (ν ∘ m)).avg (fun x => g x * ((ν (m c)).avg (q x))^J.card) := by
  rw [← Prob.avg_pi_splice (ν ∘ m) S (fun x => g x * ∏ j ∈ J, q x (x j))]
  apply congrArg (Prob.pi (ν ∘ m)).avg
  funext x
  have hsp (y : I → V) : ∀ i ∈ S, splice S x y i = x i := by
    intro i hi
    simp [splice,hi]
  have h1 (y : I → V) (j : I) (hj : j ∈ J) : splice S x y j = y j := by
    simp [splice,show j ∉ S from fun a => disjoint_left.mp hdis a hj]
  calc
    _ = (Prob.pi (ν ∘ m)).avg (fun y => g x * ∏ j ∈ J, q x (y j)) := by
      apply congrArg (Prob.pi (ν ∘ m)).avg
      funext y
      rw [hg _ _ (hsp y)]
      apply congrArg (g x * ·)
      refine prod_congr rfl ?_
      intro j hj
      rw [h1 y j hj]
      exact hq (y j) _ _ (hsp y)
    _ = _ := by
      rw [Prob.avg_const_mul,Prob.avg_pi_prod _ J (fun _ => q x)]
      congr 1
      rw [← Finset.prod_const]
      exact prod_congr rfl fun j hj => by simp only [Function.comp_apply,h j hj]

theorem multiply_one (ν : I → Prob V) (D : (I → V) → Prop)
    (hd : Depends (univ.image m) D) {E T : Finset (Finset I)}
    {K F : Fac I V} {L H : ℝ} (hK : BoundedFac K E L) (hF : BoundedFac F T H)
    (hc : c ∉ S) (hdis : Disjoint S J) (hj : J.Nonempty) (h : ∀ j ∈ J, m j = m c)
    (hmass : (Prob.pi (ν ∘ m)).avg (view m S E T K F) ≤ 2)
    {r : ℝ} (hr : 0 ≤ r) (hmin : r ≤ chargedMass ν m (insert c S) E T K F D) :
    2*(r/2)^J.card ≤ chargedMass ν m (S ∪ J) E T K F D := by
  let g := view m S E T K F
  let q := quotient m S E T K F D c
  have hg : Depends S g := view_dep m S E T K F
  have hg0 : ∀ x, 0 ≤ g x := view_nn m S hK hF
  have hq (x : I → V) (a : V) : 0 ≤ q x a := by
    apply div_nonneg _ (hg0 x)
    unfold tested
    split
    · exact view_nn _ _ hK hF _
    · exact le_rfl
  have hqd : ∀ v, Depends S (fun x => q x v) := quotient_dep hd c
  have eq (U : Finset I) (hu : Disjoint S U) (hu' : U.Nonempty) (he : ∀ j ∈ U, m j = m c) :
      chargedMass ν m (S ∪ U) E T K F D =
        (Prob.pi (ν ∘ m)).avg (fun x => g x * ((ν (m c)).avg (q x))^U.card) := by
    rw [← splice_product ν U S c hu he g hg q hqd]
    exact congrArg (Prob.pi (ν ∘ m)).avg (funext fun x => test_expand hK hF D hd x hc hu hu' he)
  rw [eq J hdis hj h]
  have hsingle := eq {c} (by simp [hc]) (singleton_nonempty c) (by simp)
  simp only [union_singleton,card_singleton,pow_one] at hsingle
  exact copy_power (Prob.pi (ν ∘ m)) g (fun x => (ν (m c)).avg (q x)) hg0
    (fun x => (ν (m c)).avg_nonneg (hq x)) hmass _ hj.card_pos hr (hmin.trans_eq hsingle)

def sites (m : I → I) (A : Finset I) :=
  univ.image m ∪ (univ.filter fun i => m i ∈ A)

omit [Nonempty V] [Fintype V] in
private theorem grow_sites (hm : ∀ i, m (m i) = m i) (A : Finset I) (i : I)
    (hi : i ∈ univ.image m) (ha : i ∉ A) :
    i ∈ sites m A ∧ Disjoint ((sites m A).erase i) (Copies.fiber m i) ∧
    sites m (insert i A) = (sites m A).erase i ∪ Copies.fiber m i := by
  have hi' : m i = i := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact hm j
  have he : i ∈ sites m A := mem_union_left _ hi
  refine ⟨he,?_,?_⟩
  · apply disjoint_left.mpr
    intro j hj hJ
    obtain ⟨hne,hS⟩ := mem_erase.mp hj
    have hmi := Copies.fiber_iff.mp hJ
    rcases mem_union.mp hS with hr|hr
    · obtain ⟨k,_,rfl⟩ := mem_image.mp hr
      exact hne ((hm k).symm.trans hmi)
    · exact ha (hmi ▸ (mem_filter.mp hr).2)
  · ext j
    by_cases h : j = i
    · subst j; simp [sites,Copies.fiber_iff,hi',hi]
    simp only [sites,mem_union,mem_filter,mem_insert,mem_univ,true_and,mem_erase,
      Copies.fiber_iff]
    tauto

theorem repeat_labels (ν : I → Prob V) (D : (I → V) → Prop)
    (hd : Depends (univ.image m) D) {E T : Finset (Finset I)}
    {K F : Fac I V} {L H : ℝ} (hK : BoundedFac K E L) (hF : BoundedFac F T H)
    (hm : ∀ i, m (m i) = m i)
    (hmass : ∀ S, (Prob.pi (ν ∘ m)).avg (view m S E T K F) ≤ 2)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 2)
    (hmin : r ≤ chargedMass ν m (univ.image m) E T K F D)
    (A : Finset I) (hA : A ⊆ univ.image m) (t : ℕ) (ht : Fintype.card I ≤ t) :
    2*(r/2)^(t^A.card:ℕ) ≤ chargedMass ν m (sites m A) E T K F D := by
  induction A using Finset.induction_on with
  | empty => simpa [sites,show (2:ℝ)*(r/2)=r by ring] using hmin
  | @insert i A hi ih =>
    have hA' := insert_subset_iff.mp hA
    obtain ⟨h₁,h₂,h₃⟩ := grow_sites hm A i hA'.1 hi
    have h4 : m i = i := by
      obtain ⟨j,_,hij⟩ := mem_image.mp hA'.1
      rw [← hij,hm j]
    have h5 : (Copies.fiber m i).Nonempty := ⟨i,Copies.fiber_iff.mpr h4⟩
    have h6 : ∀ j ∈ Copies.fiber m i, m j = m i :=
      fun _ hj => (Copies.fiber_iff.mp hj).trans h4.symm
    have hq : 2*(r/2)^(t^A.card:ℕ) ≤
        chargedMass ν m (insert i ((sites m A).erase i)) E T K F D := by
      rw [insert_erase h₁]
      exact ih hA'.2
    have h7 := multiply_one ν D hd hK hF (notMem_erase i _) h₂ h5 h6
      (hmass _) (by positivity) hq
    rw [h₃,card_insert_of_notMem hi,pow_succ]
    apply le_trans _ h7
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),← pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) (by linarith)
       (Nat.mul_le_mul_left _ ((card_le_univ _).trans ht))) (by norm_num)

omit [Nonempty V] [Fintype V] in
private theorem test_initial (hm : ∀ i, m (m i) = m i) (D : (I → V) → Prop)
    (hd : Depends (univ.image m) D) (x : I → V) :
    allTests m (univ.image m) D x ↔ D x := by
  constructor
  · intro h
    refine h id fun i hi => ⟨hi,?_⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact hm j
  · intro h r hr
    apply (hd x (x ∘ r) ?_).mp h
    intro i hi
    obtain ⟨hj,hi'⟩ := hr i hi
    obtain ⟨j,_,hj'⟩ := mem_image.mp hj
    have ht : i = r i := hi'.symm.trans ((congrArg m hj').symm.trans ((hm j).trans hj'))
    exact congrArg x ht

theorem initial_mass (ν : I → Prob V) (D : (I → V) → Prop)
    (hd : Depends (univ.image m) D) {E T : Finset (Finset I)}
    {K F : Fac I V} {L H : ℝ} (hK : BoundedFac K E L) (hF : BoundedFac F T H)
    (hm : ∀ i, m (m i) = m i) :
    chargedMass ν m (univ.image m) E T K F D =
      (Prob.pi ν).avg (fun x => if D x then view id (univ.image m) E T K F x else 0) := by
  let S := univ.image m
  have hf (i) (hi : i ∈ S) : m i = i := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact hm j
  have ht : S.image m = S := (image_congr (g:=id) hf).trans image_id
  have hi : Set.InjOn m (S : Set I) := fun i hi j hj he =>
    (hf i hi).symm.trans (he.trans (hf j hj))
  rw [chargedMass,avg_comp_injOn ν hi (tested_depends m S E T K F D hd)]
  apply congrArg (Prob.pi ν).avg
  funext x
  have hh := hd (x ∘ m) x (fun i hi => congrArg x (hf i hi))
  rw [tested,test_initial hm D hd,hh]
  congr 1
  have hview : view id (S.image m) E T K F x = view m S E T K F (x ∘ m) := by
    unfold view
    rw [slot_factors id hi E K (fun e he => (hK e he).1) x,
      slot_factors id hi T F (fun e he => (hF e he).1) x]
    rfl
  rw [ht] at hview
  exact hview.symm

end R3.Pressure

end

/-! A failed lower comparison and the common set of high-quality profiles. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure
open Params

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] {A : OptProblem I V}

def debit (A₀ : ℝ) (U : Finset I) : ℝ := if U = ∅ then 1 else A₀

def BadLow (p k : ℕ) (Z : OptResult A) (A₀ : ℝ) (χ : I → I) (U : Finset I)
    (x : I → V) : Prop :=
  let m := collapse χ U
  certified Z (energy p k) (floorCost p) m x ∧
    reps Z (energy p k) m x < Z.E - debit A₀ U - (t p:ℝ)^5

def EveryProfile (p k : ℕ) (Z : OptResult A) (A₀ : ℝ)
    (χ : I → I) (x : I → V) : Prop :=
  ∀ U : Finset I, Set.InjOn χ U →
    profile Z (energy p k) (floorCost p) A₀ (spread p A₀) (collapse χ U) x

def LowBound (p k : ℕ) (Z : OptResult A) (A₀ : ℝ) (χ : I → I) : Prop :=
  ∀ U : Finset I, U.card ≤ 3 → Set.InjOn χ U →
    (Prob.pi Z.ν).avg (fun x => if BadLow p k Z A₀ χ U x then product Z (energy p k) x else 0)
      ≤ (sc p 10)⁻¹

def ConcentrationAt (p : ℕ) : Prop :=
  ∀ {I V : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype V] [Nonempty V]
    {A : OptProblem I V} (Z : OptResult A) {k : ℕ},
    1 ≤ k → k ≤ p → Post p k Z → OptEstimates p k Z →
    ∀ (A₀ : ℝ) (χ : I → I), 1 ≤ A₀ → LowBound p k Z A₀ χ →
      (Prob.pi Z.ν).avg (fun x => if EveryProfile p k Z A₀ χ x then 0 else
        product Z (energy p k) x) ≤ tol p

end R3.Pressure

end

/-! Constructing the common screen before the leaf laws are chosen.
The error is measured in a projection to a single representative slot. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure.Ins
open Params PacketAttach

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
  {p k : ℕ} {ν : I → Prob V} {K F : Fac I V} {E T : Finset (Finset I)}

lemma fresh_coordinate (ν : I → Prob V) (i : I) (f : (I → V) → ℝ) :
    (Prob.pi ν).avg (fun x => (ν i).avg (fun v => f (Function.update x i v))) =
      (Prob.pi ν).avg f := by
  refine Eq.trans ?_ (Prob.avg_pi_splice ν {i}ᶜ f)
  congr 1
  funext x
  rw [← Prob.avg_pi_apply ν i]
  congr 1
  funext y
  congr 1
  funext j
  by_cases h : j=i <;> simp [splice,h]

omit [Fintype I] [Fintype V] in
lemma rest_update {L : ℝ} (hk : BoundedFac K E L)
    (i : I) (x : I → V) (v : V) :
    mulF K (rest i E) (Function.update x i v) = mulF K (rest i E) x := by
  apply prod_congr rfl
  intro e he
  obtain ⟨h₁,h₂⟩ := mem_filter.mp he
  exact (hk e h₁).1 _ _ fun j hj =>
    Function.update_of_ne (show j ≠ i from fun eq => h₂ (eq ▸ hj)) _ _

omit [Fintype I] [Fintype V] in
lemma split_coord {L D : ℝ} (hk : BoundedFac K E L) (hf : BoundedFac F T D)
    (i : I) (x : I → V) (v : V) :
    density K F E T (Function.update x i v) =
    base K F E T i x * arm K F E T i x v := by
  unfold density base arm
  rw [← rest_update hk i x v,← rest_update hf i x v]
  unfold mulF rest arms
  rw [mul_mul_mul_comm,prod_filter_not_mul_prod_filter,prod_filter_not_mul_prod_filter]

def degree (ν : I → Prob V) (K F : Fac I V) (E T : Finset (Finset I))
    (i : I) (G : (I → V) → ℝ) (v : V) : ℝ :=
  (Prob.pi ν).avg (fun z => base K F E T i z *
    (arm K F E T i z v * G (Function.update z i v)))

lemma degree_mean (h : Family p ν K F E T) (i : I) (G : (I → V) → ℝ) (M : V → ℝ) :
    (ν i).avg (fun v => M v * degree ν K F E T i G v) =
    masked ν K F E T (fun x => G x * M (x i)) := by
  unfold degree masked
  simp only [← Prob.avg_const_mul]
  rw [Prob.avg_comm (ν i) (Prob.pi ν), ← fresh_coordinate ν i
    (fun x => density K F E T x * (G x * M (x i)))]
  congr 1
  funext x
  congr 1
  funext v
  rw [split_coord h.capK h.capF,Function.update_self]
  ring

omit [Fintype I] [Fintype V] in
lemma no_small {i : I} (h : ∀ e ∈ E, 2 ≤ e.card) :
    trim {i} E = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨hm,hs⟩ := mem_filter.mp he
  have h1 := card_le_card hs
  rw [card_singleton] at h1
  have := h e hm
  omega

variable [Nonempty V]

lemma recover_vertex (hp : Scale p) (hP : ProductEstimate p) (h : Family p ν K F E T)
    (i : I) {M : V → ℝ} (hM : Mask M) :
    (ν i).avg M ≤ masked ν K F E T (fun x => M (x i)) + 6*ρ p := by
  have hm : Mask (fun x : I → V => M (x i)) := fun x => hM _
  have hd : Depends {i} (fun x : I → V => M (x i)) :=
    fun x y hxy => congrArg M (hxy i (mem_singleton_self _))
  have hr := h.recover hp hP hd hm
  rw [no_small (fun e he => (h.simple.1 e he).ge),
    no_small (fun f hf => by rw [(h.simple.2 f hf).1]; norm_num)] at hr
  simp only [masked,density,mulF,prod_empty,one_mul,Prob.avg_pi_apply] at hr
  exact hr

lemma loss_screen (hp : Scale p) (hP : ProductEstimate p)
    (h : Family p ν K F E T) (i : I) {G : (I → V) → ℝ} (hG : Mask G)
    {cost : ℝ} (hcost : masked ν K F E T (fun x => 1-G x) ≤ cost) :
    small p * (ν i).mass (fun v => degree ν K F E T i G v < 1-small p) ≤
      cost + 6*ρ p := by
  let D v := degree ν K F E T i G v
  let M v : ℝ := if D v < 1-small p then 1 else 0
  have hM : Mask M := by intro v; unfold M; split <;> norm_num
  have hcr := recover_vertex hp hP h i hM
  have hsplit : masked ν K F E T (fun x => M (x i)) ≤
      masked ν K F E T (fun x => G x * M (x i)) +
      masked ν K F E T (fun x => 1-G x) := by
    unfold masked
    rw [← Prob.avg_add]
    apply Prob.avg_mono
    intro x
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by nlinarith [(hM (x i)).2,(hG x).2]) (h.nn x)
  have hmask : (ν i).avg (fun v => M v * degree ν K F E T i G v) ≤
      (ν i).avg M * (1-small p) := by
    rw [← Prob.avg_mul]
    apply Prob.avg_mono
    intro v
    by_cases hv : D v < 1 - small p
    · simpa [M,hv] using hv.le
    simp [M,hv]
  rw [degree_mean h] at hmask
  have hmass : (ν i).mass (fun v => degree ν K F E T i G v < 1-small p) = (ν i).avg M := by
    unfold Prob.mass
    congr 1
  rw [hmass]
  linarith only [hmask,hcost,hcr,hsplit]


structure Size (p : ℕ) : Prop extends Scale p where
  money : (t p:ℝ)*(2*tol p+10*ρ p)+6*ρ p+delta p*PacketAttach.small p ≤ leafTol p*PacketAttach.small p
  shift : ∀ k, alphaOne p k * (rCost p k + 2) ≤ 1/vbase p^2
  face : ∀ k ≤ p, faceCap p k ≤ sc p 9
  expn : ∀ k ≤ p, ∀ a : ℕ, a ≤ t p →
    dCost p k + (a:ℝ)^2*cap p ≤ errorExp p

private lemma left_easy {x y r d b : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y)
    (hr : r ≤ y) (hd : d ≤ r) (hb : b ≤ 1) (hd' : 0 ≤ d) :
    x*(2*y+10*r)+6*r+d*b ≤ 20*x*y := by
  nlinarith only [hr.trans (le_mul_of_one_le_left hy hx), hd,
    mul_le_of_le_one_right hd' hb,mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ x),
    mul_nonneg (by linarith : 0 ≤ x) hy]

private lemma left_bound {x r d b : ℝ} (hx : 20*1000^14 ≤ x)
    (hr : r ≤ 1/x^100) (hd : d ≤ r) (hb' : b ≤ 1) (hd' : 0 ≤ d) :
    x*(2*(1/x^100)+10*r)+6*r+d*b ≤ 1/(1000*x)^14 := by
  have hx' : 1 ≤ x := by linarith only [hx]
  have hp : 0 < x := by linarith only [hx']
  have hs : 20*1000^14*x^15 ≤ x^100 := calc
    _ ≤ x*x^15 := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = x^16 := by ring
    _ ≤ x^100 := pow_le_pow_right₀ hx' (by decide)
  have hw : 20*x*(1/x^100) ≤ 1/(1000*x)^14 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hs]
  exact (left_easy hx' (by positivity) hr hd hb' hd').trans hw

private lemma shift_ineq (hp : 1 ≤ p) (k : ℕ) :
    alphaOne p k * (rCost p k + 2) ≤ 1/vbase p^2 := by
  have hr := r_one p k
  have hv : 2 ≤ vbase p := sc_two hp _
  have h2 : 3 ≤ vbase p ^ 28 := by
    exact le_trans (by norm_num : (3:ℝ) ≤ 2^28)
      (pow_le_pow_left₀ (by norm_num) hv _)
  have h3 : rCost p k + 2 ≤ rCost p k * vbase p^28 :=
    (show rCost p k + 2 ≤ rCost p k * 3 by linarith).trans
      (mul_le_mul_of_nonneg_left h2 (by linarith))
  unfold alphaOne
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, show (30:ℕ) = 28+2 by decide,pow_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)

theorem sizes : ∀ᶠ p : ℕ in atTop, Size p := by
  filter_upwards [scale_ok, sc_large (i:=3) (by decide) (20*1000^14),
    sc_absorb (by decide : 3 < 20) 1 100, sc_absorb (by decide : 6 < 9) 44 11,
    sc_absorb (by decide : 400 < 450) 2 3] with p hp ht ht' hface hex
  rw [←t_cast] at ht ht'
  rw [one_mul] at ht'
  have ht₁ : 1 ≤ (t p:ℝ) := by linarith only [ht]
  have hr : ρ p ≤ tol p := by
    unfold ρ tol
    rw [one_div]
    exact (inv_le_inv₀ (sc_pos p 20) (by positivity)).mpr ht'
  have hd : delta p ≤ ρ p :=
    (inv_le_inv₀ (sc_pos p 40) (sc_pos p 20)).mpr (sc_mono hp.pos (by decide))
  refine ⟨hp,?_,shift_ineq hp.pos,?_,?_⟩
  · have hs : small p ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    have ht₀ : 0 ≤ delta p := inv_nonneg.mpr (sc_pos p 40).le
    have hm := left_bound ht hr hd hs ht₀
    rw [show (14:ℕ) = 6+8 by decide,pow_add] at hm
    simpa only [leafTol,small,one_div,tol,mul_inv] using hm
  · intro k hk
    have hs := sc_one p 6
    have hu : energy p k ≤ (sc p 6)^11 := by
      unfold energy
      rw [show (11:ℕ)=10+1 by decide,pow_succ (sc p 6) 10]
      exact mul_le_mul (pow_le_pow_left₀ (sc_pos p 4).le (sc_mono hp.pos (by decide : 4 ≤ 6)) 10)
        (d_upper hp.pos hk) (d_pos _ _).le (by positivity)
    unfold faceCap
    linarith only [hu,hface,one_le_pow₀ (n:=11) hs]
  · intro k hk a ha
    have hd' := (d_upper hp.pos hk).trans (sc_mono hp.pos (by decide : 6 ≤ 400))
    have ha' : (a:ℝ) ≤ sc p 400 := (Nat.cast_le.mpr ha).trans
      (sc_mono hp.pos (by decide : 3 ≤ 400))
    have hx := sc_one p 400
    have hpow : sc p 400 ≤ sc p 400 ^ 3 := le_self_pow₀ hx (by decide)
    unfold cap errorExp
    have ht₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha' 2) (sc_pos p 400).le
    linarith only [hex,hd',hpow,ht₃]


lemma rest_trim (i : I) (E : Finset (Finset I)) :
    rest i E = trim ({i}ᶜ) E := by
  ext e
  simp only [rest,trim,mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · exact fun h j hj => mem_compl.mpr (fun he => h (mem_singleton.mp he ▸ hj))
  · exact fun h hi => mem_compl.mp (h hi) (mem_singleton_self _)

lemma center_close (hp : Scale p) (hP : ProductEstimate p) (h : Family p ν K F E T)
    (i : I) : |(Prob.pi ν).avg (base K F E T i) - 1| ≤ small p := by
  have h0 := ((h.trimmed {i}ᶜ).close hp hP).trans hp.ρ_small
  rw [← rest_trim,← rest_trim] at h0
  exact h0

omit [Nonempty V] in
private lemma joint_loss (μ : Prob V) (Y : V → Prop) (D : V → ℝ)
    (hY : 1-delta p ≤ μ.mass Y) (hp : Size p)
    (hd : small p * μ.mass (fun v => D v < 1-small p) ≤
      (t p:ℝ)*(2*tol p + 10*ρ p) + 6*ρ p) :
    μ.mass (fun v => ¬(Y v ∧ 1-small p ≤ D v)) ≤ leafTol p := by
  let B v := D v < 1-small p
  have hu : μ.mass (fun v => ¬ (Y v ∧ 1-small p ≤ D v)) ≤
      1-μ.mass Y+μ.mass B := by
    conv_rhs => lhs; lhs; rw [← μ.avg_one]
    unfold Prob.mass
    rw [← Prob.avg_sub,← Prob.avg_add]
    apply μ.avg_mono
    intro v
    by_cases hy : Y v
    · by_cases ha : 1-small p ≤ D v
      · simp [hy,ha,B,not_lt.mpr ha]
      · simp [hy,ha,B,lt_of_not_ge ha]
    · by_cases h : B v <;> simp [hy,h]
  have hs : 0 < small p := by
    have : 0 < (t p:ℝ) := sc_pos p 3
    unfold small
    positivity
  refine hu.trans ?_
  apply le_of_mul_le_mul_left _ hs
  change small p * μ.mass B ≤ _ at hd
  linarith only [hd, hp.money,mul_le_mul_of_nonneg_left hY hs.le]

section
variable {q n a : ℕ} {L : Finset (Role q n)} {r : Role q n}
  {A : OptProblem (Pos q n a) V}

def allMask {X : Type} (J : Finset X) (P : X → Prop) : ℝ :=
  if ∀ j ∈ J, P j then 1 else 0

def check (p k : ℕ) (Z : OptResult A) (L : Finset (Role q n))
    (r : Role q n) (i₀ : Fin a) (z : Pos q n a → V) : ℝ :=
  allMask A.future (fun y => pass p k Z L r i₀ (oldAt r i₀ i₀ y z))

def ticket (p k : ℕ) (Z : OptResult A) (L : Finset (Role q n)) (r : Role q n)
    (i₀ : Fin a) (_j : Fin a) (z : Pos q n a → V) (v : V) :=
  check p k Z L r i₀ (Function.update z (slot r i₀) v)

omit [Nonempty V] in
lemma check_bd (Z : OptResult A) (L : Finset (Role q n))
    (r : Role q n) (i₀ : Fin a) : Mask (check p k Z L r i₀) := by
  intro z
  unfold check allMask
  split <;> norm_num

private lemma missing {X : Type} (J : Finset X) (P : X → Prop) :
    1-allMask J P ≤ ∑ j ∈ J, if P j then (0:ℝ) else 1 := by
  unfold allMask
  have ht (j : X) (_ : j ∈ J) : (0:ℝ) ≤ if P j then (0:ℝ) else 1 := by split <;> norm_num
  split
  · rw [sub_self]
    exact sum_nonneg ht
  · rename_i hn
    push Not at hn
    obtain ⟨y,hy,hn⟩ := hn
    refine le_trans ?_ (single_le_sum ht hy)
    simp [hn]

private lemma loss_total {X Y : Type} [Fintype X] (μ : Prob X)
    (G : X → ℝ) (J : Finset Y) (test : Y → X → ℝ) (g : X → ℝ)
    (target : ℝ) (n₀ : ℕ)
    (hG : ∀ x, 0 ≤ G x) (hc : J.card ≤ n₀)
    (hn : 0 ≤ target)
    (hpt : ∀ x, g x ≤ ∑ y ∈ J, test y x)
    (h : ∀ y ∈ J, μ.avg (fun x => G x * test y x) ≤ target) :
    μ.avg (fun x => G x * g x) ≤ (n₀:ℝ) * target := by
  calc
    _ ≤ μ.avg (fun x => G x * ∑ y ∈ J, test y x) :=
      μ.avg_mono fun x => mul_le_mul_of_nonneg_left (hpt x) (hG x)
    _ = ∑ y ∈ J, μ.avg (fun x => G x * test y x) := by
      simp only [Finset.mul_sum]
      exact μ.avg_sum J (fun y x => G x * test y x)
    _ ≤ ∑ _y ∈ J, target := sum_le_sum h
    _ ≤ (n₀:ℝ) * target := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hn

private lemma cost_nn (p : ℕ) : 0 ≤ 2*tol p + 10*ρ p := by
  unfold tol
  exact add_nonneg
    (mul_nonneg (by norm_num) (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _)))
    (mul_nonneg (by norm_num) (ρ_pos p).le)

omit [Nonempty V] in
private lemma test_data (p k : ℕ) (Z : OptResult A) (L : Finset (Role q n)) (r : Role q n)
    (i₀ : Fin a) (x : Pos q n a → V) :
    1 - check p k Z L r i₀ x ≤ ∑ y ∈ A.future, fail p k Z L r i₀ y x := by
  exact missing A.future (fun y => pass p k Z L r i₀ (oldAt r i₀ i₀ y x))

lemma reject_sum (hp : Scale p) (hP : ProductEstimate p)
    {Z : OptResult A} (hz : Family p Z.ν Z.K (Z.F (energy p k)) A.edges A.faces)
    (hr : r ∈ L) (hA : A.future = future a L) (hgood : GoodMass p k Z L {r} 1)
    (i₀ : Fin a) :
    let m := insertMap L r i₀
    masked (Z.ν ∘ m) (relabelFac m Z.K) (relabelFac m (Z.F (energy p k)))
      (pattern L r i₀ A.edges) (pattern L r i₀ A.faces)
      (fun x => 1-check p k Z L r i₀ x) ≤ (t p:ℝ) * (2*tol p+10*ρ p) := by
  let m := insertMap L r i₀
  let M := Prob.pi (Z.ν ∘ m)
  let f := density (relabelFac m Z.K) (relabelFac m (Z.F (energy p k)))
    (pattern L r i₀ A.edges) (pattern L r i₀ A.faces)
  have hNN : ∀ x, 0 ≤ f x := ((hz.retain m hz.size).trimmed (one r i₀)).nn
  exact loss_total M f A.future (fail p k Z L r i₀) (fun x => 1-check p k Z L r i₀ x)
    _ (t p) hNN ((card_le_univ A.future).trans hz.size) (cost_nn p)
    (test_data p k Z L r i₀) (fun _ hy => fail_bound hp hP hz hr hA hgood i₀ hy)

def leafDensity (p k : ℕ) (Z : OptResult A) (L : Finset (Role q n)) (r : Role q n)
    (i₀ : Fin a) : V → ℝ :=
  let m := insertMap L r i₀
  degree (Z.ν ∘ m) (relabelFac m Z.K) (relabelFac m (Z.F (energy p k)))
    (pattern L r i₀ A.edges) (pattern L r i₀ A.faces) (slot r i₀) (check p k Z L r i₀)

lemma screen (hp : Size p) (hP : ProductEstimate p)
    {Z : OptResult A} (hz : Family p Z.ν Z.K (Z.F (energy p k)) A.edges A.faces)
    (ho : OptEstimates p k Z) (hr : r ∈ L)
    (hA : A.future = future a L) (hgood : GoodMass p k Z L {r} 1)
    (i₀ : Fin a) (hrate : A.α (slot r i₀) = alphaOne p k) :
    ∃ S : V → Prop, (Z.ν (slot r i₀)).mass (fun x => ¬ S x) ≤ leafTol p ∧
      (∀ v, S v → 1-small p ≤ leafDensity p k Z L r i₀ v) ∧
      ∀ ξ : Prob V, ξ.dom (rCost p k+2) (Z.ν (slot r i₀)) →
        (∀ v, 0 < ξ.w v → S v) →
        OptTests p k Z (Function.update Z.ν (slot r i₀) ξ) := by
  let m := insertMap L r i₀
  have hnn : 0 ≤ rCost p k+2 := by linarith [r_pos p k]
  obtain ⟨Y,hY,hopt⟩ := ho.shifted (slot r i₀) (rCost p k+2) hnn (by rw [hrate]; exact hp.shift k)
  let D := leafDensity p k Z L r i₀
  have hc := reject_sum hp.toScale hP hz hr hA hgood i₀
  have hw := loss_screen hp.toScale hP ((hz.retain m hz.size).trimmed (one r i₀))
    (slot r i₀) (check_bd Z L r i₀) hc
  change small p * (Z.ν (insertMap L r i₀ (slot r i₀))).mass
    (fun v => D v < 1-small p) ≤ _ at hw
  rw [on_slot hr] at hw
  exact ⟨fun v => Y v ∧ 1-small p ≤ D v, joint_loss _ _ _ hY hp hw,
    (fun _ hv => hv.2), fun ξ hξ hv => hopt ξ hξ (fun v hh => (hv v hh).1)⟩
end

end R3.Pressure.Ins

end

/-! Translating arbitrary sparse sets of labels to the role and future
representatives that the comparison problem can use. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure

variable {q n a : ℕ} {L S R : Finset (Role q n)}
  {rep : Role q n → Fin a} {sel : Option (Pos q n a)}

theorem old_relabel {i : Role q n} (hi : i ∈ L) (x : Fin a) (S : Finset (Role q n))
    (rep : Role q n → Fin a) (sel : Option (Pos q n a)) :
    relabel L S rep sel (.inl (i,x)) = .inl (i,if i ∈ S then rep i else x) := by
  by_cases h : i ∈ S <;> simp [relabel,copy,hi,h]

theorem future_relabel (L S : Finset (Role q n)) (rep : Role q n → Fin a)
    (sel : Option (Pos q n a)) {i : Pos q n a} (hi : i ∈ future a L) :
    relabel L S rep sel i = sel.getD i := by
  simp [relabel,hi]

theorem retained_future (S : Finset (Role q n)) (rep : Role q n → Fin a)
    (hf : ∀ y ∈ sel, y ∈ future a L) (i : Pos q n a) :
    relabel L S rep sel i ∈ future a L ↔ i ∈ future a L := by
  by_cases hi : i ∈ future a L
  · rw [future_relabel L S rep sel hi]
    cases sel with
    | none => simp
    | some y => simp [hf y (by simp),hi]
  rcases i with ⟨r,x⟩|y
  · have hr := not_not.mp (mt (mem_future_inl L (r,x)).mpr hi)
    rw [old_relabel hr]
    simp
  · exact (hi (mem_future_inr ..)).elim

theorem relabel_comp (L R : Finset (Role q n)) (x y : Role q n → Fin a) (i : Pos q n a) :
    relabel L R x (some (fstY q n a)) (relabel L R y (some (fstY q n a)) i) =
      relabel L R x (some (fstY q n a)) i := by
  by_cases hi : i ∈ future a L
  · rw [future_relabel L R y _ hi,future_relabel L R x _ hi]
    exact future_relabel L R x _ (fstY_mem a L)
  rcases i with ⟨r,j⟩|j
  · have hr := not_not.mp (mt (mem_future_inl L (r,j)).mpr hi)
    rw [old_relabel hr,old_relabel hr,old_relabel hr]
    split <;> rfl
  · exact (hi (mem_future_inr ..)).elim

def roles (L R : Finset (Role q n)) (i₀ : Fin a) :=
  relabel L R (fun _ => i₀) (some (fstY q n a))

theorem represent_all (L R : Finset (Role q n)) (i₀ : Fin a) (rep : Role q n → Fin a) :
    ∃ U : Finset (Pos q n a), Set.InjOn (roles L R i₀) U ∧
      collapse (roles L R i₀) U = relabel L R rep (some (fstY q n a)) := by
  let m := relabel L R rep (some (fstY q n a))
  let χ := roles L R i₀
  let U := univ.image m
  have hfix (i : Pos q n a) (hi : i ∈ U) : m (χ i) = i := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact (relabel_comp L R rep (fun _ => i₀) (m j)).trans (relabel_comp L R rep rep j)
  have hinj : Set.InjOn χ U := by
    intro i hi j hj he
    exact (hfix i hi).symm.trans ((congrArg m he).trans (hfix j hj))
  refine ⟨U,hinj,?_⟩
  funext i
  exact collapse_eq_of_mark hinj (mem_image_of_mem m (mem_univ i))
    (relabel_comp L R (fun _ => i₀) rep i)

theorem role_fut (L R : Finset (Role q n)) (i₀ : Fin a) (x : Pos q n a) :
    roles L R i₀ x = fstY q n a ↔ x ∈ future a L := by
  constructor
  · intro h
    apply (retained_future R (fun _ => i₀) (sel:=some (fstY q n a))
      (by simp) x).mp
    change roles L R i₀ x ∈ _
    rw [h]
    simp
  exact fun h => future_relabel L R _ _ h

theorem role_old (R : Finset (Role q n)) (i₀ : Fin a)
    {r : Role q n} (hr : r ∈ L) (x : Fin a) (y : Pos q n a)
    (h : roles L R i₀ y = roles L R i₀ (.inl (r,x))) :
    ∃ j : Fin a, y = .inl (r,j) ∧ (r ∉ R → j = x) := by
  have ht : y ∉ future a L := by
    intro hy
    have hu := ((role_fut L R i₀ _).mp (h.symm.trans ((role_fut L R i₀ y).mpr hy)))
    simp [hr] at hu
  rcases y with ⟨s,j⟩|j
  · have hs := not_not.mp (mt (mem_future_inl L (s,j)).mpr ht)
    unfold roles at h
    rw [old_relabel hr,old_relabel hs] at h
    simp only [Sum.inl.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,he⟩ := h
    exact ⟨j,rfl,fun hj => by simpa [hj] using he⟩
  · exact (ht (mem_future_inr ..)).elim

theorem represent_small {U : Finset (Pos q n a)} {i₀ : Fin a}
    (hu : Set.InjOn (roles L R i₀) U) :
    ∃ (S : Finset (Role q n)) (rep : Role q n → Fin a) (sel : Option (Pos q n a)),
      S ⊆ R ∧ S.card ≤ U.card ∧ (∀ y ∈ sel, y ∈ future a L) ∧
      (U = ∅ → S = ∅ ∧ sel = none) ∧
      collapse (roles L R i₀) U = relabel L S rep sel := by
  let S := R.filter fun r => ∃ j : Fin a, Sum.inl (r,j) ∈ U
  let rep := fun r : Role q n =>
    if h : ∃ j : Fin a, Sum.inl (r,j) ∈ U then h.choose else i₀
  let sel := if h : ∃ y ∈ U, y ∈ future a L then some h.choose else none
  have hrep (r) (hr : r ∈ S) : Sum.inl (r, rep r) ∈ U := by
    have h0 := (mem_filter.mp hr).2
    unfold rep
    rw [dite_eq_left h0]
    exact h0.choose_spec
  refine ⟨S,rep,sel,filter_subset _ _,card_le_card_of_injOn
    (fun r => Sum.inl (r,rep r)) hrep (fun _ _ _ _ h => (Prod.mk.inj (Sum.inl.inj h)).1),?_,?_,?_⟩
  · unfold sel
    split
    next h =>
      intro y hy
      have : y = h.choose := (show h.choose = y by simpa using hy).symm
      exact this.symm ▸ h.choose_spec.2
    simp
  · intro he
    simp [S,sel,he]
  funext z
  by_cases hz : z ∈ future a L
  · rw [future_relabel L S rep sel hz]
    unfold sel
    split
    next h =>
      obtain ⟨hu',hf⟩ := h.choose_spec
      exact collapse_eq_of_mark hu hu' (((role_fut L R i₀ _).mpr hf).trans
        ((role_fut L R i₀ _).mpr hz).symm)
    next h =>
      rcases collapse_mem_or (roles L R i₀) U z with ⟨hm,hc⟩|hc
      · exact (h ⟨_,hm,(role_fut L R i₀ _).mp (hc.trans ((role_fut L R i₀ _).mpr hz))⟩).elim
      exact hc
  rcases z with ⟨r,j⟩|j
  · have hr := not_not.mp (mt (mem_future_inl L (r,j)).mpr hz)
    rw [old_relabel hr]
    split
    next hs =>
      refine collapse_eq_of_mark hu (hrep _ hs) ?_
      simp only [roles,old_relabel hr,ite_eq_left (mem_filter.mp hs).1]
    next hs =>
      rcases collapse_mem_or (roles L R i₀) U (Sum.inl (r,j)) with ⟨hm,hc⟩|hc
      · obtain ⟨k,he,hk⟩ := role_old R i₀ hr j _ hc
        have hr' : r ∉ R := fun h => hs (mem_filter.mpr ⟨h,k,he ▸ hm⟩)
        exact he.trans (by rw [hk hr'])
      exact hc
  · exact (hz (mem_future_inr ..)).elim

end R3.Pressure

end

/-! Projection estimates for local scores. Only the additive cost of a
sparse low event will be charged to the density of the copied trial. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure
open Params Promotion
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
  {A : OptProblem I V} {p k : ℕ}

def loss (p : ℕ) := (sc p 20)⁻¹

private theorem coeff_ineq (y z : ℝ) (hy : 0 < y) (hz : 0 < z) (h : 5*z ≤ y) :
    5*y⁻¹ ≤ 1/z := by
  rw [← div_eq_mul_inv, div_le_div_iff₀ hy hz, one_mul]
  exact h

private theorem loss_ineq (x y : ℝ) (n : ℕ) (hx : 1000 ≤ x) (hy : 0 < y)
    (h : x^(n+1) ≤ y) : 5*y⁻¹ ≤ 1/(x^n) := by
  have hx0 : 0 < x := by linarith
  have ht := pow_pos hx0 n
  have hs : 5*x^n ≤ y := calc
    _ ≤ x * x^n := mul_le_mul_of_nonneg_right (by linarith) ht.le
    _ = x^(n+1) := by rw [pow_succ,mul_comm]
    _ ≤ _ := h
  exact coeff_ineq y (x^n) hy ht hs

theorem loss_tol (hp : 1000 ≤ p) : 5 * loss p ≤ tol p := by
  have ht := t_high hp
  rw [t_cast] at ht
  rw [loss,tol,t_cast]
  exact loss_ineq (sc p 3) (sc p 20) 100 ht (sc_pos ..) (sc_pow_le (by omega) (by decide) (by omega))

theorem proj_drop (hp : 1000 ≤ p) (hs : ScoreScale p k) : Drop p (loss p) (loss p) := by
  have h := drop_ready hp
  have hc : err p ≤ loss p := by
    rw [err,Real.exp_neg,loss]
    apply (inv_le_inv₀ (Real.exp_pos _) (sc_pos ..)).mpr
    apply (Real.log_le_iff_le_exp (sc_pos ..)).mp
    exact hs.log_le.trans (by
      have ht := pow_le_pow_right₀ (show (1:ℝ) ≤ t p from sc_one p 3) (by decide : 2 ≤ 3)
      unfold priceA
      linarith)
  obtain ⟨b,hb,he,h₁,h₂⟩ := h.middle
  refine ⟨(inv_nonneg.mpr (sc_pos ..).le),(inv_nonneg.mpr (sc_pos ..).le),
    h.scale,h.lam,h.lam',h.capK,h.capF,⟨b,hb,he.trans hc,h₁,h₂⟩,?_⟩
  intro n hn
  apply weak_power n (sc_pos ..) (inv_le_one_of_one_le₀ (sc_one ..))
  rw [← one_div,div_le_div_iff₀ (sc_pos p 40) (sc_pos p 20),one_mul]
  have hm := sc_mono (by omega : 1 ≤ p) (by decide : 4 ≤ 20)
  calc
    _ ≤ 2*((sc p 20)^2+(sc p 20)^3)*sc p 20 := by
      have hnn := (sc_pos p 4).le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hn.trans (add_le_add (pow_le_pow_left₀ hnn hm 2) (pow_le_pow_left₀ hnn hm 3)))
        (by norm_num)) (sc_pos ..).le
    _ ≤ (sc p 20)^5 := by
      have h₂ := pow_le_pow_right₀ (sc_one p 20) (show 2 ≤ 3 by decide)
      have h₃ := mul_le_mul_of_nonneg_right (show 4 ≤ sc p 20 by
        linarith [base_large hp (show 1 ≤ 20 by decide)]) (pow_pos (sc_pos p 20) 4).le
      linarith only [h₃,mul_le_mul_of_nonneg_right h₂ (sc_pos p 20).le]
    _ ≤ _ := sc_pow_le (by omega) (by decide) (by omega)

theorem small_loss (hp : 1000 ≤ p) : loss p ≤ 1/2 := by
  rw [loss,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (sc_two (by omega) _)

theorem gap_loss (hp : 1000 ≤ p) : 2 * loss p ≤ (sc p 10)⁻¹ := by
  rw [loss,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (sc_pos ..) (sc_pos ..),one_mul]
  calc
    _ ≤ (sc p 10) * sc p 10 :=
      mul_le_mul_of_nonneg_right (sc_two (by omega) _) (sc_pos ..).le
    _ ≤ _ := by rw [← sq];exact sc_pow_le (by omega) (by decide) (by omega)

theorem post_scaled {Z : OptResult A} (hp : 1000 ≤ p) (h : Post p k Z) :
    OptScaled p k Z := by
  refine ⟨h.sz,h.be,h.gap,h.eta,h.ref,h.penalty.le,?_,?_,h.old,h.arm,h.cost⟩
  · intro i
    refine le_trans ?_ (h.rates i).1
    unfold alphaTwo alphaOne
    apply one_div_le_one_div_of_le (mul_pos (r_pos ..) (pow_pos (sc_pos ..) _))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (sc_one _ _) (by decide : 30 ≤ 50))
      (r_pos ..).le
  · intro i
    refine le_trans (h.rates i).2 ?_
    unfold alphaZero alphaPacket
    exact div_le_div_of_nonneg_right (by linarith [t_high hp]) (pow_pos (sc_pos ..) _).le

theorem local_size {Z : OptResult A} (hp : 1000 ≤ p) (h : Post p k Z) (S : Finset I) :
    (S.card:ℝ) ≤ sc p 4 := by
  have ht : Fintype.card I < t p := h.sz ▸ Z.good.size
  refine (Nat.cast_le.mpr ((card_le_univ S).trans ht.le)).trans ?_
  exact sc_mono (by omega) (by decide : 3 ≤ 4)

variable [Nonempty V]

theorem full_view (Z : OptResult A) (D : ℝ) :
    view id univ A.edges A.faces Z.K (Z.F D) = product Z D := by
  funext x
  rw [view_id _ (fun e _ => K_dep Z e) (fun f _ => F_dep Z D f)]
  simp [product]

theorem top_view (Z : OptResult A) (D : ℝ) {y : I} (_hy : y ∈ A.future) :
    view id (insert y A.old) A.edges A.faces Z.K (Z.F D) = oneProduct Z D y := by
  have ht (S : Finset I) (hs : S ⊆ insert y A.old) : A.allowed S := by
    have hsub : S ∩ A.future ⊆ {y} := by
      intro i hi
      obtain ⟨h1,h2⟩ := mem_inter.mp hi
      rcases mem_insert.mp (hs h1) with h|h
      · exact mem_singleton.mpr h
      · exact ((mem_sdiff.mp h).2 h2).elim
    exact (card_le_card hsub).trans_eq (card_singleton y)
  have hs (d : ℕ) :
      (((univ : Finset I).powersetCard d).filter A.allowed).filter
        (· ⊆ insert y A.old) = (insert y A.old).powersetCard d := by
    ext S
    simp only [mem_filter,mem_powersetCard,subset_univ,true_and]
    exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h => ⟨⟨h.2,ht S h.1⟩,h.1⟩⟩
  funext x
  rw [view_id _ (fun e _ => K_dep Z e) (fun f _ => F_dep Z D f)]
  unfold OptProblem.edges OptProblem.faces pairs triples
  rw [hs,hs]
  rfl

theorem dual_bound (Z : OptResult A) (hp : 1000 ≤ p) (hk : k ≤ p)
    (hs : Post p k Z) (he : OptEstimates p k Z)
    (m : I → I) (S : Finset I) :
    (Prob.pi (Z.ν ∘ m)).avg
      (view m S A.edges A.faces Z.K (Z.F (energy p k))) ≤ 2 :=
  (of_tests he he.tests hp hk).bound (drop_ready hp) (drop_margin hp) m S
    (local_size hp hs S)

theorem graph_bound (Z : OptResult A) (hp : 1000 ≤ p) (hk : k ≤ p)
    (hs : Post p k Z) (he : OptEstimates p k Z) (m : I → I) :
    (Prob.pi (Z.ν ∘ m)).avg (mulF (relabelFac m Z.K) (Copies.retained m A.edges)) ≤ 2 := by
  have h := of_tests he he.tests hp hk
  have h0 : PromoInput p Z.ν Z.K (Z.F (energy p k)) A.edges ∅ :=
    ⟨⟨h.simple.1,by simp⟩,h.capK,by simp [BoundedFac],h.ku,by simp,h.meanK,by simp⟩
  have hh := h0.bound (drop_ready hp) (drop_margin hp) m univ (local_size hp hs univ)
  have hz : slots m univ (∅:Finset (Finset I)) = ∅ := by
    ext x
    simp only [slot_iff,notMem_empty,false_and]
  have hv : view m univ A.edges ∅ Z.K (Z.F (energy p k)) =
      mulF (relabelFac m Z.K) (Copies.retained m A.edges) := by
    funext x
    rw [view,hz,slots_univ]
    simp only [mulF,prod_empty,mul_one]
  rwa [hv] at hh

end R3.Pressure

end

/-! Averages with a distinguished future, and splicing independent samples. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion
open Params R3.Count

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]

def combine (ν σ : I → Prob V) (S : Finset I) : I → Prob V :=
  fun i => if i ∈ S then ν i else σ i

theorem splice_avg (ν σ : I → Prob V) (S : Finset I) (f : (I → V) → ℝ) :
    (Prob.pi (combine ν σ S)).avg f =
      (Prob.pi ν).avg (fun x => (Prob.pi σ).avg (fun y => f (splice S x y))) := by
  have hp : Probe ((Prob.pi ν).prod (Prob.pi σ)) (fun z => splice S z.1 z.2)
      (combine ν σ S) univ := by
    intro g
    have eq (x y : I → V) :
        (∏ i, g i (splice S x y i)) = (∏ i ∈ S, g i (x i)) *
          ∏ i ∈ Sᶜ, g i (y i) := by
      rw [← prod_mul_prod_compl S]
      congr 1
      · exact prod_congr rfl fun i hi => by simp [splice,hi]
      · exact prod_congr rfl fun i hi => by simp [splice,mem_compl.mp hi]
    rw [Prob.avg_prod, ← prod_mul_prod_compl S]
    simp only [eq,Prob.avg_const_mul,Prob.avg_mul,Prob.avg_pi_prod]
    congr 1
    · exact prod_congr rfl fun i hi => by simp [combine,hi]
    · exact prod_congr rfl fun i hi => by simp [combine,mem_compl.mp hi]
  have he := hp.avg (h := f) (fun x y h => congrArg f (funext fun i => h i (mem_univ _)))
  rw [Prob.avg_prod] at he
  exact he.symm

theorem update_avg (ν : I → Prob V) (i : I) (ξ : Prob V) (f : (I → V) → ℝ) :
    (Prob.pi (Function.update ν i ξ)).avg f =
      ξ.avg (fun x => (Prob.pi ν).avg (fun y => f (Function.update y i x))) := by
  have he : Function.update ν i ξ = combine (fun _ => ξ) ν {i} := by
    funext j
    by_cases h : j = i <;> simp [h,combine]
  rw [he,splice_avg,← Prob.avg_pi_apply (fun _ : I => ξ) i
    (fun x => (Prob.pi ν).avg (fun y => f (Function.update y i x)))]
  congr 1
  funext x
  congr 1
  funext y
  congr 1
  funext j
  by_cases h : j = i <;> simp [h,splice]

theorem centered_avg (ν : I → Prob V) (i : I) (f : (I → V) → ℝ) :
    (Prob.pi ν).avg f =
      (ν i).avg (fun x => (Prob.pi ν).avg (fun y => f (Function.update y i x))) := by
  simpa only [Function.update_eq_self] using update_avg ν i (ν i) f

theorem pi_depends {ν σ : I → Prob V} {S : Finset I} {f : (I → V) → ℝ}
    (h : ∀ i ∈ S, ν i = σ i) (hd : Depends S f) :
    (Prob.pi ν).avg f = (Prob.pi σ).avg f := by
  have he : combine ν σ S = σ := by
    funext i
    by_cases hi : i ∈ S <;> simp [combine,hi]
    exact h i hi
  rw [← he,splice_avg]
  have hx (x y : I → V) : f (splice S x y) = f x :=
    hd _ _ fun i hi => by simp [splice,hi]
  simp only [hx,Prob.avg_const]

omit [Nonempty V] in
theorem union_mass (μ : Prob V) (f g h : V → Prop)
    (he : ∀ x, f x → g x ∨ h x) : μ.mass f ≤ μ.mass g + μ.mass h := by
  unfold Prob.mass
  rw [← Prob.avg_add]
  apply μ.avg_mono
  intro x
  by_cases hx : f x
  · rcases he x hx with hh|hh
    · simp only [hx,hh,↓reduceIte]; split <;> norm_num
    · simp only [hx,hh,↓reduceIte]; split <;> norm_num
  · simp only [hx,↓reduceIte]; split <;> split <;> norm_num

theorem threshold {u δ ε : ℝ} (hp : 2*ε ≤ δ/2*u) (hu : 0 < u) (ν : I → Prob V) (Y : I)
    (T₀ : V → Prop) (h₀ : (ν Y).mass (fun y => ¬T₀ y) ≤ δ/2)
    (f : (I → V) → ℝ) (hf : ∀ x, 0 ≤ f x) (hl : (Prob.pi ν).avg f ≤ 2 * ε) :
    ∃ T : V → Prop, (∀ x, T x → T₀ x) ∧ (ν Y).mass (fun x => ¬T x) ≤ δ ∧
      ∀ ξ : Prob V, (∀ x, 0 < ξ.w x → T x) →
        (Prob.pi (Function.update ν Y ξ)).avg f ≤ u := by
  let h (x : V) := (Prob.pi ν).avg (fun y => f (Function.update y Y x))
  let T x := T₀ x ∧ h x ≤ u
  let B x := u < h x
  have h₁ : (ν Y).mass B * u ≤ (ν Y).avg h := by
    unfold Prob.mass
    rw [← Prob.avg_mul]
    refine Prob.avg_mono _ fun x => ?_
    split
    · next hx =>
      change u < h x at hx
      rw [one_mul]
      exact hx.le
    · rw [zero_mul]
      exact Prob.avg_nonneg _ fun _ => hf _
  rw [centered_avg ν Y] at hl
  change (ν Y).avg h ≤ 2 * ε at hl
  have h₂ : (ν Y).mass B ≤ δ / 2 := by
    apply le_of_mul_le_mul_right _ hu
    exact h₁.trans (hl.trans hp)
  refine ⟨T,fun _ hx => hx.1,?_,?_⟩
  · have ht := union_mass (ν Y) (fun x => ¬T x) (fun x => ¬ T₀ x) B (by
      intro x hx
      by_cases h₀ : T₀ x
      · exact Or.inr (not_le.mp fun h => hx ⟨h₀,h⟩)
      · exact Or.inl h₀)
    linarith only [h₂,h₀,ht]
  · intro ξ hs
    rw [update_avg]
    exact (ξ.avg_mono_w (g := fun _ => u) fun x hx => (hs _ hx).2).trans_eq (ξ.avg_const _)

end R3.Promotion

end

/-! Replacing representatives in at most three roles is enough to
control the score of every simultaneous replacement. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion
open Params Pressure

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
  {A : OptProblem I V}

def widened (I : Type) [Fintype I] (H : ℝ) := 8*(1+(Fintype.card I:ℝ))^3 * H

theorem profile_extend (Z : OptResult A) (D J₀ A₀ H : ℝ) (hH : 0 ≤ H)
    (m : I → I) (x y : I → V)
    (h : ∀ S : Finset I, S.card ≤ 3 → profile Z D J₀ A₀ H m (splice S y x)) :
    profile Z D J₀ A₀ (widened I H) m y := by
  let idx := A.edges.disjSum A.faces
  let dom : Finset I ⊕ Finset I → Finset I := Sum.elim id id
  let term : Finset I ⊕ Finset I → Finset I → ℝ :=
    Sum.elim (fun e s => Copies.mult m e * Z.d e (splice s y x))
      (fun f s => Copies.mult m f * Real.log (Z.F D f (splice s y x)))
  have ht (s : Finset I) : ∑ j ∈ idx, term j s = reps Z D m (splice s y x) := by
    rw [sum_disjSum]
    rfl
  have localize (W S : Finset I) (i : I) (hi : i ∈ W) :
      splice S y x i = splice (S ∩ W) y x i := by simp [splice,hi]
  have hs (j) (hj : j ∈ idx) : (dom j).card ≤ 3 := by
    cases j with
    | inl e =>
      have he : e ∈ A.edges := by simpa [idx] using hj
      exact le_trans (simple A |>.1 e he).le (by decide)
    | inr f =>
      have hf : f ∈ A.faces := by simpa [idx] using hj
      exact ((simple A).2 f hf).1.le
  have hm (j) (hj : j ∈ idx) (S : Finset I) : term j S = term j (S ∩ dom j) := by
    cases j with
    | inl e =>
      have he : e ∈ A.edges := by simpa [idx] using hj
      exact congrArg (Copies.mult m e * ·) (d_dep Z he _ _ (localize e S))
    | inr f =>
      exact congrArg (fun v => Copies.mult m f * Real.log v) (F_dep Z D f _ _ (localize f S))
  refine ⟨?_,?_⟩
  · intro S hc ha hi
    apply (localOK_depends Z D J₀ S (splice S y x) y ?_).mp
    · exact (h S hc).1 S hc ha hi
    · intro i hi
      simp [splice,hi]
  · have hq := score_extrapolate idx dom term hs hm (Z.E-A₀) H hH
      (fun S hc => by rw [ht]; exact (h S hc).2)
    rw [ht,show splice univ y x = y by funext i; simp [splice]] at hq
    exact hq

def Picks (m r : I → I) : Prop := ∀ i ∈ univ.image m, m (r i) = i

def FullProfile (Z : OptResult A) (D J₀ A₀ H : ℝ) (m : I → I) (x : I → V) : Prop :=
  ∀ r : I → I, Picks m r → profile Z D J₀ A₀ H m (x ∘ r)

theorem extend_choice [Nonempty I] (m : I → I) (T : Finset I)
    (hi : Set.InjOn m (T : Set I)) : ∃ r, Picks m r ∧ ∀ i ∈ T, r (m i) = i := by
  let r := fun i => if i ∈ T.image m then Function.invFunOn m (T : Set I) i
                    else Function.invFunOn m Set.univ i
  refine ⟨r,?_,?_⟩
  · intro i h
    unfold r
    split
    · next he =>
      obtain ⟨j,hj,rfl⟩ := mem_image.mp he
      exact congrArg m (hi.leftInvOn_invFunOn hj)
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact Function.invFunOn_eq ⟨j,Set.mem_univ _,rfl⟩
  · intro i hi'
    simp only [r,mem_image_of_mem m hi',↓reduceIte]
    exact hi.leftInvOn_invFunOn hi'

theorem profile_local [Nonempty I] {Z : OptResult A} {D J₀ A₀ H : ℝ}
    {m : I → I} {x : I → V} (hp : FullProfile Z D J₀ A₀ H m x)
    (T : Finset I) (hc : T.card ≤ 3) (hi : Set.InjOn m (T : Set I))
    (ha : A.allowed (T.image m)) :
    ∃ y, localOK Z D J₀ (T.image m) y ∧ ∀ i ∈ T, y (m i) = x i := by
  obtain ⟨r,h₀,h₁⟩ := extend_choice m T hi
  refine ⟨x ∘ r, (hp r h₀).1 (T.image m) (card_image_le.trans hc) ha
    (image_mono _ (subset_univ _)), ?_⟩
  exact fun i h => congrArg x (h₁ i h)

theorem profile_templates [Nonempty I] [Nonempty V] {Z : OptResult A} {D J₀ A₀ H : ℝ}
    {m : I → I} {x : I → V} (hp : FullProfile Z D J₀ A₀ H m x)
    (e : Finset I) (he : e ∈ Copies.retained m A.edges) :
    0 < relabelFac m Z.Mdagger e x := by
  obtain ⟨he,hi⟩ := Copies.retained_iff.mp he
  have hc : e.card ≤ 3 := by
    rw [← card_image_iff.mpr hi,(simple A).1 _ he]
    decide
  obtain ⟨y,hy,hy'⟩ := profile_local hp e hc hi (mem_filter.mp he).2
  rw [relabel_eq (Mdagger_dep Z he) hi x y hy']
  exact (hy.2.1 he).2.1

section Roles
open Site
variable {p k q : ℕ} {A : OptProblem (Idx p k q) V}
    {L C : Finset (Label p q)} {rep : Label p q → Fin (2^k)}

theorem fresh_image (i : Idx p k q) (hi : i ∈ future (2^k) L) :
    useRep L rep i = first p k q := by simp [useRep,relabel,hi]

theorem old_image (i : Idx p k q) (hi : i ∈ old (2^k) L) :
    useRep L rep i ∈ old (2^k) L := by
  cases i with
  | inl z =>
    have hz := (mem_old_inl _ _).mp hi
    simp [useRep,relabel,hz,copy]
  | inr j => simp [old] at hi

theorem old_or_fresh (L : Finset (Label p q)) (i : Idx p k q) :
    i ∈ old (2^k) L ∨ i ∈ future (2^k) L := by
  by_cases h : i ∈ old (2^k) L
  · exact Or.inl h
  · exact Or.inr (mem_sdiff.mpr ⟨mem_univ _,h⟩)

theorem fresh_iff (i : Idx p k q) :
    useRep L rep i = first p k q ↔ i ∈ future (2^k) L := by
  refine ⟨fun h => ?_,fresh_image i⟩
  rcases old_or_fresh L i with hi|hi
  · have h' := old_image (rep := rep) _ hi
    rw [h] at h'
    exact ((mem_sdiff.mp (fstY_mem (2^k) L)).2 h').elim
  · exact hi

theorem first_image (L : Finset (Label p q)) (rep : Label p q → Fin (2^k)) :
    first p k q ∈ univ.image (useRep L rep) :=
  mem_image.mpr ⟨_,mem_univ _,fresh_image _ (fstY_mem (2^k) L)⟩

theorem useRep_small (L : Finset (Label p q)) (rep : Label p q → Fin (2^k)) :
    univ.image (useRep L rep) ⊆ insert (first p k q) (old (2^k) L) := by
  intro i hi
  obtain ⟨i,_,rfl⟩ := mem_image.mp hi
  rcases old_or_fresh L i with h|h
  · exact mem_insert_of_mem (old_image i h)
  · exact mem_insert.mpr (Or.inl (fresh_image _ h))

theorem pulls_old {r : Idx p k q → Idx p k q} (h : Picks (useRep L rep) r)
    {i : Idx p k q} (hi : i ∈ univ.image (useRep L rep)) (hn : i ≠ first p k q) :
    r i ∈ old (2^k) L := by
  rcases old_or_fresh L (r i) with h'|h'
  · exact h'
  exact (hn ((h _ hi).symm.trans (fresh_image _ h'))).elim

theorem full_hard (G : Input V p k q) {Z : OptResult A} {D J₀ A₀ H : ℝ}
    {gate : Gate q (2^p) (2^k) V} (hc : C ⊆ L)
    (haf : A.future = future (2^k) L) (hah : A.hard = hard G.c G.E L C gate)
    {x : Idx p k q → V} (hp : FullProfile Z D J₀ A₀ H (useRep L rep) x) :
    hard G.c G.E L ∅ (gate ∘ copy L rep) x := by
  have hw : C \ L = ∅ := sdiff_eq_empty_iff_subset.mpr hc
  rw [← hw]
  apply hard_copy hc rep (some (first p k q)) (by
    intro y hy
    have he : y = first p k q := by symm; simpa using hy
    rw [he]
    exact fstY_mem _ _)
  intro m T ht _ hi ha
  have ha' : A.allowed (T.image (useRep L rep)) := by rw [OptProblem.allowed,haf]; exact ha
  obtain ⟨u,hu,hu'⟩ := profile_local hp T ht hi ha'
  obtain ⟨v,hv,hv'⟩ := witness Z.Q (T.image m) u hu.1
  refine ⟨v,hah ▸ Z.hard v hv,?_⟩
  intro i he
  exact (hv' _ (mem_image_of_mem m he)).trans (hu' i he)

def repBudget (p k q : ℕ) :=
  widened (Idx p k q) (spread p (clearCost p k))

def OldProfile (Z : OptResult A) (L : Finset (Label p q))
    (rep : Label p q → Fin (2^k)) (z : Idx p k q → V) (v : V) : Prop :=
  ∀ r : Idx p k q → Idx p k q, Picks (useRep L rep) r →
    profile Z (energy p k) (floorCost p) (clearCost p k) (repBudget p k q)
      (useRep L rep) (fun i => if i = first p k q then v else z (r i))

theorem oldProfile_dep (Z : OptResult A) (L : Finset (Label p q))
    (rep : Label p q → Fin (2^k)) (v : V) :
    Depends (old (2^k) L) (fun z => OldProfile Z L rep z v) := by
  intro x y h
  dsimp only [OldProfile]
  apply propext
  apply forall_congr'
  intro r
  apply imp_congr_right
  intro hr
  have he : profile Z (energy p k) (floorCost p) (clearCost p k) (repBudget p k q)
      (useRep L rep) (fun i => if i = first p k q then v else x (r i)) =
      profile Z (energy p k) (floorCost p) (clearCost p k) (repBudget p k q)
      (useRep L rep) (fun i => if i = first p k q then v else y (r i)) := by
    apply profile_depends
    intro i hi
    split
    · rfl
    · next hn => exact h _ (pulls_old hr hi hn)
  rw [he]

theorem all_profile {Z : OptResult A} (x : Idx p k q → V)
    (h : ∀ i ∈ future (2^k) L, OldProfile Z L rep x (x i)) :
    FullProfile Z (energy p k) (floorCost p) (clearCost p k) (repBudget p k q)
      (useRep L rep) x := by
  intro r hr
  have hy := (fresh_iff _).mp (hr _ (first_image L rep))
  have ht := h _ hy r hr
  have he : (fun i => if i = first p k q then x (r (first p k q)) else x (r i)) = x ∘ r := by
    funext i
    by_cases he : i = first p k q <;> simp [he]
  rwa [he] at ht

def Both (G : Input V p k q) (Z : OptResult A) (L : Finset (Label p q)) (r : Label p q)
    (rep : Label p q → Fin (2^k)) (z : Idx p k q → V) (u v : V) : Prop :=
  OldProfile Z L rep z u ∧ OldProfile Z L rep z v ∧ G.E r.1 u v ∧
    ∀ s ∈ L, s.1 = r.1 → ∀ j, G.c {z (Sum.inl (s,j)),u,v} = false

theorem both_symm (G : Input V p k q) (Z : OptResult A) (L : Finset (Label p q))
    (r : Label p q) (rep : Label p q → Fin (2^k)) (z : Idx p k q → V) (u v : V)
    (h : Both G Z L r rep z u v) : Both G Z L r rep z v u := by
  refine ⟨h.2.1,h.1,(G.valid _).2 _ _ h.2.2.1,?_⟩
  intro s hs he j
  rw [pair_comm v u]
  exact h.2.2.2 s hs he j

theorem both_dep (G : Input V p k q) (Z : OptResult A) (L : Finset (Label p q))
    (r : Label p q) (rep : Label p q → Fin (2^k)) (u v : V) :
    Depends (old (2^k) L) (fun z => Both G Z L r rep z u v) := by
  intro x y h
  have he : ∀ s ∈ L, ∀ j, x (Sum.inl (s,j)) = y (Sum.inl (s,j)) :=
    fun s hs j => h _ ((mem_old_inl _ _).mpr hs)
  dsimp only [Both]
  have he₁ : OldProfile Z L rep x u = OldProfile Z L rep y u := oldProfile_dep Z L rep u x y h
  have he₂ : OldProfile Z L rep x v = OldProfile Z L rep y v := oldProfile_dep Z L rep v x y h
  rw [he₁,he₂]
  apply propext
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    refine ⟨h₁,h₂,h₃,fun s hs heq j => ?_⟩
    rw [← he s hs j]
    exact h₄ s hs heq j
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    refine ⟨h₁,h₂,h₃,fun s hs heq j => ?_⟩
    rw [he s hs j]
    exact h₄ s hs heq j

def AllCross (G : Input V p k q) (Z : OptResult A) (L : Finset (Label p q))
    (r : Label p q) (rep : Label p q → Fin (2^k)) (S : V → V → Prop)
    (x : Idx p k q → V) : Prop :=
  ∀ j : Fin (2^k), ∀ i ∈ future (2^k) (insert r L),
    let y := x (Sum.inl (r,j))
    Both G Z L r rep x y (x i) ∧ S y (x i)

theorem old_full {G : Input V p k q} {Z : OptResult A} {r : Label p q} {S : V → V → Prop}
    {x : Idx p k q → V} (h : AllCross G Z L r rep S x) :
    FullProfile Z (energy p k) (floorCost p) (clearCost p k) (repBudget p k q)
      (useRep L rep) x := by
  apply all_profile
  intro i hi
  by_cases hj : i ∈ future (2^k) (insert r L)
  · exact (h 0 i hj).1.2.1
  cases i with
  | inl t =>
    obtain ⟨s,l⟩ := t
    have hs : s = r := by
      simp only [mem_future_inl,mem_insert,not_or] at hi hj
      by_contra hsr
      exact hj ⟨hsr,hi⟩
    subst s
    exact (h l _ (fstY_mem _ _)).1.1
  | inr j => exact (hj (mem_future_inr _ _ j)).elim

theorem obligations [Nonempty V] {G : Input V p k q} {Z : OptResult A} {r : Label p q}
    {S : V → V → Prop} {gate : Gate q (2^p) (2^k) V}
    (hc : C ⊆ L) (haf : A.future = future (2^k) L) (hah : A.hard = hard G.c G.E L C gate)
    (hr : r ∉ L) {x : Idx p k q → V} (h : AllCross G Z L r rep S x) :
    hard G.c G.E (insert r L) ∅ (putGate (gate ∘ copy L rep) r S) x ∧
    (∀ e ∈ Copies.retained (useRep L rep) A.edges,
      0 < relabelFac (useRep L rep) Z.Mdagger e x) ∧
    score Z (energy p k) (useRep L rep) x ≤ Z.E - clearCost p k + repBudget p k q := by
  have hp := old_full h
  have hold := full_hard G hc haf hah hp
  refine ⟨?_,profile_templates hp,score_bound _ _ _ _ _ _ _ hp⟩
  apply hard_promote (by positivity) hr G.valid
  intro i y hy
  obtain ⟨hb,hs⟩ := h i y hy
  have ht : Sum.inl (r,i) ∈ future (2^k) L := (mem_future_inl _ _).mpr hr
  have hu : y ∈ future (2^k) L := by
    cases y with
    | inl t => exact (mem_future_inl _ _).mpr fun hh =>
        (mem_future_inl _ _).mp hy (mem_insert_of_mem hh)
    | inr j => exact mem_future_inr _ _ j
  exact ⟨hold _ ht,hold _ hu,hb.2.2.1,hs,hb.2.2.2⟩

theorem expand_profiles (Z : OptResult A) (L : Finset (Label p q)) (rep : Label p q → Fin (2^k))
    (a z : Idx p k q → V) (v : V)
    (h : ∀ r : Idx p k q → Idx p k q, Picks (useRep L rep) r →
      ∀ S : Finset (Idx p k q), S.card ≤ 3 →
      ∃ w, ProfileGood p k Z L L (clearCost p k) w ∧
        ∀ i ∈ univ.image (useRep L rep),
          w i = if i = first p k q then v else if i ∈ S then z (r i) else a i) :
    OldProfile Z L rep z v := by
  intro r hr
  have hpos : 0 ≤ spread p (clearCost p k) := by
    have := d_pos p k
    unfold spread clearCost
    positivity
  apply profile_extend Z _ _ _ _ hpos _ (Function.update a (first p k q) v)
  intro S hs
  obtain ⟨w,hw,hh⟩ := h r hr S hs
  refine (profile_depends Z _ _ _ _ _ w _ ?_).mp (hw rep)
  intro i hi
  rw [hh i hi]
  by_cases he : i = first p k q
  · subst i
    simp [splice]
  · simp [splice,he]

def failure (Z : OptResult A) (L : Finset (Label p q)) (z : Idx p k q → V) : ℝ :=
  if ProfileGood p k Z L L (clearCost p k) z then 0 else 1

theorem fail_dep (Z : OptResult A) (L : Finset (Label p q)) :
    Depends (insert (first p k q) (old (2^k) L)) (failure Z L) := by
  intro x y h
  have he : ProfileGood p k Z L L (clearCost p k) x ↔ ProfileGood p k Z L L (clearCost p k) y := by
    apply forall_congr'
    intro r
    apply iff_of_eq
    apply profile_depends
    exact fun i hi => h i (useRep_small L r hi)
  unfold failure
  simp only [he]

theorem fail_mask (Z : OptResult A) (L : Finset (Label p q)) : Mask (failure Z L) := by
  intro z
  unfold failure
  split <;> norm_num

theorem one_scope (A : OptProblem I V) {Y : I} (_hy : Y ∈ A.future)
    (S : Finset I) (hs : S ⊆ insert Y A.old) : A.allowed S := by
  have he : S ∩ A.future ⊆ {Y} := by
    intro i hi
    obtain ⟨h,h'⟩ := mem_inter.mp hi
    rcases mem_insert.mp (hs h) with hh|hh
    · exact mem_singleton.mpr hh
    · exact ((mem_sdiff.mp hh).2 h').elim
  exact (card_le_card he).trans (card_singleton _).le

theorem restrict_scopes (A : OptProblem I V) {Y : I} (hy : Y ∈ A.future) (d : ℕ) :
    (((univ : Finset I).powersetCard d).filter A.allowed).filter (· ⊆ insert Y A.old) =
      (insert Y A.old).powersetCard d := by
  ext S
  simp only [mem_filter,mem_powersetCard,subset_univ,true_and]
  exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h => ⟨⟨h.2,one_scope A hy _ h.1⟩,h.1⟩⟩

theorem restrict_one [Nonempty V] (Z : OptResult A) (D : ℝ)
    (haf : A.future = future (2^k) L) (x : Idx p k q → V) :
    view id (insert (first p k q) (old (2^k) L)) A.edges A.faces Z.K (Z.F D) x =
      oneProduct Z D (first p k q) x := by
  have hy : first p k q ∈ A.future := by rw [haf]; exact fstY_mem .. 
  have he : A.old = old (2^k) L := by rw [OptProblem.old,haf,future]; simp
  rw [view_id _ (fun _ _ => K_dep Z _) (fun _ _ => F_dep Z D _) x,← he]
  unfold OptProblem.edges OptProblem.faces pairs triples
  rw [restrict_scopes A hy,restrict_scopes A hy]
  rfl

theorem common_screen [Nonempty V] (Z : OptResult A) (hp : 1000 ≤ p)
    (haf : A.future = future (2^k) L) (hbad : GoodMass p k Z L L (clearCost p k))
    (T₀ : V → Prop) (h₀ : (Z.ν (first p k q)).mass (fun x => ¬ T₀ x) ≤ testLoss p/2) :
    ∃ T : V → Prop, (∀ x, T x → T₀ x) ∧
      (Z.ν (first p k q)).mass (fun x => ¬T x) ≤ testLoss p ∧
      ∀ ξ : Prob V, (∀ x, 0 < ξ.w x → T x) →
      (Prob.pi (Function.update Z.ν (first p k q) ξ)).avg (fun x =>
        view id (insert (first p k q) (old (2^k) L)) A.edges A.faces Z.K
          (Z.F (energy p k)) x * failure Z L x) ≤ tiny p := by
  have eq (x : Idx p k q → V) :
      view id (insert (first p k q) (old (2^k) L)) A.edges A.faces Z.K
        (Z.F (energy p k)) x * failure Z L x =
      if ProfileGood p k Z L L (clearCost p k) x then 0 else oneProduct Z (energy p k) (first p k q) x := by
    rw [restrict_one _ _ haf]
    unfold failure
    split <;> simp
  refine threshold (budget_floor hp) (tiny_pos p) Z.ν (first p k q) T₀ h₀ _ ?_ ?_
  · intro x
    rw [eq]
    split
    · exact le_rfl
    · exact one_nn ..
  · simp_rw [eq]
    exact hbad

end Roles
end R3.Promotion

end
