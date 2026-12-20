import Conjectures.BenGreen.GowersFixed.Subvar

-- SPDX-License-Identifier: Apache-2.0

/-! Independent copies and finite menus in a uniform finite probability space. -/
noncomputable section
namespace BGFixed.Hidden
open Finset Function Module
open scoped Classical BigOperators

variable {K X S α : Type} [Field K] [Fintype K] [AddCommGroup X] [Module K X]
  [Fintype α] {B : Submodule K X} {D t r m n : ℕ} {s : S}
  {P : α → Prop} {H : α → Submodule K X}

lemma prob_card (P : α → Prop) :
    prob P = (Nat.card {x // P x} : ℝ) / Fintype.card α := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,← density_filter,density_eq]

lemma prob_all (P : α → Prop) (m : ℕ) :
    prob (fun y : Fin m → α => ∀ i, P (y i)) = prob P ^ m := by
  let e : {y : Fin m → α // ∀ i, P (y i)} ≃ (Fin m → {x // P x}) :=
    { toFun y i := ⟨y.val i,y.property i⟩
      invFun f := ⟨fun i => (f i).val,fun i => (f i).property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [prob_card,prob_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,div_pow]
  congr 1
  norm_cast
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_fun,Fintype.card_fin]

lemma menu_choice {R : S → α → Prop} {A : Finset S}
    (hA : A.card ≤ Fintype.card K ^ t) (hp : 0 < prob P)
    (he : ∀ x, P x → ∃ a ∈ A, R a x) :
    ∃ a ∈ A, prob P * scaleF K t ≤ prob (fun x => P x ∧ R a x) := by
  let f (a : S) := prob (fun x => P x ∧ R a x)
  obtain ⟨x,hx⟩ := prob_pos hp
  obtain ⟨a,ha,_⟩ := he x hx
  obtain ⟨s,hs,hm⟩ := exists_max_image A f ⟨a,ha⟩
  refine ⟨s,hs,?_⟩
  have h : prob P ≤ ∑ a ∈ A, f a := by
    refine prob_sum_bound A (fun a x => P x ∧ R a x) (fun x h => ?_)
    obtain ⟨i,hi,h'⟩ := he _ h
    exact ⟨i,hi,h,h'⟩
  have hh := h.trans (sum_le_sum (fun i hi => hm i hi))
  rw [sum_const,nsmul_eq_mul] at hh
  rw [scaleF,← div_eq_mul_inv,div_le_iff₀ (pow_pos (zero_lt_one.trans (sizeF_gt_one K)) _),mul_comm]
  exact hh.trans (mul_le_mul_of_nonneg_right (by unfold sizeF; exact_mod_cast hA)
    (prob_nn _))

end BGFixed.Hidden

end

/-! A state may be updated using a bounded number of public choices. -/
noncomputable section
namespace BGFixed.Hidden
open Finset Function Module
open scoped Classical BigOperators

variable {K X S α : Type} [Field K] [Fintype K] [AddCommGroup X] [Module K X]
  [Fintype α] {B : Submodule K X} {D t r m n : ℕ} {s : S}
  {P : α → Prop} {H : α → Submodule K X}

def cap (F : X → ℕ) (A : Submodule K X) (r : ℕ) := ∀ x ∈ A, F x ≤ r

structure Scheme (B : Submodule K X) (S : Type) (D t : ℕ) where
  size : S → ℕ
  debt : S → X → ℕ
  zero : ∀ s, debt s 0 = 0
  add : ∀ s x y, debt s (x+y) ≤ debt s x + debt s y
  step : ∀ s r, ∃ M : Finset S, M.card ≤ Fintype.card K ^ t ∧
    ∀ L : Submodule K X, L ≤ B → cap (debt s) L r →
    ∃ z ∈ M, size z ≤ size s + D*r ∧ cap (debt z) L (r/2)

variable (M : Scheme B S D t)

lemma repeat_halves (hP : 0 < prob P) (hb : ∀ x, P x → H x ≤ B)
    (hc : ∀ x, P x → cap (M.debt s) (H x) r) (n : ℕ) :
    ∃ z, M.size z ≤ M.size s + 2*D*r ∧
      prob P * scaleF K (n*t) ≤ prob (fun x => P x ∧ cap (M.debt z) (H x) (r/2^n)) := by
  induction n generalizing s r P with
  | zero =>
    refine ⟨s,Nat.le_add_right ..,?_⟩
    simp only [Nat.zero_mul,scaleF,pow_zero,inv_one,mul_one,Nat.div_one]
    exact prob_mono fun x h => ⟨h,hc x h⟩
  | succ n ih =>
    obtain ⟨Z,hZ,hstep⟩ := M.step s r
    let R (z : S) (x : α) := M.size z ≤ M.size s + D*r ∧ cap (M.debt z) (H x) (r/2)
    obtain ⟨y,_,hy⟩ := menu_choice (R := R) hZ hP (fun x h => hstep _ (hb x h) (hc x h))
    have hy' := (mul_pos hP (scale_pos _ _)).trans_le hy
    obtain ⟨_,_,hs,_⟩ := prob_pos hy'
    obtain ⟨z,hz,hz'⟩ := ih hy' (fun x h => hb x h.1) (fun _ h => h.2.2)
    refine ⟨z,?_,?_⟩
    · have hh := Nat.mul_le_mul_left D (Nat.mul_div_le r 2)
      nlinarith only [hs,hz,hh]
    rw [Nat.succ_mul,add_comm _ t,scale_add,← mul_assoc,pow_succ',← Nat.div_div_eq_div_mul]
    exact (mul_le_mul_of_nonneg_right hy (scale_pos _ _).le).trans
      (hz'.trans (prob_mono fun _ h => ⟨h.1.1,h.2⟩))

end BGFixed.Hidden

end

/-! Passing to a sum subspace of independent samples. -/
noncomputable section
namespace BGFixed.Hidden
open Finset Function Module
open scoped Classical BigOperators

variable {K X S α : Type} [Field K] [Fintype K] [AddCommGroup X] [Module K X]
  [Fintype α] {B : Submodule K X} {D t r m n : ℕ} {s : S}
  {P : α → Prop} {H : α → Submodule K X}

variable (M : Scheme B S D t)

lemma cap_sup {β : Type} (L : Finset β) (U : β → Submodule K X)
    (h : ∀ i, cap (M.debt s) (U i) r) :
    cap (M.debt s) (L.sup U) (L.card * r) := by
  induction L using Finset.induction_on with
  | empty =>
    intro x hx
    simp only [sup_empty,Submodule.mem_bot] at hx
    rw [hx,M.zero]
    exact Nat.zero_le _
  | @insert i L hi ih =>
    rw [sup_insert,card_insert_of_notMem hi,add_mul,one_mul,add_comm]
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    exact (M.add ..).trans (Nat.add_le_add (h i _ ha) (ih _ hb))

lemma batch (hP : 0 < prob P) (hb : ∀ x, P x → H x ≤ B)
    (hc : ∀ x, P x → cap (M.debt s) (H x) r) (n : ℕ) :
    ∃ z, M.size z ≤ M.size s + 2*D*(2^n*r) ∧
      prob P ^ (2^n) * scaleF K ((n+2)*t) ≤
        prob (fun x => P x ∧ cap (M.debt z) (H x) (r/4)) ^ (2^n) := by
  let Q (y : Fin (2^n) → α) := ∀ i, P (y i)
  let U (y : Fin (2^n) → α) := univ.sup fun i => H (y i)
  have hq : prob Q = prob P ^ (2^n) := prob_all _ _
  have hb' (y) (hy : Q y) : U y ≤ B := Finset.sup_le fun i _ => hb _ (hy i)
  have hc' (y) (hy : Q y) : cap (M.debt s) (U y) (2^n*r) := by
    simpa only [card_univ,Fintype.card_fin] using
      cap_sup M univ (fun i => H (y i)) (s := s) (r := r) (fun i => hc _ (hy i))
  obtain ⟨z,hz,hz'⟩ := repeat_halves M
    (show 0 < prob Q by rw [hq]; exact pow_pos hP _) hb' hc' (n+2)
  refine ⟨z,hz,?_⟩
  have e : 2^n*r / 2^(n+2) = r/4 := by
    rw [pow_add,Nat.mul_div_mul_left _ _ (by positivity)]
    rfl
  rw [e,hq] at hz'
  conv_rhs => rw [← prob_all]
  refine hz'.trans ?_
  refine prob_mono fun y hy i => ⟨hy.1 i,fun x hx => hy.2 _ ?_⟩
  exact (Finset.le_sup (f := fun j => H (y j)) (mem_univ i) : H (y i) ≤ U y) hx

end BGFixed.Hidden

end

/-! Geometrically amortizing the cost of a common dictionary over hidden subspaces. -/
noncomputable section
namespace BGFixed.Hidden
open Finset Function Module
open scoped Classical BigOperators

variable {K X S α : Type} [Field K] [Fintype K] [AddCommGroup X] [Module K X]
  [Fintype α] {B : Submodule K X} {D t r m n : ℕ} {s : S}
  {P : α → Prop} {H : α → Submodule K X}

variable (M : Scheme B S D t)

lemma amortize {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : a * scaleF K ((n+2)*t) ≤ b)
    (h' : b^2 * scaleF K ((2*(n+1)+6)*t) ≤ c^2) :
    a * scaleF K ((2*n+6)*t) ≤ c := by
  have hs := pow_le_pow_left₀ (mul_nonneg ha (scale_pos _ _).le) h 2
  have ht := (mul_le_mul_of_nonneg_right hs (scale_pos _ _).le).trans h'
  rw [mul_pow,← scale_mul,mul_assoc,← scale_add] at ht
  rw [show (n+2)*t*2 + (2*(n+1)+6)*t = (2*n+6)*t*2 by ring,scale_mul,← mul_pow] at ht
  exact (sq_le_sq₀ (mul_nonneg ha (scale_pos _ _).le) hc).mp ht

lemma all_scales (hP : 0 < prob P) (hb : ∀ x, P x → H x ≤ B)
    (hc : ∀ x, P x → cap (M.debt s) (H x) r) (n : ℕ) :
    ∃ z, M.size z ≤ M.size s + 4*D*(2^n*r) ∧
      prob P ^ (2^n) * scaleF K ((2*n+6)*t) ≤
        prob (fun x => P x ∧ cap (M.debt z) (H x) 0) ^ (2^n) := by
  induction r using Nat.strong_induction_on generalizing n s P with
  | ind r ih =>
    by_cases hr : r = 0
    · subst r
      refine ⟨s,Nat.le_add_right ..,?_⟩
      have hs : scaleF K ((2*n+6)*t) ≤ 1 :=
        (scale_le.mpr (Nat.zero_le _)).trans_eq (by simp [scaleF])
      exact (mul_le_of_le_one_right (pow_nonneg hP.le _) hs).trans
        (pow_le_pow_left₀ hP.le (prob_mono fun x h => ⟨h,hc x h⟩) _)
    obtain ⟨y,hy,hQ⟩ := batch M hP hb hc n
    let Q := fun x => P x ∧ cap (M.debt y) (H x) (r/4)
    have hpq : 0 < prob Q := by
      have hp : 0 < prob Q ^ (2^n) := (mul_pos (pow_pos hP _) (scale_pos _ _)).trans_le hQ
      exact lt_of_le_of_ne (prob_nn _) fun e => by
        rw [← e,zero_pow (by positivity)] at hp
        exact (lt_irrefl _ hp)
    obtain ⟨z,hz,hz'⟩ := ih (r/4) (by omega) hpq (fun _ h => hb _ h.1)
      (fun _ h => h.2) (n+1)
    refine ⟨z,?_,?_⟩
    · have he := Nat.mul_le_mul_left (2*D*2^n) (Nat.mul_div_le r 4)
      rw [pow_succ] at hz
      nlinarith only [hy,hz,he]
    rw [pow_succ,pow_mul,pow_mul] at hz'
    refine (amortize (pow_nonneg hP.le _)
      (pow_nonneg (prob_nn _) _) hQ hz').trans ?_
    exact pow_le_pow_left₀ (prob_nn _) (prob_mono fun _ h => ⟨h.1.1,h.2⟩) _

theorem capture (hb : ∀ x, P x → H x ≤ B)
    (hc : ∀ x, P x → cap (M.debt s) (H x) r) :
    ∃ z, M.size z ≤ M.size s + 4*D*r ∧
      prob P * scaleF K (6*t) ≤ prob (fun x => P x ∧ cap (M.debt z) (H x) 0) := by
  rcases (prob_nn P).eq_or_lt with hh|hh
  · refine ⟨s,Nat.le_add_right ..,?_⟩
    rw [← hh,zero_mul]
    exact prob_nn _
  simpa only [mul_zero,zero_add,pow_zero,one_mul,pow_one] using all_scales M hh hb hc 0

end BGFixed.Hidden

end
