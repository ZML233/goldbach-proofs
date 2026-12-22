import Mathlib
noncomputable section
open Finset
open scoped BigOperators
open scoped Classical

namespace OAI.NumberTheory.BSD.RADCOM.TPM

variable {I : Type} {m : ℕ}

def mismatch (x y : Fin m → I) : ℝ :=
  ∑ i, if x i = y i then 0 else 1

lemma mismatch_nonneg (x y : Fin m → I) : 0 ≤ mismatch x y :=
  sum_nonneg (fun i _ => by split <;> norm_num)

lemma mismatch_self (x : Fin m → I) : mismatch x x = 0 := by simp [mismatch]

lemma mismatch_tri (x y z : Fin m → I) :
    mismatch x z ≤ mismatch x y + mismatch y z := by
  rw [mismatch, mismatch, mismatch, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split_ifs with a b c <;> first | contradiction | norm_num
  grind

abbrev cons (a : I) (x : Fin m → I) : Fin (m+1) → I := Fin.cons a x

lemma mismatch_cons (a b : I) (x y : Fin m → I) :
    mismatch (cons a x) (cons b y) = (if a = b then 0 else 1) + mismatch x y := by
  simp [mismatch, cons, Fin.sum_univ_succ]

variable [Fintype I]

lemma cons_expect (g : (Fin (m+1) → I) → ℝ) :
    𝔼 x, g x = 𝔼 a, 𝔼 y, g (cons a y) := by
  rw [← expect_product', univ_product_univ]
  exact (Fintype.expect_equiv (Fin.consEquiv (fun _ => I)) _ _ (fun _ => rfl)).symm

variable [Nonempty I]

lemma sq_dev (g : I → ℝ) :
    (𝔼 x, g x ^ 2) = (𝔼 x, g x)^2 + 𝔼 x, (g x - 𝔼 y, g y)^2 := by
  simp only [sub_sq, expect_add_distrib, expect_sub_distrib, ← expect_mul, ← mul_expect,
    Fintype.expect_const]
  ring

lemma var_unit (g : I → ℝ) {L : ℝ} (h : ∀ x y, g x - g y ≤ L) :
    (𝔼 x, g x ^ 2) ≤ (𝔼 x, g x)^2 + L^2 := by
  rw [sq_dev g]
  refine add_le_add le_rfl (expect_le univ_nonempty (fun x _ => sq_le_sq' ?_ ?_))
  · rw [neg_le_sub_iff_le_add]
    exact expect_le univ_nonempty fun y _ => sub_le_iff_le_add'.mp (h y x)
  · rw [sub_le_comm]
    exact le_expect univ_nonempty fun y _ => sub_le_comm.mp (h x y)

variable {L : ℝ}

lemma var_power (hL : 0 ≤ L) (g : (Fin m → I) → ℝ)
    (h : ∀ x y, g x - g y ≤ L * mismatch x y) :
    (𝔼 x, g x ^ 2) ≤ (𝔼 x, g x)^2 + m * L^2 := by
  induction m with
  | zero =>
    have e : g = (fun _ => g Fin.elim0) := funext fun _ => congrArg g (Subsingleton.elim ..)
    rw [e, Fintype.expect_const, Fintype.expect_const]
    simp
  | succ m ih =>
    let a i := 𝔼 x, g (cons i x)
    have ha : ∀ i j, a i - a j ≤ L := by
      intro i j
      rw [show a i - a j = _ from (expect_sub_distrib ..).symm]
      refine expect_le univ_nonempty fun x _ => (h ..).trans ?_
      rw [mismatch_cons, mismatch_self, add_zero]
      split <;> simp [hL]
    rw [cons_expect, cons_expect]
    calc
      _ ≤ 𝔼 i, (a i ^ 2 + m * L^2) := by
        refine expect_le_expect fun i _ => ih (fun x => g (cons i x)) fun x y => ?_
        simpa [mismatch_cons] using h (cons i x) (cons i y)
      _ ≤ _ := by
        rw [expect_add_distrib, Fintype.expect_const]
        refine (add_le_add (var_unit a ha) le_rfl).trans_eq ?_
        change _ = (𝔼 i, a i)^2 + _
        push_cast; ring

lemma smooth (hL : 0 ≤ L) {D : ℝ} (f : (Fin m → I) → ℝ)
    (h : ∀ x y, f x - f y ≤ L * mismatch x y + D) :
    ∃ g : (Fin m → I) → ℝ, (∀ x y, g x - g y ≤ L * mismatch x y) ∧ ∀ x, |f x - g x| ≤ D := by
  let g x := ⨅ z, f z + L * mismatch x z
  have le (x z) : g x ≤ f z + L * mismatch x z :=
    ciInf_le (Set.finite_range _).bddBelow z
  refine ⟨g, fun x y => sub_le_comm.mp (le_ciInf (fun z => ?_)), fun x => ?_⟩
  · rw [sub_le_iff_le_add]
    refine (le x z).trans ?_
    rw [add_assoc, add_comm (L * _), ← mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mismatch_tri ..) hL)
  · have nonneg : g x ≤ f x := by simpa [mismatch_self] using le x x
    rw [abs_of_nonneg (sub_nonneg.mpr nonneg), sub_le_comm]
    exact le_ciInf (fun y => by linarith [h x y])

lemma sq_expect (a : I → ℝ) : (𝔼 i, a i)^2 ≤ 𝔼 i, (a i)^2 := by
  simpa using expect_mul_sq_le_sq_mul_sq univ a (fun _ => 1)

/-- Bounded differences concentration for functions that are Hölder
with respect to normalized Hamming distance. -/
lemma center_power {n C : ℝ} (hn : 0 < n) (hm : (m:ℝ) = n^4)
    (hC : 0 ≤ C) (f : (Fin m → I) → ℝ)
    (h : ∀ x y, |f x - f y| ≤ C * (Real.sqrt (mismatch x y) / n^2)) :
    ∃ a, (𝔼 x, |f x - a|) ≤ C / n + C / n := by
  let L := C / n^3
  have hL : 0 ≤ L := by unfold L; positivity
  have h' (x y) : f x - f y ≤ L * mismatch x y + C / n := by
    refine ((le_abs_self _).trans (h x y)).trans ?_
    calc
      _ = L * (Real.sqrt (mismatch x y) * n) := by unfold L; field_simp
      _ ≤ L * (mismatch x y + n^2) := by
        refine mul_le_mul_of_nonneg_left ?_ hL
        nlinarith [sq_nonneg (Real.sqrt (mismatch x y) - n),
          Real.sq_sqrt (mismatch_nonneg x y)]
      _ = _ := by rw [mul_add]; congr 1; unfold L; field_simp
  obtain ⟨g,hg,dev⟩ := smooth hL f h'
  let a := 𝔼 x, g x
  use a
  refine (expect_le_expect (fun x _ => abs_sub_le _ (g x) a)).trans ?_
  rw [expect_add_distrib]
  refine add_le_add (expect_le univ_nonempty (fun x _ => dev x)) ?_
  refine le_of_sq_le_sq ((sq_expect _).trans ?_) (by positivity)
  simp only [sq_abs]
  have v := var_power hL g hg
  rw [sq_dev, add_le_add_iff_left, hm] at v
  exact v.trans_eq (by unfold L; field_simp)

end OAI.NumberTheory.BSD.RADCOM.TPM

namespace Conjectures.Bsd

theorem ClosureConcentrationCenterPower : (by classical exact ∀ {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] {m : ℕ} {n C : ℝ}, 0 < n → (m : ℝ) = n ^ 4 → 0 ≤ C → ∀ f : (Fin m → I) → ℝ, (∀ x y : Fin m → I, |f x - f y| ≤ C * (Real.sqrt (∑ i : Fin m, if x i = y i then (0 : ℝ) else 1) / n ^ 2)) → ∃ a : ℝ, Finset.expect (Finset.univ : Finset (Fin m → I)) (fun x : Fin m → I => |f x - a|) ≤ C / n + C / n) := by
  classical
  intro I _ _ _ m n C hn hm hC f h
  have h' : ∀ x y : Fin m → I,
      |f x - f y| ≤ C * (Real.sqrt (OAI.NumberTheory.BSD.RADCOM.TPM.mismatch x y) / n ^ 2) := by
    intro x y
    have heq : (∑ i : Fin m, if x i = y i then (0 : ℝ) else 1) =
        OAI.NumberTheory.BSD.RADCOM.TPM.mismatch x y := by
      unfold OAI.NumberTheory.BSD.RADCOM.TPM.mismatch
      apply Finset.sum_congr rfl
      intro i hi
      by_cases e : x i = y i <;> simp [e]
    simpa [heq] using h x y
  obtain ⟨a, ha⟩ := OAI.NumberTheory.BSD.RADCOM.TPM.center_power hn hm hC f h'
  exact ⟨a, ha⟩

end Conjectures.Bsd
