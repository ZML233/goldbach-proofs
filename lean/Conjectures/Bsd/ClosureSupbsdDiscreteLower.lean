import Mathlib
open Finset
namespace DLower
lemma powstep (x y : ℝ) (h : 0 ≤ y) (g : y ≤ x) (n : ℕ) :
    x^(n+1) - y^(n+1) ≤ ((n:ℝ)+1)*x^n*(x-y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h g (n+1)) (sub_nonneg.mpr g)
    have hp := mul_le_mul_of_nonneg_left ih (h.trans g)
    push_cast
    rw [show x^(n+1+1)=x*x^(n+1) by ring,show y^(n+1+1)=y^(n+1)*y by ring]
    rw [pow_succ x n] at *
    linarith
lemma rect (r k : ℕ) (hk : 0 < k) (a : ℝ) (ha : a ≤ 1) :
    (1 / ((r:ℝ)+1)) * max a 0 ^ (r+1) - 1 / (k:ℝ) ≤
      expect univ (fun i : Fin k => max (a - ((i.val:ℝ)+1)/k) 0 ^ r) := by
  let x := fun i : ℕ => max (a-(i:ℝ)/k) 0
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have rp : 0 < (r:ℝ)+1 := by positivity
  have h (i : ℕ) : x i ^ (r+1) - x (i+1) ^ (r+1) ≤
      ((r:ℝ)+1) * x i ^ r / k := by
    have e : x (i+1) = max (a-(i:ℝ)/k-1/k) 0 := by
      unfold x
      push_cast
      rw [add_div,sub_add_eq_sub_sub]
    have hp : 0 ≤ (1:ℝ)/k := by positivity
    have hle : x (i+1) ≤ x i := by
      rw [e]
      exact max_le_max (sub_le_self _ hp) le_rfl
    have d : x i - x (i+1) ≤ 1/(k:ℝ) := by
      rw [e,sub_le_iff_le_add]
      refine max_le ?_ ?_ <;> linarith [le_max_left (a-(i:ℝ)/k-1/k) 0,le_max_right (a-(i:ℝ)/k-1/k) 0]
    have nx : 0 ≤ x i := le_max_right _ _
    refine (powstep _ _ (le_max_right _ _) hle r).trans ?_
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left d (show 0 ≤ ((r:ℝ)+1) * x i ^ r by positivity)
  have sum := sum_le_sum (s := range k) (fun i _ => h i)
  rw [sum_range_sub' (fun i => x i ^ (r+1)) k, ← Finset.sum_div, ← mul_sum] at sum
  have zero : x k = 0 := by simp [x, kp.ne', sub_nonpos.mpr ha]
  have start : x 0 = max a 0 := by simp [x]
  have shift := sum_range_sub (fun i => x i ^ r) k
  rw [sum_sub_distrib,zero,start] at shift
  rw [zero,start,zero_pow (by omega : r+1 ≠ 0),sub_zero] at sum
  have h0 : max a 0 ^ r ≤ 1 := pow_le_one₀ (le_max_right _ _) (max_le ha zero_le_one)
  have h1 : 0 ≤ (0:ℝ)^r := by positivity
  have hb : (∑ i ∈ range k, x i ^ r) ≤ (∑ i ∈ range k, x (i+1)^r) + 1 := by linarith
  have he : (k:ℝ) * expect univ (fun i : Fin k => max (a - ((i.val:ℝ)+1)/k) 0 ^ r) =
      ∑ i ∈ range k, x (i+1)^r := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [x] using Fintype.card_mul_expect (fun i : Fin k => max (a - ((i.val:ℝ)+1)/k) 0 ^ r)
  rw [← he] at hb
  rw [le_div_iff₀ kp] at sum
  generalize expect univ (fun i : Fin k => max (a - ((i.val:ℝ)+1)/k) 0 ^ r) = v at hb ⊢
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hb rp.le]
noncomputable section
open scoped Classical
def score {α : Type*} [Fintype α] {k : ℕ} (j : α → Fin k) : ℝ :=
  1 - ∑ i, ((j i).val + 1 : ℝ) / k
def avg (α : Type*) [Fintype α] (r k : ℕ) : ℝ :=
  expect univ (fun j : α → Fin k => max (score j) 0 ^ r)
lemma step (α : Type*) [Fintype α] (r k : ℕ) (hk : 0 < k) :
    (1/((r:ℝ)+1))*avg α (r+1) k - 1/k ≤ avg (Option α) r k := by
  letI : NeZero k := ⟨hk.ne'⟩
  let e : (Option α → Fin k) ≃ Fin k × (α → Fin k) := Equiv.piOptionEquivProd
  let F := fun p : Fin k × (α → Fin k) => max (score p.2 - ((p.1.val:ℝ)+1)/k) 0 ^ r
  have he : avg (Option α) r k = expect univ F := by
    unfold avg
    refine Eq.trans ?_ (Fintype.expect_equiv e (fun j => max (score j) 0 ^ r) F ?_)
    · apply expect_congr
      · exact congrArg (@Finset.univ (Option α → Fin k)) (Subsingleton.elim _ _)
      · intros; rfl
    intro j
    change max (score j) 0 ^ r = max (score (fun i : α => j (some i)) - (((j none).val:ℝ)+1)/k) 0 ^ r
    unfold score
    rw [Fintype.sum_option]
    congr 2
    ring
  rw [he, ← univ_product_univ,expect_product,expect_comm]
  have h := expect_le_expect (s := univ) (fun (j : α → Fin k) _ =>
    rect r k hk (score j) (sub_le_self _ (sum_nonneg fun _ _ => by positivity)))
  rw [expect_sub_distrib,← mul_expect,Fintype.expect_const] at h
  exact h

def Good (α : Type*) [Fintype α] := ∀ r k : ℕ, 0 < k →
  (r.factorial:ℝ) / ((Fintype.card α+r).factorial:ℝ) - (Fintype.card α:ℝ)/k ≤ avg α r k
lemma main (ι : Type*) [Fintype ι] : Good ι := by
  refine Fintype.induction_empty_option (P := Good) ?_ ?_ ?_ ι
  · intro α β _ e ih r k hk
    letI := Fintype.ofEquiv β e.symm
    have h := ih r k hk
    rw [Fintype.card_congr e] at h
    refine h.trans_eq ?_
    unfold avg
    refine Fintype.expect_equiv (Equiv.arrowCongr e (Equiv.refl _)) _ _ ?_
    intro j
    unfold score
    congr 3
    apply Fintype.sum_equiv e
    intro a
    simp
  · intro r k hk
    have h : (r.factorial:ℝ) ≠ 0 := by positivity
    simp [avg,score,h,Fintype.expect_const]
  · intro α _ ih r k hk
    refine le_trans ?_ (step α r k hk)
    have h := mul_le_mul_of_nonneg_left (ih (r+1) k hk) (by positivity : 0 ≤ (1:ℝ)/(r+1))
    rw [Fintype.card_option,show Fintype.card α + 1 + r = Fintype.card α + (r+1) by omega]
    rw [Nat.factorial_succ] at h
    push_cast at *
    refine le_trans ?_ (sub_le_sub h (le_refl _))
    have hkp : (0:ℝ) < k := by exact_mod_cast hk
    have hp : (0:ℝ) < ((Fintype.card α+(r+1)).factorial:ℝ) := by positivity
    field_simp
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (Nat.cast_nonneg (α := ℝ) (Fintype.card α))) hp.le]
end
end DLower

theorem Conjectures.Bsd.ClosureSupbsdDiscreteLower : (by classical exact ∀ (ι : Type*) [Fintype ι] [DecidableEq ι] (r k : ℕ), 0 < r → 0 < k → (r.factorial : ℝ) / ((Fintype.card ι + r).factorial : ℝ) - r * (Fintype.card ι : ℝ) / k ≤ (Finset.expect Finset.univ (fun j : ι → Fin k => max (1 - ∑ i, ((j i).val + 1 : ℝ) / k) 0 ^ r))) := by
  intro ι _ dec r k hr hk
  have de : dec = Classical.typeDecidableEq ι := Subsingleton.elim _ _
  subst dec
  have h := DLower.main ι r k hk
  refine le_trans (sub_le_sub le_rfl (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg k))) h
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hr)
