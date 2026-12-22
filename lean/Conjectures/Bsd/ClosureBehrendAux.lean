import Mathlib
-- Behrend's sphere in carry-free digits, as suggested in the task and
-- the published ClosureBehrendPrimeCyclic construction. We use equality
-- in the coordinatewise bound for the square of a convex combination.
open Finset Behrend
namespace DigitSphere

theorem small {n d : ℕ} (x : Fin n → ℕ) (hx : ∀ i, x i < d) :
    Behrend.map d x < d^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_right d (ih (x ∘ Fin.succ) (fun i => hx _))
    rw [Behrend.map_succ',pow_succ]
    rw [Nat.succ_mul] at h
    have := hx 0
    omega

theorem tight {x y z a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a*x+b*y = (a+b)*z) :
    (a+b) * z^2 ≤ a*x^2+b*y^2 ∧
    ((a+b)*z^2 = a*x^2+b*y^2 → x = y) := by
  have e : (a:ℤ)*x+b*y = (a+b:ℤ)*z := by exact_mod_cast h
  have he : ((a:ℤ)+b)*(a*(x:ℤ)^2+b*(y:ℤ)^2-(a+b:ℤ)*z^2) =
      a*b*((x:ℤ)-y)^2 := by
    linear_combination ((a:ℤ)*x+b*y+(a+b:ℤ)*z)*e
  constructor
  · have p : 0 ≤ (a:ℤ)*(x:ℤ)^2+b*(y:ℤ)^2-(a+b:ℤ)*z^2 := by
      apply nonneg_of_mul_nonneg_right _ (show (0:ℤ) < a+b by positivity)
      rw [he]
      positivity
    exact_mod_cast sub_nonneg.mp p
  · intro heq
    have tt : ((a:ℤ)+b)*z^2 = (a:ℤ)*(x:ℤ)^2+b*(y:ℤ)^2 := by exact_mod_cast heq
    rw [tt,sub_self,mul_zero] at he
    by_contra hne
    have hn : (x:ℤ)-y ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    exact (by positivity : (0:ℤ) < a*b*((x:ℤ)-y)^2).ne he

end DigitSphere
open Finset Behrend DigitSphere

theorem Conjectures.Bsd.ClosureBehrendAux : (by classical exact ∀ (n d p : ℕ), (8 * d) ^ n ≤ p → ∃ s : Finset (ZMod p), (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ 8 → (a : ZMod p) * x + b * y = (a + b) * z → x = y) ∧ (d : ℝ) ^ n / ((n : ℕ) * (d : ℝ) ^ 2) ≤ (s.card : ℝ)) := by
  intro n d p hp
  obtain ⟨k,hk⟩ := exists_large_sphere n d
  let f : (Fin n → ℕ) → ZMod p := fun x => ↑(Behrend.map (8*d) x)
  have inj : Set.InjOn f {x | ∀ i, x i < 8*d} := by
    intro x hx y hy h
    have u := congrArg ZMod.val h
    unfold f at u
    rw [ZMod.val_natCast_of_lt ((small x hx).trans_le hp),
        ZMod.val_natCast_of_lt ((small y hy).trans_le hp)] at u
    exact Behrend.map_injOn hx hy u
  refine ⟨(sphere n d k).image f,?_,?_⟩
  · intro _ hx' _ hy' _ hz' a b ha hb hab he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hx'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hy'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hz'
    have lift (u v : Fin n → ℕ) (hu : u ∈ sphere n d k) (hv : v ∈ sphere n d k) :
        ∀ i, (a • u + b • v) i < 8*d := by
      intro i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_right d hab)
      rw [Nat.add_mul]
      exact Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left (mem_box.mp (sphere_subset_box hu) i) ha)
        (Nat.mul_lt_mul_of_pos_left (mem_box.mp (sphere_subset_box hv) i) hb)
    have hv : a • x + b • y = a • z + b • z := by
      refine inj (lift x y hx hy) (lift z z hz hz) ?_
      simpa only [f,map_add,map_nsmul,smul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_id,
        right_distrib] using he
    have r (i : Fin n) := tight ha hb (x:=x i) (y:=y i) (z:=z i) (by
      simpa [Nat.add_mul] using congrFun hv i)
    have sum : (∑ i, (a+b)*z i^2) = ∑ i, (a*x i^2+b*y i^2) := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,(mem_filter.mp hx).2,
        (mem_filter.mp hy).2,(mem_filter.mp hz).2,Nat.add_mul]
    congr 1
    exact funext fun i => (r i).2 ((sum_eq_sum_iff_of_le (fun j _ => (r j).1)).mp sum i
      (mem_univ _))
  · rw [card_image_of_injOn (inj.mono (by
      intro x hx i
      have := mem_box.mp (sphere_subset_box hx) i
      omega))]
    push_cast at hk
    exact hk
