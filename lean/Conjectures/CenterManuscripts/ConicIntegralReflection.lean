import Mathlib

theorem Conjectures.CenterManuscripts.ConicIntegralReflection : (by
  classical
  exact let V := ℤ × ℤ × ℤ; let H := fun x : V => max |x.1| (max |x.2.1| |x.2.2|); let B := fun a x y : V => a.1*x.1*y.1+a.2.1*x.2.1*y.2.1+a.2.2*x.2.2*y.2.2; let Q := fun a x : V => B a x x; let S := fun a : V => |a.1| + |a.2.1| + |a.2.2|; let R := fun a x z : V => (Q a z*x.1-2*B a x z*z.1,Q a z*x.2.1-2*B a x z*z.2.1,Q a z*x.2.2-2*B a x z*z.2.2); ∀ a x z : V, x ≠ 0 → Q a x = 0 → Q a z ≠ 0 → R a x z ≠ 0 ∧ Q a (R a x z) = 0 ∧ H (R a x z) ≤ 3*S a*H z^2*H x) := by
  intro V H B Q S R a x z hx hq hz
  refine ⟨?_,?_,?_⟩
  · intro hr
    have e : B a (R a x z) z = -(Q a z * B a x z) := by unfold R Q B; ring
    rw [hr] at e
    have h : B a x z = 0 := by
      have h0 : B a 0 z = 0 := by simp [B]
      rw [h0,eq_comm,neg_eq_zero] at e
      exact (mul_eq_zero.mp e).resolve_left hz
    apply hx
    have h1 := congrArg Prod.fst hr
    have h2 := congrArg (fun v : V => v.2.1) hr
    have h3 := congrArg (fun v : V => v.2.2) hr
    simp [R,h,hz] at h1 h2 h3
    exact Prod.ext h1 (Prod.ext h2 h3)
  · calc
      _ = Q a z ^ 2 * Q a x := by unfold R Q B; ring
      _ = 0 := by rw [hq,mul_zero]
  · have hn (u : V) : 0 ≤ H u := le_trans (abs_nonneg _) (le_max_left _ _)
    have hh (u : V) : |u.1| ≤ H u ∧ |u.2.1| ≤ H u ∧ |u.2.2| ≤ H u :=
      ⟨le_max_left _ _,le_trans (le_max_left _ _) (le_max_right _ _),le_trans (le_max_right _ _) (le_max_right _ _)⟩
    have hb (u : V) : |B a u z| ≤ S a * H u * H z := by
      have hu := hn u
      have ht := hn z
      unfold B S
      simp only [add_mul]
      apply le_trans (abs_add_le _ _)
      apply add_le_add
      · apply le_trans (abs_add_le _ _)
        apply add_le_add
        · rw [abs_mul,abs_mul]; gcongr; exacts [(hh u).1,(hh z).1]
        · rw [abs_mul,abs_mul]; gcongr; exacts [(hh u).2.1,(hh z).2.1]
      · rw [abs_mul,abs_mul]; gcongr; exacts [(hh u).2.2,(hh z).2.2]
    have f (r s : ℤ) (hr : |r| ≤ H x) (hs : |s| ≤ H z) :
        |Q a z*r-2*B a x z*s| ≤ 3*S a*H z^2*H x := by
      have h1 := hn z
      have h2 := hn x
      have h3 : 0 ≤ S a := by unfold S; positivity
      apply le_trans (abs_sub _ _)
      rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<2)]
      calc
        _ ≤ S a*H z*H z*H x+2*(S a*H x*H z)*H z := by
          unfold Q
          gcongr <;> first | exact hb z | exact hb x
        _ = _ := by ring
    exact max_le (f _ _ (hh x).1 (hh z).1) (max_le (f _ _ (hh x).2.1 (hh z).2.1) (f _ _ (hh x).2.2 (hh z).2.2))
