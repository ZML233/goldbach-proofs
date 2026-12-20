import Conjectures.BenGreen.U4Dilation.Lift

/-! On a group of exponent p, summing a symmetric cocycle around a
p-cycle gives an integral potential whose coboundary is p times the
cocycle. The sequence of doubling defects determines the potential. -/

namespace GreenDilation
noncomputable section
open Finset
open scoped Classical

variable {I X Y : Type} [AddCommGroup X] [AddCommGroup Y]

private lemma four_terms (u : X → X → Y)
    (hs : ∀ x y, u x y = u y x)
    (hc : ∀ x y z, u x y + u (x+y) z = u x (y+z) + u y z)
    (x y a b : X) :
    u x y + u (x+y) (a+b) + u a b =
      u x a + u y b + u (x+a) (y+b) := by
  rw [hc, add_assoc, ← hc, hs y a, add_comm y a, hc a y b, ← add_assoc, add_left_comm y a b, ← hc x a]
  abel

lemma potential (p : ℕ) [Fact p.Prime] {E : Type} [AddCommGroup E] [Module (ZMod p) E]
    (u : E → E → I → ℤ) (H : ℕ) (hb : ∀ x y i, |u x y i| ≤ (H : ℤ))
    (hs : ∀ x y, u x y = u y x)
    (hc : ∀ x y z, u x y + u (x+y) z = u x (y+z) + u y z) :
    ∃ z : E → I → ℤ, (∀ x i, |z x i| ≤ (p : ℤ) * H) ∧
      ∀ x y, z x + z y = z (x+y) + (p : ℤ) • u x y := by
  let z (x : E) := ∑ t : ZMod p, u x (t • x)
  refine ⟨z, ?_, ?_⟩
  · intro x i
    simp only [z, Finset.sum_apply]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa [ZMod.card] using sum_le_sum (s := (univ : Finset (ZMod p))) (fun t _ => hb x (t • x) i)
  · intro x y
    let F (t : ZMod p) := u (t • x) (t • y)
    have h (t : ZMod p) : u x y + u (x+y) (t • (x+y)) + F t =
        u x (t • x) + u y (t • y) + F (t+1) := by
      simpa only [F, smul_add, add_smul, one_smul, add_comm (t • x) x,
        (add_comm (t • y) y)] using four_terms u hs hc x y (t • x) (t • y)
    have hsum := sum_congr (s₁ := univ) rfl (fun t _ => h t)
    have ht : ∑ t : ZMod p, F (t+1) = ∑ t, F t :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) F
    simp only [sum_add_distrib, sum_const, card_univ, ZMod.card, ht] at hsum
    rw [natCast_zsmul]
    exact (add_right_cancel hsum).symm.trans (add_comm _ _)

variable [Fintype I]

theorem defect_potential (p : ℕ) [Fact p.Prime] {E G : Type}
    [AddCommGroup E] [Module (ZMod p) E] [AddCommGroup G] [Module (ZMod p) G]
    (g : E → G) (v : I → G) (d : E → E → I)
    (hd : ∀ x y, v (d x y) = g x + g y - g (x+y)) (hv : Function.Injective v)
    (hp : height (Fintype.card I) < p) :
    ∃ (z : E → I → ℤ) (u : I → I → ℤ) (π : (I → ℤ) →+ G),
      (∀ x i, |z x i| ≤ (p : ℤ) * height (Fintype.card I)) ∧
      (∀ a i, |u a i| ≤ (height (Fintype.card I) : ℤ)) ∧
      (∀ a, π (u a) = v a) ∧
      ∀ x y, z x + z y = z (x+y) + (p : ℤ) • u (d x y) := by
  obtain ⟨u, π, hb, hπ, hq⟩ := integer_model p v hp
  have hs (x y : E) : u (d x y) = u (d y x) := by
    congr 1
    apply hv
    rw [hd, hd, add_comm x y, add_comm (g x)]
  have hc (x y a : E) :
      u (d x y) + u (d (x+y) a) = u (d x (y+a)) + u (d y a) := by
    apply hq
    simp only [hd, add_assoc]
    abel
  obtain ⟨z, hz, he⟩ := potential p (fun x y => u (d x y)) _
    (fun x y => hb (d x y)) hs hc
  exact ⟨z, u, π, hz, hb, hπ, he⟩

/- If two inputs give the same doubling digits for k steps, their
potential difference gets multiplied by 2^k. -/
omit [Fintype I] in
private lemma same_digits (z : X → I → ℤ) (d : X → I) (u : I → I → ℤ)
    (hd : ∀ x, z x + z x = z (2 • x) + u (d x)) (x y : X) (k : ℕ)
    (h : ∀ i : ℕ, i < k → d ((2 ^ i : ℕ) • x) = d ((2 ^ i : ℕ) • y)) (j : I) :
    (2 : ℤ)^k * (z x j - z y j) =
      z ((2 ^ k : ℕ) • x) j - z ((2 ^ k : ℕ) • y) j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih (fun i hi => h i (by omega)), pow_succ', mul_smul, mul_smul]
    have hx := congrFun (hd ((2 ^ k : ℕ) • x)) j
    have hy := congrFun (hd ((2 ^ k : ℕ) • y)) j
    rw [h k (by omega)] at hx
    simp only [Pi.add_apply] at hx hy
    omega

def steps (p : ℕ) := 2 * Nat.clog 2 p + 1

theorem potential_count [Fintype X] (p H : ℕ) (hH : H < p)
    (z : X → I → ℤ) (d : X → I) (u : I → I → ℤ)
    (hb : ∀ x i, |z x i| ≤ (p : ℤ) * H)
    (hd : ∀ x, z x + z x = z (2 • x) + u (d x)) :
    (univ.image z).card ≤ (Fintype.card I) ^ steps p := by
  let code (x : X) (i : Fin (steps p)) := d ((2 ^ i.val : ℕ) • x)
  have hcode (x y : X) (he : code x = code y) : z x = z y := by
    have hbig : 2 * ((p : ℤ) * H) < 2 ^ steps p := by
      have h := Nat.le_pow_clog (by decide : 1 < 2) p
      have hh : p * H < (2 ^ Nat.clog 2 p)^2 :=
        (Nat.mul_lt_mul_of_pos_left hH (by omega)).trans_le
          (by rw [sq]; exact Nat.mul_le_mul h h)
      unfold steps
      rw [pow_succ', mul_comm 2 (Nat.clog 2 p), pow_mul]
      exact_mod_cast Nat.mul_lt_mul_of_pos_left hh (by decide : 0 < 2)
    funext j
    have heq := same_digits z d u hd x y (steps p) (fun i hi =>
      congrFun he ⟨i, hi⟩) j
    by_contra hn
    have h1 : (1 : ℤ) ≤ |z x j - z y j| :=
      Int.add_one_le_of_lt (abs_pos.mpr (sub_ne_zero.mpr hn))
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℤ) ≤ 2 ^ steps p by positivity)
    rw [mul_one] at h2
    have ha := abs_le.mp (hb ((2 ^ steps p : ℕ) • x) j)
    have hb' := abs_le.mp (hb ((2 ^ steps p : ℕ) • y) j)
    have hi : 2 ^ steps p ≤ |z ((2 ^ steps p : ℕ) • x) j - z ((2 ^ steps p : ℕ) • y) j| := by
      rw [← heq, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ steps p)]
      exact h2
    have h3 := abs_le.mpr (show -(2 * ((p : ℤ) * H)) ≤
        z ((2 ^ steps p : ℕ) • x) j - z ((2 ^ steps p : ℕ) • y) j ∧
        z ((2 ^ steps p : ℕ) • x) j - z ((2 ^ steps p : ℕ) • y) j ≤
          2 * ((p : ℤ) * H) by omega)
    exact hbig.not_ge (hi.trans h3)
  have hcomp : (univ.image z).card ≤ (univ.image code).card := by
    apply Finset.card_le_card_of_surjOn (fun w => z (Function.invFun code w))
    intro t ht
    obtain ⟨x, _, rfl⟩ := mem_image.mp ht
    exact ⟨code x, mem_image_of_mem code (mem_univ x),
      hcode _ _ (Function.invFun_eq ⟨x, rfl⟩)⟩
  exact hcomp.trans ((card_le_univ _).trans_eq (by simp))

end
end GreenDilation
