import Conjectures.Goldbach.FctBalanced.Entries

/-
SPDX-License-Identifier: Apache-2.0
Valuations of the two factors of the cube coordinate. Two evaluations
of the monic polynomial keep track of all roots of negative valuation.
-/
noncomputable section
namespace SquareProfile
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Real Finset

variable {p : ℕ} [Fact p.Prime] {Y a e i : PadicAlgCl p}
    {x y n h k b z w : ℝ}

lemma v4 (h2 : VExact p (2 : PadicAlgCl p) w) : VExact p (4 : PadicAlgCl p) (2*w) :=
  align (h2.pow 2) (by norm_num) (by norm_num)

lemma v27 (h3 : VExact p (3 : PadicAlgCl p) z) : VExact p (27 : PadicAlgCl p) (3*z) :=
  align (h3.pow 3) (by norm_num) (by norm_num)

lemma vA_small (h2 : VExact p (2 : PadicAlgCl p) w) (hw : 0 ≤ w)
    (ha : VExact p a h) (hl : 2*h < w) : VExact p (A a) (2*h) := by
  have hh : VExact p (a^2) (2*h) := by simpa using ha.pow 2
  exact (hh.sub_of_lt (h2.mul ha).bound (by linarith)).add_of_lt h2.bound hl

lemma vA_large (h2 : VExact p (2 : PadicAlgCl p) w)
    (ha : VExact p a h) (hl : w < 2*h) (hh : 0 < h) : VExact p (A a) w := by
  rw [A,add_comm]
  apply h2.add_of_lt ((ha.pow 2).bound.sub_min (h2.mul ha).bound)
  rw [lt_min_iff]
  push_cast
  constructor <;> linarith

lemma vA_int (ha : VBound p a 0) : VBound p (A a) 0 := by
  have h2 : VBound p (2 : PadicAlgCl p) 0 := by simpa using numer (p:=p) 2
  exact (((ha.pow 2).mono (by simp)).sub ((h2.mul ha).mono (by simp))).add h2

lemma vB_int (ha : VBound p a 0) : VBound p (B a) 0 := by
  have h4 : VBound p (4 : PadicAlgCl p) 0 := by simpa using numer (p:=p) 4
  have h27 : VBound p (27 : PadicAlgCl p) 0 := by simpa using numer (p:=p) 27
  exact ((h4.mul (ha.pow 3)).mono (by simp)).sub ((h27.mul (vA_int ha)).mono (by simp))

lemma vB_left (h2 : VExact p (2 : PadicAlgCl p) w) (h3 : VExact p (3 : PadicAlgCl p) z)
    (ha : VExact p a h) (hA : VExact p (A a) k) (hl : 2*w+3*h < 3*z+k) :
    VExact p (B a) (2*w+3*h) := by
  have hv := (v4 h2).mul (ha.pow 3)
  push_cast at hv
  exact hv.sub_of_lt ((v27 h3).mul hA).bound hl

lemma vB_right (h2 : VExact p (2 : PadicAlgCl p) w) (h3 : VExact p (3 : PadicAlgCl p) z)
    (ha : VExact p a h) (hA : VExact p (A a) k) (hl : 3*z+k < 2*w+3*h) :
    VExact p (B a) (3*z+k) := by
  have hv := (v4 h2).mul (ha.pow 3)
  push_cast at hv
  rw [B,sub_eq_add_neg,add_comm]
  exact ((v27 h3).mul hA).neg.add_of_lt hv.bound hl

lemma vB_lower (h2 : VExact p (2 : PadicAlgCl p) w) (h3 : VExact p (3 : PadicAlgCl p) z)
    (ha : VExact p a h) (hA : VExact p (A a) k) (hB : VExact p (B a) b) :
    min (2*w+3*h) (3*z+k) ≤ b := by
  apply hB.bound_iff.mp
  simpa [B] using ((v4 h2).mul (ha.pow 3)).bound.sub_min ((v27 h3).mul hA).bound

lemma vA_unit (ha : VExact p a 0) (hy : 0 < y)
    (u : Entry Y x y n) (v : Point Y a e)
    (h2 : VExact p (2 : PadicAlgCl p) w) (h3 : VExact p (3 : PadicAlgCl p) z)
    (hw : w = 1 ∨ (w = 0 ∧ z = 1)) : VExact p (1-a) 0 := by
  have hA := val ((v.ne u.cube.val.ne).1)
  have hB := val ((v.ne u.cube.val.ne).2)
  have he := equation u v ha hA hB
  have hn := (u.at_y hy).2
  rcases hw with hw|⟨hw,hz⟩
  · have hk := hA.unique (vA_small h2 (by linarith) ha (by linarith))
    have hz0 : z = 0 := by
      have he₂ := h2.unique VExact.two
      have hp₂ : p = 2 := by split at he₂ <;> first | assumption | linarith
      have h := h3.unique threes
      rw [ite_eq_right (by omega : p ≠ 3)] at h
      exact h
    have hb := hB.unique (vB_right h2 h3 ha hA (by linarith))
    linarith
  have hk : 0 < padVal (A a) := by
    have hh := hA.bound_iff.mp (vA_int ha.bound)
    by_contra! hd
    have hb := hB.unique (vB_left h2 h3 ha hA (by linarith))
    linarith
  have hsq := VExact.one.sub_of_lt hA.bound hk
  rw [A_sq,show 1-((a-1)^2+1)= -((1-a)^2) by ring] at hsq
  have he := hsq.neg
  rw [neg_neg] at he
  simpa using he.of_pow (by decide)

lemma neg_product {a e : Index → PadicAlgCl p} (u : Entry Y x y n) (f : Family Y a e)
    (hy : 0 < y)
    (h2 : VExact p (2 : PadicAlgCl p) w) (h3 : VExact p (3 : PadicAlgCl p) z)
    (hw : w = 1 ∨ (w = 0 ∧ z = 1)) :
    ∑ j, min 0 (padVal (a j)) = -y := by
  have hval (j) : VExact p (1-a j) (min 0 (padVal (a j))) := by
    have ha := val (f.pt j).nz
    by_cases he : 0 = padVal (a j)
    · rw [← he,min_self]
      rw [← he] at ha
      exact vA_unit ha hy u (f.pt j) h2 h3 hw
    exact VExact.one.sub_of_ne ha he
  have hn := (u.at_y hy).2
  have hp : p ≠ 23 := by
    intro hp
    have he₂ := h2.unique VExact.two
    have he₃ := h3.unique threes
    norm_num [hp] at he₂ he₃
    rcases hw with h|⟨h,_⟩ <;> linarith
  have h23 : VExact p (23 : PadicAlgCl p) 0 := by
    simpa [hp] using VExact.prime (p:=p) (by decide : Nat.Prime 23)
  have hu := u.cube.val.mul (prod_val univ fun j => (hval j).ne)
  rw [f.plus, show Y - A 1 * B 1^3 = (23:PadicAlgCl p)^3+Y by unfold B A; ring] at hu
  have hv := (h23.pow 3).add_of_lt u.cube.val.bound (by simp; linarith)
  have hh := hu.unique hv
  simp_rw [show ∀ j, padVal (1-a j) = min 0 (padVal (a j)) from fun j => (hval j).log_eq] at hh
  linarith

end SquareProfile
end
