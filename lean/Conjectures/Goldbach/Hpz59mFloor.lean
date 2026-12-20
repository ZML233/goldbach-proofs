import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

namespace RationalMoments

private def atom (u m x : ℚ) : ℚ := if x = u then m else 0

private theorem atom_mass (I : Finset ℚ) {u : ℚ} (hu : u ∈ I) (m : ℚ) (k : ℕ) :
    ∑ x ∈ I, atom u m x * x^k = m*u^k := by
  simp [atom,ite_mul,hu]

private def table (u v z A B x : ℚ) : ℚ := atom 0 z x + atom u A x + atom v B x

private theorem match_three {I : Finset ℚ} {u v : ℚ} (hz : 0 ∈ I) (hu : u ∈ I)
    (hv : v ∈ I) (pu : 0 < u) (uv : u < v) (m : ℕ → ℚ)
    (k : ℕ) (hk : k ≤ 2) :
    (∑ x ∈ I, table u v (m 0 - ((u+v)*m 1 - m 2)/(u*v))
      ((v*m 1 - m 2)/(u*(v-u))) ((m 2 - u*m 1)/(v*(v-u))) x * x^k) = m k := by
  have pv := pu.trans uv
  have hgap := sub_pos.mpr uv
  simp only [table,add_mul,sum_add_distrib,atom_mass I hz,atom_mass I hu,atom_mass I hv]
  have hh : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases hh with rfl | rfl | rfl <;> norm_num <;> field_simp <;> ring

private theorem bounds {I : Finset ℚ} {a b : ℚ} {f : ℚ → ℚ} (pa : 0 < a)
    (hs : ∀ x ∈ I, x=0 ∨ a ≤ x ∧ x ≤ b) (hf : ∀ x ∈ I, 0 ≤ f x) :
    a * (∑ x ∈ I, f x * x^1) ≤ (∑ x ∈ I, f x * x^2) ∧
    (∑ x ∈ I, f x * x^2) ≤ b * (∑ x ∈ I, f x * x^1) := by
  rw [mul_sum,mul_sum]
  constructor
  · apply sum_le_sum
    intro x hx
    rcases hs x hx with rfl | ⟨h,_⟩
    · simp
    · have t := mul_nonneg (mul_nonneg (hf x hx) (pa.le.trans h)) (sub_nonneg.mpr h)
      linarith
  · apply sum_le_sum
    intro x hx
    rcases hs x hx with rfl | ⟨h,k⟩
    · simp
    · have t := mul_nonneg (mul_nonneg (hf x hx) (pa.le.trans h)) (sub_nonneg.mpr k)
      linarith

private theorem integral (I : Finset ℚ) (w : ℚ → ℚ) (u v : ℚ) :
    (∑ x ∈ I, w x * ((x-u)*(x-v))) =
    u*v * (∑ x ∈ I, w x * x^0) - ((u+v)*(∑ x ∈ I, w x * x^1) - ∑ x ∈ I, w x * x^2) := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

end RationalMoments

open RationalMoments

theorem Conjectures.Goldbach.Hpz59mFloor : (by
  classical
  exact
    ∀ (I : Finset ℚ) (a b : ℚ) (f : ℚ → ℚ),
      0 ∈ I → a ∈ I → b ∈ I → 0 < a → a < b →
      (∀ x ∈ I, x = 0 ∨ (a ≤ x ∧ x ≤ b)) → (∀ x ∈ I, 0 ≤ f x) →
      let M := fun (w : ℚ → ℚ) (k : ℕ) => ∑ x ∈ I, w x * x^k
      let ok := fun w : ℚ → ℚ => (∀ x ∈ I, 0 ≤ w x) ∧ ∀ k : ℕ, k ≤ 2 → M w k = M f k
      let B := fun u v : ℚ => M f 0 - ((u+v)*M f 1 - M f 2)/(u*v)
      (∀ w, ok w → max 0 (B a b) ≤ w 0) ∧
      ∃ w, ok w ∧ w 0 = max 0 (B a b)) := by
  intro I a b f hz ha hb pa ab hs hf M ok B
  have pb := pa.trans ab
  have pab := mul_pos pa pb
  have pg := sub_pos.mpr ab
  have moments : a*M f 1 ≤ M f 2 ∧ M f 2 ≤ b*M f 1 := bounds pa hs hf
  constructor
  · intro w h
    have hsum : (∑ x ∈ I, w x * ((x-a)*(x-b))) ≤ a*b*w 0 := by
      calc
        _ ≤ ∑ x ∈ I, atom 0 (a*b*w 0) x * x^0 := by
          apply sum_le_sum
          intro x hx
          rcases hs x hx with rfl | ⟨hl,hu⟩
          · simp [atom]; exact le_of_eq (by ring)
          · have hn := mul_nonpos_of_nonneg_of_nonpos (h.1 x hx)
              (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) (sub_nonpos.mpr hu))
            simpa [atom,(pa.trans_le hl).ne'] using hn
        _ = a*b*w 0 := by rw [atom_mass I hz]; simp
    rw [integral] at hsum
    change a*b*M w 0 - ((a+b)*M w 1 - M w 2) ≤ a*b*w 0 at hsum
    rw [h.2 0 (by decide),h.2 1 (by decide),h.2 2 (by decide)] at hsum
    refine max_le (h.1 0 hz) ?_
    dsimp only [B]
    apply (sub_le_comm.mp ?_)
    apply (le_div_iff₀ pab).mpr
    linarith
  · let A := (b*M f 1 - M f 2)/(a*(b-a))
    let C := (M f 2-a*M f 1)/(b*(b-a))
    have a0 : 0 ≤ A := div_nonneg (sub_nonneg.mpr moments.2) (mul_pos pa pg).le
    have c0 : 0 ≤ C := div_nonneg (sub_nonneg.mpr moments.1) (mul_pos pb pg).le
    let g := table a b (B a b) A C
    have he : ∀ k ≤ 2, M g k = M f k := fun k hk =>
      match_three hz ha hb pa ab (M f) k hk
    have h0 : g 0 = B a b := by simp [g,table,atom,pa.ne,pb.ne]
    have hpos : ∀ x : ℚ, x ≠ 0 → 0 ≤ g x := by
      intro x hn
      simp only [g,table,atom,ite_eq_right hn,zero_add]
      split_ifs <;> positivity
    rcases le_or_gt 0 (B a b) with h | h
    · rw [max_eq_right h]
      refine ⟨g,⟨?_,he⟩,h0⟩
      intro x _
      by_cases e : x=0
      · rwa [e,h0]
      exact hpos _ e
    · rw [max_eq_left h.le]
      let u := -B a b
      let v := f 0
      have hu : 0 < u := neg_pos.mpr h
      have hv : 0 ≤ v := hf 0 hz
      have hd := add_pos_of_pos_of_nonneg hu hv
      let w := fun x => (u*f x + v*g x)/(u+v)
      have hw : w 0 = 0 := by
        dsimp only [w]
        rw [h0]
        dsimp [u,v]
        ring
      refine ⟨w,⟨?_,?_⟩,hw⟩
      · intro x hx
        by_cases e : x=0
        · rw [e,hw]
        exact div_nonneg (add_nonneg (mul_nonneg hu.le (hf x hx))
          (mul_nonneg hv (hpos x e))) hd.le
      · intro k hk
        calc
          M w k = (u*M f k + v*M g k)/(u+v) := by
            dsimp only [M,w]
            rw [mul_sum,mul_sum,← sum_add_distrib]
            simp only [div_eq_mul_inv]
            rw [sum_mul]
            exact sum_congr rfl fun x _ => by ring
          _ = M f k := by rw [he k hk]; field_simp
