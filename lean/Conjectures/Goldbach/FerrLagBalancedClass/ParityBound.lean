import Conjectures.Goldbach.FerrLagBalancedClass.ParityPrimitive
import Conjectures.Goldbach.FerrLagBalancedClass.ParityMean

namespace LagBalanced.Cert
open Finset GoldbachLiLiuPackedHead GoldbachLiLiuCanonicalPrefix
open GoldbachLiLiuStationaryHeadArithmetic GoldbachLiLiuFourier GoldbachLiLiuResidueLimits
open GBLin.AliasPack LagBalanced.Quartic


noncomputable def X (q : ℕ) :=
  (prim4 Fxy q + prim4 Fsix q) / (q.totient : ℝ)^2
noncomputable def K (q : ℕ) :=
  (27/20) * (2 * prim q 1 + prim4 Ftwo q) / (q.totient : ℝ)^2

variable {q : ℕ}

theorem avg_mod (ho : Odd q) (a : ℕ) : avg q (a % q) = avg q a := by
  let : NeZero q := ⟨ho.pos.ne'⟩
  rw [avg_eq_sum (h := E q) rfl, avg_eq_sum (h := E q) rfl, ZMod.natCast_mod]

theorem times_mem (ho : Odd q) {a c : ℕ} (hc : c.Coprime q)
    (ha : a ∈ openNumerators q) : c*a % q ∈ openNumerators q := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ ho.pos), ?_⟩
  change Nat.gcd (c * a % q) q = 1
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  exact hc.mul_left (mem_filter.mp ha).2

theorem mul_open (ho : Odd q) {c : ℕ} (hc : c.Coprime q) (f : ℕ → ℝ) :
    (∑ a ∈ openNumerators q, f (c*a % q)) = ∑ a ∈ openNumerators q, f a := by
  let g (a : ℕ) := c*a % q
  have hinj : Set.InjOn g (openNumerators q : Set ℕ) := by
    intro a ha b hb hab
    have he : (c : ZMod q) * (a : ZMod q) = c * (b : ZMod q) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hab
    have he' := ((ZMod.isUnit_iff_coprime c q).mpr hc).mul_left_cancel he
    have hm : a % q = b % q := (ZMod.natCast_eq_natCast_iff _ _ _).mp he'
    rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hb).1)] at hm
  have him : (openNumerators q).image g = openNumerators q := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact times_mem ho hc ha
    · rw [card_image_of_injOn hinj]
  exact (sum_image (f := f) hinj).symm.trans (congrArg (fun s => ∑ a ∈ s, f a) him)

theorem double_eq (ho : Odd q) (j : ℕ) :
    (∑ a ∈ openNumerators q, ‖avg q (2*a)‖^j) = ∑ a ∈ openNumerators q, ‖avg q a‖^j := by
  simpa only [avg_mod ho] using mul_open ho (Nat.coprime_two_left.mpr ho) (fun a => ‖avg q a‖^j)

theorem long_bound (ho : Odd q) :
    (prim4 Fxy q + prim4 Fsix q) ≤
      (q : ℝ)^2 * ((E q : ℝ)^2 + q) / (E q : ℝ)^5 := by
  have he : 0 < (E q : ℝ) := by exact_mod_cast period_pos ho
  let z := (q : ℝ) / (E q : ℝ)^2
  calc
    _ = ∑ a ∈ openNumerators q, (‖avg q a‖^2 * ‖avg q (2*a)‖^2 + ‖avg q a‖^6) := by
      rw [prim4, prim4, ← sum_add_distrib]
      rfl
    _ ≤ ∑ a ∈ openNumerators q, ‖avg q a‖^2 * (z + z^2) := by
      refine sum_le_sum fun a ha => ?_
      have ha' : ‖avg q a‖^2 ≤ z := Quartic.point_bound ho (h := E q) rfl ha
      have hb : ‖avg q (2*a)‖^2 ≤ z := by
        rw [← avg_mod ho]
        exact Quartic.point_bound ho (h := E q) rfl (times_mem ho (Nat.coprime_two_left.mpr ho) ha)
      rw [show ‖avg q a‖^6 = ‖avg q a‖^2*(‖avg q a‖^2)^2 by ring, ← mul_add]
      exact mul_le_mul_of_nonneg_left (add_le_add hb (pow_le_pow_left₀ (sq_nonneg _) ha' 2))
        (sq_nonneg _)
    _ ≤ (∑ a ∈ range q, ‖avg q a‖^2) * (z + z^2) := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right
      · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      · unfold z; positivity
    _ = _ := by
      rw [Quartic.raw_one ho (h := E q) rfl]
      unfold z
      field_simp

end LagBalanced.Cert
