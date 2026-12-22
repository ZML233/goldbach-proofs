import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace FerrShiftArithmeticLoss

variable {N : ℕ} [NeZero N]

noncomputable def transform (u : (ZMod N)ˣ → ℝ) (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑ a : (ZMod N)ˣ, (u a : ℂ) * χ (a : ZMod N)

noncomputable def trace (u : (ZMod N)ˣ → ℝ) (η : DirichletCharacter ℂ N) : ℂ :=
  ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (transform u χ) * transform u (χ*η)

theorem column (a b : (ZMod N)ˣ) :
    (∑ χ : DirichletCharacter ℂ N, star (χ (a : ZMod N)) * χ (b : ZMod N)) =
      if a=b then (N.totient : ℂ) else 0 := by
  classical
  simp only [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ← map_mul, ← Units.val_mul]
  rw [DirichletCharacter.sum_characters_eq (n := N) ℂ]
  have hh : ((↑(a⁻¹ * b) : ZMod N) = 1) ↔ a=b := by
    constructor
    · intro h
      have hu : a⁻¹*b=1 := Units.ext h
      exact inv_mul_eq_one.mp hu
    · rintro rfl
      rw [inv_mul_cancel, Units.val_one]
  simp only [hh]

theorem expand_trace (u : (ZMod N)ˣ → ℝ) (η : DirichletCharacter ℂ N) :
    trace u η =
      ∑ b : (ZMod N)ˣ, (N.totient : ℂ) * (u (-b) : ℂ) * (u b : ℂ) * η (b : ZMod N) := by
  classical
  unfold trace
  calc
    _ = ∑ χ : DirichletCharacter ℂ N, ∑ b : (ZMod N)ˣ, ∑ a : (ZMod N)ˣ,
        ((u a : ℂ) * (u b : ℂ) * η (b : ZMod N)) *
          (star (χ (a : ZMod N)) * χ ((-b : (ZMod N)ˣ) : ZMod N)) := by
      apply Finset.sum_congr rfl
      intro χ _
      unfold transform
      simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal,
        MulChar.mul_apply, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro a _
      rw [Units.val_neg, show (-(b : ZMod N)) = (-1)*(b : ZMod N) by ring, map_mul]
      ring
    _ = ∑ b : (ZMod N)ˣ, ∑ a : (ZMod N)ˣ,
        ((u a : ℂ) * (u b : ℂ) * η (b : ZMod N)) *
          (∑ χ : DirichletCharacter ℂ N,
            star (χ (a : ZMod N)) * χ ((-b : (ZMod N)ˣ) : ZMod N)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_eq_single (-b)]
      · rw [column]
        simp
        ring
      · intro a _ hab
        rw [column]
        simp [hab]
      · simp

theorem product_error {L a b c d : ℝ}
    (ha : |a| ≤ L) (hd : |d| ≤ L) :
    |a*b-c*d| ≤ L * (|b-d|+|a-c|) := by
  calc
    _ = |a*(b-d) + (a-c)*d| := by ring_nf
    _ ≤ |a*(b-d)|+|(a-c)*d| := abs_add_le _ _
    _ ≤ L * |b-d| + |a-c| * L := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hd (abs_nonneg _))
    _ = _ := by ring

theorem trace_error (u v : (ZMod N)ˣ → ℝ) (B : ℝ)
    (hu : ∀ a, |u a| ≤ B) (hv : ∀ a, |v a| ≤ B) (η : DirichletCharacter ℂ N) :
    ‖trace u η-trace v η‖ ≤ 2*(N.totient : ℝ)*B * ∑ a : (ZMod N)ˣ, |u a-v a| := by
  classical
  let D := fun b : (ZMod N)ˣ => |u b-v b|
  have hneg : ∑ b : (ZMod N)ˣ, D (-b) = ∑ b : (ZMod N)ˣ, D b := by
    apply Finset.sum_nbij' (fun b => -b) (fun b => -b) <;> simp
  rw [expand_trace, expand_trace, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ b : (ZMod N)ˣ, (N.totient : ℝ)*B*(D b + D (-b)) := by
      apply Finset.sum_le_sum
      intro b _
      have he :
          (N.totient : ℂ) * (u (-b) : ℂ) * (u b : ℂ) * η (b : ZMod N) -
            (N.totient : ℂ) * (v (-b) : ℂ) * (v b : ℂ) * η (b : ZMod N) =
          (N.totient : ℂ) * ((u (-b)*u b - v (-b)*v b : ℝ) : ℂ) * η (b : ZMod N) := by
        push_cast
        ring
      rw [he, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
        Real.norm_eq_abs, DirichletCharacter.unit_norm_eq_one, mul_one, mul_assoc]
      exact mul_le_mul_of_nonneg_left (product_error (hu (-b)) (hv b)) (Nat.cast_nonneg _)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hneg]
      ring

noncomputable def W (N k : ℕ) : ℝ := ((min k (N-k) : ℕ) : ℝ) / (N:ℝ)
noncomputable def P (k : ℕ) : ℝ := if k.Prime then Real.log (k:ℝ) else 0

omit [NeZero N] in
theorem weight_nonneg (k : ℕ) : 0 ≤ W N k := by
  unfold W
  positivity

omit [NeZero N] in
theorem weight_le_one (hN : 4 ≤ N) {k : ℕ} (hk : k < N) : W N k ≤ 1 := by
  have hh : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  apply (div_le_iff₀ hh).2
  have hm : min k (N-k) ≤ N := le_trans (min_le_left _ _) hk.le
  simpa only [one_mul] using (show ((min k (N-k) : ℕ) : ℝ) ≤ (N : ℝ) by exact_mod_cast hm)

theorem bound_weights (hN : 4 ≤ N) (w : ℕ → ℝ)
    (hnn : ∀ k, 0 ≤ w k) (hle : ∀ k, w k ≤ Real.log (k:ℝ)) (a : (ZMod N)ˣ) :
    |W N (a : ZMod N).val * w (a : ZMod N).val| ≤ Real.log (N:ℝ) := by
  let k := (a : ZMod N).val
  have hk : k < N := ZMod.val_lt _
  have hlog : Real.log (k:ℝ) ≤ Real.log (N:ℝ) := by
    by_cases h : k = 0
    · simp [h, Real.log_natCast_nonneg]
    · have hp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      exact Real.log_le_log hp (by exact_mod_cast hk.le)
  rw [abs_of_nonneg (mul_nonneg (weight_nonneg k) (hnn k))]
  exact (mul_le_of_le_one_left (hnn k) (weight_le_one hN hk)).trans ((hle k).trans hlog)

theorem lift_error_sum (u v : ℕ → ℝ) :
    (∑ a : (ZMod N)ˣ, |W N (a : ZMod N).val*u (a : ZMod N).val -
        W N (a : ZMod N).val*v (a : ZMod N).val|) ≤
      ∑ k ∈ Finset.range N, W N k * |u k-v k| := by
  classical
  let f := fun a : (ZMod N)ˣ => (a : ZMod N).val
  let A : Finset ℕ := Finset.univ.image f
  have hinj : Function.Injective f := fun _ _ h => Units.ext (ZMod.val_injective N h)
  calc
    _ = ∑ a : (ZMod N)ˣ, W N (f a)*|u (f a)-v (f a)| := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← mul_sub, abs_mul, abs_of_nonneg (weight_nonneg (f a))]
    _ = ∑ k ∈ A, W N k*|u k-v k| := by
      symm
      exact Finset.sum_image (fun _ _ _ _ h => hinj h)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro z hz
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_range.mpr (ZMod.val_lt _)
      · intro k _ _
        exact mul_nonneg (weight_nonneg _) (abs_nonneg _)

end FerrShiftArithmeticLoss

open FerrShiftArithmeticLoss

theorem Conjectures.Goldbach.FerrNextTentShiftArithmeticLoss : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let W := fun k : ℕ => ((min k (N-k) : ℕ) : ℝ) / (N:ℝ)
    let P := fun k : ℕ => if k.Prime then Real.log (k:ℝ) else 0
    let L := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let F := fun (w : ℕ → ℝ) (χ : DirichletCharacter ℂ N) => ∑ a : (ZMod N)ˣ, (((W (a : ZMod N).val * w (a : ZMod N).val : ℝ) : ℂ) * χ (a : ZMod N))
    let T := fun (g : DirichletCharacter ℂ N → ℂ) (η : DirichletCharacter ℂ N) => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (g χ) * g (χ * η)
    ∀ η : DirichletCharacter ℂ N, ‖T (F L) η - T (F P) η‖ ≤ 2 * (N.totient:ℝ) * Real.log (N:ℝ) * ∑ k ∈ Finset.range N, W k * |L k - P k|) := by
  intro N hNZ hN _
  dsimp only
  intro η
  let u := fun a : (ZMod N)ˣ => W N (a : ZMod N).val *
    ArithmeticFunction.vonMangoldt (a : ZMod N).val
  let v := fun a : (ZMod N)ˣ => W N (a : ZMod N).val * P (a : ZMod N).val
  change ‖trace u η - trace v η‖ ≤
    2 * (N.totient : ℝ) * Real.log (N:ℝ) *
      ∑ k ∈ Finset.range N, W N k * |ArithmeticFunction.vonMangoldt k - P k|
  have hu : ∀ a, |u a| ≤ Real.log (N:ℝ) :=
    bound_weights hN _ (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
      (fun _ => ArithmeticFunction.vonMangoldt_le_log)
  have hv : ∀ a, |v a| ≤ Real.log (N:ℝ) := by
    apply bound_weights hN
    · intro k
      unfold P
      split_ifs
      · exact Real.log_natCast_nonneg k
      · rfl
    · intro k
      unfold P
      split_ifs
      · rfl
      · exact Real.log_natCast_nonneg k
  exact (trace_error u v _ hu hv η).trans
    (mul_le_mul_of_nonneg_left (lift_error_sum _ _) (by positivity))
