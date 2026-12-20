import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LargeAdditionWindow
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HistogramProductError
import Mathlib.Logic.Equiv.Fin.Basic
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SignedRegularityLoss
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphResidueMean

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/MinorArcApproximation.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman


def InRationalArc (θ Q δ : ℝ) : Prop :=
  ∃ r : ℚ, (r.den : ℝ) ≤ Q ∧ |θ-(r : ℝ)| ≤ δ

theorem minorArc_rational_approximation {θ Q X : ℝ}
    (hQ : 0 < Q) (hX : Q ≤ X) (hminor : ¬ InRationalArc θ Q (Q/X)) :
    ∃ r : ℚ, Q < (r.den : ℝ) ∧ (r.den : ℝ) ≤ X/Q ∧
      |θ-(r : ℝ)| ≤ 1/(r.den : ℝ)^2 := by
  have hX0 : 0 < X := hQ.trans_le hX
  have hratio : 1 ≤ X/Q := (le_div_iff₀ hQ).mpr (by simpa using hX)
  let n := ⌊X/Q⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr hratio
  obtain ⟨r,herr,hden⟩ := Real.exists_rat_abs_sub_le_and_den_le θ hn
  have hrpos : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hden' : (r.den : ℝ) ≤ n := by exact_mod_cast hden
  have hnX : (n : ℝ) ≤ X/Q := Nat.floor_le (by positivity)
  have happrox : |θ-(r : ℝ)| ≤ Q/X := by
    refine herr.trans ?_
    calc
      _ ≤ 1/((n : ℝ)+1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have hr1 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
        nlinarith
      _ ≤ 1/(X/Q) := one_div_le_one_div_of_le (by positivity)
        (Nat.lt_floor_add_one (X/Q)).le
      _ = _ := by field_simp
  refine ⟨r,?_,hden'.trans hnX,?_⟩
  · by_contra h
    exact hminor ⟨r,le_of_not_gt h,happrox⟩
  · refine herr.trans (one_div_le_one_div_of_le (by positivity) ?_)
    nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RationalArcSeparation.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter
open scoped Topology

theorem rational_separation {r s : ℚ} (hrs : r ≠ s) :
    1/((r.den : ℝ)*s.den) ≤ |(r : ℝ)-s| := by
  have hr : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hs : (0 : ℝ) < s.den := by exact_mod_cast s.pos
  have hd : (0 : ℝ) < (r.den : ℝ)*s.den := mul_pos hr hs
  have hrs' : (r : ℝ) ≠ s := by exact_mod_cast hrs
  let z : ℤ := r.num*s.den-s.num*r.den
  have he : (z : ℝ) = ((r : ℝ)-s)*((r.den : ℝ)*s.den) := by
    dsimp [z]
    push_cast
    rw [Rat.cast_def,Rat.cast_def]
    field_simp
  have hz : z ≠ 0 := by
    intro h
    have : ((r : ℝ)-s)*((r.den : ℝ)*s.den) = 0 := by rw [← he,h]; simp
    exact (mul_ne_zero (sub_ne_zero.mpr hrs') hd.ne') this
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast (Int.one_le_abs hz)
  apply (div_le_iff₀ hd).mpr
  calc
    1 ≤ |(z : ℝ)| := h1
    _ = |(r : ℝ)-s| *((r.den : ℝ)*s.den) := by rw [he,abs_mul,abs_of_pos hd]

theorem rationalArc_unique {θ Q δ : ℝ} (_hQ : 0 < Q) (hδ : 2*δ < 1/Q^2)
    {r s : ℚ} (hr : (r.den : ℝ) ≤ Q) (hs : (s.den : ℝ) ≤ Q)
    (hθr : |θ-(r : ℝ)| ≤ δ) (hθs : |θ-(s : ℝ)| ≤ δ) : r = s := by
  by_contra hne
  have hr0 : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hs0 : (0 : ℝ) < s.den := by exact_mod_cast s.pos
  have hprod : (r.den : ℝ)*s.den ≤ Q^2 := by nlinarith
  have hlow : 1/Q^2 ≤ |(r : ℝ)-s| :=
    (one_div_le_one_div_of_le (mul_pos hr0 hs0) hprod).trans (rational_separation hne)
  have hupp : |(r : ℝ)-s| ≤ 2*δ := by
    calc
      _ ≤ |(r : ℝ)-θ|+|θ-(s : ℝ)| := abs_sub_le _ _ _
      _ ≤ δ+δ := add_le_add (by simpa only [abs_sub_comm] using hθr) hθs
      _ = _ := by ring
  linarith

theorem majorArc_width_separation :
    ∀ᶠ B : ℕ in atTop, ∀ X : ℝ, 0 < X → (9/10 : ℝ)*B ≤ Real.log X →
      2*((B : ℝ)^13/X) < 1/((B : ℝ)^12)^2 := by
  have hl := (isLittleO_pow_exp_pos_mul_atTop 37
    (by norm_num : (0 : ℝ) < 9/10)).def (by norm_num : (0 : ℝ) < 1/3)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hl,eventually_ge_atTop 1]
    with B hsmall hB
  intro X hX hlog
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hexp : Real.exp ((9/10 : ℝ)*B) ≤ X := by
    simpa only [Real.exp_log hX] using Real.exp_le_exp.mpr hlog
  have hsmall' : (B : ℝ)^37 ≤ (1/3 : ℝ)*Real.exp ((9/10 : ℝ)*B) := by
    simpa only [Real.norm_eq_abs,abs_of_pos (pow_pos hB0 _),
      abs_of_pos (Real.exp_pos _)] using hsmall
  have hlarge : 2*(B : ℝ)^37 < X := by
    have he := Real.exp_pos ((9/10 : ℝ)*B)
    linarith
  rw [← mul_div_assoc]
  apply (div_lt_div_iff₀ hX (sq_pos_of_pos (pow_pos hB0 12))).mpr
  convert hlarge using 1 <;> ring


theorem majorArc_rational_unique :
    ∀ᶠ B : ℕ in atTop, ∀ X : ℝ, 0 < X → (9/10 : ℝ)*B ≤ Real.log X →
      ∀ (θ : ℝ) (r s : ℚ), (r.den : ℝ) ≤ (B : ℝ)^12 →
      (s.den : ℝ) ≤ (B : ℝ)^12 → |θ-(r : ℝ)| ≤ (B : ℝ)^13/X →
      |θ-(s : ℝ)| ≤ (B : ℝ)^13/X → r = s := by
  filter_upwards [majorArc_width_separation,eventually_ge_atTop 1] with B hsep hB
  intro X hX hlog θ r s hr hs hθr hθs
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  exact rationalArc_unique (pow_pos hB0 12) (hsep X hX hlog) hr hs hθr hθs

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CoarseGrid.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

noncomputable def channelBlockCount (m B : ℕ) : ℕ :=
  ⌈((5 / 2 : ℝ) * (B : ℝ) ^ (11 / 10 : ℝ)) / m⌉₊

theorem channelFineCount_eq (m B : ℕ) : channelFineCount m B = m * channelBlockCount m B := rfl

noncomputable def groupedLower (m k : ℕ) (a : Fin m × Fin k) : ℝ :=
  channelLower (m * k) (finProdFinEquiv a)

noncomputable def groupedUpper (m k : ℕ) (a : Fin m × Fin k) : ℝ :=
  channelUpper (m * k) (finProdFinEquiv a)

theorem grouped_width (m k : ℕ) (a : Fin m × Fin k) :
    groupedUpper m k a - groupedLower m k a = channelMesh (m * k) := channel_width _ _

theorem groupedLower_ge (m k : ℕ) (a : Fin m × Fin k) :
    1 / 2 ≤ groupedLower m k a := channelLower_ge _ _

theorem groupedUpper_le {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (a : Fin m × Fin k) :
    groupedUpper m k a ≤ 3 := channelUpper_le (Nat.mul_pos hm hk) _

theorem groupedCells_disjoint {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (a b : Fin m × Fin k) (s : ℝ)
    (ha : s ∈ Set.Ioc (groupedLower m k a) (groupedUpper m k a))
    (hb : s ∈ Set.Ioc (groupedLower m k b) (groupedUpper m k b)) : a = b :=
  finProdFinEquiv.injective (channelCells_disjoint (Nat.mul_pos hm hk) _ _ s ha hb)

theorem groupedLower_diameter {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (d : Fin m) (i j : Fin k) :
    |groupedLower m k (d, i) - groupedLower m k (d, j)| ≤ channelMesh m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hi : (i.val : ℝ) ≤ k := by exact_mod_cast i.isLt.le
  have hj : (j.val : ℝ) ≤ k := by exact_mod_cast j.isLt.le
  have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  have heq : groupedLower m k (d, i) - groupedLower m k (d, j) =
      ((i.val : ℝ) - j.val) * channelMesh (m * k) := by
    change (1 / 2 + ((i.val + k * d.val : ℕ) : ℝ) * channelMesh (m * k)) -
      (1 / 2 + ((j.val + k * d.val : ℕ) : ℝ) * channelMesh (m * k)) = _
    push_cast
    ring
  have hmul : (k : ℝ) * channelMesh (m * k) = channelMesh m := by
    unfold channelMesh
    rw [Nat.cast_mul]
    field_simp
  rw [heq, abs_mul, abs_of_pos (channelMesh_pos (Nat.mul_pos hm hk))]
  calc
    _ ≤ (k : ℝ) * channelMesh (m * k) := by
      apply mul_le_mul_of_nonneg_right _ (channelMesh_pos (Nat.mul_pos hm hk)).le
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    _ = _ := hmul

theorem grouped_total_mass {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    (∑ _a : Fin m × Fin k, channelMesh (m * k)) = 5 / 2 := by
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  unfold channelMesh
  field_simp

theorem channelFineCount_lower {m B : ℕ} (hm : 0 < m) :
    (5 / 2 : ℝ) * (B : ℝ) ^ (11 / 10 : ℝ) ≤ channelFineCount m B := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h := mul_le_mul_of_nonneg_left
    (Nat.le_ceil (((5 / 2 : ℝ) * (B : ℝ) ^ (11 / 10 : ℝ)) / m)) hm0.le
  simpa only [channelFineCount, Nat.cast_mul, mul_div_cancel₀ _ hm0.ne'] using h

theorem channelMesh_fine_upper {m B : ℕ} (hm : 0 < m) (hB : 1 ≤ B) :
    channelMesh (channelFineCount m B) ≤ (5 / 2 : ℝ) / B := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hr : (B : ℝ) ≤ (B : ℝ) ^ (11 / 10 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one (B : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
  have hn : (B : ℝ) ≤ channelFineCount m B := by
    calc
      _ ≤ (5 / 2 : ℝ) * (B : ℝ) ^ (11 / 10 : ℝ) := by nlinarith
      _ ≤ _ := channelFineCount_lower hm
  unfold channelMesh
  exact div_le_div_of_nonneg_left (by norm_num) hB0 hn

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CoarseCellUnion.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

theorem intervalIndicator_eq_sub {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    (if x ∈ Set.Ioc a b then (1 : ℝ) else 0) =
      (if x ≤ b then 1 else 0)-(if x ≤ a then 1 else 0) := by
  by_cases ha : x ≤ a
  · have hb : x ≤ b := ha.trans hab
    simp [Set.mem_Ioc,ha,hb,not_lt_of_ge ha]
  · have ha' : a < x := lt_of_not_ge ha
    by_cases hb : x ≤ b <;> simp [Set.mem_Ioc,ha,ha',hb]

theorem uniformCell_indicator_sum (a δ x : ℝ) (hδ : 0 ≤ δ) (k : ℕ) :
    (∑ r ∈ range k, if x ∈ Set.Ioc (a+r*δ) (a+(r+1)*δ) then (1 : ℝ) else 0) =
      if x ∈ Set.Ioc a (a+k*δ) then 1 else 0 := by
  have he (r : ℕ) : (if x ∈ Set.Ioc (a+r*δ) (a+(r+1)*δ) then (1 : ℝ) else 0) =
      (if x ≤ a+(r+1)*δ then 1 else 0)-(if x ≤ a+r*δ then 1 else 0) :=
    intervalIndicator_eq_sub (by linarith) x
  simp_rw [he]
  have hs := sum_range_sub (fun r : ℕ => if x ≤ a+(r : ℝ)*δ then (1 : ℝ) else 0) k
  simp only [Nat.cast_add,Nat.cast_one] at hs
  rw [hs]
  simp only [Nat.cast_zero,zero_mul,add_zero]
  exact (intervalIndicator_eq_sub (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg k) hδ)) x).symm

theorem channelMesh_mul {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    (k : ℝ)*channelMesh (m*k) = channelMesh m := by
  unfold channelMesh
  rw [Nat.cast_mul]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

theorem groupedLower_eq_coarse {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (d : Fin m) (r : Fin k) :
    groupedLower m k (d,r) = channelLower m d+(r.val : ℝ)*channelMesh (m*k) := by
  have he := channelMesh_mul hm hk
  change 1/2+((r.val+k*d.val : ℕ) : ℝ)*channelMesh (m*k) =
    1/2+(d.val : ℝ)*channelMesh m+(r.val : ℝ)*channelMesh (m*k)
  push_cast
  rw [← he]
  ring

theorem groupedUpper_eq_coarse {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (d : Fin m) (r : Fin k) :
    groupedUpper m k (d,r) = channelLower m d+((r.val : ℝ)+1)*channelMesh (m*k) := by
  have hw := grouped_width m k (d,r)
  rw [groupedLower_eq_coarse hm hk] at hw
  linarith

theorem groupedCell_indicator_sum {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (d : Fin m) (x : ℝ) :
    (∑ r : Fin k, if x ∈ Set.Ioc (groupedLower m k (d,r)) (groupedUpper m k (d,r))
      then (1 : ℝ) else 0) =
      if x ∈ Set.Ioc (channelLower m d) (channelUpper m d) then 1 else 0 := by
  simp_rw [groupedLower_eq_coarse hm hk,groupedUpper_eq_coarse hm hk]
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ =>
    if x ∈ Set.Ioc (channelLower m d+(r : ℝ)*channelMesh (m*k))
      (channelLower m d+((r : ℝ)+1)*channelMesh (m*k)) then (1 : ℝ) else 0)]
  have he := uniformCell_indicator_sum (channelLower m d) (channelMesh (m*k)) x
    (channelMesh_pos (Nat.mul_pos hm hk)).le k
  rw [channelMesh_mul hm hk] at he
  have hu : channelLower m d+channelMesh m = channelUpper m d := by
    unfold channelUpper channelLower
    ring
  rw [hu] at he
  exact he

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/MinorArcStrongApproximation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

theorem minorArc_strong_rational_approximation {θ Q X : ℝ}
    (hQ : 0 < Q) (hX : Q ≤ X) (hminor : ¬ InRationalArc θ Q (Q/X)) :
    ∃ r : ℚ, Q < (r.den:ℝ) ∧ (r.den:ℝ) ≤ X/Q ∧ |θ-(r:ℝ)| ≤ 1/X := by
  have hX0 : 0 < X := hQ.trans_le hX
  have hratio : 1 ≤ X/Q := (le_div_iff₀ hQ).mpr (by simpa using hX)
  let n := ⌊X/Q⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr hratio
  obtain ⟨r,herr,hden⟩ := Real.exists_rat_abs_sub_le_and_den_le θ hn
  have hrpos : (0:ℝ) < r.den := by exact_mod_cast r.pos
  have hden' : (r.den:ℝ) ≤ n := by exact_mod_cast hden
  have hnX : (n:ℝ) ≤ X/Q := Nat.floor_le (by positivity)
  have hnlarge : X/Q < (n:ℝ)+1 := Nat.lt_floor_add_one (X/Q)
  have happrox : |θ-(r:ℝ)| ≤ Q/X := by
    refine herr.trans ?_
    calc
      _ ≤ 1/((n:ℝ)+1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have hr1 : (1:ℝ) ≤ r.den := by exact_mod_cast r.pos
        nlinarith
      _ ≤ 1/(X/Q) := one_div_le_one_div_of_le (by positivity) hnlarge.le
      _ = _ := by field_simp
  have hrlo : Q < (r.den:ℝ) := by
    by_contra h
    exact hminor ⟨r,le_of_not_gt h,happrox⟩
  refine ⟨r,hrlo,hden'.trans hnX,herr.trans ?_⟩
  apply one_div_le_one_div_of_le hX0
  have hscaled : X < Q*((n:ℝ)+1) := by
    simpa only [mul_comm] using (div_lt_iff₀ hQ).mp hnlarge
  nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SignedPairPushforward.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
theorem signedSplitProductMass_zero_off_support (P : Finset ℕ)
    (g : Finset ℕ → ℝ) (n : ℕ) (hn : n ∉ primeSplitProductSupport P) :
    signedSplitProductMass P g n = 0 := by
  have hprod : ∀ A ∈ P.powerset, (∏ p ∈ A, p) ≠ n := by
    intro A hA he
    exact hn (mem_image.mpr ⟨A,hA,he⟩)
  unfold signedSplitProductMass
  apply sum_eq_zero
  intro S _
  have hz : splitProductMass P S n = 0 := by
    unfold splitProductMass
    apply sum_eq_zero
    intro A hA
    rw [ite_eq_right (hprod A hA),mul_zero]
  rw [hz,mul_zero]

open Classical in
theorem signedSplitProductMass_sum_on (P : Finset ℕ)
    (g : (P → Bool) → ℝ) (F : ℕ → ℝ) (A : Finset ℕ)
    (hA : primeSplitProductSupport P ⊆ A) :
    (∑ n ∈ A, signedSplitProductMass P (subsetSiteTest P g) n*F n) =
      ∑ x : P → Bool, fullPrimeMass P x*g x*
        ∑ y : P → Bool, fairRetentionMass x y*F (retainedPrimeProduct P y) := by
  rw [← signedSplitProductMass_expectation]
  symm
  apply sum_subset hA
  intro n _ hn
  rw [signedSplitProductMass_zero_off_support P _ n hn,zero_mul]

open Classical in
theorem signedSplitProductMass_pair_expectation (P : Finset ℕ)
    (g h : (P → Bool) → ℝ) (F : ℕ → ℕ → ℝ) (A D : Finset ℕ)
    (hA : primeSplitProductSupport P ⊆ A) (hD : primeSplitProductSupport P ⊆ D) :
    (∑ a ∈ A, ∑ d ∈ D,
      signedSplitProductMass P (subsetSiteTest P g) a*
        signedSplitProductMass P (subsetSiteTest P h) d*F a d) =
      ∑ x : P → Bool, ∑ z : P → Bool,
        fullPrimeMass P x*fullPrimeMass P z*g x*h z*
          ∑ y : P → Bool, ∑ w : P → Bool,
            fairRetentionMass x y*fairRetentionMass z w*
              F (retainedPrimeProduct P y) (retainedPrimeProduct P w) := by
  calc
    _ = ∑ a ∈ A, signedSplitProductMass P (subsetSiteTest P g) a*
        (∑ d ∈ D, signedSplitProductMass P (subsetSiteTest P h) d*F a d) := by
      apply sum_congr rfl
      intro a _
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      ring
    _ = ∑ x : P → Bool, fullPrimeMass P x*g x*
        ∑ y : P → Bool, fairRetentionMass x y*
          (∑ z : P → Bool, fullPrimeMass P z*h z*
            ∑ w : P → Bool, fairRetentionMass z w*
              F (retainedPrimeProduct P y) (retainedPrimeProduct P w)) := by
      rw [signedSplitProductMass_sum_on P g _ A hA]
      simp_rw [signedSplitProductMass_sum_on P h _ D hD]
    _ = _ := by
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro w _
      ring

open Classical in

theorem primeProductMass_sum_test (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (z : ℝ) (F : ℕ → ℝ) :
    (∑ n ∈ primeSplitProductSupport P, primeProductMass P z n*F n) =
      ∑ A ∈ P.powerset, bernoulliSubsetMass P (fun p => z/p) A*F (∏ p ∈ A,p) := by
  unfold primeSplitProductSupport
  rw [sum_image]
  · apply sum_congr rfl
    intro A hA
    rw [primeProductMass_at_product z hP (mem_powerset.mp hA)]
  · intro A hA D hD he
    exact primeProduct_injective hP (mem_powerset.mp hA) (mem_powerset.mp hD) he

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SignedLocalRegularity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

open Classical in
noncomputable def signedLocalRegularityError (B L j : ℕ) (τ C : ℝ)
    (I J : Finset ℕ) (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (W : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ J,
    if a = b+j*c ∧ ¬ coefficientTripleRegular B L τ C a b c then
      |(B : ℝ)*signedSplitProductMass (auxiliaryPrimes B)
          (subsetSiteTest (auxiliaryPrimes B) g) a*
        signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) h) b*
        coefficientWeight B c*W a b c| else 0

open Classical in
theorem signed_local_regularity_domination
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ L j : ℕ, ∀ τ C : ℝ,
      ∀ X : ℝ, 0 < X → ∀ I J : Finset ℕ,
      (∀ n ∈ I, X ≤ n ∧ (n : ℝ) ≤ Real.exp ((16/5 : ℝ)*B)) →
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      ∀ W : ℕ → ℕ → ℕ → ℝ, (∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ J, |W a b c| ≤ 1) →
      signedLocalRegularityError B L j τ C I J g h W ≤
        (K^2/((B : ℝ)*X^2))*signedDiscardedCoefficientMass B L τ C j I J := by
  obtain ⟨K,hK,hbound⟩ := signedSplitProductMass_coefficient_bound hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_gt_atTop 0] with B hb hB
  intro L j τ C X hX I J hI g h hg hh W hW
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hBX : 0 < (B : ℝ)*X := mul_pos hBr hX
  have htest (f : (auxiliaryPrimes B → Bool) → ℝ) (hf : ∀ x, |f x| ≤ 1)
      (n : ℕ) (hn : n ∈ I) :
      |signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) f) n| ≤
        (K/((B : ℝ)*X))*coefficientWeight B n := by
    have hnpos : 0 < n := by exact_mod_cast (hX.trans_le (hI n hn).1)
    have hh := hb (subsetSiteTest (auxiliaryPrimes B) f) (fun S _ => hf _) n hnpos (hI n hn).2
    calc
      _ ≤ K*coefficientWeight B n/((B : ℝ)*n) := hh
      _ ≤ K*coefficientWeight B n/((B : ℝ)*X) :=
        div_le_div_of_nonneg_left (mul_nonneg hK.le (coefficientWeight_nonneg _ _)) hBX
          (mul_le_mul_of_nonneg_left (hI n hn).1 hBr.le)
      _ = _ := by ring
  unfold signedLocalRegularityError signedDiscardedCoefficientMass
  rw [mul_sum]
  apply sum_le_sum
  intro a ha
  rw [mul_sum]
  apply sum_le_sum
  intro b hbI
  rw [mul_sum]
  apply sum_le_sum
  intro c hc
  by_cases hrel : a = b+j*c
  · by_cases hreg : coefficientTripleRegular B L τ C a b c
    · simp only [hreg,not_true_eq_false,and_false,ite_false,discardedRelationWeight,
        ite_true,mul_zero]
      exact le_rfl
    · rw [ite_eq_left ⟨hrel,hreg⟩,discardedRelationWeight,ite_eq_right hreg,
        coefficientRelationWeight_nat,ite_eq_left hrel]
      have hga := htest g hg a ha
      have hhb := htest h hh b hbI
      have hA := coefficientWeight_nonneg B a
      have hD := coefficientWeight_nonneg B b
      have hC := coefficientWeight_nonneg B c
      have hpair := mul_le_mul hga hhb (abs_nonneg _) (by positivity)
      rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos hBr,abs_of_nonneg hC]
      calc
        _ ≤ (B : ℝ)*((K/((B : ℝ)*X))*coefficientWeight B a*
            ((K/((B : ℝ)*X))*coefficientWeight B b))*coefficientWeight B c*1 := by
          apply mul_le_mul
          · simpa only [mul_assoc] using
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpair hBr.le) hC
          · exact hW a ha b hbI c hc
          · exact abs_nonneg _
          · positivity
        _ = _ := by
          unfold tripleCoefficientWeight
          rw [← hrel]
          field_simp
  · have hz : coefficientRelationWeight B (j : ℤ) a b c = 0 := by
      rw [coefficientRelationWeight_nat,ite_eq_right hrel]
    simp [hrel,discardedRelationWeight,hz]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RemainderPushforward.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
theorem selectedRemainingMass_site {P S A : Finset ℕ} (hA : A ⊆ S) :
    bernoulliSubsetMass P (fun p => 1/(p : ℝ)) S*subsetRetentionMass S A =
      fairSelectedRemainingMass P A (S \ A) := by
  have hd : Disjoint A (S \ A) := by
    apply disjoint_left.mpr
    intro p hp hps
    exact (mem_sdiff.mp hps).2 hp
  simp only [subsetRetentionMass,ite_eq_left hA,fairSelectedRemainingMass,
    ite_eq_left hd,union_sdiff_of_subset hA]

open Classical in

theorem selectedRemainingMass_sum {P A : Finset ℕ} (hA : A ⊆ P)
    (F : Finset ℕ → ℝ) :
    (∑ S ∈ P.powerset, bernoulliSubsetMass P (fun p => 1/(p : ℝ)) S*
      subsetRetentionMass S A*F (S \ A)) =
      ∑ R ∈ P.powerset, fairSelectedRemainingMass P A R*F R := by
  have hsub : (P \ A).powerset ⊆ P.powerset := by
    intro R hR
    exact mem_powerset.mpr ((mem_powerset.mp hR).trans sdiff_subset)
  have hext : (∑ R ∈ (P \ A).powerset, fairSelectedRemainingMass P A R*F R) =
      ∑ R ∈ P.powerset, fairSelectedRemainingMass P A R*F R := by
    apply sum_subset hsub
    intro R hR hn
    have hd : ¬ Disjoint A R := by
      intro hd
      apply hn
      apply mem_powerset.mpr
      intro p hp
      exact mem_sdiff.mpr ⟨mem_powerset.mp hR hp,
        fun ha => disjoint_left.mp hd ha hp⟩
    simp only [fairSelectedRemainingMass,ite_eq_right hd,zero_mul]
  rw [← hext]
  calc
    _ = ∑ S ∈ P.powerset.filter (fun S => A ⊆ S),
        bernoulliSubsetMass P (fun p => 1/(p : ℝ)) S*subsetRetentionMass S A*F (S \ A) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro S _
      by_cases hs : A ⊆ S
      · rw [ite_eq_left hs]
      · simp only [subsetRetentionMass,ite_eq_right hs,mul_zero,zero_mul]
    _ = _ := by
      apply sum_bij (fun S _ => S \ A)
      · intro S hS
        exact mem_powerset.mpr (sdiff_subset_sdiff
          (mem_powerset.mp (mem_filter.mp hS).1) subset_rfl)
      · intro S hS T hT he
        have hs := sdiff_union_of_subset (mem_filter.mp hS).2
        have ht := sdiff_union_of_subset (mem_filter.mp hT).2
        rw [he] at hs
        exact hs.symm.trans ht
      · intro R hR
        have hr := mem_powerset.mp hR
        refine ⟨A ∪ R,mem_filter.mpr ⟨mem_powerset.mpr
          (union_subset hA (hr.trans sdiff_subset)),subset_union_left⟩,?_⟩
        ext p
        have hp : p ∈ R → p ∉ A := fun h => (mem_sdiff.mp (hr h)).2
        simp only [mem_sdiff,mem_union]
        tauto
      · intro S hS
        rw [selectedRemainingMass_site (mem_filter.mp hS).2]

open Classical in
theorem selectedRemainingMass_pair_sum {P A D : Finset ℕ} (hA : A ⊆ P) (hD : D ⊆ P)
    (F : Finset ℕ → Finset ℕ → ℝ) :
    (∑ S ∈ P.powerset, ∑ R ∈ P.powerset,
      bernoulliSubsetMass P (fun p => 1/(p : ℝ)) S*
      bernoulliSubsetMass P (fun p => 1/(p : ℝ)) R*
      subsetRetentionMass S A*subsetRetentionMass R D*F (S \ A) (R \ D)) =
      ∑ U ∈ P.powerset, ∑ V ∈ P.powerset,
        fairSelectedRemainingMass P A U*fairSelectedRemainingMass P D V*F U V := by
  calc
    _ = ∑ S ∈ P.powerset,
        bernoulliSubsetMass P (fun p => 1/(p : ℝ)) S*subsetRetentionMass S A*
          (∑ R ∈ P.powerset, bernoulliSubsetMass P (fun p => 1/(p : ℝ)) R*
            subsetRetentionMass R D*F (S \ A) (R \ D)) := by
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro S _
      apply sum_congr rfl
      intro R _
      ring
    _ = ∑ S ∈ P.powerset,
        bernoulliSubsetMass P (fun p => 1/(p : ℝ)) S*subsetRetentionMass S A*
          (∑ V ∈ P.powerset, fairSelectedRemainingMass P D V*F (S \ A) V) := by
      simp_rw [selectedRemainingMass_sum hD]
    _ = ∑ U ∈ P.powerset, fairSelectedRemainingMass P A U*
        (∑ V ∈ P.powerset, fairSelectedRemainingMass P D V*F U V) :=
      selectedRemainingMass_sum hA (fun U =>
        ∑ V ∈ P.powerset, fairSelectedRemainingMass P D V*F U V)
    _ = _ := by simp_rw [mul_sum,mul_assoc]

open Classical in

theorem remainingPairFailure_site_sum (B L : ℕ) (τ C : ℝ) {A D : Finset ℕ}
    (hA : A ⊆ auxiliaryPrimes B) (hD : D ⊆ auxiliaryPrimes B) :
    (∑ S ∈ (auxiliaryPrimes B).powerset, ∑ R ∈ (auxiliaryPrimes B).powerset,
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*
      subsetRetentionMass S A*subsetRetentionMass R D*
        (if RegularPrimeSet B L τ C (S \ A) ∧ RegularPrimeSet B L τ C (R \ D)
          then 0 else 1)) = fairRemainingPairFailure B L τ C A D := by
  rw [selectedRemainingMass_pair_sum hA hD (fun U V =>
    if RegularPrimeSet B L τ C U ∧ RegularPrimeSet B L τ C V then 0 else 1)]
  unfold fairRemainingPairFailure
  apply sum_congr rfl
  intro U _
  apply sum_congr rfl
  intro V _
  split_ifs <;> simp only [mul_zero,mul_one]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SignedRemainderError.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
theorem signed_remaining_pair_error (B L : ℕ) (τ C : ℝ) {A D : Finset ℕ}
    (hA : A ⊆ auxiliaryPrimes B) (hD : D ⊆ auxiliaryPrimes B)
    (g h : Finset ℕ → ℝ) (hg : ∀ S, |g S| ≤ 1) (hh : ∀ R, |h R| ≤ 1) (F : ℝ) :
    |(∑ S ∈ (auxiliaryPrimes B).powerset, ∑ R ∈ (auxiliaryPrimes B).powerset,
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*g S*h R*
        subsetRetentionMass S A*subsetRetentionMass R D*F)-
      (∑ S ∈ (auxiliaryPrimes B).powerset, ∑ R ∈ (auxiliaryPrimes B).powerset,
        if RegularPrimeSet B L τ C (S \ A) ∧ RegularPrimeSet B L τ C (R \ D) then
          bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
          bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*g S*h R*
          subsetRetentionMass S A*subsetRetentionMass R D*F else 0)| ≤
      |F| *fairRemainingPairFailure B L τ C A D := by
  let P := auxiliaryPrimes B
  let μ := bernoulliSubsetMass P (fun p => 1/(p : ℝ))
  let w := fun S R => μ S*μ R*subsetRetentionMass S A*subsetRetentionMass R D
  let E := fun S R => RegularPrimeSet B L τ C (S \ A) ∧ RegularPrimeSet B L τ C (R \ D)
  have hμ (S : Finset ℕ) (hS : S ∈ P.powerset) : 0 ≤ μ S := by
    apply bernoulliSubsetMass_nonneg (mem_powerset.mp hS)
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (auxiliaryPrimes_prime B p hp).two_le
    exact ⟨by positivity,(div_le_one (by linarith)).mpr (by linarith)⟩
  have hr (S A : Finset ℕ) : 0 ≤ subsetRetentionMass S A := by
    unfold subsetRetentionMass
    split_ifs <;> positivity
  have hw (S R : Finset ℕ) (hS : S ∈ P.powerset) (hR : R ∈ P.powerset) : 0 ≤ w S R :=
    mul_nonneg (mul_nonneg (mul_nonneg (hμ S hS) (hμ R hR)) (hr S A)) (hr R D)
  have he :
      (∑ S ∈ P.powerset, ∑ R ∈ P.powerset, μ S*μ R*g S*h R*
        subsetRetentionMass S A*subsetRetentionMass R D*F)-
      (∑ S ∈ P.powerset, ∑ R ∈ P.powerset, if E S R then μ S*μ R*g S*h R*
        subsetRetentionMass S A*subsetRetentionMass R D*F else 0) =
      ∑ S ∈ P.powerset, ∑ R ∈ P.powerset,
        if E S R then 0 else w S R*g S*h R*F := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro S _
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro R _
    dsimp only [w]
    split_ifs <;> ring
  change |(∑ S ∈ P.powerset, ∑ R ∈ P.powerset, μ S*μ R*g S*h R*
      subsetRetentionMass S A*subsetRetentionMass R D*F)-
    (∑ S ∈ P.powerset, ∑ R ∈ P.powerset, if E S R then μ S*μ R*g S*h R*
      subsetRetentionMass S A*subsetRetentionMass R D*F else 0)| ≤ _
  rw [he]
  calc
    _ ≤ ∑ S ∈ P.powerset, ∑ R ∈ P.powerset,
        |if E S R then 0 else w S R*g S*h R*F| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun S _ => abs_sum_le_sum_abs _ _))
    _ ≤ ∑ S ∈ P.powerset, ∑ R ∈ P.powerset,
        w S R*|F| *(if E S R then 0 else 1) := by
      apply sum_le_sum
      intro S hS
      apply sum_le_sum
      intro R hR
      by_cases hE : E S R
      · rw [ite_eq_left hE,ite_eq_left hE,abs_zero,mul_zero]
      · rw [ite_eq_right hE,ite_eq_right hE,mul_one]
        simp only [abs_mul,abs_of_nonneg (hw S R hS hR)]
        have hgh : |g S| *|h R| ≤ 1 :=
          (mul_le_mul (hg S) (hh R) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
        calc
          _ = w S R*(|g S| *|h R|)*|F| := by ring
          _ ≤ w S R*1*|F| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgh (hw S R hS hR))
              (abs_nonneg F)
          _ = _ := by ring
    _ = |F| *(∑ S ∈ P.powerset, ∑ R ∈ P.powerset,
        w S R*(if E S R then 0 else 1)) := by
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro S _
      apply sum_congr rfl
      intro R _
      ring
    _ = _ := by
      rw [show (∑ S ∈ P.powerset, ∑ R ∈ P.powerset,
        w S R*(if E S R then 0 else 1)) = fairRemainingPairFailure B L τ C A D from
        remainingPairFailure_site_sum B L τ C hA hD]

end JointDickman

end OAI

end
