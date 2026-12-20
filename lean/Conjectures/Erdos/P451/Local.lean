import Conjectures.Erdos.P943.Part048
import Conjectures.Erdos.P451.Forms

/-!
Control of local losses by divisibility of all but one member of a basis.
In particular the column of residues may vanish identically.
-/

noncomputable section
namespace Erdos451

open Real NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

private lemma fin_abs (w : FinPlace ℚ) (z : ℤ) : w.abv (z : ℚ) ≤ 1 := by
  simpa using w.abv_le_one (z : 𝓞 ℚ)

private lemma fin_unit (w : FinPlace ℚ) (z : ℤ) :
    w.abv (z : ℚ) = 1 ↔ ¬ (w.resPrime.val : ℤ) ∣ z := by
  simpa [w.intCast_mem] using w.abv_eq_one_iff (z : 𝓞 ℚ)

private lemma fin_gain (w : FinPlace ℚ) {z : ℤ} (hz : (z : ℚ) ≠ 0)
    (hd : (w.resPrime.val : ℤ) ∣ z) :
    log w.resPrime.val ≤ -log (w.abv (z : ℚ)) := by
  have hu : w.abv (z : ℚ) ≤ (w.resPrime.val : ℝ)⁻¹ := by
    obtain ⟨a, rfl⟩ := hd
    rw [Int.cast_mul, Int.cast_natCast, map_mul, w.abv_resPrime]
    exact mul_le_of_le_one_right (by positivity) (fin_abs w a)
  have hh := log_le_log (w.abv.pos hz) hu
  rw [log_inv] at hh
  linarith

private lemma fin_prod (w : FinPlace ℚ) (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    -log (w.abv ((∏ p ∈ S, p : ℕ) : ℚ)) =
      if w.resPrime.val ∈ S then log w.resPrime.val else 0 := by
  have hu (p : ℕ) (hp : p ∈ S) (hne : p ≠ w.resPrime.val) : w.abv (p : ℚ) = 1 := by
    have hh : ¬ w.resPrime.val ∣ p := fun h =>
      hne ((Nat.prime_dvd_prime_iff_eq w.resPrime.property (hs p hp)).mp h).symm
    simpa using (fin_unit w p).mpr (by exact_mod_cast hh)
  rw [Nat.cast_prod, map_prod]
  by_cases h : w.resPrime.val ∈ S
  · rw [ite_eq_left h, Finset.prod_eq_single_of_mem _ h hu, w.abv_resPrime, log_inv, neg_neg]
  · rw [ite_eq_right h, Finset.prod_eq_one fun p hp => hu p hp (by rintro rfl; contradiction)]
    simp

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype β] [Nonempty β]

private lemma finite_local (M : β → Change ι) (z : ι → ℤ)
    (ha : ∀ j, point M z j ≠ 0) (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p)
    (good : ∀ p ∈ S, ∃ (b : β) (i : ι), ∀ j, j ≠ i → (p : ℤ) ∣ values M z (b,j))
    (w : FinPlace ℚ) :
    ∃ b : β, (Fintype.card ι - 2 : ℝ) * (-log (w.abv ((∏ p ∈ S, p : ℕ) : ℚ))) +
      localRad (point M z) (.fin w) ≤
      ∑ i, -log (w.abv (point M z (b,i))) := by
  let p := w.resPrime.val
  let l (j : β × ι) := -log (w.abv (point M z j))
  have hlo (j) : 0 ≤ l j :=
    neg_nonneg.mpr (log_nonpos (w.abv.nonneg _) (fin_abs w _))
  have hhi (j) (h : (p : ℤ) ∣ values M z j) : log p ≤ l j :=
    fin_gain w (z := values M z j) (ha j) h
  have hr : localRad (point M z) (.fin w) ≤ log p := by
    refine (localRad_le _ _).trans ?_
    change log (p : ℝ) / (w.e : ℝ) ≤ log (p : ℝ)
    have hp : 1 ≤ (p : ℝ) := by exact_mod_cast w.resPrime.property.one_lt.le
    exact div_le_self (log_nonneg hp) (by exact_mod_cast w.e_pos)
  rw [fin_prod w S hs]
  by_cases hp : p ∈ S
  · rw [ite_eq_left hp]
    obtain ⟨b,i,hi⟩ := good p hp
    refine ⟨b, ?_⟩
    have hsum : ((Fintype.card ι : ℝ) - 1) * log p ≤ ∑ j, l (b,j) := by
      calc
        _ = ∑ _j ∈ Finset.univ.erase i, log p := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
        _ ≤ ∑ j ∈ Finset.univ.erase i, l (b,j) :=
          Finset.sum_le_sum fun j hj => hhi _ (hi j (Finset.mem_erase.mp hj).1)
        _ ≤ ∑ j, l (b,j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => hlo _
    change _ ≤ ∑ j, l (b,j)
    change ((Fintype.card ι : ℝ) - 2) * log p + _ ≤ _
    linarith only [hsum, hr]
  · rw [ite_eq_right hp, mul_zero, zero_add]
    by_cases h : ∀ j, w.abv (point M z j) = 1
    · refine ⟨Classical.arbitrary β, ?_⟩
      have he : localRad (point M z) (.fin w) = 0 :=
        localRad_eq_zero fun i j => (h i).trans (h j).symm
      rw [he]
      exact Finset.sum_nonneg fun _ _ => hlo _
    · push Not at h
      obtain ⟨⟨b,i⟩,hi⟩ := h
      have hd := not_not.mp (mt (fin_unit w (values M z (b,i))).mpr hi)
      refine ⟨b, hr.trans ((hhi (b,i) hd).trans ?_)⟩
      exact Finset.single_le_sum (f := fun j => l (b,j)) (fun _ _ => hlo _) (Finset.mem_univ i)


private lemma local_estimate (M : β → Change ι) (z : ι → ℤ)
    (ha : ∀ j, point M z j ≠ 0) (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p)
    (good : ∀ p ∈ S, ∃ (b : β) (i : ι), ∀ j, j ≠ i → (p : ℤ) ∣ values M z (b,j))
    (H : ℝ) (hH : 0 < H) (hz : ∀ j, ‖values M z j‖ ≤ H) (v : Place ℚ) :
    ∃ b : β,
      (Fintype.card ι - 2 : ℝ) *
        (Gauge.arch v (log ((∏ p ∈ S, p : ℕ) : ℝ)) -
          log (v.abv ((∏ p ∈ S, p : ℕ) : ℚ))) +
      localRad (point M z) v +
      (Fintype.card ι + 1 : ℝ) * log (v.abvMax (point M z)) ≤
      (∑ i, lam (point M z) v (b,i)) + Gauge.arch v ((Fintype.card ι + 1 : ℝ) * log H) := by
  cases v with
  | fin w =>
    obtain ⟨b,hb⟩ := finite_local M z ha S hs good w
    refine ⟨b, ?_⟩
    have hmax : log ((Place.fin w).abvMax (point M z)) ≤ 0 := by
      exact log_nonpos ((Place.fin w).abvMax_nonneg _)
        ((Place.fin w).abvMax_le zero_le_one (fun _ => fin_abs w _))
    simp only [Gauge.arch, Gauge.isArch_place, Place.not_isInf_fin, ite_false, zero_sub, add_zero,
      lam, Place.abv_fin, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [Finset.sum_neg_distrib] at hb
    linarith only [hb, hmax]
  | inf w =>
    let b := Classical.arbitrary β
    refine ⟨b, ?_⟩
    have hmax : log ((Place.inf w).abvMax (point M z)) ≤ log H := by
      refine log_le_log ?_ ((Place.inf w).abvMax_le hH.le ?_)
      · let j := Classical.arbitrary (β × ι)
        exact lt_of_lt_of_le ((Place.inf w).abv.pos (ha j))
          ((Place.inf w).le_abvMax (Set.finite_range _) j)
      · intro j
        change w (values M z j : ℚ) ≤ H
        rw [InfinitePlace.map_intCast]
        exact hz j
    have hs0 : 0 ≤ ∑ i, lam (point M z) (.inf w) (b,i) :=
      Finset.sum_nonneg fun _ _ => lam_nonneg ha _ _
    have hw : (Place.inf w).abv ((∏ p ∈ S, p : ℕ) : ℚ) = ((∏ p ∈ S, p : ℕ) : ℝ) :=
      w.map_natCast _
    rw [Gauge.arch_eq (Place.isInf_inf w), Gauge.arch_eq (Place.isInf_inf w),
      hw, sub_self, mul_zero, localRad_inf, zero_add, zero_add]
    exact le_add_of_nonneg_of_le hs0 (mul_le_mul_of_nonneg_left hmax (by positivity))

theorem local_mean (M : β → Change ι) (z : ι → ℤ)
    (ha : ∀ j, point M z j ≠ 0) (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p)
    (good : ∀ p ∈ S, ∃ (b : β) (i : ι), ∀ j, j ≠ i → (p : ℤ) ∣ values M z (b,j))
    (H : ℝ) (hH : 0 < H) (hz : ∀ j, ‖values M z j‖ ≤ H) :
    ∃ sel : Place ℚ → β,
      (Fintype.card ι - 2 : ℝ) * log (∏ p ∈ S, (p : ℝ)) + radical (point M z) +
        (Fintype.card ι + 1 : ℝ) * projectiveHeight (point M z) ≤
      Gauge.mean (fun v => ∑ i, lam (point M z) v (sel v,i)) +
        (Fintype.card ι + 1 : ℝ) * log H := by
  choose sel hsel using local_estimate M z ha S hs good H hH hz
  refine ⟨sel, ?_⟩
  let D := ∏ p ∈ S, p
  have hD := ((Gauge.hasMean_arch (P := Place ℚ) (log (D : ℝ))).sub
    (Gauge.hasMean_log (D : ℚ))).const_mul (Fintype.card ι - 2 : ℝ)
  have hr : Gauge.HasMean (localRad (point M z)) (radical (point M z)) :=
    ⟨localRad_fin ha, (radical_eq_mean _).symm⟩
  have hh := (OAI.NumberTheory.ABC.hasMean_projectiveHeight
    (Set.finite_range (point M z))).const_mul (Fintype.card ι + 1 : ℝ)
  have hl := (light_sum_lam (point M z) (fun v => Prod.mk (sel v))).hasMean
  have hf := ((hD.add hr).add hh).le (hl.add
    (Gauge.hasMean_arch ((Fintype.card ι + 1 : ℝ) * log H))) hsel
  simpa only [D, Nat.cast_prod, sub_zero] using hf

end Erdos451
