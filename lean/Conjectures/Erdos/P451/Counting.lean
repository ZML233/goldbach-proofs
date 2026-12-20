import Conjectures.Erdos.P451.Defs

/-!
Counting near-integral frequencies with restricted product height.
Based on Adam Henriksson, Short intervals for the prime avoidance problem
of Erdős, 2026, Section 3, Lemma 4, https://zenodo.org/records/25166155.
The height bound selects coordinates before we discard primes. Its local
condition permits zero columns, so no primitive normalization is needed.
-/

noncomputable section
namespace Erdos451

open Filter Finset Real
open scoped Classical

private lemma count_log_weight {p : ℕ} (x : ZMod p) : 0 ≤ log (weight x) := by
  apply Real.log_nonneg
  unfold weight
  exact le_add_of_nonneg_right (norm_nonneg _)

private lemma count_log_height {P : Finset ℕ} {h : Freq P} {x : ℝ}
    (hh : heightW h ≤ exp x) : ∑ p : ↥P, log (weight (h p)) ≤ x := by
  have hw (p : ↥P) : 0 < weight (h p) := by unfold weight; positivity
  rw [← Real.log_prod (fun p _ => (hw p).ne')]
  exact (Real.log_le_iff_le_exp (prod_pos fun p _ => hw p)).mpr hh

/- Charge every excluded prime to any coordinate violating the cutoff.
   After summation each coordinate pays at most A times scale k. -/
private lemma count_good_primes {m k B : ℕ} {P : Finset ℕ} {A : ℝ}
    (hm : 3 ≤ m) (hk : 1 ≤ k) (ha : 0 < A)
    (hb : ((m : ℝ) - 2) * m * A ≤ log (1 + (B : ℝ)))
    (hp : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ P, p < 2*k)
    (w : Fin m → Freq P) (hw : ∀ i, heightW (w i) ≤ exp (A * scale k)) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧
      (∀ p ∈ S, ∃ t : ↥P, t.val = p ∧ ∀ i, ‖(w i t).valMinAbs‖ ≤ (B : ℝ)) ∧
      ((m : ℝ) - 2) * (log (pp P : ℝ) - log (∏ p ∈ S, (p : ℝ))) ≤ (k : ℝ) := by
  let good := fun t : ↥P => ∀ i, ‖(w i t).valMinAbs‖ ≤ (B : ℝ)
  let G := univ.filter good
  let D := univ.filter fun t : ↥P => ¬ good t
  let S := G.image Subtype.val
  have hS (p : ℕ) (h : p ∈ S) : ∃ t : ↥P, t.val = p ∧ good t := by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp h
    exact ⟨t, rfl, (mem_filter.mp ht).2⟩
  have hpS (p : ℕ) (h : p ∈ S) : Nat.Prime p := by
    obtain ⟨t, rfl, _⟩ := hS p h
    exact hp t.val t.property
  refine ⟨S, hpS, hS, ?_⟩
  let L : ℝ := log (2 * (k : ℝ))
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hL : 0 < L := Real.log_pos (by linarith)
  have hmA : 0 < (m : ℝ) * A := by positivity
  have hm2 : 0 ≤ (m : ℝ) - 2 := by linarith
  let W := fun t : ↥P => ∑ i : Fin m, log (weight (w i t))
  have hW (t : ↥P) : 0 ≤ W t := sum_nonneg fun _ _ => count_log_weight _
  have hsum : ∑ t : ↥P, W t ≤ (m : ℝ) * (A * scale k) := by
    unfold W
    rw [sum_comm]
    apply le_trans (sum_le_sum (fun i _ => count_log_height (hw i)))
    simp
  have hbad (t : ↥P) (ht : t ∈ D) :
      ((m : ℝ) * A) * (((m : ℝ) - 2) * log (t.val : ℝ)) ≤ L * W t := by
    have hng : ¬ ∀ i, ‖(w i t).valMinAbs‖ ≤ (B : ℝ) := (mem_filter.mp ht).2
    obtain ⟨i, hi⟩ := not_forall.mp hng
    have hwi : log (1 + (B : ℝ)) ≤ log (weight (w i t)) :=
      Real.log_le_log (by positivity) (add_le_add_right (not_le.mp hi).le _)
    have hcost : ((m : ℝ) - 2) * m * A ≤ W t :=
      hb.trans (hwi.trans (single_le_sum (fun j _ => count_log_weight (w j t)) (mem_univ i)))
    have hlog : log (t.val : ℝ) ≤ L := by
      have ht0 := (hp t.val t.property).pos
      apply Real.log_le_log (by exact_mod_cast ht0)
      exact_mod_cast (hu t.val t.property).le
    calc
      _ = log (t.val : ℝ) * (((m : ℝ) - 2) * m * A) := by ring
      _ ≤ L * (((m : ℝ) - 2) * m * A) :=
        mul_le_mul_of_nonneg_right hlog (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hcost hL.le
  have hD : ((m : ℝ) - 2) * (∑ t ∈ D, log (t.val : ℝ)) ≤ (k : ℝ) := by
    apply le_of_mul_le_mul_left _ hmA
    calc
      _ = ∑ t ∈ D, ((m : ℝ) * A) * (((m : ℝ) - 2) * log (t.val : ℝ)) := by
        rw [mul_sum, mul_sum]
      _ ≤ ∑ t ∈ D, L * W t := sum_le_sum hbad
      _ = L * ∑ t ∈ D, W t := (mul_sum _ _ _).symm
      _ ≤ L * ((m : ℝ) * (A * scale k)) :=
        mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (subset_univ D)
          (fun t _ _ => hW t)).trans hsum) hL.le
      _ = (m : ℝ) * A * k := by
        change L * ((m : ℝ) * (A * ((k : ℝ) / L))) = _
        field_simp
  have hfull : log (pp P : ℝ) = ∑ t : ↥P, log (t.val : ℝ) := by
    unfold pp
    rw [Nat.cast_prod, Real.log_prod, sum_coe_sort P (fun p : ℕ => log (p : ℝ))]
    intro p h
    exact_mod_cast (hp p h).ne_zero
  have hgood : log (∏ p ∈ S, (p : ℝ)) = ∑ t ∈ G, log (t.val : ℝ) := by
    rw [Real.log_prod (fun p h => by exact_mod_cast (hpS p h).ne_zero)]
    exact sum_image (f := fun p : ℕ => log (p : ℝ)) Subtype.val_injective.injOn
  have heq : (∑ t ∈ G, log (t.val : ℝ)) + (∑ t ∈ D, log (t.val : ℝ)) =
      ∑ t : ↥P, log (t.val : ℝ) :=
    sum_filter_add_sum_filter_not univ good (fun t => log (t.val : ℝ))
  rw [hfull, hgood, ← heq, add_sub_cancel_left]
  exact hD

private lemma count_impossible {m k : ℕ} {L L' C η : ℝ}
    (hη : 26 < ((m : ℝ) + 1) * η) (hC : C < (k : ℝ))
    (hL : L ≤ 8 * (k : ℝ))
    (hloss : ((m : ℝ) - 2) * (L - L') ≤ (k : ℝ))
    (hheight : ((m : ℝ) - 2) * L' ≤
      ((m : ℝ) + 1) * (L + -η * (k : ℝ)) + C) : False := by
  have hmul := mul_le_mul_of_nonneg_right hη.le (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  linarith only [hmul, hC, hL, hloss, hheight]

private lemma count_integer_zero {n : ℤ} (h : ‖n‖ < 1) : n = 0 := by
  by_contra hn
  have h1 : (1 : ℝ) ≤ ‖n‖ := by
    rw [Int.norm_eq_abs]
    exact_mod_cast Int.one_le_abs hn
  exact h.not_ge h1

theorem count_small
    (height_bound : ∀ (m : ℕ), 3 ≤ m → ∀ B : ℕ,
      ∃ C : ℝ, ∃ r : ℕ, ∀ T : Finset ℤ, r < T.card →
        ∃ z : Fin m → ℤ, (∀ i, z i ∈ T) ∧
          ∀ (S : Finset ℕ) (H : ℝ), 1 ≤ H → (∀ i, ‖z i‖ ≤ H) →
            (∀ p ∈ S, Nat.Prime p) →
            (∀ p ∈ S, ∃ c : ℤ, ∀ i, ∃ y : ℤ, ‖y‖ ≤ (B : ℝ) ∧ (p : ℤ) ∣ z i - c * y) →
            ((m : ℝ) - 2) * Real.log (∏ p ∈ S, (p : ℝ)) ≤
              ((m : ℝ) + 1) * Real.log H + C)
    (frequency_labels : ∀ (P : Finset ℕ) (R : ℕ),
      (∀ p ∈ P, Nat.Prime p) → (∀ p ∈ P, Nat.Coprime p R) →
      ∃ z : Freq P → ℤ, Function.Injective z ∧
        (∀ h, ‖z h‖ = (pp P : ℝ) * gap (theta R h)) ∧
        (∀ p : ↥P, ∃ c : ℤ, ∀ h, (p.val : ℤ) ∣ z h - c * (h p).valMinAbs))
    (A η : ℝ) (hA : 0 < A) (hη : 0 < η) :
    ∃ B : ℕ, ∀ᶠ k : ℕ in atTop, ∀ (P : Finset ℕ) (R : ℕ) [∀ p : ↥P, NeZero p.val],
      (∀ p ∈ P, Nat.Prime p) → (∀ p ∈ P, p < 2*k) →
      (∀ p ∈ P, Nat.Coprime p R) → log (pp P : ℝ) ≤ 8*k →
      (univ.filter fun h : Freq P =>
        heightW h ≤ exp (A * scale k) ∧ gap (theta R h) ≤ exp (-η * k)).card ≤ B := by
  obtain ⟨m, hm0⟩ := exists_nat_gt (max 3 (26 / η))
  have hm : 3 ≤ m := by
    exact_mod_cast ((le_max_left _ _).trans hm0.le : (3 : ℝ) ≤ m)
  have hmη : 26 < ((m : ℝ) + 1) * η := by
    apply (div_lt_iff₀ hη).mp
    exact ((le_max_right _ _).trans_lt hm0).trans (lt_add_one _)
  obtain ⟨B, hB0⟩ := exists_nat_gt (exp (((m : ℝ) - 2) * m * A))
  have hB : ((m : ℝ) - 2) * m * A ≤ log (1 + (B : ℝ)) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith)
  obtain ⟨C, r, hselect⟩ := height_bound m hm B
  refine ⟨max r 1, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop C)]
    with k hk hkC
  intro P R _ hp hu hc hlog
  let F := univ.filter fun h : Freq P =>
    heightW h ≤ exp (A * scale k) ∧ gap (theta R h) ≤ exp (-η * k)
  change F.card ≤ max r 1
  obtain ⟨z, hinj, hnorm, hmod⟩ := frequency_labels P R hp hc
  let H := (pp P : ℝ) * exp (-η * k)
  have hsize (h : Freq P) (hh : h ∈ F) : ‖z h‖ ≤ H := by
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left (mem_filter.mp hh).2.2 (Nat.cast_nonneg _)
  rcases lt_or_ge H 1 with hsmall | hlarge
  · apply le_trans _ (le_max_right _ _)
    apply card_le_one.mpr
    intro x hx y hy
    exact hinj ((count_integer_zero ((hsize x hx).trans_lt hsmall)).trans
      (count_integer_zero ((hsize y hy).trans_lt hsmall)).symm)
  · by_contra! hbig
    have ht : r < (F.image z).card := by
      rw [card_image_of_injective F hinj]
      exact (le_max_left _ _).trans_lt hbig
    obtain ⟨v, hv, hheight⟩ := hselect (F.image z) ht
    choose w hw he using fun i => mem_image.mp (hv i)
    have hcoord (i : Fin m) : ‖v i‖ ≤ H := by rw [← he i]; exact hsize _ (hw i)
    obtain ⟨S, hpS, htS, hloss⟩ := count_good_primes hm hk hA hB hp hu w
      (fun i => (mem_filter.mp (hw i)).2.1)
    have hlocal : ∀ p ∈ S, ∃ c : ℤ, ∀ i, ∃ y : ℤ,
        ‖y‖ ≤ (B : ℝ) ∧ (p : ℤ) ∣ v i - c * y := by
      intro p hps
      obtain ⟨t, rfl, ht⟩ := htS p hps
      obtain ⟨c, hct⟩ := hmod t
      refine ⟨c, fun i => ⟨(w i t).valMinAbs, ht i, ?_⟩⟩
      rw [← he i]
      exact hct _
    have hmain := hheight S H hlarge hcoord hpS hlocal
    have hpp : (pp P : ℝ) ≠ 0 := by
      exact_mod_cast (show pp P ≠ 0 from prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero))
    rw [show log H = log (pp P : ℝ) + -η * k by
      unfold H
      rw [Real.log_mul hpp (exp_pos _).ne', Real.log_exp]] at hmain
    exact count_impossible hmη hkC hlog hloss hmain

end Erdos451
end
