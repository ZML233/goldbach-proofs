import Mathlib

theorem Conjectures.Goldbach.JointKlTotal : (by
  classical
  exact
    ∀ N : ℕ, 8 ≤ N → Even N →
    let W := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ (m*(N-m)).Coprime 6)
    let A := fun S : Finset ℕ => ((S.filter Nat.Prime).card : ℝ)
    let B := fun S : Finset ℕ => ((S.filter (fun m => (N-m).Prime)).card : ℝ)
    let H := fun S : Finset ℕ => ((S.filter (fun m => m.Prime ∧ (N-m).Prime)).card : ℝ)
    let E := fun S : Finset ℕ => A S * B S / (S.card:ℝ)
    let L := fun S : Finset ℕ => if H S < E S then E S - H S + H S * Real.log (H S / E S) else 0
    let T := fun q r : ℕ => W.filter (fun m => m % q = r)
    let M := fun q : ℕ => ∑ r ∈ Finset.range q, E (T q r)
    let D := fun q : ℕ => ∑ r ∈ Finset.range q, L (T q r)
    ∀ q : ℕ, 0 < q → M q ≤ H W + Real.sqrt (2*M q*D q)) := by
  classical
  intro N _ _ W A B H E L T M D q hq
  have localBound (e h : ℝ) (hh : 0 ≤ h) (hlt : h < e) :
      (e - h)^2 ≤ 2 * e * (e - h + h * Real.log (h / e)) := by
    have he : 0 < e := hh.trans_lt hlt
    rcases hh.eq_or_lt with hz | hp
    · subst h
      simp only [sub_zero, zero_mul, add_zero]
      nlinarith [sq_nonneg e]
    have hratio : 0 < h / e := div_pos hp he
    have hlog := Real.sinh_le_self_iff.mpr
      (Real.log_nonpos hratio.le ((div_le_one he).mpr hlt.le))
    rw [Real.sinh_log hratio] at hlog
    have hm := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * e * h by positivity)
    have hid : 2 * e * h * ((h / e - (h / e)⁻¹) / 2) = h^2 - e^2 := by
      rw [inv_div]
      field_simp
    rw [hid] at hm
    nlinarith only [hm]
  have hH (S : Finset ℕ) : 0 ≤ H S := by
    dsimp only [H]
    positivity
  have hE (S : Finset ℕ) : 0 ≤ E S := by
    dsimp only [E, A, B]
    positivity
  let deficit := fun S : Finset ℕ => max 0 (E S - H S)
  have hcell (S : Finset ℕ) : 0 ≤ L S ∧ (deficit S)^2 ≤ 2 * E S * L S := by
    by_cases h : H S < E S
    · have he : 0 < E S := (hH S).trans_lt h
      have hb := localBound (E S) (H S) (hH S) h
      simp only [L, ite_eq_left h, deficit, max_eq_right (sub_nonneg.mpr h.le)]
      exact ⟨nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hb) (by positivity), hb⟩
    · simp [L, h, deficit, max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]
  have hcount : H W = ∑ r ∈ Finset.range q, H (T q r) := by
    let P := fun m : ℕ => m.Prime ∧ (N-m).Prime
    have hmap : Set.MapsTo (fun m : ℕ => m % q)
        (↑(W.filter P) : Set ℕ) (↑(Finset.range q) : Set ℕ) := by
      intro m _
      exact Finset.mem_range.mpr (Nat.mod_lt m hq)
    have hf := Finset.card_eq_sum_card_fiberwise hmap
    simp only [Finset.filter_comm P] at hf
    change ((W.filter P).card : ℝ) = ∑ r ∈ Finset.range q,
      (((W.filter (fun m => m % q = r)).filter P).card : ℝ)
    exact_mod_cast hf
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range q)
    (r := fun r => deficit (T q r)) (f := fun r => 2 * E (T q r))
    (g := fun r => L (T q r))
    (fun r _ => mul_nonneg (by norm_num) (hE _))
    (fun r _ => (hcell _).1) (fun r _ => (hcell _).2)
  rw [← Finset.mul_sum] at hcs
  have htotal : (∑ r ∈ Finset.range q, deficit (T q r)) ≤ Real.sqrt (2*M q*D q) :=
    Real.le_sqrt_of_sq_le hcs
  rw [hcount]
  calc
    M q ≤ ∑ r ∈ Finset.range q, (H (T q r) + deficit (T q r)) := by
      apply Finset.sum_le_sum
      intro r _
      exact sub_le_iff_le_add'.mp (le_max_right _ _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add_right htotal _
