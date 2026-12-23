import Mathlib
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Basic

section
open Polynomial
open scoped Classical

namespace FruitG1Affine.Lift

section

variable {F : Type*} [Field F] [Fintype F] {N d : ℕ}

private theorem class_card_le {Q : F[X]} (hQ : Q.Monic) (hd : Q.natDegree = d)
    (hN : d ≤ N) (b : F[X]) :
    ((Finset.univ : Finset (OddTwin.M F N)).filter (fun Y => Q ∣ Y.val - b)).card ≤
      (Fintype.card F) ^ (N - d) := by
  let quot : OddTwin.M F N → OddTwin.M F (N - d) := fun Y => by
    have hle : Q.degree ≤ Y.val.degree := by
      rw [degree_eq_natDegree hQ.ne_zero, hd, degree_eq_natDegree Y.2.1.ne_zero, Y.2.2]
      exact_mod_cast hN
    refine ⟨Y.val /ₘ Q, (leadingCoeff_divByMonic_of_monic hQ hle).trans Y.2.1.leadingCoeff, ?_⟩
    rw [natDegree_divByMonic _ hQ, Y.2.2, hd]
  rw [← OddTwin.card_M F (N - d), ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn quot (fun _ _ => Finset.mem_univ _) ?_
  intro Y hY Z hZ heq
  have hy : Q ∣ Y.val - b := (Finset.mem_filter.mp hY).2
  have hz : Q ∣ Z.val - b := (Finset.mem_filter.mp hZ).2
  have hrem := (modByMonic_eq_of_dvd_sub hQ hy).trans (modByMonic_eq_of_dvd_sub hQ hz).symm
  have hquot : Y.val /ₘ Q = Z.val /ₘ Q := congrArg Subtype.val heq
  apply Subtype.ext
  calc
    Y.val = modByMonic Y.val Q + Q * (Y.val /ₘ Q) := (modByMonic_add_div _ _).symm
    _ = Z.val := by rw [hrem, hquot, modByMonic_add_div]

private theorem class_norm_le {Q : F[X]} (hQ : Q.Monic) (hd : Q.natDegree = d)
    (hN : d ≤ N) (b : F[X]) (γ : OddTwin.M F N → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hγ : ∀ Y, ‖γ Y‖ ≤ B) :
    ‖∑ Y : OddTwin.M F N, if Q ∣ Y.val - b then γ Y else 0‖ ≤
      B * (Fintype.card F : ℝ) ^ (N - d) := by
  let S := (Finset.univ : Finset (OddTwin.M F N)).filter (fun Y => Q ∣ Y.val - b)
  have hc : (S.card : ℝ) ≤ (Fintype.card F : ℝ) ^ (N - d) := by
    exact_mod_cast class_card_le hQ hd hN b
  rw [← Finset.sum_filter]
  calc
    ‖∑ Y ∈ S, γ Y‖ ≤ ∑ Y ∈ S, ‖γ Y‖ := norm_sum_le _ _
    _ ≤ ∑ _Y ∈ S, B := Finset.sum_le_sum fun Y _ => hγ Y
    _ = B * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hc hB

private theorem representatives {g P a : F[X]} (hP : P.Monic) (hd : P.natDegree = d)
    (hirr : Irreducible P) (hcop : IsCoprime g P) (ha : IsCoprime a g) :
    ∃ b : OddTwin.V F d → F[X],
      (∀ r, r ≠ 0 → IsCoprime (b r) (g * P)) ∧
      (∀ r Y, g * P ∣ Y - b r ↔ g ∣ Y - a ∧ modByMonic Y P = r.val) := by
  have hcrt := hcop
  obtain ⟨u, v, huv⟩ := hcop
  let b : OddTwin.V F d → F[X] := fun r => a + g * (u * (r.val - a))
  have hbg (r : OddTwin.V F d) : g ∣ b r - a := by
    exact ⟨u * (r.val - a), by dsimp only [b]; ring⟩
  have hbp (r : OddTwin.V F d) : modByMonic (b r) P = r.val := by
    have hdvd : P ∣ b r - r.val := by
      refine ⟨v * (a - r.val), ?_⟩
      dsimp only [b]
      linear_combination (r.val - a) * huv
    refine (modByMonic_eq_of_dvd_sub hP hdvd).trans ((modByMonic_eq_self_iff hP).mpr ?_)
    rw [degree_eq_natDegree hP.ne_zero, hd]
    exact mem_degreeLT.mp r.property
  refine ⟨b, ?_, ?_⟩
  · intro r hr
    apply IsCoprime.mul_right
    · obtain ⟨s, t, hst⟩ := ha
      obtain ⟨z, hz⟩ := hbg r
      refine ⟨s, t - s * z, ?_⟩
      linear_combination hst + s * hz
    · apply IsCoprime.symm
      apply hirr.coprime_iff_not_dvd.mpr
      intro hdiv
      exact hr (Subtype.ext ((hbp r).symm.trans ((modByMonic_eq_zero_iff_dvd hP).mpr hdiv)))
  · intro r Y
    have hleft : g ∣ Y - b r ↔ g ∣ Y - a := by
      constructor
      · intro h
        simpa only [sub_add_sub_cancel] using dvd_add h (hbg r)
      · intro h
        simpa only [sub_sub_sub_cancel_right] using dvd_sub h (hbg r)
    have hright : P ∣ Y - b r ↔ modByMonic Y P = r.val := by
      rw [← modByMonic_eq_zero_iff_dvd hP, sub_modByMonic, sub_eq_zero, hbp]
    rw [← hleft, ← hright]
    exact ⟨fun h => ⟨(dvd_mul_right g P).trans h, (dvd_mul_left P g).trans h⟩,
      fun h => hcrt.mul_dvd h.1 h.2⟩

end

theorem unit_class_bound {F : Type*} [Field F] [Fintype F]
    {N m l : ℕ} {g P : F[X]} {U B : ℝ} (γ : OddTwin.M F N → ℂ)
    (hg : g.Monic) (hgm : g.natDegree = m)
    (hP : P.Monic) (hPl : P.natDegree = l) (hirr : Irreducible P)
    (hcop : IsCoprime g P) (hN : m + l ≤ N)
    (hU : 0 ≤ U) (hB : 0 ≤ B) (hγ : ∀ Y, ‖γ Y‖ ≤ B)
    (hlift : ∀ a' : F[X], IsCoprime a' (g * P) →
      ‖∑ Y : OddTwin.M F N, if g * P ∣ Y.val - a' then γ Y else 0‖ ≤
        U * (Fintype.card F : ℝ) ^ (N - (m + l))) :
    ∀ a : F[X], IsCoprime a g →
      ‖∑ Y : OddTwin.M F N, if g ∣ Y.val - a then γ Y else 0‖ ≤
        (U + B * (Fintype.card F : ℝ) ^ (-(l : ℝ))) *
          (Fintype.card F : ℝ) ^ (N - m) := by
  intro a ha
  obtain ⟨b, hunit, hclass⟩ := representatives hP hPl hirr hcop ha
  let q : ℝ := Fintype.card F
  let S := fun r : OddTwin.V F l =>
    ∑ Y : OddTwin.M F N, if g * P ∣ Y.val - b r then γ Y else 0
  have hsum : (∑ Y : OddTwin.M F N, if g ∣ Y.val - a then γ Y else 0) =
      ∑ r : OddTwin.V F l, S r := by
    unfold S
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro Y _
    let t : OddTwin.V F l := ⟨modByMonic Y.val P, by
      rw [mem_degreeLT, ← hPl, ← degree_eq_natDegree hP.ne_zero]
      exact degree_modByMonic_lt _ hP⟩
    rw [Finset.sum_eq_single t]
    · simp only [hclass, show modByMonic Y.val P = t.val from rfl, and_true]
    · intro r _ hne
      exact if_neg fun h => hne (Subtype.ext (hclass r Y.val |>.mp h).2.symm)
    · exact fun h => (h (Finset.mem_univ t)).elim
  have hpow : q ^ (N - m) = q ^ l * q ^ (N - (m + l)) := by
    rw [← pow_add, show l + (N - (m + l)) = N - m by omega]
  have hq : 0 < q := by unfold q; positivity
  have hzero : ‖S 0‖ ≤ B * q ^ (N - (m + l)) := by
    have hd : (g * P).natDegree = m + l := by rw [hg.natDegree_mul hP, hgm, hPl]
    exact class_norm_le (hg.mul hP) hd hN (b 0) γ hB hγ
  rw [hsum]
  calc
    ‖∑ r, S r‖ ≤ ∑ r, ‖S r‖ := norm_sum_le _ _
    _ ≤ ∑ r : OddTwin.V F l, (U * q ^ (N - (m + l)) +
        if r = 0 then B * q ^ (N - (m + l)) else 0) := by
      refine Finset.sum_le_sum ?_
      intro r _
      by_cases hr : r = 0
      · subst r
        rw [if_pos rfl]
        exact hzero.trans (le_add_of_nonneg_left (by positivity))
      · rw [if_neg hr, add_zero]
        exact hlift (b r) (hunit r hr)
    _ = q ^ l * (U * q ^ (N - (m + l))) + B * q ^ (N - (m + l)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        OddTwin.card_V]
      simp [q]
    _ = (U + B * q ^ (-(l : ℝ))) * q ^ (N - m) := by
      rw [Real.rpow_neg hq.le, Real.rpow_natCast, hpow]
      field_simp
      <;> ring

end FruitG1Affine.Lift
end
