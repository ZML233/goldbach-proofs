import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Defs

namespace Hat

open EightSecondProof OddGoldbach DswLeastPrime Polynomial Finset
open scoped Classical

noncomputable section

section
variable {F : Type} [Field F] [Fintype F]

private lemma series_inverse (s : Fˣ) (h : Polynomial F) :
    sing (-C ((s : F)⁻¹) * h) = sing h := by
  have hu : IsUnit (-C ((s : F)⁻¹) : Polynomial F) :=
    (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero s.ne_zero))).neg
  unfold sing
  refine tprod_congr fun π => ?_
  simp only [hu.dvd_mul_left]

private def summand (n y : ℕ) (f g : Multiset ℕ → ℝ) (P Q : Polynomial F) :=
  if Q.Monic ∧ Q.natDegree = n ∧ Squarefree (P * Q) ∧
      (∀ j ∈ typ P, y < j) ∧ (∀ j ∈ typ Q, y < j)
  then f (typ P) * g (typ Q) else 0

private lemma emp_inverse {p : ℕ} [CharP F p] (hp : 3 ≤ p) {n : ℕ} (κ : ℝ)
    (s : Fˣ) (h : Polynomial F)
    (f g : Multiset ℕ → ℝ)
    (hh : h ≠ 0 ∧ h - C (1 - (s : F)) * X^n ∈ degreeLT F n) :
    emp κ n s h f g = emp κ n s⁻¹ (-C ((s : F)⁻¹) * h) g f := by
  let _ : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
  have hv := mem_vectors.mpr (mem_degreeLT.mp hh.2)
  have hv' := mem_vectors.mpr (mem_degreeLT.mp (good_inverse s h hh).2)
  unfold emp
  rw [series_inverse]
  congr 1
  let a := dswG (s : F) h
  let b := dswG (↑(s⁻¹) : F) (-C ((s : F)⁻¹) * h)
  have hi : (↑(s⁻¹) : F) = (s : F)⁻¹ := by simp
  have ba (P : Polynomial F) : b (a P) = P := by
    dsimp only [a, b, dswG]
    rw [hi, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ s.ne_zero, map_one,
      one_mul, neg_mul, add_neg_cancel_right]
  have ab (P : Polynomial F) : a (b P) = P := by
    dsimp only [a, b, dswG]
    rw [hi, neg_mul, ← sub_eq_add_neg, ← mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ s.ne_zero,
      map_one, one_mul, sub_add_cancel]
  refine (TubeSieve.mon_sum n (fun P => summand n (y κ n) f g P (a P))).trans
    (Eq.trans ?_ (TubeSieve.mon_sum n (fun Q => summand n (y κ n) g f Q (b Q))).symm)
  rw [← monics_eq_mon hp n]
  refine Finset.sum_bij' (fun P _ => a P) (fun Q _ => b Q)
    (fun _ hP => G_mem_monics hv hP) (fun _ hQ => G_mem_monics hv' hQ)
    (fun P _ => ba P) (fun Q _ => ab Q) ?_
  intro P hP
  have hm := mem_monics.mp hP
  have ha : (a P).Monic ∧ (a P).natDegree = n := mem_monics.mp (G_mem_monics hv hP)
  rw [ba, summand, summand, mul_comm (a P) P, mul_comm (g (typ (a P)))]
  exact if_congr
    ⟨fun t => ⟨hm.1, hm.2, t.2.2.1, t.2.2.2.2, t.2.2.2.1⟩,
     fun t => ⟨ha.1, ha.2, t.2.2.1, t.2.2.2.2, t.2.2.2.1⟩⟩ rfl rfl

end

lemma van_flip (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (f g : ℕ → Multiset ℕ → ℝ)
    (hv : Vanish (F := F) (fun κ n s h => emp κ n s h (f n) (g n))) :
    Vanish (F := F) (fun κ n s h => emp κ n s h (g n) (f n)) := by
  have hp : 3 ≤ ringChar F := by
    have h := (CharP.char_is_prime F (ringChar F)).two_le
    have hn : ringChar F ≠ 2 := by
      intro h'
      apply h2
      have heq := CharP.cast_eq_zero F (ringChar F)
      rw [h'] at heq
      simpa using heq
    omega
  intro ε hε
  obtain ⟨k, hk, hbound⟩ := hv ε hε
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  filter_upwards [hbound κ hκ hκk] with n hn
  intro s h hh
  rw [emp_inverse hp κ s h (g n) (f n) hh]
  exact hn s⁻¹ _ (good_inverse s h hh)

lemma van_add {F : Type} [Field F] {f g : ℝ → ℕ → Fˣ → Polynomial F → ℝ}
    (hf : Vanish f) (hg : Vanish g) :
    Vanish (fun κ n s h => f κ n s h + g κ n s h) := by
  intro ε hε
  obtain ⟨u, hu, hfu⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨v, hv, hgv⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨min u v, lt_min hu hv, fun κ hκ hκk => ?_⟩
  filter_upwards [hfu κ hκ (le_min_iff.mp hκk).1, hgv κ hκ (le_min_iff.mp hκk).2]
    with n hn hn'
  intro s h hh
  exact (abs_add_le _ _).trans
    ((add_le_add (hn s h hh) (hn' s h hh)).trans (add_halves ε).le)

lemma van_sum {F : Type} [Field F] {m : ℕ} (f : Fin m → ℝ → ℕ → Fˣ → Polynomial F → ℝ)
    (hf : ∀ i, Vanish (f i)) :
    Vanish (fun κ n s h => ∑ i, f i κ n s h) := by
  induction m with
  | zero =>
    intro ε hε
    refine ⟨1, one_pos, fun _ _ _ => Filter.Eventually.of_forall fun _ _ _ _ => ?_⟩
    simpa using hε.le
  | succ m ih =>
    simp only [Fin.sum_univ_succ]
    exact van_add (hf 0) (ih (fun i => f i.succ) (fun i => hf i.succ))

lemma van_mul {F : Type} [Field F] (c : ℝ) {f : ℝ → ℕ → Fˣ → Polynomial F → ℝ}
    (hf : Vanish f) : Vanish (fun κ n s h => c * f κ n s h) := by
  intro ε hε
  have hc : 0 < |c| + 1 := by positivity
  obtain ⟨k, hk, hbound⟩ := hf (ε / (|c| + 1)) (div_pos hε hc)
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  filter_upwards [hbound κ hκ hκk] with n hn
  intro s h hh
  rw [abs_mul, mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (abs_nonneg _)).trans ((le_div_iff₀ hc).mp (hn s h hh))

end
end Hat
