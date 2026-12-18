import QuarterScale12
namespace QuarterFifth.Dyadic11
open Finset DirichletCharacter
open scoped Classical
noncomputable section

def primeWindow12 (N m l : ℕ) {n : ℕ} (χ : DirichletCharacter ℂ n) (H : ℝ) : Prop :=
  ∀ a b : ℕ, ‖∑ s ∈ Ico m (m+l),
    if gate N s ∧ a ≤ s ∧ s < b then χ s else 0‖ ≤ H

theorem small_strip12 (m l k B N X n : ℕ) (χ : DirichletCharacter ℂ n)
    (H : ℝ) (hp : 0 ≤ H) (hw : primeWindow12 N m l χ H)
    (hb : N^3 ≤ B^50) (hn : 0 < N)
    (hv : ∃ s : ℕ, k*s < N ∧ N^3 ≤ s^50) :
    norm12 m l k B N X n χ ≤ k*(105*H) := by
  obtain ⟨u,hu,hu'⟩ := hv
  have hB : 1 ≤ B := by
    by_contra! h
    rw [show B = 0 by omega, zero_pow (by decide : 50 ≠ 0)] at hb
    exact (not_le.mpr (pow_pos hn 3)) hb
  unfold norm12 bilinear
  rw [sum_comm]
  refine (norm_sum_le_of_le _ (n := fun _ => 105*H) ?_).trans_eq (by simp)
  intro v hv
  have hc : (parents N B v).card ≤ 105 := by
    refine (card_filter_le _ _).trans ((parent_pool v B 15 2 (mem_Ico.mp hv).1 hB
      (lt_of_le_of_lt (by have := (mem_Ico.mp hv).2; omega) (strip_cut hu hu' hb))).trans ?_)
    decide
  let F := fun (P : Finset ℕ) (s : ℕ) =>
    if gate N s ∧ allowed N X v P s then χ s else 0
  have he (s : ℕ) : triples N X B s v * (χ s * χ v) =
      (∑ P ∈ parents N B v, F P s) * χ v := by
    by_cases h : gate N s
    · simp only [triples, F, h, ite_true, true_and, ← sum_filter, sum_const, nsmul_eq_mul, mul_assoc]
    · simp [triples, F, h]
  simp_rw [he, ← sum_mul]
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans ?_
  rw [sum_comm]
  refine (norm_sum_le_of_le _ (n := fun _ => H) ?_).trans ?_
  · intro P _
    refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_)))
      (hw (lowerE N X (m+l) v P) (upperE N X (m+l) v P))
    intro s hs
    simp only [F, lowerE, upperE, span_iff N X (m+l) v s P (mem_Ico.mp hs).2]
    congr 1
  · rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hp

theorem count12 (n R : ℕ) [NeZero n] :
    (((univ : Finset (DirichletCharacter ℂ n)).erase 1).filter
      (fun χ => χ.conductor < R)).card ≤ R*R := by
  let T := ((univ : Finset (DirichletCharacter ℂ n)).erase 1).filter (fun χ => χ.conductor < R)
  have h : ∀ χ ∈ T, χ.conductor ∈ range R := fun χ hχ => mem_range.mpr (mem_filter.mp hχ).2
  suffices (∑ χ ∈ T, (1:ℝ)) ≤ (R:ℝ)*R by
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this
  rw [← sum_fiberwise_of_maps_to h]
  refine le_trans (sum_le_sum (g := fun _ => (R:ℝ)) ?_) (by simp)
  intro r hr
  by_cases hd : r ∣ n
  · have : NeZero r := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos n)).ne'⟩
    refine le_trans (sum_le_sum_of_subset_of_nonneg
      (show T.filter (fun χ => χ.conductor = r) ⊆
        (univ : Finset (DirichletCharacter ℂ n)).filter (fun χ => χ.conductor = r)
        from fun χ hχ => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hχ).2⟩)
      (by intros; norm_num)) ?_
    rw [fiber12 (fun _ _ => 1) hd, lifted12, dite_eq_left hd]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    have ht := card_filter_le univ (fun χ : DirichletCharacter ℂ r => χ.IsPrimitive)
    rw [card_univ, ← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity] at ht
    exact_mod_cast ht.trans ((Nat.totient_le _).trans (mem_range.mp hr).le)
  · have he : T.filter (fun χ => χ.conductor = r) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro χ hχ
      exact hd ((mem_filter.mp hχ).2 ▸ χ.conductor_dvd_level)
    rw [he, sum_empty]
    positivity

theorem combined12 (m l k B N J X Q R : ℕ)
    (a : (n : ℕ) → ZMod n) (ha : ∀ n ∈ Icc 1 Q, IsUnit (a n))
    (hr : 0 < R) (hQ : R ≤ Q)
    (hl : (R:ℝ) ≤ Real.sqrt l) (hk : (R:ℝ) ≤ Real.sqrt k)
    (hq : (Q:ℝ)*R ≤ Real.sqrt l * Real.sqrt k) (hs : l*k ≤ N)
    (hb : N^3 ≤ B^50) (hn : 0 < N)
    (hv : ∃ s : ℕ, k*s < N ∧ N^3 ≤ s^50) (hh : m+l < 2^J)
    (H : ℝ) (hp : 0 ≤ H)
    (hw : ∀ n ∈ Icc 1 Q, ∀ χ : DirichletCharacter ℂ n, χ ≠ 1 →
      χ.conductor < R → primeWindow12 N m l χ H) :
    (∑ n ∈ Icc 1 Q, ‖deviation12 (Ico m (m+l)) (Ico 1 (1+k)) (triples N X B) (a n)‖) ≤
    (1 + Real.log Q)^2 * ((R:ℝ)*R * (k*(105*H))) +
    (1 + Real.log ↑(Q/R : ℕ))^2 * J * 149 *
      (10 + 4*((Nat.log 2 (Q/R) : ℝ)+1)) * N / R := by
  refine (progression_budget12 m l k B N J X Q R a ha hr hQ hl hk hq hs hb hn hv hh).trans
    (add_le_add ?_ le_rfl)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachEstermann.sum_inv_totient_le Q)
    (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun n h => ?_
  refine mul_le_mul_of_nonneg_left ?_ (by unfold invPhi; positivity)
  refine (sum_le_sum (g := fun _ => (k:ℝ)*(105*H)) ?_).trans ?_
  · intro χ hχ
    obtain ⟨he,hc⟩ := mem_filter.mp hχ
    exact small_strip12 m l k B N X n χ H hp (hw n h χ (mem_erase.mp he).1 hc) hb hn hv
  · rw [sum_const, nsmul_eq_mul]
    have : NeZero n := ⟨(Nat.ne_of_gt (mem_Icc.mp h).1)⟩
    have he : @Finset.erase (DirichletCharacter ℂ n) (fun x y => Classical.propDecidable (x = y)) univ 1 = univ.erase 1 := by ext; simp
    rw [he]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast count12 n R) (by positivity)
#print axioms small_strip12
#print axioms count12
#print axioms combined12
end
end QuarterFifth.Dyadic11
