import QuarterSmall12
import QuarterTwist12
namespace QuarterFifth.Dyadic11
open Finset DirichletCharacter
open scoped Classical
noncomputable section

theorem gate12 (N m l n : ℕ) (χ : DirichletCharacter ℂ n) (H : ℝ)
    (hn : 0 < N) (h : ∀ u ≤ m+l, ‖∑ j ∈ range u, pf12 χ j‖ ≤ H) :
    primeWindow12 N m l χ (2*H + N.primeFactors.card) := by
  intro a b
  let A := (Ico m (m+l)).filter fun s => a ≤ s ∧ s < b ∧ N^3 < s^50 ∧ s^100 < N^9
  have hp := h 0 (by omega)
  simp at hp
  have ha : ‖∑ s ∈ A, pf12 χ s‖ ≤ 2*H := by
    by_cases he : A.Nonempty
    · let u := A.min' he
      let v := A.max' he
      have hu := mem_filter.mp (min'_mem A he)
      have hv := mem_filter.mp (max'_mem A he)
      have hm := mem_Ico.mp hu.1
      have ht := mem_Ico.mp hv.1
      have huv : u ≤ v := min'_le _ _ (max'_mem _ he)
      have eq : A = Ico u (v+1) := by
        ext s
        constructor
        · intro hs
          exact mem_Ico.mpr ⟨min'_le _ _ hs,Nat.lt_succ_of_le (le_max' _ _ hs)⟩
        · intro hs
          obtain ⟨h1,h2⟩ := mem_Ico.mp hs
          have h3 : s ≤ v := Nat.le_of_lt_succ h2
          exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hm.1.trans h1,h3.trans_lt ht.2⟩,
            hu.2.1.trans h1,h3.trans_lt hv.2.2.1,
            hu.2.2.2.1.trans_le (Nat.pow_le_pow_left h1 _),
            (Nat.pow_le_pow_left h3 _).trans_lt hv.2.2.2.2⟩
      rw [eq, eq_sub_of_add_eq' (sum_range_add_sum_Ico (pf12 χ) (Nat.le_succ_of_le huv))]
      exact (norm_sub_le _ _).trans ((add_le_add (h _ (Nat.succ_le_of_lt ht.2))
        (h _ hm.2.le)).trans_eq (by ring))
    · rw [not_nonempty_iff_eq_empty.mp he, sum_empty, norm_zero]
      positivity
  let bad := fun s : ℕ => s.Prime ∧ ¬s.Coprime N
  have hb : A.filter bad ⊆ N.primeFactors := by
    intro s hs
    obtain ⟨hs',hc⟩ := (mem_filter.mp hs).2
    exact Nat.mem_primeFactors.mpr ⟨hs', not_not.mp (hs'.coprime_iff_not_dvd.not.mp hc),hn.ne'⟩
  have hd : ‖∑ s ∈ A.filter bad, pf12 χ s‖ ≤ (N.primeFactors.card : ℝ) := by
    refine (norm_sum_le_of_le _ (n := fun _ => (1:ℝ)) ?_).trans ?_
    · intro s hs
      rw [pf12, ite_eq_left (mem_filter.mp hs).2.1]
      exact χ.norm_le_one _
    · simpa using (show ((A.filter bad).card : ℝ) ≤ N.primeFactors.card by exact_mod_cast card_le_card hb)
  have eq : (∑ s ∈ Ico m (m+l), if gate N s ∧ a ≤ s ∧ s < b then χ s else 0) =
      ∑ s ∈ A with ¬bad s, pf12 χ s := by
    unfold A
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun s _ => ?_
    simp only [gate, decide_eq_true_eq, pf12, bad]
    split_ifs <;> tauto
  rw [eq, eq_sub_of_add_eq' (sum_filter_add_sum_filter_not A bad (pf12 χ))]
  exact (norm_sub_le _ _).trans (add_le_add ha hd)

def windowCap12 (C : ℝ) (Q M N : ℕ) :=
  2*(thetaCap12 C Q M * w12 0) + N.primeFactors.card

theorem grhStrip12 (hg : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m l k B N J X Q R : ℕ)
    (a : (n : ℕ) → ZMod n), (∀ n ∈ Icc 1 Q, IsUnit (a n)) →
    0 < R → R ≤ Q → (R:ℝ) ≤ Real.sqrt l → (R:ℝ) ≤ Real.sqrt k →
    (Q:ℝ)*R ≤ Real.sqrt l * Real.sqrt k → l*k ≤ N →
    N^3 ≤ B^50 → 0 < N → (∃ s : ℕ, k*s < N ∧ N^3 ≤ s^50) → m+l < 2^J →
    (∑ n ∈ Icc 1 Q, ‖deviation12 (Ico m (m+l)) (Ico 1 (1+k)) (triples N X B) (a n)‖) ≤
    (1 + Real.log Q)^2 * ((R:ℝ)*R * (k*(105*windowCap12 C Q (m+l) N))) +
    (1 + Real.log ↑(Q/R : ℕ))^2 * J * 149 *
      (10 + 4*((Nat.log 2 (Q/R) : ℝ)+1)) * N / R := by
  obtain ⟨C,hC,h⟩ := grhPrefix12 hg
  refine ⟨C,hC,?_⟩
  intro m l k B N J X Q R a ha hr hQ hl hk hq hs hb hn hv hh
  refine combined12 m l k B N J X Q R a ha hr hQ hl hk hq hs hb hn hv hh _ ?_ ?_
  · have hp := Real.log_natCast_nonneg (m+l)
    have hw : 0 ≤ w12 0 := by
      unfold w12
      exact inv_nonneg.mpr (Real.log_nonneg (le_trans (by norm_num : (1:ℝ) ≤ 2) (le_max_left _ _)))
    unfold windowCap12 thetaCap12
    positivity
  · intro n h' χ hχ _
    have : NeZero n := ⟨(Nat.ne_of_gt (mem_Icc.mp h').1)⟩
    exact gate12 N m l n χ _ hn (h Q (m+l) n χ (mem_Icc.mp h').2 hχ)
#print axioms gate12
#print axioms grhStrip12
end
end QuarterFifth.Dyadic11
