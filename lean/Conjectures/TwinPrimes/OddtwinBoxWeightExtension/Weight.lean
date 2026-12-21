import Conjectures.TwinPrimes.OddtwinEightBoxSecondVariable.Bridge

namespace BoxWeight
open EightSecondProof Finset
open scoped Classical

private lemma subsets_bound {α : Type} [Fintype α] {k : ℕ} (hk : Fintype.card α = k)
    (g : Finset α → ℝ) (b : ℝ) (h : ∀ U, |g U| ≤ b) :
    |∑ U, g U| ≤ (2:ℝ)^k * b := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _ : Finset α, b) (sum_le_sum fun U _ => h U) ?_
  rw [sum_const, card_univ, Fintype.card_finset, hk, nsmul_eq_mul]
  simp

set_option maxHeartbeats 1200000 in
theorem props (l e dY R : ℝ) (hl : 0 < l) (he : e < 1/2)
    (hR : 0 < R) (hRd : R/2 < dY) (lam : ℝ → ℕ → ℕ → ℝ)
    (h0 : ∀ κ n, lam κ n 0 = 1) (hb : ∀ κ n j, 0 ≤ lam κ n j ∧ lam κ n j ≤ 1) :
    (by
      classical
      exact
        let c := (425:ℝ)/1000
        let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
        let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
        let Z := fun (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) =>
          ∑ S : Finset ↥(labels m),
            let t := (∑ a ∈ S, wt n m a)
            if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0
        let Zc := fun (n : ℕ) (c : ℝ) (I : Set ℝ) => Z n I (fun t => t-c)
        let minGe := fun (n : ℕ) (d : ℝ) (f : Multiset ℕ → ℝ) (m : Multiset ℕ) =>
          if ∀ x ∈ m, d * (n:ℝ) < (x:ℝ) then f m else 0
        let mass := fun (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) => ∑ x ∈ U, wt n m x
        let valid := fun (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) =>
          (∀ x ∈ U, dY < wt n m x) ∧ mass n m U ∈ Set.Ico l e
        let sq := fun (κ : ℝ) (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) =>
          (∑ V : Finset ↥(labels m),
            if Disjoint V U ∧ mass n m V ≤ R/2 then
              (-1:ℝ)^V.card * lam κ n (∑ x ∈ V, x.1.1) else 0)^2
        let T := fun (κ : ℝ) (n : ℕ) (m : Multiset ℕ) =>
          ∑ U : Finset ↥(labels m), if valid n m U then
            (mass n m U-c) * (-1:ℝ)^Uᶜ.card * sq κ n m U else 0
        let Y := fun n : ℕ => minGe n dY (Zc n c (Set.Ico l e))
        ∀ (κ : ℝ) (n : ℕ) (m : Multiset ℕ),
          |Y n m - T κ n m| ≤ 6 * (8:ℝ)^m.card ∧
          ((∀ j ∈ m, dY * (n:ℝ) < (j:ℝ)) → Y n m - T κ n m = 0)) := by
  classical
  intro c labels wt Z Zc minGe mass valid sq T Y κ n m
  have hcard : Fintype.card ↥(labels m) = m.card := by
    rw [Fintype.card_coe]
    exact card_mLabels m
  have hlin {t : ℝ} (ht : t ∈ Set.Ico l e) : |t-c| ≤ 1 := by
    dsimp only [c]
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]
  have hs (U : Finset ↥(labels m)) : |sq κ n m U| ≤ ((2:ℝ)^m.card)^2 := by
    dsimp only [sq]
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    refine (subsets_bound hcard _ 1 ?_).trans_eq (mul_one _)
    intro V
    split
    · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (hb κ n _).1]
      exact (hb κ n _).2
    · norm_num
  have hT : |T κ n m| ≤ (8:ℝ)^m.card := by
    dsimp only [T]
    calc
      _ ≤ (2:ℝ)^m.card * ((2:ℝ)^m.card)^2 := by
        refine subsets_bound hcard _ _ fun U => ?_
        split
        next hv =>
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hlin hv.2)).trans (hs U)
        next => rw [abs_zero]; positivity
      _ = _ := by rw [pow_two, ← mul_pow, ← mul_pow]; norm_num
  have hY : |Y n m| ≤ (2:ℝ)^m.card := by
    dsimp only [Y, minGe]
    split
    · dsimp only [Zc, Z]
      refine (subsets_bound hcard _ 1 ?_).trans_eq (mul_one _)
      intro U
      split
      next ht =>
        have hne : (∑ x ∈ U, wt n m x) ≠ 1/2 := ne_of_lt (ht.2.trans he)
        rw [ite_eq_right hne, one_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
        exact hlin ht
      next => norm_num
    · rw [abs_zero]; positivity
  constructor
  · refine (abs_sub _ _).trans ?_
    have hpow : (2:ℝ)^m.card ≤ (8:ℝ)^m.card :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    linarith [show 0 ≤ (8:ℝ)^m.card by positivity]
  intro hall
  rw [sub_eq_zero]
  dsimp only [Y, minGe]
  rw [ite_eq_left hall]
  dsimp only [Zc, Z, T]
  refine sum_congr rfl fun U _ => ?_
  split
  next ht =>
    have hi : mass n m U ∈ Set.Ico l e := ht
    have hn : 0 < (n:ℝ) := by
      by_contra! h
      have hn0 : (n:ℝ) = 0 := le_antisymm h (by positivity)
      have hm : mass n m U = 0 := by simp [mass, wt, hn0]
      linarith [hi.1]
    have hwt (x : ↥(labels m)) : dY < wt n m x := by
      have hx : x.1.2 < m.count x.1.1 := (mem_mLabels m x.1).mp x.2
      have hj : x.1.1 ∈ m := Multiset.count_pos.mp (by omega)
      exact (lt_div_iff₀ hn).mpr (hall _ hj)
    have hv : valid n m U := ⟨fun x _ => hwt x, hi⟩
    have hsq : sq κ n m U = 1 := by
      dsimp only [sq]
      rw [Finset.sum_eq_single (∅ : Finset ↥(labels m))]
      · have hR0 : (0:ℝ) ≤ R/2 := by positivity
        simp [mass, h0, hR0]
      · intro V _ hV
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hV
        have hmn : wt n m x ≤ mass n m V :=
          Finset.single_le_sum (f := wt n m) (fun y _ => by dsimp only [wt]; positivity) hx
        have hbad : ¬ (Disjoint V U ∧ mass n m V ≤ R/2) :=
          fun h => (hRd.trans (hwt x)).not_ge (hmn.trans h.2)
        exact ite_eq_right hbad
      · simp
    have hne : (∑ x ∈ U, wt n m x) ≠ 1/2 := ne_of_lt (ht.2.trans he)
    rw [ite_eq_right hne, one_mul, ite_eq_left hv, hsq, mul_one]
  next ht =>
    have hv : ¬ valid n m U := fun h => ht h.2
    rw [ite_eq_right hv]

end BoxWeight
