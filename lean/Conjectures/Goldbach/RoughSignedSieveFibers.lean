import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Ring

namespace RoughSignedSieveFibersAux

private lemma eq_of_squarefree_primeFactors_eq {a b : ℕ}
    (ha : Squarefree a) (ha0 : 0 < a) (hb : Squarefree b) (hb0 : 0 < b)
    (hpf : a.primeFactors = b.primeFactors) : a = b := by
  apply Nat.eq_of_factorization_eq (Nat.ne_of_gt ha0) (Nat.ne_of_gt hb0)
  intro p
  have h1 : a.factorization p ≤ 1 :=
    (Nat.squarefree_iff_factorization_le_one (Nat.ne_of_gt ha0)).mp ha p
  have h2 : b.factorization p ≤ 1 :=
    (Nat.squarefree_iff_factorization_le_one (Nat.ne_of_gt hb0)).mp hb p
  have hsupp : a.factorization p ≠ 0 ↔ b.factorization p ≠ 0 := by
    rw [← Finsupp.mem_support_iff, ← Finsupp.mem_support_iff,
      Nat.support_factorization, Nat.support_factorization, hpf]
  omega

private lemma card_lcm_pairs_le {D : Finset ℕ}
    (hD : ∀ d ∈ D, Squarefree d ∧ 0 < d) {k : ℕ} (hk0 : 0 < k) :
    ((D ×ˢ D).filter (fun v => Nat.lcm v.1 v.2 = k)).card ≤ 3 ^ k.primeFactors.card := by
  classical
  let f : ℕ × ℕ → (k.primeFactors → Fin 3) := fun v p =>
    if p.1 ∣ v.1 then (if p.1 ∣ v.2 then 2 else 0) else 1
  have hinj : Set.InjOn f ↑((D ×ˢ D).filter (fun v => Nat.lcm v.1 v.2 = k)) := by
    intro v₁ hv₁ v₂ hv₂ hfeq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hv₁ hv₂
    have hv1a := hD v₁.1 hv₁.1.1
    have hv1b := hD v₁.2 hv₁.1.2
    have hv2a := hD v₂.1 hv₂.1.1
    have hv2b := hD v₂.2 hv₂.1.2
    have hdvd1a : v₁.1 ∣ k := hv₁.2 ▸ Nat.dvd_lcm_left v₁.1 v₁.2
    have hdvd1b : v₁.2 ∣ k := hv₁.2 ▸ Nat.dvd_lcm_right v₁.1 v₁.2
    have hdvd2a : v₂.1 ∣ k := hv₂.2 ▸ Nat.dvd_lcm_left v₂.1 v₂.2
    have hdvd2b : v₂.2 ∣ k := hv₂.2 ▸ Nat.dvd_lcm_right v₂.1 v₂.2
    have hpf_a : v₁.1.primeFactors = v₂.1.primeFactors := by
      ext p
      simp only [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hpd, _⟩
        have hpk : p ∈ k.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpd hdvd1a, Nat.ne_of_gt hk0⟩
        have hval := congrFun hfeq ⟨p, hpk⟩
        simp only [f, hpd, ↓reduceIte] at hval
        have hpd2 : p ∣ v₂.1 := by
          by_contra hnot
          simp only [hnot, ↓reduceIte] at hval
          split_ifs at hval <;> contradiction
        exact ⟨hp, hpd2, Nat.ne_of_gt hv2a.2⟩
      · rintro ⟨hp, hpd, _⟩
        have hpk : p ∈ k.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpd hdvd2a, Nat.ne_of_gt hk0⟩
        have hval := congrFun hfeq ⟨p, hpk⟩
        simp only [f, hpd, ↓reduceIte] at hval
        have hpd1 : p ∣ v₁.1 := by
          by_contra hnot
          simp only [hnot, ↓reduceIte] at hval
          split_ifs at hval <;> contradiction
        exact ⟨hp, hpd1, Nat.ne_of_gt hv1a.2⟩
    have hpf_b : v₁.2.primeFactors = v₂.2.primeFactors := by
      ext p
      simp only [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hpd, _⟩
        have hpk : p ∈ k.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpd hdvd1b, Nat.ne_of_gt hk0⟩
        have hval := congrFun hfeq ⟨p, hpk⟩
        simp only [f, hpd, ↓reduceIte] at hval
        have hpd2 : p ∣ v₂.2 := by
          by_contra hnot
          have hp_or : p ∣ v₂.1 ∨ p ∣ v₂.2 := by
            have hpl : p ∣ Nat.lcm v₂.1 v₂.2 := hv₂.2.symm ▸ (dvd_trans hpd hdvd1b)
            exact hp.dvd_mul.mp (dvd_trans hpl (Nat.lcm_dvd_mul v₂.1 v₂.2))
          have hpv2a : p ∣ v₂.1 := hp_or.resolve_right hnot
          simp only [hpv2a, hnot, ↓reduceIte] at hval
          split_ifs at hval <;> contradiction
        exact ⟨hp, hpd2, Nat.ne_of_gt hv2b.2⟩
      · rintro ⟨hp, hpd, _⟩
        have hpk : p ∈ k.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpd hdvd2b, Nat.ne_of_gt hk0⟩
        have hval := congrFun hfeq ⟨p, hpk⟩
        simp only [f, hpd, ↓reduceIte] at hval
        have hpd1 : p ∣ v₁.2 := by
          by_contra hnot
          have hp_or : p ∣ v₁.1 ∨ p ∣ v₁.2 := by
            have hpl : p ∣ Nat.lcm v₁.1 v₁.2 := hv₁.2.symm ▸ (dvd_trans hpd hdvd2b)
            exact hp.dvd_mul.mp (dvd_trans hpl (Nat.lcm_dvd_mul v₁.1 v₁.2))
          have hpv1a : p ∣ v₁.1 := hp_or.resolve_right hnot
          simp only [hpv1a, hnot, ↓reduceIte] at hval
          split_ifs at hval <;> contradiction
        exact ⟨hp, hpd1, Nat.ne_of_gt hv1b.2⟩
    exact Prod.ext
      (eq_of_squarefree_primeFactors_eq hv1a.1 hv1a.2 hv2a.1 hv2a.2 hpf_a)
      (eq_of_squarefree_primeFactors_eq hv1b.1 hv1b.2 hv2b.1 hv2b.2 hpf_b)
  have hle : ((D ×ˢ D).filter (fun v => Nat.lcm v.1 v.2 = k)).card ≤
      (Finset.univ : Finset (k.primeFactors → Fin 3)).card :=
    Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
  simpa using hle

end RoughSignedSieveFibersAux

theorem Conjectures.Goldbach.RoughSignedSieveFibers : (by
  classical
  exact
    ∀ (D T B : Finset ℕ) (w : ℕ → ℝ) (X : ℝ),
      1 ∈ D → (∀ d ∈ D, Squarefree d ∧ 0 < d ∧ |w d| ≤ 1) → w 1 = 1 →
      B ⊆ T → (∀ m ∈ B, ∀ d ∈ D, d ∣ m → d = 1) →
      let P := Finset.product D D
      let M := P.image (fun v => Nat.lcm v.1 v.2)
      let c := fun k : ℕ => ∑ v ∈ P.filter (fun v => Nat.lcm v.1 v.2 = k), w v.1 * w v.2
      let E := fun k : ℕ => ((T.filter (fun m => k ∣ m)).card:ℝ) - X/(k.totient:ℝ)
      let Q := ∑ d ∈ D, ∑ e ∈ D, w d * w e / ((Nat.lcm d e).totient:ℝ)
      (∀ k ∈ M, |c k| ≤ (3:ℝ)^k.primeFactors.card) ∧
      (∑ m ∈ T, (∑ d ∈ D.filter (fun d => d ∣ m), w d)^2) =
        X*Q + ∑ k ∈ M, c k * E k ∧
      (B.card:ℝ) ≤ X*Q + ∑ k ∈ M, |c k| * |E k|) := by
  classical
  intro D T B w X h1D hD hw1 hBT hB P M c E Q
  have hP_eq : P = D ×ˢ D := rfl
  have hpart1 : ∀ k ∈ M, |c k| ≤ (3 : ℝ) ^ k.primeFactors.card := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨v₀, hv₀, rfl⟩
    rw [hP_eq, Finset.mem_product] at hv₀
    have hk0 : 0 < Nat.lcm v₀.1 v₀.2 :=
      Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt (hD v₀.1 hv₀.1).2.1)
        (Nat.ne_of_gt (hD v₀.2 hv₀.2).2.1))
    have htri : |c (Nat.lcm v₀.1 v₀.2)| ≤
        ∑ v ∈ P.filter (fun v => Nat.lcm v.1 v.2 = Nat.lcm v₀.1 v₀.2), |w v.1 * w v.2| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm : ∀ v ∈ P.filter (fun v => Nat.lcm v.1 v.2 = Nat.lcm v₀.1 v₀.2),
        |w v.1 * w v.2| ≤ (1 : ℝ) := by
      intro v hv
      rw [Finset.mem_filter, hP_eq, Finset.mem_product] at hv
      rw [abs_mul]
      have h1 : |w v.1| ≤ 1 := (hD v.1 hv.1.1).2.2
      have h2 : |w v.2| ≤ 1 := (hD v.2 hv.1.2).2.2
      nlinarith [abs_nonneg (w v.1), abs_nonneg (w v.2)]
    have hsum_le : ∑ v ∈ P.filter (fun v => Nat.lcm v.1 v.2 = Nat.lcm v₀.1 v₀.2), |w v.1 * w v.2| ≤
        ((P.filter (fun v => Nat.lcm v.1 v.2 = Nat.lcm v₀.1 v₀.2)).card : ℝ) := by
      calc
        ∑ v ∈ P.filter (fun v => Nat.lcm v.1 v.2 = Nat.lcm v₀.1 v₀.2), |w v.1 * w v.2|
            ≤ ∑ _v ∈ P.filter (fun v => Nat.lcm v.1 v.2 = Nat.lcm v₀.1 v₀.2), (1 : ℝ) :=
          Finset.sum_le_sum hterm
        _ = ((P.filter (fun v => Nat.lcm v.1 v.2 = Nat.lcm v₀.1 v₀.2)).card : ℝ) := by
          simp
    have hcard_nat := RoughSignedSieveFibersAux.card_lcm_pairs_le
      (fun d hd => ⟨(hD d hd).1, (hD d hd).2.1⟩) hk0
    have hcard_real : ((P.filter (fun v => Nat.lcm v.1 v.2 = Nat.lcm v₀.1 v₀.2)).card : ℝ) ≤
        (3 : ℝ) ^ (Nat.lcm v₀.1 v₀.2).primeFactors.card := by
      rw [hP_eq]
      exact_mod_cast hcard_nat
    exact le_trans htri (le_trans hsum_le hcard_real)
  have hQ_eq : Q = ∑ k ∈ M, c k / (k.totient : ℝ) := by
    have hQ_prod : Q = ∑ v ∈ P, w v.1 * w v.2 / ((Nat.lcm v.1 v.2).totient : ℝ) := by
      rw [hP_eq, Finset.sum_product]
    rw [hQ_prod, ← Finset.sum_fiberwise_of_maps_to (s := P) (t := M)
      (g := fun v => Nat.lcm v.1 v.2) (fun v hv => Finset.mem_image_of_mem _ hv)]
    apply Finset.sum_congr rfl
    intro k _
    simp only [c, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro v hv
    rw [(Finset.mem_filter.mp hv).2]
  have hpart2 : (∑ m ∈ T, (∑ d ∈ D.filter (fun d => d ∣ m), w d) ^ 2) =
      X * Q + ∑ k ∈ M, c k * E k := by
    have hlhs1 : (∑ m ∈ T, (∑ d ∈ D.filter (fun d => d ∣ m), w d) ^ 2) =
        ∑ m ∈ T, ∑ v ∈ P, if Nat.lcm v.1 v.2 ∣ m then w v.1 * w v.2 else 0 := by
      apply Finset.sum_congr rfl
      intro m _
      rw [sq, Finset.sum_mul_sum]
      rw [← Finset.sum_product']
      have hfilt : (D.filter (fun d => d ∣ m)) ×ˢ (D.filter (fun d => d ∣ m)) =
          P.filter (fun v => Nat.lcm v.1 v.2 ∣ m) := by
        ext v
        rw [hP_eq]
        simp only [Finset.mem_product, Finset.mem_filter, Nat.lcm_dvd_iff]
        tauto
      rw [hfilt, Finset.sum_filter]
    rw [hlhs1, Finset.sum_comm]
    have hlhs2 : (∑ v ∈ P, ∑ m ∈ T, if Nat.lcm v.1 v.2 ∣ m then w v.1 * w v.2 else 0) =
        ∑ v ∈ P, w v.1 * w v.2 * ((T.filter (fun m => Nat.lcm v.1 v.2 ∣ m)).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hlhs2, ← Finset.sum_fiberwise_of_maps_to (s := P) (t := M)
      (g := fun v => Nat.lcm v.1 v.2) (fun v hv => Finset.mem_image_of_mem _ hv)]
    have hlhs3 : (∑ k ∈ M, ∑ v ∈ P.filter (fun v => Nat.lcm v.1 v.2 = k),
          w v.1 * w v.2 * ((T.filter (fun m => Nat.lcm v.1 v.2 ∣ m)).card : ℝ)) =
        ∑ k ∈ M, c k * ((T.filter (fun m => k ∣ m)).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [c, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v hv
      rw [(Finset.mem_filter.mp hv).2]
    rw [hlhs3, hQ_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [E]
    ring
  have hpart3 : (B.card : ℝ) ≤ X * Q + ∑ k ∈ M, |c k| * |E k| := by
    have hB_eq : (B.card : ℝ) = ∑ m ∈ B, (∑ d ∈ D.filter (fun d => d ∣ m), w d) ^ 2 := by
      have hterm : ∀ m ∈ B, (∑ d ∈ D.filter (fun d => d ∣ m), w d) ^ 2 = (1 : ℝ) := by
        intro m hm
        have hf : D.filter (fun d => d ∣ m) = {1} := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hd, hdm⟩
            exact hB m hm d hd hdm
          · rintro rfl
            exact ⟨h1D, one_dvd m⟩
        rw [hf, Finset.sum_singleton, hw1]
        norm_num
      calc
        (B.card : ℝ) = ∑ _m ∈ B, (1 : ℝ) := by simp
        _ = ∑ m ∈ B, (∑ d ∈ D.filter (fun d => d ∣ m), w d) ^ 2 :=
          Finset.sum_congr rfl (fun m hm => (hterm m hm).symm)
    have hB_le_T : ∑ m ∈ B, (∑ d ∈ D.filter (fun d => d ∣ m), w d) ^ 2 ≤
        ∑ m ∈ T, (∑ d ∈ D.filter (fun d => d ∣ m), w d) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hBT (fun m _ _ => sq_nonneg _)
    have hsum_abs : ∑ k ∈ M, c k * E k ≤ ∑ k ∈ M, |c k| * |E k| := by
      apply Finset.sum_le_sum
      intro k _
      rw [← abs_mul]
      exact le_abs_self _
    linarith [hB_eq, hB_le_T, hpart2, hsum_abs]
  exact ⟨hpart1, hpart2, hpart3⟩
