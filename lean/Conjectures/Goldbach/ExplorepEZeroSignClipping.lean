import Mathlib

namespace ExplorepEZeroSignClipAux

open Finset

private lemma sum_sign_two {α : Type*} [DecidableEq α] (U : Finset α) (f : α → ℝ) :
    (∑ S ∈ U.powerset, (∑ i ∈ U, if i ∈ S then f i else -f i) ^ 2) =
      (2 : ℝ) ^ U.card * ∑ i ∈ U, (f i) ^ 2 := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    have hdisj : Disjoint U.powerset (U.powerset.image (insert a)) := by
      rw [disjoint_left]
      intro S hS hSi
      have haS : a ∉ S := fun h => ha (mem_powerset.mp hS h)
      obtain ⟨T, _, rfl⟩ := mem_image.mp hSi
      exact haS (mem_insert_self a T)
    rw [powerset_insert, sum_union hdisj]
    have h1 : ∑ S ∈ U.powerset, (∑ i ∈ insert a U, if i ∈ S then f i else -f i) ^ 2 =
        ∑ S ∈ U.powerset, (-f a + ∑ i ∈ U, if i ∈ S then f i else -f i) ^ 2 := by
      refine sum_congr rfl fun S hS => ?_
      have haS : a ∉ S := fun h => ha (mem_powerset.mp hS h)
      rw [sum_insert ha, ite_eq_right haS]
    have h2 : ∑ S ∈ U.powerset.image (insert a),
          (∑ i ∈ insert a U, if i ∈ S then f i else -f i) ^ 2 =
        ∑ S ∈ U.powerset, (f a + ∑ i ∈ U, if i ∈ S then f i else -f i) ^ 2 := by
      rw [sum_image]
      · refine sum_congr rfl fun S _ => ?_
        rw [sum_insert ha, ite_eq_left (mem_insert_self a S)]
        congr 2
        refine sum_congr rfl fun i hi => ?_
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        simp [mem_insert, hia]
      · intro S hS T hT heq
        have haS : a ∉ S := fun h => ha (mem_powerset.mp hS h)
        have haT : a ∉ T := fun h => ha (mem_powerset.mp hT h)
        ext i
        by_cases hia : i = a
        · subst hia; simp [haS, haT]
        · simpa [mem_insert, hia] using Finset.ext_iff.mp heq i
    rw [h1, h2, ← sum_add_distrib]
    have hpara : ∀ S : Finset α,
        (-f a + ∑ i ∈ U, if i ∈ S then f i else -f i) ^ 2 +
          (f a + ∑ i ∈ U, if i ∈ S then f i else -f i) ^ 2 =
        2 * (f a) ^ 2 + 2 * (∑ i ∈ U, if i ∈ S then f i else -f i) ^ 2 := fun _ => by ring
    simp_rw [hpara, sum_add_distrib, sum_const, nsmul_eq_mul, card_powerset,
      Nat.cast_pow, Nat.cast_ofNat, ← mul_sum, ih]
    rw [card_insert_of_notMem ha, pow_succ, sum_insert ha]; ring

private lemma sum_sign_four_le {α : Type*} [DecidableEq α] (U : Finset α) (f : α → ℝ) :
    (∑ S ∈ U.powerset, (∑ i ∈ U, if i ∈ S then f i else -f i) ^ 4) ≤
      3 * (2 : ℝ) ^ U.card * (∑ i ∈ U, (f i) ^ 2) ^ 2 := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    have hdisj : Disjoint U.powerset (U.powerset.image (insert a)) := by
      rw [disjoint_left]
      intro S hS hSi
      have haS : a ∉ S := fun h => ha (mem_powerset.mp hS h)
      obtain ⟨T, _, rfl⟩ := mem_image.mp hSi
      exact haS (mem_insert_self a T)
    rw [powerset_insert, sum_union hdisj]
    have h1 : ∑ S ∈ U.powerset, (∑ i ∈ insert a U, if i ∈ S then f i else -f i) ^ 4 =
        ∑ S ∈ U.powerset, (-f a + ∑ i ∈ U, if i ∈ S then f i else -f i) ^ 4 := by
      refine sum_congr rfl fun S hS => ?_
      have haS : a ∉ S := fun h => ha (mem_powerset.mp hS h)
      rw [sum_insert ha, ite_eq_right haS]
    have h2 : ∑ S ∈ U.powerset.image (insert a),
          (∑ i ∈ insert a U, if i ∈ S then f i else -f i) ^ 4 =
        ∑ S ∈ U.powerset, (f a + ∑ i ∈ U, if i ∈ S then f i else -f i) ^ 4 := by
      rw [sum_image]
      · refine sum_congr rfl fun S _ => ?_
        rw [sum_insert ha, ite_eq_left (mem_insert_self a S)]
        congr 2
        refine sum_congr rfl fun i hi => ?_
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        simp [mem_insert, hia]
      · intro S hS T hT heq
        have haS : a ∉ S := fun h => ha (mem_powerset.mp hS h)
        have haT : a ∉ T := fun h => ha (mem_powerset.mp hT h)
        ext i
        by_cases hia : i = a
        · subst hia; simp [haS, haT]
        · simpa [mem_insert, hia] using Finset.ext_iff.mp heq i
    rw [h1, h2, ← sum_add_distrib]
    have hexp : ∀ S : Finset α,
        (-f a + ∑ i ∈ U, if i ∈ S then f i else -f i) ^ 4 +
          (f a + ∑ i ∈ U, if i ∈ S then f i else -f i) ^ 4 =
        2 * (f a) ^ 4 + 12 * (f a) ^ 2 * (∑ i ∈ U, if i ∈ S then f i else -f i) ^ 2 +
          2 * (∑ i ∈ U, if i ∈ S then f i else -f i) ^ 4 := fun _ => by ring
    simp_rw [hexp, sum_add_distrib, sum_const, nsmul_eq_mul, card_powerset,
      Nat.cast_pow, Nat.cast_ofNat, ← mul_sum]
    rw [sum_sign_two U f, card_insert_of_notMem ha, pow_succ (2 : ℝ) U.card, sum_insert ha]
    have hV_nn : 0 ≤ ∑ i ∈ U, (f i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h2_nn : 0 ≤ (2 : ℝ) ^ U.card := by positivity
    have hstep : 2 * (f a) ^ 4 + 12 * (f a) ^ 2 * (∑ i ∈ U, (f i) ^ 2) +
        2 * (3 * (∑ i ∈ U, (f i) ^ 2) ^ 2) ≤ 6 * ((f a) ^ 2 + ∑ i ∈ U, (f i) ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (f a)]
    nlinarith [h2_nn, hstep, ih]

end ExplorepEZeroSignClipAux

theorem Conjectures.Goldbach.ExplorepEZeroSignClipping : (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], 8 ≤ N → Even N →
    let O := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)
    let I := (Finset.range N).filter (fun m => 3*m > N ∧ 2*m < N ∧ m.Coprime N)
    let w := fun m : ℕ => (1 - (6*(m:ℝ)/(N:ℝ)-3)^2)^2
    let v := fun m : ℕ => if m.Prime then Real.log (m:ℝ) else 0
    let A := fun χ : DirichletCharacter ℂ N => ∑ m ∈ I, ((w m * v m : ℝ) : ℂ) * χ (m : ZMod N)
    let B := fun χ : DirichletCharacter ℂ N => ∑ m ∈ I, ((w m * v (N-m) : ℝ) : ℂ) * χ (m : ZMod N)
    let X := fun χ : DirichletCharacter ℂ N => (A χ * star (B χ)).re
    let M := ∑ χ ∈ O, X χ
    let R := fun S : Finset (DirichletCharacter ℂ N) => ∑ χ ∈ O, if χ ∈ S then X χ else -X χ
    ∀ U : Finset (DirichletCharacter ℂ N), U ⊆ O → ∀ b : ℝ, 0 < b →
    let D := O \ U
    let H := D.powerset.filter (fun S => b ≤ |R S + ∑ χ ∈ U, X χ|)
    (H.card:ℝ)*b^4 ≤ 3*(2:ℝ)^D.card * (∑ χ ∈ D, (X χ)^2)^2) := by
  classical
  intro N _ _ _ O I w v A B X M R U hU b hb D H
  let RD : Finset (DirichletCharacter ℂ N) → ℝ := fun S => ∑ χ ∈ D, if χ ∈ S then X χ else -X χ
  have hshift : ∀ S ∈ D.powerset, R S + ∑ χ ∈ U, X χ = RD S := by
    intro S hS
    have hSD : S ⊆ D := Finset.mem_powerset.mp hS
    have hsplit : R S = (∑ χ ∈ D, if χ ∈ S then X χ else -X χ) +
        (∑ χ ∈ U, if χ ∈ S then X χ else -X χ) := by
      dsimp only [R]; rw [← Finset.sum_sdiff hU]
    rw [hsplit]
    have hUneg : (∑ χ ∈ U, if χ ∈ S then X χ else -X χ) = -∑ χ ∈ U, X χ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun χ hχ => ?_
      have hnotS : χ ∉ S := fun h => (Finset.mem_sdiff.mp (hSD h)).2 hχ
      exact ite_eq_right hnotS
    rw [hUneg]; dsimp only [RD]; ring
  have hmarkov : (H.card : ℝ) * b ^ 4 ≤ ∑ S ∈ H, (RD S) ^ 4 := by
    have hconst : (H.card : ℝ) * b ^ 4 = ∑ _S ∈ H, b ^ 4 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    refine Finset.sum_le_sum fun S hS => ?_
    have hf := Finset.mem_filter.mp hS
    have hb_le : b ≤ |RD S| := (hshift S hf.1).symm ▸ hf.2
    have hpow := pow_le_pow_left₀ hb.le hb_le 4
    have h4 : |RD S| ^ 4 = (RD S) ^ 4 := by
      calc |RD S| ^ 4 = (|RD S| ^ 2) ^ 2 := by ring
        _ = ((RD S) ^ 2) ^ 2 := by rw [sq_abs]
        _ = (RD S) ^ 4 := by ring
    rwa [h4] at hpow
  have hsub_le : ∑ S ∈ H, (RD S) ^ 4 ≤ ∑ S ∈ D.powerset, (RD S) ^ 4 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  exact (hmarkov.trans hsub_le).trans (ExplorepEZeroSignClipAux.sum_sign_four_le D X)
