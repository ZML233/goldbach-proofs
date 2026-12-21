import Mathlib

open Polynomial Finset

namespace OddLongQuotient

lemma square_binomial_aux (N m k : ℕ) (hm : 2 ≤ m) (hk : m + 2 * k ≤ N) :
    (N - 2 * k + m - 2).choose (2 * m - 2) + (N - 2 * k + m - 2).choose (2 * m - 3) ≤
      (2 * N + 1) * N.choose m * 2 ^ (N - m) := by
  let b := 2 * m - 2
  have step (t : ℕ) : (b + 1 + t).choose b ≤ (2 * N + 1) * (m + t).choose m * 2 ^ t := by
    induction t with
    | zero =>
      rw [Nat.add_zero (b + 1), Nat.add_zero m, Nat.choose_succ_self_right, Nat.choose_self,
        pow_zero, mul_one, mul_one]
      unfold b
      omega
    | succ t ih =>
      have ha := Nat.choose_mul_succ_eq (b + 1 + t) b
      have hb := Nat.choose_mul_succ_eq (m + t) m
      rw [show b + 1 + t + 1 - b = t + 2 by omega] at ha
      rw [show m + t + 1 - m = t + 1 by omega] at hb
      rw [← add_assoc, ← add_assoc m, pow_succ]
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos t)
      calc
        _ ≤ (b + 1 + t + 1).choose b * (t + 2) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := ha.symm
        _ ≤ (2 * N + 1) * (m + t).choose m * 2 ^ t * (2 * (m + t + 1)) :=
          Nat.mul_le_mul ih (by unfold b; omega)
        _ = (2 * N + 1) * ((m + t).choose m * (m + t + 1)) * (2 ^ t * 2) := by ring
        _ = _ := by rw [hb, Nat.succ_eq_add_one]; ring
  change (N - 2 * k + m - 2).choose b + _ ≤ _
  have he : (N - 2 * k + m - 2).choose b + (N - 2 * k + m - 2).choose (2 * m - 3) =
      (N - 2 * k + m - 2 + 1).choose b := by
    rw [show b = (2 * m - 3).succ by unfold b; omega, add_comm, Nat.choose_succ_succ]
  rw [he]
  have hu := step (N - m)
  rw [Nat.add_sub_of_le (by omega : m ≤ N)] at hu
  exact (Nat.choose_le_choose _ (show N - 2 * k + m - 2 + 1 ≤ b + 1 + (N - m) by
    unfold b; omega)).trans hu

end OddLongQuotient

theorem Conjectures.TwinPrimes.OddmarkLongQuotient : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let mu : Polynomial F → ℤ := fun f => UniqueFactorizationMonoid.moebius f
      let W := fun (g a Y : Polynomial F) =>
        (if g ∣ Y-a then (1 : ℝ) else 0) -
        (if IsCoprime Y g then (1 : ℝ) else 0) /
          (((Finset.univ : Finset (Fin g.natDegree → F)).filter
             (fun x => IsCoprime (mkV _ x) g)).card : ℝ)
      let layer := fun (N k : ℕ) (g a : Polynomial F) =>
        ∑ r : Fin k → F, ∑ b : Fin (N-2*k) → F,
          (mu (mkM _ b) : ℝ) * W g a ((mkM _ r)^2 * mkM _ b)
(∀ (N m : ℕ) (g a : Polynomial F),
        2 ≤ m → m ≤ N → g.Monic → Squarefree g → g.natDegree = m → IsCoprime a g →
        let phi : ℝ := ((Finset.univ : Finset (Fin m → F)).filter
          (fun r => IsCoprime (mkV m r) g)).card
        let atRes : ℝ := ∑ Y : Fin N → F, if g ∣ mkM N Y - a then (mu (mkM N Y) : ℝ) else 0
        let totCop : ℝ := ∑ Y : Fin N → F, if IsCoprime (mkM N Y) g then (mu (mkM N Y) : ℝ) else 0
        let C1 : ℝ := ((N + m - 2).choose (2 * m - 2) : ℝ)
        let C2 : ℝ := ((N + m - 2).choose (2 * m - 3) : ℝ)
        |atRes - totCop / phi| ≤ 2 * (C1 + C2 * Real.sqrt q) * q ^ (((N - m : ℕ) : ℝ) / 2)) →
      (∀ (N m : ℕ) (g a : Polynomial F),
        2 ≤ m → m ≤ N → g.Monic → Squarefree g → g.natDegree = m → IsCoprime a g →
        ∀ k : ℕ, m + 2*k ≤ N →
          |layer N k g a| ≤ 2 * (1 + Real.sqrt q) * (2*(N : ℝ)+1) * ((N.choose m : ℝ) * (2 : ℝ) ^ (N - m)) * q ^ (((N - m : ℕ) : ℝ) / 2))) := by
  classical
  intro F _ _ _hodd q mkV mkM mu W layer hMu N m g a hm hmN hgm hgs hgdeg ha k hmk
  cases hgdeg
  have lift (y : Polynomial F) (hy : g ∣ y - a) : IsCoprime y g := by
    obtain ⟨c, hc⟩ := hy
    rw [sub_eq_iff_eq_add'.mp hc]
    exact ha.add_mul_left_left _
  let N' := N - 2 * k
  let C1' : ℝ := ((N' + g.natDegree - 2).choose (2 * g.natDegree - 2) : ℝ)
  let C2' : ℝ := ((N' + g.natDegree - 2).choose (2 * g.natDegree - 3) : ℝ)
  have hfiber : ∀ r : Fin k → F,
      |∑ b : Fin N' → F, (mu (mkM N' b) : ℝ) * W g a ((mkM k r) ^ 2 * mkM N' b)| ≤
        2 * (C1' + C2' * Real.sqrt q) * q ^ (((N' - g.natDegree : ℕ) : ℝ) / 2) := by
    intro r
    let R := mkM k r
    by_cases hr : IsCoprime R g
    · have hs : IsCoprime (R ^ 2) g := hr.pow_left
      obtain ⟨u, v, h⟩ := (show IsCoprime (R ^ 2) g from hr.pow_left)
      let b0 := u * a
      have hd : g ∣ R ^ 2 * b0 - a := by
        refine ⟨-(v * a), ?_⟩
        have ht := congrArg (· * a) h
        unfold b0
        linear_combination ht
      have hb0 : IsCoprime b0 g := (IsCoprime.mul_left_iff.mp (lift _ hd)).2
      have hW : ∀ Y : Polynomial F, W g a (R ^ 2 * Y) = W g b0 Y := by
        intro Y
        have he : g ∣ R ^ 2 * Y - a ↔ g ∣ Y - b0 := by
          constructor
          · intro hh
            apply hs.symm.dvd_of_dvd_mul_left
            rw [mul_sub, ← sub_sub_sub_cancel_right _ _ a]
            exact dvd_sub hh hd
          · intro hh
            have ht := dvd_mul_of_dvd_right hh (R ^ 2)
            rw [mul_sub] at ht
            simpa only [sub_add_sub_cancel] using dvd_add ht hd
        simp only [W, he, IsCoprime.mul_left_iff, hs, true_and]
      have hsum : (∑ b : Fin N' → F, (mu (mkM N' b) : ℝ) * W g a (R ^ 2 * mkM N' b)) =
          (∑ b : Fin N' → F, if g ∣ mkM N' b - b0 then (mu (mkM N' b) : ℝ) else 0) -
          (∑ b : Fin N' → F, if IsCoprime (mkM N' b) g then (mu (mkM N' b) : ℝ) else 0) /
            (((Finset.univ : Finset (Fin g.natDegree → F)).filter
               (fun x => IsCoprime (mkV g.natDegree x) g)).card : ℝ) := by
        simp_rw [hW]
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        dsimp only [W]
        split_ifs <;> ring
      rw [hsum]
      exact hMu N' g.natDegree g b0 hm (by omega) hgm hgs rfl hb0
    · have hW0 : ∀ Y : Polynomial F, W g a (R ^ 2 * Y) = 0 := by
        intro Y
        have hs : ¬ IsCoprime (R ^ 2 * Y) g := by
          intro hh
          have ht := hh.of_mul_left_left
          rw [pow_two] at ht
          exact hr ht.of_mul_left_left
        have hd : ¬ g ∣ R ^ 2 * Y - a := mt (lift _) hs
        simp [W, hd, hs]
      have hzero : (∑ b : Fin N' → F, (mu (mkM N' b) : ℝ) * W g a (R ^ 2 * mkM N' b)) = 0 :=
        Finset.sum_eq_zero fun b _ => by rw [hW0 (mkM N' b), mul_zero]
      rw [hzero, abs_zero]
      have hq0 : 0 ≤ q := by positivity
      positivity
  have hlayer : |layer N k g a| ≤
      q ^ k * (2 * (C1' + C2' * Real.sqrt q) * q ^ (((N' - g.natDegree : ℕ) : ℝ) / 2)) := by
    calc
      |layer N k g a| ≤ ∑ r : Fin k → F,
          |∑ b : Fin N' → F, (mu (mkM N' b) : ℝ) * W g a ((mkM k r) ^ 2 * mkM N' b)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin k → F,
          (2 * (C1' + C2' * Real.sqrt q) * q ^ (((N' - g.natDegree : ℕ) : ℝ) / 2)) :=
        Finset.sum_le_sum fun r _ => hfiber r
      _ = q ^ k * (2 * (C1' + C2' * Real.sqrt q) * q ^ (((N' - g.natDegree : ℕ) : ℝ) / 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_pow]
  have hqpos : 0 < q := by
    change 0 < (Fintype.card F : ℝ)
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hpow : q ^ k * q ^ (((N' - g.natDegree : ℕ) : ℝ) / 2) =
      q ^ (((N - g.natDegree : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_natCast q k, ← Real.rpow_add hqpos]
    congr 1
    have hsub : (N' - g.natDegree : ℕ) + 2 * k = N - g.natDegree := by
      dsimp only [N']
      omega
    have hsubR : ((N' - g.natDegree : ℕ) : ℝ) + 2 * (k : ℝ) = ((N - g.natDegree : ℕ) : ℝ) := by
      exact_mod_cast hsub
    linarith
  have hbin : C1' + C2' ≤ (2 * (N : ℝ) + 1) * ((N.choose g.natDegree : ℝ) * (2 : ℝ) ^ (N - g.natDegree)) := by
    have hb := OddLongQuotient.square_binomial_aux N g.natDegree k hm hmk
    have hbR : ((N - 2 * k + g.natDegree - 2).choose (2 * g.natDegree - 2) : ℝ) +
        ((N - 2 * k + g.natDegree - 2).choose (2 * g.natDegree - 3) : ℝ) ≤
        ((2 * N + 1 : ℕ) : ℝ) * (N.choose g.natDegree : ℝ) * ((2 : ℕ) ^ (N - g.natDegree) : ℝ) := by
      exact_mod_cast hb
    simpa [C1', C2', N', mul_assoc] using hbR
  have hsqrt : C1' + C2' * Real.sqrt q ≤ (1 + Real.sqrt q) * (C1' + C2') := by
    have hs : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
    have hc1 : 0 ≤ C1' := Nat.cast_nonneg _
    have hc2 : 0 ≤ C2' := Nat.cast_nonneg _
    nlinarith
  have hrhs : 2 * (C1' + C2' * Real.sqrt q) ≤
      2 * (1 + Real.sqrt q) * (2 * (N : ℝ) + 1) * ((N.choose g.natDegree : ℝ) * (2 : ℝ) ^ (N - g.natDegree)) := by
    have hs : 0 ≤ 1 + Real.sqrt q := by positivity
    calc
      2 * (C1' + C2' * Real.sqrt q) ≤ 2 * ((1 + Real.sqrt q) * (C1' + C2')) := by linarith
      _ ≤ 2 * ((1 + Real.sqrt q) * ((2 * (N : ℝ) + 1) * ((N.choose g.natDegree : ℝ) * (2 : ℝ) ^ (N - g.natDegree)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbin hs) (by norm_num)
      _ = _ := by ring
  calc
    |layer N k g a| ≤
        q ^ k * (2 * (C1' + C2' * Real.sqrt q) * q ^ (((N' - g.natDegree : ℕ) : ℝ) / 2)) := hlayer
    _ = 2 * (C1' + C2' * Real.sqrt q) * (q ^ k * q ^ (((N' - g.natDegree : ℕ) : ℝ) / 2)) := by ring
    _ = 2 * (C1' + C2' * Real.sqrt q) * q ^ (((N - g.natDegree : ℕ) : ℝ) / 2) := by rw [hpow]
    _ ≤ (2 * (1 + Real.sqrt q) * (2 * (N : ℝ) + 1) *
          ((N.choose g.natDegree : ℝ) * (2 : ℝ) ^ (N - g.natDegree))) *
          q ^ (((N - g.natDegree : ℕ) : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hrhs (Real.rpow_nonneg hqpos.le _)
    _ = _ := by ring
