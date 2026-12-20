import Mathlib
import Conjectures.TriangleLogSaving.Am110a
import Conjectures.TriangleLogSaving.X05.Tents
import Conjectures.TriangleLogSaving.X05.Queue
import Conjectures.TriangleLogSaving.X05.MacroBase
import Conjectures.TriangleLogSaving.X05.BandFlatten
import Conjectures.TriangleLogSaving.X05.PrimeBounds
import Conjectures.TriangleLogSaving.X05.SpectralBase
import Conjectures.TriangleLogSaving.X05.SpectralWindow
import Conjectures.TriangleLogSaving.X05.SemiprimeBase
import Conjectures.TriangleLogSaving.X05.SemiprimeGap


-- SPDX-License-Identifier: Apache-2.0

noncomputable section

namespace X05Semi

open Finset Filter
open AM110Seed AM110Tent AM110Proof
open AnalyticNumberTheory.RiemannZeta
open X05Tents X05Queue X05Macro X05Band X05Prime X05Spectral
open scoped Classical ArithmeticFunction

/-! ### 4. Semiprime Prime-Power `L²` Bound (`semiSet_pp_l2`) -/

private lemma semiSet_pp_E3_l2 {n m : ℕ} {C_r : ℝ}
    (hn100 : 100 ≤ n) (_hCr : 1 ≤ C_r) (hnCr : C_r ≤ (n : ℝ))
    (hSum_hi : (∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ)) ≤ 1)
    (_hm_gt : ⌈L05 n⌉₊ < m) (hm_le : (m : ℝ) ≤ C_r * (2 : ℝ) ^ (10 * n) * L05 n)
    (_hmN : m ≤ N05 n) :
    (∑ x ∈ Icc m (N05 n),
      (∑ p ∈ pBand n, (((Ioc ⌊((N05 n + x - m : ℕ) : ℝ) / (p : ℝ)⌋₊ ⌊((N05 n + x : ℕ) : ℝ) / (p : ℝ)⌋₊).filter
        (fun q => IsPrimePow q ∧ ¬ q.Prime ∧ ¬ ∃ ℓ : ℕ, ℓ.Prime ∧ q = ℓ ^ 2)).card : ℝ)) ^ 2) ≤
      1200 * (m : ℝ) * (N05 n : ℝ) := by
  have hn20 : 20 ≤ n := by omega
  have hn10 : 10 ≤ n := by omega
  have hLpos := L05_pos hn10
  have hLlo := (L05_bounds hn10).1
  have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
  have hL100 : (1000 : ℝ) ≤ L05 n := by linarith only [hLlo, hnR]
  have hNpos : (0 : ℝ) < (N05 n : ℝ) := by exact_mod_cast N05_pos n
  obtain ⟨hP1_lo, _, _, _, _⟩ := P1_bounds hn10
  obtain ⟨_, _, hP2_hi, _, _⟩ := P2_bounds hn20
  let E3 : ℕ → ℝ := fun x =>
    ∑ p ∈ pBand n, (((Ioc ⌊((N05 n + x - m : ℕ) : ℝ) / (p : ℝ)⌋₊ ⌊((N05 n + x : ℕ) : ℝ) / (p : ℝ)⌋₊).filter
      (fun q => IsPrimePow q ∧ ¬ q.Prime ∧ ¬ ∃ ℓ : ℕ, ℓ.Prime ∧ q = ℓ ^ 2)).card : ℝ)
  change (∑ x ∈ Icc m (N05 n), (E3 x) ^ 2) ≤ 1200 * (m : ℝ) * (N05 n : ℝ)
  have hE3_max : ∀ x ∈ Icc m (N05 n), E3 x ≤ (20 * n : ℕ) * (2 : ℝ) ^ (5 * n) := by
    intro x hx
    have hx1 : m ≤ x := (mem_Icc.mp hx).1
    have hx2 : x ≤ N05 n := (mem_Icc.mp hx).2
    let Q3 : Finset ℕ := (Ico 3 (20 * n + 3)).biUnion (fun k => (Icc 1 (2 ^ (5 * n))).image (fun ℓ => ℓ ^ k))
    have hcard_Q3 : (Q3.card : ℝ) ≤ (20 * n : ℕ) * (2 : ℝ) ^ (5 * n) := by
      have h1 : Q3.card ≤ ∑ _k ∈ Ico 3 (20 * n + 3), 2 ^ (5 * n) := by
        refine card_biUnion_le.trans (sum_le_sum fun k _ => ?_)
        exact card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
      rw [sum_const, Nat.card_Ico, show 20 * n + 3 - 3 = 20 * n by omega, smul_eq_mul] at h1
      exact_mod_cast h1
    have hnat_le : (∑ p ∈ pBand n, ((Ioc ⌊((N05 n + x - m : ℕ) : ℝ) / (p : ℝ)⌋₊ ⌊((N05 n + x : ℕ) : ℝ) / (p : ℝ)⌋₊).filter
        (fun q => IsPrimePow q ∧ ¬ q.Prime ∧ ¬ ∃ ℓ : ℕ, ℓ.Prime ∧ q = ℓ ^ 2)).card) ≤ Q3.card := by
      rw [← card_sigma]
      refine card_le_card_of_injOn Sigma.snd ?_ ?_
      · rintro ⟨p, q⟩ hz
        simp only [mem_coe, mem_sigma, mem_filter, mem_Ioc] at hz
        obtain ⟨hp_band, ⟨_, hq_le⟩, hq_pp, hq_np, hq_nsq⟩ := hz
        rw [isPrimePow_nat_iff] at hq_pp
        rcases hq_pp with ⟨ℓ, k, hℓ, hk, rfl⟩
        have hk3 : 3 ≤ k := by
          by_contra hlt; have : k = 1 ∨ k = 2 := by omega
          rcases this with rfl | rfl
          · simp at hq_np; exact hq_np hℓ
          · exact hq_nsq ⟨ℓ, hℓ, rfl⟩
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp_band).2.pos
        have hq_le_R : ((ℓ ^ k : ℕ) : ℝ) ≤ ((N05 n + x : ℕ) : ℝ) / (p : ℝ) :=
          (Nat.le_floor_iff (by positivity)).mp hq_le
        have hp_ge : (2 : ℝ) ^ (6 * n) ≤ (p : ℝ) := by
          exact_mod_cast (le_trans hP1_lo (mem_Ioc.mp (mem_filter.mp hp_band).1).1.le)
        have hq_ub : (ℓ ^ k : ℕ) ≤ 2 ^ (14 * n + 1) := by
          have h1 : ((ℓ ^ k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (14 * n + 1) := by
            have h2N : ((N05 n + x : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (20 * n) := by
              calc ((N05 n + x : ℕ) : ℝ) ≤ ((2 * N05 n : ℕ) : ℝ) := by exact_mod_cast (by omega : N05 n + x ≤ 2 * N05 n)
                _ = 2 * (2 : ℝ) ^ (20 * n) := by unfold N05; push_cast; rfl
            have hdiv := hq_le_R.trans (div_le_div₀ (by positivity) h2N (by positivity) hp_ge)
            have heq : 2 * (2 : ℝ) ^ (20 * n) / (2 : ℝ) ^ (6 * n) = (2 : ℝ) ^ (14 * n + 1) := by
              have hpow : (2 : ℝ) ^ (20 * n) = (2 : ℝ) ^ (14 * n) * (2 : ℝ) ^ (6 * n) := by rw [← pow_add]; congr 1; omega
              rw [hpow, pow_succ]; field_simp [show (2 : ℝ) ^ (6 * n) ≠ 0 by positivity]
            linarith only [hdiv, heq]
          exact_mod_cast h1
        have hk_lt : k < 20 * n + 3 := by
          have h2k : 2 ^ k ≤ ℓ ^ k := Nat.pow_le_pow_left hℓ.two_le k
          have hlt : 2 ^ k < 2 ^ (20 * n + 3) := lt_of_le_of_lt (h2k.trans hq_ub) (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
          exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
        have hℓ_le : ℓ ≤ 2 ^ (5 * n) := by
          have h3 : ℓ ^ 3 ≤ ℓ ^ k := Nat.pow_le_pow_right hℓ.pos hk3
          have hle3 : ℓ ^ 3 ≤ (2 ^ (5 * n)) ^ 3 := by
            have : 2 ^ (14 * n + 1) ≤ (2 ^ (5 * n)) ^ 3 := by
              rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            exact (h3.trans hq_ub).trans this
          by_contra hbig; push Not at hbig
          have := Nat.pow_lt_pow_left hbig (by decide : 3 ≠ 0); omega
        exact mem_coe.mpr (mem_biUnion.mpr ⟨k, mem_Ico.mpr ⟨hk3, hk_lt⟩,
          mem_image.mpr ⟨ℓ, mem_Icc.mpr ⟨hℓ.pos, hℓ_le⟩, rfl⟩⟩)
      · rintro ⟨p₁, q₁⟩ h1 ⟨p₂, q₂⟩ h2 heq
        dsimp only at heq; subst heq
        simp only [mem_coe, mem_sigma, mem_filter, mem_Ioc] at h1 h2
        have hq_gt_m : m < q₁ := by
          have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (mem_filter.mp h1.1).2.pos
          have hp1_le : (p₁ : ℝ) ≤ (2 : ℝ) ^ (10 * n) / (L05 n) ^ 3 :=
            le_trans (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp h1.1).1).2) hP2_hi
          have hq_gt1 : ((N05 n + x - m : ℕ) : ℝ) / (p₁ : ℝ) < (q₁ : ℝ) :=
            (Nat.floor_lt (by positivity)).mp h1.2.1.1
          have hN_le : (N05 n : ℝ) ≤ ((N05 n + x - m : ℕ) : ℝ) := by exact_mod_cast (by omega : N05 n ≤ N05 n + x - m)
          have hq_ge : (2 : ℝ) ^ (10 * n) * (L05 n) ^ 3 < (q₁ : ℝ) := by
            have h1' := div_le_div₀ (by positivity) hN_le hp1_pos hp1_le
            have heq : (N05 n : ℝ) / ((2 : ℝ) ^ (10 * n) / (L05 n) ^ 3) = (2 : ℝ) ^ (10 * n) * (L05 n) ^ 3 := by
              unfold N05; push_cast; field_simp [hLpos.ne', show (2 : ℝ) ^ (10 * n) ≠ 0 by positivity]
              rw [← pow_mul, show 10 * n * 2 = 20 * n by omega]
            linarith only [h1', heq, hq_gt1]
          have hm_lt : (m : ℝ) < (2 : ℝ) ^ (10 * n) * (L05 n) ^ 3 := by
            have hC_lt : C_r < (L05 n) ^ 2 := by nlinarith only [hnCr, hLlo, hnR]
            have hstrict := mul_lt_mul_of_pos_right hC_lt (by positivity : 0 < (2 : ℝ) ^ (10 * n) * L05 n)
            have heq : (L05 n) ^ 2 * ((2 : ℝ) ^ (10 * n) * L05 n) = (2 : ℝ) ^ (10 * n) * (L05 n) ^ 3 := by ring
            have heq2 : C_r * ((2 : ℝ) ^ (10 * n) * L05 n) = C_r * (2 : ℝ) ^ (10 * n) * L05 n := by ring
            linarith only [hm_le, hstrict, heq, heq2]
          exact_mod_cast lt_trans hm_lt hq_ge
        have hbd1 : N05 n + x - m < p₁ * q₁ ∧ p₁ * q₁ ≤ N05 n + x := by
          have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (mem_filter.mp h1.1).2.pos
          have ha := (Nat.floor_lt (by positivity)).mp h1.2.1.1
          have hb := (Nat.le_floor_iff (by positivity)).mp h1.2.1.2
          rw [div_lt_iff₀ hp1_pos] at ha; rw [le_div_iff₀ hp1_pos] at hb
          exact ⟨by exact_mod_cast (by linarith only [ha, show (q₁ : ℝ) * (p₁ : ℝ) = ((p₁ * q₁ : ℕ) : ℝ) by push_cast; ring] :
              ((N05 n + x - m : ℕ) : ℝ) < ((p₁ * q₁ : ℕ) : ℝ)),
            by exact_mod_cast (by linarith only [hb, show (q₁ : ℝ) * (p₁ : ℝ) = ((p₁ * q₁ : ℕ) : ℝ) by push_cast; ring] :
              ((p₁ * q₁ : ℕ) : ℝ) ≤ ((N05 n + x : ℕ) : ℝ))⟩
        have hbd2 : N05 n + x - m < p₂ * q₁ ∧ p₂ * q₁ ≤ N05 n + x := by
          have hp2_pos : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast (mem_filter.mp h2.1).2.pos
          have ha := (Nat.floor_lt (by positivity)).mp h2.2.1.1
          have hb := (Nat.le_floor_iff (by positivity)).mp h2.2.1.2
          rw [div_lt_iff₀ hp2_pos] at ha; rw [le_div_iff₀ hp2_pos] at hb
          exact ⟨by exact_mod_cast (by linarith only [ha, show (q₁ : ℝ) * (p₂ : ℝ) = ((p₂ * q₁ : ℕ) : ℝ) by push_cast; ring] :
              ((N05 n + x - m : ℕ) : ℝ) < ((p₂ * q₁ : ℕ) : ℝ)),
            by exact_mod_cast (by linarith only [hb, show (q₁ : ℝ) * (p₂ : ℝ) = ((p₂ * q₁ : ℕ) : ℝ) by push_cast; ring] :
              ((p₂ * q₁ : ℕ) : ℝ) ≤ ((N05 n + x : ℕ) : ℝ))⟩
        have hp_eq : p₁ = p₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (p₁ + 1) * q₁ ≤ p₂ * q₁ := Nat.mul_le_mul_right q₁ hlt
            rw [add_mul, one_mul] at this; omega
          · have : (p₂ + 1) * q₁ ≤ p₁ * q₁ := Nat.mul_le_mul_right q₁ hgt
            rw [add_mul, one_mul] at this; omega
        subst hp_eq; rfl
    have hE3_R : E3 x ≤ (Q3.card : ℝ) := by
      dsimp only [E3]; rw [← Nat.cast_sum]; exact_mod_cast hnat_le
    exact hE3_R.trans hcard_Q3
  have hE3_sum : (∑ x ∈ Icc m (N05 n), E3 x) ≤ 60 * (m : ℝ) * (2 : ℝ) ^ (15 * n) / L05 n := by
    let U_p : ℕ → Finset ℕ := fun p =>
      (Icc 1 ⌊2 * (N05 n : ℝ) / (p : ℝ)⌋₊).filter
        (fun q => IsPrimePow q ∧ ¬ q.Prime ∧ ¬ ∃ ℓ : ℕ, ℓ.Prime ∧ q = ℓ ^ 2)
    have hswap : (∑ x ∈ Icc m (N05 n), E3 x) ≤ ∑ p ∈ pBand n, (m : ℝ) * ((U_p p).card : ℝ) := by
      dsimp only [E3]; rw [sum_comm]
      refine sum_le_sum fun p hp => ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
      have hnat : (∑ x ∈ Icc m (N05 n),
          ((Ioc ⌊((N05 n + x - m : ℕ) : ℝ) / (p : ℝ)⌋₊ ⌊((N05 n + x : ℕ) : ℝ) / (p : ℝ)⌋₊).filter
            (fun q => IsPrimePow q ∧ ¬ q.Prime ∧ ¬ ∃ ℓ : ℕ, ℓ.Prime ∧ q = ℓ ^ 2)).card) ≤ m * (U_p p).card := by
        have hstep1 : (∑ x ∈ Icc m (N05 n),
            ((Ioc ⌊((N05 n + x - m : ℕ) : ℝ) / (p : ℝ)⌋₊ ⌊((N05 n + x : ℕ) : ℝ) / (p : ℝ)⌋₊).filter
              (fun q => IsPrimePow q ∧ ¬ q.Prime ∧ ¬ ∃ ℓ : ℕ, ℓ.Prime ∧ q = ℓ ^ 2)).card) =
            ∑ x ∈ Icc m (N05 n), ∑ q ∈ U_p p,
              if N05 n + x - m < p * q ∧ p * q ≤ N05 n + x then 1 else 0 := by
          refine sum_congr rfl fun x hx => ?_
          rw [sum_boole, Nat.cast_id]
          congr 1; ext q
          simp only [U_p, mem_filter, mem_Ioc, mem_Icc]
          have hx1 := (mem_Icc.mp hx).1; have hx2 := (mem_Icc.mp hx).2
          constructor
          · rintro ⟨⟨hgt, hle⟩, hpp, hnp, hnsq⟩
            have ha := (Nat.floor_lt (by positivity)).mp hgt
            have hb := (Nat.le_floor_iff (by positivity)).mp hle
            rw [div_lt_iff₀ hp_pos] at ha; rw [le_div_iff₀ hp_pos] at hb
            have hq_pos : 1 ≤ q := by
              rcases (isPrimePow_nat_iff _).mp hpp with ⟨ℓ, k, hℓ, _, rfl⟩
              exact Nat.one_le_pow k ℓ hℓ.pos
            have hq_2N : q ≤ ⌊2 * (N05 n : ℝ) / (p : ℝ)⌋₊ := by
              refine (Nat.le_floor_iff (by positivity)).mpr ?_
              have h2N : ((N05 n + x : ℕ) : ℝ) ≤ 2 * (N05 n : ℝ) := by
                calc ((N05 n + x : ℕ) : ℝ) ≤ ((2 * N05 n : ℕ) : ℝ) := by exact_mod_cast (by omega : N05 n + x ≤ 2 * N05 n)
                  _ = 2 * (N05 n : ℝ) := by push_cast; rfl
              exact ((Nat.le_floor_iff (by positivity)).mp hle).trans (div_le_div_of_nonneg_right h2N hp_pos.le)
            refine ⟨⟨⟨hq_pos, hq_2N⟩, hpp, hnp, hnsq⟩, ?_, ?_⟩
            · exact_mod_cast (by linarith only [ha, show (q : ℝ) * (p : ℝ) = ((p * q : ℕ) : ℝ) by push_cast; ring] :
                ((N05 n + x - m : ℕ) : ℝ) < ((p * q : ℕ) : ℝ))
            · exact_mod_cast (by linarith only [hb, show (q : ℝ) * (p : ℝ) = ((p * q : ℕ) : ℝ) by push_cast; ring] :
                ((p * q : ℕ) : ℝ) ≤ ((N05 n + x : ℕ) : ℝ))
          · rintro ⟨⟨_, hpp, hnp, hnsq⟩, hlt, hle⟩
            refine ⟨⟨?_, ?_⟩, hpp, hnp, hnsq⟩
            · refine (Nat.floor_lt (by positivity)).mpr ?_
              rw [div_lt_iff₀ hp_pos]
              have hR : ((N05 n + x - m : ℕ) : ℝ) < ((p * q : ℕ) : ℝ) := by exact_mod_cast hlt
              rw [Nat.cast_mul] at hR; linarith only [hR]
            · refine (Nat.le_floor_iff (by positivity)).mpr ?_
              rw [le_div_iff₀ hp_pos]
              have hR : ((p * q : ℕ) : ℝ) ≤ ((N05 n + x : ℕ) : ℝ) := by exact_mod_cast hle
              rw [Nat.cast_mul] at hR; linarith only [hR]
        rw [hstep1, sum_comm]
        calc
          _ ≤ ∑ _q ∈ U_p p, m := sum_le_sum fun q _ => by
            rw [sum_boole, Nat.cast_id]
            have hsub : (Icc m (N05 n)).filter (fun x => N05 n + x - m < p * q ∧ p * q ≤ N05 n + x) ⊆
                Ico (p * q - N05 n) (p * q - N05 n + m) := by
              intro x hx
              simp only [mem_filter, mem_Icc, mem_Ico] at hx ⊢
              omega
            exact (card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
          _ = (U_p p).card * m := by rw [sum_const, smul_eq_mul]
          _ = m * (U_p p).card := mul_comm _ _
      rw [← Nat.cast_sum]; exact_mod_cast hnat
    have hUp_bd : ∀ p ∈ pBand n, ((U_p p).card : ℝ) ≤ 36 * Real.sqrt (2 * (N05 n : ℝ) / (p : ℝ)) := by
      intro p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
      have hcard_le : ((U_p p).card : ℝ) ≤
          (1 / Real.log 2) * ∑ q ∈ Icc 1 ⌊2 * (N05 n : ℝ) / (p : ℝ)⌋₊, if ¬ q.Prime then Λ q else 0 := by
        rw [mul_sum]
        have hsub : U_p p ⊆ Icc 1 ⌊2 * (N05 n : ℝ) / (p : ℝ)⌋₊ := filter_subset _ _
        calc
          ((U_p p).card : ℝ) = ∑ _q ∈ U_p p, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
          _ ≤ ∑ q ∈ U_p p, (1 / Real.log 2) * (if ¬ q.Prime then Λ q else 0) := by
              refine sum_le_sum fun q hq => ?_
              obtain ⟨_, hpp, hnp, _⟩ := mem_filter.mp hq
              rw [ite_eq_left hnp]
              rcases (isPrimePow_nat_iff _).mp hpp with ⟨ℓ, k, hℓ, hk, rfl⟩
              rw [ArithmeticFunction.vonMangoldt_apply_pow hk.ne', ArithmeticFunction.vonMangoldt_apply_prime hℓ]
              have hlog : Real.log 2 ≤ Real.log (ℓ : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hℓ.two_le)
              have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
              have h1 : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (ℓ : ℝ) := by
                rw [one_div, inv_mul_eq_div, one_le_div hlog2_pos]; exact hlog
              exact h1
          _ ≤ ∑ q ∈ Icc 1 ⌊2 * (N05 n : ℝ) / (p : ℝ)⌋₊, (1 / Real.log 2) * (if ¬ q.Prime then Λ q else 0) :=
              sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => by
                split_ifs
                · rw [mul_zero]
                · exact mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg
      have hnp_bd := sum_nonprime_vonMangoldt_le ⌊2 * (N05 n : ℝ) / (p : ℝ)⌋₊
      have hfl : (⌊2 * (N05 n : ℝ) / (p : ℝ)⌋₊ : ℝ) ≤ 2 * (N05 n : ℝ) / (p : ℝ) := Nat.floor_le (by positivity)
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := TH.lo_log2
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h1log2 : 1 / Real.log 2 ≤ 2 := by rw [div_le_iff₀ hlog2_pos]; linarith only [hlog2]
      rw [← sum_filter] at hcard_le
      calc
        ((U_p p).card : ℝ)
          ≤ (1 / Real.log 2) * (18 * Real.sqrt (⌊2 * (N05 n : ℝ) / (p : ℝ)⌋₊ : ℝ)) :=
              hcard_le.trans (mul_le_mul_of_nonneg_left hnp_bd (by positivity))
        _ ≤ 2 * (18 * Real.sqrt (2 * (N05 n : ℝ) / (p : ℝ))) :=
              mul_le_mul h1log2 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfl) (by norm_num)) (by positivity) (by norm_num)
        _ = 36 * Real.sqrt (2 * (N05 n : ℝ) / (p : ℝ)) := by ring
    have hsqrt_sum : (∑ p ∈ pBand n, Real.sqrt (2 * (N05 n : ℝ) / (p : ℝ))) ≤
        (3 / 2 : ℝ) * (2 : ℝ) ^ (15 * n) / L05 n := by
      have hsqrt_2N : Real.sqrt (2 * (N05 n : ℝ)) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ (10 * n) := by
        have hsq : (Real.sqrt (2 * (N05 n : ℝ))) ^ 2 ≤ ((3 / 2 : ℝ) * (2 : ℝ) ^ (10 * n)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity), mul_pow, ← pow_mul, show 10 * n * 2 = 20 * n by omega]
          unfold N05; push_cast; linarith only [show (0 : ℝ) ≤ (2 : ℝ) ^ (20 * n) by positivity]
        nlinarith only [hsq, Real.sqrt_nonneg (2 * (N05 n : ℝ)), show (0 : ℝ) ≤ (2 : ℝ) ^ (10 * n) by positivity]
      have hsqrt_P2 : Real.sqrt (P2 n : ℝ) ≤ (2 : ℝ) ^ (5 * n) / L05 n := by
        have hsq : (Real.sqrt (P2 n : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ (5 * n) / L05 n) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _), div_pow, ← pow_mul, show 5 * n * 2 = 10 * n by omega]
          have hL1 : (1 : ℝ) ≤ L05 n := by linarith only [hL100]
          have hL23 : (L05 n) ^ 2 ≤ (L05 n) ^ 3 := by nlinarith only [hL1, sq_nonneg (L05 n)]
          exact hP2_hi.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hL23)
        nlinarith only [hsq, Real.sqrt_nonneg (P2 n : ℝ), show (0 : ℝ) ≤ (2 : ℝ) ^ (5 * n) / L05 n by positivity]
      have hpt : ∀ p ∈ pBand n, Real.sqrt (2 * (N05 n : ℝ) / (p : ℝ)) ≤
          Real.sqrt (2 * (N05 n : ℝ)) * Real.sqrt (P2 n : ℝ) * ((1 : ℝ) / (p : ℝ)) := by
        intro p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
        have hp_le : (p : ℝ) ≤ (P2 n : ℝ) := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2
        rw [Real.sqrt_div (by positivity)]
        have h2 : Real.sqrt (2 * (N05 n : ℝ)) / Real.sqrt (p : ℝ) =
            Real.sqrt (2 * (N05 n : ℝ)) * (Real.sqrt (p : ℝ) * ((1 : ℝ) / (p : ℝ))) := by
          field_simp [(Real.sqrt_pos.mpr hp_pos).ne', hp_pos.ne']
          rw [Real.sq_sqrt hp_pos.le]
        rw [h2, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hp_le) (Real.sqrt_nonneg _)) (by positivity)
      calc
        _ ≤ ∑ p ∈ pBand n, Real.sqrt (2 * (N05 n : ℝ)) * Real.sqrt (P2 n : ℝ) * ((1 : ℝ) / (p : ℝ)) := sum_le_sum hpt
        _ = Real.sqrt (2 * (N05 n : ℝ)) * Real.sqrt (P2 n : ℝ) * ∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ) := (mul_sum ..).symm
        _ ≤ Real.sqrt (2 * (N05 n : ℝ)) * Real.sqrt (P2 n : ℝ) * 1 := mul_le_mul_of_nonneg_left hSum_hi (by positivity)
        _ ≤ ((3 / 2 : ℝ) * (2 : ℝ) ^ (10 * n)) * ((2 : ℝ) ^ (5 * n) / L05 n) := by
            rw [mul_one]; exact mul_le_mul hsqrt_2N hsqrt_P2 (Real.sqrt_nonneg _) (by positivity)
        _ = (3 / 2 : ℝ) * (2 : ℝ) ^ (15 * n) / L05 n := by
            have hpow : (2 : ℝ) ^ (10 * n) * (2 : ℝ) ^ (5 * n) = (2 : ℝ) ^ (15 * n) := by rw [← pow_add]; congr 1; omega
            rw [mul_div_assoc', mul_assoc, hpow]
    calc
      (∑ x ∈ Icc m (N05 n), E3 x)
        ≤ ∑ p ∈ pBand n, (m : ℝ) * (36 * Real.sqrt (2 * (N05 n : ℝ) / (p : ℝ))) :=
            hswap.trans (sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hUp_bd p hp) (Nat.cast_nonneg m))
      _ = 36 * (m : ℝ) * ∑ p ∈ pBand n, Real.sqrt (2 * (N05 n : ℝ) / (p : ℝ)) := by
            rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
      _ ≤ 36 * (m : ℝ) * ((3 / 2 : ℝ) * (2 : ℝ) ^ (15 * n) / L05 n) :=
            mul_le_mul_of_nonneg_left hsqrt_sum (by positivity)
      _ ≤ 60 * (m : ℝ) * (2 : ℝ) ^ (15 * n) / L05 n := by
            have heq : 36 * (m : ℝ) * ((3 / 2 : ℝ) * (2 : ℝ) ^ (15 * n) / L05 n) =
                54 * (m : ℝ) * (2 : ℝ) ^ (15 * n) / L05 n := by ring
            rw [heq]; exact div_le_div_of_nonneg_right (by linarith only [show (0 : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ (15 * n) by positivity]) hLpos.le
  calc
    (∑ x ∈ Icc m (N05 n), (E3 x) ^ 2)
      ≤ ∑ x ∈ Icc m (N05 n), ((20 * n : ℕ) * (2 : ℝ) ^ (5 * n)) * E3 x := by
          refine sum_le_sum fun x hx => ?_
          rw [sq]; exact mul_le_mul_of_nonneg_right (hE3_max x hx) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    _ = ((20 * n : ℕ) * (2 : ℝ) ^ (5 * n)) * ∑ x ∈ Icc m (N05 n), E3 x := (mul_sum ..).symm
    _ ≤ ((20 * n : ℕ) * (2 : ℝ) ^ (5 * n)) * (60 * (m : ℝ) * (2 : ℝ) ^ (15 * n) / L05 n) :=
          mul_le_mul_of_nonneg_left hE3_sum (by positivity)
    _ ≤ 1200 * (m : ℝ) * (N05 n : ℝ) := by
          have hpow : (2 : ℝ) ^ (5 * n) * (2 : ℝ) ^ (15 * n) = (N05 n : ℝ) := by
            unfold N05; push_cast; rw [← pow_add]; congr 1; omega
          have heq : ((20 * n : ℕ) * (2 : ℝ) ^ (5 * n)) * (60 * (m : ℝ) * (2 : ℝ) ^ (15 * n) / L05 n) =
              1200 * (m : ℝ) * (N05 n : ℝ) * ((n : ℝ) / L05 n) := by
            push_cast
            have : (20 * (n : ℝ) * (2 : ℝ) ^ (5 * n)) * (60 * (m : ℝ) * (2 : ℝ) ^ (15 * n) / L05 n) =
                1200 * (m : ℝ) * ((2 : ℝ) ^ (5 * n) * (2 : ℝ) ^ (15 * n)) * ((n : ℝ) / L05 n) := by ring
            rw [this, hpow]
          rw [heq]
          have hnL : (n : ℝ) / L05 n ≤ 1 := by
            rw [div_le_one hLpos]; linarith only [hLlo, show (0 : ℝ) ≤ (n : ℝ) by positivity]
          exact mul_le_of_le_one_right (by positivity) hnL

private lemma semiSet_pp_E2_pt (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis)
    {n m x A_ℓ B_sq : ℕ} {C_r T : ℝ} {S_sq : Finset ℕ} {LBand : Finset ℕ}
    (hn100 : 100 ≤ n) (_hCr : 1 ≤ C_r) (hnCr : C_r ≤ (n : ℝ))
    (_hm1 : 1 ≤ m) (hm_gt_L : L05 n < (m : ℝ)) (hm_le : (m : ℝ) ≤ C_r * (2 : ℝ) ^ (10 * n) * L05 n)
    (hCrL_le_2n : C_r * L05 n ≤ (2 : ℝ) ^ n)
    (hx : x ∈ Icc m (N05 n))
    (hT_def : T = 8 * (N05 n : ℝ) / L05 n) (hT20 : 20 ≤ T) (hW : Summable (W Z T))
    (hAℓ_ge : 2 ^ (5 * n) ≤ A_ℓ) (hBsq_le : (B_sq : ℝ) ≤ 2 * (2 : ℝ) ^ (14 * n))
    (hSsq_def : S_sq = LBand.image (fun ℓ => ℓ ^ 2))
    (hLBand_def : ∀ ℓ ∈ LBand, A_ℓ < ℓ)
    (hSsq_sub : ∀ s ∈ S_sq, s ∈ Icc 2 B_sq)
    (hM_Ssq : (∑ s ∈ S_sq, (1 : ℝ) / (s : ℝ)) ≤ 2 / ((2 : ℝ) ^ (5 * n) * L05 n))
    (hCard_Ssq : (S_sq.card : ℝ) ≤ 2 * (2 : ℝ) ^ (7 * n))
    (hE2_le : (∑ p ∈ pBand n, (((Ioc ⌊((N05 n + x - m : ℕ) : ℝ) / (p : ℝ)⌋₊ ⌊((N05 n + x : ℕ) : ℝ) / (p : ℝ)⌋₊).filter
        (fun q => IsPrimePow q ∧ ¬ q.Prime ∧ ∃ ℓ : ℕ, ℓ.Prime ∧ q = ℓ ^ 2)).card : ℝ)) ≤
      ∑ s ∈ S_sq, (((Ioc ⌊((N05 n + x - m : ℕ) : ℝ) / (s : ℝ)⌋₊ ⌊((N05 n + x : ℕ) : ℝ) / (s : ℝ)⌋₊).filter Nat.Prime).card : ℝ)) :
    (∑ p ∈ pBand n, (((Ioc ⌊((N05 n + x - m : ℕ) : ℝ) / (p : ℝ)⌋₊ ⌊((N05 n + x : ℕ) : ℝ) / (p : ℝ)⌋₊).filter
        (fun q => IsPrimePow q ∧ ¬ q.Prime ∧ ∃ ℓ : ℕ, ℓ.Prime ∧ q = ℓ ^ 2)).card : ℝ)) ≤
      7 * Real.sqrt (m : ℝ) +
      Real.sqrt (2 * (N05 n : ℝ)) *
        |∑ s ∈ S_sq, ((1 : ℝ) / Real.sqrt (s : ℝ)) *
          (∫ u in (Real.log ((N05 n + x - m : ℕ) : ℝ) - 1 / T - Real.log (s : ℝ))..
                  (Real.log ((N05 n + x : ℕ) : ℝ) + 1 / T - Real.log (s : ℝ)), spectrum Z T u)| := by
  have hn10 : 10 ≤ n := by omega
  have hLpos := L05_pos hn10
  have hLlo := (L05_bounds hn10).1
  have hNpos : (0 : ℝ) < (N05 n : ℝ) := by exact_mod_cast N05_pos n
  have hTpos : 0 < T := by linarith only [hT20]
  have hx1 : m ≤ x := (mem_Icc.mp hx).1
  have hx2 : x ≤ N05 n := (mem_Icc.mp hx).2
  set Nx := ((N05 n + x : ℕ) : ℝ)
  set Nxm := ((N05 n + x - m : ℕ) : ℝ)
  let wsq : ℕ → ℝ := fun s => (1 : ℝ) / Real.sqrt (s : ℝ)
  have hNx_lo : (N05 n : ℝ) ≤ Nx := by dsimp only [Nx]; exact_mod_cast (by omega : N05 n ≤ N05 n + x)
  have hNx_hi : Nx ≤ 2 * (N05 n : ℝ) := by
    dsimp only [Nx]
    calc ((N05 n + x : ℕ) : ℝ) ≤ ((2 * N05 n : ℕ) : ℝ) := by exact_mod_cast (by omega : N05 n + x ≤ 2 * N05 n)
      _ = 2 * (N05 n : ℝ) := by push_cast; rfl
  have hNxm_lo : (N05 n : ℝ) ≤ Nxm := by dsimp only [Nxm]; exact_mod_cast (by omega : N05 n ≤ N05 n + x - m)
  have hdiff : Nx - Nxm = (m : ℝ) := by
    have : N05 n + x - m + m = N05 n + x := by omega
    have hR : Nxm + (m : ℝ) = Nx := by dsimp only [Nxm, Nx]; exact_mod_cast this
    linarith only [hR]
  have hNx_pos : 0 < Nx := lt_of_lt_of_le hNpos hNx_lo
  have hNxm_pos : 0 < Nxm := lt_of_lt_of_le hNpos hNxm_lo
  have hNxm_le : Nxm ≤ Nx := by linarith only [hdiff, Nat.cast_nonneg (α := ℝ) m]
  have hper_s : ∀ s ∈ S_sq,
      (((Ioc ⌊Nxm / (s : ℝ)⌋₊ ⌊Nx / (s : ℝ)⌋₊).filter Nat.Prime).card : ℝ) ≤
        (2 * (Real.sqrt Nx * Real.exp (1 / T) - Real.sqrt Nxm) * Real.sqrt Nx) * ((1 : ℝ) / (s : ℝ)) +
        Real.sqrt Nx * (wsq s * (2 * ((Real.log Nx - Real.log Nxm + 2 / T) / 1))) -
        Real.sqrt Nx * (wsq s * ∫ u in (Real.log Nxm - 1 / T - Real.log (s : ℝ))..(Real.log Nx + 1 / T - Real.log (s : ℝ)), spectrum Z T u) := by
    intro s hs
    have hs_Icc := hSsq_sub s hs
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by have := (mem_Icc.mp hs_Icc).1; omega : 0 < s)
    have hs_le : (s : ℝ) ≤ 2 * (2 : ℝ) ^ (14 * n) := (by exact_mod_cast (mem_Icc.mp hs_Icc).2 : (s : ℝ) ≤ (B_sq : ℝ)).trans hBsq_le
    set as_ := Nxm / (s : ℝ)
    set bs_ := Nx / (s : ℝ)
    have has_ge : (2 : ℝ) ^ (5 * n) ≤ as_ := by
      have h1 : (N05 n : ℝ) / (2 * (2 : ℝ) ^ (14 * n)) ≤ as_ := div_le_div₀ hNxm_pos.le hNxm_lo hs_pos hs_le
      have heq : (N05 n : ℝ) / (2 * (2 : ℝ) ^ (14 * n)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (6 * n) := by
        unfold N05; push_cast
        have hpow : (2 : ℝ) ^ (20 * n) = (2 : ℝ) ^ (6 * n) * (2 : ℝ) ^ (14 * n) := by rw [← pow_add]; congr 1; omega
        rw [hpow]; field_simp [show (2 : ℝ) ^ (14 * n) ≠ 0 by positivity]
      have h56 : (2 : ℝ) ^ (5 * n) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (6 * n) := by
        have hpow : (2 : ℝ) ^ (6 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ (5 * n) := by rw [← pow_add]; congr 1; omega
        have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.le_self_pow (by omega) 2
        rw [hpow]; nlinarith only [h2n, show (0 : ℝ) ≤ (2 : ℝ) ^ (5 * n) by positivity]
      linarith only [h1, heq, h56]
    have has1 : 1 ≤ as_ := (one_le_pow₀ (by norm_num)).trans has_ge
    have hlog_as : 2 ≤ Real.log as_ := by
      have h1 : Real.exp 2 ≤ (2 : ℝ) ^ (5 * n) := by
        have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
        have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        have h9 : (9 : ℝ) ≤ (2 : ℝ) ^ (5 * n) := by
          have : 2 ^ 4 ≤ 2 ^ (5 * n) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          have hR : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ (5 * n) := by exact_mod_cast this
          linarith only [hR, show (9 : ℝ) ≤ (2 : ℝ) ^ 4 by norm_num]
        rw [h2]; nlinarith only [he, Real.exp_pos 1, h9]
      exact (Real.le_log_iff_exp_le (by linarith only [has1])).mpr (h1.trans has_ge)
    have hα_s : 2 / T ≤ Real.log as_ - 1 / T := by
      have h3T : 3 / T ≤ 1 := by rw [div_le_one hTpos]; linarith only [hT20]
      linarith only [hlog_as, h3T, show 3 / T = 2 / T + 1 / T by ring]
    have hexp := integrated_explicit_upper Z hRH hTpos hW has1 (div_le_div_of_nonneg_right hNxm_le hs_pos.le) hα_s
    have hlog_a : Real.log as_ = Real.log Nxm - Real.log (s : ℝ) := Real.log_div hNxm_pos.ne' hs_pos.ne'
    have hlog_b : Real.log bs_ = Real.log Nx - Real.log (s : ℝ) := Real.log_div hNx_pos.ne' hs_pos.ne'
    have hα_eq : Real.log as_ - 1 / T = Real.log Nxm - 1 / T - Real.log (s : ℝ) := by rw [hlog_a]; ring
    have hβ_eq : Real.log bs_ + 1 / T = Real.log Nx + 1 / T - Real.log (s : ℝ) := by rw [hlog_b]; ring
    rw [hα_eq, hβ_eq] at hexp
    have hcnt_le : (((Ioc ⌊as_⌋₊ ⌊bs_⌋₊).filter Nat.Prime).card : ℝ) ≤
        Real.sqrt Nx * wsq s * ∑ p ∈ Ioc ⌊as_⌋₊ ⌊bs_⌋₊, Λ p / Real.sqrt (p : ℝ) := by
      have hsub : (Ioc ⌊as_⌋₊ ⌊bs_⌋₊).filter Nat.Prime ⊆ Ioc ⌊as_⌋₊ ⌊bs_⌋₊ := filter_subset _ _
      have hpt : ∀ p ∈ (Ioc ⌊as_⌋₊ ⌊bs_⌋₊).filter Nat.Prime,
          (1 : ℝ) ≤ Real.sqrt Nx * wsq s * (Λ p / Real.sqrt (p : ℝ)) := by
        intro p hp
        have hp_pr : p.Prime := (mem_filter.mp hp).2
        have hp_le : (p : ℝ) ≤ bs_ := (Nat.le_floor_iff (by positivity)).mp (mem_Ioc.mp (mem_filter.mp hp).1).2
        have hp_gt : as_ < (p : ℝ) := (Nat.floor_lt (by positivity)).mp (mem_Ioc.mp (mem_filter.mp hp).1).1
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
        have hlogp : 1 ≤ Λ p := by
          rw [ArithmeticFunction.vonMangoldt_apply_prime hp_pr]
          have h1 : Real.exp 1 ≤ (p : ℝ) := by
            have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
            have h3 : (3 : ℝ) ≤ (2 : ℝ) ^ (5 * n) := by
              have : 2 ^ 2 ≤ 2 ^ (5 * n) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
              have hR : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (5 * n) := by exact_mod_cast this
              linarith only [hR, show (3 : ℝ) ≤ (2 : ℝ) ^ 2 by norm_num]
            linarith only [he, h3, has_ge, hp_gt]
          exact (Real.le_log_iff_exp_le hp_pos).mpr h1
        have hsqrt_ge : 1 ≤ Real.sqrt Nx / (Real.sqrt (s : ℝ) * Real.sqrt (p : ℝ)) := by
          rw [one_le_div (by positivity), ← Real.sqrt_mul hs_pos.le]
          apply Real.sqrt_le_sqrt
          have : bs_ * (s : ℝ) = Nx := div_mul_cancel₀ Nx hs_pos.ne'
          nlinarith only [hp_le, hs_pos, this]
        have heq : Real.sqrt Nx * wsq s * (Λ p / Real.sqrt (p : ℝ)) =
            (Real.sqrt Nx / (Real.sqrt (s : ℝ) * Real.sqrt (p : ℝ))) * Λ p := by
          dsimp only [wsq]; field_simp [(Real.sqrt_pos.mpr hs_pos).ne', (Real.sqrt_pos.mpr hp_pos).ne']
        rw [heq]; exact one_le_mul_of_one_le_of_one_le hsqrt_ge hlogp
      calc
        (((Ioc ⌊as_⌋₊ ⌊bs_⌋₊).filter Nat.Prime).card : ℝ)
          = ∑ _p ∈ (Ioc ⌊as_⌋₊ ⌊bs_⌋₊).filter Nat.Prime, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ p ∈ (Ioc ⌊as_⌋₊ ⌊bs_⌋₊).filter Nat.Prime, Real.sqrt Nx * wsq s * (Λ p / Real.sqrt (p : ℝ)) := sum_le_sum hpt
        _ = Real.sqrt Nx * wsq s * ∑ p ∈ (Ioc ⌊as_⌋₊ ⌊bs_⌋₊).filter Nat.Prime, Λ p / Real.sqrt (p : ℝ) := (mul_sum ..).symm
        _ ≤ Real.sqrt Nx * wsq s * ∑ p ∈ Ioc ⌊as_⌋₊ ⌊bs_⌋₊, Λ p / Real.sqrt (p : ℝ) :=
            mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
              div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)) (by dsimp only [wsq]; positivity)
    have hmul := mul_le_mul_of_nonneg_left hexp (by dsimp only [wsq]; positivity : 0 ≤ Real.sqrt Nx * wsq s)
    have hmain_eq : Real.sqrt Nx * wsq s * (2 * (Real.sqrt bs_ * Real.exp (1 / T) - Real.sqrt as_)) =
        (2 * (Real.sqrt Nx * Real.exp (1 / T) - Real.sqrt Nxm) * Real.sqrt Nx) * ((1 : ℝ) / (s : ℝ)) := by
      dsimp only [wsq, as_, bs_]
      rw [Real.sqrt_div hNx_pos.le, Real.sqrt_div hNxm_pos.le]
      have hss : Real.sqrt (s : ℝ) ^ 2 = (s : ℝ) := Real.sq_sqrt hs_pos.le
      field_simp [(Real.sqrt_pos.mpr hs_pos).ne', hs_pos.ne']
      rw [hss]; ring
    have htriv_s : (Real.log bs_ - Real.log as_ + 2 / T) / (Real.log as_ - 1 / T) ≤
        (Real.log Nx - Real.log Nxm + 2 / T) / 1 := by
      rw [hlog_b, hlog_a, show Real.log Nx - Real.log (s : ℝ) - (Real.log Nxm - Real.log (s : ℝ)) =
          Real.log Nx - Real.log Nxm by ring]
      have hden : 1 ≤ Real.log Nxm - Real.log (s : ℝ) - 1 / T := by
        have h1T : 1 / T ≤ 1 := by rw [div_le_one hTpos]; linarith only [hT20]
        linarith only [hlog_as, hlog_a, h1T]
      exact div_le_div_of_nonneg_left (by linarith only [Real.log_le_log hNxm_pos hNxm_le, show (0 : ℝ) < 2 / T by positivity])
        zero_lt_one hden
    have htriv_mul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htriv_s (by norm_num : (0 : ℝ) ≤ 2))
      (by dsimp only [wsq]; positivity : 0 ≤ Real.sqrt Nx * wsq s)
    rw [mul_sub, mul_add, hmain_eq] at hmul
    simp_rw [mul_assoc (Real.sqrt Nx) (wsq s)] at hmul htriv_mul hcnt_le
    rw [hα_eq] at htriv_mul
    linarith only [hcnt_le, hmul, htriv_mul]
  have hsum_s := hE2_le.trans (sum_le_sum hper_s)
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hsum_s
  have hdet1 : (2 * (Real.sqrt Nx * Real.exp (1 / T) - Real.sqrt Nxm) * Real.sqrt Nx) *
      (∑ s ∈ S_sq, (1 : ℝ) / (s : ℝ)) ≤ 6 * Real.sqrt (m : ℝ) := by
    have hexp_le : Real.exp (1 / T) ≤ 1 + 2 / T := by
      have h1 : 1 - 1 / T ≤ Real.exp (-1 / T) := by
        linarith only [Real.add_one_le_exp (-1 / T), show -1 / T = -(1 / T) by ring]
      have hmul : Real.exp (1 / T) * Real.exp (-1 / T) = 1 := by
        rw [← Real.exp_add, show 1 / T + -1 / T = 0 by ring, Real.exp_zero]
      have h1T : 1 / T ≤ 1 / 2 := by rw [div_le_div_iff₀ hTpos (by norm_num)]; linarith only [hT20]
      have hprod : (1 + 2 / T) * (1 - 1 / T) = 1 + (1 / T) * (1 - 2 / T) := by ring
      have hge1 : 1 ≤ (1 + 2 / T) * Real.exp (-1 / T) := by
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + 2 / T)
        have h3 : 0 ≤ (1 / T) * (1 - 2 / T) := mul_nonneg (by positivity) (by linarith only [h1T, show 2 / T = 2 * (1 / T) by ring])
        linarith only [h2, hprod, h3]
      nlinarith only [hge1, hmul, Real.exp_pos (-1 / T)]
    have hsq_diff : Real.sqrt Nx - Real.sqrt Nxm ≤ (m : ℝ) / (Real.sqrt Nx) := by
      have hprod : (Real.sqrt Nx - Real.sqrt Nxm) * (Real.sqrt Nx + Real.sqrt Nxm) = (m : ℝ) := by
        nlinarith only [Real.sq_sqrt hNx_pos.le, Real.sq_sqrt hNxm_pos.le, hdiff]
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hNx_pos)]
      have hnn : 0 ≤ Real.sqrt Nx - Real.sqrt Nxm := sub_nonneg.mpr (Real.sqrt_le_sqrt hNxm_le)
      nlinarith only [hprod, hnn, Real.sqrt_nonneg Nxm]
    have hfac : 2 * (Real.sqrt Nx * Real.exp (1 / T) - Real.sqrt Nxm) * Real.sqrt Nx ≤ 3 * (m : ℝ) := by
      have h1 : 2 * (Real.sqrt Nx * (1 + 2 / T) - Real.sqrt Nxm) * Real.sqrt Nx =
          2 * ((Real.sqrt Nx - Real.sqrt Nxm) * Real.sqrt Nx) + 4 * Nx / T := by
        rw [show 2 * (Real.sqrt Nx * (1 + 2 / T) - Real.sqrt Nxm) * Real.sqrt Nx =
            2 * ((Real.sqrt Nx - Real.sqrt Nxm) * Real.sqrt Nx) + 4 * (Real.sqrt Nx) ^ 2 / T by ring,
          Real.sq_sqrt hNx_pos.le]
      have h2 : (Real.sqrt Nx - Real.sqrt Nxm) * Real.sqrt Nx ≤ (m : ℝ) :=
        (le_div_iff₀ (Real.sqrt_pos.mpr hNx_pos)).mp hsq_diff
      have h3 : 4 * Nx / T ≤ L05 n := by
        rw [hT_def]
        have h4 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNx_hi (by norm_num : (0 : ℝ) ≤ 4))
          (by positivity : 0 ≤ 8 * (N05 n : ℝ) / L05 n)
        have heq : 4 * (2 * (N05 n : ℝ)) / (8 * (N05 n : ℝ) / L05 n) = L05 n := by
          field_simp [hNpos.ne', hLpos.ne']; norm_num
        linarith only [h4, heq]
      have h4 : Real.sqrt Nx * Real.exp (1 / T) - Real.sqrt Nxm ≤ Real.sqrt Nx * (1 + 2 / T) - Real.sqrt Nxm := by
        have := mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg Nx); linarith only [this]
      nlinarith only [h1, h2, h3, h4, hm_gt_L, Real.sqrt_nonneg Nx]
    have hprod1 := mul_le_mul hfac hM_Ssq (sum_nonneg fun _ _ => by positivity) (by positivity)
    have hratio : (m : ℝ) / ((2 : ℝ) ^ (5 * n) * L05 n) ≤ Real.sqrt (m : ℝ) := by
      have hsq : ((m : ℝ) / ((2 : ℝ) ^ (5 * n) * L05 n)) ^ 2 ≤ (Real.sqrt (m : ℝ)) ^ 2 := by
        rw [div_pow, mul_pow, ← pow_mul, show 5 * n * 2 = 10 * n by omega, Real.sq_sqrt (Nat.cast_nonneg m)]
        rw [div_le_iff₀ (by positivity)]
        have hCrL : C_r ≤ L05 n := by linarith only [hnCr, hLlo]
        have h1 : (m : ℝ) ≤ (2 : ℝ) ^ (10 * n) * (L05 n) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hCrL (by positivity : 0 ≤ (2 : ℝ) ^ (10 * n) * L05 n)
          linarith only [hm_le, this,
            show C_r * ((2 : ℝ) ^ (10 * n) * L05 n) = C_r * (2 : ℝ) ^ (10 * n) * L05 n by ring,
            show L05 n * ((2 : ℝ) ^ (10 * n) * L05 n) = (2 : ℝ) ^ (10 * n) * (L05 n) ^ 2 by ring]
        nlinarith only [h1, Nat.cast_nonneg (α := ℝ) m]
      nlinarith only [hsq, show (0 : ℝ) ≤ (m : ℝ) / ((2 : ℝ) ^ (5 * n) * L05 n) by positivity, Real.sqrt_nonneg (m : ℝ)]
    have heq : 3 * (m : ℝ) * (2 / ((2 : ℝ) ^ (5 * n) * L05 n)) = 6 * ((m : ℝ) / ((2 : ℝ) ^ (5 * n) * L05 n)) := by ring
    linarith only [hprod1, heq, hratio]
  have hdet2 : Real.sqrt Nx * (∑ s ∈ S_sq, wsq s * (2 * ((Real.log Nx - Real.log Nxm + 2 / T) / 1))) ≤
      Real.sqrt (m : ℝ) := by
    rw [← sum_mul]
    have hlog_hi : Real.log Nx - Real.log Nxm ≤ (m : ℝ) / (N05 n : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hNx_pos hNxm_pos)
      rw [Real.log_div hNx_pos.ne' hNxm_pos.ne', div_sub_one hNxm_pos.ne', hdiff] at h1
      exact h1.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg m) hNpos hNxm_lo)
    have h2T : 2 / T ≤ (m : ℝ) / (N05 n : ℝ) := by
      rw [hT_def]
      have heq : 2 / (8 * (N05 n : ℝ) / L05 n) = (L05 n / 4) / (N05 n : ℝ) := by field_simp [hNpos.ne', hLpos.ne']; ring
      rw [heq]; exact div_le_div_of_nonneg_right (by linarith only [hm_gt_L, hLpos]) hNpos.le
    have htriv_le : 2 * ((Real.log Nx - Real.log Nxm + 2 / T) / 1) ≤ 4 * (m : ℝ) / (N05 n : ℝ) := by
      rw [div_one]; linarith only [hlog_hi, h2T, show 4 * (m : ℝ) / (N05 n : ℝ) = 4 * ((m : ℝ) / (N05 n : ℝ)) by ring]
    have hwsq_sum : (∑ s ∈ S_sq, wsq s) ≤ 2 * (2 : ℝ) ^ (2 * n) := by
      have hpt_s : ∀ s ∈ S_sq, wsq s ≤ 1 / (2 : ℝ) ^ (5 * n) := by
        intro s hs
        rw [hSsq_def] at hs
        rcases mem_image.mp hs with ⟨ℓ, hℓ, rfl⟩
        have hℓ_ge : 2 ^ (5 * n) ≤ ℓ := le_trans hAℓ_ge (hLBand_def ℓ hℓ).le
        dsimp only [wsq]
        have hsq_rt : Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ) = (ℓ : ℝ) := by push_cast; exact Real.sqrt_sq (Nat.cast_nonneg ℓ)
        rw [hsq_rt]; exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hℓ_ge)
      calc
        _ ≤ ∑ _s ∈ S_sq, (1 : ℝ) / (2 : ℝ) ^ (5 * n) := sum_le_sum hpt_s
        _ = (S_sq.card : ℝ) * (1 / (2 : ℝ) ^ (5 * n)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (2 * (2 : ℝ) ^ (7 * n)) * (1 / (2 : ℝ) ^ (5 * n)) := mul_le_mul_of_nonneg_right hCard_Ssq (by positivity)
        _ = 2 * (2 : ℝ) ^ (2 * n) := by
            have hpow : (2 : ℝ) ^ (7 * n) = (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (5 * n) := by rw [← pow_add]; congr 1; omega
            rw [hpow]; field_simp [show (2 : ℝ) ^ (5 * n) ≠ 0 by positivity]
    have hsqrt_Nx : Real.sqrt Nx ≤ 2 * (2 : ℝ) ^ (10 * n) := by
      have hsq : (Real.sqrt Nx) ^ 2 ≤ (2 * (2 : ℝ) ^ (10 * n)) ^ 2 := by
        rw [Real.sq_sqrt hNx_pos.le, mul_pow, ← pow_mul, show 10 * n * 2 = 20 * n by omega]
        unfold N05 at hNx_hi; push_cast at hNx_hi; linarith only [hNx_hi, show (0 : ℝ) ≤ (2 : ℝ) ^ (20 * n) by positivity]
      nlinarith only [hsq, Real.sqrt_nonneg Nx, show (0 : ℝ) ≤ (2 : ℝ) ^ (10 * n) by positivity]
    have hprod := mul_le_mul hsqrt_Nx (mul_le_mul hwsq_sum htriv_le
      (by linarith only [Real.log_le_log hNxm_pos hNxm_le, show (0 : ℝ) < 2 / T by positivity]) (by positivity))
      (mul_nonneg (sum_nonneg fun _ _ => by dsimp only [wsq]; positivity)
        (by linarith only [Real.log_le_log hNxm_pos hNxm_le, show (0 : ℝ) < 2 / T by positivity])) (by positivity)
    have hsimp : (2 * (2 : ℝ) ^ (10 * n)) * ((2 * (2 : ℝ) ^ (2 * n)) * (4 * (m : ℝ) / (N05 n : ℝ))) =
        16 * (m : ℝ) / (2 : ℝ) ^ (8 * n) := by
      have hN_eq : (N05 n : ℝ) = (2 : ℝ) ^ (10 * n) * (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (8 * n) := by
        unfold N05; push_cast; rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hN_eq]; field_simp [show (2 : ℝ) ^ (10 * n) ≠ 0 by positivity, show (2 : ℝ) ^ (2 * n) ≠ 0 by positivity, show (2 : ℝ) ^ (8 * n) ≠ 0 by positivity]; ring
    rw [hsimp] at hprod
    have hle_rt : 16 * (m : ℝ) / (2 : ℝ) ^ (8 * n) ≤ Real.sqrt (m : ℝ) := by
      have h1 : 16 * (m : ℝ) ≤ (2 : ℝ) ^ (8 * n) * Real.sqrt (m : ℝ) := by
        have hm_le2 : (m : ℝ) ≤ (2 : ℝ) ^ (11 * n) := by
          have h2' := mul_le_mul_of_nonneg_right hCrL_le_2n (show (0 : ℝ) ≤ (2 : ℝ) ^ (10 * n) by positivity)
          rw [← pow_add, show n + 10 * n = 11 * n by omega] at h2'
          linarith only [hm_le, h2', show C_r * (2 : ℝ) ^ (10 * n) * L05 n = C_r * L05 n * (2 : ℝ) ^ (10 * n) by ring]
        have hrt_le : 16 * Real.sqrt (m : ℝ) ≤ (2 : ℝ) ^ (8 * n) := by
          have hsq : (16 * Real.sqrt (m : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ (8 * n)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), ← pow_mul, show 8 * n * 2 = 16 * n by omega]
            have h256 : (256 : ℝ) * (2 : ℝ) ^ (11 * n) ≤ (2 : ℝ) ^ (16 * n) := by
              have h28 : (256 : ℝ) ≤ (2 : ℝ) ^ (5 * n) := by
                have : 2 ^ 8 ≤ 2 ^ (5 * n) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
                have hR : (2 : ℝ) ^ 8 ≤ (2 : ℝ) ^ (5 * n) := by exact_mod_cast this
                linarith only [hR, show (256 : ℝ) = (2 : ℝ) ^ 8 by norm_num]
              have hm := mul_le_mul_of_nonneg_right h28 (show (0 : ℝ) ≤ (2 : ℝ) ^ (11 * n) by positivity)
              rwa [← pow_add, show 5 * n + 11 * n = 16 * n by omega] at hm
            linarith only [hm_le2, h256]
          nlinarith only [hsq, Real.sqrt_nonneg (m : ℝ), show (0 : ℝ) ≤ (2 : ℝ) ^ (8 * n) by positivity]
        have hmul := mul_le_mul_of_nonneg_right hrt_le (Real.sqrt_nonneg (m : ℝ))
        rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg m)] at hmul
        linarith only [hmul]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith only [h1])
    exact hprod.trans hle_rt
  have hspec_abs : -(Real.sqrt Nx * ∑ s ∈ S_sq, wsq s *
        (∫ u in (Real.log Nxm - 1 / T - Real.log (s : ℝ))..(Real.log Nx + 1 / T - Real.log (s : ℝ)), spectrum Z T u)) ≤
      Real.sqrt (2 * (N05 n : ℝ)) *
        |∑ s ∈ S_sq, wsq s *
          (∫ u in (Real.log Nxm - 1 / T - Real.log (s : ℝ))..(Real.log Nx + 1 / T - Real.log (s : ℝ)), spectrum Z T u)| := by
    have h1 : -(∑ s ∈ S_sq, wsq s * ∫ u in (Real.log Nxm - 1 / T - Real.log (s : ℝ))..(Real.log Nx + 1 / T - Real.log (s : ℝ)), spectrum Z T u) ≤
        |∑ s ∈ S_sq, wsq s * ∫ u in (Real.log Nxm - 1 / T - Real.log (s : ℝ))..(Real.log Nx + 1 / T - Real.log (s : ℝ)), spectrum Z T u| :=
      neg_le_abs _
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg Nx)
    have h3 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hNx_hi)
      (abs_nonneg (∑ s ∈ S_sq, wsq s * ∫ u in (Real.log Nxm - 1 / T - Real.log (s : ℝ))..(Real.log Nx + 1 / T - Real.log (s : ℝ)), spectrum Z T u))
    linarith only [h2, h3]
  linarith only [hsum_s, hdet1, hdet2, hspec_abs]

/-- Prime-power `L²` error for `semiSet`: for `⌈L05 n⌉₊ < m ≤ C_r * 2^(10*n) * L05 n`,
`∑ x ∈ Icc m (N05 n), (∑ p ∈ pBand n, #{q ∈ Ioc ⌊(N+x-m)/p⌋₊ ⌊(N+x)/p⌋₊ | IsPrimePow q ∧ ¬ q.Prime})^2 ≤ C_pp * m * N`. -/
private lemma semiSet_pp_E2_spec (Z : ZetaZeroEnumeration)
    {C_r C_spec T : ℝ} {n m B_sq : ℕ} {S_sq : Finset ℕ} {wsq : ℕ → ℝ}
    (hCspec_pos : 0 < C_spec)
    (hSpec_l2 : ∀ (N h B : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (C_w T ε : ℝ),
      4 ≤ N → 1 ≤ h → h ≤ N → 2 ≤ B → 0 ≤ C_w →
      (∀ s ∈ S, s ∈ Icc 2 B) →
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Nat.Coprime s₁ s₂) →
      (∀ s ∈ S, 0 ≤ w s ∧ w s ≤ C_w / Real.sqrt (s : ℝ)) →
      let H_cut := max ((N : ℝ) / (h : ℝ)) (4 * (B : ℝ))
      20 ≤ H_cut → H_cut ≤ T → T ≤ 8 * (N : ℝ) →
      |ε| ≤ (h : ℝ) / (4 * (N : ℝ)) → |ε| ≤ 1 / 2 →
      (∀ x ∈ Icc h N, Real.log ((N + x - h : ℕ) : ℝ) + ε ≤ Real.log ((N + x : ℕ) : ℝ) - ε) →
      (∑ x ∈ Icc h N,
        (∑ s ∈ S, w s *
          (∫ u in (Real.log ((N + x - h : ℕ) : ℝ) + ε - Real.log (s : ℝ))..
                  (Real.log ((N + x : ℕ) : ℝ) - ε - Real.log (s : ℝ)), spectrum Z T u)) ^ 2) ≤
      C_spec * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
        ((h : ℝ) ^ 2 / (N : ℝ) * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) * H_cut + (S.card : ℝ)) +
         (N : ℝ) / H_cut * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) + (S.card : ℝ) / H_cut) +
         T / (N : ℝ) * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) + (S.card : ℝ) / H_cut)))
    (hn100 : 100 ≤ n) (hCr : 1 ≤ C_r) (_hCr0 : 0 ≤ C_r)
    (hm1 : 1 ≤ m) (hmN : m ≤ N05 n) (hm_gt_L : L05 n < (m : ℝ))
    (hm_le : (m : ℝ) ≤ C_r * (2 : ℝ) ^ (10 * n) * L05 n)
    (hL3_small : 10 ^ 6 * C_r * (L05 n) ^ 3 ≤ (2 : ℝ) ^ n)
    (hCrL_le_2n : C_r * L05 n ≤ (2 : ℝ) ^ n) (h400L2 : 400 * (L05 n) ^ 2 ≤ (2 : ℝ) ^ n)
    (hBsq_le : (B_sq : ℝ) ≤ 2 * (2 : ℝ) ^ (14 * n)) (hBsq_ge : 2 ^ (13 * n) ≤ B_sq)
    (hT_def : T = 8 * (N05 n : ℝ) / L05 n) (hT20 : 20 ≤ T)
    (hSsq_sub : ∀ s ∈ S_sq, s ∈ Icc 2 B_sq)
    (hSsq_cop : ∀ s₁ ∈ S_sq, ∀ s₂ ∈ S_sq, s₁ ≠ s₂ → Nat.Coprime s₁ s₂)
    (hM_Ssq_simple : (∑ s ∈ S_sq, (1 : ℝ) / (s : ℝ)) ≤ 1 / (2 : ℝ) ^ (5 * n))
    (hCard_Ssq : (S_sq.card : ℝ) ≤ 2 * (2 : ℝ) ^ (7 * n))
    (hwsq_def : wsq = fun s : ℕ => (1 : ℝ) / Real.sqrt (s : ℝ)) :
    (∑ x ∈ Icc m (N05 n),
      (∑ s ∈ S_sq, wsq s *
        (∫ u in (Real.log ((N05 n + x - m : ℕ) : ℝ) + (-1 / T) - Real.log (s : ℝ))..
                (Real.log ((N05 n + x : ℕ) : ℝ) - (-1 / T) - Real.log (s : ℝ)), spectrum Z T u)) ^ 2) ≤
      (1 / 2 : ℝ) * C_spec * (m : ℝ) := by
  have hn10 : 10 ≤ n := by omega
  have hLpos := L05_pos hn10
  have hLlo := (L05_bounds hn10).1
  have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
  have hL100 : (1000 : ℝ) ≤ L05 n := by linarith only [hLlo, hnR]
  have hNpos : (0 : ℝ) < (N05 n : ℝ) := by exact_mod_cast N05_pos n
  have hTpos : 0 < T := by linarith only [hT20]
  have hw_sq_spec : ∀ s ∈ S_sq, 0 ≤ wsq s ∧ wsq s ≤ 1 / Real.sqrt (s : ℝ) := fun s _ => by
    rw [hwsq_def]; exact ⟨by positivity, le_rfl⟩
  set H_sq := max ((N05 n : ℝ) / (m : ℝ)) (4 * (B_sq : ℝ))
  have hN4 : 4 ≤ N05 n := by unfold N05; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ 20 * n)
  have hBsq2 : 2 ≤ B_sq := by have : 2 ≤ 2 ^ (13 * n) := Nat.le_self_pow (by omega) 2; omega
  have hH20 : 20 ≤ H_sq := by
    have h1 : (20 : ℝ) ≤ 4 * (B_sq : ℝ) := by
      have : 5 ≤ 2 ^ (13 * n) := by have : 2 ^ 3 ≤ 2 ^ (13 * n) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega); omega
      have hR : (5 : ℝ) ≤ (B_sq : ℝ) := by exact_mod_cast (le_trans this hBsq_ge)
      linarith only [hR]
    exact h1.trans (le_max_right _ _)
  have hHT : H_sq ≤ T := by
    apply max_le
    · rw [hT_def]
      have h1 : (N05 n : ℝ) / (m : ℝ) ≤ (N05 n : ℝ) / L05 n :=
        div_le_div_of_nonneg_left hNpos.le hLpos hm_gt_L.le
      linarith only [h1, div_nonneg hNpos.le hLpos.le,
        show 8 * (N05 n : ℝ) / L05 n = 8 * ((N05 n : ℝ) / L05 n) by ring]
    · rw [hT_def]; rw [le_div_iff₀ hLpos]
      have h1 : 4 * (B_sq : ℝ) * L05 n ≤ 8 * (2 : ℝ) ^ (14 * n) * L05 n := by
        have := mul_le_mul_of_nonneg_right hBsq_le hLpos.le; linarith only [this]
      have h2 : L05 n ≤ (2 : ℝ) ^ (6 * n) := by
        have hL1 : L05 n ≤ (2 : ℝ) ^ n := by
          have : L05 n ≤ C_r * L05 n := by nlinarith only [hCr, hLpos]
          linarith only [this, hCrL_le_2n]
        have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (6 * n) := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        linarith only [hL1, hpow]
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 8 * (2 : ℝ) ^ (14 * n) by positivity)
      have hpow : 8 * (2 : ℝ) ^ (14 * n) * (2 : ℝ) ^ (6 * n) = 8 * (N05 n : ℝ) := by
        unfold N05; push_cast; rw [mul_assoc, ← pow_add]; congr 2; omega
      linarith only [h1, h3, hpow]
  have hTN : T ≤ 8 * (N05 n : ℝ) := by
    rw [hT_def]
    have hL1 : 1 ≤ L05 n := by linarith only [hL100]
    exact div_le_self (by positivity) hL1
  have hεm : |-1 / T| ≤ (m : ℝ) / (4 * (N05 n : ℝ)) := by
    rw [neg_div, abs_neg, abs_of_pos (by positivity)]
    rw [hT_def]
    have heq : 1 / (8 * (N05 n : ℝ) / L05 n) = L05 n / (8 * (N05 n : ℝ)) := by field_simp [hNpos.ne', hLpos.ne']
    rw [heq]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hm_gt_L, hNpos, hLpos]
  have hεhalf : |-1 / T| ≤ 1 / 2 := by
    rw [neg_div, abs_neg, abs_of_pos (by positivity), div_le_div_iff₀ hTpos (by norm_num)]
    linarith only [hT20]
  have hαβ_all : ∀ x ∈ Icc m (N05 n),
      Real.log ((N05 n + x - m : ℕ) : ℝ) + (-1 / T) ≤ Real.log ((N05 n + x : ℕ) : ℝ) - (-1 / T) := by
    intro x hx
    have h1 : Real.log ((N05 n + x - m : ℕ) : ℝ) ≤ Real.log ((N05 n + x : ℕ) : ℝ) :=
      Real.log_le_log (by have := (mem_Icc.mp hx).1; exact_mod_cast (by omega : 0 < N05 n + x - m))
        (by have := (mem_Icc.mp hx).1; exact_mod_cast (by omega : N05 n + x - m ≤ N05 n + x))
    linarith only [h1, show (0 : ℝ) < 1 / T by positivity, show -1 / T = -(1 / T) by ring]
  have hsp := hSpec_l2 (N05 n) m B_sq S_sq wsq 1 T (-1 / T) hN4 hm1 hmN hBsq2 zero_le_one
    hSsq_sub hSsq_cop hw_sq_spec hH20 hHT hTN hεm hεhalf hαβ_all
  -- Bound the RHS of `hsp` (times `4 * N`) by `2 * C_spec * m * N`!
  have hlog4N_le : Real.log (4 * (N05 n : ℝ)) ≤ 2 * L05 n := by
    rw [Real.log_mul (by norm_num) hNpos.ne']
    have hlog4 : Real.log 4 ≤ L05 n := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
      linarith only [Real.log_two_lt_d9, hLlo, hnR]
    unfold L05 at hlog4 ⊢; linarith only [hlog4]
  have hHsq_le : H_sq ≤ (N05 n : ℝ) / (m : ℝ) + 8 * (2 : ℝ) ^ (14 * n) := by
    apply max_le
    · linarith only [show (0 : ℝ) ≤ 8 * (2 : ℝ) ^ (14 * n) by positivity]
    · linarith only [hBsq_le, show (0 : ℝ) ≤ (N05 n : ℝ) / (m : ℝ) by positivity]
  have hM_nn : 0 ≤ ∑ s ∈ S_sq, (1 : ℝ) / (s : ℝ) := sum_nonneg fun _ _ => by positivity
  have hHsq_pos : 0 < H_sq := by linarith only [hH20]
  have hterm1 : (m : ℝ) ^ 2 / (N05 n : ℝ) * ((∑ s ∈ S_sq, (1 : ℝ) / (s : ℝ)) * H_sq + (S_sq.card : ℝ)) ≤
      (1 / (100 * (L05 n) ^ 2)) * (m : ℝ) := by
    have hMH : (∑ s ∈ S_sq, (1 : ℝ) / (s : ℝ)) * H_sq ≤
        (1 / (2 : ℝ) ^ (5 * n)) * ((N05 n : ℝ) / (m : ℝ)) + 8 * (2 : ℝ) ^ (9 * n) := by
      have h1 := mul_le_mul hM_Ssq_simple hHsq_le hHsq_pos.le (by positivity)
      have heq : (1 / (2 : ℝ) ^ (5 * n)) * ((N05 n : ℝ) / (m : ℝ) + 8 * (2 : ℝ) ^ (14 * n)) =
          (1 / (2 : ℝ) ^ (5 * n)) * ((N05 n : ℝ) / (m : ℝ)) + 8 * (2 : ℝ) ^ (9 * n) := by
        have hpow : (2 : ℝ) ^ (14 * n) = (2 : ℝ) ^ (9 * n) * (2 : ℝ) ^ (5 * n) := by rw [← pow_add]; congr 1; omega
        rw [mul_add, hpow]; congr 1; field_simp [show (2 : ℝ) ^ (5 * n) ≠ 0 by positivity]
      linarith only [h1, heq]
    have hpart1 : (m : ℝ) ^ 2 / (N05 n : ℝ) * ((1 / (2 : ℝ) ^ (5 * n)) * ((N05 n : ℝ) / (m : ℝ))) =
        (1 / (2 : ℝ) ^ (5 * n)) * (m : ℝ) := by
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      field_simp [hNpos.ne', hmpos.ne', show (2 : ℝ) ^ (5 * n) ≠ 0 by positivity]
    have hpart2 : (m : ℝ) ^ 2 / (N05 n : ℝ) * (8 * (2 : ℝ) ^ (9 * n) + 2 * (2 : ℝ) ^ (7 * n)) ≤
        (10 * C_r * L05 n / (2 : ℝ) ^ n) * (m : ℝ) := by
      have hsum_2 : 8 * (2 : ℝ) ^ (9 * n) + 2 * (2 : ℝ) ^ (7 * n) ≤ 10 * (2 : ℝ) ^ (9 * n) := by
        have : (2 : ℝ) ^ (7 * n) ≤ (2 : ℝ) ^ (9 * n) := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        linarith only [this]
      have hm_N : (m : ℝ) / (N05 n : ℝ) ≤ C_r * L05 n / (2 : ℝ) ^ (10 * n) := by
        have h1 := div_le_div_of_nonneg_right hm_le hNpos.le
        have heq : C_r * (2 : ℝ) ^ (10 * n) * L05 n / (N05 n : ℝ) = C_r * L05 n / (2 : ℝ) ^ (10 * n) := by
          unfold N05; push_cast
          have hpow : (2 : ℝ) ^ (20 * n) = (2 : ℝ) ^ (10 * n) * (2 : ℝ) ^ (10 * n) := by rw [← pow_add]; congr 1; omega
          rw [hpow]; field_simp [show (2 : ℝ) ^ (10 * n) ≠ 0 by positivity]
        linarith only [h1, heq]
      have hrew : (m : ℝ) ^ 2 / (N05 n : ℝ) = (m : ℝ) * ((m : ℝ) / (N05 n : ℝ)) := by ring
      rw [hrew, mul_assoc]
      have h1 := mul_le_mul hm_N hsum_2 (by positivity) (by positivity)
      have heq : (C_r * L05 n / (2 : ℝ) ^ (10 * n)) * (10 * (2 : ℝ) ^ (9 * n)) =
          10 * C_r * L05 n / (2 : ℝ) ^ n := by
        have hpow : (2 : ℝ) ^ (10 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ (9 * n) := by rw [← pow_add]; congr 1; omega
        rw [hpow]; field_simp [show (2 : ℝ) ^ (9 * n) ≠ 0 by positivity, show (2 : ℝ) ^ n ≠ 0 by positivity]
      have h2 := mul_le_mul_of_nonneg_left (h1.trans_eq heq) (Nat.cast_nonneg (α := ℝ) m)
      linarith only [h2]
    have hsmall1 : 1 / (2 : ℝ) ^ (5 * n) + 10 * C_r * L05 n / (2 : ℝ) ^ n ≤ 1 / (100 * (L05 n) ^ 2) := by
      have h1 : 1 / (2 : ℝ) ^ (5 * n) ≤ 1 / (200 * (L05 n) ^ 2) := by
        apply one_div_le_one_div_of_le (by positivity)
        have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (5 * n) := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        linarith only [h400L2, hpow, sq_nonneg (L05 n)]
      have h2 : 10 * C_r * L05 n / (2 : ℝ) ^ n ≤ 1 / (200 * (L05 n) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [hL3_small, show 10 * C_r * L05 n * (200 * (L05 n) ^ 2) = 2000 * C_r * (L05 n) ^ 3 by ring,
          show (0 : ℝ) ≤ C_r * (L05 n) ^ 3 by positivity]
      linarith only [h1, h2, show 1 / (200 * (L05 n) ^ 2) + 1 / (200 * (L05 n) ^ 2) = 1 / (100 * (L05 n) ^ 2) by ring]
    have htot := mul_le_mul_of_nonneg_left (add_le_add hMH hCard_Ssq) (show 0 ≤ (m : ℝ) ^ 2 / (N05 n : ℝ) by positivity)
    rw [mul_add, mul_add] at htot
    have htot2 : (m : ℝ) ^ 2 / (N05 n : ℝ) * ((∑ s ∈ S_sq, (1 : ℝ) / (s : ℝ)) * H_sq + (S_sq.card : ℝ)) ≤
        (1 / (2 : ℝ) ^ (5 * n) + 10 * C_r * L05 n / (2 : ℝ) ^ n) * (m : ℝ) := by
      have heq_add : (m : ℝ) ^ 2 / (N05 n : ℝ) * (8 * (2 : ℝ) ^ (9 * n)) +
          (m : ℝ) ^ 2 / (N05 n : ℝ) * (2 * (2 : ℝ) ^ (7 * n)) =
          (m : ℝ) ^ 2 / (N05 n : ℝ) * (8 * (2 : ℝ) ^ (9 * n) + 2 * (2 : ℝ) ^ (7 * n)) := by ring
      have haddm : (1 / (2 : ℝ) ^ (5 * n) + 10 * C_r * L05 n / (2 : ℝ) ^ n) * (m : ℝ) =
          (1 / (2 : ℝ) ^ (5 * n)) * (m : ℝ) + (10 * C_r * L05 n / (2 : ℝ) ^ n) * (m : ℝ) := by ring
      linarith only [htot, hpart1, hpart2, heq_add, haddm]
    exact htot2.trans (mul_le_mul_of_nonneg_right hsmall1 (Nat.cast_nonneg m))
  have hMS_cardH : (∑ s ∈ S_sq, (1 : ℝ) / (s : ℝ)) + (S_sq.card : ℝ) / H_sq ≤ 2 / (2 : ℝ) ^ (5 * n) := by
    have hCH : (S_sq.card : ℝ) / H_sq ≤ 1 / (2 : ℝ) ^ (5 * n) := by
      have hH_ge : 4 * (2 : ℝ) ^ (13 * n) ≤ H_sq := by
        have : 4 * (2 : ℝ) ^ (13 * n) ≤ 4 * (B_sq : ℝ) := by
          have hR : (2 : ℝ) ^ (13 * n) ≤ (B_sq : ℝ) := by exact_mod_cast hBsq_ge
          linarith only [hR]
        exact this.trans (le_max_right _ _)
      have h1 := div_le_div₀ (by positivity) hCard_Ssq (by positivity) hH_ge
      have heq : 2 * (2 : ℝ) ^ (7 * n) / (4 * (2 : ℝ) ^ (13 * n)) = 1 / (2 * (2 : ℝ) ^ (6 * n)) := by
        have hpow : (2 : ℝ) ^ (13 * n) = (2 : ℝ) ^ (6 * n) * (2 : ℝ) ^ (7 * n) := by rw [← pow_add]; congr 1; omega
        rw [hpow]; field_simp [show (2 : ℝ) ^ (7 * n) ≠ 0 by positivity, show (2 : ℝ) ^ (6 * n) ≠ 0 by positivity]; ring
      rw [heq] at h1
      have h2 : 1 / (2 * (2 : ℝ) ^ (6 * n)) ≤ 1 / (2 : ℝ) ^ (5 * n) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (2 : ℝ) ^ (5 * n) ≤ (2 : ℝ) ^ (6 * n) := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        linarith only [this, show (0 : ℝ) ≤ (2 : ℝ) ^ (6 * n) by positivity]
      exact h1.trans h2
    linarith only [hM_Ssq_simple, hCH, show 1 / (2 : ℝ) ^ (5 * n) + 1 / (2 : ℝ) ^ (5 * n) = 2 / (2 : ℝ) ^ (5 * n) by ring]
  have hterm23 : ((N05 n : ℝ) / H_sq + T / (N05 n : ℝ)) *
      ((∑ s ∈ S_sq, (1 : ℝ) / (s : ℝ)) + (S_sq.card : ℝ) / H_sq) ≤
      (1 / (100 * (L05 n) ^ 2)) * (m : ℝ) := by
    have hNH : (N05 n : ℝ) / H_sq ≤ (m : ℝ) := by
      rw [div_le_iff₀ hHsq_pos]
      have h1 : (N05 n : ℝ) / (m : ℝ) ≤ H_sq := le_max_left _ _
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have h2 := mul_le_mul_of_nonneg_left h1 hmpos.le
      rwa [mul_div_cancel₀ _ hmpos.ne'] at h2
    have hTN_le : T / (N05 n : ℝ) ≤ (m : ℝ) := by
      rw [hT_def]
      have heq : 8 * (N05 n : ℝ) / L05 n / (N05 n : ℝ) = 8 / L05 n := by field_simp [hNpos.ne', hLpos.ne']
      rw [heq]
      have h8 : 8 / L05 n ≤ 1 := by
        rw [div_le_one hLpos]; linarith only [hL100]
      have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith only [h8, hm1R]
    have hsum_fac : (N05 n : ℝ) / H_sq + T / (N05 n : ℝ) ≤ 2 * (m : ℝ) := by linarith only [hNH, hTN_le]
    have hprod := mul_le_mul hsum_fac hMS_cardH (by positivity) (by positivity)
    have hsmall2 : 4 / (2 : ℝ) ^ (5 * n) ≤ 1 / (100 * (L05 n) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (5 * n) := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      linarith only [h400L2, hpow]
    exact hprod.trans (by
      rw [show 2 * (m : ℝ) * (2 / (2 : ℝ) ^ (5 * n)) = (4 / (2 : ℝ) ^ (5 * n)) * (m : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right hsmall2 (Nat.cast_nonneg m))
  have hsp_clean : (∑ x ∈ Icc m (N05 n),
      (∑ s ∈ S_sq, wsq s *
        (∫ u in (Real.log ((N05 n + x - m : ℕ) : ℝ) + (-1 / T) - Real.log (s : ℝ))..
                (Real.log ((N05 n + x : ℕ) : ℝ) - (-1 / T) - Real.log (s : ℝ)), spectrum Z T u)) ^ 2) ≤
      (1 / 2 : ℝ) * C_spec * (m : ℝ) := by
    have h1 : ((m : ℝ) ^ 2 / (N05 n : ℝ) * ((∑ s ∈ S_sq, (1 : ℝ) / (s : ℝ)) * H_sq + (S_sq.card : ℝ)) +
        (N05 n : ℝ) / H_sq * ((∑ s ∈ S_sq, (1 : ℝ) / (s : ℝ)) + (S_sq.card : ℝ) / H_sq) +
        T / (N05 n : ℝ) * ((∑ s ∈ S_sq, (1 : ℝ) / (s : ℝ)) + (S_sq.card : ℝ) / H_sq)) ≤
        (1 / (50 * (L05 n) ^ 2)) * (m : ℝ) := by
      have hrew : (N05 n : ℝ) / H_sq * ((∑ s ∈ S_sq, (1 : ℝ) / (s : ℝ)) + (S_sq.card : ℝ) / H_sq) +
          T / (N05 n : ℝ) * ((∑ s ∈ S_sq, (1 : ℝ) / (s : ℝ)) + (S_sq.card : ℝ) / H_sq) =
          ((N05 n : ℝ) / H_sq + T / (N05 n : ℝ)) * ((∑ s ∈ S_sq, (1 : ℝ) / (s : ℝ)) + (S_sq.card : ℝ) / H_sq) := by ring
      linarith only [hterm1, hterm23, hrew,
        show (1 / (100 * (L05 n) ^ 2)) * (m : ℝ) + (1 / (100 * (L05 n) ^ 2)) * (m : ℝ) = (1 / (50 * (L05 n) ^ 2)) * (m : ℝ) by ring]
    have hlogsq : (Real.log (4 * (N05 n : ℝ))) ^ 2 ≤ 4 * (L05 n) ^ 2 := by
      have hnn : 0 ≤ Real.log (4 * (N05 n : ℝ)) := Real.log_nonneg (by linarith only [show (1 : ℝ) ≤ (N05 n : ℝ) by exact_mod_cast N05_pos n])
      have hsq := pow_le_pow_left₀ hnn hlog4N_le 2
      linarith only [hsq, show (2 * L05 n) ^ 2 = 4 * (L05 n) ^ 2 by ring]
    have h2 := hsp.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have h3 := h2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlogsq (by positivity : 0 ≤ C_spec * (1 : ℝ) ^ 2))
      (by positivity : 0 ≤ 1 / (50 * (L05 n) ^ 2) * (m : ℝ)))
    have heq : C_spec * (1 : ℝ) ^ 2 * (4 * (L05 n) ^ 2) * (1 / (50 * (L05 n) ^ 2) * (m : ℝ)) =
        (2 / 25 : ℝ) * C_spec * (m : ℝ) := by field_simp [hLpos.ne']; ring
    rw [heq] at h3
    have hnn : 0 ≤ C_spec * (m : ℝ) := by positivity
    linarith only [h3, hnn]
  exact hsp_clean

theorem semiSet_pp_l2 (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis)
    (C_r : ℝ) (hCr : 1 ≤ C_r) :
    ∃ C_pp : ℝ, 0 < C_pp ∧ ∃ n_pp : ℕ, 20 ≤ n_pp ∧
    ∀ n : ℕ, n_pp ≤ n →
      ∀ m : ℕ, ⌈L05 n⌉₊ < m → (m : ℝ) ≤ C_r * (2 : ℝ) ^ (10 * n) * L05 n →
        (∑ x ∈ Icc m (N05 n),
          (∑ p ∈ pBand n,
            (((Ioc ⌊((N05 n + x - m : ℕ) : ℝ) / (p : ℝ)⌋₊
                   ⌊((N05 n + x : ℕ) : ℝ) / (p : ℝ)⌋₊).filter
              (fun q => IsPrimePow q ∧ ¬ q.Prime)).card : ℝ)) ^ 2) ≤
        C_pp * (m : ℝ) * (N05 n : ℝ) := by
  obtain ⟨C_spec, hCspec_pos, hSpec_l2⟩ := spectral_window_l2 Z hRH
  obtain ⟨_, _, hWbd⟩ := weight_bound Z hRH
  obtain ⟨n_M, hn_M, hMertens⟩ := pBand_mertens Z hRH
  -- Pick `n_pp` large enough that `10^6 * C_r * (20 * n)^3 ≤ 2^n` and `n_M ≤ n_pp`
  obtain ⟨n₁, hn₁⟩ := pow_unbounded_of_one_lt (10 ^ 6 * C_r) (by norm_num : (1 : ℝ) < 2)
  let n_pp : ℕ := max (max (max n_M 100) (2 * n₁ + 100)) (⌈C_r⌉₊ + 100)
  refine ⟨10 ^ 5 * C_spec + 10 ^ 5, by positivity, n_pp,
    le_trans (by norm_num) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), fun n hn m hm_gt hm_le => ?_⟩
  have hnM : n_M ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hn
  have hn100 : 100 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hn
  have hn1_2 : 2 * n₁ ≤ n := le_trans (by omega : 2 * n₁ ≤ 2 * n₁ + 100) (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hn)
  have hnCr : C_r ≤ (n : ℝ) := by
    have h1 : ⌈C_r⌉₊ ≤ n := le_trans (by omega : ⌈C_r⌉₊ ≤ ⌈C_r⌉₊ + 100) (le_trans (le_max_right _ _) hn)
    exact (Nat.le_ceil C_r).trans (by exact_mod_cast h1)
  have hn20 : 20 ≤ n := by omega
  have hn10 : 10 ≤ n := by omega
  have hLpos := L05_pos hn10
  have hLlo := (L05_bounds hn10).1
  have hLhi := (L05_bounds hn10).2
  have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
  have hL100 : (1000 : ℝ) ≤ L05 n := by linarith only [hLlo, hnR]
  have hL1_top : (1 : ℝ) ≤ L05 n := by linarith only [hL100]
  have hNpos : (0 : ℝ) < (N05 n : ℝ) := by exact_mod_cast N05_pos n
  obtain ⟨_, hSum_hi, _, _⟩ := hMertens n hnM
  obtain ⟨hP1_lo, hP1_hi, _, _, _⟩ := P1_bounds hn10
  obtain ⟨hP2_lo, hP2_half, hP2_hi, hP1_lt_P2, hP2_sq⟩ := P2_bounds hn20
  have hm_gt_L : L05 n < (m : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hm_gt)
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) < (m : ℝ) := lt_trans (by linarith only [hL100]) hm_gt_L
    exact_mod_cast this.le
  -- Useful asymptotic: `10^6 * C_r * (L05 n)^3 ≤ 2^n`
  have hL3_small : 10 ^ 6 * C_r * (L05 n) ^ 3 ≤ (2 : ℝ) ^ n := by
    have hCr_2 : 10 ^ 6 * C_r ≤ (2 : ℝ) ^ (n / 2) := by
      have : (2 : ℝ) ^ n₁ ≤ (2 : ℝ) ^ (n / 2) := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n₁ ≤ n / 2)
      linarith only [hn₁, this]
    have hL3_2 : (L05 n) ^ 3 ≤ (2 : ℝ) ^ (n - n / 2) := by
      have h1 : (L05 n) ^ 3 ≤ 8000 * (n : ℝ) ^ 3 := by
        have := pow_le_pow_left₀ hLpos.le hLhi 3; linarith only [this, show (20 * (n : ℝ)) ^ 3 = 8000 * (n : ℝ) ^ 3 by ring]
      have h2 : ∀ k : ℕ, 50 ≤ k → (8000 : ℝ) * (2 * (k : ℝ) + 1) ^ 3 ≤ (2 : ℝ) ^ k := by
        intro k hk; induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ r hr ih =>
          have hrR : (50 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          have hstep : 2 * ((r : ℝ) + 1) + 1 ≤ (6 / 5 : ℝ) * (2 * (r : ℝ) + 1) := by linarith only [hrR]
          have hcube := pow_le_pow_left₀ (by positivity) hstep 3
          have h125 : ((6 / 5 : ℝ) * (2 * (r : ℝ) + 1)) ^ 3 ≤ 2 * (2 * (r : ℝ) + 1) ^ 3 := by
            have heq : ((6 / 5 : ℝ) * (2 * (r : ℝ) + 1)) ^ 3 = (216 / 125 : ℝ) * (2 * (r : ℝ) + 1) ^ 3 := by ring
            rw [heq]; linarith only [show (0 : ℝ) ≤ (2 * (r : ℝ) + 1) ^ 3 by positivity]
          have hpow : (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := by rw [pow_succ]; ring
          push_cast; rw [hpow]; linarith only [ih, hcube, h125]
      have h3 := h2 (n - n / 2) (by omega)
      have hn_le : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ 2 * (n - n / 2) + 1)
      have hnc := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le 3
      linarith only [h1, h3, hnc]
    have hm := mul_le_mul hCr_2 hL3_2 (by positivity) (by positivity)
    rw [← pow_add, show n / 2 + (n - n / 2) = n by omega] at hm; exact hm
  have hCr0 : 0 ≤ C_r := by linarith only [hCr]
  have hCrL_le_2n : C_r * L05 n ≤ (2 : ℝ) ^ n := by
    have hL2 : (1 : ℝ) ≤ (L05 n) ^ 2 := one_le_pow₀ hL1_top
    have h1 : C_r * L05 n * 1 ≤ C_r * L05 n * (L05 n) ^ 2 :=
      mul_le_mul_of_nonneg_left hL2 (by positivity)
    have h2 : C_r * L05 n * (L05 n) ^ 2 = C_r * (L05 n) ^ 3 := by ring
    linarith only [hL3_small, h1, h2, show 0 ≤ C_r * (L05 n) ^ 3 by positivity]
  have h400L2 : 400 * (L05 n) ^ 2 ≤ (2 : ℝ) ^ n := by
    have h1 : 400 * (L05 n) ^ 2 * 1 ≤ 400 * (L05 n) ^ 2 * L05 n :=
      mul_le_mul_of_nonneg_left hL1_top (by positivity)
    have h2 : 400 * (L05 n) ^ 2 * L05 n = 400 * (L05 n) ^ 3 := by ring
    have h3 : 400 * (L05 n) ^ 3 ≤ 10 ^ 6 * C_r * (L05 n) ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith only [hCr]) (by positivity)
    linarith only [h1, h2, h3, hL3_small]
  have hmN : m ≤ N05 n := by
    have hmR : (m : ℝ) ≤ (N05 n : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_right hCrL_le_2n (show (0 : ℝ) ≤ (2 : ℝ) ^ (10 * n) by positivity)
      have hpow : (2 : ℝ) ^ n * (2 : ℝ) ^ (10 * n) ≤ (N05 n : ℝ) := by
        unfold N05; push_cast; rw [← pow_add]; exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      linarith only [hm_le, h2, hpow, show C_r * (2 : ℝ) ^ (10 * n) * L05 n = C_r * L05 n * (2 : ℝ) ^ (10 * n) by ring]
    exact_mod_cast hmR
  -- Split each non-prime prime power `q` into `IsSquare q` (`q = ℓ^2`) vs `¬ IsSquare q` (`q = ℓ^k, k ≥ 3`)
  let E2 : ℕ → ℝ := fun x =>
    ∑ p ∈ pBand n, (((Ioc ⌊((N05 n + x - m : ℕ) : ℝ) / (p : ℝ)⌋₊ ⌊((N05 n + x : ℕ) : ℝ) / (p : ℝ)⌋₊).filter
      (fun q => IsPrimePow q ∧ ¬ q.Prime ∧ ∃ ℓ : ℕ, ℓ.Prime ∧ q = ℓ ^ 2)).card : ℝ)
  let E3 : ℕ → ℝ := fun x =>
    ∑ p ∈ pBand n, (((Ioc ⌊((N05 n + x - m : ℕ) : ℝ) / (p : ℝ)⌋₊ ⌊((N05 n + x : ℕ) : ℝ) / (p : ℝ)⌋₊).filter
      (fun q => IsPrimePow q ∧ ¬ q.Prime ∧ ¬ ∃ ℓ : ℕ, ℓ.Prime ∧ q = ℓ ^ 2)).card : ℝ)
  have hsplit_E : ∀ x,
      (∑ p ∈ pBand n, (((Ioc ⌊((N05 n + x - m : ℕ) : ℝ) / (p : ℝ)⌋₊ ⌊((N05 n + x : ℕ) : ℝ) / (p : ℝ)⌋₊).filter
        (fun q => IsPrimePow q ∧ ¬ q.Prime)).card : ℝ)) = E2 x + E3 x := by
    intro x; dsimp only [E2, E3]; rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    have hnat : ((Ioc ⌊((N05 n + x - m : ℕ) : ℝ) / (p : ℝ)⌋₊ ⌊((N05 n + x : ℕ) : ℝ) / (p : ℝ)⌋₊).filter
        (fun q => IsPrimePow q ∧ ¬ q.Prime)).card =
        ((Ioc ⌊((N05 n + x - m : ℕ) : ℝ) / (p : ℝ)⌋₊ ⌊((N05 n + x : ℕ) : ℝ) / (p : ℝ)⌋₊).filter
          (fun q => IsPrimePow q ∧ ¬ q.Prime ∧ ∃ ℓ : ℕ, ℓ.Prime ∧ q = ℓ ^ 2)).card +
        ((Ioc ⌊((N05 n + x - m : ℕ) : ℝ) / (p : ℝ)⌋₊ ⌊((N05 n + x : ℕ) : ℝ) / (p : ℝ)⌋₊).filter
          (fun q => IsPrimePow q ∧ ¬ q.Prime ∧ ¬ ∃ ℓ : ℕ, ℓ.Prime ∧ q = ℓ ^ 2)).card := by
      rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => h2.2.2 h1.2.2)]
      congr 1; ext q; simp only [mem_union, mem_filter]
      by_cases h : ∃ ℓ : ℕ, ℓ.Prime ∧ q = ℓ ^ 2 <;> simp [h]
    exact_mod_cast hnat
  -- Part A: Bound `∑ x ∈ Icc m (N05 n), (E3 x)^2 ≤ 1200 * m * N` via `max * sum`
  have hE3_l2 : (∑ x ∈ Icc m (N05 n), (E3 x) ^ 2) ≤ 1200 * (m : ℝ) * (N05 n : ℝ) :=
    semiSet_pp_E3_l2 hn100 hCr hnCr hSum_hi hm_gt hm_le hmN
  -- Part B: Bound `∑ x ∈ Icc m (N05 n), (E2 x)^2` via `integrated_explicit_upper` + `spectral_window_l2` on `S_sq`!
  have hE2_l2 : (∑ x ∈ Icc m (N05 n), (E2 x) ^ 2) ≤ (2 * C_spec + 100) * (m : ℝ) * (N05 n : ℝ) := by
    let A_ℓ : ℕ := ⌊Real.sqrt ((N05 n : ℝ) / (P2 n : ℝ))⌋₊
    let B_ℓ : ℕ := ⌊Real.sqrt (2 * (N05 n : ℝ) / (P1 n : ℝ))⌋₊
    let LBand : Finset ℕ := (Ioc A_ℓ B_ℓ).filter Nat.Prime
    let S_sq : Finset ℕ := LBand.image (fun ℓ => ℓ ^ 2)
    let B_sq : ℕ := ⌊2 * (N05 n : ℝ) / (P1 n : ℝ)⌋₊
    have hAℓ_ge : 2 ^ (5 * n) ≤ A_ℓ := by
      refine (Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr ?_
      have hsq : ((2 ^ (5 * n) : ℕ) : ℝ) ^ 2 ≤ (N05 n : ℝ) / (P2 n : ℝ) := by
        push_cast; rw [← pow_mul, show 5 * n * 2 = 10 * n by omega]
        rw [le_div_iff₀ (by exact_mod_cast (by have := (P2_bounds hn20).1; omega : 0 < P2 n))]
        have hL1 : (1 : ℝ) ≤ (L05 n) ^ 3 := one_le_pow₀ (by linarith only [hL100])
        have hP2_le : (P2 n : ℝ) ≤ (2 : ℝ) ^ (10 * n) := hP2_hi.trans (div_le_self (by positivity) hL1)
        have hpow : (2 : ℝ) ^ (10 * n) * (2 : ℝ) ^ (10 * n) = (N05 n : ℝ) := by
          unfold N05; push_cast; rw [← pow_add]; congr 1; omega
        exact (mul_le_mul_of_nonneg_left hP2_le (by positivity)).trans_eq hpow
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at h
    have hAℓ_ge_L : (1 / 2 : ℝ) * (2 : ℝ) ^ (5 * n) * L05 n ≤ (A_ℓ : ℝ) := by
      -- Even cleaner without rpow: `(A_ℓ : ℝ) ≥ (1 / 2) * (2 : ℝ) ^ (5 * n) * L05 n` (since `L^2 ≤ L^3`!)
      -- Actually let's prove `(1 / 2 : ℝ) * (2 : ℝ) ^ (5 * n) * L05 n ≤ (A_ℓ : ℝ)` — no `rpow` at all!
      -- Check: `((1/2) * 2^(5*n) * L)^2 = (1/4) * 2^(10*n) * L^2 ≤ 2^(10*n) * L^3 ≤ N / P2`,
      -- and `(3 * m / ((1/2) * 2^(5*n) * L))^2 = 36 * m^2 / (2^(10*n) * L^2) = 36 * m * (m / (2^(10*n) * L^2))`
      -- Wait: `m / (2^(10*n) * L^2) ≤ C_r / L ≤ 1` (since `C_r ≤ n < 10*n ≤ L`!)!
      -- YES!! `(1/2) * 2^(5*n) * L05 n` is 100 percent sufficient AND uses ZERO fractional powers!!
      have hsq : ((2 : ℝ) ^ (5 * n) * L05 n) ^ 2 ≤ (N05 n : ℝ) / (P2 n : ℝ) := by
        rw [mul_pow, ← pow_mul, show 5 * n * 2 = 10 * n by omega]
        rw [le_div_iff₀ (by exact_mod_cast (by have := (P2_bounds hn20).1; omega : 0 < P2 n))]
        have hP2_mul := mul_le_mul_of_nonneg_left hP2_hi (by positivity : 0 ≤ (2 : ℝ) ^ (10 * n) * (L05 n) ^ 2)
        have heq : (2 : ℝ) ^ (10 * n) * (L05 n) ^ 2 * ((2 : ℝ) ^ (10 * n) / (L05 n) ^ 3) = (N05 n : ℝ) / L05 n := by
          unfold N05; push_cast; field_simp [hLpos.ne']
          rw [← pow_mul, show 10 * n * 2 = 20 * n by omega]
        have hL1 : (1 : ℝ) ≤ L05 n := by linarith only [hL100]
        exact hP2_mul.trans (by rw [heq]; exact div_le_self hNpos.le hL1)
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity)] at hrt
      have hlt := Nat.lt_floor_add_one (Real.sqrt ((N05 n : ℝ) / (P2 n : ℝ)))
      have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ (5 * n) * L05 n := by
        have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (5 * n) := by exact_mod_cast Nat.le_self_pow (by omega) 2
        have hL1 : (1 : ℝ) ≤ L05 n := by linarith only [hL100]
        nlinarith only [h1, hL1]
      dsimp only [A_ℓ]; linarith only [hrt, hlt, h2ge]
    have hBℓ_le : (B_ℓ : ℝ) ≤ 2 * (2 : ℝ) ^ (7 * n) := by
      have hfl := Nat.floor_le (Real.sqrt_nonneg (2 * (N05 n : ℝ) / (P1 n : ℝ)))
      have hsq : (Real.sqrt (2 * (N05 n : ℝ) / (P1 n : ℝ))) ^ 2 ≤ (2 * (2 : ℝ) ^ (7 * n)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), mul_pow, ← pow_mul, show 7 * n * 2 = 14 * n by omega]
        have hP1R : (2 : ℝ) ^ (6 * n) ≤ (P1 n : ℝ) := by exact_mod_cast hP1_lo
        have hdiv : 2 * (N05 n : ℝ) / (P1 n : ℝ) ≤ 2 * (N05 n : ℝ) / (2 : ℝ) ^ (6 * n) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hP1R
        have heq : 2 * (N05 n : ℝ) / (2 : ℝ) ^ (6 * n) = 2 * (2 : ℝ) ^ (14 * n) := by
          unfold N05; push_cast
          have hpow : (2 : ℝ) ^ (20 * n) = (2 : ℝ) ^ (14 * n) * (2 : ℝ) ^ (6 * n) := by rw [← pow_add]; congr 1; omega
          rw [hpow]; field_simp [show (2 : ℝ) ^ (6 * n) ≠ 0 by positivity]
        linarith only [hdiv, heq, show (0 : ℝ) ≤ (2 : ℝ) ^ (14 * n) by positivity]
      have h1 : Real.sqrt (2 * (N05 n : ℝ) / (P1 n : ℝ)) ≤ 2 * (2 : ℝ) ^ (7 * n) := by
        nlinarith only [hsq, Real.sqrt_nonneg (2 * (N05 n : ℝ) / (P1 n : ℝ)), show (0 : ℝ) ≤ (2 : ℝ) ^ (7 * n) by positivity]
      exact hfl.trans h1
    have hBsq_le : (B_sq : ℝ) ≤ 2 * (2 : ℝ) ^ (14 * n) := by
      have hfl := Nat.floor_le (by positivity : 0 ≤ 2 * (N05 n : ℝ) / (P1 n : ℝ))
      have hP1R : (2 : ℝ) ^ (6 * n) ≤ (P1 n : ℝ) := by exact_mod_cast hP1_lo
      have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * (N05 n : ℝ)) (by positivity) hP1R
      have heq : 2 * (N05 n : ℝ) / (2 : ℝ) ^ (6 * n) = 2 * (2 : ℝ) ^ (14 * n) := by
        unfold N05; push_cast
        have hpow : (2 : ℝ) ^ (20 * n) = (2 : ℝ) ^ (14 * n) * (2 : ℝ) ^ (6 * n) := by rw [← pow_add]; congr 1; omega
        rw [hpow]; field_simp [show (2 : ℝ) ^ (6 * n) ≠ 0 by positivity]
      linarith only [hfl, hdiv, heq]
    have hBsq_ge : 2 ^ (13 * n) ≤ B_sq := by
      refine (Nat.le_floor_iff (by positivity)).mpr ?_
      have hP1R : (P1 n : ℝ) ≤ (2 : ℝ) ^ (7 * n) := by exact_mod_cast hP1_hi
      have hP1pos : (0 : ℝ) < (P1 n : ℝ) := by
        have h2p : 0 < 2 ^ (6 * n) := by positivity
        exact_mod_cast (by omega : 0 < P1 n)
      have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * (N05 n : ℝ)) hP1pos hP1R
      have heq : 2 * (N05 n : ℝ) / (2 : ℝ) ^ (7 * n) = 2 * (2 : ℝ) ^ (13 * n) := by
        unfold N05; push_cast
        have hpow : (2 : ℝ) ^ (20 * n) = (2 : ℝ) ^ (13 * n) * (2 : ℝ) ^ (7 * n) := by rw [← pow_add]; congr 1; omega
        rw [hpow]; field_simp [show (2 : ℝ) ^ (7 * n) ≠ 0 by positivity]
      push_cast; linarith only [hdiv, heq, show (0 : ℝ) ≤ (2 : ℝ) ^ (13 * n) by positivity]
    -- Show `E2 x ≤ ∑ s ∈ S_sq, ((Ioc ⌊(N+x-m)/s⌋₊ ⌊(N+x)/s⌋₊).filter Nat.Prime).card`
    have hE2_swap : ∀ x ∈ Icc m (N05 n), E2 x ≤
        ∑ s ∈ S_sq, (((Ioc ⌊((N05 n + x - m : ℕ) : ℝ) / (s : ℝ)⌋₊
                           ⌊((N05 n + x : ℕ) : ℝ) / (s : ℝ)⌋₊).filter Nat.Prime).card : ℝ) := by
      intro x hx
      have hx1 : m ≤ x := (mem_Icc.mp hx).1
      have hx2 : x ≤ N05 n := (mem_Icc.mp hx).2
      have hnat : (∑ p ∈ pBand n, ((Ioc ⌊((N05 n + x - m : ℕ) : ℝ) / (p : ℝ)⌋₊ ⌊((N05 n + x : ℕ) : ℝ) / (p : ℝ)⌋₊).filter
          (fun q => IsPrimePow q ∧ ¬ q.Prime ∧ ∃ ℓ : ℕ, ℓ.Prime ∧ q = ℓ ^ 2)).card) ≤
          ∑ s ∈ S_sq, ((Ioc ⌊((N05 n + x - m : ℕ) : ℝ) / (s : ℝ)⌋₊ ⌊((N05 n + x : ℕ) : ℝ) / (s : ℝ)⌋₊).filter Nat.Prime).card := by
        rw [← card_sigma, ← card_sigma]
        refine card_le_card_of_injOn (fun z => ⟨z.2, z.1⟩) ?_ ?_
        · rintro ⟨p, q⟩ hz
          simp only [mem_coe, mem_sigma, mem_filter, mem_Ioc] at hz ⊢
          obtain ⟨hp_band, ⟨hq_gt, hq_le⟩, _, _, ℓ, hℓ, rfl⟩ := hz
          have hp_pr : p.Prime := (mem_filter.mp hp_band).2
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
          have hp_gt : P1 n < p := (mem_Ioc.mp (mem_filter.mp hp_band).1).1
          have hp_le : p ≤ P2 n := (mem_Ioc.mp (mem_filter.mp hp_band).1).2
          have ha := (Nat.floor_lt (by positivity)).mp hq_gt
          have hb := (Nat.le_floor_iff (by positivity)).mp hq_le
          rw [div_lt_iff₀ hp_pos] at ha; rw [le_div_iff₀ hp_pos] at hb
          have hℓsq_pos : (0 : ℝ) < ((ℓ ^ 2 : ℕ) : ℝ) := by exact_mod_cast (pow_pos hℓ.pos 2)
          -- Show `ℓ ∈ LBand`
          have hℓ_mem : ℓ ∈ LBand := by
            simp only [LBand, mem_filter, mem_Ioc]
            refine ⟨⟨?_, ?_⟩, hℓ⟩
            · refine (Nat.floor_lt (Real.sqrt_nonneg _)).mpr ?_
              have hN_le : (N05 n : ℝ) ≤ ((N05 n + x - m : ℕ) : ℝ) := by exact_mod_cast (by omega : N05 n ≤ N05 n + x - m)
              have hP2_pos : (0 : ℝ) < (P2 n : ℝ) := by exact_mod_cast (by have := (P2_bounds hn20).1; omega : 0 < P2 n)
              have hsq : (N05 n : ℝ) / (P2 n : ℝ) < ((ℓ : ℝ)) ^ 2 := by
                have h1 : (N05 n : ℝ) / (P2 n : ℝ) ≤ ((N05 n + x - m : ℕ) : ℝ) / (p : ℝ) :=
                  div_le_div₀ (by positivity) hN_le hp_pos (by exact_mod_cast hp_le)
                have h2 : ((N05 n + x - m : ℕ) : ℝ) / (p : ℝ) < ((ℓ : ℝ)) ^ 2 := by
                  rw [div_lt_iff₀ hp_pos]; rw [Nat.cast_pow] at ha; linarith only [ha]
                exact lt_of_le_of_lt h1 h2
              have h := Real.sqrt_lt_sqrt (by positivity) hsq
              rwa [Real.sqrt_sq (Nat.cast_nonneg ℓ)] at h
            · refine (Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr ?_
              have h2N : ((N05 n + x : ℕ) : ℝ) ≤ 2 * (N05 n : ℝ) := by
                calc ((N05 n + x : ℕ) : ℝ) ≤ ((2 * N05 n : ℕ) : ℝ) := by exact_mod_cast (by omega : N05 n + x ≤ 2 * N05 n)
                  _ = 2 * (N05 n : ℝ) := by push_cast; rfl
              have hP1_pos : (0 : ℝ) < (P1 n : ℝ) := by
                have h2p : 0 < 2 ^ (6 * n) := by positivity
                exact_mod_cast (by omega : 0 < P1 n)
              have hsq : ((ℓ : ℝ)) ^ 2 ≤ 2 * (N05 n : ℝ) / (P1 n : ℝ) := by
                have h1 : ((ℓ : ℝ)) ^ 2 ≤ ((N05 n + x : ℕ) : ℝ) / (p : ℝ) := by
                  rw [le_div_iff₀ hp_pos]; rw [Nat.cast_pow] at hb; linarith only [hb]
                exact h1.trans (div_le_div₀ (by positivity) h2N hP1_pos (by exact_mod_cast hp_gt.le))
              have h := Real.sqrt_le_sqrt hsq
              rwa [Real.sqrt_sq (Nat.cast_nonneg ℓ)] at h
          refine ⟨mem_image.mpr ⟨ℓ, hℓ_mem, rfl⟩, ⟨?_, ?_⟩, hp_pr⟩
          · refine (Nat.floor_lt (by positivity)).mpr ?_
            rw [div_lt_iff₀ hℓsq_pos]; linarith only [ha]
          · refine (Nat.le_floor_iff (by positivity)).mpr ?_
            rw [le_div_iff₀ hℓsq_pos]; linarith only [hb]
        · rintro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ heq
          injection heq with hq hp
          exact Sigma.ext hp (heq_of_eq hq)
      dsimp only [E2]; rw [← Nat.cast_sum, ← Nat.cast_sum]; exact_mod_cast hnat
    -- Set `T := 8 * N / L`, apply `integrated_explicit_upper` to each `s ∈ S_sq`
    set T := 8 * (N05 n : ℝ) / L05 n
    have hT20 : 20 ≤ T := by
      dsimp only [T]; rw [le_div_iff₀ hLpos]
      have h1 : 20 * L05 n ≤ 20 * (2 : ℝ) ^ n := by
        have hL1 : L05 n ≤ (2 : ℝ) ^ n := by
          have : L05 n ≤ C_r * L05 n := by nlinarith only [hCr, hLpos]
          linarith only [this, hCrL_le_2n]
        linarith only [hL1]
      have h2 : (2 : ℝ) ^ (n + 5) ≤ (N05 n : ℝ) := by
        unfold N05; push_cast; exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n + 5 ≤ 20 * n)
      have h3 : 20 * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 5) := by rw [pow_add]; norm_num; linarith only [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
      linarith only [h1, h2, h3, hNpos]
    have hTpos : 0 < T := by linarith only [hT20]
    have hW := (hWbd T hT20).1
    -- `S_sq` properties for `spectral_window_l2`
    have hSsq_sub : ∀ s ∈ S_sq, s ∈ Icc 2 B_sq := by
      intro s hs
      rcases mem_image.mp hs with ⟨ℓ, hℓ, rfl⟩
      have hℓ_pr : ℓ.Prime := (mem_filter.mp hℓ).2
      have hℓ_le : ℓ ≤ B_ℓ := (mem_Ioc.mp (mem_filter.mp hℓ).1).2
      have h2 : 2 ≤ ℓ ^ 2 := by have := hℓ_pr.two_le; nlinarith only [this]
      have hB : ℓ ^ 2 ≤ B_sq := by
        refine (Nat.le_floor_iff (by positivity)).mpr ?_
        have hfl : (ℓ : ℝ) ≤ Real.sqrt (2 * (N05 n : ℝ) / (P1 n : ℝ)) :=
          (Nat.le_floor_iff (Real.sqrt_nonneg _)).mp hℓ_le
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg ℓ) hfl 2
        rw [Real.sq_sqrt (by positivity)] at hsq; push_cast; exact hsq
      exact mem_Icc.mpr ⟨h2, hB⟩
    have hSsq_cop : ∀ s₁ ∈ S_sq, ∀ s₂ ∈ S_sq, s₁ ≠ s₂ → Nat.Coprime s₁ s₂ := by
      intro s₁ h1 s₂ h2 hne
      rcases mem_image.mp h1 with ⟨ℓ₁, hℓ₁, rfl⟩
      rcases mem_image.mp h2 with ⟨ℓ₂, hℓ₂, rfl⟩
      have hℓne : ℓ₁ ≠ ℓ₂ := fun h => hne (by rw [h])
      have hcop := (Nat.coprime_primes (mem_filter.mp hℓ₁).2 (mem_filter.mp hℓ₂).2).mpr hℓne
      exact (hcop.pow_left 2).pow_right 2
    have hM_Ssq : (∑ s ∈ S_sq, (1 : ℝ) / (s : ℝ)) ≤ 2 / ((2 : ℝ) ^ (5 * n) * L05 n) := by
      have hinj : (∑ s ∈ S_sq, (1 : ℝ) / (s : ℝ)) = ∑ ℓ ∈ LBand, (1 : ℝ) / ((ℓ : ℝ) ^ 2) := by
        dsimp only [S_sq]; rw [sum_image fun a _ b _ h => by nlinarith only [h, Nat.zero_le a, Nat.zero_le b]]
        refine sum_congr rfl fun ℓ _ => by push_cast; rfl
      rw [hinj]
      have hsub : LBand ⊆ Ioc A_ℓ B_ℓ := filter_subset _ _
      have h1 := (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        (sum_inv_sq_Ioc_le (by have : 1 ≤ 2 ^ (5 * n) := Nat.one_le_pow _ _ (by decide); omega))
      have h2 := one_div_le_one_div_of_le (by positivity : 0 < (1 / 2 : ℝ) * (2 : ℝ) ^ (5 * n) * L05 n) hAℓ_ge_L
      exact h1.trans (h2.trans_eq (by field_simp [hLpos.ne', show (2 : ℝ) ^ (5 * n) ≠ 0 by positivity]))
    have hM_Ssq_simple : (∑ s ∈ S_sq, (1 : ℝ) / (s : ℝ)) ≤ (1 : ℝ) / (2 : ℝ) ^ (5 * n) := by
      have hL2 : (2 : ℝ) ≤ L05 n := by linarith only [hL100]
      refine hM_Ssq.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hL2, show (0 : ℝ) ≤ (2 : ℝ) ^ (5 * n) by positivity]
    have hCard_Ssq : (S_sq.card : ℝ) ≤ 2 * (2 : ℝ) ^ (7 * n) := by
      have h1 : S_sq.card ≤ LBand.card := card_image_le
      have h2 : LBand.card ≤ B_ℓ :=
        (card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Ioc]; omega)
      exact (by exact_mod_cast (h1.trans h2) : (S_sq.card : ℝ) ≤ (B_ℓ : ℝ)).trans hBℓ_le
    -- Per-`x` upper bound via `integrated_explicit_upper` on each `s ∈ S_sq`
    let wsq : ℕ → ℝ := fun s => (1 : ℝ) / Real.sqrt (s : ℝ)
    have hE2_pt : ∀ x ∈ Icc m (N05 n), E2 x ≤
        7 * Real.sqrt (m : ℝ) + Real.sqrt (2 * (N05 n : ℝ)) *
          |∑ s ∈ S_sq, wsq s *
            (∫ u in (Real.log ((N05 n + x - m : ℕ) : ℝ) - 1 / T - Real.log (s : ℝ))..
                    (Real.log ((N05 n + x : ℕ) : ℝ) + 1 / T - Real.log (s : ℝ)), spectrum Z T u)| := fun x hx =>
      semiSet_pp_E2_pt Z hRH hn100 hCr hnCr hm1 hm_gt_L hm_le hCrL_le_2n hx rfl hT20 hW
        hAℓ_ge hBsq_le rfl (fun ℓ hℓ => (mem_Ioc.mp (mem_filter.mp hℓ).1).1) hSsq_sub hM_Ssq hCard_Ssq (hE2_swap x hx)
    -- Now square `hE2_pt` and apply `spectral_window_l2` to `S_sq`!
    have hE2_sq_sum : (∑ x ∈ Icc m (N05 n), (E2 x) ^ 2) ≤
        98 * (m : ℝ) * (N05 n : ℝ) +
        4 * (N05 n : ℝ) * (∑ x ∈ Icc m (N05 n),
          (∑ s ∈ S_sq, wsq s *
            (∫ u in (Real.log ((N05 n + x - m : ℕ) : ℝ) + (-1 / T) - Real.log (s : ℝ))..
                    (Real.log ((N05 n + x : ℕ) : ℝ) - (-1 / T) - Real.log (s : ℝ)), spectrum Z T u)) ^ 2) := by
      have hpt_sq : ∀ x ∈ Icc m (N05 n), (E2 x) ^ 2 ≤
          98 * (m : ℝ) + 4 * (N05 n : ℝ) *
            (∑ s ∈ S_sq, wsq s *
              (∫ u in (Real.log ((N05 n + x - m : ℕ) : ℝ) + (-1 / T) - Real.log (s : ℝ))..
                      (Real.log ((N05 n + x : ℕ) : ℝ) - (-1 / T) - Real.log (s : ℝ)), spectrum Z T u)) ^ 2 := by
        intro x hx
        have h1 := hE2_pt x hx
        have hE2_nn : 0 ≤ E2 x := sum_nonneg fun _ _ => Nat.cast_nonneg _
        have hsq := pow_le_pow_left₀ hE2_nn h1 2
        set A := 7 * Real.sqrt (m : ℝ)
        set B := Real.sqrt (2 * (N05 n : ℝ)) *
            |∑ s ∈ S_sq, wsq s *
              (∫ u in (Real.log ((N05 n + x - m : ℕ) : ℝ) - 1 / T - Real.log (s : ℝ))..
                      (Real.log ((N05 n + x : ℕ) : ℝ) + 1 / T - Real.log (s : ℝ)), spectrum Z T u)|
        have hab : (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by nlinarith only [sq_nonneg (A - B)]
        have hA2 : 2 * A ^ 2 = 98 * (m : ℝ) := by dsimp only [A]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; ring
        have hB2 : 2 * B ^ 2 = 4 * (N05 n : ℝ) *
            (∑ s ∈ S_sq, wsq s *
              (∫ u in (Real.log ((N05 n + x - m : ℕ) : ℝ) + (-1 / T) - Real.log (s : ℝ))..
                      (Real.log ((N05 n + x : ℕ) : ℝ) - (-1 / T) - Real.log (s : ℝ)), spectrum Z T u)) ^ 2 := by
          dsimp only [B]
          rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
          have hsub : ∀ s : ℕ, Real.log ((N05 n + x - m : ℕ) : ℝ) - 1 / T - Real.log (s : ℝ) =
              Real.log ((N05 n + x - m : ℕ) : ℝ) + (-1 / T) - Real.log (s : ℝ) := fun _ => by ring
          have hadd : ∀ s : ℕ, Real.log ((N05 n + x : ℕ) : ℝ) + 1 / T - Real.log (s : ℝ) =
              Real.log ((N05 n + x : ℕ) : ℝ) - (-1 / T) - Real.log (s : ℝ) := fun _ => by ring
          simp_rw [hsub, hadd]; ring
        linarith only [hsq, hab, hA2, hB2]
      have hcardN : ((Icc m (N05 n)).card : ℝ) ≤ (N05 n : ℝ) := by
        exact_mod_cast (by rw [Nat.card_Icc]; omega : (Icc m (N05 n)).card ≤ N05 n)
      calc
        _ ≤ ∑ x ∈ Icc m (N05 n), (98 * (m : ℝ) + 4 * (N05 n : ℝ) *
              (∑ s ∈ S_sq, wsq s *
                (∫ u in (Real.log ((N05 n + x - m : ℕ) : ℝ) + (-1 / T) - Real.log (s : ℝ))..
                        (Real.log ((N05 n + x : ℕ) : ℝ) - (-1 / T) - Real.log (s : ℝ)), spectrum Z T u)) ^ 2) :=
            sum_le_sum hpt_sq
        _ = ((Icc m (N05 n)).card : ℝ) * (98 * (m : ℝ)) + 4 * (N05 n : ℝ) *
              ∑ x ∈ Icc m (N05 n), (∑ s ∈ S_sq, wsq s *
                (∫ u in (Real.log ((N05 n + x - m : ℕ) : ℝ) + (-1 / T) - Real.log (s : ℝ))..
                        (Real.log ((N05 n + x : ℕ) : ℝ) - (-1 / T) - Real.log (s : ℝ)), spectrum Z T u)) ^ 2 := by
            rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
        _ ≤ 98 * (m : ℝ) * (N05 n : ℝ) + _ := by
            have := mul_le_mul_of_nonneg_right hcardN (by positivity : 0 ≤ 98 * (m : ℝ))
            linarith only [this]
    -- Apply `hSpec_l2` to `S_sq` at `ε = -1 / T`, `C_w = 1`!
    have hsp_clean : (∑ x ∈ Icc m (N05 n),
        (∑ s ∈ S_sq, wsq s *
          (∫ u in (Real.log ((N05 n + x - m : ℕ) : ℝ) + (-1 / T) - Real.log (s : ℝ))..
                  (Real.log ((N05 n + x : ℕ) : ℝ) - (-1 / T) - Real.log (s : ℝ)), spectrum Z T u)) ^ 2) ≤
        (1 / 2 : ℝ) * C_spec * (m : ℝ) :=
      semiSet_pp_E2_spec Z hCspec_pos hSpec_l2 hn100 hCr hCr0 hm1 hmN hm_gt_L hm_le
        hL3_small hCrL_le_2n h400L2 hBsq_le hBsq_ge rfl hT20 hSsq_sub hSsq_cop
        hM_Ssq_simple hCard_Ssq rfl
    have hfinal := hE2_sq_sum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsp_clean (show (0 : ℝ) ≤ 4 * (N05 n : ℝ) by positivity)))
    have hnn : 0 ≤ (m : ℝ) * (N05 n : ℝ) := by positivity
    linarith only [hfinal, hnn, hCspec_pos, show 4 * (N05 n : ℝ) * ((1 / 2 : ℝ) * C_spec * (m : ℝ)) = 2 * C_spec * (m : ℝ) * (N05 n : ℝ) by ring]
  -- Combine `hE2_l2` and `hE3_l2`
  have hsq_comb : ∀ x ∈ Icc m (N05 n),
      (∑ p ∈ pBand n, (((Ioc ⌊((N05 n + x - m : ℕ) : ℝ) / (p : ℝ)⌋₊ ⌊((N05 n + x : ℕ) : ℝ) / (p : ℝ)⌋₊).filter
        (fun q => IsPrimePow q ∧ ¬ q.Prime)).card : ℝ)) ^ 2 ≤ 2 * (E2 x) ^ 2 + 2 * (E3 x) ^ 2 := by
    intro x _; rw [hsplit_E x]; nlinarith only [sq_nonneg (E2 x - E3 x)]
  calc
    _ ≤ ∑ x ∈ Icc m (N05 n), (2 * (E2 x) ^ 2 + 2 * (E3 x) ^ 2) := sum_le_sum hsq_comb
    _ = 2 * (∑ x ∈ Icc m (N05 n), (E2 x) ^ 2) + 2 * (∑ x ∈ Icc m (N05 n), (E3 x) ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 2 * ((2 * C_spec + 100) * (m : ℝ) * (N05 n : ℝ)) + 2 * (1200 * (m : ℝ) * (N05 n : ℝ)) := add_le_add (mul_le_mul_of_nonneg_left hE2_l2 (by norm_num)) (mul_le_mul_of_nonneg_left hE3_l2 (by norm_num))
    _ ≤ (10 ^ 5 * C_spec + 10 ^ 5) * (m : ℝ) * (N05 n : ℝ) := by
        have hnn : 0 ≤ (m : ℝ) * (N05 n : ℝ) := by positivity
        nlinarith only [hnn, hCspec_pos]

end X05Semi
