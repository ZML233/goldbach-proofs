import Conjectures.Erdos.P334.MassProduct
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Marks

/- The initial prime sum and the bound on the number of excluded primes use
   KcTargetThm26BilinearV2.Minor.Red.Common and Minor.Red.Marks respectively.
   The endpoint convention puts each prime in at most one band. -/
noncomputable section
open Finset
open scoped Classical

namespace PD334

private def massBand (N : ℕ) (x : ℝ) : Finset ℕ :=
  ((Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ))).filter
    fun p => ¬ p ∣ N

private lemma massBand_spec {N p : ℕ} {x : ℝ} (hx : 0 < x) (hp : p ∈ massBand N x) :
    p.Prime ∧ ¬ p ∣ N ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 4 * x := by
  obtain ⟨h, hN⟩ := mem_filter.mp hp
  obtain ⟨hI, hpr, hgt⟩ := mem_filter.mp h
  exact ⟨hpr, hN, hgt, (Nat.cast_le.mpr (mem_Icc.mp hI).2).trans
    (Nat.floor_le (by positivity))⟩

private lemma massBand_lower {N : ℕ} {x : ℝ} (hN : 1 < N)
    (hx : (10 : ℝ) ^ 16 ≤ x) (hxN : 4 * x ≤ (N : ℝ))
    (hsize : 16 * (Real.log (N : ℝ)) ^ 2 ≤ x) :
    1 / (8 * Real.log (N : ℝ)) ≤ mass (massBand N x) := by
  let F := (Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ))
  let B := F.filter (fun p => p ∣ N)
  have hx1 : 1 < x := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 10 ^ 16) hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have h4 : 0 < Real.log (4 * x) := Real.log_pos (by linarith)
  have hfull : 1 / (4 * Real.log (N : ℝ)) ≤ mass F := by
    refine le_trans ?_ (KcThm26.MinRed.sum_inv_primes_quad_ge hx)
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hxN) (by norm_num))
  have hsub : B ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨hF, hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hF).2.1, hd, by omega⟩
  have hcard : (B.card : ℝ) ≤ 2 * Real.log (N : ℝ) :=
    (Nat.cast_le.mpr (card_le_card hsub)).trans
      (KcThm26.MinRed.primeFactors_card_le_two_log (by omega))
  have hbad : mass B ≤ 1 / (8 * Real.log (N : ℝ)) := by
    calc
      mass B ≤ ∑ _p ∈ B, 1 / x := by
        refine sum_le_sum fun p hp => one_div_le_one_div_of_le hx0 ?_
        exact (mem_filter.mp (mem_filter.mp hp).1).2.2.le
      _ = (B.card : ℝ) * (1 / x) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * Real.log (N : ℝ)) * (1 / x) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ _ := by
        rw [mul_one_div, div_le_div_iff₀ hx0 (by positivity)]
        linarith only [hsize]
  have hsplit : mass B + mass (massBand N x) = mass F :=
    Finset.sum_filter_add_sum_filter_not F (fun p => p ∣ N) (fun p => 1 / (p : ℝ))
  have hratio : 1 / (4 * Real.log (N : ℝ)) = 2 * (1 / (8 * Real.log (N : ℝ))) := by
    field_simp
    ring
  linarith only [hbad, hfull, hsplit, hratio]

private lemma massBand_step {T : ℝ} (hT : 0 < T) {i j : ℕ} (hij : i < j) :
    4 * ((4 : ℝ) ^ i * T) ≤ (4 : ℝ) ^ j * T := by
  rw [← mul_assoc, ← pow_succ']
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hij) hT.le

private lemma massBand_disjoint {N : ℕ} {T : ℝ} (hT : 0 < T) {k : ℕ}
    (i j : Fin k) (hij : i ≠ j) :
    Disjoint (massBand N ((4 : ℝ) ^ i.val * T)) (massBand N ((4 : ℝ) ^ j.val * T)) := by
  rw [disjoint_left]
  intro p hi hj
  have h1 := massBand_spec (by positivity) hi
  have h2 := massBand_spec (by positivity) hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (not_lt_of_ge (h1.2.2.2.trans (massBand_step hT (show i.val < j.val from h))))
      h2.2.2.1
  · exact (not_lt_of_ge (h2.2.2.2.trans (massBand_step hT (show j.val < i.val from h))))
      h1.2.2.1

/-- Finite form. The upper endpoint Y is rounded only after comparing each prime. -/
theorem pool_mass_lower_of_bands {N k : ℕ} {T upper Y : ℝ}
    (hN : 1 < N) (hk : 0 < k) (hbig : (10 : ℝ) ^ 16 ≤ T)
    (hsize : 16 * (Real.log (N : ℝ)) ^ 2 ≤ T)
    (hTop : (4 : ℝ) ^ k * T ≤ (N : ℝ)) (hY : (4 : ℝ) ^ k * T ≤ Y)
    (hlo : (N : ℝ) ≤ T ^ k * T) (hhi : ((4 : ℝ) ^ k * T) ^ k ≤ upper)
    (hu : upper ≤ (N : ℝ)) :
    ((8 * Real.log (N : ℝ)) ^ k)⁻¹ ≤ mass (pool N ⌊Y⌋₊ T upper) := by
  let P : Fin k → Finset ℕ := fun i => massBand N ((4 : ℝ) ^ i.val * T)
  have hT : 0 < T := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 16) hbig
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hlow (i : Fin k) : T ≤ (4 : ℝ) ^ i.val * T :=
    le_mul_of_one_le_left hT.le (one_le_pow₀ (by norm_num))
  have hspec (i : Fin k) (p : ℕ) (hp : p ∈ P i) :
      p.Prime ∧ ¬ p ∣ N ∧ T < (p : ℝ) ∧ (p : ℝ) ≤ (4 : ℝ) ^ k * T := by
    have hi := massBand_spec (hT.trans_le (hlow i)) hp
    exact ⟨hi.1, hi.2.1, (hlow i).trans_lt hi.2.2.1,
      hi.2.2.2.trans (massBand_step hT i.isLt)⟩
  have each (i : Fin k) : 1 / (8 * Real.log (N : ℝ)) ≤ mass (P i) :=
    massBand_lower hN (hbig.trans (hlow i)) ((massBand_step hT i.isLt).trans hTop)
      (hsize.trans (hlow i))
  have cover (f : Fin k → ℕ) (hf : ∀ i, f i ∈ P i) : (∏ i, f i) ∈ pool N ⌊Y⌋₊ T upper := by
    have hf' := fun i => hspec i _ (hf i)
    have hd : 0 < ∏ i, f i := Finset.prod_pos (fun i _ => (hf' i).1.pos)
    have hlt : T ^ k < ((∏ i, f i : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      have he : (Finset.univ : Finset (Fin k)).Nonempty :=
        ⟨⟨0, hk⟩, mem_univ _⟩
      calc
        _ = ∏ _i : Fin k, T := by rw [prod_const, card_univ, Fintype.card_fin]
        _ < _ := Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => hT)
          (fun i _ => (hf' i).2.2.1) he
    have hle : ((∏ i, f i : ℕ) : ℝ) ≤ upper := by
      rw [Nat.cast_prod]
      calc
        _ ≤ ∏ _i : Fin k, (4 : ℝ) ^ k * T := Finset.prod_le_prod₀
          (fun _ _ => by positivity) (fun i _ => (hf' i).2.2.2)
        _ = ((4 : ℝ) ^ k * T) ^ k := by rw [prod_const, card_univ, Fintype.card_fin]
        _ ≤ _ := hhi
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hd, Nat.cast_le.mp (hle.trans hu)⟩,
      hlo.trans_lt (mul_lt_mul_of_pos_right hlt hT), hle, ?_, ?_⟩
    · exact Nat.coprime_prod_left_iff.mpr fun i _ =>
        (hf' i).1.coprime_iff_not_dvd.mpr (hf' i).2.1
    · intro p hp hpd
      obtain ⟨i, _, hi⟩ := KcThm26.MinRed.prime_dvd_finset_prod hp hpd
      rw [(Nat.prime_dvd_prime_iff_eq hp (hf' i).1).mp hi]
      exact ⟨(hf' i).2.2.1, Nat.le_floor ((hf' i).2.2.2.trans hY)⟩
  calc
    _ = ∏ _i : Fin k, 1 / (8 * Real.log (N : ℝ)) := by
      rw [prod_const, card_univ, Fintype.card_fin, one_div, inv_pow]
    _ ≤ ∏ i, mass (P i) := Finset.prod_le_prod₀ (fun _ _ => by positivity)
      (fun i _ => each i)
    _ ≤ _ := prod_mass_le_mass P _ (fun i p hp => (hspec i p hp).1)
      (massBand_disjoint hT) cover

end PD334
