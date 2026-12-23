import Conjectures.TriangleLogSaving.Fb05.Terminal
import Conjectures.TriangleLogSaving.Fb05.Fourth

noncomputable section
namespace Band
open Finset Filter
open scoped Classical
open Real (log)

private abbrev Row := Fin 4 × ℕ
private def rows (n : ℕ) : Finset Row := univ ×ˢ Icc 1 (Nat.sqrt n)
private def support (n : ℕ) (i : Row) : Finset ℕ :=
  if i.1 = 0 then R n else if i.1 = 1 then H n else AP n i.2
private def modulus (i : Row) : ℕ := if i.1 = 0 ∨ i.1 = 1 then 1 else i.2
private def signVal (i : Row) (x : ℕ) : ℝ := if i.1 = 3 then lam x else 1
private def row (n : ℕ) (i : Row) (x : ℕ) : ℝ :=
  if x ∈ support n i then (modulus i : ℝ) * signVal i x else 0

private theorem support_sub (n : ℕ) (i : Row) : support n i ⊆ AP n (modulus i) := by
  unfold support modulus
  split_ifs with h₀ h₁ h₂ <;> simp_all [AP, R, H]
  exact (filter_subset _ _).trans (filter_subset _ _)

private theorem support_pool (n : ℕ) (i : Row) : support n i ⊆ pool n :=
  (support_sub n i).trans (filter_subset _ _)

private theorem modulus_bounds {n : ℕ} {i : Row} (hi : i ∈ rows n) :
    1 ≤ modulus i ∧ modulus i ≤ Nat.sqrt n := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_product.mp hi).2
  unfold modulus
  split
  · exact ⟨le_rfl, h₁.trans h₂⟩
  exact ⟨h₁,h₂⟩

private theorem ap_card_mul (n d : ℕ) (hd : 1 ≤ d) : (AP n d).card * d ≤ n := by
  have hcard : (AP n d).card ≤ (Icc 1 (n/d)).card := by
    apply card_le_card_of_injOn (fun x => x/d)
    · intro x hx
      obtain ⟨hx, hdx⟩ := mem_filter.mp hx
      obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp (mem_filter.mp hx).1
      exact mem_Icc.mpr ⟨(Nat.one_le_div_iff hd).mpr (Nat.le_of_dvd (by omega) hdx),
        Nat.div_le_div_right (by omega)⟩
    · intro x hx y hy hxy
      exact (Nat.div_mul_cancel (mem_filter.mp hx).2).symm.trans
        ((congrArg (· * d) hxy).trans (Nat.div_mul_cancel (mem_filter.mp hy).2))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  exact (Nat.mul_le_mul_right d hcard).trans (Nat.div_mul_le_self n d)

private theorem row_energy {n : ℕ} {i : Row} (hi : i ∈ rows n) :
    (∑ x ∈ pool n, (row n i x)^2)^2 ≤ (n:ℝ)^3 := by
  have hs : ∀ x, (signVal i x)^2 = 1 := by
    intro x
    unfold signVal
    split
    · exact lam_sq _
    exact one_pow _
  have hsum : (∑ x ∈ pool n, (row n i x)^2) =
      ((support n i).card:ℝ) * (modulus i:ℝ)^2 := by
    simp only [row, ite_pow, mul_pow, hs, mul_one, zero_pow (by decide : 2 ≠ 0),
      ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (support_pool n i),
      sum_const, nsmul_eq_mul]
  have hmod := modulus_bounds hi
  have hcard : (support n i).card * modulus i ≤ n :=
    (Nat.mul_le_mul_right _ (card_le_card (support_sub n i))).trans
      (ap_card_mul _ _ hmod.1)
  have hw : ((support n i).card:ℝ) * (modulus i:ℝ) ≤ n := by exact_mod_cast hcard
  have hm : (modulus i:ℝ)^2 ≤ n := by
    exact_mod_cast (show (modulus i)^2 ≤ n by rw [sq]; exact Nat.le_sqrt.mp hmod.2)
  rw [hsum]
  calc
    _ = (((support n i).card:ℝ) * modulus i)^2 * (modulus i:ℝ)^2 := by ring
    _ ≤ (n:ℝ)^2 * n := by gcongr
    _ = _ := by ring

private theorem total_energy (n : ℕ) :
    (16:ℝ) * ∑ i ∈ rows n, (∑ x ∈ pool n, (row n i x)^2)^2 ≤
      64 * √(n:ℝ) * (n:ℝ)^3 := by
  have hc : (rows n).card = 4 * Nat.sqrt n := by simp [rows, Nat.card_Icc]
  have hs : (Nat.sqrt n:ℝ) ≤ √(n:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.sqrt_le n
  calc
    _ ≤ 16 * ∑ _i ∈ rows n, (n:ℝ)^3 := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ hi => row_energy hi) (by norm_num)
    _ = 64 * (Nat.sqrt n:ℝ) * (n:ℝ)^3 := by
      rw [sum_const, nsmul_eq_mul, hc, Nat.cast_mul, Nat.cast_ofNat]
      ring
    _ ≤ _ := by gcongr

private theorem row_weighted (n : ℕ) (i : Row) (V : Finset ℕ) (w : ℕ → ℝ) :
    (∑ x ∈ V, w x * row n i x) =
      (modulus i:ℝ) * ∑ x ∈ V ∩ support n i, w x * signVal i x := by
  simp only [row, mul_ite, mul_zero, ← sum_filter, filter_mem_eq_inter, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private theorem row_dev (n : ℕ) (i : Row) (S : Finset ℕ) :
    |(∑ x ∈ S, row n i x) - ∑ x ∈ pool n, prob n x * row n i x| =
      (modulus i:ℝ) * |(∑ x ∈ S ∩ support n i, signVal i x) -
        ∑ x ∈ support n i, prob n x * signVal i x| := by
  have h := row_weighted n i S (fun _ => 1)
  simp only [one_mul] at h
  rw [h, row_weighted, inter_eq_right.mpr (support_pool n i),
    ← mul_sub, abs_mul, Nat.abs_cast]

private def SmallFourth (n : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ pool n ∧ ∀ i ∈ rows n,
    |(∑ x ∈ S, row n i x) - ∑ x ∈ pool n, prob n x * row n i x|^4 ≤
      64 * √(n:ℝ) * (n:ℝ)^3

private theorem choose_one (n : ℕ) :
    ∃ S : Finset ℕ, (∀ x ∈ pool n, 0 ≤ prob n x ∧ prob n x ≤ 1) → SmallFourth n S := by
  by_cases hp : ∀ x ∈ pool n, 0 ≤ prob n x ∧ prob n x ≤ 1
  · obtain ⟨S,hS,hs⟩ := round_fourth (rows n) (pool n) (prob n) hp (row n)
    exact ⟨S, fun _ => ⟨hS, fun i hi => (hs i hi).trans (total_energy n)⟩⟩
  exact ⟨∅, fun h => (hp h).elim⟩

private theorem small_fourth_eventually (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, 64 * √(n:ℝ) * (n:ℝ)^3 ≤ ((n:ℝ)/(log n)^k)^4 := by
  have hs := (isLittleO_log_rpow_rpow_atTop ((k * (4 * 2):ℕ):ℝ)
    (by norm_num : (0:ℝ) < 1)).def (by norm_num : (0:ℝ) < 1/4096)
  filter_upwards [eventually_gt_atTop 1, tendsto_natCast_atTop_atTop.eventually hs] with n hn h
  have hl : 0 < log n := Real.log_pos (by exact_mod_cast hn)
  have hm : 64 * ((log n)^k)^4 ≤ √(n:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [Real.rpow_one, Real.rpow_natCast, Real.norm_of_nonneg (Nat.cast_nonneg n),
      Real.norm_of_nonneg (by positivity)] at h
    rw [mul_pow, ← pow_mul, ← pow_mul]
    linarith
  rw [div_pow, le_div_iff₀ (by positivity)]
  calc
    _ = (64 * ((log n)^k)^4) * √(n:ℝ) * (n:ℝ)^3 := by ring
    _ ≤ √(n:ℝ) * √(n:ℝ) * (n:ℝ)^3 := by gcongr
    _ = _ := by rw [Real.mul_self_sqrt (by positivity)]; ring

private theorem row_slack {n k : ℕ} {S : Finset ℕ} (hs : SmallFourth n S)
    (hl : 0 < log n)
    (hb : 64 * √(n:ℝ) * (n:ℝ)^3 ≤ ((n:ℝ)/(log n)^k)^4)
    (i : Row) (hi : i ∈ rows n) :
    |(∑ x ∈ S ∩ support n i, signVal i x) - ∑ x ∈ support n i, prob n x * signVal i x| ≤
      slack n (modulus i) k := by
  have hmod : 0 < (modulus i:ℝ) := by exact_mod_cast (show 0 < modulus i from (modulus_bounds hi).1)
  have hdev := le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    ((hs.2 i hi).trans hb)
  rw [row_dev] at hdev
  rwa [slack, mul_comm (modulus i:ℝ), ← div_div, le_div_iff₀' hmod]

private theorem sample_inter {n : ℕ} {S : Finset ℕ} (hS : S ⊆ pool n) (d : ℕ) :
    S ∩ AP n d = sample S d := by
  ext x
  simp only [mem_inter, AP, sample, mem_filter]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hS h.1, h.2⟩⟩

private theorem row_mem {n d : ℕ} (j : Fin 4) (hd : 1 ≤ d) (hdn : d^2 ≤ n) :
    (j,d) ∈ rows n := by
  exact mem_product.mpr ⟨mem_univ _, mem_Icc.mpr ⟨hd, Nat.le_sqrt.mpr (by rwa [← sq])⟩⟩

private theorem rounded_of_fourth {n k : ℕ} {S : Finset ℕ} (hs : SmallFourth n S)
    (hn : 1 < n)
    (hb : 64 * √(n:ℝ) * (n:ℝ)^3 ≤ ((n:ℝ)/(log n)^k)^4) : rounded n k S := by
  have hl : 0 < log n := Real.log_pos (by exact_mod_cast hn)
  have he := row_slack hs hl hb
  have h₁ : 1^2 ≤ n := by simpa using hn.le
  refine ⟨hs.1, ?_, ?_, ?_⟩
  · simpa [modulus, support, signVal, amount] using he _ (row_mem 0 le_rfl h₁)
  · simpa [modulus, support, signVal, amount] using he _ (row_mem 1 le_rfl h₁)
  intro d hd hdn
  constructor
  · simpa [modulus, support, signVal, sample_inter hs.1] using he _ (row_mem 2 hd hdn)
  · simpa [modulus, support, signVal, sample_inter hs.1] using he _ (row_mem 3 hd hdn)

theorem choose_sets (h : Bounded) : Rounded := by
  choose U hU using choose_one
  refine ⟨U, fun k => ?_⟩
  filter_upwards [h, eventually_gt_atTop 1, small_fourth_eventually k] with n hp hn hb
  exact rounded_of_fourth (hU n hp) hn hb

end Band
end
