import Mathlib
import Conjectures.BenGreen.U4Cubic.MiddleDefs

namespace Conjectures.BenGreen.U4Cubic.MiddleFreeze

open scoped Classical
open Finset
open Conjectures.BenGreen.U4Cubic.Middle
open Conjectures.BenGreen.U4Transfer
open Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge

noncomputable section

variable {p n : ℕ} [Fact p.Prime]

/-- Equation (60). Count all witnessing pairs, then fix one pair across rows. -/
private lemma freeze_rows {a : ℝ} {J : ℕ} {G : Finset (V p n)}
    (hG : (p : ℝ) ^ (-(4 * a)) * (p : ℝ) ^ n ≤ G.card)
    (hJ : (J : ℝ) ≤ (p : ℝ) ^ a)
    (good : V p n → (Fin 5 → V p n) × (Fin 5 → Fin J) → Prop)
    (many : ∀ h ∈ G, (p : ℝ) ^ (-a) * ((p : ℝ) ^ n) ^ 5 ≤
      ((univ.filter (fun z => ∃ i, good h (z, i))).card : ℝ)) :
    ∃ w, (p : ℝ) ^ (-(10 * a)) * (p : ℝ) ^ n ≤
      ((G.filter (fun h => good h w)).card : ℝ) := by
  let W := (Fin 5 → V p n) × (Fin 5 → Fin J)
  let N := (p : ℝ) ^ n
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hN : 0 < N := pow_pos hp _
  have total : (G.card : ℝ) * ((p : ℝ) ^ (-a) * N ^ 5) ≤
      ∑ w : W, ((G.filter (fun h => good h w)).card : ℝ) := by
    calc
      _ = ∑ _h ∈ G, (p : ℝ) ^ (-a) * N ^ 5 := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ h ∈ G, ((univ.filter (good h)).card : ℝ) := by
        refine sum_le_sum fun h hh => (many h hh).trans (Nat.cast_le.mpr ?_)
        refine le_trans (card_le_card ?_) (card_image_le (f := Prod.fst))
        intro z hz
        obtain ⟨i, hi⟩ := (mem_filter.mp hz).2
        exact mem_image.mpr ⟨(z, i), mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩
      _ = _ := by
        simp_rw [card_filter, Nat.cast_sum]
        exact sum_comm
  have hpos : 0 < (G.card : ℝ) := lt_of_lt_of_le (by positivity) hG
  have hne := nonempty_of_sum_ne_zero (lt_of_lt_of_le (by positivity) total).ne'
  have hcard : (Fintype.card W : ℝ) = N ^ 5 * (J : ℝ) ^ 5 := by
    simp [W, V, N, ZMod.card]
  have hbudget : (∑ _w : W, (p : ℝ) ^ (-(10 * a)) * N) ≤
      (G.card : ℝ) * ((p : ℝ) ^ (-a) * N ^ 5) := by
    rw [sum_const, nsmul_eq_mul, card_univ, hcard]
    calc
      _ ≤ N ^ 5 * ((p : ℝ) ^ a) ^ 5 * ((p : ℝ) ^ (-(10 * a)) * N) := by
        gcongr
      _ = ((p : ℝ) ^ (-(4 * a)) * N) * ((p : ℝ) ^ (-a) * N ^ 5) := by
        have he : ((p : ℝ) ^ a) ^ 5 * (p : ℝ) ^ (-(10 * a)) =
            (p : ℝ) ^ (-(4 * a)) * (p : ℝ) ^ (-a) := by
          rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp, ← Real.rpow_add hp]
          congr 1
          push_cast
          ring
        linear_combination N ^ 6 * he
      _ ≤ _ := mul_le_mul_of_nonneg_right hG (by positivity)
  obtain ⟨w, _, hw⟩ := exists_le_of_sum_le hne (hbudget.trans total)
  exact ⟨w, hw⟩

/-- Equation (61). Retain the contribution of the qualifying rows. -/
private lemma mean_bound {a R : ℝ} (ha : 1 ≤ a)
    (g : V p n → ℝ) (hg : ∀ h, 0 ≤ g h) (D : Finset (V p n))
    (hD : (p : ℝ) ^ (-(10 * a)) * (p : ℝ) ^ n ≤ D.card)
    (hgood : ∀ h ∈ D, (p : ℝ) ^ (-(R + 2 * a)) ≤ g h) :
    (p : ℝ) ^ (-(R + 20 * a ^ 2)) ≤ (∑ h, g h) / (p : ℝ) ^ n := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  refine (le_div_iff₀ (pow_pos hp n)).mpr ?_
  calc
    _ ≤ (p : ℝ) ^ (-(R + 12 * a)) * (p : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hp1
        (by nlinarith)) (by positivity)
    _ = ((p : ℝ) ^ (-(10 * a)) * (p : ℝ) ^ n) * (p : ℝ) ^ (-(R + 2 * a)) := by
      rw [mul_right_comm, ← Real.rpow_add hp, show -(10 * a) + -(R + 2 * a) =
        -(R + 12 * a) by ring]
    _ ≤ (D.card : ℝ) * (p : ℝ) ^ (-(R + 2 * a)) :=
      mul_le_mul_of_nonneg_right hD (by positivity)
    _ = ∑ _h ∈ D, (p : ℝ) ^ (-(R + 2 * a)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ h ∈ D, g h := sum_le_sum hgood
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun h _ _ => hg h)

/-- Freeze the mode and reindex the Fourier average by the half-step in (62). -/
theorem freeze : Freeze := by
  intro p _ hp n f a R S T G ha hs hG M
  let energy (b : V p n) (L : Mat p n) (h : V p n) :=
    ‖fourierCoeff (quadMod (centeredDeriv f h) (S + T h)) (b + L h)‖ ^ 2
  obtain ⟨⟨z, i⟩, hw⟩ := freeze_rows hG M.count
    (fun h w => (p : ℝ) ^ (-(R + 2 * a)) ≤ energy (M.b w.1 w.2) (M.L w.1 w.2) h)
    M.many
  let b := M.b z i
  let L := M.L z i
  have havg := mean_bound (R := R) ha (energy b L) (fun h => sq_nonneg _) _ hw
    (fun _ hh => (mem_filter.mp hh).2)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  let e := LinearEquiv.smulOfNeZero (ZMod p) (V p n) (2 : ZMod p)⁻¹ (inv_ne_zero h2)
  refine ⟨S, T.comp e.toLinearMap, b, L.comp e.toLinearMap, fun h => hs (e h), ?_⟩
  rw [← Equiv.sum_comp e.toEquiv (energy b L)] at havg
  simp_rw [← fourierCoeff_quadMod_eq_u4IntCoeff]
  exact havg

end

end Conjectures.BenGreen.U4Cubic.MiddleFreeze
