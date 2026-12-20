import Mathlib
import Conjectures.BenGreen.U4Indexed.Defs

namespace Conjectures.BenGreen.U4Indexed

open scoped Classical Pointwise
open Finset
open Conjectures.BenGreen.U4Cubic.Middle
open Conjectures.BenGreen.U4Transfer
open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.Steps1to3Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Reflect
open Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge

noncomputable section

variable {p n : ℕ} [Fact p.Prime]

private def raisePacket {f : V p n → ℂ} {d a w : ℝ}
    (P : Packet f d a) (haw : a ≤ w) :
    Packet f d w := by
  have hp : 1 ≤ (p : ℝ) :=
    by exact_mod_cast (Fact.out : p.Prime).one_le
  exact { P with
    count := P.count.trans
      (Real.rpow_le_rpow_of_exponent_le hp haw)
    edges := le_trans (by gcongr) P.edges
    hit := fun h hh =>
      le_trans (by gcongr) (P.hit h hh) }

private theorem widenFive {f : V p n → ℂ} {δ w : ℝ}
    (hp : 5 ≤ p)
    (hf : ∀ x, ‖f x‖ ≤ 1)
    (hd : 0 < δ) (hd' : δ ≤ 1)
    (haw : cost Q₀ δ ≤ w)
    (P : Packet f (δ / 2) (cost Q₀ δ))
    (F : Fit P.H P.M w (6 * w)) :
    Nonempty (Modes f w (6 * w) F.S F.T F.G) := by
  have he : 0 < ell δ := by
    unfold ell
    linarith [Real.log_two_gt_d9,
      Real.log_nonneg ((one_le_div hd).mpr hd')]
  let Q' := w / (30000 * ell δ)
  have hQ : 10 ≤ Q' := by
    apply (le_div_iff₀
      (by positivity : 0 < 30000 * ell δ)).mpr
    unfold cost Q₀ at haw
    linarith
  have hw : 0 ≤ 6 * w := by
    unfold cost Q₀ at haw
    linarith
  have eq : cost Q' δ = w := by
    unfold cost Q'
    field_simp
  have step :=
    Conjectures.BenGreen.U4Cubic.MiddleFive.five
      p hp n f hf δ Q' (6 * w) hd hd' hQ hw
  rw [eq] at step
  exact step (raisePacket P haw) F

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

private lemma mean_bound_linear {a R : ℝ}
    (g : V p n → ℝ) (hg : ∀ h, 0 ≤ g h) (D : Finset (V p n))
    (hD : (p : ℝ) ^ (-(10 * a)) * (p : ℝ) ^ n ≤ D.card)
    (hgood : ∀ h ∈ D, (p : ℝ) ^ (-(R + 2 * a)) ≤ g h) :
    (p : ℝ) ^ (-(R + 12 * a)) ≤ (∑ h, g h) / (p : ℝ) ^ n := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  refine (le_div_iff₀ (pow_pos hp n)).mpr ?_
  calc
    (p : ℝ) ^ (-(R + 12 * a)) * (p : ℝ) ^ n
        = ((p : ℝ) ^ (-(10 * a)) * (p : ℝ) ^ n) * (p : ℝ) ^ (-(R + 2 * a)) := by
      rw [mul_right_comm, ← Real.rpow_add hp, show -(10 * a) + -(R + 2 * a) =
        -(R + 12 * a) by ring]
    _ ≤ (D.card : ℝ) * (p : ℝ) ^ (-(R + 2 * a)) :=
      mul_le_mul_of_nonneg_right hD (by positivity)
    _ = ∑ _h ∈ D, (p : ℝ) ^ (-(R + 2 * a)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ h ∈ D, g h := sum_le_sum hgood
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun h _ _ => hg h)

theorem freezeLinear :
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      ∀ n (f : V p n → ℂ)
        (a R : ℝ) (S : Mat p n)
        (T : Family p n) (G : Finset (V p n)),
        1 ≤ a →
        (∀ h, symm (S + T h)) →
        (p : ℝ) ^ (-(4 * a)) * (p : ℝ) ^ n ≤ G.card →
        Modes f a R S T G →
        ∃ (S : Mat p n) (T : Family p n)
          (b : V p n) (L : Mat p n),
          (∀ h, symm (S + T h)) ∧
          (p : ℝ) ^ (-(R + 12 * a)) ≤
            (∑ h, ‖u4IntCoeff p n f S T b L h‖ ^ 2) / (p : ℝ) ^ n := by
  intro p _ hp n f a R S T G _ hs hG M
  let energy (b : V p n) (L : Mat p n) (h : V p n) :=
    ‖fourierCoeff (quadMod (centeredDeriv f h) (S + T h)) (b + L h)‖ ^ 2
  obtain ⟨⟨z, i⟩, hw⟩ := freeze_rows hG M.count
    (fun h w => (p : ℝ) ^ (-(R + 2 * a)) ≤ energy (M.b w.1 w.2) (M.L w.1 w.2) h)
    M.many
  let b := M.b z i
  let L := M.L z i
  have havg := mean_bound_linear (R := R) (energy b L) (fun h => sq_nonneg _) _ hw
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

omit [Fact p.Prime] in
private theorem final_cost (hp : 5 ≤ p)
    {H δ : ℝ} (hH : 0 < H)
    (hd : 0 < δ) (hd' : δ ≤ 1) :
    let w := width p H (cost Q₀ δ) (bits p δ)
    cost Q₀ δ ≤ w ∧ 1 ≤ w ∧
    (p : ℝ) ^ (-(rate H * Real.log p)) *
      δ ^ (rate H * Real.log p) ≤
       ((p : ℝ) ^ (-(6 * w + 12 * w))) ^ (216 : ℕ) := by
  intro w
  have h1 : (1 : ℝ) < p :=
    by exact_mod_cast (show 1 < p by omega)
  have h0 : (0 : ℝ) < p := by linarith
  have hl := Real.log_pos h1
  have hx := Real.log_nonneg
    ((one_le_div hd).mpr hd')
  have he : 1 / 2 ≤ ell δ := by
    unfold ell
    linarith [Real.log_two_gt_d9]
  have ha : 1 ≤ cost Q₀ δ := by
    unfold cost Q₀
    linarith
  have hq : 0 ≤ bits p δ :=
    div_nonneg (by linarith) hl.le
  have hw : cost Q₀ δ ≤ w := by
    have hb :
        0 ≤ bill p H (cost Q₀ δ) (bits p δ) := by
      unfold bill
      have : 0 < cost Q₀ δ := by linarith
      positivity
    unfold w width
    linarith
  refine ⟨hw, ha.trans hw, ?_⟩
  have hu : ell δ ≤
      Real.log p + Real.log (1 / δ) := by
    unfold ell
    linarith [Real.log_le_log
      (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ p by
        exact_mod_cast (show 2 ≤ p by omega))]
  have hbits :
      Real.log p * bits p δ = 20000 * ell δ := by
    unfold bits
    field_simp
  have hw' :
      3888 * w ≤ rate H *
        (Real.log p + Real.log (1 / δ)) := by
    unfold w width bill cost Q₀ rate
    rw [mul_add (Real.log p) 1, hbits]
    nlinarith only [hu,
      mul_le_mul_of_nonneg_left hu hH.le,
      mul_nonneg hH.le hx]
  rw [one_div, Real.log_inv] at hw'
  rw [← Real.rpow_mul_natCast h0.le,
    Real.rpow_def_of_pos h0,
    Real.rpow_def_of_pos hd,
    Real.rpow_def_of_pos h0,
    ← Real.exp_add, Real.exp_le_exp]
  push_cast
  nlinarith only [
    mul_le_mul_of_nonneg_left hw' hl.le]

theorem finish : Finish := by
  intro H hH p _ hp n f hf δ hd hd' P w F
  obtain ⟨haw, hw, hcost⟩ :=
    final_cost hp hH hd hd'
  obtain ⟨M⟩ :=
    widenFive hp hf hd hd' haw P F
  obtain ⟨S, T, b, L, hs, hm⟩ :=
    freezeLinear p hp n f w (6 * w)
      F.S F.T F.G hw F.sym F.mass M
  obtain ⟨ψ, hdeg, hcorr⟩ :=
    U4IntegrationBridge.u4_integration_bridge
      p hp n f hf S T b L hs
  exact ⟨ψ, hdeg,
    hcost.trans
      ((pow_le_pow_left₀
        (by positivity) hm 216).trans hcorr)⟩

end

end Conjectures.BenGreen.U4Indexed
