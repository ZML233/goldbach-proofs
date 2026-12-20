import Mathlib
import Conjectures.BenGreen.U4Transfer
import Conjectures.BenGreen.U4Quadratic
import Conjectures.BenGreen.U4Pruning
import Conjectures.BenGreen.U4Rank
import Conjectures.BenGreen.U4Five
import Conjectures.BenGreen.U4Cubic.OuterRegimes

namespace Conjectures.BenGreen.U4Cubic.Middle

open scoped BigOperators Classical Pointwise
open Finset
open Conjectures.BenGreen.U4Transfer
open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.MatrixExact (MatSpace)
open Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Reflect

noncomputable section

variable {p n : ℕ} [Fact p.Prime]

abbrev V := VSpace

abbrev Mat (p n : ℕ) [Fact p.Prime] :=
  MatSpace p n

abbrev Family (p n : ℕ) [Fact p.Prime] :=
  V p n →ₗ[ZMod p] Mat p n

def rk (M : Mat p n) : ℝ :=
  Module.finrank (ZMod p) (LinearMap.range M)

def symm (M : Mat p n) : Prop :=
  ∀ x y, dotV (M x) y = dotV (M y) x

def ell (δ : ℝ) :=
  Real.log (1 / δ) + Real.log 2

def cost (Q δ : ℝ) :=
  30000 * Q * ell δ

def radius (K a : ℝ) :=
  (12 + 32 * K) * (1000 * a ^ 2)

def midConstant (Q K : ℝ) :=
  216 * ((12 + 32 * K) * 1000 + 20) * (30000 * Q) ^ 2

def u4 (f : V p n → ℂ) : ℝ :=
  ((((p : ℂ) ^ n) ^ 5)⁻¹ *
    ∑ x, ∑ h : Fin 4 → V p n, deriv4 f h x).re

def cubic (f : V p n → ℂ) (t : ℝ) : Prop :=
  ∃ ψ : MvPolynomial (Fin n) (ZMod p),
    ψ.totalDegree ≤ 3 ∧
    t ≤ ‖((p : ℂ) ^ n)⁻¹ *
      ∑ x, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖

def rankBound (K : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ i j : ℕ,
    let M := Matrix (Fin i) (Fin j) (ZMod p)
    let rank := fun z : M => (Matrix.rank z : ℝ)
    ∀ (H : Type) [AddCommGroup H] [Fintype H] (F : H → M),
      ∃ L : H →+ M,
        (Fintype.card H : ℝ) *
          (∑ x, rank (F x - L x)) ≤
        K * ∑ x, ∑ y, rank (F x + F y - F (x + y))

def quadBound (Q : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    HQuadHyp p (Q * Real.log p)
      ((2 : ℝ) ^ (-(Q * Real.log p)))

theorem rank_available : ∃ K : ℝ, 0 < K ∧ rankBound K :=
  Conjectures.BenGreen.U4Rank

theorem quad_available : ∃ Q : ℝ, 10 ≤ Q ∧ quadBound Q := by
  obtain ⟨K, _, hK⟩ := Conjectures.BenGreen.U4Quadratic
  refine ⟨max K 10, le_max_right _ _, ?_⟩
  intro p _ hp n _ g hg η hη hη' _ hU
  obtain ⟨ψ, hd, hc⟩ := hK p hp n g hg η hη hη' hU
  refine ⟨ψ, hd, le_trans ?_ hc⟩
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    inv_mul_eq_div, ← Real.div_rpow hη.le (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_ge
    (by positivity) (by linarith)
    (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.log_nonneg (by exact_mod_cast
        (show 1 ≤ p by omega))))

structure Packet (f : V p n → ℂ) (d a : ℝ) where
  H : Finset (V p n)
  T : V p n → Finset (V p n × V p n)
  B : V p n → Finset (V p n)
  M : V p n → Mat p n
  b : V p n → V p n
  J : ℕ
  Q : V p n → Fin J → Mat p n
  q : V p n → Fin J → V p n
  j : V p n → Fin J
  D : V p n → Finset (V p n)
  count : (J : ℝ) ≤ (p : ℝ) ^ a
  valid : ∀ m, D m ⊆ H
  edges :
    2 * (p : ℝ) ^ (-a) * ((p : ℝ) ^ n) ^ 2 ≤
      ∑ m, ((D m).card : ℝ)
  agree :
    ∀ m h, h ∈ D m →
      M h m + b h = Q m (j m) h + q m (j m)
  sym : ∀ h ∈ H, symm (M h)
  size :
    ∀ h ∈ H,
      d ^ 134 * (p : ℝ) ^ n ≤ (T h).card ∧
      ((T h).card : ℝ) ≤ (p : ℝ) ^ n
  small :
    ∀ h ∈ H,
      ((T h + T h).card : ℝ) ≤
        (d ^ 2300)⁻¹ * (p : ℝ) ^ n
  peak :
    ∀ h ∈ H, ∀ z ∈ T h,
      z.1 ∉ B h ∧
      d ^ 10 ≤ ‖wigner (centeredDeriv f h) z.1 z.2‖
  hit :
    ∀ h ∈ H,
      (p : ℝ) ^ (-a / 2) * (p : ℝ) ^ n ≤
        (((T h).filter
          (fun z => z.2 = M h z.1 + b h)).card : ℝ)
  bad :
    ∀ h ∈ H,
      ((B h).card : ℝ) ≤ d ^ 1200 * (p : ℝ) ^ n
  cover :
    ∀ h ∈ H, ∀ m ∉ B h, ∀ ξ,
      d ^ 1800 ≤ ‖wigner (midProd f m) h ξ‖ →
      ∃ i, ξ = Q m i h + q m i

def Fourth : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ (n : ℕ) (g : V p n → ℂ),
      u3Avg g =
        (∑ m, ∑ ξ, ‖wigner g m ξ‖ ^ 4) / (p : ℝ) ^ n

def Extract : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n (f : V p n → ℂ), (∀ x, ‖f x‖ ≤ 1) →
      ∀ δ Q : ℝ,
        0 < δ → δ ≤ 1 → 10 ≤ Q →
        quadBound Q → δ ^ 16 ≤ u4 f →
        Nonempty (Packet f (δ / 2) (cost Q δ))

theorem weighted_incidence_bound
    {α ι : Type} [Fintype ι]
    (D : V p n → Finset (V p n))
    (M Q : V p n → Mat p n)
    (b q : V p n → V p n)
    (he : ∀ m h, h ∈ D m →
      M h m + b h = Q m h + q m)
    (T : Finset α)
    (y : α → ι → V p n)
    (c : α → ι → ZMod p)
    (hc : ∀ t ∈ T, ∑ i, c t i = 0)
    (hy : ∀ t ∈ T, ∑ i, c t i • y t i = 0) :
    (∑ m, ∑ t ∈ T,
      if ∀ i, y t i ∈ D m then
        (p : ℝ) ^ rk (∑ i, c t i • M (y t i))
      else 0) ≤ (p : ℝ) ^ n * T.card := by
  rw [sum_comm]
  refine le_trans (b := ∑ _t ∈ T, (p : ℝ) ^ n)
    (sum_le_sum ?_) (by simp [mul_comm])
  intro t ht
  let R := ∑ i, c t i • M (y t i)
  let z := ∑ i, c t i • b (y t i)
  have hs :
      (univ.filter (fun m => ∀ i, y t i ∈ D m)) ⊆
      univ.filter (fun m => R m = -z) := by
    intro m hm
    refine mem_filter.mpr
      ⟨mem_univ _, eq_neg_of_add_eq_zero_left ?_⟩
    simp only [R, z, LinearMap.sum_apply,
      LinearMap.smul_apply]
    rw [← sum_add_distrib]
    calc
      _ = ∑ i, c t i • (Q m (y t i) + q m) := by
        refine sum_congr rfl fun i _ => ?_
        rw [← smul_add, he m _ ((mem_filter.mp hm).2 i)]
      _ = Q m (∑ i, c t i • y t i) +
          (∑ i, c t i) • q m := by
        simp only [smul_add, sum_add_distrib,
          map_sum, map_smul, sum_smul]
      _ = 0 := by
        rw [hy t ht, hc t ht, map_zero, zero_smul, add_zero]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_card hs)).trans
      (card_linear_fiber_le R (-z)))
    (by positivity)).trans_eq ?_
  change (p : ℝ) ^ n * (p : ℝ) ^ (-rk R) *
    (p : ℝ) ^ rk R = _
  have hp : 0 < (p : ℝ) :=
    Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [mul_assoc, ← Real.rpow_add hp,
    neg_add_cancel, Real.rpow_zero, mul_one]

def avg {α : Type} (s : Finset α) (g : α → ℝ) :=
  (∑ x ∈ s, g x) / s.card

structure Sample
    (H : Finset (V p n))
    (M : V p n → Mat p n) (a : ℝ) where
  U : Submodule (ZMod p) (V p n)
  S : Finset (V p n)
  sub : S ⊆ H
  diff : ∀ h ∈ S, ∀ k ∈ S, h - k ∈ U
  mass :
    (p : ℝ) ^ (-(3 * a)) * (p : ℝ) ^ n ≤ S.card
  I : ℕ
  reps : V p n → Finset (Fin I)
  full : ∀ v ∈ U, (reps v).Nonempty
  A : Fin I → Mat p n
  triple :
    avg (univ.filter (· ∈ U)) (fun v =>
      avg (univ.filter (· ∈ U)) (fun w =>
        avg (reps v) (fun i =>
          avg (reps w) (fun j =>
            avg (reps (v + w)) (fun k =>
              rk (A i + A j - A k)))))) ≤ 1000 * a ^ 2
  mixed :
    avg S (fun h =>
      avg S (fun k =>
        avg (univ.filter (· ∈ U)) (fun w =>
          avg (reps w) (fun i =>
            avg (reps (w + (h - k))) (fun j =>
              rk (M h - M k + A i - A j)))))) ≤ 1000 * a ^ 2

def Prune : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ (n : ℕ) (f : V p n → ℂ)
      (d a : ℝ) (P : Packet f d a),
      1 ≤ a → Nonempty (Sample P.H P.M a)

structure Fit
    (H : Finset (V p n))
    (M : V p n → Mat p n) (a R : ℝ) where
  S : Mat p n
  T : Family p n
  G : Finset (V p n)
  sub : G ⊆ H
  mass :
    (p : ℝ) ^ (-(4 * a)) * (p : ℝ) ^ n ≤ G.card
  sym : ∀ h, symm (S + T h)
  close : ∀ h ∈ G, rk (M h - (S + T h)) ≤ R

def Stabilize : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ (n : ℕ) (H : Finset (V p n))
      (M : V p n → Mat p n) (a K : ℝ),
      1 ≤ a → 0 < K → rankBound K →
      (∀ h ∈ H, symm (M h)) →
      Sample H M a →
      Nonempty (Fit H M a (radius K a))

structure Modes
    (f : V p n → ℂ) (a R : ℝ)
    (S : Mat p n) (T : Family p n)
    (G : Finset (V p n)) where
  J : ℕ
  count : (J : ℝ) ≤ (p : ℝ) ^ a
  b : (Fin 5 → V p n) → (Fin 5 → Fin J) → V p n
  L : (Fin 5 → V p n) → (Fin 5 → Fin J) → Mat p n
  many :
    ∀ h ∈ G,
      (p : ℝ) ^ (-a) * ((p : ℝ) ^ n) ^ 5 ≤
        ((univ.filter (fun z =>
          ∃ i, (p : ℝ) ^ (-(R + 2 * a)) ≤
            ‖fourierCoeff
              (quadMod (centeredDeriv f h) (S + T h))
              (b z i + L z i h)‖ ^ 2)).card : ℝ)

def Five : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n (f : V p n → ℂ), (∀ x, ‖f x‖ ≤ 1) →
      ∀ (δ Q R : ℝ),
        0 < δ → δ ≤ 1 → 10 ≤ Q → 0 ≤ R →
        ∀ (P : Packet f (δ / 2) (cost Q δ))
          (F : Fit P.H P.M (cost Q δ) R),
          Nonempty (Modes f (cost Q δ) R F.S F.T F.G)

def IntegratedInput (f : V p n → ℂ) (a R : ℝ) : Prop :=
  ∃ (S : Mat p n) (T : Family p n)
    (b : V p n) (L : Mat p n),
    (∀ h, symm (S + T h)) ∧
    (p : ℝ) ^ (-(R + 20 * a ^ 2)) ≤
      (∑ h, ‖u4IntCoeff p n f S T b L h‖ ^ 2) /
        (p : ℝ) ^ n

def Freeze : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n (f : V p n → ℂ)
      (a R : ℝ) (S : Mat p n)
      (T : Family p n) (G : Finset (V p n)),
      1 ≤ a →
      (∀ h, symm (S + T h)) →
      (p : ℝ) ^ (-(4 * a)) * (p : ℝ) ^ n ≤ G.card →
      Modes f a R S T G →
      IntegratedInput f a R

theorem assemble
    (fourth : Fourth)
    (extract : Fourth → Extract)
    (prune : Prune)
    (stabilize : Stabilize)
    (five : Five)
    (freeze : Freeze) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      ∀ n (f : V p n → ℂ), (∀ y, ‖f y‖ ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ^ 16 ≤ u4 f →
        cubic f ((p : ℝ) ^ (-(C * ell δ ^ 2))) := by
  obtain ⟨Q, hQ, hq⟩ := quad_available
  obtain ⟨K, hK, hk⟩ := rank_available
  have hQ0 : 0 < Q := by linarith
  refine ⟨midConstant Q K,
    by unfold midConstant; positivity, ?_⟩
  intro p _ hp n f hf δ hd hd' hu
  let a := cost Q δ
  have ha : 1 ≤ a := by
    have he : 1 / 2 ≤ ell δ := by
      unfold ell
      linarith [Real.log_two_gt_d9,
        Real.log_nonneg ((one_le_div hd).mpr hd')]
    unfold a cost
    nlinarith
  obtain ⟨P⟩ :=
    extract fourth p hp n f hf δ Q hd hd' hQ hq hu
  obtain ⟨D⟩ := prune p hp n f (δ / 2) a P ha
  obtain ⟨F⟩ :=
    stabilize p hp n P.H P.M a K ha hK hk P.sym D
  have hr : 0 ≤ radius K a := by
    unfold radius
    positivity
  obtain ⟨W⟩ :=
    five p hp n f hf δ Q _ hd hd' hQ hr P F
  obtain ⟨S, T, b, L, hs, hm⟩ :=
    freeze p hp n f a _ F.S F.T F.G ha F.sym F.mass W
  obtain ⟨ψ, hdeg, hcorr⟩ :=
    U4IntegrationBridge.u4_integration_bridge
      p hp n f hf S T b L hs
  refine ⟨ψ, hdeg, le_trans ?_ hcorr⟩
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hm 216)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p)]
  apply le_of_eq
  congr 1
  unfold midConstant radius a cost
  push_cast
  ring

theorem cubic_of_blueprint
    (fourth : Fourth)
    (extract : Fourth → Extract)
    (prune : Prune)
    (stabilize : Stabilize)
    (five : Five)
    (freeze : Freeze) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      ∀ n (f : V p n → ℂ), (∀ y, ‖f y‖ ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ^ 16 ≤ u4 f →
        let x := Real.log (1 / δ)
        let L := Real.log p
        cubic f (Real.exp (-(K * x * L * min (1 + x) L))) := by
  obtain ⟨C, hc, hm⟩ :=
    assemble fourth extract prune stabilize five freeze
  exact OuterRegimes.u4_cubic_of_middle_exp C hc
    (fun p _ hp n f hf δ hd hd' hu _ _ =>
      hm p hp n f hf δ hd hd' hu)

end

end Conjectures.BenGreen.U4Cubic.Middle
