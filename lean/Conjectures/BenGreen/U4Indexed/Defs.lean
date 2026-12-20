import Mathlib
import Conjectures.BenGreen.U4Cubic.MiddleDefs
import Conjectures.BenGreen.U4Cubic.MiddleFourth
import Conjectures.BenGreen.U4Cubic.MiddleExtract
import Conjectures.BenGreen.U4Cubic.MiddleFive

namespace Conjectures.BenGreen.U4Indexed

open scoped Classical Pointwise
open Finset
open Conjectures.BenGreen.U4Cubic.Middle
open Conjectures.BenGreen.U4Transfer
open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.Steps1to3Bridge
open Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge

noncomputable section

abbrev Aff (p n : ℕ) [Fact p.Prime] :=
  Mat p n × V p n

abbrev Pair (p n : ℕ) :=
  V p n × V p n

def Q₀ : ℝ := 1500000

def bits (p : ℕ) (δ : ℝ) :=
  20000 * ell δ / Real.log p

def bill (p : ℕ) (H a q : ℝ) :=
  H * (45 * a + Real.log p * (1 + q))

def width (p : ℕ) (H a q : ℝ) :=
  45 * a + bill p H a q

def rate (H : ℝ) :=
  3888 * (2025000000000 + H * 2025000020001)

def Hyp (H : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
  ∀ n i j : ℕ,
  let M := Matrix (Fin i) (Fin j) (ZMod p)
  let r := fun a : M => (Matrix.rank a : ℝ)
  ∀ (C : V p n → M) (D : Finset M) (q R : ℝ),
    D.Nonempty → 0 ≤ q → 0 ≤ R →
    (D.card : ℝ) ≤ (p : ℝ) ^ q →
    (∃ Z : V p n → V p n → M,
      (∀ x y, Z x y ∈ D) ∧
      (∑ x, ∑ y, r (C x + C y - C (x + y) - Z x y)) ≤
        R * ((p : ℝ) ^ n) ^ 2) →
    let J := R + Real.log p * (1 + q)
    ∃ (S : Finset (M × (V p n →ₗ[ZMod p] M)))
      (u : V p n → M × (V p n →ₗ[ZMod p] M)),
      (S.card : ℝ) ≤ (p : ℝ) ^ (H * J) ∧
      (∀ x, u x ∈ S) ∧
      (∑ x, r (C x - ((u x).1 + (u x).2 x))) ≤
        H * J * (p : ℝ) ^ n

variable {p n : ℕ} [Fact p.Prime]
  {f : V p n → ℂ} {a d q : ℝ}

def valAt (A : Aff p n) (h : V p n) :=
  A.1 h + A.2

def defect {G : Type} [AddCommGroup G]
    (F : V p n → G) (t : Pair p n) :=
  F t.1 + F t.2 - F (t.1 + t.2)

def fee (k : V p n → ℝ) (t : Pair p n) :=
  k t.1 + k t.2 + k (t.1 + t.2)

def loss (p n : ℕ) (s : Finset (V p n)) :=
  Real.logb (p : ℝ) ((p : ℝ) ^ n / (s.card : ℝ))

structure Rows (P : Packet f d a) (q : ℝ) where
  U : Finset (V p n)
  sub : U ⊆ P.H
  mass :
    (p : ℝ) ^ (-a) * (p : ℝ) ^ n ≤ U.card
  ok : V p n → V p n → V p n → Prop
  menu :
    V p n → V p n → Finset (Aff p n)
  size :
    ∀ x m, ((menu x m).card : ℝ) ≤
      (p : ℝ) ^ (4 * a)
  many :
    ∀ h ∈ U, ∀ x, (p : ℝ) ^ n ≤ 2 *
      ((univ.filter fun m =>
        ∃ A ∈ menu x m,
          ok h x (valAt A h)).card : ℝ)
  small :
    ∀ h ∈ U, ∀ F : V p n → V p n,
      (∀ x, ok h x (F x)) →
      ((univ.image (defect F)).card : ℝ) ≤
        (p : ℝ) ^ q ∧
      ((univ.image fun x =>
        F x - P.M h x).card : ℝ) ≤
        (p : ℝ) ^ (2 * a)

variable {P : Packet f d a}

structure Labels (W : Rows P q) where
  A : V p n → V p n → Aff p n
  k : V p n → V p n → ℝ
  valid :
    ∀ h ∈ W.U, ∀ x,
      W.ok h x (valAt (A h x) h)
  cheap :
    ∀ x, avg W.U (fun h => k h x) ≤ 2
  keep :
    V p n → V p n → Finset (V p n)
  inside :
    ∀ h ∈ W.U, ∀ x,
      keep h x ⊆ W.U
  selfMem :
    ∀ h ∈ W.U, ∀ x,
      h ∈ keep h x
  same :
    ∀ h ∈ W.U, ∀ x,
      ∀ v ∈ keep h x, A v x = A h x
  retain :
    ∀ x,
      avg W.U (fun h => loss p n (keep h x))
        ≤ 7 * a
  probe :
    ∀ t u : Pair p n,
      (∑ h ∈ W.U,
        if valAt (defect (A h) t) h =
           valAt (defect (A h) u) h
        then (p : ℝ) ^ (
          rk ((defect (A h) t).1 -
              (defect (A h) u).1)
          - fee (k h) t - fee (k h) u)
        else 0)
      ≤ (p : ℝ) ^ n * (p : ℝ) ^ (24 * a)

structure Seed (P : Packet f d a) (q : ℝ) where
  C : V p n → Mat p n
  b : V p n → V p n
  keep : V p n → Finset (V p n)
  sub :
    ∀ x, keep x ⊆ P.H
  full :
    ∀ x, (keep x).Nonempty
  retain :
    avg univ (fun x => loss p n (keep x))
      ≤ 45 * a
  offsets :
    V p n → Finset (V p n)
  size :
    ∀ h, ((offsets h).card : ℝ) ≤
      (p : ℝ) ^ (2 * a)
  mem :
    ∀ x, ∀ h ∈ keep x,
      C x h + b x - P.M h x ∈ offsets h
  D : Finset (Mat p n)
  Z : V p n → V p n → Mat p n
  card :
    (D.card : ℝ) ≤ (p : ℝ) ^ q
  entry :
    ∀ x y, Z x y ∈ D
  bound :
    (∑ x, ∑ y,
      rk (C x + C y - C (x + y) - Z x y)) ≤
        45 * a * ((p : ℝ) ^ n) ^ 2

def Graphs : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n (f : V p n → ℂ),
      (∀ x, ‖f x‖ ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ P : Packet f (δ / 2) (cost Q₀ δ),
        Nonempty (Rows P (bits p δ))

def Code : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n (f : V p n → ℂ)
      (d a q : ℝ) (P : Packet f d a),
      1 ≤ a →
      ∀ W : Rows P q,
        Nonempty (Labels W)

def SampleSeed : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n (f : V p n → ℂ)
      (d a q : ℝ) (P : Packet f d a),
      1 ≤ a → 0 ≤ q → q ≤ a →
      ∀ W : Rows P q,
        Labels W → Nonempty (Seed P q)

def Recover : Prop :=
  ∀ H, 0 < H → Hyp H →
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n (f : V p n → ℂ)
      (d a q : ℝ) (P : Packet f d a),
      1 ≤ a → 0 ≤ q → Seed P q →
      let w := width p H a q
      Nonempty (Fit P.H P.M w (6 * w))

def Finish : Prop :=
  ∀ H : ℝ, 0 < H →
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n (f : V p n → ℂ),
      (∀ x, ‖f x‖ ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ P : Packet f (δ / 2) (cost Q₀ δ),
        let w := width p H (cost Q₀ δ) (bits p δ)
        Fit P.H P.M w (6 * w) →
        cubic f
          ((p : ℝ) ^ (-(rate H * Real.log p)) *
           δ ^ (rate H * Real.log p))

theorem mean_pow {ι : Type} {s : Finset ι}
    (hs : s.Nonempty)
    (g : ι → ℝ) {b : ℝ} (hb : 0 < b) :
    b ^ avg s g ≤ avg s (fun i => b ^ g i) := by
  have hc : (0 : ℝ) < s.card :=
    Nat.cast_pos.mpr hs.card_pos
  have hw : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  have he := convexOn_exp.map_sum_le
    (fun i (_ : i ∈ s) => (inv_pos.mpr hc).le) hw
    (fun i (_ : i ∈ s) =>
      Set.mem_univ (Real.log b * g i))
  simp only [smul_eq_mul, ← mul_sum,
    ← Real.rpow_def_of_pos hb] at he
  rw [avg, avg, Real.rpow_def_of_pos hb,
    div_eq_inv_mul, div_eq_inv_mul, mul_left_comm]
  exact he

open PFRLogM.Inverse
  (cube raw unpack cube_eq inverse_log expc cost_bound) in
theorem quad0 : quadBound Q₀ := by
  intro p _ hp n V Nf hf δ hδ hδ' D hu
  let η := min δ (1 / 2)
  have hη : 0 < η := lt_min hδ (by norm_num)
  have hhalf : η ≤ 1 / 2 := min_le_right _ _
  have he : δ / 2 ≤ η :=
    le_min (by linarith) (by linarith)
  have hb : η ^ 8 ≤ cube Nf := by
    change δ ^ 8 ≤ ((((p : ℂ) ^ n) ^ 4)⁻¹ *
      ∑ x, ∑ t, raw Nf t x).re at hu
    rw [unpack, ← cube_eq,
      Complex.conj_re, Complex.ofReal_re] at hu
    exact (pow_le_pow_left₀ hη.le
      (min_le_left _ _) 8).trans hu
  obtain ⟨q, hq, hcorr⟩ :=
    inverse_log (by omega) hη hhalf hf hb
  refine ⟨q, hq, ?_⟩
  rw [Fintype.expect_eq_sum_div_card,
      div_eq_inv_mul] at hcorr
  simp only [PFRLogM.Inverse.V,
    Fintype.card_fun, Fintype.card_fin,
    ZMod.card, Nat.cast_pow, expc] at hcorr
  obtain ⟨hc, hk⟩ := cost_bound hp
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    inv_mul_eq_div, ← Real.div_rpow hδ.le (by norm_num)]
  exact (Real.rpow_le_rpow_of_exponent_ge
    (by positivity : 0 < δ / 2) (by linarith) hk).trans
    ((Real.rpow_le_rpow (by positivity) he hc).trans hcorr)

theorem assemble
    (graphs : Graphs)
    (code : Code)
    (sampleSeed : SampleSeed)
    (recover : Recover)
    (finish : Finish) :
    ∀ H : ℝ, 0 < H → Hyp H →
    ∃ K : ℝ, 0 < K ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      ∃ c : ℝ, 0 < c ∧
      ∀ n (f : V p n → ℂ),
        (∀ x, ‖f x‖ ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        δ ^ 16 ≤ u4 f →
        cubic f (c * δ ^ (K * Real.log p)) := by
  intro H hH hyp
  refine ⟨rate H, by unfold rate; positivity, ?_⟩
  intro p _ hp
  have hp0 : 0 < (p : ℝ) :=
    by exact_mod_cast (show 0 < p by omega)
  refine ⟨(p : ℝ) ^ (-(rate H * Real.log p)),
    by positivity, ?_⟩
  intro n f hf δ hd hd' hu
  have hl : 1 ≤ Real.log p := by
    have h := Real.log_le_log
      (by norm_num : (0 : ℝ) < 2 ^ 2)
      (show (2 : ℝ) ^ 2 ≤ p by
        exact_mod_cast (show 2 ^ 2 ≤ p by omega))
    rw [Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_gt_d9]
  have he : 1 / 2 ≤ ell δ := by
    unfold ell
    linarith [Real.log_two_gt_d9,
      Real.log_nonneg ((one_le_div hd).mpr hd')]
  have ha : 1 ≤ cost Q₀ δ := by
    unfold cost Q₀
    linarith
  have hq : 0 ≤ bits p δ :=
    div_nonneg (by linarith) (by linarith)
  have hqa : bits p δ ≤ cost Q₀ δ := by
    apply (div_le_iff₀
      (by linarith : 0 < Real.log p)).mpr
    exact le_trans
      (by unfold cost Q₀; linarith :
        20000 * ell δ ≤ cost Q₀ δ)
      (le_mul_of_one_le_right (by linarith) hl)
  obtain ⟨P⟩ :=
    Conjectures.BenGreen.U4Cubic.MiddleExtract.extract
      Conjectures.BenGreen.U4Cubic.MiddleFourth.fourth
      p hp n f hf δ Q₀ hd hd'
      (by norm_num [Q₀]) quad0 hu
  obtain ⟨W⟩ :=
    graphs p hp n f hf δ hd hd' P
  obtain ⟨A⟩ :=
    code p hp n f _ _ _ P ha W
  obtain ⟨E⟩ :=
    sampleSeed p hp n f _ _ _ P ha hq hqa W A
  obtain ⟨F⟩ :=
    recover H hH hyp p hp n f _ _ _ P ha hq E
  exact finish H hH p hp n f hf δ hd hd' P F

end

end Conjectures.BenGreen.U4Indexed
