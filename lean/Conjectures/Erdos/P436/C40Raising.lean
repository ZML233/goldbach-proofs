import Mathlib
import Conjectures.Erdos.P436.C20Entropy
import Conjectures.Erdos.P436.C32Levels

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- Chowla.Raising.Stage
/-! # The two adjacent block lengths of a raising step -/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Raise
open Levels Levels.Band Levels.Harmonic Entropy.Row

/-- Data for one raising step. The lower center and block length are
`X,h`, and the upper ones are `B*X,B*h`. -/
structure Stage where
  P : Finset ℕ
  B : ℕ
  h : ℕ
  X : ℝ
  ξ : ℝ

namespace Stage

variable (S : Stage)

def N := S.B * S.h
def Y := (S.B : ℝ) * S.X
def Q := Erase.modulus S.P
def span := S.Q * S.N
def drift := 32 * (S.span : ℝ) / S.Y
def w (p : S.P) : ℝ := weight S.P p.val

/-- A full residue period of aligned blocks fits into the permitted
enlargement of the harmonic window. -/
structure Valid : Prop where
  prime : ∀ p ∈ S.P, Nat.Prime p
  nonempty : S.P.Nonempty
  base : 0 < S.B
  length : 0 < S.h
  center : 0 < S.X
  width : 0 ≤ S.ξ
  narrow : S.ξ ≤ 1
  lower : ∀ p ∈ S.P, S.B ≤ p
  upper : ∀ p ∈ S.P, (p:ℝ) ≤ S.B * (2:ℝ) ^ S.ξ
  coprime : ∀ p ∈ S.P, Nat.Coprime p S.N
  small : S.drift ≤ (2:ℝ) ^ S.ξ - 1

variable {S}

namespace Valid

lemma Ypos (h : S.Valid) : 0 < S.Y := mul_pos (Nat.cast_pos.mpr h.base) h.center

lemma Npos (h : S.Valid) : 0 < S.N := Nat.mul_pos h.base h.length

lemma Qpos (h : S.Valid) : 0 < S.Q := Erase.modulus_pos h.prime

lemma spanpos (h : S.Valid) : 0 < S.span := Nat.mul_pos h.Qpos h.Npos

lemma width_one (h : S.Valid) : 1 ≤ (2:ℝ)^S.ξ := Real.one_le_rpow (by norm_num) h.width

lemma width_two (h : S.Valid) : (2:ℝ)^S.ξ ≤ 2 := by
  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h.narrow

lemma drift_pos (h : S.Valid) : 0 < S.drift := by
  have := h.Ypos
  have := h.spanpos
  unfold drift
  positivity

lemma drift_le (h : S.Valid) : S.drift ≤ 1 := by linarith [h.small, h.width_two]

lemma span_le (h : S.Valid) : 32 * (S.span : ℝ) ≤ S.Y := (div_le_one h.Ypos).mp h.drift_le

lemma prime_le (h : S.Valid) {p : ℕ} (hp : p ∈ S.P) : p ≤ 2 * S.B := by
  have ht := (h.upper p hp).trans (mul_le_mul_of_nonneg_left h.width_two (Nat.cast_nonneg _))
  rw [mul_comm] at ht
  exact_mod_cast ht

lemma geo (h : S.Valid) : Geometry S.N S.B (fun p : S.P => p.val) where
  hN := h.Npos
  hPN := Nat.le_mul_of_pos_right _ h.length
  hq := fun p => (h.prime _ p.property).pos
  hqP := fun p => h.prime_le p.property
  hcop := fun i j hij => (Nat.coprime_primes (h.prime _ i.property) (h.prime _ j.property)).mpr
    (fun e => hij (Subtype.ext e))

lemma edge (h : S.Valid) : Edge S.P S.X S.Y S.h S.N S.ξ :=
  Edge.of_band h.prime h.nonempty h.center h.length h.base rfl rfl h.width h.narrow
    (fun p hp => ⟨by exact_mod_cast h.lower p hp, h.upper p hp⟩)

lemma weight_sum (h : S.Valid) : ∑ p : S.P, S.w p = 1 := by
  rw [show (∑ p : S.P, S.w p) = ∑ p ∈ S.P, weight S.P p from
    sum_coe_sort S.P (weight S.P)]
  exact sum_weight h.prime h.nonempty

lemma weight_max (h : S.Valid) (p : S.P) : S.w p ≤ 2 / Fintype.card S.P := by
  have hp : (0:ℝ) < p.val := Nat.cast_pos.mpr (h.prime _ p.property).pos
  have hm := mass_pos h.prime h.nonempty
  have hc : (0 : ℝ) < Fintype.card S.P := by
    rw [Fintype.card_coe]
    exact_mod_cast card_pos.mpr h.nonempty
  rw [w, weight, div_le_div_iff₀ (mul_pos hp hm) hc, one_mul, Fintype.card_coe]
  calc
    _ = ∑ q ∈ S.P, (1:ℝ) := by simp
    _ ≤ ∑ q ∈ S.P, 2 * (p.val:ℝ) * (1 / (q:ℝ)) := by
      refine sum_le_sum fun q hq => ?_
      rw [← mul_div_assoc, mul_one, one_le_div (Nat.cast_pos.mpr (h.prime q hq).pos)]
      exact_mod_cast (h.prime_le hq).trans (Nat.mul_le_mul_left 2 (h.lower _ p.property))
    _ = _ := by rw [← mul_sum, mul_assoc, mass]

end Valid

lemma w_nonneg (S : Stage) (p : S.P) : 0 ≤ S.w p := weight_nonneg _ _

end Stage
end Chowla.Raise
end
end

-- Chowla.Raising.Frame
/-! # Complete periods inside a harmonic window

The sampled cells have length `N` times the product of the primes.
We keep complete cells intersecting the support window. The grid error
fits in the spare width and the reciprocal weight is frozen across each
cell. No summation by parts over residue classes is then needed.
-/

noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Raise.Stage
open Levels Entropy Entropy.Row

variable (S : Stage) (r : ℝ)

def radius := (2:ℝ)^(r+S.ξ)

def cells : Finset ℕ :=
  (Iic ⌈S.Y * S.radius r⌉₊).filter fun i =>
    (i:ℝ) * S.span ≤ S.Y * S.radius r ∧ S.Y ≤ ((i:ℝ) * S.span + S.span) * S.radius r

def total : ℝ := ∑ i ∈ S.cells r, 1 / (i:ℝ)

abbrev Sample := (S.cells r) × Fin S.Q

/-- Sample a cell with reciprocal weights, then a block uniformly within it. -/
def prob (x : S.Sample r) : ℝ := (1 / x.1.val : ℝ) / S.total r * uniformLaw (Fin S.Q) x.2

/-- Valid window and stage for one lower test. -/
structure Frame : Prop extends S.Valid where
  lo : 1 ≤ r
  hi : r ≤ 3

variable {S r}

namespace Frame

lemma rad_one (f : S.Frame r) : 1 ≤ S.radius r :=
  Real.one_le_rpow (by norm_num) (by linarith [f.lo, f.width])

lemma rad_max (f : S.Frame r) : S.radius r ≤ 16 := by
  have e : r + S.ξ ≤ 4 := by linarith [f.hi, f.narrow]
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) e).trans (by norm_num)

lemma mem (f : S.Frame r) (i : ℕ) :
    i ∈ S.cells r ↔
      (i:ℝ) * S.span ≤ S.Y * S.radius r ∧ S.Y ≤ ((i:ℝ) * S.span + S.span) * S.radius r := by
  rw [cells, mem_filter, mem_Iic]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have h₁ : (1 : ℝ) ≤ S.span := by exact_mod_cast f.spanpos
  have h₂ := (le_mul_of_one_le_right (Nat.cast_nonneg i) h₁).trans (h.1.trans (Nat.le_ceil _))
  exact_mod_cast h₂

lemma cells_nonempty (f : S.Frame r) : (S.cells r).Nonempty := by
  have hp : (0:ℝ) < S.span := Nat.cast_pos.mpr f.spanpos
  have h₁ := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg f.Ypos.le hp.le))
  have h₂ := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (S.Y / S.span))
  rw [add_mul, one_mul] at h₂
  exact ⟨_, (f.mem _).mpr ⟨h₁.trans (le_mul_of_one_le_right f.Ypos.le f.rad_one),
    h₂.le.trans (le_mul_of_one_le_right (by positivity) f.rad_one)⟩⟩

lemma cell_bounds (f : S.Frame r) {i : ℕ} (hi : i ∈ S.cells r) :
    S.Y ≤ 32 * ((i:ℝ) * S.span) ∧ (i:ℝ) * S.span ≤ 16 * S.Y := by
  obtain ⟨hl,hu⟩ := (f.mem i).mp hi
  have h₁ := mul_le_mul_of_nonneg_left f.rad_max
    (show 0 ≤ (i:ℝ) * S.span + S.span by positivity)
  have h₂ := mul_le_mul_of_nonneg_left f.rad_max f.Ypos.le
  constructor <;> linarith [f.span_le]

lemma cell_pos (f : S.Frame r) {i : ℕ} (hi : i ∈ S.cells r) : 0 < i := by
  have h := (f.cell_bounds hi).1
  by_contra! h₀
  have hz : i = 0 := by omega
  rw [hz, Nat.cast_zero, zero_mul, mul_zero] at h
  exact f.Ypos.not_ge h

lemma window (f : S.Frame r) : Window (S.cells r) 512 := by
  refine ⟨fun _ hi => f.cell_pos hi, ?_⟩
  intro i hi j hj
  have h : (i:ℝ) ≤ 512 * (j:ℝ) := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr f.spanpos : (0:ℝ) < S.span)
    linarith [(f.cell_bounds hi).2, (f.cell_bounds hj).1]
  exact_mod_cast h

lemma total_le (f : S.Frame r) : S.total r ≤ 512 := by
  simpa only [total, Nat.cast_ofNat] using f.window.harmonic

lemma total_pos (f : S.Frame r) : 0 < S.total r :=
  sum_pos (fun _ hi => one_div_pos.mpr (Nat.cast_pos.mpr (f.cell_pos hi))) f.cells_nonempty

lemma prob_nonneg (f : S.Frame r) (x : S.Sample r) : 0 ≤ S.prob r x :=
  mul_nonneg (div_nonneg (by positivity) f.total_pos.le) (uniformLaw_nonneg _)

lemma prob_sum (f : S.Frame r) : (∑ x, S.prob r x) = 1 := by
  let : Nonempty (Fin S.Q) := ⟨⟨0,f.Qpos⟩⟩
  rw [Fintype.sum_prod_type]
  simp only [prob, ← mul_sum, sum_uniformLaw, mul_one]
  rw [← sum_div, sum_coe_sort (S.cells r) (fun i => 1 / (i:ℝ))]
  exact div_self f.total_pos.ne'

lemma span_relative (f : S.Frame r) {i : ℕ} (hi : i ∈ S.cells r) :
    (S.span : ℝ) ≤ S.drift * ((i:ℝ) * S.span) := by
  rw [drift, div_mul_eq_mul_div, le_div_iff₀ f.Ypos]
  refine (mul_le_mul_of_nonneg_left (f.cell_bounds hi).1 (Nat.cast_nonneg _)).trans_eq ?_
  ring

lemma enlarged (f : S.Frame r) {i n : ℕ} (hi : i ∈ S.cells r)
    (hl : i * S.span ≤ n) (hu : n ≤ i * S.span + S.span) :
    S.Y ≤ (n:ℝ) * 2^(r+2*S.ξ) ∧ (n:ℝ) ≤ S.Y * 2^(r+2*S.ξ) := by
  have h₁ : (i:ℝ) * S.span ≤ n := by exact_mod_cast hl
  have h₂ : (n:ℝ) ≤ (i:ℝ) * S.span + S.span := by exact_mod_cast hu
  have h₃ := (f.span_relative hi).trans
    (mul_le_mul_of_nonneg_right f.small (by positivity))
  have h₄ : (i:ℝ)*S.span + S.span ≤ (i:ℝ)*S.span * 2^S.ξ := by linarith
  have hr : (2:ℝ)^(r+2*S.ξ) = S.radius r * 2^S.ξ := by
    rw [show r + 2*S.ξ = r + S.ξ + S.ξ by ring, Real.rpow_add (by norm_num)]
    rfl
  rw [hr]
  have hrad : 0 ≤ S.radius r := zero_le_one.trans f.rad_one
  obtain ⟨h₅,h₆⟩ := (f.mem i).mp hi
  constructor
  · calc
      _ ≤ ((i:ℝ)*S.span * 2^S.ξ) * S.radius r := h₆.trans (mul_le_mul_of_nonneg_right h₄ hrad)
      _ = (i:ℝ)*S.span * (S.radius r * 2^S.ξ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (by positivity)
  · exact (h₂.trans h₄).trans ((mul_le_mul_of_nonneg_right h₅
      (by positivity : (0:ℝ) ≤ 2^S.ξ)).trans_eq (mul_assoc ..))

end Frame
end Chowla.Raise.Stage
end
end

-- Chowla.Raising.Grid
/-! # Coordinates of the complete cells and placement of aligned words -/

noncomputable section
noncomputable section
open Finset Function

namespace Chowla.Raise.Stage
open Levels Levels.Harmonic

variable (S : Stage) {r : ℝ}

def block (x : S.Sample r) : ℕ := x.1.val * S.Q + x.2.val

def start (x : S.Sample r) : ℕ := S.block x * S.N + 1

def point (x : S.Sample r) (v : Fin S.N) : ℕ := S.start x + v.val

def coord (z : S.Sample r × Fin S.N) : ℕ := S.point z.1 z.2

def Covered (r : ℝ) (a : Word) : Prop :=
  ∀ n, a n ≠ 0 → ∃ z : S.Sample r × Fin S.N, S.coord z = n

/-- Place the sample's local words on their aligned blocks, zero elsewhere. -/
def assemble (u : S.Sample r → Word) : Word :=
  Function.extend S.coord (fun z : S.Sample r × Fin S.N => u z.1 z.2.val) 0

variable {S}

private lemma digits {i j u v d : ℕ} (hu : u < d) (hv : v < d)
    (he : i*d+u = j*d+v) : i = j ∧ u = v := by
  have h : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega
    · exact h
    · have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega
  subst j
  exact ⟨rfl, Nat.add_left_cancel he⟩

lemma block_injective (S : Stage) (r : ℝ) :
    Function.Injective (fun x : S.Sample r => S.block x) := by
  intro x y he
  obtain ⟨h₁,h₂⟩ := digits (i := x.1.val) (j := y.1.val) x.2.isLt y.2.isLt he
  exact Prod.ext (Subtype.ext h₁) (Fin.ext h₂)

lemma coord_injective (S : Stage) (r : ℝ) :
    Function.Injective (fun z : S.Sample r × Fin S.N => S.coord z) := by
  intro x y he
  change S.block x.1 * S.N + 1 + x.2.val = S.block y.1 * S.N + 1 + y.2.val at he
  obtain ⟨h₁,h₂⟩ := digits (i := S.block x.1) (j := S.block y.1) x.2.isLt y.2.isLt (by omega)
  exact Prod.ext (S.block_injective r h₁) (Fin.ext h₂)

lemma point_bounds (S : Stage) (x : S.Sample r) (v : Fin S.N) :
    S.block x * S.N < S.point x v ∧ S.point x v ≤ S.block x * S.N + S.N := by
  unfold point start
  omega

private lemma cell_interval {i d N u v : ℕ} (hu : u < d) (hv : v < N) :
    i*(d*N) < (i*d+u)*N+1+v ∧ (i*d+u)*N+1+v ≤ i*(d*N)+d*N := by
  have h := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hu)
  rw [Nat.succ_mul] at h
  rw [← Nat.mul_assoc, Nat.add_mul]
  omega

lemma cell_interval_point (S : Stage) (x : S.Sample r) (v : Fin S.N) :
    x.1.val * S.span < S.point x v ∧ S.point x v ≤ x.1.val * S.span + S.span :=
  cell_interval x.2.isLt v.isLt

lemma assemble_point (u : S.Sample r → Word) (x : S.Sample r) (v : Fin S.N) :
    S.assemble u (S.point x v) = u x v.val :=
  (S.coord_injective r).extend_apply (fun z => u z.1 z.2.val) 0 (x,v)

lemma assemble_covered (u : S.Sample r → Word) : S.Covered r (S.assemble u) := by
  intro n hn
  by_contra h
  exact hn (Function.extend_apply' (f := S.coord) (fun z : S.Sample r × Fin S.N =>
    u z.1 z.2.val) 0 n h)

namespace Frame

lemma covers (f : S.Frame r) {n : ℕ} (hn : 0 < n)
    (hl : S.Y ≤ (n:ℝ) * S.radius r) (hu : (n:ℝ) ≤ S.Y * S.radius r) :
    ∃ z : S.Sample r × Fin S.N, S.coord z = n := by
  let k := (n-1) / S.N
  let v : Fin S.N := ⟨(n-1) % S.N, Nat.mod_lt _ f.Npos⟩
  let i := k / S.Q
  let u : Fin S.Q := ⟨k % S.Q, Nat.mod_lt _ f.Qpos⟩
  have he : (i*S.Q + u.val)*S.N + 1 + v.val = n := by
    have h₁ : i*S.Q + u.val = k := Nat.div_add_mod' _ _
    rw [h₁]
    have h₂ : k*S.N + v.val = n-1 := Nat.div_add_mod' _ _
    omega
  have hr := cell_interval (i := i) u.isLt v.isLt
  rw [he] at hr
  have h₁ : (i:ℝ) * S.span ≤ n := by exact_mod_cast hr.1.le
  have h₂ : (n:ℝ) ≤ (i:ℝ)*S.span + S.span := by exact_mod_cast hr.2
  have hi : i ∈ S.cells r := (f.mem i).mpr ⟨h₁.trans hu, hl.trans
    (mul_le_mul_of_nonneg_right h₂ (zero_le_one.trans f.rad_one))⟩
  exact ⟨((⟨i,hi⟩,u),v),he⟩

lemma covers_window (f : S.Frame r) {a : Word} (ha : InWindow S.Y (r+S.ξ) a) :
    S.Covered r a := by
  intro n hn
  obtain ⟨hl,hu⟩ := ha n hn
  have hn' : 0 < n := by
    by_contra! hz
    rw [show n = 0 by omega, Nat.cast_zero, zero_mul] at hl
    exact f.Ypos.not_ge hl
  exact f.covers hn' hl hu

lemma assemble_window (f : S.Frame r) (u : S.Sample r → Word) :
    InWindow S.Y (r+2*S.ξ) (S.assemble u) := by
  intro n hn
  obtain ⟨z,rfl⟩ := assemble_covered u n hn
  obtain ⟨hl,hu⟩ := S.cell_interval_point z.1 z.2
  exact f.enlarged z.1.1.property hl.le hu

end Frame

lemma assemble_aligned {W : Waves} {K : ℝ} {u : S.Sample r → Word}
    (hW : Relative W) (hK : 0 ≤ K) (hu : ∀ x, W.Scaled K (u x)) :
    W.Aligned S.N K (S.assemble u) := by
  refine ⟨hK, ?_, ?_⟩
  · by_contra hn
    obtain ⟨z,hz⟩ := assemble_covered u 0 hn
    have h := (S.point_bounds z.1 z.2).1
    change S.point z.1 z.2 = 0 at hz
    omega
  intro i
  rw [Nat.add_mul, one_mul]
  by_cases hi : ∃ x : S.Sample r, S.block x = i
  · obtain ⟨x,rfl⟩ := hi
    have he : cut (S.block x * S.N) (S.block x * S.N + S.N) (S.assemble u) =
        plant (S.block x * S.N) S.N (u x) := by
      funext n
      by_cases hn : S.block x * S.N < n ∧ n ≤ S.block x * S.N + S.N
      · let v : Fin S.N := ⟨n - S.block x * S.N - 1, by omega⟩
        have hv : S.point x v = n := by unfold point start; dsimp [v]; omega
        simp only [cut, plant, ite_eq_left hn]
        have he := assemble_point u x v
        rw [hv] at he
        exact he
      simp [cut, plant, hn]
    rw [he]
    exact hW.plant_scaled _ _ (hu x)
  · have he : cut (i*S.N) (i*S.N + S.N) (S.assemble u) = 0 := by
      funext n
      by_cases hn : i*S.N < n ∧ n ≤ i*S.N + S.N
      · simp only [cut, ite_eq_left hn, Pi.zero_apply]
        by_contra h
        obtain ⟨z,hz⟩ := assemble_covered u n h
        change S.block z.1 * S.N + 1 + z.2.val = n at hz
        exact hi ⟨z.1, (digits (i := S.block z.1) (j := i) (v := n - i*S.N - 1)
          z.2.isLt (by omega) (by omega)).1⟩
      simp [cut, hn]
    rw [he]
    exact Waves.Scaled.zero W K

end Chowla.Raise.Stage
end
end

-- Chowla.Raising.Residue
noncomputable section
noncomputable section
open Finset

namespace Chowla.Raise
open Levels Entropy Entropy.Row

def lifted {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (p : ℕ) (a : Word) : Word :=
  fun n => if p ∣ n then (p:ℂ) * (rot p * a (n / p)) else 0

namespace Stage.Valid

variable {S : Stage} {r : ℝ} (h : S.Valid)

def residue (p : S.P) (x : S.Sample r) : Fin p.val :=
  ⟨(p.val - S.start x % p.val) % p.val, Nat.mod_lt _ (h.prime _ p.property).pos⟩

def offset (p : S.P) (x : S.Sample r) : ℕ := (S.start x + (h.residue p x).val) / p.val

def raw {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (a : Word) (p : S.P) (x : S.Sample r) : Word :=
  fun t => rot p.val * a (h.offset p x + t)

lemma divisible (p : S.P) (x : S.Sample r) :
    p.val ∣ S.start x + (h.residue p x).val := by
  have he : S.start x + (h.residue p x).val ≡
      S.start x % p.val + (p.val - S.start x % p.val) [MOD p.val] :=
    (Nat.mod_modEq _ _).symm.add (Nat.mod_modEq _ _)
  rw [Nat.add_sub_of_le (Nat.mod_lt _ (h.prime _ p.property).pos).le] at he
  exact Nat.modEq_zero_iff_dvd.mp (he.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))

lemma offset_pos (p : S.P) (x : S.Sample r) : 0 < h.offset p x :=
  Nat.div_pos (Nat.le_of_dvd (by unfold start; omega) (h.divisible p x))
    (h.prime _ p.property).pos

lemma residue_iff (p : S.P) (x : S.Sample r) (v : Fin S.N) :
    p.val ∣ S.point x v ↔ v.val % p.val = (h.residue p x).val := by
  have hd := Nat.modEq_zero_iff_dvd.mpr (h.divisible p x)
  have he : p.val ∣ S.point x v ↔ v.val ≡ (h.residue p x).val [MOD p.val] := by
    constructor
    · intro hv
      exact Nat.ModEq.add_left_cancel' (S.start x) ((Nat.modEq_zero_iff_dvd.mpr hv).trans hd.symm)
    · intro hv
      exact Nat.modEq_zero_iff_dvd.mp ((hv.add_left _).trans hd)
  rwa [Nat.ModEq, Nat.mod_eq_of_lt (h.residue p x).isLt] at he

lemma div_point (p : S.P) (x : S.Sample r) (v : Fin S.N)
    (hv : p.val ∣ S.point x v) :
    S.point x v / p.val = h.offset p x + v.val / p.val := by
  have he : S.point x v = p.val * (h.offset p x + v.val / p.val) := by
    rw [Nat.mul_add, offset, Nat.mul_div_cancel' (h.divisible p x),
      ← (h.residue_iff p x v).mp hv, Nat.add_assoc, Nat.mod_add_div]
    rfl
  rw [he, Nat.mul_div_cancel_left _ (h.prime _ p.property).pos]

lemma response_raw {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (p : S.P) (x : S.Sample r) (v : Fin S.N) (a : Word) :
    response (h.residue p) (h.raw a p) x v = lifted p.val a (S.point x v) := by
  by_cases hv : p.val ∣ S.point x v
  · simp [response, raw, lifted, spike, hv, (h.residue_iff p x v).mp hv, h.div_point p x v hv]
  · simp [response, lifted, spike, hv, mt (h.residue_iff p x v).mpr hv]

include h in
lemma index_lt (p : S.P) (v : Fin S.N) : v.val / p.val < S.h := by
  rw [Nat.div_lt_iff_lt_mul (h.prime _ p.property).pos, Nat.mul_comm]
  exact v.isLt.trans_le (Nat.mul_le_mul_right _ (h.lower _ p.property))

lemma residue_bijective (i : S.cells r) :
    Function.Bijective (fun j : Fin S.Q => fun p : S.P => h.residue p (i,j)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, Fintype.card_congr (Equiv.ofBijective _ (Erase.residues_bijective h.prime))⟩
  intro u v he
  apply (Erase.residues_bijective h.prime).injective
  funext p
  apply Fin.ext
  have hu := Nat.modEq_zero_iff_dvd.mpr (h.divisible p (i,u))
  have hv := Nat.modEq_zero_iff_dvd.mpr (h.divisible p (i,v))
  have he' : h.residue p (i,u) = h.residue p (i,v) := congrFun he p
  rw [he'] at hu
  have h₁ := Nat.ModEq.add_right_cancel' _ (hu.trans hv.symm)
  have h₂ := Nat.ModEq.add_right_cancel' 1 h₁
  have h₃ := Nat.ModEq.cancel_right_of_coprime (h.coprime _ p.property) h₂
  exact Nat.ModEq.add_left_cancel' (i.val * S.Q) h₃

end Stage.Valid

namespace Stage.Frame

variable {S : Stage} {r : ℝ}

lemma residue_atom (f : S.Frame r) (b : ∀ p : S.P, Fin p.val) :
    atom (S.prob r) (fun x p => f.residue p x) b =
      1 / Fintype.card (∀ p : S.P, Fin p.val) := by
  have hc : Fintype.card (Fin S.Q) = Fintype.card (∀ p : S.P, Fin p.val) :=
    Fintype.card_congr (Equiv.ofBijective _ (Erase.residues_bijective f.prime))
  rw [atom, Fintype.sum_prod_type]
  calc
    _ = ∑ i : S.cells r, (1 / (i.val:ℝ)) / S.total r * (Fintype.card (Fin S.Q) : ℝ)⁻¹ := by
      refine sum_congr rfl fun i _ => ?_
      let g := fun j : Fin S.Q => fun p : S.P => f.residue p (i,j)
      have hg : Function.Bijective g := f.residue_bijective i
      obtain ⟨j,rfl⟩ := hg.surjective b
      change (∑ u, if g u = g j then S.prob r (i,u) else 0) = _
      simp only [hg.injective.eq_iff, sum_ite_eq', mem_univ, ite_true]
      rfl
    _ = _ := by
      rw [← sum_mul, ← sum_div, sum_coe_sort (S.cells r) (fun i => 1 / (i:ℝ)), hc]
      change S.total r / S.total r * _ = _
      rw [div_self f.total_pos.ne', one_mul, one_div]

end Stage.Frame
end Chowla.Raise
end
end

-- Chowla.Raising.Freeze
/-! # Restoring harmonic weights from a uniform block average -/

noncomputable section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace Chowla.Raise
open Levels Levels.Harmonic Entropy Entropy.Row

/-- Harmonic integral with the conventional zero term at the origin. -/
def harmonic (a : Word) : ℂ := ∑' n : ℕ, a n / (n:ℂ)

namespace Stage

variable (S : Stage) {r : ℝ}

/-- Correction from the reciprocal weight at the cell boundary to the true weight. -/
def ratio (x : S.Sample r) (v : Fin S.N) : ℝ :=
  (x.1.val:ℝ) * S.span / S.point x v

/-- Product expectation over the cells, blocks and sites, with the total
reciprocal mass put back. -/
def integral (g : S.Sample r → Fin S.N → ℂ) : ℂ :=
  (S.total r : ℂ) * cav (S.prob r) (fun x => cav (uniformLaw _) (g x))

/-- Expectation over blocks only. -/
def blockIntegral (g : S.Sample r → ℂ) : ℂ := (S.total r : ℂ) * cav (S.prob r) g

variable {S}

namespace Frame

lemma ratio_error (f : S.Frame r) (x : S.Sample r) (v : Fin S.N) :
    |S.ratio x v - 1| ≤ S.drift := by
  have h₁ : (x.1.val:ℝ) * S.span < S.point x v := by
    exact_mod_cast (S.cell_interval_point x v).1
  have h₂ : (S.point x v:ℝ) ≤ (x.1.val:ℝ) * S.span + S.span := by
    exact_mod_cast (S.cell_interval_point x v).2
  have hp : 0 < (S.point x v:ℝ) := lt_of_le_of_lt (by positivity) h₁
  rw [ratio, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((div_le_one hp).mpr h₁.le))]
  rw [sub_le_comm, le_div_iff₀ hp]
  have hl := (f.span_relative x.1.property).trans (mul_le_mul_of_nonneg_left h₁.le f.drift_pos.le)
  linarith

lemma coefficient (f : S.Frame r) (x : S.Sample r) (v : Fin S.N) :
    S.total r * S.prob r x * uniformLaw (Fin S.N) v * S.ratio x v =
      1 / (S.point x v:ℝ) := by
  have hi : (0:ℝ) < x.1.val := Nat.cast_pos.mpr (f.cell_pos x.1.property)
  have ht := f.total_pos
  have hQ : (0:ℝ) < S.Q := Nat.cast_pos.mpr f.Qpos
  have hN : (0:ℝ) < S.N := Nat.cast_pos.mpr f.Npos
  have hp : (0:ℝ) < S.point x v :=
    Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (S.point_bounds x v).1)
  simp only [prob, uniformLaw, ratio, Fintype.card_fin, span, Nat.cast_mul]
  field_simp

lemma harmonic_eq (f : S.Frame r) {a : Word} (ha : S.Covered r a) :
    harmonic a = S.integral (fun x : S.Sample r => fun v =>
      (S.ratio x v:ℂ) * a (S.point x v)) := by
  let g := fun n : ℕ => a n / (n:ℂ)
  have hs : support g ⊆ Set.range (fun z : S.Sample r × Fin S.N => S.coord z) := by
    intro n hn
    exact ha n fun h => hn (by simp [g, h])
  change (∑' n, g n) = _
  rw [← (S.coord_injective r).tsum_eq hs, tsum_fintype, Fintype.sum_prod_type]
  simp only [integral, cav, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun v _ => ?_
  have he := congrArg Complex.ofReal (f.coefficient x v)
  push_cast at he
  change a (S.point x v) / (S.point x v:ℂ) = _
  rw [div_eq_mul_inv, mul_comm, ← one_div, ← he]
  ring

lemma blockIntegral_norm {T : ℝ} (f : S.Frame r) {g : S.Sample r → ℂ}
    (hg : ‖cav (S.prob r) g‖ ≤ T) : ‖S.blockIntegral g‖ ≤ S.total r * T := by
  rw [blockIntegral, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos f.total_pos]
  exact mul_le_mul_of_nonneg_left hg f.total_pos.le

lemma integral_norm {T : ℝ} (f : S.Frame r) {g : S.Sample r → Fin S.N → ℂ}
    (hg : ∀ x v, ‖g x v‖ ≤ T) : ‖S.integral g‖ ≤ S.total r * T := by
  let : Nonempty (Fin S.N) := ⟨⟨0, f.Npos⟩⟩
  refine f.blockIntegral_norm (norm_cav_le f.prob_nonneg f.prob_sum fun x => ?_)
  exact norm_cav_le uniformLaw_nonneg (sum_uniformLaw _) (hg x)

/-- Uniform bounded-integrand error when the reciprocal weight is frozen. -/
lemma freeze {T : ℝ} (f : S.Frame r) {a : Word} (ha : S.Covered r a)
    (hT : ∀ (x : S.Sample r) v, ‖a (S.point x v)‖ ≤ T) :
    ‖harmonic a - S.integral (fun x : S.Sample r => fun v => a (S.point x v))‖ ≤
      S.total r * (S.drift * T) := by
  rw [f.harmonic_eq ha]
  simp only [integral, ← mul_sub, ← cav_sub]
  refine f.integral_norm (g := fun x : S.Sample r => fun v =>
    (S.ratio x v:ℂ) * a (S.point x v) - a (S.point x v)) ?_
  intro x v
  rw [← sub_one_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (f.ratio_error x v) (hT x v) (norm_nonneg _) f.drift_pos.le

/-- Pairing version, allowing the first argument to be an unbounded
divisibility multiplier. -/
lemma freeze_ip {T : ℝ} (f : S.Frame r) {a b : Word}
    (hab : ∀ n, a n ≠ 0 → b n ≠ 0 → ∃ z : S.Sample r × Fin S.N, S.coord z = n)
    (hT : ∀ (x : S.Sample r) v, ‖a (S.point x v)‖ * ‖b (S.point x v)‖ ≤ T) :
    ‖ip a b - S.blockIntegral (fun x : S.Sample r =>
      pair (fun v => a (S.point x v)) (fun v => b (S.point x v)))‖ ≤
      S.total r * (S.drift * T) := by
  have hc : S.Covered r (fun n => a n * conj (b n)) := by
    intro n hn
    exact hab n (fun ha => hn (by simp [ha])) (fun hb => hn (by simp [hb]))
  exact f.freeze hc (fun x v => by simpa only [norm_mul, Complex.norm_conj] using hT x v)

end Frame
end Stage
end Chowla.Raise
end
end

-- Chowla.Raising.Adjoint
noncomputable section
noncomputable section
open Function Finset
open scoped ComplexConjugate

namespace Chowla.Raise

open Levels Levels.Harmonic Levels.Band Entropy.Row

lemma ip_self (a : Word) : ip a a = ((size a ^ 2 : ℝ) : ℂ) := by
  rw [ip, size_sq, cross, Complex.ofReal_tsum]
  exact tsum_congr fun n => by
    rw [term, ← Complex.normSq_apply, Complex.mul_conj, Complex.ofReal_div, Complex.ofReal_natCast]

lemma ip_cav_left {I : Type*} [Fintype I] (w : I → ℝ) (a : I → Word)
    {b : Word} (hb : HasFiniteSupport b) :
    ip (fun n => cav w (fun i => a i n)) b = cav w (fun i => ip (a i) b) := by
  have hs : ∀ i ∈ (univ : Finset I), Summable fun n : ℕ =>
      (w i : ℂ) * (a i n * conj (b n) / (n : ℂ)) :=
    fun i _ => (ip_summable (a i) hb).mul_left _
  simp only [ip, cav, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  exact tsum_congr fun n => by simp only [sum_mul, Finset.sum_div, mul_assoc, mul_div_assoc]

lemma ip_cav_right {I : Type*} [Fintype I] (w : I → ℝ) (a : Word)
    {b : I → Word} (hb : ∀ i, HasFiniteSupport (b i)) :
    ip a (fun n => cav w (fun i => b i n)) = cav w (fun i => ip a (b i)) := by
  have hs : ∀ i ∈ (univ : Finset I), Summable fun n : ℕ =>
      (w i : ℂ) * (a n * conj (b i n) / (n : ℂ)) :=
    fun i _ => (ip_summable a (hb i)).mul_left _
  simp only [ip, cav, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr fun n => ?_
  simp only [map_sum, map_mul, Complex.conj_ofReal, mul_sum, Finset.sum_div]
  exact sum_congr rfl fun _ _ => by ring

def pullRow {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (p : ℕ) (a : Word) : Word :=
  conj (rot p) • dilate p a

@[simp] theorem pullRow_norm {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (p : ℕ) (a : Word) (n : ℕ) :
    ‖pullRow p a n‖ = ‖a (p*n)‖ := by
  simp [pullRow, dilate]

theorem ip_pullRow_self {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (p : ℕ) (a : Word) :
    ip (pullRow p a) (pullRow p a) = ip (dilate p a) (dilate p a) := by
  refine tsum_congr fun n => ?_
  rw [Complex.mul_conj', Complex.mul_conj', pullRow_norm]
  rfl

lemma ip_lifted {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (a : Word) :
    ip (lifted p a) (lifted q a) = ip (pullRow q a) (pullRow p a) := by
  let g := fun n : ℕ => lifted p a n * conj (lifted q a n) / (n:ℂ)
  have hi : Injective (fun m : ℕ => p*q*m) :=
    fun _ _ h => Nat.mul_left_cancel (Nat.mul_pos hp hq) h
  have hs : support g ⊆ Set.range (fun m : ℕ => p*q*m) := by
    intro n hn
    have hd₁ : p ∣ n := by
      by_contra h
      exact hn (by simp [g, lifted, h])
    have hd₂ : q ∣ n := by
      by_contra h
      exact hn (by simp [g, lifted, h])
    obtain ⟨m,hm⟩ := hcop.mul_dvd_of_dvd_of_dvd hd₁ hd₂
    exact ⟨m,hm.symm⟩
  change (∑' n, g n) = _
  rw [← hi.tsum_eq hs, ip]
  refine tsum_congr fun n => ?_
  have h₁ : p ∣ p*q*n := dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have h₂ : q ∣ p*q*n := dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have h₃ : p*q*n/p = q*n := by rw [mul_assoc, Nat.mul_div_cancel_left _ hp]
  have h₄ : p*q*n/q = p*n := by rw [mul_comm p, mul_assoc, Nat.mul_div_cancel_left _ hq]
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [g, lifted, h₁, h₂, ite_true, h₃, h₄, map_mul, map_natCast,
    Nat.cast_mul, pullRow, Pi.smul_apply, smul_eq_mul, starRingEnd_self_apply, dilate]
  field_simp

lemma lifted_window {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] {X Y r ξ : ℝ} {p : ℕ} {a : Word}
    (hξ : 0 ≤ ξ) (hl : Y ≤ (p:ℝ)*X)
    (hu : (p:ℝ)*X ≤ Y * 2^ξ) (ha : InWindow X r a) :
    InWindow Y (r+ξ) (lifted p a) := by
  intro n hn
  have hd : p ∣ n := by
    by_contra h
    exact hn (by simp [lifted,h])
  have hv : a (n / p) ≠ 0 := fun h => hn (by simp [lifted, h])
  obtain ⟨h₁,h₂⟩ := ha _ hv
  have he : (p:ℝ) * ((n/p:ℕ):ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' hd
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  constructor
  · calc
      _ ≤ p * X := hl
      _ ≤ (p:ℝ) * (((n/p:ℕ):ℝ)*2^r) := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)
      _ = (n:ℝ)*2^r := by rw [← mul_assoc, he]
      _ ≤ _ := by
        rw [← mul_assoc]
        exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) hξ)
  · calc
      _ = (p:ℝ)*((n/p:ℕ):ℝ) := he.symm
      _ ≤ p * (X * 2^r) := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)
      _ ≤ Y * 2^ξ * 2^r := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hu (by positivity)
      _ = _ := by ring

lemma dilate_window {X r : ℝ} {p : ℕ} {a : Word}
    (hp : 0 < p) (ha : InWindow X r a) : InWindow (X / p) r (dilate p a) := by
  intro n hn
  obtain ⟨hl,hu⟩ := ha (p*n) hn
  rw [Nat.cast_mul] at hl hu
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  constructor
  · rw [div_le_iff₀ hp']
    exact hl.trans_eq (by ring)
  · rw [div_mul_eq_mul_div, le_div_iff₀ hp', mul_comm]
    exact hu

lemma diagonal_bound {X r K : ℝ} {p : ℕ} {a : Word}
    (hp : 0 < p) (hX : 0 < X) (hr : r ≤ 3) (ha : InWindow X r a)
    (hb : ∀ n, ‖a n‖ ≤ K) :
    ‖ip (dilate p a) (dilate p a)‖ ≤ 64 * K^2 := by
  have hX' : 0 < X / p := div_pos hX (Nat.cast_pos.mpr hp)
  obtain ⟨T,hT,ht⟩ := (dilate_window hp ha).supported64 hX' hr
  rw [ip_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), size_eq_sum ht]
  calc
    _ ≤ ∑ n ∈ T, (1 / (n:ℝ)) * K^2 := by
      refine sum_le_sum fun n _ => ?_
      rw [term, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb _) _)
        (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (by simpa using hT.harmonic) (sq_nonneg _)

end Chowla.Raise
end
end

-- Chowla.Levels.Final
noncomputable section
noncomputable section

namespace Chowla.Levels.Harmonic
variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]
open Band

def Raising (W : Waves) (P : Finset ℕ) (J H B : ℕ) (Z δ z : ℝ) : Prop :=
  ∀ (j : ℕ), j+1 < J → ∀ {r k : ℝ} {a : Word},
    1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) →
    InWindow (Z * (B:ℝ)^j) r a → W.Aligned (H * B^j) k a →
    ∃ c : Word, InWindow (Z * (B:ℝ)^(j+1)) (r + 2 * δ^10) c ∧
      W.Aligned (H * B^(j+1)) (2*k) c ∧
      |size c ^ 2 - size (U P a) ^ 2| +
      ‖ip a (U P c) - ((size (U P a) ^ 2 : ℝ) : ℂ)‖ +
      max 0 (size (U P c) ^ 2 - size (U P a) ^ 2) ≤ Real.exp (-z / 2)

def Terminal (W : Waves) (P Q : Finset ℕ) (J H B : ℕ) (Z z R C : ℝ) : Prop :=
  ∀ {r k : ℝ} {a : Word}, 1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) →
    InWindow (Z * (B:ℝ)^(J-1)) r a → W.Aligned (H * B^(J-1)) k a →
    ‖ip (fun n => (F P (mark Q) J n : ℂ)) a‖ ≤ C * Real.exp (-Real.sqrt R)

variable {ι κ : Type*} {A Q : Finset ℕ} {s : Finset ι} {t : Finset κ}
variable {P : ι → Finset ℕ} {Qs : κ → Finset ℕ}
variable {W : Waves} {J H : ℕ} {Z δ z R C : ℝ}

theorem Partition.localEstimates (hQ : Partition Q t Qs)
    {D : Finset ℕ} {B : ℕ} (hB : 0 < B) (hJ : 2 ≤ J)
    (hraise : Raising W D J H B Z δ z)
    (hend : ∀ l ∈ t, Terminal W D (Qs l) J H B Z z R C) :
    LocalEstimates (W.levelCost H B) D Q J Z B δ z R C where
  raise := by
    intro j r k a hj hj' hr hr' hk hk' ha hka
    cases j with
    | zero => omega
    | succ j =>
      have hb : 0 < (B:ℝ) := by exact_mod_cast hB
      rw [center_succ hb] at ha
      rw [center_succ hb]
      exact hraise j hj' hr hr' hk hk' ha hka
  terminal := by
    intro r k a hr hr' hk hk' ha hka _
    have hb : 0 < (B:ℝ) := by exact_mod_cast hB
    have hsub : J-1+1 = J := Nat.sub_add_cancel (by omega)
    have hc : center Z B J = Z * (B:ℝ)^(J-1) := by
      conv_lhs => rw [← hsub]
      rw [center_succ hb]
    have hc' : W.Aligned (H * B^(J-1)) k a := by
      rw [← hsub] at hka
      exact hka
    rw [hc] at ha
    exact hQ.merge_terminal D J ha.finite fun l hl => hend l hl hr hr' hk hk' ha hc'

omit σ₀ in
theorem Partition.band_subset (h : Partition A s P) {i : ι} (hi : i ∈ s) : P i ⊆ A := by
  rw [← h.cover]
  exact fun p hp => Finset.mem_biUnion.mpr ⟨i,hi,hp⟩

omit σ₀ in
theorem Partition.band_nonempty (h : Partition A s P) {i : ι} (hi : i ∈ s) :
    (P i).Nonempty := by
  have hm := h.positive i hi
  by_contra he
  simp [Finset.not_nonempty_iff_eq_empty.mp he, mass] at hm

theorem Partition.initial_aligned (hfirst : Partition A s P) (hsecond : Partition Q t Qs)
    {B : ι → ℕ} (hH : 0 < H) (hZ : 0 < Z)
    (hact : Acts A) (hA : ∀ p ∈ A, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hdis : Disjoint A Q) (hmass : 2 ≤ mass Q)
    (hB : ∀ i ∈ s, 0 < B i)
    (hband : ∀ i ∈ s, ∀ p ∈ P i, (B i:ℝ) ≤ p ∧ (p:ℝ) ≤ (B i:ℝ) * (2:ℝ)^(δ^10))
    (hraise : ∀ i ∈ s, Raising W (P i) J H (B i) Z δ z)
    (hend : ∀ i ∈ s, ∀ l ∈ t, Terminal W (P i) (Qs l) J H (B i) Z z R C)
    (hJ : 2 ≤ J) (hδ : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / δ)
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R) (hC : C ≤ 1 / δ)
    {d : Word} (hd : InWindow Z 2 d) (hk : W.Aligned H 1 d) :
    (ip (fun n => (signalAt n * mark A n * mark Q n)) d).re < δ / 2 := by
  have hlarge : Large J (1/δ) := ⟨hJ,hδ⟩
  have hpos : 0 < δ := by
    simpa only [schedule, one_div, inv_inv] using hlarge.regular.delta_pos
  have hsmall : δ ≤ 1 / 200 := by
    simpa only [schedule, one_div, inv_inv] using hlarge.regular.delta_small
  have he : (2:ℝ) ^ (δ^10) ≤ 2 := by
    have hpow : δ^10 ≤ 1 := pow_le_one₀ hpos.le (by linarith)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hpow
  have hp (i : ι) (hi : i ∈ s) (p : ℕ) (hp : p ∈ P i) : Nat.Prime p :=
    hA p (hfirst.band_subset hi hp)
  refine hfirst.initial (Q := Q) (cost := fun i => W.levelCost H (B i))
    (B := fun i => (B i:ℝ)) ?_ ?_
    (fun i hi => hsecond.localEstimates (hB i hi) hJ (hraise i hi) (hend i hi))
    hJ hδ hz hR hC hd ?_
  · intro i hi
    refine W.levelCost_rules hH (hB i hi) (hp i hi) (hfirst.band_nonempty hi) ?_
    intro p hmem
    have hupper := (hband i hi p hmem).2.trans
      (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
    rw [mul_comm] at hupper
    exact_mod_cast hupper
  · intro i hi
    exact ⟨fun p h => hact p (hfirst.band_subset hi h),hp i hi,hQ,Disjoint.mono_left (hfirst.band_subset hi) hdis,hmass,
      hZ,by exact_mod_cast hB i hi,hband i hi⟩
  · intro i hi
    simpa only [Waves.levelCost, pow_zero, mul_one] using hk

theorem terminal_of_sliding {D E : Finset ℕ} {B : ℕ} {ε : ℝ}
    (hH : 0 < H) (hB : 0 < B)
    (hY : 32*(↑(H*B^(J-1)):ℝ) ≤ Z * (B:ℝ)^(J-1))
    (he : 0 ≤ ε) (hε : 384 * Real.exp (Real.sqrt z) * ε ≤ C * Real.exp (-Real.sqrt R))
    (hs : Sliding.Estimate W (fun n => (F D (mark E) J n : ℂ))
      (Z * (B:ℝ)^(J-1)) (3*(H*B^(J-1))) ε) :
    Terminal W D E J H B Z z R C := by
  intro r k a _ hr _ hk ha hka
  exact (hs.aligned (by positivity) hY he hka hr ha).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) he).trans hε)

theorem terminal_of_power {D E : Finset ℕ} {B : ℕ} {η : ℝ}
    (hH : 0 < H) (hB : 0 < B) (hZ : 32*(H:ℝ) ≤ Z) (hC : 0 ≤ C)
    (hR : z ≤ R) (hp : 2*Real.sqrt R ≤ η * Real.log (B:ℝ))
    (hs : Sliding.Estimate W (fun n => (F D (mark E) J n : ℂ))
      (Z * (B:ℝ)^(J-1)) (3*(H*B^(J-1))) (C * (B:ℝ)^(-η))) :
    Terminal W D E J H B Z z R (384*C) := by
  have hb : 0 < (B:ℝ) := by exact_mod_cast hB
  refine @terminal_of_sliding _ σ₀ W J H Z z R (384*C) D E B (C * (B:ℝ)^(-η))
    hH hB ?_ (by positivity) ?_ hs
  · push_cast
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hZ (by positivity)
  · have he : Real.sqrt z + Real.log (B:ℝ) * -η ≤ -Real.sqrt R := by
      linarith [Real.sqrt_le_sqrt hR]
    rw [Real.rpow_def_of_pos hb]
    calc
      _ = 384 * C * Real.exp (Real.sqrt z + Real.log (B:ℝ) * -η) := by
        rw [Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)

theorem Partition.last_length (hfirst : Partition A s P) (hsecond : Partition Q t Qs)
    {B : ι → ℕ} {η : ℝ} (hH : 0 < H) (hZ : 32*(H:ℝ) ≤ Z)
    (hact : Acts A) (hA : ∀ p ∈ A, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hdis : Disjoint A Q) (hmass : 2 ≤ mass Q)
    (hB : ∀ i ∈ s, 0 < B i)
    (hband : ∀ i ∈ s, ∀ p ∈ P i, (B i:ℝ) ≤ p ∧ (p:ℝ) ≤ (B i:ℝ) * (2:ℝ)^(δ^10))
    (hraise : ∀ i ∈ s, Raising W (P i) J H (B i) Z δ z)
    (hslide : ∀ i ∈ s, ∀ l ∈ t, Sliding.Estimate W
      (fun n => (F (P i) (mark (Qs l)) J n : ℂ))
      (Z * (B i:ℝ)^(J-1)) (3*(H*B i^(J-1))) (C * (B i:ℝ)^(-η)))
    (hJ : 2 ≤ J) (hδ : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / δ)
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R)
    (hC : 0 ≤ C) (hc : 384*C ≤ 1 / δ)
    (hp : ∀ i ∈ s, 2*Real.sqrt R ≤ η * Real.log (B i:ℝ)) :
    best W (fun n => (signalAt n * mark A n * mark Q n)) Z H 2 < δ := by
  have hy : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  have hlarge : Large J (1/δ) := ⟨hJ,hδ⟩
  have hpos : 0 < δ := by
    simpa only [schedule, one_div, inv_inv] using hlarge.regular.delta_pos
  refine lt_of_le_of_lt (best_le ?_) (show δ/2 < δ by linarith)
  intro d hd hk
  exact (hfirst.initial_aligned hsecond hH hy hact hA hQ hdis hmass hB hband hraise
    (fun i hi l hl => terminal_of_power hH (hB i hi) hZ hC hR (hp i hi) (hslide i hi l hl))
    hJ hδ hz hR hc hd hk).le

end Chowla.Levels.Harmonic
end
end

-- Chowla.Ladder.Raise
noncomputable section
noncomputable section

namespace Chowla.Ladder

open Levels Levels.Harmonic Levels.Band

def Raised (W : Waves) (P : Finset ℕ) (X Y : ℝ) (h N : ℕ) (ξ z : ℝ) : Prop :=
  ∀ {r k : ℝ} {a : Word}, 1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) →
    InWindow X r a → W.Aligned h k a → ∀ {φ₀ : ℕ → ℂ} [_σ : Chowla.SignalOn φ₀],
    ∃ c : Word, InWindow Y (r + 2 * ξ) c ∧ W.Aligned N (2*k) c ∧
      |size c ^ 2 - size (U P a) ^ 2| +
      ‖ip a (U P c) - ((size (U P a) ^ 2 : ℝ) : ℂ)‖ +
      max 0 (size (U P c) ^ 2 - size (U P a) ^ 2) ≤ Real.exp (-z / 2)

def NormBound (f : Word) : Prop :=
  ∀ S : Finset ℕ, Window S 256 → ∑ n ∈ S, ‖f n‖ ^ 2 / (n:ℝ) ≤ 100

theorem raising_of_raised {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] {W : Waves} {P : Finset ℕ} {J H B : ℕ} {Z δ z : ℝ}
    (h : ∀ j : ℕ, j+1 < J →
      Raised W P (Z * (B:ℝ)^j) (Z * (B:ℝ)^(j+1)) (H * B^j) (H * B^(j+1)) (δ^10) z) :
    Raising W P J H B Z δ z := by
  intro j hj r k a hr hr₁ hk hk₁ ha hw
  exact h j hj hr hr₁ hk hk₁ ha hw (_σ := σ₀)

end Chowla.Ladder
end
end

-- Chowla.Ladder.Norm
/-! # Uniform harmonic estimates in the ladder -/

noncomputable section
noncomputable section

open scoped ComplexConjugate

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

variable {S : Finset ℕ} {d m j : ℕ}

/-- Split an interval at its dyadic boundaries. Every shell contributes
at most one and the leftmost integer contributes at most one. -/
theorem dyadic_harmonic (hm : 0 < m)
    (hs : ∀ n ∈ S, m ≤ n ∧ n ≤ 2^j * m) :
    ∑ n ∈ S, 1 / (n:ℝ) ≤ (j:ℝ)+1 := by
  induction j generalizing S with
  | zero =>
    have hsub : S ⊆ {m} := by
      intro n hn
      have h := hs n hn
      simp only [pow_zero,one_mul] at h
      exact Finset.mem_singleton.mpr (le_antisymm h.2 h.1)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    rw [Finset.sum_singleton, Nat.cast_zero, zero_add]
    exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (by exact_mod_cast hm : (1:ℝ) ≤ m) |>.trans_eq (by norm_num)
  | succ j ih =>
    let a := 2^j * m
    let T := S.filter (fun n => a < n)
    have hsub : T ⊆ Finset.Ioc a (2*a) := by
      intro n hn
      obtain ⟨h₀,h₁⟩ := Finset.mem_filter.mp hn
      refine Finset.mem_Ioc.mpr ⟨h₁,?_⟩
      simpa only [a,pow_succ',mul_assoc] using (hs n h₀).2
    have hcard : T.card ≤ a := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Ioc] at this
      omega
    have hpos : 0 < (a:ℝ) := by unfold a; positivity
    have hhi : ∑ n ∈ T, 1 / (n:ℝ) ≤ 1 := by
      calc
        _ ≤ ∑ _ ∈ T, 1 / (a:ℝ) := Finset.sum_le_sum fun n hn =>
          one_div_le_one_div_of_le hpos (by exact_mod_cast (Finset.mem_filter.mp hn).2.le)
        _ = (T.card:ℝ) / a := by simp [div_eq_mul_inv]
        _ ≤ 1 := (div_le_one hpos).mpr (by exact_mod_cast hcard)
    have hlo : ∑ n ∈ S.filter (fun n => ¬ a < n), 1 / (n:ℝ) ≤ (j:ℝ)+1 := by
      apply ih
      intro n hn
      obtain ⟨h₀,h₁⟩ := Finset.mem_filter.mp hn
      exact ⟨(hs n h₀).1,le_of_not_gt h₁⟩
    rw [← Finset.sum_filter_add_sum_filter_not S (fun n => a < n),Nat.cast_succ]
    change (∑ n ∈ T, 1 / (n:ℝ)) + _ ≤ _
    linarith

theorem window_harmonic (hs : Window S (2^j)) :
    ∑ n ∈ S, 1 / (n:ℝ) ≤ (j:ℝ)+1 := by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,Finset.sum_empty]
    positivity
  · exact dyadic_harmonic (hs.positive _ (S.min'_mem h))
      (fun n hn => ⟨S.min'_le n hn,hs.ratio n hn _ (S.min'_mem h)⟩)

/-- Multiples of d inherit the same multiplicative diameter after division. -/
theorem window_multiples (hs : Window S (2^j)) (hd : 0 < d) :
    ∑ n ∈ S, (if d ∣ n then (1:ℝ) else 0) / (n:ℝ) ≤ ((j:ℝ)+1) / d := by
  let T := S.filter (fun n => d ∣ n)
  let V := T.image (fun n => n / d)
  have he (n : ℕ) (hn : n ∈ T) : d * (n/d) = n :=
    Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
  have hinj : Set.InjOn (fun n => n/d) (↑T) := by
    intro n hn m hm hnm
    change n/d = m/d at hnm
    rw [← he n hn,← he m hm,hnm]
  have hv : Window V (2^j) := by
    constructor
    · intro n hn
      obtain ⟨n,hnt,rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hn₀,hn₁⟩ := Finset.mem_filter.mp hnt
      exact Nat.div_pos (Nat.le_of_dvd (hs.positive n hn₀) hn₁) hd
    · intro n hn m hm
      obtain ⟨n,hnt,rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨m,hmt,rfl⟩ := Finset.mem_image.mp hm
      apply le_of_mul_le_mul_left _ hd
      rw [he n hnt,mul_left_comm,he m hmt]
      exact hs.ratio _ (Finset.mem_filter.mp hnt).1 _ (Finset.mem_filter.mp hmt).1
  calc
    _ = ∑ n ∈ T, 1 / (n:ℝ) := by simp [T,Finset.sum_filter,ite_div]
    _ = (∑ n ∈ V, 1 / (n:ℝ)) / d := by
      rw [Finset.sum_div, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [← div_mul_eq_div_div]
      have hn' : (n:ℝ) = (↑(n/d):ℝ) * d := by exact_mod_cast (he n hn).symm.trans (mul_comm ..)
      rw [hn']
    _ ≤ _ := div_le_div_of_nonneg_right (window_harmonic hv) (Nat.cast_nonneg _)

theorem size_sq_le_five {a : Word} (ha : Supported a 16) (hu : ∀ n, ‖a n‖ ≤ 1) :
    size a ^ 2 ≤ 5 := by
  obtain ⟨S,h,hs⟩ := ha
  rw [size_eq_sum hs]
  refine le_trans (Finset.sum_le_sum (g := fun n : ℕ => 1/(n:ℝ)) ?_) ?_
  · intro n _
    rw [term,← Complex.normSq_apply,Complex.normSq_eq_norm_sq]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) (hu n)) (Nat.cast_nonneg _)
  · have ht := window_harmonic (j := 4) h
    norm_num at ht
    simpa only [one_div] using ht

theorem NormBound.le_ten {f a : Word} (hf : NormBound f) (ha : Supported a 256) :
    ‖ip f a‖ ≤ 10 * size a := by
  obtain ⟨S,h,hs⟩ := ha
  have he : ip f a = ∑ n ∈ S, f n * conj (a n) / (n:ℂ) :=
    tsum_eq_sum fun n hn => by simp [hs n hn]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  have hsq : (∑ n ∈ S, ‖f n * conj (a n) / (n:ℂ)‖)^2 ≤
      (∑ n ∈ S, ‖f n‖^2 / (n:ℝ)) * size a ^ 2 := by
    rw [size_eq_sum hs]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun _ _ => by positivity)
      (fun n _ => term_nonneg _ n) ?_
    intro n _
    rw [term,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,norm_div,norm_mul,
      Complex.norm_natCast,Complex.norm_conj,div_pow,mul_pow,div_mul_div_comm,sq (n:ℝ)]
  have hb := hsq.trans (mul_le_mul_of_nonneg_right (hf S h) (sq_nonneg _))
  nlinarith only [hb,size_nonneg a]

end Chowla.Ladder
end
end

-- Chowla.Ladder.Parameters
/-! # Explicit errors and budgets during one length change -/

noncomputable section
noncomputable section

namespace Chowla.Ladder

def z (δ : ℝ) : ℝ := (1/δ)^100
def width (δ : ℝ) : ℝ := δ^4
def goal (δ : ℝ) : ℝ := Real.exp (-z δ / 2)
def loss (δ : ℝ) : ℝ := Real.exp (-z δ / 3)
def steps (δ : ℝ) : ℕ := ⌈6000/(δ^2)⌉₊
def cost (i : ℕ) : ℝ := 7^i
def radius (s δ : ℝ) (i : ℕ) : ℝ := s + i * (3*width δ)
def target (s δ : ℝ) : ℝ := s + 100000*δ^2

structure Small (δ : ℝ) : Prop where
  pos : 0 < δ
  upper : δ ≤ 1/1000

theorem cost_succ (i : ℕ) : cost (i+1) = 7 * cost i := pow_succ' _ _
theorem cost_one (i : ℕ) : 1 ≤ cost i := one_le_pow₀ (by norm_num)
theorem width_nonneg (δ : ℝ) : 0 ≤ width δ := by unfold width; positivity
theorem goal_pos (δ : ℝ) : 0 < goal δ := Real.exp_pos _
theorem loss_pos (δ : ℝ) : 0 < loss δ := Real.exp_pos _
theorem radius_succ (s δ : ℝ) (i : ℕ) : radius s δ (i+1) = radius s δ i + 3*width δ := by
  unfold radius
  push_cast
  ring
theorem radius_lower (s δ : ℝ) (i : ℕ) : s ≤ radius s δ i :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (width_nonneg δ)))

namespace Small

variable {δ : ℝ} (h : Small δ)
include h

theorem le_one : δ ≤ 1 := by linarith [h.upper]
theorem inv_large : 1000 ≤ 1/δ := (le_div_iff₀ h.pos).mpr (by linarith [h.upper])
theorem inv_one : 1 ≤ 1/δ := by linarith [h.inv_large]
theorem sq_le : δ^2 ≤ δ := by nlinarith [h.pos,h.le_one]
theorem square_small : δ^2 ≤ 1/1000000 := by nlinarith [h.pos,h.upper]
theorem width_sq : width δ ≤ δ^2 :=
  pow_le_pow_of_le_one h.pos.le h.le_one (by norm_num : 2 ≤ 4)
theorem width_one : width δ ≤ 1 := h.width_sq.trans (h.sq_le.trans h.le_one)

omit h in
theorem z_nonneg (δ : ℝ) : 0 ≤ z δ := by unfold z; positivity

omit h in
theorem sqrt_z (δ : ℝ) : Real.sqrt (z δ) = (1/δ)^50 := by
  have he : z δ = ((1/δ)^50)^2 := by unfold z; ring
  rw [he,Real.sqrt_sq (by positivity)]

theorem sqrt_large : 1000 ≤ Real.sqrt (z δ) := by
  rw [sqrt_z δ]
  exact h.inv_large.trans (le_self_pow₀ h.inv_one (by decide))

omit h in
theorem goal_le_loss (δ : ℝ) : goal δ ≤ loss δ :=
  Real.exp_le_exp.mpr (by linarith [z_nonneg δ])

theorem inv_sq_large {m : ℕ} (hm : 2 ≤ m) : 1000000 ≤ (1/δ)^m := by
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000) h.inv_large 2
  exact (show (1000000:ℝ) ≤ 1000^2 by norm_num).trans
    (h₁.trans (pow_le_pow_right₀ h.inv_one hm))

theorem loss_width : loss δ ≤ width δ / 100000 := by
  have hp := h.pos
  have h₁ : 100000 / δ^4 ≤ z δ / 3 := by
    calc
      _ = 100000 * (1/δ)^4 := by field_simp
      _ ≤ (1/δ)^96 * (1/δ)^4 / 3 := by
        have hb : 300000 ≤ (1/δ)^96 := by linarith [h.inv_sq_large (by decide : 2 ≤ 96)]
        linarith [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (1/δ)^4)]
      _ = _ := by unfold z; rw [← pow_add]
  have h₂ := h₁.trans (le_trans (le_add_of_nonneg_right zero_le_one)
    (Real.add_one_le_exp (z δ / 3)))
  rw [loss,neg_div,Real.exp_neg,width,inv_eq_one_div,div_le_div_iff₀
    (Real.exp_pos _) (by norm_num)]
  rw [one_mul,mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < δ^4)).mp h₂

theorem goal_le_width : goal δ ≤ width δ :=
  (goal_le_loss δ).trans (h.loss_width.trans (by linarith [width_nonneg δ]))

theorem loss_small : loss δ ≤ δ/6 := by
  linarith [h.loss_width,h.width_sq,h.sq_le,h.pos]

theorem goal_drop : 2*goal δ ≤ δ^2 / 9000 := by
  linarith [goal_le_loss δ,h.loss_width,h.width_sq,sq_nonneg δ]

theorem budget : 18 * Real.exp (Real.sqrt (z δ)) * goal δ ≤ loss δ := by
  have h₁ : 18 ≤ Real.exp 18 := by linarith [Real.add_one_le_exp 18]
  have h₂ : 18 + Real.sqrt (z δ) + -z δ / 2 ≤ -z δ/3 := by
    nlinarith [h.sqrt_large,Real.sq_sqrt (z_nonneg δ)]
  calc
    _ ≤ Real.exp 18 * Real.exp (Real.sqrt (z δ)) * goal δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le)
        (goal_pos δ).le
    _ = Real.exp (18 + Real.sqrt (z δ) + -z δ / 2) := by
      rw [goal,Real.exp_add,Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr h₂

theorem budget_cost {K : ℝ} (hk : K ≤ Real.exp (Real.sqrt (z δ))) :
    18*K*goal δ ≤ loss δ :=
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num))
    (goal_pos δ).le).trans h.budget

theorem steps_le : (steps δ:ℝ) ≤ 6001 / δ^2 := by
  have hp := h.pos
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 6000/δ^2)).le.trans ?_
  field_simp
  linarith [h.sq_le,h.le_one]

theorem steps_large : 6000 ≤ (steps δ:ℝ) * δ^2 :=
  (div_le_iff₀ (pow_pos h.pos 2)).mp (Nat.le_ceil _)

theorem total_loss {i : ℕ} (hi : i ≤ steps δ) : (i:ℝ)*loss δ ≤ δ/4 := by
  have hp := h.pos
  calc
    _ ≤ (6001/δ^2) * (width δ / 100000) :=
      mul_le_mul ((Nat.cast_le.mpr hi).trans h.steps_le) h.loss_width
        (loss_pos _).le (by positivity)
    _ = 6001/100000 * δ^2 := by unfold width; field_simp
    _ ≤ _ := by linarith [h.sq_le]

theorem radius_le {i : ℕ} (hi : i ≤ steps δ) (s : ℝ) : radius s δ i ≤ target s δ := by
  have hp := h.pos
  unfold radius target
  refine add_le_add_right ?_ s
  calc
    _ ≤ (6001 / δ^2) * (3*width δ) :=
      mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hi).trans h.steps_le)
        (mul_nonneg (by norm_num) (width_nonneg δ))
    _ = 18003*δ^2 := by unfold width; field_simp; ring
    _ ≤ _ := by linarith [sq_nonneg δ]

theorem target_le {s : ℝ} (hs : s ≤ 2) : target s δ ≤ 5/2 := by
  unfold target
  linarith [h.square_small]

theorem cost_le {i : ℕ} (hi : i ≤ steps δ) : cost i ≤ Real.exp (Real.sqrt (z δ)) := by
  have hp := h.pos
  have h₁ : 42007 ≤ (1/δ)^48 := by linarith [h.inv_sq_large (by decide : 2 ≤ 48)]
  have hb : (i:ℝ) * 7 ≤ Real.sqrt (z δ) := by
    rw [sqrt_z δ]
    calc
      _ ≤ (6001/δ^2) * 7 := mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr hi).trans h.steps_le) (by norm_num)
      _ = 42007 * (1/δ)^2 := by field_simp; ring
      _ ≤ (1/δ)^48 * (1/δ)^2 := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = _ := by rw [← pow_add]
  calc
    _ ≤ Real.exp 7 ^ i := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 7]) i
    _ = Real.exp (i*7) := (Real.exp_nat_mul 7 i).symm
    _ ≤ _ := Real.exp_le_exp.mpr hb

end Small
end Chowla.Ladder
end
end

-- Chowla.Ladder.Step
noncomputable section
noncomputable section
open Function
open scoped ComplexConjugate

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

variable {W : Waves} {a b c f : Word} {P Q : Finset ℕ} {X X' Y ξ δ k s r ε : ℝ}
variable {h h' N : ℕ}

theorem pre_lower {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (H : Edge P X Y h N ξ) (ha : InWindow X r a) :
    ∃ y : ℝ, 0 < y ∧ InWindow y (r+ξ) (U P a) := by
  have hx := H.center_pos
  have hy : 0 < Y := by
    obtain ⟨p,hp⟩ := H.nonempty
    have hp' := (H.prime p hp).pos
    have hmul := lt_of_lt_of_le (by positivity : 0 < (p:ℝ)*X) (H.range p hp).2
    exact pos_of_mul_pos_left hmul (by positivity)
  refine ⟨X*(X/Y),by positivity,ha.lower H.prime ?_ (by positivity) H.width⟩
  intro p hp
  obtain ⟨hl,hu⟩ := H.range p hp
  constructor
  · calc
      X = Y * (X/Y) := by field_simp
      _ ≤ (p:ℝ)*X * (X/Y) := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := by ring
  · calc
      _ = (p:ℝ) * X * (X/Y) := by ring
      _ ≤ Y * (2:ℝ)^ξ * (X/Y) := mul_le_mul_of_nonneg_right hu (by positivity)
      _ = _ := by field_simp

theorem ip_sub (f : Word) (ha : HasFiniteSupport a) (hb : HasFiniteSupport b) :
    ip f (a-b) = ip f a - ip f b := by
  unfold ip
  rw [← (ip_summable f ha).tsum_sub (ip_summable f hb)]
  refine tsum_congr fun n => ?_
  simp [mul_sub,sub_div]

variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]

structure Inputs (W : Waves) (f : Word) (P Q : Finset ℕ)
    (X X' Y : ℝ) (h h' N : ℕ) (δ ε : ℝ) : Prop where
  first : Edge P X Y h N (width δ)
  second : Edge Q X' Y h' N (width δ)
  separate : Disjoint P Q
  sign₁ : ∀ p ∈ P, ∀ n, f (p*n) = rot p * f n
  sign₂ : ∀ p ∈ Q, ∀ n, f (p*n) = rot p * f n
  small : Small δ
  h_pos : 0 < h
  h'_pos : 0 < h'
  ε_le : ε ≤ goal δ
  norm : ∀ {a : Word} {k : ℝ}, 1 ≤ k → k ≤ Real.exp (Real.sqrt (z δ)) →
    InWindow X 4 a → W.Aligned h k a → Supported (U P a) 256 →
    (ip f (U P a)).re ≤ 10 * size (U P a) + δ/24
  remove : Removes W f P X h ε
  cross₁ : Removes W f Q X h ε
  cross₂ : Removes W f P X' h' ε
  raise : Raised W P X Y h N (width δ) (z δ)

theorem NormBound.local {f : Word} (hf : NormBound f) (hd : 0 < δ)
    (W : Waves) (P : Finset ℕ) (X : ℝ) (h : ℕ) :
    ∀ {a : Word} {k : ℝ}, 1 ≤ k → k ≤ Real.exp (Real.sqrt (z δ)) →
    InWindow X 4 a → W.Aligned h k a → Supported (U P a) 256 →
    (ip f (U P a)).re ≤ 10 * size (U P a) + δ/24 := by
  intro a k _ _ _ _ ha
  exact ((Complex.re_le_norm _).trans (hf.le_ten ha)).trans (le_add_of_nonneg_right (by positivity))

theorem energy_drop (hd : Small δ) (ha : HasFiniteSupport a)
    (hc : HasFiniteSupport (U P c))
    (hv : δ/30 ≤ size (U P a))
    (he : |size c ^ 2 - size (U P a) ^ 2| +
      ‖ip a (U P c) - ((size (U P a) ^ 2 : ℝ) : ℂ)‖ +
      max 0 (size (U P c) ^ 2 - size (U P a) ^ 2) ≤ goal δ) :
    size (a - U P c) ^ 2 ≤ size a ^ 2 - δ^2 / 1000 := by
  have h₁ := (abs_le.mp (cross_diff_le a hc (size (U P a)^2))).1
  have h₂ : 0 ≤ ‖ip a (U P c) - ((size (U P a) ^ 2 : ℝ) : ℂ)‖ := norm_nonneg _
  have h₃ := le_max_right 0 (size (U P c) ^ 2 - size (U P a) ^ 2)
  have h₄ := le_max_left 0 (size (U P c) ^ 2 - size (U P a) ^ 2)
  have h₅ := abs_nonneg (size c ^ 2 - size (U P a) ^ 2)
  have h₆ := pow_le_pow_left₀ (div_nonneg hd.pos.le (by norm_num)) hv 2
  have hsub := size_sub ha hc 1
  rw [one_smul] at hsub
  linarith only [hsub,h₁,h₂,h₃,h₄,h₅,h₆,he,hd.goal_drop]

namespace Inputs

variable (D : Inputs W f P Q X X' Y h h' N δ ε)
include D

theorem lower_norm (hr : r ≤ 5/2) (hk : 1 ≤ k) (hk' : k ≤ Real.exp (Real.sqrt (z δ)))
    (ha : InWindow X r a) (hc : W.Aligned h k a) (hg : δ/2 ≤ (ip f a).re) :
    δ/30 ≤ size (U P a) := by
  have hx := D.first.center_pos
  have hb := D.remove hk (ha.mono hx (show r ≤ 4 by linarith)) hc
  rw [ip_mark_diff P ha.finite,ip_mark D.first.prime ha.finite D.sign₁] at hb
  have h₁ := (abs_le.mp ((Complex.abs_re_le_norm _).trans hb)).1
  rw [Complex.sub_re] at h₁
  have h₂ : k*ε ≤ δ/12 := by
    calc
      _ ≤ k * goal δ := mul_le_mul_of_nonneg_left D.ε_le (by linarith)
      _ ≤ δ/12 := by
        linarith only [(D.small.budget_cost hk').trans D.small.loss_small,D.small.pos]
  obtain ⟨y,hy,hy'⟩ := pre_lower D.first ha
  have hr' : r + width δ ≤ 4 := by linarith [D.small.width_one]
  have hs : Supported (U P a) 256 := by
    simpa using (hy'.mono hy hr').supported hy (m := 16) (by norm_num)
  have h₃ := D.norm hk hk' (ha.mono hx (by linarith)) hc hs
  linarith [D.small.pos]

theorem new_pair (hk : 1 ≤ k) (hk' : k ≤ Real.exp (Real.sqrt (z δ)))
    (hr : r + 3*width δ ≤ target s δ) (hs : s ≤ 2)
    (hc : InWindow Y (r + 2*width δ) c) (hc' : W.Aligned N (2*k) c)
    (hfail : best W f X' h' (target s δ) < goal δ) :
    (ip f (U P c)).re ≤ loss δ := by
  obtain ⟨hb,hb'⟩ := D.second.lower hc hc'
  have hle : r + 2*width δ + width δ ≤ target s δ := by linarith
  have h₁ := matching D.first D.second D.separate D.sign₁ D.sign₂ D.cross₁ D.cross₂
    (hle.trans ((D.small.target_le hs).trans (by norm_num))) (by linarith : 1 ≤ 2*k) hc hc'
  have h₂ := (Complex.re_le_norm _).trans h₁
  rw [Complex.sub_re] at h₂
  have h₃ := (ip_le_cost_mul_best (f := f) D.h'_pos
    (hb.mono D.second.center_pos hle) hb').trans
    (mul_le_mul_of_nonneg_left hfail.le (by linarith))
  have h₄ := mul_le_mul_of_nonneg_left D.ε_le (by linarith : 0 ≤ 6*(2*k))
  linarith only [h₂,h₃,h₄,D.small.budget_cost hk']

theorem iterate (hs : 1 ≤ s) (hs' : s ≤ 2)
    (hstart : δ ≤ best W f X h s)
    (hfail : best W f X' h' (target s δ) < goal δ)
    (i : ℕ) (hi : i ≤ steps δ) :
    ∃ a : Word, InWindow X (radius s δ i) a ∧ W.Aligned h (cost i) a ∧
      3*δ/4 - i*loss δ ≤ (ip f a).re ∧ size a ^ 2 ≤ 5 - i*(δ^2/1000) := by
  induction i with
  | zero =>
    obtain ⟨a,ha,hk,hg⟩ := exists_gt_of_lt_best
      (lt_of_lt_of_le (show 3*δ/4 < δ by linarith [D.small.pos]) hstart)
    have hv := size_sq_le_five
      ((ha.mono D.first.center_pos hs').supported16 D.first.center_pos) (hk.bound D.h_pos)
    exact ⟨a,by simpa [radius] using ha,by simpa [cost] using hk,
      by simpa using hg.le,by simpa using hv⟩
  | succ i ih =>
    have hi' : i ≤ steps δ := by omega
    obtain ⟨a,ha,hk,hg,hv⟩ := ih hi'
    have h₀ := cost_one i
    have h₁ := D.small.cost_le hi'
    have h₂ := hs.trans (radius_lower s δ i)
    have h₃ := (D.small.radius_le hi' s).trans (D.small.target_le hs')
    have h₄ := D.lower_norm h₃ h₀ h₁ ha hk (by linarith [D.small.total_loss hi'])
    obtain ⟨c,hc,hkc,he⟩ := D.raise h₂ (h₃.trans (by norm_num)) h₀ h₁ ha hk (_σ := σ₀)
    obtain ⟨hb,hkb⟩ := D.first.lower hc hkc
    have hr := D.small.radius_le hi s
    rw [radius_succ] at hr
    have hp := D.new_pair h₀ h₁ hr hs' hc hkc hfail
    have hn := energy_drop D.small ha.finite hb.finite h₄ he
    refine ⟨a - U P c, ?_, ?_, ?_, ?_⟩
    · rw [radius_succ]
      exact (ha.mono D.first.center_pos (by linarith [width_nonneg δ])).sub
        (hb.mono D.first.center_pos (by linarith))
    · rw [cost_succ]
      exact (hk.sub hkb).mono (by linarith)
    · rw [ip_sub f ha.finite hb.finite, Complex.sub_re,Nat.cast_succ]
      linarith
    · rw [Nat.cast_succ]
      linarith

theorem change (hs : 1 ≤ s) (hs' : s ≤ 2) (hstart : δ ≤ best W f X h s) :
    goal δ ≤ best W f X' h' (target s δ) := by
  by_contra! hfail
  obtain ⟨a,_,_,_,hv⟩ := D.iterate hs hs' hstart hfail (steps δ) le_rfl
  linarith [sq_nonneg (size a),D.small.steps_large]

end Inputs
end Chowla.Ladder
end
end

-- Chowla.Ladder.Moments
noncomputable section
noncomputable section

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

def multiples (S : Finset ℕ) (w : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ n ∈ S, if d ∣ n then w n else 0

variable {P Q S : Finset ℕ} {w : ℕ → ℝ} {A : ℝ}

private theorem pair_le {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hA : 0 ≤ A)
    (h₁ : multiples S w p ≤ A/p) (h₂ : p ≠ q → multiples S w (p*q) ≤ A/(↑(p*q):ℝ)) :
    ∑ n ∈ S, (if p ∣ n then (1:ℝ) else 0) * (if q ∣ n then (1:ℝ) else 0) * w n ≤
      A * (1 / (p:ℝ)) * (1 / (q:ℝ)) + (if p = q then A * (1 / (p:ℝ)) else 0) := by
  by_cases he : p = q
  · subst q
    calc
      _ = multiples S w p := by
        refine Finset.sum_congr rfl fun n _ => ?_
        split <;> simp
      _ ≤ _ := h₁.trans <| by
        simp only [ite_true,mul_one_div]
        exact le_add_of_nonneg_left (by positivity)
  · have hc := (Nat.coprime_primes hp hq).2 he
    calc
      _ = multiples S w (p*q) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have hiff : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
          ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
            fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
        by_cases hp' : p ∣ n <;> by_cases hq' : q ∣ n <;> simp [hiff,hp',hq']
      _ ≤ _ := (h₂ he).trans_eq (by rw [ite_eq_right he,add_zero,Nat.cast_mul,
        mul_one_div,mul_one_div,div_mul_eq_div_div])

theorem mark_sq_weighted (hp : ∀ p ∈ P, Nat.Prime p) (hm : 0 < mass P) (hA : 0 ≤ A)
    (h₁ : ∀ p ∈ P, multiples S w p ≤ A/(p:ℝ))
    (h₂ : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → multiples S w (p*q) ≤ A/(↑(p*q):ℝ)) :
    ∑ n ∈ S, mark P n ^ 2 * w n ≤ A + A / mass P := by
  let f (p n : ℕ) := if p ∣ n then (1:ℝ) else 0
  have he (n : ℕ) : mark P n ^ 2 * w n =
      (mass P)⁻¹ ^ 2 * (∑ p ∈ P, ∑ q ∈ P, f p n * f q n * w n) := by
    unfold mark f
    rw [mul_pow,sq (∑ p ∈ P, _),Finset.sum_mul_sum,mul_assoc]
    simp only [Finset.sum_mul]
  simp_rw [he]
  rw [← Finset.mul_sum]
  have hh : A + A / mass P =
      (mass P)⁻¹ ^ 2 * (A * mass P * mass P + A * mass P) := by
    field_simp
  rw [hh]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  calc
    _ = ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ S, f p n * f q n * w n := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, (A * (1 / (p:ℝ)) * (1 / (q:ℝ)) +
          (if p = q then A * (1 / (p:ℝ)) else 0)) :=
      Finset.sum_le_sum fun p h₃ => Finset.sum_le_sum fun q h₄ =>
        pair_le (hp p h₃) (hp q h₄) hA (h₁ p h₃) (h₂ p h₃ q h₄)
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      congr 1
      · unfold mass
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum,Finset.sum_mul]
      · unfold mass
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p hp => by simp [hp]

theorem square_bound {d : ℕ} (hd : 0 < d) (hs : Window S 256)
    (hp : ∀ p ∈ P, Nat.Prime p) (hm : 2 ≤ mass P)
    (hc : ∀ p ∈ P, Nat.Coprime d p) :
    multiples S (fun n => mark P n ^ 2 / (n:ℝ)) d ≤ 14 / (d:ℝ) := by
  let w (n : ℕ) := if d ∣ n then 1 / (n:ℝ) else 0
  have h (b : ℕ) (hb : 0 < b) (hdb : Nat.Coprime d b) :
      multiples S w b ≤ (9/(d:ℝ))/b := by
    calc
      _ = ∑ n ∈ S, (if d*b ∣ n then (1:ℝ) else 0) / (n:ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have hiff : d*b ∣ n ↔ d ∣ n ∧ b ∣ n :=
          ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
            fun h => hdb.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
        by_cases hd' : d ∣ n <;> by_cases hb' : b ∣ n <;> simp [w,hiff,hd',hb']
      _ ≤ _ := by
        have hb' := window_multiples (j := 8) hs (Nat.mul_pos hd hb)
        norm_num only [Nat.cast_ofNat, Nat.cast_mul] at hb'
        rw [← div_mul_eq_div_div]
        exact hb'
  have hm' : 0 < mass P := by linarith
  calc
    _ = ∑ n ∈ S, mark P n ^ 2 * w n := by
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hd' : d ∣ n <;> simp [w,hd',div_eq_mul_inv]
    _ ≤ 9/(d:ℝ) + (9/(d:ℝ))/mass P :=
      mark_sq_weighted hp hm' (by positivity)
        (fun p h₁ => h p (hp p h₁).pos (hc p h₁))
        (fun p h₁ q h₂ _ => h (p*q) (Nat.mul_pos (hp p h₁).pos (hp q h₂).pos)
          ((hc p h₁).mul_right (hc q h₂)))
    _ ≤ _ := by
      field_simp
      linarith

variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]

def fixed (P Q : Finset ℕ) (n : ℕ) : ℂ :=
  signalAt n * mark P n * mark Q n

def plain (n : ℕ) : ℂ := signalAt n

theorem fixed_sign {p : ℕ} (hact : ∀ n, signalAt (p*n) = rot p * signalAt n) (hprime : Nat.Prime p) (hp : ∀ q ∈ P, Nat.Prime q)
    (hq : ∀ q ∈ Q, Nat.Prime q) (h₁ : p ∉ P) (h₂ : p ∉ Q) (n : ℕ) :
    fixed P Q (p*n)  = rot p * fixed P Q n := by
  have h₀ : ∀ q ∈ ({p}:Finset ℕ), Nat.Prime q := by simpa
  have hm := Finset.mem_singleton_self p
  rw [fixed,fixed,hact,mark_mul h₀ hp (by simpa using h₁) hm,
    mark_mul h₀ hq (by simpa using h₂) hm]
  ring

theorem fixed_norm (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hd : Disjoint P Q) (hmp : 2 ≤ mass P) (hmq : 2 ≤ mass Q) :
    NormBound (fixed P Q) := by
  intro S hs
  have hc (q : ℕ) (hq' : q ∈ Q) (p : ℕ) (hp' : p ∈ P) : Nat.Coprime q p := by
    apply (Nat.coprime_primes (hq q hq') (hp p hp')).2
    rintro rfl
    exact Finset.disjoint_left.mp hd hp' hq'
  have hm : 0 < mass Q := by linarith
  calc
    _ ≤ ∑ n ∈ S, mark Q n ^ 2 * (mark P n ^ 2 / (n:ℝ)) := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [fixed,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
      have hn : ‖signalAt n‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (signalAt_bound _)
      calc
        _ ≤ 1 * mark P n ^ 2 * mark Q n ^ 2 / (n:ℝ) := by gcongr
        _ = _ := by ring
    _ ≤ 14 + 14 / mass Q := mark_sq_weighted hq hm (by norm_num)
      (fun q h => square_bound (hq q h).pos hs hp hmp (hc q h))
      (fun q h₁ b h₂ _ => square_bound (Nat.mul_pos (hq q h₁).pos (hq b h₂).pos) hs hp hmp
        (fun p h => (hc q h₁ p h).mul_left (hc b h₂ p h)))
    _ ≤ _ := by
      field_simp
      linarith

end Chowla.Ladder
end
end
