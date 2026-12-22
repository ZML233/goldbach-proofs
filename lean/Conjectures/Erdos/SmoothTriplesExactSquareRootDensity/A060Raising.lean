import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A034Entropy
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A037Raising

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Raising.Stage
/-! # The two adjacent block lengths of a raising step -/

noncomputable section
noncomputable section
open Finset

namespace ArrayChowla.Raise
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
end ArrayChowla.Raise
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

namespace ArrayChowla.Raise.Stage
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
end ArrayChowla.Raise.Stage
end
end

-- Chowla.Raising.Grid
/-! # Coordinates of the complete cells and placement of aligned words -/

noncomputable section
noncomputable section
open Finset Function

namespace ArrayChowla.Raise.Stage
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

end ArrayChowla.Raise.Stage
end
end

-- Chowla.Raising.Freeze
/-! # Restoring harmonic weights from a uniform block average -/

noncomputable section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace ArrayChowla.Raise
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
end ArrayChowla.Raise
end
end

-- Chowla.Raising.Residue
/-! # Exact joint residue law on a full period of aligned blocks -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Finset

namespace ArrayChowla.Raise
open Levels Entropy Entropy.Row

/-- Adjoint single-prime row in harmonic weights. -/
def lifted {rowTag : ℕ} [σ₀ : Signal rowTag] (p : ℕ) (a : Word) : Word :=
  fun n => if p ∣ n then (p:ℂ) * (rot p * a (n / p)) else 0

namespace Stage.Valid

variable {S : Stage} {r : ℝ} (h : S.Valid)

/-- Residue making the shifted coordinate divisible by `p`. -/
def residue (p : S.P) (x : S.Sample r) : Fin p.val :=
  ⟨(p.val - S.start x % p.val) % p.val, Nat.mod_lt _ (h.prime _ p.property).pos⟩

def offset (p : S.P) (x : S.Sample r) : ℕ := (S.start x + (h.residue p x).val) / p.val

def raw {rowTag : ℕ} [σ₀ : Signal rowTag] (a : Word) (p : S.P) (x : S.Sample r) : Word :=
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

lemma response_raw {rowTag : ℕ} [σ₀ : Signal rowTag] (p : S.P) (x : S.Sample r) (v : Fin S.N) (a : Word) :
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

/-- Every residue vector has exactly the independent uniform probability. -/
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
end ArrayChowla.Raise
end
end

-- Chowla.Raising.Adjoint
/-! # Exact harmonic identities for single prime rows -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Function Finset
open scoped ComplexConjugate

namespace ArrayChowla.Raise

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

/-- One restriction in the lowering operator. -/
def pullRow {rowTag : ℕ} [σ₀ : Signal rowTag] (p : ℕ) (a : Word) : Word :=
  conj (rot p) • dilate p a

@[simp] theorem pullRow_norm {rowTag : ℕ} [σ₀ : Signal rowTag] (p : ℕ) (a : Word) (n : ℕ) :
    ‖pullRow p a n‖ = ‖a (p*n)‖ := by
  simp [pullRow, dilate]

theorem ip_pullRow_self {rowTag : ℕ} [σ₀ : Signal rowTag] (p : ℕ) (a : Word) :
    ip (pullRow p a) (pullRow p a) = ip (dilate p a) (dilate p a) := by
  refine tsum_congr fun n => ?_
  rw [Complex.mul_conj', Complex.mul_conj', pullRow_norm]
  rfl

/-- Substitution along the common multiple of two distinct prime rows. -/
lemma ip_lifted {rowTag : ℕ} [σ₀ : Signal rowTag] {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (a : Word) :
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

lemma lifted_window {rowTag : ℕ} [σ₀ : Signal rowTag] {X Y r ξ : ℝ} {p : ℕ} {a : Word}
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

end ArrayChowla.Raise
end
end

-- Chowla.Raising.Lowering
/-! # Prime sums, the harmonic off-diagonal identity, and its diagonal error -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace ArrayChowla.Raise

open Levels Levels.Harmonic Levels.Band Entropy.Row

lemma dilate_finite {p : ℕ} (hp : 0 < p) {a : Word} (ha : HasFiniteSupport a) :
    HasFiniteSupport (dilate p a) := by
  have hh := ha.fun_comp_of_injective (show Injective (fun n => p*n) from
    fun _ _ he => Nat.mul_left_cancel hp he)
  exact hh

lemma ip_neg_neg (a b : Word) : ip (-a) (-b) = ip a b := by
  simp [ip]

namespace Stage

variable (S : Stage)

variable {rowTag : ℕ} [σ₀ : Signal rowTag]

/-- Prime restrictions with the conjugate phases. -/
lemma lower_cav (a : Word) :
    U S.P a = fun n => cav S.w (fun p => pullRow p.val a n) := by
  funext n
  rw [U_eq, cav, ← sum_coe_sort S.P (fun p => weight S.P p • (conj (rot p) • a (p*n)))]
  simp only [w, Complex.real_smul, pullRow, Pi.smul_apply, dilate]

lemma lower_point (a : Word) (n : ℕ) :
    U S.P a n = cav S.w (fun p => conj (rot p.val) * a (p.val*n)) := by
  simp only [S.lower_cav, pullRow, Pi.smul_apply, smul_eq_mul, dilate]

/-- Sum of the actual off-diagonal row pairings in harmonic weights. -/
def off (a : Word) : ℂ :=
  cav S.w fun j => cav S.w fun i =>
    if i = j then 0 else ip (lifted i.val a) (lifted j.val a)

variable {S} {a : Word} {K r : ℝ}

namespace Valid

omit σ₀ in
lemma weight_mul (h : S.Valid) (p : S.P) :
    S.w p * p.val = (mass S.P)⁻¹ := by
  have hp : (p.val:ℝ) ≠ 0 := by exact_mod_cast (h.prime _ p.property).ne_zero
  rw [w, weight, one_div, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hp, mul_one]

lemma transport_eq (h : S.Valid) (a : Word) (n : ℕ) :
    transport S.P a n = cav S.w (fun p => lifted p.val a n) := by
  rw [transport, ← sum_coe_sort S.P (fun p =>
    if p ∣ n then rot p * (mass S.P:ℂ)⁻¹ * a (n/p) else 0)]
  refine sum_congr rfl fun p _ => ?_
  by_cases hd : p.val ∣ n
  · have he := congrArg Complex.ofReal (h.weight_mul p)
    push_cast at he
    simp only [lifted, ite_eq_left hd]
    rw [← he]
    ring
  simp [lifted, hd]

omit σ₀ in
lemma mark_eq (h : S.Valid) (n : ℕ) :
    mark S.P n = avg S.w (fun p => if p.val ∣ n then (p.val:ℝ) else 0) := by
  rw [mark, ← sum_coe_sort S.P (fun p => if p ∣ n then (1:ℝ) else 0), mul_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases hd : p.val ∣ n <;> simp [hd, h.weight_mul]

lemma lifted_bound (h : S.Valid) (hb : ∀ n, ‖a n‖ ≤ K) (p : S.P) (n : ℕ) :
    ‖lifted p.val a n‖ ≤ 2 * S.B * K := by
  have hk : 0 ≤ K := (norm_nonneg _).trans (hb n)
  by_cases hd : p.val ∣ n
  · rw [lifted, ite_eq_left hd, norm_mul, norm_mul, norm_rot, one_mul, Complex.norm_natCast]
    exact mul_le_mul (by exact_mod_cast h.prime_le p.property) (hb _) (norm_nonneg _) (by positivity)
  rw [lifted, ite_eq_right hd, norm_zero]
  positivity

lemma transport_bound (h : S.Valid) (hb : ∀ n, ‖a n‖ ≤ K) (n : ℕ) :
    ‖transport S.P a n‖ ≤ 2 * S.B * K := by
  rw [h.transport_eq]
  exact norm_cav_le S.w_nonneg h.weight_sum (fun p => h.lifted_bound hb p n)

omit σ₀ in
lemma mark_bound (h : S.Valid) (n : ℕ) : ‖(mark S.P n:ℂ) - 1‖ ≤ 3 * S.B := by
  have hm : mark S.P n ≤ 2 * S.B := by
    rw [h.mark_eq]
    refine avg_le S.w_nonneg h.weight_sum fun p => ?_
    split
    · exact_mod_cast h.prime_le p.property
    positivity
  have hm₀ : 0 ≤ mark S.P n := by
    rw [h.mark_eq]
    exact avg_nonneg S.w_nonneg fun p => ite_nonneg (Nat.cast_nonneg _) le_rfl
  have hB : (1:ℝ) ≤ S.B := by exact_mod_cast h.base
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm₀]
  linarith

lemma size_lower (h : S.Valid) (ha : HasFiniteSupport a) :
    ((size (U S.P a) ^ 2 : ℝ) : ℂ) =
      cav S.w fun j => cav S.w fun i => ip (pullRow j.val a) (pullRow i.val a) := by
  have hf (i : S.P) : HasFiniteSupport (pullRow i.val a) :=
    HasFiniteSupport.smul_right (fun _ => conj (rot i.val)) (dilate_finite (h.prime _ i.property).pos ha)
  calc
    _ = ip (U S.P a) (U S.P a) := (ip_self _).symm
    _ = cav S.w fun j => ip (pullRow j.val a) (U S.P a) := by
      rw [← ip_cav_left S.w (fun j => pullRow j.val a) (finite_U h.prime ha), S.lower_cav]
    _ = _ := by
      refine cav_congr fun j => ?_
      rw [S.lower_cav, ip_cav_right (b := fun i : S.P => pullRow i.val a) S.w _ hf]

lemma lifted_cover (h : S.Valid) (ha : InWindow S.X r a) (i : S.P) :
    InWindow S.Y (r+S.ξ) (lifted i.val a) :=
  lifted_window h.width (h.edge.range _ i.property).1 (h.edge.range _ i.property).2 ha

end Valid

lemma Frame.off_error (f : S.Frame r) (ha : InWindow S.X r a) (hb : ∀ n, ‖a n‖ ≤ K) :
    ‖S.off a - ((size (U S.P a) ^ 2 : ℝ) : ℂ)‖ ≤ 2 / S.P.card * (64 * K^2) := by
  rw [f.size_lower ha.finite, off, ← cav_sub]
  refine norm_cav_le S.w_nonneg f.weight_sum fun j => ?_
  rw [← cav_sub]
  refine (norm_cav_le_avg S.w_nonneg _).trans ?_
  refine le_trans (b := avg S.w (fun i => if i = j then 64 * K^2 else 0)) ?_ ?_
  · refine avg_mono S.w_nonneg fun i => ?_
    by_cases hij : i = j
    · subst i
      simp only [ite_true, zero_sub, norm_neg, ip_pullRow_self]
      exact diagonal_bound (f.prime _ j.property).pos f.center f.hi ha hb
    · have hc := f.geo.hcop i j hij
      simp only [ite_eq_right hij,
        ip_lifted (f.prime _ i.property).pos (f.prime _ j.property).pos hc, sub_self, norm_zero,
        le_refl]
  · simpa [avg, mul_ite] using
      mul_le_mul_of_nonneg_right (f.weight_max j) (by positivity : 0 ≤ 64 * K^2)

end Stage
end ArrayChowla.Raise
end
end

-- Chowla.Raising.Jensen
/-! # The marked upper bound for the norm of the lowered word -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace ArrayChowla.Raise
open Levels Levels.Harmonic Levels.Band Entropy Entropy.Row

/-- Pointwise squared modulus regarded as a complex test. -/
def squares (c : Word) : Word := fun n => ((‖c n‖ ^ 2 : ℝ) : ℂ)

lemma squares_finite {c : Word} (hc : HasFiniteSupport c) : HasFiniteSupport (squares c) :=
  Set.Finite.subset hc (fun n hn h => hn (by simp [squares, h]))

lemma ip_squares (c : Word) : ip 1 (squares c) = ((size c ^ 2 : ℝ) : ℂ) := by
  rw [← ip_self]
  exact tsum_congr fun n => by simp [squares, Complex.mul_conj']

lemma term_sq (a : Word) (n : ℕ) : term a a n = ‖a n‖ ^ 2 / n := by
  rw [term, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]

namespace Stage.Valid

variable {S : Stage} {c : Word}

lemma lower_jensen_point {rowTag : ℕ} [σ₀ : Signal rowTag] (h : S.Valid) (c : Word) (n : ℕ) :
    term (U S.P c) (U S.P c) n ≤
    ∑ p : S.P, S.w p * term (dilate p.val c) (dilate p.val c) n := by
  simp only [term_sq, S.lower_point, ← mul_div_assoc, ← sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hv := norm_cav_le_avg S.w_nonneg (fun p => conj (rot p.val) * c (p.val*n))
  simp only [norm_mul, Complex.norm_conj, norm_rot, one_mul] at hv
  exact (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans
    (sq_mean_le_mean_sq S.w_nonneg h.weight_sum (fun p => ‖c (p.val*n)‖))

lemma lower_jensen {rowTag : ℕ} [σ₀ : Signal rowTag] (h : S.Valid) (hc : HasFiniteSupport c) :
    size (U S.P c) ^ 2 ≤ avg S.w (fun p => size (dilate p.val c) ^ 2) := by
  have hs : ∀ p ∈ (univ : Finset S.P), Summable (fun n =>
      S.w p * term (dilate p.val c) (dilate p.val c) n) :=
    fun p _ => (summable_term (dilate_finite (h.prime _ p.property).pos hc) _).mul_left _
  simp only [size_sq, cross, avg, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  exact (summable_term (finite_U h.prime hc) _).tsum_le_tsum
    (h.lower_jensen_point c) (summable_sum hs)

lemma marked_squares (h : S.Valid) (hc : HasFiniteSupport c) :
    ip (fun n => (mark S.P n:ℂ)) (squares c) =
      (avg S.w (fun p => size (dilate p.val c) ^ 2) : ℂ) := by
  let _ : Signal 0 := ⟨0, fun _ => 1, by simp, by simp⟩
  have hp (p : ℕ) : rot p = 1 := rfl
  have he : (fun n => (mark S.P n:ℂ)) = transport S.P 1 := by
    funext n
    rw [mark, transport, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    by_cases hd : p ∣ n <;> simp [hd,hp]
  have hfin (i : S.P) : HasFiniteSupport (dilate i.val (squares c)) :=
    (dilate_finite (h.prime _ i.property).pos (squares_finite hc))
  rw [he, ip_transport h.prime (squares_finite hc), S.lower_cav]
  simp only [pullRow,hp,map_one,one_smul]
  rw [
    ip_cav_right (b := fun i : S.P => dilate i.val (squares c)) S.w _ hfin, ← cav_ofReal]
  refine cav_congr fun i => ?_
  exact ip_squares (dilate i.val c)

/-- Jensen followed by substitution. The extra term is a single pairing of
the centered mark against the squared word. -/
lemma lower_size_bound {rowTag : ℕ} [σ₀ : Signal rowTag] (h : S.Valid) (hc : HasFiniteSupport c) :
    size (U S.P c) ^ 2 ≤ size c ^ 2 +
      ‖ip (fun n => (mark S.P n:ℂ) - 1) (squares c)‖ := by
  have he := ip_mark_diff (f := (1 : Word)) S.P (squares_finite hc)
  simp only [Pi.one_apply, one_mul] at he
  rw [he, h.marked_squares hc, ip_squares, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (h.lower_jensen hc).trans (sub_le_iff_le_add'.mp (le_abs_self _))

end Stage.Valid
end ArrayChowla.Raise
end
end

-- Chowla.Raising.Rounding
/-! # Rounding the sampled lower rows

Each individual row reads at most two consecutive aligned lower blocks.
Rounding these rows in their local coordinates gives a uniform finite
dictionary. The error will be charged only after averaging the row weights.
-/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace ArrayChowla.Raise
open Levels Levels.Harmonic Entropy Entropy.Row

lemma dictionary_entropy {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    {q : ℕ} (hq : 0 < q) (b : Ω → Fin q) {D : Finset Word} (hD : D.Nonempty)
    (v : Ω → Word) (hv : ∀ x, v x ∈ D) :
    entropy p (joint b v) ≤ Real.log q + Real.log D.card := by
  let d := fun x => (⟨v x, hv x⟩ : D)
  have he : entropy p (joint b v) = entropy p (joint b d) :=
    entropy_congr (fun i j => by simp [d])
  rw [he]
  refine (ent_le_card hp).trans_eq ?_
  rw [hp1, one_mul, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul]
  exact Real.log_mul (by exact_mod_cast hq.ne') (by exact_mod_cast (card_pos.mpr hD).ne')

namespace Stage

variable {S : Stage} {r : ℝ} {W : Waves} {a : Word} {K δ D L : ℝ}

/-- Common entropy limit for residue and dictionary word. -/
def messageCap (S : Stage) (L : ℝ) : ℝ := Real.log (2 * (S.B:ℝ)) + L

/-- Error parameter in the finite conditioning lemma, with exact uniform
initial residues. -/
def infoError (S : Stage) (D : ℝ) : ℝ :=
  rowError S.P.card (overlapCap S.N S.B) D 0

variable {rowTag : ℕ} [σ₀ : Signal rowTag]

/-- A table of approximations of the lower rows on the sampled grid. -/
structure Rounded (f : S.Frame r) (W : Waves) (a : Word) (K δ D : ℝ) where
  words : S.P → S.Sample r → Word
  cost : ∀ i x, W.Scaled (2*K) (words i x)
  close : ∀ i x t, t < S.h → ‖words i x t - f.raw a i x t‖ ≤ δ
  entropy : ∀ i, Entropy.entropy (S.prob r) (joint (f.residue i) (words i)) ≤ D

lemma Frame.rounded (f : S.Frame r) (hW : Relative W)
    (ha : W.Aligned S.h K a) (hnet : HullNet W S.h (2*K) δ L) :
    Nonempty (Rounded f W a K δ (S.messageCap L)) := by
  obtain ⟨T,hT,hlog,hcost,hcover⟩ := hnet
  have hs (i : S.P) (x : S.Sample r) :
      ∃ d ∈ T, ∀ t < S.h, ‖d t - f.raw a i x t‖ ≤ δ := by
    obtain ⟨v,hv,he⟩ := hW.segment (f.offset_pos i x) f.length ha
    obtain ⟨d,hd,hh⟩ := hcover ((-rot i.val) • v) (hv.rotate (by simp))
    refine ⟨d,hd,fun t ht => ?_⟩
    simpa only [Valid.raw, Pi.smul_apply, smul_eq_mul, he t ht, neg_mul_neg] using hh t ht
  choose u hu hclose using hs
  refine ⟨⟨u, fun i x => hcost _ (hu i x), hclose, ?_⟩⟩
  intro i
  have hp := (f.prime _ i.property).pos
  refine (dictionary_entropy f.prob_nonneg f.prob_sum hp _ hT _ (hu i)).trans ?_
  exact add_le_add (Real.log_le_log (Nat.cast_pos.mpr hp)
    (by exact_mod_cast f.prime_le i.property)) hlog

namespace Rounded

variable {f : S.Frame r} (R : Rounded f W a K δ D)

/-- The finite row experiment for this table. -/
abbrev experiment : Family (S.Sample r) S.P where
  N := S.N
  P := S.B
  q := fun i => i.val
  p := S.prob r
  w := S.w
  b := f.residue
  a := R.words
  K := 2*K
  D := D
  W := 2
  χ := 0

lemma epsilon : R.experiment.ε = S.infoError D := by
  simp only [Family.ε, infoError, Fintype.card_coe]

lemma word_bound (hK : 0 ≤ K) (i : S.P) (x : S.Sample r) (t : ℕ) :
    ‖R.words i x t‖ ≤ 2*K := (R.cost i x).bound (by positivity) t

lemma hypotheses (hK : 0 ≤ K) (hD : 1 ≤ D) (he : S.infoError D ≤ 1) :
    R.experiment.Hyp := by
  refine ⟨f.geo, f.prob_nonneg, f.prob_sum, S.w_nonneg, f.weight_sum, f.weight_max,
    hD, le_rfl, by norm_num [experiment], ?_, R.epsilon.trans_le he,
    R.word_bound hK, R.entropy, ?_⟩
  · change 0 ≤ 2*K
    positivity
  · change ∀ b : ∀ i : S.P, Fin i.val, atom (S.prob r) (fun x i => f.residue i x) b ≤
      (1+0) / Fintype.card (∀ i : S.P, Fin i.val)
    intro b
    rw [f.residue_atom, add_zero]

lemma row_distance (i : S.P) (x : S.Sample r) (v : Fin S.N) :
    ‖R.experiment.row i x v - lifted i.val a (S.point x v)‖ ≤ spike (f.residue i x) v * δ := by
  rw [← f.response_raw]
  change ‖response (f.residue i) (R.words i) x v - response (f.residue i) (f.raw a i) x v‖ ≤ _
  rw [response, response, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (spike_nonneg ..)]
  exact mul_le_mul_of_nonneg_left (R.close i x _ (f.index_lt i v)) (spike_nonneg ..)

lemma mark_eq (x : S.Sample r) (v : Fin S.N) :
    R.experiment.ν x v = (Band.mark S.P (S.point x v) : ℂ) := by
  change cav S.w (fun i => (spike (f.residue i x) v : ℂ)) = _
  rw [cav_ofReal, f.mark_eq]
  congr 1
  exact avg_congr fun i => by simp only [spike, f.residue_iff]

end Rounded
end Stage
end ArrayChowla.Raise
end
end

-- Chowla.Raising.Pointwise
/-! # Local block error estimates for rounding and approximation -/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate

namespace ArrayChowla.Raise
open Entropy Entropy.Row

variable {N : ℕ} {K T δ E : ℝ} {a b c d z : Fin N → ℂ}

lemma pair_sub_right (a b c : Fin N → ℂ) : pair a (b-c) = pair a b - pair a c := by
  simp only [pair, Pi.sub_apply, map_sub, mul_sub, cav_sub]

lemma row_test_change {p : ℕ} {s : Fin p} (hN : 0 < N) (hp : p ≤ 2*N)
    (hδ : 0 ≤ δ) (hT : 0 ≤ T)
    (h : ∀ n, ‖a n - b n‖ ≤ spike s n * δ) (hz : ∀ n, ‖z n‖ ≤ T) :
    ‖pair (a-b) z‖ ≤ 3 * (δ * T) := by
  refine (norm_pair_le _ _).trans ?_
  refine le_trans (b := avg (uniformLaw (Fin N)) (fun v => spike s v * (δ*T))) ?_ ?_
  · refine avg_mono uniformLaw_nonneg fun v => ?_
    rw [← mul_assoc]
    exact mul_le_mul (h v) (hz v) (norm_nonneg _) (mul_nonneg (spike_nonneg ..) hδ)
  · rw [avg_mul]
    exact mul_le_mul_of_nonneg_right (spike_mean_le hN hp s) (mul_nonneg hδ hT)

lemma product_change (a b c d : ℂ) :
    ‖a * conj b - c * conj d‖ ≤ ‖a-c‖ * ‖b‖ + ‖c‖ * ‖b-d‖ := by
  rw [show a * conj b - c * conj d = (a-c) * conj b + c * conj (b-d) by
    rw [map_sub]; ring]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj])

lemma row_pair_change {p q : ℕ} {s : Fin p} {t : Fin q} (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (ha : ∀ n, ‖a n - c n‖ ≤ spike s n * δ) (hb : ∀ n, ‖b n - d n‖ ≤ spike t n * δ)
    (hc : ∀ n, ‖c n‖ ≤ spike s n * K) (hb' : ∀ n, ‖b n‖ ≤ spike t n * (2*K)) :
    ‖pair a b - pair c d‖ ≤ (3*K*δ) * overlap N s t := by
  unfold ArrayChowla.Entropy.Row.overlap
  rw [pair, pair, ← cav_sub, ← mul_avg]
  refine (norm_cav_le_avg uniformLaw_nonneg _).trans (avg_mono uniformLaw_nonneg fun v => ?_)
  refine (product_change ..).trans ?_
  have h₁ := mul_le_mul (ha v) (hb' v) (norm_nonneg _) (mul_nonneg (spike_nonneg ..) hδ)
  have h₂ := mul_le_mul (hc v) (hb v) (norm_nonneg _) (mul_nonneg (spike_nonneg ..) hK)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

lemma avg_distance (hN : 0 < N) (hE : 0 ≤ E) (he : energy (a-b) ≤ E^2) :
    avg (uniformLaw _) (fun v => ‖(a-b) v‖) ≤ E := by
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have h := Real.le_sqrt_of_sq_le
    ((sq_mean_le_mean_sq uniformLaw_nonneg (sum_uniformLaw (Fin N))
      (fun v => ‖(a-b) v‖)).trans he)
  rwa [Real.sqrt_sq hE] at h

lemma pair_distance_left (hN : 0 < N) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (he : energy (a-b) ≤ E^2) (hz : ∀ v, ‖z v‖ ≤ K) :
    ‖pair a z - pair b z‖ ≤ E*K := by
  rw [← pair_sub]
  refine (norm_pair_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (avg_distance hN hE he) hK)
  rw [← avg_mul]
  exact avg_mono uniformLaw_nonneg fun v => mul_le_mul_of_nonneg_left (hz v) (norm_nonneg _)

lemma pair_distance_right (hN : 0 < N) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (he : energy (a-b) ≤ E^2) (hz : ∀ v, ‖z v‖ ≤ K) :
    ‖pair z a - pair z b‖ ≤ E*K := by
  rw [← pair_sub_right]
  refine (norm_pair_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (avg_distance hN hE he) hK)
  rw [← avg_mul]
  refine avg_mono uniformLaw_nonneg fun v => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hz v) (norm_nonneg _)

lemma energy_distance (hN : 0 < N) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (he : energy (a-b) ≤ E^2) (ha : ∀ v, ‖a v‖ ≤ K) (hb : ∀ v, ‖b v‖ ≤ K) :
    ‖(energy a:ℂ) - (energy b:ℂ)‖ ≤ 2*(E*K) := by
  rw [← pair_self, ← pair_self, two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (pair b a) _).trans
    (add_le_add (pair_distance_left hN hE hK he ha) (pair_distance_right hN hE hK he hb))

end ArrayChowla.Raise
end
end

-- Chowla.Raising.Compare
/-! # Error of the local row rounding after averaging the divisibility weights -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace ArrayChowla.Raise.Stage
variable {rowTag : ℕ} [σ₀ : ArrayChowla.Signal rowTag]
open Levels Levels.Harmonic Entropy Entropy.Row

variable (S : Stage) {r : ℝ}

/-- Restrict a sequence to a sampled block, in local zero-based coordinates. -/
def tile (a : Word) (x : S.Sample r) : Fin S.N → ℂ := fun v => a (S.point x v)

/-- Raw off-diagonal average with the reciprocal weights frozen. -/
def localOff (r : ℝ) (a : Word) : ℂ :=
  cav S.w fun j => cav S.w fun i => cav (S.prob r) fun x =>
    if i = j then 0 else pair (S.tile (lifted i.val a) x) (S.tile (lifted j.val a) x)

variable {S} {W : Waves} {a : Word} {K δ D : ℝ} {f : S.Frame r}

omit σ₀ in
lemma tile_assemble (u : S.Sample r → Word) (x : S.Sample r) :
    S.tile (S.assemble u) x = (fun n => u x n.val) := funext (S.assemble_point u x)

lemma Valid.tile_transport (h : S.Valid) (a : Word) (x : S.Sample r) :
    S.tile (transport S.P a) x = fun v => cav S.w (fun i => S.tile (lifted i.val a) x v) :=
  funext (fun _ => h.transport_eq _ _)

namespace Rounded

variable (R : Rounded f W a K δ D)

lemma test_round {T : ℝ} (hδ : 0 ≤ δ) (hT : 0 ≤ T) (x : S.Sample r)
    {Z : Fin S.N → ℂ} (hZ : ∀ v, ‖Z v‖ ≤ T) :
    ‖pair (R.experiment.B x - S.tile (transport S.P a) x) Z‖ ≤ 3 * (δ*T) := by
  rw [pair_sub, f.tile_transport]
  change ‖pair (fun v => cav S.w (fun i => R.experiment.row i x v)) Z - _‖ ≤ _
  rw [pair_cav_left, pair_cav_left, ← cav_sub]
  refine norm_cav_le S.w_nonneg f.weight_sum fun i => ?_
  rw [← pair_sub]
  exact row_test_change f.Npos (f.geo.small i) hδ hT (R.row_distance i x) hZ

lemma row_norm (hK : 0 ≤ K) (i : S.P) (x : S.Sample r) (v : Fin S.N) :
    ‖R.experiment.row i x v‖ ≤ spike (f.residue i x) v * (2*K) :=
  norm_response_le (b := f.residue i) (R.word_bound hK i) x v

lemma pair_round_point (hδ : 0 ≤ δ) (hK : 0 ≤ K) (ha : ∀ n, ‖a n‖ ≤ K)
    (i j : S.P) (x : S.Sample r) :
    ‖(if i = j then 0 else pair (R.experiment.row i x) (R.experiment.row j x)) -
      (if i = j then 0 else pair (S.tile (lifted i.val a) x) (S.tile (lifted j.val a) x))‖ ≤
        3*K*δ * rowOverlap S.N (fun p : S.P => p.val) i j (f.residue i x) (f.residue j x) := by
  by_cases hij : i = j
  · simp [hij, rowOverlap]
  simp only [rowOverlap, ite_eq_right hij]
  refine row_pair_change hδ hK (R.row_distance i x) (R.row_distance j x) ?_ (R.row_norm hK j x)
  intro v
  rw [tile, ← f.response_raw]
  exact norm_response_le (b := f.residue i) (a := f.raw a i)
    (fun y t => by rw [Valid.raw, norm_mul, norm_rot, one_mul]; exact ha _) x v

lemma overlap_average (hF : R.experiment.Hyp) :
    avg S.w (fun j => avg S.w (fun i => avg (S.prob r) (fun x =>
      rowOverlap S.N (fun p : S.P => p.val) i j (f.residue i x) (f.residue j x)))) ≤ 6 := by
  refine le_trans (le_trans (le_of_eq ?_) hF.model_hyp.first) ?_
  · refine avg_congr fun j => ?_
    rw [avg_swap]
    exact avg_congr fun x => avg_congr fun i => rowOverlap_symm S.N _ i j _ _
  · change Real.sqrt (2 * (9 + 2 * 3)) ≤ 6
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num

/-- The overlap average is bounded even when individual overlaps are large. -/
lemma pair_round (hF : R.experiment.Hyp) (hδ : 0 ≤ δ) (hK : 0 ≤ K) (ha : ∀ n, ‖a n‖ ≤ K) :
    ‖R.experiment.off - S.localOff r a‖ ≤ 18*K*δ := by
  have hb := mul_le_mul_of_nonneg_left (R.overlap_average hF)
    (by positivity : 0 ≤ 3*K*δ)
  refine le_trans ?_ (hb.trans_eq (by ring))
  change ‖cav S.w (fun j => cav S.w (fun i => cav (S.prob r) (fun x =>
    if i = j then 0 else pair (R.experiment.row i x) (R.experiment.row j x)))) - _‖ ≤ _
  rw [localOff, ← cav_sub, ← mul_avg]
  refine (norm_cav_le_avg S.w_nonneg _).trans (avg_mono S.w_nonneg fun j => ?_)
  rw [← cav_sub, ← mul_avg]
  refine (norm_cav_le_avg S.w_nonneg _).trans (avg_mono S.w_nonneg fun i => ?_)
  rw [← cav_sub, ← mul_avg]
  exact (norm_cav_le_avg f.prob_nonneg _).trans (avg_mono f.prob_nonneg
    (R.pair_round_point hδ hK ha i j))

end Rounded
end ArrayChowla.Raise.Stage
end
end

-- Chowla.Raising.Conditional
/-! # Approximation of the conditional row mean

The conditional kernel gives a convex combination separately for each
residue progression. The same approximation is reused whenever the
conditioning label is the same.
-/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace ArrayChowla.Raise
variable {rowTag : ℕ} [σ₀ : ArrayChowla.Signal rowTag]
open Levels Levels.Harmonic Entropy Entropy.Row

omit σ₀ in
lemma scaled_conditional {Ω : Type*} [Fintype Ω] {W : Waves} {K : ℝ}
    {w : Ω → ℝ} {u : Ω → Word} (hK : 0 ≤ K) (hw : ∀ x, 0 ≤ w x)
    (hu : ∀ x, W.Scaled K (u x)) :
    W.Scaled K (fun n => cav w (fun x => u x n) / ((∑ x, w x : ℝ) : ℂ)) := by
  have h : 0 ≤ ∑ x, w x := sum_nonneg fun x _ => hw x
  have h₁ : ∑ x, w x / ∑ y, w y ≤ 1 := by
    rw [← sum_div]
    rcases h.eq_or_lt with hz | hz
    · rw [← hz, div_zero]
      exact zero_le_one
    exact (div_self hz.ne').le
  have he : (fun n => cav w (fun x => u x n) / ((∑ x, w x : ℝ) : ℂ)) =
      (fun n => cav (fun x => w x / ∑ y, w y) (fun x => u x n)) := by
    funext n
    rw [cav, cav, Finset.sum_div]
    exact sum_congr rfl fun x _ => by rw [Complex.ofReal_div]; ring
  rw [he]
  exact scaled_average hK (fun x => div_nonneg (hw x) h) h₁ hu

namespace Stage.Rounded

variable {S : Stage} {r : ℝ} {W : Waves} {a : Word} {K δ D e : ℝ}
  {f : S.Frame r} (R : Rounded f W a K δ D)
  {J : Type*} [DecidableEq J] (G : S.Sample r → J)

lemma local_rows (hK : 0 ≤ K) (x : S.Sample r) :
    LocalRows W S.P S.N (2*K) (fun i => R.experiment.CRow G i x) := by
  intro i b
  let w := fun y => if G y = G x ∧ (f.residue i y).val = b.val then S.prob r y else 0
  have hw (y) : 0 ≤ w y := ite_nonneg (f.prob_nonneg y) le_rfl
  refine ⟨_, scaled_conditional (by positivity : 0 ≤ 2*K) hw (R.cost i), ?_⟩
  intro n hn
  change conditionalWord (S.prob r) G (f.residue i) (R.words i) x n = _
  have he : conditionalWeights (S.prob r) G (f.residue i) x n = w := by
    funext y
    simp only [conditionalWeights, hn, w]
  rw [conditionalWord, he]

/-- A word for each sample chosen as a function of the label. -/
structure Choice (e : ℝ) where
  u : S.Sample r → Word
  cost : ∀ x, W.Scaled (2*K) (u x)
  determined : ∀ x y, G x = G y → u x = u y
  error : ∀ x, energy ((fun n : Fin S.N => u x n.val) - R.experiment.C G x) ≤ (2*K*e)^2

lemma choose (hK : 0 < K) (happ : Approximation W S.P S.N e) :
    Nonempty (R.Choice G e) := by
  have h₁ (x : S.Sample r) :
      ∃ c : Word, W.Scaled (2*K) c ∧
        energy ((fun n : Fin S.N => c n.val) - R.experiment.C G x) ≤ (2*K*e)^2 :=
    happ (by positivity : 0 < 2*K) _ (R.local_rows G hK.le x)
  choose c hc he using h₁
  let rep := fun x => Set.rangeSplitting G (Set.rangeFactorization G x)
  have hrep (x) : G (rep x) = G x := Set.apply_rangeSplitting G _
  refine ⟨⟨fun x => c (rep x), fun _ => hc _, ?_, ?_⟩⟩
  · intro x y hxy
    exact congrArg c (congrArg (Set.rangeSplitting G)
      ((Set.rangeFactorization_eq_rangeFactorization_iff x y).mpr hxy))
  · intro x
    rw [← R.experiment.C_eq_of_eq (hrep x)]
    exact he _

variable {R G}

namespace Choice

variable (T : R.Choice G e)

/-- The assembled upper test. -/
def result : Word := S.assemble T.u

/-- The local test and its square in block coordinates. -/
def Z (x : S.Sample r) (v : Fin S.N) : ℂ := T.u x v.val

def Zsq (x : S.Sample r) (v : Fin S.N) : ℂ := ((‖T.Z x v‖ ^ 2 : ℝ) : ℂ)

lemma tile_result (x : S.Sample r) : S.tile T.result x = T.Z x := tile_assemble T.u x

lemma tile_squares (x : S.Sample r) : S.tile (squares T.result) x = T.Zsq x := by
  funext n
  change ((‖S.tile T.result x n‖ ^ 2 : ℝ) : ℂ) = _
  rw [T.tile_result]
  rfl

lemma window : InWindow S.Y (r+2*S.ξ) T.result := f.assemble_window T.u

lemma aligned (hW : Relative W) (hK : 0 ≤ K) : W.Aligned S.N (2*K) T.result :=
  assemble_aligned hW (by positivity) T.cost

lemma covered : S.Covered r T.result := assemble_covered T.u

lemma Z_bound (hK : 0 ≤ K) (x : S.Sample r) (v : Fin S.N) :
    ‖T.Z x v‖ ≤ 2*K := (T.cost x).bound (by positivity) v.val

lemma Zsq_bound (hK : 0 ≤ K) (x : S.Sample r) (v : Fin S.N) :
    ‖T.Zsq x v‖ ≤ (2*K)^2 := by
  rw [Zsq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.Z_bound hK x v) _

lemma Z_eq {x y : S.Sample r} (hxy : G x = G y) : T.Z x = T.Z y := by
  funext n
  exact congrFun (T.determined x y hxy) n.val

lemma Zsq_eq {x y : S.Sample r} (hxy : G x = G y) : T.Zsq x = T.Zsq y := by
  funext n
  rw [Zsq, Zsq, T.Z_eq hxy]

end Choice
end Stage.Rounded
end ArrayChowla.Raise
end
end

-- Chowla.Raising.Local
/-! # Applying the row estimates at uniform block weights -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace ArrayChowla.Raise
variable {rowTag : ℕ} [σ₀ : ArrayChowla.Signal rowTag]
open Levels Levels.Harmonic Entropy Entropy.Row

/-- A common bound for the three normalized block errors. -/
def localError (K δ e ε : ℝ) : ℝ := 256 * (K*δ + K^2 * (e + Real.sqrt ε))

omit σ₀ in
lemma testFactor_two : testFactor 2 ≤ 4 := by
  have h₁ : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h₂ : Real.sqrt (2*2) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  unfold testFactor
  linarith

omit σ₀ in
lemma pairFactor_two : pairFactor 2 + 2 ≤ 50 := by
  have h₁ : Real.sqrt (2*(9+2*3)) ≤ 6 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h₂ : Real.sqrt (Real.sqrt (2*(9+2*3))) ≤ 3 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have h₃ : Real.sqrt (2*(9+2*3)*(2*2)) ≤ 11 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h₄ : Real.sqrt (2*2) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  unfold pairFactor
  linarith

omit σ₀ in
lemma cav_distance {I : Type*} [Fintype I] {w : I → ℝ} {a b : I → ℂ} {T : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (h : ∀ i, ‖a i - b i‖ ≤ T) :
    ‖cav w a - cav w b‖ ≤ T := by
  rw [← cav_sub]
  exact norm_cav_le hw hw1 h

omit σ₀ in
lemma three_errors {a b c d : ℂ} {E F G : ℝ}
    (h₁ : ‖a-b‖ ≤ E) (h₂ : ‖b-c‖ ≤ F) (h₃ : ‖c-d‖ ≤ G) :
    ‖a-d‖ ≤ E+F+G :=
  (norm_sub_le_norm_sub_add_norm_sub a c d).trans
    (add_le_add ((norm_sub_le_norm_sub_add_norm_sub a b c).trans (add_le_add h₁ h₂)) h₃)

namespace Stage.Rounded.Choice

variable {S : Stage} {r : ℝ} {W : Waves} {a : Word} {K δ D e : ℝ}
  {f : S.Frame r} {R : Rounded f W a K δ D}
  {J : Type*} [DecidableEq J] {G : S.Sample r → J}

lemma mean_bound (hc : R.experiment.Conditioned G) (x : S.Sample r) (v : Fin S.N) :
    ‖R.experiment.C G x v‖ ≤ 2*K :=
  norm_cav_le S.w_nonneg f.weight_sum (fun i => hc.row_bound i x v)

variable (T : R.Choice G e)

/-- Three averages before the common harmonic mass is restored. -/
def power : ℂ := cav (S.prob r) fun x => (energy (T.Z x) : ℂ)

def adj : ℂ := cav (S.prob r) fun x => pair (S.tile (transport S.P a) x) (T.Z x)

def marked : ℂ := cav (S.prob r) fun x => pair (R.experiment.ν x - 1) (T.Zsq x)

lemma local_power (hF : R.experiment.Hyp) (hc : R.experiment.Conditioned G)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (he : 0 ≤ e) (ha : ∀ n, ‖a n‖ ≤ K) :
    ‖T.power - S.localOff r a‖ ≤ localError K δ e (S.infoError D) := by
  have h₁ : ‖T.power - (avg (S.prob r) (fun x => energy (R.experiment.C G x)) : ℂ)‖ ≤
      2 * (2*K*e * (2*K)) := by
    rw [← cav_ofReal]
    exact cav_distance f.prob_nonneg f.prob_sum fun x =>
      energy_distance f.Npos (by positivity : 0 ≤ 2*K*e) (by positivity : 0 ≤ 2*K)
        (T.error x) (T.Z_bound hK x) (mean_bound hc x)
  have h₂ := hc.energy_bound
  rw [R.epsilon] at h₂
  change ‖(avg (S.prob r) (fun x => energy (R.experiment.C G x)) : ℂ) - R.experiment.off‖ ≤
    (2*K)^2 * ((pairFactor 2 + 2) * Real.sqrt (S.infoError D)) at h₂
  refine (three_errors h₁ h₂ (R.pair_round hF hδ hK ha)).trans ?_
  unfold localError
  have hfac := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right pairFactor_two
    (Real.sqrt_nonneg (S.infoError D))) (sq_nonneg (2*K))
  linarith only [hfac, mul_nonneg hK hδ, mul_nonneg (sq_nonneg K) he,
    mul_nonneg (sq_nonneg K) (Real.sqrt_nonneg (S.infoError D))]

lemma local_adj (hF : R.experiment.Hyp) (hc : R.experiment.Conditioned G)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (he : 0 ≤ e) :
    ‖T.adj - T.power‖ ≤ localError K δ e (S.infoError D) := by
  have h₁ : ‖T.adj - cav (S.prob r) (fun x => pair (R.experiment.B x) (T.Z x))‖ ≤
      3 * (δ*(2*K)) := by
    rw [norm_sub_rev]
    refine cav_distance f.prob_nonneg f.prob_sum fun x => ?_
    rw [← pair_sub]
    exact R.test_round hδ (by positivity : 0 ≤ 2*K) x (T.Z_bound hK x)
  have h₂ := hc.test T.Z (2*K) (by positivity) (T.Z_bound hK)
    (hF.entropy_of_label_test (fun _ _ => T.Z_eq))
  simp only [pair_sub, cav_sub, R.epsilon] at h₂
  change ‖cav (S.prob r) (fun x => pair (R.experiment.B x) (T.Z x)) -
    cav (S.prob r) (fun x => pair (R.experiment.C G x) (T.Z x))‖ ≤
      3 * (2*K * (2*K)) * (testFactor 2 * Real.sqrt (S.infoError D)) at h₂
  have h₃ : ‖cav (S.prob r) (fun x => pair (R.experiment.C G x) (T.Z x)) - T.power‖ ≤
      2*K*e * (2*K) := by
    rw [norm_sub_rev]
    refine cav_distance f.prob_nonneg f.prob_sum fun x => ?_
    rw [← pair_self]
    exact pair_distance_left f.Npos (by positivity : 0 ≤ 2*K*e) (by positivity : 0 ≤ 2*K)
      (T.error x) (T.Z_bound hK x)
  refine (three_errors h₁ h₂ h₃).trans ?_
  unfold localError
  have hfac := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right testFactor_two
    (Real.sqrt_nonneg (S.infoError D))) (sq_nonneg K)
  linarith only [hfac, mul_nonneg hK hδ, mul_nonneg (sq_nonneg K) he,
    mul_nonneg (sq_nonneg K) (Real.sqrt_nonneg (S.infoError D))]

lemma local_mark (hF : R.experiment.Hyp) (hc : R.experiment.Conditioned G)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (he : 0 ≤ e) :
    ‖T.marked‖ ≤ localError K δ e (S.infoError D) := by
  have hm := hc.mark T.Zsq ((2*K)^2) (sq_nonneg _) (T.Zsq_bound hK)
    (hF.entropy_of_label_test (fun _ _ => T.Zsq_eq))
  rw [R.epsilon] at hm
  change ‖T.marked‖ ≤ 3 * (2*K)^2 * (testFactor 2 * Real.sqrt (S.infoError D)) at hm
  refine hm.trans ?_
  unfold localError
  have hfac := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right testFactor_two
    (Real.sqrt_nonneg (S.infoError D))) (sq_nonneg K)
  linarith only [hfac, mul_nonneg hK hδ, mul_nonneg (sq_nonneg K) he,
    mul_nonneg (sq_nonneg K) (Real.sqrt_nonneg (S.infoError D))]

end Stage.Rounded.Choice
end ArrayChowla.Raise
end
end
