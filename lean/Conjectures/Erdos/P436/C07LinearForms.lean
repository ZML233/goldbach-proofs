import Mathlib
import Conjectures.Erdos.P436.C01Levels
import Conjectures.Erdos.P436.C03Entropy
import Conjectures.Erdos.P436.C06LocalLift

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

-- Chowla.Reverse.Cubes
/-! # Counting interval cubes and their repeated vertices -/

noncomputable section
open Filter OAI.Erdos3
open scoped Topology Classical
namespace Chowla.Reverse

abbrev window (H : ℕ) : Finset ℤ := Finset.Ico 0 H

abbrev Cube (j H : ℕ) := SupportedCube j (window H : Set ℤ)

variable {j H : ℕ}

/-- The shift attached to a vertex. All points of a supported cube are nonnegative. -/
def vertex (p : Cube j H) (ω : Fin j → Bool) : ℕ :=
  (p.val.2 + cubeShift p.val.1 ω).toNat

/-- A small nonnegative box of base points and steps fits inside the interval. -/
private def smallCube {r : ℕ} (hr : r + j * r < H)
    (u : Fin (r + 1) × (Fin j → Fin (r + 1))) : Cube j H := by
  refine ⟨((fun i => ((u.2 i).val : ℤ)), (u.1.val : ℤ)), ?_⟩
  intro ω
  change ((u.1.val : ℤ) + ∑ i, if ω i then ((u.2 i).val : ℤ) else 0) ∈ window H
  have h₁ : 0 ≤ ∑ i, if ω i then ((u.2 i).val : ℤ) else 0 := by
    apply Finset.sum_nonneg
    intro i _
    split <;> omega
  have h₂ : (∑ i, if ω i then ((u.2 i).val : ℤ) else 0) ≤ (j : ℤ) * r := by
    calc
      _ ≤ ∑ _i : Fin j, (r : ℤ) := Finset.sum_le_sum fun i _ => by split <;> omega
      _ = _ := by simp
  have h₃ : (r : ℤ) + j * (r : ℤ) < H := by exact_mod_cast hr
  exact Finset.mem_Ico.mpr (by omega)

private theorem smallCube_injective {r : ℕ} (hr : r + j * r < H) :
    Function.Injective (smallCube hr) := by
  intro u v he
  apply Prod.ext
  · apply Fin.ext
    exact_mod_cast (show (u.1.val : ℤ) = v.1.val from congrArg (fun p => p.val.2) he)
  · funext i
    apply Fin.ext
    exact_mod_cast (show ((u.2 i).val : ℤ) = (v.2 i).val from
      congrArg (fun p => p.val.1 i) he)

/-- The total number of cubes grows at least as fast as (H / (j+1))^(j+1). -/
theorem card_cube_lower (j : ℕ) (hH : 0 < H) :
    H ^ (j + 1) ≤ (j + 1) ^ (j + 1) * Nat.card (Cube j H) := by
  let r := (H - 1) / (j + 1)
  have hd : (H - 1) % (j + 1) + (j + 1) * r = H - 1 := Nat.mod_add_div _ _
  have hm := Nat.mod_lt (H - 1) (by omega : 0 < j + 1)
  have hr : r + j * r < H := by rw [add_mul, one_mul] at hd; omega
  have hu : H ≤ (j + 1) * (r + 1) := by rw [mul_add, mul_one]; omega
  have hj : (r + 1) ^ (j + 1) ≤ Nat.card (Cube j H) := by
    have h := Nat.card_le_card_of_injective (smallCube hr) (smallCube_injective hr)
    simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, pow_succ, Nat.mul_comm (r+1)] using h
  exact (Nat.pow_le_pow_left hu _).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hj)

/-- The cubes on which two different Boolean vertices give the same shift. -/
noncomputable def diagonals (j H : ℕ) : Finset (Cube j H) :=
  Finset.univ.filter fun p => ¬ Function.Injective (vertex p)

private abbrev Witness (j : ℕ) := (Fin j → Bool) × (Fin j → Bool) × Fin j

private def Collides (p : Cube j H) (k : Witness j) : Prop :=
  k.1 k.2.2 ≠ k.2.1 k.2.2 ∧ cubeShift p.val.1 k.1 = cubeShift p.val.1 k.2.1

private theorem witness_exists (p : ↥(diagonals j H)) : ∃ k, Collides p.val k := by
  have hb : ¬ Function.Injective (vertex p.val) :=
    (Finset.mem_filter.mp p.property).2
  unfold Function.Injective at hb
  push Not at hb
  obtain ⟨ω, ω', he, hn⟩ := hb
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  refine ⟨(ω, ω', i), hi, ?_⟩
  have h1 := Finset.mem_Ico.mp (p.val.property ω)
  have h2 := Finset.mem_Ico.mp (p.val.property ω')
  unfold vertex at he
  change cubeShift p.val.val.1 ω = cubeShift p.val.val.1 ω'
  omega

/-- Record the base in the slot of one differing bit and all the other axis points. -/
private def encode (p : Cube j H) (i : Fin j) (a : Fin j) : Fin H :=
  if a = i then
    ⟨p.val.2.toNat, by have h := Finset.mem_Ico.mp p.base_mem; omega⟩
  else
    ⟨(p.val.2 + p.val.1 a).toNat, by have h := Finset.mem_Ico.mp (p.axis_mem a); omega⟩

private theorem recover_step {u v : Fin j → ℤ} {ω ω' : Fin j → Bool} {i : Fin j}
    (hω : ω i ≠ ω' i) (hu : cubeShift u ω = cubeShift u ω')
    (hv : cubeShift v ω = cubeShift v ω') (h : ∀ a, a ≠ i → u a = v a) : u i = v i := by
  have aux (w : Fin j → Bool) :
      cubeShift u w - cubeShift v w = if w i then u i - v i else 0 := by
    unfold cubeShift
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · cases w i <;> simp
    · intro a _ ha
      simp [h a ha]
    · simp
  have h₁ := aux ω
  have h₂ := aux ω'
  rw [hu, hv] at h₁
  cases e₁ : ω i <;> cases e₂ : ω' i <;> simp [e₁, e₂] at hω h₁ h₂ <;> omega

private theorem recover_cube {p q : Cube j H} {k : Witness j}
    (hp : Collides p k) (hq : Collides q k)
    (he : encode p k.2.2 = encode q k.2.2) : p = q := by
  have hb : p.val.2 = q.val.2 := by
    have hp' := Finset.mem_Ico.mp p.base_mem
    have hq' := Finset.mem_Ico.mp q.base_mem
    have ee := congrArg Fin.val (congrFun he k.2.2)
    simp only [encode, ↓reduceIte] at ee
    omega
  have hs (a : Fin j) (ha : a ≠ k.2.2) : p.val.1 a = q.val.1 a := by
    have hp' := Finset.mem_Ico.mp (p.axis_mem a)
    have hq' := Finset.mem_Ico.mp (q.axis_mem a)
    have ee := congrArg Fin.val (congrFun he a)
    simp only [encode, ha, ↓reduceIte] at ee
    omega
  apply Subtype.ext
  refine Prod.ext (funext fun a => ?_) hb
  by_cases ha : a = k.2.2
  · subst a
    exact recover_step hp.1 hp.2 hq.2 hs
  · exact hs a ha

/-- At a fixed collision and differing bit, H^j codes suffice. -/
theorem card_diagonals_le (j H : ℕ) :
    (diagonals j H).card ≤ (2 ^ j * (2 ^ j * j)) * H ^ j := by
  choose k hk using (@witness_exists j H)
  let code (p : ↥(diagonals j H)) := (k p, encode p.val (k p).2.2)
  have hinj : Function.Injective code := by
    intro p q h
    have he : k p = k q := congrArg Prod.fst h
    have ec : encode p.val (k p).2.2 = encode q.val (k q).2.2 := congrArg Prod.snd h
    rw [he] at ec
    exact Subtype.ext (recover_cube (he ▸ hk p) (hk q) ec)
  have hcard := Fintype.card_le_of_injective code hinj
  simpa only [Witness, Fintype.card_coe, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool] using hcard

theorem card_cube_pos (j : ℕ) (hH : 0 < H) : 0 < (Nat.card (Cube j H) : ℝ) := by
  have h : (window H).Nonempty := ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  exact Nat.cast_pos.mpr (card_supportedCube_pos j h)

/-- The fraction of degenerate cubes tends to zero, with order-dependent bound O(1/H). -/
theorem eventually_diagonals_lt (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ((diagonals j H).card : ℝ) / Nat.card (Cube j H) < δ := by
  let B : ℕ := 2 ^ j * (2 ^ j * j)
  let C : ℕ := B * (j + 1) ^ (j + 1)
  have hlim : Tendsto (fun H : ℕ => (C : ℝ) / H) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlim.eventually (gt_mem_nhds hδ)]
    with H hH hsmall
  refine lt_of_le_of_lt ?_ hsmall
  rw [div_le_div_iff₀ (card_cube_pos j hH) (by positivity)]
  have hmul : (diagonals j H).card * H ≤ C * Nat.card (Cube j H) := by
    calc
      _ ≤ B * H ^ j * H := Nat.mul_le_mul_right H (card_diagonals_le j H)
      _ = B * H ^ (j + 1) := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ B * ((j + 1) ^ (j + 1) * Nat.card (Cube j H)) :=
        Nat.mul_le_mul_left _ (card_cube_lower j hH)
      _ = _ := (Nat.mul_assoc _ _ _).symm
  exact_mod_cast hmul

end Chowla.Reverse
end

-- Chowla.LinearForms.Phase
/-! # Local phases and the normalization of interval Gowers norms

A unit phase on a subset suffices if its derivative is constant on each
family of parallel pairs in the subset. The phase need not extend to
a character of the ambient group.
-/

noncomputable section

open scoped BigOperators
open OAI.Erdos3

namespace Chowla.LinearForms

variable {G : Type*} [AddCommGroup G]

/-- Unit phases with constant increments along parallel pairs in Q. -/
structure IsFreimanPhase (Q : Finset G) (χ : G → ℂ) : Prop where
  unit : ∀ x ∈ Q, ‖χ x‖ = 1
  parallel : ∀ h x y, x ∈ Q → x + h ∈ Q → y ∈ Q → y + h ∈ Q →
    χ x * star (χ (x + h)) = χ y * star (χ (y + h))

private theorem unit_mul_star {c : ℂ} (hc : ‖c‖ = 1) : c * star c = 1 := by
  change c * starRingEnd ℂ c = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
  norm_num

/-- Pull back any character by a map preserving equal pair sums on Q. -/
theorem phase_of_pair_sums {A : Type*} [AddCommMonoid A]
    (Q : Finset G) (L : G → A)
    (hL : ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, ∀ w ∈ Q,
      x + y = z + w → L x + L y = L z + L w)
    (e : A → ℂ) (he : ∀ u v, e (u + v) = e u * e v) (hu : ∀ u, ‖e u‖ = 1) :
    IsFreimanPhase Q (fun x => e (L x)) := by
  refine ⟨fun x _ => hu _, ?_⟩
  intro h x y hx hxh hy hyh
  have heq : e (L x) * e (L (y + h)) = e (L y) * e (L (x + h)) := by
    rw [← he, ← he, hL x hx (y + h) hyh y hy (x + h) hxh (by abel)]
  calc
    _ = e (L x) * star (e (L (x + h))) * (e (L (y + h)) * star (e (L (y + h)))) := by
      rw [unit_mul_star (hu _), mul_one]
    _ = (e (L x) * e (L (y + h))) * (star (e (L (x + h))) * star (e (L (y + h)))) :=
      mul_mul_mul_comm _ _ _ _
    _ = e (L y) * star (e (L (y + h))) * (e (L (x + h)) * star (e (L (x + h)))) := by
      rw [heq]
      ring
    _ = _ := by rw [unit_mul_star (hu _), mul_one]

theorem IsFreimanPhase.derivative {Q : Finset G} {χ : G → ℂ}
    (hp : IsFreimanPhase Q χ) (h : G) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x ∈ Q, x + h ∈ Q → χ x * star (χ (x + h)) = c := by
  by_cases he : ∃ x ∈ Q, x + h ∈ Q
  · obtain ⟨y, hy, hyh⟩ := he
    refine ⟨χ y * star (χ (y + h)), ?_, fun x hx hxh => hp.parallel h x y hx hxh hy hyh⟩
    rw [norm_mul, norm_star, hp.unit _ hy, hp.unit _ hyh, mul_one]
  · exact ⟨1, by simp, fun x hx hxh => False.elim (he ⟨x, hx, hxh⟩)⟩

variable [Fintype G]

/-- A supported function may be multiplied by a Freiman phase without
    changing its Gowers norm at any order at least two. -/
theorem gowersNorm_mul_phase {s : ℕ} (hs : 2 ≤ s) {Q : Finset G}
    {χ : G → ℂ} (hp : IsFreimanPhase Q χ) (f : G → ℂ) (hf : ∀ x ∉ Q, f x = 0) :
    gowersNorm s (fun x => χ x * f x) = gowersNorm s f := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hs
  apply (pow_left_inj₀ (gowersNorm_nonneg (j + 1) _) (gowersNorm_nonneg (j + 1) _)
    (pow_ne_zero (j + 2) (by decide : (2 : ℕ) ≠ 0))).mp
  rw [gowersNorm_derivative, gowersNorm_derivative]
  apply Finset.expect_congr rfl
  intro h _
  obtain ⟨c, hc, hd⟩ := hp.derivative h
  have hder : multiplicativeDerivative (fun x => χ x * f x) h =
      fun x => c * multiplicativeDerivative f h x := by
    funext x
    simp only [multiplicativeDerivative, star_mul]
    by_cases hx : x ∈ Q
    · by_cases hxh : x + h ∈ Q
      · rw [← hd x hx hxh]
        ring
      · simp [hf _ hxh]
    · simp [hf _ hx]
  rw [hder, gowersNorm_const_mul, hc, one_mul]

variable [DecidableEq G]

theorem restrictedGowersNorm_mul_phase {s : ℕ} (hs : 2 ≤ s) {Q : Finset G}
    {χ : G → ℂ} (hp : IsFreimanPhase Q χ) (f : G → ℂ) :
    restrictedGowersNorm s Q (fun x => χ x * f x) = restrictedGowersNorm s Q f := by
  have he : restrictTo Q (fun x => χ x * f x) = fun x => χ x * restrictTo Q f x := by
    funext x
    by_cases hx : x ∈ Q <;> simp [restrictTo, hx]
  unfold restrictedGowersNorm
  rw [he, gowersNorm_mul_phase hs hp _ (by intro x hx; simp [restrictTo, hx])]

/-- The ambient norm of the zero extension is at most the relative norm. -/
theorem gowersNorm_le_restricted {s : ℕ} (hs : 0 < s) (Q : Finset G) (f : G → ℂ) :
    gowersNorm s (restrictTo Q f) ≤ restrictedGowersNorm s Q f := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  by_cases hQ : Q.Nonempty
  · unfold restrictedGowersNorm
    apply (le_div_iff₀ (gowersNorm_restrict_one_pos j hQ)).mpr
    apply mul_le_of_le_one_right (gowersNorm_nonneg _ _)
    apply gowersNorm_le_one
    intro x
    by_cases hx : x ∈ Q <;> simp [restrictTo, hx]
  · have he := Finset.not_nonempty_iff_eq_empty.mp hQ
    simp [he, restrictedGowersNorm]

/-- The reverse comparison costs at most the reciprocal density of Q. -/
theorem density_mul_restricted_le {s : ℕ} (hs : 0 < s) (Q : Finset G) (f : G → ℂ) :
    (Q.card : ℝ) / Fintype.card G * restrictedGowersNorm s Q f ≤
      gowersNorm s (restrictTo Q f) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  by_cases hQ : Q.Nonempty
  · have hden := norm_expect_le_gowersNorm j (restrictTo Q (fun _ => 1))
    rw [norm_expect_restrict_one] at hden
    refine (mul_le_mul_of_nonneg_right hden (restrictedGowersNorm_nonneg j Q f)).trans_eq ?_
    rw [restrictedGowersNorm, mul_div_cancel₀ _ (gowersNorm_restrict_one_pos j hQ).ne']
  · have he := Finset.not_nonempty_iff_eq_empty.mp hQ
    simp [he]

/-- A real-frequency wave, with frequency in radians. -/
noncomputable def wave (β : ℝ) (n : ℕ) : ℂ :=
  Complex.exp ((↑(β * n) : ℂ) * Complex.I)

theorem wave_add (β : ℝ) (m n : ℕ) : wave β (m + n) = wave β m * wave β n := by
  rw [wave, Nat.cast_add, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

theorem norm_wave (β : ℝ) (n : ℕ) : ‖wave β n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

section Window

variable {q a N : ℕ} [NeZero q]

/-- Pair sums on a window of length at most half the period lift to ℕ.
    The individual sums may lie beyond the first period. -/
theorem window_pair_sums {Q : Finset (ZMod q)} (hq : 2 * N ≤ q)
    (hQ : ∀ x ∈ Q, a ≤ x.val ∧ x.val < a + N) :
    ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, ∀ w ∈ Q, x + y = z + w →
      x.val + y.val = z.val + w.val := by
  have lift (u v : ZMod q) :
      u.val + v.val = (u + v).val ∨ u.val + v.val = (u + v).val + q := by
    rcases lt_or_ge (u.val + v.val) q with h | h
    · exact Or.inl (ZMod.val_add_of_lt h).symm
    · exact Or.inr (ZMod.val_add_val_of_le h)
  intro x hx y hy z hz w hw he
  have hxy := lift x y
  rw [he] at hxy
  have hzw := lift z w
  have hx' := hQ x hx
  have hy' := hQ y hy
  have hz' := hQ z hz
  have hw' := hQ w hw
  omega

/-- Arbitrary real frequencies give Freiman phases on short windows.
    The frequency may be unrelated to q. -/
theorem phase_of_window {Q : Finset (ZMod q)} (hq : 2 * N ≤ q)
    (hQ : ∀ x ∈ Q, a ≤ x.val ∧ x.val < a + N) (β : ℝ) :
    IsFreimanPhase Q (fun x => wave β x.val) :=
  phase_of_pair_sums Q ZMod.val (window_pair_sums hq hQ) (wave β) (wave_add β) (norm_wave β)

theorem restrictedGowersNorm_wave {s : ℕ} (hs : 2 ≤ s) {Q : Finset (ZMod q)}
    (hq : 2 * N ≤ q) (hQ : ∀ x ∈ Q, a ≤ x.val ∧ x.val < a + N)
    (β : ℝ) (f : ZMod q → ℂ) :
    restrictedGowersNorm s Q (fun x => wave β x.val * f x) = restrictedGowersNorm s Q f :=
  restrictedGowersNorm_mul_phase hs (phase_of_window hq hQ β) f

end Window

end Chowla.LinearForms
end

-- Chowla.LinearForms.Comparison
/-! # Two estimates for the sampled progression

The first estimate controls a change in the distinguished weight on p,
with the p and v windows normalized explicitly. The second controls a
field character of p by the norm of the starting function on v. A separate
estimate includes the case with no other shift.
-/

noncomputable section

open scoped BigOperators
open OAI.Erdos3

namespace Chowla.LinearForms

section Normalization

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Take the cutoff out of an expectation and retain its exact density. -/
theorem expect_restrict_mul (Q : Finset X) (f g : X → ℂ) :
    (𝔼 x, restrictTo Q f x * g x) =
      (Q.card : ℂ) / Fintype.card X * 𝔼 x ∈ Q, f x * g x := by
  have he (x : X) : restrictTo Q f x * g x = restrictTo Q (fun y => f y * g y) x := by
    by_cases hx : x ∈ Q <;> simp [restrictTo, hx]
  simp_rw [he]
  rw [expect_restrictTo, ← Finset.card_mul_expect, div_mul_eq_mul_div]

/-- Exact translation from two zero extensions to the normalized averages
    on their respective windows. Also holds when either window is empty. -/
theorem norm_restrict_two (S T : Finset X) (f b : X → ℂ) (F : X → X → ℂ) :
    ‖𝔼 p, 𝔼 v, restrictTo S f p * (restrictTo T b v * F p v)‖ =
      (S.card : ℝ) / Fintype.card X * ((T.card : ℝ) / Fintype.card X) *
        ‖𝔼 p ∈ S, 𝔼 v ∈ T, f p * (b v * F p v)‖ := by
  have he : (𝔼 p, 𝔼 v, restrictTo S f p * (restrictTo T b v * F p v)) =
      (S.card : ℂ) / Fintype.card X * ((T.card : ℂ) / Fintype.card X) *
        (𝔼 p ∈ S, 𝔼 v ∈ T, f p * (b v * F p v)) := by
    simp_rw [← Finset.mul_expect]
    rw [expect_restrict_mul, mul_assoc]
    congr 1
    rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro p _
    rw [expect_restrict_mul, mul_left_comm]
  rw [he, norm_mul, norm_mul, norm_div, norm_div]
  simp only [Complex.norm_natCast]

end Normalization

section One

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The case of just the starting word, with any admissible linear twist. -/
theorem start_only_bound {s : ℕ} (hs : 2 ≤ s) {T : Finset G} {θ : G → ℂ}
    (hθ : IsFreimanPhase T θ) (f : G → ℂ) :
    (T.card : ℝ) / Fintype.card G * ‖𝔼 v ∈ T, θ v * f v‖ ≤
      restrictedGowersNorm s T f := by
  have h := norm_expect_le_gowersNorm (s - 1) (restrictTo T (fun v => θ v * f v))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s), expect_restrictTo, ← Finset.card_mul_expect,
    norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, ← div_mul_eq_mul_div] at h
  exact h.trans ((gowersNorm_le_restricted (by omega : 0 < s) _ _).trans_eq
    (restrictedGowersNorm_mul_phase hs hθ f))

end One

section Prime

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]

/-- Prime-weight comparison. There are k + 1 shifted functions, including b
    at the starting coordinate. The prime weight f may be unbounded. -/
theorem prime_window_bound {k : ℕ} (hk : 0 < k) (h : Fin k → R)
    {S : Finset R} (T : Finset R) {χ : R → ℂ} (hχ : IsFreimanPhase S χ)
    (f b : R → ℂ) (g : Fin k → R → ℂ)
    (hb : ∀ x ∈ T, ‖b x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    (S.card : ℝ) / Fintype.card R * ((T.card : ℝ) / Fintype.card R) *
      ‖𝔼 p ∈ S, 𝔼 v ∈ T, (χ p * f p) * (b v * ∏ i, g i (v + h i * p))‖ ≤
        restrictedGowersNorm (k + 1) S f := by
  let H : Fin (k + 1) → R := Fin.cons 0 h
  let B : Fin (k + 1) → R → ℂ := Fin.cons (restrictTo T b) g
  have hB (i : Fin (k + 1)) (x : R) : ‖B i x‖ ≤ 1 := by
    cases i using Fin.cases with
    | zero =>
      change ‖restrictTo T b x‖ ≤ 1
      by_cases hx : x ∈ T
      · simpa only [restrictTo, ite_eq_left hx] using hb x hx
      · simp [restrictTo, hx]
    | succ i => exact hg i x
  have hprod (p v : R) : (∏ i, B i (v + H i * p)) =
      restrictTo T b v * ∏ i, g i (v + h i * p) := by
    rw [Fin.prod_univ_succ]
    simp only [B, H, Fin.cons_zero, Fin.cons_succ, zero_mul, add_zero]
  have hmain := progression_bound (Nat.succ_pos k) H
    (restrictTo S (fun p => χ p * f p)) B hB
  simp only [hprod] at hmain
  rw [norm_restrict_two S T _ _ (fun p v => ∏ i, g i (v + h i * p))] at hmain
  exact hmain.trans ((gowersNorm_le_restricted (Nat.succ_pos k) _ _).trans_eq
    (restrictedGowersNorm_mul_phase (by omega : 2 ≤ k + 1) hχ f))

end Prime

section Start

variable {K : Type*} [Field K] [Fintype K]

/-- Absorb the field character of p into the starting coordinate v and a
    single shifted coordinate v + hⱼ p. The distinguished starting function
    need not itself be bounded. -/
theorem character_start_bound {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (hks : k ≤ s)
    (h : Fin k → K) (hn : ∀ i, h i ≠ 0)
    (χ : K → ℂ) (hχ : ∀ x y, χ (x + y) = χ x * χ y) (hu : ∀ x, ‖χ x‖ = 1)
    (b : K → ℂ) (g : Fin k → K → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 p, 𝔼 v, χ p * (b v * ∏ i, g i (v + h i * p))‖ ≤ gowersNorm s b := by
  let j : Fin k := ⟨0, hk⟩
  let C : K → ℂ := fun v => χ (-v / h j)
  let G : Fin k → K → ℂ := fun i x =>
    (if i = j then χ (x / h j) else 1) * g i x
  have hC (x y : K) : C (x + y) = C x * C y := by
    unfold C
    rw [neg_add, add_div, hχ]
  have hG (i : Fin k) (x : K) : ‖G i x‖ ≤ 1 := by
    unfold G
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) _).trans (hg i x)
    split <;> simp [hu]
  have hprod (p v : K) : (∏ i, G i (v + h i * p)) =
      χ ((v + h j * p) / h j) * ∏ i, g i (v + h i * p) := by
    unfold G
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  have hfactor (p v : K) : C v * χ ((v + h j * p) / h j) = χ p := by
    unfold C
    rw [← hχ, ← add_div, neg_add_cancel_left, mul_comm, mul_div_cancel_right₀ _ (hn j)]
  have hpoint (p v : K) : C v * b v * (∏ i, G i (v + h i * p)) =
      χ p * (b v * ∏ i, g i (v + h i * p)) := by
    rw [hprod, ← hfactor p v]
    ring
  have H := (progression_start_bound hk 0 h (fun i => (hn i).symm)
    (fun v => C v * b v) G hG).trans (gowersNorm_mono hk hks _)
  simp only [zero_mul, add_zero, hpoint] at H
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hs
  exact H.trans_eq (gowersNorm_mul_character n C b hC (fun _ => hu _))

variable [DecidableEq K]

/-- Normalized starting-window estimate including a Freiman twist of the
    starting word and an arbitrary field character of p. -/
theorem character_window_bound {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (hks : k ≤ s)
    (h : Fin k → K) (hn : ∀ i, h i ≠ 0)
    (χ : K → ℂ) (hχ : ∀ x y, χ (x + y) = χ x * χ y) (hu : ∀ x, ‖χ x‖ = 1)
    {T : Finset K} {θ : K → ℂ} (hθ : IsFreimanPhase T θ)
    (f : K → ℂ) (g : Fin k → K → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    (T.card : ℝ) / Fintype.card K *
      ‖𝔼 p, 𝔼 v ∈ T, χ p * ((θ v * f v) * ∏ i, g i (v + h i * p))‖ ≤
        restrictedGowersNorm s T f := by
  have he := norm_restrict_two Finset.univ T χ (fun v => θ v * f v)
    (fun p v => ∏ i, g i (v + h i * p))
  have hc : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hχ' : restrictTo Finset.univ χ = χ := by
    funext x
    simp [restrictTo]
  rw [hχ', Finset.card_univ, div_self hc, one_mul] at he
  rw [← he]
  refine (character_start_bound hk hs hks h hn χ hχ hu _ g hg).trans ?_
  exact (gowersNorm_le_restricted (by omega : 0 < s) _ _).trans_eq
    (restrictedGowersNorm_mul_phase hs hθ f)

end Start

end Chowla.LinearForms
end

-- Chowla.LinearForms.Approximation
/-! # A finite comparison with two Fourier approximations

The model for the prime weight and both finite Fourier sums are parameters.
The first approximation is uniform on the prime window, with arbitrary
real frequencies allowed there. The second uses field characters with a
mean absolute error over the field. All normalization factors are explicit.
-/

noncomputable section

open scoped BigOperators
open OAI.Erdos3

namespace Chowla.LinearForms

/-- Sum a finite set of test estimates, charging the mean absolute error
    of the approximation against a bounded observable. -/
theorem finite_test_bound {X I : Type*} [Fintype I] (Q : Finset X)
    (z : X → ℂ) (hz : ∀ x, ‖z x‖ ≤ 1) (w : X → ℂ) (a : I → ℂ) (E : I → X → ℂ)
    {t B : ℝ} (ht : 0 ≤ t) (hE : ∀ i, t * ‖𝔼 x ∈ Q, E i x * z x‖ ≤ B)
    (err : X → ℝ) (he : ∀ x ∈ Q, ‖w x - ∑ i, a i * E i x‖ ≤ err x) :
    t * ‖𝔼 x ∈ Q, w x * z x‖ ≤ (∑ i, ‖a i‖) * B + t * 𝔼 x ∈ Q, err x := by
  let v := fun x => ∑ i, a i * E i x
  have hlin : (𝔼 x ∈ Q, v x * z x) = ∑ i, a i * (𝔼 x ∈ Q, E i x * z x) := by
    simp only [v, Finset.sum_mul, mul_assoc, Finset.expect_sum_comm, Finset.mul_expect]
  have hmain : t * ‖𝔼 x ∈ Q, v x * z x‖ ≤ (∑ i, ‖a i‖) * B := by
    rw [hlin, Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) ht).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hE i) (norm_nonneg _)
  have herr : ‖𝔼 x ∈ Q, (w x - v x) * z x‖ ≤ 𝔼 x ∈ Q, err x := by
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le_expect
    intro x hx
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hz x)).trans (he x hx)
  have hsplit : (𝔼 x ∈ Q, w x * z x) =
      (𝔼 x ∈ Q, v x * z x) + (𝔼 x ∈ Q, (w x - v x) * z x) := by
    simp_rw [sub_mul, Finset.expect_sub_distrib, add_sub_cancel]
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) ht).trans ?_
  rw [mul_add]
  exact add_le_add hmain (mul_le_mul_of_nonneg_left herr ht)

section Sample

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The starting word and its shifted copies, averaged on T. -/
noncomputable def sample {k : ℕ} (h : Fin k → K) (T : Finset K)
    (θ f : K → ℂ) (g : Fin k → K → ℂ) (p : K) : ℂ :=
  𝔼 v ∈ T, (θ v * f v) * ∏ i, g i (v + h i * p)

omit [Fintype K] [DecidableEq K] in
theorem norm_sample_le {k : ℕ} (h : Fin k → K) {T : Finset K} {θ : K → ℂ}
    (hθ : IsFreimanPhase T θ) (f : K → ℂ) (g : Fin k → K → ℂ)
    (hf : ∀ x ∈ T, ‖f x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1) (p : K) :
    ‖sample h T θ f g p‖ ≤ 1 := by
  by_cases hT : T.Nonempty
  · apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le hT
    intro v hv
    rw [norm_mul, norm_mul, hθ.unit v hv, one_mul, norm_prod]
    apply (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) (hf v hv)).trans
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hg i _)
  · simp [sample, Finset.not_nonempty_iff_eq_empty.mp hT]

/-- Compare a weight W to a model M on S in the sampled progression.
    The coefficients a approximate the outer factor A on S. The
    coefficients b approximate the entire zero-extended model A M.
    The difference W − M may take arbitrarily large values. -/
theorem sampled_comparison {I J : Type*} [Fintype I] [Fintype J]
    {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (hks : k ≤ s)
    (h : Fin k → K) (hn : ∀ i, h i ≠ 0) (S T : Finset K)
    {θ : K → ℂ} (hθ : IsFreimanPhase T θ)
    (f : K → ℂ) (g : Fin k → K → ℂ) (hf : ∀ x ∈ T, ‖f x‖ ≤ 1)
    (hg : ∀ i x, ‖g i x‖ ≤ 1) (W M A : K → ℂ)
    (a : I → ℂ) (χ : I → K → ℂ) (hχ : ∀ i, IsFreimanPhase S (χ i))
    (b : J → ℂ) (ψ : J → K → ℂ) (hψ : ∀ j x y, ψ j (x + y) = ψ j x * ψ j y)
    (hu : ∀ j x, ‖ψ j x‖ = 1)
    {ε : ℝ} (hA : ∀ p ∈ S, ‖A p - ∑ i, a i * χ i p‖ ≤ ε) :
    (S.card : ℝ) / Fintype.card K * ((T.card : ℝ) / Fintype.card K) *
      ‖𝔼 p ∈ S, A p * W p * sample h T θ f g p‖ ≤
      ((∑ i, ‖a i‖) * restrictedGowersNorm (k + 1) S (fun p => W p - M p) +
        (S.card : ℝ) / Fintype.card K * ((T.card : ℝ) / Fintype.card K) *
          (ε * 𝔼 p ∈ S, ‖W p - M p‖)) +
      ((∑ j, ‖b j‖) * restrictedGowersNorm s T f +
        (T.card : ℝ) / Fintype.card K *
          𝔼 p, ‖restrictTo S (fun x => A x * M x) p - ∑ j, b j * ψ j p‖) := by
  let z := sample h T θ f g
  have hz : ∀ p, ‖z p‖ ≤ 1 := norm_sample_le h hθ f g hf hg
  let d := (S.card : ℝ) / Fintype.card K
  let e := (T.card : ℝ) / Fintype.card K
  have hd : 0 ≤ d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have he : 0 ≤ e := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let D := fun p => W p - M p
  let R := fun p => A p * M p
  have h₁ (i : I) : d * e * ‖𝔼 p ∈ S, χ i p * D p * z p‖ ≤
      restrictedGowersNorm (k + 1) S D := by
    have hθf (x : K) (hx : x ∈ T) : ‖θ x * f x‖ ≤ 1 := by
      rw [norm_mul, hθ.unit x hx, one_mul]
      exact hf x hx
    simpa only [z, sample, d, e, Finset.mul_expect] using
      prime_window_bound hk h T (hχ i) D (fun x => θ x * f x) g hθf hg
  have h₂ (j : J) : e * ‖𝔼 p, ψ j p * z p‖ ≤ restrictedGowersNorm s T f := by
    simpa only [z, sample, e, Finset.mul_expect] using
      character_window_bound hk hs hks h hn (ψ j) (hψ j) (hu j) hθ f g hg
  have herr (p : K) (hp : p ∈ S) :
      ‖A p * D p - ∑ i, a i * (χ i p * D p)‖ ≤ ε * ‖D p‖ := by
    simp only [← mul_assoc, ← Finset.sum_mul, ← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hA p hp) (norm_nonneg _)
  have hfirst := finite_test_bound S z hz (fun p => A p * D p) a
    (fun i p => χ i p * D p) (mul_nonneg hd he) h₁ (fun p => ε * ‖D p‖) herr
  rw [← Finset.mul_expect] at hfirst
  have hsecond := finite_test_bound Finset.univ z hz (restrictTo S R) b ψ he h₂
    (fun p => ‖restrictTo S R p - ∑ j, b j * ψ j p‖) (fun _ _ => le_rfl)
  rw [expect_restrict_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast,
    ← mul_assoc, mul_comm e] at hsecond
  have hsplit : (𝔼 p ∈ S, A p * W p * z p) =
      (𝔼 p ∈ S, A p * D p * z p) + (𝔼 p ∈ S, R p * z p) := by
    rw [← Finset.expect_add_distrib]
    apply Finset.expect_congr rfl
    intro p _
    unfold D R
    ring
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (mul_nonneg hd he)).trans ?_
  rw [mul_add]
  exact add_le_add hfirst hsecond

end Sample

end Chowla.LinearForms
end

-- Chowla.Sieve.Polynomial
/-! # Testing the sieve discrepancy against a real polynomial phase

Every pair in a half-period window with a prescribed cyclic difference
has the same lifted difference. Taking a multiplicative derivative
therefore lowers the polynomial degree on the actual support. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 Polynomial
open scoped BigOperators

namespace Chowla.Sieve

/-- The standard period-one character of a real argument. -/
def ePhase (x : ℝ) : ℂ := CircleFourier.character x

@[simp] lemma ePhase_zero : ePhase 0 = 1 := by simp [ePhase]
@[simp] lemma norm_ePhase (x : ℝ) : ‖ePhase x‖ = 1 := CircleFourier.norm_character _

lemma ePhase_sub (x y : ℝ) : ePhase (x - y) = ePhase x * star (ePhase y) := by
  rw [ePhase, AddCircle.coe_sub, sub_eq_add_neg, CircleFourier.character_add,
    CircleFourier.character_neg]
  rfl

private lemma lower_degree {j : ℕ} {F : Polynomial ℝ} (hf : F.natDegree ≤ j+1)
    (h : ℝ) : (F - taylor h F).natDegree ≤ j := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_sub]
  rcases (show F.natDegree ≤ k by omega).eq_or_lt with he | he
  · rw [← he, coeff_taylor_natDegree, leadingCoeff, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt he,
      coeff_eq_zero_of_natDegree_lt ((natDegree_taylor F h).trans_lt he), sub_self]

variable {N M j P R : ℕ} [NeZero N]

private lemma supported_delta (hM : 2*M ≤ N) (h : ZMod N) :
    ∃ d : ℝ, ∀ x : ZMod N, x.val < M → (x+h).val < M →
      ((x+h).val:ℝ) = (x.val:ℝ) + d := by
  by_cases he : ∃ y : ZMod N, y.val < M ∧ (y+h).val < M
  · obtain ⟨y, hy, hyh⟩ := he
    refine ⟨((y+h).val:ℝ) - y.val, ?_⟩
    intro x hx hxh
    have heq := LinearForms.window_pair_sums (a := 0) (Q := univ.filter
      (fun z : ZMod N => z.val < M)) hM
      (fun z hz => ⟨Nat.zero_le _, by simpa only [zero_add] using (mem_filter.mp hz).2⟩)
      (x+h) (mem_filter.mpr ⟨mem_univ _, hxh⟩) y (mem_filter.mpr ⟨mem_univ _, hy⟩)
      x (mem_filter.mpr ⟨mem_univ _, hx⟩) (y+h) (mem_filter.mpr ⟨mem_univ _, hyh⟩)
      (by abel)
    have hreal : ((x+h).val:ℝ) + y.val = x.val + ((y+h).val:ℝ) := by exact_mod_cast heq
    linarith only [hreal]
  · exact ⟨0, fun x hx hxh => False.elim (he ⟨x, hx, hxh⟩)⟩

theorem gowersNorm_polynomial (hM : 2*M ≤ N) (F : Polynomial ℝ)
    (hf : F.natDegree ≤ j) (f : ZMod N → ℂ) (hs : ∀ x, M ≤ x.val → f x = 0) :
    gowersNorm (j+1) (fun x => ePhase (F.eval x.val) * f x) =
      gowersNorm (j+1) f := by
  induction j generalizing F f with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hf)]
    simp only [eval_C, gowersNorm_const_mul, norm_ePhase, one_mul]
  | succ j ih =>
    apply (pow_left_inj₀ (gowersNorm_nonneg (j+1) _) (gowersNorm_nonneg (j+1) _)
      (pow_ne_zero (j+2) (by decide : (2:ℕ) ≠ 0))).mp
    rw [gowersNorm_derivative, gowersNorm_derivative]
    refine expect_congr rfl fun h _ => ?_
    obtain ⟨d, hd⟩ := supported_delta hM h
    have he : multiplicativeDerivative (fun x => ePhase (F.eval x.val) * f x) h =
        fun x => ePhase ((F - taylor d F).eval x.val) * multiplicativeDerivative f h x := by
      funext x
      simp only [multiplicativeDerivative, star_mul]
      rcases lt_or_ge x.val M with hx | hx
      · rcases lt_or_ge (x+h).val M with hxh | hxh
        · rw [eval_sub, taylor_eval, ← hd x hx hxh, ePhase_sub]
          ring
        · simp [hs _ hxh]
      · simp [hs _ hx]
    rw [he, ih _ (lower_degree hf d) _ (by
      intro x hx
      simp only [multiplicativeDerivative, hs x hx, zero_mul])]

/-- Exact density factor for any summand supported on an initial interval. -/
theorem prefix_sum {a b : ℕ} (hb : b ≤ N) (f : ℕ → ℂ) :
    (∑ x : ZMod N, if x.val ∈ Ico a b then f x.val else 0) = ∑ n ∈ Ico a b, f n := by
  rw [← sum_filter]
  refine sum_bij (fun x _ => x.val) (fun _ hx => (mem_filter.mp hx).2)
    (fun _ _ _ _ he => ZMod.val_injective N he) ?_ (fun _ _ => rfl)
  intro n hn
  have he : (n : ZMod N).val = n := ZMod.val_natCast_of_lt ((mem_Ico.mp hn).2.trans_le hb)
  exact ⟨(n : ZMod N), mem_filter.mpr ⟨mem_univ _, he.symm ▸ hn⟩, he⟩

theorem polynomial_discrepancy {a b : ℕ} (hb : 2*b ≤ N) (F : Polynomial ℝ)
    (hf : F.natDegree ≤ j) :
    ‖∑ n ∈ Ico a b, ePhase (F.eval n) * ((weight (j+1) R P n : ℂ) - 1)‖ ≤
      (N:ℝ) * gowersNorm (j+1) (fluctuation (j+1) R P a b (N := N)) := by
  let f := fluctuation (j+1) R P a b (N := N)
  have hs (x : ZMod N) (hx : b ≤ x.val) : f x = 0 := by
    simp [f, fluctuation, Nat.not_lt.mpr hx]
  have ht := norm_expect_le_gowersNorm j (fun x => ePhase (F.eval x.val) * f x)
  rw [gowersNorm_polynomial hb F hf f hs, Fintype.expect_eq_sum_div_card,
    ZMod.card, norm_div, Complex.norm_natCast, div_le_iff₀' (Nat.cast_pos.mpr (NeZero.pos N))] at ht
  rw [← prefix_sum (N := N) (by omega : b ≤ N)]
  refine le_of_eq_of_le (congrArg norm (sum_congr rfl fun x _ => ?_)) ht
  simp [f, fluctuation, mul_ite]

end Chowla.Sieve
end
end

-- Chowla.Sieve.Square
/-! # Squaring before prime majorization

In the square, the two starting points differ by a new parameter d.
At fixed d both occurrences of a slope combine into a single bounded
function. Thus a k-term sample needs only the k-th Gowers norm of
the unbounded sieve discrepancy. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 Chowla.LinearForms
open scoped BigOperators

namespace Chowla.Sieve

section Ring
variable {K : Type*} [CommRing K] [Fintype K] {k : ℕ}

def progression (h : Fin k → K) (F : Fin k → K → ℂ) (p : K) : ℂ :=
  𝔼 v, ∏ i, F i (v + h i * p)

lemma progression_bound_one (h : Fin k → K) (F : Fin k → K → ℂ)
    (hF : ∀ i x, ‖F i x‖ ≤ 1) (p : K) :
    ‖progression h F p‖ ≤ 1 := by
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty ?_)
  intro v _
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hF i _

private lemma sq_complex (a : ℂ) : ((‖a‖^2 : ℝ) : ℂ) = a * star a := by
  change _ = a * starRingEnd ℂ a
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem progression_square (h : Fin k → K) (F : Fin k → K → ℂ) (p : K) :
    ((‖progression h F p‖^2 : ℝ) : ℂ) =
    𝔼 d, progression h (fun i => multiplicativeDerivative (F i) d) p := by
  let v (x : K) := ∏ i, F i (x + h i * p)
  rw [sq_complex]
  change (𝔼 x, v x) * star (𝔼 x, v x) = _
  rw [← gowersMoment_one]
  change (𝔼 d, 𝔼 x, v x * star (v (x+d))) = _
  refine expect_congr rfl fun d _ => expect_congr rfl fun x _ => ?_
  change v x * (starRingEnd ℂ) (v (x+d)) = _
  unfold v
  rw [map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [multiplicativeDerivative, starRingEnd_apply, add_right_comm x d]

theorem progression_square_test (hk : 0 < k) (h : Fin k → K) (F : Fin k → K → ℂ)
    (hF : ∀ i x, ‖F i x‖ ≤ 1) (b : K → ℂ) :
    ‖𝔼 p, b p * ((‖progression h F p‖^2 : ℝ) : ℂ)‖ ≤ gowersNorm k b := by
  simp only [progression_square, mul_expect]
  rw [expect_comm]
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty ?_)
  intro d _
  simp only [progression, mul_expect]
  apply progression_bound hk
  intro i x
  rw [multiplicativeDerivative, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hF i x)).trans (hF i _)

end Ring

section Field
variable {K : Type*} [Field K] [Fintype K] {k : ℕ}

theorem unweighted_square (h : Fin (k+1) → K) (F : Fin (k+1) → K → ℂ)
    (hne : ∀ i : Fin k, h 0 ≠ h i.succ) (hF : ∀ i x, ‖F i x‖ ≤ 1) :
    (𝔼 p, ‖progression h F p‖^2) ≤ gowersNorm (k+1) (F 0) := by
  have hb := progression_weighted_bound (h 0) (fun i : Fin k => h i.succ)
    hne (F 0) (fun p => star (progression h F p)) (fun i => F i.succ)
    (fun x => by rw [norm_star]; exact progression_bound_one h F hF x)
    (fun i => hF i.succ)
  have he (p : K) : (𝔼 v, star (progression h F p) *
      (F 0 (v + h 0 * p) * ∏ i : Fin k, F i.succ (v + h i.succ * p))) =
      ((‖progression h F p‖^2 : ℝ) : ℂ) := by
    rw [← mul_expect, sq_complex, mul_comm]
    congr 1
    unfold progression
    exact expect_congr rfl fun v _ => (Fin.prod_univ_succ (fun i => F i (v + h i * p))).symm
  simp only [he, ← complex_ofReal_expect, Complex.norm_real, Real.norm_eq_abs] at hb
  exact (le_abs_self _).trans hb

end Field

variable {s R P N : ℕ} [Fact N.Prime]

lemma weight_square (hs : 0 < s) (h : Fin s → ZMod N) (F : Fin s → ZMod N → ℂ)
    (hF : ∀ i x, ‖F i x‖ ≤ 1) (s₀ P R : ℕ) :
    (𝔼 p, weight s₀ R P p.val * ‖progression h F p‖^2) ≤
      (𝔼 p, ‖progression h F p‖^2) + gowersNorm s (fluctuation s₀ R P 0 N (N := N)) := by
  have hb := progression_square_test hs h F hF (fluctuation s₀ R P 0 N)
  have he (p : ZMod N) :
      fluctuation s₀ R P 0 N p * ((‖progression h F p‖^2 : ℝ) : ℂ) =
      ((weight s₀ R P p.val * ‖progression h F p‖^2 - ‖progression h F p‖^2 : ℝ) : ℂ) := by
    have hp : p.val ∈ Ico 0 N := mem_Ico.mpr ⟨Nat.zero_le _, p.val_lt⟩
    rw [fluctuation, ite_eq_left hp]
    push_cast
    ring
  simp only [he, ← complex_ofReal_expect, expect_sub_distrib, Complex.norm_real,
    Real.norm_eq_abs] at hb
  linarith [(le_abs_self _).trans hb]

end Chowla.Sieve
end
end

-- Chowla.Sieve.Sample
/-! # Arbitrary bounded prime weights in samples of linear forms -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 Chowla.LinearForms
open scoped BigOperators

namespace Chowla.Sieve

private lemma square_mean {ι : Type*} (T : Finset ι) (a b : ι → ℂ)
    (ha : ∀ n ∈ T, ‖a n‖ ≤ 1) :
    ‖𝔼 n ∈ T, a n * b n‖ ^ 2 ≤ 𝔼 n ∈ T, ‖b n‖^2 := by
  by_cases hT : T.Nonempty
  · have h : ‖𝔼 n ∈ T, a n * b n‖ ≤ 𝔼 n ∈ T, ‖b n‖ := by
      refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect ?_)
      intro n hn
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha n hn)
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    simpa only [mul_one, one_pow, expect_const hT] using
      expect_mul_sq_le_sq_mul_sq T (fun n => ‖b n‖) (fun _ => (1:ℝ))
  · simp [not_nonempty_iff_eq_empty.mp hT]

variable {N s R P k : ℕ}

/-- Remove the outer prime weight once, before the two Cauchy--Schwarz
estimates for the progression. Arbitrary subsets of primes are allowed. -/
theorem sample_majorized [NeZero N] (hR : 0 < R) (hP : threshold s R ≤ P)
    (S : Finset ℕ) (hS : ∀ n ∈ S, n.Prime ∧ P ≤ n ∧ n < N)
    (a : ℕ → ℂ) (ha : ∀ n ∈ S, ‖a n‖ ≤ 1) (b : ZMod N → ℂ) :
    Real.log P * (S.card / (N : ℝ)) * ‖𝔼 n ∈ S, a n * b n‖^2 ≤
      loss s R * 𝔼 x : ZMod N, weight s R P x.val * ‖b x‖^2 := by
  let φ (n : ℕ) : ZMod N := n
  let W (z : ZMod N) := weight s R P z.val * ‖b z‖^2
  have hφ (n : ℕ) (hn : n ∈ S) : (φ n).val = n := ZMod.val_natCast_of_lt (hS n hn).2.2
  have hin : Set.InjOn φ S := by
    intro i hi j hj he
    exact (hφ i hi).symm.trans ((congrArg ZMod.val he).trans (hφ j hj))
  have hw (x : ZMod N) : 0 ≤ W x := mul_nonneg (weight_nonneg _ _ _ _) (sq_nonneg _)
  have hl := (loss_pos s hR).le
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ P by
    exact_mod_cast ((threshold_gt s hR).le.trans hP))
  have hsum : Real.log P * (∑ n ∈ S, ‖b (φ n)‖^2) ≤ loss s R * ∑ x, W x := by
    calc
      _ ≤ loss s R * ∑ x ∈ S.image φ, W x := by
        rw [sum_image hin, mul_sum, mul_sum]
        refine sum_le_sum fun n hn => ?_
        obtain ⟨h₁, h₂, _⟩ := hS n hn
        change _ ≤ loss s R * (weight s R P (φ n).val * ‖b (φ n)‖^2)
        rw [hφ n hn, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (prime_le_weight hR hP h₁ h₂) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hw x) hl
  calc
    _ ≤ Real.log P * (S.card / (N : ℝ)) * (𝔼 n ∈ S, ‖b (φ n)‖^2) :=
      mul_le_mul_of_nonneg_left (square_mean S a (fun n => b (φ n)) ha) (by positivity)
    _ = (Real.log P * ∑ n ∈ S, ‖b (φ n)‖^2) / N := by
      rw [← card_mul_expect]
      ring
    _ ≤ (loss s R * ∑ x, W x) / N := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
    _ = _ := by rw [Fintype.expect_eq_sum_div_card, ZMod.card, mul_div_assoc]

variable [Fact N.Prime]

/-- The field endpoint. The characteristic N may be any prime large
enough for the tested integers. The other slopes need only differ
from the first. -/
theorem prime_progression (hks : k+1 ≤ s) (hR : 0 < R) (hP : threshold s R ≤ P)
    (S : Finset ℕ) (hS : ∀ n ∈ S, n.Prime ∧ P ≤ n ∧ n < N)
    (a : ℕ → ℂ) (ha : ∀ n ∈ S, ‖a n‖ ≤ 1)
    (h : Fin (k+1) → ZMod N) (F : Fin (k+1) → ZMod N → ℂ)
    (hne : ∀ i : Fin k, h 0 ≠ h i.succ) (hF : ∀ i x, ‖F i x‖ ≤ 1) :
    Real.log P * (S.card / (N : ℝ)) * ‖𝔼 n ∈ S, a n * progression h F n‖^2 ≤
      loss s R * (gowersNorm s (F 0) +
        gowersNorm s (fluctuation s R P 0 N (N := N))) := by
  refine (sample_majorized hR hP S hS a ha (progression h F)).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((weight_square (Nat.succ_pos k) h F hF s P R).trans
      (add_le_add ((unweighted_square h F hne hF).trans
        (gowersNorm_mono (Nat.succ_pos k) hks _))
        (gowersNorm_mono (Nat.succ_pos k) hks _))) (loss_pos _ hR).le

end Chowla.Sieve
end
end

-- Chowla.Swap.Pairs
/-! # Disjoint pairs of comparable primes and rational swaps

Greedily take the least remaining prime and pair it if possible. Skipping
a prime at least doubles the least possible size of the next one, so the
total lost reciprocal mass is bounded by a geometric series.
-/

noncomputable section

namespace Chowla.Swap
private theorem primes_large_sum (B n : ℕ) :
    ∃ t : Finset ℕ, (∀ p ∈ t, p.Prime ∧ B < p) ∧
      (n : ℝ) / 2 ≤ ∑ p ∈ t, (p : ℝ)⁻¹ := by
  induction n generalizing B with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ n ih =>
    let k := B + 1
    let s := (4 ^ (k.primesBelow.card + 1)).succ.primesBelow \ k.primesBelow
    have hs (p : ℕ) (hp : p ∈ s) : p.Prime ∧ B < p := by
      obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hp
      have hprime := (Nat.mem_primesBelow.mp h₁).2
      exact ⟨hprime, Nat.lt_of_not_ge fun h =>
        h₂ (Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le h, hprime⟩)⟩
    have hsum : (1 : ℝ) / 2 ≤ ∑ p ∈ s, (p : ℝ)⁻¹ := by
      simpa only [one_div, s] using one_half_le_sum_primes_ge_one_div k
    obtain ⟨t, ht, hmass⟩ := ih (max B (s.sup id))
    have hdisj : Disjoint s t := by
      refine Finset.disjoint_left.mpr ?_
      intro p hp hp'
      have hsup : p ≤ s.sup id := Finset.le_sup (f := id) hp
      exact ((ht p hp').2.not_ge) (hsup.trans (le_max_right _ _))
    refine ⟨s ∪ t, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with h | h
      · exact hs p h
      · exact ⟨(ht p h).1, (le_max_left _ _).trans_lt (ht p h).2⟩
    · rw [Finset.sum_union hdisj, Nat.cast_succ]
      linarith

/-- A finite greedy matching. A skipped minimum `p` leaves only entries
greater than `2 * p`, so its cost is covered by the change in the final term. -/
private theorem select_pairs (t : Finset ℕ) (C : ℕ) (hC : 0 < C)
    (hmin : ∀ p ∈ t, C ≤ p) :
    ∃ s : Finset (ℕ × ℕ),
      (∀ a ∈ s, a.1 ∈ t ∧ a.2 ∈ t ∧ a.1 < a.2 ∧ a.2 ≤ 2 * a.1) ∧
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b →
        Disjoint ({a.1, a.2} : Finset ℕ) {b.1, b.2}) ∧
      (∑ p ∈ t, (p : ℝ)⁻¹) ≤ 2 * (∑ a ∈ s, (a.1 : ℝ)⁻¹) + 2 * (C : ℝ)⁻¹ := by
  induction t using Finset.strongInductionOn generalizing C with
  | _ t ih =>
    by_cases ht : t.Nonempty
    · let p := t.min' ht
      have hp : p ∈ t := t.min'_mem ht
      have hp0 := hC.trans_le (hmin p hp)
      by_cases hpair : ∃ q ∈ t.erase p, q ≤ 2 * p
      · obtain ⟨q, hq, hle⟩ := hpair
        have hqt := Finset.mem_of_mem_erase hq
        have hlt : p < q := lt_of_le_of_ne (t.min'_le q hqt) (Finset.mem_erase.mp hq).1.symm
        let u := (t.erase p).erase q
        have hu : u ⊂ t :=
          Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset _ _) (Finset.erase_ssubset hp)
        obtain ⟨s, hs, hd, hm⟩ := ih u hu C hC (fun r hr => hmin r (hu.1 hr))
        have avoids (a : ℕ × ℕ) (ha : a ∈ s) :
            Disjoint ({p, q} : Finset ℕ) {a.1, a.2} := by
          refine Finset.disjoint_left.mpr ?_
          intro x hx hx'
          have hxu : x ∈ u := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with rfl | rfl
            · exact (hs a ha).1
            · exact (hs a ha).2.1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with h | h
          · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hxu)).1 h
          · exact (Finset.mem_erase.mp hxu).1 h
        have hnew : (p, q) ∉ s := fun h =>
          Finset.notMem_erase p t (Finset.mem_of_mem_erase (hs (p, q) h).1)
        refine ⟨insert (p, q) s, ?_, ?_, ?_⟩
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact ⟨hp, hqt, hlt, hle⟩
          · exact ⟨hu.1 (hs a ha).1, hu.1 (hs a ha).2.1, (hs a ha).2.2⟩
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | ha <;>
            rcases Finset.mem_insert.mp hb with rfl | hb
          · exact (hab rfl).elim
          · exact avoids b hb
          · exact (avoids a ha).symm
          · exact hd a ha b hb hab
        · rw [← t.add_sum_erase _ hp, ← (t.erase p).add_sum_erase _ hq, Finset.sum_insert hnew]
          have hweight : (q : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ :=
            inv_anti₀ (by positivity) (by exact_mod_cast hlt.le)
          dsimp only
          unfold u at hm
          linarith only [hm, hweight]
      · have hnext (q : ℕ) (hq : q ∈ t.erase p) : 2 * p ≤ q :=
          le_of_not_ge fun h => hpair ⟨q, hq, h⟩
        obtain ⟨s, hs, hd, hm⟩ :=
          ih (t.erase p) (Finset.erase_ssubset hp) (2 * p) (by positivity) hnext
        refine ⟨s, ?_, hd, ?_⟩
        · intro a ha
          exact ⟨Finset.mem_of_mem_erase (hs a ha).1, Finset.mem_of_mem_erase (hs a ha).2.1,
            (hs a ha).2.2⟩
        · rw [← t.add_sum_erase _ hp]
          have hweight : (p : ℝ)⁻¹ ≤ (C : ℝ)⁻¹ :=
            inv_anti₀ (by positivity) (by exact_mod_cast hmin p hp)
          rw [Nat.cast_mul, Nat.cast_ofNat, mul_inv_rev] at hm
          linarith only [hm, hweight]
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      refine ⟨∅, by simp, by simp, ?_⟩
      rw [Finset.sum_empty, Finset.sum_empty]
      positivity

/-- There are disjoint comparable prime pairs beyond any threshold whose
smaller members have arbitrarily large total reciprocal mass. -/
theorem exists_prime_pairs (B : ℕ) (K : ℝ) :
    ∃ s : Finset (ℕ × ℕ),
      (∀ a ∈ s, Nat.Prime a.1 ∧ Nat.Prime a.2 ∧ B < a.1 ∧ a.1 < a.2 ∧ a.2 ≤ 2 * a.1) ∧
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b →
        Disjoint ({a.1, a.2} : Finset ℕ) {b.1, b.2}) ∧
      K ≤ ∑ a ∈ s, (a.1 : ℝ)⁻¹ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * K + 4)
  obtain ⟨t, ht, hmass⟩ := primes_large_sum B n
  obtain ⟨s, hs, hd, hm⟩ := select_pairs t 1 Nat.one_pos (fun p hp => (ht p hp).1.pos)
  refine ⟨s, ?_, hd, ?_⟩
  · intro a ha
    obtain ⟨hp, hq, hlt, hle⟩ := hs a ha
    exact ⟨(ht a.1 hp).1, (ht a.2 hq).1, (ht a.1 hp).2, hlt, hle⟩
  · rw [Nat.cast_one, inv_one] at hm
    linarith only [hn, hmass, hm]

private theorem den_prime_ratio {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) :
    ((p : ℚ) / q).den = q := by
  have he := Rat.den_div_eq_of_coprime (a := (p : ℤ)) (b := (q : ℤ))
    (by exact_mod_cast hq.pos)
    (by simpa only [Int.natAbs_natCast] using (Nat.coprime_primes hp hq).mpr h)
  simpa only [Int.cast_natCast, Int.ofNat_inj] using he

/-- Large prime swaps send every site of a finite nonzero list outside
any fixed finite set. The reduced denominator of the ratio is the only
quantity that needs to be bounded. -/
theorem exists_swap_bound (J E : Finset ℚ) (hJ : 0 ∉ J) :
    ∃ B : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → B < p → B < q → p ≠ q →
      ∀ s ∈ J, (p : ℚ) / q * s ∉ E ∧ (q : ℚ) / p * s ∉ E := by
  let B := J.sup (fun s => E.sup (fun e => (e / s).den))
  have avoids (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hqB : B < q) (hpq : p ≠ q)
      (s : ℚ) (hs : s ∈ J) : (p : ℚ) / q * s ∉ E := by
    intro he
    have hs0 : s ≠ 0 := fun h => hJ (h ▸ hs)
    have hden : (((p : ℚ) / q * s) / s).den ≤ B :=
      (Finset.le_sup (f := fun e => (e / s).den) he).trans
        (Finset.le_sup (f := fun z => E.sup (fun e => (e / z).den)) hs)
    rw [mul_div_cancel_right₀ _ hs0, den_prime_ratio hp hq hpq] at hden
    exact hqB.not_ge hden
  exact ⟨B, fun p q hp hq hpB hqB hne s hs =>
    ⟨avoids p q hp hq hqB hne s hs, avoids q p hq hp hpB hne.symm s hs⟩⟩

end Chowla.Swap
end

-- Chowla.Swap.Deviation
/-! # Mean absolute errors of the two prime counts

The first count uses the initial segment of length bX. The second count uses
the longer initial segment of length 2bX and its own center. The reciprocal
mass of the first coordinates suffices for both error bounds.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Swap

variable (u : Cut) (b : ℕ)

/-- Mean absolute error of a count of distinct prime divisors. -/
theorem I_prime_deviation_le (a : Finset ℕ) (ha : ∀ p ∈ a, p.Prime) :
    I u b (fun _ n => |(∑ p ∈ a, if p ∣ n then (1 : ℝ) else 0) -
      (∑ p ∈ a, (p : ℝ)⁻¹)|) ≤ (b : ℝ) * √(∑ p ∈ a, (p : ℝ)⁻¹) := by
  rcases a.eq_empty_or_nonempty with h | h
  · subst a
    simp
  let μ := ∑ p ∈ a, (p : ℝ)⁻¹
  have hμ : 0 < μ := sum_pos (fun p hp => inv_pos.mpr (Nat.cast_pos.mpr (ha p hp).pos)) h
  let f : Obs := fun _ n => (∑ p ∈ a, if p ∣ n then (1 : ℝ) else 0) - μ
  have hf : Bdd f := (bdd_dvd_count a).sub (bdd_const μ)
  have hs := Real.sq_sqrt hμ.le
  have hpoint (X n : ℕ) : 2 * √μ * |f X n| ≤ (f X n)^2 + μ := by
    have hsq := sq_nonneg (√μ - |f X n|)
    rw [sub_sq, hs, sq_abs] at hsq
    linarith only [hsq]
  have hi := I_mono u b ((bdd_const (2 * √μ)).mul hf.abs) (hf.sq.add (bdd_const μ)) hpoint
  rw [I_const_mul u b _ hf.abs, I_add u b hf.sq (bdd_const μ), I_const] at hi
  have hv : I u b (fun X n => (f X n)^2) ≤ b * μ := I_prime_variance_le u b a ha
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.sqrt_pos.mpr hμ))
  calc
    _ ≤ b * μ + b * μ := hi.trans (add_le_add_left hv _)
    _ = 2 * √μ * ((b : ℝ) * √μ) := by
      calc
        _ = 2 * (b : ℝ) * μ := by ring
        _ = 2 * (b : ℝ) * (√μ)^2 := by rw [hs]
        _ = _ := by ring

/-- Injective labels can be summed over their original index set. -/
theorem I_prime_deviation_indexed {α : Type*} (s : Finset α) (r : α → ℕ)
    (hr : Set.InjOn r (s : Set α)) (hp : ∀ i ∈ s, (r i).Prime) :
    I u b (fun _ n => |(∑ i ∈ s, if r i ∣ n then (1 : ℝ) else 0) -
      (∑ i ∈ s, (r i : ℝ)⁻¹)|) ≤ (b : ℝ) * √(∑ i ∈ s, (r i : ℝ)⁻¹) := by
  have hp' : ∀ p ∈ s.image r, p.Prime := by
    intro p h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact hp i hi
  simpa only [sum_image hr] using I_prime_deviation_le u b (s.image r) hp'

theorem pair_images_injective (s : Finset (ℕ × ℕ))
    (hd : ∀ a ∈ s, ∀ c ∈ s, a ≠ c → Disjoint ({a.1, a.2} : Finset ℕ) {c.1, c.2}) :
    Set.InjOn Prod.fst (s : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (s : Set (ℕ × ℕ)) := by
  constructor
  · intro a ha c hc he
    by_contra hne
    exact disjoint_left.mp (hd a ha c hc hne) (show a.1 ∈ ({a.1, a.2} : Finset ℕ) by simp)
      (by simp [he])
  · intro a ha c hc he
    by_contra hne
    exact disjoint_left.mp (hd a ha c hc hne) (show a.2 ∈ ({a.1, a.2} : Finset ℕ) by simp)
      (by simp [he])

/-- The reciprocal mass of the second coordinates is bounded by that of the first. -/
theorem pair_mass_le (s : Finset (ℕ × ℕ)) (hp : ∀ a ∈ s, 0 < a.1 ∧ a.1 ≤ a.2) :
    (∑ a ∈ s, (a.2 : ℝ)⁻¹) ≤ ∑ a ∈ s, (a.1 : ℝ)⁻¹ := by
  refine sum_le_sum fun a ha => ?_
  simpa only [one_div] using one_div_le_one_div_of_le
    (Nat.cast_pos.mpr (hp a ha).1 : (0 : ℝ) < a.1) (Nat.cast_le.mpr (hp a ha).2)

/-- Simultaneous deviation estimates for the two counts of a prime matching. -/
theorem pair_deviation_le {B : ℕ} (s : Finset (ℕ × ℕ))
    (hs : ∀ a ∈ s, Nat.Prime a.1 ∧ Nat.Prime a.2 ∧ B < a.1 ∧ a.1 < a.2 ∧ a.2 ≤ 2 * a.1)
    (hd : ∀ a ∈ s, ∀ c ∈ s, a ≠ c → Disjoint ({a.1, a.2} : Finset ℕ) {c.1, c.2}) :
    I u b (fun _ n => |(∑ a ∈ s, if a.1 ∣ n then (1 : ℝ) else 0) -
        (∑ a ∈ s, (a.1 : ℝ)⁻¹)|) ≤ (b : ℝ) * √(∑ a ∈ s, (a.1 : ℝ)⁻¹) ∧
    I u (2*b) (fun _ n => |(∑ a ∈ s, if a.2 ∣ n then (1 : ℝ) else 0) -
        (∑ a ∈ s, (a.2 : ℝ)⁻¹)|) ≤ 2 * (b : ℝ) * √(∑ a ∈ s, (a.1 : ℝ)⁻¹) := by
  obtain ⟨hfst, hsnd⟩ := pair_images_injective s hd
  have hm := pair_mass_le s (fun a ha => ⟨(hs a ha).1.pos, (hs a ha).2.2.2.1.le⟩)
  refine ⟨I_prime_deviation_indexed u b s Prod.fst hfst (fun a ha => (hs a ha).1), ?_⟩
  apply (I_prime_deviation_indexed u (2*b) s Prod.snd hsnd (fun a ha => (hs a ha).2.1)).trans
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (by positivity)

/-- Disjoint comparable prime pairs of any prescribed reciprocal mass with both
absolute error bounds on the ordinary law. -/
theorem exists_prime_pairs_deviation (B : ℕ) (K : ℝ) :
    ∃ s : Finset (ℕ × ℕ),
      (∀ a ∈ s, Nat.Prime a.1 ∧ Nat.Prime a.2 ∧ B < a.1 ∧ a.1 < a.2 ∧ a.2 ≤ 2 * a.1) ∧
      (∀ a ∈ s, ∀ c ∈ s, a ≠ c → Disjoint ({a.1, a.2} : Finset ℕ) {c.1, c.2}) ∧
      K ≤ (∑ a ∈ s, (a.1 : ℝ)⁻¹) ∧
      I u b (fun _ n => |(∑ a ∈ s, if a.1 ∣ n then (1 : ℝ) else 0) -
        (∑ a ∈ s, (a.1 : ℝ)⁻¹)|) ≤ (b : ℝ) * √(∑ a ∈ s, (a.1 : ℝ)⁻¹) ∧
      I u (2*b) (fun _ n => |(∑ a ∈ s, if a.2 ∣ n then (1 : ℝ) else 0) -
        (∑ a ∈ s, (a.2 : ℝ)⁻¹)|) ≤ 2 * (b : ℝ) * √(∑ a ∈ s, (a.1 : ℝ)⁻¹) := by
  obtain ⟨s, hs, hd, hK⟩ := exists_prime_pairs B K
  exact ⟨s, hs, hd, hK, pair_deviation_le u b s hs hd⟩

end Chowla.Swap
end
end

-- Chowla.Swap.Transport
/-! # Positive observations under prime swaps

Changing p to q sends the positive initial segment of length bX to a subset
of the q-multiples in the initial segment of length 2bX. Summing first and
then using the second coordinate deviation controls the total cost
without any independence assumption on the observation.
-/

noncomputable section
noncomputable section
open Filter Finset Chowla.Law
namespace Chowla.Swap

variable (u : Cut) (b : ℕ) {f : Obs}

lemma bdd_guard_dvd (d : ℕ) (hf : Bdd f) :
    Bdd fun X n => if d ∣ n then f X n else 0 := by
  simpa only [ite_mul, one_mul, zero_mul] using (bdd_dvd d).mul hf

lemma bdd_swap (p q : ℕ) (hf : Bdd f) :
    Bdd fun X n => if p ∣ n then f X (q*(n/p)) else 0 :=
  bdd_guard_dvd p (hf.comp (fun n => q*(n/p)))

lemma sum_dvd_mul (N d : ℕ) (g : ℕ → ℝ) :
    (∑ i ∈ range N, if d ∣ i + 1 then g (i+1) else 0) =
      ∑ i ∈ range (N / d), g (d * (i + 1)) := by
  rw [← sum_dvd_div N d (fun n => g (d*n))]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : d ∣ i + 1
  · rw [ite_eq_left hi, ite_eq_left hi, Nat.mul_div_cancel' hi]
  · rw [ite_eq_right hi, ite_eq_right hi]

/-- Changing a divisor p into q at most twice as large, for a nonnegative
observation. This holds already on every finite grid. -/
theorem I_swap_le {p q : ℕ} (hf : Bdd f) (h0 : ∀ X n, 0 ≤ f X n)
    (hp : 0 < p) (hq : 0 < q) (hqp : q ≤ 2*p) :
    I u b (fun X n => if p ∣ n then f X (q*(n/p)) else 0) ≤
      I u (2*b) (fun X n => if q ∣ n then f X n else 0) := by
  apply le_of_tendsto_of_tendsto (tendsto_I u b (bdd_swap p q hf))
    (tendsto_I u (2*b) (bdd_guard_dvd q hf))
  refine Eventually.of_forall fun X => ?_
  have hlen : b * X / p ≤ 2 * b * X / q := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    calc
      _ ≤ b * X / p * (2 * p) := Nat.mul_le_mul_left _ hqp
      _ = 2 * (b * X / p * p) := by ring
      _ ≤ 2 * (b * X) := Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le hp).mp le_rfl)
      _ = _ := by rw [Nat.mul_assoc]
  simp only [raw]
  rw [sum_dvd_div (b*X) p (fun n => f X (q*n)), sum_dvd_mul (2*b*X) q (f X)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact sum_le_sum_of_subset_of_nonneg (range_mono hlen) (fun i _ _ => h0 X _)

/-- Aggregate transport bound with the reciprocal mass of the second
coordinates in the main term and that of the first in the error. -/
theorem I_swap_sum_le {B : ℕ} (s : Finset (ℕ × ℕ))
    (hs : ∀ a ∈ s, Nat.Prime a.1 ∧ Nat.Prime a.2 ∧ B < a.1 ∧ a.1 < a.2 ∧ a.2 ≤ 2 * a.1)
    (hd : ∀ a ∈ s, ∀ c ∈ s, a ≠ c → Disjoint ({a.1, a.2} : Finset ℕ) {c.1, c.2})
    {C : ℝ} (hf : ∀ X n, |f X n| ≤ C) (h0 : ∀ X n, 0 ≤ f X n) :
    I u b (fun X n => ∑ a ∈ s, if a.1 ∣ n then f X (a.2*(n/a.1)) else 0) ≤
      (∑ a ∈ s, (a.2 : ℝ)⁻¹) * I u (2*b) f +
      2 * (b : ℝ) * √(∑ a ∈ s, (a.1 : ℝ)⁻¹) * C := by
  let μ := ∑ a ∈ s, (a.2 : ℝ)⁻¹
  let w : Obs := fun _ n => ∑ a ∈ s, if a.2 ∣ n then (1 : ℝ) else 0
  have hw : Bdd w := bdd_sum s (fun a _ n => if a.2 ∣ n then (1 : ℝ) else 0)
    (fun a _ => bdd_dvd a.2)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf 0 0)
  have hb : Bdd f := ⟨C, hf⟩
  have herr := (hw.sub (bdd_const μ)).abs
  calc
    _ ≤ I u (2*b) (fun X n => ∑ a ∈ s, if a.2 ∣ n then f X n else 0) := by
      rw [I_sum u b s (fun a X n => if a.1 ∣ n then f X (a.2*(n/a.1)) else 0)
            (fun a _ => bdd_swap _ _ hb),
          I_sum u (2*b) s (fun a X n => if a.2 ∣ n then f X n else 0)
            (fun a _ => bdd_guard_dvd _ hb)]
      refine sum_le_sum fun a ha => ?_
      obtain ⟨hp, hq, _, _, hqp⟩ := hs a ha
      exact I_swap_le u b hb h0 hp.pos hq.pos hqp
    _ = I u (2*b) (fun X n => w X n * f X n) := by
      simp only [w, sum_mul, ite_mul, one_mul, zero_mul]
    _ ≤ I u (2*b) (fun X n => μ * f X n + |w X n - μ| * C) := by
      apply I_mono u _ (hw.mul hb) (((bdd_const μ).mul hb).add (herr.mul (bdd_const C)))
      intro X n
      have hk := mul_le_mul (le_abs_self (w X n - μ)) ((le_abs_self _).trans (hf X n))
        (h0 X n) (abs_nonneg _)
      rw [sub_mul] at hk
      exact sub_le_iff_le_add'.mp hk
    _ ≤ _ := by
      rw [I_add u _ ((bdd_const μ).mul hb) (herr.mul (bdd_const C)),
        I_const_mul u _ _ hb, I_mul_const u _ herr]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (pair_deviation_le u b s hs hd).2 hC)

end Chowla.Swap
end
end

-- Chowla.Sample.Mask
/-! # Independent samples of a finite set of sites

All expectations below are finite sums. The masks containing a fixed block
of queries have total probability equal to the prescribed power of θ.
-/

noncomputable section
open Finset
noncomputable section
namespace Chowla.Sample

variable {θ : ℝ} {S T R : Finset ℤ}

def weight (θ : ℝ) (S M : Finset ℤ) : ℝ :=
  θ ^ M.card * (1 - θ) ^ (S \ M).card

def avg (θ : ℝ) (S : Finset ℤ) (f : Finset ℤ → ℝ) : ℝ :=
  ∑ M ∈ S.powerset, weight θ S M * f M

def hit (T M : Finset ℤ) : ℝ := if T ⊆ M then 1 else 0

theorem weight_pos (hθ : 0 < θ) (hθ' : θ < 1) (S M : Finset ℤ) :
    0 < weight θ S M :=
  mul_pos (pow_pos hθ _) (pow_pos (sub_pos.mpr hθ') _)

theorem weight_sum (θ : ℝ) (S : Finset ℤ) : ∑ M ∈ S.powerset, weight θ S M = 1 := by
  simpa only [weight, prod_const, add_sub_cancel, add_sub_cancel_left, add_sub_cancel_right,
    (add_sub_assoc'), ← add_sub_assoc, add_sub_cancel_left, add_sub_cancel_right, one_pow]
    using (prod_add (fun _ : ℤ => θ) (fun _ => 1 - θ) S).symm

theorem avg_hit (θ : ℝ) (h : T ⊆ S) : avg θ S (hit T) = θ ^ T.card := by
  calc
    _ = ∑ M ∈ S.powerset with T ⊆ M, weight θ S M := by
      simp only [avg, hit, mul_ite, mul_one, mul_zero, sum_filter]
    _ = ∑ M ∈ (S \ T).powerset, θ ^ T.card * weight θ (S \ T) M := by
      refine sum_nbij' (· \ T) (· ∪ T) ?_ ?_ ?_ ?_ ?_
      · intro M hM
        exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hM).1) Subset.rfl)
      · intro M hM
        exact mem_filter.mpr ⟨mem_powerset.mpr
          (union_subset ((mem_powerset.mp hM).trans sdiff_subset) h), subset_union_right⟩
      · intro M hM
        exact sdiff_union_of_subset (mem_filter.mp hM).2
      · intro M hM
        exact union_sdiff_cancel_right (disjoint_sdiff.symm.mono_left (mem_powerset.mp hM))
      · intro M hM
        have hTM := (mem_filter.mp hM).2
        have eq : (S \ T) \ (M \ T) = S \ M := by
          ext x
          simp only [mem_sdiff]
          constructor
          · rintro ⟨⟨hx, ht⟩, hm⟩
            exact ⟨hx, fun h' => hm ⟨h', ht⟩⟩
          · rintro ⟨hx, hm⟩
            exact ⟨⟨hx, fun ht => hm (hTM ht)⟩, fun h' => hm h'.1⟩
        have c : M.card = T.card + (M \ T).card := by
          rw [card_sdiff_of_subset hTM, Nat.add_sub_of_le (card_le_card hTM)]
        unfold weight
        rw [eq, c, pow_add, mul_assoc]
    _ = _ := by rw [← mul_sum, weight_sum, mul_one]

theorem avg_sum {ι : Type*} (θ : ℝ) (S : Finset ℤ) (s : Finset ι)
    (f : ι → Finset ℤ → ℝ) :
    avg θ S (fun M => ∑ i ∈ s, f i M) = ∑ i ∈ s, avg θ S (f i) := by
  simp only [avg, mul_sum]
  exact sum_comm

theorem avg_mul (θ : ℝ) (S : Finset ℤ) (a : ℝ) (f : Finset ℤ → ℝ) :
    avg θ S (fun M => a * f M) = a * avg θ S f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_div (θ : ℝ) (S : Finset ℤ) (f : Finset ℤ → ℝ) (a : ℝ) :
    avg θ S (fun M => f M / a) = avg θ S f / a := by
  simp only [avg, ← mul_div_assoc, sum_div]

theorem avg_card (θ : ℝ) (S : Finset ℤ) :
    avg θ S (fun M => M.card) = S.card * θ := by
  calc
    _ = avg θ S (fun M => ∑ i ∈ S, hit {i} M) := by
      apply sum_congr rfl
      intro M hM
      have h : S.filter (· ∈ M) = M := by
        ext i
        simp only [mem_filter, and_iff_right_iff_imp]
        exact fun hi => mem_powerset.mp hM hi
      simp only [hit, singleton_subset_iff, ← sum_filter, h, sum_const, nsmul_eq_mul, mul_one]
    _ = _ := by
      rw [avg_sum _ _ _ (fun i => hit {i})]
      calc
        _ = ∑ _i ∈ S, θ := by
          apply sum_congr rfl
          intro i hi
          rw [avg_hit θ (singleton_subset_iff.mpr hi), card_singleton, pow_one]
        _ = _ := by simp

/-- Horvitz–Thompson multiplier for a complete query set of size k. -/
def probe (θ : ℝ) (k : ℕ) (T M : Finset ℤ) : ℝ := hit T M / θ ^ k

variable {k : ℕ}

theorem avg_probe (hθ : 0 < θ) (h : T ⊆ S) (ht : T.card = k) :
    avg θ S (probe θ k T) = 1 := by
  unfold probe
  rw [avg_div, avg_hit _ h, ht, div_self (pow_pos hθ _).ne']

theorem avg_cov (hθ : 0 < θ) (h : T ⊆ S) (ht : T.card = k)
    (h' : R ⊆ S) (hr : R.card = k) :
    avg θ S (fun M => (probe θ k T M - 1) * (probe θ k R M - 1)) =
      θ ^ (T ∪ R).card / (θ^k * θ^k) - 1 := by
  have he : (fun M => probe θ k T M * probe θ k R M) =
      (fun M => hit (T ∪ R) M / (θ ^ k * θ ^ k)) := by
    funext M
    rw [probe, probe, div_mul_div_comm]
    congr 1
    simp only [hit, union_subset_iff]
    split <;> split <;> simp_all
  have main : avg θ S (fun M => probe θ k T M * probe θ k R M) =
      θ ^ (T ∪ R).card / (θ ^ k * θ ^ k) := by
    rw [he, avg_div, avg_hit _ (union_subset h h')]
  have eq : avg θ S (fun M => (probe θ k T M - 1) * (probe θ k R M - 1)) =
      avg θ S (fun M => probe θ k T M * probe θ k R M) -
      avg θ S (probe θ k T) - avg θ S (probe θ k R) +
      ∑ M ∈ S.powerset, weight θ S M := by
    unfold avg
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq, main, avg_probe hθ h ht, avg_probe hθ h' hr, weight_sum]
  ring

theorem abs_cov_le (hθ : 0 < θ) (hθ' : θ ≤ 1) (h : T ⊆ S) (ht : T.card = k)
    (h' : R ⊆ S) (hr : R.card = k) :
    |avg θ S (fun M => (probe θ k T M - 1) * (probe θ k R M - 1))| ≤
      if Disjoint T R then 0 else 1/θ^k := by
  rw [avg_cov hθ h ht h' hr]
  have hk := pow_pos hθ k
  split
  next hd =>
    rw [card_union_of_disjoint hd, ht, hr, pow_add, div_self (mul_pos hk hk).ne',
      sub_self, abs_zero]
  next =>
    have hu := pow_le_pow_of_le_one hθ.le hθ'
      (show k ≤ (T ∪ R).card from ht ▸ card_le_card subset_union_left)
    have hl := pow_le_pow_of_le_one hθ.le hθ'
      (show (T ∪ R).card ≤ k+k by simpa only [ht, hr] using card_union_le T R)
    rw [pow_add] at hl
    rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ (mul_pos hk hk)).mpr (by simpa using hl)))]
    apply (sub_le_self _ zero_le_one).trans
    rw [div_le_div_iff₀ (mul_pos hk hk) hk, one_mul]
    exact mul_le_mul_of_nonneg_right hu hk.le

/-- Simultaneous choice with small cardinality and small error. -/
theorem exists_mask (hθ : 0 < θ) (hθ' : θ < 1)
    (f : Finset ℤ → ℝ) (hf : ∀ M ⊆ S, 0 ≤ f M)
    {E C : ℝ} (hE : 0 < E) (hC : 0 < C)
    (he : avg θ S f ≤ E) (hc : S.card * θ ≤ C) :
    ∃ M ⊆ S, f M ≤ 2*E ∧ (M.card : ℝ) ≤ 2*C := by
  have hs : ∑ M ∈ S.powerset, weight θ S M * (f M / E + M.card / C) ≤
      ∑ M ∈ S.powerset, weight θ S M * 2 := by
    have ee := avg_div θ S f E
    have ec := avg_div θ S (fun M => M.card) C
    rw [avg_card] at ec
    simp only [mul_add, sum_add_distrib, ← sum_mul, weight_sum, one_mul]
    change avg θ S (fun M => f M / E) + avg θ S (fun M => M.card / C) ≤ 2
    rw [ee, ec]
    linarith only [(div_le_one hE).mpr he, (div_le_one hC).mpr hc]
  obtain ⟨M,hM,hm⟩ := exists_le_of_sum_le (powerset_nonempty S) hs
  have h := le_of_mul_le_mul_left hm (weight_pos hθ hθ' _ _)
  refine ⟨M, mem_powerset.mp hM, (div_le_iff₀ hE).mp ?_, (div_le_iff₀ hC).mp ?_⟩
  · exact (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hC.le)).trans h
  · exact (le_add_of_nonneg_left (div_nonneg (hf M (mem_powerset.mp hM)) hE.le)).trans h

end Chowla.Sample
end
end
