import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A010MarkedArithmetic
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A038Levels

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Ladder.Start
/-! # From sliding intervals to the first aligned length

On each short aligned block only 2h sliding tests can contribute.
Multiplying their sum by n on [X,3X] costs at most 3X, by summing
tail restrictions. This inserts the harmonic weights exactly and uses
the single window I(2X,1), including both end blocks.
-/

noncomputable section
noncomputable section

open scoped ComplexConjugate

namespace ArrayChowla.Ladder
open Levels Levels.Harmonic

variable {X h H : ℕ} {W : Waves} {a f : Word} {A : ℕ → Word} {k c : ℝ}

/-- A test is zero away from its specified sliding interval. -/
def On (u h : ℕ) (a : Word) : Prop := ∀ n, a n ≠ 0 → u ≤ n ∧ n < u+h

/-- Witnesses for a large mean of local correlations. -/
structure SlidingTests (W : Waves) (X h : ℕ) (A : ℕ → Word) : Prop where
  wave : ∀ u ∈ Finset.Ico X (2*X), A u ∈ W.atoms
  supp : ∀ u ∈ Finset.Ico X (2*X), On u h (A u)

def combined (X : ℕ) (A : ℕ → Word) : Word :=
  ∑ u ∈ Finset.Ico X (2*X), A u

theorem scaled_sum {ι : Type*} {b : ι → Word} (s : Finset ι)
    (hb : ∀ i ∈ s, W.Scaled 1 (b i)) :
    W.Scaled s.card (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Waves.Scaled.zero _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      (add_comm) (s.card:ℝ)]
    exact (hb i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hb j (Finset.mem_insert_of_mem hj)) zero_le_one (by positivity)

namespace SlidingTests

variable (D : SlidingTests W X h A)
include D

theorem supported (_hx : 0 < X) (hh : h ≤ X) (n : ℕ) (hn : combined X A n ≠ 0) :
    X ≤ n ∧ n ≤ 3*X := by
  have ht : ∃ u ∈ Finset.Ico X (2*X), A u n ≠ 0 := by
    by_contra! h
    apply hn
    rw [combined,Finset.sum_apply]
    exact Finset.sum_eq_zero h
  obtain ⟨u,hu,ha⟩ := ht
  obtain ⟨h₁,h₂⟩ := D.supp u hu n ha
  obtain ⟨h₃,h₄⟩ := Finset.mem_Ico.mp hu
  omega

theorem aligned (hx : 0 < X) (hh : h ≤ X) (hs : H ≤ h) :
    W.Aligned H (2*(h:ℝ)) (combined X A) where
  nonneg := by positivity
  at_zero := by
    by_contra h
    exact hx.not_ge (D.supported hx hh 0 h).1
  read i := by
    let S := Finset.Ico X (2*X)
    let T := S.filter (fun u => u ≤ (i+1)*H ∧ i*H < u+h)
    have hsub : T ⊆ Finset.Ioc (i*H-h) ((i+1)*H) := by
      intro u hu
      obtain ⟨hu,h₁,h₂⟩ := Finset.mem_filter.mp hu
      have h₃ := (Finset.mem_Ico.mp hu).1
      exact Finset.mem_Ioc.mpr ⟨by omega,h₁⟩
    have hc : T.card ≤ 2*h := by
      have hb := Finset.card_le_card hsub
      rw [Nat.card_Ioc,Nat.add_mul,one_mul] at hb
      omega
    let b (u : ℕ) := cut (i*H) ((i+1)*H) (A u)
    have he : cut (i*H) ((i+1)*H) (combined X A) = ∑ u ∈ T, b u := by
      funext n
      rw [Finset.sum_apply]
      by_cases hn : i*H < n ∧ n ≤ (i+1)*H
      · simp only [combined,b,cut,ite_eq_left hn,Finset.sum_apply]
        symm
        apply Finset.sum_subset (show T ⊆ S from Finset.filter_subset ..)
        intro u hu hu'
        by_contra hne
        obtain ⟨hl,hr⟩ := D.supp u hu n hne
        exact hu' (Finset.mem_filter.mpr ⟨hu,hl.trans hn.2,hn.1.trans hr⟩)
      · simp only [b,cut,ite_eq_right hn,Finset.sum_const_zero]
    rw [he]
    exact (scaled_sum T (fun u hu =>
      (Waves.Scaled.atom (D.wave u (Finset.mem_filter.mp hu).1)).restrict _ _)).mono
        (by positivity) (by exact_mod_cast hc)

end SlidingTests

/-- A finite sum of cuts realizing the multiplier n exactly. -/
def tapered (X : ℕ) (a : Word) : Word :=
  ∑ i ∈ Finset.range (3*X), cut i (3*X) a

theorem tapered_eq {n : ℕ} (hn : n ≤ 3*X) :
    tapered X a n = (n:ℂ) * a n := by
  rw [tapered,Finset.sum_apply]
  simp only [cut,hn,and_true]
  rw [← Finset.sum_filter]
  have hf : (Finset.range (3*X)).filter (fun i => i < n) = Finset.range n := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  simp [hf, nsmul_eq_mul]

theorem tapered_zero {n : ℕ} (hn : 3*X < n) :
    tapered X a n = 0 := by
  simp [tapered, Finset.sum_apply, cut, hn.not_ge]

theorem tapered_aligned (ha : W.Aligned H k a) :
    W.Aligned H (3*(X:ℝ)*k) (tapered X a) := by
  have ht := Waves.Aligned.sum (w := fun _ => k)
    (v := fun i => cut i (3*X) a) (Finset.range (3*X)) (fun i _ => ha.cut_mem i (3*X))
  simpa [tapered,nsmul_eq_mul] using ht

theorem tapered_supported (D : SlidingTests W X h A) (hx : 0 < X) (hh : h ≤ X) :
    InWindow (2*(X:ℝ)) 1 (tapered X (combined X A)) := by
  intro n hn
  have hu : n ≤ 3*X := le_of_not_gt fun h => hn (tapered_zero h)
  have ha : combined X A n ≠ 0 := by
    intro hz
    exact hn (by rw [tapered_eq hu,hz,mul_zero])
  have hl := (D.supported hx hh n ha).1
  have hl' : (X:ℝ) ≤ n := by exact_mod_cast hl
  have hu' : (n:ℝ) ≤ 3 * X := by exact_mod_cast hu
  rw [Real.rpow_one]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) X]

theorem sliding_identity (D : SlidingTests W X h A) (_hx : 0 < X) (hh : h ≤ X) (f : Word) :
    ip f (tapered X (combined X A)) =
      ∑ u ∈ Finset.Ico X (2*X), corr f (A u) (Finset.Ico u (u+h)) := by
  let S := Finset.Icc 1 (3*X)
  calc
    _ = ∑ n ∈ S, f n * conj (tapered X (combined X A) n) / (n:ℂ) := by
      refine tsum_eq_sum fun n hn => ?_
      by_cases hu : n ≤ 3*X
      · have hz : n = 0 := by
          by_contra hne
          exact hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hne,hu⟩)
        simp [hz]
      · simp [tapered_zero (lt_of_not_ge hu)]
    _ = ∑ n ∈ S, f n * conj (combined X A n) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
      have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hl
      rw [tapered_eq hu,map_mul,Complex.conj_natCast]
      field_simp
    _ = ∑ u ∈ Finset.Ico X (2*X), ∑ n ∈ S, f n * conj (A u n) := by
      simp only [combined,Finset.sum_apply,map_sum,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hsub : Finset.Ico u (u+h) ⊆ S := by
        intro n hn
        obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hn
        obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hu
        exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      symm
      refine Finset.sum_subset hsub fun n _ hn => ?_
      have hz : A u n = 0 := by
        by_contra hne
        exact hn (Finset.mem_Ico.mpr (D.supp u hu n hne))
      simp [hz]

theorem initial_best (D : SlidingTests W X h A) (hx : 0 < X) (hh : h ≤ X) (hH : 0 < H)
    (hs : H ≤ h) (hstart : c * X * h ≤
      (∑ u ∈ Finset.Ico X (2*X), corr f (A u) (Finset.Ico u (u+h))).re) :
    c/6 ≤ best W f (2*(X:ℝ)) H 1 := by
  have he := ip_le_cost_mul_best (f := f) hH (tapered_supported D hx hh)
    (tapered_aligned (D.aligned hx hh hs))
  rw [sliding_identity D hx hh] at he
  have hh' : 0 < h := hH.trans_le hs
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (X:ℝ)*h)
  linarith

/-- Rotation by a constant phase is allowed in the family of waves. -/
def Phased (W : Waves) : Prop :=
  ∀ (a : Word), a ∈ W.atoms → ∀ t : ℂ, ‖t‖ = 1 → (t • a) ∈ W.atoms

private def phase (v : ℂ) : ℂ := if v = 0 then 1 else v / (‖v‖:ℂ)

private theorem phase_unit (v : ℂ) : ‖phase v‖ = 1 := by
  by_cases hv : v = 0
  · simp [phase,hv]
  · rw [phase,ite_eq_right hv,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hv)]

private theorem phase_real (v : ℂ) : conj (phase v) * v = (‖v‖:ℂ) := by
  by_cases hv : v = 0
  · simp [phase,hv]
  · have h : (‖v‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
    rw [phase,ite_eq_right hv,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,
      mul_comm (conj v),Complex.mul_conj,Complex.normSq_eq_norm_sq]
    push_cast
    field_simp

theorem initial_of_norm (D : SlidingTests W X h A) (hphase : Phased W)
    (hx : 0 < X) (hh : h ≤ X) (hH : 0 < H) (hs : H ≤ h)
    (hstart : c * X * h ≤
      ∑ u ∈ Finset.Ico X (2*X), ‖corr f (A u) (Finset.Ico u (u+h))‖) :
    c/6 ≤ best W f (2*(X:ℝ)) H 1 := by
  let v (u : ℕ) := corr f (A u) (Finset.Ico u (u+h))
  let B (u : ℕ) := phase (v u) • A u
  have hB : SlidingTests W X h B := by
    refine ⟨fun u hu => hphase _ (D.wave u hu) _ (phase_unit _),?_⟩
    intro u hu n hn
    exact D.supp u hu n fun hz => hn (by simp [B,hz])
  have he (u : ℕ) : corr f (B u) (Finset.Ico u (u+h)) = (‖v u‖:ℂ) := by
    rw [← phase_real]
    unfold B
    change _ = _ * corr f (A u) (Finset.Ico u (u+h))
    unfold corr
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Pi.smul_apply,smul_eq_mul,map_mul]
    ring
  apply initial_best hB hx hh hH hs
  simpa only [he,Complex.re_sum,Complex.ofReal_re] using hstart

end ArrayChowla.Ladder
end
end

-- Chowla.Ladder.Stage
/-! # Applying the single-step estimate to two fixed exterior marks -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section

open Filter

namespace ArrayChowla.Ladder
open Levels Levels.Harmonic Levels.Band

/-- The selected band exhausts the prescribed half-open range. -/
def Full (P : Finset ℕ) (k : ℕ) (ξ : ℝ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → (2:ℝ)^k ≤ p → (p:ℝ) < (2:ℝ)^k * (2:ℝ)^ξ → p ∈ P

/-- The estimate of §A.3 at a prescribed pair of lower lengths. -/
def Selector (W : Waves) (Z : ℝ) (H ℓ : ℕ) (δ : ℝ) : Prop :=
  ∀ f : Word, NormBound f →
    ∃ (k : ℕ) (P Q : Finset ℕ) (ε : ℝ), Index H k ∧
      Narrow P k (width δ) ∧ Full P k (width δ) ∧ Narrow Q (k-ℓ) (width δ) ∧
      ε ≤ goal δ ∧ Removes W f P Z H ε ∧ Removes W f Q Z H ε ∧
      Removes W f P ((2:ℝ)^ℓ*Z) (2^ℓ*H) ε

/-- The estimate of §A.5 for the first dyadic endpoint. -/
def RaiseAt (W : Waves) (Z : ℝ) (H : ℕ) (δ : ℝ) : Prop :=
  ∀ (k : ℕ) (P : Finset ℕ), Index H k → Narrow P k (width δ) → Full P k (width δ) →
    (H:ℝ)^(1/20:ℝ) ≤ Real.log ((2:ℝ)^k) →
    Real.log ((2:ℝ)^k) ≤ (H:ℝ)^(1/10:ℝ) →
    (2:ℝ)^k ≤ Real.sqrt (Real.log Z) → goal δ ≤ width δ → width δ ≤ 1 →
    Raised W P Z ((2:ℝ)^k*Z) H (2^k*H) (width δ) (z δ)

/-- The size assumptions keep both sets disjoint from every dyadic
prime used below the target T. -/
structure Exterior (A B : Finset ℕ) (T : ℕ) : Prop where
  first : ∀ p ∈ A, Nat.Prime p
  second : ∀ q ∈ B, Nat.Prime q
  separate : Disjoint A B
  mass₁ : 2 ≤ mass A
  mass₂ : 2 ≤ mass B
  large₁ : ∀ p ∈ A, fence T ≤ Real.log p
  large₂ : ∀ p ∈ B, fence T ≤ Real.log p

variable {W : Waves} {A B P : Finset ℕ} {Z c δ s : ℝ} {H T ℓ k : ℕ}

theorem Exterior.norm {rowTag : ℕ} [σ₀ : Signal rowTag] (e : Exterior A B T) :
    NormBound (fixed A B) := fixed_norm e.first e.second e.separate e.mass₁ e.mass₂

/-- Only the prime labels strictly below the fence enter the early steps. -/
def Active {rowTag : ℕ} [σ₀ : Signal rowTag] (T : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → Real.log p < fence T → ∀ n, signalAt (p*n) = rot p * signalAt n

theorem Exterior.sign {rowTag : ℕ} [σ₀ : Signal rowTag] (act : Active T) (e : Exterior A B T) (hn : Narrow P k (width δ))
    (hδ : Small δ) (hk : (k:ℝ)+1 ≤ fence T) :
    ∀ p ∈ P, ∀ n, fixed A B (p*n) = rot p * fixed A B n := by
  intro p hp n
  have hlt := (hn.log_lt hδ.width_one hp).trans_le hk
  exact fixed_sign (act p (hn.prime p hp) hlt) (hn.prime p hp) e.first e.second
    (fun h => hlt.not_ge (e.large₁ p h)) (fun h => hlt.not_ge (e.large₂ p h)) n

/-- Conditions that depend on H alone, supplied uniformly on a tail. -/
structure Usable (c : ℝ) (H : ℕ) : Prop where
  ready : Ready c H
  pos : 0 < H
  index : ∀ k ℓ : ℕ, Index H k → Gap H ℓ →
    ℓ < k ∧ (H:ℝ)^(1/20:ℝ) ≤ Real.log ((2:ℝ)^k)

theorem usable_eventually (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ H : ℕ in atTop, Usable c H := by
  filter_upwards [always_ready hc hc',eventually_gt_atTop 0,index_eventually] with H h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

theorem band_below_sqrt (hi : Index H k) (ht : H ≤ T)
    (hz : 1 < Z) (hf : fence T ≤ Real.log (Real.log Z) / 2) :
    (2:ℝ)^k ≤ Real.sqrt (Real.log Z) := by
  have hp := Real.log_pos hz
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_sqrt hp.le,Real.log_pow]
  have h₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [hi.fence_bound ht,mul_le_of_le_one_right (Nat.cast_nonneg k) h₂]

/-- The actual length and center both multiply by 2^ℓ. The same marked
function survives this move without any additional error. -/
theorem one_change {rowTag : ℕ} [σ₀ : Signal rowTag] (act : Active T) (e : Exterior A B T) (hu : Usable c H) (ht : H ≤ T)
    (g : Gap H ℓ) (hz : 1 < Z) (hf : fence T ≤ Real.log (Real.log Z) / 2)
    (sel : Selector W Z H ℓ (threshold c H)) (raise : RaiseAt W Z H (threshold c H))
    (hs : 1 ≤ s) (hs' : s ≤ 2)
    (hstart : threshold c H ≤ best W (fixed A B) Z H s) :
    threshold c (2^ℓ*H) ≤
      best W (fixed A B) ((2:ℝ)^ℓ*Z) (2^ℓ*H) (target s (threshold c H)) := by
  obtain ⟨k,P,Q,ε,hi,hp,hfull,hq,he,h₁,h₂,h₃⟩ := sel (fixed A B) e.norm
  have hd := hu.ready.small
  have hh := hu.pos
  have hx : 0 < Z := by linarith
  have hℓ : 0 < ℓ := by
    by_contra! hz
    have h := g.lower
    simp [show ℓ = 0 by omega] at h
    omega
  obtain ⟨hl,hlow⟩ := hu.index k ℓ hi g
  have hk := hi.fence_bound ht
  have hk' : (↑(k-ℓ):ℝ)+1 ≤ fence T :=
    le_trans (add_le_add_left (Nat.cast_le.mpr (Nat.sub_le k ℓ)) 1) hk
  have D : Inputs W (fixed A B) P Q Z ((2:ℝ)^ℓ*Z) ((2:ℝ)^k*Z)
      H (2^ℓ*H) (2^k*H) (threshold c H) ε :=
    ⟨hp.edge hx hh (width_nonneg _) hd.width_one,
      hq.shifted_edge hl.le hx hh (width_nonneg _) hd.width_one,
      hp.disjoint hq hl.le hℓ hd.width_one,e.sign act hp hd hk,e.sign act hq hd hk',
      hd,hh,by positivity,he,e.norm.local hd.pos W P Z H,h₁,h₂,h₃,
      raise k P hi hp hfull hlow (hi.log_upper hh) (band_below_sqrt hi ht hz hf)
        hd.goal_le_width hd.width_one⟩
  exact (hu.ready.next ℓ g.lower).trans (D.change hs hs' hstart)

end ArrayChowla.Ladder
end
end

-- Chowla.Ladder.Chain
/-! # Propagating a correlation along an arbitrary finite route

The radius at each step reserves room for all remaining changes.
The center at H is exactly 2 X H / H₀.
-/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Filter

namespace ArrayChowla.Ladder
open Levels Levels.Harmonic

def R (X : ℝ) := Real.log (Real.log X)
def height (X : ℝ) := ⌈(R X)^12⌉₊
def Y (X : ℝ) (H₀ H : ℕ) := 2*X/H₀ * H
def room (δ : ℝ) := 2 - 200000*δ^2

variable {W : Waves} {A B : Finset ℕ} {X c δ δ' : ℝ} {H₀ H T M ℓ : ℕ}

theorem room_start (h : Small δ) : 1 ≤ room δ := by
  unfold room
  linarith [h.square_small]

theorem room_max (δ : ℝ) : room δ ≤ 2 := sub_le_self _ (by positivity)

theorem room_next (hd : 0 < δ') (h : δ' ≤ δ/2) :
    target (room δ) δ ≤ room δ' := by
  have hs := pow_le_pow_left₀ hd.le h 2
  unfold target room
  linarith [sq_nonneg δ]

theorem best_mono (W : Waves) (f : Word) (H : ℕ) (hx : 0 < X) (hh : 0 < H)
    {r s : ℝ} (he : r ≤ s) : best W f X H r ≤ best W f X H s :=
  best_le fun _ ha hk => ip_le_best hh (ha.mono hx he) hk

theorem Y_first (X : ℝ) (h₀ : 0 < H₀) : Y X H₀ H₀ = 2*X := by
  unfold Y
  field_simp

theorem Y_next (X : ℝ) (H₀ H ℓ : ℕ) : Y X H₀ (2^ℓ*H) = (2:ℝ)^ℓ * Y X H₀ H := by
  unfold Y
  push_cast
  ring

theorem Y_lower (hx : 0 < X) (h₀ : 0 < H₀) (hh : H₀ ≤ H) : 2*X ≤ Y X H₀ H := by
  calc
    _ = Y X H₀ H₀ := (Y_first X h₀).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by positivity)

theorem Y_upper (hx : 0 < X) (h₀ : 0 < H₀) (hh : H ≤ T) : Y X H₀ H ≤ 2*X*T := by
  unfold Y
  exact mul_le_mul (div_le_self (by positivity) (by exact_mod_cast h₀))
    (Nat.cast_le.mpr hh) (by positivity) (by positivity)

theorem R_mono {Z : ℝ} (hx : 1 < X) (hz : X ≤ Z) : R X ≤ R Z :=
  Real.log_le_log (Real.log_pos hx) (Real.log_le_log (by linarith) hz)

/-- Large-base inequalities required simultaneously along the route. -/
structure Base (X : ℝ) (T : ℕ) : Prop where
  gt : 1 < X
  pos : 0 < R X
  upper : (T:ℝ) ≤ 2*(R X)^12
  short : 64*(T:ℝ) ≤ X
  log_size : (T:ℝ) ≤ Real.log X
  fence_le : fence T ≤ R X / 2

/-- Only the two analytic estimates needed below the last length. -/
def Early (W : Waves) (c : ℝ) (M : ℕ) : Prop :=
  ∀ H : ℕ, M ≤ H → ∀ Z : ℝ, 1 < Z → 0 < R Z → 64*(H:ℝ) ≤ Z →
    (H:ℝ) ≤ 2*(R Z)^12 → ∀ ℓ : ℕ, Gap H ℓ →
    Selector W Z H ℓ (threshold c H) ∧ RaiseAt W Z H (threshold c H)

structure Cutoff (W : Waves) (c : ℝ) (M : ℕ) : Prop where
  usable : ∀ H ≥ M, Usable c H
  early : Early W c M

theorem Base.comparisons (b : Base X T) (h₀ : 0 < H₀) (hh : H₀ ≤ H) (ht : H ≤ T) :
    1 < Y X H₀ H ∧ 0 < R (Y X H₀ H) ∧ 64*(H:ℝ) ≤ Y X H₀ H ∧
      (H:ℝ) ≤ 2*(R (Y X H₀ H))^12 ∧ fence T ≤ R (Y X H₀ H) / 2 := by
  have hx := b.gt
  have hx' : 0 < X := by linarith
  have hlow : X ≤ Y X H₀ H := le_trans (by linarith) (Y_lower hx' h₀ hh)
  have hr := R_mono hx hlow
  have hT : (H:ℝ) ≤ T := by exact_mod_cast ht
  have h₁ := (mul_le_mul_of_nonneg_left hT (by norm_num : (0:ℝ) ≤ 64)).trans b.short
  exact ⟨hx.trans_le hlow,b.pos.trans_le hr,h₁.trans hlow,
    (hT.trans b.upper).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ b.pos.le hr 12) (by norm_num)), b.fence_le.trans (by linarith)⟩

theorem propagate {rowTag : ℕ} [σ₀ : Signal rowTag] (act : Active T) (route : Route H₀ H) (ht : H ≤ T)
    (b : Base X T) (d : Cutoff W c M) (hM : M ≤ H₀) (e : Exterior A B T)
    (hstart : threshold c H₀ ≤ best W (fixed A B) (2*X) H₀ 1) :
    threshold c H ≤ best W (fixed A B) (Y X H₀ H) H (room (threshold c H)) := by
  have h₀ := (d.usable H₀ hM).pos
  induction route with
  | start =>
    rw [Y_first X h₀]
    have hx : 0 < X := lt_trans zero_lt_one b.gt
    exact hstart.trans (best_mono W _ H₀ (by positivity) h₀
      (room_start (d.usable H₀ hM).ready.small))
  | @extend H ℓ p g ih =>
    have hH : H ≤ 2^ℓ*H := Nat.le_mul_of_pos_left _ (by positivity)
    have ht' := hH.trans ht
    have hu := d.usable H (hM.trans p.mono)
    have hu' := d.usable _ (hM.trans (p.mono.trans hH))
    obtain ⟨hz,hr,hy,hr',hf⟩ := b.comparisons h₀ p.mono ht'
    obtain ⟨sel,raise⟩ := d.early H (hM.trans p.mono) _ hz hr hy hr' ℓ g
    have he := one_change act e hu ht' g hz hf sel raise
      (room_start hu.ready.small) (room_max _) (ih ht')
    rw [Y_next]
    have hz' := lt_trans zero_lt_one hz
    exact he.trans (best_mono W _ _ (by positivity) hu'.pos
      (room_next hu'.ready.small.pos (hu.ready.half g.lower)))

theorem reach_last {rowTag : ℕ} [σ₀ : Signal rowTag] (act : Active T) (route : Route H₀ H) (ht : H ≤ T)
    (b : Base X T) (d : Cutoff W c M) (hM : M ≤ H₀) (e : Exterior A B T)
    (hstart : threshold c H₀ ≤ best W (fixed A B) (2*X) H₀ 1) :
    threshold c H ≤ best W (fixed A B) (Y X H₀ H) H 2 := by
  have h₀ := (d.usable H₀ hM).pos
  have hy := (b.comparisons h₀ route.mono ht).1
  exact (propagate act route ht b d hM e hstart).trans
    (best_mono W _ H (lt_trans zero_lt_one hy) (h₀.trans_le route.mono) (room_max _))

end ArrayChowla.Ladder
end
end

-- Chowla.Ladder.Growth
/-! # Simultaneous control of the initial and final scales -/

noncomputable section
noncomputable section
open Filter

namespace ArrayChowla.Ladder

theorem R_tendsto : Tendsto R atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

theorem height_tendsto : Tendsto height atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [R_tendsto.eventually_ge_atTop (b:ℝ),R_tendsto.eventually_ge_atTop 1]
    with X hx hx'
  have hh : (b:ℝ) ≤ (height X:ℝ) :=
    hx.trans ((le_self_pow₀ hx' (by decide : 12 ≠ 0)).trans (Nat.le_ceil _))
  exact_mod_cast hh

theorem height_upper {X : ℝ} (hX : 1 ≤ R X) : (height X:ℝ) ≤ 2*(R X)^12 := by
  have hu := Nat.ceil_lt_add_one (show 0 ≤ (R X)^12 by positivity)
  unfold height
  linarith [one_le_pow₀ hX (n := 12)]

theorem base_eventually : ∀ᶠ X : ℝ in atTop, Base X (height X) := by
  have h₁ := (Real.tendsto_exp_div_pow_atTop 12).comp R_tendsto
  have h₂ := R_tendsto.eventually (fence_exp (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [eventually_gt_atTop (1:ℝ),R_tendsto.eventually_ge_atTop 1,
    h₁.eventually_ge_atTop 128,h₂] with X hx hr hh hf
  have hb := height_upper hr
  have hpos : 0 < R X := by linarith
  change 128 ≤ Real.exp (R X) / (R X)^12 at hh
  rw [le_div_iff₀ (by positivity)] at hh
  have he : Real.exp (R X) = Real.log X := Real.exp_log (Real.log_pos hx)
  refine ⟨hx,hpos,hb,?_,?_,?_⟩
  · linarith [Real.log_le_self (by linarith : 0 ≤ X)]
  · linarith [Nat.cast_nonneg (α := ℝ) (height X)]
  · linarith [hf _ hb]

theorem final_z {X c : ℝ} {H : ℕ} (hc : c ≤ 1) (hh : H ≤ height X)
    (hbase : Base X (height X)) (h₁ : 1 ≤ triple H)
    (h₂ : 0 < Real.log (Real.log (H:ℝ))) (h₃ : 0 < Real.log (H:ℝ)) (hH : 0 < H) :
    z (threshold c H) ≤ R X := by
  rw [threshold_z c (by linarith)]
  have ht : (triple H)^c ≤ triple H := by
    simpa using Real.rpow_le_rpow_of_exponent_le h₁ hc
  refine ht.trans ?_
  have h₄ : Real.log (Real.log (H:ℝ)) ≤ Real.log (H:ℝ) := Real.log_le_self h₃.le
  have hh' : (H:ℝ) ≤ height X := by exact_mod_cast hh
  have hd : Real.log (H:ℝ) ≤ Real.log (height X:ℝ) :=
    Real.log_le_log (by positivity) hh'
  unfold triple
  apply le_trans (Real.log_le_self h₂.le)
  apply le_trans _ (show Real.log (height X:ℝ) ≤ R X from ?_)
  · exact h₄.trans hd
  · have htop : 0 < (height X:ℝ) := by exact_mod_cast hH.trans_le hh
    exact Real.log_le_log htop hbase.log_size

/-- The cutoff can be chosen once, before the input length and the
number of steps are known. -/
structure Tail (c b C : ℝ) (J M : ℕ) : Prop where
  pos : 1 ≤ M
  exponent : c ≤ 1
  powers : ∀ q ≥ M, 4*q^30 ≤ 2^q
  usable : ∀ H ≥ M, Usable c H
  small : ∀ H ≥ M, threshold c H ≤ b/12
  constants : ∀ H ≥ M, (100000 * (J:ℝ)^3)^2 ≤ 1 / threshold c H
  cost : ∀ H ≥ M, 384*C ≤ 1 / threshold c H
  logs : ∀ H ≥ M, 1 ≤ triple H ∧ 0 < Real.log (Real.log (H:ℝ)) ∧ 0 < Real.log (H:ℝ)

theorem tail_exists {c b C : ℝ} (hc : 0 < c) (hc' : c < 1) (hb : 0 < b)
    (J N : ℕ) : ∃ M ≥ N, Tail c b C J M := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall := (threshold_tendsto hc).eventually (gt_mem_nhds (by positivity : 0 < b/12))
  have ht := (tendsto_rpow_atTop (by positivity : 0 < c/100)).comp triple_tendsto
  have h1 : ∀ᶠ H : ℕ in atTop, 1 / threshold c H = (triple H)^(c/100) := by
    filter_upwards [triple_tendsto.eventually_gt_atTop 0] with H h
    rw [threshold,Real.rpow_neg h.le,one_div,inv_inv]
  have hinv : Tendsto (fun H => 1 / threshold c H) atTop atTop := ht.congr' (h1.mono fun _ h => h.symm)
  have hh : ∀ᶠ H : ℕ in atTop, 1 ≤ H ∧ 4*H^30 ≤ 2^H ∧ Usable c H ∧
      threshold c H ≤ b/12 ∧ (100000*(J:ℝ)^3)^2 ≤ 1 / threshold c H ∧
      384*C ≤ 1 / threshold c H ∧ 1 ≤ triple H ∧ 0 < Real.log (Real.log (H:ℝ)) ∧
      0 < Real.log (H:ℝ) := by
    filter_upwards [eventually_ge_atTop 1,large_log_power,usable_eventually hc hc',hsmall,
      hinv.eventually_ge_atTop ((100000*(J:ℝ)^3)^2),hinv.eventually_ge_atTop (384*C),
      triple_tendsto.eventually_ge_atTop 1,(Real.tendsto_log_atTop.comp hlog).eventually_gt_atTop 0,
      hlog.eventually_gt_atTop 0] with H h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    exact ⟨h₁,h₂,h₃,h₄.le,h₅,h₆,h₇,h₈,h₉⟩
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hh.and (eventually_ge_atTop N))
  have h (H : ℕ) (hH : M ≤ H) := (hM H hH).1
  exact ⟨M,(hM M le_rfl).2,(h M le_rfl).1,hc'.le,fun q hq => (h q hq).2.1,
    fun H hH => (h H hH).2.2.1,fun H hH => (h H hH).2.2.2.1,
    fun H hH => (h H hH).2.2.2.2.1,fun H hH => (h H hH).2.2.2.2.2.1,
    fun H hH => (h H hH).2.2.2.2.2.2⟩

end ArrayChowla.Ladder
end
end

-- Chowla.Ladder.Short
/-! # Size and reciprocal mass of a narrow band -/

noncomputable section
noncomputable section
open Filter Finset

namespace ArrayChowla.Ladder
open Levels Levels.Band

/-- Half-open band at an integer lower endpoint and real log-width. -/
def strip (x : ℕ) (ξ : ℝ) : Finset ℕ :=
  (Ico x (2*x)).filter (fun p => Nat.Prime p ∧ (p:ℝ) < x*(2:ℝ)^ξ)

/-- Dyadic strip at the small-prime levels. -/
def row (ξ : ℝ) (k : ℕ) := strip (2^k) ξ

variable {ξ X : ℝ} {P : Finset ℕ} {x k j : ℕ}

theorem mem_strip (hξ : ξ ≤ 1) {p : ℕ} :
    p ∈ strip x ξ ↔ Nat.Prime p ∧ (x:ℝ) ≤ p ∧ (p:ℝ) < x*(2:ℝ)^ξ := by
  rw [strip,mem_filter,mem_Ico]
  constructor
  · rintro ⟨⟨hl,_⟩,hp,hu⟩
    exact ⟨hp,by exact_mod_cast hl,hu⟩
  · rintro ⟨hp,hl,hu⟩
    have hpow : (2:ℝ)^ξ ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hξ
    have h₁ := hu.trans_le (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg x))
    rw [mul_comm] at h₁
    exact ⟨⟨by exact_mod_cast hl,by exact_mod_cast h₁⟩,hp,hu⟩

theorem mem_row (hξ : ξ ≤ 1) {p : ℕ} :
    p ∈ row ξ k ↔ Nat.Prime p ∧ (2:ℝ)^k ≤ p ∧ (p:ℝ) < (2:ℝ)^k * (2:ℝ)^ξ := by
  rw [row,mem_strip hξ]
  push_cast
  rfl

theorem strip_prime (x : ℕ) (ξ : ℝ) (p : ℕ) (h : p ∈ strip x ξ) : Nat.Prime p :=
  (mem_filter.mp h).2.1

theorem strip_dyadic (x : ℕ) (ξ : ℝ) (p : ℕ) (h : p ∈ strip x ξ) :
    x ≤ p ∧ p < 2*x := mem_Ico.mp (mem_filter.mp h).1

theorem row_range (hξ : ξ ≤ 1) (hn : (row ξ k).Nonempty) :
    Narrow (row ξ k) k ξ :=
  ⟨strip_prime _ _,hn,fun _ h => ((mem_row hξ).mp h).2⟩

theorem row_full (hξ : ξ ≤ 1) (k : ℕ) : Full (row ξ k) k ξ :=
  fun _ hp hl hu => (mem_row hξ).mpr ⟨hp,hl,hu⟩

theorem row_disjoint (ξ : ℝ) (hne : k ≠ j) : Disjoint (row ξ k) (row ξ j) := by
  refine disjoint_left.mpr fun p hk hj => ?_
  obtain ⟨hk,hk'⟩ := strip_dyadic _ _ p hk
  obtain ⟨hj,hj'⟩ := strip_dyadic _ _ p hj
  rcases lt_or_gt_of_ne hne with h|h
  · have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ j from h)
    rw [pow_succ'] at ht
    omega
  · have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1 ≤ k from h)
    rw [pow_succ'] at ht
    omega

theorem strip_card (x : ℕ) (ξ : ℝ) : (strip x ξ).card ≤ x := by
  have hc := card_le_card (show strip x ξ ⊆ Ico x (2*x) from filter_subset ..)
  rw [Nat.card_Ico] at hc
  omega

theorem strip_upper (hx : 0 < x) (ξ : ℝ) : mass (strip x ξ) ≤ 1 := by
  calc
    _ ≤ ∑ _ ∈ strip x ξ, 1/(x:ℝ) := sum_le_sum fun p h =>
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (strip_dyadic _ _ _ h).1)
    _ = ((strip x ξ).card:ℝ) / x := by simp [div_eq_mul_inv]
    _ ≤ _ := (div_le_one (by positivity)).mpr (by exact_mod_cast strip_card x ξ)

/-- A cardinality bound implies a lower mass estimate. -/
theorem mass_lower (hx : 1 < X)
    (hr : ∀ p ∈ P, Nat.Prime p ∧ (p:ℝ) ≤ 2*X)
    (hc : X*ξ ≤ 32*(P.card:ℝ)*Real.log X) :
    ξ / (64*Real.log X) ≤ mass P := by
  have hx' : 0 < X := by linarith
  have hl := Real.log_pos hx
  calc
    _ ≤ (P.card:ℝ)/(2*X) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    _ = ∑ _ ∈ P, 1/(2*X) := by simp [div_eq_mul_inv]
    _ ≤ _ := sum_le_sum fun p h =>
      one_div_le_one_div_of_le (by exact_mod_cast (hr p h).1.pos) (hr p h).2

/-- Pointwise statement supplied on every sufficiently large dyadic
endpoint, uniformly in the width. -/
def CountAt (X : ℝ) : Prop :=
  ∀ (ξ : ℝ) (P : Finset ℕ), 100 / (Real.log X)^2 ≤ ξ → ξ ≤ 1 →
    (∀ p : ℕ, Nat.Prime p → X < p → (p:ℝ) < X * (2:ℝ)^ξ → p ∈ P) →
    X * ξ ≤ 32 * (P.card:ℝ) * Real.log X

theorem strip_lower (hx : 1 < (x:ℝ)) (hc : CountAt x)
    (hξ : ξ ≤ 1) (hl : 100 / (Real.log (x:ℝ))^2 ≤ ξ) :
    ξ / (64*Real.log (x:ℝ)) ≤ mass (strip x ξ) := by
  refine mass_lower hx ?_ (hc ξ _ hl hξ fun p hp h₁ h₂ =>
    (mem_strip hξ).mpr ⟨hp,h₁.le,h₂⟩)
  exact fun p hm => ⟨strip_prime _ _ _ hm,by exact_mod_cast (strip_dyadic _ _ _ hm).2.le⟩

theorem nonempty_of_mass_pos (hm : 0 < mass P) : P.Nonempty := by
  by_contra he
  simp [mass,not_nonempty_iff_eq_empty.mp he] at hm

end ArrayChowla.Ladder
end
end

-- Chowla.Ladder.Last
/-! # Connecting the varying lengths to the ordered-prime walk -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Filter

namespace ArrayChowla.Ladder
open Levels Levels.Harmonic Levels.Band

/-- The two exterior partitions. The first is indexed by its endpoint
P. Both unions and partitions are independent of the earlier lengths. -/
structure Marks where
  A : Finset ℕ
  B : Finset ℕ
  s : Finset ℕ
  t : Finset ℕ
  P : ℕ → Finset ℕ
  Q : ℕ → Finset ℕ

/-- Quantitative conditions on the fixed marks. -/
structure Sound (d : Marks) (X a b δ : ℝ) : Prop where
  partition₁ : Partition d.A d.s d.P
  partition₂ : Partition d.B d.t d.Q
  prime₁ : ∀ p ∈ d.A, Nat.Prime p
  prime₂ : ∀ p ∈ d.B, Nat.Prime p
  separate : Disjoint d.A d.B
  mass₁ : 2 ≤ mass d.A
  mass₂ : 2 ≤ mass d.B
  enough₁ : 1000 ≤ mass d.A*(b/6)^2
  enough₂ : 1000 ≤ mass d.B*(b/6)^2
  card₁ : (d.A.card:ℝ) ≤ 2*X
  card₂ : (d.B.card:ℝ) ≤ 2*X
  large₁ : ∀ p ∈ d.A, a*R X ≤ Real.log p
  large₂ : ∀ p ∈ d.B, a*R X ≤ Real.log p
  endpoint_pos : ∀ i ∈ d.s, 0 < i
  endpoint_large : ∀ i ∈ d.s, a*R X ≤ Real.log i
  band : ∀ i ∈ d.s, ∀ p ∈ d.P i, (i:ℝ) ≤ p ∧ (p:ℝ) ≤ (i:ℝ) * (2:ℝ)^(δ^10)

/-- Two remaining analytic estimates, on a single narrow band and a
single broad band. The sliding estimate uses the original waves. -/
structure LastEstimates {rowTag : ℕ} [σ₀ : Signal rowTag] (d : Marks) (W : Waves) (J H : ℕ) (Z δ C η : ℝ) : Prop where
  acts : Acts d.A
  raise : ∀ i ∈ d.s, ∀ j : ℕ, j+1 < J →
    Raised W (d.P i) (Z*(i:ℝ)^j) (Z*(i:ℝ)^(j+1)) (H*i^j) (H*i^(j+1)) (δ^10) (z δ)
  sliding : ∀ i ∈ d.s, ∀ l ∈ d.t, Sliding.Estimate W
    (fun n => (F (d.P i) (mark (d.Q l)) J n : ℂ)) (Z*(i:ℝ)^(J-1))
      (3*(H*i^(J-1))) (C*(Real.log (i:ℝ))^(-η))

/-- Base inequalities depending on a fixed lower band exponent a and
the fixed logarithmic saving η. -/
structure Big (X a η : ℝ) : Prop extends Base X (height X) where
  fence : Ladder.fence (height X) ≤ a*R X
  posA : 0 < a
  power : 2*Real.sqrt (Real.log (R X)) ≤ η * Real.log (a*R X)

variable {X a b c C η δ Z : ℝ} {J H H₀ M : ℕ} {W : Waves} {d : Marks}

theorem big_eventually (ha : 0 < a) (he : 0 < η) :
    ∀ᶠ X : ℝ in atTop, Big X a η := by
  have h₁ := R_tendsto.eventually (fence_exp ha)
  have h₂ := Real.tendsto_log_atTop.comp R_tendsto
  filter_upwards [base_eventually,h₁,h₂.eventually_ge_atTop ((4/η)^2),
    h₂.eventually_ge_atTop (-2*Real.log a)] with X h h₃ h₄ h₅
  refine ⟨h,(h₃ _ h.upper).le,ha,?_⟩
  change (4/η)^2 ≤ Real.log (R X) at h₄
  change -2*Real.log a ≤ Real.log (R X) at h₅
  have h₆ : 0 ≤ Real.log (R X) := (sq_nonneg _).trans h₄
  have h₇ : 4/η ≤ Real.sqrt (Real.log (R X)) :=
    (Real.le_sqrt (by positivity) h₆).mpr h₄
  have h₈ := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp h₇)
    (Real.sqrt_nonneg (Real.log (R X)))
  rw [Real.log_mul ha.ne' h.pos.ne']
  linarith [mul_le_mul_of_nonneg_left h₅ he.le,
    congrArg (η * ·) (Real.sq_sqrt h₆)]

theorem Sound.exterior (s : Sound d X a b δ) (h : Big X a η) :
    Exterior d.A d.B (height X) :=
  ⟨s.prime₁,s.prime₂,s.separate,s.mass₁,s.mass₂,
    fun p hp => h.fence.trans (s.large₁ p hp),
    fun p hp => h.fence.trans (s.large₂ p hp)⟩

/-- The walk's auxiliary large parameter may be log R, since
the final length H is at most log X. -/
theorem final_log_z {X c : ℝ} {H : ℕ} (hc : c ≤ 1) (hh : H ≤ height X)
    (hbase : Base X (height X)) (h₁ : 1 ≤ triple H)
    (h₂ : 0 < Real.log (Real.log (H:ℝ))) (h₃ : 0 < Real.log (H:ℝ)) (hH : 0 < H) :
    z (threshold c H) ≤ Real.log (R X) := by
  rw [threshold_z c (by linarith)]
  have ht : (triple H)^c ≤ triple H := by
    simpa using Real.rpow_le_rpow_of_exponent_le h₁ hc
  have hh' : (H:ℝ) ≤ height X := by exact_mod_cast hh
  exact ht.trans (Real.log_le_log h₂ ((Real.log_le_self h₃.le).trans
    (Real.log_le_log (by positivity) (hh'.trans hbase.log_size))))

variable {rowTag : ℕ} [σ₀ : Signal rowTag]

theorem last (h : Big X a η) (he : 0 < η) (hC : 0 ≤ C) (hJ : 2 ≤ J)
    (ht : Tail c b C J M) (hl : M ≤ H) (hu : H ≤ height X)
    (hZ : 32*(H:ℝ) ≤ Z)
    (s : Sound d X a b (threshold c H))
    (est : LastEstimates d W J H Z (threshold c H) C η) :
    best W (fixed d.A d.B) Z H 2 < threshold c H := by
  obtain ⟨h₁,h₂,h₃⟩ := ht.logs H hl
  have hH := (ht.usable H hl).pos
  have hz := final_log_z ht.exponent hu h.toBase h₁ h₂ h₃ hH
  have hpos := (ht.usable H hl).ready.small.pos
  have hy : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  refine lt_of_le_of_lt (best_le ?_) (show threshold c H / 2 < threshold c H by linarith)
  intro w hw hk
  refine (s.partition₁.initial_aligned s.partition₂ (B := id) hH hy est.acts s.prime₁ s.prime₂
    s.separate s.mass₂ s.endpoint_pos s.band
    (fun i hi => raising_of_raised (est.raise i hi)) ?_ hJ
    (ht.constants H hl) rfl hz (ht.cost H hl) hw hk).le
  intro i hi l hl
  have hb : 0 < (i:ℝ) := by exact_mod_cast s.endpoint_pos i hi
  have hl₀ := mul_pos h.posA h.pos
  have hl₁ : 0 < Real.log i := hl₀.trans_le (s.endpoint_large i hi)
  have hp := h.power.trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log hl₀ (s.endpoint_large i hi)) he.le)
  let t := η * Real.log (Real.log i) / Real.log i
  have het : t * Real.log i = η * Real.log (Real.log i) := div_mul_cancel₀ _ hl₁.ne'
  have heq : (Real.log (i:ℝ)) ^ (-η) = (i:ℝ) ^ (-t) := by
    rw [Real.rpow_def_of_pos hl₁,Real.rpow_def_of_pos hb]
    congr 1
    linarith
  have hs := est.sliding i hi l hl
  rw [heq] at hs
  intro r k v hr hr' hk hk' hv hal
  exact terminal_of_power hH (s.endpoint_pos i hi) hZ hC hz (hp.trans_eq het.symm) hs
    hr hr' hk hk' hv hal

theorem first (act : Active (height X)) (h : Big X a η) (hb : 0 < b)
    (ht : Tail c b C J M) (d₀ : Early W c M)
    (hr : Route H₀ H) (hl : M ≤ H₀) (hu : H ≤ height X)
    (s : Sound d X a b (threshold c H))
    (hstart : b/6 ≤ best W plain (2*X) H₀ 1) :
    threshold c H ≤ best W (fixed d.A d.B) (Y X H₀ H) H 2 := by
  have hh := (ht.usable H₀ hl).pos
  have hx : 0 < X := lt_trans zero_lt_one h.gt
  have hs := insert_marks s.prime₁ s.prime₂ s.mass₁ s.mass₂ (by positivity)
    s.card₁ s.card₂ (by positivity : 0 < b/6) s.enough₁ s.enough₂ hh hstart
  exact reach_last act hr hu h.toBase ⟨ht.usable,d₀⟩ hl (s.exterior h)
    (by linarith [ht.small H₀ hl])

/-- The analytic assumptions needed at the final length are local to
that length. The number of changes below it does not enter them. -/
def Late (W : Waves) (X a b c C η : ℝ) (J : ℕ) : Prop :=
  Active (height X) ∧ ∀ H : ℕ, H ≤ height X → height X < 2*H →
  ∀ Z : ℝ, 2*X ≤ Z → Z ≤ 2*X*height X →
  ∃ d : Marks, Sound d X a b (threshold c H) ∧
    LastEstimates d W J H Z (threshold c H) C η

/-- The finite implication at any original length h in [2^M,X]. -/
theorem sliding_bound {x h : ℕ} {A : ℕ → Word}
    (hb : 0 < b) (he : 0 < η) (hC : 0 ≤ C) (hJ : 2 ≤ J)
    (hphase : Phased W) (ht : Tail c b C J M) (d₀ : Early W c M)
    (hx : Big x a η) (hl : M ≤ height x) (late : Late W x a b c C η J)
    (hh : 2^M ≤ h) (hh' : h ≤ x) (D : SlidingTests W x h A) :
    ∑ u ∈ Finset.Ico x (2*x), ‖corr plain (A u) (Finset.Ico u (u+h))‖ < b * x * h := by
  by_contra! hstart
  obtain ⟨H₀,H,h₁,h₂,hr,hu,h₃⟩ := route_to_target ht.pos hh ht.powers _ hl
  have hH := (ht.usable H₀ h₁).pos
  have hpos : 0 < (x:ℝ) := zero_lt_one.trans hx.gt
  have hpos' : 0 < x := by exact_mod_cast hpos
  have hinit := initial_of_norm D hphase hpos' hh' hH h₂ hstart
  have hl₁ := Y_lower hpos hH hr.mono
  have hu₁ := Y_upper hpos hH hu
  obtain ⟨d,s,est⟩ := late.2 H hu h₃ _ hl₁ hu₁
  have hy : 32*(H:ℝ) ≤ Y x H₀ H := by
    have hy' := (hx.toBase.comparisons hH hr.mono hu).2.2.1
    linarith [Nat.cast_nonneg (α := ℝ) H]
  exact (last hx he hC hJ ht (h₁.trans hr.mono) hu hy s est).not_ge
    (first late.1 hx hb ht d₀ hr h₁ hu s hinit)

end ArrayChowla.Ladder
end
end

-- Chowla.Ladder.Slices
/-! # Disjoint short prime bands inside one dyadic interval

The lower endpoints are even. Reserving gaps between consecutive
bands gives an integer construction with uniform cardinalities and a
fixed positive fraction of the reciprocal mass.
-/

noncomputable section
noncomputable section
open Finset

namespace ArrayChowla.Ladder
open Levels Levels.Harmonic Levels.Band

def slices (ξ : ℝ) := ⌈1/ξ⌉₊
def pitch (k : ℕ) (ξ : ℝ) := 2 * ⌈ξ * (2:ℝ)^k / 16⌉₊
def edge (k : ℕ) (ξ : ℝ) (j : ℕ) := 2^k + j * pitch k ξ
def group (ξ : ℝ) (k : ℕ) := (range (slices ξ)).image (edge k ξ)
def narrow (ξ : ℝ) (x : ℕ) := strip x (ξ/32)

variable {ξ : ℝ} {j k x y : ℕ}

theorem pow_upper (hξ : 0 ≤ ξ) (hu : ξ ≤ 1/2) : (2:ℝ)^ξ ≤ 1+2*ξ := by
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hb := Real.one_sub_inv_le_log_of_pos (show 0 < 1+2*ξ by positivity)
  have h₁ : ξ ≤ 1-(1+2*ξ)⁻¹ := by
    rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ (by positivity)]
    nlinarith
  rw [Real.rpow_def_of_pos (by norm_num)]
  apply (Real.log_le_log_iff (Real.exp_pos _) (by positivity)).mp
  rw [Real.log_exp]
  exact (mul_le_of_le_one_left hξ hlog).trans (h₁.trans hb)

theorem slices_pos (hξ : 0 < ξ) : 0 < slices ξ := Nat.ceil_pos.mpr (by positivity)

theorem slices_le (hξ : 0 < ξ) (hu : ξ ≤ 1) : (slices ξ:ℝ) ≤ 2/ξ := by
  unfold slices
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/ξ)).le.trans ?_
  field_simp
  linarith

theorem slices_ge (hξ : 0 < ξ) : 1 ≤ (slices ξ:ℝ)*ξ :=
  (div_le_iff₀ hξ).mp (Nat.le_ceil _)

theorem pitch_ge (k : ℕ) (ξ : ℝ) : ξ * (2:ℝ)^k / 8 ≤ pitch k ξ := by
  unfold pitch
  push_cast
  linarith [Nat.le_ceil (ξ*(2:ℝ)^k/16)]

structure Grid (k : ℕ) (ξ : ℝ) : Prop where
  pos : 0 < ξ
  le : ξ ≤ 1
  large : 16 ≤ ξ * (2:ℝ)^k

namespace Grid

variable (g : Grid k ξ)
include g

theorem pitch_pos : 0 < pitch k ξ := by
  have hp : 0 < (pitch k ξ:ℝ) := by linarith [pitch_ge k ξ,g.large]
  exact_mod_cast hp

theorem pitch_le : (pitch k ξ:ℝ) ≤ ξ * (2:ℝ)^k / 4 := by
  have hx := g.pos
  unfold pitch
  push_cast
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ ξ*(2:ℝ)^k/16),g.large]

theorem total : slices ξ * pitch k ξ ≤ 2^k := by
  have hx := g.pos
  have hh : (slices ξ:ℝ)*(pitch k ξ:ℝ) ≤ (2:ℝ)^k := by
    calc
      _ ≤ 2/ξ * (ξ*(2:ℝ)^k/4) :=
        mul_le_mul (slices_le g.pos g.le) g.pitch_le (by positivity) (by positivity)
      _ ≤ _ := by field_simp; linarith [show 0 < (2:ℝ)^k by positivity]
  exact_mod_cast hh

theorem edge_inside (hj : j < slices ξ) :
    2^k ≤ edge k ξ j ∧ edge k ξ j + pitch k ξ ≤ 2^(k+1) := by
  have hb := (Nat.mul_le_mul_right _ (show j+1 ≤ slices ξ from hj)).trans g.total
  rw [Nat.add_mul,one_mul] at hb
  unfold edge
  rw [pow_succ]
  omega

theorem inside (hx : x ∈ group ξ k) : 2^k ≤ x ∧ x < 2^(k+1) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have hb := g.edge_inside (mem_range.mp hj)
  exact ⟨hb.1,lt_of_lt_of_le (Nat.lt_add_of_pos_right g.pitch_pos) hb.2⟩

omit g in
theorem even (hk : 0 < k) (hx : x ∈ group ξ k) : Even x := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact (Even.pow_of_ne_zero (by decide : Even (2:ℕ)) hk.ne').add
    ((even_two_mul _).mul_left j)

theorem ends (hx : x ∈ group ξ k) :
    (x:ℝ)*(2:ℝ)^(ξ/32) ≤ x+(pitch k ξ:ℝ) := by
  have hx' : (x:ℝ) ≤ 2*(2:ℝ)^k := by
    have hu := (g.inside hx).2.le
    rw [pow_succ'] at hu
    exact_mod_cast hu
  calc
    _ ≤ x*(1+2*(ξ/32)) := mul_le_mul_of_nonneg_left
      (pow_upper (by linarith [g.pos]) (by linarith [g.le])) (by positivity)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hx' g.pos.le,pitch_ge k ξ]

theorem prime_inside (hx : x ∈ group ξ k) {p : ℕ} (hp : p ∈ narrow ξ x) :
    2^k ≤ p ∧ p < 2^(k+1) := by
  obtain ⟨_,hl,hu⟩ := (mem_strip (by linarith [g.le] : ξ/32 ≤ 1)).mp hp
  have hh : p < x+pitch k ξ := by exact_mod_cast hu.trans_le (g.ends hx)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have he := g.edge_inside (mem_range.mp hj)
  exact ⟨he.1.trans (by exact_mod_cast hl),hh.trans_le he.2⟩

theorem disjoint (hx : x ∈ group ξ k) (hy : y ∈ group ξ k) (hne : x ≠ y) :
    Disjoint (narrow ξ x) (narrow ξ y) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  have h₁ := (mem_strip (by linarith [g.le] : ξ/32 ≤ 1)).mp hp
  have h₂ := (mem_strip (by linarith [g.le] : ξ/32 ≤ 1)).mp hq
  have h₃ : p < x+pitch k ξ := by exact_mod_cast h₁.2.2.trans_le (g.ends hx)
  have h₄ : p < y+pitch k ξ := by exact_mod_cast h₂.2.2.trans_le (g.ends hy)
  have h₅ := (strip_dyadic _ _ _ hp).1
  have h₆ := (strip_dyadic _ _ _ hq).1
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  have hneq : i ≠ j := fun he => hne (by rw [he])
  unfold edge at *
  rcases lt_or_gt_of_ne hneq with h|h
  · have hb := Nat.mul_le_mul_right (pitch k ξ) (show i+1 ≤ j from h)
    rw [Nat.add_mul,one_mul] at hb
    omega
  · have hb := Nat.mul_le_mul_right (pitch k ξ) (show j+1 ≤ i from h)
    rw [Nat.add_mul,one_mul] at hb
    omega

theorem card : (group ξ k).card = slices ξ := by
  have h : Function.Injective (edge k ξ) := by
    intro i j he
    exact Nat.mul_right_cancel g.pitch_pos (Nat.add_left_cancel he)
  rw [group,card_image_of_injective _ h,card_range]

end Grid
end ArrayChowla.Ladder
end
end

-- Chowla.Ladder.Ranges
/-! # Reciprocal masses for two fixed ranges of exponents -/

noncomputable section
noncomputable section
open Filter Finset

namespace ArrayChowla.Ladder
open Levels Levels.Harmonic Levels.Band

def bins (u v : ℝ) : Finset ℕ := Ioc ⌊u⌋₊ ⌊v⌋₊

variable {u v r a b c d ξ : ℝ} {k j x p : ℕ}

theorem mem_bins (hu : 0 ≤ u) (hv : 0 ≤ v) :
    k ∈ bins u v ↔ u < k ∧ (k:ℝ) ≤ v := by
  rw [bins,mem_Ioc,Nat.floor_lt hu,Nat.le_floor_iff hv]

theorem mass_bins (hu : 1 ≤ u) (hv : u ≤ v) :
    Real.log v - Real.log u - 1 ≤ ∑ k ∈ bins u v, 1 / (k:ℝ) := by
  have ht (n : ℕ) : (harmonic n:ℝ) = ∑ k ∈ Ioc 0 n, 1/(k:ℝ) := by
    have he : Ioc 0 n = Icc 1 n := by ext k; simp only [mem_Ioc,mem_Icc]; omega
    simp only [he,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
  let A := ⌊u⌋₊
  let B := ⌊v⌋₊
  have ha : 1 ≤ A := Nat.le_floor (by simpa using hu)
  have hab : A ≤ B := Nat.floor_mono hv
  have hsub : Ioc 0 A ⊆ Ioc 0 B := fun k hk =>
    mem_Ioc.mpr ⟨(mem_Ioc.mp hk).1,(mem_Ioc.mp hk).2.trans hab⟩
  have hd : Ioc 0 B \ Ioc 0 A = bins u v := by
    change Ioc 0 B \ Ioc 0 A = Ioc A B
    ext k
    simp only [Finset.mem_sdiff,Finset.mem_Ioc]
    omega
  have he : (∑ k ∈ bins u v, 1 / (k:ℝ)) + ∑ k ∈ Ioc 0 A, 1/(k:ℝ) =
      ∑ k ∈ Ioc 0 B, 1/(k:ℝ) := by
    rw [← hd]
    exact sum_sdiff hsub
  rw [← ht,← ht] at he
  have hla : (A:ℝ) ≤ u := Nat.floor_le (le_trans zero_le_one hu)
  have hub : v ≤ (↑(B+1):ℝ) := by push_cast; exact (Nat.lt_floor_add_one _).le
  linarith [harmonic_le_one_add_log A,log_add_one_le_harmonic B,
    Real.log_le_log (by positivity : 0 < (A:ℝ)) hla,
    Real.log_le_log (by linarith : 0 < v) hub]

theorem bins_nonempty (hu : 1 ≤ u) (hv : u ≤ v) (h : 1 < Real.log v - Real.log u) :
    (bins u v).Nonempty := by
  by_contra! he
  have hb := mass_bins hu hv
  rw [he,sum_empty] at hb
  linarith

theorem dyadic_separate (h : k < j) : 2^(k+1) ≤ (2:ℕ)^j :=
  Nat.pow_le_pow_right (by decide) h

theorem separated (hk : 2^k ≤ p ∧ p < 2^(k+1))
    (hj : 2^j ≤ p ∧ p < 2^(j+1)) : k = j := by
  rcases lt_trichotomy k j with h|h|h
  · exact False.elim (hk.2.not_ge ((dyadic_separate h).trans hj.1))
  · exact h
  · exact False.elim (hj.2.not_ge ((dyadic_separate h).trans hk.1))

theorem log_bounds (hk : 2^k ≤ x ∧ x < 2^(k+1)) :
    (k:ℝ)/2 ≤ Real.log x ∧ Real.log x ≤ k+1 := by
  have h₁ : 1/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hl := Real.log_le_log (by positivity : (0:ℝ) < 2^k)
    (show (2:ℝ)^k ≤ x by exact_mod_cast hk.1)
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hk.1
  have hu := Real.log_le_log (by positivity : (0:ℝ) < x)
    (show (x:ℝ) ≤ 2^(k+1) by exact_mod_cast hk.2.le)
  rw [Real.log_pow] at hl hu
  push_cast at hu
  exact ⟨by linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg k)],
    hu.trans (mul_le_of_le_one_right (by positivity) h₂)⟩

/-- Simultaneous prime estimates for a whole block of dyadic indices. -/
structure Supply (s : Finset ℕ) (ξ : ℝ) : Prop where
  large : ∀ k ∈ s, 2 ≤ k
  grid : ∀ k ∈ s, Grid k ξ
  count : ∀ k ∈ s, ∀ x : ℕ, 2^k ≤ x → CountAt x
  fit : ∀ k ∈ s, 12800 ≤ ξ*(k:ℝ)^2

variable {s : Finset ℕ}

namespace Supply
variable (D : Supply s ξ)
include D

theorem strip_mass (hk : k ∈ s) (hx : 2^k ≤ x ∧ x < 2^(k+1))
    {η : ℝ} (hl : ξ/32 ≤ η) (hu : η ≤ 1) :
    η / (128*k) ≤ mass (strip x η) := by
  have g := D.grid k hk
  have hk' : 2 ≤ k := D.large k hk
  have ha : 1 < (x:ℝ) := by
    have hh : 1 < (2:ℕ)^k := one_lt_pow₀ (by decide) (by omega)
    exact_mod_cast hh.trans_le hx.1
  have hb := Real.log_pos ha
  have hc : 0 < η := lt_of_lt_of_le (by linarith [g.pos]) hl
  have h₁ : 100 / (Real.log x)^2 ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    have hs := pow_le_pow_left₀ (by positivity) (log_bounds hx).1 2
    linarith [D.fit k hk,mul_le_mul_of_nonneg_left hs g.pos.le,
      mul_le_mul_of_nonneg_right hl (sq_nonneg (Real.log x))]
  have h₂ : 64*Real.log x ≤ 128 * (k:ℝ) := by
    have ht : 2 ≤ (k:ℝ) := by exact_mod_cast hk'
    linarith [(log_bounds hx).2]
  exact (div_le_div_of_nonneg_left hc.le (by positivity) h₂).trans
    (strip_lower ha (D.count k hk x hx.1) hu h₁)

theorem broad_mass (hk : k ∈ s) :
    1/(128*k) ≤ mass (row 1 k) := by
  have hh : 2^k < (2:ℕ)^(k+1) :=
    pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)
  exact D.strip_mass hk ⟨le_rfl,hh⟩ (by linarith [(D.grid k hk).le]) le_rfl

theorem narrow_mass (hk : k ∈ s) (hx : x ∈ group ξ k) :
    ξ/(4096*k) ≤ mass (narrow ξ x) := by
  have h := D.strip_mass hk ((D.grid k hk).inside hx) le_rfl
    (by linarith [(D.grid k hk).le] : ξ/32 ≤ 1)
  exact le_trans (le_of_eq (by ring)) h

theorem groups : Set.PairwiseDisjoint (↑s) (group ξ) := by
  intro i hi j hj hij
  refine disjoint_left.mpr fun x hx hy => ?_
  exact hij (separated ((D.grid i hi).inside hx) ((D.grid j hj).inside hy))

theorem chips : Set.PairwiseDisjoint (↑(s.biUnion (group ξ))) (narrow ξ) := by
  intro x hx y hy hxy
  obtain ⟨k,hk,hx⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
  by_cases he : k = j
  · subst j
    exact (D.grid k hk).disjoint hx hy hxy
  · refine disjoint_left.mpr fun p hp hq => ?_
    exact he (separated ((D.grid k hk).prime_inside hx hp) ((D.grid j hj).prime_inside hy hq))

theorem broad_partition (hs : s.Nonempty) :
    Partition (s.biUnion (row 1)) s (row 1) :=
  ⟨hs,fun _ _ _ _ h => row_disjoint 1 h,rfl,fun k hk => by
    have hkp : 0 < k := lt_of_lt_of_le (by decide) (D.large k hk)
    exact lt_of_lt_of_le (by positivity) (D.broad_mass hk)⟩

theorem narrow_partition (hs : s.Nonempty) :
    Partition ((s.biUnion (group ξ)).biUnion (narrow ξ)) (s.biUnion (group ξ)) (narrow ξ) := by
  refine ⟨?_,D.chips,rfl,?_⟩
  · obtain ⟨k,hk⟩ := hs
    have h₁ := slices_pos (D.grid k hk).pos
    exact ⟨edge k ξ 0,mem_biUnion.mpr ⟨k,hk,mem_image_of_mem _ (mem_range.mpr h₁)⟩⟩
  · intro x hx
    obtain ⟨k,hk,hx⟩ := mem_biUnion.mp hx
    have hkp : 0 < k := lt_of_lt_of_le (by decide) (D.large k hk)
    have hξ := (D.grid k hk).pos
    exact lt_of_lt_of_le (by positivity) (D.narrow_mass hk hx)

theorem broad_total (hs : s.Nonempty) :
    (∑ k ∈ s, 1/(k:ℝ)) / 4096 ≤ mass (s.biUnion (row 1)) := by
  rw [(D.broad_partition hs).mass_eq,Finset.sum_div]
  refine sum_le_sum fun k hk => ?_
  rw [← div_mul_eq_div_div,mul_comm (k:ℝ)]
  have hkp : 0 < k := lt_of_lt_of_le (by decide) (D.large k hk)
  exact le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num : (128:ℝ) ≤ 4096) (Nat.cast_nonneg k)))
      (D.broad_mass hk)

theorem narrow_total (hs : s.Nonempty) :
    (∑ k ∈ s, 1/(k:ℝ)) / 4096 ≤ mass ((s.biUnion (group ξ)).biUnion (narrow ξ)) := by
  rw [(D.narrow_partition hs).mass_eq,sum_biUnion D.groups,Finset.sum_div]
  refine sum_le_sum fun k hk => ?_
  have hkp : 0 < k := lt_of_lt_of_le (by decide) (D.large k hk)
  have g := D.grid k hk
  calc
    _ ≤ (slices ξ:ℝ) * (ξ/(4096*k)) := by
      rw [← div_mul_eq_div_div,← mul_div_assoc,mul_comm (k:ℝ)]
      exact div_le_div_of_nonneg_right (slices_ge g.pos) (by positivity)
    _ = ∑ _ ∈ group ξ k, ξ/(4096*k) := by rw [sum_const,nsmul_eq_mul,g.card]
    _ ≤ _ := sum_le_sum fun _ hx => D.narrow_mass hk hx

end Supply
end ArrayChowla.Ladder
end
end

-- Chowla.Ladder.Powers
/-! # Fixed exponents and uniform grid room at the last length -/

noncomputable section
noncomputable section
open Filter Finset

namespace ArrayChowla.Ladder
open Levels Levels.Harmonic Levels.Band

def required (b : ℝ) := 2 + 1000 / (b/6)^2

/-- Constants a,A,B are fixed before X. The k-th dyadic interval is
selected by k in (2aR,R/4] or k in (2AR,BR]. -/
structure Powers (b a A B : ℝ) : Prop where
  pos : 0 < a
  small : 2*a ≤ 1/4
  large : 1 ≤ A
  wide : 2*A ≤ B
  first : 4096 * required b + 1 ≤ Real.log (1/4) - Real.log (2*a)
  second : 4096 * required b + 1 ≤ Real.log B - Real.log (2*A)

variable {a A B b c X ξ : ℝ} {H k : ℕ}

theorem required_two (b : ℝ) : 2 ≤ required b :=
  le_add_of_nonneg_right (by positivity)

theorem required_error (hb : 0 < b) : 1000 ≤ required b * (b/6)^2 := by
  unfold required
  field_simp
  nlinarith

theorem choose_powers (b : ℝ) (hA : 1 ≤ A) : ∃ a B : ℝ, Powers b a A B := by
  let M := 4096*required b + 1
  have hm : 0 ≤ M := by unfold M; linarith [required_two b]
  have he := Real.one_le_exp_iff.mpr hm
  have hp := Real.exp_pos M
  have hpos : 0 < A := by linarith
  refine ⟨1/4/Real.exp M/2, 2*A*Real.exp M, by positivity,?_,hA,
    le_mul_of_one_le_right (by positivity) he,?_,?_⟩
  · field_simp
    linarith
  · rw [show 2 * (1/4/Real.exp M/2) = 1/4/Real.exp M by ring,
      Real.log_div (by norm_num) hp.ne',Real.log_exp]
    change M ≤ _
    linarith
  · rw [Real.log_mul (by positivity) hp.ne',Real.log_exp]
    change M ≤ _
    linarith

theorem bins_mass {u v r : ℝ} (hu : 1 ≤ u*r) (hr : 0 < r) (hu' : 0 < u)
    (hv : u ≤ v) (hg : 4096*required b+1 ≤ Real.log v - Real.log u) :
    (bins (u*r) (v*r)).Nonempty ∧
    required b ≤ (∑ k ∈ bins (u*r) (v*r), 1/(k:ℝ)) / 4096 := by
  have h₁ := mul_le_mul_of_nonneg_right hv hr.le
  have h₀ := hu'.trans_le hv
  have he : 4096*required b+1 ≤ Real.log (v*r) - Real.log (u*r) := by
    rw [Real.log_mul h₀.ne' hr.ne',Real.log_mul hu'.ne' hr.ne']
    linarith
  exact ⟨bins_nonempty hu h₁ (by linarith [required_two b]),
    by linarith [mass_bins hu h₁]⟩

theorem power_room (hθ : Theta) (ha : 0 < a) :
    ∀ᶠ r : ℝ in atTop, 1 ≤ 2*a*r ∧
      ∀ ξ : ℝ, 1/r ≤ ξ → ξ ≤ 1 →
      ∀ s : Finset ℕ, (∀ k ∈ s, 2*a*r < k) → Supply s ξ := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hθ.count
  have ht := (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_mul_atTop ha
  have he := (Real.tendsto_exp_div_pow_atTop 1).comp ht
  have hh := Real.tendsto_exp_atTop.comp ht
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually_ge_atTop 1,
    hh.eventually_ge_atTop N,he.eventually_ge_atTop (16/a),
    eventually_ge_atTop (12800/a^2)] with r hr h₁ h₂ h₃ h₄
  change 1 ≤ a*r at h₁
  change N ≤ Real.exp (a*r) at h₂
  change 16/a ≤ Real.exp (a*r)/(a*r)^1 at h₃
  have h₅ : 16*r ≤ Real.exp (a*r) := by
    rw [pow_one,le_div_iff₀ (by positivity)] at h₃
    exact le_trans (le_of_eq (by field_simp)) h₃
  refine ⟨by linarith,?_⟩
  intro ξ hξ hu s hs
  have hx : 0 < ξ := lt_of_lt_of_le (by positivity) hξ
  have hv (k : ℕ) (hk : k ∈ s) : Real.exp (a*r) ≤ (2:ℝ)^k := by
    have hb := (log_bounds (show 2^k ≤ (2:ℕ)^k ∧ 2^k < (2:ℕ)^(k+1) from
      ⟨le_rfl,pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)⟩)).1
    push_cast at hb
    apply (Real.log_le_log_iff (Real.exp_pos _) (by positivity)).mp
    rw [Real.log_exp]
    linarith [hs k hk]
  constructor
  · intro k hk
    have hp : 2 < (k:ℝ) := by linarith [hs k hk]
    exact_mod_cast hp.le
  · intro k hk
    refine ⟨hx,hu,?_⟩
    calc
      _ = 1/r * (16*r) := by field_simp
      _ ≤ _ := mul_le_mul hξ (h₅.trans (hv k hk)) (by positivity) hx.le
  · intro k hk x hx
    exact hN _ (h₂.trans ((hv k hk).trans (by exact_mod_cast hx)))
  · intro k hk
    have hh : a*r ≤ k := by linarith [hs k hk]
    calc
      _ ≤ r*a^2 := (div_le_iff₀ (by positivity)).mp h₄
      _ = 1/r * (a*r)^2 := by field_simp
      _ ≤ _ := mul_le_mul hξ (pow_le_pow_left₀ (by positivity) hh _)
        (sq_nonneg _) hx.le

/-- The original shrinkage δ^10 remains at least 1/R. -/
theorem base_shrink {X c : ℝ} {H : ℕ} (hc : c ≤ 1)
    (h : Base X (height X)) (hh : H ≤ height X) (ht : 1 ≤ triple H)
    (h₁ : 0 < Real.log (Real.log (H:ℝ))) (h₂ : 0 < Real.log (H:ℝ)) (h₃ : 0 < H) :
    1 / R X ≤ threshold c H ^ 10 := by
  have hv : triple H ≤ R X := by
    have hb := final_z (c := 1) le_rfl hh h ht h₁ h₂ h₃
    rw [threshold_z 1 (by linarith),Real.rpow_one] at hb
    exact hb
  have hp : 0 < triple H := by linarith
  rw [threshold,Real.rpow_neg hp.le,inv_pow,← Real.rpow_mul_natCast hp.le,one_div]
  have ht' : (triple H) ^ (c/100 * (10:ℕ)) ≤ triple H := by
    simpa using Real.rpow_le_rpow_of_exponent_le ht
      (show c/100 * (10:ℕ) ≤ 1 by push_cast; linarith)
  exact inv_anti₀ (by positivity) (ht'.trans hv)

end ArrayChowla.Ladder
end
end

-- Chowla.Ladder.Placement
/-! # Positions of the sliding intervals at the terminal level -/

noncomputable section
noncomputable section
open Filter

namespace ArrayChowla.Ladder

/-- These conditions hold at every sufficiently large base point
once the level count has been fixed. -/
structure Space (X : ℝ) (J : ℕ) : Prop extends Base X (height X) where
  large : 2 ≤ R X
  log : ((J:ℝ)+10)*R X ≤ Real.log X

/-- The dyadic start variable x has comparable double logarithm. -/
structure Nearby (X x : ℝ) : Prop where
  far : X/8 ≤ x
  gt : 1 < x
  lo : R X / 2 ≤ R x
  hi : R x ≤ 2 * R X

variable {X x Z : ℝ} {J H P Q : ℕ}

theorem space_eventually (J : ℕ) : ∀ᶠ X : ℝ in atTop, Space X J := by
  have h := (Real.tendsto_exp_div_pow_atTop 1).comp R_tendsto
  filter_upwards [base_eventually,R_tendsto.eventually_ge_atTop 2,
    h.eventually_ge_atTop ((J:ℝ)+10)] with X h₁ h₂ h₃
  change (J:ℝ)+10 ≤ Real.exp (R X) / R X ^ 1 at h₃
  rw [pow_one, le_div_iff₀ h₁.pos,show Real.exp (R X) = Real.log X from
    Real.exp_log (Real.log_pos h₁.gt)] at h₃
  exact ⟨h₁,h₂,h₃⟩

theorem log_power_bound (hJ : 0 ≤ R X) (hP : Real.log P ≤ R X / 3) :
    Real.log ((P:ℝ)^(J-1)) ≤ J * R X := by
  rw [Real.log_pow]
  exact (mul_le_mul_of_nonneg_left (show Real.log P ≤ R X by linarith)
    (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le J 1)) hJ)

theorem log_twice (X x : ℝ) (hx : 1 < x) (hX : 1 < X)
    (h : Real.log x ≤ 2*Real.log X) : R x ≤ R X + 1 := by
  have h₁ := Real.log_le_log (Real.log_pos hx) h
  rw [Real.log_mul (by norm_num) (Real.log_pos hX).ne'] at h₁
  unfold R
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

namespace Space
variable (e : Space X J)
include e

theorem huge : 16 ≤ Real.log X := by
  linarith [e.log,e.large,mul_nonneg (Nat.cast_nonneg (α := ℝ) J) e.pos.le]

theorem height_pos : 0 < height X := Nat.ceil_pos.mpr (by have := e.pos; positivity)

theorem log_height : Real.log (height X) ≤ R X :=
  Real.log_le_log (by have := e.height_pos; positivity) e.log_size

theorem nearby (hp : 0 < P) (hp' : Real.log P ≤ R X / 3)
    (hz : 2*X ≤ Z) (hz' : Z ≤ 2*X*height X)
    (hx : Z*(P:ℝ)^(J-1)/16 ≤ x) (hx' : x ≤ 4*(Z*(P:ℝ)^(J-1))) :
    Nearby X x := by
  have hX := e.gt
  have hX' : 0 < X := by linarith
  have ht := e.height_pos
  have hf : X/8 ≤ x := by
    have h₁ : (1:ℝ) ≤ P := by exact_mod_cast hp
    have h₂ := le_mul_of_one_le_right (by linarith : 0 ≤ Z)
      (one_le_pow₀ h₁ (n := J-1))
    linarith
  have hg : 1 < x := by linarith [e.huge,Real.log_le_self hX'.le]
  have hl : Real.log X ≤ 2*Real.log x := by
    have h₁ := Real.log_le_log hX' (show X ≤ 8*x by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h₁
    linarith [e.huge,Real.log_le_self (by norm_num : (0:ℝ)≤8)]
  have hu : Real.log x ≤ 2*Real.log X := by
    have h₁ : x ≤ (8*X*(height X:ℝ))*(P:ℝ)^(J-1) := by
      have h₂ := mul_le_mul_of_nonneg_right hz' (by positivity : 0 ≤ (P:ℝ)^(J-1))
      linarith
    have h₂ := Real.log_le_log (by linarith : 0 < x) h₁
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at h₂
    linarith [log_power_bound (J := J) e.pos.le hp',Real.log_le_self
      (by norm_num : (0:ℝ)≤8),e.log,e.large,e.log_height]
  exact ⟨hf,hg,by linarith [e.large,log_twice x X hX hg hl],
    by linarith [e.large,log_twice X x hg hX hu]⟩

theorem log_length (hp : 0 < P) (hp' : Real.log P ≤ R X / 3)
    (hh : 0 < H) (hh' : H ≤ height X) :
    Real.log ((3*(H*P^(J-1)):ℕ):ℝ) ≤ ((J:ℝ)+4)*R X := by
  have h₁ : Real.log H ≤ Real.log (height X) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hh')
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  linarith [Real.log_le_self (by norm_num : (0:ℝ)≤3),e.large,e.log_height,
    log_power_bound (J := J) e.pos.le hp']

end Space

theorem long_enough {a B : ℝ} (hh : 0 < H) (hp : 0 < P) (hq : 0 < Q)
    (hr : 0 ≤ R X) (hl : a*R X ≤ Real.log P) (hu : Real.log Q ≤ B*R X)
    (hj : 20*B ≤ ((J-1:ℕ):ℝ)*a) :
    Q^20 ≤ 3*(H*P^(J-1)) := by
  have hlog : Real.log ((Q:ℝ)^20) ≤ Real.log ((P:ℝ)^(J-1)) := by
    rw [Real.log_pow,Real.log_pow]
    norm_num
    linarith [mul_le_mul_of_nonneg_right hj hr,
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (J-1))]
  have hpq : Q^20 ≤ P^(J-1) := by
    exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
  exact hpq.trans ((Nat.le_mul_of_pos_left _ hh).trans (Nat.le_mul_of_pos_left _ (by decide)))

theorem levels_eventually {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∀ᶠ J : ℕ in atTop, 2 ≤ J ∧ 20*B ≤ ((J-1:ℕ):ℝ)*a := by
  filter_upwards [eventually_ge_atTop (max 2 (⌈20*B/a⌉₊+1))] with J hJ
  refine ⟨by omega,?_⟩
  rw [← div_le_iff₀ ha]
  exact Nat.ceil_le.mp (by omega)

theorem mass_budget {D : ℝ} (h : Nearby X x) (hr : 1 ≤ R X) (hd : 32*D ≤ R X) :
    D * (R X)^2 ≤ (R x)^5 := by
  have hr' : 0 < R X := by linarith
  have h₁ := hd.trans (le_self_pow₀ hr (by decide : 3 ≠ 0))
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h.lo 5)
  linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (R X))]

end ArrayChowla.Ladder
end
end

-- Chowla.Ladder.Supply
/-! # The full pair of fixed prime ranges -/

noncomputable section
noncomputable section
open Filter Finset

namespace ArrayChowla.Ladder
open Levels Levels.Harmonic Levels.Band

def earlyBins (a r : ℝ) := bins (2*a*r) ((1/4)*r)
def lateBins (A B r : ℝ) := bins (2*A*r) (B*r)
def make (a A B r ξ : ℝ) : Marks where
  s := (earlyBins a r).biUnion (group ξ)
  P := narrow ξ
  A := ((earlyBins a r).biUnion (group ξ)).biUnion (narrow ξ)
  t := lateBins A B r
  Q := row 1
  B := (lateBins A B r).biUnion (row 1)

structure FixedBands (X b a A B ξ : ℝ) : Prop where
  exponents : Powers b a A B
  lower : 1 ≤ 2*a*R X
  positive : 12 ≤ R X
  small : ξ ≤ 1
  wide : 1/R X ≤ ξ
  upper : B*R X + 1 ≤ Real.log X
  first : Supply (earlyBins a (R X)) ξ
  second : Supply (lateBins A B (R X)) ξ

variable {a b A B X ξ δ : ℝ} {p i k : ℕ}

theorem fixed_eventually (hθ : Theta) (h : Powers b a A B) :
    ∀ᶠ X : ℝ in atTop, ∀ ξ : ℝ, 1/R X ≤ ξ → ξ ≤ 1 → FixedBands X b a A B ξ := by
  have hA : 0 < A := by linarith [h.large]
  have h₁ := R_tendsto.eventually (power_room hθ h.pos)
  have h₂ := R_tendsto.eventually (power_room hθ hA)
  have h₃ := (Real.tendsto_exp_div_pow_atTop 1).comp R_tendsto
  filter_upwards [h₁,h₂,h₃.eventually_ge_atTop (B+1),R_tendsto.eventually_ge_atTop 12,
    eventually_gt_atTop (1:ℝ)] with X h₁ h₂ h₃ h₄ h₅
  intro ξ hl hu
  have hr : 0 < R X := by linarith
  have ha := h.pos
  have hB : 0 < B := by linarith [h.wide]
  refine ⟨h,h₁.1,h₄,hu,hl,?_,h₁.2 ξ hl hu _ ?_,h₂.2 ξ hl hu _ ?_⟩
  · change B+1 ≤ Real.exp (R X) / R X ^ 1 at h₃
    rw [pow_one, le_div_iff₀ hr,show Real.exp (R X) = Real.log X from
      Real.exp_log (Real.log_pos h₅)] at h₃
    linarith
  · exact fun k hk => ((mem_bins (by positivity) (by positivity)).mp hk).1
  · exact fun k hk => ((mem_bins (by positivity) (by positivity)).mp hk).1

namespace FixedBands
variable (d : FixedBands X b a A B ξ)
include d

theorem pos : 0 < R X := by linarith [d.positive]

theorem A_pos : 0 < A := by linarith [d.exponents.large]

theorem B_pos : 0 < B := by linarith [d.exponents.wide,d.A_pos]

theorem middle : R X / 3 < A * R X := by
  have h := le_mul_of_one_le_left d.pos.le d.exponents.large
  linarith [d.pos]

theorem early_bounds (hk : k ∈ earlyBins a (R X)) :
    2*a*R X < k ∧ (k:ℝ) ≤ (1/4)*R X :=
  (mem_bins (by linarith [d.lower]) (by have := d.pos; positivity)).mp hk

theorem late_bounds (hk : k ∈ lateBins A B (R X)) :
    2*A*R X < k ∧ (k:ℝ) ≤ B * R X := by
  have ha := d.A_pos
  have hb := d.B_pos
  have hr := d.pos
  exact (mem_bins (by positivity) (by positivity)).mp hk

theorem in_first (hk : k ∈ earlyBins a (R X)) (hp : 2^k ≤ p ∧ p < 2^(k+1)) :
    a * R X ≤ Real.log p ∧ Real.log p ≤ R X / 3 := by
  obtain ⟨h₁,h₂⟩ := d.early_bounds hk
  obtain ⟨h₃,h₄⟩ := log_bounds hp
  constructor <;> linarith [d.positive]

theorem in_second (hk : k ∈ lateBins A B (R X)) (hp : 2^k ≤ p ∧ p < 2^(k+1)) :
    A * R X ≤ Real.log p ∧ Real.log p ≤ B * R X + 1 := by
  obtain ⟨h₁,h₂⟩ := d.late_bounds hk
  obtain ⟨h₃,h₄⟩ := log_bounds hp
  constructor <;> linarith

theorem edge_bounds (hi : i ∈ (make a A B (R X) ξ).s) :
    a * R X ≤ Real.log i ∧ Real.log i ≤ R X / 3 := by
  obtain ⟨k,hk,hi⟩ := mem_biUnion.mp hi
  exact d.in_first hk ((d.first.grid k hk).inside hi)

theorem edge_even (hi : i ∈ (make a A B (R X) ξ).s) :
    Even i ∧ 4 ≤ i := by
  obtain ⟨k,hk,hi⟩ := mem_biUnion.mp hi
  have hl := d.first.large k hk
  have h₁ := (d.first.grid k hk).inside hi
  exact ⟨Grid.even (by omega : 0 < k) hi,
    (Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans h₁.1⟩

theorem first_bounds (hp : p ∈ (make a A B (R X) ξ).A) :
    a * R X ≤ Real.log p ∧ Real.log p ≤ R X / 3 := by
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
  obtain ⟨k,hk,hi⟩ := mem_biUnion.mp hi
  exact d.in_first hk ((d.first.grid k hk).prime_inside hi hp)

theorem second_bounds (hp : p ∈ (make a A B (R X) ξ).B) :
    A * R X ≤ Real.log p ∧ Real.log p ≤ B * R X + 1 := by
  obtain ⟨k,hk,hp⟩ := mem_biUnion.mp hp
  have he := strip_dyadic _ _ _ hp
  rw [← pow_succ'] at he
  exact d.in_second hk he

theorem edge_mass (hi : i ∈ (make a A B (R X) ξ).s) :
    1 / (4096*(R X)^2) ≤ mass (narrow ξ i) := by
  obtain ⟨k,hk,hi⟩ := mem_biUnion.mp hi
  have hr := d.pos
  have hk' := d.first.large k hk
  have hp : 0 < k := by omega
  have hu := (d.early_bounds hk).2
  refine le_trans ?_ (d.first.narrow_mass hk hi)
  calc
    _ = (1 / R X) / (4096*R X) := by field_simp
    _ ≤ _ := div_le_div₀ ((by positivity : 0 < 1 / R X).le.trans d.wide)
      d.wide (by positivity) (by linarith)

theorem partition_narrow :
    Partition (make a A B (R X) ξ).A (make a A B (R X) ξ).s (narrow ξ) ∧
    required b ≤ mass (make a A B (R X) ξ).A := by
  obtain ⟨hn,hm⟩ := bins_mass d.lower d.pos (by have := d.exponents.pos; positivity)
    d.exponents.small d.exponents.first
  exact ⟨d.first.narrow_partition hn,hm.trans (d.first.narrow_total hn)⟩

theorem partition_broad :
    Partition (make a A B (R X) ξ).B (make a A B (R X) ξ).t (row 1) ∧
    required b ≤ mass (make a A B (R X) ξ).B := by
  have hl : 1 ≤ 2*A*R X := by linarith [d.middle,d.positive]
  obtain ⟨hn,hm⟩ := bins_mass hl d.pos (by have := d.A_pos; positivity)
    d.exponents.wide d.exponents.second
  exact ⟨d.second.broad_partition hn,hm.trans (d.second.broad_total hn)⟩

omit d in
private theorem small_card {S : Finset ℕ} (hx : 1 ≤ X)
    (hp : ∀ p ∈ S, Nat.Prime p) (hb : ∀ p ∈ S, Real.log p ≤ Real.log X) :
    (S.card:ℝ) ≤ 2*X := by
  have hsub : S ⊆ Icc 1 ⌊X⌋₊ := by
    intro p h
    have hh := (hp p h).pos
    exact mem_Icc.mpr ⟨hh,Nat.le_floor
      ((Real.log_le_log_iff (by positivity) (by linarith)).mp (hb p h))⟩
  have hcard := card_le_card hsub
  simp at hcard
  have hu : (S.card:ℝ) ≤ X := (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by linarith))
  linarith

theorem sound (hx : 1 ≤ X) (hb : 0 < b) (he : ξ = δ^10) :
    Sound (make a A B (R X) ξ) X a b δ := by
  have hn₁ : ∀ p ∈ (make a A B (R X) ξ).A, Nat.Prime p := by
    intro p hp
    obtain ⟨i,_,hp⟩ := mem_biUnion.mp hp
    exact strip_prime _ _ _ hp
  have hn₂ : ∀ p ∈ (make a A B (R X) ξ).B, Nat.Prime p := by
    intro p hp
    obtain ⟨k,_,hp⟩ := mem_biUnion.mp hp
    exact strip_prime _ _ _ hp
  obtain ⟨hw₁,hm₁⟩ := d.partition_narrow
  obtain ⟨hw₂,hm₂⟩ := d.partition_broad
  have hsep : Disjoint (make a A B (R X) ξ).A (make a A B (R X) ξ).B :=
    disjoint_left.mpr fun p hp hq =>
      (d.middle.trans_le (d.second_bounds hq).1).not_ge (d.first_bounds hp).2
  have hu : R X / 3 ≤ Real.log X :=
    (d.middle.le.trans (mul_le_mul_of_nonneg_right
      (show A ≤ B by linarith [d.exponents.large,d.exponents.wide]) d.pos.le)).trans
      (by linarith [d.upper])
  refine ⟨hw₁,hw₂,hn₁,hn₂,hsep,(required_two b).trans hm₁,(required_two b).trans hm₂,
    (required_error hb).trans (mul_le_mul_of_nonneg_right hm₁ (sq_nonneg _)),
    (required_error hb).trans (mul_le_mul_of_nonneg_right hm₂ (sq_nonneg _)),
    small_card hx hn₁ (fun p hp => (d.first_bounds hp).2.trans hu),
    small_card hx hn₂ (fun p hp => (d.second_bounds hp).2.trans d.upper),
    fun p hp => (d.first_bounds hp).1,?_,
    fun i hi => lt_of_lt_of_le (by decide) (d.edge_even hi).2,
    fun i hi => (d.edge_bounds hi).1,?_⟩
  · intro p hp
    have hm : a ≤ A := by linarith [d.exponents.small,d.exponents.large]
    exact (mul_le_mul_of_nonneg_right hm d.pos.le).trans (d.second_bounds hp).1
  · intro i _ p hp
    have h := (mem_strip (by linarith [d.small] : ξ/32 ≤ 1)).mp hp
    rw [← he]
    have hw : 0 ≤ ξ := (by have := d.pos; positivity : 0 ≤ 1/R X).trans d.wide
    exact ⟨h.2.1,h.2.2.le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity))⟩

end FixedBands
end ArrayChowla.Ladder
end
end
