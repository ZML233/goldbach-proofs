import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A063Rows
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A068Sample
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A070Divisors

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Sample.Weights
/-! # Initial weights and the corresponding prior on divisors -/

noncomputable section
open Finset ArrayChowla.Divisors ArrayChowla.Law
noncomputable section
namespace ArrayChowla.Sample

def prior (A : Finset ℕ) (d : ℕ) : ℝ := (d:ℝ)⁻¹ / mass A

def K (d n : ℕ) : ℝ := if d ∣ n then d else 0

variable {A : Finset ℕ} {Q : ℕ} {U V ε : ℝ}

theorem prior_nonneg (A : Finset ℕ) (d : ℕ) : 0 ≤ prior A d :=
  div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (mass_nonneg _)

theorem prior_sum (hm : 0 < mass A) : ∑ d ∈ A, prior A d = 1 := by
  unfold prior
  rw [← sum_div]
  exact div_self hm.ne'

theorem prior_kernel (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    (n : ℕ) : ∑ d ∈ A, prior A d * K d n = w A n / mass A := by
  rw [w_nat, sum_div]
  apply sum_congr rfl
  intro d hd
  have h : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hQ.trans_le (hA d hd).1).ne'
  unfold prior K
  split
  · rw [div_mul_eq_mul_div, inv_mul_cancel₀ h]
  · rw [mul_zero, zero_div]

/-- Numerical, periodic and prior properties of the weights for the
initial dictionary. The normalization is uniform over all ordinary cuts. -/
structure SeedWeights (A : Finset ℕ) (U V ε : ℝ) (Q : ℕ) : Prop where
  hQ : 0 < Q
  hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q
  hm : 0 < mass A
  hU : 0 < U
  hV : 0 < V
  capLo : 1 ≤ V / mass A
  capHi : V / mass A ≤ cap₀ Q
  nonneg : ∀ x : ℕ, 0 ≤ W A U V x
  bound : ∀ x : ℕ, W A U V x ≤ V / mass A
  average : ∀ u b, (1-ε)*b ≤ I u b (fun _ n => W A U V n) ∧
    I u b (fun _ n => W A U V n) ≤ b
  window : ∀ z : ℤ, ∀ n : ℕ, (∑ i ∈ range n, W A U V (z+i)) ≤ n+2*(Q:ℝ)
  period : ∀ x y : ℕ, x ≡ y [MOD (2*Q).factorial] → W A U V x = W A U V y
  invariant : ∀ d : ℕ, d.Coprime (2*Q).factorial → ∀ x : ℕ,
    W A U V (d*x:ℕ) = W A U V x
  covered : ∀ n : ℕ, W A U V n ≤ ∑ d ∈ A, prior A d * K d n
  lost : ∀ u b, I u b (fun _ n =>
    (∑ d ∈ A, prior A d * K d n) - W A U V n) ≤ ε*b

theorem seedWeights_of_initial (hQ : 0 < Q)
    (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) (hm : 0 < mass A)
    (hU : 0 < U) (hV : 0 < V) (h0 : 1 ≤ V / mass A)
    (hc : V / mass A ≤ cap₀ Q)
    (he : ∀ u b, I u b (fun _ n => w A n / mass A - W A U V n) ≤ ε*b) :
    SeedWeights A U V ε Q := by
  refine ⟨hQ,hA,hm,hU,hV,h0,hc,fun x => W_nonneg ..,fun x => W_le_cap _ _ hV.le x,
    fun u b => I_weight u b hQ hA hm (he u b),fun z n => sum_W_le _ _ _ z n hQ hA hm,
    fun _ _ h => W_modEq hQ hA U V h,fun _ h => W_coprime hQ hA U V h,?_,?_⟩
  · intro n
    rw [prior_kernel hQ hA]
    exact W_le ..
  · intro u b
    simp only [prior_kernel hQ hA]
    exact he u b

end ArrayChowla.Sample
end
end

-- Chowla.Sample.Seed
/-! # Initial data at the precision needed by the paired prime iteration

A diagonal choice lets the prediction error and the discarded mass go to
zero simultaneously. No rate of approximation by exterior queries is needed.
-/

noncomputable section
open Filter Real Finset ArrayChowla.Divisors ArrayChowla.Law
open scoped Topology
noncomputable section
namespace ArrayChowla.Sample

/-- The initial dictionary at one scale, with precision ε for both the
prediction and the lost mass. -/
def Seed (u : Cut) (b : ℕ) (ε : ℝ) (Q : ℕ) : Prop :=
  ∃ (A : Finset ℕ) (U V : ℝ) (book : Finset (Fin (Q^2) → ℝ))
      (a : ℕ → ℕ → Fin (Q^2) → ℝ),
    SeedWeights A U V ε Q ∧
    (∀ X n, a X n ∈ book) ∧ (∀ v ∈ book, ∀ i, |v i| ≤ 1) ∧
    log (2*(book.card:ℝ)) ≤ (Q:ℝ)^2 * rho₀ Q / (V / mass A) ∧
    ∀ {f : Obs} {δ : ℝ} {B : ℕ}, Fit u B f δ → 2*Q*b ≤ B →
      risk u (Q*b) (Q^2) f (fun n => W A U V n) a ≤
        (16*δ+ε) * Q * (Q:ℝ)^2

theorem seed_of_supply (hs : Supply) (u : Cut) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q : ℕ in atTop, Seed u b ε Q := by
  obtain ⟨c,hc,h⟩ := initial_of_supply hs u b hε
  filter_upwards [h ε hε, stage_cap_eventually, stage_budget_eventually hc] with Q hi hcap hr
  obtain ⟨A,U,V,book,a,hQ,hA,hm,hU,hV,h0,h1,hl,ha,hv,hc',he⟩ := hi
  have hb : V / mass A ≤ cap₀ Q :=
    (Real.log_le_iff_le_exp (div_pos hV hm)).mp (h1.trans hcap)
  refine ⟨A,U,V,book,a,seedWeights_of_initial hQ hA hm hU hV h0 hb hl,ha,hv,?_,he⟩
  apply hc'.trans
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (sq_nonneg _)) (div_pos hV hm).le

theorem seeds_of_supply (hs : Supply) (u : Cut) (b : ℕ) :
    ∃ ε : ℕ → ℝ, (∀ Q, 0 < ε Q) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ Q : ℕ in atTop, Seed u b (ε Q) Q := by
  classical
  let tol := fun j : ℕ => 1 / ((j:ℝ)+1)
  let P := fun Q j : ℕ => Seed u b (tol j) Q
  let r := fun Q => Nat.findGreatest (P Q) Q
  have he (j : ℕ) : ∀ᶠ Q in atTop, P Q j := seed_of_supply hs u b (show 0 < tol j by
    unfold tol
    positivity)
  have hr : Tendsto r atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop j, he j] with Q hj hh
    exact Nat.le_findGreatest (P := P Q) hj hh
  refine ⟨fun Q => tol (r Q), fun _ => by unfold tol; positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hr, ?_⟩
  filter_upwards [he 0] with Q hh
  exact Nat.findGreatest_spec (P := P Q) (Nat.zero_le _) hh

end ArrayChowla.Sample
end
end

-- Chowla.Sample.Construction
/-! # Initial dictionary and seed for paired prime iteration

These conclusions combine the arithmetic construction of the divisor
families with the sparse sampling and the ordinary cutoff comparisons.
-/

noncomputable section
open Filter ArrayChowla.Law
open scoped Topology
noncomputable section
namespace ArrayChowla.Sample

theorem supply : Supply := ArrayChowla.Divisors.families

/-- Initial dictionary with fixed tolerances. -/
theorem initial (u : Cut) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ η : ℝ, 0 < η → ∀ᶠ Q : ℕ in atTop, Initial u b ε c η Q :=
  initial_of_supply supply u b hε

/-- The initial dictionary estimate on ordinary prefixes. Only the tolerance
for the high fit is charged in addition to ε. -/
theorem initial_vanishing (u : Cut) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℕ → ℝ, (∀ Q, 0 < η Q) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ Q : ℕ in atTop, Initial u b ε c (η Q) Q :=
  vanishing_of_supply supply u b hε

/-- The initial dictionary with the two bounds used for iteration. -/
theorem seed (u : Cut) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q : ℕ in atTop, Seed u b ε Q := seed_of_supply supply u b hε

/-- One error sequence, vanishing over all sufficiently large integer scales,
controls both the square error and the mass lost by truncation. -/
theorem seeds (u : Cut) (b : ℕ) :
    ∃ ε : ℕ → ℝ, (∀ Q, 0 < ε Q) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ Q : ℕ in atTop, Seed u b (ε Q) Q :=
  seeds_of_supply supply u b

end ArrayChowla.Sample
end
end

-- Chowla.Bins.Supply
/-! # Disjoint slots on the deterministic schedule

The slots are sampled once for each site. A stage is a row of consecutive
sites and a block consists of all rows before a given cut. The growth of
the schedule pays for the product of the upper endpoints.
-/

noncomputable section

noncomputable section
open Finset ArrayChowla.Entropy ArrayChowla.Sample.Schedule
open ArrayChowla.Entropy.StageBins (Label chosen)
namespace ArrayChowla.Bins

structure Supply (Q : ℕ) where
  ranges : Ranges Q
  site : ℕ → Slot
  volume : ∀ t, v Q t ≤ (site t).V
  volume_le : ∀ t, (site t).V ≤ v Q t + 1
  adm : ∀ t, Admissible (n Q) ((X Q t)^4) (((X Q t)^4)^Real.exp (34*v Q t)) (site t)

namespace Supply

variable {Q : ℕ}

theorem exists_supply (h : Ranges Q) : Nonempty (Supply Q) := by
  have hl (t : ℕ) : X Q 0 ≤ (X Q t)^4 := (X_mono Q (Nat.zero_le t)).trans
    (le_self_pow₀ (X_gt_one Q t).le (by decide))
  let slots (t : ℕ) := exists_slot_bounded h.hn
    (h.large.trans (hl t)) (h.wide.trans (hl t)) (h.hv t)
  exact ⟨⟨h, fun t => (slots t).choose, fun t => (slots t).choose_spec.1,
    fun t => (slots t).choose_spec.2.1, fun t => (slots t).choose_spec.2.2⟩⟩

variable (s : Supply Q)

abbrev stage (j : ℕ) (i : Fin (k Q)) : Slot := s.site (j*k Q + i.val)
abbrev block (r : ℕ) (ji : Fin r × Fin (k Q)) : Slot := s.stage ji.1.val ji.2

theorem site_X (t : ℕ) (a : (s.site t).Label) :
    X Q t * ((s.site t).bin a).x ≤ X Q (t+1) := by
  obtain ⟨p,hp⟩ := card_pos.mp ((s.site t).bin a).m_pos
  exact (mul_le_mul_of_nonneg_left ((((s.site t).bin a).lo p hp).trans
    ((s.adm t).hi a p hp).le) (X_pos ..).le).trans (s.ranges.next t)

theorem site_lower (t : ℕ) : ∀ p ∈ (s.site t).S, X Q t < (p : ℝ) := by
  intro p hp
  obtain ⟨a, _, ha⟩ := mem_biUnion.mp hp
  exact (lt_self_pow₀ (X_gt_one Q t) (by decide : 1 < 4)).trans_le
    (((s.adm t).lo a).trans (((s.site t).bin a).lo p ha))

theorem site_upper (t : ℕ) : ∀ p ∈ (s.site t).S, (p : ℝ) < X Q (t+1) := by
  intro p hp
  obtain ⟨a, _, ha⟩ := mem_biUnion.mp hp
  exact ((s.adm t).hi a p ha).trans_le
    ((le_mul_of_one_le_left (by have := X_pos Q t; positivity)
      (X_gt_one Q t).le).trans (s.ranges.next t))

theorem site_separate : StageBins.Separate s.site := by
  have disj (i j : ℕ) (h : i < j) : Disjoint (s.site i).S (s.site j).S := by
    refine disjoint_left.mpr fun p hi hj => ?_
    exact (s.site_lower j p hj).not_ge ((s.site_upper i p hi).le.trans (X_mono Q h))
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact disj i j h
  · exact (disj j i h).symm

theorem stage_separate (j : ℕ) : StageBins.Separate (s.stage j) := by
  intro i i' h
  exact s.site_separate (show j*k Q + i.val ≠ j*k Q + i'.val from
    fun he => h (Fin.ext (Nat.add_left_cancel he)))

theorem stage_lower (j : ℕ) : ∀ p ∈ StageBins.S (s.stage j), X Q (j*k Q) < (p : ℝ) := by
  intro p hp
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  exact (X_mono Q (Nat.le_add_right _ i.val)).trans_lt (s.site_lower _ p hi)

theorem stage_upper (j : ℕ) :
    ∀ p ∈ StageBins.S (s.stage j), (p : ℝ) < X Q ((j+1)*k Q) := by
  intro p hp
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  apply (s.site_upper (j*k Q + i.val) p hi).trans_le
  apply X_mono
  rw [Nat.succ_mul, Nat.add_assoc]
  exact Nat.add_le_add_left i.isLt _

theorem stage_coprime (j : ℕ) {M : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ M → (p : ℝ) ≤ X Q (j*k Q)) :
    (StageBins.q (s.stage j)).Coprime M := by
  refine Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_left fun a _ =>
    Nat.Coprime.prod_left fun p hp => ?_
  have hmem : p ∈ StageBins.S (s.stage j) :=
    mem_biUnion.mpr ⟨i, mem_univ _, (s.stage j i).bin_subset a hp⟩
  have hprime := StageBins.prime _ hmem
  exact hprime.coprime_iff_not_dvd.mpr fun hd =>
    (s.stage_lower j p hmem).not_ge (h p hprime hd)

theorem block_separate (r : ℕ) : StageBins.Separate (s.block r) := by
  have disj (i j : Fin r × Fin (k Q)) (h : i.1.val < j.1.val) :
      Disjoint (s.block r i).S (s.block r j).S := by
    refine disjoint_left.mpr fun p hi hj => ?_
    have hlo := s.stage_lower j.1.val p (mem_biUnion.mpr ⟨j.2, mem_univ _, hj⟩)
    have hhi := s.stage_upper i.1.val p (mem_biUnion.mpr ⟨i.2, mem_univ _, hi⟩)
    exact hlo.not_ge (hhi.le.trans (X_mono Q (Nat.mul_le_mul_right _ h)))
  rintro ⟨i,x⟩ ⟨j,y⟩ hij
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact disj (i,x) (j,y) h
  · have he : i = j := Fin.ext h
    subst j
    exact s.stage_separate i.val (show x ≠ y by rintro rfl; exact hij rfl)
  · exact (disj (j,y) (i,x) h).symm

theorem block_lower (r : ℕ) : ∀ p ∈ StageBins.S (s.block r), 2*Q < p := by
  intro p hp
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  have hl := s.stage_lower i.1.val p (mem_biUnion.mpr ⟨i.2, mem_univ _, hi⟩)
  have hQ : (2 : ℝ) ≤ Q := by exact_mod_cast s.ranges.hQ
  have h : 2*(Q : ℝ) < (p : ℝ) :=
    (le_self_pow₀ (by linarith : 1 ≤ 2*(Q : ℝ)) (by decide : (2 : ℕ) ≠ 0)).trans_lt
      ((s.ranges.base.trans (X_mono Q (Nat.zero_le _))).trans_lt hl)
  exact_mod_cast h

/-- A consecutive family of one-step growth bounds telescopes. -/
private theorem chain (Y : ℕ → ℝ) {r : ℕ} (f : Fin r → ℝ)
    (hf : ∀ i, 0 ≤ f i) (h : ∀ i, Y i.val * f i ≤ Y (i.val+1)) :
    Y 0 * ∏ i, f i ≤ Y r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.prod_univ_castSucc, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      (ih (fun i => f i.castSucc) (fun i => hf i.castSucc) (fun i => h i.castSucc))
        (hf _)).trans (h (Fin.last r))

theorem stage_X (j : ℕ) (a : Label (s.stage j)) :
    X Q (j*k Q) * Fixed.X (chosen (s.stage j) a) ≤ X Q ((j+1)*k Q) := by
  rw [Nat.succ_mul]
  exact chain (fun i => X Q (j*k Q + i))
    (fun i => (chosen (s.stage j) a i).x)
    (fun i => (chosen (s.stage j) a i).x_pos.le) (fun i => s.site_X _ (a i))

theorem block_X (r : ℕ) (a : Label (s.block r)) :
    X Q 0 * Fixed.X (chosen (s.block r) a) ≤ X Q (r*k Q) := by
  rw [Fixed.X, Fintype.prod_prod_type]
  have h := chain (fun j => X Q (j*k Q))
    (fun j : Fin r => Fixed.X (chosen (s.stage j.val) (fun i => a (j,i))))
    (fun _ => (Fixed.X_pos _).le) (fun j => s.stage_X j.val (fun i => a (j,i)))
  rw [zero_mul] at h
  exact h

theorem stage_x_le (j : ℕ) (a : Label (s.stage j)) (i : Fin (k Q)) :
    (chosen (s.stage j) a i).x ≤ Fixed.X (chosen (s.stage j) a) := by
  let b := chosen (s.stage j) a
  rw [Fixed.X, ← mul_prod_erase _ _ (mem_univ i)]
  exact le_mul_of_one_le_right (b i).x_pos.le (one_le_prod₀ fun j _ => (b j).hx)

theorem stage_cap (j : ℕ) (hj : j < m Q) (a : Label (s.stage j)) :
    Fixed.cap (chosen (s.stage j) a) ≤ R Q j := by
  let b := chosen (s.stage j) a
  have hu : Fixed.X b ≤ X Q ((j+1)*k Q) :=
    (le_mul_of_one_le_left (Fixed.X_pos b).le (X_gt_one Q (j*k Q)).le).trans (s.stage_X j a)
  calc
    _ ≤ ∏ _ : Fin (k Q), ArrayChowla.Sample.Schedule.cmp Q j := by
      refine prod_le_prod₀ (fun i _ => (b i).cap_pos.le) (fun i _ => ?_)
      exact ((s.adm _).cap (a i)).trans
        ((mul_le_mul_of_nonneg_left (Real.log_le_log (b i).x_pos
          ((s.stage_x_le j a i).trans hu)) (by positivity)).trans (s.ranges.cap j hj))
    _ = R Q j := by rw [prod_const, card_univ, Fintype.card_fin]; rfl

theorem stage_v (Q j : ℕ) (i : Fin (k Q)) :
    v Q (j*k Q + i.val) = v Q (j*k Q) := by
  unfold v
  by_cases hj : j < h Q
  · have hu : j*k Q + i.val < h Q*k Q := by
      calc
        _ < j*k Q + k Q := Nat.add_lt_add_left i.isLt _
        _ = (j+1)*k Q := (Nat.succ_mul _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ hj
    rw [ite_eq_left hu, ite_eq_left ((Nat.le_add_right _ _).trans_lt hu)]
  · have hl := Nat.mul_le_mul_right (k Q) (not_lt.mp hj)
    rw [ite_eq_right (not_lt.mpr (hl.trans (Nat.le_add_right _ _))),
      ite_eq_right (not_lt.mpr hl)]

theorem stage_budget (j : ℕ) :
    StageBins.budget (s.stage j) ≤ 8 * k Q / v Q (j*k Q) := by
  have hv : 0 < v Q (j*k Q) := zero_lt_one.trans_le (s.ranges.hv _)
  calc
    _ ≤ ∑ _ : Fin (k Q), 8 / v Q (j*k Q) := by
      refine sum_le_sum fun i _ => div_le_div_of_nonneg_left (by norm_num) hv ?_
      rw [← stage_v Q j i]
      exact s.volume _
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Supply
end ArrayChowla.Bins
end
end

-- Chowla.Bins.Geometry
/-! # Rounded lengths and period growth of a prime stage

The rounded product of the lower endpoints pays for the incoming length
and log period. The extra factor of the scheduled width absorbs rounding.
-/

noncomputable section

noncomputable section
open Finset ArrayChowla.Entropy ArrayChowla.Sample.Schedule
open ArrayChowla.Entropy.StageBins (Label chosen)
namespace ArrayChowla.Bins.Supply

variable {Q : ℕ} (s : Supply Q)

theorem stage_X_lower (j : ℕ) (a : Label (s.stage j)) :
    (X Q (j*k Q))^4 ≤ Fixed.X (chosen (s.stage j) a) := by
  let i : Fin (k Q) := ⟨0,s.ranges.hk⟩
  exact ((s.adm _).lo (a i)).trans (s.stage_x_le j a i)

theorem stage_D_lower (j : ℕ) (a : Label (s.stage j)) :
    X Q (j*k Q) ≤ (⌊Fixed.X (chosen (s.stage j) a)⌋₊ : ℝ) := by
  have hx : (200 : ℝ)^4 ≤ X Q (j*k Q) :=
    s.ranges.large.trans (X_mono Q (Nat.zero_le _))
  have h1 : 2 ≤ X Q (j*k Q) := by linarith only [hx]
  have h2 : X Q (j*k Q) + 1 ≤ (X Q (j*k Q))^2 := by nlinarith only [h1]
  have h3 : (X Q (j*k Q))^2 ≤ (X Q (j*k Q))^4 :=
    pow_le_pow_right₀ (X_gt_one ..).le (by decide)
  linarith only [h2,h3,s.stage_X_lower j a,Nat.lt_floor_add_one (Fixed.X (chosen (s.stage j) a))]

theorem stage_D_pos (j : ℕ) (a : Label (s.stage j)) :
    0 < ⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  exact_mod_cast (X_pos ..).trans_le (s.stage_D_lower j a)

theorem stage_D_le (j : ℕ) (a : Label (s.stage j)) (c : Fixed.Choice (chosen (s.stage j) a)) :
    ⌊Fixed.X (chosen (s.stage j) a)⌋₊ ≤ Fixed.d (chosen (s.stage j) a) c := by
  exact_mod_cast (Nat.floor_le (Fixed.X_pos _).le).trans (Fixed.X_le _ c)

/-- The number of possible composite steps is paid for by the rounded
length multiplier. -/
theorem stage_count (j : ℕ) (a : Label (s.stage j)) :
    Fintype.card (Fixed.Choice (chosen (s.stage j) a)) ≤
      ⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  let b := chosen (s.stage j) a
  apply Nat.le_floor
  rw [Fintype.card_pi, Nat.cast_prod]
  refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => ?_)
  rw [(b i).card]
  exact (s.adm _).size (a i)

theorem stage_H_le_D (j : ℕ) (a : Label (s.stage j)) {H : ℕ}
    (hh : (H : ℝ) ≤ X Q (j*k Q)) : H ≤ ⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  exact_mod_cast hh.trans (s.stage_D_lower j a)

theorem stage_H (j : ℕ) (a : Label (s.stage j)) {H : ℕ}
    (hh : (H : ℝ) ≤ X Q (j*k Q)) :
    ((⌊Fixed.X (chosen (s.stage j) a)⌋₊ * H : ℕ) : ℝ) ≤ X Q ((j+1)*k Q) := by
  rw [Nat.cast_mul, mul_comm]
  exact (mul_le_mul hh (Nat.floor_le (Fixed.X_pos _).le)
    (by positivity) (X_pos ..).le).trans (s.stage_X j a)

include s in
theorem X_wide (t : ℕ) : 10*(n Q : ℝ)^2 ≤ X Q t := by
  have hn : (2 : ℝ) ≤ n Q := by exact_mod_cast s.ranges.hn
  have h := pow_le_pow_right₀ (by linarith : 1 ≤ (n Q : ℝ)) (by decide : 2 ≤ 4)
  exact (by linarith only [h,sq_nonneg (n Q : ℝ),s.ranges.wide] :
    10*(n Q : ℝ)^2 ≤ X Q 0).trans (X_mono Q (Nat.zero_le _))

theorem stage_rounding (j : ℕ) (a : Label (s.stage j)) :
    Fixed.X (chosen (s.stage j) a) ≤
      (1 + 1/(n Q : ℝ)^2) * ⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  let Y := Fixed.X (chosen (s.stage j) a)
  have hn : (2 : ℝ) ≤ n Q := by exact_mod_cast s.ranges.hn
  have hn' : 0 < (n Q : ℝ) := by linarith only [hn]
  have hd : 10*(n Q : ℝ)^2 ≤ (⌊Y⌋₊ : ℝ) :=
    (s.X_wide _).trans (s.stage_D_lower j a)
  have hh : (n Q : ℝ)^2 ≤ (⌊Y⌋₊ : ℝ) := by linarith only [hd,sq_nonneg (n Q : ℝ)]
  rw [add_mul, one_mul, one_div, inv_mul_eq_div]
  exact (Nat.lt_floor_add_one Y).le.trans
    (add_le_add le_rfl ((one_le_div (by positivity)).mpr hh))

theorem stage_d_le (j : ℕ) (a : Label (s.stage j)) (c : Fixed.Choice (chosen (s.stage j) a)) :
    (Fixed.d (chosen (s.stage j) a) c : ℝ) ≤
      Sample.Schedule.L Q * ⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  let b := chosen (s.stage j) a
  let w := 1 + 1/(n Q : ℝ)^2
  unfold Fixed.d step
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ i, w * (b i).x := by
      refine prod_le_prod₀ (fun i _ => by positivity) (fun i _ => ?_)
      exact (s.adm _).narrow (a i) _ (c i).property
    _ = w^(k Q) * Fixed.X b := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      rfl
    _ ≤ w^(k Q) * (w * ⌊Fixed.X b⌋₊) :=
      mul_le_mul_of_nonneg_left (s.stage_rounding j a) (by unfold w; positivity)
    _ = _ := by rw [← mul_assoc, ← pow_succ]; rfl

include s in
theorem k_le_n : k Q ≤ n Q := by
  have hm : 0 < m Q := by
    by_contra! hm
    have h := s.ranges.hn
    simp [n, Nat.eq_zero_of_le_zero hm] at h
  exact Nat.le_mul_of_pos_left _ hm

theorem stage_log_q (j : ℕ) (a : Label (s.stage j)) :
    Real.log (Fixed.q (chosen (s.stage j) a)) ≤
      8*(n Q : ℝ)*⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  let b := chosen (s.stage j) a
  let D := (⌊Fixed.X b⌋₊ : ℝ)
  have hd : 1 ≤ D := (X_gt_one ..).le.trans (s.stage_D_lower j a)
  have hx : Fixed.X b ≤ 2*D := by
    have hl : Fixed.X b < D+1 := Nat.lt_floor_add_one _
    linarith only [hl,hd]
  have hk : (k Q : ℝ) ≤ n Q := by exact_mod_cast s.k_le_n
  rw [Fixed.q, Nat.cast_prod, Real.log_prod (fun i _ =>
    Nat.cast_ne_zero.mpr (b i).q_pos.ne')]
  calc
    _ ≤ ∑ _ : Fin (k Q), 8*D := by
      refine sum_le_sum fun i _ => (log_modulus_le (b i)).trans ?_
      have hi : (b i).x ≤ Fixed.X b := s.stage_x_le j a i
      linarith only [hi,hx]
    _ ≤ 8*(n Q : ℝ)*D := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right hk (zero_le_one.trans hd)]

theorem stage_period (j : ℕ) (a : Label (s.stage j)) {M : ℕ} (hM : 0 < M)
    (hm : Real.log (M : ℝ) ≤ X Q (j*k Q)) :
    Real.log (2 * ((M * Fixed.q (chosen (s.stage j) a) : ℕ) : ℝ)) ≤
      10*(n Q : ℝ)*⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  let b := chosen (s.stage j) a
  let D := (⌊Fixed.X b⌋₊ : ℝ)
  have hd : 1 ≤ D := (X_gt_one ..).le.trans (s.stage_D_lower j a)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hq : (0 : ℝ) < Fixed.q b := by exact_mod_cast Fixed.q_pos b
  have hn : (2 : ℝ) ≤ n Q := by exact_mod_cast s.ranges.hn
  have hmq : Real.log (M : ℝ) ≤ D := hm.trans (s.stage_D_lower j a)
  have hu : Real.log (Fixed.q b) ≤ 8*(n Q : ℝ)*D := s.stage_log_q j a
  change Real.log (2 * ((M * Fixed.q b : ℕ) : ℝ)) ≤ 10*(n Q : ℝ)*D
  rw [Nat.cast_mul, Real.log_mul (by norm_num) (mul_pos hM' hq).ne',
    Real.log_mul hM'.ne' hq.ne']
  linarith only [hd, hmq, hu, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    mul_le_mul_of_nonneg_right hn (zero_le_one.trans hd)]

theorem stage_log (j : ℕ) (a : Label (s.stage j)) {M : ℕ} (hM : 0 < M)
    (hm : Real.log (M : ℝ) ≤ X Q (j*k Q)) :
    Real.log ((M * Fixed.q (chosen (s.stage j) a) : ℕ) : ℝ) ≤ X Q ((j+1)*k Q) := by
  let b := chosen (s.stage j) a
  have hpos : (0 : ℝ) < (M * Fixed.q b : ℕ) :=
    by exact_mod_cast Nat.mul_pos hM (Fixed.q_pos b)
  have hn : (2 : ℝ) ≤ n Q := by exact_mod_cast s.ranges.hn
  have hwide : 10*(n Q : ℝ) ≤ X Q (j*k Q) :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith : 1 ≤ (n Q : ℝ))
      (by decide : (2 : ℕ) ≠ 0)) (by norm_num)).trans (s.X_wide _)
  calc
    _ ≤ Real.log (2 * ((M * Fixed.q b : ℕ) : ℝ)) :=
      Real.log_le_log hpos (le_mul_of_one_le_left hpos.le (by norm_num))
    _ ≤ 10*(n Q : ℝ)*⌊Fixed.X b⌋₊ := s.stage_period j a hM hm
    _ ≤ X Q (j*k Q) * Fixed.X b :=
      mul_le_mul hwide (Nat.floor_le (Fixed.X_pos b).le) (by positivity) (X_pos ..).le
    _ ≤ _ := s.stage_X j a

end ArrayChowla.Bins.Supply
end
end

-- Chowla.Ascent.Segment
/-! # Labels and growth factors for a consecutive set of stages -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Entropy ArrayChowla.Sample.Schedule
open ArrayChowla.Entropy.StageBins (Label chosen prior)
namespace ArrayChowla.Bins.Supply

variable {Q : ℕ} (s : Supply Q)

/-- The jth through (j+l−1)th stages. A segment starting at zero
is definitionally the block of length l. -/
abbrev segment (j l : ℕ) (i : Fin l × Fin (k Q)) : Slot :=
  s.stage (i.1.val+j) i.2

/-- The integral length multiplier at one stage. -/
def D (j : ℕ) (x : Label (s.stage j)) : ℕ :=
  ⌊Fixed.X (chosen (s.stage j) x)⌋₊

/-- The composite length multiplier for an entire segment. -/
def factor (j l : ℕ) (x : Label (s.segment j l)) : ℕ :=
  ∏ i : Fin l, s.D (i.val+j) (fun t => x (i,t))

theorem factor_pos (j l : ℕ) (x : Label (s.segment j l)) :
    0 < s.factor j l x :=
  prod_pos fun i _ => s.stage_D_pos (i.val+j) _

theorem factor_zero (j : ℕ) (x : Label (s.segment j 0)) :
    s.factor j 0 x = 1 := by simp [factor]

/-- Split off the fresh tuple of bin labels. -/
def split (j l : ℕ) : Label (s.segment j (l+1)) ≃
    Label (s.segment j l) × Label (s.stage (l+j)) where
  toFun x := (fun i => x (i.1.castSucc,i.2), fun t => x (Fin.last l,t))
  invFun y := fun i => Fin.lastCases (motive := fun r => (s.segment j (l+1) (r,i.2)).Label)
    (y.2 i.2) (fun r => y.1 (r,i.2)) i.1
  left_inv x := by
    ext ⟨i,t⟩
    induction i using Fin.lastCases <;> simp
  right_inv y := by
    refine Prod.ext ?_ ?_
    · funext i
      simp
    · funext i
      simp

theorem factor_succ (j l : ℕ) (x : Label (s.segment j (l+1))) :
    s.factor j (l+1) x = s.D (l+j) ((s.split j l x).2) *
      s.factor j l ((s.split j l x).1) := by
  unfold factor
  rw [Fin.prod_univ_castSucc, mul_comm]
  rfl

theorem prior_succ (j l : ℕ) (x : Label (s.segment j (l+1))) :
    prior (s.segment j (l+1)) x =
      prior (s.segment j l) (s.split j l x).1 *
      prior (s.stage (l+j)) (s.split j l x).2 := by
  unfold prior
  rw [Fintype.prod_prod_type, Fin.prod_univ_castSucc, Fintype.prod_prod_type]
  rfl

theorem weight_succ (j l : ℕ) (x : Label (s.segment j (l+1))) (z : ℕ) :
    Fixed.L (chosen (s.segment j (l+1)) x) z =
      Fixed.L (chosen (s.segment j l) (s.split j l x).1) z *
      Fixed.L (chosen (s.stage (l+j)) (s.split j l x).2) z := by
  unfold Fixed.L
  rw [Fintype.prod_prod_type, Fin.prod_univ_castSucc, Fintype.prod_prod_type]
  rfl

theorem sum_succ (j l : ℕ) (F : Label (s.segment j l) → Label (s.stage (l+j)) → ℝ) :
    (∑ x, prior (s.segment j (l+1)) x * F (s.split j l x).1 (s.split j l x).2) =
      ∑ y, prior (s.segment j l) y * ∑ t, prior (s.stage (l+j)) t * F y t := by
  simp only [s.prior_succ, mul_sum, ← mul_assoc]
  rw [← Fintype.sum_prod_type' (fun y t =>
    (prior (s.segment j l) y * prior (s.stage (l+j)) t) * F y t)]
  exact Fintype.sum_equiv (s.split j l) _ _ fun _ => rfl

end ArrayChowla.Bins.Supply
end
end

-- Chowla.Bins.Last
/-! # The final prime band

These bounds allow any indexing of the selected suffix sites. They also
allow either integer or dyadic rounding when choosing the prime band.
Three suffix slots suffice for the separation used in record counting.
-/

noncomputable section

noncomputable section
open Finset ArrayChowla.Entropy ArrayChowla.Sample.Schedule
open ArrayChowla.Entropy.StageBins (Label chosen)
namespace ArrayChowla.Bins

variable {ι : Type*} [Fintype ι] {Q K P : ℕ}

namespace Supply

private theorem prod_ratios (Q z : ℕ) :
    X Q 0 * ∏ t ∈ range z, (X Q (t+1) / X Q t) = X Q z := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [prod_range_succ, ← mul_assoc, ih, mul_div_cancel₀ _ (X_pos ..).ne']

variable (s : Supply Q)

/-- The product of any selection of earlier bin lengths is bounded by
the deterministic envelope immediately before the next site. -/
theorem selection_X (t : ι → ℕ) (hi : Function.Injective t) {z : ℕ} (hz : ∀ i, t i < z)
    (a : Label (s.site ∘ t)) :
    Fixed.X (chosen (s.site ∘ t) a) ≤ X Q z := by
  let b := chosen (s.site ∘ t) a
  let g := fun u => X Q (u+1) / X Q u
  have h₁ (u : ℕ) : 1 ≤ g u := (one_le_div (X_pos ..)).mpr (X_mono Q (Nat.le_succ u))
  have ht : univ.image t ⊆ range z := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (hz i)
  calc
    _ ≤ ∏ u ∈ range z, g u := by
      refine prod_le_prod_of_injOn₀ t hi.injOn ht (fun i _ => ?_)
        (fun i _ => (b i).x_pos.le) (fun u _ _ => h₁ u)
      exact (le_div_iff₀ (X_pos ..)).mpr
        ((mul_comm _ _).le.trans (s.site_X (t i) (a i)))
    _ ≤ _ := (le_mul_of_one_le_left
      (prod_nonneg (fun u _ => zero_le_one.trans (h₁ u))) (X_gt_one Q 0).le).trans_eq
        (prod_ratios Q z)

/-- The geometric input to the last-slot atom estimate. -/
theorem last_dominates (t : ι → ℕ) (hi : Function.Injective t) {z : ℕ} (hz : ∀ i, t i < z)
    (a : Label (s.site ∘ t)) (i : (s.site z).Label) :
    (200 : ℝ)^4 * 2 ≤ ((s.site z).bin i).x ∧
      Fixed.X (chosen (s.site ∘ t) a) ≤ ((s.site z).bin i).x := by
  have hl : (200 : ℝ)^4 ≤ X Q z := s.ranges.large.trans (X_mono _ (Nat.zero_le _))
  have h₁ := (s.adm z).lo i
  constructor
  · exact (by norm_num : (200 : ℝ)^4 * 2 ≤ ((200 : ℝ)^4)^4).trans
      ((pow_le_pow_left₀ (by norm_num) hl _).trans h₁)
  · exact (s.selection_X t hi hz a).trans
      ((le_self_pow₀ (X_gt_one Q z).le (by decide)).trans h₁)

omit [Fintype ι] in
theorem selection_lower (t : ι → ℕ) {z : ℕ} (hz : ∀ i, z ≤ t i)
    (hK : (K : ℝ) ≤ X Q z) (a : Label (s.site ∘ t)) (i : ι) :
    (K : ℝ)^4 ≤ (chosen (s.site ∘ t) a i).x :=
  (pow_le_pow_left₀ (by positivity) (hK.trans (X_mono Q (hz i))) _).trans
    ((s.adm (t i)).lo (a i))

omit [Fintype ι] in
theorem selection_separate (t : ι → ℕ) (hi : Function.Injective t) :
    StageBins.Separate (s.site ∘ t) :=
  fun _ _ h => s.site_separate (hi.ne h)

theorem selection_d_le (t : ι → ℕ) (a : Label (s.site ∘ t))
    (c : Fixed.Choice (chosen (s.site ∘ t) a)) :
    (Fixed.d (chosen (s.site ∘ t) a) c : ℝ) ≤
      (1 + 1/(n Q : ℝ)^2)^(Fintype.card ι) * Fixed.X (chosen (s.site ∘ t) a) := by
  let b := chosen (s.site ∘ t) a
  let w := 1 + 1/(n Q : ℝ)^2
  unfold Fixed.d step
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ i, w * (b i).x :=
      prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ =>
        (s.adm (t i)).narrow (a i) _ (c i).property)
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ]; rfl

end Supply

/-- A suffix with sufficiently many slots above the initial segment cutoff K. -/
structure SeparatedBand (K P : ℕ) (b : ι → Bin) : Prop where
  cutoff : 4 ≤ K
  count : 3 ≤ Fintype.card ι
  wide : ∀ i, (K : ℝ)^4 ≤ (b i).x
  lo : (P : ℝ) ≤ Fixed.X b
  hi : Fixed.X b < 2 * (P : ℝ)

namespace SeparatedBand

variable {b : ι → Bin}

theorem of_floor (hK : 4 ≤ K) (hc : 3 ≤ Fintype.card ι)
    (hw : ∀ i, (K : ℝ)^4 ≤ (b i).x) :
    SeparatedBand K ⌊Fixed.X b⌋₊ b := by
  have hone : 1 ≤ Fixed.X b := one_le_prod₀ fun i _ => (b i).hx
  have h₁ : (1 : ℝ) ≤ ⌊Fixed.X b⌋₊ :=
    by exact_mod_cast (show 1 ≤ ⌊Fixed.X b⌋₊ from Nat.floor_pos.mpr hone)
  exact ⟨hK,hc,hw,Nat.floor_le (Fixed.X_pos b).le,
    by linarith only [h₁,Nat.lt_floor_add_one (Fixed.X b)]⟩

variable (g : SeparatedBand K P b)
include g

theorem large : K^9 ≤ P := by
  have hk : (4 : ℝ) ≤ K := by exact_mod_cast g.cutoff
  have he : (K : ℝ)^12 ≤ Fixed.X b := by
    calc
      _ = ((K : ℝ)^4)^3 := by rw [← pow_mul]
      _ ≤ ((K : ℝ)^4)^(Fintype.card ι) :=
        pow_le_pow_right₀ (one_le_pow₀ (by linarith)) g.count
      _ = ∏ _i : ι, (K : ℝ)^4 := by rw [prod_const,card_univ]
      _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => g.wide i)
  have h₃ : 2 ≤ (K : ℝ)^3 :=
    (by linarith : (2 : ℝ) ≤ K).trans (le_self_pow₀ (by linarith) (by decide))
  have h : 2 * (K : ℝ)^9 ≤ (K : ℝ)^12 := by
    rw [show 12 = 3+9 by rfl, pow_add]
    exact mul_le_mul_of_nonneg_right h₃ (by positivity)
  exact_mod_cast (by linarith only [h,he,g.hi] : (K : ℝ)^9 ≤ P)

theorem lower : ∀ p ∈ Fixed.S b, K^3 < p := by
  intro p hp
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  have h : K^4 ≤ p := by exact_mod_cast (g.wide i).trans ((b i).lo p hi)
  exact (Nat.pow_lt_pow_right (by have := g.cutoff; omega) (by decide : 3 < 4)).trans_le h

/-- Separation by a power of the initial segment cutoff pays for the public
residue table of the suffix. -/
theorem record : ∀ p ∈ Fixed.S b, p*K^7 ≤ P := by
  classical
  intro p hp
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  have hk : (4 : ℝ) ≤ K := by exact_mod_cast g.cutoff
  let S := (univ : Finset ι).erase i
  have hc : 2 ≤ S.card := by
    rw [show S = univ.erase i from rfl, card_erase_of_mem (mem_univ i), card_univ]
    have := g.count
    omega
  have hs : (K : ℝ)^8 ≤ ∏ j ∈ S, (b j).x := by
    calc
      _ = ((K : ℝ)^4)^2 := by rw [← pow_mul]
      _ ≤ ((K : ℝ)^4)^S.card := pow_le_pow_right₀ (one_le_pow₀ (by linarith)) hc
      _ = ∏ _j ∈ S, (K : ℝ)^4 := by rw [prod_const]
      _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => g.wide j)
  have hh : 2 * ((p : ℝ)*K^7) ≤ Fixed.X b := by
    calc
      _ = (2*p : ℝ)*K^7 := (mul_assoc _ _ _).symm
      _ ≤ ((b i).x * K) * (K : ℝ)^7 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith only [(b i).hi p hi, mul_le_mul_of_nonneg_left hk (b i).x_pos.le]
      _ = (b i).x * (K : ℝ)^8 := by ring
      _ ≤ (b i).x * ∏ j ∈ S, (b j).x :=
        mul_le_mul_of_nonneg_left hs (b i).x_pos.le
      _ = Fixed.X b := mul_prod_erase _ (fun j => (b j).x) (mem_univ i)
  exact_mod_cast (by linarith only [hh,g.hi] : (p : ℝ)*K^7 ≤ P)

theorem upper : ∀ p ∈ Fixed.S b, p < P := by
  intro p hp
  have hk := g.cutoff
  have h : 1 < K^7 := one_lt_pow₀ (by omega) (by decide)
  exact (lt_mul_of_one_lt_right (Fixed.prime b hp).pos h).trans_le (g.record p hp)

theorem d_lower (c : Fixed.Choice b) : P ≤ Fixed.d b c := by
  exact_mod_cast g.lo.trans (Fixed.X_le b c)

theorem d_upper (c : Fixed.Choice b) (hc : (Fixed.d b c : ℝ) ≤ 3/2 * Fixed.X b) :
    Fixed.d b c ≤ 3*P := by
  exact_mod_cast (by linarith only [hc,g.hi] : (Fixed.d b c : ℝ) ≤ 3*P)

end SeparatedBand

end ArrayChowla.Bins
end
end
