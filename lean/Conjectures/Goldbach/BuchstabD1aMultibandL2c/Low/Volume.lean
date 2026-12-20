import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.Integral

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, BuchstabD1a1717GrhThreshold and
BuchstabD1aMultibandL1 at aad9fe7. Changed sieve threshold, bands, grid and reward.
-/
section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/Slice.lean.
Using four marked bands and a fifth unmarked band.
-/

/-! Unweighted volume in a product interval. -/
open Finset
open scoped Classical
noncomputable section
namespace LC07
variable {d r : ℕ}

def window (g : Fin r → ℕ) (N : ℕ) (a b : ℝ) (n : ℕ) :=
  (pool g N).filter fun q => (N:ℝ)^(1-Grid.step n) ≤ (val q:ℝ) ∧
    a*N ≤ (val q:ℝ) ∧ (val q:ℝ) ≤ b*N

namespace Grid

def inside (N n : ℕ) (i : Fin d → ℕ) :=
  Fintype.piFinset fun j => primes N (left n i j) (right n i j)

def fibre (N n : ℕ) (i : Fin d → ℕ) (a b : ℝ) (q : Fin d → ℕ) :=
  (range (2*N+1)).filter fun p : ℕ => p.Prime ∧ (N:ℝ)^(remLo n i) ≤ (p:ℝ) ∧
    a*N ≤ (val q:ℝ)*p ∧ (val q:ℝ)*p ≤ b*N

def piece (N n : ℕ) (i : Fin d → ℕ) (a b : ℝ) :=
  ∑ q ∈ inside N n i, (fibre N n i a b q).card

end Grid
end LC07
end

end

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/FibrePNT.lean.
Using four marked bands and a fifth unmarked band.
-/

/-! Uniform bounds for the last prime in a multiplicative interval.
The lower endpoint is included by slightly enlarging the interval.
The lower power bound gives a common threshold for all nonempty fibres. -/

namespace LC07.Grid
open Chebyshev Filter Finset
open scoped Topology

private lemma theta_scale {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun x : ℝ => theta (c*x) / x) atTop (𝓝 c) := by
  rcases hc.eq_or_lt with h | h
  · subst c
    simp only [zero_mul, theta_zero, zero_div]
    exact tendsto_const_nhds
  have ht := (tendsto_theta_div_atTop.comp (tendsto_id.const_mul_atTop h)).const_mul c
  rw [mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change c * (theta (c*x) / (c*x)) = theta (c*x) / x
  field_simp

private lemma interval_upper {a b e : ℝ} (ha : 0 ≤ a) (hab : a < b) (he : 0 < e) :
    ∀ᶠ X : ℝ in atTop, ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ a*X ≤ p ∧ (p:ℝ) ≤ b*X) →
      (∑ p ∈ S, Real.log p) ≤ (b-a+e)*X := by
  let l := max 0 (a-e/2)
  have hl : 0 ≤ l := le_max_left _ _
  have hla : l ≤ a := max_le ha (by linarith)
  have he' : b-l < b-a+e := by linarith [show a-e/2 ≤ l from le_max_right _ _]
  have ht := (theta_scale (ha.trans hab.le)).sub (theta_scale hl)
  filter_upwards [ht.eventually_le_const he', eventually_gt_atTop (0:ℝ)] with X htX hX S hS
  rw [← sub_div, div_le_iff₀ hX] at htX
  apply le_trans _ htX
  have hs : Nat.primesLE ⌊l*X⌋₊ ⊆ Nat.primesLE ⌊b*X⌋₊ :=
    Nat.primesLE_mono (Nat.floor_mono (mul_le_mul_of_nonneg_right (hla.trans hab.le) hX.le))
  rw [theta_eq_sum_primesLE,theta_eq_sum_primesLE,← sum_sdiff_eq_sub hs]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => Real.log_natCast_nonneg p)
  intro p hp
  obtain ⟨hp',hlo,hhi⟩ := hS p hp
  refine Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hhi,hp'⟩, ?_⟩
  have hlt : l*X < (p:ℝ) := by
    rw [show l = max 0 (a-e/2) from rfl, max_mul_of_nonneg _ _ hX.le, zero_mul]
    exact max_lt (by exact_mod_cast hp'.pos)
      ((mul_lt_mul_of_pos_right (by linarith : a-e/2 < a) hX).trans_le hlo)
  intro h
  exact hlt.not_ge ((Nat.le_floor_iff (mul_nonneg hl hX.le)).mp (Nat.mem_primesLE.mp h).1)

theorem fibre_upper {d n : ℕ} {i : Fin d → ℕ} (hi : 0.06 ≤ remLo n i)
    {a b e : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ q : Fin d → ℕ, 0 < val q →
      ((fibre N n i a b q).card : ℝ) * Real.log N ≤
        (b-a+e) * N * (1 / remLo n i) * (1 / (val q : ℝ)) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (interval_upper ha hab he)
  have hr : 0 < remLo n i := by linarith
  have ht := ((tendsto_rpow_atTop hr).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_div_const (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht.eventually_ge_atTop T, eventually_gt_atTop 0] with N hT' hN q hq
  have hq' : (0:ℝ) < val q := by exact_mod_cast hq
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hbe : 0 < b-a+e := by linarith
  rcases (fibre N n i a b q).eq_empty_or_nonempty with hz | ⟨p,hp⟩
  · rw [hz,card_empty,Nat.cast_zero,zero_mul]
    positivity
  let X := (N:ℝ) / val q
  have hX : 0 < X := div_pos hN' hq'
  have hbound (r : ℕ) (h : r ∈ fibre N n i a b q) :
      r.Prime ∧ a*X ≤ r ∧ (r:ℝ) ≤ b*X := by
    obtain ⟨_,hp',_,h₁,h₂⟩ := mem_filter.mp h
    dsimp only [X]
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hq', le_div_iff₀ hq', mul_comm (r:ℝ)]
    exact ⟨hp',h₁,h₂⟩
  have hlow : T ≤ X := by
    change T ≤ (N:ℝ) ^ remLo n i / 2 at hT'
    apply hT'.trans
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm]
    exact (mem_filter.mp hp).2.2.1.trans
      ((hbound p hp).2.2.trans (mul_le_mul_of_nonneg_right hb hX.le))
  have hsum := hT X hlow _ hbound
  have hlogs : (∑ _p ∈ fibre N n i a b q, remLo n i * Real.log N) ≤ (b-a+e)*X := by
    refine le_trans (sum_le_sum ?_) hsum
    intro r h
    rw [← Real.log_rpow hN']
    exact Real.log_le_log (by positivity) (mem_filter.mp h).2.2.1
  rw [sum_const,nsmul_eq_mul] at hlogs
  apply le_of_mul_le_mul_right _ hr
  calc
    _ = ((fibre N n i a b q).card : ℝ) * (remLo n i * Real.log N) := by ring
    _ ≤ (b-a+e)*X := hlogs
    _ = _ := by unfold X; field_simp

end LC07.Grid

end

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/Volume.lean.
Using four marked bands and a fifth unmarked band.
-/

/-! Convergence of the upper sums by removing the finitely many boundary
hyperplanes and applying dominated convergence on the unit cube. -/

open Finset MeasureTheory Filter
open scoped Classical Topology

noncomputable section
namespace LC07.Grid

variable {d : ℕ} {g : Fin (d+1) → ℕ} {t : Fin d → ℝ}

private theorem step_zero : Tendsto step atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat

private theorem width_eq (n : ℕ) (i : Fin d → ℕ) (j : Fin d) :
    right n i j = left n i j + step n := by
  exact add_div _ _ _

private theorem left_limit (ht : InCube t) :
    Tendsto (fun n => left n (boxIndex n t)) atTop (𝓝 t) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have h : Tendsto (fun n => t j - step n) atTop (𝓝 (t j)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=t j)).sub step_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hr : t j < right n (boxIndex n t) j :=
      (Set.mem_univ_pi.mp (mem_boxIndex_rect hn ht) j).2
    rw [width_eq] at hr
    exact sub_le_iff_le_add.mpr hr.le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (Set.mem_univ_pi.mp (mem_boxIndex_rect hn ht) j).1

private theorem right_limit (ht : InCube t) :
    Tendsto (fun n => right n (boxIndex n t)) atTop (𝓝 t) := by
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [width_eq]
  simpa only [add_zero] using (tendsto_pi_nhds.mp (left_limit ht) j).add step_zero

private theorem remLo_limit (ht : InCube t) :
    Tendsto (fun n => remLo n (boxIndex n t)) atTop (𝓝 (lastExp t)) := by
  simpa only [sub_zero, remLo, Function.comp_def] using
    (continuous_lastExp.continuousAt.tendsto.comp (right_limit ht)).sub step_zero

private theorem remHi_limit (ht : InCube t) :
    Tendsto (fun n => remHi n (boxIndex n t)) atTop (𝓝 (lastExp t)) := by
  simpa only [add_zero, remHi, Function.comp_def] using
    (continuous_lastExp.continuousAt.tendsto.comp (left_limit ht)).add step_zero

private theorem band_eventually {a b x : ℝ} (ha : 0.07 ≤ a) (hxa : x ≠ a) (hxb : x ≠ b)
    {l r : ℕ → ℝ} (hl : Tendsto l atTop (𝓝 x)) (hr : Tendsto r atTop (𝓝 x)) :
    ∀ᶠ n in atTop, (0.06 ≤ l n ∧ a ≤ r n ∧ l n ≤ b ↔ x ∈ Set.Ico a b) := by
  rcases lt_or_gt_of_ne hxa with h|h
  · filter_upwards [hr.eventually (eventually_lt_nhds h)] with n hn
    exact iff_of_false (fun h' => hn.not_ge h'.2.1) (fun h' => h.not_ge h'.1)
  rcases lt_or_gt_of_ne hxb with h'|h'
  · have hx : 0.06 < x := by linarith
    filter_upwards [hl.eventually (eventually_gt_nhds hx),
      hr.eventually (eventually_gt_nhds h), hl.eventually (eventually_lt_nhds h')]
      with n h1 h2 h3
    exact iff_of_true ⟨h1.le, h2.le, h3.le⟩ ⟨h.le, h'⟩
  · filter_upwards [hl.eventually (eventually_gt_nhds h')] with n hn
    exact iff_of_false (fun hx => hn.not_ge hx.2.2) (fun hx => h'.asymm hx.2)

private theorem keep_eventually (hg : ∀ i, g i ≤ 4) (ht : InCube t)
    (hl : ∀ j : Fin d, t j ≠ edge (g j.castSucc))
    (hr : ∀ j : Fin d, t j ≠ edge (g j.castSucc + 1))
    (hl' : lastExp t ≠ edge (g (Fin.last d))) (hr' : lastExp t ≠ edge (g (Fin.last d)+1)) :
    ∀ᶠ n in atTop, keep g n (boxIndex n t) ↔ t ∈ region g := by
  have hj : ∀ᶠ n in atTop, ∀ j : Fin d,
      (0.06 ≤ left n (boxIndex n t) j ∧ edge (g j.castSucc) ≤ right n (boxIndex n t) j ∧
      left n (boxIndex n t) j ≤ edge (g j.castSucc + 1)) ↔ t j ∈ band (g j.castSucc) := by
    apply eventually_all.mpr
    intro j
    exact band_eventually (l := fun n => left n (boxIndex n t) j)
      (r := fun n => right n (boxIndex n t) j) (edge_bounds (hg j.castSucc)).1 (hl j) (hr j)
      (tendsto_pi_nhds.mp (left_limit ht) j) (tendsto_pi_nhds.mp (right_limit ht) j)
  have hx := band_eventually (edge_bounds (hg (Fin.last d))).1 hl' hr'
    (remLo_limit ht) (remHi_limit ht)
  filter_upwards [hj,hx] with n hn hn'
  exact and_congr (forall_congr' hn) hn'

private theorem cube_of_region (hg : ∀ i, g i ≤ 4) (h : t ∈ region g) : InCube t :=
  fun j => ⟨(by norm_num : (0:ℝ) ≤ 0.07).trans (region_coord_bounds hg h j).1,
    (region_coord_bounds hg h j).2⟩

private theorem value_limit (hg : ∀ i, g i ≤ 4) (h : t ∈ region g) :
    Tendsto (fun n => value n (boxIndex n t)) atTop (𝓝 (density t)) := by
  have ht := cube_of_region hg h
  have hp (i : Fin d) : t i ≠ 0 :=
    ((by norm_num : (0:ℝ) < 0.07).trans_le (region_coord_bounds hg h i).1).ne'
  have hf : lastExp t ≠ 0 :=
    ((by norm_num : (0:ℝ) < 0.07).trans_le (band_bounds (hg (Fin.last d)) h.2).1).ne'
  have hprod := tendsto_finsetProd (f := fun i n => 1 / left n (boxIndex n t) i)
    (a := fun i => 1 / t i) univ fun i _ =>
      tendsto_const_nhds.div (tendsto_pi_nhds.mp (left_limit ht) i) (hp i)
  exact hprod.mul (tendsto_const_nhds.div (remLo_limit ht) hf)

theorem approx_tendsto_ae (hd : 0 < d) (hg : ∀ i, g i ≤ 4) :
    ∀ᵐ t : Fin d → ℝ, Tendsto (fun n => approx g n t) atTop
      (𝓝 ((region g).indicator density t)) := by
  have hl : ∀ᵐ t : Fin d → ℝ, ∀ j : Fin d, t j ≠ edge (g j.castSucc) :=
    ae_all_iff.mpr fun j => ae_ne_coord j _
  have hr : ∀ᵐ t : Fin d → ℝ, ∀ j : Fin d, t j ≠ edge (g j.castSucc + 1) :=
    ae_all_iff.mpr fun j => ae_ne_coord j _
  filter_upwards [hl,hr,ae_ne_lastExp hd (edge (g (Fin.last d))),
    ae_ne_lastExp hd (edge (g (Fin.last d)+1))] with t hl hr hl' hr'
  by_cases ht : InCube t
  · have hk := keep_eventually hg ht hl hr hl' hr'
    by_cases h : t ∈ region g
    · rw [Set.indicator_of_mem h]
      refine (value_limit hg h).congr' ?_
      filter_upwards [eventually_gt_atTop 0,hk] with n hn hn'
      rw [approx_eval g hn, ite_eq_left ⟨ht, hn'.mpr h⟩]
    · rw [Set.indicator_of_notMem h]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0,hk] with n hn hn'
      rw [approx_eval g hn, ite_eq_right (fun hx => h (hn'.mp hx.2))]
  · rw [Set.indicator_of_notMem (mt (cube_of_region hg) ht)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [approx_eval g hn, ite_eq_right (fun hx => ht hx.1)]

theorem total_tendsto {d : ℕ} (hd : 2 ≤ d) {g : Fin (d+1) → ℕ} (hg : ∀ i, g i ≤ 4) :
    Tendsto (total g) atTop (𝓝 (mass g)) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := approx g) (f := (region g).indicator density) (μ := volume) (l := atTop)
    (envelope d)
    ((eventually_gt_atTop 0).mono fun n hn => (integrable_approx g hn).aestronglyMeasurable)
    ((eventually_gt_atTop 0).mono fun n hn => Eventually.of_forall (approx_bound g hn))
    (integrable_envelope d) (approx_tendsto_ae (by omega) hg)
  rw [integral_indicator (measurableSet_region g)] at h
  exact h.congr' ((eventually_gt_atTop 0).mono fun n hn => integral_approx g hn)

end LC07.Grid
end

end

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/SliceCover.lean.
Using four marked bands and a fifth unmarked band.
-/

/-! Assign a labelled tuple to its first coordinates' grid cell, keeping the
last prime as a separate summation variable. -/

open Finset Filter
open scoped Classical
noncomputable section
namespace LC07.Grid

variable {d n N : ℕ} {g : Fin (d+1) → ℕ} {a b : ℝ}

private def locate (n : ℕ) (x : Fin (d+1) → ℝ) (j : Fin d) : ℕ :=
  ⌊x j.castSucc * n⌋₊

private theorem locate_bounds {x : Fin (d+1) → ℝ} (hg : ∀ i, g i ≤ 4)
    (hn : 100 * (d + 2) ≤ n) (hx : ∀ j, x j ∈ band (g j))
    (hs : 1 - step n ≤ ∑ j, x j) (ht : ∑ j, x j ≤ 1 + step n) :
    locate n x ∈ active g n ∧
    (∀ j : Fin d, x j.castSucc ∈ Set.Ico (left n (locate n x) j) (right n (locate n x) j)) ∧
    remLo n (locate n x) ≤ x (Fin.last d) := by
  let i := locate n x
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hstep : ((d:ℝ)+2)*step n ≤ 0.01 := by
    have hn' : 100*((d:ℝ)+2) ≤ n := by exact_mod_cast hn
    rw [step, ← mul_div_assoc, div_le_iff₀ hn₀]
    linarith
  have hsmall : step n ≤ 0.01 := by
    have hnn : 0 ≤ step n := by unfold step; positivity
    have hd : 0 ≤ (d:ℝ) * step n := by positivity
    linarith
  have hx₀ (j) : 0.07 ≤ x j := (edge_bounds (hg j)).1.trans (hx j).1
  have hx₁ (j) : x j < 1 := (hx j).2.trans_le (edge_bounds (hg j)).2.2
  have hpos (j) : 0 ≤ x j*n := mul_nonneg (by linarith [hx₀ j]) hn₀.le
  have hi : i ∈ cells d n := by
    refine Fintype.mem_piFinset.mpr fun j => mem_range.mpr ?_
    apply (Nat.floor_lt (hpos j.castSucc)).mpr
    simpa using mul_lt_mul_of_pos_right (hx₁ j.castSucc) hn₀
  have hbox (j : Fin d) : x j.castSucc ∈ Set.Ico (left n i j) (right n i j) :=
    ⟨(div_le_iff₀ hn₀).mpr (Nat.floor_le (hpos j.castSucc)),
      (lt_div_iff₀ hn₀).mpr (Nat.lt_floor_add_one _)⟩
  have hr (j : Fin d) : right n i j = left n i j + step n := by
    rw [right, left, step, add_div]
  have hL : ∑ j, left n i j ≤ ∑ j : Fin d, x j.castSucc :=
    sum_le_sum fun j _ => (hbox j).1
  have hR : ∑ j : Fin d, x j.castSucc ≤ ∑ j, right n i j :=
    sum_le_sum fun j _ => (hbox j).2.le
  have hshift : ∑ j, right n i j ≤ (∑ j : Fin d, x j.castSucc) + d * step n := by
    simp only [hr, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact add_le_add_left hL _
  rw [Fin.sum_univ_castSucc] at hs ht
  have hlo : remLo n i ≤ x (Fin.last d) := by
    unfold remLo lastExp
    linarith only [hs,hR]
  have hhi : x (Fin.last d) ≤ remHi n i := by
    unfold remHi lastExp
    linarith only [ht,hL]
  have hmin : 0.06 ≤ remLo n i := by
    unfold remLo lastExp
    linarith only [hshift,ht,hstep,hx₀ (Fin.last d)]
  refine ⟨mem_filter.mpr ⟨hi, ?_⟩,hbox,hlo⟩
  refine ⟨fun j => ?_, hmin, (hx _).1.trans hhi, hlo.trans (hx _).2.le⟩
  have h := hbox j
  exact ⟨by linarith only [hr j, h.2, hx₀ j.castSucc, hsmall],
    (hx _).1.trans h.2.le, h.1.trans (hx _).2.le⟩

private def coords (N : ℕ) (q : Fin (d+1) → ℕ) (j : Fin (d+1)) : ℝ :=
  Real.logb N (q j)

private theorem window_cell (hg : ∀ i, g i ≤ 4)
    (hn : 100 * (d + 2) ≤ n) (hN : (1:ℝ) < N) (hbig : 2 ≤ (N:ℝ)^step n)
    (hb : b ≤ 2) {q : Fin (d+1) → ℕ} (hq : q ∈ window g N a b n) :
    let i := locate n (coords N q)
    let u := fun j : Fin d => q j.castSucc
    i ∈ active g n ∧ u ∈ inside N n i ∧ q (Fin.last d) ∈ fibre N n i a b u := by
  obtain ⟨hp,hl,ha,hb'⟩ := mem_filter.mp hq
  have hq' (j) := mem_filter.mp (Fintype.mem_piFinset.mp hp j)
  have hpos (j) : 0 < (q j:ℝ) := by exact_mod_cast (hq' j).2.1.pos
  have hv : 0 < (val q:ℝ) := by
    unfold val
    rw [Nat.cast_prod]
    exact Finset.prod_pos fun j _ => hpos j
  have hlog : Real.logb N (val q) = ∑ j, coords N q j := by
    rw [val, Nat.cast_prod]
    exact Real.logb_prod _ _ fun j _ => (hpos j).ne'
  have hleft := (Real.le_logb_iff_rpow_le hN hv).mpr hl
  have hright : Real.logb N (val q) ≤ 1 + step n := by
    rw [Real.logb_le_iff_le_rpow hN hv, Real.rpow_add (by positivity), Real.rpow_one, mul_comm]
    exact hb'.trans (mul_le_mul_of_nonneg_right (hb.trans hbig) (by positivity))
  rw [hlog] at hleft hright
  have hx (j) : coords N q j ∈ band (g j) :=
    ⟨(Real.le_logb_iff_rpow_le hN (hpos j)).mpr (hq' j).2.2.2.1,
      (Real.logb_lt_iff_lt_rpow hN (hpos j)).mpr (hq' j).2.2.2.2⟩
  obtain ⟨hi,hbox,hlo⟩ := locate_bounds hg hn hx hleft hright
  intro i u
  refine ⟨hi,Fintype.mem_piFinset.mpr fun j => ?_,?_⟩
  · obtain ⟨hr,hpr,hnd,_⟩ := hq' j.castSucc
    exact mem_filter.mpr ⟨hr,hpr,hnd,
      (Real.le_logb_iff_rpow_le hN (hpos _)).mp (hbox j).1,
      (Real.logb_lt_iff_lt_rpow hN (hpos _)).mp (hbox j).2⟩
  · have he : (val q:ℝ) = (val u:ℝ) * q (Fin.last d) := by
      rw [val, Fin.prod_univ_castSucc, Nat.cast_mul]
      rfl
    rw [he] at ha hb'
    obtain ⟨hr,hpr,_⟩ := hq' (Fin.last d)
    exact mem_filter.mpr ⟨hr,hpr,(Real.le_logb_iff_rpow_le hN (hpos _)).mp hlo,ha,hb'⟩

private theorem count_window (hg : ∀ i, g i ≤ 4)
    (hn : 100 * (d + 2) ≤ n) (hN : (1:ℝ) < N) (hbig : 2 ≤ (N:ℝ)^step n) (hb : b ≤ 2) :
    (window g N a b n).card ≤ ∑ i ∈ active g n, piece N n i a b := by
  let store : Finset (Σ _i : Fin d → ℕ, Σ _q : Fin d → ℕ, ℕ) :=
    (active g n).sigma fun i => (inside N n i).sigma (fibre N n i a b)
  let code : (Fin (d+1) → ℕ) → (Σ _i : Fin d → ℕ, Σ _q : Fin d → ℕ, ℕ) :=
    fun q => ⟨locate n (coords N q),fun j => q j.castSucc,q (Fin.last d)⟩
  have he : store.card = ∑ i ∈ active g n, piece N n i a b := by
    simp only [store,card_sigma,piece]
  rw [← he]
  apply card_le_card_of_injOn code
  · intro q hq
    obtain ⟨hi,hu,hf⟩ := window_cell hg hn hN hbig hb hq
    exact mem_sigma.mpr ⟨hi,mem_sigma.mpr ⟨hu,hf⟩⟩
  · intro q _ q' _ h
    have ht := congrArg (fun z => z.2.2) h
    have hs := congrArg (fun z => z.2.1) h
    funext j
    exact Fin.lastCases (motive := fun k => q k = q' k) ht (fun k => congrFun hs k) j

theorem window_cover (hg : ∀ i, g i ≤ 4) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ a b : ℝ, b ≤ 2 →
      (window g N a b n).card ≤ ∑ i ∈ active g n, piece N n i a b := by
  filter_upwards [eventually_ge_atTop (100 * (d + 2))] with n hn
  have hpos : 0 < step n := by
    have : 0 < n := by omega
    unfold step
    positivity
  have hbig := ((tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [eventually_gt_atTop 1,hbig] with N hN h2 a b hb
  exact count_window hg hn (by exact_mod_cast hN) h2 hb

end LC07.Grid
end

end

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/Multiplicity.lean.
Using four marked bands and a fifth unmarked band.
-/

/-! Orders of a fixed multiset of prime factors, allowing repeated primes. -/

open Finset
namespace LC07

theorem card_ordered_le {ι : Type} [Fintype ι] (S : Finset (ι → ℕ)) (n : ℕ)
    (h : ∀ q ∈ S, (∀ j, (q j).Prime) ∧ ∏ j, q j = n) :
    S.card ≤ (Fintype.card ι).factorial := by
  let e := (Fintype.equivFin ι).symm
  let order (q : ι → ℕ) := List.ofFn (q ∘ e)
  have hp (q) (hq : q ∈ S) : (order q).Perm n.primeFactorsList := by
    obtain ⟨hpr,hprod⟩ := h q hq
    apply Nat.primeFactorsList_unique
    · exact (Fin.prod_ofFn (q ∘ e)).trans ((e.prod_comp q).trans hprod)
    · intro p hmem
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hmem
      exact hpr (e i)
  rcases S.eq_empty_or_nonempty with rfl | ⟨u,hu⟩
  · exact Nat.zero_le _
  calc
    S.card ≤ n.primeFactorsList.permutations.toFinset.card := by
      refine card_le_card_of_injOn order (fun q hq =>
        List.mem_toFinset.mpr (List.mem_permutations.mpr (hp q hq))) ?_
      intro q _ r _ he
      exact e.surjective.injective_comp_right (List.ofFn_injective he)
    _ ≤ n.primeFactorsList.permutations.length := List.toFinset_card_le _
    _ = (Fintype.card ι).factorial := by
      rw [List.length_permutations, ← (hp u hu).length_eq]
      exact congrArg Nat.factorial List.length_ofFn

theorem multiplicity {r : ℕ} (T : Finset (Fin r → ℕ))
    (hp : ∀ q ∈ T, ∀ j, (q j).Prime) (n : ℕ) :
    (T.filter fun q => val q = n).card ≤ Nat.factorial r := by
  simpa only [Fintype.card_fin] using
    card_ordered_le (T.filter fun q => val q = n) n (fun q hq =>
      ⟨hp q (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩)

theorem count_by_val {r : ℕ} (T : Finset (Fin r → ℕ))
    (hp : ∀ q ∈ T, ∀ j, (q j).Prime) (U : Finset ℕ) (h : ∀ q ∈ T, val q ∈ U) :
    T.card ≤ U.card * Nat.factorial r := by
  rw [mul_comm]
  exact card_le_mul_card_image_of_maps_to h _ fun n _ => multiplicity T hp n

end LC07

end
