import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Bricks
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.Volume
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccResult
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, BuchstabD1a1717GrhThreshold and
BuchstabD1aMultibandL1 at aad9fe7. Changed sieve threshold, bands, grid and reward.
-/
section

namespace LC07
open Filter Finset
theorem harmonic_upper {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, (∑ p ∈ primes N a b, 1 / (p:ℝ)) ≤ (b-a) / a + e :=
  OC.harmonic_upper ha hab hb he
end LC07

end

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/Piece.lean.
Using four marked bands and a fifth unmarked band.
-/

/-! A common positive tolerance in all fixed cells is obtained by continuity
of a finite sum of products. The first coordinates separate exactly because
their reciprocal weights are multiplicative on tuples. -/

open Finset Filter
open scoped Topology Classical
noncomputable section
namespace LC07.Grid

variable {d n : ℕ} {g : Fin (d+1) → ℕ} {i : Fin d → ℕ} {a b e : ℝ}

private lemma positive_val {N : ℕ} {q : Fin d → ℕ} (hq : q ∈ inside N n i) :
    0 < val q := by
  exact prod_pos fun j _ => (mem_filter.mp (Fintype.mem_piFinset.mp hq j)).2.1.pos

private lemma factor_recip (N n : ℕ) (i : Fin d → ℕ) :
    (∑ q ∈ inside N n i, 1 / (val q : ℝ)) =
    ∏ j, ∑ p ∈ primes N (left n i j) (right n i j), 1 / (p:ℝ) := by
  rw [prod_univ_sum]
  simp only [inside,val,Nat.cast_prod,one_div,prod_inv_distrib]

private def inflated (n : ℕ) (i : Fin d → ℕ) (δ : ℝ) : ℝ :=
  ∏ j, ((right n i j - left n i j) / left n i j + δ)

private lemma inside_recip (hn : 0 < n) (hi : i ∈ active g n) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, (∑ q ∈ inside N n i, 1 / (val q : ℝ)) ≤ inflated n i e := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨hic,hik⟩ := mem_filter.mp hi
  have h : ∀ᶠ N : ℕ in atTop, ∀ j : Fin d,
      (∑ p ∈ primes N (left n i j) (right n i j), 1/(p:ℝ)) ≤
        (right n i j - left n i j) / left n i j + e := by
    refine eventually_all.mpr fun j => harmonic_upper ?_ ?_ ?_ he
    · exact lt_of_lt_of_le (by norm_num) (hik.1 j).1
    · exact div_lt_div_of_pos_right (lt_add_one _) hn'
    · have hj : i j < n := mem_range.mp (Fintype.mem_piFinset.mp hic j)
      exact (div_le_one hn').mpr (by exact_mod_cast hj)
  filter_upwards [h] with N hN
  rw [factor_recip]
  exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity) (fun j _ => hN j)

private lemma choose_error (g : Fin (d+1) → ℕ) (n : ℕ) (a b : ℝ) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧
      (∑ i ∈ active g n, (b-a+δ) * (inflated n i δ * (1 / remLo n i))) ≤
        (b-a)*total g n + e := by
  let f (δ : ℝ) := ∑ i ∈ active g n, (b-a+δ) * (inflated n i δ * (1 / remLo n i))
  have hf : Continuous f := by unfold f inflated; fun_prop
  have h0 : f 0 = (b-a)*total g n := by simp [f,inflated,total,fee,mul_sum]
  have ht : Tendsto f (𝓝[>] 0) (𝓝 ((b-a)*total g n)) := by
    rw [← h0]
    exact hf.continuousWithinAt
  exact ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (ht.eventually_le_const (lt_add_of_pos_right _ he))).exists

private lemma piece_bound (hn : 0 < n) (hi : i ∈ active g n) (hab : a < b) (he : 0 < e)
    (hf : ∀ᶠ N : ℕ in atTop, ∀ q : Fin d → ℕ, 0 < val q →
      ((fibre N n i a b q).card : ℝ) * Real.log N ≤
        (b-a+e) * N * (1 / remLo n i) * (1 / (val q : ℝ))) :
    ∀ᶠ N : ℕ in atTop, (piece N n i a b : ℝ) * Real.log N ≤
      (b-a+e) * (inflated n i e * (1 / remLo n i)) * N := by
  have hr : 0 < remLo n i := lt_of_lt_of_le (by norm_num) (mem_filter.mp hi).2.2.1
  have hba := sub_pos.mpr hab
  filter_upwards [hf,inside_recip hn hi he] with N hN hq
  rw [piece,Nat.cast_sum,sum_mul]
  refine (sum_le_sum (fun q h => hN q (positive_val h))).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hq (by positivity :
    0 ≤ (b-a+e) * N * (1 / remLo n i))).trans_eq (by ring)

/-- A uniform estimate for the last prime coordinate suffices for the entire grid. -/
private theorem sum_bound_of_fibres (g : Fin (d+1) → ℕ) (hn : 0 < n)
    (hab : a < b) (he : 0 < e)
    (hf : ∀ (i : Fin d → ℕ), 0.06 ≤ remLo n i → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ N : ℕ in atTop, ∀ q : Fin d → ℕ, 0 < val q →
        ((fibre N n i a b q).card : ℝ) * Real.log N ≤
          (b-a+δ) * N * (1 / remLo n i) * (1 / (val q : ℝ))) :
    ∀ᶠ N : ℕ in atTop, ((∑ i ∈ active g n, piece N n i a b : ℕ) : ℝ) * Real.log N ≤
      ((b-a)*total g n+e)*N := by
  obtain ⟨δ,hδ,hcost⟩ := choose_error g n a b he
  have h : ∀ᶠ N : ℕ in atTop, ∀ i ∈ active g n, (piece N n i a b : ℝ) * Real.log N ≤
      (b-a+δ) * (inflated n i δ * (1 / remLo n i)) * N :=
    (eventually_all_finset _).mpr fun i hi =>
      piece_bound hn hi hab hδ (hf i (mem_filter.mp hi).2.2.1 δ hδ)
  filter_upwards [h] with N hN
  rw [Nat.cast_sum,sum_mul]
  refine (sum_le_sum hN).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg _)

/-- Upper bound for the count over all active cells of a fixed grid. -/
theorem sum_bound {d n : ℕ} (g : Fin (d+1) → ℕ) (hn : 0 < n)
    {a b e : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ((∑ i ∈ active g n, piece N n i a b : ℕ) : ℝ) * Real.log N ≤
      ((b-a)*total g n+e)*N :=
  sum_bound_of_fibres g hn hab he fun _ hi _ hδ => fibre_upper hi ha hab hb hδ

end LC07.Grid
end

end

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/Tile.lean.
Using four marked bands and a fifth unmarked band.
-/

/-! The fine geometric partition used before applying the upper bound sieve. -/
open Finset
open scoped Classical
noncomputable section
namespace LC07.Tile
variable {r : ℕ}

def index (p : ℕ) : ℕ := Nat.log 2 (p^1000000)
def indices (r k : ℕ) := Fintype.piFinset (fun _ : Fin r => range (k*1000000+1))
def row (j L t : ℕ) : Finset ℕ :=
  (primes L (edge j) (edge (j+1))).filter fun p => index p = t
def bottom (T : Finset ℕ) := if h : T.Nonempty then T.min' h - 1 else 0
def top (T : Finset ℕ) := if h : T.Nonempty then T.max' h else 0
def tile (g : Fin r → ℕ) (L : ℕ) (t : Fin r → ℕ) : EXBrick.Brick r :=
  ⟨fun i => bottom (row (g i) L (t i)), fun i => top (row (g i) L (t i))⟩

def retained (g : Fin r → ℕ) (L n : ℕ) :=
  (shell g L).filter fun q =>
    (L:ℝ)^(1-Grid.step n/2) ≤ (val q:ℝ) ∧ (L:ℝ)^(0.7:ℝ) ≤ (L-val q:ℕ)
def good (g : Fin r → ℕ) (k L n : ℕ) :=
  (indices r k).filter fun t => ∃ q ∈ retained g L n, q ∈ (tile g L t).points L
structure Fine (b : EXBrick.Brick r) (H : ℕ) : Prop where
  ge : ∀ j, (H:ℝ)^(0.0699:ℝ) ≤ b.lo j
  ord : ∀ j, b.lo j ≤ b.hi j
  ratio : ∀ j, (b.hi j:ℝ) ≤ 1.000002 * (b.lo j:ℝ)
  le : ∀ j, b.hi j ≤ H
def outer (g : Fin r → ℕ) (L n : ℕ) :=
  window g L 0 0.00002 n ∪ window g L 0.9989 1.0001 n

end LC07.Tile
end

end

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/TileBill.lean.
Using four marked bands and a fifth unmarked band.
-/

open Finset WangSieve
open scoped Classical
noncomputable section
namespace LC07.Tile
variable {r : ℕ}

def PerBrick (k L r : ℕ) : Prop :=
  ∀ b : EXBrick.Brick r, b.Valid70 (2^k) →
    ((b.candidates L).card:ℝ) ≤ (6.601 + (if b.Central (2^k) L then 0 else 2.399)) *
      EXBrick.brPrice L * ((b.points L).card:ℝ) + Wang2.Pack.save (2^k) 30

def charge (g : Fin r → ℕ) (L n : ℕ) :=
  EXBrick.brPrice L * (6.601 * ((window g L 0 1.0001 n).card:ℝ) +
    2.399 * ((outer g L n).card:ℝ))

end LC07.Tile
end

end

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/TileError.lean.
Using four marked bands and a fifth unmarked band.
-/

/-! A logarithmic saving absorbs the number of tiles. The scale comparison
uses Goldbach-Proofs, PortWangSieveSbbSameBandPairLowerPremise.Window
and the argument in CountPrice for the singular factor. -/

open Filter Finset BB.Blocks WangSieve
open Wang2.Pack (save)
namespace LC07.Tile

theorem site_clog : ∀ᶠ L : ℕ in atTop, Even L → Site (Nat.clog 2 L) L := by
  filter_upwards [eventually_ge_atTop 8] with L hL hev
  obtain ⟨hl,hu⟩ := FIGold.upper_clog_bounds (show 1 < L by omega)
  exact ⟨hev,hl,hu,hL⟩

private lemma indices_card {r k : ℕ} (hr : r ≤ 11)
    (ht : 3000000 ≤ Real.log ((2^k : ℕ):ℝ)) :
    ((indices r k).card : ℝ) ≤ Real.log ((2^k : ℕ):ℝ)^27 := by
  let X := Real.log ((2^k : ℕ):ℝ)
  have hX : 3000000 ≤ X := ht
  have hk : (k:ℝ) ≤ 2*X := by
    unfold X
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    linarith only [mul_le_mul_of_nonneg_left
      (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2) (Nat.cast_nonneg k)]
  have hbase : (↑(k*1000000+1:ℕ):ℝ) ≤ X^2 := by
    push_cast
    linarith only [hk,hX,mul_le_mul_of_nonneg_right hX (show 0 ≤ X by linarith)]
  rw [indices,Fintype.card_piFinset_const,card_range,Nat.cast_pow]
  exact (pow_le_pow_left₀ (by positivity) hbase r).trans
    ((pow_mul X 2 r).symm.le.trans (pow_le_pow_right₀ (by linarith : 1 ≤ X) (by omega)))

private lemma price_compare {k L : ℕ} (s : Site k L) :
    save (2^k) 2 ≤ 4 * H L := by
  have h : (1:ℝ) < L := by exact_mod_cast (show 1 < L by have := s.big; omega)
  have hlog := Real.log_pos h
  have hs := Real.log_le_log (zero_lt_one.trans h) (Nat.cast_le.mpr s.high)
  have hu : ((2^k:ℕ):ℝ) ≤ 2*L := by exact_mod_cast s.low
  have hl : ((2^k:ℕ):ℝ) ≤ 4*(sing L * L) := by
    linarith only [hu,mul_le_mul_of_nonneg_right (sing_half L) (Nat.cast_nonneg L)]
  rw [H, ← mul_div_assoc]
  exact div_le_div₀ ((Nat.cast_nonneg _).trans hl) hl (by positivity)
    (pow_le_pow_left₀ hlog.le hs 2)

theorem indices_error {r : ℕ} (hr : r ≤ 11) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L →
      ((indices r k).card:ℝ) * save (2^k) 30 ≤ ε * H L := by
  filter_upwards [logs.eventually_ge_atTop 3000000,logs.eventually_ge_atTop (4/ε)]
    with k ht he' L s
  have hp : 0 < Real.log ((2^k:ℕ):ℝ) := by linarith
  refine le_trans (mul_le_mul_of_nonneg_right (indices_card hr ht) (save_nonneg _ _)) ?_
  rw [show 30 = 3+27 from rfl,save_scale hp 3 27]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4)
  calc
    _ ≤ (Real.log ((2^k:ℕ):ℝ)*ε) * save (2^k) 3 :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp he') (save_nonneg _ _)
    _ = ε * save (2^k) 2 := by
      rw [mul_comm _ ε,mul_assoc,← save_scale hp 2 1,pow_one]
    _ ≤ ε * (4 * H L) := mul_le_mul_of_nonneg_left (price_compare s) he.le
    _ = _ := by ring

end LC07.Tile

end

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/TileFine.lean.
Using four marked bands and a fifth unmarked band.
-/

/-! A logarithmic row has small relative diameter. The reserve in the
lower prime exponent absorbs the subtraction at its left endpoint. -/

open Filter Finset
open scoped Classical
noncomputable section
namespace LC07.Tile

private theorem log_ratio {a b n : ℕ} (ha : 0 < a) (hn : 0 < n)
    (hscale : 2 ≤ 1 + (n:ℝ) * 0.000001)
    (he : Nat.log 2 (b^n) = Nat.log 2 (a^n)) :
    (b:ℝ) ≤ 1.000001 * (a:ℝ) := by
  have hh : b^n < 2 * a^n := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (b^n)
    rw [he, pow_succ'] at h
    exact h.trans_le (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (pow_ne_zero _ ha.ne')))
  have hb : (2:ℝ) ≤ 1.000001 ^ n := by
    rw [show (1.000001:ℝ) = 1 + 0.000001 by norm_num]
    exact hscale.trans (one_add_mul_le_pow (by norm_num) n)
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [mul_pow]
  exact (show (b:ℝ)^n < 2*(a:ℝ)^n by exact_mod_cast hh).le.trans
    (mul_le_mul_of_nonneg_right hb (by positivity))

private theorem row_bounds {H L j t : ℕ} (hH : H ≤ 2*L) (hL : 1 ≤ L)
    (hlarge : 2000000 ≤ (L:ℝ)^(0.0001:ℝ)) (hj : j ≤ 4)
    (hne : (row j L t).Nonempty) :
    (H:ℝ)^(0.0699:ℝ) ≤ bottom (row j L t) ∧
      bottom (row j L t) ≤ top (row j L t) ∧
      (top (row j L t):ℝ) ≤ 1.000002 * (bottom (row j L t):ℝ) ∧
      top (row j L t) ≤ L := by
  let S := row j L t
  let a := S.min' hne
  let b := S.max' hne
  have ha : a ∈ row j L t := min'_mem S hne
  have hb : b ∈ row j L t := max'_mem S hne
  obtain ⟨ha',hai⟩ := mem_filter.mp ha
  obtain ⟨hb',hbi⟩ := mem_filter.mp hb
  obtain ⟨hap,_,hal,_⟩ := (mem_filter.mp ha').2
  have hbu := (mem_filter.mp hb').2.2.2.2
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have h0 : (0:ℝ) < L := zero_lt_one.trans_le h1
  have hgap : 2000000 * (L:ℝ)^(0.0699:ℝ) ≤ (a:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hlarge (by positivity : 0 ≤ (L:ℝ)^(0.0699:ℝ))).trans ?_
    rw [← Real.rpow_add h0, show (0.0001:ℝ) + 0.0699 = 0.07 by norm_num]
    exact (Real.rpow_le_rpow_of_exponent_le h1 (edge_bounds hj).1).trans hal
  have hbase := Real.one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 0.0699)
  have hpow : (H:ℝ)^(0.0699:ℝ) ≤ 2 * (L:ℝ)^(0.0699:ℝ) := by
    refine (Real.rpow_le_rpow (by positivity) (show (H:ℝ) ≤ 2*L by exact_mod_cast hH)
      (by norm_num : (0:ℝ) ≤ 0.0699)).trans ?_
    rw [Real.mul_rpow (by norm_num) h0.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (0.0699:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hrat : (b:ℝ) ≤ 1.000001 * (a:ℝ) :=
    log_ratio hap.pos (by decide : 0 < 1000000) (by norm_num) (hbi.trans hai.symm)
  rw [bottom, top, dite_eq_left hne, dite_eq_left hne]
  change (H:ℝ)^(0.0699:ℝ) ≤ ((a-1:ℕ):ℝ) ∧ a-1 ≤ b ∧
    (b:ℝ) ≤ 1.000002 * ((a-1:ℕ):ℝ) ∧ b ≤ L
  rw [Nat.cast_sub hap.pos, Nat.cast_one]
  refine ⟨by linarith only [hbase,hgap,hpow], (Nat.sub_le _ _).trans (min'_le S _ hb),
    by linarith only [hbase,hgap,hrat], ?_⟩
  exact Nat.cast_le (α := ℝ) |>.mp (hbu.le.trans
    ((Real.rpow_le_rpow_of_exponent_le h1 (edge_bounds hj).2.2).trans_eq (Real.rpow_one _)))

theorem tile_fine : ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, BB.Blocks.Site k L →
    ∀ {r : ℕ} {g : Fin r → ℕ}, (∀ j, g j ≤ 4) → ∀ {t : Fin r → ℕ},
      ((tile g L t).points L).Nonempty → Fine (tile g L t) (2^k) := by
  have hlarge : ∀ᶠ L : ℕ in atTop, 2000000 ≤ (L:ℝ)^(0.0001:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.0001)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2000000
  filter_upwards [WangSieve.eventually_on_block hlarge] with k hk L hL r g hg t hne
  obtain ⟨q,hq⟩ := hne
  have hrow (i : Fin r) : (row (g i) L (t i)).Nonempty := by
    have hi : q i ∈ EXBrick.segment L (bottom (row (g i) L (t i))) (top (row (g i) L (t i))) :=
      Fintype.mem_piFinset.mp hq i
    by_contra h
    have hz := mem_Ioc.mp (mem_filter.mp hi).1
    rw [bottom, top, dite_eq_right h, dite_eq_right h] at hz
    exact hz.1.not_ge hz.2
  have hb (i : Fin r) := row_bounds hL.low (le_trans (by decide : 1 ≤ 8) hL.big)
    (hk L hL.low) (hg i) (hrow i)
  exact ⟨fun i => (hb i).1, fun i => (hb i).2.1, fun i => (hb i).2.2.1,
    fun i => (hb i).2.2.2.trans hL.high⟩

end LC07.Tile
end

end

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/TileRow.lean.
Using four marked bands and a fifth unmarked band.
-/

/-! The rows of a fine tile are contiguous among the primes coprime to the level. -/

open Finset
namespace LC07.Tile

theorem index_mono : Monotone index := by
  have hm (n : ℕ) : Monotone (fun p : ℕ => Nat.log 2 (p ^ n)) :=
    fun _ _ hp => Nat.log_mono_right (Nat.pow_le_pow_left hp n)
  exact hm 1000000

theorem mem_segment_row {j L t p : ℕ} :
    p ∈ EXBrick.segment L (bottom (row j L t)) (top (row j L t)) ↔ p ∈ row j L t := by
  by_cases hs : (row j L t).Nonempty
  · rw [bottom,top,dite_eq_left hs,dite_eq_left hs]
    constructor
    · intro hp
      obtain ⟨hm,hpr,hcp⟩ := mem_filter.mp hp
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
      have hmin : (row j L t).min' hs ≤ p := by omega
      obtain ⟨h₁,e₁⟩ := mem_filter.mp ((row j L t).min'_mem hs)
      obtain ⟨h₂,e₂⟩ := mem_filter.mp ((row j L t).max'_mem hs)
      have h₃ := (mem_filter.mp h₁).2.2.2.1
      obtain ⟨hr,_,_,_,h₄⟩ := mem_filter.mp h₂
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt hu
        (mem_range.mp hr)),hpr,hpr.coprime_iff_not_dvd.mp hcp.symm,
        h₃.trans (Nat.cast_le.mpr hmin),lt_of_le_of_lt (Nat.cast_le.mpr hu) h₄⟩,?_⟩
      exact le_antisymm ((index_mono hu).trans_eq e₂) (e₁.symm.trans_le (index_mono hmin))
    · intro hp
      have h₁ := (row j L t).min'_le _ hp
      obtain ⟨_,hpr,hnd,_,_⟩ := mem_filter.mp (mem_filter.mp hp).1
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,(row j L t).le_max' _ hp⟩,
        hpr,(hpr.coprime_iff_not_dvd.mpr hnd).symm⟩
      have := hpr.pos
      omega
  · rw [not_nonempty_iff_eq_empty.mp hs]
    simp [bottom,top,EXBrick.segment] <;> omega

theorem mem_tile {r : ℕ} {g : Fin r → ℕ} {L : ℕ} {t q : Fin r → ℕ} :
    q ∈ (tile g L t).points L ↔ q ∈ pool g L ∧ (fun j => index (q j)) = t := by
  simp only [EXBrick.Brick.points,EXBrick.Brick.side,tile,Fintype.mem_piFinset,mem_segment_row,pool]
  simp only [row,mem_filter,forall_and,funext_iff]

private theorem log_power_bound {p k : ℕ} (hp : p ≤ 2 ^ k) (n : ℕ) :
    Nat.log 2 (p ^ n) ≤ k * n := by
  apply (Nat.log_mono_right (Nat.pow_le_pow_left hp n)).trans_eq
  rw [← pow_mul,Nat.log_pow (by decide : 1 < 2)]

theorem cover {r k L : ℕ} {g : Fin r → ℕ} (hg : ∀ j, g j ≤ 4)
    (s : BB.Blocks.Site k L) {q : Fin r → ℕ} (hq : q ∈ pool g L) :
    (fun j => index (q j)) ∈ indices r k := by
  refine Fintype.mem_piFinset.mpr fun j => mem_range.mpr (Nat.lt_succ_of_le ?_)
  have hu := (mem_filter.mp (Fintype.mem_piFinset.mp hq j)).2.2.2.2
  have hL : (1:ℝ) ≤ L := Nat.one_le_cast.mpr ((by decide : 1 ≤ 8).trans s.big)
  have hlt := hu.trans_le (Real.rpow_le_rpow_of_exponent_le hL (edge_bounds (hg j)).2.2)
  rw [Real.rpow_one] at hlt
  exact log_power_bound ((Nat.cast_le.mp hlt.le).trans s.high) _

end LC07.Tile

end

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/TileBounds.lean.
Using four marked bands and a fifth unmarked band.
-/

/-! A tile meeting the retained set stays in a narrow product window.
For a tile outside the central range only two end windows are needed. -/

open Finset Filter
open scoped Classical
noncomputable section
namespace LC07.Tile

variable {r k L n : ℕ} {b : EXBrick.Brick r} {g : Fin r → ℕ}

private theorem point_band {q : Fin r → ℕ} (hq : q ∈ b.points L) :
    (val b.lo : ℝ) ≤ val q ∧ (val q : ℝ) ≤ val b.hi := by
  have hs (j : Fin r) : b.lo j < q j ∧ q j ≤ b.hi j :=
    mem_Ioc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hq j)).1
  exact ⟨Nat.cast_le.mpr (prod_le_prod fun j _ => (hs j).1.le),
    Nat.cast_le.mpr (prod_le_prod fun j _ => (hs j).2)⟩

private theorem val_ratio {H : ℕ} (hr : r ≤ 11) (hf : Fine b H) :
    (val b.hi : ℝ) ≤ 1.00003 * (val b.lo : ℝ) := by
  unfold val
  rw [Nat.cast_prod, Nat.cast_prod]
  calc
    _ ≤ ∏ j, (1.000002 * (b.lo j:ℝ)) :=
      prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => hf.ratio j)
    _ = 1.000002^r * ∏ j, (b.lo j:ℝ) := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1.000002) hr).trans (by norm_num)

private theorem valid_of_fine (s : BB.Blocks.Site k L) (hr : r ≤ 11) (hf : Fine b (2^k))
    (hup : (val b.lo : ℝ) ≤ L) : b.Valid70 (2^k) := by
  refine ⟨hf.ge, hf.ord, fun j => ?_, hf.le, ?_⟩
  · have h : (b.hi j:ℝ) ≤ 2 * (b.lo j:ℝ) := by
      linarith only [hf.ratio j, Nat.cast_nonneg (α := ℝ) (b.lo j)]
    exact_mod_cast h
  · have hh : (L:ℝ) ≤ ((2^k:ℕ):ℝ) := Nat.cast_le.mpr s.high
    have h : (val b.hi:ℝ) ≤ 2 * ((2^k:ℕ):ℝ) := by
      linarith only [val_ratio hr hf, hup, hh, Nat.cast_nonneg (α := ℝ) L]
    exact_mod_cast h

private theorem bounds_aux (s : BB.Blocks.Site k L) (hr : r ≤ 11) (hf : Fine b (2^k))
    (hbig : 1.00003 ≤ (L:ℝ)^(Grid.step n/2))
    (hp : b.points L ⊆ pool g L) {p : Fin r → ℕ}
    (hp₀ : p ∈ retained g L n) (hp₁ : p ∈ b.points L) :
    b.Valid70 (2^k) ∧ b.points L ⊆ window g L 0 1.0001 n ∧
      (¬ b.Central (2^k) L → b.points L ⊆ outer g L n) := by
  obtain ⟨hsh,hl,_⟩ := mem_filter.mp hp₀
  have hu : (val p:ℝ) ≤ L := Nat.cast_le.mpr (mem_filter.mp hsh).2.1.le
  obtain ⟨hpl,hpu⟩ := point_band hp₁
  have hratio := val_ratio hr hf
  have hL : (0:ℝ) < L := by exact_mod_cast s.pos
  have hlo : (L:ℝ)^(1 - Grid.step n) ≤ val b.lo := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 1.00003 by norm_num)
    calc
      _ ≤ (L:ℝ)^(Grid.step n/2) * (L:ℝ)^(1 - Grid.step n) :=
        mul_le_mul_of_nonneg_right hbig (by positivity)
      _ = (L:ℝ)^(1 - Grid.step n/2) := by
        rw [← Real.rpow_add hL]
        congr 1
        ring
      _ ≤ _ := hl.trans (hpu.trans hratio)
  have hhi : (val b.hi : ℝ) ≤ 1.0001 * L := by
    linarith only [hratio, hpl, hu, hL]
  have hw : b.points L ⊆ window g L 0 1.0001 n := by
    intro q hq
    obtain ⟨hql,hqu⟩ := point_band hq
    exact mem_filter.mpr ⟨hp hq, hlo.trans hql, by simp, hqu.trans hhi⟩
  refine ⟨valid_of_fine s hr hf (hpl.trans hu), hw, ?_⟩
  intro hnot q hq
  obtain ⟨hq₁,hq₂,hq₃,hq₄⟩ := mem_filter.mp (hw hq)
  obtain ⟨hql,hqu⟩ := point_band hq
  by_cases hbot : 2^k ≤ 400000 * val b.lo
  · have htop : 999*L < 1000 * val b.hi := lt_of_not_ge fun h => hnot ⟨hbot,h⟩
    have htop' : 999 * (L:ℝ) < 1000 * (val b.hi:ℝ) := by exact_mod_cast htop
    refine mem_union.mpr (Or.inr (mem_filter.mpr ⟨hq₁,hq₂,?_,hq₄⟩))
    linarith only [htop',hratio,hql,hL]
  · have hbot' : 400000 * (val b.lo:ℝ) < 2 * (L:ℝ) := by
      exact_mod_cast (lt_of_not_ge hbot).trans_le s.low
    refine mem_union.mpr (Or.inl (mem_filter.mpr ⟨hq₁,hq₂,hq₃,?_⟩))
    linarith only [hbot',hratio,hqu,hL]

theorem tile_bounds {n : ℕ} (hn : 0 < n) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, BB.Blocks.Site k L →
      ∀ {r : ℕ}, r ≤ 11 → ∀ {g : Fin r → ℕ}, (∀ j, g j ≤ 4) → ∀ t ∈ good g k L n,
        let b := tile g L t
        b.Valid70 (2^k) ∧ b.points L ⊆ window g L 0 1.0001 n ∧
          (¬ b.Central (2^k) L → b.points L ⊆ outer g L n) := by
  have hpos : 0 < Grid.step n/2 := by unfold Grid.step; positivity
  have ht := ((tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    1.00003
  filter_upwards [tile_fine, WangSieve.eventually_on_block ht] with
    k hk hb L s r hr g hg t ht
  obtain ⟨_, p, hp, hp'⟩ := mem_filter.mp ht
  have hf := hk L s hg (t := t) ⟨p,hp'⟩
  exact bounds_aux s hr hf (hb L s.low) (fun _ hq => (mem_tile.mp hq).1) hp hp'

end LC07.Tile
end

end

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/TileSum.lean.
Using four marked bands and a fifth unmarked band.
-/

/-! The full volume is charged once. Only the noncentral bricks pay the
additional fee, and their disjoint union lies in the two boundary intervals. -/

open Finset Filter
open scoped Classical
noncomputable section
namespace LC07.Tile

variable {r k L n : ℕ} {g : Fin r → ℕ}

private lemma points_sum_le {T V : Finset (Fin r → ℕ)}
    (hd : (T : Set (Fin r → ℕ)).PairwiseDisjoint (fun t => (tile g L t).points L))
    (h : ∀ t ∈ T, (tile g L t).points L ⊆ V) :
    (∑ t ∈ T, ((tile g L t).points L).card : ℝ) ≤ V.card := by
  have hc := card_le_card (biUnion_subset.mpr h)
  rw [card_biUnion hd] at hc
  exact_mod_cast hc

private lemma bill_sum {T : Finset (Fin r → ℕ)}
    (hb : PerBrick k L r) (ht : T ⊆ indices r k)
    (hd : (T : Set (Fin r → ℕ)).PairwiseDisjoint (fun t => (tile g L t).points L))
    (hv : ∀ t ∈ T, let b := tile g L t
      b.Valid70 (2^k) ∧ b.points L ⊆ window g L 0 1.0001 n ∧
        (¬b.Central (2^k) L → b.points L ⊆ outer g L n)) :
    (∑ t ∈ T, (((tile g L t).candidates L).card:ℝ)) ≤
      charge g L n + ((indices r k).card:ℝ) * Wang2.Pack.save (2^k) 30 := by
  let D (t : Fin r → ℕ) := (tile g L t).Central (2^k) L
  let W (t : Fin r → ℕ) : ℝ := ((tile g L t).points L).card
  let E := T.filter (fun t => ¬ D t)
  have hE : E ⊆ T := filter_subset _ _
  have hw : (∑ t ∈ T, W t) ≤ (window g L 0 1.0001 n).card :=
    points_sum_le hd fun t h => (hv t h).2.1
  have he : (∑ t ∈ E, W t) ≤ (outer g L n).card := by
    refine points_sum_le (g:=g) (L:=L) (T:=E) ?_ ?_
    · exact fun _ hi _ hj => hd (hE hi) (hE hj)
    · exact fun t h => (hv t (hE h)).2.2 (mem_filter.mp h).2
  have hprice : 0 ≤ EXBrick.brPrice L :=
    div_nonneg (le_trans (by norm_num) (WangSieve.sing_half L)) (Real.log_natCast_nonneg L)
  have hsave := BB.Blocks.save_nonneg (2^k) 30
  calc
    _ ≤ EXBrick.brPrice L * (6.601 * (∑ t ∈ T, W t) + 2.399 * (∑ t ∈ E, W t)) +
        (T.card:ℝ) * Wang2.Pack.save (2^k) 30 := by
      rw [show (T.card:ℝ) * Wang2.Pack.save (2^k) 30 =
        ∑ _ ∈ T, Wang2.Pack.save (2^k) 30 by rw [sum_const,nsmul_eq_mul]]
      unfold E
      rw [sum_filter,mul_sum,mul_sum,← sum_add_distrib,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun t h => (hb _ (hv t h).1).trans_eq ?_
      change (6.601 + (if D t then 0 else 2.399)) * EXBrick.brPrice L * W t + _ = _
      by_cases hc : D t <;> simp only [hc, ite_true, not_true, ite_false, not_false_eq_true] <;> ring
    _ ≤ _ := by
      unfold charge
      gcongr

theorem retained_bound {r : ℕ} (hr : r ≤ 11) {g : Fin r → ℕ} (hg : ∀ j, g j ≤ 4)
    {n : ℕ} (hn : 0 < n) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, BB.Blocks.Site k L → PerBrick k L r →
      ((retained g L n).card : ℝ) ≤
        charge g L n + ((indices r k).card:ℝ) * Wang2.Pack.save (2^k) 30 := by
  filter_upwards [tile_bounds hn] with k hbounds L hL hbrick
  let T := good g k L n
  have hv := hbounds L hL hr hg
  have hd : (T : Set (Fin r → ℕ)).PairwiseDisjoint (fun t => (tile g L t).points L) := by
    intro t _ u _ htu
    exact disjoint_left.mpr fun _ ht hu =>
      htu ((mem_tile.mp ht).2.symm.trans (mem_tile.mp hu).2)
  have hsub : retained g L n ⊆ T.biUnion (fun t => (tile g L t).candidates L) := by
    intro q hq
    obtain ⟨hs,_,hp⟩ := mem_filter.mp hq
    obtain ⟨hq',h₁,h₂⟩ := mem_filter.mp hs
    let t := fun j => index (q j)
    have hm : q ∈ (tile g L t).points L := mem_tile.mpr ⟨hq',rfl⟩
    have ht : t ∈ T := mem_filter.mpr ⟨cover hg hL hq',q,hq,hm⟩
    exact mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨hm,h₁,h₂,hp⟩⟩
  refine le_trans ?_ (bill_sum hbrick (filter_subset _ _) hd hv)
  exact_mod_cast (card_le_card hsub).trans card_biUnion_le

end LC07.Tile
end

end

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/TileSmall.lean.
Using four marked bands and a fifth unmarked band.
-/

/-! The two ends of the product interval have negligible mass. -/

open Finset Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical
noncomputable section
namespace LC07.Tile

variable {r : ℕ}

private lemma edge_count (g : Fin r → ℕ) (L n : ℕ) {R : ℝ}
    (h₁ : (L:ℝ)^(1 - Grid.step n / 2) ≤ R) (h₂ : (L:ℝ)^(0.7:ℝ) ≤ R) :
    ((shell g L).card:ℝ) ≤ ((retained g L n).card:ℝ) + 2 * R * (r.factorial:ℝ) := by
  let T := shell g L \ retained g L n
  let V := Icc 1 ⌊R⌋₊
  let U := V ∪ V.image (fun m => L - m)
  have hp : ∀ q ∈ T, ∀ i, (q i).Prime := by
    intro q hq i
    have hq' := (mem_filter.mp (mem_sdiff.mp hq).1).1
    exact (mem_filter.mp (Fintype.mem_piFinset.mp hq' i)).2.1
  have hu : ∀ q ∈ T, val q ∈ U := by
    intro q hq
    obtain ⟨hs, hr⟩ := mem_sdiff.mp hq
    have hv := (mem_filter.mp hs).2.1
    by_cases ht : (L:ℝ)^(1 - Grid.step n / 2) ≤ (val q:ℝ)
    · have hlt : (L-val q:ℕ) < (L:ℝ)^(0.7:ℝ) :=
        lt_of_not_ge (fun he => hr (mem_filter.mpr ⟨hs,ht,he⟩))
      exact mem_union_right _ (mem_image.mpr ⟨L-val q, mem_Icc.mpr
        ⟨by omega, Nat.le_floor (hlt.le.trans h₂)⟩, Nat.sub_sub_self hv.le⟩)
    · have hv' : 0 < val q := Finset.prod_pos fun i _ => (hp q hq i).pos
      exact mem_union_left _ (mem_Icc.mpr ⟨hv', Nat.le_floor ((le_of_not_ge ht).trans h₁)⟩)
  have hU : U.card ≤ 2 * ⌊R⌋₊ := by
    refine (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans ?_)
    simp [V, Nat.card_Icc, two_mul]
  have hc : T.card ≤ 2 * ⌊R⌋₊ * r.factorial :=
    (count_by_val T hp U hu).trans (Nat.mul_le_mul_right _ hU)
  have he : (shell g L).card ≤ (retained g L n).card + 2 * ⌊R⌋₊ * r.factorial := by
    have hd : T.card + (retained g L n).card = (shell g L).card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    omega
  have hR : 0 ≤ R := le_trans (by positivity) h₂
  exact (show ((shell g L).card:ℝ) ≤ ((retained g L n).card:ℝ) +
    2 * (⌊R⌋₊:ℝ) * (r.factorial:ℝ) by exact_mod_cast he).trans
    (by gcongr; exact Nat.floor_le hR)

theorem shell_le (g : Fin r → ℕ) {n : ℕ} (hn : 0 < n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ((shell g L).card:ℝ) ≤
      ((retained g L n).card:ℝ) + ε * WangSieve.H L := by
  let c := max (1 - Grid.step n/2) (0.7:ℝ)
  have hs : 0 < Grid.step n := by unfold Grid.step; positivity
  have hc : 0 < 1 - c := sub_pos.mpr (max_lt (by linarith) (by norm_num))
  have hf : 0 < (r.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos r
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (abl_eventually_logPower_mul_le_rpow 2 (C := 4 * r.factorial / ε) (by positivity) hc),
    eventually_gt_atTop 1] with L hb hL
  have hL' : 1 < (L:ℝ) := by exact_mod_cast hL
  have hlog := Real.log_pos hL'
  refine (edge_count g L n (R := (L:ℝ)^c)
    (Real.rpow_le_rpow_of_exponent_le hL'.le (le_max_left _ _))
    (Real.rpow_le_rpow_of_exponent_le hL'.le (le_max_right _ _))).trans ?_
  apply add_le_add_right
  rw [WangSieve.H, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ = ε/2 * (L:ℝ)^c * (4 * r.factorial / ε * Real.log L ^ 2) := by
      field_simp
      ring
    _ ≤ ε/2 * (L:ℝ)^c * (L:ℝ)^(1 - c) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ε * ((1/2:ℝ) * L) := by
      rw [mul_assoc, ← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (WangSieve.sing_half L) (by positivity)) he.le

end LC07.Tile
end

end

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/TileCharge.lean.
Using four marked bands and a fifth unmarked band.
-/

/-! Divide the cost of the central window and of the two end windows
by the common singular factor. The grid limit is taken after the
prime-count estimates for each fixed grid. -/

open Finset Filter WangSieve
open scoped Classical
noncomputable section
namespace LC07.Tile

variable {d : ℕ} {g : Fin (d+1) → ℕ}

private theorem window_bound (hd : 2 ≤ d) (hg : ∀ j, g j ≤ 4)
    {a b e : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : ℕ in atTop,
      ((window g L a b n).card:ℝ) * Real.log L / L ≤ (b-a)*(mass g + e) + e := by
  have ht := (Grid.total_tendsto hd hg).eventually
    (eventually_lt_nhds (lt_add_of_pos_right (mass g) he))
  filter_upwards [Grid.window_cover hg,ht,eventually_gt_atTop 0] with n hc hm hn
  filter_upwards [hc,Grid.sum_bound g hn ha hab hb he,eventually_gt_atTop 1] with L hL hs hL'
  have hl : (1:ℝ) < L := by exact_mod_cast hL'
  have hcount : ((window g L a b n).card:ℝ) ≤
      ((∑ i ∈ Grid.active g n, Grid.piece L n i a b : ℕ) : ℝ) := by
    exact_mod_cast hL a b hb
  rw [div_le_iff₀ (zero_lt_one.trans hl)]
  refine (mul_le_mul_of_nonneg_right hcount (Real.log_nonneg hl.le)).trans (hs.trans ?_)
  exact mul_le_mul_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_left hm.le (sub_nonneg.mpr hab.le)) e)
    (Nat.cast_nonneg _)

private theorem normalize {L : ℕ} (hL : 1 < L) (hs : sing L ≠ 0) (x y : ℝ) :
    EXBrick.brPrice L * (6.601 * x + 2.399 * y) / H L =
      6.601 * (x * Real.log L / L) + 2.399 * (y * Real.log L / L) := by
  have hL' : (1:ℝ) < L := by exact_mod_cast hL
  have hl := Real.log_pos hL'
  have hpos := zero_lt_one.trans hL'
  unfold EXBrick.brPrice H
  field_simp

theorem charge_bound {d : ℕ} (hd : 2 ≤ d) {g : Fin (d+1) → ℕ} (hg : ∀ j, g j ≤ 4)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : ℕ in atTop,
      charge g L n / WangSieve.H L ≤ 6.605 * mass g + ε := by
  have he' : 0 < ε / 100 := by positivity
  filter_upwards [window_bound hd hg (a:=0) (b:=1.0001) (by norm_num) (by norm_num)
      (by norm_num) he',
    window_bound hd hg (a:=0) (b:=0.00002) (by norm_num) (by norm_num) (by norm_num) he',
    window_bound hd hg (a:=0.9989) (b:=1.0001) (by norm_num) (by norm_num) (by norm_num) he']
    with n h0 h1 h2
  filter_upwards [h0,h1,h2,eventually_gt_atTop 1] with L h0 h1 h2 hL
  have hm := mass_nonneg hg
  by_cases hs : sing L = 0
  · rw [charge,EXBrick.brPrice,hs,zero_div,zero_mul,zero_div]
    positivity
  rw [charge,normalize hL hs]
  have hcard : ((outer g L n).card:ℝ) ≤
      ((window g L 0 0.00002 n).card:ℝ) + ((window g L 0.9989 1.0001 n).card:ℝ) := by
    unfold outer
    exact_mod_cast card_union_le (window g L 0 0.00002 n) (window g L 0.9989 1.0001 n)
  have hlog := Real.log_pos (by exact_mod_cast hL : (1:ℝ) < L)
  have ho := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcard hlog.le) (Nat.cast_nonneg L : 0 ≤ (L:ℝ))
  rw [add_mul, add_div] at ho
  linarith only [he,hm,h0,h1,h2,ho]

end LC07.Tile
end

end

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/TileFinal.lean.
Using four marked bands and a fifth unmarked band.
-/

/-! Asymptotic upper bound for a labelled prime-factor shell from the per-brick bound,
combining the grid charge bound, the tile sum, the index saving, and the edge estimate. -/

open Filter

namespace LC07

private lemma tendsto_clog_two : Tendsto (Nat.clog 2) atTop atTop :=
  tendsto_atTop_atTop.mpr fun k => ⟨2 ^ k, fun L hL =>
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp
      (hL.trans (Nat.le_pow_clog (by norm_num) L))⟩

theorem shell_bound (h : EXBrick.SW613.brickReady) {d : ℕ} (hd : 2 ≤ d) (hr : d+1 ≤ 11)
    {g : Fin (d+1) → ℕ} (hg : ∀ j, g j ≤ 4) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℕ in Filter.atTop, Even L →
      ((shell g L).card:ℝ) / WangSieve.H L ≤ 6.605 * mass g + ε := by
  have he3 : 0 < ε / 3 := by positivity
  obtain ⟨n, hn, hcharge⟩ :=
    ((eventually_gt_atTop 0).and (Tile.charge_bound hd hg he3)).exists
  filter_upwards [hcharge, Tile.shell_le g hn he3, Tile.site_clog,
    tendsto_clog_two.eventually h,
    tendsto_clog_two.eventually (Tile.retained_bound hr hg hn),
    tendsto_clog_two.eventually (Tile.indices_error hr he3)]
    with L hch hsh hsite hbrick hret herr hev
  have hs := hsite hev
  have hL : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by have := hs.big; omega)
  have hH : 0 < WangSieve.H L :=
    div_pos (mul_pos (by linarith [WangSieve.sing_half L]) (zero_lt_one.trans hL))
      (pow_pos (Real.log_pos hL) 2)
  rw [div_le_iff₀ hH]
  calc
    ((shell g L).card : ℝ) ≤
        (6.605 * mass g + ε / 3) * WangSieve.H L +
        (ε / 3 + ε / 3) * WangSieve.H L := by
      linarith [hsh, hret L hs (hbrick L hs (d + 1) (by omega) hr), herr L hs,
        (div_le_iff₀ hH).mp hch]
    _ = (6.605 * mass g + ε) * WangSieve.H L := by ring

end LC07

end

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/Result.lean.
Using four marked bands and a fifth unmarked band.
-/

/-! Pass from labelled prime tuples to each squarefree occupation class. -/

namespace LC07

theorem normalized_bound (h : EXBrick.SW613.brickReady) {d : ℕ} (hd : 2 ≤ d)
    (hr : d+1 ≤ 11) (v : List ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      ((targets d v N).card : ℝ) / WangSieve.H N ≤
        (660500000 / 100000000 : ℝ) * mass (slot d v) / ((v.map Nat.factorial).prod : ℝ) + ε := by
  have hf : 0 < ((v.map Nat.factorial).prod : ℝ) := by
    apply Nat.cast_pos.mpr
    refine List.prod_pos fun a ha => ?_
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp ha
    exact Nat.factorial_pos n
  obtain ⟨N₀,hs⟩ := Filter.eventually_atTop.1
    (shell_bound h hd hr (slot_le v) (mul_pos he hf))
  refine ⟨N₀,fun N hN hEven => ?_⟩
  have hH : 0 ≤ WangSieve.H N :=
    div_nonneg (mul_nonneg (by linarith [WangSieve.sing_half N]) (Nat.cast_nonneg N))
      (sq_nonneg _)
  have hcount : ((targets d v N).card : ℝ) * ((v.map Nat.factorial).prod : ℝ) ≤
      (shell (slot d v) N).card := by exact_mod_cast label_bound_all d v N
  apply (mul_le_mul_iff_of_pos_right hf).mp
  rw [add_mul, div_mul_cancel₀ _ hf.ne', div_mul_eq_mul_div]
  rw [show (660500000 / 100000000 : ℝ) = 6.605 by norm_num]
  exact (div_le_div_of_nonneg_right hcount hH).trans (hs N hN hEven)


end LC07

end
