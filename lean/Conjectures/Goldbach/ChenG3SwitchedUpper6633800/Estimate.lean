import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxTileFinal
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.HBTheta
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickFinish
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.PairComplete
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.ZeroEstimates

/- SPDX-License-Identifier: Apache-2.0
Decomposition of the switched count and estimates for prime rectangles.
-/

section

/-
This version continues the local G3 work by astra_gb_sniper_1797493070_10_r2
in ChenG3SwitchedUpper6633800/Slice.lean, source SHA-256
374050ba6aa0dbfb83264e5d3be329348df4b9d588747b3e3a175528dcfc08b8.

Apache-2.0 adaptations and interfaces from Goldbach-Proofs, Conjectures/Goldbach/
gfhdhytghd at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b
PortWangRefinedExcludedSemiprimeUpper/
  Core.lean
-/

open Finset Filter EXBrick
open scoped Classical
noncomputable section
namespace GThree
structure RangeCut where
  a : ℝ
  lo : 1/3 < a
  hi : a < 1/2
def g : Fin 2 → ℕ := fun _ => 4
structure Balanced (b : Brick 2) (H : ℕ) : Prop where
  lower : ∀ i, (H:ℝ)^(0.3325:ℝ) ≤ b.lo i
  upper : ∀ i, (b.hi i:ℝ) ≤ (H:ℝ)^(0.6675:ℝ)

structure Inner (b : Brick 2) (H L : ℕ) : Prop where
  bot : H ≤ 320000*val b.lo
  top : 1000*val b.hi ≤ 999*L

def PerBrick (k L : ℕ) : Prop :=
  ∀ b : Brick 2, b.Valid (2^k) → Balanced b (2^k) →
    ((b.candidates L).card:ℝ) ≤ (6.6323 + (if Inner b (2^k) L then 0 else 1.44863)) *
      brPrice L * ((b.points L).card:ℝ) + Wang2.Pack.save (2^k) 30

variable (τ : RangeCut)
def kept (L n : ℕ) := (Tile.retained g L n).filter fun q =>
  (L:ℝ)^τ.a ≤ (q 0 : ℝ) ∧ q 0 ≤ q 1
def selected (k L n : ℕ) := (Tile.indices 2 k).filter fun t =>
  ∃ q ∈ kept τ L n, q ∈ (Tile.tile g L t).points L
def strip (L : ℕ) (a b : ℝ) (n : ℕ) := (EXBrick.window g L a b n).filter fun q =>
  (L:ℝ)^(τ.a-2*Grid.step n) ≤ q 0 ∧ (q 0:ℝ) ≤ (L:ℝ)^(1/2+2*Grid.step n)
def outer (L n : ℕ) := strip τ L 0 0.00000626 n ∪ strip τ L 0.9989959 1.0000041 n
def charge (L n : ℕ) :=
  brPrice L * (6.6323 * ((strip τ L 0 1.0000041 n).card:ℝ) + 1.44863 * ((outer τ L n).card:ℝ))
def active (n : ℕ) := (Grid.active (d:=1) g n).filter fun i =>
  τ.a-2*Grid.step n ≤ Grid.right n i 0 ∧ Grid.left n i 0 ≤ 1/2+2*Grid.step n
def total (n : ℕ) := ∑ i ∈ active τ n, Grid.fee n i

end GThree
end

end

section

/-
Apache-2.0 adaptation from gfhdhytghd, Goldbach-Proofs,
685f375c964fea0d1fdcc0638ef9dc3d42e0d15b,
Conjectures/Goldbach/PortWangRefinedExcludedSemiprimeUpper/BrickAuxTileBounds.lean.
Specialize the product inequality to two coordinates before rounding up.
-/
open Finset EXBrick
open private EXBrick.Tile.point_band from Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxTileBounds

namespace G3Tile
variable {b : Brick 2} {H L n : ℕ} {g : Fin 2 → ℕ} {p q : Fin 2 → ℕ}

theorem ratio (hf : Tile.Fine b H) :
    (val b.hi : ℝ) ≤ 1.0000041 * (val b.lo : ℝ) := by
  unfold EXBrick.val
  rw [Nat.cast_prod, Nat.cast_prod]
  calc
    _ ≤ ∏ j, (1.000002 * (b.lo j:ℝ)) :=
      prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => hf.ratio j)
    _ = 1.000002^2 * ∏ j, (b.lo j:ℝ) := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem bound (hf : Tile.Fine b H) (hr : q ∈ Tile.retained g L n)
    (hm : q ∈ b.points L) (hp : p ∈ b.points L) :
    (val p : ℝ) ≤ 1.0000041 * L := by
  have hu : (val q:ℝ) ≤ L := Nat.cast_le.mpr (mem_filter.mp (mem_filter.mp hr).1).2.1.le
  linarith only [hu, (EXBrick.Tile.point_band hm).1, (EXBrick.Tile.point_band hp).2, ratio hf]

end G3Tile

end

section

/-
This version continues the local G3 work by astra_gb_sniper_1797493070_10_r2
in ChenG3SwitchedUpper6633800/Cover.lean, source SHA-256
ee14d33fd81608424fa6be66fff936b31add75af28fc5cb9f2e2c78ca196f1b7.

Apache-2.0 adaptations and interfaces from Goldbach-Proofs, Conjectures/Goldbach/
gfhdhytghd at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b
PortWangRefinedExcludedSemiprimeUpper/
  Tiling.lean
  BrickAuxTileBounds.lean
-/

section

open Filter EXBrick
open Finset (mem_Ioc mem_filter mem_union)
open private EXBrick.Tile.point_band from Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxTileBounds
namespace GThree
variable (τ : RangeCut)

variable {k L n : ℕ} {b : Brick 2} {q : Fin 2 → ℕ}

private theorem sides (hq : q ∈ b.points L) (i : Fin 2) :
    (b.lo i : ℝ) ≤ q i ∧ (q i : ℝ) ≤ b.hi i := by
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hq i)).1
  exact ⟨Nat.cast_le.mpr h₁.le,Nat.cast_le.mpr h₂⟩

private theorem witness_bounds (hL : 0 < (L : ℝ)) (hq : q ∈ kept τ L n) :
    (L:ℝ)^(τ.a - Grid.step n / 2) ≤ q 0 ∧ (q 0:ℝ) ≤ (L:ℝ)^(1/2:ℝ) ∧
      (q 1:ℝ) ≤ (L:ℝ)^(1-τ.a) := by
  obtain ⟨hr,hβ,hle⟩ := mem_filter.mp hq
  obtain ⟨hs,hl,_⟩ := mem_filter.mp hr
  have hu : (val q:ℝ) ≤ L := Nat.cast_le.mpr (mem_filter.mp hs).2.1.le
  rw [val,Fin.prod_univ_two,Nat.cast_mul] at hu hl
  have hle' : (q 0:ℝ) ≤ q 1 := Nat.cast_le.mpr hle
  have hpos : 0 < (q 0:ℝ) := (Real.rpow_pos_of_pos hL τ.a).trans_le hβ
  have hL1 : 1 ≤ (L:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hL.ne'))
  refine ⟨(Real.rpow_le_rpow_of_exponent_le hL1
    (sub_le_self _ (by unfold Grid.step; positivity))).trans hβ,?_,?_⟩
  · rw [one_div]
    apply (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) hL.le (by norm_num)).mpr
    rw [Real.rpow_two, sq]
    exact (mul_le_mul_of_nonneg_left hle' (Nat.cast_nonneg _)).trans hu
  · apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hL τ.a)
    rw [← Real.rpow_add hL,add_sub_cancel, Real.rpow_one]
    exact (mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg _)).trans hu

private theorem coordinate_bounds (hL : (1:ℝ) ≤ L)
    (hg : (2:ℝ) ≤ (L:ℝ)^(Grid.step n/2))
    (hf : Tile.Fine b (2^k)) (hq : q ∈ kept τ L n) (hm : q ∈ b.points L) :
    (∀ i, (L:ℝ)^(τ.a - Grid.step n) ≤ b.lo i) ∧
    (∀ i, (b.hi i:ℝ) ≤ (L:ℝ)^(1-τ.a+Grid.step n/2)) ∧
    (b.hi 0:ℝ) ≤ (L:ℝ)^(1/2+Grid.step n/2) := by
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨h₀,hhalf,h₁⟩ := witness_bounds τ hL₀ hq
  have hle : (q 0:ℝ) ≤ q 1 := Nat.cast_le.mpr (mem_filter.mp hq).2.2
  have hrat (i) : (b.hi i:ℝ) ≤ (b.lo i:ℝ) * (L:ℝ)^(Grid.step n/2) := by
    rw [mul_comm]
    exact (hf.ratio i).trans (mul_le_mul_of_nonneg_right
      ((by norm_num : (1.000002:ℝ) ≤ 2).trans hg) (Nat.cast_nonneg _))
  have upper (i : Fin 2) {u : ℝ} (hu : (q i:ℝ) ≤ (L:ℝ)^u) :
      (b.hi i:ℝ) ≤ (L:ℝ)^(u+Grid.step n/2) := by
    rw [Real.rpow_add hL₀]
    exact (hrat i).trans (mul_le_mul_of_nonneg_right
      ((sides hm i).1.trans hu) (by positivity))
  refine ⟨fun i => ?_,fun i => upper i ?_,upper 0 hhalf⟩
  · have hl : (q 0:ℝ) ≤ q i := by fin_cases i; exact le_rfl; exact hle
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hL₀ (Grid.step n/2))
    rw [← Real.rpow_add hL₀, show τ.a-Grid.step n+Grid.step n/2 = τ.a-Grid.step n/2 by ring]
    exact h₀.trans (hl.trans ((sides hm i).2.trans (hrat i)))
  · have hu : (q i:ℝ) ≤ q 1 := by fin_cases i; exact hle; exact le_rfl
    exact hu.trans h₁

private theorem balanced_strip (s : BB.Blocks.Site k L) (hz : 0 < Grid.step n)
    (hz' : Grid.step n ≤ 0.0001) (hg : (2:ℝ) ≤ (L:ℝ)^(Grid.step n/2))
    (hf : Tile.Fine b (2^k)) (hq : q ∈ kept τ L n) (hm : q ∈ b.points L)
    (hw : b.points L ⊆ window g L 0 1.0001 n) :
    Balanced b (2^k) ∧ b.points L ⊆ strip τ L 0 1.0000041 n := by
  have hL : (1:ℝ) ≤ L := Nat.one_le_cast.mpr s.pos
  have hL₀ := zero_lt_one.trans_le hL
  have ha : 1/3 ≤ τ.a := τ.lo.le
  obtain ⟨hl,hu,hu₀⟩ := coordinate_bounds τ hL hg hf hq hm
  refine ⟨⟨fun i => ?_,fun i => ?_⟩,fun p hp => ?_⟩
  · have hlow : ((2^k:ℕ):ℝ) ≤ 2*L := by exact_mod_cast s.low
    have htwo : (2:ℝ)^(0.3325:ℝ) ≤ (L:ℝ)^(Grid.step n/2) :=
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (0.3325:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)).trans hg
    refine (Real.rpow_le_rpow (by positivity) hlow (by norm_num : (0:ℝ) ≤ 0.3325)).trans ?_
    rw [Real.mul_rpow (by norm_num) hL₀.le]
    refine (mul_le_mul_of_nonneg_right htwo (by positivity)).trans ?_
    rw [← Real.rpow_add hL₀]
    exact (Real.rpow_le_rpow_of_exponent_le hL (by linarith)).trans (hl i)
  · refine (hu i).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le hL
      (by linarith : 1-τ.a+Grid.step n/2 ≤ 0.6675)).trans
      (Real.rpow_le_rpow hL₀.le (Nat.cast_le.mpr s.high) (by norm_num))
  · obtain ⟨h₁,h₂⟩ := sides hp 0
    obtain ⟨hp₁,hp₂,hp₃,_⟩ := mem_filter.mp (hw hp)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hp₁,hp₂,hp₃,
      G3Tile.bound hf (mem_filter.mp hq).1 hm hp⟩,?_,?_⟩
    · exact (Real.rpow_le_rpow_of_exponent_le hL (by linarith)).trans ((hl 0).trans h₁)
    · exact (h₂.trans hu₀).trans (Real.rpow_le_rpow_of_exponent_le hL (by linarith))

private theorem far_strip (s : BB.Blocks.Site k L) (hf : Tile.Fine b (2^k))
    (hw : b.points L ⊆ strip τ L 0 1.0000041 n) (hn : ¬ Inner b (2^k) L) :
    b.points L ⊆ outer τ L n := by
  intro p hp
  obtain ⟨hw',hcoords⟩ := mem_filter.mp (hw hp)
  obtain ⟨hp₁,hp₂,hp₃,hp₄⟩ := mem_filter.mp hw'
  obtain ⟨hpl,hpu⟩ := EXBrick.Tile.point_band hp
  have hratio := G3Tile.ratio hf
  have hL : (0:ℝ) < L := by exact_mod_cast s.pos
  by_cases hbot : 2^k ≤ 320000 * val b.lo
  · have htop : 999*L < 1000 * val b.hi := lt_of_not_ge fun h => hn ⟨hbot,h⟩
    have htop' : 999 * (L:ℝ) < 1000 * (val b.hi:ℝ) := by exact_mod_cast htop
    refine mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_filter.mpr
      ⟨hp₁,hp₂,?_,hp₄⟩,hcoords⟩))
    linarith only [htop',hratio,hpl,hL]
  · have hbot' : 320000 * (val b.lo:ℝ) < 2 * (L:ℝ) := by
      exact_mod_cast (lt_of_not_ge hbot).trans_le s.low
    refine mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_filter.mpr
      ⟨hp₁,hp₂,hp₃,?_⟩,hcoords⟩))
    linarith only [hbot',hratio,hpu,hL]

theorem tile_bounds : ∀ᶠ n : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
    ∀ L, BB.Blocks.Site k L → ∀ t ∈ selected τ k L n,
      let b := Tile.tile g L t
      b.Valid (2^k) ∧ Balanced b (2^k) ∧ b.points L ⊆ strip τ L 0 1.0000041 n ∧
        (¬ Inner b (2^k) L → b.points L ⊆ outer τ L n) := by
  filter_upwards [eventually_ge_atTop 10000] with n hn
  have hn' : 0 < n := by omega
  have hz : 0 < Grid.step n := by unfold Grid.step; positivity
  have hz' : Grid.step n ≤ 0.0001 := by
    rw [Grid.step,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
    linarith [show (10000:ℝ) ≤ n by exact_mod_cast hn]
  have ht : ∀ᶠ L : ℕ in atTop, 2 ≤ (L:ℝ)^(Grid.step n / 2) :=
    ((tendsto_rpow_atTop (by positivity : 0 < Grid.step n / 2)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [Tile.tile_fine,Tile.tile_bounds hn',WangSieve.eventually_on_block ht] with
    k hf hb hg L s t ht'
  obtain ⟨hit,q,hq,hm⟩ := mem_filter.mp ht'
  have h4 : ∀ i, g i ≤ 4 := fun _ => le_rfl
  have hf' := hf L s h4 (t := t) ⟨q,hm⟩
  obtain ⟨hv,hw,_⟩ := hb L s (by decide : 2 ≤ 11) h4 t
    (mem_filter.mpr ⟨hit,q,(mem_filter.mp hq).1,hm⟩)
  obtain ⟨hbal,hstrip⟩ := balanced_strip τ s hz hz' (hg L s.low) hf' hq hm hw
  exact ⟨hv,hbal,hstrip,far_strip τ s hf' hstrip⟩

end GThree

end

section

open Finset Filter EXBrick
open EXBrick.Tile (tile indices mem_tile index cover)
open scoped Classical
noncomputable section
namespace GThree
variable (τ : RangeCut)

variable {k L n : ℕ}

private lemma points_sum_le {T V : Finset (Fin 2 → ℕ)}
    (hd : (T : Set (Fin 2 → ℕ)).PairwiseDisjoint (fun t => (tile g L t).points L))
    (h : ∀ t ∈ T, (tile g L t).points L ⊆ V) :
    (∑ t ∈ T, ((tile g L t).points L).card : ℝ) ≤ V.card := by
  have hc := card_le_card (biUnion_subset.mpr h)
  rw [card_biUnion hd] at hc
  exact_mod_cast hc

private lemma bill_sum {T : Finset (Fin 2 → ℕ)}
    (hb : PerBrick k L) (ht : T ⊆ indices 2 k)
    (hd : (T : Set (Fin 2 → ℕ)).PairwiseDisjoint (fun t => (tile g L t).points L))
    (hv : ∀ t ∈ T, let b := tile g L t
      b.Valid (2^k) ∧ Balanced b (2^k) ∧ b.points L ⊆ strip τ L 0 1.0000041 n ∧
        (¬ Inner b (2^k) L → b.points L ⊆ outer τ L n)) :
    (∑ t ∈ T, (((tile g L t).candidates L).card:ℝ)) ≤
      charge τ L n + ((indices 2 k).card:ℝ) * Wang2.Pack.save (2^k) 30 := by
  let D (t : Fin 2 → ℕ) := Inner (tile g L t) (2^k) L
  let W (t : Fin 2 → ℕ) : ℝ := ((tile g L t).points L).card
  let E := T.filter (fun t => ¬ D t)
  have hE : E ⊆ T := filter_subset _ _
  have hw : (∑ t ∈ T, W t) ≤ (strip τ L 0 1.0000041 n).card :=
    points_sum_le hd fun t h => (hv t h).2.2.1
  have he : (∑ t ∈ E, W t) ≤ (outer τ L n).card := by
    refine points_sum_le (L:=L) (T:=E) ?_ ?_
    · exact fun _ hi _ hj => hd (hE hi) (hE hj)
    · exact fun t h => (hv t (hE h)).2.2.2 (mem_filter.mp h).2
  have hprice : 0 ≤ brPrice L :=
    div_nonneg (le_trans (by norm_num) (WangSieve.sing_half L)) (Real.log_natCast_nonneg L)
  have hsave := BB.Blocks.save_nonneg (2^k) 30
  calc
    _ ≤ brPrice L * (6.6323 * (∑ t ∈ T, W t) + 1.44863 * (∑ t ∈ E, W t)) +
        (T.card:ℝ) * Wang2.Pack.save (2^k) 30 := by
      rw [show (T.card:ℝ) * Wang2.Pack.save (2^k) 30 =
        ∑ _ ∈ T, Wang2.Pack.save (2^k) 30 by rw [sum_const,nsmul_eq_mul]]
      unfold E
      rw [sum_filter,mul_sum,mul_sum,← sum_add_distrib,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun t h => (hb _ (hv t h).1 (hv t h).2.1).trans_eq ?_
      change (6.6323 + (if D t then 0 else 1.44863)) * brPrice L * W t + _ = _
      by_cases hc : D t <;> simp only [hc, ite_true, not_true, ite_false, not_false_eq_true] <;> ring
    _ ≤ _ := by
      unfold charge
      gcongr

theorem kept_bound
    (hb : ∀ᶠ k : ℕ in atTop, ∀ L, BB.Blocks.Site k L → PerBrick k L) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∀ L, BB.Blocks.Site k L →
      ((kept τ L n).card : ℝ) ≤ charge τ L n +
        ((EXBrick.Tile.indices 2 k).card:ℝ) * Wang2.Pack.save (2^k) 30 := by
  filter_upwards [tile_bounds τ] with n hn
  filter_upwards [hb, hn] with k hbrick hbounds L hL
  let T := selected τ k L n
  have hg : ∀ j, g j ≤ 4 := fun _ => le_rfl
  have hd : (T : Set (Fin 2 → ℕ)).PairwiseDisjoint (fun t => (tile g L t).points L) := by
    intro t _ u _ htu
    exact disjoint_left.mpr fun _ ht hu =>
      htu ((mem_tile.mp ht).2.symm.trans (mem_tile.mp hu).2)
  have hsub : kept τ L n ⊆ T.biUnion (fun t => (tile g L t).candidates L) := by
    intro q hq
    obtain ⟨hs,_,hp⟩ := mem_filter.mp (mem_filter.mp hq).1
    obtain ⟨hq',h₁,h₂⟩ := mem_filter.mp hs
    let t := fun j => index (q j)
    have hm : q ∈ (tile g L t).points L := mem_tile.mpr ⟨hq',rfl⟩
    have ht : t ∈ T := mem_filter.mpr ⟨cover hg hL hq',q,hq,hm⟩
    exact mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨hm,h₁,h₂,hp⟩⟩
  refine le_trans ?_ (bill_sum τ (hbrick L hL) (filter_subset _ _) hd (hbounds L hL))
  exact_mod_cast (card_le_card hsub).trans card_biUnion_le

end GThree
end

end

end

section

/-
This version continues the local G3 work by astra_gb_sniper_1797493070_10_r2
in ChenG3SwitchedUpper6633800/Edges.lean, source SHA-256
3e084fc65a6a0edb6a6bf095d2490900428bb8d793528e6e309af66d8c821e4b.

Apache-2.0 adaptations and interfaces from Goldbach-Proofs, Conjectures/Goldbach/
gfhdhytghd at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b
PortWangRefinedExcludedSemiprimeUpper/
  Tiling.lean
-/

open Finset Filter EXBrick Goldbach.Dyadic2k.HighModulus
open scoped Classical
noncomputable section
namespace GThree
variable (τ : RangeCut)
def sources (L : ℕ) := (Ico 2 L).filter fun p => p.Prime ∧
  ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ (L:ℝ)^τ.a ≤ r ∧
    Nat.Coprime (r*q) L ∧ L-p = r*q

lemma edge_count {n L : ℕ} (hL : (1:ℝ) < L) {R : ℝ}
    (h₁ : (L:ℝ)^(1 - Grid.step n / 2) ≤ R) (h₂ : (L:ℝ)^(0.7:ℝ) ≤ R) :
    ((sources τ L).card:ℝ) ≤ ((kept τ L n).card:ℝ) + 2 * R := by
  let V := Icc 1 ⌊R⌋₊
  let U := V ∪ V.image (fun m => L - m)
  have hsub : sources τ L ⊆ (kept τ L n).image (fun z => L - EXBrick.val z) ∪ U := by
    intro p hp
    obtain ⟨hn,hp,r,q,hr,hq,hlt,hpow,hcop,he⟩ := mem_filter.mp hp
    have hpL := (mem_Ico.mp hn).2
    have hrq : r*q < L := by have := hp.pos; omega
    have eq : L-r*q = p := by omega
    by_cases h : (p:ℝ) < R
    · exact mem_union_right _ (mem_union_left _ (mem_Icc.mpr ⟨hp.pos,Nat.le_floor h.le⟩))
    by_cases hl : ((r*q:ℕ):ℝ) < R
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
        ⟨r*q,mem_Icc.mpr ⟨Nat.mul_pos hr.pos hq.pos,Nat.le_floor hl.le⟩,eq⟩))
    have hql := (Nat.le_mul_of_pos_left q hr.pos).trans_lt hrq
    have slot {z : ℕ} (hz : z.Prime) (hd : z ∣ r*q) (hz₁ : r ≤ z) (hz₂ : z ≤ q) :
        z ∈ primes L (edge 4) (edge (4+1)) := by
      have hzL := hz₂.trans_lt hql
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),hz,
        hz.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd hcop),?_,?_⟩
      · rw [show edge 4 = 0.29 by norm_num [edge,endpoints]]
        exact (Real.rpow_le_rpow_of_exponent_le hL.le (by linarith [τ.lo] :
          (0.29:ℝ) ≤ τ.a)).trans (hpow.trans (Nat.cast_le.mpr hz₁))
      · rw [show edge (4+1) = 1 by norm_num [edge,endpoints],Real.rpow_one]
        exact_mod_cast hzL
    let z : Fin 2 → ℕ := ![r,q]
    have hv : EXBrick.val z = r*q := by rw [EXBrick.val, Fin.prod_univ_two]; rfl
    refine mem_union_left _ (mem_image.mpr ⟨z,?_,by rw [hv,eq]⟩)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_,?_⟩,?_,?_⟩,hpow,hlt.le⟩
    · refine Fintype.mem_piFinset.mpr fun i => ?_
      fin_cases i
      · exact slot hr (dvd_mul_right r q) le_rfl hlt.le
      · exact slot hq (dvd_mul_left q r) hlt.le le_rfl
    · rwa [hv]
    · rwa [hv,eq]
    · rw [hv]; exact h₁.trans (not_lt.mp hl)
    · rw [hv,eq]; exact h₂.trans (not_lt.mp h)
  have hU : U.card ≤ 2 * ⌊R⌋₊ := by
    refine (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans ?_)
    simp [V, Nat.card_Icc, two_mul]
  have hc := ((card_le_card hsub).trans (card_union_le ..)).trans (Nat.add_le_add card_image_le hU)
  have hR : 0 ≤ R := le_trans (by positivity) h₂
  exact (show ((sources τ L).card:ℝ) ≤ ((kept τ L n).card:ℝ) +
    2 * (⌊R⌋₊:ℝ) by exact_mod_cast hc).trans
    (by gcongr; exact Nat.floor_le hR)
theorem excluded_le {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : ℕ in atTop, ((sources τ L).card:ℝ) ≤
      ((kept τ L n).card:ℝ) + ε * WangSieve.H L := by
  filter_upwards [eventually_ge_atTop 5] with n hn
  let c := max (1 - Grid.step n/2) (0.7:ℝ)
  have hs : 0 < Grid.step n := by
    have : 0 < n := by omega
    unfold Grid.step
    positivity
  have hc : 0 < 1 - c := sub_pos.mpr (max_lt (by linarith) (by norm_num))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (abl_eventually_logPower_mul_le_rpow 2 (C := 4 / ε) (by positivity) hc),
    eventually_gt_atTop 1] with L hb hL
  have hL' : 1 < (L:ℝ) := by exact_mod_cast hL
  have hlog := Real.log_pos hL'
  refine (edge_count τ hL' (n:=n) (R := (L:ℝ)^c)
    (Real.rpow_le_rpow_of_exponent_le hL'.le (le_max_left _ _))
    (Real.rpow_le_rpow_of_exponent_le hL'.le (le_max_right _ _))).trans ?_
  apply add_le_add_right
  rw [WangSieve.H, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ = ε/2 * (L:ℝ)^c * (4 / ε * Real.log L ^ 2) := by
      field_simp
      ring
    _ ≤ ε/2 * (L:ℝ)^c * (L:ℝ)^(1 - c) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ε * ((1/2:ℝ) * L) := by
      rw [mul_assoc, ← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (WangSieve.sing_half L) (by positivity)) he.le

end GThree
end

end

section

/-
This version continues the local G3 work by astra_gb_sniper_1797493070_10_r2
in ChenG3SwitchedUpper6633800/Integral.lean, source SHA-256
60a7ce43257b5b006966631bcd58fcd94d0d00fe5b1fa0bf07576ae260e8d3ac.

Apache-2.0 adaptations and interfaces from Goldbach-Proofs, Conjectures/Goldbach/
gfhdhytghd at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b
PortWangRefinedExcludedSemiprimeUpper/
  Charge.lean
  BrickAuxTileCharge.lean
-/

section

open MeasureTheory
namespace GThree
variable (τ : RangeCut)

theorem integral :
    (∫ t in {t : Fin 1 → ℝ | τ.a ≤ t 0 ∧ t 0 < 1/2}, EXBrick.density t) = Real.log ((1-τ.a)/τ.a) := by
  have ha : 0 < τ.a := by linarith [τ.lo]
  have hb : τ.a ≤ 1/2 := τ.hi.le
  have hx {x : ℝ} (h : x ∈ Set.uIcc τ.a (1/2)) : 0 < x ∧ 0 < 1-x := by
    rw [Set.uIcc_of_le hb] at h
    exact ⟨ha.trans_le h.1,sub_pos.mpr (h.2.trans_lt (by norm_num))⟩
  have hi : IntervalIntegrable (fun x : ℝ => 1/x) volume τ.a (1/2) :=
    (continuousOn_const.div continuousOn_id fun _ h => (hx h).1.ne').intervalIntegrable
  have hj : IntervalIntegrable (fun x : ℝ => 1/(1-x)) volume τ.a (1/2) :=
    (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      fun _ h => (hx h).2.ne').intervalIntegrable
  calc
    _ = ∫ x in Set.Ico τ.a (1/2), 1/x * (1/(1-x)) := by
      simp only [EXBrick.density,EXBrick.lastExp,Fin.prod_univ_one,Fin.sum_univ_one]
      exact (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
        (MeasurableEquiv.measurableEmbedding _) (fun x : ℝ => 1/x * (1/(1-x))) (Set.Ico τ.a (1/2))
    _ = ∫ x in τ.a..(1/2:ℝ), 1/x + 1/(1-x) := by
      rw [← integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hb]
      apply intervalIntegral.integral_congr
      intro x h
      obtain ⟨h₁,h₂⟩ := hx h
      dsimp only
      field_simp
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add hi hj,
        intervalIntegral.integral_comp_sub_left (fun x : ℝ => 1/x) 1,
        integral_one_div_of_pos ha (by norm_num),
        integral_one_div_of_pos (by norm_num) (by linarith),
        ← Real.log_mul (by positivity) (div_pos (by linarith) (by norm_num)).ne']
      congr 1
      field_simp
      ring

end GThree

end

section

open Finset MeasureTheory Filter EXBrick EXBrick.Grid
open scoped Classical Topology
noncomputable section
namespace GThree
variable (τ : RangeCut)

private def approxCut (n : ℕ) (t : Fin 1 → ℝ) :=
  ∑ i ∈ GThree.active τ n, (rect n i).indicator (fun _ => value n i) t

private theorem rect_measure {n : ℕ} (hn : 0 < n) (i : Fin 1 → ℕ) :
    MeasurableSet (rect n i) ∧ volume (rect n i) ≠ ⊤ ∧
      volume.real (rect n i) = ∏ j, (right n i j - left n i j) := by
  have h : left n i ≤ right n i := by
    intro j
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity : 0 ≤ (n:ℝ))
  unfold rect
  refine ⟨MeasurableSet.univ_pi (fun _ => measurableSet_Ico), ?_, ?_⟩
  · rw [Real.volume_pi_Ico]
    exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  · exact Real.volume_pi_Ico_toReal h

private theorem integrable_cell {n : ℕ} (hn : 0 < n) (i : Fin 1 → ℕ) :
    Integrable ((rect n i).indicator (fun _ => value n i)) :=
  (integrable_indicator_iff (rect_measure hn i).1).mpr
    (integrableOn_const (rect_measure hn i).2.1)

private theorem approxCut_integral {n : ℕ} (hn : 0 < n) :
    (∫ t, approxCut τ n t) = GThree.total τ n := by
  unfold approxCut GThree.total
  rw [integral_finsetSum _ (fun i _ => integrable_cell hn i)]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨hs,_,hvol⟩ := rect_measure hn i
  rw [integral_indicator hs, setIntegral_const, hvol, smul_eq_mul, value, fee,
    ← mul_assoc, ← prod_mul_distrib]
  simp only [mul_one_div]

private theorem index_of_mem {n : ℕ} {i : Fin 1 → ℕ} {t : Fin 1 → ℝ}
    (hn : 0 < n) (ht : t ∈ rect n i) : boxIndex n t = i := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  funext j
  have hj : left n i j ≤ t j ∧ t j < right n i j := Set.mem_univ_pi.mp ht j
  have hlo : (i j:ℝ) ≤ t j * (n:ℝ) := (div_le_iff₀ hp).mp hj.1
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hlo)).mpr
    ⟨hlo, (lt_div_iff₀ hp).mp hj.2⟩

private def withinCut (n : ℕ) (i : Fin 1 → ℕ) :=
  τ.a-2*step n ≤ right n i 0 ∧ left n i 0 ≤ 1/2+2*step n

private theorem approxCut_eq {n : ℕ} (hn : 0 < n) (t : Fin 1 → ℝ) :
    approxCut τ n t = if withinCut τ n (boxIndex n t) then approx g n t else 0 := by
  unfold approxCut GThree.active approx
  split_ifs with h
  · refine sum_subset (filter_subset _ _) ?_
    intro i hi hi'
    refine Set.indicator_of_notMem (fun ht => hi' (mem_filter.mpr ⟨hi, ?_⟩)) _
    rwa [index_of_mem hn ht] at h
  · refine sum_eq_zero fun i hi => Set.indicator_of_notMem ?_ _
    intro ht
    rw [index_of_mem hn ht] at h
    exact h (mem_filter.mp hi).2

private theorem approxCut_bound {n : ℕ} (hn : 0 < n) (t : Fin 1 → ℝ) :
    ‖approxCut τ n t‖ ≤ envelope 1 t := by
  rw [approxCut_eq τ hn]
  split_ifs
  · exact approx_bound g hn t
  · rw [norm_zero]
    exact (norm_nonneg _).trans (approx_bound g hn t)

private theorem balanced_region {t : Fin 1 → ℝ}
    (h : τ.a ≤ t 0 ∧ t 0 < 1/2) : t ∈ region g := by
  have ha : 1/3 ≤ τ.a := τ.lo.le
  constructor
  · intro i
    rw [Subsingleton.elim i 0]
    norm_num [g, band, edge, endpoints]
    constructor <;> linarith [h.1, h.2]
  · norm_num [g, band, edge, endpoints, lastExp, Fin.sum_univ_one]
    constructor <;> linarith [h.1, h.2]

private theorem outside {t : Fin 1 → ℝ} (ht : t 0 < τ.a ∨ 1/2 < t 0) :
    ∀ᶠ n in atTop, approxCut τ n t = 0 := by
  have hs : Tendsto step atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hh : ∀ᶠ n in atTop, t 0 < τ.a - 3*step n ∨ 1/2 + 3*step n < t 0 := by
    rcases ht with h|h
    · have hp : 0 < (τ.a - t 0)/3 := by linarith
      filter_upwards [hs.eventually (eventually_lt_nhds hp)] with n hn
      exact Or.inl (by linarith)
    · have hp : 0 < (t 0 - 1/2)/3 := by linarith
      filter_upwards [hs.eventually (eventually_lt_nhds hp)] with n hn
      exact Or.inr (by linarith)
  filter_upwards [hh] with n hn
  refine sum_eq_zero fun i hi => Set.indicator_of_notMem ?_ _
  intro hti
  obtain ⟨hl, hr⟩ := (mem_filter.mp hi).2
  have hw : right n i 0 = left n i 0 + step n := add_div _ _ _
  have hj : left n i 0 ≤ t 0 ∧ t 0 < right n i 0 := Set.mem_univ_pi.mp hti 0
  rcases hn with hn|hn <;> linarith [hj.1, hj.2]

private def slabCut : Set (Fin 1 → ℝ) := {t | τ.a ≤ t 0 ∧ t 0 < 1/2}

private theorem approxCut_ae :
    ∀ᵐ t : Fin 1 → ℝ, Tendsto (fun n => approxCut τ n t) atTop
      (𝓝 ((slabCut τ).indicator density t)) := by
  have hg : ∀ i, g i ≤ 4 := fun _ => le_rfl
  filter_upwards [approx_tendsto_ae (d:=1) (by decide) hg,
    ae_ne_coord 0 (1/2)] with t ht hne
  by_cases h : t ∈ slabCut τ
  · have hr := balanced_region τ h
    rw [Set.indicator_of_mem hr] at ht
    rw [Set.indicator_of_mem h]
    refine ht.congr' ?_
    have hc : InCube t := fun j =>
      ⟨(by norm_num : (0:ℝ) ≤ 0.09).trans (region_coord_bounds hg hr j).1,
        (region_coord_bounds hg hr j).2⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hw : left n (boxIndex n t) 0 ≤ t 0 ∧ t 0 < right n (boxIndex n t) 0 :=
      Set.mem_univ_pi.mp (mem_boxIndex_rect hn hc) 0
    have hs : 0 ≤ step n := by unfold step; positivity
    have hm : withinCut τ n (boxIndex n t) := by
      constructor <;> linarith [h.1, h.2, hw.1, hw.2]
    rw [approxCut_eq τ hn, ite_eq_left hm]
  · rw [Set.indicator_of_notMem h]
    have ho : t 0 < τ.a ∨ 1/2 < t 0 := by
      by_cases hx : τ.a ≤ t 0
      · exact Or.inr (lt_of_le_of_ne (not_lt.mp fun hp => h ⟨hx,hp⟩) hne.symm)
      · exact Or.inl (not_le.mp hx)
    exact tendsto_const_nhds.congr' ((outside τ ho).mono fun _ hx => hx.symm)

theorem total_tendsto : Tendsto (GThree.total τ) atTop (𝓝 (Real.log ((1-τ.a)/τ.a))) := by
  have hi {n : ℕ} (hn : 0 < n) : Integrable (approxCut τ n) :=
    integrable_finsetSum (GThree.active τ n) fun i _ => integrable_cell hn i
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := approxCut τ) (f := (slabCut τ).indicator density) (μ := volume) (l := atTop)
    (envelope 1)
    ((eventually_gt_atTop 0).mono fun _ hn => (hi hn).aestronglyMeasurable)
    ((eventually_gt_atTop 0).mono fun _ hn => Eventually.of_forall (approxCut_bound τ hn))
    (integrable_envelope 1) (approxCut_ae τ)
  have hm : MeasurableSet (slabCut τ) :=
    (measurableSet_Ico (a:=τ.a) (b:=(1:ℝ)/2)).preimage (measurable_pi_apply 0)
  rw [integral_indicator hm, slabCut, GThree.integral] at h
  exact h.congr' ((eventually_gt_atTop 0).mono fun _ hn => approxCut_integral τ hn)

end GThree
end

end

section

open Finset Filter EXBrick
open scoped Classical Topology
open private EXBrick.Grid.locate EXBrick.Grid.coords EXBrick.Grid.window_cell from
  Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxSliceCover
open private EXBrick.Grid.inflated EXBrick.Grid.piece_bound from
  Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxPiece
open private EXBrick.Tile.normalize from
  Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxTileCharge

noncomputable section
namespace GThree
variable (τ : RangeCut)

private theorem normalize {L : ℕ} (hL : 1 < L) (hs : WangSieve.sing L ≠ 0) (x y : ℝ) :
    brPrice L * (6.6323 * x + 1.44863 * y) / WangSieve.H L =
      6.6323 * (x * Real.log L / L) + 1.44863 * (y * Real.log L / L) := by
  have hL' : (1:ℝ) < L := by exact_mod_cast hL
  have hl := Real.log_pos hL'
  have hpos := zero_lt_one.trans hL'
  unfold brPrice WangSieve.H
  field_simp

private theorem count_strip {n L : ℕ} {a b : ℝ} (hn : 300 ≤ n)
    (hL : (1:ℝ) < L) (hbig : 2 ≤ (L:ℝ)^Grid.step n) (hb : b ≤ 2) :
    (strip τ L a b n).card ≤ ∑ i ∈ active τ n, Grid.piece L n i a b := by
  let store : Finset (Σ _i : Fin 1 → ℕ, Σ _q : Fin 1 → ℕ, ℕ) :=
    (active τ n).sigma fun i => (Grid.inside L n i).sigma (Grid.fibre L n i a b)
  let code : (Fin 2 → ℕ) → (Σ _i : Fin 1 → ℕ, Σ _q : Fin 1 → ℕ, ℕ) :=
    fun q => ⟨EXBrick.Grid.locate n (EXBrick.Grid.coords L q), fun j => q j.castSucc, q (Fin.last 1)⟩
  have he : store.card = ∑ i ∈ active τ n, Grid.piece L n i a b := by
    simp only [store, card_sigma, Grid.piece]
  rw [← he]
  apply card_le_card_of_injOn code
  · intro q hq
    obtain ⟨hw, hlow, hhigh⟩ := mem_filter.mp hq
    obtain ⟨hi, hu, hf⟩ :=
      EXBrick.Grid.window_cell (d:=1) (g:=g) (fun _ => le_rfl) hn hL hbig hb hw
    have hx := (mem_filter.mp (Fintype.mem_piFinset.mp hu 0)).2.2.2
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨hi, ?_, ?_⟩, mem_sigma.mpr ⟨hu,hf⟩⟩
    · exact (Real.rpow_le_rpow_left_iff hL).mp (hlow.trans hx.2.le)
    · exact (Real.rpow_le_rpow_left_iff hL).mp (hx.1.trans hhigh)
  · intro q _ q' _ h
    have ht := congrArg (fun z => z.2.2) h
    have hs := congrArg (fun z => z.2.1) h
    funext j
    fin_cases j
    · exact congrFun hs 0
    · exact ht

private lemma choose_error (n : ℕ) (a b : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧
      (∑ i ∈ active τ n, (b-a+δ) * (EXBrick.Grid.inflated n i δ * (1 / Grid.remLo n i))) ≤
        (b-a)*total τ n + e := by
  let f (δ : ℝ) := ∑ i ∈ active τ n, (b-a+δ) * (EXBrick.Grid.inflated n i δ * (1 / Grid.remLo n i))
  have hf : Continuous f := by unfold f EXBrick.Grid.inflated; fun_prop
  have h0 : f 0 = (b-a)*total τ n := by simp [f,EXBrick.Grid.inflated,total,Grid.fee,mul_sum]
  have ht : Tendsto f (𝓝[>] 0) (𝓝 ((b-a)*total τ n)) := by
    rw [← h0]
    exact hf.continuousWithinAt
  exact ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (ht.eventually_le_const (lt_add_of_pos_right _ he))).exists

private theorem sum_bound {n : ℕ} (hn : 0 < n) {a b e : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2) (he : 0 < e) :
    ∀ᶠ L : ℕ in atTop, ((∑ i ∈ active τ n, Grid.piece L n i a b : ℕ) : ℝ) * Real.log L ≤
      ((b-a)*total τ n+e)*L := by
  obtain ⟨δ,hδ,hcost⟩ := choose_error τ n a b he
  have h : ∀ᶠ L : ℕ in atTop, ∀ i ∈ active τ n, (Grid.piece L n i a b : ℝ) * Real.log L ≤
      (b-a+δ) * (EXBrick.Grid.inflated n i δ * (1 / Grid.remLo n i)) * L := by
    refine (eventually_all_finset _).mpr fun i hi => ?_
    have hi' : i ∈ Grid.active (d:=1) g n := (mem_filter.mp hi).1
    exact EXBrick.Grid.piece_bound hn hi' hab hδ (Grid.fibre_upper (mem_filter.mp hi').2.2.1 ha hab hb hδ)
  filter_upwards [h] with L hL
  rw [Nat.cast_sum,sum_mul]
  refine (sum_le_sum hL).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg _)

private theorem strip_bound (htotal : Tendsto (total τ) atTop (𝓝 (Real.log ((1-τ.a)/τ.a))))
    {a b e : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : ℕ in atTop,
      ((strip τ L a b n).card:ℝ) * Real.log L / L ≤ (b-a)*(Real.log ((1-τ.a)/τ.a) + e) + e := by
  have ht := htotal.eventually (eventually_lt_nhds (lt_add_of_pos_right (Real.log ((1-τ.a)/τ.a)) he))
  filter_upwards [ht,eventually_ge_atTop 300] with n hm hn
  have hn' : 0 < n := by omega
  have hpos : 0 < Grid.step n := by unfold Grid.step; positivity
  have hbig := ((tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [hbig,sum_bound τ hn' ha hab hb he,eventually_gt_atTop 1] with L h2 hs hL
  have hl : (1:ℝ) < L := by exact_mod_cast hL
  have hcount : ((strip τ L a b n).card:ℝ) ≤
      ((∑ i ∈ active τ n, Grid.piece L n i a b : ℕ) : ℝ) := by
    exact_mod_cast count_strip τ (a:=a) hn hl h2 hb
  rw [div_le_iff₀ (zero_lt_one.trans hl)]
  refine (mul_le_mul_of_nonneg_right hcount (Real.log_nonneg hl.le)).trans (hs.trans ?_)
  exact mul_le_mul_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_left hm.le (sub_nonneg.mpr hab.le)) e)
    (Nat.cast_nonneg _)

theorem charge_bound {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : ℕ in atTop,
      charge τ L n / WangSieve.H L ≤ 6.6338 * Real.log ((1-τ.a)/τ.a) + ε := by
  have he' : 0 < ε / 100 := by positivity
  filter_upwards [strip_bound τ (total_tendsto τ) (a:=0) (b:=1.0000041) (by norm_num) (by norm_num)
      (by norm_num) he',
    strip_bound τ (total_tendsto τ) (a:=0) (b:=0.00000626) (by norm_num) (by norm_num) (by norm_num) he',
    strip_bound τ (total_tendsto τ) (a:=0.9989959) (b:=1.0000041) (by norm_num) (by norm_num) (by norm_num) he']
    with n h0 h1 h2
  filter_upwards [h0,h1,h2,eventually_gt_atTop 1] with L h0 h1 h2 hL
  have hm : 0 ≤ Real.log ((1-τ.a)/τ.a) := Real.log_nonneg ((le_div_iff₀ (by linarith [τ.lo] : 0 < τ.a)).mpr (by linarith [τ.hi]))
  have hs : WangSieve.sing L ≠ 0 := by linarith [WangSieve.sing_half L]
  rw [charge,normalize hL hs]
  have hcard : ((outer τ L n).card:ℝ) ≤
      ((strip τ L 0 0.00000626 n).card:ℝ) + ((strip τ L 0.9989959 1.0000041 n).card:ℝ) := by
    unfold outer
    exact_mod_cast card_union_le (strip τ L 0 0.00000626 n) (strip τ L 0.9989959 1.0000041 n)
  have hlog := Real.log_pos (by exact_mod_cast hL : (1:ℝ) < L)
  have ho := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcard hlog.le) (Nat.cast_nonneg L : 0 ≤ (L:ℝ))
  rw [add_mul, add_div] at ho
  linarith only [he,hm,h0,h1,h2,ho]

end GThree
end

end

end

section

/-
This version continues the local G3 work by astra_gb_sniper_1797493070_10_r2
in ChenG3SwitchedUpper6633800/Vaughan.lean, source SHA-256
d8f80bd0c4b06321c738f17c1d3a2d9e1330836626e86cfc279aa52603aab629.

Apache-2.0 adaptations and interfaces from Goldbach-Proofs, Conjectures/Goldbach/
gfhdhytghd at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b
PortWangRefinedExcludedSemiprimeUpper/
  Vaughan.lean
  Order.lean
  Reduction.lean
vege114514 at ea9979e591f37e44d600f4aecd85e29d1fb0379c
SynthTwf5over8CompressedWindowParityReduction/
  PackExpansion.lean, HBTheta.lean, PairComplete.lean, ZeroEstimates.lean
-/

section

open Finset Filter BB.WinBlocks
open Wang2.Pack (Weight clean save)
open ArithmeticFunction (vonMangoldt)
open scoped Classical
noncomputable section
namespace GThree

structure Rect (H L a b c d : ℕ) : Prop where
  ab : a ≤ b
  cd : c ≤ d
  bl : (H:ℝ)^(0.3325:ℝ) ≤ a
  br : (H:ℝ)^(0.3325:ℝ) ≤ c
  tl : (b:ℝ) ≤ (H:ℝ)^(0.6675:ℝ)
  tr : (d:ℝ) ≤ (H:ℝ)^(0.6675:ℝ)
  bot : H ≤ 320000*(a*c)
  top : 1000*(b*d) ≤ 999*L

theorem Rect.flip {H L a b c d : ℕ} (h : Rect H L a b c d) : Rect H L c d a b :=
  ⟨h.cd,h.ab,h.br,h.bl,h.tr,h.tl,by rw [mul_comm c a]; exact h.bot,
   by rw [mul_comm d b]; exact h.top⟩

def exceptional (H : ℕ) := (Ioc 0 H).filter fun n =>
  ∃ m : ℕ, m ∣ n ∧ low H < m ∧ IsPrimePow m ∧ ¬ m.Prime

def tiny (H L : ℕ) := smooth L 0 (low H)
def midTheta (H L : ℕ) := smooth L (low H) (high H) BB.WinCount.thetaWeight
def tailTheta (H L : ℕ) := smooth L (low H) H BB.WinCount.thetaWeight

def m1 (H L : ℕ) := centralLeaf H L .loga * tiny H L (basic .mob)
def m2 (H L : ℕ) :=
  centralLeaf H L .plain * (tiny H L vonMangoldt * tiny H L (basic .mob))
def m3 (H L : ℕ) :=
  centralLeaf H L .mob * (clean L (basic .plain) * tailTheta H L)
def m4 (H L : ℕ) :=
  midTheta H L * (clean L (basic .plain) * big H L (basic .mob))
def w1 (H L : ℕ) := big H L (basic .loga) * tiny H L (basic .mob)
def w2 (H L : ℕ) :=
  big H L (basic .plain) * (tiny H L vonMangoldt * tiny H L (basic .mob))

def model (H L a b : ℕ) :=
  (cut a b (m1 H L) + cut a b (w1 H L)) -
  (cut a b (m2 H L) + cut a b (w2 H L)) +
  (cut a b (m3 H L) + cut a b (m4 H L))

def Piece (H L : ℕ) (F : Weight) : Prop :=
  F = m1 H L ∨ F = m2 H L ∨ F = m3 H L ∨ F = m4 H L ∨
  F = w1 H L ∨ F = w2 H L

def Single (H a b : ℕ) (W : Weight) : Prop :=
  Tame H 3 2 W ∧ ∀ n, W n ≠ 0 → n ∈ Ioc a b

def ThetaBound (J p : ℕ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ L, Site k L → ∀ w : Weight, BB.WinPack.Ready k L J w →
    ∀ a b c d : ℕ, Rect (2^k) L a b c d →
      |action (2^k) L w (smooth L a b BB.WinCount.thetaWeight *
        smooth L c d BB.WinCount.thetaWeight)| ≤ save (2^k) p

end GThree
end

end

section

open Finset Filter BB.WinBlocks
open scoped Classical
noncomputable section
namespace GThree

private def cutoff (H : ℕ) : ℕ := ⌊(H:ℝ)^(0.004:ℝ)⌋₊

private theorem large_square {H n : ℕ} (hH : 1 ≤ H) (hn : n ∈ exceptional H) :
    ∃ t : ℕ, cutoff H < t ∧ t ≤ H ∧ t^2 ∣ n := by
  obtain ⟨hn',m,hm,hlo,hpp,hp⟩ := mem_filter.mp hn
  obtain ⟨hn0,hnH⟩ := mem_Ioc.mp hn'
  obtain ⟨p,k,hp',hk,rfl⟩ := (isPrimePow_nat_iff m).mp hpp
  have hk2 : 2 ≤ k := by
    have hk1 : k ≠ 1 := by
      intro he
      rw [he,pow_one] at hp
      exact hp hp'
    omega
  let t := p^(k/2)
  have hsq : t^2 ∣ n := by
    rw [show t^2 = p^(k/2*2) from (pow_mul p (k/2) 2).symm]
    exact (pow_dvd_pow p (by omega : k/2*2 ≤ k)).trans hm
  have hc : p^k ≤ t^3 := by
    dsimp [t]
    rw [← pow_mul]
    exact pow_le_pow_right₀ hp'.one_le (by omega)
  refine ⟨t, ?_, (Nat.le_of_dvd hn0 ((dvd_pow_self t (by decide : 2 ≠ 0)).trans hsq)).trans hnH, hsq⟩
  rw [cutoff, Nat.floor_lt (by positivity)]
  have h0 : (H:ℝ)^bottom < ((p^k:ℕ):ℝ) :=
    (Nat.floor_lt (by positivity : 0 ≤ (H:ℝ)^bottom)).mp hlo
  have h1 : ((H:ℝ)^(0.004:ℝ))^3 ≤ (H:ℝ)^bottom := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH) (by norm_num [bottom])
  by_contra! he
  have h2 : ((p^k:ℕ):ℝ) ≤ (t:ℝ)^3 := by exact_mod_cast hc
  exact (h1.trans_lt h0).not_ge (h2.trans (pow_le_pow_left₀ (by positivity) he 3))

private def multiples (H i : ℕ) :=
  (Ioc 0 (H / (i+1)^2)).image fun j => (i+1)^2 * j

private theorem exceptional_cover {H : ℕ} (hH : 1 ≤ H) :
    exceptional H ⊆ (Ico (cutoff H) H).biUnion (multiples H) := by
  intro n hn
  obtain ⟨t,hlo,hhi,hd⟩ := large_square hH hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  obtain ⟨hn0,hnH⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  obtain ⟨j,hj⟩ := hd
  subst n
  refine mem_biUnion.mpr ⟨i,mem_Ico.mpr (by omega),mem_image.mpr ⟨j,mem_Ioc.mpr ⟨?_,?_⟩,rfl⟩⟩
  · exact Nat.pos_of_mul_pos_left hn0
  · exact (Nat.le_div_iff_mul_le (by positivity)).mpr ((mul_comm _ _).trans_le hnH)

private theorem multiples_bound (H i : ℕ) (hi : 0 < i) :
    ((multiples H i).card:ℝ) ≤ -((H:ℝ)/(i+1:ℕ)) - -((H:ℝ)/i) := by
  have hcard : (multiples H i).card ≤ H / (i+1)^2 :=
    card_image_le.trans_eq (by rw [Nat.card_Ioc, Nat.sub_zero])
  have hi' : 0 < (i:ℝ) := by exact_mod_cast hi
  calc
    _ ≤ ((H / (i+1)^2:ℕ):ℝ) := by exact_mod_cast hcard
    _ ≤ (H:ℝ) / (((i+1)^2:ℕ):ℝ) := Nat.cast_div_le
    _ ≤ _ := by
      push_cast
      field_simp
      linarith only [Nat.cast_nonneg (α:=ℝ) H]

private theorem card_bound {H : ℕ} (hH : 1 ≤ H) :
    ((exceptional H).card:ℝ) ≤ (H:ℝ)/cutoff H := by
  have h0 : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have h1 : 1 ≤ cutoff H := by
    exact Nat.le_floor (by simpa using Real.one_le_rpow h0 (by norm_num : (0:ℝ) ≤ 0.004))
  have h2 : cutoff H ≤ H := by
    apply Nat.floor_le_of_le
    simpa using Real.rpow_le_rpow_of_exponent_le h0 (by norm_num : (0.004:ℝ) ≤ 1)
  calc
    _ ≤ ((∑ i ∈ Ico (cutoff H) H, (multiples H i).card : ℕ):ℝ) := by
      exact_mod_cast (card_le_card (exceptional_cover hH)).trans card_biUnion_le
    _ = ∑ i ∈ Ico (cutoff H) H, ((multiples H i).card:ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ i ∈ Ico (cutoff H) H, (-((H:ℝ)/(i+1:ℕ)) - -((H:ℝ)/i)) :=
      sum_le_sum fun i hi => multiples_bound H i (h1.trans (mem_Ico.mp hi).1)
    _ = -((H:ℝ)/H) - -((H:ℝ)/cutoff H) := sum_Ico_sub (fun i => -((H:ℝ)/(i:ℕ))) h2
    _ ≤ _ := by linarith only [show 0 ≤ (H:ℝ)/H by positivity]

theorem exceptional_small (p : ℕ) :
    ∀ᶠ k : ℕ in atTop, ((exceptional (2^k)).card : ℝ) ≤ Wang2.Pack.save (2^k) p := by
  have ht : Tendsto (fun k : ℕ => ((2^k:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  have hp : (0:ℝ) < 0.004 := by norm_num
  have hlog := (isLittleO_log_rpow_rpow_atTop (p:ℝ) hp).bound (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [ht.eventually hlog,(tendsto_rpow_atTop hp |>.comp ht).eventually_ge_atTop 2,
    ht.eventually (eventually_gt_atTop 1)] with k hk hk2 hk1
  let H := (2:ℕ)^k
  change (1:ℝ) < H at hk1
  change (2:ℝ) ≤ (H:ℝ)^(0.004:ℝ) at hk2
  change ‖Real.log H ^ (p:ℝ)‖ ≤ 1/2 * ‖(H:ℝ)^(0.004:ℝ)‖ at hk
  have hl := Real.log_pos hk1
  rw [Real.rpow_natCast,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at hk
  refine (card_bound (H:=H) (by dsimp [H]; exact one_le_pow₀ (by decide))).trans ?_
  unfold Wang2.Pack.save
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg H) (pow_pos hl p)
  unfold cutoff
  linarith only [hk,hk2,Nat.lt_floor_add_one ((H:ℝ)^(0.004:ℝ))]

end GThree
end

end

section

open Finset Goldbach.Dyadic2k.HighModulus BB.WinBlocks
open Wang2.Pack (Weight clean clean_apply clean_mul mul_item)
open ArithmeticFunction (vonMangoldt)
open scoped Classical
noncomputable section
namespace GThree

private lemma diff_eval {X Y : Weight} {n : ℕ} : (X - Y) n = X n - Y n := by
  simp [sub_eq_add_neg]

private lemma vaughan_clean (L : ℕ) (X Y : Weight) :
    clean L vonMangoldt =
      Y + clean L (basic .loga) * X - clean L (basic .plain) * (Y * X) +
      (clean L (basic .mob) - X) * (clean L (basic .plain) * (clean L vonMangoldt - Y)) := by
  have hz : clean L (basic .plain) * clean L (basic .mob) = 1 := by
    rw [← clean_mul, basic, basic, ArithmeticFunction.coe_zeta_mul_coe_moebius, clean_one]
  have hl : clean L (basic .plain) * clean L vonMangoldt = clean L (basic .loga) := by
    rw [← clean_mul, basic, basic, ArithmeticFunction.zeta_mul_vonMangoldt]
  rw [← hl]
  linear_combination (Y - clean L vonMangoldt) * hz

variable {H L n : ℕ}

private lemma theta_on_divisors (hn : n ∈ Ioc 0 H) (hgood : n ∉ exceptional H) {d : ℕ}
    (hd : d ∣ n) (hl : low H < d) :
    clean L BB.WinCount.thetaWeight d = clean L vonMangoldt d := by
  rw [clean_apply,clean_apply,BB.WinCount.theta_apply]
  by_cases hp : d.Prime
  · rw [ite_eq_left hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · have h0 : vonMangoldt d = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
      (fun h => hgood (mem_filter.mpr ⟨hn,d,hd,hl,h,hp⟩))
    rw [ite_eq_right hp,h0]

private lemma long_replace (hn : n ∈ Ioc 0 H) (hgood : n ∉ exceptional H) (F : Weight) :
    ((clean L vonMangoldt - tiny H L vonMangoldt) * F) n = (tailTheta H L * F) n := by
  refine BB.WinBlocks.mul_congr fun d hd => ?_
  have hdp := Nat.pos_of_mem_divisors hd
  have hdd := Nat.dvd_of_mem_divisors hd
  have hle := (Nat.le_of_dvd (mem_Ioc.mp hn).1 hdd).trans (mem_Ioc.mp hn).2
  simp only [diff_eval,tiny,tailTheta,smooth,cut_apply,mem_Ioc]
  rcases lt_or_ge (low H) d with h|h
  · rw [ite_eq_right (by omega),ite_eq_left ⟨h,hle⟩,sub_zero,theta_on_divisors hn hgood hdd h]
  · rw [ite_eq_left ⟨hdp,h⟩,ite_eq_right (by omega),sub_self]

variable [R6Large H]

private lemma split_basic (hn : n ∈ Ioc 0 H) (i : Kind) (F : Weight) :
    (clean L (basic i) * F) n =
    (tiny H L (basic i) * F) n + (centralLeaf H L i * F) n + (big H L (basic i) * F) n := by
  rw [← add_apply,← add_apply,← add_mul,← add_mul]
  refine BB.WinBlocks.mul_congr fun d hd => ?_
  have hp := Nat.pos_of_mem_divisors hd
  have hle := (Nat.le_of_dvd (mem_Ioc.mp hn).1 (Nat.dvd_of_mem_divisors hd)).trans
    (mem_Ioc.mp hn).2
  have hcut : low H ≤ high H := Nat.floor_mono (r6_mono (H:=H)
    (show bottom ≤ BB.WinBlocks.top by norm_num [bottom,BB.WinBlocks.top]))
  simp only [tiny,centralLeaf,big,add_apply,smooth,cut_apply,mem_Ioc]
  split_ifs <;> first | omega | ring

omit [R6Large H] in
private lemma small_item {F : Weight} {x : ℕ} (hx : tiny H L F x ≠ 0) :
    (x:ℝ) ≤ (H:ℝ)^bottom :=
  (Nat.cast_le.mpr (mem_Ioc.mp (cut_mem hx).1).2).trans (Nat.floor_le (by positivity))

private lemma tiny_two (hn : (H:ℝ)^(0.3325:ℝ) < n) (X Y : Weight) :
    (tiny H L X * tiny H L Y) n = 0 := by
  by_contra h
  obtain ⟨x,y,rfl,hx,hy⟩ := mul_item h
  refine hn.not_ge (le_trans ?_ (r6_mono (show bottom + bottom ≤ (0.3325:ℝ) by norm_num [bottom])))
  rw [Nat.cast_mul, Real.rpow_add r6_pos]
  exact mul_le_mul (small_item hx) (small_item hy) (by positivity) (by positivity)

private lemma tiny_three (hn : (H:ℝ)^(0.3325:ℝ) < n) (X Y Z : Weight) :
    (tiny H L X * (tiny H L Y * tiny H L Z)) n = 0 := by
  by_contra h
  obtain ⟨x,t,rfl,hx,ht⟩ := mul_item h
  obtain ⟨y,z,rfl,hy,hz⟩ := mul_item ht
  refine hn.not_ge (le_trans ?_ (r6_mono (show bottom + (bottom + bottom) ≤ (0.3325:ℝ)
    by norm_num [bottom])))
  rw [Nat.cast_mul,Nat.cast_mul,Real.rpow_add r6_pos,Real.rpow_add r6_pos]
  exact mul_le_mul (small_item hx)
    (mul_le_mul (small_item hy) (small_item hz) (by positivity) (by positivity))
    (by positivity) (by positivity)

omit [R6Large H] in
private lemma wide_item {F : Weight} {x : ℕ} (hx : big H L F x ≠ 0) :
    (H:ℝ)^BB.WinBlocks.top < (x:ℝ) :=
  (Nat.floor_lt (by positivity)).mp (mem_Ioc.mp (cut_mem hx).1).1

private lemma wide_two (hn : (n:ℝ) ≤ (H:ℝ)^(0.6675:ℝ)) (X F Y : Weight) :
    (big H L X * (F * big H L Y)) n = 0 := by
  by_contra h
  obtain ⟨x,t,rfl,hx,ht⟩ := mul_item h
  obtain ⟨z,y,rfl,hz,hy⟩ := mul_item ht
  have hz1 : 1 ≤ z := Nat.one_le_iff_ne_zero.mpr fun e => hz (by simp [e])
  have hsmall : ((x * y : ℕ):ℝ) ≤ (H:ℝ)^(BB.WinBlocks.top + BB.WinBlocks.top) := by
    refine le_trans ?_ (hn.trans (r6_mono (by norm_num [BB.WinBlocks.top])))
    exact Nat.cast_le.mpr (Nat.mul_le_mul_left x (Nat.le_mul_of_pos_left y hz1))
  rw [Nat.cast_mul,Real.rpow_add r6_pos] at hsmall
  exact hsmall.not_gt (mul_lt_mul_of_pos_of_nonneg (wide_item hx).le (wide_item hy)
    (Real.rpow_pos_of_pos r6_pos _) (by positivity))

private lemma theta_split (hn : n ∈ Ioc 0 H) (F : Weight) :
    (tailTheta H L * F) n =
      (midTheta H L * F) n + (big H L BB.WinCount.thetaWeight * F) n := by
  rw [← add_apply,← add_mul]
  refine BB.WinBlocks.mul_congr fun d hd => ?_
  have hle := (Nat.le_of_dvd (mem_Ioc.mp hn).1 (Nat.dvd_of_mem_divisors hd)).trans
    (mem_Ioc.mp hn).2
  have hcut : low H ≤ high H := Nat.floor_mono (r6_mono (H:=H)
    (show bottom ≤ BB.WinBlocks.top by norm_num [bottom,BB.WinBlocks.top]))
  simp only [tailTheta,midTheta,big,add_apply,smooth,cut_apply,mem_Ioc]
  split_ifs <;> first | omega | ring

private lemma last_piece (hn : n ∈ Ioc 0 H) (hgood : n ∉ exceptional H)
    (hu : (n:ℝ) ≤ (H:ℝ)^(0.6675:ℝ)) :
    ((clean L (basic .mob) - tiny H L (basic .mob)) *
      (clean L (basic .plain) * (clean L vonMangoldt - tiny H L vonMangoldt))) n =
    m3 H L n + m4 H L n := by
  have swap (X Y Z : Weight) : X * (Y * Z) = Z * (Y * X) := by ring
  rw [swap,long_replace hn hgood,swap,sub_mul,diff_eval,split_basic hn]
  rw [swap (big H L (basic .mob)),theta_split hn,wide_two hu]
  unfold m3 m4
  ring

theorem model_eq {H L a b n : ℕ} [R6Large H]
    (hl : (H:ℝ)^(0.3325:ℝ) ≤ a) (hu : (b:ℝ) ≤ (H:ℝ)^(0.6675:ℝ))
    (hn : n ∈ Finset.Ioc 0 H) (hgood : n ∉ exceptional H) :
    BB.WinBlocks.smooth L a b BB.WinCount.thetaWeight n = model H L a b n := by
  by_cases hi : n ∈ Ioc a b
  · have hlow : (H:ℝ)^(0.3325:ℝ) < n := hl.trans_lt (Nat.cast_lt.mpr (mem_Ioc.mp hi).1)
    have htop : (n:ℝ) ≤ (H:ℝ)^(0.6675:ℝ) := (Nat.cast_le.mpr (mem_Ioc.mp hi).2).trans hu
    have hlt : low H < n := (Nat.floor_lt (by positivity)).mpr
      ((r6_mono (show bottom ≤ (0.3325:ℝ) by norm_num [bottom])).trans_lt hlow)
    have ht : tiny H L vonMangoldt n = 0 := by
      rw [tiny,smooth,cut_apply,ite_eq_right (fun h => hlt.not_ge (mem_Ioc.mp h).2)]
    simp only [smooth,model,add_apply,diff_eval,cut_apply,ite_eq_left hi]
    rw [theta_on_divisors hn hgood (dvd_refl n) hlt,
      vaughan_clean L (tiny H L (basic .mob)) (tiny H L vonMangoldt)]
    rw [add_apply,diff_eval,add_apply,ht,last_piece hn hgood htop,
      split_basic hn .loga,split_basic hn .plain,tiny_two hlow,tiny_three hlow]
    unfold m1 m2 w1 w2
    ring
  · simp [smooth,model,cut_apply,hi]

end GThree
end

end

section

open Goldbach.Dyadic2k.HighModulus Finset Filter BB.WinBlocks
open Wang2.Pack (Weight save clean)
open ArithmeticFunction (vonMangoldt)
open scoped Classical
noncomputable section
namespace GThree

private lemma tame_mang (H : ℕ) : Tame H 1 0 vonMangoldt :=
  Wang2.Count.tame_mangoldt H

private lemma tame_theta (H : ℕ) : Tame H 1 0 BB.WinCount.thetaWeight :=
  (tame_mang H).kept Nat.Prime

private lemma tame_smooth {H : ℕ} (L a b : ℕ) {F : Weight}
    (h : Tame H 1 0 F) : Tame H 1 0 (smooth L a b F) :=
  (h.kept _).kept _

theorem theta_single {H L a b : ℕ} (hl : 16 ≤ Real.log H) :
    Single H a b (smooth L a b BB.WinCount.thetaWeight) :=
  ⟨(tame_smooth L a b (tame_theta H)).increase (by linarith) (by decide) (by decide),
    fun _ hn => (cut_mem hn).1⟩

theorem piece_single {H L a b : ℕ} {F : Weight}
    (hl : 16 ≤ Real.log H) (hp : Piece H L F) : Single H a b (cut a b F) := by
  have h : 1 ≤ Real.log H := by linarith
  have tμ := tame_smooth L 0 (low H) (basic_tame h .mob)
  have tΛ := tame_smooth L 0 (low H) (tame_mang H)
  have tU : Tame H 1 0 (clean L (basic .plain)) := (basic_tame h .plain).kept _
  have tb (i : Kind) : Tame H 1 0 (big H L (basic i)) :=
    tame_smooth L (high H) H (basic_tame h i)
  refine ⟨?_,fun _ hn => (cut_mem hn).1⟩
  suffices hm : Tame H 3 2 F from hm.kept _
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ((central_tame h L .loga).mul tμ).increase h (by decide) (by decide)
  · exact (central_tame h L .plain).mul (tΛ.mul tμ)
  · exact (central_tame h L .mob).mul (tU.mul (tame_smooth L (low H) H (tame_theta H)))
  · exact (tame_smooth L (low H) (high H) (tame_theta H)).mul (tU.mul (tb .mob))
  · exact ((tb .loga).mul tμ).increase h (by decide) (by decide)
  · exact (tb .plain).mul (tΛ.mul tμ)

private lemma six {u v x y r s T : ℝ} (hu : |u| ≤ T) (hv : |v| ≤ T)
    (hx : |x| ≤ T) (hy : |y| ≤ T) (hr : |r| ≤ T) (hs : |s| ≤ T) :
    |(u + v) - (x + y) + (r + s)| ≤ 6*T := by
  have hs₁ := (abs_add_le _ _).trans (add_le_add hu hv)
  have hs₂ := (abs_add_le _ _).trans (add_le_add hx hy)
  have hs₃ := (abs_add_le _ _).trans (add_le_add hr hs)
  have hs₄ := (abs_sub _ _).trans (add_le_add hs₁ hs₂)
  exact (abs_add_le _ _).trans ((add_le_add hs₄ hs₃).trans_eq (by ring))

private lemma six_pieces {H L : ℕ} {f : Weight → ℝ} {T : ℝ}
    (hp : ∀ F, Piece H L F → |f F| ≤ T) :
    |(f (m1 H L)+f (w1 H L)) - (f (m2 H L)+f (w2 H L)) +
      (f (m3 H L)+f (m4 H L))| ≤ 6*T := by
  apply six <;> apply hp <;> simp [Piece]

private lemma tame_model {H : ℕ} (hl : 16 ≤ Real.log H) (L a b : ℕ) :
    Tame H 4 2 (model H L a b) := by
  intro n hn
  simp only [model,add_apply,sub_apply]
  refine (six_pieces (H:=H) (L:=L) (f:=fun F => cut a b F n)
    (fun _ hf => (piece_single hl hf).1 n hn)).trans ?_
  have hp : 0 ≤ Real.log H := by linarith
  exact (mul_le_mul_of_nonneg_right (show 6 ≤ Real.log H by linarith)
    (show 0 ≤ (Real.log H)^3*(n.divisors.card:ℝ)^2 by positivity)).trans_eq (by ring)

private lemma good_divisor {H n m : ℕ} (hn : n ∈ Ioc 0 H)
    (hg : n ∉ exceptional H) (hm : m ∈ n.divisors) : m ∉ exceptional H := by
  intro h
  obtain ⟨_,r,hr,hr'⟩ := mem_filter.mp h
  exact hg (mem_filter.mpr ⟨hn,r,hr.trans (Nat.dvd_of_mem_divisors hm),hr'⟩)

private lemma save_six {H : ℕ} (hl : 16 ≤ Real.log H) (p : ℕ) :
    6 * save H (p+4) ≤ save H (p+1) := by
  have h1 : 1 ≤ Real.log H := by linarith
  refine (mul_le_mul_of_nonneg_left (save_mono h1 (by omega : p+2 ≤ p+4))
    (by norm_num : (0:ℝ) ≤ 6)).trans ?_
  refine (mul_le_mul_of_nonneg_right (show 6 ≤ Real.log H by linarith)
    (save_nonneg H (p+2))).trans_eq ?_
  simpa using save_scale (show 0 < Real.log H by linarith) (p+1) 1

theorem reduce (J p : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L, Site k L → ∀ w : Weight, BB.WinPack.Ready k L J w →
      ∀ a b c d, Rect (2^k) L a b c d → ∀ W, Single (2^k) c d W →
        (∀ F, Piece (2^k) L F → |action (2^k) L w (cut a b F * W)| ≤ save (2^k) (p+4)) →
        |action (2^k) L w (smooth L a b BB.WinCount.thetaWeight * W)| ≤ save (2^k) p := by
  filter_upwards [exceptional_small (thinPower (p+1)), logs.eventually_ge_atTop 16,
    dyadic.eventually r6_large] with k hcard hl hh L site w hw a b c d rect W hW hpiece
  have : R6Large (2^k) := hh
  have h1 : 1 ≤ Real.log ((2^k:ℕ):ℝ) := by linarith
  have hF := (tame_smooth L a b (tame_theta (2^k))).mul hW.1
  have hG := (tame_model hl L a b).mul hW.1
  have herr : |action (2^k) L w (smooth L a b BB.WinCount.thetaWeight * W) -
      action (2^k) L w (model (2^k) L a b * W)| ≤ save (2^k) (p+1) := by
    refine sparse site hw hl (hF.increase h1 (by decide) (by decide))
      (hG.increase h1 (by decide) (by decide)) _ hcard ?_
    intro n hn hg
    have hn' : n ∈ Ioc 0 (2^k) :=
      mem_Ioc.mpr ⟨(mem_Ico.mp hn).1,(mem_Ico.mp hn).2.le.trans site.high⟩
    exact BB.WinBlocks.mul_congr fun m hm => model_eq rect.bl rect.tl
      (mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hm,
        (Nat.le_of_dvd (mem_Ioc.mp hn').1 (Nat.dvd_of_mem_divisors hm)).trans
          (mem_Ioc.mp hn').2⟩) (good_divisor hn' hg hm)
  have hmain : |action (2^k) L w (model (2^k) L a b * W)| ≤ save (2^k) (p+1) := by
    simp only [model, add_mul, sub_mul, action_add, action_sub]
    exact (six_pieces (f:=fun F => action (2^k) L w (cut a b F * W)) hpiece).trans
      (save_six hl p)
  simpa only [sub_add_cancel] using (abs_add_le ..).trans
    ((add_le_add herr hmain).trans (save_join (by linarith) p))

end GThree
end

end

end

section

/-
This version continues the local G3 work by astra_gb_sniper_1797493070_10_r2
in ChenG3SwitchedUpper6633800/Long.lean, source SHA-256
46ca91404422f1a4f7f2d4e7dea3206b25f53b772e26363b755027feeea34d13.

Apache-2.0 adaptations and interfaces from Goldbach-Proofs, Conjectures/Goldbach/
gfhdhytghd at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b
PortWangRefinedExcludedSemiprimeUpper/
  Long.lean
vege114514 at ea9979e591f37e44d600f4aecd85e29d1fb0379c
SynthTwf5over8CompressedWindowParityReduction/
  PackExpansion.lean, HBTheta.lean, PairComplete.lean, ZeroEstimates.lean
-/

section

open Goldbach.Dyadic2k.HighModulus Finset Filter BB.WinBlocks
open Wang2.Pack (Weight save Capped)
open ArithmeticFunction (vonMangoldt)
open scoped Classical
noncomputable section
namespace GThree
namespace PairLong

variable {H k L a b c d : ℕ} {V W X : Weight}

private def SmallPart (H L : ℕ) (V : Weight) : Prop :=
  Wang2.Pack.Unit L V ∧ Tame H 5 4 V ∧ Capped H 0.03 V

private theorem tiny_cap (H L : ℕ) (A : Weight) : Capped H bottom (tiny H L A) := by
  intro n hn
  exact ⟨by positivity,(Nat.cast_le.mpr (mem_Ioc.mp (cut_mem hn).1).2).trans
    (Nat.floor_le (by positivity : 0 ≤ (H:ℝ)^bottom))⟩

private theorem split_long [R6Large H] (hl : 1 ≤ Real.log H)
    (h : X = w1 H L ∨ X = w2 H L) :
    ∃ A V : Weight, X = big H L A * V ∧ R3Increasing A ∧ SmallPart H L V := by
  have ht : Tame H 1 0 (tiny H L (basic .mob)) := ((basic_tame hl .mob).kept _).kept _
  have hm := tiny_cap H L (basic .mob)
  rcases h with rfl | rfl
  · refine ⟨basic .loga,tiny H L (basic .mob),rfl,r3_log_increasing,smooth_unit _ _ _ _,
      ht.increase hl (by decide) (by decide),?_⟩
    exact fun n hn => (hm n hn).raise (by norm_num [bottom])
  have hΛ : Tame H 1 0 vonMangoldt := by
    intro n hn
    obtain ⟨hp,hu⟩ := mem_Ioc.mp hn
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,pow_one,pow_zero,mul_one]
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by positivity) (by exact_mod_cast hu))
  have hΛ' : Tame H 1 0 (tiny H L vonMangoldt) := (hΛ.kept _).kept _
  refine ⟨basic .plain,tiny H L vonMangoldt * tiny H L (basic .mob),rfl,r3_zeta_increasing,
    (smooth_unit _ _ _ _).times (smooth_unit _ _ _ _),
    (hΛ'.mul ht).increase hl (by decide) (by decide),?_⟩
  exact fun n hn => ((tiny_cap H L vonMangoldt).times hm n hn).raise (by norm_num [bottom])

private theorem small_sum [R6Large H] (s : R6Slow H k 1) (hv : SmallPart H L V)
    {B : ℝ} {f : ℕ → ℝ} (hf : ∀ v ∈ Ioc 0 H, R6Up H |f v| B) :
    R6Up H |∑ v ∈ Ioc 0 H, V v * f v| (0.03 + (10*r6ι+B)) := by
  let S := (Ioc 0 H).filter fun v => V v ≠ 0
  have he : (∑ v ∈ S, V v * f v) = ∑ v ∈ Ioc 0 H, V v * f v := by
    refine sum_subset (filter_subset _ _) fun v h hn => ?_
    have hz : V v = 0 := not_not.mp (fun he => hn (mem_filter.mpr ⟨h,he⟩))
    rw [hz,zero_mul]
  have hs : R6Up H S.card 0.03 :=
    mass_card fun v h => ⟨(mem_Ioc.mp (mem_filter.mp h).1).1,hv.2.2 v (mem_filter.mp h).2⟩
  rw [← he]
  refine sum_up hs ?_
  intro v h
  have hh := (mem_filter.mp h).1
  rw [abs_mul]
  exact (Tame.power s hv.2.1 (mem_Ioc.mp hh).1 (mem_Ioc.mp hh).2).times (hf v hh)

private def block (H L q a b c d : ℕ) (A B : Weight) (u v : ℕ) : ℝ :=
  ∑ x ∈ Ioc (max (a/u) (high H)) (min (b/u) H), A x * (JointTenth.Box.gate L x *
    ∑ y ∈ Ioc (max (c/v) (high H)) (min (d/v) H),
      B y * (JointTenth.Box.gate L y * hbKernel L q ((u*v)*(x*y))))

private theorem expand (h : Site k L) (hv : SmallPart (2^k) L V) (hw : SmallPart (2^k) L W)
    (hb : b ≤ 2^k) (hd : d ≤ 2^k) (hbd : b*d < L) (a c q : ℕ) (A B : Weight) :
    hbCentered L q (cut a b (big (2^k) L A * V) * cut c d (big (2^k) L B * W)) =
      ∑ u ∈ Ioc 0 (2^k), V u * ∑ v ∈ Ioc 0 (2^k), W v * block (2^k) L q a b c d A B u v := by
  let X := cut a b (big (2^k) L A * V)
  let Y := cut c d (big (2^k) L B * W)
  have hu : Wang2.Pack.Unit L (X * Y) :=
    (unit_kept ((smooth_unit _ _ _ _).times hv.1) _).times
      (unit_kept ((smooth_unit _ _ _ _).times hw.1) _)
  have he (x y : ℕ) (hx : X x ≠ 0) (hy : Y y ≠ 0) : x*y < L :=
    (Nat.mul_le_mul (mem_Ioc.mp (cut_mem hx).1).2 (mem_Ioc.mp (cut_mem hy).1).2).trans_lt hbd
  rw [flat_product (X:=X) (Y:=Y) h hu he]
  unfold X Y big
  rw [unroll_smooth hb]
  simp_rw [fun x => unroll_smooth (a:=c) hd B W (fun y => hbKernel L q (x*y)) (high (2^k)) (2^k) L]
  refine sum_congr rfl fun u _ => congrArg (V u * ·) ?_
  simp only [block,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [show u*x*(v*y) = u*v*(x*y) by ring]
  ring

private theorem tractable [R6Large (2^k)] (s : R6Slow (2^k) k 1) (h : Site k L)
    (hr : Rect (2^k) L a b c d) (hv : SmallPart (2^k) L V) (hw : SmallPart (2^k) L W)
    {A B : Weight} (ha : R3Increasing A) (hb : R3Increasing B) :
    Tractable (2^k) L (cut a b (big (2^k) L A * V) * cut c d (big (2^k) L B * W)) := by
  intro q hq hq' hL hcap
  have ht : ((2^k:ℕ):ℝ) ^ (0.6675:ℝ) ≤ ((2^k:ℕ):ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h.scale.le) (by norm_num :
      (0.6675:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hbd : b*d < L := by
    have := hr.top
    have := h.pos
    omega
  rw [expand h hv hw (Nat.cast_le.mp (hr.tl.trans ht)) (Nat.cast_le.mp (hr.tr.trans ht))
    hbd a c q A B]
  have hc := pair_charge s h.pos h.high hq hq' hcap
  have hp (u v : ℕ) : R6Up (2^k) |block (2^k) L q a b c d A B u v| (31254/100000) :=
    hc.of_le (abs_nonneg _) (JointTenth.Box.double h.pos hq hL (u*v) _ _ _ _
      (min_le_right ..) (min_le_right ..) ha hb)
  exact (small_sum s hv (fun u _ => small_sum s hw (fun v _ => hp u v))).raise
    (by norm_num [r6ι])

end PairLong

theorem long_price (J p : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L, Site k L → ∀ w, BB.WinPack.Ready k L J w →
      ∀ a b c d, Rect H L a b c d → ∀ X Y : Weight,
        (X = w1 H L ∨ X = w2 H L) → (Y = w1 H L ∨ Y = w2 H L) →
        |action H L w (cut a b X * cut c d Y)| ≤ save H p := by
  filter_upwards [dyadic.eventually r6_large,r6_slow 1,logs.eventually_ge_atTop 1,saves p]
    with k hh hs hl he H L h w hw a b c d hr X Y hx hy
  have : R6Large H := hh
  obtain ⟨A,V,rfl,ha,hv⟩ := PairLong.split_long hl hx
  obtain ⟨B,W,rfl,hb,hw'⟩ := PairLong.split_long hl hy
  exact he L J w _ hw (PairLong.tractable hs h hr hv hw' ha hb)

end GThree
end

end

end

section

/- Apache-2.0. Adapted from logtrusoul, Goldbach-Proofs
ff8607e35d06ec684a7780f05b7d294d93a72f90,
Conjectures/Goldbach/Dyadic2kLitHighModulusGhClosure/Part007.lean,
lines 1205–1259. Use the numerical logarithm bound directly. -/

namespace G3Twist
open Dyadic2k.P3star GoldbachSmoothing

theorem prime_sum (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ X : ℕ, 2 ≤ X →
        ‖∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, χ (p : ZMod q) * (Real.log p : ℂ)‖ ≤
          C * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hsharp⟩ := grh_sharp_nonprincipal hGRH
  refine ⟨C + 2, by linarith, ?_⟩
  intro q _ χ hχ X hX
  let L := Real.log (2 * (q : ℝ) * (X : ℝ))
  have hXR : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hlogX : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg _
  have hlogL : Real.log (X : ℝ) ≤ L := Real.log_le_log (by linarith)
    (by nlinarith [mul_nonneg (show (0 : ℝ) ≤ q - 1 by linarith) (show (0 : ℝ) ≤ X by linarith)])
  have hlogNat : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    have hp : (2 : ℝ) ^ Nat.log 2 X ≤ (X : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (show X ≠ 0 by omega)
    have hl := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at hl
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.log 2 X))
      (sub_nonneg.mpr (show (1/2:ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]))]
  have hsqrt : (X.sqrt : ℝ) ≤ Real.sqrt (X : ℝ) := by
    apply (sq_le_sq₀ (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (Nat.cast_nonneg _), pow_two]
    exact_mod_cast Nat.sqrt_le X
  have hpower : ((X.sqrt * Nat.log 2 X : ℕ) : ℝ) * Real.log X ≤
      2 * Real.sqrt (X : ℝ) * L ^ 2 := by
    push_cast
    calc
      _ ≤ Real.sqrt (X : ℝ) * (2 * Real.log X) * Real.log X := by gcongr
      _ = 2 * Real.sqrt (X : ℝ) * Real.log X ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hlogX hlogL 2) (by positivity)
  let A := Finset.range (X + 1)
  have hsplit : (∑ p ∈ A.filter Nat.Prime, χ (p : ZMod q) * (Real.log p : ℂ)) =
      (∑ n ∈ A, twistedCoefficient χ n) -
        ∑ n ∈ A.filter (fun n => ¬ n.Prime), twistedCoefficient χ n := by
    apply eq_sub_of_add_eq
    have heq : (∑ p ∈ A.filter Nat.Prime, χ (p : ZMod q) * (Real.log p : ℂ)) =
        ∑ p ∈ A.filter Nat.Prime, twistedCoefficient χ p := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [twistedCoefficient, Pi.mul_apply, ArithmeticFunction.vonMangoldt_apply_prime
        (Finset.mem_filter.mp hp).2]
    rw [heq]
    exact Finset.sum_filter_add_sum_filter_not A Nat.Prime (twistedCoefficient χ)
  change ‖∑ p ∈ A.filter Nat.Prime, χ (p : ZMod q) * (Real.log p : ℂ)‖ ≤ _
  rw [hsplit]
  calc
    _ ≤ ‖∑ n ∈ A, twistedCoefficient χ n‖ +
        ‖∑ n ∈ A.filter (fun n => ¬ n.Prime), twistedCoefficient χ n‖ := norm_sub_le _ _
    _ ≤ C * Real.sqrt (X : ℝ) * L ^ 2 + 2 * Real.sqrt (X : ℝ) * L ^ 2 := add_le_add (hsharp q χ hχ X hX) ((norm_nonprime_twist_le χ X).trans hpower)
    _ = _ := by dsimp [L]; ring

end G3Twist

end

section

/-
This version continues the local G3 work by astra_gb_sniper_1797493070_10_r2
in ChenG3SwitchedUpper6633800/Medium.lean, source SHA-256
d539a2a56f158de17d1f5f11f96b12de675724d5fa08285b4244f8513785f169.

Apache-2.0 adaptations and interfaces from Goldbach-Proofs, Conjectures/Goldbach/
gfhdhytghd at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b
PortWangRefinedExcludedSemiprimeUpper/
  Medium.lean
  Mix.lean
  BrickAuxBrickShort.lean
vege114514 at ea9979e591f37e44d600f4aecd85e29d1fb0379c
SynthTwf5over8CompressedWindowParityReduction/
  PackExpansion.lean, HBTheta.lean, PairComplete.lean, ZeroEstimates.lean
-/

section

open Goldbach.Dyadic2k.HighModulus Finset Filter BB.WinBlocks
open Wang2.Pack (Weight clean save)
open scoped Classical
noncomputable section
namespace GThree

structure Eligible (H L : ℕ) (X Y : Weight) (f : ℕ → ℂ) : Prop where
  hx : Tame H 1 0 X
  hy : Tame H 1 0 Y
  small : ∀ n, Y n ≠ 0 → (n:ℝ) ≤ r3Y H
  shape : ∀ W i, (H:ℝ)^(0.014:ℝ) ≤ left H W i →
    Interval L (left H W i) (r3Right H W i) (BB.WinBlocks.window H W i X) f
  avoids : ∀ n, X n ≠ 0 → (H:ℝ)^(0.014:ℝ) ≤ n → ∀ p ∈ r3Primes H, ¬p ∣ n

def rest (H M i a b : ℕ) (Y V W : Weight) :=
  shift H M i a b (shift H M i (low H) (high H) Y * V) * W

def Price (H L p : ℕ) (w : Weight) (a b c d : ℕ) (X : Weight) :=
  ∀ V W : Weight, Tame H 2 1 V → Single H c d W →
    |action H L w (cut a b (X*V)*W)| ≤ save H p

def meshPrice (J p : ℕ) : Prop :=
  ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
    ∀ L, Site k L → ∀ w, BB.WinPack.Ready k L J w →
    ∀ a b c d, Rect H L a b c d →
    ∀ X Y f, Eligible H L X Y f → Cancel H (fee J (pay p)) f →
      Price H L p w a b c d (cut (low H) (high H) (X*Y))

end GThree
end

end

section

open Goldbach.Dyadic2k.HighModulus Finset BB.WinBlocks
open Wang2.Pack (Weight)
namespace GThree

variable {H L a b c d M i : ℕ} {X Y V W : Weight} {f : ℕ → ℂ} [hh : R6Large H]

private lemma cell_short (hm : Mesh H M) (he : Eligible H L X Y f)
    (ha : Wang2.Pack.Active (BB.WinBlocks.window H M i X))
    (hb : Wang2.Pack.Active (GThree.rest H M i a b Y V W)) :
    Short H L (left H M i) (BB.WinBlocks.window H M i X) f := by
  obtain ⟨n,hn⟩ := ha
  obtain ⟨m,hv⟩ := hb
  have hh' : 1 < H := by exact_mod_cast hh.large
  have hx := (window_mem hn).1
  have hr := (Wang2.Pack.pos hn).trans_le (mesh_right hh' hm hx).1
  unfold GThree.rest at hv
  obtain ⟨u,_,_,hu,_⟩ := Wang2.Pack.mul_item hv
  obtain ⟨y,_,_,hy,_⟩ := Wang2.Pack.mul_item (shift_mem hr hu).2
  obtain ⟨ht,hy'⟩ := shift_mem hr hy
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mesh_scale hm hx (Wang2.Pack.pos hy') (he.small y hy') ht
  have hleft : (H:ℝ)^(0.014:ℝ) ≤ left H M i :=
    (r6_mono h₃.1).trans_eq (r6_log_eq (by omega : 0 < left H M i))
  refine ⟨h₁,h₂,h₃,⟨_,h₄,he.shape M i hleft⟩,?_,he.hx.kept _⟩
  intro j hj
  obtain ⟨hj₁,hj₂⟩ := window_mem hj
  rw [r3_fiber_Ioc hh',mem_Ioc] at hj₁
  exact he.avoids j hj₂ (hleft.trans (Nat.cast_le.mpr hj₁.1.le))

private lemma cell_body (hL : 0 < L) (hr : Rect H L a b c d) (hm : Mesh H M)
    (hy : Tame H 1 0 Y) (hv : Tame H 2 1 V) (hw : Single H c d W) :
    Body H L (GThree.rest H M i a b Y V W) (BB.WinBlocks.window H M i X) := by
  refine ⟨?_,((((hy.kept _).mul hv).kept _).mul hw.1).increase (by linarith [hm.large])
    (by decide) (by decide)⟩
  intro n m hn hm'
  have hh' : 1 < H := by exact_mod_cast hh.large
  obtain ⟨hnr,hnear⟩ := mesh_right hh' hm (window_mem hn).1
  unfold GThree.rest at hm'
  obtain ⟨u,v,he,hu,hv'⟩ := Wang2.Pack.mul_item hm'
  have hu' := mem_Ioc.mp (shift_mem ((Wang2.Pack.pos hn).trans_le hnr) hu).1
  have hw' := mem_Ioc.mp (hw.2 v hv')
  have hlo := Nat.mul_le_mul hu'.1.le hw'.1.le
  have hhi := Nat.mul_le_mul hu'.2 hw'.2
  have eq : r3Right H M i*u*v = m*r3Right H M i := by rw [← he]; ring
  rw [eq] at hlo hhi
  have hlo' := hr.bot.trans (Nat.mul_le_mul_left 320000 hlo)
  have hhi' := (Nat.mul_le_mul_left 1000 hhi).trans hr.top
  have h₁ := Nat.mul_le_mul_left m hnear
  simp only [show m*(4*r3Right H M i) = 4*(m*r3Right H M i) by ring,
    show m*(5*n)=5*(m*n) by ring] at h₁
  have h₂ := Nat.mul_le_mul_left m hnr
  rw [mul_assoc 400000]
  omega

theorem short_body (hL : 0 < L) (hr : Rect H L a b c d) (hm : Mesh H M)
    (he : Eligible H L X Y f) (hv : Tame H 2 1 V) (hw : Single H c d W)
    (ha : Wang2.Pack.Active (BB.WinBlocks.window H M i X))
    (hb : Wang2.Pack.Active (GThree.rest H M i a b Y V W)) :
    Short H L (left H M i) (BB.WinBlocks.window H M i X) f ∧
      Body H L (GThree.rest H M i a b Y V W) (BB.WinBlocks.window H M i X) :=
  ⟨cell_short hm he ha hb, cell_body hL hr hm he.hy hv hw⟩

end GThree

end

section

open Goldbach.Dyadic2k.HighModulus Finset Filter BB.WinBlocks
open Wang2.Pack (Weight save Active)
open scoped Classical
noncomputable section
namespace GThree

private lemma off_walls {H M a b c d n x : ℕ} (hn : n ∈ Ico 1 H)
    (h : n ∉ walls H M a b c d) (hx : x ∈ n.divisors) :
    x ∉ walls H M a b c d := by
  have step {C : ℕ} (hm : x ∈ r3Wall H M C) : n ∈ r3Wall H M C := by
    obtain ⟨_,y,hy,he⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hn,y,join_dvd hx hy,he⟩
  simp only [walls,mem_union] at h ⊢
  exact fun he => h (he.imp (Or.imp step step) (Or.imp step step))

private lemma with_factor {H M a b c d n : ℕ} {X Y V W : Weight}
    (hH : 1 < H) (hn : n ∈ Ico 1 H) (hw : n ∉ walls H M a b c d) :
    (cut c d (cut a b (X*Y) * V) * W) n = (tiles H M a b c d X Y V * W) n := by
  refine BB.WinBlocks.mul_congr fun x hx => ?_
  have hxn := Nat.le_of_dvd (mem_Ico.mp hn).1 (Nat.dvd_of_mem_divisors hx)
  have hmem : x ∈ Ico 1 H :=
    mem_Ico.mpr ⟨Nat.pos_of_mem_divisors hx,hxn.trans_lt (mem_Ico.mp hn).2⟩
  exact (tiles_match hH hmem (off_walls hn hw hx)).symm

theorem mesh_price (J p : ℕ) : meshPrice J p := by
  filter_upwards [medium_save BB.WinFirst.good J (pay p),site_mesh p,dyadic.eventually r6_large]
    with k hs hm hh H L h w hw a b c d hr X Y f he hc V W hv hW
  have : R6Large H := hh
  let M := meshFor p
  let z := tiles H M (low H) (high H) a b X Y V * W
  let F := cut a b (cut (low H) (high H) (X*Y) * V) * W
  have hl : 64 ≤ Real.log H := hm.large
  have h₁ : Tame H 7 6 F := ((((he.hx.mul he.hy).kept _).mul hv).kept _).mul hW.1
  have h₂ : Tame H 7 6 z := (tame_tiles he.hx he.hy hv).mul hW.1
  have ha : (H:ℝ)^(10/1000:ℝ) ≤ a :=
    (r6_mono (show (10/1000:ℝ) ≤ 0.3325 by norm_num)).trans hr.bl
  have hd : |action H L w F - action H L w z| ≤ save H (p+1) := by
    refine sparse h hw (by linarith) h₁ h₂ _ (walls_card hm
      (edge_floor (by norm_num [bottom] : 14/1000 ≤ bottom))
      (edge_floor (by norm_num [top] : 14/1000 ≤ top))
      (Or.inr ha) (Or.inr (ha.trans (Nat.cast_le.mpr hr.ab)))) (fun n hn hn' => ?_)
    exact with_factor h.scale (Ico_subset_Ico_right h.high hn) hn'
  have ht : |action H L w z| ≤ save H (p+1) := by
    unfold z tiles
    rw [sum_mul,action_sum]
    have hcard : ((range (r3Count H M)).card:ℝ) ≤ (Real.log H)^(M+2) := by
      rw [card_range]
      exact r3_count_le (by linarith) M
    refine sum_save _ _ (by linarith) hcard (fun i _ => ?_)
    let A := window H M i X
    let B := GThree.rest H M i a b Y V W
    rw [cell,mul_assoc]
    change |action H L w (A*B)| ≤ save H (pay p)
    by_cases hA : Active A
    · by_cases hB : Active B
      · obtain ⟨hshort,hbody⟩ := short_body h.pos hr hm he hv hW hA hB
        exact hs L h w hw _ _ _ _ hshort hc hbody
      rw [mul_comm A]
      exact inactive hB
    exact inactive hA
  change |action H L w F| ≤ _
  have hjoin (x y : ℝ) : |x| ≤ |x-y| + |y| := by
    simpa only [sub_add_cancel] using abs_add_le (x-y) y
  exact (hjoin _ _).trans ((add_le_add hd ht).trans (save_join (by linarith) p))

end GThree
end

end

section

open Goldbach.Dyadic2k.HighModulus Finset Filter BB.WinBlocks
open Wang2.Pack (Weight save)
open scoped Classical
noncomputable section
namespace GThree

private lemma near_cut {H j : ℕ} {M : ℝ} {F G : Weight} (a b : ℕ)
    (h : r3Near H M j F G) : r3Near H M j (cut a b F) (cut a b G) := by
  refine ⟨h.1, fun n hn => ?_⟩
  rw [cut_apply, cut_apply]
  split
  · exact h.2 n hn
  · have := h.1
    simp only [abs_zero, implies_true, and_true, and_self]
    positivity

private lemma kind_near {H : ℕ} (hl : 1 ≤ Real.log H) (a b : ℕ) {F V W : Weight}
    (hf : Tame H 1 0 F) (hv : Tame H 2 1 V) (hw : Tame H 3 2 W) :
    r3Near H ((Real.log H)^6) 5 (cut a b (F*V)*W) (cut a b (r3Clean H F*V)*W) := by
  have hp := zero_le_one.trans hl
  have he := r3_clean_near hp (A:=F) (fun n hn => by simpa using hf n hn)
  have ht : r3Near H ((Real.log H)^2) 1 V V :=
    ⟨by positivity, fun n hn => ⟨hv _ hn, hv _ hn, fun _ => rfl⟩⟩
  have hu : r3Near H ((Real.log H)^3) 2 W W :=
    ⟨by positivity, fun n hn => ⟨hw _ hn, hw _ hn, fun _ => rfl⟩⟩
  rw [show (Real.log H)^6 = Real.log H * (Real.log H)^2 * (Real.log H)^3 by ring]
  exact (near_cut a b (he.mul ht)).mul hu

private theorem restored_price (J p : ℕ) (hm : meshPrice J (p+1)) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L, Site k L → ∀ w, BB.WinPack.Ready k L J w →
      ∀ a b c d, Rect H L a b c d → ∀ i : Kind,
        Price H L p w a b c d (r3Clean H (centralLeaf H L i)) := by
  filter_upwards [hm, cancelling_kinds Compressed.zerosOnLine (fee J (pay (p+1))),
    logs.eventually_ge_atTop 2] with k hs hc hl H L h w hw a b c d hr i V W hv hW
  have he : 2 ≤ Real.log H := hl
  have ht : 1 ≤ Real.log H := by linarith
  have hh (f g : ℕ → ℝ) (hf : R4Kind f) (hg : R4Kind g) :
      |action H L w (cut a b (separated H L f g * V)*W)| ≤ save H (p+1) := by
    have hel : Eligible H L (rough H L f) (fine H L g) (r4RoughCoefficient H f) :=
      ⟨rough_tame ht hf L, fine_tame ht hg L, fun _ hy => fine_small hy,
        fun M j _ => window_interval h.scale L M j f,
        fun _ hx _ _ hq => raw_avoids hx hq⟩
    exact hs L h w hw a b c d hr _ _ _ hel (hc f hf) V W hv hW
  have hu : R4Kind r3U := Or.inl rfl
  have hm' : R4Kind r3Mu := Or.inr (Or.inl rfl)
  have hg : R4Kind r3Log := Or.inr (Or.inr rfl)
  have hj := save_mono ht (Nat.le_succ p)
  rw [restore]
  cases i
  · exact (hh _ _ hu hu).trans hj
  · exact (hh _ _ hm' hm').trans hj
  · change |action H L w (cut a b ((_+_)*V)*W)| ≤ _
    rw [add_mul, cut, keep_add, add_mul, action_add]
    exact (abs_add_le ..).trans ((add_le_add (hh _ _ hg hu) (hh _ _ hu hg)).trans
      (save_join he _))

theorem kind_price (J p : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L, Site k L → ∀ w, BB.WinPack.Ready k L J w →
      ∀ a b c d, Rect H L a b c d → ∀ i : Kind, Price H L p w a b c d (centralLeaf H L i) := by
  filter_upwards [restored_price J (p+1) (mesh_price J (p+1+1)), logs.eventually_ge_atTop 16,
    dyadic.eventually r6_large, dyadic.eventually (r3_rare_card (thinPower (p+1)))]
    with k hs hl hh hc H L h w hw a b c d hr i V W hv hW
  have : R6Large H := hh
  have he : 16 ≤ Real.log H := hl
  have ht : 1 ≤ Real.log H := by linarith
  have hnear := kind_near ht a b (central_tame ht L i) hv hW.1
  have h₁ : Tame H 6 5 (cut a b (centralLeaf H L i*V)*W) := fun n hn => (hnear.2 n hn).1
  have h₂ : Tame H 6 5 (cut a b (r3Clean H (centralLeaf H L i)*V)*W) :=
    fun n hn => (hnear.2 n hn).2.1
  have hd := sparse (a:=p+1) h hw hl (h₁.increase ht (by decide) (by decide))
    (h₂.increase ht (by decide) (by decide)) _ hc fun n hn =>
      (hnear.2 n (mem_Ioc.mpr ⟨(mem_Ico.mp hn).1, (mem_Ico.mp hn).2.le.trans h.high⟩)).2.2
  have hu := hs L h w hw a b c d hr i V W hv hW
  exact (by simpa only [H, sub_add_cancel] using
    (abs_add_le _ _).trans ((add_le_add hd hu).trans (save_join (by linarith : 2 ≤ Real.log H) p)))

end GThree
end

end

section

open Goldbach.Dyadic2k.HighModulus Finset Filter BB.WinBlocks
open Wang2.Pack (Weight clean save clean_apply)
open scoped Classical
noncomputable section
namespace GThree

open Dyadic2k.P3star
open private EXBrick.Brick.tiny_prime_bound from Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickShort

variable {H u q j a b : ℕ} {C : ℝ}

private lemma price_character (hC : 0 < C) (hH : 2 ≤ (H:ℝ)) (hl : 0 < Real.log H)
    (hq : 0 < q) (hj : 0 < j) (hb : 2 ≤ b) (hq' : (q:ℝ) ≤ H)
    (hj' : (j:ℝ) ≤ (H:ℝ)^3) (hb' : b ≤ H) (ht : (H:ℝ)^(10/1000:ℝ) ≤ b)
    (hc : (72*C)*(Real.log H)^(u+2) ≤ (H:ℝ)^(5/1000:ℝ)) :
    C * Real.sqrt (b:ℝ) * Real.log (2 * ((q*j:ℕ):ℝ) * b) ^ 2 ≤
      (b:ℝ)/(2*(Real.log H)^u) := by
  have h₁ : 1 ≤ 2*((q*j:ℕ):ℝ)*b := by exact_mod_cast
    (show 1 ≤ 2*(q*j)*b from Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos hq hj))
      (by omega))
  have h₂ : 2*((q*j:ℕ):ℝ)*b ≤ (H:ℝ)^6 := by
    rw [Nat.cast_mul]
    refine (mul_le_mul (mul_le_mul hH (mul_le_mul hq' hj' (by positivity) (by positivity))
      (by positivity) (by positivity)) (Nat.cast_le.mpr hb') (by positivity) (by positivity)).trans_eq ?_
    ring
  have h₃ := Real.log_le_log (zero_lt_one.trans_le h₁) h₂
  rw [Real.log_pow,Nat.cast_ofNat] at h₃
  have h₄ : (72*C)*(Real.log H)^(u+2) ≤ Real.sqrt (b:ℝ) := by
    apply hc.trans
    rw [Real.sqrt_eq_rpow,show (5/1000:ℝ)=(10/1000)*(1/2) by norm_num,
      Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) ht (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ C * Real.sqrt (b:ℝ) * (6*Real.log H)^2 * (2*(Real.log H)^u) := by
      have := Real.log_nonneg h₁
      gcongr
    _ = (72*C)*(Real.log H)^(u+2) * Real.sqrt (b:ℝ) := by rw [pow_add];ring
    _ ≤ Real.sqrt (b:ℝ)*Real.sqrt (b:ℝ) := mul_le_mul_of_nonneg_right h₄ (by positivity)
    _ = _ := Real.mul_self_sqrt (by positivity)

private def thetaC (n : ℕ) : ℂ := BB.WinCount.thetaWeight n

private lemma thetaC_sum {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) :
    (∑ n ∈ range (X+1), thetaC n * χ (n : ZMod q)) =
      ∑ p ∈ (range (X+1)).filter Nat.Prime, χ (p : ZMod q) * (Real.log p : ℂ) := by
  rw [sum_filter]
  refine sum_congr rfl fun n _ => ?_
  rw [thetaC, BB.WinCount.theta_apply]
  split <;> simp [mul_comm]

private lemma thetaC_cancel (u : ℕ) :
    ∀ᶠ k : ℕ in atTop, Cancel (2^k) u thetaC := by
  obtain ⟨C,hC,h⟩ := G3Twist.prime_sum Compressed.zerosOnLine
  filter_upwards [casting.eventually_ge_atTop 2,logs.eventually_gt_atTop 0,
    casting.eventually ((tendsto_rpow_atTop (by norm_num : 0 < (10/1000:ℝ))).eventually_ge_atTop 2),
    casting.eventually (abl_eventually_logPower_mul_le_rpow u (C:=1) (by norm_num)
      (η:=1) (by norm_num)),casting.eventually (abl_eventually_logPower_mul_le_rpow
      (u+2) (C:=72*(2*C)) (by positivity) (η:=5/1000) (by norm_num))]
    with k hh hl ht hr hs q _ χ hχ hq j a b hj hj' ha hab hb
  have h₂ : 2 ≤ a := by exact_mod_cast ht.trans ha
  have hu : (q:ℝ) ≤ ((2^k:ℕ):ℝ) := hq.trans (by simpa only [one_mul,Real.rpow_one] using hr)
  have : NeZero (q*j) := ⟨(Nat.mul_pos (NeZero.pos q) hj).ne'⟩
  have hc := mt (DirichletCharacter.changeLevel_eq_one_iff (χ:=χ) (dvd_mul_right q j)).mp hχ
  have he : Ioc a b = Ico (a+1) (b+1) := by
    ext n
    rw [mem_Ioc,mem_Ico]
    omega
  rw [← sum_changeLevel_natCast,he,sum_Ico_eq_sub _ (Nat.succ_le_succ hab),thetaC_sum,thetaC_sum]
  refine (norm_sub_le _ _).trans ((add_le_add (h _ _ hc b (h₂.trans hab)) (h _ _ hc a h₂)).trans ?_)
  have hp : 0 < 2*C := by positivity
  have h₁ := price_character hp hh hl (NeZero.pos q) hj h₂ hu hj' (hab.trans hb) ha hs
  have h₃ := price_character hp hh hl (NeZero.pos q) hj (h₂.trans hab) hu hj' hb
    (ha.trans (Nat.cast_le.mpr hab)) hs
  have h₄ := h₁.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (by positivity))
  linarith only [h₃,h₄]

private lemma thetaC_eligible : ∀ᶠ k : ℕ in atTop, ∀ L,
    Eligible (2^k) L (clean L BB.WinCount.thetaWeight) 1 thetaC := by
  filter_upwards [logs.eventually_ge_atTop 1, (Real.tendsto_log_atTop.comp logs).eventually_ge_atTop 1000,
    dyadic.eventually r6_large,dyadic.eventually_gt_atTop 1] with k hl ht hh hH L
  have : R6Large (2^k) := hh
  have hr : 1 < ((2^k:ℕ):ℝ) := by exact_mod_cast hH
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hm : Tame (2^k) 1 0 ArithmeticFunction.vonMangoldt :=
      Wang2.Count.tame_mangoldt (2^k)
    exact (hm.kept Nat.Prime).kept (Nat.Coprime L)
  · intro n _
    rw [ArithmeticFunction.one_apply, pow_one, pow_zero, mul_one]
    split
    · simpa using hl
    · simpa using Real.log_natCast_nonneg (2^k)
  · intro n hn
    have he : n = 1 := by
      by_contra hne
      exact hn (ArithmeticFunction.one_apply_ne hne)
    rw [he,Nat.cast_one]
    exact Real.one_le_rpow hr.le (by norm_num)
  · intro W i _ n
    simp only [window_apply,r3_fiber_Ioc hH,clean_apply,hbMasked,thetaC,
      Nat.coprime_comm (m:=n),left,mem_Ioc]
    split_ifs <;> simp
  · intro n hn hb p hp hd
    have hnp : n.Prime := by
      by_contra hnp
      simp [clean_apply, BB.WinCount.theta_apply, hnp] at hn
    have heq := (Nat.prime_dvd_prime_iff_eq (Nat.mem_primesLE.mp hp).2 hnp).mp hd
    have hc := ((Nat.cast_le (α:=ℝ)).mpr (Nat.mem_primesLE.mp hp).1).trans
      (EXBrick.Brick.tiny_prime_bound ht)
    rw [heq] at hc
    exact (Real.rpow_lt_rpow_of_exponent_lt hr (by norm_num : (1:ℝ)/1000000 < 0.014)).not_ge
      (hb.trans hc)

theorem prime_price (J p : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L, Site k L → ∀ w, BB.WinPack.Ready k L J w →
      ∀ a b c d, Rect H L a b c d →
        Price H L p w a b c d (midTheta H L) := by
  filter_upwards [mesh_price J p, thetaC_eligible, thetaC_cancel (fee J (pay p))]
    with k hm he hf H L hL w hw a b c d hrect
  simpa only [midTheta,smooth,mul_one] using
    hm L hL w hw a b c d hrect _ _ _ (he L) hf

end GThree
end

end

end

section

/-
This version continues the local G3 work by astra_gb_sniper_1797493070_10_r2
in ChenG3SwitchedUpper6633800/Bill.lean, source SHA-256
78096a152791a78077d8f93258b4791202123f9218dda21d81f5a3308d53ad78.

Apache-2.0 adaptations and interfaces from Goldbach-Proofs, Conjectures/Goldbach/
gfhdhytghd at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b
PortWangRefinedExcludedSemiprimeUpper/
  Bilinear.lean
  Core.lean
  Unweight.lean
vege114514 at ea9979e591f37e44d600f4aecd85e29d1fb0379c
SynthTwf5over8CompressedWindowParityReduction/
  PackExpansion.lean, HBTheta.lean, PairComplete.lean, ZeroEstimates.lean
-/

section

open Filter BB.WinBlocks
open Wang2.Pack (Weight clean)
open Wang2.Pack (save)
namespace GThree

theorem theta_of_pieces (J p : ℕ)
    (h : ∀ᶠ k : ℕ in atTop, ∀ L, Site k L → ∀ w, BB.WinPack.Ready k L J w →
      ∀ a b c d, Rect (2^k) L a b c d → ∀ F G, Piece (2^k) L F → Piece (2^k) L G →
        |action (2^k) L w (cut a b F * cut c d G)| ≤ save (2^k) (p+8)) :
    ThetaBound J p := by
  filter_upwards [h,reduce J p,reduce J (p+4),
    logs.eventually_ge_atTop 16] with k hb h₁ h₂ hl L site w hw a b c d rect
  refine h₁ L site w hw a b c d rect _ (theta_single hl) fun F hF => ?_
  rw [mul_comm]
  refine h₂ L site w hw c d a b rect.flip _ (piece_single hl hF) fun G hG => ?_
  rw [mul_comm]
  exact hb L site w hw a b c d rect F G hF hG

private lemma priced_or_long {H L p a b c d : ℕ} {w F W : Weight}
    (hl : 16 ≤ Real.log H) (hp : Piece H L F) (hw : Single H c d W)
    (hk : ∀ i : Kind, Price H L p w a b c d (centralLeaf H L i))
    (ht : Price H L p w a b c d (midTheta H L)) :
    (F = w1 H L ∨ F = w2 H L) ∨
      |action H L w (cut a b F * W)| ≤ save H p := by
  have h : 1 ≤ Real.log H := by linarith
  have tμ := GThree.tame_smooth L 0 (low H) (basic_tame h .mob)
  have tΛ := GThree.tame_smooth L 0 (low H) (GThree.tame_mang H)
  have tU : Tame H 1 0 (clean L (basic .plain)) := (basic_tame h .plain).kept _
  rcases hp with rfl | rfl | rfl | rfl | hlong
  · exact .inr (hk .loga _ _ (tμ.increase h (by decide) (by decide)) hw)
  · exact .inr (hk .plain _ _ (tΛ.mul tμ) hw)
  · exact .inr (hk .mob _ _ (tU.mul (GThree.tame_smooth L (low H) H (GThree.tame_theta H))) hw)
  · exact .inr (ht _ _ (tU.mul (GThree.tame_smooth L (high H) H (basic_tame h .mob))) hw)
  · exact .inl hlong

theorem theta_bound (J p : ℕ) : ThetaBound J p := by
  apply theta_of_pieces
  filter_upwards [kind_price J (p+8), prime_price J (p+8), long_price J (p+8),
    logs.eventually_ge_atTop 16] with k hk ht hw hl L s w h a b c d r F G hF hG
  have hlog : 16 ≤ Real.log ((2^k:ℕ):ℝ) := hl
  rcases priced_or_long hlog hF (piece_single hlog hG)
      (hk L s w h a b c d r) (ht L s w h a b c d r) with h1 | h1
  · rcases priced_or_long hlog hG (piece_single hlog hF)
        (hk L s w h c d a b r.flip) (ht L s w h c d a b r.flip) with h2 | h2
    · exact hw L s w h a b c d r F G h1 h2
    · rw [mul_comm]; exact h2
  · exact h1

end GThree

end
open EXBrick Filter
namespace GThree
def HighBill (J a : ℕ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ L, BB.Blocks.Site k L →
    ∀ b : Brick 2, b.Valid (2^k) → Balanced b (2^k) → Inner b (2^k) L →
    ∀ w : Wang2.Pack.Weight, BB.WinPack.Ready k L J w →
    |b.bill (2^k) L w| ≤ Wang2.Pack.save (2^k) a

end GThree

section

open Finset Filter EXBrick BB.WinBlocks Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Weight assess save)
open scoped Classical
noncomputable section
namespace GThree

variable {a b c d k L H : ℕ} {C : ℝ}

private theorem abel_weight (f g : ℕ → ℝ) (hab : a ≤ b)
    (hg : AntitoneOn g (Set.Ici a)) (hn : 0 ≤ g b)
    (h : ∀ u, a ≤ u → u ≤ b → |∑ x ∈ Ioc a u, f x| ≤ C) :
    |∑ x ∈ Ioc a b, g x * f x| ≤ g a * C := by
  let S := fun u => ∑ x ∈ Ioc a u, f x
  let T := fun u => ∑ x ∈ Ioc a u, g x * f x
  have err (u : ℕ) (hu : a ≤ u) (hub : u ≤ b) :
      |T u - g u * S u| ≤ (g a - g u) * C := by
    induction u, hu using Nat.le_induction with
    | base => simp [S,T,Finset.Ioc_self]
    | succ u hu ih =>
      have huv := (Nat.le_succ u).trans hub
      have he : T (u+1) - g (u+1) * S (u+1) =
          T u - g u * S u + (g u - g (u+1)) * S u := by
        unfold T S
        rw [sum_Ioc_succ_top hu, sum_Ioc_succ_top hu]
        ring
      have hdiff : 0 ≤ g u - g (u+1) :=
        sub_nonneg.mpr (hg hu (Nat.le_succ_of_le hu) (Nat.le_succ _))
      rw [he]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hdiff]
      exact (add_le_add (ih huv) (mul_le_mul_of_nonneg_left (h u hu huv) hdiff)).trans_eq
        (by ring)
  change |T b| ≤ _
  calc
    _ = |(T b - g b * S b) + g b * S b| := by rw [sub_add_cancel]
    _ ≤ |T b - g b * S b| + |g b * S b| := abs_add_le _ _
    _ ≤ (g a - g b) * C + g b * C := by
      rw [abs_mul, abs_of_nonneg hn]
      exact add_le_add (err b hab le_rfl) (mul_le_mul_of_nonneg_left (h b hab le_rfl) hn)
    _ = _ := by ring

private theorem remove_log (ha : 4 ≤ a) (hab : a ≤ b) (f : ℕ → ℝ)
    (h : ∀ u, a ≤ u → u ≤ b → |∑ x ∈ EXBrick.segment L a u, Real.log x * f x| ≤ C) :
    |∑ x ∈ EXBrick.segment L a b, f x| ≤ C := by
  have hlo {x : ℕ} (hx : a ≤ x) : 1 ≤ Real.log x := by
    have h4 : 1 ≤ Real.log 4 := by rw [Real.log_four_eq]; linarith [Real.log_two_gt_d9]
    exact h4.trans (Real.log_le_log (by norm_num) (by exact_mod_cast ha.trans hx))
  have hpos {x : ℕ} (hx : a ≤ x) : 0 < Real.log x := lt_of_lt_of_le zero_lt_one (hlo hx)
  let g := fun x : ℕ => 1 / Real.log x
  let v := fun x : ℕ => if x.Prime ∧ L.Coprime x then Real.log x * f x else 0
  have hg : AntitoneOn g (Set.Ici a) := by
    intro u hu z _ huz
    change a ≤ u at hu
    exact one_div_le_one_div_of_le (hpos hu)
      (Real.log_le_log (by exact_mod_cast (show 0 < u by omega)) (by exact_mod_cast huz))
  have h' (u : ℕ) (hu : a ≤ u) (hub : u ≤ b) : |∑ x ∈ Ioc a u, v x| ≤ C := by
    simpa only [EXBrick.segment, sum_filter, v] using h u hu hub
  have hga : g a ≤ 1 := by
    simpa only [one_div_one] using one_div_le_one_div_of_le zero_lt_one (hlo le_rfl)
  have hC := (abs_nonneg _).trans (h b hab le_rfl)
  have he : (∑ x ∈ EXBrick.segment L a b, f x) = ∑ x ∈ Ioc a b, g x * v x := by
    rw [EXBrick.segment, sum_filter]
    refine sum_congr rfl fun x hx => ?_
    have hne := (hpos (mem_Ioc.mp hx).1.le).ne'
    dsimp only [g,v]
    split
    · field_simp
    · rw [mul_zero]
  rw [he]
  exact (abel_weight v g hab hg (one_div_nonneg.mpr (hpos hab).le) h').trans
    (mul_le_of_le_one_left hC hga)

private theorem theta_sum (hb : b ≤ H) (L : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ Ioc 0 H, smooth L a b BB.WinCount.thetaWeight x * f x) =
      ∑ x ∈ EXBrick.segment L a b, Real.log x * f x := by
  rw [outer_smooth hb, EXBrick.segment, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [BB.WinCount.theta_apply, JointTenth.Box.gate]
  simp only [show x.Coprime L = L.Coprime x from
    propext Nat.coprime_comm]
  by_cases hp : x.Prime <;> by_cases hc : L.Coprime x <;> simp [hp,hc]

private def kernel (H L : ℕ) (w : Weight) (x y : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 H, w q * hbKernel L q (x*y)

private theorem action_double (s : Site k L) (hb : b ≤ 2^k) (hd : d ≤ 2^k)
    (ht : b*d < L) (w : Weight) :
    action (2^k) L w (smooth L a b BB.WinCount.thetaWeight * smooth L c d BB.WinCount.thetaWeight) =
      ∑ x ∈ EXBrick.segment L a b, Real.log x *
        ∑ y ∈ EXBrick.segment L c d, Real.log y * kernel (2^k) L w x y := by
  have hu := (smooth_unit L a b BB.WinCount.thetaWeight).times (smooth_unit L c d BB.WinCount.thetaWeight)
  have hi (x y : ℕ) (hx : smooth L a b BB.WinCount.thetaWeight x ≠ 0)
      (hy : smooth L c d BB.WinCount.thetaWeight y ≠ 0) : x*y < L :=
    (Nat.mul_le_mul (mem_Ioc.mp (cut_mem hx).1).2 (mem_Ioc.mp (cut_mem hy).1).2).trans_lt ht
  unfold action assess
  simp_rw [flat_product s hu hi, theta_sum (a:=a) hb, theta_sum (a:=c) hd]
  simp only [kernel, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun q _ => ?_
  ring

private theorem bill_double (B : Brick 2) (H L : ℕ) (w : Weight) :
    B.bill H L w =
      ∑ x ∈ EXBrick.segment L (B.lo 0) (B.hi 0), ∑ y ∈ EXBrick.segment L (B.lo 1) (B.hi 1),
        kernel H L w x y := by
  unfold Brick.bill assess Brick.err
  simp only [mul_sum]
  rw [sum_comm]
  conv_rhs => rw [← sum_product']
  refine sum_bij (fun z _ => (z 0,z 1)) ?_ ?_ ?_ ?_
  · intro z hz
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mp hz 0,Fintype.mem_piFinset.mp hz 1⟩
  · intro z _ u _ he
    funext j
    fin_cases j
    · exact (Prod.mk.inj he).1
    · exact (Prod.mk.inj he).2
  · rintro ⟨x,y⟩ hxy
    refine ⟨![x,y], Fintype.mem_piFinset.mpr fun j => ?_,rfl⟩
    fin_cases j
    · exact (mem_product.mp hxy).1
    · exact (mem_product.mp hxy).2
  · intro z _
    rw [EXBrick.val, Fin.prod_univ_two]
    rfl

private theorem remove_both (ha : 4 ≤ a) (hc : 4 ≤ c) (hab : a ≤ b) (hcd : c ≤ d)
    (f : ℕ → ℕ → ℝ) (h : ∀ u, a ≤ u → u ≤ b → ∀ v, c ≤ v → v ≤ d →
      |∑ x ∈ EXBrick.segment L a u, Real.log x * ∑ y ∈ EXBrick.segment L c v, Real.log y * f x y| ≤ C) :
    |∑ x ∈ EXBrick.segment L a b, ∑ y ∈ EXBrick.segment L c d, f x y| ≤ C := by
  apply remove_log ha hab
  intro u hua hub
  simp only [mul_sum]
  rw [sum_comm]
  apply remove_log hc hcd
  intro v hvc hvd
  refine le_trans (le_of_eq ?_) (h u hua hub v hvc hvd)
  apply congrArg abs
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

theorem unweight (J p : ℕ) (h : ThetaBound J p) : HighBill J p := by
  have hl : ∀ᶠ k : ℕ in atTop, (4:ℝ) ≤ ((2^k:ℕ):ℝ)^(0.3325:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.3325)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt
        (by decide : 1 < (2:ℕ))))).eventually_ge_atTop 4
  unfold ThetaBound at h
  unfold HighBill
  filter_upwards [h,hl] with k hk h4 L s B hb hB hinner w hw
  have ha (j : Fin 2) : 4 ≤ B.lo j := by exact_mod_cast h4.trans (hB.lower j)
  have hbot := hinner.bot
  have htop := hinner.top
  rw [EXBrick.val, Fin.prod_univ_two] at hbot htop
  rw [bill_double]
  apply remove_both (ha 0) (ha 1) (hb.ord 0) (hb.ord 1)
  intro u hua hub v hvc hvd
  have hu : 1000*(u*v) ≤ 999*L :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul hub hvd)).trans htop
  have hs := s.pos
  have hr : Rect (2^k) L (B.lo 0) u (B.lo 1) v :=
    ⟨hua,hvc,hB.lower 0,hB.lower 1,(Nat.cast_le.mpr hub).trans (hB.upper 0),
      (Nat.cast_le.mpr hvd).trans (hB.upper 1),hbot,hu⟩
  have ws : Site k L := ⟨s.even,s.low,s.high,s.big⟩
  have hh := hk L ws w hw _ _ _ _ hr
  rw [action_double ws (hub.trans (hb.le 0)) (hvd.trans (hb.le 1)) (by omega)] at hh
  exact hh

end GThree
end

end

end

section

/-
Apache-2.0 adaptation from gfhdhytghd, Goldbach-Proofs,
685f375c964fea0d1fdcc0638ef9dc3d42e0d15b,
Conjectures/Goldbach/PortWangRefinedExcludedSemiprimeUpper/BrickAuxLowCert.lean.
Use almost all of the available low level in the two boundary strips.
-/
section
open private EXBrick.upper_point EXBrick.upper_small from
  Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxLowCert
open Finset Filter Dyadic2k.RI WangSieve
open Wang2.Pack (Weight Capped Small)
open BB.Blocks (Site)
noncomputable section

namespace EXBrick

private lemma tight_ratio :
    ∀ᶠ N : ℕ in atTop, densityRatio 0.1649999 N * (upperThree + 0.0000001) ≤ 8.08083 := by
  apply ((densityRatio_tendsto (by norm_num : (0:ℝ) < 0.1649999) (by norm_num)).mul_const
    (upperThree + 0.0000001)).eventually_le_const
  have h : densityLimit 0.1649999 * upperThree = 40000000/4949997 := by
    rw [densityLimit, upperThree, Real.exp_neg]
    field_simp
    norm_num
  have he : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  have hd : densityLimit 0.1649999 ≤ 12.5 := by
    rw [densityLimit, div_le_iff₀ (by norm_num)]
    linarith only [he]
  linarith

private lemma tight_mass :
    ∀ᶠ N : ℕ in atTop,
      oddTotientMass ⌊(N:ℝ)^(0.495:ℝ)⌋₊
        (rosserArithmeticWeight (primeSet 0.1649999 N) ⌊(N:ℝ)^(0.495:ℝ)⌋₊ true) ≤
        8.08083 * brPrice N := by
  filter_upwards [tight_ratio, band_upper_mass (by norm_num : (0:ℝ) < 0.1649999)
    (by norm_num : (0.1649999:ℝ) * 3 < 0.495) (by norm_num : (0:ℝ) < 0.0000001),
    eventually_gt_atTop 1] with N hratio hmass hN
  have hset : WangSieve.band 0 0.1649999 N = primeSet 0.1649999 N := by
    ext p
    rw [band_mem, primeSet_mem, Real.rpow_zero]
    exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩,
      fun h => ⟨h.1,h.2.1,h.2.2.1, by exact_mod_cast h.1.one_lt,h.2.2.2⟩⟩
  specialize hmass 0
  rw [hset] at hmass
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hs : 0 < sing N := by linarith [sing_half N]
  refine hmass.trans ?_
  calc
    _ = (densityRatio 0.1649999 N * (upperThree + 0.0000001)) * brPrice N := by
      unfold densityRatio brPrice
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio (div_nonneg hs.le hl.le)

theorem tight_low_cert :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L →
      ∃ w : Weight, Cert k L w 8.08083 ∧ Capped (2^k) 0.49993 w := by
  filter_upwards [point_hit, eventually_on_block tight_mass,
    eventually_on_block (cut_level (by norm_num : (0:ℝ) ≤ 0.1649999) zero_lt_one
      (by norm_num : (0.1649999:ℝ) * 1 < 0.495)),
    eventually_on_block ((floor_power_tendsto (by norm_num : (0:ℝ) < 0.495)).eventually_ge_atTop 2)]
    with k htest hm hcut hlev L s
  let P := primeSet 0.1649999 L
  let D := ⌊(L:ℝ)^(0.495:ℝ)⌋₊
  let w := rosserArithmeticWeight P D true
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ Odd p :=
    ⟨(primeSet_mem.mp hp).1, (primeSet_mem.mp hp).2.1⟩
  have hd (p : ℕ) (hp : p ∈ P) : p < D := by
    have hu := hcut L s.low
    rw [div_one, Real.rpow_one] at hu
    exact (Nat.cast_lt (α := ℝ)).mp ((primeSet_mem.mp hp).2.2.2.trans_lt hu)
  have hU : Wang2.Pack.Unit L w :=
    fun _ h => prime_support_coprime (S:=P) (fun _ hp => (primeSet_mem.mp hp).2.2.1)
      (fun _ hv => (rosserArithmeticWeight_support P D true hP hv).2.2.2) h
  have hH : (1:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast s.scale.le
  have he : (L:ℝ)^(0.495:ℝ) ≤ ((2^k:ℕ):ℝ)^(0.495:ℝ) :=
    Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr s.high) (by norm_num)
  have hcap (u : ℝ) (hu : 0.495 ≤ u) : Capped (2^k) u w := by
    intro n hn
    have ht : n < D := (rosserArithmeticWeight_support P D true hP hn).2.2.1
    exact ⟨by positivity, (Nat.cast_le.mpr ht.le).trans
      ((Nat.floor_le (by positivity)).trans
        (he.trans (Real.rpow_le_rpow_of_exponent_le hH hu)))⟩
  obtain ⟨hp,h1⟩ := EXBrick.upper_point (fun p hp => (hP p hp).1) hd (hlev L s.low)
  obtain ⟨hpos,hhit⟩ := htest L s w (hcap _ (by norm_num)) hp h1
  refine ⟨w, ⟨hU,EXBrick.upper_small P D,hpos,hhit,?_⟩,hcap _ (by norm_num)⟩
  have hD : D ≤ 2^k := Nat.floor_le_of_le (he.trans
    ((Real.rpow_le_rpow_of_exponent_le hH (by norm_num : (0.495:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)))
  rw [BB.Count.Price, oddMass_extend hD (rosser_support hP le_rfl)]
  exact hm L s.low

end EXBrick
end

end

end

section

/-
This version continues the local G3 work by astra_gb_sniper_1797493070_10_r2
in ChenG3SwitchedUpper6633800/Price.lean, source SHA-256
c911ae3febbead85d247c21b5caa50421659aba2c96e311f7d8c4f69a6f4aa29.

Apache-2.0 adaptations and interfaces from Goldbach-Proofs, Conjectures/Goldbach/
gfhdhytghd at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b
PortWangRefinedExcludedSemiprimeUpper/
  Outcome.lean, BrickAuxBrickChar.lean, BrickAuxBrickLow.lean
vege114514 at ea9979e591f37e44d600f4aecd85e29d1fb0379c
SynthTwf5over8CompressedWindowParityReduction/
  PackExpansion.lean, HBTheta.lean, PairComplete.lean, ZeroEstimates.lean
-/

/- BrickAuxBrickChar -/
section

/-!
The lift of the character to the product modulus and logarithm comparison
follow BB.Count in PortWangSieveSbbSameBandPairLowerPremise.HBCharacter and
JointTenth.Pairs in RoughSemiprimeJointTenth.ProductCount, using logtrusoul's
character estimates in Dyadic2kLitHighModulusGhClosure.Part007 (Apache-2.0).
The full product of side lengths is controlled before taking the square root.
-/
open Finset Filter Goldbach.Dyadic2k.HighModulus BB.Blocks
open scoped Classical
noncomputable section
open private EXBrick.Brick.char_bound_grh from
  Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickChar
namespace EXBrick.Brick

theorem near_low_character (hgrh : DirichletGRH) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L → ∀ {r : ℕ}, r ≤ 11 →
      ∀ b : Brick r, b.Valid (2^k) → ∀ {d : ℕ} [NeZero d], d ≤ 2^k →
      ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ q ∈ b.points L, χ (val q : ZMod d)‖ ≤ ((2^k : ℕ):ℝ)^(0.50002:ℝ) := by
  obtain ⟨C,hC,h⟩ := EXBrick.Brick.char_bound_grh hgrh
  filter_upwards [h, casting.eventually (abl_eventually_logPower_mul_le_rpow
    22 hC (η:=0.00002) (by norm_num))] with k h₁ h₂ L s r hr b hb d _ hd χ hχ
  refine (h₁ s hr hb d hd χ hχ).trans ?_
  rw [mul_right_comm, show (0.50002:ℝ) = 0.00002 + 1/2 by norm_num,
    Real.rpow_add (by positivity), Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_right h₂ (by positivity)

end EXBrick.Brick
end

end

/- BrickAuxBrickLow -/
section

/-!
Small moduli for a full prime rectangle. The orthogonality calculation and
the summation over the modulus support adapt our previous
PortWangSieveSbbSameBandPairLowerPremise.HBLow (HBCharacter and HBLow).
The former follows logtrusoul's
Dyadic2kLitHighModulusRemainingFreqBound.SubrootBilinear, the latter
WeakChenLi2026S2SieveLower.LongFactors, goldbach-proofs
64cc7901a8629e7d3865e45143b165b6924d9e6c, Apache-2.0.
The kernel is evaluated at the product of every tuple, without imposing
an upper bound by the target.
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter
open Wang2.Pack (Weight Small Capped save)
open BB.Blocks
open scoped Classical
noncomputable section
open private EXBrick.Brick.err_le from
  Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickLow
namespace EXBrick.Brick

theorem near_low_sum (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L →
      ∀ {r : ℕ}, r ≤ 11 → ∀ b : Brick r, b.Valid (2^k) →
      ∀ w : Weight, Wang2.Pack.Unit L w → Small 1 w → Capped (2^k) 0.49993 w →
        (∑ d ∈ Icc 1 (2^k), |w d * b.err L d|) ≤ save (2^k) a := by
  filter_upwards [near_low_character LFunction_eq_zero_re, dyadic.eventually r6_large,r6_slow 1,logs.eventually_ge_atTop 1,
    casting.eventually (abl_eventually_logPower_mul_le_rpow a (C:=1)
      (by norm_num) (η:=0.00002) (by norm_num))]
    with k hχ hh hs hl hap L s r hr b hb w hu hz hw
  let H := (2^k:ℕ)
  have : R6Large H := hh
  have he : 0 < Real.log H := zero_lt_one.trans_le hl
  have hv : R6Up H (Real.log H ^ a) 0.00002 := ⟨by positivity,by simpa only [one_mul] using hap⟩
  let S := (Icc 1 H).filter fun d => w d ≠ 0
  let f (d : ℕ) := |w d * b.err L d|
  have heq : (∑ d ∈ Icc 1 H, f d) = ∑ d ∈ S, f d := by
    symm
    refine sum_subset (filter_subset _ _) (fun d hd hn => ?_)
    have h0 : w d = 0 := not_not.mp (fun h' => hn (mem_filter.mpr ⟨hd,h'⟩))
    simp [f,h0]
  have hm : R6Up H S.card 0.49993 :=
    mass_card (fun i hi => ⟨(mem_Icc.mp (mem_filter.mp hi).1).1,hw i (mem_filter.mp hi).2⟩)
  have hf (i : ℕ) (hi : i ∈ S) : R6Up H |f i| (r6ι+0.50002) := by
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    obtain ⟨hi₀,hi₁⟩ := mem_Icc.mp hi
    have : NeZero i := ⟨Nat.one_le_iff_ne_zero.mp hi₀⟩
    unfold f
    rw [abs_abs,abs_mul]
    exact ((tau_bound hs hi₀ hi₁).of_le (abs_nonneg _) (by simpa using hz i)).times
      ⟨abs_nonneg _,EXBrick.Brick.err_le b (hu _ hn) (by positivity) (hχ L s hr b hb hi₁)⟩
  change (∑ d ∈ Icc 1 H, f d) ≤ _
  rw [heq]
  apply le_of_abs_le
  exact (le_div_iff₀ (by positivity)).mpr
    ((((sum_up hm hf).times hv).raise (b:=1) (by norm_num [r6ι])).le.trans_eq
      (Real.rpow_one _))

theorem near_low_bill (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L →
      ∀ {r : ℕ}, r ≤ 11 → ∀ b : Brick r, b.Valid (2^k) →
      ∀ w : Weight, Wang2.Pack.Unit L w → Small 1 w → Capped (2^k) 0.49993 w →
        |b.bill (2^k) L w| ≤ save (2^k) a := by
  filter_upwards [near_low_sum a] with k h L s r hr b hb w hu hz hw
  rw [bill,Wang2.Pack.assess]
  exact (Finset.abs_sum_le_sum_abs ..).trans (h L s hr b hb w hu hz hw)

end EXBrick.Brick
end

end

open Filter EXBrick
open Wang2.Pack (Weight)
namespace GThree
def Sieve : Prop :=
  ∃ J : ℕ, ∀ᶠ k : ℕ in atTop, ∀ L, BB.Blocks.Site k L →
    ∃ h l : Weight, EXBrick.Cert k L (h+l) 6.6322 ∧ BB.WinPack.Ready k L J h ∧
      Wang2.Pack.Unit L l ∧ Wang2.Pack.Small 1 l ∧ Wang2.Pack.Capped (2^k) 0.49993 l
end GThree
open Filter EXBrick
open Wang2.Pack (save)
open scoped Classical
open private EXBrick.bill_add EXBrick.two_save_le EXBrick.brPrice_nonneg from
  Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickFinish
open private EXBrick.tendsto_clog_two from Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxTileFinal

namespace GThree
theorem priced (hc : Sieve) :
    ∀ᶠ k : ℕ in atTop, ∀ L, BB.Blocks.Site k L → PerBrick k L := by
  obtain ⟨J, hcent⟩ := hc
  have h (j : ℕ) := unweight j 31 (theta_bound j 31)
  filter_upwards [hcent, tight_low_cert, Brick.defect_le,
    h J, Brick.near_low_bill 31, BB.Blocks.logs.eventually_ge_atTop 2]
    with k hcent hlow hdef hmid hlb hlog L s b hb hbal
  have hr : 2 ≤ 11 := by decide
  have hlog' : 2 ≤ Real.log ((2^k : ℕ) : ℝ) := hlog
  have hsave : 2 * save (2^k) 31 ≤ save (2^k) 30 := EXBrick.two_save_le hlog'
  have hterm : 0 ≤ brPrice L * ((b.points L).card : ℝ) :=
    mul_nonneg (EXBrick.brPrice_nonneg s) (Nat.cast_nonneg _)
  by_cases hc : Inner b (2^k) L
  · rw [ite_eq_left hc, add_zero]
    obtain ⟨wh, wl, hcert, huh, hul, hsl, hcap⟩ := hcent L s
    have hbh := hmid L s b hb hbal hc wh huh
    have hbl := hlb L s hr b hb wl hul hsl hcap
    have hbill : |b.bill (2^k) L (wh + wl)| ≤ save (2^k) 30 := by
      rw [EXBrick.bill_add]
      exact (abs_add_le _ _).trans (by linarith)
    have hcand := Brick.candidates_bound s b hcert (hdef L s hr b hb (wh + wl) hcert.tiny) 30 hbill
    linarith
  · rw [ite_eq_right hc]
    obtain ⟨w, hcert, hcap⟩ := hlow L s
    have hbw := hlb L s hr b hb w hcert.unit hcert.tiny hcap
    have hsave0 : 0 ≤ save (2^k) 31 :=
      div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) 31)
    have hbill : |b.bill (2^k) L w| ≤ save (2^k) 30 := hbw.trans (by linarith)
    have hcand := Brick.candidates_bound s b hcert (hdef L s hr b hb w hcert.tiny) 30 hbill
    linarith

end GThree

end

section

/-
This version continues the local G3 work by astra_gb_sniper_1797493070_10_r2
in ChenG3SwitchedUpper6633800/Finish.lean, source SHA-256
4bdc338a74c0e209d511cfa50d373f0e92d4d076b97956bfc8684f55b1eb2283.

Apache-2.0 adaptations and interfaces from Goldbach-Proofs, Conjectures/Goldbach/
gfhdhytghd at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b
PortWangRefinedExcludedSemiprimeUpper/
  Outcome.lean
tazocin at 5cfc693585fb33c5c6c252bf58e81ce85de34d93
RefinedChenCount17693/ChenUniversal.lean
-/

open Filter EXBrick
open private EXBrick.tendsto_clog_two from Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxTileFinal
section
namespace GThree
theorem result (h : Sieve) (τ : RangeCut) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, Even L →
      ((sources τ L).card:ℝ) / WangSieve.H L ≤ 6.6338 * Real.log ((1-τ.a)/τ.a) + ε := by
  have he3 : 0 < ε / 3 := by positivity
  obtain ⟨n, hch, hsh, hret⟩ :=
    ((charge_bound τ he3).and ((excluded_le τ he3).and (kept_bound τ (priced h)))).exists
  filter_upwards [hch, hsh, Tile.site_clog, EXBrick.tendsto_clog_two.eventually hret,
    EXBrick.tendsto_clog_two.eventually (Tile.indices_error (show 2 ≤ 11 by decide) he3)]
    with L hch hsh hsite hret herr hev
  have hs := hsite hev
  have hL : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by have := hs.big; omega)
  have hH : 0 < WangSieve.H L :=
    div_pos (mul_pos (by linarith [WangSieve.sing_half L]) (zero_lt_one.trans hL))
      (pow_pos (Real.log_pos hL) 2)
  rw [div_le_iff₀ hH]
  linarith [hret L hs, herr L hs, (div_le_iff₀ hH).mp hch]

end GThree

end

namespace GThree

theorem universal_eq : WangSieve.universal =
    ∏' l : Nat.Primes, if 2 < l.1 then 1-1/((l.1 : ℝ)-1)^2 else 1 := by
  have hs : Function.mulSupport (fun p : ℕ => 1 - WangSieve.defect p) ⊆
      {p : ℕ | p.Prime} := by
    intro p hp
    change 1 - WangSieve.defect p ≠ 1 at hp
    change p.Prime
    by_contra hn
    exact hp (by simp [WangSieve.defect, hn])
  calc
    WangSieve.universal = ∏' l : Nat.Primes, (1 - WangSieve.defect l.1) :=
      (tprod_subtype_eq_of_mulSupport_subset hs).symm
    _ = _ := by
      apply tprod_congr
      intro l
      by_cases h : 2 < l.1 <;> simp [WangSieve.defect, l.2, h]

end GThree

theorem GThree.finish (h : GThree.Sieve) : (letI := Classical.propDecidable
let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then (1 - 1 / ((p.1 : ℝ) - 1) ^ 2) else 1
let Θ : ℕ → ℝ := fun N => (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2
∀ τ ε η : ℝ, 1 / 3 < τ → τ < 1 / 2 → 0 < ε → ε < 1 / 10 → 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → (((Finset.Ico (2 : ℕ) N).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < (1 - ε) * (N : ℝ) ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ (N : ℝ) ^ τ ≤ (r : ℝ) ∧ Nat.Coprime (r * q) N ∧ N - p = r * q)).card : ℝ) ≤ ((6633800 / 1000000 : ℝ) * Real.log ((1 - τ) / τ) + η) * Θ N) := by
  intro C2 Θ τ ε η hl hu _ _ he
  classical
  let t : GThree.RangeCut := ⟨τ,hl,hu⟩
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp ((GThree.result h t he).and (eventually_gt_atTop 1))
  refine ⟨N₀, fun N hN hev => ?_⟩
  obtain ⟨h₁,h₂⟩ := hN₀ N hN
  have hp : (1:ℝ) < N := by exact_mod_cast h₂
  have hH : 0 < WangSieve.H N :=
    div_pos (mul_pos (by linarith [WangSieve.sing_half N]) (zero_lt_one.trans hp))
      (pow_pos (Real.log_pos hp) 2)
  refine le_trans (b:=((GThree.sources t N).card:ℝ)) ?_ ?_
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro p hp'
    simp only [Finset.mem_filter] at hp'
    obtain ⟨hi,hpr,_,hh⟩ := hp'
    exact Finset.mem_filter.mpr ⟨hi,hpr,hh⟩
  · have h' := (div_le_iff₀ hH).mp (h₁ hev)
    rw [WangSieve.H,WangSieve.sing,GThree.universal_eq] at h'
    rw [show (6633800/1000000:ℝ) = 6.6338 by norm_num]
    unfold WangSieve.divisorFactor at h'
    convert! h' using 1
    congr!

end
