import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A103Rows
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A106Prefix

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Prefix.Words
/-! # Reusing the actual block dictionaries in the row decoder

The row alphabet is the upper word and one residue. Both words used
in fitting are drawn from the original dictionaries. The final upper
window is shortened by monotonicity of the unnormalized error.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Prefix

open ArrayChowla.Entropy ArrayChowla.Sample.Schedule Filter Real
open ArrayChowla.Entropy.StageBins (Label chosen)
namespace Row

variable {H T P K M m F : ℕ} {cut : Cut} {Y : Obs}
    {B₀ R δ D t τ : ℝ} {W : ℕ → ℝ}
    {J : Type} [Fintype J] [DecidableEq J] {j : J → Bin}

abbrev Letter (a : Ascent.Code H) := ↥a.book

theorem card (a : Ascent.Code H) : Fintype.card (Letter a) = a.book.card :=
  Fintype.card_coe _

def pick (a : Ascent.Code H) (X n : ℕ) : Letter a := ⟨_, a.mem X n⟩

def unpack (a : Ascent.Code H) (z : Letter a) : Fin H → ℝ := z.val

theorem one (a : Ascent.Code H) (z : Letter a) (i : Fin H) : |unpack a z i| ≤ 1 :=
  a.bound _ z.property _

theorem shorten {l v : ℕ} (h : l ≤ v) (a : Ascent.Code H)
    (hy : UnitBound Y) (hw : Bdd fun _ n => W n) (hn : ∀ n, 0 ≤ W n) :
    Rows.err cut l W a.read (Rows.view H Y) ≤ v * Ascent.err cut v Y W a := by
  rw [← Rows.ascent_err cut v a hy hw]
  exact I_prefix cut h
    (Rows.bdd_distance hw (show Rows.One a.read from a.abs_le) (Rows.one_view hy H))
    (fun X n => Rows.distance_nonneg hn n _ _)

/-- The right-hand side of the normalized estimate for one row. -/
def price (cut : Cut) (T P : ℕ) (j : J → Bin) (W : ℕ → ℝ)
    (a : Ascent.Code H) (z : Ascent.Code (P*H)) (δ : ℝ) (Y : Obs) : ℝ :=
  250000 *
    (128 * Ascent.err cut (128*T) Y (Rows.lowerW j W P) a +
     128 * Ascent.err cut (128*(P*T)) Y (Rows.upperW j W) z + δ)

theorem bound [NeZero M]
    (s : Rows.Setting M P H m j W B₀ R δ)
    (a : Ascent.Code H) (z : Ascent.Code (P*H))
    (hT : 0 < T) (hy : Fit cut F Y τ)
    (hr : Rows.Rate B₀ R δ D t)
    (hcost : log ((a.book.card*a.book.card:ℕ):ℝ) + 18 ≤ t * H * δ)
    (hl : 3*P*(T*128) ≤ F) (hc : Rows.maxWeight P B₀ R * τ ≤ δ)
    [Nonempty (Letter a)] :
    Combine.before cut T P H W (s.record (pick z)) (s.decode (unpack a) (unpack z)) Y ≤
      price cut T P j W a z δ Y := by
  have hcost' : log (Fintype.card (Letter a × Letter a)) + 18 ≤ t * H * δ := by
    rw [Fintype.card_prod, card]
    exact hcost
  have hp := s.P_pos
  refine (s.before_rate (one a) (one z) (pick a) (pick z) hT hy hr hcost' hl hc).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) le_rfl) (by norm_num)
  · change Rows.err cut (T*128) (Rows.lowerW j W P) a.read (Rows.view H Y) / T ≤ _
    rw [Nat.mul_comm T 128, Rows.ascent_err cut _ a hy.bound s.lower_bdd, Nat.cast_mul]
    push_cast
    field_simp
    exact le_rfl
  · have hlen : T*P*32 ≤ 128*(P*T) := by
      rw [Nat.mul_comm P T, Nat.mul_comm 128]
      exact Nat.mul_le_mul_left _ (by decide)
    refine (div_le_div_of_nonneg_right
      (shorten (cut := cut) hlen z hy.bound s.upper_bdd s.upper_nonneg)
      (by positivity : 0 ≤ (T:ℝ)*P)).trans ?_
    push_cast
    field_simp
    exact le_rfl

omit [DecidableEq J] in
theorem size (z : Ascent.Code (P*H)) (hK : 200 ≤ K)
    (g : Bins.SeparatedBand K P j) (hlog : log P ≤ K)
    (hcost : (K:ℝ)^6 * log z.book.card ≤ P) (hs : Fixed.Separate j) :
    (K:ℝ)^5 * log (Fintype.card (Rows.Alphabet (Letter z) (3*K).factorial j)) ≤ P := by
  unfold Rows.Alphabet
  rw [Fintype.card_prod, card, Fintype.card_fin]
  exact Combine.record_size hK g.large hlog z.card_pos hcost
    (Nat.factorial_pos _) le_rfl hs g.record

end Row

end ArrayChowla.Prefix
end
end

-- Chowla.Prefix.Assembly
/-! # Assembling the row records for every initial segment

The decoder, the alphabet and the estimate of its cost are all obtained
from a pair of actual block codes. No uniform error in the suffix label
is needed.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Prefix

open ArrayChowla.Entropy ArrayChowla.Sample.Schedule Filter Real
open ArrayChowla.Entropy.StageBins (Label chosen prior)
namespace Scale

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → Slot}
    {J : Type} [Fintype J] [DecidableEq J] {j : J → Bin}
    {Q P K M : ℕ} {U V ε δ B₀ R D t τ : ℝ}
    {A : Finset ℕ} {cut : Cut} {Y : Obs}
    (G : Scale s Q P K) (hw : Sample.SeedWeights A U V ε Q)
    (a : ∀ b, Ascent.Code (G.H b)) (z : ∀ b, Ascent.Code (P * G.H b))

def rowCost (cut : Cut) (j : J → Bin) (δ : ℝ) (Y : Obs) : ℝ :=
  ∑ b, prior s b * Row.price cut (G.T b) P j ((G.family (ofWeights hw)).W b)
    (a b) (z b) δ Y

theorem messages [NeZero M]
    (g : Bins.SeparatedBand K P j) (hK : 200 ≤ K) (hlog : log P ≤ K)
    (l : ∀ b, Rows.Setting M P (G.H b) (3*K).factorial j
      ((G.family (ofWeights hw)).W b) B₀ R δ)
    (hr : Rows.Rate B₀ R δ D t)
    (ha : ∀ b, log (((a b).book.card*(a b).book.card:ℕ):ℝ) + 18 ≤ t * G.H b * δ)
    (hz : ∀ b, (K:ℝ)^6 * log (z b).book.card ≤ P)
    (hfit : ∀ b, Fit cut (3*P*(G.T b*128)) Y τ)
    (hc : Rows.maxWeight P B₀ R * τ ≤ δ) :
    G.Messages hw cut B₀ (G.rowCost hw a z cut j δ Y) Y := by
  let hn : ∀ b, Nonempty (Row.Letter (a b)) := fun b => ⟨Row.pick (a b) 0 0⟩
  let σ (b) := Rows.Alphabet (Row.Letter (z b)) (3*K).factorial j
  let r : Combine.Records (G.family (ofWeights hw)) B₀ σ := {
    pick := fun b => (l b).record (Row.pick (z b))
    row := fun b => (l b).decode (Row.unpack (a b)) (Row.unpack (z b))
    decodes := fun b => (l b).decodes _ _ (Row.one (a b)) }
  refine ⟨σ, inferInstance, r, fun b => Row.size (z b) hK g hlog (hz b) (l b).separate, ?_⟩
  refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (StageBins.prior_nonneg s b)
  exact Row.bound (l b) (a b) (z b) (G.time_pos b) (hfit b) hr (ha b) le_rfl hc

theorem messages_eventually [NeZero M]
    (g : Bins.SeparatedBand K P j) (hK : 200 ≤ K) (hlog : log P ≤ K)
    (l : ∀ b, Rows.Setting M P (G.H b) (3*K).factorial j
      ((G.family (ofWeights hw)).W b) B₀ R δ)
    (hr : Rows.Rate B₀ R δ D t)
    (ha : ∀ b, log (((a b).book.card*(a b).book.card:ℕ):ℝ) + 18 ≤ t * G.H b * δ)
    (hz : ∀ b, (K:ℝ)^6 * log (z b).book.card ≤ P) :
    ∀ᶠ Y in (Ascent.fits cut : Filter Obs),
      G.Messages hw cut B₀ (G.rowCost hw a z cut j δ Y) Y := by
  let w := Rows.maxWeight P B₀ R
  obtain ⟨b⟩ := (inferInstance : Nonempty (Label s))
  have hw₀ : 0 ≤ w := (l b).cap_nonneg
  have hw₁ : 0 < w + 1 := by linarith
  have ht := div_pos hr.small hw₁
  have hlim : ∀ᶠ Y in (Ascent.fits cut : Filter Obs),
      ∀ b, Fit cut (3*P*(G.T b*128)) Y (δ/(w+1)) :=
    Filter.eventually_all.mpr fun _ => Ascent.eventually_fit cut _ ht
  have hprec : w * (δ/(w+1)) ≤ δ :=
    (mul_le_mul_of_nonneg_right (show w ≤ w+1 by linarith) ht.le).trans_eq
      (mul_div_cancel₀ _ hw₁.ne')
  exact hlim.mono fun _ hf => G.messages hw a z g hK hlog l hr ha hz hf hprec

end Scale

end ArrayChowla.Prefix
end
end

-- Chowla.Rows.Prices
/-! # Pool the error of the actual record prices over the two sets of labels -/

noncomputable section
noncomputable section
open Finset Real ArrayChowla.Entropy ArrayChowla.Entropy.Haar ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Rows
open StageBins (Label chosen prior)
open ArrayChowla.Sample.Schedule

variable {r E₀ E₁ ξ : ℝ}

private theorem linear_avg {α : Type*} [Fintype α] (w : α → ℝ) (hw : ∑ i, w i = 1)
    (X Y : α → ℝ) (ξ : ℝ) :
    (∑ i, w i * (250000 * (128 * X i + 128 * Y i + ξ))) =
      250000 * (128 * (∑ i, w i * X i) + 128 * (∑ i, w i * Y i) + ξ) := by
  simp only [mul_left_comm (w _) (250000:ℝ), ← mul_sum, mul_add,
    sum_add_distrib, mul_left_comm (w _) (128:ℝ), ← sum_mul, hw, one_mul]

theorem pool_numbers {α β : Type*} [Fintype α] [Fintype β]
    (w : α → ℝ) (v : β → ℝ) (hw : ∑ i, w i = 1) (hv : ∑ i, v i = 1)
    (hw₀ : ∀ i, 0 ≤ w i)
    (X Y : α → β → ℝ) (A : α → ℝ) (ξ : ℝ)
    (hx : ∀ i, (∑ j, v j * X i j) ≤ 4 * A i + 12 * r)
    (h₀ : (∑ i, w i * A i) ≤ E₀)
    (h₁ : (∑ j, v j * ∑ i, w i * Y i j) ≤ E₁) :
    (∑ j, v j * ∑ i, w i * (250000 * (128 * X i j + 128 * Y i j + ξ))) ≤
      250000 * (128 * (4*E₀ + 12*r) + 128 * E₁ + ξ) := by
  have hX : (∑ i, w i * ∑ j, v j * X i j) ≤ 4 * E₀ + 12 * r := by
    refine le_trans (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hx i) (hw₀ i))) ?_
    simp only [mul_add, sum_add_distrib, ← sum_mul, hw, one_mul, mul_left_comm (w _) (4:ℝ),
      ← mul_sum]
    linarith only [h₀]
  have he : (∑ j, v j * ∑ i, w i * X i j) = ∑ i, w i * ∑ j, v j * X i j := by
    simp only [mul_sum, mul_left_comm (v _) (w _)]
    exact sum_comm
  have ha (j) := linear_avg w hw (fun i => X i j) (fun i => Y i j) ξ
  simp_rw [ha]
  rw [linear_avg _ hv, he]
  linarith only [hX, h₁]

/-- The two errors that the ascent actually supplies can be pooled
before the common suffix is selected. -/
theorem pooled_prices {Q : ℕ} {u : Cut} {ε : ℝ}
    {s : Bins.Supply Q} (books : Ascent.Books s u ε) (Y : Obs) (ξ : ℝ)
    (hx : ∀ b, (∑ j, prior (s.segment (h Q) (m Q-h Q)) j *
      Ascent.err u (128*Ascent.T s b) Y
        (lowerW (chosen (s.segment (h Q) (m Q-h Q)) j)
          (Ascent.old s books.A books.U books.V b) (Ascent.P s j)) (books.lower b)) ≤
        4 * Ascent.err u (128*Ascent.T s b) Y
          (Ascent.old s books.A books.U books.V b) (books.lower b) + 12*r)
    (h₀ : (∑ b, prior (s.block (h Q)) b *
      Ascent.err u (128*Ascent.T s b) Y
        (Ascent.old s books.A books.U books.V b) (books.lower b)) ≤ E₀)
    (h₁ : (∑ j, prior (s.segment (h Q) (m Q-h Q)) j *
      ∑ b, prior (s.block (h Q)) b * Ascent.err u (128*(Ascent.P s j*Ascent.T s b)) Y
        (Ascent.total s books.A books.U books.V j b) (books.upper j b)) ≤ E₁) :
    (∑ j, prior (s.segment (h Q) (m Q-h Q)) j *
      ∑ b, prior (s.block (h Q)) b * Prefix.Row.price u (Ascent.T s b) (Ascent.P s j)
        (chosen (s.segment (h Q) (m Q-h Q)) j) (Ascent.old s books.A books.U books.V b)
        (books.lower b) (books.upper j b) ξ Y) ≤
      250000 * (128 * (4*E₀ + 12*r) + 128 * E₁ + ξ) :=
  pool_numbers (prior (s.block (h Q))) (prior (s.segment (h Q) (m Q-h Q)))
    (StageBins.prior_sum _) (StageBins.prior_sum _) (StageBins.prior_nonneg _)
    (fun b j => Ascent.err u (128*Ascent.T s b) Y
      (lowerW (chosen (s.segment (h Q) (m Q-h Q)) j)
        (Ascent.old s books.A books.U books.V b) (Ascent.P s j)) (books.lower b))
    (fun b j => Ascent.err u (128*(Ascent.P s j*Ascent.T s b)) Y
      (Ascent.total s books.A books.U books.V j b) (books.upper j b))
    (fun b => Ascent.err u (128*Ascent.T s b) Y
      (Ascent.old s books.A books.U books.V b) (books.lower b)) ξ hx h₀ h₁

end ArrayChowla.Rows
end
end

-- Chowla.Sample.Suffix
/-! # The rounded suffix and its common prime band -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace ArrayChowla.Sample.Schedule
open ArrayChowla.Entropy
open ArrayChowla.Entropy.StageBins (Label chosen)
open ArrayChowla.Prefix.Scheduled (cutoff cutoff_large)

abbrev Tail (Q : ℕ) := Fin (m Q - h Q) × Fin (k Q)
def offset (Q : ℕ) (i : Tail Q) : ℕ := (i.1.val+h Q)*k Q+i.2.val

theorem offset_injective (Q : ℕ) : Function.Injective (offset Q) := by
  intro x y hxy
  have hcmp (x y : Tail Q) (hlt : x.1.val < y.1.val) : offset Q x < offset Q y := by
    have hu := Nat.mul_le_mul_right (k Q) (show x.1.val+h Q+1 ≤ y.1.val+h Q by omega)
    rw [Nat.succ_mul] at hu
    unfold offset
    exact (Nat.add_lt_add_left x.2.isLt _).trans_le (hu.trans (Nat.le_add_right _ _))
  have hf : x.1.val = y.1.val := by
    rcases lt_trichotomy x.1.val y.1.val with lt | eq | gt
    · exact ((hcmp _ _ lt).ne hxy).elim
    · exact eq
    · exact ((hcmp _ _ gt).ne hxy.symm).elim
  unfold offset at hxy
  rw [hf] at hxy
  exact Prod.ext (Fin.ext hf) (Fin.ext (Nat.add_left_cancel hxy))

theorem offset_lo (Q : ℕ) (i : Tail Q) : h Q*k Q ≤ offset Q i :=
  (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _)

theorem offset_hi (Q : ℕ) (i : Tail Q) : offset Q i < n Q := by
  have hu := Nat.mul_le_mul_right (k Q) (show i.1.val+h Q+1 ≤ m Q by
    have := i.1.isLt
    omega)
  rw [Nat.succ_mul] at hu
  exact (Nat.add_lt_add_left i.2.isLt _).trans_le hu

theorem card_tail_le (Q : ℕ) : Fintype.card (Tail Q) ≤ n Q := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem hm_lt : h Q < m Q := by
  have hh : (h Q:ℝ) < m Q := by linarith only [a.hhi,a.small₁,a.hw,mlo Q]
  exact_mod_cast hh

theorem card_tail : 3 ≤ Fintype.card (Tail Q) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hk : (3:ℝ) ≤ k Q := by linarith only [klo Q,a.hw]
  exact (show 3 ≤ k Q by exact_mod_cast hk).trans
    (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt a.hm_lt))

variable (s : Bins.Supply Q) (b : Label (s.segment (h Q) (m Q - h Q)))

theorem suffix_separate :
    StageBins.Separate (s.segment (h Q) (m Q - h Q)) :=
  by
    have := a.hm
    exact s.selection_separate _ (offset_injective Q)

theorem suffix_band : Bins.SeparatedBand (cutoff Q) (s.factor (h Q) (m Q-h Q) b)
    (chosen (s.segment (h Q) (m Q-h Q)) b) := by
  let d := s.factor (h Q) (m Q-h Q) b
  let v : Fin (m Q-h Q) → ℝ :=
    fun i => Fixed.X (chosen (s.stage (i.val+h Q)) (fun t => b (i,t)))
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (s.factor_pos ..)
  have hd' : (d:ℝ) = ∏ i, (⌊v i⌋₊:ℝ) := by
    unfold d Bins.Supply.factor
    rw [Nat.cast_prod]
    rfl
  have hv : Fixed.X (chosen (s.segment (h Q) (m Q-h Q)) b) = ∏ i, v i := by
    rw [Fixed.X,Fintype.prod_prod_type]
    rfl
  have hx : (cutoff Q:ℝ) ≤ X Q (h Q * k Q) := Nat.floor_le (X_pos ..).le
  refine ⟨(show 4 ≤ 200 by decide).trans (cutoff_large a.ranges),a.card_tail,
    s.selection_lower (offset Q) (offset_lo Q) hx b,?_,?_⟩
  · rw [hv,hd']
    exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
      (fun _ _ => Nat.floor_le (Fixed.X_pos _).le)
  · have ht : 1+1/(n Q:ℝ)^2 ≤ L Q :=
      le_self_pow₀ (le_add_of_nonneg_right (by positivity)) (Nat.succ_ne_zero _)
    have hc := (pow_le_pow_right₀ (L_ge_one Q) (Nat.sub_le (m Q) (h Q))).trans a.L_m
    rw [hv]
    calc
      _ ≤ ∏ i, L Q * (⌊v i⌋₊:ℝ) := by
        refine prod_le_prod₀ (fun _ _ => (Fixed.X_pos _).le) (fun i _ => ?_)
        exact (s.stage_rounding (i.val+h Q) (fun t => b (i,t))).trans
          (mul_le_mul_of_nonneg_right ht (by positivity))
      _ = L Q ^ (m Q-h Q) * (d:ℝ) := by
        rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,hd']
      _ < _ := mul_lt_mul_of_pos_right (hc.trans_lt (by norm_num)) hd

theorem suffix_max :
    (s.factor (h Q) (m Q-h Q) b:ℝ) ≤ X Q (n Q) :=
  (a.suffix_band s b).lo.trans (s.selection_X _ (offset_injective Q) (offset_hi Q) b)

theorem suffix_d (c : Fixed.Choice (chosen (s.segment (h Q) (m Q-h Q)) b)) :
    Fixed.d (chosen (s.segment (h Q) (m Q-h Q)) b) c ≤ 3*s.factor (h Q) (m Q-h Q) b := by
  apply (a.suffix_band s b).d_upper c
  apply (s.selection_d_le (offset Q) b c).trans
  apply mul_le_mul_of_nonneg_right _ (Fixed.X_pos _).le
  apply le_trans _ a.L_m
  rw [L, ← pow_mul]
  apply pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity))
  apply le_trans (card_tail_le Q)
  rw [n, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem suffix_cap : Fixed.cap (chosen (s.segment (h Q) (m Q-h Q)) b) ≤ radius Q := by
  rw [Fixed.cap, Fintype.prod_prod_type]
  apply le_trans _ (a.suffix (fun i : Fin (m Q-h Q) => i.val+h Q)
    (by rw [Fintype.card_fin]; exact Nat.sub_le _ _))
  refine prod_le_prod₀ (fun _ _ => (Fixed.cap_pos _).le) (fun i _ => ?_)
  exact s.stage_cap (i.val+h Q) (by have := i.isLt; omega) (fun t => b (i,t))

omit a in theorem suffix_volume (i : Tail Q) :
    (n Q:ℝ)^6 ≤ (s.segment (h Q) (m Q-h Q) i).V := by
  have hv := s.volume (offset Q i)
  rw [v,ite_eq_right (not_lt.mpr (offset_lo Q i))] at hv
  exact hv

theorem suffix_budget :
    StageBins.budget (s.segment (h Q) (m Q-h Q)) ≤ 8 / (n Q:ℝ)^5 := by
  have hn := a.nq
  calc
    _ ≤ ∑ _i : Tail Q, 8 / (n Q:ℝ)^6 := by
      refine sum_le_sum fun i _ => div_le_div_of_nonneg_left (by norm_num)
        (by positivity) (suffix_volume s i)
    _ ≤ n Q * (8 / (n Q:ℝ)^6) := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_tail_le Q)) (by positivity)
    _ = _ := by field_simp

theorem suffix_error :
    exp (StageBins.budget (s.segment (h Q) (m Q-h Q))) - 1 ≤ 1 / u Q := by
  have hu := a.uq
  have hn := a.nq
  have h₁ : 16 * u Q ≤ (n Q:ℝ)^5 := by
    have h₂ : 16 ≤ u Q ^ 4 := by linarith only [pow_le_pow_left₀ (by norm_num) a.hu 4]
    apply le_trans _ (pow_le_pow_left₀ hu.le a.nlo 5)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right h₂ hu.le
  have h₂ : 2 * (8 / (n Q:ℝ)^5) ≤ 1 / u Q := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hu]
    linarith only [h₁]
  apply le_trans (sub_le_sub (exp_le_exp.mpr (a.suffix_budget s)) (le_refl (1:ℝ)))
  exact exp_error (by positivity) h₂ (div_le_self (by norm_num) a.u1)

end Large
end ArrayChowla.Sample.Schedule
end
end

-- Chowla.Prefix.FinalRows
/-! # The fitted messages obtained from the two ascent dictionaries

All count and decoder bounds are discharged using the deterministic
schedule. The only remaining estimate is the mean of the two risks
with the appropriate weights.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Prefix

open ArrayChowla.Entropy ArrayChowla.Sample.Schedule Filter Real
open ArrayChowla.Entropy.StageBins (Label chosen prior)
namespace Scheduled

variable {Q N : ℕ} {δ ξ ε : ℝ} {cut : Cut}
    {s : Bins.Supply Q} (a : Ready N Q ε) (x : Ascent.Books s cut δ)

/-- Slots of the suffix. -/
abbrev later (s : Bins.Supply Q) := s.segment (h Q) (m Q - h Q)

/-- The candidate cost at one suffix label after averaging all prefixes. -/
def postCost (ξ : ℝ) (Y : Obs) (j : Ascent.Post s) : ℝ :=
  ∑ b, prior (slots s) b * Row.price cut (Ascent.T s b) (Ascent.P s j) (chosen (later s) j)
    (Ascent.old s x.A x.U x.V b) (x.lower b) (x.upper j b) ξ Y

theorem cutoff_band (hQ : Large Q) (s : Bins.Supply Q) (j : Ascent.Post s) :
    cutoff Q ^ 6 ≤ Ascent.P s j :=
  (Nat.pow_le_pow_right (show 0 < cutoff Q from
    (show 0 < 200 by decide).trans_le (cutoff_large hQ.ranges)) (show 6 ≤ 9 by decide)).trans
    (hQ.suffix_band s j).large

theorem suffix_large (hQ : Large Q) (s : Bins.Supply Q) (j : Ascent.Post s) :
    ∀ p ∈ Fixed.S (chosen (later s) j), 3 * cutoff Q < p := by
  intro p hp
  have hk := cutoff_large hQ.ranges
  refine lt_trans ?_ ((hQ.suffix_band s j).lower p hp)
  have h : 3*cutoff Q < cutoff Q^2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact h.trans_le (Nat.pow_le_pow_right (by omega) (by decide))

/-- The fit limit is taken after both code families have been produced. -/
theorem Ready.messages (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (hK : 1 / (cutoff Q:ℝ) ≤ ξ)
    (hs : 480 * rho Q (h Q) * radius Q ≤ ξ^3) (j : Ascent.Post s) :
    ∀ᶠ Y in (Ascent.fits cut : Filter Obs),
      (scale a.large s (cutoff_band a.large s j)).Messages x.seed cut
        (B Q (x.V / Divisors.mass x.A) (h Q)) (postCost x ξ Y j) Y := by
  let P := Ascent.P s j
  let G := scale a.large s (cutoff_band a.large s j)
  let M := (2*P).factorial
  have : NeZero M := ⟨(Nat.factorial_pos _).ne'⟩
  have hX := a.large.suffix_max s j
  have hg := a.large.suffix_band s j
  have hc := a.comparison _ _ x.seed.capLo x.seed.capHi (cutoff_band a.large s j) hX
  have l := fun b => a.setting s (cutoff_band a.large s j) hX x.seed b
    (M := M) (dvd_refl _) (chosen (later s) j) ((a.large.suffix_separate s).fixed j)
    hg.d_lower (a.large.suffix_d s j) (suffix_large a.large s j) hg.upper
    (a.large.suffix_cap s j) (a.large.radius_log (Nat.cast_pos.mpr hc.band_pos) hX) hK
  exact G.messages_eventually x.seed x.lower (x.upper j) hg hc.length hc.log l
    (a.large.rate x.seed.capLo hξ hξ')
    (fun b => a.large.pair_cost x.seed.capLo x.seed.capHi hs (x.length b)
      (x.lower b).card_pos (x.lower_cost b))
    (fun b => a.large.upper_cost x.seed.capLo (G.length b) (Nat.floor_le (X_pos ..).le)
      (x.upper j b).card_pos (x.upper_cost j b))

include a in
theorem Ready.select_books (hε : 0 < ε) (hδ : δ ≤ ε)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hK : 1 / (cutoff Q:ℝ) ≤ ξ)
    (hs : 480 * rho Q (h Q) * radius Q ≤ ξ^3)
    (he : ∀ᶠ Y in (Ascent.fits cut : Filter Obs),
      ∑ j, prior (later s) j * postCost x ξ Y j ≤ ε^2 / 8192) :
    Combine.Candidate cut ε N (ε^2/8192) := by
  refine a.select hε s x.seed hδ (prior (later s)) (StageBins.prior_nonneg _)
    (StageBins.prior_sum _) (Ascent.P s) (cutoff_band a.large s) (a.large.suffix_max s) ?_
  have hall := Filter.eventually_all.mpr (a.messages x hξ hξ' hK hs)
  exact (hall.and he).mono fun Y h => ⟨postCost x ξ Y, h.1, h.2⟩

end Scheduled

end ArrayChowla.Prefix
end
end

-- Chowla.Sample.LastVariance
/-! # Removing the last slot from the actual prior -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace ArrayChowla.Sample.Schedule
open ArrayChowla.Entropy ArrayChowla.Law
open ArrayChowla.Entropy.StageBins (Label chosen)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → Slot) (i : ι)

/-- Keep all earlier bins as the first component and expose one final bin. -/
def lastSplit : Label s ≃ Label (fun j : {j // j ≠ i} => s j) × (s i).Label :=
  (Equiv.piSplitAt i (fun j => (s j).Label)).trans (Equiv.prodComm ..)

private theorem extract (f : ι → ℝ) :
    (∏ x, f x) = (∏ x : {j // j ≠ i}, f x) * f i := by
  rw [← Finset.prod_subtype (p := fun j => j ≠ i) (univ.erase i) (by simp)]
  exact (prod_erase_mul _ _ (mem_univ i)).symm

theorem lastSplit_prior (x : Label s) : StageBins.prior s x =
    StageBins.prior (fun j : {j // j ≠ i} => s j) (lastSplit s i x).1 *
      (s i).prior (lastSplit s i x).2 :=
  extract i fun j => (s j).prior (x j)

theorem lastSplit_X (x : Label s) : Fixed.X (chosen s x) =
    Fixed.X (chosen (fun j : {j // j ≠ i} => s j) (lastSplit s i x).1) *
    ((s i).bin (lastSplit s i x).2).x :=
  extract i fun j => ((s j).bin (x j)).x

theorem lastSplit_variance {M : ℕ} [NeZero M] (P : Label s → ℕ)
    (hx : ∀ (b : Label (fun j : {j // j ≠ i} => s j)) (c : (s i).Label),
      (200 : ℝ)^4 * 2 ≤ ((s i).bin c).x ∧
      Fixed.X (chosen (fun j : {j // j ≠ i} => s j) b) ≤ ((s i).bin c).x)
    (hP : ∀ b, (P b:ℝ) ≤ Fixed.X (chosen s b) ∧ Fixed.X (chosen s b) < 2 * (P b:ℝ))
    (hd : ∀ b, ∀ p ∈ primes (P b), p ∣ M)
    (hne : ∀ b, (primes (P b)).Nonempty) :
    Haar.mean M (fun z => ((∑ b, StageBins.prior s b * markMean (P b) 0 z) - 1)^2) ≤
      512 / (s i).V := by
  let r := fun j : {j // j ≠ i} => s j
  let e := lastSplit s i
  let f := fun b : Label r => Fixed.X (chosen r b)
  have hf (b : Label r) : 1 ≤ f b := one_le_prod₀ fun j _ => (chosen r b j).hx
  have ht (b : Label r) (c : (s i).Label) :
      (P (e.symm (b,c)):ℝ) ≤ f b * ((s i).bin c).x ∧
      f b * ((s i).bin c).x < 2 * (P (e.symm (b,c)):ℝ) := by
    have h := hP (e.symm (b,c))
    rw [lastSplit_X s i] at h
    simp only [e,Equiv.apply_symm_apply] at h
    exact h
  have hw (z : ℕ) : (∑ b, StageBins.prior s b * markMean (P b) 0 z) =
      ∑ b : Label r × (s i).Label, (StageBins.prior r b.1 * (s i).prior b.2) *
        markMean (P (e.symm b)) 0 z := by
    refine Fintype.sum_equiv e _ _ fun b => ?_
    rw [Equiv.symm_apply_apply,lastSplit_prior s i]
  simp only [hw]
  exact Haar.variance_last (s i) (fun x => P (e.symm x)) f hf hx ht
    (fun x => hd _) (fun x => hne _) (StageBins.prior_nonneg r) (StageBins.prior_sum r)

namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem suffix_variance (g : Bins.Supply Q) {M : ℕ} [NeZero M]
    (hd : ∀ b, ∀ p ∈ primes (g.factor (h Q) (m Q-h Q) b), p ∣ M)
    (hne : ∀ b, (primes (g.factor (h Q) (m Q-h Q) b)).Nonempty) :
    Haar.mean M (fun z => ((∑ b, StageBins.prior (g.segment (h Q) (m Q-h Q)) b *
      markMean (g.factor (h Q) (m Q-h Q) b) 0 z) - 1)^2) ≤ 1 / u Q := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ (offset Q)
    (show (univ : Finset (Tail Q)).Nonempty from Finset.card_pos.mp
      (by rw [card_univ]; exact lt_of_lt_of_le (by decide) a.card_tail))
  let t := fun j : {j // j ≠ i} => offset Q j
  have ht : Function.Injective t := (offset_injective Q).comp Subtype.val_injective
  have hlt (j : {j // j ≠ i}) : t j < offset Q i :=
    lt_of_le_of_ne (hi j (mem_univ _)) ((offset_injective Q).ne j.property)
  apply le_trans (lastSplit_variance (g.segment (h Q) (m Q-h Q)) i _
    (g.last_dominates t ht hlt) (fun b => ⟨(a.suffix_band g b).lo,(a.suffix_band g b).hi⟩)
    hd hne)
  have hu := a.uq
  have hn := a.nq
  have h₁ : 512 * u Q ≤ (n Q:ℝ)^6 := by
    have h₂ : 512 ≤ u Q ^ 5 := by linarith only [pow_le_pow_left₀ (by norm_num) a.hu 5]
    apply le_trans _ (pow_le_pow_left₀ hu.le a.nlo 6)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right h₂ hu.le
  rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) (suffix_volume g i)) hu,one_mul]
  exact h₁.trans (suffix_volume g i)

end Large
end ArrayChowla.Sample.Schedule
end
end

-- Chowla.Prefix.Pooling
/-! # Pooling on one period for every suffix

The period below is used for integration only. In particular, no residue
from the other suffixes occurs in the stored word at a selected suffix.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Prefix

open ArrayChowla.Entropy ArrayChowla.Sample.Schedule Filter Real
open ArrayChowla.Entropy.StageBins (Label chosen prior)
namespace Scheduled

variable {Q N : ℕ} {δ ξ ε : ℝ} {cut : Cut}
    {s : Bins.Supply Q} (a : Ready N Q ε) (x : Ascent.Books s cut δ)

theorem suffix_coprime (hQ : Large Q) (s : Bins.Supply Q) :
    (3 * cutoff Q).factorial.Coprime (StageBins.q (later s)) := by
  refine Nat.Coprime.prod_right fun i _ => Nat.Coprime.prod_right fun l _ =>
    Nat.Coprime.prod_right fun p hp => ?_
  obtain ⟨j⟩ := (inferInstance : Nonempty (Ascent.Post s))
  let j' : Ascent.Post s := Function.update j i l
  have hmem : p ∈ (chosen (later s) j' i).S := by
    have he : j' i = l := Function.update_self _ _ _
    rw [chosen, he]
    exact hp
  have hn := suffix_large hQ s j' p (mem_biUnion.mpr ⟨i,mem_univ i,hmem⟩)
  exact ((((later s i).bin l).hp p hp).coprime_factorial_of_lt hn).symm

/-- There is a common multiple of the old modulus, all suffix moduli and
all the prime bands. Sharing this multiple does not require the bands
for different suffixes to be disjoint. -/
theorem common_period (s : Bins.Supply Q) :
    ∃ M : ℕ, 0 < M ∧ (3*cutoff Q).factorial ∣ M ∧ StageBins.q (later s) ∣ M ∧
    ∀ j, ∀ p ∈ primes (Ascent.P s j), p ∣ M := by
  let D := (3*cutoff Q).factorial * StageBins.q (later s)
  let F := fun j => (2 * Ascent.P s j).factorial
  have hd : 0 < D := Nat.mul_pos (Nat.factorial_pos _) (StageBins.q_pos _)
  refine ⟨D * ∏ j, F j, Nat.mul_pos hd (prod_pos (fun j _ => Nat.factorial_pos _)),
    (dvd_mul_right _ _).trans (dvd_mul_right D _),
    (dvd_mul_left _ _).trans (dvd_mul_right D _), ?_⟩
  intro j p hp
  have hf : p ∣ F j :=
    Nat.dvd_factorial (mem_primes.mp hp).2.pos (mem_primes.mp hp).1.2.le
  exact (hf.trans (dvd_prod_of_mem F (mem_univ _))).trans (dvd_mul_left _ D)

include a x in
theorem Ready.band_ne (j : Ascent.Post s) : (primes (Ascent.P s j)).Nonempty := by
  have hc := a.comparison _ _ x.seed.capLo x.seed.capHi (cutoff_band a.large s j)
    (a.large.suffix_max s j)
  have hk : 0 < cutoff Q := (show 0 < 200 by decide).trans_le hc.length
  exact card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) hc.band_card))

include a in
theorem Ready.pool_prefix (hξ : 0 < ξ) (hu : 1 / u Q ≤ ξ^2)
    {Y : Obs} (hy : UnitBound Y) (b : Ascent.Pre s) :
    (∑ j, prior (later s) j * Ascent.err cut (128*Ascent.T s b) Y
      (Rows.lowerW (chosen (later s) j) (Ascent.old s x.A x.U x.V b) (Ascent.P s j))
      (x.lower b)) ≤
    4 * Ascent.err cut (128*Ascent.T s b) Y (Ascent.old s x.A x.U x.V b) (x.lower b) +
      12 * ξ := by
  obtain ⟨M,hM,hm,hq,hd⟩ := common_period s
  have : NeZero M := ⟨hM.ne'⟩
  have hc (j) (p) (hp : p ∈ primes (Ascent.P s j)) : (3*cutoff Q).factorial.Coprime p :=
    ((mem_primes.mp hp).2.coprime_factorial_of_lt
      ((top a.large.ranges (cutoff_band a.large s j)).trans_le (mem_primes.mp hp).1.1)).symm
  have htop := a.large.suffix_variance s hd (a.band_ne x)
  obtain ⟨j⟩ := (inferInstance : Nonempty (Ascent.Post s))
  let G := scale a.large s (cutoff_band a.large s j)
  have ht : 0 < 128 * Ascent.T s b := Nat.mul_pos (by decide) (G.time_pos b)
  have hh : 0 < Ascent.H s b := (G.time_pos b).trans_le (G.time_le b)
  have h := Rows.pooled_lower cut (Ascent.P s) (a.large.suffix_separate s) hm hq
    (suffix_coprime a.large s) (G.W_period (ofWeights x.seed) b)
    ((G.family (ofWeights x.seed)).W_nonneg b) (G.W_mean_le (ofWeights x.seed) hm b)
    hd hc (a.large.suffix_error s) htop hy ht hh (x.lower b)
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_iff).mpr ⟨hξ.le,hu⟩) (by norm_num)))

include a x in
theorem Ready.books_candidate {τ : ℝ} (hε : 0 < ε) (hδ : δ ≤ ε)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hK : 1 / (cutoff Q:ℝ) ≤ ξ)
    (hu : 1 / u Q ≤ ξ^2) (hs : 480 * rho Q (h Q) * radius Q ≤ ξ^3) (hτ : 0 < τ)
    (he : 250000 * (128 * (4 * ((e Q δ (h Q))^2 + τ) + 12*ξ) +
      128 * ((e Q δ (m Q))^2 + τ) + ξ) ≤ ε^2 / 8192) :
    Combine.Candidate cut ε N (ε^2/8192) := by
  apply a.select_books x hε hδ hξ hξ' hK hs
  filter_upwards [Ascent.eventually_unit cut, x.lower_err τ hτ, x.upper_err τ hτ]
    with Y hy hl hr
  exact (Rows.pooled_prices x Y ξ (a.pool_prefix x hξ hu hy) hl hr).trans he

end Scheduled

end ArrayChowla.Prefix
end
end

-- Chowla.Sample.Selection
/-! # Choosing the seed and the terminal error budgets -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace ArrayChowla.Sample.Schedule
open ArrayChowla.Prefix.Scheduled (Ready ready_eventually cutoff cutoff_lower)
open scoped Topology

private theorem inverse_peak {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ Q : ℕ in atTop, 1/(cutoff Q:ℝ) ≤ ξ := by
  filter_upwards [large,(tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_le_const hξ]
    with Q a he
  have hp := zero_lt_one.trans a.q1
  apply le_trans _ he
  apply one_div_le_one_div_of_le hp
  exact_mod_cast (show Q ≤ Q^2 by rw [sq]; exact Nat.le_mul_self Q).trans (cutoff_lower a.ranges)

private theorem inverse_log {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ Q : ℕ in atTop, 1/u Q ≤ ξ^2 := by
  have hl : Tendsto (fun Q => 1/u Q) atTop (𝓝 0) := tendsto_const_nhds.div_atTop u_atTop
  exact hl.eventually_le_const (pow_pos hξ 2)

theorem select (cut : Law.Cut) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Q : ℕ) (ξ δ τ : ℝ),
      Ready N Q ε ∧ 0 < ξ ∧ ξ ≤ 1 ∧ 1 / (cutoff Q:ℝ) ≤ ξ ∧ 1 / u Q ≤ ξ^2 ∧
      480 * rho Q (h Q) * radius Q ≤ ξ^3 ∧ 0 < δ ∧ δ ≤ ε ∧ Seed cut 128 δ Q ∧
      0 < τ ∧ 250000*(128*(4*((e Q δ (h Q))^2+τ)+12*ξ)+
        128*((e Q δ (m Q))^2+τ)+ξ) ≤ ε^2/8192 := by
  obtain ⟨δ,hδp,hδ,hs⟩ := seeds cut 128
  let ξ := min 1 (ε^2 / 10000000000000000)
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hp : ∀ᶠ Q in atTop, (e Q (δ Q) (h Q))^2 ≤ ξ := by
    apply ((e_prefix hδ).pow 2).eventually_le_const
    simpa using hξ
  have hm : ∀ᶠ Q in atTop, (e Q (δ Q) (m Q))^2 ≤ ξ := by
    apply ((e_end hδ).pow 2).eventually_le_const
    simpa using hξ
  have hgood : ∀ᶠ Q in atTop,
      Ready N Q ε ∧ 1 / (cutoff Q:ℝ) ≤ ξ ∧ 1 / u Q ≤ ξ^2 ∧
      480 * rho Q (h Q) * radius Q ≤ ξ^3 ∧ δ Q ≤ ε ∧ Seed cut 128 (δ Q) Q ∧
      (e Q (δ Q) (h Q))^2 ≤ ξ ∧ (e Q (δ Q) (m Q))^2 ≤ ξ :=
    (ready_eventually N hε).and ((inverse_peak hξ).and ((inverse_log hξ).and
      ((prefix_eventually hξ).and ((hδ.eventually_le_const hε).and (hs.and (hp.and hm))))))
  obtain ⟨Q,hr,hK,hu,hρ,hd,hseed,hp',hm'⟩ := hgood.exists
  refine ⟨Q,ξ,δ Q,ξ,hr,hξ,min_le_left _ _,hK,hu,hρ,hδp _,hd,hseed,hξ,?_⟩
  have h₁ : ξ ≤ ε^2 / 10000000000000000 := min_le_right _ _
  linarith only [h₁,hξ,hp',hm']

end ArrayChowla.Sample.Schedule
end
end

-- Chowla.Prefix.Ordinary
/-! # Recovery on ordinary cutoffs

At each target accuracy choose the initial scale, then the two simultaneous
dictionaries, then a single prime band. The resulting ordinary prediction
has an unweighted sliding dictionary of the required size.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Prefix

theorem common_band (cut : Cut) : Combine.Supply cut := by
  intro ε hε N
  obtain ⟨Q, ξ, δ, τ, a, hξ, hξ', hK, hu, hs, _, hδ, hseed, hτ, he⟩ :=
    Sample.Schedule.select cut N hε
  obtain ⟨s⟩ := Bins.Supply.exists_supply a.large.ranges
  obtain ⟨x⟩ := Ascent.books s cut a.large hseed
  exact a.books_candidate x hε hδ hξ hξ' hK hu hs hτ he

theorem ordinary_recovery (u : Cut) : Law.Recovery u :=
  Combine.recovery (common_band u)

end ArrayChowla.Prefix
end
end
