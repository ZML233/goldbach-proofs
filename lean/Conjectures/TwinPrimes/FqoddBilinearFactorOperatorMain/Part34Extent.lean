import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part33Schur
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part25Screen
-- SPDX-License-Identifier: Apache-2.0

-- Extent
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

structure Extent (a : Arena T) (n : ℕ) (Z : ℝ) : Prop where
  big : 2 ≤ Z
  size : (n:ℝ)+1 ≤ Z
  count : T.u ≤ n
  panels : (2:ℝ)^T.u ≤ Z
  plain : Arena.plain T ≤ Z
  mult : Z^200 ≤ a.J
  upper : a.J ≤ Z^201
  majors : 1+a.peak ≤ Z^62
  span : a.saving = Z^20
  spare : Z^2000*changing T n ≤ a.gap

namespace Extent

variable {n : ℕ} {Z : ℝ} (h : a.Extent n Z)
include h

lemma one : 1≤Z := le_trans (by norm_num) h.big
lemma pos : 0<Z := zero_lt_one.trans_le h.one
lemma nle : (n:ℝ) ≤ Z := (le_add_of_nonneg_right zero_le_one).trans h.size
lemma ule : (T.u:ℝ) ≤ Z := (Nat.cast_le.mpr h.count).trans h.nle
lemma gap_lower : Z^2000 ≤ a.gap := by
  have hc : (1:ℝ) ≤ T.bound := by exact_mod_cast T.one
  have ht : 1 ≤ changing T n := one_le_pow₀ (hc.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  exact (le_mul_of_one_le_right (by have := h.pos;positivity) ht).trans h.spare

lemma width : Z^2000 ≤ (Fintype.card K:ℝ)^T.low :=
  h.gap_lower.trans (pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos (α:=K)) a.hsmall)

lemma cost_small : T.cost * Z^1999 ≤ 1 := by
  rw [Palette.cost,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  have hp := h.pos
  exact (mul_le_mul_of_nonneg_right h.plain (pow_nonneg hp.le 1999)).trans
    ((pow_succ' Z 1999).symm.le.trans h.width)

lemma overhead_small : a.overhead ≤ 1/Z^20 := by
  have hp := h.pos
  rw [le_div_iff₀ (by positivity),overhead,mul_comm (T.u:ℝ),mul_assoc T.cost,mul_assoc T.cost]
  apply le_trans _ h.cost_small
  apply mul_le_mul_of_nonneg_left _ T.cost_pos.le
  have h1 := a.peak_nonneg
  calc
    _ ≤ Z*Z^62*Z^20 := by gcongr;exact h.ule;exact h.majors
    _ ≤ _ := by rw [←pow_succ',←pow_add];exact pow_le_pow_right₀ h.one (by decide)

lemma static : a.constantRate ≤ 1/Z^19 := by
  have hp := h.pos
  rw [constantRate,h.span]
  refine (add_le_add_right h.overhead_small _).trans ?_
  rw [←add_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_succ' Z 19]
  exact mul_le_mul_of_nonneg_right (by linarith only [h.big]) (by positivity)

lemma cold : a.cold ≤ a.J*Z^63 := by
  rw [Arena.cold,pow_succ' Z 62]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h.plain h.majors
    (add_nonneg zero_le_one a.peak_nonneg) h.pos.le) a.J_pos.le

lemma hot : a.hot n ≤ Z^2 := by
  have hp := h.pos
  have hg : a.J*changing T n*(1+a.peak)/a.gap ≤ 1 := by
    rw [div_le_iff₀ a.gap_pos,one_mul,mul_right_comm]
    refine le_trans ?_ h.spare
    refine mul_le_mul_of_nonneg_right ?_ (changing_nonneg T n)
    refine (mul_le_mul h.upper h.majors (add_nonneg zero_le_one a.peak_nonneg)
      (by positivity)).trans ?_
    rw [←pow_add]
    exact pow_le_pow_right₀ h.one (by decide)
  exact (add_le_add h.plain hg).trans (by nlinarith only [h.big])

end Extent

end
end ShiftFactor.Arena

-- LocalRate
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

lemma combine_savings {Z W u v : ℝ} {i : ℕ} (hz : 2 ≤ Z) (hw : 0 ≤ W)
    (hu : u ≤ W/Z^(i+1)) (hv : v ≤ W/Z^(i+1)) : u+v ≤ W/Z^i := by
  have hp : 0<Z := by linarith
  refine (add_le_add hu hv).trans ?_
  rw [←add_div,←two_mul,div_le_div_iff₀ (by positivity) (by positivity),
    pow_succ',mul_left_comm W,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz hw) (by positivity)

namespace Extent
variable {n : ℕ} {Z : ℝ} (h : a.Extent n Z)
include h

lemma cheap : (Z^100)⁻¹*a.cold ≤ a.J/Z^37 := by
  have hp := h.pos
  rw [inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right h.cold (by positivity : 0 ≤ Z^37)).trans_eq ?_
  rw [mul_assoc,←pow_add]

lemma dear : Z^100*(n*a.hot n) ≤ a.J/Z^37 := by
  have hp := h.pos
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ h.mult
  have hn := mul_le_mul h.nle h.hot (a.hot_nonneg n) hp.le
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn
    (pow_nonneg hp.le 100)) (pow_nonneg hp.le 37)).trans ?_
  rw [←pow_succ',←pow_add,←pow_add]
  exact pow_le_pow_right₀ h.one (by decide)

lemma rows : a.rowRate n (Z^100) ≤ a.J/Z^36 :=
  combine_savings h.big a.J_pos.le h.cheap h.dear

lemma varying : 2^T.u*a.rowRate n (Z^100) ≤ a.J/Z^19 := by
  have hp := h.pos
  refine (mul_le_mul_of_nonneg_left h.rows (by positivity : (0:ℝ)≤2^T.u)).trans ?_
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm ((2:ℝ)^T.u),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ a.J_pos.le
  refine (mul_le_mul_of_nonneg_right h.panels (pow_nonneg hp.le 19)).trans ?_
  rw [←pow_succ']
  exact pow_le_pow_right₀ h.one (by decide)

lemma norm : a.normRate n (Z^100) ≤ a.J/Z^16 := by
  have hp := h.pos
  refine le_trans (b:=a.J/Z^18) ?_ (div_le_div_of_nonneg_left a.J_pos.le
    (by positivity) (pow_le_pow_right₀ h.one (by decide)))
  refine combine_savings h.big a.J_pos.le ?_ h.varying
  refine (mul_le_mul_of_nonneg_right h.static a.J_pos.le).trans_eq ?_
  rw [one_div,inv_mul_eq_div]

lemma contract (f : Frame K) {t : ℕ} (he : T.u*t ≤ n) (x : T.Node) :
    𝔼 θ, (a.board f).column x t θ ≤ ((a.J/Z^16)^2)^t*prob T.Line x.2 :=
  a.column_bound f (one_le_pow₀ h.one) h.norm (div_pos a.J_pos (pow_pos h.pos _)) he x

end Extent

end
end ShiftFactor.Arena

-- SpectrumBatch
namespace ShiftFactor
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

namespace Plan

lemma series_gap (p : Plan) (w j : ℕ) :
    4*(∑ i ∈ range j, p.C*(p.base^i*w)) ≤ p.base^j*w := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : 1+4*p.C ≤ p.base := by unfold base;have := p.cpos;omega
    rw [sum_range_succ,mul_add,←mul_assoc 4 p.C,pow_succ',mul_assoc p.base]
    refine (Nat.add_le_add_right ih _).trans ?_
    simpa only [add_mul,one_mul] using Nat.mul_le_mul_right (p.base^j*w) h

lemma bands_gap (p : Plan) {m : ℕ} (L : Finset (Fin m)) (w : ℕ) (i : Fin m) :
    4*(∑ j ∈ L with j < i, p.C*(p.base^j.val*w)) ≤ p.base^i.val*w := by
  refine le_trans ?_ (p.series_gap w i.val)
  apply Nat.mul_le_mul_left
  let S := L.filter (· < i)
  have h : S.image Fin.val ⊆ range i.val :=
    image_subset_iff.mpr fun _ hj => mem_range.mpr (mem_filter.mp hj).2
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun j => p.C*(p.base^j*w)) h
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_image Fin.val_injective.injOn] at hh
  exact hh

end Plan

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ}

def Regime.quota {q : ℕ} (r : Regime p q) (n : ℕ) := q^(200*r.order n)
def Regime.cutoff {q : ℕ} (_r : Regime p q) (n : ℕ) := p.width (p.level n)/8

namespace Batch
variable (b : Batch r c n)

def palette : Palette K where
  m := p.count (p.level n)
  I := b.I
  B := b.B
  low := p.width (p.level n)
  high := p.degree (p.level n)
  bound := p.C
  lo := fun i => p.base^i.val*p.width (p.level n)
  hi := fun i => p.C*(p.base^i.val*p.width (p.level n))
  good := fun i P h => by
    change P ∈ band b.H (p.base^i.val*p.width (p.level n)) p.C at h
    obtain ⟨hp,hl,hh,_⟩ := mem_band.mp h
    exact ⟨hp,hl,hh.le⟩
  apart := b.bands.separated
  lower := fun _ => Nat.le_mul_of_pos_left _ (pow_pos p.base_pos _)
  upper := fun i => by
    rw [Plan.degree,←mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right p.base_pos i.isLt.le))
  gap := p.bands_gap _ _
  supply := fun i => (b.bands.mass_bounds i).1
  cap := fun i => (b.bands.mass_bounds i).2
  one := p.cpos

lemma colors : b.palette.u=r.order n := b.number

lemma avoids_shift (P : b.palette.P) : ¬ b.palette.val P ∣ b.H :=
  (b.bands.prime_data (b.palette.color P) _ (b.palette.contains P)).1

def arena (hs : Stage r n) (d : ℕ) : Arena b.palette where
  k := r.quota n
  d := d
  y := b.y
  h := r.cutoff n
  l := r.span n
  half := by
    unfold Regime.cutoff
    have := p.width_pos (p.level n)
    have := b.y_large hs.one
    omega
  large := by
    have := hs.room
    unfold Regime.cutoff Regime.span
    omega
  low := by
    change 4*(p.width (p.level n)/8) ≤ p.width (p.level n)
    omega

end Batch

end
end ShiftFactor

-- Magnitude
namespace ShiftFactor
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

variable {q n : ℕ} {p : Plan} {r : Regime p q}

lemma Regime.order_pow (r : Regime p q) (n : ℕ) : r.order n ≤ q^r.order n :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left r.qlarge _)

lemma Regime.quota_power (r : Regime p q) (n : ℕ) :
    (r.quota n:ℝ)^r.order n=r.factor n^200 := by
  rw [Regime.quota,Nat.cast_pow,←pow_mul,←r.factor_pow,Regime.quad,sq,mul_assoc]

namespace Stage
variable (hs : Stage r n)
include hs

omit hs in
lemma simple_power {u : ℕ} (hu : u ≤ q^r.order n) : (u:ℝ)^r.order n ≤ r.factor n := by
  rw [Regime.factor,Regime.quad,sq,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hu) _

lemma panel_power : (2:ℝ)^r.order n ≤ r.factor n := by
  have h : 2 ≤ q^r.order n :=
    r.qlarge.trans (le_self_pow₀ (by have := r.qlarge;omega) (by have := hs.one;omega))
  simpa only [Nat.cast_ofNat] using simple_power (r:=r) (n:=n) h

lemma quota_bounds : r.factor n^200 ≤ (((r.quota n+1)^r.order n:ℕ):ℝ) ∧
    (((r.quota n+1)^r.order n:ℕ):ℝ) ≤ r.factor n^201 := by
  have h : 1 ≤ r.quota n := Nat.one_le_pow _ _ (by have := r.qlarge;omega)
  push_cast
  constructor
  · rw [←r.quota_power n]
    gcongr
    linarith
  have h' : (r.quota n:ℝ)+1 ≤ 2*r.quota n := by exact_mod_cast (show r.quota n+1 ≤ 2*r.quota n by omega)
  refine (pow_le_pow_left₀ (by positivity) h' (r.order n)).trans ?_
  rw [mul_pow,r.quota_power,pow_succ' (r.factor n) 200]
  exact mul_le_mul_of_nonneg_right hs.panel_power (pow_nonneg hs.factor_pos.le _)

lemma scaled_space :
    2000*r.quad n+(1+r.B*r.order n)*r.order n ≤ r.cutoff n := by
  have h1 := Nat.pow_le_pow_right hs.one (by decide : 2≤3)
  have h2 := Nat.le_self_pow (by decide : 3≠0) (r.order n)
  have h3 := Nat.mul_le_mul_right (r.order n^2)
    (show r.B ≤ r.order n by have := hs.big;omega)
  have he : r.order n * r.order n^2 = r.order n^3 := by ring
  rw [he] at h3
  rw [Regime.cutoff,Regime.quad,add_mul,one_mul,mul_assoc,←sq]
  have := hs.space
  omega

lemma scaled_spare (hc : p.C ≤ n) :
    r.factor n^2000*((p.C:ℝ)+n)^r.order n ≤ (q:ℝ)^r.cutoff n := by
  have he : (p.C:ℝ)+n ≤ (q:ℝ)^(1+r.B*r.order n) := by
    have ht : (n:ℝ) ≤ (q:ℝ)^(r.B*r.order n) :=
      by exact_mod_cast ((Nat.le_succ n).trans (r.small_n hs.one))
    rw [pow_add,pow_one]
    exact (show (p.C:ℝ)+n ≤ 2*n by exact_mod_cast (show p.C+n ≤ 2*n by omega)).trans
      (mul_le_mul r.rq ht (by positivity) (by positivity))
  have hp := hs.factor_pos
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he _)
    (pow_nonneg hp.le _)).trans ?_
  rw [←r.factor_pow,←pow_mul,←pow_add]
  exact pow_le_pow_right₀ r.rq1 hs.scaled_space

end Stage

end
end ShiftFactor

-- Contraction
namespace ShiftFactor.Batch
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)

include b in
lemma order_limit : r.order n ≤ n :=
  (Nat.le_mul_of_pos_right _ (p.width_pos (p.level n))).trans (b.degrees.1.trans b.limit)

lemma extent (hs : Stage r n) (hc : p.C ≤ r.order n) (d : ℕ) :
    (b.arena hs d).Extent n (r.factor n) := by
  have hu := b.order_limit
  refine ⟨hs.factor_big,hs.n_size,b.colors.le.trans hu,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [b.colors];exact hs.panel_power
  · rw [Arena.plain,b.colors]
    exact Stage.simple_power (r:=r) (n:=n) (hc.trans (r.order_pow n))
  · unfold Arena.J Palette.mult
    rw [b.colors];exact hs.quota_bounds.1
  · unfold Arena.J Palette.mult
    rw [b.colors];exact hs.quota_bounds.2
  · change 1+((majors K b.y (r.span n)).card:ℝ) ≤ _
    have h1 := one_le_pow₀ (n:=61) hs.factor_one
    rw [pow_succ' (r.factor n) 61]
    refine (add_le_add h1 (b.major_size hs)).trans ?_
    rw [←two_mul]
    exact mul_le_mul_of_nonneg_right hs.factor_big (zero_le_one.trans h1)
  · exact r.factor_pow _ 20
  rw [Arena.changing,b.colors]
  exact hs.scaled_spare (hc.trans hu)

lemma contraction (hs : Stage r n) (hc : p.C ≤ r.order n) (d : ℕ)
    (f : Frame K) {t : ℕ} (ht : r.order n*t ≤ n) (x : b.palette.Node) :
    𝔼 θ, ((b.arena hs d).board f).column x t θ ≤
      (((b.arena hs d).J/r.factor n^16)^2)^t*Box.prob b.palette.Line x.2 :=
  (b.extent hs hc d).contract f (by rw [b.colors];exact ht) x

end
end ShiftFactor.Batch
