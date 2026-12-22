import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part45StageReady
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part43Blockers
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part25Screen
-- SPDX-License-Identifier: Apache-2.0

-- StackBound
namespace ShiftFactor.Batch
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)

variable {x y z : b.palette.Node} {A B D E G : Finset b.palette.P} {hs : Stage r n} {d : ℕ}

variable {k : ℕ}

omit [Field K] [DecidableEq K] in
lemma prepared_reach {q : ℕ} {r : Regime p q}
    (h : Prepared r c k n) : r.reach n ≤ n :=
  (Nat.le_self_pow (by decide : 2≠0) (r.reach n)).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans h.steps)

lemma stacked_signed (h : Prepared r c k n) :
    |b.stacked h.stage id| ≤ b.mainScale/r.factor n^9 := by
  have ht : ((range (n+1)).card:ℝ) ≤ r.factor n := by
    rw [card_range,Nat.cast_add,Nat.cast_one]
    exact h.stage.n_size
  have hp := h.stage.factor_pos
  have hm := b.scale_nonneg
  refine (sum_abs_bound (by positivity : 0 ≤ b.mainScale/r.factor n^10)
    ht (fun d _ => b.inserted_bound h d)).trans_eq ?_
  field_simp

lemma stacked_abs (h : Prepared r c k n) :
    b.stacked h.stage (fun t => |t|) ≤ b.mainScale*r.factor n^67 := by
  have ht : ((range (n+1)).card:ℝ) ≤ r.factor n := by
    rw [card_range,Nat.cast_add,Nat.cast_one]
    exact h.stage.n_size
  have hp := h.stage.factor_pos
  have hm := b.scale_nonneg
  refine (sum_card_bound (fun d _ => b.inserted_abs h d) (by positivity) ht).trans_eq ?_
  rw [mul_left_comm,pow_succ' (r.factor n) 66]

lemma full_deg (h : Prepared r c k n) (hd : D ∈ b.palette.tower (r.quota n)) :
    b.palette.deg D ≤ n := by
  refine (b.palette.deg_le D).trans (le_trans ?_ (prepared_reach h))
  rw [(Palette.mem_tower.mp hd).size,←Palette.u,b.colors]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))

lemma supply_ample (h : Prepared r c k n) : b.palette.ample (r.quota n) := by
  have he : b.palette.u*r.quota n ≤ n := by
    rw [b.colors]
    exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans
      ((Nat.le_mul_of_pos_right _ h.stage.degree_pos).trans (prepared_reach h))
  have hh := b.extent h.stage h.bound 0
  rw [Palette.ample,mul_comm]
  refine le_trans ?_ hh.cost_small
  apply mul_le_mul_of_nonneg_left _ b.palette.cost_pos.le
  refine (mul_le_mul h.stage.factor_big ((Nat.cast_le.mpr he).trans hh.nle)
    (Nat.cast_nonneg _) h.stage.factor_pos.le).trans ?_
  rw [←sq]
  exact pow_le_pow_right₀ h.stage.factor_one (by decide)

end
end ShiftFactor.Batch

-- StackIdentity
namespace ShiftFactor.Batch
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)

variable {x y z : b.palette.Node} {A B D E G : Finset b.palette.P} {hs : Stage r n} {d : ℕ}

variable {k : ℕ}

def perList (φ : ℝ → ℝ) (D : Finset b.palette.P) :=
  ∑ z ∈ b.starts, if Disjoint D (b.palette.forbid z) then φ (b.rawTerm z.1 z.2) else 0

lemma inserted_eq (hs : Stage r n) (φ : ℝ → ℝ) (d : ℕ) :
    b.inserted hs d φ=∑ D ∈ (b.arena hs d).mids, b.perList φ D := by
  simp only [inserted,additions,sum_filter,sum_product,perList]

lemma stacked_eq (h : Prepared r c k n) (φ : ℝ → ℝ) :
    b.stacked h.stage φ=∑ D ∈ b.palette.tower (r.quota n), b.palette.fuel D*b.perList φ D := by
  have he (D) (hd : D ∈ b.palette.tower (r.quota n)) :
      b.palette.deg D ∈ range (n+1) := mem_range.mpr (Nat.lt_succ_iff.mpr (b.full_deg h hd))
  rw [←sum_fiberwise_of_maps_to he,stacked]
  refine sum_congr rfl fun d _ => ?_
  rw [b.inserted_eq,sum_div]
  refine sum_congr rfl fun D hd => ?_
  have hd' : (b.palette.value D).natDegree=d := (mem_filter.mp hd).2
  rw [Palette.fuel,normP,hd',one_div,inv_mul_eq_div]

end
end ShiftFactor.Batch

-- Success
namespace ShiftFactor.Batch
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)

variable {x y z : b.palette.Node} {A B D E G : Finset b.palette.P} {hs : Stage r n} {d : ℕ}

variable {k : ℕ}

lemma blocker_size (hx : x ∈ b.rowsFor b.collections) :
    (b.palette.blockers x).card ≤ n+n := by
  obtain ⟨h1,h2,_⟩ := b.mem_rowsFor.mp hx
  have he : x.2.card=b.palette.u :=
    (Palette.mem_collections.mp h2).1.size.trans (Nat.mul_one _)
  obtain ⟨hm,hd⟩ := mem_monics.mp (mem_product.mp h1).2
  refine (card_union_le ..).trans (Nat.add_le_add ?_ ?_)
  · rw [he,b.colors]
    exact b.order_limit
  exact (b.palette.factors_card hm.ne_zero).trans (by rw [hd];have := b.profile.sizes;omega)

lemma forbid_size (hs : Stage r n) {z : b.PairIndex} (hz : z ∈ b.starts) :
    ((b.palette.forbid z).card:ℝ) ≤ r.factor n^3 := by
  obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hz).1
  have he : (b.palette.forbid z).card ≤ 4*n := (card_union_le ..).trans
    ((Nat.add_le_add (b.blocker_size h1) (b.blocker_size h2)).trans_eq (by omega))
  have h4 : (4:ℝ) ≤ r.factor n^2 := by nlinarith only [hs.factor_big]
  refine (Nat.cast_le.mpr he).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,pow_succ]
  exact mul_le_mul h4 ((le_add_of_nonneg_right zero_le_one).trans hs.n_size)
    (Nat.cast_nonneg _) (sq_nonneg _)

def success (z : b.PairIndex) := b.palette.supplyFor (r.quota n) (b.palette.forbid z)
def loss (z : b.PairIndex) := b.palette.costsFor (r.quota n) (b.palette.forbid z)

lemma supply_eq (z : b.PairIndex) : b.supply=b.success z+b.loss z :=
  (b.palette.split_supply ..).symm

lemma loss_nonneg (z : b.PairIndex) : 0 ≤ b.loss z := Palette.costsFor_nonneg ..

lemma loss_bound (h : Prepared r c k n) {z : b.PairIndex} (hz : z ∈ b.starts) :
    b.loss z*r.factor n^100 ≤ b.success z := by
  have he := b.extent h.stage h.bound 0
  exact Palette.rare_bound h.stage.factor_big (b.forbid_size h.stage hz)
    (b.supply_ample h) (pow_pos (by have := r.qlarge;omega) _) he.upper he.cost_small

lemma stacked_success (h : Prepared r c k n) (φ : ℝ → ℝ) :
    b.stacked h.stage φ=∑ z ∈ b.starts, b.success z * φ (b.rawTerm z.1 z.2) := by
  rw [b.stacked_eq h]
  simp only [perList,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [success,Palette.supplyFor,sum_mul,sum_filter]
  exact sum_congr rfl fun _ _ => by rw [mul_ite,mul_zero]

end
end ShiftFactor.Batch

-- Absorb
namespace ShiftFactor.Batch
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)

variable {x y z : b.palette.Node} {A B D E G : Finset b.palette.P} {hs : Stage r n} {d : ℕ}

variable {k : ℕ}

lemma error_identity (h : Prepared r c k n) :
    b.supply*b.arcs (minor b.phase) - b.stacked h.stage id =
      ∑ z ∈ b.starts, b.loss z*b.rawTerm z.1 z.2 := by
  rw [b.arcs_start,b.stacked_success h,mul_sum,←sum_sub_distrib]
  exact sum_congr rfl fun z _ => by rw [b.supply_eq z];simp only [id_eq];ring

lemma error_amount (h : Prepared r c k n) :
    |b.supply*b.arcs (minor b.phase) - b.stacked h.stage id| * r.factor n^100 ≤
      b.stacked h.stage (fun t => |t|) := by
  rw [b.error_identity h,b.stacked_success h]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (pow_nonneg h.stage.factor_pos.le _)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun z hz => ?_
  rw [abs_mul,abs_of_nonneg (b.loss_nonneg z),mul_right_comm]
  exact mul_le_mul_of_nonneg_right (b.loss_bound h hz) (abs_nonneg _)

lemma error_budget (h : Prepared r c k n) :
    |b.supply*b.arcs (minor b.phase) - b.stacked h.stage id| ≤ b.mainScale/r.factor n^9 := by
  have hp := h.stage.factor_pos
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h.stage.factor_one (by decide : 9 ≤ 33)) (abs_nonneg _)).trans ?_
  apply le_of_mul_le_mul_right _ (by positivity : 0 < r.factor n^67)
  rw [mul_assoc,←pow_add]
  exact (b.error_amount h).trans (b.stacked_abs h)

theorem minor_bound (h : Prepared r c k n) :
    |b.arcs (minor b.phase)| ≤ b.budget := by
  have hs : 0 < b.supply := (b.supply_ample h).pos
  have hp := h.stage.factor_pos
  have hh := Arena.combine_savings (i:=8) h.stage.factor_big b.scale_nonneg
    (b.error_budget h) (b.stacked_signed h)
  have ht := (abs_add_le _ _).trans hh
  rw [sub_add_cancel,abs_mul,abs_of_pos hs] at ht
  apply le_of_mul_le_mul_left _ hs
  rw [budget,r.factor_pow,←mul_div_assoc,mul_comm b.supply ((Fintype.card K:ℝ)^(n+b.y))]
  exact ht.trans (div_le_div_of_nonneg_left b.scale_nonneg (by positivity)
    (pow_le_pow_right₀ h.stage.factor_one (by decide : 5 ≤ 8)))

end
end ShiftFactor.Batch

-- MinorComplete
namespace ShiftFactor
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

theorem minor_complete : ArcBound true := by
  intro p K _ _ _ r c _ hc _
  obtain ⟨k,hk⟩ := r.prepared hc
  filter_upwards [hk] with n h b
  exact b.minor_bound h

theorem both_goals : MainGoal ∧ SplitGoal := pair_of_minor minor_complete

end
end ShiftFactor
