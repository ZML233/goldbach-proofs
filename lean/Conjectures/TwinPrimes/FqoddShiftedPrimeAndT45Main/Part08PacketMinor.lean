import Conjectures.TwinPrimes.FqoddShiftedPrimeAndT45Main.Part07PacketLocal
-- SPDX-License-Identifier: Apache-2.0

-- PacketMinor
-- ReadyScene
namespace ShiftFactor.Packet
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet true r c n)

variable {x y z : b.palette.Node} {A B D E G : Finset b.palette.P} {hs : Stage r n} {d : ℕ}

variable {k : ℕ}

lemma arena_reach (hs : Stage r n) (d : ℕ) : (b.arena hs d).reach=r.reach n := by
  rw [Arena.reach,Palette.reach,b.colors];rfl

lemma available (hs : Stage r n) (hd : d+b.y ≤ r.reach n) :
    (b.arena hs d).Window := by
  refine ⟨?_,?_,?_,hs.degree_pos,b.y_large hs.one,?_⟩
  · rw [b.colors]
    exact hs.one
  · have := hs.room
    have := hs.quad_one
    change 1 ≤ p.width (p.level n)/8
    omega
  · change 8*(p.width (p.level n)/8) ≤ p.width (p.level n)
    omega
  rw [b.arena_reach]
  exact hd

lemma horizontal_bound (hd : d+b.y ≤ r.reach n) :
    d+b.y+b.D.natDegree+b.a ≤ b.j :=
  (Nat.add_le_add_right (Nat.add_le_add_right hd _) _).trans (b.room rfl)

lemma tail_large (h : Prepared r c k n) (s : ℕ) :
    tau b.H*(Fintype.card K:ℝ)^(30*r.reach n^2) ≤
    (Fintype.card K:ℝ)^(s+b.D.natDegree+b.a) := by
  apply tau_room b.shift_ne b.shift_le h.index h.cost
  have he : 4*(n:ℝ) ≤ (b.a:ℝ)*k := by
    calc
      _ ≤ c*k*n := mul_le_mul_of_nonneg_right h.scale (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right b.profile.minA (Nat.cast_nonneg _)
  have hu : 4*n ≤ b.a*k := by exact_mod_cast he
  have ht := h.reach_cost
  rw [add_mul _ b.a]
  omega

theorem realized (h : Prepared r c k n) (hd : d+b.y ≤ r.reach n) :
    ∃ S : b.FieldScene h.stage d, b.Realizes S := by
  have hw := b.available h.stage hd
  have ht := hw.step_le
  rw [b.arena_reach] at ht
  let s := (b.arena h.stage d).s
  let S : b.FieldScene h.stage d :=
    ⟨hw,b.extent h.stage h.bound d,ht.trans h.steps,s+b.D.natDegree+b.a,b.j,
      b.horizontal_bound hd,by have := b.profile.sizes;omega,
      b.H,b.shift_ne,b.shift_le,b.avoids_shift,by rw [b.arena_reach];exact b.tail_large h s⟩
  exact ⟨S,rfl,rfl,rfl⟩

end
end ShiftFactor.Packet

-- InsertedBound
namespace ShiftFactor.Packet
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet true r c n)

variable {x y z : b.palette.Node} {A B D E G : Finset b.palette.P} {hs : Stage r n} {d : ℕ}

def supply := b.palette.reserve (r.quota n)
def mainScale := (Fintype.card K:ℝ)^(n+b.y) * b.supply
def stacked (hs : Stage r n) (φ : ℝ → ℝ) :=
  ∑ d ∈ range (n+1), b.inserted hs d φ / (Fintype.card K:ℝ)^d

lemma scale_nonneg : 0 ≤ b.mainScale :=
  mul_nonneg (by positivity) (Arena.reserve_nonneg ..)

variable {k : ℕ}

lemma large_empty (hs : Stage r n) (hd : ¬d+b.y ≤ r.reach n) (φ : ℝ → ℝ) :
    b.inserted hs d φ=0 := by
  rw [inserted,b.over_width_empty hs d (by rw [b.arena_reach];exact lt_of_not_ge hd),sum_empty]

lemma inserted_bound (h : Prepared r c k n) (d : ℕ) :
    |b.inserted h.stage d id / (Fintype.card K:ℝ)^d| ≤ b.mainScale / r.factor n^10 := by
  have hp := h.stage.factor_pos
  have hm := b.scale_nonneg
  rw [abs_div,abs_of_pos (by positivity : 0<(Fintype.card K:ℝ)^d)]
  by_cases hd : d+b.y ≤ r.reach n
  · obtain ⟨S,hS⟩ := b.realized h hd
    have he : S.population*(b.arena h.stage d).J/(Fintype.card K:ℝ)^d ≤
        b.mainScale*r.factor n := S.population_bound
    refine (div_le_div_of_nonneg_right (hS.signed h.stage.q_le) (by positivity)).trans ?_
    rw [div_right_comm]
    refine (div_le_div_of_nonneg_right he (pow_nonneg hp.le _)).trans_eq ?_
    field_simp
  rw [b.large_empty h.stage hd,abs_zero,zero_div]
  positivity

lemma inserted_abs (h : Prepared r c k n) (d : ℕ) :
    b.inserted h.stage d (fun t => |t|) / (Fintype.card K:ℝ)^d ≤ b.mainScale*r.factor n^66 := by
  have hp := h.stage.factor_pos
  have hm := b.scale_nonneg
  by_cases hd : d+b.y ≤ r.reach n
  · obtain ⟨S,hS⟩ := b.realized h hd
    have he : S.population*(b.arena h.stage d).J/(Fintype.card K:ℝ)^d ≤
        b.mainScale*r.factor n := S.population_bound
    refine (div_le_div_of_nonneg_right hS.absolute (by positivity)).trans ?_
    rw [mul_div_right_comm,pow_succ' (r.factor n) 65,←mul_assoc]
    exact mul_le_mul_of_nonneg_right he (by positivity)
  rw [b.large_empty h.stage hd,zero_div]
  positivity

end
end ShiftFactor.Packet

-- StackBound
namespace ShiftFactor.Packet
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet true r c n)

variable {x y z : b.palette.Node} {A B D E G : Finset b.palette.P} {hs : Stage r n} {d : ℕ}

variable {k : ℕ}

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
  refine (b.palette.deg_le D).trans (le_trans ?_ (Batch.prepared_reach h))
  rw [(Palette.mem_tower.mp hd).size,←Palette.u,b.colors]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))

lemma supply_ample (h : Prepared r c k n) : b.palette.ample (r.quota n) := by
  have he : b.palette.u*r.quota n ≤ n := by
    rw [b.colors]
    exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans
      ((Nat.le_mul_of_pos_right _ h.stage.degree_pos).trans (Batch.prepared_reach h))
  have hh := b.extent h.stage h.bound 0
  rw [Palette.ample,mul_comm]
  refine le_trans ?_ hh.cost_small
  apply mul_le_mul_of_nonneg_left _ b.palette.cost_pos.le
  refine (mul_le_mul h.stage.factor_big ((Nat.cast_le.mpr he).trans hh.nle)
    (Nat.cast_nonneg _) h.stage.factor_pos.le).trans ?_
  rw [←sq]
  exact pow_le_pow_right₀ h.stage.factor_one (by decide)

end
end ShiftFactor.Packet

-- StackIdentity
namespace ShiftFactor.Packet
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet true r c n)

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
end ShiftFactor.Packet

-- Success
namespace ShiftFactor.Packet
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet true r c n)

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
end ShiftFactor.Packet

-- Absorb
namespace ShiftFactor.Packet
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet true r c n)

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
end ShiftFactor.Packet
