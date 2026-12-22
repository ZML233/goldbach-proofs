import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part41GoodForm
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part44RemovePairs
-- SPDX-License-Identifier: Apache-2.0

-- StageReady
namespace ShiftFactor
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

variable {p : Plan} {q k n : ℕ} {r : Regime p q} {c : ℝ}

structure Prepared (r : Regime p q) (c : ℝ) (k n : ℕ) : Prop where
  stage : Stage r n
  bound : p.C ≤ r.order n
  pos : 0 < c
  index : 1 ≤ k
  scale : 4 ≤ c*(k:ℝ)
  room : (30*k+2)*r.reach n^2 ≤ n
  cost : divCost k n ≤ (q:ℝ)^n

lemma Stage.q_le (h : Stage r n) : (q:ℝ) ≤ r.factor n :=
  le_self_pow₀ r.rq1 (Nat.one_le_iff_ne_zero.mp h.quad_one)

lemma Stage.div_cost (h : Stage r n) (hw : (2*(2^k-1))*r.quad n ≤ n) :
    divCost k n ≤ (q:ℝ)^n := by
  have he : 2*((n:ℝ)+1) ≤ r.factor n^2 :=
    (mul_le_mul h.factor_big h.n_size (by positivity) h.factor_pos.le).trans_eq (sq _).symm
  refine (pow_le_pow_left₀ (by positivity) he (2^k-1)).trans ?_
  rw [←pow_mul,←r.factor_pow]
  exact pow_le_pow_right₀ r.rq1 hw

lemma Regime.prepared (r : Regime p q) (hc : 0<c) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, Prepared r c k n := by
  obtain ⟨k,hk⟩ := exists_nat_gt (4/c)
  have he := (div_lt_iff₀' hc).mp hk
  have hp : 0 < k := by exact_mod_cast ((div_pos (by norm_num) hc).trans hk)
  refine ⟨k,?_⟩
  filter_upwards [r.ready,r.grows.eventually (eventually_ge_atTop p.C),
    r.reach_tiny (30*k+2),r.outgrows_nat (2*(2^k-1)) 2] with n hs hb hl hd
  exact ⟨hs,hb,hc,hp,he.le,hl,hs.div_cost (hd.trans (Regime.width_le p hs.pos))⟩

namespace Prepared
variable (h : Prepared r c k n)
include h

lemma reach_cost : 30*r.reach n^2*k+2*r.reach n^2 ≤ n := by
  rw [mul_right_comm,←add_mul]
  exact h.room

lemma steps : 2*r.reach n^2 ≤ n := le_trans (Nat.le_add_left ..) h.reach_cost

lemma reach_small : (r.reach n:ℝ) ≤ c*n := by
  have ht := Nat.le_self_pow (by decide : 2≠0) (r.reach n)
  have hi : r.reach n*k ≤ n :=
    (Nat.mul_le_mul_right k (ht.trans (Nat.le_mul_of_pos_left _ (by decide : 0<30)))).trans
      ((Nat.le_add_right _ _).trans h.reach_cost)
  calc
    _ ≤ c*k*r.reach n := le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [h.scale])
    _ ≤ _ := by
      rw [mul_assoc,mul_comm (k:ℝ)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi) h.pos.le

end Prepared

end
end ShiftFactor

-- ReadyScene
namespace ShiftFactor.Batch
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)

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

lemma horizontal_bound (h : Prepared r c k n) (hd : d+b.y ≤ r.reach n) :
    d+b.y+b.D.natDegree+b.a ≤ b.j := by
  have hv : ((d+b.y:ℕ):ℝ) ≤ c*n := (Nat.cast_le.mpr hd).trans h.reach_small
  have he : ((d+b.y:ℕ):ℝ)+n ≤ (b.j:ℝ)+b.j := by linarith only [hv,b.profile.longer]
  have ht : d+b.y+n ≤ b.j+b.j := by exact_mod_cast he
  have := b.profile.sizes
  omega

lemma tail_large (h : Prepared r c k n) (s : ℕ) :
    tau b.H*(Fintype.card K:ℝ)^(30*r.reach n^2) ≤
    (Fintype.card K:ℝ)^(s+b.D.natDegree+b.a) := by
  apply tau_room b.shift_ne b.shift_le h.index h.cost
  have he : 4*(n:ℝ) ≤ (b.a:ℝ)*k := by
    calc
      _ ≤ c*k*n := mul_le_mul_of_nonneg_right h.scale (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right b.profile.admissible.1 (Nat.cast_nonneg _)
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
      b.horizontal_bound h hd,by have := b.profile.sizes;omega,
      b.H,b.shift_ne,b.shift_le,b.avoids_shift,by rw [b.arena_reach];exact b.tail_large h s⟩
  exact ⟨S,rfl,rfl,rfl⟩

end
end ShiftFactor.Batch

-- ListBudget
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

omit [DecidableEq K] in
lemma fresh_price (T : Palette K) (D : Finset T.P) :
    ∑ A ∈ T.fresh D, T.fuel A ≤ plain T := by
  refine le_trans ?_ (Palette.sum_rates (T:=T) (L:=T.I) (Subset.refl T.I))
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ h => Palette.mem_options.mpr (Palette.mem_fresh.mp h).1)
    (fun _ _ _ => (T.fuel_pos _).le)

lemma list_budget (a : Arena T) :
    (∑ G ∈ a.lists, T.fuel G)*a.J ≤ T.reserve a.k*plain T := by
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (show (∑ G ∈ a.lists, T.fuel G) ≤
    T.reserve (a.k+1) from sum_le_sum_of_subset_of_nonneg
      (fun _ hg => Palette.mem_tower.mpr (a.mem_lists.mp hg).1) (fun _ _ _ => (T.fuel_pos _).le)) a.J_pos.le).trans ?_
  rw [J,T.reserve_succ,Palette.reserve,sum_mul]
  refine sum_le_sum fun D _ => mul_le_mul_of_nonneg_left ?_ (T.fuel_pos _).le
  exact fresh_price T D

omit [DecidableEq K] in
lemma reserve_nonneg (T : Palette K) (k : ℕ) : 0 ≤ T.reserve k :=
  sum_nonneg (fun _ _ => (T.fuel_pos _).le)

lemma Scene.population_bound {n : ℕ} {Z : ℝ} (S : a.Scene n Z) :
    S.population * a.J / (Fintype.card K:ℝ)^a.d ≤
      ((Fintype.card K:ℝ)^(n+a.y)*T.reserve a.k)*Z := by
  rw [population,capacity,S.scale,mul_assoc]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (a.list_budget.trans (mul_le_mul_of_nonneg_left S.ext.plain (reserve_nonneg ..)))
    (by positivity)) (by positivity)).trans_eq ?_
  rw [div_eq_iff (by positivity),s,show n+(a.d+a.y)=n+a.y+a.d by omega,pow_add _ _ a.d]
  ring

end
end ShiftFactor.Arena

-- InsertedBound
namespace ShiftFactor.Batch
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)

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
end ShiftFactor.Batch
