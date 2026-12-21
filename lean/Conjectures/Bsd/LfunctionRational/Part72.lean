import Conjectures.Bsd.LfunctionRational.Part68
import Conjectures.Bsd.LfunctionRational.Part69
import Conjectures.Bsd.LfunctionRational.Part71
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Rotor -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {B G : Span F} {x y ζ : F} {r n : ℕ} {σ : F ≃+* F}
open Finset


structure Rotor (B G : Span F) (y ζ : F) (r : ℕ) (σ : F ≃+* F) : Prop where
  base : Factored B
  generate : G = adj B y
  ne : y ≠ 0
  branch : y ^ r ∈ B
  radical : ∀ a ∈ B, a ^ r ∈ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y ^ r)) * B → a ∈ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y ^ r)) * B
  pos : 0 < r
  tame : UnitAt B (r : F)
  root : ζ ∈ B
  prim : IsPrimitiveRoot ζ r
  fixes : ∀ a ∈ B, σ a = a
  turn : σ y = ζ * y
  order : σ ^ r = 1

namespace Rotor
variable (c : Rotor B G y ζ r σ)
include c

lemma box : Box G := c.generate ▸ c.base.box.box_adj y
lemma le : B ≤ G := c.generate ▸ le_adj _ _
lemma y_mem : y ∈ G := c.generate ▸ c.base.box.mem_adj _
lemma fixes_root : σ ζ = ζ := c.fixes _ c.root

omit c in
lemma next (σ : F ≃+* F) (x : F) (i : ℕ) : σ ((σ ^ i) x) = (σ ^ (i+1)) x := by
  rw [pow_succ']; rfl

omit c in
lemma iterate_fixed (e : σ x = x) (i : ℕ) : (σ ^ i) x = x := by
  induction i with
  | zero => simp
  | succ i ih => rw [←Rotor.next,ih,e]

lemma cycle_y (i : ℕ) : (σ ^ i) y = ζ ^ i * y := by
  induction i with
  | zero => simp
  | succ i ih => rw [←Rotor.next,ih,map_mul,map_pow,c.fixes_root,c.turn,←mul_assoc,pow_succ]

lemma cycle (hx : x ∈ G) (i : ℕ) : (σ ^ i) x ∈ G := by
  rw [c.generate] at hx
  refine adj_induction (p := fun x => (σ ^ i) x ∈ G) (by simp)
    (fun _ _ a b => by rw [map_add]; exact add_mem a b) (fun a ha n => ?_) hx
  rw [map_mul,map_pow,c.cycle_y,iterate_fixed (c.fixes _ ha)]
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.times (Weave.pow ζ i) y; let _d1 := Weave.pow _d0 n; let _d2 := Weave.times a _d1; have _d3 := Weave.backward B G (le c); let _d4 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) n; let _d5 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ζ)) i; (fun h_1 ↦ h (Weave.memForward _d2 G h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one F) G (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) G (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1))) (atom_mul a _d1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (Weave.s_one F) G B (Weave.memBackward a B ha) _d3) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) G G _d4 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) _d4 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) _d4 (atom_pow _d0 n))) (Weave.m_diag _d4 G (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) n) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) G G (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow ζ i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) G (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow ζ i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))) (atom_mul (Weave.pow ζ i) y)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow ζ i)) G G _d5 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow ζ i)) _d5 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow ζ i)) _d5 (atom_pow ζ i))) (Weave.m_diag _d5 G (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ζ)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ζ)) i) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ζ)) G G B (Weave.memBackward ζ B c.root) (Weave.m_pre B G G G _d3 (box c).2)))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) G G G (Weave.memBackward y G (y_mem c)) (box c).2)))))))

lemma pow_cycle (i : ℕ) : (ζ ^ i) ^ r = 1 := by
  rw [pow_right_comm,c.prim.pow_eq_one, one_pow]

lemma phase {i : ℕ} (nd : ¬ r ∣ i) :
    ∑ j ∈ range r, (ζ ^ i) ^ j = 0 := by
  have h := geom_sum_mul (ζ ^ i) r
  rw [c.pow_cycle, sub_self, mul_eq_zero, sub_eq_zero] at h
  exact h.resolve_right (mt (c.prim.dvd_of_pow_eq_one i) nd)

lemma trace_mem (hx : x ∈ G) : ∑ i ∈ range r, (σ ^ i) x ∈ B := by
  rw [c.generate] at hx
  refine adj_induction (p := fun x => ∑ i ∈ range r, (σ ^ i) x ∈ B)
    (by simp) (fun _ _ a b => by simpa [sum_add_distrib] using add_mem a b)
    (fun a ha k => ?_) hx
  simp_rw [map_mul,map_pow,c.cycle_y,iterate_fixed (c.fixes _ ha),
    mul_pow,show ∀ i, (ζ ^ i) ^ k = (ζ ^ k) ^ i from fun i => pow_right_comm ζ i k]
  by_cases d : r ∣ k
  · obtain ⟨l,rfl⟩ := d
    refine sum_mem fun _ _ => ?_
    rw [pow_mul y]
    focus (rename_i _ri0 _ri1 _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.pow ζ (r * l); let _d1 := Weave.pow _d0 _ri1; let _d2 := Weave.pow (Weave.pow y r) l; let _d3 := Weave.times _d1 _d2; let _d4 := Weave.times a _d3; let _d5 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _ri1; let _d6 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ζ)) (r * l); let _d7 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y r)) l; (fun h_1 ↦ h (Weave.memForward _d4 B h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.s_one F) B (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) B (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3))) (atom_mul a _d3)) (Weave.memBackward a B ha) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) B B (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) B (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2))) (atom_mul _d1 _d2)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) B B _d5 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) _d5 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) _d5 (atom_pow _d0 _ri1))) (Weave.m_diag _d5 B (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _ri1) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) B B _d6 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d6 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d6 (atom_pow ζ (r * l)))) (Weave.m_diag _d6 B (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ζ)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ζ)) (r * l)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ζ)) B B B (Weave.memBackward ζ B c.root) c.base.box.2))))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) B B _d7 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) _d7 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) _d7 (atom_pow (Weave.pow y r) l))) (Weave.m_diag _d7 B (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y r)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y r)) l) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y r)) B B B (Weave.memBackward (Weave.pow y r) B c.branch) c.base.box.2)))))))
  rw [←mul_sum,←sum_mul,c.phase d]
  simp

lemma fixed (hx : x ∈ G) (e : σ x = x) : x ∈ B := by
  have h : (r : F)*x ∈ B := by
    simpa [iterate_fixed e] using c.trace_mem hx
  focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cn F r)); let _d1 := Weave.inv (Weave.cn F r); let _d2 := _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)); have _d3 := c.tame; have _d4 := Weave.van_iff (Weave.cn F r); let _d5 := Weave.times (Weave.cn F r) x; (fun h ↦ h_1 (Weave.memForward x B h)) (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) B (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) B _d2 (Weave.backward (Weave.s_one F) _d2 (Weave.inv_ge (Weave.cn F r) fun h ↦ (fun h ↦ _d3.1 (_d4.mp (Weave.memForward (Weave.cn F r) (Weave.s_zero F) h))) (Weave.memBackward (Weave.cn F r) (Weave.s_zero F) (_d4.mpr h)))) (Weave.m_prod _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) B (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cn F r)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) B (Weave.ident _d2) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cn F r)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) B (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (_d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x))) (atom_mul (Weave.cn F r) x)) (Weave.memBackward _d5 B h)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) B B B (Weave.memBackward _d1 B _d3.3) c.base.box.2))))))


lemma norm_fixed (x : F) : σ ((Twist.run (Twist.norm r) σ) x) = (Twist.run (Twist.norm r) σ) x := by
  change σ (∏ i ∈ range r, (σ ^ i) x) = ∏ i ∈ range r, (σ ^ i) x
  simp_rw [map_prod, Rotor.next]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero c.pos.ne'
  rw [prod_range_succ,prod_range_succ',c.order,pow_zero]

lemma norm_dvd (hx : x ∈ G) : (Twist.run (Twist.norm r) σ) x ∈ G * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero c.pos.ne'
  change ∏ i ∈ range (k+1), (σ ^ i) x ∈ _
  rw [prod_range_succ',pow_zero]
  exact Span.mul_mem (c.box.prod_mem fun _ _ => c.cycle hx _) (mem_atom x)

lemma norm_mem (hx : x ∈ G) : (Twist.run (Twist.norm r) σ) x ∈ B :=
  c.fixed (by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul G (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); (fun h_1 ↦ h (Weave.memForward ((Twist.norm r).run σ x) G h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom ((Twist.norm r).run σ x)) (Weave.s_one F) G _d0 (Weave.memBackward ((Twist.norm r).run σ x) _d0 (norm_dvd c hx)) (Weave.m_prod' _d0 (Weave.s_one F) G (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) G G (Weave.ident _d0) (Weave.memBackward x G hx) (box c).2))))) (c.norm_fixed _)

lemma bound_fixed (hx : x ∈ boundSpan G) (e : σ x = x) : x ∈ B := by
  obtain ⟨d,nd,h⟩ := c.box.mem_boundSpan.mp hx
  refine c.base.sealed.close ⟨(Twist.run (Twist.norm r) σ) d, Twist.ne _ _ nd, fun k => ?_⟩
  refine c.fixed ?_ (by rw [map_mul,c.norm_fixed,map_pow,e])
  have hd : d ∈ G := by simpa using h 0
  focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.times ((Twist.norm r).run σ d) (Weave.pow x k); let _d1 := Weave.s_mul G (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)); let _d2 := Weave.times d (Weave.pow x k); (fun h ↦ h_1 (Weave.memForward _d0 G h)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) G (OAI.NumberTheory.RankCircuits.XL.Silk.atom ((Twist.norm r).run σ d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x k)) _d1 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom ((Twist.norm r).run σ d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x k))) (atom_mul ((Twist.norm r).run σ d) (Weave.pow x k))) (Weave.memBackward ((Twist.norm r).run σ d) _d1 (norm_dvd c hd)) (Weave.m_swap _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x k)) G (Weave.m_prod' _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x k)) G (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) G (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.ident _d1) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x k))) (atom_mul d (Weave.pow x k))) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) G G (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) G G G (Weave.memBackward _d2 G (h k)) (box c).2)))))))

lemma cycle_bound (hx : x ∈ boundSpan G) (i : ℕ) : (σ ^ i) x ∈ boundSpan G := by
  obtain ⟨d,nd,h⟩ := c.box.mem_boundSpan.mp hx
  exact c.box.mem_boundSpan.mpr ⟨(σ ^ i) d,(map_ne_zero _).mpr nd,
    fun k => by simpa using c.cycle (h k) i⟩

lemma bound_eigen (hx : x ∈ boundSpan G)
    {i : ℕ} (hi : i < r) (e : ζ ^ i * σ x = x) : x ∈ G := by
  rcases Nat.eq_zero_or_pos i with rfl | p
  · exact c.le (c.bound_fixed hx (by simpa using e))
  have hpow : x ^ r ∈ B := c.bound_fixed (c.box.box_boundSpan.pow_mem hx r) (by
    rw [map_pow]
    simpa [mul_pow,c.pow_cycle] using congrArg (· ^ r) e)
  have hd : y ^ i * x ∈ B := c.bound_fixed
    (by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.times (Weave.pow y i) x; let _d1 := Weave.ghost (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) i; let _d2 := Weave.s_mul _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); let _d3 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) i; have _d4 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); have _d5 := Weave.memBackward y G (y_mem c); have _d6 := box c; have _d7 := Weave.backward G (boundSpan G) (Box.le_boundSpan _d6); (fun h_1 ↦ h (Weave.memForward _d0 (boundSpan G) h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) (boundSpan G) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d2 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x))) (atom_mul (Weave.pow y i) x)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y i)) (Weave.s_one F) _d2 _d3 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y i)) _d3 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y i)) _d3 (atom_pow y i))) (Weave.backward _d3 _d2 (Weave.splitLE (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) i p))) (Weave.m_swap _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (boundSpan G) (Weave.m_prod' _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (boundSpan G) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) _d1 (boundSpan G) (Weave.ident _d2) (_d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (boundSpan G) (boundSpan G) (_d4 (Weave.s_one F) (boundSpan G) G _d5 _d7) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (boundSpan G) (boundSpan G) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (boundSpan G) (boundSpan G) (boundSpan G) (Weave.memBackward x (boundSpan G) hx) (Box.box_boundSpan _d6).2))) (Weave.m_diag _d1 (boundSpan G) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.ghostDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) i) (_d4 (boundSpan G) (boundSpan G) G _d5 (Weave.m_pre G (boundSpan G) (boundSpan G) (boundSpan G) _d7 (Box.box_boundSpan _d6).2)))))))))
    (by rw [map_mul,map_pow,c.turn,mul_pow,mul_comm (ζ^i),mul_assoc,e])
  have div : y ^ i * x ∈ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y ^ r)) * B := c.radical _ hd (by
    rw [mul_pow, pow_right_comm]
    focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.pow (Weave.pow y r) i; let _d1 := Weave.times _d0 (Weave.pow x r); let _d2 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y r)) B; let _d3 := Weave.ghost (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y r)) i; let _d4 := Weave.s_mul _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y r)); let _d5 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y r)) i; (fun h_1 ↦ h (Weave.memForward _d1 _d2 h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x r)) _d4 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x r))) (atom_mul _d0 (Weave.pow x r))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) _d4 _d5 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d5 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d5 (atom_pow (Weave.pow y r) i))) (Weave.backward _d5 _d4 (Weave.splitLE (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y r)) i p))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x r)) _d4 _d2 B (Weave.memBackward (Weave.pow x r) B hpow) (Weave.m_swap _d4 B _d2 (Weave.m_prod _d4 B _d2 _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y r)) B (Weave.ident _d4) (Weave.m_diag _d3 B (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y r)) (Weave.ghostDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y r)) i) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y r)) B B B (Weave.memBackward (Weave.pow y r) B c.branch) c.base.box.2)) (Weave.ident _d2))))))))
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi.le
  rw [hj] at div
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y i)); let _d1 := _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.pow y i))); let _d2 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); let _d3 := _d2 i; have _d4 := Weave.m_pre _d3; have _d5 := Weave.backward _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y i)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y i)) _d3 (atom_pow y i)); let _d6 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y (i.add j))) B; have _d7 := Weave.ident _d1; let _d8 := Weave.times (Weave.pow y i) x; let _d9 := _d2 j; let _d10 := _d2 (i.add j); have _d11 := Weave.m_swap _d9; (fun h_1 ↦ h (Weave.memForward x G h_1)) (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) G (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) G _d1 (Weave.backward (Weave.s_one F) _d1 (Weave.inv_ge (Weave.pow y i) fun h ↦ (fun h ↦ (fun h ↦ (fun h ↦ c.ne ((Weave.van_iff y).mp (Weave.memForward y (Weave.s_zero F) h))) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.s_zero F) (Weave.powZeroBack (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) i (Weave.forward _d3 (Weave.s_zero F) h)))) (_d4 (Weave.s_one F) (Weave.s_zero F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y i)) _d5 h)) (Weave.memBackward (Weave.pow y i) (Weave.s_zero F) ((Weave.van_iff (Weave.pow y i)).mpr h)))) (Weave.m_prod _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) G (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.pow y i))) _d6 _d7 (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d8)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d8)) (_d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x))) (atom_mul (Weave.pow y i) x)) (Weave.memBackward _d8 _d6 div)) (Weave.m_swap _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.pow y i))) G (Weave.m_prod _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.pow y i))) G (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y (i.add j))) B _d9 (Weave.ident _d6) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y (i.add j))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.pow y i))) _d9 _d10 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y (i.add j))) _d10 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y (i.add j))) _d10 (atom_pow y (i.add j)))) (Weave.m_prod _d10 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.pow y i))) _d9 _d3 _d9 _d1 (Weave.eqL _d10 (Weave.s_mul _d3 _d9) (Weave.powAdd (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) i j)) (_d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.pow y i))) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y i)) _d5 _d7) (Weave.m_swap _d1 _d9 _d9 (Weave.m_pre _d1 _d9 _d9 (Weave.s_one F) (Weave.backward _d1 (Weave.s_one F) (Weave.inv_le (Weave.pow y i))) (_d11 (Weave.s_one F) _d9 (Weave.m_refl _d9)))))) (Weave.m_pre B _d9 G G (Weave.backward B G (le c)) (_d11 G G (Weave.m_diag _d9 G (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) j) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) G G G (Weave.memBackward y G (y_mem c)) (box c).2)))))))))))

lemma bound_coeff (hx : x ∈ boundSpan G) {i : ℕ} (hi : i < r) :
    ∑ j ∈ range r, (ζ ^ i) ^ j * (σ ^ j) x ∈ G := by
  refine c.bound_eigen (sum_mem (fun j _ => ?_)) hi ?_
  · focus (rename_i _ri0 _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.pow (Weave.pow ζ i) j; let _d1 := Weave.times _d0 (DFunLike.coe (σ ^ j) x); let _d2 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow ζ i)) j; let _d3 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ζ)) i; have _d4 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ζ)); have _d5 := box c; (fun h_1 ↦ h (Weave.memForward _d1 (boundSpan G) h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) (boundSpan G) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe (σ ^ j) x)) _d2 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe (σ ^ j) x))) (atom_mul _d0 (DFunLike.coe (σ ^ j) x))) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d2 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d2 (atom_pow (Weave.pow ζ i) j))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe (σ ^ j) x)) _d2 (boundSpan G) (boundSpan G) (Weave.memBackward (DFunLike.coe (σ ^ j) x) (boundSpan G) (cycle_bound c hx j)) (Weave.m_swap _d2 (boundSpan G) (boundSpan G) (Weave.m_diag _d2 (boundSpan G) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow ζ i)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow ζ i)) j) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow ζ i)) (boundSpan G) (boundSpan G) _d3 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow ζ i)) _d3 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow ζ i)) _d3 (atom_pow ζ i))) (Weave.m_diag _d3 (boundSpan G) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ζ)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ζ)) i) (_d4 (boundSpan G) (boundSpan G) G (_d4 (Weave.s_one F) G B (Weave.memBackward ζ B c.root) (Weave.backward B G (le c))) (Weave.m_pre G (boundSpan G) (boundSpan G) (boundSpan G) (Weave.backward G (boundSpan G) (Box.le_boundSpan _d5)) (Box.box_boundSpan _d5).2))))))))))
  simp_rw [map_sum,mul_sum,map_mul,map_pow,c.fixes_root,Rotor.next,←mul_assoc,←pow_succ']
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero c.pos.ne'
  rw [sum_range_succ,sum_range_succ',c.order,c.pow_cycle,pow_zero,pow_zero]

theorem sealed : Sealed G := by
  refine ⟨c.box,fun x hx => ?_⟩
  have h : ∑ i ∈ range r, ∑ j ∈ range r, (ζ ^ j) ^ i * (σ ^ j) x ∈ G := by
    refine sum_mem fun i hi => ?_
    simp_rw [show ∀ j, (ζ ^ j) ^ i = (ζ ^ i) ^ j from fun _ => pow_right_comm ..]
    exact c.bound_coeff (c.box.mem_boundSpan.mpr hx) (mem_range.mp hi)
  rw [sum_comm,sum_eq_single_of_mem 0 (mem_range.mpr c.pos)] at h
  · have : (r:F)*x ∈ G := by simpa using h
    focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cn F r)); let _d1 := Weave.inv (Weave.cn F r); let _d2 := _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)); have _d3 := c.tame; have _d4 := Weave.van_iff (Weave.cn F r); let _d5 := Weave.times (Weave.cn F r) x; have _d6 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)); (fun h_1 ↦ h (Weave.memForward x G h_1)) (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) G (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) G _d2 (Weave.backward (Weave.s_one F) _d2 (Weave.inv_ge (Weave.cn F r) fun h ↦ (fun h ↦ _d3.1 (_d4.mp (Weave.memForward (Weave.cn F r) (Weave.s_zero F) h))) (Weave.memBackward (Weave.cn F r) (Weave.s_zero F) (_d4.mpr h)))) (Weave.m_prod _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) G (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cn F r)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (Weave.ident _d2) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (_d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x))) (atom_mul (Weave.cn F r) x)) (_d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) G G (_d6 (Weave.s_one F) G B (Weave.memBackward _d1 B _d3.3) (Weave.backward B G (le c))) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) G G (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) G G G (Weave.memBackward _d5 G this) (box c).2))))))))
  intro j hj nz
  rw [←sum_mul,c.phase (fun d =>
    (mem_range.mp hj).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) d)), zero_mul]

end Rotor

end OAI.NumberTheory.RankCircuits.XL.Silk
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Burn -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk


variable {F : Type*} [Field F]
variable {B G P : Span F} {x y ζ : F} {r n : ℕ} {σ : F ≃+* F}
open Finset

namespace Rotor

def Reach (B G : Span F) (n : ℕ) (x : F) : Prop :=
  ∀ P, Bond G P → ∃ a ∈ B, ∃ b ∈ B, a ^ n = x * b ∧ b ∉ P

variable (c : Rotor B G y ζ r σ)
include c

lemma cycle_iff {i : ℕ} (hi : i < r) : (σ ^ i) x ∈ G ↔ x ∈ G := by
  refine ⟨fun h => ?_,fun h => c.cycle h i⟩
  have g : (σ ^ (r-i) * σ ^ i) x ∈ G := c.cycle h (r-i)
  rw [←pow_add,Nat.sub_add_cancel hi.le,c.order] at g
  exact g

lemma cycle_bond (h : Bond G P) {i : ℕ} (hi : i < r) :
    Bond G (air (σ ^ i).symm P) := by
  have e : air (σ ^ i).symm G = G := Span.ext fun _ => by
    rw [mem_air_equiv,RingEquiv.symm_symm,c.cycle_iff hi]
  simpa only [e] using h.air_bond (σ ^ i).symm


lemma norm_reach (h : CutPower G n x) : Reach B G n ((Twist.run (Twist.norm r) σ) x) := by
  classical
  intro P hp
  obtain ⟨a,ha,b,hb,e,g⟩ := h ((range r).image fun i => air (σ ^ i).symm P)
    (by
      intro _ h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact c.cycle_bond hp (mem_range.mp hi))
  refine ⟨_,c.norm_mem ha,_,c.norm_mem hb,?_,?_⟩
  · simpa only [Twist.run,map_pow,map_mul,prod_pow,prod_mul_distrib]
      using congrArg (Twist.run (Twist.norm r) σ) e
  · have : (Twist.run (Twist.norm r) σ) b ∈ surround G P := by
      change ∏ i ∈ range r, (σ ^ i) b ∈ _
      refine prod_induction _ _ (fun _ _ h => hp.prime.surround.mul h)
        hp.prime.surround.one (fun i hi => ⟨c.cycle hb _,?_⟩)
      exact mt (mem_air_equiv (σ ^ i).symm).mpr (g _ (mem_image_of_mem _ hi))
    exact this.2

lemma reach_mem (noeth : Noeth G G)
    (h : Reach B G n x) (e : σ x = x) : x ∈ B := by
  refine c.fixed (c.box.bond_test noeth (fun P hp => ?_)) e
  obtain ⟨a,ha,b,hb,d,g⟩ := h P hp
  exact ⟨b,c.le hb,g,by rw [←d]; exact c.box.pow_mem (c.le ha) _⟩

lemma reach_power (noeth : Noeth G G) (hn : 0 < n)
    (u : ∀ a, UnitAt B a → ∃ b ∈ B, b ^ n = a)
    (hx : x ∈ B) (nx : x ≠ 0) :
    Reach B G n x → ∃ b ∈ B, b ^ n = x := by
  refine c.base.peel (fun x => Reach B G n x → ∃ b ∈ B, b ^ n = x)
    (fun _ h _ => u _ h) ?_ x hx nx
  intro x hx nx p hp np prime dvd ih h
  have smaller : Reach B G n (x / p ^ n) := by
    intro P hP
    obtain ⟨a,ha,b,hb,e,g⟩ := h P hP
    have : a ∈ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (p)) * B := by
      by_contra bad
      apply prime.outside_pow ha bad n
      focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (p)) B; let _d1 := Weave.minus (Weave.pow a n) (Weave.times x b); (fun h_1 ↦ h (Weave.memForward (Weave.pow a n) _d0 h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow a n)) (Weave.s_one F) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x b)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow a n)) (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x b)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x b)) (Weave.triangleZ _d1 (Weave.times x b) (Weave.pow a n) (Weave.minus_eq (Weave.pow a n) (Weave.times x b))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x b)) (Weave.s_zero F) (Weave.memBackward _d1 (Weave.s_zero F) ((Weave.van_iff _d1).mpr ((Weave.eqEl (Weave.pow a n) (Weave.times x b)).mpr e))) (Weave.m_zero (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x b)))) (Weave.m_refl (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x b)))) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x b)) (Weave.s_one F) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) _d0 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x b)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b))) (atom_mul x b)) (Weave.memBackward x _d0 dvd) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) _d0 _d0 B (Weave.memBackward b B hb) prime.2.1)))))
    exact ⟨a/p,by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (p)); let _d1 := _d0 B; let _d2 := _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv p)); (fun h_1 ↦ h (Weave.memForward (Weave.slash a p) B h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash a p)) (Weave.s_one F) B (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv p)) _d1 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash a p)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv p))) (Weave.slash_atom a p)) (Weave.memBackward a _d1 this) (Weave.m_swap _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv p)) B (Weave.m_prod _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv p)) B (OAI.NumberTheory.RankCircuits.XL.Silk.atom (p)) B _d2 (Weave.ident _d1) (Weave.ident _d2) (Weave.m_swap _d2 B B (Weave.m_pre _d2 B B (Weave.s_one F) (Weave.backward _d2 (Weave.s_one F) (Weave.inv_le p)) (Weave.m_swap B (Weave.s_one F) B (Weave.m_refl B))))))))),b,hb,by rw [div_pow,e,div_mul_eq_mul_div],g⟩
  have mem := c.reach_mem noeth smaller (by
    rw [map_div₀,map_pow,c.fixes _ hx,c.fixes _ hp])
  obtain ⟨a,ha,e⟩ := ih n hn mem smaller
  exact ⟨a*p,c.base.box.mul_mem ha hp,
    by rw [mul_pow,e, div_mul_cancel₀ _ (pow_ne_zero _ np)]⟩

theorem burns (noeth : Noeth G G) (hn : 0 < n)
    (u : ∀ a, UnitAt B a → ∃ b ∈ B, b ^ n = a) :
    Burns G σ n (Twist.norm r) := by
  intro x hx nx h
  obtain ⟨a,ha,e⟩ := c.reach_power noeth hn u (c.norm_mem hx)
    (Twist.ne _ _ nx) (c.norm_reach h)
  exact ⟨a,c.le ha,e⟩

end Rotor
end OAI.NumberTheory.RankCircuits.XL.Silk
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Eisen -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Silk

open Polynomial
variable {A C₀ : Type*} [CommRing A] [CommRing C₀]
variable {ι : A →+* C₀} {y : C₀} {a ζ : A} {r : ℕ}


def Generates (ι : A →+* C₀) (y : C₀) : Prop :=
  ∀ S : Subring C₀, (∀ a, ι a ∈ S) → y ∈ S → ∀ z, z ∈ S

theorem Generates.root_iso [Nontrivial A]
    (g : Generates ι y) (inj : Function.Injective ι)
    {f : A[X]} (hf : Prime f) (m : f.Monic)
    (root : f.eval₂ ι y = 0) :
    ∃ e : AdjoinRoot f ≃+* C₀, (∀ a, e (AdjoinRoot.of f a) = ι a) ∧
      e (AdjoinRoot.root f) = y := by
  have := AdjoinRoot.isDomain_of_prime hf
  have := (AdjoinRoot.powerBasis' m).finite
  let q := AdjoinRoot.lift ι y root
  have sur : Function.Surjective q :=
    g q.range (fun _ => ⟨_,AdjoinRoot.lift_of root⟩)
      ⟨_,AdjoinRoot.lift_root root⟩
  have h : Function.Injective q := by
    rw [RingHom.injective_iff_ker_eq_bot]
    refine Ideal.eq_bot_of_under_eq_bot (R := A) ?_
    unfold q
    change Ideal.comap (algebraMap A (AdjoinRoot f)) _ = ⊥
    rw [AdjoinRoot.algebraMap_eq,RingHom.comap_ker,AdjoinRoot.lift_comp_of]
    exact (RingHom.injective_iff_ker_eq_bot ι).mp inj
  exact ⟨RingEquiv.ofBijective q ⟨h,sur⟩,
    fun _ => AdjoinRoot.lift_of root,AdjoinRoot.lift_root root⟩

lemma Generates.scale (g : Generates ι y) (hr : 0 < r) (h : ζ ^ r = 1) :
    Generates ι (ι ζ * y) := by
  intro S base mem
  refine g S base ?_
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have d := S.mul_mem (base (ζ ^ k)) mem
  rw [←mul_assoc,←map_mul,←pow_succ,h,map_one,one_mul] at d
  exact d

lemma Generates.order (g : Generates ι y) (h : ζ ^ r = 1)
    {τ : C₀ ≃+* C₀} (base : ∀ a, τ (ι a) = ι a) (turn : τ y = ι ζ * y) :
    τ ^ r = 1 := by
  have fix (a : A) (i : ℕ) : (τ ^ i) (ι a) = ι a := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ']
      exact (congrArg τ ih).trans (base a)
  have rotate (i : ℕ) : (τ ^ i) y = ι (ζ ^ i) * y := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ']
      refine (congrArg τ ih).trans ?_
      rw [map_mul,base,turn,←mul_assoc,pow_succ,map_mul]
  apply DFunLike.ext
  refine g (RingHom.eqLocus (τ ^ r).toRingHom (RingHom.id _))
    (fun a => fix a r) ?_
  change (τ ^ r) y = y
  rw [rotate,h,map_one,one_mul]

variable [IsDomain A] [UniqueFactorizationMonoid A]

lemma prime_binomial (hr : 0 < r) (ha : Squarefree a) (nu : ¬ IsUnit a) :
    Prime (X ^ r - C a) := by
  obtain ⟨p,q,dvd⟩ := WfDvdMonoid.exists_irreducible_factor nu ha.ne_zero
  have prime := (Ideal.span_singleton_prime q.prime.ne_zero).mpr q.prime
  have m := monic_X_pow_sub_C a hr.ne'
  refine (irreducible_of_eisenstein_criterion prime ?_ ?_ ?_ ?_ m.isPrimitive).prime
  · rw [m.leadingCoeff]
    exact prime.one_notMem
  · intro n hn
    rw [degree_X_pow_sub_C hr] at hn
    have hn : n < r := WithBot.coe_lt_coe.mp hn
    rw [coeff_sub,coeff_X_pow,ite_eq_right hn.ne,coeff_C,zero_sub,
      Ideal.mem_span_singleton,dvd_neg]
    split
    · exact dvd
    · exact dvd_zero _
  · rw [degree_X_pow_sub_C hr]
    exact WithBot.coe_lt_coe.mpr hr
  · rw [Ideal.span_singleton_pow,coeff_sub,coeff_X_pow,ite_eq_right hr.ne,coeff_C_zero,
      zero_sub,Ideal.mem_span_singleton,dvd_neg,sq]
    exact fun d => q.not_isUnit (ha p d)


theorem Generates.rotation (g : Generates ι y) (inj : Function.Injective ι)
    (hr : 0 < r) (ha : Squarefree a) (nu : ¬ IsUnit a)
    (root : y ^ r = ι a) (h : ζ ^ r = 1) :
    IsDomain C₀ ∧
    ∃ τ : C₀ ≃+* C₀, (∀ b, τ (ι b) = ι b) ∧ τ y = ι ζ * y ∧ τ ^ r = 1 := by
  have p := prime_binomial hr ha nu
  have m := monic_X_pow_sub_C a hr.ne'
  obtain ⟨e,b,w⟩ := g.root_iso inj p m (by simp [root])
  obtain ⟨e',b',w'⟩ := (g.scale hr h).root_iso inj p m (by
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,mul_pow,←map_pow,h,map_one,one_mul,root,sub_self])
  have := AdjoinRoot.isDomain_of_prime p
  let τ := e.symm.trans e'
  have base (c : A) : τ (ι c) = ι c := calc
    _ = e' (e.symm (ι c)) := rfl
    _ = _ := (congrArg e' (e.symm_apply_eq.mpr (b c).symm)).trans (b' c)
  have turn : τ y = ι ζ * y := (congrArg e' (e.symm_apply_eq.mpr w.symm)).trans w'
  exact ⟨e.symm.injective.isDomain _,τ,base,turn,g.order h base turn⟩

end OAI.NumberTheory.RankCircuits.XL.Silk
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Rotation -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk


universe u
variable {A C₀ : Type u} [CommRing A] [CommRing C₀]
variable {ι : A →+* C₀} {y : C₀} {a ζ : A} {r : ℕ}
variable {L : Type u} [Field L]


def Rotates (ι : A →+* C₀) (y : C₀) (ζ : A) (r : ℕ) : Prop :=
  ∃ (L : Type u) (_ : Field L) (j : C₀ →+* L) (τ : L ≃+* L),
    Function.Injective j ∧
    (∀ b, τ (j (ι b)) = j (ι b)) ∧ τ (j y) = j (ι ζ) * j y ∧
    Sealed (imageSpan j) ∧
    (Noeth (imageSpan j) (imageSpan j) → ∀ n : ℕ, 0 < n →
      Burns (imageSpan j) τ n (Twist.norm r))

lemma Generates.image_adj (g : Generates ι y) (j : C₀ →+* L) :
    imageSpan j = adj (imageSpan (j.comp ι)) (j y) := by
  have b := box_imageSpan (j.comp ι)
  refine le_antisymm (fun x hx => ?_) ((b.adj_le (box_imageSpan j)).mpr
    ⟨fun x hx => ?_,image_mem j y⟩)
  · obtain ⟨x,rfl⟩ := (mem_imageSpan j).mp hx
    exact g ((b.box_adj (j y)).ring.comap j)
      (fun a => le_adj _ _ (image_mem (j.comp ι) a)) (b.mem_adj _) x
  · obtain ⟨a,rfl⟩ := (mem_imageSpan _).mp hx
    exact image_mem j _

open IsFractionRing in
lemma fraction_action [IsDomain C₀] (f : C₀ ≃+* C₀) (h : f ^ r = 1) :
    ∃ (L : Type u) (_ : Field L) (j : C₀ →+* L) (τ : L ≃+* L),
      Function.Injective j ∧ (∀ b, τ (j b) = j (f b)) ∧ τ ^ r = 1 := by
  refine ⟨FractionRing C₀,inferInstance,algebraMap _ _,
    ringEquivOfRingEquivHom _ _ f,IsFractionRing.injective _ _,fun b => ?_,?_⟩
  · rw [ringEquivOfRingEquivHom_apply,ringEquivOfRingEquiv_algebraMap]
  · rw [←map_pow,h,map_one]

def RootUnits (A : Type*) [CommRing A] : Prop :=
  ∀ a : A, IsUnit a → ∀ n : ℕ, 0 < n → ∃ b, b ^ n = a

lemma RootUnits.image (u : RootUnits A)
    {φ : A →+* L} (inj : Function.Injective φ)
    {n : ℕ} (hn : 0 < n) (x : L) (hx : UnitAt (imageSpan φ) x) :
    ∃ y ∈ imageSpan φ, y ^ n = x := by
  obtain ⟨a,rfl⟩ := (mem_imageSpan φ).mp hx.mem
  obtain ⟨b,rfl⟩ := u a ((image_unit inj).mp hx) n hn
  exact ⟨_,image_mem φ b,(map_pow ..).symm⟩

theorem Generates.rotates [IsDomain A] [UniqueFactorizationMonoid A]
    (g : Generates ι y) (inj : Function.Injective ι)
    (hr : 0 < r) (tame : IsUnit (r : A)) (prim : IsPrimitiveRoot ζ r)
    (ha : Squarefree a) (nu : ¬ IsUnit a) (root : y ^ r = ι a)
    (u : RootUnits A) : Rotates ι y ζ r := by
  obtain ⟨_,f,fix,turn,order⟩ := g.rotation inj hr ha nu root prim.pow_eq_one
  obtain ⟨L,_,j,τ,hj,e,o⟩ := fraction_action f order
  have base b : τ (j (ι b)) = j (ι b) := by rw [e,fix]
  have rot : τ (j y) = j (ι ζ) * j y := by rw [e,turn,map_mul]
  let φ := j.comp ι
  have i : Function.Injective φ := hj.comp inj
  have eqn : j y ^ r = φ a := by rw [←map_pow,root]; rfl
  have c : Rotor (imageSpan φ) (imageSpan j) (j y) (φ ζ) r τ := {
    base := image_factored i
    generate := g.image_adj j
    ne := fun h => (map_ne_zero_iff φ i).mpr ha.ne_zero
      (by rw [←eqn,h,zero_pow hr.ne'])
    branch := eqn.symm ▸ image_mem φ a
    radical := by rw [eqn]; exact fun _ => image_radical i ha.isRadical
    pos := hr
    tame := map_natCast φ r ▸ (image_unit i).mpr tame
    root := image_mem φ ζ
    prim := prim.map_of_injective i
    fixes := by
      intro x hx
      obtain ⟨b,rfl⟩ := (mem_imageSpan φ).mp hx
      exact base b
    turn := rot
    order := o }
  exact ⟨L,inferInstance,j,τ,hj,base,rot,c.sealed,
    fun noeth _ hn => c.burns noeth hn (u.image i hn)⟩

end OAI.NumberTheory.RankCircuits.XL.Silk
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Cone -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk


open Polynomial
universe u
variable {k C₀ : Type u} [Field k] [CommRing C₀]
variable {ι : k →+* C₀} {x y z : C₀} {ζ : k} {d r : ℕ}

def Samples (ι : k →+* C₀) (x z : C₀) : Prop :=
  ∀ a b : k, b ≠ 0 →
    ∃ (D : Type u) (_ : CommRing D) (_ : Nontrivial D) (φ : C₀ →+* D),
      φ x = φ (ι a) ∧ φ z = φ (ι b)


structure Cone (ι : k →+* C₀) (x y z : C₀) (d r : ℕ) (ζ : k) : Prop where
  big : 1 < r
  tame : (r : k) ≠ 0
  split : RootUnits k
  root : IsPrimitiveRoot ζ r
  relation : ∃ a b : k, a ≠ 0 ∧ b ≠ 0 ∧
    y ^ r = ι a * x ^ r + ι b * z ^ (d * r)
  generates : ∀ S : Subring C₀, (∀ a, ι a ∈ S) →
    x ∈ S → y ∈ S → z ∈ S → ∀ v, v ∈ S
  samples : Samples ι x z

def plane (ι : k →+* C₀) (x z : C₀) : k[X][X] →+* C₀ :=
  eval₂RingHom (eval₂RingHom ι z) x

lemma RootUnits.infinite (u : RootUnits k) (big : 1 < r)
    (p : IsPrimitiveRoot ζ r) : Infinite k := by
  have hr := Nat.zero_lt_of_lt big
  refine ⟨fun _ => ?_⟩
  have sur : Function.Surjective (fun x : k => x ^ r) := by
    intro x
    rcases eq_or_ne x 0 with rfl|ne
    · exact ⟨0,zero_pow hr.ne'⟩
    exact u x (isUnit_iff_ne_zero.mpr ne) r hr
  exact p.ne_one big (Finite.injective_iff_surjective.mpr sur
    (p.pow_eq_one.trans (one_pow r).symm))

lemma Samples.injective [Infinite k] (h : Samples ι x z) :
    Function.Injective (plane ι x z) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have step (b : k) (nb : b ≠ 0) : p.map (evalRingHom b) = 0 := by
    refine zero_of_eval_zero _ (fun a => ?_)
    obtain ⟨D,_,_,φ,hx,hz⟩ := h a b nb
    have e : (φ.comp ι).comp (eval₂RingHom (evalRingHom b) a) =
        φ.comp (plane ι x z) := by
      ext <;> simp [plane,hx,hz]
    rw [eval_map]
    apply (φ.comp ι).injective
    rw [map_zero]
    change ((φ.comp ι).comp (eval₂RingHom (evalRingHom b) a)) p = _
    rw [e,RingHom.comp_apply,hp,map_zero]
  refine Polynomial.ext (fun i => ?_)
  rw [coeff_zero]
  refine eq_zero_of_infinite_isRoot _
    ((Set.finite_singleton (0 : k)).infinite_compl.mono (fun b nb => ?_))
  change evalRingHom b (p.coeff i) = 0
  rw [←coeff_map,step b nb,coeff_zero]

section
variable {A : Type*} [CommRing A] [IsDomain A]

lemma RootUnits.poly (u : RootUnits A) : RootUnits A[X] := by
  intro p hp n hn
  obtain ⟨a,ha,rfl⟩ := Polynomial.isUnit_iff.mp hp
  obtain ⟨b,rfl⟩ := u a ha n hn
  exact ⟨C b, (map_pow ..).symm⟩

lemma branch_good [UniqueFactorizationMonoid A]
    (hr : 0 < r) (tame : IsUnit (r : A)) {a b : A} (ha : IsUnit a) (hb : b ≠ 0) :
    Squarefree (C a * X ^ r + C b) ∧ ¬ IsUnit (C a * X ^ r + C b) := by
  constructor
  · rw [squarefree_iff_irreducible_sq_not_dvd_of_exists_irreducible ⟨X,irreducible_X⟩]
    intro p hp dvd
    have dd := pow_sub_one_dvd_derivative_of_pow_dvd ((sq p).symm ▸ dvd)
    rw [show 2-1 = 1 from rfl,pow_one,map_add,derivative_C,add_zero,
      derivative_C_mul,derivative_X_pow,
      (ha.map C).dvd_mul_left,(tame.map C).dvd_mul_left] at dd
    have dx := (hp.dvd_symm irreducible_X (hp.prime.dvd_of_dvd_pow dd)).trans
      ((dvd_mul_right _ _).trans dvd)
    rw [X_dvd_iff,coeff_add,coeff_C_zero,coeff_C_mul,
      coeff_X_pow,ite_eq_right hr.ne,mul_zero,zero_add] at dx
    exact hb dx
  intro unit
  obtain ⟨v,_,e⟩ := Polynomial.isUnit_iff.mp unit
  have := congrArg (fun p => p.coeff r) e
  exact ha.ne_zero (by simpa [coeff_C,hr.ne',coeff_X_pow] using this.symm)
end

lemma plane_C (a : k) : plane ι x z (C (C a)) = ι a := by simp [plane]
lemma plane_X : plane ι x z X = x := by simp [plane]
lemma plane_Z : plane ι x z (C X) = z := by simp [plane]

lemma cast_unit_poly {A : Type*} [CommRing A] (h : IsUnit (r : A)) :
    IsUnit (r : A[X]) := by simpa using h.map C

lemma Cone.rotates (h : Cone ι x y z d r ζ) :
    Rotates (plane ι x z) y (C (C ζ)) r := by
  have := h.split.infinite h.big h.root
  obtain ⟨a,b,na,nb,e⟩ := h.relation
  have hr := Nat.zero_lt_of_lt h.big
  have tame := cast_unit_poly (isUnit_iff_ne_zero.mpr h.tame)
  have g : Generates (plane ι x z) y := by
    intro S base hy
    exact h.generates S (fun v => by simpa only [plane_C] using base (C (C v)))
      (by simpa only [plane_X] using base X) hy (by simpa only [plane_Z] using base (C X))
  have good := branch_good hr tame ((isUnit_iff_ne_zero.mpr na).map C)
    (b := C b * X ^ (d*r)) (mul_ne_zero (by simpa) (pow_ne_zero _ X_ne_zero))
  refine g.rotates h.samples.injective hr (cast_unit_poly tame)
    ((h.root.map_of_injective C_injective).map_of_injective C_injective)
    good.1 good.2 ?_ h.split.poly.poly
  simp only [e,map_add,map_mul,map_pow,plane_X,plane_C,plane_Z]

theorem Cone.realize (h : Cone ι x y z d r ζ)
    {n : ℕ} {w : Twist} {η : C₀} (hn : 0 < n)
    (hw : (η = 1 ∧ w = Twist.scalar n) ∨ (η = ι ζ ∧ w = Twist.norm r)) :
    ∃ (L : Type u) (_ : Field L) (j : C₀ →+* L) (τ : L ≃+* L),
      Function.Injective j ∧
      (∀ a, τ (j (ι a)) = j (ι a)) ∧
      τ (j x) = j x ∧ τ (j y) = j η * j y ∧ τ (j z) = j z ∧
      Sealed (imageSpan j) ∧
      (Noeth (imageSpan j) (imageSpan j) → Burns (imageSpan j) τ n w) := by
  obtain ⟨L,_,j,τ,inj,base,turn,s,b⟩ := h.rotates
  refine ⟨L,inferInstance,j,?_⟩
  rcases hw with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨1,inj,fun _ => rfl,rfl,by simp,rfl,s,
      fun _ => Twist.burns_scalar hn (fun _ _ => rfl)⟩
  exact ⟨τ,inj,fun a => by simpa only [plane_C] using base (C (C a)),
    by simpa only [plane_X] using base X,
    by simpa only [plane_C] using turn,
    by simpa only [plane_Z] using base (C X),
    s, fun noeth => b noeth n hn⟩

end OAI.NumberTheory.RankCircuits.XL.Silk
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Project -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk


universe u
variable {F : Type u} [Field F]
variable {A B : Type*} [CommRing A] [CommRing B]
variable {R S I J : Span F} {π : F → A} {x y : F}


structure Projects (R I : Span F) (π : F → A) : Prop extends OnRing R π where
  le : I ≤ R
  ker : ∀ x ∈ R, π x = 0 ↔ x ∈ I
  onto : ∀ a, ∃ x ∈ R, π x = a

namespace Projects
variable (p : Projects R I π)
include p

lemma vanishes (h : x ∈ I) : π x = 0 :=
  (p.ker x (p.le h)).mpr h

lemma same (hx : x ∈ R) (hy : y ∈ R) : π x = π y ↔ x-y ∈ I := by
  rw [←sub_eq_zero,←p.sub hx hy,p.ker _ (sub_mem hx hy)]

lemma nontrivial (proper : ¬1 ≤ I) : Nontrivial A :=
  ⟨1,0,fun e => proper (Span.one_le.mpr ((p.ker _ p.box.one_mem).mp (p.one.trans e)))⟩

lemma map {ρ : F → B} (q : Projects S J ρ) (le : R ≤ S) (h : I ≤ J) :
    ∃ f : A →+* B, ∀ x ∈ R, f (π x) = ρ x :=
  p.desc p.onto (q.restrict p.box le) (fun _ hx e => q.vanishes (h ((p.ker _ hx).mp e)))
end Projects

lemma Box.projects_quotient (r : Box R) (p : Pocket R I) :
    ∃ π : F → (r.ring ⧸ p.ideal r), Projects R I π := by
  obtain ⟨π,a,e⟩ := r.flatten (Ideal.Quotient.mk (p.ideal r))
  refine ⟨π,a,p.le,fun x hx => ?_,fun b => ?_⟩
  · rw [e x hx,Ideal.Quotient.eq_zero_iff_mem]
    rfl
  · obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨x,x.prop,e _ x.prop⟩

lemma Box.projects (r : Box R) (p : Pocket R I) :
    ∃ (C : Type u) (_ : CommRing C) (π : F → C), Projects R I π :=
  ⟨_,_,r.projects_quotient p⟩

lemma MaxAt.projects (m : MaxAt R I) :
    ∃ (k : Type u) (_ : Field k) (π : F → k), Projects R I π := by
  have := (m.box.maximal_ideal m.pocket).mpr m
  exact ⟨_,Ideal.Quotient.field _,m.box.projects_quotient m.pocket⟩

lemma OnRing.subring (a : OnRing R π) (T : Subring A) :
    ∃ S, Box S ∧ ∀ x, x ∈ S ↔ x ∈ R ∧ π x ∈ T := by
  let S := Span.ofPred (fun x => x ∈ R ∧ π x ∈ T)
    ⟨zero_mem _,by rw [a.zero]; exact T.zero_mem⟩ (by
      rintro _ _ ⟨x,h⟩ ⟨y,k⟩
      exact ⟨sub_mem x y,by rw [a.sub x y]; exact T.sub_mem h k⟩)
  have m x : x ∈ S ↔ x ∈ R ∧ π x ∈ T := Span.mem_ofPred
  refine ⟨S,⟨Span.one_le.mpr ((m _).mpr
    ⟨a.box.one_mem,by rw [a.one]; exact T.one_mem⟩), Span.mul_le.mpr ?_⟩,m⟩
  simp only [m]
  rintro _ _ ⟨x,h⟩ ⟨y,k⟩
  exact ⟨a.box.mul_mem x y,by rw [a.mul x y]; exact T.mul_mem h k⟩

end OAI.NumberTheory.RankCircuits.XL.Silk
end
end
end

