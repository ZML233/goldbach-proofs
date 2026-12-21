import Conjectures.Bsd.LfunctionRational.Part01
import Conjectures.Bsd.LfunctionRational.Part21
import Mathlib.Order.ModularLattice

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Fabric -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Silk

variable {F : Type*} [Field F]


def Thick (z : F) (L : Span F) : Prop :=
  ∀ s : ℕ → F, s 0 ∈ L →
    (∀ i, s (i+1) - s i ∈ L * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z ^ i))) →
    ∃ a ∈ L, ∀ i, a - s i ∈ L * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z ^ i))


def RootClosed (K R : Span F) : Prop :=
  ∀ ⦃x⦄, x ∈ K → ∀ ⦃n : ℕ⦄, 0 < n → x ^ n ∈ R → x ∈ R


structure Fabric (F : Type*) [Field F] (P V : Type*) where
  K : Span F
  z : F
  W : V → Span F
  R : P → Span F
  m : P → Span F
  t : P → F
  L : ℕ → Span F
  gap : ℕ
  
  safe : Safe K
  nz : z ≠ 0
  
  existsV : Nonempty V
  finiteV : Finite V
  wle (v : V) : W v ≤ K
  vertical (v : V) : Local (W v) (W v * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)))
  wroot (v : V) : RootClosed K (W v)
  separated (v : V) {a} : (∀ n : ℕ, a ∈ W v * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z ^ n))) → a = 0
  weak (f : V → F) : (∀ v, f v ∈ W v) → ∃ a, ∀ v, a - f v ∈ W v * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z))
  
  point (x : P) : Local (R x) (m x)
  rle (x : P) : R x ≤ K
  rz (x : P) : z ∈ m x
  rroot (x : P) : RootClosed K (R x)
  shut (x : P) : Shut (R x) (m x)
  detect {x a} (n : ℕ) : a ∈ R x →
    (∀ v, R x ≤ W v → a ∈ W v * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z ^ n))) → a ∈ R x * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z ^ n))
  rt (x : P) : t x ∈ R x
  wt (x : P) (v : V) : UnitAt (W v) (t x)
  
  mem {d a} : a ∈ L d ↔ (∀ v, a ∈ W v) ∧ ∀ x, a * t x ^ d ∈ R x
  clear {a} : (∀ v, a ∈ W v) →
    ∃ d, ∃ D ∈ L d, (∀ v, UnitAt (W v) D) ∧ D * a ∈ L d
  thick (d : ℕ) : Thick z (L d)
  jet {D d e} : e + gap ≤ d → D ∈ L e → D ≠ 0 →
    ∀ b : P → F, (∀ x, b x ∈ R x) →
    ∀ a : V → F, (∀ v, a v ∈ W v) →
    (∀ x v, R x ≤ W v → a v * t x ^ d - b x ∈ W v * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (D))) →
    ∃ f ∈ L d, (∀ x, f * t x ^ d - b x ∈ R x * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (D * t x ^ e))) ∧
      ∀ v, f - a v ∈ W v * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (D))

namespace Fabric

variable {P V : Type*} {a b D : F} {d e : ℕ}

variable (T : Fabric F P V)

lemma tw (x : P) (d : ℕ) (v : V) : UnitAt (T.W v) (T.t x ^ d) := by
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ have _d0 := T.wt x v; let _d1 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.6 x)) d; let _d2 := Weave.pow (T.6 x) d; have _d3 := atom_pow (T.6 x) d; have _d4 := Weave.backward (Weave.s_one F) (T.3 v) (Local.prime (T.vertical v)).1.1; let _d5 := Weave.inv _d2; let _d6 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (T.6 x))) d; let _d7 := Weave.pow (Weave.inv (T.6 x)) d; let _d8 := Weave.minus _d7 _d5; (fun h ↦ (fun h ↦ _d0.1 ((Weave.van_iff (T.6 x)).mp (Weave.memForward (T.6 x) (Weave.s_zero F) h))) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.6 x)) (Weave.s_zero F) (Weave.powZeroBack (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.6 x)) d (Weave.forward _d1 (Weave.s_zero F) h)))) (Weave.m_pre _d1 (Weave.s_one F) (Weave.s_zero F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.backward _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) _d1 _d3)) (Classical.byContradiction fun h_1 ↦ h (UnitAt.mk (fun h ↦ h_1 (Weave.memBackward _d2 (Weave.s_zero F) ((Weave.van_iff _d2).mpr h))) (Weave.memForward _d2 (T.3 v) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one F) (T.3 v) _d1 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) _d1 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) _d1 _d3)) (Weave.m_swap (Weave.s_one F) _d1 (T.3 v) (Weave.m_pre (Weave.s_one F) _d1 (T.3 v) (T.3 v) _d4 (Weave.m_swap _d1 (T.3 v) (T.3 v) (Weave.m_diag _d1 (T.3 v) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.6 x)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.6 x)) d) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.6 x)) (T.3 v) (T.3 v) (T.3 v) (Weave.memBackward (T.6 x) (T.3 v) _d0.2) (Local.prime (T.vertical v)).1.2))))))) (Weave.memForward _d5 (T.3 v) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (Weave.s_one F) (T.3 v) _d6 (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (Weave.s_one F) _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d8)) (Weave.triangleY _d8 _d5 _d7 (Weave.minus_eq _d7 _d5)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) _d6 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) _d6 (atom_pow (Weave.inv (T.6 x)) d))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d8)) (Weave.s_one F) _d6 (Weave.s_zero F) (Weave.memBackward _d8 (Weave.s_zero F) ((Weave.van_iff _d8).mpr ((Weave.eqEl _d7 _d5).mpr (inv_pow (T.t x) d)))) (Weave.m_zero (Weave.s_one F) _d6))) (Weave.m_swap (Weave.s_one F) _d6 (T.3 v) (Weave.m_pre (Weave.s_one F) _d6 (T.3 v) (T.3 v) _d4 (Weave.m_swap _d6 (T.3 v) (T.3 v) (Weave.m_diag _d6 (T.3 v) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (T.6 x))) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (T.6 x))) d) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (T.6 x))) (T.3 v) (T.3 v) (T.3 v) (Weave.memBackward (Weave.inv (T.6 x)) (T.3 v) _d0.3) (Local.prime (T.vertical v)).1.2))))))))))))

lemma meter (v : V) :
    Safe T.K ∧ T.z ≠ 0 ∧ Local (T.W v) (T.W v * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.z))) ∧ T.W v ≤ T.K :=
  ⟨T.safe,T.nz,T.vertical v,T.wle v⟩

lemma site (x : P) :
    Safe T.K ∧ T.z ≠ 0 ∧ Local (T.R x) (T.m x) ∧ T.R x ≤ T.K ∧
      T.z ∈ T.m x ∧ T.t x ∈ T.R x ∧ T.t x ≠ 0 :=
  ⟨T.safe,T.nz,T.point x,T.rle x,T.rz x,T.rt x,(T.wt x T.existsV.some).ne⟩

lemma lv (d : ℕ) (v : V) : T.L d ≤ T.W v :=
  fun _ h => (T.mem.mp h).1 v

lemma lk (d : ℕ) : T.L d ≤ T.K :=
  (T.lv d T.existsV.some).trans (T.wle _)

lemma lx (x : P) (d : ℕ) : T.L d * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.t x ^ d)) ≤ T.R x := by
  intro f hf
  obtain ⟨g,hg,rfl⟩ := mem_mul_atom.mp hf
  exact (T.mem.mp hg).2 x

lemma one (d : ℕ) : (1 : F) ∈ T.L d :=
  T.mem.mpr ⟨fun v => (T.vertical v).box.one_mem, fun x => by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.pow (T.6 x) d; let _d1 := Weave.times (Weave.co F) _d0; let _d2 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.6 x)) d; (fun h_1 ↦ h (Weave.memForward _d1 (T.4 x) h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) (T.4 x) _d2 (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0))) (atom_mul (Weave.co F) _d0)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) atom_one)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d2 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d2 (atom_pow (T.6 x) d)))) (Weave.m_swap (Weave.s_one F) _d2 (T.4 x) (Weave.m_pre (Weave.s_one F) _d2 (T.4 x) (T.4 x) (Weave.backward (Weave.s_one F) (T.4 x) (Local.prime (site T x).2.2.1).1.1) (Weave.m_swap _d2 (T.4 x) (T.4 x) (Weave.m_diag _d2 (T.4 x) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.6 x)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.6 x)) d) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.6 x)) (T.4 x) (T.4 x) (T.4 x) (Weave.memBackward (T.6 x) (T.4 x) (site T x).2.2.2.2.2.1) (Local.prime (site T x).2.2.1).1.2))))))))⟩

lemma zL (d : ℕ) : T.z ∈ T.L d :=
  T.mem.mpr ⟨fun v => by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (T.3 v) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.2)); have _d1 := Local.prime (T.vertical v); (fun h_1 ↦ h (Weave.memForward T.2 (T.3 v) h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.2)) (Weave.s_one F) (T.3 v) _d0 (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.2)) _d0 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.2)) _d0 (T.3 v) (Weave.backward (Weave.s_one F) (T.3 v) _d1.1.1) (Weave.ident _d0))) (Weave.backward _d0 (T.3 v) _d1.2.2)))),fun x => by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.pow (T.6 x) d; let _d1 := Weave.times T.2 _d0; have _d2 := Local.prime (site T x).2.2.1; let _d3 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.6 x)) d; (fun h_1 ↦ h (Weave.memForward _d1 (T.4 x) h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) (T.4 x) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (T.4 x) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0))) (atom_mul T.2 _d0)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.2)) (Weave.s_one F) (T.4 x) (T.5 x) (Weave.memBackward T.2 (T.5 x) (site T x).2.2.2.2.1) (Weave.backward (T.5 x) (T.4 x) _d2.2.2)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (T.4 x) (T.4 x) _d3 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d3 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d3 (atom_pow (T.6 x) d))) (Weave.m_diag _d3 (T.4 x) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.6 x)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.6 x)) d) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.6 x)) (T.4 x) (T.4 x) (T.4 x) (Weave.memBackward (T.6 x) (T.4 x) (site T x).2.2.2.2.2.1) _d2.1.2))))))⟩

lemma product (d e : ℕ) : T.L d * T.L e ≤ T.L (d+e) := by
  refine Span.mul_le.mpr (fun a b ha hb => T.mem.mpr ⟨fun v => ?_,fun x => ?_⟩)
  · focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ have _d0 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)); have _d1 := lv T; (fun h_1 ↦ h (Weave.memForward (Weave.times a b) (T.3 v) h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times a b)) (Weave.s_one F) (T.3 v) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) (T.7 d) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times a b)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b))) (atom_mul a b)) (Weave.memBackward a (T.7 d) ha) (_d0 (T.7 d) (T.3 v) (T.3 v) (_d0 (Weave.s_one F) (T.3 v) (T.7 e) (Weave.memBackward b (T.7 e) hb) (Weave.backward (T.7 e) (T.3 v) (_d1 e v))) (Weave.m_swap (T.7 d) (T.3 v) (T.3 v) (Weave.m_pre (T.7 d) (T.3 v) (T.3 v) (T.3 v) (Weave.backward (T.7 d) (T.3 v) (_d1 d v)) (Local.prime (T.vertical v)).1.2))))))
  rw [pow_add, mul_mul_mul_comm]
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.pow (T.6 x) d; let _d1 := Weave.times a _d0; let _d2 := Weave.pow (T.6 x) e; let _d3 := Weave.times b _d2; let _d4 := Weave.times _d1 _d3; let _d5 := Weave.s_mul (T.7 d) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)); have _d6 := lx T x; let _d7 := Weave.s_mul (T.7 e) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)); (fun h_1 ↦ h (Weave.memForward _d4 (T.4 x) h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.s_one F) (T.4 x) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (T.4 x) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3))) (atom_mul _d1 _d3)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) (T.4 x) _d5 (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (T.7 d) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0))) (atom_mul a _d0)) (Weave.memBackward a (T.7 d) ha) (Weave.m_swap (T.7 d) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d5 (Weave.ident _d5))) (Weave.backward _d5 (T.4 x) (_d6 d))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (T.4 x) (T.4 x) _d7 (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_one F) _d7 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (T.7 e) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2))) (atom_mul b _d2)) (Weave.memBackward b (T.7 e) hb) (Weave.m_swap (T.7 e) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) _d7 (Weave.ident _d7))) (Weave.m_pre _d7 (T.4 x) (T.4 x) (T.4 x) (Weave.backward _d7 (T.4 x) (_d6 e)) (Local.prime (T.point x)).1.2)))))

lemma overL (d : ℕ) : Over (T.L 0) (T.L d) :=
  by simpa only [Over,zero_add] using T.product 0 d

lemma powers (d n : ℕ) : T.L d ^ n ≤ T.L (d*n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact Span.one_le.mpr (T.one _)
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_pow (T.7 d) n; let _d1 := Weave.s_mul _d0 (T.7 d); let _d2 := Weave.s_mul (T.7 (d * n)) (T.7 d); (fun h_1 ↦ h (Weave.forward _d1 (T.7 (d * n + d)) h_1)) (Weave.m_pre _d1 (Weave.s_one F) (T.7 (d * n + d)) _d2 (Weave.m_prod _d1 (Weave.s_one F) _d2 _d0 (T.7 d) (T.7 (d * n)) (Weave.ident _d1) (Weave.backward _d0 (T.7 (d * n)) ih) (Weave.m_swap (T.7 (d * n)) (T.7 d) _d2 (Weave.ident _d2))) (Weave.backward _d2 (T.7 (d * n + d)) (product T (d * n) d)))))

lemma mono (h : d ≤ e) : T.L d ≤ T.L e := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (T.7 d) (T.7 k); (fun h_1 ↦ h (Weave.forward (T.7 d) (T.7 (d + k)) h_1)) (Weave.m_swap (Weave.s_one F) (T.7 d) (T.7 (d + k)) (Weave.m_pre (Weave.s_one F) (T.7 d) (T.7 (d + k)) (T.7 k) (Weave.m_pre (Weave.s_one F) (Weave.s_one F) (T.7 k) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.backward (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) atom_one)) (Weave.memBackward (Weave.co F) (T.7 k) (one T k))) (Weave.m_post (T.7 k) (T.7 d) (T.7 (d + k)) _d0 (Weave.m_swap (T.7 d) (T.7 k) _d0 (Weave.ident _d0)) (Weave.backward _d0 (T.7 (d + k)) (product T d k)))))))

lemma split (ha : a ∈ T.L d) (i : ℕ)
    (h : ∀ v, a ∈ T.W v * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.z ^ i))) : a ∈ T.L d * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.z ^ i)) := by
  have : a / T.z ^ i ∈ T.L d := by
    refine T.mem.mpr ⟨fun v => by focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.slash a (Weave.pow T.2 i); let _d1 := Weave.s_mul (T.3 v) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)); let _d2 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.pow T.2 i))); (fun h ↦ h_1 (Weave.memForward _d0 (T.3 v) h)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) (T.3 v) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.pow T.2 i))) _d1 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.pow T.2 i)))) (Weave.slash_atom a (Weave.pow T.2 i))) (Weave.memBackward a _d1 (h v)) (Weave.m_swap _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.pow T.2 i))) (T.3 v) (Weave.m_prod' _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.pow T.2 i))) (T.3 v) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)) (T.3 v) _d2 (Weave.ident _d1) (Weave.ident _d2) (Weave.m_swap _d2 (T.3 v) (T.3 v) (Weave.m_pre _d2 (T.3 v) (T.3 v) (Weave.s_one F) (Weave.backward _d2 (Weave.s_one F) (Weave.inv_le (Weave.pow T.2 i))) (Weave.m_swap (T.3 v) (Weave.s_one F) (T.3 v) (Weave.m_refl (T.3 v)))))))))),fun x => ?_⟩
    have := T.detect i ((T.mem.mp ha).2 x) (fun v _ => by
      focus (rename_i _ri0 _; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.pow (T.6 x) d; let _d1 := Weave.times a _d0; let _d2 := Weave.s_mul (T.3 v) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)); have _d3 := Weave.ident _d2; (fun h ↦ h_1 (Weave.memForward _d1 _d2 h)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d2 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0))) (atom_mul a _d0)) (Weave.memBackward a _d2 (h v)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d2 _d2 (T.3 v) (Weave.memBackward _d0 (T.3 v) (tw T x d v).2) (Weave.m_swap _d2 (T.3 v) _d2 (Weave.m_prod _d2 (T.3 v) _d2 (T.3 v) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)) (T.3 v) _d3 (Local.prime (T.vertical v)).1.2 (Weave.m_swap (T.3 v) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)) _d2 _d3))))))))
    focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.slash a (Weave.pow T.2 i); let _d1 := Weave.pow (T.6 x) d; let _d2 := Weave.times _d0 _d1; let _d3 := Weave.s_mul (T.4 x) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)); let _d4 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)); let _d5 := Weave.times a _d1; let _d6 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.pow T.2 i))); (fun h_1 ↦ h (Weave.memForward _d2 (T.4 x) h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one F) (T.4 x) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1))) (atom_mul _d0 _d1)) (Weave.m_refl (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0))) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (T.4 x) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (T.4 x) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.pow T.2 i))) _d3 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (_d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.pow T.2 i)))) (Weave.slash_atom a (Weave.pow T.2 i))) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (_d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1))) (atom_mul a _d1)) (Weave.memBackward _d5 _d3 this)) (Weave.m_swap _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.pow T.2 i))) (T.4 x) (Weave.m_prod' _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.pow T.2 i))) (T.4 x) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)) (T.4 x) _d6 (Weave.ident _d3) (Weave.ident _d6) (Weave.m_swap _d6 (T.4 x) (T.4 x) (Weave.m_pre _d6 (T.4 x) (T.4 x) (Weave.s_one F) (Weave.backward _d6 (Weave.s_one F) (Weave.inv_le (Weave.pow T.2 i))) (Weave.m_swap (T.4 x) (Weave.s_one F) (T.4 x) (Weave.m_refl (T.4 x))))))))))))
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (T.7 d) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)); let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.pow T.2 i))); let _d2 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.2)) i; let _d3 := Weave.slash a (Weave.pow T.2 i); (fun h_1 ↦ h (Weave.memForward a _d0 h_1)) (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) _d0 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) _d0 _d1 (Weave.backward (Weave.s_one F) _d1 (Weave.inv_ge (Weave.pow T.2 i) fun h ↦ (fun h ↦ (fun h ↦ (fun h ↦ T.nz ((Weave.van_iff T.2).mp (Weave.memForward T.2 (Weave.s_zero F) h))) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.2)) (Weave.s_zero F) (Weave.powZeroBack (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.2)) i (Weave.forward _d2 (Weave.s_zero F) h)))) (Weave.m_pre _d2 (Weave.s_one F) (Weave.s_zero F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)) (Weave.backward _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)) _d2 (atom_pow T.2 i))) h)) (Weave.memBackward (Weave.pow T.2 i) (Weave.s_zero F) ((Weave.van_iff (Weave.pow T.2 i)).mpr h)))) (Weave.m_prod' _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.pow T.2 i))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.ident _d1) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.pow T.2 i))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.pow T.2 i)))) (Weave.slash_atom a (Weave.pow T.2 i)))) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)) _d0 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)) _d0 (T.7 d) (Weave.memBackward _d3 (T.7 d) this) (Weave.ident _d0))))))))


lemma stencil (hd : e + T.gap ≤ d) (hD : D ∈ T.L e)
    (u : ∀ v, UnitAt (T.W v) D) (b : P → F) (hb : ∀ x, b x ∈ T.R x) :
    ∃ f ∈ T.L d, ∀ x, f * T.t x ^ d - b x ∈ T.R x * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (D * T.t x ^ e)) := by
  obtain ⟨f,hf,h,_⟩ := T.jet hd hD (u T.existsV.some).ne b hb
    (fun _ => 0) (fun _ => zero_mem _) (fun x v inc => by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.pow (T.6 x) d; let _d1 := Weave.times (Weave.cz F) _d0; let _d2 := Weave.minus _d1 (b x); let _d3 := Weave.s_mul (T.3 v) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (D)); let _d4 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (D)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv D)); have _d5 := Weave.ident _d3; have _d6 := Weave.m_swap (T.3 v) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (D)) _d3 _d5; (fun h_1 ↦ h (Weave.memForward _d2 _d3 h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one F) _d3 (T.4 x) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one F) (T.4 x) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b x)) (Weave.triangleX _d2 (b x) _d1 (Weave.minus_eq _d1 (b x))) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) (T.4 x) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz F)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_zero F) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz F)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0))) (atom_mul (Weave.cz F) _d0)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz F)) (Weave.s_zero F) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz F)) (Weave.s_zero F) atom_zero)) (Weave.m_swap (Weave.s_zero F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (T.4 x) (Weave.m_zero (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (T.4 x)))) (Weave.memBackward (b x) (T.4 x) (hb x))) (Weave.m_swap (Weave.s_one F) (T.4 x) _d3 (Weave.m_pre (Weave.s_one F) (T.4 x) _d3 _d3 (Weave.m_pre (Weave.s_one F) (Weave.s_one F) _d3 _d4 (Weave.backward (Weave.s_one F) _d4 (Weave.inv_ge D fun h ↦ (fun h ↦ (u v).1 ((Weave.van_iff D).mp (Weave.memForward D (Weave.s_zero F) h))) (Weave.memBackward D (Weave.s_zero F) ((Weave.van_iff D).mpr h)))) (Weave.m_prod' _d4 (Weave.s_one F) _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv D)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (D)) (T.3 v) (Weave.ident _d4) (Weave.memBackward (Weave.inv D) (T.3 v) (u v).3) _d6)) (Weave.m_prod _d3 (T.4 x) _d3 (T.3 v) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (D)) (T.3 v) _d5 (Weave.m_swap (T.4 x) (T.3 v) (T.3 v) (Weave.m_pre (T.4 x) (T.3 v) (T.3 v) (T.3 v) (Weave.backward (T.4 x) (T.3 v) inc) (Local.prime (T.vertical v)).1.2)) _d6)))))))
  exact ⟨f,hf,h⟩


lemma algebraize (hd : T.gap ≤ d)
    (a : ℕ → V → F)
    (ha : ∀ i v, a i v ∈ T.W v)
    (step : ∀ i v, a (i+1) v - a i v ∈ T.W v * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.z ^ i)))
    (adapt : ∀ i x, ∃ b ∈ T.R x, ∀ v, T.R x ≤ T.W v →
      a i v * T.t x ^ d - b ∈ T.W v * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.z ^ i))) :
    ∃ f ∈ T.L d, ∀ i v, f - a i v ∈ T.W v * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.z ^ i)) := by
  have stage (i : ℕ) : ∃ f ∈ T.L d, ∀ v, f - a i v ∈ T.W v * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.z ^ i)) := by
    choose b hb h using adapt i
    have z : T.z ^ i ∈ T.L 0 := by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.2)) i; (fun h_1 ↦ h (Weave.memForward (Weave.pow T.2 i) (T.7 (OfNat.ofNat 0)) h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)) (Weave.s_one F) (T.7 (OfNat.ofNat 0)) _d0 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)) _d0 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)) _d0 (atom_pow T.2 i))) (Weave.m_swap (Weave.s_one F) _d0 (T.7 (OfNat.ofNat 0)) (Weave.m_pre (Weave.s_one F) _d0 (T.7 (OfNat.ofNat 0)) (T.7 (OfNat.ofNat 0)) (Weave.m_pre (Weave.s_one F) (Weave.s_one F) (T.7 (OfNat.ofNat 0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.backward (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) atom_one)) (Weave.memBackward (Weave.co F) (T.7 (OfNat.ofNat 0)) (one T (OfNat.ofNat 0)))) (Weave.m_swap _d0 (T.7 (OfNat.ofNat 0)) (T.7 (OfNat.ofNat 0)) (Weave.m_diag _d0 (T.7 (OfNat.ofNat 0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.2)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.2)) i) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.2)) (T.7 (OfNat.ofNat 0)) (T.7 (OfNat.ofNat 0)) (T.7 (OfNat.ofNat 0)) (Weave.memBackward T.2 (T.7 (OfNat.ofNat 0)) (zL T (OfNat.ofNat 0))) (overL T (OfNat.ofNat 0))))))))))
    obtain ⟨f,hf,_,h⟩ := T.jet (by omega) z (pow_ne_zero _ T.nz) b hb (a i) (ha i) h
    exact ⟨f,hf,h⟩
  choose s hs h using stage
  obtain ⟨f,hf,k⟩ := T.thick d s (hs 0) (fun i =>
    T.split (sub_mem (hs _) (hs _)) i (fun v => by
      focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.minus (s (i + OfNat.ofNat 1)); let _d1 := _d0 (s i); let _d2 := Weave.s_mul (T.3 v) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)); let _d3 := _d0 (a (i + OfNat.ofNat 1) v); have _d4 := Weave.chord0 (s (i + OfNat.ofNat 1)); have _d5 := Weave.chord0 (s i) (a (i + OfNat.ofNat 1) v); let _d6 := Weave.s_mul (T.3 v) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 (i.add 1))); let _d7 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.2)); let _d8 := _d7 (i.add 1); let _d9 := _d7 i; let _d10 := _d7 1; have _d11 := Weave.ident _d2; let _d12 := Weave.s_mul (T.3 v) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.2)); let _d13 := Weave.minus (s i) (a i v); let _d14 := Weave.minus (a (i + OfNat.ofNat 1) v) (a i v); (fun h ↦ h_1 (Weave.memForward _d1 _d2 h)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus (s i) (a (i + OfNat.ofNat 1) v))) (Weave.chordThird (s (i + OfNat.ofNat 1)) (a (i + OfNat.ofNat 1) v) (s i) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus (s i) (a (i + OfNat.ofNat 1) v))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (_d4 (a (i + OfNat.ofNat 1) v)) (Weave.chordFlip (s i) (a (i + OfNat.ofNat 1) v) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus (s i) (a (i + OfNat.ofNat 1) v))) _d5) (_d4 (s i))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_one F) _d2 _d6 (Weave.memBackward _d3 _d6 (h (i + OfNat.ofNat 1) v)) (Weave.m_prod' _d6 (Weave.s_one F) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 (i.add 1))) (T.3 v) _d8 (Weave.ident _d6) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 (i.add 1))) _d8 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 (i.add 1))) _d8 (atom_pow T.2 (i.add 1)))) (Weave.m_swap _d8 (T.3 v) _d2 (Weave.m_prod _d8 (T.3 v) _d2 _d9 _d10 _d2 (Weave.eqL _d8 (Weave.s_mul _d9 _d10) (Weave.powAdd (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.2)) i 1)) (Weave.m_pre _d9 (T.3 v) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)) (Weave.backward _d9 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)) _d9 (atom_pow T.2 i))) (Weave.m_swap (T.3 v) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)) _d2 _d11)) (Weave.m_swap _d2 _d10 _d2 (Weave.m_prod _d2 _d10 _d2 (T.3 v) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)) _d12 _d11 (Weave.m_swap _d10 (T.3 v) _d12 (Weave.m_pre _d10 (T.3 v) _d12 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.2)) (Weave.backward _d10 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.2)) (Weave.eqL _d10 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.2)) (Weave.powOneEx (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.2))))) (Weave.m_swap (T.3 v) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (T.2)) _d12 (Weave.ident _d12)))) (Weave.m_swap _d12 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)) _d2 (Weave.m_pre _d12 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)) _d2 (T.3 v) (Weave.backward _d12 (T.3 v) (Local.prime (T.vertical v)).2.2) _d11)))))))) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus (s i) (a (i + OfNat.ofNat 1) v))) (Weave.s_one F) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d13)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d14)) (Weave.chordThird (s i) (a i v) (a (i + OfNat.ofNat 1) v) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d13)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d14)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus (s i) (a (i + OfNat.ofNat 1) v))) (Weave.chord0 (s i) (a i v)) (Weave.chordFlip (a (i + OfNat.ofNat 1) v) (a i v) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d14)) (Weave.chord0 (a (i + OfNat.ofNat 1) v) (a i v))) _d5) (Weave.memBackward _d13 _d2 (h i v)) (Weave.memBackward _d14 _d2 (step i v))))))))
  exact ⟨f,hf,fun i v => by focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.minus f (a i v); let _d1 := Weave.s_mul (T.3 v) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)); let _d2 := Weave.minus (s i) (a i v); let _d3 := Weave.s_mul (T.7 d) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)); (fun h ↦ h_1 (Weave.memForward _d0 _d1 h)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus f (s i))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.chordThird f (s i) (a i v) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus f (s i))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.chord0 f (s i)) (Weave.chord0 (s i) (a i v)) (Weave.chord0 f (a i v))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus f (s i))) (Weave.s_one F) _d1 _d3 (Weave.memBackward (Weave.minus f (s i)) _d3 (k i)) (Weave.m_prod _d3 (Weave.s_one F) _d1 (T.7 d) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)) (T.3 v) (Weave.ident _d3) (Weave.backward (T.7 d) (T.3 v) (lv T d v)) (Weave.m_swap (T.3 v) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 i)) _d1 (Weave.ident _d1)))) (Weave.memBackward _d2 _d1 (h i v)))))⟩


lemma connected
    (uniq : ∀ x v w, T.R x ≤ T.W v → T.R x ≤ T.W w → v = w) (v w : V) :
    v = w := by
  classical
  let a (u : V) : F := if u = v then 1 else 0
  obtain ⟨f,_,h⟩ := T.algebraize (d := T.gap) le_rfl (fun _ => a)
    (fun _ u => by dsimp [a]; split <;> (first | focus (rename_i _ri0 _ _; exact (Classical.byContradiction fun h ↦ (fun h_1 ↦ h (Weave.memForward (Weave.co F) (T.3 u) h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) (T.3 u) (Weave.s_one F) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) atom_one)) (Weave.backward (Weave.s_one F) (T.3 u) (Local.prime (T.vertical u)).1.1)))) | focus (rename_i _ri0 _ _; exact (Classical.byContradiction fun h ↦ (fun h_1 ↦ h (Weave.memForward (Weave.cz F) (T.3 u) h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz F)) (Weave.s_one F) (T.3 u) (Weave.s_zero F) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz F)) (Weave.s_zero F) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz F)) (Weave.s_zero F) atom_zero)) (Weave.m_zero (Weave.s_one F) (T.3 u)))))))
    (fun _ _ => by focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (if _ri2 = v then OfNat.ofNat 1 else OfNat.ofNat 0) (if _ri2 = v then OfNat.ofNat 1 else OfNat.ofNat 0); let _d1 := Weave.s_mul (T.3 _ri2) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow T.2 _ri1)); (fun h_1 ↦ h (Weave.memForward _d0 _d1 h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) _d1 (Weave.s_zero F) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_zero F) (Weave.chordLoop (if _ri2 = v then OfNat.ofNat 1 else OfNat.ofNat 0) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.chord0 (if _ri2 = v then OfNat.ofNat 1 else OfNat.ofNat 0) (if _ri2 = v then OfNat.ofNat 1 else OfNat.ofNat 0)))) (Weave.m_zero (Weave.s_one F) _d1)))))
    (fun i x => by
      by_cases hv : T.R x ≤ T.W v
      · refine ⟨_, (T.mem.mp (T.one T.gap)).2 x, fun u hu => ?_⟩
        simp [a,uniq x u v hu hv]
      · exact ⟨0,zero_mem _,fun u hu => by simp [a,show u ≠ v from fun e => hv (e ▸ hu)]⟩)
  have eq (u) : f = a u := sub_eq_zero.mp (T.separated u fun i => h i u)
  symm
  simpa [a] using (eq v).symm.trans (eq w)

end Fabric
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Spools -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Silk


variable {F : Type*} [Field F] {z : F} {R A B : Span F}

def Spools (z : F) (A : Span F) (s : ℕ → F) : Prop :=
  s 0 ∈ A ∧ ∀ i, s (i+1) - s i ∈ A * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z ^ i))

lemma Spools.break {s} (h : Spools z (A+B) s) :
    ∃ a b, Spools z A a ∧ Spools z B b ∧ ∀ i, a i + b i = s i := by
  obtain ⟨u,hu,v,hv,e⟩ := Span.mem_add.mp h.1
  have step := h.2
  simp only [add_mul, Span.mem_add] at step
  choose c hc d hd k using step
  refine ⟨Nat.rec u (fun i x => x+c i), Nat.rec v (fun i x => x+d i),
    ⟨hu,fun i => ?_⟩,⟨hv,fun i => ?_⟩, ?_⟩
  · simpa using hc i
  · simpa using hd i
  intro i
  induction i with
  | zero => exact e
  | succ i ih =>
    dsimp
    rw [add_add_add_comm, ih,k,add_sub_cancel]

lemma Spools.mem {s} (h : Spools z A s) (hover : A * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) ≤ A)
    (i) : s i ∈ A := by
  induction i with
  | zero => exact h.1
  | succ i ih => focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.minus (s (i + OfNat.ofNat 1)) (s i); let _d1 := Weave.s_mul A (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z i)); let _d2 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) i; let _d3 := Weave.s_mul A (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)); (fun h ↦ h_1 (Weave.memForward (s (i + OfNat.ofNat 1)) A h)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (s (i + OfNat.ofNat 1))) (Weave.s_one F) A (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (s i)) (Weave.triangleZ _d0 (s i) (s (i + OfNat.ofNat 1)) (Weave.minus_eq (s (i + OfNat.ofNat 1)) (s i))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) A _d1 (Weave.memBackward _d0 _d1 (h.right i)) (Weave.m_prod' _d1 (Weave.s_one F) A (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z i)) A _d2 (Weave.ident _d1) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z i)) _d2 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z i)) _d2 (atom_pow z i))) (Weave.m_swap _d2 A A (Weave.m_diag _d2 A (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) i) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) A A _d3 (Weave.m_swap A (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) _d3 (Weave.ident _d3)) (Weave.backward _d3 A hover)))))) (Weave.memBackward (s i) A ih))))

lemma Thick.add (a : Thick z A) (b : Thick z B) :
    Thick z (A+B) := by
  intro s hs h
  obtain ⟨c,d,p,q,e⟩ := Spools.break (A := A) (B := B) ⟨hs,h⟩
  obtain ⟨u,hu,cu⟩ := a c p.1 p.2
  obtain ⟨v,hv,dv⟩ := b d q.1 q.2
  refine ⟨u+v,by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ (fun h_1 ↦ h (Weave.memForward (Weave.plus u v) (Weave.s_add A B) h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.plus u v)) (Weave.s_one F) (Weave.s_add A B) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (u)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (v)) (Weave.triangleZ u v (Weave.plus u v) (Weave.plus_eq u v)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (u)) (Weave.s_one F) (Weave.s_add A B) A (Weave.memBackward u A hu) (Weave.backward A (Weave.s_add A B) (Weave.addLeft A B))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (v)) (Weave.s_one F) (Weave.s_add A B) B (Weave.memBackward v B hv) (Weave.backward B (Weave.s_add A B) (Weave.addRight A B)))))),fun i => ?_⟩
  rw [← e i]
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (Weave.plus u v) (Weave.plus (c i) (d i)); let _d1 := Weave.s_mul (Weave.s_add A B) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z i)); let _d2 := Weave.s_mul A (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z i)); have _d3 := Weave.m_swap (Weave.s_add A B) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z i)) _d1 (Weave.ident _d1); let _d4 := Weave.s_mul B (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z i)); (fun h_1 ↦ h (Weave.memForward _d0 _d1 h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus u (c i))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus v (d i))) (Weave.triangleZ (Weave.minus u (c i)) (Weave.minus v (d i)) _d0 (Weave.diffAdd u v (c i) (d i))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus u (c i))) (Weave.s_one F) _d1 _d2 (Weave.memBackward (Weave.minus u (c i)) _d2 (cu i)) (Weave.m_prod _d2 (Weave.s_one F) _d1 A (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z i)) (Weave.s_add A B) (Weave.ident _d2) (Weave.backward A (Weave.s_add A B) (Weave.addLeft A B)) _d3)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus v (d i))) (Weave.s_one F) _d1 _d4 (Weave.memBackward (Weave.minus v (d i)) _d4 (dv i)) (Weave.m_prod _d4 (Weave.s_one F) _d1 B (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z i)) (Weave.s_add A B) (Weave.ident _d4) (Weave.backward B (Weave.s_add A B) (Weave.addRight A B)) _d3)))))

lemma Thick.zero : Thick z (0 : Span F) := by
  intro s hs h
  have p : Spools z 0 s := ⟨hs,h⟩
  exact ⟨0,zero_mem _,fun i => by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (Weave.cz F) (s i); let _d1 := Weave.s_mul (Weave.s_zero F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z i)); let _d2 := Weave.s_mul (Weave.s_zero F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)); (fun h_1 ↦ h (Weave.memForward _d0 _d1 h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) _d1 (Weave.s_zero F) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) (Weave.s_zero F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz F)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (s i)) (Weave.triangleX _d0 (s i) (Weave.cz F) (Weave.minus_eq (Weave.cz F) (s i))) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz F)) (Weave.s_zero F) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz F)) (Weave.s_zero F) atom_zero)) (Weave.memBackward (s i) (Weave.s_zero F) (Spools.mem p (Classical.byContradiction fun h ↦ (fun h_1 ↦ h (Weave.forward _d2 (Weave.s_zero F) h_1)) (Weave.m_prod _d2 (Weave.s_one F) (Weave.s_zero F) (Weave.s_zero F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) (Weave.s_zero F) (Weave.ident _d2) (Weave.m_zero (Weave.s_one F) (Weave.s_zero F)) (Weave.m_swap (Weave.s_zero F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) (Weave.s_zero F) (Weave.m_zero (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) (Weave.s_zero F))))) i))) (Weave.m_zero (Weave.s_one F) _d1))))⟩

lemma Thick.scale (h : Thick z A) (x : F) : Thick z (A * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x))) := by
  by_cases n : x = 0
  · rw [n,atom_zero,mul_zero]; exact zero
  intro s hs step
  obtain ⟨a,ha,u⟩ := h (fun i => s i / x) (by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.slash (s (OfNat.ofNat 0)) x; let _d1 := Weave.s_mul A (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d2 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)); (fun h_1 ↦ h (Weave.memForward _d0 A h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) A (OAI.NumberTheory.RankCircuits.XL.Silk.atom (s (OfNat.ofNat 0))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) _d1 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (s (OfNat.ofNat 0))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x))) (Weave.slash_atom (s (OfNat.ofNat 0)) x)) (Weave.memBackward (s (OfNat.ofNat 0)) _d1 hs) (Weave.m_swap _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) A (Weave.m_prod' _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) A (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) A _d2 (Weave.ident _d1) (Weave.ident _d2) (Weave.m_swap _d2 A A (Weave.m_pre _d2 A A (Weave.s_one F) (Weave.backward _d2 (Weave.s_one F) (Weave.inv_le x)) (Weave.m_swap A (Weave.s_one F) A (Weave.m_refl A)))))))))) (fun i => by
    rw [← sub_div]; focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (s (i + OfNat.ofNat 1)) (s i); let _d1 := Weave.slash _d0 x; let _d2 := Weave.s_mul A (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z i)); let _d3 := Weave.s_mul A (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d4 := Weave.s_mul _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z i)); let _d5 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)); (fun h_1 ↦ h (Weave.memForward _d1 _d2 h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) _d4 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x))) (Weave.slash_atom _d0 x)) (Weave.memBackward _d0 _d4 (step i)) (Weave.m_swap _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) _d2 (Weave.m_prod _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) _d2 _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z i)) A (Weave.ident _d4) (Weave.m_prod' _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) A (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) A _d5 (Weave.ident _d3) (Weave.ident _d5) (Weave.m_swap _d5 A A (Weave.m_pre _d5 A A (Weave.s_one F) (Weave.backward _d5 (Weave.s_one F) (Weave.inv_le x)) (Weave.m_swap A (Weave.s_one F) A (Weave.m_refl A))))) (Weave.m_swap A (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z i)) _d2 (Weave.ident _d2))))))))
  refine ⟨a*x,by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul A (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); (fun h_1 ↦ h (Weave.memForward (Weave.times a x) _d0 h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times a x)) (Weave.s_one F) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) A (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times a x)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x))) (atom_mul a x)) (Weave.memBackward a A ha) (Weave.m_swap A (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d0 (Weave.ident _d0))))),fun i => ?_⟩
  rw [show s i = s i / x * x from (div_mul_cancel₀ _ n).symm, ← sub_mul]
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus a (Weave.slash (s i) x); let _d1 := Weave.times _d0 x; let _d2 := Weave.s_mul A (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d3 := Weave.s_mul _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z i)); let _d4 := Weave.s_mul A (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z i)); (fun h_1 ↦ h (Weave.memForward _d1 _d3 h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d4 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x))) (atom_mul _d0 x)) (Weave.memBackward _d0 _d4 (u i)) (Weave.m_swap _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d3 (Weave.m_prod _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d3 A (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z i)) _d2 (Weave.ident _d4) (Weave.ident _d2) (Weave.m_swap _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z i)) _d3 (Weave.ident _d3)))))))

lemma Thick.transfer (h : Thick z R) (small : FG R A) : Thick z A := by
  classical
  obtain ⟨s,rfl⟩ := small
  induction s using Finset.induction_on with
  | empty =>
    have : hull (↑(∅ : Finset F) : Set F) = 0 :=
      le_antisymm (hull_le.mpr (by simp)) bot_le
    rw [this,mul_zero]; exact zero
  | @insert x s _ ih =>
    have : hull (↑(insert x s)) = (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) + hull s := by
      apply eq_of_forall_ge_iff
      intro T
      rw [show (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) + hull s = (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) ⊔ hull s by rfl, sup_le_iff]
      simp [hull_le]
    rw [this,mul_add]
    exact (h.scale x).add ih


lemma Thick.modulo (h : Thick z A) (hover : B * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) ≤ B)
    {s} (p : Spools z (A+B) s) :
    ∃ a ∈ A, ∀ i, a - s i ∈ B + A * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z ^ i)) := by
  obtain ⟨c,d,p,q,e⟩ := p.break
  obtain ⟨a,ha,u⟩ := h c p.1 p.2
  exact ⟨a,ha,fun i => by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul A (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow z i)); let _d1 := Weave.s_add B _d0; have _d2 := Weave.chord0 (s i) (c i); let _d3 := Weave.plus (c i) (d i); let _d4 := Weave.minus _d3 (s i); (fun h_1 ↦ h (Weave.memForward (Weave.minus a (s i)) _d1 h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus a (s i))) (Weave.s_one F) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus a (c i))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus (s i) (c i))) (Weave.chordThird a (c i) (s i) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus a (c i))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus (s i) (c i))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus a (s i))) (Weave.chord0 a (c i)) (Weave.chordFlip (s i) (c i) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus (s i) (c i))) _d2) (Weave.chord0 a (s i))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus a (c i))) (Weave.s_one F) _d1 _d0 (Weave.memBackward (Weave.minus a (c i)) _d0 (u i)) (Weave.backward _d0 _d1 (Weave.addRight B _d0))) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus (s i) (c i))) (Weave.s_one F) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d i)) (Weave.chordThird (s i) _d3 (c i) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus (s i) (c i))) (Weave.chordFlip _d3 (s i) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.chord0 _d3 (s i))) (Weave.chord3 (c i) (d i)) _d2) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.s_one F) _d1 (Weave.s_zero F) (Weave.memBackward _d4 (Weave.s_zero F) ((Weave.van_iff _d4).mpr ((Weave.eqEl _d3 (s i)).mpr (e i)))) (Weave.m_zero (Weave.s_one F) _d1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d i)) (Weave.s_one F) _d1 B (Weave.memBackward (d i) B (Spools.mem q hover i)) (Weave.backward B _d1 (Weave.addLeft B _d0)))))))⟩

end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Basic -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K L M N I J P Q m : Span F} {x y z : F}

section Lattice
variable {ι : Sort*} {A : ι → Span F}

namespace Span

lemma mem_add_iff : x ∈ M + N ↔ ∃ y ∈ M, x - y ∈ N := by
  constructor
  · rintro h
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp h
    exact ⟨y, hy, by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (Weave.plus y z) y; (fun h_1 ↦ h (Weave.memForward _d0 N h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) N (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) (Weave.chordSame (Weave.plus y z) y (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) (Weave.chord0 (Weave.plus y z) y) (Weave.chord3 y z)))) (Weave.memBackward z N hz))))⟩
  · rintro ⟨y, _, _⟩
    focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h ↦ (fun h_1 ↦ h (Weave.memForward x (Weave.s_add M N) h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one F) (Weave.s_add M N) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus x y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.triangleZ (Weave.minus x y) y x (Weave.minus_eq x y)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus x y)) (Weave.s_one F) (Weave.s_add M N) N (Weave.memBackward (Weave.minus x y) N _ri2) (Weave.backward N (Weave.s_add M N) (Weave.addRight M N))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.s_one F) (Weave.s_add M N) M (Weave.memBackward y M _ri1) (Weave.backward M (Weave.s_add M N) (Weave.addLeft M N))))))

instance : IsModularLattice (Span F) := by
  refine ⟨fun {M} N {J} h x hx => ?_⟩
  obtain ⟨y, hy, e⟩ := mem_add_iff.mp (mem_inf.mp hx).1
  focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_add M (Weave.s_inf N J); let _d1 := Weave.s_inf (Weave.s_add M N) J; have _d2 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.s_one F); (fun h ↦ h_1 (Weave.memForward x _d0 h)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one F) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus x y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.triangleZ (Weave.minus x y) y x (Weave.minus_eq x y)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus x y)) (Weave.s_one F) _d0 (Weave.s_inf N J) (Weave.m_meet (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus x y)) (Weave.s_one F) (Weave.s_inf N J) N J (Weave.ident (Weave.s_inf N J)) (Weave.memBackward (Weave.minus x y) N e) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus x y)) (Weave.s_one F) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.triangleX (Weave.minus x y) y x (Weave.minus_eq x y)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one F) J _d1 (Weave.memBackward x _d1 hx) (Weave.backward _d1 J (Weave.infRight (Weave.s_add M N) J))) (_d2 J M (Weave.memBackward y M hy) (Weave.backward M J h)))) (Weave.backward (Weave.s_inf N J) _d0 (Weave.addRight M (Weave.s_inf N J)))) (_d2 _d0 M (Weave.memBackward y M hy) (Weave.backward M _d0 (Weave.addLeft M (Weave.s_inf N J)))))))


lemma modular (h : M ≤ J) (N : Span F) : (M + N) ⊓ J = M + (N ⊓ J) :=
  sup_inf_assoc_of_le N h


lemma slide (J : Span F) (h : L ≤ M + N) (hL : L ≤ J) (hM : M ≤ J) :
    L ≤ M + (N ⊓ J) := by
  focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_add M (Weave.s_inf N J); let _d1 := Weave.s_inf (Weave.s_add M N) J; (fun h ↦ h_1 (Weave.forward L _d0 h)) (Weave.m_pre L (Weave.s_one F) _d0 _d1 (Weave.m_meet L (Weave.s_one F) _d1 (Weave.s_add M N) J (Weave.ident _d1) (Weave.backward L (Weave.s_add M N) h) (Weave.backward L J hL)) (Weave.backward _d1 _d0 (Weave.eqL _d1 _d0 (modular hM N))))))

lemma sum_le {ι : Type*} {A : ι → Span F} {s : Finset ι} :
    ∑ i ∈ s, A i ≤ M ↔ ∀ i ∈ s, A i ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.forall_mem_insert, ← ih]
    focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_add (A i) (∑ x ∈ s, A x); have _d1 := Iff.intro; have _d2 := Weave.backward (∑ x ∈ s, A x); have _d3 := Classical.byContradiction fun h_1 ↦ (fun h_2 ↦ h (_d1 (Weave.imp1 (Weave.s_le _d0 M) (Weave.s_le (A i) M ∧ Weave.s_le (∑ x ∈ s, A x) M) fun h_3 ↦ (fun h_4 ↦ (fun h_5 ↦ (fun h_6 ↦ h (_d1 h_6 (Weave.imp2 (Weave.s_le (A i) M ∧ Weave.s_le (∑ x ∈ s, A x) M) (Weave.s_le _d0 M) (Weave.forward _d0 M h_4)))) (Weave.imp2 (Weave.s_le _d0 M) (Weave.s_le (A i) M ∧ Weave.s_le (∑ x ∈ s, A x) M) h_5)) (And.intro (Weave.forward (A i) M (Weave.m_pre (A i) (Weave.s_one F) M _d0 (Weave.backward (A i) _d0 (Weave.addLeft (A i) (∑ x ∈ s, A x))) h_4)) (Weave.forward (∑ x ∈ s, A x) M (Weave.m_pre (∑ x ∈ s, A x) (Weave.s_one F) M _d0 (_d2 _d0 (Weave.addRight (A i) (∑ x ∈ s, A x))) h_4)))) (Weave.backward _d0 M h_3)) h_2)) (Weave.imp1 (Weave.s_le (A i) M ∧ Weave.s_le (∑ x ∈ s, A x) M) (Weave.s_le _d0 M) fun h ↦ h_1 h); (fun h_1 ↦ (fun h_2 ↦ (fun h_3 ↦ h (_d1 h_3 (Weave.imp2 (Weave.s_le (A i) M ∧ Weave.s_le (∑ x ∈ s, A x) M) (Weave.s_le _d0 M) (Weave.forward _d0 M h_1)))) (Weave.imp2 (Weave.s_le _d0 M) (Weave.s_le (A i) M ∧ Weave.s_le (∑ x ∈ s, A x) M) h_2)) (And.intro (Weave.forward (A i) M (Weave.m_pre (A i) (Weave.s_one F) M _d0 (Weave.backward (A i) _d0 (Weave.addLeft (A i) (∑ x ∈ s, A x))) h_1)) (Weave.forward (∑ x ∈ s, A x) M (Weave.m_pre (∑ x ∈ s, A x) (Weave.s_one F) M _d0 (_d2 _d0 (Weave.addRight (A i) (∑ x ∈ s, A x))) h_1)))) (Weave.m_join _d0 (Weave.s_one F) M (A i) (∑ x ∈ s, A x) (Weave.ident _d0) (Weave.backward (A i) M _d3.1) (_d2 M _d3.2))))

lemma mem_iSup (i : ι) (h : x ∈ A i) : x ∈ ⨆ i, A i := le_iSup A i h

lemma directed_mem_iSup [Nonempty ι] (h : Directed (· ≤ ·) A) :
    x ∈ ⨆ i, A i ↔ ∃ i, x ∈ A i := by
  refine ⟨fun hx => ?_, fun ⟨i, g⟩ => mem_iSup i g⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  let C := ofPred (fun y => ∃ j, y ∈ A j) ⟨i, zero_mem _⟩ (by
    rintro a b ⟨j, _⟩ ⟨k, _⟩
    obtain ⟨l, _, _⟩ := h j k
    exact ⟨l, by focus (rename_i _ri0 _ _ri2 _ri3 _ri4 _ri5; exact (Classical.byContradiction fun h ↦ (fun h_1 ↦ h (Weave.memForward (Weave.minus a b) (A l) h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus a b)) (Weave.s_one F) (A l) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) (Weave.triangleX (Weave.minus a b) b a (Weave.minus_eq a b)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (Weave.s_one F) (A l) (A j) (Weave.memBackward a (A j) _ri2) (Weave.backward (A j) (A l) _ri4)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) (Weave.s_one F) (A l) (A k) (Weave.memBackward b (A k) _ri3) (Weave.backward (A k) (A l) _ri5)))))⟩)
  have u : (⨆ i, A i) ≤ C :=
    iSup_le fun j _ g => mem_ofPred.mpr ⟨j, g⟩
  have := mem_ofPred.mp (u hx)
  exact this

lemma iSup_mul (A : ι → Span F) (M : Span F) :
    (⨆ i, A i) * M = ⨆ i, A i * M := by
  refine eq_of_forall_ge_iff fun J => ?_
  simp only [iSup_le_iff, ← le_div]

lemma mul_iSup (M : Span F) (A : ι → Span F) :
    M * (⨆ i, A i) = ⨆ i, M * A i := by
  simpa only [mul_comm] using iSup_mul A M

end Span

lemma Over.iSup (h : ∀ i, Over R (A i)) : Over R (⨆ i, A i) := by
  rw [Over, Span.mul_iSup]
  exact iSup_mono h

lemma Over.iInf (h : ∀ i, Over R (A i)) : Over R (⨅ i, A i) := by
  refine le_iInf fun i => ?_
  focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul R (⨅ i, A i); (fun h ↦ h_1 (Weave.forward _d0 (A i) h)) (Weave.m_prod' _d0 (Weave.s_one F) (A i) (⨅ i, A i) R (A i) (Weave.ident _d0) (Weave.backward (⨅ i, A i) (A i) (iInf_le A i)) (h i))))

lemma Box.iInf (h : ∀ i, Box (A i)) : Box (⨅ i, A i) :=
  ⟨le_iInf fun i => (h i).one, Over.iInf fun i => by focus (rename_i _ri0; exact (Weave.m_pre (⨅ i, A i) (A i) (A i) (A i) (Weave.backward (⨅ i, A i) (A i) (iInf_le A i)) (h i).2))⟩

lemma Box.iSup [Nonempty ι] (d : Directed (· ≤ ·) A) (h : ∀ i, Box (A i)) :
    Box (⨆ i, A i) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨(h i).one.trans (le_iSup _ _), ?_⟩
  simp only [Over, Span.iSup_mul, Span.mul_iSup, iSup_le_iff]
  intro j k
  obtain ⟨l, _, _⟩ := d j k
  focus (rename_i _ri0 _ _ri2 _ri3; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul (A k) (A j); (fun h ↦ h_1 (Weave.forward _d0 (⨆ i, A i) h)) (Weave.m_pre _d0 (Weave.s_one F) (⨆ i, A i) (A l) (Weave.m_prod _d0 (Weave.s_one F) (A l) (A k) (A j) (A l) (Weave.ident _d0) (Weave.backward (A k) (A l) _ri3) (Weave.m_pre (A j) (A l) (A l) (A l) (Weave.backward (A j) (A l) _ri2) (h l).2)) (Weave.backward (A l) (⨆ i, A i) (le_iSup A l)))))

lemma Over.sum {ι : Type*} {A : ι → Span F} {s : Finset ι}
    (h : ∀ i ∈ s, Over R (A i)) : Over R (∑ i ∈ s, A i) := by
  rw [Over, Finset.mul_sum, Span.sum_le]
  intro i hi
  exact le_trans (h i hi) (Span.sum_le.mp le_rfl i hi)

end Lattice

section Hull
variable {s t : Set F}

lemma hull_empty : hull (∅ : Set F) = 0 :=
  le_bot_iff.mp (hull_le.mpr fun _ h => h.elim)

lemma hull_singleton (x : F) : hull {x} = (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) :=
  eq_of_forall_ge_iff fun _ => by simp [hull_le]

lemma hull_self (M : Span F) : hull (M : Set F) = M :=
  eq_of_forall_ge_iff fun _ => hull_le

lemma hull_union (s t : Set F) : hull (s ∪ t) = hull s + hull t :=
  eq_of_forall_ge_iff fun _ =>
    hull_le.trans ((Set.union_subset_iff).trans
      ((and_congr hull_le.symm hull_le.symm).trans sup_le_iff.symm))

lemma hull_insert (x : F) (s : Set F) : hull (insert x s) = (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) + hull s := by
  rw [← Set.singleton_union, hull_union, hull_singleton]

lemma hull_sum (s : Finset F) : hull (s : Set F) = ∑ x ∈ s, (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) :=
  eq_of_forall_ge_iff fun _ => by simp [Span.sum_le, hull_le]

lemma hull_mono (h : s ⊆ t) : hull s ≤ hull t :=
  hull_le.mpr fun _ hx => mem_hull (h hx)

lemma hull_range_le {ι : Sort*} {f : ι → F} : hull (Set.range f) ≤ M ↔ ∀ i, f i ∈ M := by
  simp [hull_le]

lemma range_mem_hull {ι : Sort*} (f : ι → F) (i : ι) :
    f i ∈ hull (Set.range f) := mem_hull ⟨i, rfl⟩

lemma hull_mul_le : hull s * M ≤ N ↔ ∀ ⦃x y⦄, x ∈ s → y ∈ M → x * y ∈ N := by
  rw [← Span.le_div, hull_le]
  exact ⟨fun h _ _ a b => Span.mem_div.mp (h a) b,
    fun h _ a => Span.mem_div.mpr fun _ => h a⟩

lemma mul_hull_le : M * hull s ≤ N ↔ ∀ ⦃x y⦄, x ∈ M → y ∈ s → x * y ∈ N := by
  rw [mul_comm, hull_mul_le]
  constructor <;> intro h x y a b <;> rw [mul_comm] <;> exact h b a

lemma hull_mul_hull_le :
    hull s * hull t ≤ N ↔ ∀ ⦃x y⦄, x ∈ s → y ∈ t → x * y ∈ N := by
  rw [hull_mul_le]
  refine ⟨fun h _ _ a b => h a (mem_hull b), fun h x y a b => ?_⟩
  have g : hull t ≤ N / (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) := hull_le.mpr fun z c => by focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_div N (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); (fun h ↦ h_1 (Weave.memForward z _d0 h)) (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) _d0 (Weave.m_div (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) N (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x z)) (Weave.ident _d0) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x z)) (Weave.s_one F) N (Weave.memBackward (Weave.times x z) N (h a c))) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x z)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z))) (atom_mul x z))))))
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_div N (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); (fun h_1 ↦ h (Weave.memForward (Weave.times x y) N h_1)) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x y)) (Weave.s_one F) N (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d0 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x y)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))) (atom_mul x y)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.s_one F) _d0 (hull t) (Weave.memBackward y (hull t) b) (Weave.backward (hull t) _d0 g)) (Weave.m_swap _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) N (Weave.divMul N (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)))))))

lemma Over.hull_le (h : Over R M) (g : ∀ ⦃x⦄, x ∈ s → x ∈ M) : R * hull s ≤ M := by
  focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul R (hull s); (fun h ↦ h_1 (Weave.forward _d0 M h)) (Weave.m_prod' _d0 (Weave.s_one F) M (hull s) R M (Weave.ident _d0) (Weave.backward (hull s) M (Silk.hull_le.mpr g)) h)))

lemma hull_induction {p : F → Prop} (zero : p 0)
    (sub : ∀ ⦃x y⦄, p x → p y → p (x - y)) (base : ∀ ⦃x⦄, x ∈ s → p x)
    (hx : x ∈ hull s) : p x := by
  have g : hull s ≤ Span.ofPred p zero sub := hull_le.mpr fun _ a =>
    Span.mem_ofPred.mpr (base a)
  exact Span.mem_ofPred.mp (g hx)


lemma mul_hull_induction {p : F → Prop} (zero : p 0)
    (add : ∀ ⦃x y⦄, p x → p y → p (x + y))
    (base : ∀ ⦃x y⦄, x ∈ M → y ∈ s → p (x * y))
    (hx : x ∈ M * hull s) : p x := by
  let I := Span.ofPred (fun x => p x ∧ p (-x))
    ⟨zero, by simpa⟩ fun a b h g =>
      ⟨by rw [sub_eq_add_neg]; exact add h.1 g.2,
       by rw [neg_sub, sub_eq_add_neg]; exact add g.1 h.2⟩
  have k : M * hull s ≤ I := mul_hull_le.mpr fun _ _ a b =>
    Span.mem_ofPred.mpr ⟨base a b, by rw [← neg_mul]; exact base (neg_mem a) b⟩
  exact (Span.mem_ofPred.mp (k hx)).1

lemma Span.mul_induction {p : F → Prop}
    (base : ∀ ⦃x y⦄, x ∈ M → y ∈ N → p (x * y))
    (add : ∀ ⦃x y⦄, p x → p y → p (x + y))
    (hx : x ∈ M * N) : p x := by
  rw [← hull_self N] at hx
  exact mul_hull_induction (by simpa using base (zero_mem _) (zero_mem _)) add base hx

end Hull

section Sum
variable {ι : Type*} {A : ι → Span F} {f : ι → F} {s : Finset ι}

lemma Span.sum_mem_sum (h : ∀ i ∈ s, f i ∈ A i) :
    ∑ i ∈ s, f i ∈ ∑ i ∈ s, A i :=
  sum_mem fun i hi => Span.sum_le.mp le_rfl i hi (h i hi)

lemma Span.mem_sum : x ∈ ∑ i ∈ s, A i ↔
    ∃ g : ι → F, (∀ i ∈ s, g i ∈ A i) ∧ ∑ i ∈ s, g i = x := by
  classical
  refine ⟨?_, fun ⟨g,h,e⟩ => e ▸ sum_mem_sum h⟩
  induction s using Finset.induction_on generalizing x with
  | empty =>
    intro h
    exact ⟨fun _ => 0, by simp, by simpa [eq_comm] using h⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Span.mem_add]
    rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨g, hg, rfl⟩ := ih hb
    let g' := Function.update g i a
    have e j (hj : j ∈ s) : g' j = g j :=
      Function.update_of_ne (by rintro rfl; exact hi hj) _ _
    have ei : g' i = a := Function.update_self ..
    refine ⟨g', ?_, ?_⟩
    · rw [Finset.forall_mem_insert, ei]
      exact ⟨ha, fun j hj => (e j hj).symm ▸ hg j hj⟩
    · rw [Finset.sum_insert hi, ei, Finset.sum_congr rfl e]

lemma mem_mul_sum_atom : x ∈ M * (∑ i ∈ s, (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f i))) ↔
    ∃ g : ι → F, (∀ i ∈ s, g i ∈ M) ∧ ∑ i ∈ s, g i * f i = x := by
  rw [Finset.mul_sum, Span.mem_sum]
  simp only [mem_mul_atom]
  constructor
  · rintro ⟨a, h, rfl⟩
    choose! g hg he using h
    exact ⟨g, hg, Finset.sum_congr rfl he⟩
  · rintro ⟨g, h, rfl⟩
    exact ⟨_, fun i hi => ⟨g i, h i hi, rfl⟩, rfl⟩

lemma Span.prod_mem_prod (h : ∀ i ∈ s, f i ∈ A i) :
    ∏ i ∈ s, f i ∈ ∏ i ∈ s, A i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; focus (rename_i _ri0; exact (Weave.memForward (Weave.co F) (Weave.s_one F) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) atom_one))))
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact Span.mul_mem h.1 (ih h.2)

lemma Box.prod_mem (r : Box R) (h : ∀ i ∈ s, f i ∈ R) : ∏ i ∈ s, f i ∈ R := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ (fun h_1 ↦ h (Weave.memForward (Weave.co F) R h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) R (Weave.s_one F) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) atom_one)) (Weave.backward (Weave.s_one F) R r.1))))
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact r.mul_mem h.1 (ih h.2)

end Sum

section Pocket

lemma Pocket.pow_antitone (p : Pocket R I) : Antitone (fun n : ℕ => R * I ^ n) := by
  refine antitone_nat_of_succ_le fun n => ?_
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_pow I (n.add 1); let _d1 := Weave.s_mul R _d0; let _d2 := Weave.s_mul R (Weave.s_pow I n); (fun h_1 ↦ h (Weave.forward _d1 _d2 h_1)) (Weave.m_prod _d1 (Weave.s_one F) _d2 R _d0 R (Weave.ident _d1) (Weave.m_refl R) (Weave.m_prod' _d0 R _d2 (Weave.s_pow I 1) (Weave.s_pow I n) I (Weave.eqL _d0 (Weave.s_mul (Weave.s_pow I n) (Weave.s_pow I 1)) (Weave.powAdd I n 1)) (Weave.m_pre (Weave.s_pow I 1) R I I (Weave.backward (Weave.s_pow I 1) I (Weave.eqL (Weave.s_pow I 1) I (Weave.powOneEx I))) (Weave.m_swap R I I p.1)) (Weave.m_swap I (Weave.s_pow I n) _d2 (Weave.m_pre I (Weave.s_pow I n) _d2 R (Weave.backward I R p.2) (Weave.ident _d2)))))))

lemma Pocket.pow_le_pow (p : Pocket R I) {n m : ℕ} (hn : 0 < n) (h : n ≤ m) :
    I ^ m ≤ I ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_pow I (n.add k); let _d1 := Weave.s_mul (Weave.ghost I n) I; have _d2 := Weave.ident _d1; (fun h_1 ↦ h (Weave.forward _d0 (Weave.s_pow I n) h_1)) (Weave.m_prod _d0 (Weave.s_one F) (Weave.s_pow I n) (Weave.s_pow I n) (Weave.s_pow I k) _d1 (Weave.eqL _d0 (Weave.s_mul (Weave.s_pow I n) (Weave.s_pow I k)) (Weave.powAdd I n k)) (Weave.backward (Weave.s_pow I n) _d1 (Weave.splitLE I n hn)) (Weave.m_swap _d1 (Weave.s_pow I k) (Weave.s_pow I n) (Weave.m_prod' _d1 (Weave.s_pow I k) (Weave.s_pow I n) I (Weave.ghost I n) I _d2 (Weave.m_swap (Weave.s_pow I k) I I (Weave.m_diag (Weave.s_pow I k) I I (Weave.powerDiag I k) (Weave.m_pre I I I R (Weave.backward I R p.2) p.1))) (Weave.m_post (Weave.ghost I n) I (Weave.s_pow I n) _d1 _d2 (Weave.backward _d1 (Weave.s_pow I n) (Weave.splitGE I n hn))))))))

lemma UnitAt.inv (u : UnitAt R x) : UnitAt R x⁻¹ := by
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.inv (Weave.inv x); let _d1 := Weave.minus _d0 x; have _d2 := Weave.minus_eq _d0 x; have _d3 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F); have _d4 := Weave.memBackward _d1 (Weave.s_zero F) ((Weave.van_iff _d1).mpr ((Weave.eqEl _d0 x).mpr (inv_inv x))); have _d5 := Weave.van_iff (Weave.inv x); have _d6 := Weave.memForward (Weave.inv x); have _d7 := Weave.memBackward (Weave.inv x); (fun h ↦ u.1 ((Weave.van_iff x).mp (Weave.memForward x (Weave.s_zero F) h))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one F) (Weave.s_zero F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.triangleY _d1 x _d0 _d2) (Weave.m_refl (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0))) (_d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_zero F) _d4 (Weave.m_zero (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0))))) (Weave.memBackward _d0 (Weave.s_zero F) ((Weave.van_iff _d0).mpr (Weave.invVan (Weave.inv x) (_d5.mp (_d6 (Weave.s_zero F) (Classical.byContradiction fun h_1 ↦ h (mk (fun h ↦ h_1 (_d7 (Weave.s_zero F) (_d5.mpr h))) (_d6 R (_d7 R u.3)) (Weave.memForward _d0 R (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.triangleZ _d1 x _d0 _d2) (_d3 R (Weave.s_zero F) _d4 (Weave.m_zero (Weave.s_one F) R)) (Weave.memBackward x R u.2)))))))))))))

lemma UnitAt.mul (r : Box R) (u : UnitAt R x) (v : UnitAt R y) :
    UnitAt R (x*y) := by
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); let _d1 := Weave.inv (Weave.times x y); let _d2 := Weave.times (Weave.inv y) (Weave.inv x); let _d3 := Weave.minus _d1 _d2; (fun h ↦ (fun h ↦ v.1 ((Weave.van_iff y).mp (Weave.memForward y (Weave.s_zero F) h))) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.s_zero F) (Weave.noDiv (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) h fun h ↦ (fun h ↦ u.1 ((Weave.van_iff x).mp (Weave.memForward x (Weave.s_zero F) h))) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_zero F) h)))) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.s_zero F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x y)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x y)) _d0 (atom_mul x y)) (Classical.byContradiction fun h_1 ↦ h (mk (fun h ↦ h_1 (Weave.memBackward (Weave.times x y) (Weave.s_zero F) ((Weave.van_iff (Weave.times x y)).mpr h))) (Weave.memForward (Weave.times x y) R (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x y)) (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) R (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x y)) _d0 (atom_mul x y)) (Weave.memBackward x R u.2) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) R R R (Weave.memBackward y R v.2) r.2))) (Weave.memForward _d1 R (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.triangleZ _d3 _d2 _d1 (Weave.minus_eq _d1 _d2)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_zero F) (Weave.memBackward _d3 (Weave.s_zero F) ((Weave.van_iff _d3).mpr ((Weave.eqEl _d1 _d2).mpr (mul_inv_rev x y)))) (Weave.m_zero (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)))) (Weave.m_refl (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)))) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) R (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x))) (atom_mul (Weave.inv y) (Weave.inv x))) (Weave.memBackward (Weave.inv y) R v.3) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) R R R (Weave.memBackward (Weave.inv x) R u.3) r.2)))))))))

lemma UnitAt.div (r : Box R) (u : UnitAt R x) (v : UnitAt R y) :
    UnitAt R (x/y) := by
  rw [div_eq_mul_inv]
  exact UnitAt.mul r u v.inv

lemma UnitAt.pow (r : Box R) (u : UnitAt R x) (n : ℕ) : UnitAt R (x ^ n) := by
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) n; have _d1 := Weave.backward (Weave.s_one F) R r.1; let _d2 := Weave.inv (Weave.pow x n); let _d3 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) n; let _d4 := Weave.pow (Weave.inv x) n; let _d5 := Weave.minus _d4 _d2; (fun h ↦ (fun h ↦ u.1 ((Weave.van_iff x).mp (Weave.memForward x (Weave.s_zero F) h))) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_zero F) (Weave.powZeroBack (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) n (Weave.forward _d0 (Weave.s_zero F) h)))) (Weave.m_pre _d0 (Weave.s_one F) (Weave.s_zero F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) (Weave.backward _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) _d0 (atom_pow x n))) (Classical.byContradiction fun h_1 ↦ h (mk (fun h ↦ h_1 (Weave.memBackward (Weave.pow x n) (Weave.s_zero F) ((Weave.van_iff (Weave.pow x n)).mpr h))) (Weave.memForward (Weave.pow x n) R (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) (Weave.s_one F) R _d0 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) _d0 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) _d0 (atom_pow x n))) (Weave.m_swap (Weave.s_one F) _d0 R (Weave.m_pre (Weave.s_one F) _d0 R R _d1 (Weave.m_swap _d0 R R (Weave.m_diag _d0 R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) n) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R R R (Weave.memBackward x R u.2) r.2))))))) (Weave.memForward _d2 R (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one F) R _d3 (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one F) _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (Weave.triangleY _d5 _d2 _d4 (Weave.minus_eq _d4 _d2)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) _d3 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) _d3 (atom_pow (Weave.inv x) n))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (Weave.s_one F) _d3 (Weave.s_zero F) (Weave.memBackward _d5 (Weave.s_zero F) ((Weave.van_iff _d5).mpr ((Weave.eqEl _d4 _d2).mpr (inv_pow x n)))) (Weave.m_zero (Weave.s_one F) _d3))) (Weave.m_swap (Weave.s_one F) _d3 R (Weave.m_pre (Weave.s_one F) _d3 R R _d1 (Weave.m_swap _d3 R R (Weave.m_diag _d3 R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) n) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) R R R (Weave.memBackward (Weave.inv x) R u.3) r.2))))))))))))

lemma Box.unit_one (r : Box R) : UnitAt R 1 := by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ have _d0 := Weave.backward (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) atom_one); have _d1 := Weave.backward (Weave.s_one F) R r.1; let _d2 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.co F))); (fun h ↦ Weave.nonzero F (Weave.forward (Weave.s_one F) (Weave.s_zero F) h)) (Weave.m_pre (Weave.s_one F) (Weave.s_one F) (Weave.s_zero F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) _d0 (Classical.byContradiction fun h_1 ↦ h (UnitAt.mk (fun h ↦ h_1 (Weave.memBackward (Weave.co F) (Weave.s_zero F) ((Weave.van_iff (Weave.co F)).mpr h))) (Weave.memForward (Weave.co F) R (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) R (Weave.s_one F) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) atom_one)) _d1)) (Weave.memForward (Weave.inv (Weave.co F)) R (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.co F))) (Weave.s_one F) R _d2 (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.co F))) _d2 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.co F))) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) _d0 (Weave.ident _d2))) (Weave.m_pre _d2 (Weave.s_one F) R (Weave.s_one F) (Weave.backward _d2 (Weave.s_one F) (Weave.inv_le (Weave.co F))) _d1))))))))

lemma Box.int_mem (r : Box R) (n : ℤ) : (n : F) ∈ R := by
  simpa using zsmul_mem r.one_mem n

lemma Box.nat_mem (r : Box R) (n : ℕ) : (n : F) ∈ R := by
  simpa using r.int_mem n

lemma Box.zero_prime (r : Box R) : PrimeAt R 0 :=
  ⟨r, by focus (rename_i _ri0; exact (Pocket.mk (Weave.m_swap (Weave.s_zero F) R (Weave.s_zero F) (Weave.m_zero R (Weave.s_zero F))) (Weave.forward (Weave.s_zero F) R (Weave.m_zero (Weave.s_one F) R)))), by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ Weave.nonzero F (Weave.forward (Weave.s_one F) (Weave.s_zero F) (Classical.byContradiction fun h_1 ↦ h fun h ↦ h_1 (Weave.backward (Weave.s_one F) (Weave.s_zero F) h))))), fun _ _ => by focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h ↦ (fun h_1 ↦ (fun h_2 ↦ (fun h_3 ↦ (fun h_4 ↦ (fun h_5 ↦ h (Weave.imp2 (Weave.s_mem _ri1 R) (Weave.s_mem _ri2 R → Weave.s_mem (Weave.times _ri1 _ri2) (Weave.s_zero F) → Weave.s_mem _ri1 (Weave.s_zero F) ∨ Weave.s_mem _ri2 (Weave.s_zero F)) h_5)) (Weave.imp2 (Weave.s_mem _ri2 R) (Weave.s_mem (Weave.times _ri1 _ri2) (Weave.s_zero F) → Weave.s_mem _ri1 (Weave.s_zero F) ∨ Weave.s_mem _ri2 (Weave.s_zero F)) h_4)) (Weave.imp2 (Weave.s_mem (Weave.times _ri1 _ri2) (Weave.s_zero F)) (Weave.s_mem _ri1 (Weave.s_zero F) ∨ Weave.s_mem _ri2 (Weave.s_zero F)) h_3)) (Or.inr (Weave.memForward _ri2 (Weave.s_zero F) h_2))) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri2)) (Weave.s_zero F) (Weave.noDiv (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri2)) h_1 fun h_2 ↦ (fun h_3 ↦ (fun h_4 ↦ (fun h_5 ↦ (fun h_6 ↦ h (Weave.imp2 (Weave.s_mem _ri1 R) (Weave.s_mem _ri2 R → Weave.s_mem (Weave.times _ri1 _ri2) (Weave.s_zero F) → Weave.s_mem _ri1 (Weave.s_zero F) ∨ Weave.s_mem _ri2 (Weave.s_zero F)) h_6)) (Weave.imp2 (Weave.s_mem _ri2 R) (Weave.s_mem (Weave.times _ri1 _ri2) (Weave.s_zero F) → Weave.s_mem _ri1 (Weave.s_zero F) ∨ Weave.s_mem _ri2 (Weave.s_zero F)) h_5)) (Weave.imp2 (Weave.s_mem (Weave.times _ri1 _ri2) (Weave.s_zero F)) (Weave.s_mem _ri1 (Weave.s_zero F) ∨ Weave.s_mem _ri2 (Weave.s_zero F)) h_4)) (Or.inl (Weave.memForward _ri1 (Weave.s_zero F) h_3))) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri1)) (Weave.s_zero F) h_2)))) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri2)) (Weave.s_zero F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times _ri1 _ri2)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times _ri1 _ri2)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri2))) (atom_mul _ri1 _ri2)) (Classical.byContradiction fun h_1 ↦ (fun h_2 ↦ (fun h_3 ↦ h (Weave.imp2 (Weave.s_mem _ri1 R) (Weave.s_mem _ri2 R → Weave.s_mem (Weave.times _ri1 _ri2) (Weave.s_zero F) → Weave.s_mem _ri1 (Weave.s_zero F) ∨ Weave.s_mem _ri2 (Weave.s_zero F)) h_3)) (Weave.imp2 (Weave.s_mem _ri2 R) (Weave.s_mem (Weave.times _ri1 _ri2) (Weave.s_zero F) → Weave.s_mem _ri1 (Weave.s_zero F) ∨ Weave.s_mem _ri2 (Weave.s_zero F)) h_2)) (Weave.imp1 (Weave.s_mem (Weave.times _ri1 _ri2) (Weave.s_zero F)) (Weave.s_mem _ri1 (Weave.s_zero F) ∨ Weave.s_mem _ri2 (Weave.s_zero F)) fun h ↦ h_1 (Weave.memBackward (Weave.times _ri1 _ri2) (Weave.s_zero F) h))))))⟩

lemma Local.closed (h : Local R m) (p : Pocket R I) (g : ¬1 ≤ I) : I ≤ m := by
  intro x hx
  focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)); have _d1 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); have _d2 := _d1 (Weave.s_one F); (fun h ↦ g (Weave.forward (Weave.s_one F) I h)) (Weave.m_pre (Weave.s_one F) (Weave.s_one F) I _d0 (Weave.backward (Weave.s_one F) _d0 (Weave.inv_ge x fun h ↦ (fun h ↦ (fun h ↦ h_1 (Weave.memForward x m h)) (_d2 m (Weave.s_zero F) h (Weave.m_zero (Weave.s_one F) m))) (Weave.memBackward x (Weave.s_zero F) ((Weave.van_iff x).mpr h)))) (Weave.m_prod' _d0 (Weave.s_one F) I (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R (Weave.ident _d0) (Weave.memBackward (Weave.inv x) R (Weave.local_inv R m x h (Weave.memForward x R (_d2 R I (Weave.memBackward x I hx) (Weave.backward I R p.2))) fun h ↦ (fun h ↦ h_1 (Weave.memForward x m h)) (Weave.memBackward x m h))) (_d1 R I I (Weave.memBackward x I hx) (Weave.m_swap R I I p.1))))))

lemma Local.maxAt (h : Local R m) : MaxAt R m :=
  ⟨h.box, h.pocket, h.proper, fun _ p _ g => h.closed p g⟩

lemma MaxAt.one_add (h : MaxAt R m) (p : Pocket R I) (g : ¬I ≤ m) :
    1 ≤ I + m := by
  by_contra hn
  exact g (by focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ have _d0 := Weave.backward I (Weave.s_add I m) (Weave.addLeft I m); have _d1 := Weave.m_join (Weave.s_add I m); have _d2 := Weave.ident (Weave.s_add I m); have _d3 := Weave.backward m (Weave.s_add I m) (Weave.addRight I m); (fun h ↦ h_1 (Weave.forward I m h)) (Weave.m_pre I (Weave.s_one F) m (Weave.s_add I m) _d0 (Weave.backward (Weave.s_add I m) m (h.maximal (Classical.byContradiction fun h_2 ↦ (fun h_3 ↦ h_2 (Pocket.mk h_3 (Weave.forward (Weave.s_add I m) R (_d1 (Weave.s_one F) R I m _d2 (Weave.backward I R p.2) (Weave.backward m R h.2.2))))) (Weave.m_swap (Weave.s_add I m) R (Weave.s_add I m) (_d1 R (Weave.s_add I m) I m _d2 (Weave.m_post I R (Weave.s_add I m) I (Weave.m_swap R I I p.1) _d0) (Weave.m_post m R (Weave.s_add I m) m (Weave.m_swap R m m h.2.1) _d3)))) (Weave.forward m (Weave.s_add I m) _d3) hn))))))

lemma MaxAt.field (h : MaxAt R m) (hx : x ∈ R) (g : x ∉ m) :
    ∃ y ∈ R, x*y - 1 ∈ m := by
  have k : 1 ≤ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) * R + m := h.one_add (by focus (rename_i _ri0; exact (let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R; have _d1 := Weave.ident _d0; Pocket.mk (Weave.m_swap _d0 R _d0 (Weave.m_prod' _d0 R _d0 R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R _d1 h.1.2 _d1)) (Weave.forward _d0 R (Weave.m_prod _d0 (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R R _d1 (Weave.memBackward x R hx) h.1.2))))) (by focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R; (fun h ↦ g (Weave.memForward x m h)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one F) m _d0 (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d0 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d0 R (Weave.backward (Weave.s_one F) R h.1.1) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R _d0 (Weave.ident _d0)))) (Classical.byContradiction fun h ↦ h_1 fun h_2 ↦ h (Weave.backward _d0 m h_2))))))
  obtain ⟨a, ha, e⟩ := Span.mem_add_iff.mp (Span.one_le.mp k)
  obtain ⟨y, hy, rfl⟩ := mem_atom_mul.mp ha
  exact ⟨y, hy, by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (Weave.times x y) (Weave.co F); let _d1 := Weave.minus (Weave.co F) (Weave.times x y); (fun h_1 ↦ h (Weave.memForward _d0 m h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.chordSame (Weave.co F) (Weave.times x y) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.chord0 (Weave.co F) (Weave.times x y)) (Weave.chordFlip (Weave.times x y) (Weave.co F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.chord0 (Weave.times x y) (Weave.co F)))))) (Weave.memBackward _d1 m e))))⟩

lemma maxAt_of_field (r : Box R) (p : Pocket R m) (proper : ¬1 ≤ m)
    (h : ∀ ⦃x⦄, x ∈ R → x ∉ m → ∃ y ∈ R, x*y - 1 ∈ m) : MaxAt R m := by
  refine ⟨r, p, proper, fun _ _ _ _ x hx => ?_⟩
  by_contra g
  obtain ⟨_,_,_⟩ := h (by focus (rename_i _ri0 _ri1 _ri2 _ _; exact (Classical.byContradiction fun h ↦ (fun h_1 ↦ h (Weave.memForward x R h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one F) R _ri1 (Weave.memBackward x _ri1 hx) (Weave.backward _ri1 R _ri2.2))))) g
  focus (rename_i _ri0 _ri1 _ri2 _ri3 _ri4 _ri5 _ri6 _ri7; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (Weave.times x _ri5) (Weave.co F); (fun h ↦ _ri4 (Weave.forward (Weave.s_one F) _ri1 h)) (Weave.m_pre (Weave.s_one F) (Weave.s_one F) _ri1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.backward (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) atom_one)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) _ri1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x _ri5)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.triangleY _d0 (Weave.co F) (Weave.times x _ri5) (Weave.minus_eq (Weave.times x _ri5) (Weave.co F))) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x _ri5)) (Weave.s_one F) _ri1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri5)) _ri1 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x _ri5)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri5))) (atom_mul x _ri5)) (Weave.memBackward x _ri1 hx) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri5)) _ri1 _ri1 R (Weave.memBackward _ri5 R _ri6) _ri2.1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) _ri1 m (Weave.memBackward _d0 m _ri7) (Weave.backward m _ri1 _ri3))))))

lemma MaxAt.prime (h : MaxAt R m) : PrimeAt R m := by
  refine ⟨h.box, h.pocket, h.proper, fun x y hx _ _ => ?_⟩
  refine or_iff_not_imp_left.mpr fun g => ?_
  obtain ⟨_,_,_⟩ := h.field hx g
  focus (rename_i _ri0 _ri1 _ri2 _ri3 _ri4 _ri5; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.minus (Weave.times x _ri3) (Weave.co F); let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); (fun h ↦ h_1 (Weave.memForward y m h)) (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) m (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.backward (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) atom_one)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x _ri3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.triangleY _d0 (Weave.co F) (Weave.times x _ri3) (Weave.minus_eq (Weave.times x _ri3) (Weave.co F))) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x _ri3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri3)) m (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x _ri3)) (_d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri3))) (atom_mul x _ri3)) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x y)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x y)) (_d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))) (atom_mul x y)) (Weave.memBackward (Weave.times x y) m _ri2)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri3)) m m R (Weave.memBackward _ri3 R _ri4) h.2.1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) m m (Weave.memBackward _d0 m _ri5) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) m m (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) m m R (Weave.memBackward y R _ri1) h.2.1))))))))

lemma PrimeAt.contract (p : PrimeAt R P) (s : Box S) (le : S ≤ R) : PrimeAt S (S ⊓ P) :=
  ⟨s, by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ have _d0 := Weave.backward (Weave.s_inf S P); have _d1 := _d0 S (Weave.infLeft S P); have _d2 := Weave.m_swap (Weave.s_inf S P); have _d3 := Weave.m_pre (Weave.s_inf S P); (fun h_1 ↦ h (Pocket.mk h_1 (Weave.forward (Weave.s_inf S P) S _d1))) (Weave.m_meet S (Weave.s_inf S P) (Weave.s_inf S P) S P (Weave.ident (Weave.s_inf S P)) (_d2 S S (_d3 S S S _d1 s.2)) (Weave.m_pre S (Weave.s_inf S P) P R (Weave.backward S R le) (_d2 R P (_d3 R P P (_d0 P (Weave.infRight S P)) (Weave.m_swap R P P p.2.1))))))), by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ (fun h ↦ p.3 (Weave.forward (Weave.s_one F) P h)) (Weave.m_pre (Weave.s_one F) (Weave.s_one F) P (Weave.s_inf S P) (Classical.byContradiction fun h_1 ↦ h fun h ↦ h_1 (Weave.backward (Weave.s_one F) (Weave.s_inf S P) h)) (Weave.backward (Weave.s_inf S P) P (Weave.infRight S P))))), fun _ _ => by focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h ↦ have _d0 := Weave.ident (Weave.s_inf S P); have _d1 := Classical.byContradiction fun h_1 ↦ (fun h_2 ↦ h (Weave.imp2 (Weave.s_mem _ri1 S) (Weave.s_mem _ri2 S → Weave.s_mem (Weave.times _ri1 _ri2) (Weave.s_inf S P) → Weave.s_mem _ri1 (Weave.s_inf S P) ∨ Weave.s_mem _ri2 (Weave.s_inf S P)) h_2)) (Weave.imp1 (Weave.s_mem _ri2 S) (Weave.s_mem (Weave.times _ri1 _ri2) (Weave.s_inf S P) → Weave.s_mem _ri1 (Weave.s_inf S P) ∨ Weave.s_mem _ri2 (Weave.s_inf S P)) fun h ↦ h_1 (Weave.memBackward _ri2 S h)); have _d2 := Classical.byContradiction fun h_1 ↦ h (Weave.imp1 (Weave.s_mem _ri1 S) (Weave.s_mem _ri2 S → Weave.s_mem (Weave.times _ri1 _ri2) (Weave.s_inf S P) → Weave.s_mem _ri1 (Weave.s_inf S P) ∨ Weave.s_mem _ri2 (Weave.s_inf S P)) fun h ↦ h_1 (Weave.memBackward _ri1 S h)); have _d3 := Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri2)); (fun h_1 ↦ (fun h_2 ↦ (fun h_3 ↦ (fun h_4 ↦ h (Weave.imp2 (Weave.s_mem _ri1 S) (Weave.s_mem _ri2 S → Weave.s_mem (Weave.times _ri1 _ri2) (Weave.s_inf S P) → Weave.s_mem _ri1 (Weave.s_inf S P) ∨ Weave.s_mem _ri2 (Weave.s_inf S P)) h_4)) (Weave.imp2 (Weave.s_mem _ri2 S) (Weave.s_mem (Weave.times _ri1 _ri2) (Weave.s_inf S P) → Weave.s_mem _ri1 (Weave.s_inf S P) ∨ Weave.s_mem _ri2 (Weave.s_inf S P)) h_3)) (Weave.imp2 (Weave.s_mem (Weave.times _ri1 _ri2) (Weave.s_inf S P)) (Weave.s_mem _ri1 (Weave.s_inf S P) ∨ Weave.s_mem _ri2 (Weave.s_inf S P)) h_2)) (Or.inr (Weave.memForward _ri2 (Weave.s_inf S P) h_1))) (Weave.m_meet (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri2)) (Weave.s_one F) (Weave.s_inf S P) S P _d0 _d1 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri2)) P (Weave.prime_mul R P (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri2)) p (Weave.forward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri1)) R (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri1)) (Weave.s_one F) R S _d2 (Weave.backward S R le))) (Weave.forward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri2)) R (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri2)) (Weave.s_one F) R S _d1 (Weave.backward S R le))) (_d3 P (Weave.s_inf S P) (_d3 (Weave.s_inf S P) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times _ri1 _ri2)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times _ri1 _ri2)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri2))) (atom_mul _ri1 _ri2)) (Classical.byContradiction fun h_1 ↦ (fun h_2 ↦ (fun h_3 ↦ h (Weave.imp2 (Weave.s_mem _ri1 S) (Weave.s_mem _ri2 S → Weave.s_mem (Weave.times _ri1 _ri2) (Weave.s_inf S P) → Weave.s_mem _ri1 (Weave.s_inf S P) ∨ Weave.s_mem _ri2 (Weave.s_inf S P)) h_3)) (Weave.imp2 (Weave.s_mem _ri2 S) (Weave.s_mem (Weave.times _ri1 _ri2) (Weave.s_inf S P) → Weave.s_mem _ri1 (Weave.s_inf S P) ∨ Weave.s_mem _ri2 (Weave.s_inf S P)) h_2)) (Weave.imp1 (Weave.s_mem (Weave.times _ri1 _ri2) (Weave.s_inf S P)) (Weave.s_mem _ri1 (Weave.s_inf S P) ∨ Weave.s_mem _ri2 (Weave.s_inf S P)) fun h ↦ h_1 (Weave.memBackward (Weave.times _ri1 _ri2) (Weave.s_inf S P) h)))) (Weave.backward (Weave.s_inf S P) P (Weave.infRight S P))) fun h_1 ↦ (fun h_2 ↦ (fun h_3 ↦ (fun h_4 ↦ (fun h_5 ↦ (fun h_6 ↦ h (Weave.imp2 (Weave.s_mem _ri1 S) (Weave.s_mem _ri2 S → Weave.s_mem (Weave.times _ri1 _ri2) (Weave.s_inf S P) → Weave.s_mem _ri1 (Weave.s_inf S P) ∨ Weave.s_mem _ri2 (Weave.s_inf S P)) h_6)) (Weave.imp2 (Weave.s_mem _ri2 S) (Weave.s_mem (Weave.times _ri1 _ri2) (Weave.s_inf S P) → Weave.s_mem _ri1 (Weave.s_inf S P) ∨ Weave.s_mem _ri2 (Weave.s_inf S P)) h_5)) (Weave.imp2 (Weave.s_mem (Weave.times _ri1 _ri2) (Weave.s_inf S P)) (Weave.s_mem _ri1 (Weave.s_inf S P) ∨ Weave.s_mem _ri2 (Weave.s_inf S P)) h_4)) (Or.inl (Weave.memForward _ri1 (Weave.s_inf S P) h_3))) (Weave.m_meet (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri1)) (Weave.s_one F) (Weave.s_inf S P) S P _d0 _d2 h_2)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri1)) P h_1))))))⟩

lemma Box.maxAt (r : Box R) (p : Pocket R I) (g : ¬1 ≤ I) :
    ∃ m, MaxAt R m ∧ I ≤ m := by
  let s := {J | Pocket R J ∧ ¬1 ≤ J}
  have base : I ∈ s := ⟨p, g⟩
  refine (zorn_le_nonempty₀ s ?_ I base).imp ?_
  swap
  · exact fun m ⟨le,h,max⟩ => ⟨⟨r, h.1, h.2, fun _ q l b => max ⟨q,b⟩ l⟩, le⟩
  intro c sub chain y hy
  have : Nonempty c := ⟨⟨y,hy⟩⟩
  let A := fun i : c => i.val
  refine ⟨⨆ i, A i, ⟨⟨Over.iSup fun i => (sub i.prop).1.over,
    iSup_le fun i => (sub i.prop).1.le⟩, ?_⟩, fun z hz => le_iSup A ⟨z,hz⟩⟩
  have d : Directed (· ≤ ·) A := chain.directedOn.directed_val
  intro leak
  obtain ⟨i, hi⟩ := (Span.directed_mem_iSup d).mp (Span.one_le.mp leak)
  exact (sub i.prop).2 (Span.one_le.mpr hi)

end Pocket

end OAI.NumberTheory.RankCircuits.XL.Silk
end
end
end


