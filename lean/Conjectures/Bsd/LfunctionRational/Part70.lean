import Conjectures.Bsd.LfunctionRational.Part21
import Conjectures.Bsd.LfunctionRational.Part31
import Conjectures.Bsd.LfunctionRational.Part69

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Torus -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K M N I J P Q m : Span F} {x y z t : F} {n : ℕ}

open Polynomial


structure Fresh (K : Span F) (t : F) : Prop where
  ne : t ≠ 0
  free (p : F[X]) : (∀ i, p.coeff i ∈ K) → p.eval t = 0 → p = 0

lemma Fresh.sub (f : Fresh K t) (le : R ≤ K) : Fresh R t :=
  ⟨f.ne,fun p hp => f.free p (fun i => le (hp i))⟩

def torus (R : Span F) (t : F) : Span F :=
  adj (adj R t) t⁻¹

lemma box_torus (r : Box R) (t : F) : Box (torus R t) :=
  (r.box_adj t).box_adj t⁻¹

lemma adj_le_torus (M : Span F) (t : F) : adj M t ≤ torus M t := le_adj _ _

lemma le_torus (M : Span F) (t : F) : M ≤ torus M t :=
  (le_adj _ _).trans (adj_le_torus _ _)

lemma mem_torus (nt : t ≠ 0) :
    x ∈ torus M t ↔ ∃ k : ℕ, t ^ k * x ∈ adj M t :=
  mem_adj_inv nt (shift_adj M t)

lemma Box.torus_le (r : Box R) (s : Box S) :
    torus R t ≤ S ↔ R ≤ S ∧ t ∈ S ∧ t⁻¹ ∈ S := by
  rw [torus,(r.box_adj t).adj_le s,r.adj_le s,and_assoc]

lemma unit_torus (r : Box R) (nt : t ≠ 0) : UnitAt (torus R t) t :=
  let h := ((r.torus_le (box_torus r t)).mp le_rfl).2
  ⟨nt,h.1,h.2⟩

lemma torus_mul (r : Box R) (o : Over R M) (t : F) :
    torus R t * M = torus M t := by
  unfold torus adj
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul R (hull (Set.range fun n ↦ t ^ n)); let _d1 := Weave.s_mul _d0 (hull (Set.range fun n ↦ t⁻¹ ^ n)); let _d2 := Weave.s_mul _d1 M; let _d3 := Weave.s_mul M (hull (Set.range fun n ↦ t ^ n)); let _d4 := Weave.s_mul _d3 (hull (Set.range fun n ↦ t⁻¹ ^ n)); let _d5 := Weave.s_mul M (hull (Set.range fun n ↦ t⁻¹ ^ n)); have _d6 := Weave.ident _d4; have _d7 := Weave.ident _d3; have _d8 := Weave.ident _d0; have _d9 := Weave.ident _d1; have _d10 := Weave.m_swap _d1 M; have _d11 := Weave.ident _d2; (fun h_1 ↦ h (Weave.eqSpan _d2 _d4 (Weave.forward _d2 _d4 h_1) (Weave.forward _d4 _d2 (Weave.m_prod _d4 (Weave.s_one F) _d2 (hull (Set.range fun n ↦ t ^ n)) _d5 _d0 (Weave.rotateProd _d4 _d3 (hull (Set.range fun n ↦ t⁻¹ ^ n)) (hull (Set.range fun n ↦ t ^ n)) M _d6 (Weave.flipProd _d3 M (hull (Set.range fun n ↦ t ^ n)) _d7)) (Weave.m_swap (Weave.s_one F) (hull (Set.range fun n ↦ t ^ n)) _d0 (Weave.m_pre (Weave.s_one F) (hull (Set.range fun n ↦ t ^ n)) _d0 R (Weave.backward (Weave.s_one F) R r.1) _d8)) (Weave.m_prod' _d5 _d0 _d2 (hull (Set.range fun n ↦ t⁻¹ ^ n)) M _d1 (Weave.ident _d5) (Weave.m_swap _d0 (hull (Set.range fun n ↦ t⁻¹ ^ n)) _d1 _d9) (_d10 _d2 _d11)))))) (Weave.m_prod _d2 (Weave.s_one F) _d4 _d1 M _d1 _d11 (Weave.m_refl _d1) (_d10 _d4 (Weave.m_prod _d1 M _d4 _d0 (hull (Set.range fun n ↦ t⁻¹ ^ n)) _d3 _d9 (Weave.m_prod _d0 M _d3 R (hull (Set.range fun n ↦ t ^ n)) M _d8 o (Weave.m_swap M (hull (Set.range fun n ↦ t ^ n)) _d3 _d7)) (Weave.m_swap _d3 (hull (Set.range fun n ↦ t⁻¹ ^ n)) _d4 _d6))))))

lemma Over.torus (h : Over R M) (t : F) : Over (torus R t) (torus M t) :=
  (h.adj t).adj t⁻¹

namespace Fresh
variable (f : Fresh K t) {p q : F[X]}
include f

lemma inj (hp : ∀ i, p.coeff i ∈ K) (hq : ∀ i, q.coeff i ∈ K)
    (e : p.eval t = q.eval t) : p = q :=
  sub_eq_zero.mp (f.free _
    (fun i => by rw [coeff_sub]; exact sub_mem (hp i) (hq i))
    (by rw [eval_sub,e,sub_self]))

lemma eval_adj (hp : ∀ i, p.coeff i ∈ K) (le : M ≤ K)
    (h : p.eval t ∈ adj M t) (i : ℕ) : p.coeff i ∈ M := by
  obtain ⟨q,hq,e⟩ := mem_adj.mp h
  rw [f.inj hp (fun i => le (hq i)) e.symm]
  exact hq i

lemma eval_torus (hp : ∀ i, p.coeff i ∈ K) (le : M ≤ K)
    (h : p.eval t ∈ torus M t) (i : ℕ) : p.coeff i ∈ M := by
  obtain ⟨k,g⟩ := (mem_torus f.ne).mp h
  rw [← coeff_X_pow_mul p k i]
  refine f.eval_adj ?_ le ?_ _
  · intro n
    rw [coeff_X_pow_mul']
    split
    · exact hp _
    · exact zero_mem _
  · rwa [eval_mul,eval_pow,eval_X]

lemma flat (k : Box K) (r : Box R) (le : R ≤ K) (one : 1 ≤ M) (w : M ≤ K) :
    torus R t / M = torus R t * (R / M) := by
  have b := box_torus r t
  have l := le_torus R t
  have u := unit_torus r f.ne
  refine le_antisymm (fun x hx => ?_) (by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (torus R t) (Weave.s_div R M); let _d1 := Weave.s_div (torus R t) M; have _d2 := Weave.ident _d1; (fun h_1 ↦ h (Weave.forward _d0 _d1 h_1)) (Weave.m_prod' _d0 (Weave.s_one F) _d1 (Weave.s_div R M) (torus R t) _d1 (Weave.ident _d0) (Weave.m_swap (Weave.s_one F) (Weave.s_div R M) _d1 (Weave.m_div (Weave.s_one F) (Weave.s_div R M) _d1 M (torus R t) R _d2 (Weave.m_swap R (Weave.s_one F) (torus R t) (Weave.backward R (torus R t) l)) (Weave.m_swap (Weave.s_div R M) M R (Weave.divMul R M)))) (Weave.m_div (torus R t) _d1 _d1 M (torus R t) (torus R t) _d2 b.2 (Weave.m_swap _d1 M (torus R t) (Weave.divMul (torus R t) M)))))))
  rw [torus_mul r (by focus (rename_i _ri0; exact (Weave.m_div R (Weave.s_div R M) (Weave.s_div R M) M R R (Weave.ident (Weave.s_div R M)) r.2 (Weave.m_swap (Weave.s_div R M) M R (Weave.divMul R M))))), mem_torus f.ne]
  obtain ⟨d,g⟩ := (mem_torus f.ne).mp (by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_div (torus R t) M; (fun h_1 ↦ h (Weave.memForward x (torus R t) h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one F) (torus R t) _d0 (Weave.memBackward x _d0 hx) (Weave.m_swap (Weave.s_one F) _d0 (torus R t) (Weave.m_pre (Weave.s_one F) _d0 (torus R t) M (Weave.backward (Weave.s_one F) M one) (Weave.m_swap _d0 M (torus R t) (Weave.divMul (torus R t) M))))))) : x ∈ torus R t)
  obtain ⟨q,hq,e⟩ := mem_adj.mp g
  refine ⟨d,mem_adj.mpr ⟨q,?_,e⟩⟩
  intro i
  refine Span.mem_div.mpr (fun y hy => ?_)
  rw [← coeff_mul_C]
  refine f.eval_torus ?_ le ?_ _
  · intro j
    rw [coeff_mul_C]
    focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.times (DFunLike.coe q.coeff j) y; have _d1 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); (fun h_1 ↦ h (Weave.memForward _d0 K h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) K (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe q.coeff j)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) R (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe q.coeff j)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))) (atom_mul (DFunLike.coe q.coeff j) y)) (Weave.memBackward (DFunLike.coe q.coeff j) R (hq j)) (_d1 R K K (_d1 (Weave.s_one F) K M (Weave.memBackward y M hy) (Weave.backward M K w)) (Weave.m_swap R K K (Weave.m_pre R K K K (Weave.backward R K le) k.2))))))
  · rw [eval_mul,e,eval_C]
    focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.times (Weave.pow t d) x; let _d1 := Weave.times _d0 y; let _d2 := Weave.s_div (torus R t) M; let _d3 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) d; have _d4 := Weave.divMul (torus R t) M; (fun h_1 ↦ h (Weave.memForward _d1 (torus R t) h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) (torus R t) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) _d2 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))) (atom_mul _d0 y)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d3 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x))) (atom_mul (Weave.pow t d) x)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) _d3 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) _d3 (atom_pow t d))) (Weave.m_swap _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d2 (Weave.m_div _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d2 M (torus R t) (torus R t) (Weave.ident _d2) (Weave.m_diag _d3 (torus R t) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) d) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (torus R t) (torus R t) (torus R t) (Weave.memBackward t (torus R t) u.2) b.2)) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) M (torus R t) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) M (torus R t) _d2 (Weave.memBackward x _d2 hx) _d4))))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) _d2 (torus R t) M (Weave.memBackward y M hy) (Weave.m_swap _d2 M (torus R t) _d4)))))

private lemma test (r : Box R) (le : R ≤ K)
    (p : Pocket R I) (hz : z ∈ R)
    (n : ℕ) (hx : x ∈ adj R t)
    (e : t ^ n - (t-z) * x ∈ torus R t * I) :
    z ^ n ∈ I := by
  rw [torus_mul r p.over] at e
  obtain ⟨q,hq,rfl⟩ := mem_adj.mp hx
  have w : (X ^ n - (X - C z) * q).eval z ∈ adj I z := by
    refine eval_mem_adj (f.eval_torus ?_ (p.le.trans le) ?_) _
    · intro i
      rw [sub_mul,coeff_sub,coeff_X_pow,coeff_sub,coeff_C_mul,←pow_one (X : F[X]),coeff_X_pow_mul']
      split_ifs <;> (first | focus (rename_i _ri0 _ _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.times z (DFunLike.coe q.coeff i); let _d1 := Weave.minus (DFunLike.coe q.coeff (i - OfNat.ofNat 1)) _d0; let _d2 := Weave.minus (Weave.co F) _d1; (fun h_1 ↦ h (Weave.memForward _d2 K h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one F) K R (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.triangleX _d2 _d1 (Weave.co F) (Weave.minus_eq (Weave.co F) _d1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) R (Weave.s_one F) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) atom_one)) (Weave.backward (Weave.s_one F) R r.1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe q.coeff (i - OfNat.ofNat 1))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.triangleX _d1 _d0 (DFunLike.coe q.coeff (i - OfNat.ofNat 1)) (Weave.minus_eq (DFunLike.coe q.coeff (i - OfNat.ofNat 1)) _d0)) (Weave.memBackward (DFunLike.coe q.coeff (i - OfNat.ofNat 1)) R (hq (i - OfNat.ofNat 1))) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe q.coeff i)) R (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe q.coeff i))) (atom_mul z (DFunLike.coe q.coeff i))) (Weave.memBackward z R hz) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe q.coeff i)) R R R (Weave.memBackward (DFunLike.coe q.coeff i) R (hq i)) r.2)))) (Weave.backward R K le)))) | focus (rename_i _ri0 _ _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.times z (DFunLike.coe q.coeff i); let _d1 := Weave.minus (Weave.cz F) _d0; let _d2 := Weave.minus (Weave.co F) _d1; (fun h_1 ↦ h (Weave.memForward _d2 K h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one F) K R (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.triangleX _d2 _d1 (Weave.co F) (Weave.minus_eq (Weave.co F) _d1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) R (Weave.s_one F) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) atom_one)) (Weave.backward (Weave.s_one F) R r.1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz F)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.triangleX _d1 _d0 (Weave.cz F) (Weave.minus_eq (Weave.cz F) _d0)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz F)) (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_zero F) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz F)) (Weave.s_zero F) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz F)) (Weave.s_zero F) atom_zero)) (Weave.m_zero (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)))) (Weave.m_refl (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)))) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe q.coeff i)) R (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe q.coeff i))) (atom_mul z (DFunLike.coe q.coeff i))) (Weave.memBackward z R hz) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe q.coeff i)) R R R (Weave.memBackward (DFunLike.coe q.coeff i) R (hq i)) r.2)))) (Weave.backward R K le)))) | focus (rename_i _ri0 _ _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.times z (DFunLike.coe q.coeff i); let _d1 := Weave.minus (DFunLike.coe q.coeff (i - OfNat.ofNat 1)) _d0; let _d2 := Weave.minus (Weave.cz F) _d1; have _d3 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one F); (fun h_1 ↦ h (Weave.memForward _d2 K h_1)) (_d3 K R (_d3 R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz F)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.triangleX _d2 _d1 (Weave.cz F) (Weave.minus_eq (Weave.cz F) _d1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz F)) (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_zero F) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz F)) (Weave.s_zero F) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz F)) (Weave.s_zero F) atom_zero)) (Weave.m_zero (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)))) (Weave.m_refl (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)))) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe q.coeff (i - OfNat.ofNat 1))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.triangleX _d1 _d0 (DFunLike.coe q.coeff (i - OfNat.ofNat 1)) (Weave.minus_eq (DFunLike.coe q.coeff (i - OfNat.ofNat 1)) _d0)) (Weave.memBackward (DFunLike.coe q.coeff (i - OfNat.ofNat 1)) R (hq (i - OfNat.ofNat 1))) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe q.coeff i)) R (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe q.coeff i))) (atom_mul z (DFunLike.coe q.coeff i))) (Weave.memBackward z R hz) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe q.coeff i)) R R R (Weave.memBackward (DFunLike.coe q.coeff i) R (hq i)) r.2)))) (Weave.backward R K le)))) | focus (rename_i _ri0 _ _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.times z (DFunLike.coe q.coeff i); let _d1 := Weave.minus (Weave.cz F) _d0; let _d2 := Weave.minus (Weave.cz F) _d1; have _d3 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one F); (fun h_1 ↦ h (Weave.memForward _d2 K h_1)) (_d3 K R (_d3 R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.chordSame (Weave.cz F) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.chord0 (Weave.cz F) _d1) (Weave.chord1 (Weave.cz F) _d0)))) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe q.coeff i)) R (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe q.coeff i))) (atom_mul z (DFunLike.coe q.coeff i))) (Weave.memBackward z R hz) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe q.coeff i)) R R R (Weave.memBackward (DFunLike.coe q.coeff i) R (hq i)) r.2))) (Weave.backward R K le)))))
    · simpa
  rw [adj_eq_of_shift (by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) I; (fun h_1 ↦ h (Weave.forward _d0 I h_1)) (Weave.m_prod _d0 (Weave.s_one F) I (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) I R (Weave.ident _d0) (Weave.memBackward z R hz) (Weave.m_swap R I I p.1)))))] at w
  simpa using w

lemma proper_origin (r : Box R) (le : R ≤ K)
    (p : Pocket R I) (proper : ¬1 ≤ I) :
    ¬1 ≤ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) * adj R t + torus R t * I := by
  intro bad
  obtain ⟨_,h,e⟩ := Span.mem_add_iff.mp (Span.one_le.mp bad)
  obtain ⟨x,hx,rfl⟩ := mem_atom_mul.mp h
  apply proper
  rw [Span.one_le]
  simpa using f.test r le p (zero_mem _) 0 hx (by simpa)

lemma proper_diag (r : Box R) (le : R ≤ K)
    (p : Pocket R I) (hz : z ∈ R) (sep : ∀ n : ℕ, z ^ n ∉ I) :
    ¬1 ≤ torus R t * ((OAI.NumberTheory.RankCircuits.XL.Silk.atom (t-z)) + I) := by
  rw [mul_add,mul_comm _ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_))]
  intro bad
  obtain ⟨_,h,e⟩ := Span.mem_add_iff.mp (Span.one_le.mp bad)
  obtain ⟨x,hx,rfl⟩ := mem_atom_mul.mp h
  obtain ⟨n,g⟩ := (mem_torus f.ne).mp hx
  apply sep n
  apply f.test r le p hz n g
  rw [mul_left_comm, ←mul_one_sub]
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (Weave.co F) (Weave.times (Weave.minus t z) x); let _d1 := Weave.times (Weave.pow t n) _d0; let _d2 := Weave.s_mul (torus R t) I; let _d3 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) n; have _d4 := box_torus r t; have _d5 := Weave.ident _d2; (fun h_1 ↦ h (Weave.memForward _d1 _d2 h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t n)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (torus R t) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t n)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0))) (atom_mul (Weave.pow t n) _d0)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t n)) (Weave.s_one F) (torus R t) _d3 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t n)) _d3 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t n)) _d3 (atom_pow t n))) (Weave.m_swap (Weave.s_one F) _d3 (torus R t) (Weave.m_pre (Weave.s_one F) _d3 (torus R t) (torus R t) (Weave.backward (Weave.s_one F) (torus R t) _d4.1) (Weave.m_swap _d3 (torus R t) (torus R t) (Weave.m_diag _d3 (torus R t) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) n) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (torus R t) (torus R t) (torus R t) (Weave.memBackward t (torus R t) (unit_torus r f.ne).2) _d4.2)))))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (torus R t) _d2 _d2 (Weave.memBackward _d0 _d2 e) (Weave.m_prod _d2 (torus R t) _d2 (torus R t) I (torus R t) _d5 _d4.2 (Weave.m_swap (torus R t) I _d2 _d5))))))

end Fresh

end OAI.NumberTheory.RankCircuits.XL.Silk
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Problem -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K M N I J P Q m : Span F} {x y z a b t ξ η θ : F} {n : ℕ}
variable {σ : F ≃+* F} {d r : ℕ} {w : Twist}

structure Surface (R m : Span F) : Prop where
  point : Local R m
  noeth : Noeth R R
  broad : ∀ x ∈ m, ∃ P, PrimeAt R P ∧ x ∈ P ∧ ¬m ≤ P

def ReesGoal (F : Type*) [Field F] : Prop :=
  ∀ {R m} {x y z t : F} {d r σ ξ η θ} {n : ℕ} {w},
    Surface R m → Petal R m x y z d r → Spin R m x y z d σ ξ η →
    Spoke R m r θ →
    Fresh (frac R) t → σ t = ξ*t →
    0 < n → UnitAt R (n:F) →
    ((η = 1 ∧ w = Twist.scalar n) ∨ (η = θ ∧ w = Twist.norm r)) →
    Unlaces R m σ n w

lemma Spin.maps (g : Spin R m x y z d σ ξ η) (le : m ≤ R) (ha : a ∈ R) :
    σ a ∈ R := by
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (DFunLike.coe σ a) a; (fun h_1 ↦ h (Weave.memForward (DFunLike.coe σ a) R h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe σ a)) (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (Weave.triangleZ _d0 a (DFunLike.coe σ a) (Weave.minus_eq (DFunLike.coe σ a) a)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) R m (Weave.memBackward _d0 m (g.inertia a ha)) (Weave.backward m R le)) (Weave.memBackward a R ha))))

variable {H : Type*} [Field H] (φ : F →+* H) {τ : H ≃+* H}

lemma Surface.map (s : Surface R m) : Surface (air φ R) (air φ m) where
  point := s.point.air_local φ
  noeth := s.point.box.air_noeth φ s.noeth
  broad _ hx := by
    obtain ⟨x,h,rfl⟩ := (mem_air φ).mp hx
    obtain ⟨P,p,hp,g⟩ := s.broad x h
    exact ⟨_,p.air_prime φ,(air_mem φ).mpr hp,mt (air_le φ).mp g⟩

lemma air_knot :
    air φ (knot R x y z d) = knot (air φ R) (φ x) (φ y) (φ z) d := by
  simp [knot,air_atom]

lemma Petal.map (p : Petal R m x y z d r) :
    Petal (air φ R) (air φ m) (φ x) (φ y) (φ z) d r where
  dp := p.dp
  big := p.big
  tame := by rw [← map_natCast φ,air_mem]; exact p.tame
  ne := by rw [←map_zero (air φ),Ne,air_eq]; exact p.ne
  gen := by rw [p.gen]; simp [air_atom]
  relation := by
    obtain ⟨a,b,ua,ub,h⟩ := p.relation
    exact ⟨_,_,ua.air_unit φ,ub.air_unit φ,
      by simpa [air_knot] using (air_mem φ).mpr h⟩
  split _ hx k hk := by
    obtain ⟨a,ha,rfl⟩ := (mem_air φ).mp hx
    obtain ⟨b,hb,e⟩ := p.split a ha k hk
    exact ⟨_,(air_mem φ).mpr hb,by simpa using (air_mem φ).mpr e⟩

lemma Spoke.map (s : Spoke R m r θ) : Spoke (air φ R) (air φ m) r (φ θ) where
  unit := s.unit.air_unit φ
  pow := by simpa using (air_mem φ).mpr s.pow
  lower i h k := by simpa using mt (air_mem φ).mp (s.lower i h k)

lemma Spin.map (eqv : ∀ x, φ (σ x) = τ (φ x)) (g : Spin R m x y z d σ ξ η) :
    Spin (air φ R) (air φ m) (φ x) (φ y) (φ z) d τ (φ ξ) (φ η) where
  unit := g.unit.air_unit φ
  inertia _ hx := by
    obtain ⟨a,ha,rfl⟩ := (mem_air φ).mp hx
    simpa [eqv] using (air_mem φ).mpr (g.inertia a ha)
  onX := by simpa [eqv,air_knot] using (air_mem φ).mpr g.onX
  onY := by simpa [eqv,air_knot] using (air_mem φ).mpr g.onY
  onZ := by simpa [eqv] using (air_mem φ).mpr g.onZ

end OAI.NumberTheory.RankCircuits.XL.Silk
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Rees -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

universe u
variable {F : Type u} [Field F]
variable {R m E P I S M : Span F} {X Y Z t a b c : F} {d r n : ℕ}




structure Rees (R m E : Span F) (X Y Z t : F) (d r : ℕ) : Prop where
  surface : Surface R m
  petal : Petal R m (t ^ d * X) (t ^ d * Y) (t * Z) d r
  fresh : Fresh (frac R) t
  eqn : E = adj (adj (adj (adj R t) X) Y) Z


def tied (R m : Span F) (X Y Z : F) (d r : ℕ) : Prop :=
  ∃ a b, UnitAt R a ∧ UnitAt R b ∧
    Y ^ r - a * X ^ r - b * Z ^ (d * r) ∈ m * knot R X Y Z d ^ r

namespace Rees
variable (h : Rees R m E X Y Z t d r)
include h

lemma point : Local R m := h.surface.point
lemma base : Box R := h.point.box

lemma box : Box E := h.eqn ▸ (((h.base.box_adj _).box_adj _).box_adj _).box_adj _

lemma gen_iff (s : Box S) : E ≤ S ↔
    R ≤ S ∧ t ∈ S ∧ X ∈ S ∧ Y ∈ S ∧ Z ∈ S := by
  have b₁ := h.base.box_adj t
  have b₂ := b₁.box_adj X
  have b₃ := b₂.box_adj Y
  simp only [h.eqn,b₃.adj_le s,b₂.adj_le s,b₁.adj_le s,h.base.adj_le s,and_assoc]

lemma gen : R ≤ E ∧ t ∈ E ∧ X ∈ E ∧ Y ∈ E ∧ Z ∈ E :=
  (h.gen_iff h.box).mp le_rfl

lemma le : R ≤ E := h.gen.1
lemma t_mem : t ∈ E := h.gen.2.1
lemma X_mem : X ∈ E := h.gen.2.2.1
lemma Y_mem : Y ∈ E := h.gen.2.2.2.1
lemma Z_mem : Z ∈ E := h.gen.2.2.2.2
lemma ne : t ≠ 0 := h.fresh.ne

lemma noeth : Noeth E E := by
  rw [h.eqn]
  have b₁ := h.base.box_adj t
  have b₂ := b₁.box_adj X
  exact (b₂.box_adj Y).noeth_adj (b₂.noeth_adj (b₁.noeth_adj
    (h.base.noeth_adj h.surface.noeth _) _) _) _

lemma vars : ((t ^ d * X)) ∈ m ∧ ((t ^ d * Y)) ∈ m ∧ ((t * Z)) ∈ m := by
  focus (rename_i _ri0; exact (let _d0 := Weave.times (Weave.pow t d); let _d1 := _d0 X; let _d2 := _d0 Y; have _d3 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F); let _d4 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)); let _d5 := Weave.s_add _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t Z)); let _d6 := Weave.s_mul R _d5; have _d7 := Weave.backward _d4 _d5 (Weave.addLeft _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t Z))); have _d8 := Weave.m_swap (Weave.s_one F) _d5 _d6 (Weave.m_pre (Weave.s_one F) _d5 _d6 R (Weave.backward (Weave.s_one F) R (base h).1) (Weave.ident _d6)); have _d9 := Weave.backward _d6 m (Weave.eqR m _d6 h.petal.gen); have _d10 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one F); have _d11 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t Z)) (Weave.s_one F); And.intro (Weave.memForward _d1 m (_d3 m _d6 (_d3 _d6 _d5 (_d3 _d5 _d4 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) _d4 (Weave.addLeft (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)))) _d7) _d8) _d9)) (And.intro (Weave.memForward _d2 m (_d10 m _d6 (_d10 _d6 _d5 (_d10 _d5 _d4 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) _d4 (Weave.addRight (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)))) _d7) _d8) _d9)) (Weave.memForward (Weave.times t Z) m (_d11 m _d6 (_d11 _d6 _d5 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t Z)) _d5 (Weave.addRight _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t Z)))) _d8) _d9)))))

lemma center : m ≤ E * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) := by
  focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul E (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)); let _d1 := Weave.times (Weave.pow t d); let _d2 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1 X)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1 Y)); let _d3 := Weave.s_add _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t Z)); let _d4 := Weave.s_mul R _d3; have _d5 := h.petal; let _d6 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)); have _d7 := atom_mul (Weave.pow t d); have _d8 := gen h; have _d9 := Weave.m_swap R E E (Weave.m_pre R E E E (Weave.backward R E _d8.1) (box h).2); have _d10 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)); let _d11 := Weave.ghost (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) d; let _d12 := Weave.s_mul _d11 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)); let _d13 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) d; have _d14 := Weave.ident _d0; have _d15 := Weave.m_swap E (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) _d0 _d14; have _d16 := _d10 E _d0 _d12 (_d10 (Weave.s_one F) _d12 _d13 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) _d13 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) _d13 (atom_pow t d))) (Weave.backward _d13 _d12 (Weave.splitLE (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) d _d5.dp))) (Weave.m_prod _d12 E _d0 _d11 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) E (Weave.ident _d12) (Weave.m_diag _d11 E (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (Weave.ghostDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) d) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) E E E (Weave.memBackward t E _d8.2.1) (box h).2)) _d15); (fun h ↦ h_1 (Weave.forward m _d0 h)) (Weave.m_pre m (Weave.s_one F) _d0 _d4 (Weave.backward m _d4 (Weave.eqL m _d4 _d5.gen)) (Weave.m_prod _d4 (Weave.s_one F) _d0 R _d3 R (Weave.ident _d4) (Weave.m_refl R) (Weave.m_join _d3 R _d0 _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t Z)) (Weave.ident _d3) (Weave.m_join _d2 R _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1 X)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1 Y)) (Weave.ident _d2) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1 X)) R _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (X)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) E (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1 X)) (_d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (X))) (_d7 X)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (X)) R E E (Weave.memBackward X E _d8.2.2.1) _d9) _d16) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1 Y)) R _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) E (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1 Y)) (_d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Y))) (_d7 Y)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Y)) R E E (Weave.memBackward Y E _d8.2.2.2.1) _d9) _d16)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t Z)) R _d0 _d0 (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t Z)) (Weave.s_one F) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Z)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) E (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t Z)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Z))) (atom_mul t Z)) (Weave.memBackward Z E _d8.2.2.2.2) _d15) (Weave.m_prod _d0 R _d0 E (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) E _d14 _d9 _d15)))))))

lemma pocket : Pocket E (E * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t))) := by focus (rename_i _ri0; exact (let _d0 := Weave.s_mul E (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)); have _d1 := Weave.ident _d0; Pocket.mk (Weave.m_swap _d0 E _d0 (Weave.m_prod _d0 E _d0 E (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) E _d1 (box h).2 (Weave.m_swap E (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) _d0 _d1))) (Weave.forward _d0 E (Weave.m_prod' _d0 (Weave.s_one F) E (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) E E _d1 (Weave.memBackward t E (t_mem h)) (box h).2))))

lemma knot_le : knot R X Y Z d ≤ E := by
  unfold knot
  focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (X)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Y)); let _d1 := Weave.s_add _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow Z d)); let _d2 := Weave.s_mul R _d1; have _d3 := gen h; let _d4 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Z)) d; (fun h ↦ h_1 (Weave.forward _d2 E h)) (Weave.m_prod _d2 (Weave.s_one F) E R _d1 E (Weave.ident _d2) (Weave.backward R E _d3.1) (Weave.m_join _d1 E E _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow Z d)) (Weave.ident _d1) (Weave.m_pre _d0 E E E (Weave.m_join _d0 (Weave.s_one F) E (OAI.NumberTheory.RankCircuits.XL.Silk.atom (X)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Y)) (Weave.ident _d0) (Weave.memBackward X E _d3.2.2.1) (Weave.memBackward Y E _d3.2.2.2.1)) (box h).2) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow Z d)) E E _d4 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow Z d)) _d4 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow Z d)) _d4 (atom_pow Z d))) (Weave.m_diag _d4 E (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Z)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Z)) d) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Z)) E E E (Weave.memBackward Z E _d3.2.2.2.2) (box h).2)))))))

omit h in
lemma knot_scale :
    knot R ((t ^ d * X)) ((t ^ d * Y)) ((t * Z)) d = (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t ^ d)) * knot R X Y Z d := by
  rw [knot,knot,mul_pow]
  focus (rename_i _ri0; exact (let _d0 := Weave.times (Weave.pow t d); let _d1 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 X)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 Y)); let _d2 := Weave.s_add _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 (Weave.pow Z d))); let _d3 := Weave.s_mul R _d2; let _d4 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)); let _d5 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (X)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Y)); let _d6 := Weave.s_add _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow Z d)); let _d7 := Weave.s_mul R _d6; let _d8 := _d4 _d7; have _d9 := Weave.ident _d3; let _d10 := _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (X)); have _d11 := atom_mul (Weave.pow t d); have _d12 := _d11 X; have _d13 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (X)); have _d14 := Weave.backward _d5 _d6 (Weave.addLeft _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow Z d))); have _d15 := Weave.ident _d7; have _d16 := Weave.m_swap R _d6 _d7 _d15; have _d17 := Weave.ident _d8; let _d18 := _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Y)); have _d19 := _d11 Y; have _d20 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Y)); let _d21 := _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow Z d)); have _d22 := _d11 (Weave.pow Z d); have _d23 := Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)); Weave.eqSpan _d3 _d8 (Weave.forward _d3 _d8 (Weave.m_prod _d3 (Weave.s_one F) _d8 R _d2 R _d9 (Weave.m_refl R) (Weave.m_join _d2 R _d8 _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 (Weave.pow Z d))) (Weave.ident _d2) (Weave.m_join _d1 R _d8 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 X)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 Y)) (Weave.ident _d1) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 X)) R _d8 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (X)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) _d7 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 X)) _d10 _d12) (_d13 R _d7 _d6 (_d13 (Weave.s_one F) _d6 _d5 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (X)) _d5 (Weave.addLeft (OAI.NumberTheory.RankCircuits.XL.Silk.atom (X)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Y)))) _d14) _d16) _d17) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 Y)) R _d8 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) _d7 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 Y)) _d18 _d19) (_d20 R _d7 _d6 (_d20 (Weave.s_one F) _d6 _d5 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Y)) _d5 (Weave.addRight (OAI.NumberTheory.RankCircuits.XL.Silk.atom (X)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Y)))) _d14) _d16) _d17)) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 (Weave.pow Z d))) R _d8 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow Z d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) _d7 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 (Weave.pow Z d))) _d21 _d22) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow Z d)) R _d7 _d6 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow Z d)) _d6 (Weave.addRight _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow Z d)))) _d16) _d17)))) (Weave.forward _d8 _d3 (Weave.m_prod _d8 (Weave.s_one F) _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) _d7 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) _d17 (Weave.m_refl (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d))) (Weave.m_prod' _d7 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) _d3 _d6 R _d2 _d15 (Weave.m_join _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) _d2 _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow Z d)) (Weave.ident _d6) (Weave.m_post _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) _d2 _d1 (Weave.m_join _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (X)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Y)) (Weave.ident _d5) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (X)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 X)) (_d23 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (X)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 X)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 X)) _d10 _d12)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 X)) _d1 (Weave.addLeft (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 X)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 Y))))) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 Y)) (_d23 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 Y)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 Y)) _d18 _d19)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 Y)) _d1 (Weave.addRight (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 X)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 Y)))))) (Weave.backward _d1 _d2 (Weave.addLeft _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 (Weave.pow Z d)))))) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow Z d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 (Weave.pow Z d))) (_d23 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow Z d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 (Weave.pow Z d))) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 (Weave.pow Z d))) _d21 _d22)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 (Weave.pow Z d))) _d2 (Weave.addRight _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0 (Weave.pow Z d))))))) _d9)))))

lemma tied : Silk.tied R m X Y Z d r := by
  obtain ⟨a,b,ua,ub,q⟩ := h.petal.relation
  rw [knot_scale,mul_pow (atom _),←atom_pow] at q
  rw [mul_pow _ Y,mul_pow _ X,mul_pow _ Z, pow_mul t,
    mul_left_comm a,mul_left_comm b,←mul_sub,←mul_sub] at q
  exact ⟨a,b,ua,ub,by focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.minus (Weave.minus (Weave.pow Y r) (Weave.times a (Weave.pow X r))) (Weave.times b (Weave.pow Z (d * r))); let _d1 := Weave.s_pow (knot R X Y Z d) r; let _d2 := Weave.s_mul m _d1; let _d3 := Weave.pow (Weave.pow t d) r; let _d4 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)); let _d5 := _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv _d3)); let _d6 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) d; let _d7 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) r; let _d8 := _d4 _d1; let _d9 := Weave.s_mul m _d8; have _d10 := Weave.ident _d5; let _d11 := Weave.times _d3 _d0; (fun h ↦ h_1 (Weave.memForward _d0 _d2 h)) (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d2 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d2 _d5 (Weave.backward (Weave.s_one F) _d5 (Weave.inv_ge _d3 fun h_2 ↦ (fun h_3 ↦ (fun h_4 ↦ (fun h_5 ↦ ne h ((Weave.van_iff t).mp (Weave.memForward t (Weave.s_zero F) h_5))) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (Weave.s_zero F) (Weave.powZeroBack (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) d (Weave.forward _d6 (Weave.s_zero F) h_4)))) (Weave.m_pre _d6 (Weave.s_one F) (Weave.s_zero F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) (Weave.backward _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) _d6 (atom_pow t d))) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) (Weave.s_zero F) (Weave.powZeroBack (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) r (Weave.forward _d7 (Weave.s_zero F) (Weave.m_pre _d7 (Weave.s_one F) (Weave.s_zero F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.backward _d7 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) _d7 (atom_pow (Weave.pow t d) r))) h_3)))))) (Weave.memBackward _d3 (Weave.s_zero F) ((Weave.van_iff _d3).mpr h_2)))) (Weave.m_prod _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv _d3)) _d9 _d10 (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d9 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d11)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d11)) (_d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0))) (atom_mul _d3 _d0)) (Weave.memBackward _d11 _d9 q)) (Weave.m_swap _d9 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv _d3)) _d2 (Weave.m_prod' _d9 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv _d3)) _d2 _d8 m _d1 (Weave.ident _d9) (Weave.m_prod _d8 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv _d3)) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) _d1 _d5 (Weave.ident _d8) _d10 (Weave.m_swap _d5 _d1 _d1 (Weave.m_pre _d5 _d1 _d1 (Weave.s_one F) (Weave.backward _d5 (Weave.s_one F) (Weave.inv_le _d3)) (Weave.m_swap _d1 (Weave.s_one F) _d1 (Weave.m_refl _d1))))) (Weave.ident _d2))))))))⟩


lemma torus_unit : UnitAt (torus R t) t := unit_torus h.base h.ne

lemma hi : E ≤ adj R t + (torus R t) * m := by
  have b := box_torus h.base t
  have l := adj_le_torus R t
  have c := h.base.box_adj t
  have le := le_adj R t
  refine (h.gen_iff (by focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul (torus R t) m; let _d1 := Weave.s_add (adj R t) _d0; have _d2 := Weave.backward (adj R t); have _d3 := _d2 _d1 (Weave.addLeft (adj R t) _d0); have _d4 := Weave.m_join _d1; have _d5 := Weave.ident _d1; have _d6 := Weave.m_swap _d1; have _d7 := Weave.m_prod _d0; have _d8 := Weave.ident _d0; have _d9 := Weave.m_pre (adj R t); have _d10 := _d2 (torus R t) l; have _d11 := Weave.m_swap (torus R t) m _d0 _d8; have _d12 := Weave.backward _d0 _d1 (Weave.addRight (adj R t) _d0); have _d13 := Weave.m_prod' _d0; (fun h ↦ h_1 (Box.mk (Weave.forward (Weave.s_one F) _d1 (Weave.m_pre (Weave.s_one F) (Weave.s_one F) _d1 (adj R t) (Weave.backward (Weave.s_one F) (adj R t) c.1) _d3)) h)) (_d4 _d1 _d1 (adj R t) _d0 _d5 (_d6 (adj R t) _d1 (_d4 (adj R t) _d1 (adj R t) _d0 _d5 (Weave.m_post (adj R t) (adj R t) _d1 (adj R t) c.2 _d3) (_d7 (adj R t) _d1 (torus R t) m (torus R t) _d8 (Weave.m_swap (adj R t) (torus R t) (torus R t) (_d9 (torus R t) (torus R t) (torus R t) _d10 b.2)) (Weave.m_post m (torus R t) _d1 _d0 _d11 _d12)))) (_d13 _d1 _d1 m (torus R t) _d0 _d8 (_d6 m _d0 (_d4 m _d0 (adj R t) _d0 _d5 (_d9 m _d0 (torus R t) _d10 _d8) (_d13 m _d0 m (torus R t) m _d8 (Weave.m_pre m m m R (Weave.backward m R (Local.prime (point h)).2.2) (Local.prime (point h)).2.1) _d8))) (Weave.m_post (torus R t) _d0 _d1 _d0 (Weave.m_swap _d0 (torus R t) _d0 (_d7 (torus R t) _d0 (torus R t) m (torus R t) _d8 b.2 _d11)) _d12))))))).mpr ?_
  focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul (torus R t) m; let _d1 := Weave.s_add (adj R t) _d0; have _d2 := Weave.backward (adj R t) _d1 (Weave.addLeft (adj R t) _d0); let _d3 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)); let _d4 := Weave.inv (Weave.pow t d); let _d5 := _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)); have _d6 := torus_unit h; have _d7 := UnitAt.pow b _d6 d; have _d8 := Weave.van_iff (Weave.pow t d); have _d9 := Weave.backward (Weave.s_one F) _d5 (Weave.inv_ge (Weave.pow t d) fun h ↦ (fun h ↦ _d7.1 (_d8.mp (Weave.memForward (Weave.pow t d) (Weave.s_zero F) h))) (Weave.memBackward (Weave.pow t d) (Weave.s_zero F) (_d8.mpr h))); have _d10 := Weave.m_prod _d5; have _d11 := Weave.ident _d5; have _d12 := Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)); let _d13 := Weave.times (Weave.pow t d); let _d14 := _d13 X; have _d15 := atom_mul (Weave.pow t d); have _d16 := vars h; have _d17 := Weave.ident _d0; have _d18 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) m _d0 (torus R t) (Weave.memBackward _d4 (torus R t) _d7.3) _d17; have _d19 := Weave.backward _d0 _d1 (Weave.addRight (adj R t) _d0); let _d20 := _d13 Y; let _d21 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)); let _d22 := _d21 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t)); (fun h_2 ↦ (fun h ↦ h_1 (And.intro (Weave.forward R _d1 (Weave.m_pre R (Weave.s_one F) _d1 (adj R t) (Weave.backward R (adj R t) le) _d2)) h)) (And.intro (Weave.memForward t _d1 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (Weave.s_one F) _d1 (adj R t) (Weave.memBackward t (adj R t) (Box.mem_adj (base h) t)) _d2)) h_2)) (And.intro (Weave.memForward X _d1 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (X)) (Weave.s_one F) _d1 _d0 (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (X)) _d0 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (X)) _d0 _d5 _d9 (_d10 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (X)) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) m _d11 (_d12 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (X)) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d14)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d14)) (_d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (X))) (_d15 X)) (Weave.memBackward _d14 m _d16.1)) _d18))) _d19)) (And.intro (Weave.memForward Y _d1 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Y)) (Weave.s_one F) _d1 _d0 (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Y)) _d0 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Y)) _d0 _d5 _d9 (_d10 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Y)) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) m _d11 (_d12 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Y)) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d20)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d20)) (_d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Y))) (_d15 Y)) (Weave.memBackward _d20 m _d16.2.1)) _d18))) _d19)) (Weave.memForward Z _d1 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Z)) (Weave.s_one F) _d1 _d0 (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Z)) _d0 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Z)) _d0 _d22 (Weave.backward (Weave.s_one F) _d22 (Weave.inv_ge t fun h ↦ (fun h ↦ _d6.1 ((Weave.van_iff t).mp (Weave.memForward t (Weave.s_zero F) h))) (Weave.memBackward t (Weave.s_zero F) ((Weave.van_iff t).mpr h)))) (Weave.m_prod _d22 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Z)) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t)) m (Weave.ident _d22) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Z)) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t Z)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t Z)) (_d21 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Z))) (atom_mul t Z)) (Weave.memBackward (Weave.times t Z) m _d16.2.2)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t)) m _d0 (torus R t) (Weave.memBackward (Weave.inv t) (torus R t) _d6.3) _d17)))) _d19))))))

lemma le_torus : E ≤ (torus R t) := by
  focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul (torus R t) m; let _d1 := Weave.s_add (adj R t) _d0; (fun h ↦ h_1 (Weave.forward E (torus R t) h)) (Weave.m_pre E (Weave.s_one F) (torus R t) _d1 (Weave.backward E _d1 (hi h)) (Weave.m_join _d1 (Weave.s_one F) (torus R t) (adj R t) _d0 (Weave.ident _d1) (Weave.backward (adj R t) (torus R t) (adj_le_torus R t)) (Weave.m_prod' _d0 (Weave.s_one F) (torus R t) m (torus R t) R (Weave.ident _d0) (Weave.backward m R (Local.prime (point h)).2.2) (Weave.m_swap R (torus R t) (torus R t) (Weave.m_pre R (torus R t) (torus R t) (torus R t) (Weave.backward R (torus R t) (Silk.le_torus R t)) (box_torus (base h) t).2)))))))

end Rees

end OAI.NumberTheory.RankCircuits.XL.Silk
end
end
end


