import Conjectures.Bsd.LfunctionRational.Part29
import Conjectures.Bsd.LfunctionRational.Part31
import Conjectures.Bsd.LfunctionRational.Part68

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Bond -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K M N I J P Q m : Span F} {x y z f g t : F} {n : ℕ}


def PowerBound (R : Span F) (x : F) : Prop :=
  ∃ d : F, d ≠ 0 ∧ ∀ k : ℕ, d * x ^ k ∈ R


structure Sealed (R : Span F) : Prop where
  box : Box R
  close : ∀ ⦃x⦄, PowerBound R x → x ∈ R


structure Bond (R P : Span F) : Prop where
  prime : PrimeAt R P
  pulse : ¬ R / P ≤ R

lemma PowerBound.mem_frac (r : Box R) (h : PowerBound R x) : x ∈ frac R := by
  obtain ⟨d,nd,f⟩ := h
  exact r.mem_frac.mpr ⟨d,by simpa using f 0,nd,by simpa using f 1⟩

lemma PowerBound.of_mem (r : Box R) (hx : x ∈ R) : PowerBound R x :=
  ⟨1,one_ne_zero,fun _ => by focus (rename_i _ri0 _ri1; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.times (Weave.co F) (Weave.pow x _ri1); let _d1 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _ri1; (fun h_1 ↦ h (Weave.memForward _d0 R h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) R _d1 (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x _ri1)) (Weave.s_one F) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x _ri1))) (atom_mul (Weave.co F) (Weave.pow x _ri1))) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) atom_one)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x _ri1)) _d1 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x _ri1)) _d1 (atom_pow x _ri1)))) (Weave.m_swap (Weave.s_one F) _d1 R (Weave.m_pre (Weave.s_one F) _d1 R R (Weave.backward (Weave.s_one F) R r.1) (Weave.m_swap _d1 R R (Weave.m_diag _d1 R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _ri1) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R R R (Weave.memBackward x R hx) r.2))))))))⟩

lemma PowerBound.of_stable (le : M ≤ R) (ne : M ≠ 0) (stable : x ∈ M / M) :
    PowerBound R x := by
  obtain ⟨d,hd,nd⟩ := SetLike.not_le_iff_exists.mp (by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ ne (Weave.eqSpan M (Weave.s_zero F) (Weave.forward M (Weave.s_zero F) (Classical.byContradiction fun h_1 ↦ h fun h ↦ h_1 (Weave.backward M (Weave.s_zero F) h))) (Weave.forward (Weave.s_zero F) M (Weave.m_zero (Weave.s_one F) M))))) : ¬M ≤ 0)
  exact ⟨d,by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ nd (Weave.memForward d (Weave.s_zero F) (Classical.byContradiction fun h_1 ↦ h fun h ↦ h_1 (Weave.memBackward d (Weave.s_zero F) ((Weave.van_iff d).mpr h)))))),fun _ => by focus (rename_i _ri0 _ri1; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.times d (Weave.pow x _ri1); let _d1 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _ri1; (fun h_1 ↦ h (Weave.memForward _d0 R h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) R M (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) M (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x _ri1)) M (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x _ri1))) (atom_mul d (Weave.pow x _ri1))) (Weave.memBackward d M hd) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x _ri1)) M M _d1 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x _ri1)) _d1 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x _ri1)) _d1 (atom_pow x _ri1))) (Weave.m_diag _d1 M (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _ri1) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) M M (Weave.s_div M M) (Weave.memBackward x (Weave.s_div M M) stable) (Weave.divMul M M))))) (Weave.backward M R le))))⟩

lemma PowerBound.stable (h : PowerBound R x) :
    ∃ M ≤ R, M ≠ 0 ∧ x ∈ M / M := by
  obtain ⟨d,nd,f⟩ := h
  refine ⟨adj (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) x, adj_le.mpr ?_, by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ (fun h ↦ nd ((Weave.van_iff d).mp (Weave.memForward d (Weave.s_zero F) h))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (Weave.s_one F) (Weave.s_zero F) (adj (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) x) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (adj (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) x) (le_adj (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) x)) (Weave.backward (adj (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) x) (Weave.s_zero F) (Weave.eqL (adj (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) x) (Weave.s_zero F) (Classical.byContradiction fun h_1 ↦ h fun h ↦ h_1 h)))))), by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_div (adj (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) x) (adj (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) x); let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (adj (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) x); (fun h_1 ↦ h (Weave.memForward x _d0 h_1)) (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d0 (Weave.m_div (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d0 (adj (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) x) (adj (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) x) _d1 (Weave.ident _d0) (Weave.m_swap _d1 (Weave.s_one F) (adj (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) x) (Weave.backward _d1 (adj (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) x) (shift_adj (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) x))) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (adj (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) x) _d1 (Weave.ident _d1))))))⟩
  intro a ha k
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.times a (Weave.pow x k); let _d1 := Weave.times d (Weave.pow x k); (fun h_1 ↦ h (Weave.memForward _d0 R h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x k)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x k))) (atom_mul a (Weave.pow x k))) (Weave.memBackward a (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) ha) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x k)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x k))) (atom_mul d (Weave.pow x k))))) (Weave.memBackward _d1 R (f k)))))

lemma PowerBound.pair (r : Box R) (h : PowerBound R x) (g : PowerBound R y) :
    PowerBound R (x-y) ∧ PowerBound R (x*y) := by
  obtain ⟨M,_,_,_⟩ := h.stable
  obtain ⟨N,_,_,_⟩ := g.stable
  have le : M * N ≤ R := by focus (rename_i _ri0 _ri1 _ _ _ri4 _ _; exact (Classical.byContradiction fun h ↦ (fun h_1 ↦ h (Weave.forward (Weave.s_mul M N) R h_1)) (Weave.m_prod (Weave.s_mul M N) (Weave.s_one F) R M N R (Weave.ident (Weave.s_mul M N)) (Weave.backward M R _ri1) (Weave.m_pre N R R R (Weave.backward N R _ri4) r.2))))
  have ne : M * N ≠ 0 := by focus (rename_i _ri0 _ _ri2 _ _ _ri5 _; exact (Classical.byContradiction fun h ↦ (fun h ↦ (fun h ↦ _ri5 (Weave.eqSpan N (Weave.s_zero F) (Weave.forward N (Weave.s_zero F) h) (Weave.forward (Weave.s_zero F) N (Weave.m_zero (Weave.s_one F) N)))) (Weave.backward N (Weave.s_zero F) (Weave.noDiv M N h fun h ↦ (fun h ↦ _ri2 (Weave.eqSpan M (Weave.s_zero F) (Weave.forward M (Weave.s_zero F) h) (Weave.forward (Weave.s_zero F) M (Weave.m_zero (Weave.s_one F) M)))) (Weave.backward M (Weave.s_zero F) h)))) (Weave.m_post M N (Weave.s_zero F) (Weave.s_mul M N) (Weave.ident (Weave.s_mul M N)) (Weave.backward (Weave.s_mul M N) (Weave.s_zero F) (Weave.eqL (Weave.s_mul M N) (Weave.s_zero F) (Classical.byContradiction fun h_1 ↦ h fun h ↦ h_1 h))))))
  exact ⟨of_stable le ne (by focus (rename_i _ri0 _ _ _ri3 _ _ _ri6; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_div (Weave.s_mul M N) (Weave.s_mul M N); have _d1 := Weave.ident _d0; have _d2 := Weave.m_swap (Weave.s_mul M N); have _d3 := Weave.ident (Weave.s_mul M N); have _d4 := Weave.m_refl (Weave.s_mul M N); (fun h_1 ↦ h (Weave.memForward (Weave.minus x y) _d0 h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus x y)) (Weave.s_one F) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.triangleX (Weave.minus x y) y x (Weave.minus_eq x y)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one F) _d0 (Weave.s_div M M) (Weave.memBackward x (Weave.s_div M M) _ri3) (Weave.m_div (Weave.s_div M M) (Weave.s_one F) _d0 (Weave.s_mul M N) (Weave.s_mul M N) (Weave.s_mul M N) _d1 (_d2 (Weave.s_div M M) (Weave.s_mul M N) (Weave.m_prod (Weave.s_mul M N) (Weave.s_div M M) (Weave.s_mul M N) M N M _d3 (Weave.m_swap (Weave.s_div M M) M M (Weave.divMul M M)) (Weave.m_swap M N (Weave.s_mul M N) _d3))) _d4)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.s_one F) _d0 (Weave.s_div N N) (Weave.memBackward y (Weave.s_div N N) _ri6) (Weave.m_div (Weave.s_div N N) (Weave.s_one F) _d0 (Weave.s_mul M N) (Weave.s_mul M N) (Weave.s_mul M N) _d1 (_d2 (Weave.s_div N N) (Weave.s_mul M N) (Weave.m_prod' (Weave.s_mul M N) (Weave.s_div N N) (Weave.s_mul M N) N M N _d3 (Weave.m_swap (Weave.s_div N N) N N (Weave.divMul N N)) _d3)) _d4)))))), of_stable le ne (by focus (rename_i _ri0 _ _ _ri3 _ _ _ri6; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_div (Weave.s_mul M N) (Weave.s_mul M N); have _d1 := Weave.ident (Weave.s_mul M N); (fun h_1 ↦ h (Weave.memForward (Weave.times x y) _d0 h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x y)) (Weave.s_one F) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.s_div M M) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x y)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))) (atom_mul x y)) (Weave.memBackward x (Weave.s_div M M) _ri3) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.s_div M M) _d0 (Weave.s_div N N) (Weave.memBackward y (Weave.s_div N N) _ri6) (Weave.m_div (Weave.s_div N N) (Weave.s_div M M) _d0 (Weave.s_mul M N) (Weave.s_mul M N) (Weave.s_mul M N) (Weave.ident _d0) (Weave.m_swap (Weave.s_mul M N) (Weave.s_div N N) (Weave.s_mul M N) (Weave.m_prod' (Weave.s_mul M N) (Weave.s_div N N) (Weave.s_mul M N) N M N _d1 (Weave.m_swap (Weave.s_div N N) N N (Weave.divMul N N)) _d1)) (Weave.m_prod (Weave.s_mul M N) (Weave.s_div M M) (Weave.s_mul M N) M N M _d1 (Weave.m_swap (Weave.s_div M M) M M (Weave.divMul M M)) (Weave.m_swap M N (Weave.s_mul M N) _d1))))))))⟩

def boundSpan (R : Span F) : Span F := hull {x | PowerBound R x}

lemma Box.mem_boundSpan (r : Box R) : x ∈ boundSpan R ↔ PowerBound R x :=
  ⟨hull_induction (PowerBound.of_mem r (zero_mem _))
    (fun _ _ a b => (a.pair r b).1) (fun _ => id), fun h => mem_hull h⟩

lemma Box.le_boundSpan (r : Box R) : R ≤ boundSpan R :=
  fun _ h => r.mem_boundSpan.mpr (PowerBound.of_mem r h)

lemma Box.box_boundSpan (r : Box R) : Box (boundSpan R) :=
  ⟨r.one.trans r.le_boundSpan, Span.mul_le.mpr (by
    simp only [r.mem_boundSpan]
    exact fun _ _ a b => (a.pair r b).2)⟩

lemma Sealed.cancel_pow (s : Sealed R) (hn : 0 < n)
    (hx : x ∈ frac R) (h : x ^ n ∈ R) : x ∈ R := by
  obtain ⟨a,ha,na,f⟩ := s.box.mem_frac.mp hx
  refine s.close ⟨a ^ n, pow_ne_zero _ na, fun k => ?_⟩
  rw [← Nat.mod_add_div k n, pow_add, pow_mul]
  have lt := Nat.mod_lt k hn
  generalize k % n = i at *
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.pow a (i.add j); let _d1 := Weave.pow x (i.add j); let _d2 := Weave.pow _d1 (k / (i + j)); let _d3 := Weave.times (Weave.pow x i) _d2; let _d4 := Weave.times _d0 _d3; let _d5 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)); let _d6 := _d5 (i.add j); let _d7 := _d5 i; let _d8 := _d5 j; let _d9 := Weave.times (Weave.pow a i) (Weave.pow x i); let _d10 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times a x)) i; let _d11 := Weave.pow (Weave.times a x) i; let _d12 := Weave.minus _d11 _d9; let _d13 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (k / (i + j)); (fun h ↦ h_1 (Weave.memForward _d4 R h)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) _d6 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3))) (atom_mul _d0 _d3)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d6 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d6 (atom_pow a (i.add j)))) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) _d6 R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) R (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2))) (atom_mul (Weave.pow x i) _d2)) (Weave.m_swap _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x i)) R (Weave.m_prod _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x i)) R _d7 _d8 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (Weave.eqL _d6 (Weave.s_mul _d7 _d8) (Weave.powAdd (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) i j)) (Weave.m_pre _d7 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow a i)) (Weave.backward _d7 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow a i)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow a i)) _d7 (atom_pow a i))) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow a i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x i))) (atom_mul (Weave.pow a i) (Weave.pow x i)))) (Weave.m_pre _d8 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) R R (Weave.m_swap (Weave.s_one F) _d8 R (Weave.m_pre (Weave.s_one F) _d8 R R (Weave.backward (Weave.s_one F) R s.box.1) (Weave.m_swap _d8 R R (Weave.m_diag _d8 R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) j) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) R R R (Weave.memBackward a R ha) s.box.2))))) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) R R (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) R R _d10 (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (Weave.s_one F) _d10 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d11)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d12)) (Weave.triangleY _d12 _d9 _d11 (Weave.minus_eq _d11 _d9)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d11)) _d10 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d11)) _d10 (atom_pow (Weave.times a x) i))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d12)) (Weave.s_one F) _d10 (Weave.s_zero F) (Weave.memBackward _d12 (Weave.s_zero F) ((Weave.van_iff _d12).mpr ((Weave.eqEl _d11 _d9).mpr (mul_pow a x i)))) (Weave.m_zero (Weave.s_one F) _d10))) (Weave.m_diag _d10 R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times a x)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times a x)) i) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times a x)) R R R (Weave.memBackward (Weave.times a x) R f) s.box.2))))))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) R R _d13 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) _d13 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) _d13 (atom_pow _d1 (k / (i + j))))) (Weave.m_diag _d13 R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (k / (i + j))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) R R R (Weave.memBackward _d1 R h) s.box.2)))))))

lemma Sealed.trace (s : Sealed R) (le : M ≤ R) (ne : M ≠ 0) :
    R / (M * (R / M)) ≤ R := by
  intro x hx
  have I : M * (R / M) ≤ R := by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul M (Weave.s_div R M); (fun h_1 ↦ h (Weave.forward _d0 R h_1)) (Weave.m_prod _d0 (Weave.s_one F) R M (Weave.s_div R M) M (Weave.ident _d0) (Weave.m_refl M) (Weave.divMul R M))))
  refine s.close (PowerBound.of_stable I (by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul M (Weave.s_div R M); (fun h ↦ ne (Weave.eqSpan M (Weave.s_zero F) (Weave.forward M (Weave.s_zero F) h) (Weave.forward (Weave.s_zero F) M (Weave.m_zero (Weave.s_one F) M)))) (Weave.m_swap (Weave.s_one F) M (Weave.s_zero F) (Weave.m_pre (Weave.s_one F) M (Weave.s_zero F) (Weave.s_div R M) (Weave.m_div (Weave.s_one F) (Weave.s_one F) (Weave.s_div R M) M R R (Weave.ident (Weave.s_div R M)) (Weave.m_swap R (Weave.s_one F) R (Weave.m_refl R)) (Weave.backward M R le)) (Weave.m_post (Weave.s_div R M) M (Weave.s_zero F) _d0 (Weave.m_swap M (Weave.s_div R M) _d0 (Weave.ident _d0)) (Weave.backward _d0 (Weave.s_zero F) (Weave.eqL _d0 (Weave.s_zero F) (Classical.byContradiction fun h_1 ↦ h fun h ↦ h_1 h))))))))) ?_)
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul M (Weave.s_div R M); let _d1 := Weave.s_div _d0 _d0; let _d2 := Weave.s_div R _d0; have _d3 := Weave.m_div _d2; have _d4 := Weave.ident _d0; (fun h_1 ↦ h (Weave.memForward x _d1 h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one F) _d1 _d2 (Weave.memBackward x _d2 hx) (_d3 (Weave.s_one F) _d1 _d0 _d0 _d0 (Weave.ident _d1) (Weave.m_swap _d0 _d2 _d0 (Weave.m_prod' _d0 _d2 _d0 (Weave.s_div R M) M (Weave.s_div R M) _d4 (Weave.m_swap _d2 (Weave.s_div R M) (Weave.s_div R M) (_d3 (Weave.s_div R M) (Weave.s_div R M) M R _d0 (Weave.ident (Weave.s_div R M)) (Weave.divMul R _d0) _d4)) _d4)) (Weave.m_refl _d0)))))

lemma Box.bond (r : Box R) (h : Noeth R R) (le : M ≤ R) (g : ¬R / M ≤ R) :
    ∃ P, Bond R P ∧ M ≤ P := by
  obtain ⟨P,⟨p,pulse,w⟩,max⟩ := (h.acc r).maximal
    (p := fun P => Pocket R P ∧ (¬R / P ≤ R) ∧ M ≤ P)
    (fun _ h => ⟨h.1.over,h.1.le⟩) ⟨R*M, by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_div R (Weave.s_mul R M); have _d1 := Weave.m_swap (Weave.s_mul R M); have _d2 := Weave.m_prod' (Weave.s_mul R M); have _d3 := Weave.ident (Weave.s_mul R M); (fun h ↦ g (Weave.forward (Weave.s_div R M) R h)) (Weave.m_pre (Weave.s_div R M) (Weave.s_one F) R _d0 (Weave.m_div (Weave.s_div R M) (Weave.s_one F) _d0 (Weave.s_mul R M) R (Weave.s_mul R M) (Weave.ident _d0) (_d1 (Weave.s_div R M) R (_d2 (Weave.s_div R M) R M R R _d3 (Weave.m_swap (Weave.s_div R M) M R (Weave.divMul R M)) r.2)) (Weave.m_refl (Weave.s_mul R M))) (Classical.byContradiction fun h_1 ↦ (fun h_2 ↦ h (And.intro (Pocket.mk (_d1 R (Weave.s_mul R M) (Weave.m_prod (Weave.s_mul R M) R (Weave.s_mul R M) R M R _d3 r.2 (Weave.m_swap R M (Weave.s_mul R M) _d3))) (Weave.forward (Weave.s_mul R M) R (_d2 (Weave.s_one F) R M R R _d3 (Weave.backward M R le) r.2))) h_2)) (And.intro (fun h ↦ h_1 (Weave.backward _d0 R h)) (Weave.forward M (Weave.s_mul R M) (Weave.m_swap (Weave.s_one F) M (Weave.s_mul R M) (Weave.m_pre (Weave.s_one F) M (Weave.s_mul R M) R (Weave.backward (Weave.s_one F) R r.1) _d3))))))))⟩
  refine ⟨P,⟨⟨r,p,by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ (fun h ↦ pulse (Weave.forward (Weave.s_div R P) R h)) (Weave.m_swap (Weave.s_one F) (Weave.s_div R P) R (Weave.m_pre (Weave.s_one F) (Weave.s_div R P) R P (Classical.byContradiction fun h_1 ↦ h fun h ↦ h_1 (Weave.backward (Weave.s_one F) P h)) (Weave.m_swap (Weave.s_div R P) P R (Weave.divMul R P)))))),?_⟩,pulse⟩,w⟩
  intro x y hx hy hp
  by_contra! bad
  have v (a : F) (ha : a ∈ R) (na : a ∉ P) : R / (P + R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a))) ≤ R := by
    by_contra n
    focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)); have _d1 := Weave.ident _d0; let _d2 := Weave.s_add P _d0; have _d3 := Weave.backward _d0 _d2 (Weave.addRight P _d0); have _d4 := Weave.m_join _d2; have _d5 := Weave.ident _d2; have _d6 := Weave.backward P _d2 (Weave.addLeft P _d0); (fun h ↦ na (Weave.memForward a P h)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (Weave.s_one F) P _d0 (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) _d0 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) _d0 R (Weave.backward (Weave.s_one F) R r.1) _d1)) (Weave.m_pre _d0 (Weave.s_one F) P _d2 _d3 (Weave.backward _d2 P (max (And.intro (Classical.byContradiction fun h ↦ (fun h_1 ↦ h (Pocket.mk h_1 (Weave.forward _d2 R (_d4 (Weave.s_one F) R P _d0 _d5 (Weave.backward P R p.2) (Weave.m_prod' _d0 (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) R R _d1 (Weave.memBackward a R ha) r.2))))) (Weave.m_swap _d2 R _d2 (_d4 R _d2 P _d0 _d5 (Weave.m_post P R _d2 P (Weave.m_swap R P P p.1) _d6) (Weave.m_post _d0 R _d2 _d0 (Weave.m_prod _d0 R _d0 R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) R _d1 r.2 (Weave.m_swap R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) _d0 _d1)) _d3)))) (And.intro n (Classical.byContradiction fun h ↦ (fun h_1 ↦ h (Weave.forward M _d2 h_1)) (Weave.m_pre M (Weave.s_one F) _d2 P (Weave.backward M P w) _d6)))) le_sup_left))))))
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); let _d1 := Weave.s_add P _d0; let _d2 := Weave.s_div R _d1; have _d3 := Weave.m_div (Weave.s_div R P); have _d4 := Weave.m_swap (Weave.s_div R P); let _d5 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d6 := Weave.s_add P _d5; let _d7 := Weave.s_div R _d6; (fun h ↦ pulse (Weave.forward (Weave.s_div R P) R h)) (Weave.m_pre (Weave.s_div R P) (Weave.s_one F) R _d2 (_d3 (Weave.s_one F) _d2 _d1 R _d1 (Weave.ident _d2) (Weave.m_swap _d1 (Weave.s_div R P) R (Weave.m_join _d1 (Weave.s_div R P) R P _d0 (Weave.ident _d1) (_d4 P R (Weave.divMul R P)) (Weave.m_prod' _d0 (Weave.s_div R P) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) R _d7 (Weave.ident _d0) (_d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) _d7 (_d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) _d7 _d6 R P (Weave.ident _d7) (Weave.divMul R P) (Weave.m_join _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) P P _d5 (Weave.ident _d6) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) P P (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) P P R (Weave.memBackward y R hy) p.1)) (Weave.m_prod' _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) P (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x y)) (Weave.ident _d5) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x y)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))) (atom_mul x y)) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x y)) R P (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x y)) R P P (Weave.memBackward (Weave.times x y) P hp) (Weave.m_swap R P P p.1))))))) (Weave.m_swap _d7 R R (Weave.m_pre _d7 R R R (Weave.backward _d7 R (v x hx bad.left)) r.2))))) (Weave.m_refl _d1)) (Weave.backward _d2 R (v y hy bad.right)))))

lemma Box.bond_test (r : Box R) (h : Noeth R R)
    (test : ∀ P, Bond R P → ∃ d ∈ R, d ∉ P ∧ x*d ∈ R) : x ∈ R := by
  by_contra n
  obtain ⟨P,p,le⟩ := r.bond h (M := R ⊓ (R / (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)))) inf_le_left (by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_div R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d1 := Weave.s_inf R _d0; let _d2 := Weave.s_div R _d1; (fun h ↦ n (Weave.memForward x R h)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one F) R _d2 (Weave.m_div (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one F) _d2 _d1 R _d0 (Weave.ident _d2) (Weave.m_swap _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R (Weave.divMul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)))) (Weave.backward _d1 _d0 (Weave.infRight R _d0))) (Classical.byContradiction fun h_1 ↦ h fun h ↦ h_1 (Weave.backward _d2 R h))))))
  obtain ⟨_,_,_,_⟩ := test P p
  focus (rename_i _ri0 _ri1 _ri2 _ri3 _ri4; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_div R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d1 := Weave.s_inf R _d0; (fun h ↦ _ri3 (Weave.memForward _ri1 P h)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri1)) (Weave.s_one F) P _d1 (Weave.m_meet (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri1)) (Weave.s_one F) _d1 R _d0 (Weave.ident _d1) (Weave.memBackward _ri1 R _ri2) (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri1)) _d0 (Weave.m_div (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri1)) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x _ri1)) (Weave.ident _d0) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x _ri1)) (Weave.s_one F) R (Weave.memBackward (Weave.times x _ri1) R _ri4)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x _ri1)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri1))) (atom_mul x _ri1))))) (Weave.backward _d1 P le))))

lemma PrimeAt.outside_pow (p : PrimeAt R P) (hx : x ∈ R) (g : x ∉ P) (k : ℕ) :
    x ^ k ∉ P :=
  (p.surround.pow ⟨hx,g⟩ k).2

lemma PrimeAt.meet (p : PrimeAt R P) {s : Finset (Span F)}
    (h : ∀ I ∈ s, Pocket R I ∧ ¬I ≤ P) :
    ∃ a ∈ R, a ∉ P ∧ ∀ I ∈ s, a ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ (fun h_1 ↦ h (Weave.memForward (Weave.co F) R h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) R (Weave.s_one F) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) atom_one)) (Weave.backward (Weave.s_one F) R p.1.1)))), by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ (fun h ↦ p.3 (Weave.forward (Weave.s_one F) P h)) (Weave.m_pre (Weave.s_one F) (Weave.s_one F) P (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.backward (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) atom_one)) (Classical.byContradiction fun h_1 ↦ h fun h ↦ h_1 (Weave.memBackward (Weave.co F) P h))))), by simp⟩
  | @insert I s _ ih =>
    rw [Finset.forall_mem_insert] at h
    obtain ⟨x,_,_⟩ := SetLike.not_le_iff_exists.mp h.1.2
    obtain ⟨a,ha,ga,w⟩ := ih h.2
    refine ⟨x*a, ?_⟩
    rw [Finset.forall_mem_insert]
    exact ⟨by focus (rename_i _ri0 _ _ri2 _; exact (Classical.byContradiction fun h_1 ↦ (fun h ↦ h_1 (Weave.memForward (Weave.times x a) R h)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x a)) (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) R (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x a)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a))) (atom_mul x a)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one F) R I (Weave.memBackward x I _ri2) (Weave.backward I R h.1.1.2)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) R R R (Weave.memBackward a R ha) p.1.2)))),by focus (rename_i _ri0 _ _ri2 _ri3; exact (Classical.byContradiction fun h_1 ↦ (fun h ↦ ga (Weave.memForward a P h)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) P (Weave.prime_mul R P (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) p (Weave.forward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one F) R I (Weave.memBackward x I _ri2) (Weave.backward I R h.1.1.2))) (Weave.forward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) R (Weave.memBackward a R ha)) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) P (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x a)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x a)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a))) (atom_mul x a)) (Classical.byContradiction fun h ↦ h_1 fun h_2 ↦ h (Weave.memBackward (Weave.times x a) P h_2))) fun h ↦ (fun h ↦ _ri3 (Weave.memForward x P h)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) P h))))),by focus (rename_i _ri0 _ _ri2 _; exact (Classical.byContradiction fun h_1 ↦ (fun h ↦ h_1 (Weave.memForward (Weave.times x a) I h)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x a)) (Weave.s_one F) I (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) I (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x a)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a))) (atom_mul x a)) (Weave.memBackward x I _ri2) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) I I R (Weave.memBackward a R ha) h.1.1.1)))),fun J hj => by focus (rename_i _ri0 _ _ri2 _; exact (Classical.byContradiction fun h_1 ↦ (fun h ↦ h_1 (Weave.memForward (Weave.times x a) J h)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x a)) (Weave.s_one F) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) R (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x a)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a))) (atom_mul x a)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one F) R I (Weave.memBackward x I _ri2) (Weave.backward I R h.1.1.2)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) R J J (Weave.memBackward a J (w J hj)) (Weave.m_swap R J J (h.right J hj).left.1)))))⟩


lemma Over.avoid (m : Over R M) (le : M * N ≤ R)
    {s : Finset (Span F)} (h : ∀ P ∈ s, PrimeAt R P ∧ ¬M * N ≤ P) :
    ∃ x ∈ M, ∀ P ∈ s, x ∉ P / N := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e | ne
    · exact ⟨0,zero_mem _,by simp [e]⟩
    obtain ⟨P,hP,min⟩ := s.exists_minimal ne
    obtain ⟨x,hx,w⟩ := ih _ (Finset.erase_ssubset hP)
      (fun Q q => h Q (Finset.mem_of_mem_erase q))
    by_cases g : x ∉ P / N
    · refine ⟨x,hx,fun Q q => ?_⟩
      rcases eq_or_ne Q P with rfl | n
      · exact g
      exact w Q (Finset.mem_erase.mpr ⟨n,q⟩)
    obtain ⟨p,big⟩ := h P hP
    obtain ⟨d,hd,gd,v⟩ := p.meet (s := s.erase P) (fun Q t =>
      let ⟨n,q⟩ := Finset.mem_erase.mp t
      ⟨(h Q q).1.pocket,fun b => n (b.antisymm (min q b))⟩)
    rw [Span.mul_le] at big
    push Not at big
    obtain ⟨y,z,hy,hz,miss⟩ := big
    refine ⟨x+d*y, by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.plus x (Weave.times d y); (fun h_1 ↦ h (Weave.memForward _d0 M h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) M (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d y)) (Weave.triangleZ x (Weave.times d y) _d0 (Weave.plus_eq x (Weave.times d y))) (Weave.memBackward x M hx) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d y)) (Weave.s_one F) M (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) R (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d y)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))) (atom_mul d y)) (Weave.memBackward d R hd) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) R M M (Weave.memBackward y M hy) (Weave.m_swap R M M m)))))), fun Q q => ?_⟩
    rcases eq_or_ne Q P with rfl | n
    · focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ have _d0 := Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times y z)); have _d1 := Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times y z)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z))) (atom_mul y z); have _d2 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)); let _d3 := Weave.plus x (Weave.times d y); (fun h ↦ miss (Weave.memForward (Weave.times y z) Q h)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times y z)) Q (Weave.prime_mul R Q (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times y z)) p (Weave.forward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) R (Weave.memBackward d R hd)) (Weave.forward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times y z)) R (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times y z)) (Weave.s_one F) R (Weave.s_mul M N) (_d0 (Weave.s_one F) (Weave.s_mul M N) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) M _d1 (Weave.memBackward y M hy) (_d2 M (Weave.s_mul M N) N (Weave.memBackward z N hz) (Weave.m_swap M N (Weave.s_mul M N) (Weave.ident (Weave.s_mul M N))))) (Weave.backward (Weave.s_mul M N) R le))) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times y z)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) Q (_d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) Q (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) (Weave.s_div Q N) _d1 (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (Weave.s_div Q N) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d y)) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d y)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d y)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))) (atom_mul d y))) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d y)) (Weave.s_one F) (Weave.s_div Q N) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.triangleY x (Weave.times d y) _d3 (Weave.plus_eq x (Weave.times d y))) (Classical.byContradiction fun h_1 ↦ h fun h ↦ h_1 (Weave.memBackward _d3 (Weave.s_div Q N) h)) (Classical.byContradiction fun h ↦ g fun h_1 ↦ h (Weave.memBackward x (Weave.s_div Q N) h_1)))) (_d2 (Weave.s_div Q N) Q N (Weave.memBackward z N hz) (Weave.m_swap (Weave.s_div Q N) N Q (Weave.divMul Q N))))) fun h ↦ (fun h ↦ gd (Weave.memForward d Q h)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) Q h)))))
    have t := Finset.mem_erase.mpr ⟨n,q⟩
    focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.plus x (Weave.times d y); (fun h ↦ w Q t (Weave.memForward x (Weave.s_div Q N) h)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one F) (Weave.s_div Q N) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d y)) (Weave.triangleX x (Weave.times d y) _d0 (Weave.plus_eq x (Weave.times d y))) (Classical.byContradiction fun h ↦ h_1 fun h_2 ↦ h (Weave.memBackward _d0 (Weave.s_div Q N) h_2)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d y)) (Weave.s_one F) (Weave.s_div Q N) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) Q (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d y)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))) (atom_mul d y)) (Weave.memBackward d Q (v Q t)) (Weave.m_swap Q (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.s_div Q N) (Weave.m_div Q (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.s_div Q N) N Q (Weave.s_mul M N) (Weave.ident (Weave.s_div Q N)) (Weave.m_swap (Weave.s_mul M N) Q Q (Weave.m_pre (Weave.s_mul M N) Q Q R (Weave.backward (Weave.s_mul M N) R le) (h Q q).1.2.1)) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) N (Weave.s_mul M N) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) N (Weave.s_mul M N) M (Weave.memBackward y M hy) (Weave.ident (Weave.s_mul M N))))))))))

theorem Sealed.pick (s : Sealed R) (m : Pocket R M) (ne : M ≠ 0)
    {t : Finset (Span F)} (h : ∀ P ∈ t, Bond R P) :
    ∃ a ∈ M, ∀ P ∈ t, ∃ d ∈ R, d ∉ P ∧ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) * M ≤ R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) := by
  have le : M * (R / M) ≤ R := by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul M (Weave.s_div R M); (fun h_1 ↦ h (Weave.forward _d0 R h_1)) (Weave.m_prod _d0 (Weave.s_one F) R M (Weave.s_div R M) M (Weave.ident _d0) (Weave.m_refl M) (Weave.divMul R M))))
  obtain ⟨a,ha,w⟩ := m.over.avoid le (s := t) (fun P hp =>
    ⟨(h P hp).prime, by focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul M (Weave.s_div R M); let _d1 := Weave.s_div R _d0; (fun h_2 ↦ (h P hp).pulse (Weave.forward (Weave.s_div R P) R h_2)) (Weave.m_pre (Weave.s_div R P) (Weave.s_one F) R _d1 (Weave.m_div (Weave.s_div R P) (Weave.s_one F) _d1 _d0 R P (Weave.ident _d1) (Weave.divMul R P) (Classical.byContradiction fun h ↦ h_1 fun h_2 ↦ h (Weave.backward _d0 P h_2))) (Weave.backward _d1 R (trace s m.le ne)))))⟩)
  refine ⟨a,ha,fun P hp => ?_⟩
  specialize w P hp
  rw [Span.mem_div] at w
  push Not at w
  obtain ⟨b,_,_⟩ := w
  exact ⟨a*b, by focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mem (Weave.times a b); let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times a b)) M; let _d2 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)); have _d3 := Weave.memForward (Weave.times a b); have _d4 := Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times a b)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b))) (atom_mul a b); have _d5 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) M; have _d6 := Weave.memBackward b (Weave.s_div R M) _ri1; let _d7 := Weave.s_mul M (Weave.s_div R M); (fun h_1 ↦ (fun h_2 ↦ h (And.intro (_d3 R (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times a b)) (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) M _d4 (Weave.memBackward a M ha) (_d5 R (Weave.s_div R M) _d6 (Weave.divMul R M)))) h_2)) (And.intro (fun h ↦ (fun h ↦ _ri2 (_d3 P h)) (Weave.memBackward (Weave.times a b) P h)) (Weave.forward _d1 _d2 h_1))) (Weave.m_prod _d1 (Weave.s_one F) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times a b)) M (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times a b)) (Weave.ident _d1) (Weave.m_refl (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times a b))) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times a b)) M _d2 (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times a b)) M _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) _d7 _d4 (_d5 _d7 (Weave.s_div R M) _d6 (Weave.m_swap M (Weave.s_div R M) _d7 (Weave.ident _d7))) (Weave.m_swap _d7 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) _d2 (Weave.m_pre _d7 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) _d2 R (Weave.backward _d7 R le) (Weave.ident _d2))))))))⟩


def CutPower (R : Span F) (n : ℕ) (x : F) : Prop :=
  ∀ t : Finset (Span F), (∀ P ∈ t, Bond R P) →
    ∃ a ∈ R, ∃ b ∈ R, a ^ n = x * b ∧ (∀ P ∈ t, b ∉ P)
end OAI.NumberTheory.RankCircuits.XL.Silk
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Lace -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K M N I J P Q m : Span F} {x y z f g t : F} {n : ℕ}


structure Lace (R : Span F) (n : ℕ) (W : Span F) (f : F) : Prop where
  box : Box R
  pos : 0 < n
  one : 1 ≤ W
  ne : f ≠ 0
  eqn : R / W ^ n = R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f))

variable {W : Span F}


def dart (R : Span F) (n : ℕ) (W : Span F) (f : F) : Span F :=
  (R / W) ^ n * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f⁻¹))

namespace Lace
variable (h : Lace R n W f)
include h

lemma pocket : Pocket R (R / W) := by
  focus (rename_i _ri0; exact (have _d0 := Weave.m_swap (Weave.s_div R W) W R (Weave.divMul R W); Pocket.mk (Weave.m_div R (Weave.s_div R W) (Weave.s_div R W) W R R (Weave.ident (Weave.s_div R W)) h.box.2 _d0) (Weave.forward (Weave.s_div R W) R (Weave.m_swap (Weave.s_one F) (Weave.s_div R W) R (Weave.m_pre (Weave.s_one F) (Weave.s_div R W) R W (Weave.backward (Weave.s_one F) W h.one) _d0)))))

lemma mem_colon : f ∈ R / W := by
  focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)); let _d1 := Weave.s_div R (Weave.s_pow W n); (fun h ↦ h_1 (Weave.memForward f (Weave.s_div R W) h)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (Weave.s_one F) (Weave.s_div R W) _d0 (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) _d0 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) _d0 R (Weave.backward (Weave.s_one F) R h.box.1) (Weave.ident _d0))) (Weave.m_pre _d0 (Weave.s_one F) (Weave.s_div R W) _d1 (Weave.backward _d0 _d1 (Weave.eqR _d1 _d0 h.eqn)) (Weave.m_div _d1 (Weave.s_one F) (Weave.s_div R W) W R (Weave.s_pow W n) (Weave.ident (Weave.s_div R W)) (Weave.divMul R (Weave.s_pow W n)) (Weave.backward W (Weave.s_pow W n) (le_self_pow₀ h.one (LT.lt.ne' h.pos))))))))

lemma mem : f ∈ R := h.pocket.le h.mem_colon

lemma le_frac : W ≤ frac R := by
  focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)); have _d1 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)); have _d2 := h.box; have _d3 := Box.safe_frac _d2; have _d4 := Weave.backward R (frac R) (Box.le_frac _d2); (fun h ↦ h_1 (Weave.forward W (frac R) h)) (Weave.m_swap (Weave.s_one F) W (frac R) (Weave.m_pre (Weave.s_one F) W (frac R) _d0 (Weave.backward (Weave.s_one F) _d0 (Weave.inv_ge f fun h_2 ↦ (fun h_3 ↦ h.ne ((Weave.van_iff f).mp (Weave.memForward f (Weave.s_zero F) h_3))) (Weave.memBackward f (Weave.s_zero F) ((Weave.van_iff f).mpr h_2)))) (Weave.m_prod _d0 W (frac R) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) R (Weave.ident _d0) (_d1 W R (Weave.s_div R W) (Weave.memBackward f (Weave.s_div R W) (mem_colon h)) (Weave.divMul R W)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) R (frac R) (frac R) (Weave.memBackward (Weave.inv f) (frac R) (Weave.safe_inv (frac R) f _d3 (Weave.memForward f (frac R) (_d1 (Weave.s_one F) (frac R) R (Weave.memBackward f R (mem h)) _d4)))) (Weave.m_swap R (frac R) (frac R) (Weave.m_pre R (frac R) (frac R) (frac R) _d4 _d3.1.2))))))))

lemma pow_le : (R / W) ^ n ≤ R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) := by
  rw [← h.eqn,Span.le_div,← mul_pow]
  focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul (Weave.s_div R W) W; let _d1 := Weave.s_pow _d0 n; have _d2 := h.box; (fun h ↦ h_1 (Weave.forward _d1 R h)) (Weave.m_swap (Weave.s_one F) _d1 R (Weave.m_pre (Weave.s_one F) _d1 R R (Weave.backward (Weave.s_one F) R _d2.1) (Weave.m_swap _d1 R R (Weave.m_diag _d1 R _d0 (Weave.powerDiag _d0 n) (Weave.m_pre _d0 R R R (Weave.m_prod _d0 (Weave.s_one F) R (Weave.s_div R W) W (Weave.s_div R W) (Weave.ident _d0) (Weave.m_refl (Weave.s_div R W)) (Weave.m_swap (Weave.s_div R W) W R (Weave.divMul R W))) _d2.2)))))))

lemma pocket_dart : Pocket R (dart R n W f) := by
  unfold dart
  focus (rename_i _ri0; exact (let _d0 := Weave.s_pow (Weave.s_div R W) n; let _d1 := Weave.s_mul _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)); have _d2 := Weave.m_prod _d1; let _d3 := Weave.ghost (Weave.s_div R W) n; let _d4 := Weave.s_mul _d3 (Weave.s_div R W); have _d5 := Weave.ident _d1; have _d6 := Weave.backward _d0; have _d7 := h.pos; have _d8 := Weave.ident _d4; let _d9 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)); let _d10 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)); Pocket.mk (Weave.m_swap _d1 R _d1 (_d2 R _d1 _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) _d4 _d5 (Weave.m_pre _d0 R _d4 _d4 (_d6 _d4 (Weave.splitLE (Weave.s_div R W) n _d7)) (Weave.m_prod' _d4 R _d4 (Weave.s_div R W) _d3 (Weave.s_div R W) _d8 (Weave.m_swap R (Weave.s_div R W) (Weave.s_div R W) (pocket h).1) _d8)) (Weave.m_swap _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) _d1 (Weave.m_pre _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) _d1 _d0 (Weave.backward _d4 _d0 (Weave.splitGE (Weave.s_div R W) n _d7)) _d5)))) (Weave.forward _d1 R (_d2 (Weave.s_one F) R _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) _d9 _d5 (_d6 _d9 (pow_le h)) (Weave.m_swap _d9 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) R (Weave.m_prod' _d9 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) R _d10 (Weave.ident _d9) (Weave.ident _d10) (Weave.m_swap _d10 R R (Weave.m_pre _d10 R R (Weave.s_one F) (Weave.backward _d10 (Weave.s_one F) (Weave.inv_le f)) (Weave.m_swap R (Weave.s_one F) R (Weave.m_refl R))))))))))

omit h in
lemma mem_dart (hx : x ∈ R / W) : x ^ n / f ∈ dart R n W f := by
  unfold dart
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.slash (Weave.pow x n) f; let _d1 := Weave.s_pow (Weave.s_div R W) n; let _d2 := Weave.s_mul _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)); let _d3 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) n; (fun h_1 ↦ h (Weave.memForward _d0 _d2 h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) _d1 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f))) (Weave.slash_atom (Weave.pow x n) f)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) (Weave.s_one F) _d1 _d3 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) _d3 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) _d3 (atom_pow x n))) (Weave.backward _d3 _d1 (Weave.powMono (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_div R W) n (Weave.forward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_div R W) (Weave.memBackward x (Weave.s_div R W) hx))))) (Weave.m_swap _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) _d2 (Weave.ident _d2)))))

lemma pay (hx : x ∈ R / W) : x ^ n / f ∈ R :=
  h.pocket_dart.le (mem_dart hx)

end Lace

lemma colon_pow_extract (one : 1 ≤ W) (d : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) * (M / W) ≤ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) * M) (n : ℕ) :
    (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x ^ n)) * (M / W ^ n) ≤ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y ^ n)) * M := by
  induction n with
  | zero => focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_div M (Weave.s_pow W 0); let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x 0)) _d0; let _d2 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y 0)) M; let _d3 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) 0; let _d4 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) 0; (fun h_1 ↦ h (Weave.forward _d1 _d2 h_1)) (Weave.m_pre _d1 (Weave.s_one F) _d2 M (Weave.m_prod _d1 (Weave.s_one F) M (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x 0)) _d0 (Weave.s_one F) (Weave.ident _d1) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x 0)) (Weave.s_one F) (Weave.s_one F) _d3 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x 0)) _d3 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x 0)) _d3 (atom_pow x 0))) (Weave.backward _d3 (Weave.s_one F) (Weave.eqL _d3 (Weave.s_one F) (Weave.powZeroEx (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)))))) (Weave.m_swap (Weave.s_one F) _d0 M (Weave.m_pre (Weave.s_one F) _d0 M (Weave.s_pow W 0) (Weave.backward (Weave.s_one F) (Weave.s_pow W 0) (Weave.eqR (Weave.s_pow W 0) (Weave.s_one F) (Weave.powZeroEx W))) (Weave.m_swap _d0 (Weave.s_pow W 0) M (Weave.divMul M (Weave.s_pow W 0)))))) (Weave.m_swap (Weave.s_one F) M _d2 (Weave.m_pre (Weave.s_one F) M _d2 _d4 (Weave.backward (Weave.s_one F) _d4 (Weave.eqR _d4 (Weave.s_one F) (Weave.powZeroEx (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))))) (Weave.m_pre _d4 M _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y 0)) (Weave.backward _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y 0)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y 0)) _d4 (atom_pow y 0))) (Weave.ident _d2)))))))
  | succ n ih =>
    have : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) * (M / W ^ (n+1)) ≤ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) * (M / W ^ n) := by
      focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d1 := Weave.s_pow W (n.add 1); let _d2 := Weave.s_div M _d1; let _d3 := _d0 _d2; let _d4 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); let _d5 := Weave.s_div M (Weave.s_pow W n); let _d6 := _d4 _d5; let _d7 := _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)); let _d8 := _d4 M; have _d9 := Weave.m_prod' _d3; have _d10 := Weave.ident _d3; have _d11 := Weave.m_div _d2; have _d12 := Weave.ident (Weave.s_div M W); have _d13 := Weave.ident _d5; have _d14 := Weave.divMul M _d1; have _d15 := Weave.eqR _d1 (Weave.s_mul (Weave.s_pow W n) (Weave.s_pow W 1)) (Weave.powAdd W n 1); have _d16 := Weave.backward W (Weave.s_pow W 1) (Weave.eqR (Weave.s_pow W 1) W (Weave.powOneEx W)); let _d17 := _d0 (Weave.s_div M W); have _d18 := Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_div M W) _d8 _d17 (Weave.ident _d17) (Weave.backward _d17 _d8 d); have _d19 := Weave.m_prod _d8; have _d20 := Weave.ident _d8; have _d21 := Weave.ident _d7; (fun h_1 ↦ h (Weave.forward _d3 _d6 h_1)) (Weave.m_swap (Weave.s_one F) _d3 _d6 (Weave.m_pre (Weave.s_one F) _d3 _d6 _d7 (Weave.backward (Weave.s_one F) _d7 (Weave.inv_ge y fun h_1 ↦ (fun h_2 ↦ (fun h_3 ↦ h (Weave.forward _d3 _d6 h_3)) (Weave.m_pre _d3 (Weave.s_one F) _d6 _d8 (_d9 (Weave.s_one F) _d8 _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_div M W) _d10 (_d11 (Weave.s_one F) (Weave.s_div M W) W M (Weave.s_pow W 1) _d12 (Weave.m_post _d2 (Weave.s_pow W 1) M _d5 (_d11 (Weave.s_pow W 1) _d5 (Weave.s_pow W n) M _d1 _d13 _d14 _d15) (Weave.m_swap (Weave.s_one F) _d5 M (Weave.m_pre (Weave.s_one F) _d5 M (Weave.s_pow W n) (Weave.backward (Weave.s_one F) (Weave.s_pow W n) (Weave.powOne W n (Weave.forward (Weave.s_one F) W (Weave.backward (Weave.s_one F) W one)))) (Weave.m_swap _d5 (Weave.s_pow W n) M (Weave.divMul M (Weave.s_pow W n)))))) _d16) _d18) (_d19 (Weave.s_one F) _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) M (Weave.s_zero F) _d20 h_2 (Weave.m_swap (Weave.s_zero F) M _d6 (Weave.m_zero M _d6))))) (Weave.memBackward y (Weave.s_zero F) ((Weave.van_iff y).mpr h_1)))) (Weave.m_prod' _d7 _d3 _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) _d5 _d21 (Weave.m_div (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)) _d3 _d5 (Weave.s_pow W n) M _d8 _d13 (Weave.m_swap _d8 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)) M (_d19 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)) M (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) M _d7 _d20 _d21 (Weave.m_swap _d7 M M (Weave.m_pre _d7 M M (Weave.s_one F) (Weave.backward _d7 (Weave.s_one F) (Weave.inv_le y)) (Weave.m_swap M (Weave.s_one F) M (Weave.m_refl M)))))) (Weave.m_swap _d3 (Weave.s_pow W n) _d8 (_d9 (Weave.s_pow W n) _d8 _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_div M W) _d10 (_d11 (Weave.s_pow W n) (Weave.s_div M W) W M _d1 _d12 _d14 (Weave.m_pre W (Weave.s_pow W n) _d1 (Weave.s_pow W 1) _d16 (Weave.m_swap (Weave.s_pow W n) (Weave.s_pow W 1) _d1 _d15))) _d18))) (Weave.ident _d6))))))
    focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_div M (Weave.s_pow W (n.add 1)); let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x (n.add 1))) _d0; let _d2 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y (n.add 1))) M; let _d3 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d4 := _d3 (n.add 1); let _d5 := _d3 1; let _d6 := _d3 n; let _d7 := Weave.s_div M (Weave.s_pow W n); let _d8 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) _d7; let _d9 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d0; let _d10 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n)) M; let _d11 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) _d7; let _d12 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); let _d13 := _d12 1; let _d14 := _d12 (n.add 1); let _d15 := _d12 n; (fun h_1 ↦ h (Weave.forward _d1 _d2 h_1)) (Weave.m_prod _d1 (Weave.s_one F) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x (n.add 1))) _d0 _d4 (Weave.ident _d1) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x (n.add 1))) _d4 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x (n.add 1))) _d4 (atom_pow x (n.add 1)))) (Weave.m_swap _d4 _d0 _d2 (Weave.m_prod' _d4 _d0 _d2 _d5 _d6 _d8 (Weave.eqL _d4 (Weave.s_mul _d6 _d5) (Weave.powAdd (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) n 1)) (Weave.m_pre _d5 _d0 _d8 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.backward _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.eqL _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.powOneEx (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x))))) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d0 _d8 _d9 (Weave.ident _d9) (Weave.backward _d9 _d8 this))) (Weave.m_swap _d8 _d6 _d2 (Weave.m_prod' _d8 _d6 _d2 _d7 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) _d10 (Weave.ident _d8) (Weave.m_post _d7 _d6 _d10 _d11 (Weave.m_swap _d6 _d7 _d11 (Weave.m_pre _d6 _d7 _d11 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) (Weave.backward _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) _d6 (atom_pow x n))) (Weave.ident _d11))) (Weave.backward _d11 _d10 ih)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) _d10 _d2 _d13 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) _d13 (Weave.eqR _d13 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.powOneEx (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))))) (Weave.m_swap _d10 _d13 _d2 (Weave.m_prod _d10 _d13 _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n)) M _d14 (Weave.ident _d10) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n)) _d13 _d14 _d15 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n)) _d15 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n)) _d15 (atom_pow y n))) (Weave.eqR _d14 (Weave.s_mul _d15 _d13) (Weave.powAdd (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) n 1))) (Weave.m_swap _d14 M _d2 (Weave.m_pre _d14 M _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y (n.add 1))) (Weave.backward _d14 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y (n.add 1))) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y (n.add 1))) _d14 (atom_pow y (n.add 1)))) (Weave.ident _d2)))))))))))))

lemma PrimeAt.nak (p : PrimeAt R P) (h : FG R M) (o : Over R N)
    (hx : x ∈ R) (g : x ∉ P) (le : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) * M ≤ N + P*M) :
    ∃ y ∈ R, y ∉ P ∧ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) * M ≤ N := by
  have l := p.local_loc
  have w := l.nak (h.loc p) (show Over (loc R P) (loc R P * N) by focus (rename_i _ri0; exact (let _d0 := Weave.s_mul (loc R P); let _d1 := _d0 N; have _d2 := Weave.ident _d1; Weave.m_swap _d1 (loc R P) _d1 (Weave.m_prod _d1 (loc R P) _d1 (loc R P) N (loc R P) _d2 (Local.prime l).1.2 (Weave.m_swap (loc R P) N _d1 _d2)))))
    (by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (loc R P); let _d1 := _d0 M; let _d2 := _d0 N; let _d3 := _d0 P; let _d4 := Weave.s_mul _d3 _d1; let _d5 := Weave.s_add _d2 _d4; have _d6 := Weave.ident _d1; have _d7 := Weave.m_swap (Weave.s_one F) M; have _d8 := Weave.m_pre (Weave.s_one F) M; let _d9 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d10 := _d9 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)); have _d11 := loc_unit p hx g; let _d12 := Weave.s_add N (Weave.s_mul P M); let _d13 := _d9 M; have _d14 := Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)); have _d15 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)); have _d16 := Weave.memBackward (Weave.inv x) (loc R P) _d11.3; have _d17 := Weave.ident _d2; have _d18 := Weave.backward _d2 _d5 (Weave.addLeft _d2 _d4); have _d19 := Local.prime l; have _d20 := Weave.ident _d4; have _d21 := Weave.m_swap _d3 _d1 _d4 _d20; have _d22 := Weave.backward _d4 _d5 (Weave.addRight _d2 _d4); have _d23 := Weave.m_swap (loc R P); (fun h_1 ↦ h (Weave.forward _d1 _d5 h_1)) (Weave.m_prod' _d1 (Weave.s_one F) _d5 M (loc R P) _d5 _d6 (_d7 _d5 (_d8 _d5 _d10 (Weave.backward (Weave.s_one F) _d10 (Weave.inv_ge x fun h ↦ (fun h ↦ _d11.1 ((Weave.van_iff x).mp (Weave.memForward x (Weave.s_zero F) h))) (Weave.memBackward x (Weave.s_zero F) ((Weave.van_iff x).mpr h)))) (Weave.m_prod _d10 M _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) _d12 (Weave.ident _d10) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) M _d12 _d13 (Weave.ident _d13) (Weave.backward _d13 _d12 le)) (Weave.m_swap _d12 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) _d5 (Weave.m_join _d12 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) _d5 N (Weave.s_mul P M) (Weave.ident _d12) (Weave.m_post N (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) _d5 _d2 (_d14 N _d2 (_d15 N _d2 (loc R P) _d16 _d17)) _d18) (Weave.m_prod (Weave.s_mul P M) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) _d5 P M _d3 (Weave.ident (Weave.s_mul P M)) (_d14 P _d3 (_d15 P _d3 (loc R P) _d16 (Weave.ident _d3))) (Weave.m_pre M _d3 _d5 _d1 (_d7 _d1 (_d8 _d1 (loc R P) (Weave.backward (Weave.s_one F) (loc R P) _d19.1.1) _d6)) (Weave.m_post _d1 _d3 _d5 _d4 _d21 _d22)))))))) (Weave.m_swap _d5 (loc R P) _d5 (Weave.m_join _d5 (loc R P) _d5 _d2 _d4 (Weave.ident _d5) (Weave.m_post _d2 (loc R P) _d5 _d2 (Weave.m_prod _d2 (loc R P) _d2 (loc R P) N (loc R P) _d17 _d19.1.2 (_d23 N _d2 _d17)) _d18) (Weave.m_post _d4 (loc R P) _d5 _d4 (Weave.m_prod _d4 (loc R P) _d4 _d3 _d1 _d3 _d20 (_d23 _d3 _d3 _d19.2.1) _d21) _d22)))))))
  have z : M ≤ den N (Silk.surround R P) := by
    rw [← p.loc_mul_eq_den o]
    focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (loc R P); let _d1 := _d0 N; let _d2 := _d0 M; (fun h_1 ↦ h (Weave.forward M _d1 h_1)) (Weave.m_pre M (Weave.s_one F) _d1 _d2 (Weave.m_swap (Weave.s_one F) M _d2 (Weave.m_pre (Weave.s_one F) M _d2 (loc R P) (Weave.backward (Weave.s_one F) (loc R P) (Local.prime l).1.1) (Weave.ident _d2))) (Weave.backward _d2 _d1 w))))
  obtain ⟨y,⟨a,b⟩,c⟩ := h.clear p.surround o z
  exact ⟨y,a,b,c⟩

namespace Lace
variable (h : Lace R n W f)
include h

lemma detect (p : PrimeAt R P)
    (hy : y ∈ R) (g : y ∉ P) (le : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) * (R / W) ≤ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) * R) :
    x ^ n / f ∉ P := by
  focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)); let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)); let _d2 := _d1 R; let _d3 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)); let _d4 := Weave.s_div R (Weave.s_pow W n); let _d5 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n)) _d4; let _d6 := Weave.slash (Weave.pow x n) f; (fun h ↦ PrimeAt.outside_pow p hy g n (Weave.memForward (Weave.pow y n) P h)) (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n)) P (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n)) P _d0 (Weave.backward (Weave.s_one F) _d0 (Weave.inv_ge f fun h_2 ↦ (fun h_3 ↦ h.ne ((Weave.van_iff f).mp (Weave.memForward f (Weave.s_zero F) h_3))) (Weave.memBackward f (Weave.s_zero F) ((Weave.van_iff f).mpr h_2)))) (Weave.m_prod _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n)) P (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) _d2 (Weave.ident _d0) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n)) _d2 _d3 (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) _d3 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) _d3 R (Weave.backward (Weave.s_one F) R p.1.1) (Weave.ident _d3))) (Weave.m_pre _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n)) _d2 _d4 (Weave.backward _d3 _d4 (Weave.eqR _d4 _d3 h.eqn)) (Weave.m_post _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n)) _d2 _d5 (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n)) _d4 _d5 (Weave.ident _d5)) (Weave.backward _d5 _d2 (colon_pow_extract h.one le n))))) (Weave.m_swap _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) P (Weave.m_prod _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) P (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) R P (Weave.ident _d2) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) P (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)) (_d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f))) (Weave.slash_atom (Weave.pow x n) f)) (Classical.byContradiction fun h ↦ h_1 fun h_2 ↦ h (Weave.memBackward _d6 P h_2))) p.2.1)))))))

lemma detect_mod (p : PrimeAt R P) (nr : Noeth R R)
    (hy : y ∈ R) (g : y ∉ P) (le : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) * (R / W) ≤ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) * R + P * (R / W)) :
    x ^ n / f ∉ P := by
  obtain ⟨_,d,v,w⟩ := p.nak (nr.small h.pocket.over h.pocket.le) (by focus (rename_i _ri0; exact (let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R; have _d1 := Weave.ident _d0; Weave.m_swap _d0 R _d0 (Weave.m_prod' _d0 R _d0 R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R _d1 nr.1 _d1)))) hy g le
  exact h.detect p d v w

lemma dart_witness (p : PrimeAt R P) (g : ¬dart R n W f ≤ P) :
    ∃ x ∈ R / W, x ^ n / f ∉ P := by
  obtain ⟨k,e⟩ : ∃ k, n = k+1 := Nat.exists_eq_succ_of_ne_zero h.pos.ne'
  subst n
  unfold dart at g
  rw [pow_succ',mul_assoc,Span.mul_le] at g
  push Not at g
  obtain ⟨x,y,hx,hy,v⟩ := g
  have r := h.pocket_dart.le
  unfold dart at r
  exact ⟨x,hx,h.detect p (by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_pow (Weave.s_div R W); let _d1 := _d0 (k.add 1); let _d2 := Weave.s_mul _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)); let _d3 := _d0 1; let _d4 := _d0 k; let _d5 := Weave.s_mul _d4; let _d6 := _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)); (fun h_1 ↦ h (Weave.memForward (Weave.times x y) R h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x y)) (Weave.s_one F) R _d2 (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x y)) (Weave.s_one F) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) _d3 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x y)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))) (atom_mul x y)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one F) _d3 (Weave.s_div R W) (Weave.memBackward x (Weave.s_div R W) hx) (Weave.backward (Weave.s_div R W) _d3 (Weave.eqR _d3 (Weave.s_div R W) (Weave.powOneEx (Weave.s_div R W))))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) _d3 _d2 _d6 (Weave.memBackward y _d6 hy) (Weave.m_prod _d6 _d3 _d2 _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) _d1 (Weave.ident _d6) (Weave.eqR _d1 (_d5 _d3) (Weave.powAdd (Weave.s_div R W) k 1)) (Weave.m_swap _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) _d2 (Weave.ident _d2))))) (Weave.backward _d2 R r))))) v (by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x y)) (Weave.s_div R W); let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d2 := _d1 R; let _d3 := Weave.s_pow (Weave.s_div R W); let _d4 := _d3 1; let _d5 := _d3 (k.add 1); let _d6 := Weave.s_mul _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)); let _d7 := _d3 k; let _d8 := Weave.s_mul _d7; let _d9 := _d8 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)); (fun h_1 ↦ h (Weave.forward _d0 _d2 h_1)) (Weave.m_prod' _d0 (Weave.s_one F) _d2 (Weave.s_div R W) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x y)) _d4 (Weave.ident _d0) (Weave.backward (Weave.s_div R W) _d4 (Weave.eqR _d4 (Weave.s_div R W) (Weave.powOneEx (Weave.s_div R W)))) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x y)) _d4 _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d6 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x y)) (_d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))) (atom_mul x y)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) _d4 _d6 _d9 (Weave.memBackward y _d9 hy) (Weave.m_prod _d9 _d4 _d6 _d7 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) _d5 (Weave.ident _d9) (Weave.eqR _d5 (_d8 _d4) (Weave.powAdd (Weave.s_div R W) k 1)) (Weave.m_swap _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) _d6 (Weave.ident _d6)))) (Weave.m_swap _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d2 (Weave.m_pre _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d2 R (Weave.backward _d6 R r) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R _d2 (Weave.ident _d2)))))))))⟩

lemma inf (k : Lace S n W f) : Lace (R ⊓ S) n W f where
  box := by focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ have _d0 := Weave.ident (Weave.s_inf R S); have _d1 := h.box; have _d2 := k.box; have _d3 := Weave.m_pre (Weave.s_inf R S); have _d4 := _d3 (Weave.s_inf R S); have _d5 := Weave.backward (Weave.s_inf R S); have _d6 := _d5 R (Weave.infLeft R S); have _d7 := Weave.m_swap (Weave.s_inf R S); have _d8 := _d5 S (Weave.infRight R S); (fun h ↦ h_1 (Box.mk (Weave.forward (Weave.s_one F) (Weave.s_inf R S) (Weave.m_meet (Weave.s_one F) (Weave.s_one F) (Weave.s_inf R S) R S _d0 (Weave.backward (Weave.s_one F) R _d1.1) (Weave.backward (Weave.s_one F) S _d2.1))) h)) (Weave.m_meet (Weave.s_inf R S) (Weave.s_inf R S) (Weave.s_inf R S) R S _d0 (_d4 R R _d6 (_d7 R R (_d3 R R R _d6 _d1.2))) (_d4 S S _d8 (_d7 S S (_d3 S S S _d8 _d2.2))))))
  pos := h.pos
  one := h.one
  ne := h.ne
  eqn := by focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_div (Weave.s_inf R S) (Weave.s_pow W n); let _d1 := Weave.s_mul (Weave.s_inf R S) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)); have _d2 := Weave.ident (Weave.s_inf R S); have _d3 := Weave.m_pre _d1 (Weave.s_pow W n); let _d4 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)); have _d5 := Weave.m_prod _d1 (Weave.s_one F); have _d6 := Weave.ident _d1; have _d7 := Weave.backward (Weave.s_inf R S); have _d8 := _d7 R (Weave.infLeft R S); have _d9 := Weave.ident _d4; let _d10 := Weave.s_div R (Weave.s_pow W n); have _d11 := h.eqn; let _d12 := Weave.s_mul S (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)); have _d13 := _d7 S (Weave.infRight R S); have _d14 := Weave.ident _d12; let _d15 := Weave.s_div S (Weave.s_pow W n); have _d16 := k.eqn; have _d17 := Weave.m_swap (Weave.s_one F) _d0; let _d18 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)); have _d19 := Weave.ident _d18; have _d20 := Weave.m_swap _d0; have _d21 := _d20 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)); have _d22 := Weave.m_pre _d0; have _d23 := _d22 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)); have _d24 := _d22 (Weave.s_one F); have _d25 := Weave.m_div (Weave.s_one F) _d0; have _d26 := Weave.m_swap (Weave.s_inf R S); have _d27 := _d26 (Weave.s_one F); have _d28 := _d20 (Weave.s_pow W n) (Weave.s_inf R S) (Weave.divMul (Weave.s_inf R S) (Weave.s_pow W n)); have _d29 := Weave.m_swap _d18; have _d30 := Weave.m_pre _d18; have _d31 := Weave.backward _d18 (Weave.s_one F) (Weave.inv_le f); (fun h ↦ h_1 (Weave.eqSpan _d0 _d1 (Weave.forward _d0 _d1 h) (Weave.forward _d1 _d0 (Weave.m_div _d1 (Weave.s_one F) _d0 (Weave.s_pow W n) (Weave.s_inf R S) (Weave.s_pow W n) (Weave.ident _d0) (Weave.m_meet _d1 (Weave.s_pow W n) (Weave.s_inf R S) R S _d2 (_d3 R _d4 (_d5 _d4 (Weave.s_inf R S) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) R _d6 _d8 (Weave.m_swap R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) _d4 _d9)) (Weave.m_pre _d4 (Weave.s_pow W n) R _d10 (Weave.backward _d4 _d10 (Weave.eqR _d10 _d4 _d11)) (Weave.divMul R (Weave.s_pow W n)))) (_d3 S _d12 (_d5 _d12 (Weave.s_inf R S) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) S _d6 _d13 (Weave.m_swap S (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) _d12 _d14)) (Weave.m_pre _d12 (Weave.s_pow W n) S _d15 (Weave.backward _d12 _d15 (Weave.eqR _d15 _d12 _d16)) (Weave.divMul S (Weave.s_pow W n))))) (Weave.m_refl (Weave.s_pow W n)))))) (_d17 _d1 (Weave.m_pre (Weave.s_one F) _d0 _d1 _d18 (Weave.backward (Weave.s_one F) _d18 (Weave.inv_ge f fun h_2 ↦ (fun h_3 ↦ h.ne ((Weave.van_iff f).mp (Weave.memForward f (Weave.s_zero F) h_3))) (Weave.memBackward f (Weave.s_zero F) ((Weave.van_iff f).mpr h_2)))) (Weave.m_prod' _d18 _d0 _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (Weave.s_inf R S) _d19 (Weave.m_meet (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) _d0 (Weave.s_inf R S) R S _d2 (_d21 R (_d23 R _d4 (_d24 _d4 _d10 (_d17 _d10 (_d25 _d10 (Weave.s_pow W n) R (Weave.s_inf R S) (Weave.ident _d10) (_d27 R _d8) _d28)) (Weave.backward _d10 _d4 (Weave.eqL _d10 _d4 _d11))) (Weave.m_prod' _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) R _d18 _d9 _d19 (_d29 R R (_d30 R R (Weave.s_one F) _d31 (Weave.m_swap R (Weave.s_one F) R (Weave.m_refl R))))))) (_d21 S (_d23 S _d12 (_d24 _d12 _d15 (_d17 _d15 (_d25 _d15 (Weave.s_pow W n) S (Weave.s_inf R S) (Weave.ident _d15) (_d27 S _d13) _d28)) (Weave.backward _d15 _d12 (Weave.eqL _d15 _d12 _d16))) (Weave.m_prod' _d12 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) S (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) S _d18 _d14 _d19 (_d29 S S (_d30 S S (Weave.s_one F) _d31 (Weave.m_swap S (Weave.s_one F) S (Weave.m_refl S)))))))) (_d26 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) _d1 _d6))))))

omit h in
lemma of_unit (r : Box R) (hn : 0 < n) (one : 1 ≤ W) (le : W ≤ R) (u : UnitAt R f) :
    Lace R n W f :=
  ⟨r,hn,one,u.ne,by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_div R (Weave.s_pow W n); let _d1 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)); have _d2 := Weave.m_swap (Weave.s_one F) _d0; have _d3 := Weave.m_pre (Weave.s_one F) _d0; let _d4 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)); have _d5 := Weave.ident _d1; have _d6 := Weave.m_swap R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) _d1 _d5; have _d7 := Weave.m_swap _d0; (fun h_1 ↦ h (Weave.eqSpan _d0 _d1 (Weave.forward _d0 _d1 (_d2 _d1 (_d3 _d1 _d1 (Weave.m_pre (Weave.s_one F) (Weave.s_one F) _d1 _d4 (Weave.backward (Weave.s_one F) _d4 (Weave.inv_ge f fun h ↦ (fun h ↦ u.1 ((Weave.van_iff f).mp (Weave.memForward f (Weave.s_zero F) h))) (Weave.memBackward f (Weave.s_zero F) ((Weave.van_iff f).mpr h)))) (Weave.m_prod' _d4 (Weave.s_one F) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) R (Weave.ident _d4) (Weave.memBackward (Weave.inv f) R u.3) _d6)) (_d7 _d1 _d1 (Weave.m_pre _d0 _d1 _d1 R (_d2 R (_d3 R (Weave.s_pow W n) (Weave.backward (Weave.s_one F) (Weave.s_pow W n) (Weave.powOne W n (Weave.forward (Weave.s_one F) W (Weave.backward (Weave.s_one F) W one)))) (_d7 (Weave.s_pow W n) R (Weave.divMul R (Weave.s_pow W n))))) (Weave.m_swap _d1 R _d1 (Weave.m_prod _d1 R _d1 R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) R _d5 r.2 _d6))))))) (Weave.forward _d1 _d0 h_1))) (Weave.m_pre _d1 (Weave.s_one F) _d0 R (Weave.m_prod' _d1 (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) R R _d5 (Weave.memBackward f R u.2) r.2) (Weave.m_div R (Weave.s_one F) _d0 (Weave.s_pow W n) R (Weave.s_pow W n) (Weave.ident _d0) (Weave.m_swap (Weave.s_pow W n) R R (Weave.m_diag (Weave.s_pow W n) R W (Weave.powerDiag W n) (Weave.m_pre W R R R (Weave.backward W R le) r.2))) (Weave.m_refl (Weave.s_pow W n))))))⟩

lemma adjust {U : Span F} (one : 1 ≤ U) (w : R*U = R*W) (e : R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g)) = R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f))) :
    Lace R n U g ∧ dart R n U g = dart R n W f := by
  have r := h.box
  have hn := h.pos
  have ng : g ≠ 0 := by focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)); let _d1 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g)); (fun h_2 ↦ h.ne ((Weave.van_iff f).mp (Weave.memForward f (Weave.s_zero F) h_2))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (Weave.s_one F) (Weave.s_zero F) _d0 (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) _d0 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) _d0 R (Weave.backward (Weave.s_one F) R r.1) (Weave.ident _d0))) (Weave.m_pre _d0 (Weave.s_one F) (Weave.s_zero F) _d1 (Weave.backward _d0 _d1 (Weave.eqR _d1 _d0 e)) (Weave.m_prod' _d1 (Weave.s_one F) (Weave.s_zero F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g)) R (Weave.s_zero F) (Weave.ident _d1) (Classical.byContradiction fun h ↦ h_1 fun h_2 ↦ h (Weave.memBackward g (Weave.s_zero F) ((Weave.van_iff g).mpr h_2))) (Weave.m_swap (Weave.s_zero F) R (Weave.s_zero F) (Weave.m_zero R (Weave.s_zero F))))))))
  refine ⟨⟨r,hn,one,ng,?_⟩,?_⟩
  · have a := congrArg (· ^ n) w
    rw [mul_pow,mul_pow] at a
    focus (rename_i _ri0; exact (let _d0 := Weave.s_div R (Weave.s_pow U n); let _d1 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g)); let _d2 := Weave.s_div R (Weave.s_pow W n); let _d3 := Weave.s_mul (Weave.s_pow R n); let _d4 := _d3 (Weave.s_pow U n); have _d5 := Weave.ident _d4; have _d6 := Weave.m_diag (Weave.s_pow R n) R R (Weave.powerDiag R n) r.2; let _d7 := _d3 (Weave.s_pow W n); have _d8 := Weave.backward (Weave.s_one F) (Weave.s_pow R n) (Weave.powOne R n (Weave.forward (Weave.s_one F) R (Weave.backward (Weave.s_one F) R r.1))); have _d9 := Weave.ident _d7; let _d10 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)); have _d11 := h.eqn; have _d12 := Weave.backward _d10; Weave.eqSpan _d0 _d1 (Weave.forward _d0 _d1 (Weave.m_pre _d0 (Weave.s_one F) _d1 _d2 (Weave.m_div _d0 (Weave.s_one F) _d2 (Weave.s_pow W n) R _d4 (Weave.ident _d2) (Weave.m_swap _d4 _d0 R (Weave.m_prod' _d4 _d0 R (Weave.s_pow U n) (Weave.s_pow R n) R _d5 (Weave.m_swap _d0 (Weave.s_pow U n) R (Weave.divMul R (Weave.s_pow U n))) _d6)) (Weave.m_pre (Weave.s_pow W n) (Weave.s_one F) _d4 _d7 (Weave.m_swap (Weave.s_one F) (Weave.s_pow W n) _d7 (Weave.m_pre (Weave.s_one F) (Weave.s_pow W n) _d7 (Weave.s_pow R n) _d8 _d9)) (Weave.backward _d7 _d4 (Weave.eqR _d4 _d7 a)))) (Weave.m_pre _d2 (Weave.s_one F) _d1 _d10 (Weave.backward _d2 _d10 (Weave.eqL _d2 _d10 _d11)) (_d12 _d1 (Weave.eqR _d1 _d10 e))))) (Weave.forward _d1 _d0 (Weave.m_pre _d1 (Weave.s_one F) _d0 _d10 (Weave.backward _d1 _d10 (Weave.eqL _d1 _d10 e)) (Weave.m_div _d10 (Weave.s_one F) _d0 (Weave.s_pow U n) R _d7 (Weave.ident _d0) (Weave.m_swap _d7 _d10 R (Weave.m_prod' _d7 _d10 R (Weave.s_pow W n) (Weave.s_pow R n) R _d9 (Weave.m_swap _d10 (Weave.s_pow W n) R (Weave.m_pre _d10 (Weave.s_pow W n) R _d2 (_d12 _d2 (Weave.eqR _d2 _d10 _d11)) (Weave.divMul R (Weave.s_pow W n)))) _d6)) (Weave.m_pre (Weave.s_pow U n) (Weave.s_one F) _d7 _d4 (Weave.m_swap (Weave.s_one F) (Weave.s_pow U n) _d4 (Weave.m_pre (Weave.s_one F) (Weave.s_pow U n) _d4 (Weave.s_pow R n) _d8 _d5)) (Weave.backward _d4 _d7 (Weave.eqL _d4 _d7 a))))))))
  · unfold dart
    rw [show R / U = R / W by focus (rename_i _ri0; exact (have _d0 := Weave.m_swap (Weave.s_mul R W); have _d1 := Weave.ident (Weave.s_mul R U); have _d2 := Weave.backward (Weave.s_one F) R r.1; have _d3 := Weave.ident (Weave.s_mul R W); Weave.eqSpan (Weave.s_div R U) (Weave.s_div R W) (Weave.forward (Weave.s_div R U) (Weave.s_div R W) (Weave.m_div (Weave.s_div R U) (Weave.s_one F) (Weave.s_div R W) W R (Weave.s_mul R W) (Weave.ident (Weave.s_div R W)) (_d0 (Weave.s_div R U) R (Weave.m_pre (Weave.s_mul R W) (Weave.s_div R U) R (Weave.s_mul R U) (Weave.backward (Weave.s_mul R W) (Weave.s_mul R U) (Weave.eqR (Weave.s_mul R U) (Weave.s_mul R W) w)) (Weave.m_prod' (Weave.s_mul R U) (Weave.s_div R U) R U R R _d1 (Weave.m_swap (Weave.s_div R U) U R (Weave.divMul R U)) r.2))) (Weave.m_swap (Weave.s_one F) W (Weave.s_mul R W) (Weave.m_pre (Weave.s_one F) W (Weave.s_mul R W) R _d2 _d3)))) (Weave.forward (Weave.s_div R W) (Weave.s_div R U) (Weave.m_div (Weave.s_div R W) (Weave.s_one F) (Weave.s_div R U) U R (Weave.s_mul R W) (Weave.ident (Weave.s_div R U)) (_d0 (Weave.s_div R W) R (Weave.m_prod' (Weave.s_mul R W) (Weave.s_div R W) R W R R _d3 (Weave.m_swap (Weave.s_div R W) W R (Weave.divMul R W)) r.2)) (Weave.m_pre U (Weave.s_one F) (Weave.s_mul R W) (Weave.s_mul R U) (Weave.m_swap (Weave.s_one F) U (Weave.s_mul R U) (Weave.m_pre (Weave.s_one F) U (Weave.s_mul R U) R _d2 _d1)) (Weave.backward (Weave.s_mul R U) (Weave.s_mul R W) (Weave.eqL (Weave.s_mul R U) (Weave.s_mul R W) w)))))))]
    focus (rename_i _ri0; exact (let _d0 := Weave.s_pow (Weave.s_div R W) n; let _d1 := Weave.s_mul _d0; let _d2 := _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv g)); let _d3 := _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)); let _d4 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)); let _d5 := Weave.ghost (Weave.s_div R W) n; let _d6 := Weave.s_mul _d5 (Weave.s_div R W); have _d7 := Weave.ident _d4; have _d8 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)); let _d9 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g)); let _d10 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)); have _d11 := Weave.backward (Weave.s_one F) R r.1; have _d12 := Weave.ident _d10; have _d13 := Weave.ident _d9; let _d14 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv g)); have _d15 := Weave.ident _d2; have _d16 := Weave.ident _d14; have _d17 := Weave.m_swap _d0 (Weave.s_one F) _d6 (Weave.backward _d0 _d6 (Weave.splitLE (Weave.s_div R W) n hn)); have _d18 := Weave.m_swap _d6; have _d19 := Weave.ident _d6; have _d20 := _d18 R _d6 (Weave.m_prod' _d6 R _d6 (Weave.s_div R W) _d5 (Weave.s_div R W) _d19 (Weave.m_swap R (Weave.s_div R W) (Weave.s_div R W) (Weave.m_div R (Weave.s_div R W) (Weave.s_div R W) W R R (Weave.ident (Weave.s_div R W)) r.2 (Weave.m_swap (Weave.s_div R W) W R (Weave.divMul R W)))) _d19); have _d21 := Weave.m_pre _d6; have _d22 := Weave.backward _d6 _d0 (Weave.splitGE (Weave.s_div R W) n hn); have _d23 := Weave.ident _d3; have _d24 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g)); Weave.eqSpan _d2 _d3 (Weave.forward _d2 _d3 (Weave.m_swap (Weave.s_one F) _d2 _d3 (Weave.m_pre (Weave.s_one F) _d2 _d3 _d4 (Weave.backward (Weave.s_one F) _d4 (Weave.inv_ge f fun h_1 ↦ (fun h_2 ↦ h.ne ((Weave.van_iff f).mp (Weave.memForward f (Weave.s_zero F) h_2))) (Weave.memBackward f (Weave.s_zero F) ((Weave.van_iff f).mpr h_1)))) (Weave.m_prod _d4 _d2 _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) _d6 _d7 (_d8 _d2 _d6 _d9 (_d8 (Weave.s_one F) _d9 _d10 (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) _d10 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) _d10 R _d11 _d12)) (Weave.backward _d10 _d9 (Weave.eqR _d9 _d10 e))) (Weave.m_prod' _d9 _d2 _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g)) R _d6 _d13 (Weave.m_swap _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g)) _d6 (Weave.m_prod' _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g)) _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv g)) _d0 _d14 _d15 (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv g)) _d14 _d16) (Weave.m_swap _d14 _d0 _d6 (Weave.m_pre _d14 _d0 _d6 (Weave.s_one F) (Weave.backward _d14 (Weave.s_one F) (Weave.inv_le g)) _d17)))) _d20)) (_d18 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) _d3 (_d21 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) _d3 _d0 _d22 _d23)))))) (Weave.forward _d3 _d2 (Weave.m_swap (Weave.s_one F) _d3 _d2 (Weave.m_pre (Weave.s_one F) _d3 _d2 _d14 (Weave.backward (Weave.s_one F) _d14 (Weave.inv_ge g fun h ↦ (fun h ↦ ng ((Weave.van_iff g).mp (Weave.memForward g (Weave.s_zero F) h))) (Weave.memBackward g (Weave.s_zero F) ((Weave.van_iff g).mpr h)))) (Weave.m_prod _d14 _d3 _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv g)) _d6 _d16 (_d24 _d3 _d6 _d10 (_d24 (Weave.s_one F) _d10 _d9 (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g)) _d9 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g)) _d9 R _d11 _d13)) (Weave.backward _d9 _d10 (Weave.eqL _d9 _d10 e))) (Weave.m_prod' _d10 _d3 _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) R _d6 _d12 (Weave.m_swap _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) _d6 (Weave.m_prod' _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) _d0 _d4 _d23 (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) _d4 _d7) (Weave.m_swap _d4 _d0 _d6 (Weave.m_pre _d4 _d0 _d6 (Weave.s_one F) (Weave.backward _d4 (Weave.s_one F) (Weave.inv_le f)) _d17)))) _d20)) (_d18 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv g)) _d2 (_d21 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv g)) _d2 _d0 _d22 _d15))))))))

lemma extend (s : Box S) (le : R ≤ S)
    (flat : ∀ k : ℕ, S / W ^ k = S * (R / W ^ k)) :
    Lace S n W f ∧ dart S n W f = S * dart R n W f := by
  refine ⟨⟨s,h.pos,h.one,h.ne,by focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_div S (Weave.s_pow W n); let _d1 := Weave.s_mul S (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)); let _d2 := Weave.s_div R (Weave.s_pow W n); let _d3 := Weave.s_mul S _d2; let _d4 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)); have _d5 := Weave.ident _d1; have _d6 := Weave.ident _d4; have _d7 := Weave.m_swap _d4 S; have _d8 := Weave.m_pre _d4 S; have _d9 := h.eqn; have _d10 := Weave.ident _d3; have _d11 := Weave.m_swap S (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) _d1 _d5; (fun h_2 ↦ h_1 (Weave.eqSpan _d0 _d1 (Weave.forward _d0 _d1 h_2) (Weave.forward _d1 _d0 (Weave.m_pre _d1 (Weave.s_one F) _d0 _d3 (Weave.m_prod' _d1 (Weave.s_one F) _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) S _d4 _d5 (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) _d4 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) _d4 R (Weave.backward (Weave.s_one F) R h.box.1) _d6)) (_d7 _d3 (_d8 _d3 _d2 (Weave.backward _d4 _d2 (Weave.eqR _d2 _d4 _d9)) (Weave.m_swap S _d2 _d3 _d10)))) (Weave.backward _d3 _d0 (Weave.eqR _d0 _d3 (flat n))))))) (Weave.m_pre _d0 (Weave.s_one F) _d1 _d3 (Weave.backward _d0 _d3 (Weave.eqL _d0 _d3 (flat n))) (Weave.m_prod' _d3 (Weave.s_one F) _d1 _d2 S _d4 _d10 (Weave.backward _d2 _d4 (Weave.eqL _d2 _d4 _d9)) (_d7 _d1 (_d8 _d1 _d1 (Weave.m_prod _d4 (Weave.s_one F) _d1 R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) S _d6 (Weave.backward R S le) _d11) (Weave.m_prod _d1 S _d1 S (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) S _d5 s.2 _d11)))))))⟩,?_⟩
  unfold dart
  rw [show S / W = S * (R / W) by simpa using flat 1, mul_pow]
  focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_pow (Weave.s_div R W) n; let _d1 := Weave.s_mul (Weave.s_pow S n) _d0; let _d2 := Weave.s_mul _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)); let _d3 := Weave.s_mul _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)); let _d4 := Weave.s_mul S _d3; have _d5 := Weave.m_prod _d4; let _d6 := Weave.s_mul (Weave.ghost S n) S; have _d7 := Weave.ident _d4; have _d8 := Weave.backward (Weave.s_one F) S s.1; have _d9 := h.pos; have _d10 := Weave.ident _d6; have _d11 := Weave.ident _d3; have _d12 := Weave.ident _d1; have _d13 := Weave.m_swap _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)); have _d14 := Weave.ident _d2; (fun h ↦ h_1 (Weave.eqSpan _d2 _d4 (Weave.forward _d2 _d4 h) (Weave.forward _d4 _d2 (_d5 (Weave.s_one F) _d2 S _d3 _d6 _d7 (Weave.m_swap (Weave.s_one F) S _d6 (Weave.m_pre (Weave.s_one F) S _d6 _d6 (Weave.m_pre (Weave.s_one F) (Weave.s_one F) _d6 (Weave.s_pow S n) (Weave.backward (Weave.s_one F) (Weave.s_pow S n) (Weave.powOne S n (Weave.forward (Weave.s_one F) S _d8))) (Weave.backward (Weave.s_pow S n) _d6 (Weave.splitLE S n _d9))) (Weave.m_prod' _d6 S _d6 S (Weave.ghost S n) S _d10 s.2 _d10))) (Weave.m_prod _d3 _d6 _d2 _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) _d1 _d11 (Weave.m_swap _d6 _d0 _d1 (Weave.m_pre _d6 _d0 _d1 (Weave.s_pow S n) (Weave.backward _d6 (Weave.s_pow S n) (Weave.splitGE S n _d9)) _d12)) (_d13 _d2 _d14)))))) (Weave.m_prod _d2 (Weave.s_one F) _d4 _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) _d1 _d14 (Weave.m_refl _d1) (_d13 _d4 (Weave.m_prod' _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) _d4 _d0 (Weave.s_pow S n) _d4 _d12 (Weave.m_post _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) _d4 _d3 _d11 (Weave.m_swap (Weave.s_one F) _d3 _d4 (Weave.m_pre (Weave.s_one F) _d3 _d4 S _d8 _d7))) (Weave.m_diag (Weave.s_pow S n) _d4 S (Weave.powerDiag S n) (Weave.m_swap _d4 S _d4 (_d5 S _d4 S _d3 S _d7 s.2 (Weave.m_swap S _d3 _d4 _d7)))))))))

end Lace

lemma dart_mono (le : R ≤ S) : dart R n W f ≤ dart S n W f := by
  unfold dart
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_pow (Weave.s_div R W) n; let _d1 := Weave.s_mul _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)); let _d2 := Weave.s_pow (Weave.s_div S W) n; let _d3 := Weave.s_mul _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)); (fun h_1 ↦ h (Weave.forward _d1 _d3 h_1)) (Weave.m_prod _d1 (Weave.s_one F) _d3 _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) _d2 (Weave.ident _d1) (Weave.backward _d0 _d2 (Weave.powMono (Weave.s_div R W) (Weave.s_div S W) n (Weave.forward (Weave.s_div R W) (Weave.s_div S W) (Weave.m_swap (Weave.s_one F) (Weave.s_div R W) (Weave.s_div S W) (Weave.m_div (Weave.s_one F) (Weave.s_div R W) (Weave.s_div S W) W S R (Weave.ident (Weave.s_div S W)) (Weave.m_swap R (Weave.s_one F) S (Weave.backward R S le)) (Weave.m_swap (Weave.s_div R W) W R (Weave.divMul R W))))))) (Weave.m_swap _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) _d3 (Weave.ident _d3)))))

end OAI.NumberTheory.RankCircuits.XL.Silk
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Twist -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K M N I J P Q m : Span F} {x y z f g t : F} {n : ℕ}

structure Twist where
  count : ℕ
  index : ℕ → ℕ

def Twist.run (w : Twist) (σ : F ≃+* F) (x : F) : F :=
  ∏ i ∈ Finset.range w.count, (σ ^ (w.index i)) x






def Unlaces (R m : Span F) (σ : F ≃+* F) (n : ℕ) (w : Twist) : Prop :=
  ∀ ⦃x y f⦄, Lace R n (1 + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x))) f → Lace R n (1 + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))) (w.run σ f) →
    ¬dart R n (1 + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))) (w.run σ f) ≤ m


def Burns (R : Span F) (σ : F ≃+* F) (n : ℕ) (w : Twist) : Prop :=
  ∀ ⦃f⦄, f ∈ R → f ≠ 0 → CutPower R n f →
    ∃ x ∈ R, x ^ n = w.run σ f

namespace Twist
variable {H : Type*} [Field H]
variable {b : H} {σ : F ≃+* F} {τ : H ≃+* H}

def norm (r : ℕ) : Twist := ⟨r,id⟩
def scalar (n : ℕ) : Twist := ⟨n,fun i => if i=0 then 1 else 0⟩

lemma scalar_eq (hn : 0 < n) (σ : F ≃+* F) (nx : x ≠ 0) :
    (scalar n).run σ x = (σ x / x) * x ^ n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [scalar,run,Finset.prod_range_succ',pow_succ',←mul_assoc, nx]
  rw [mul_comm]

lemma burns_scalar (hn : 0 < n) (h : ∀ x ∈ R, σ x = x) :
    Burns R σ n (scalar n) :=
  fun f hf nf _ => ⟨f,hf,by rw [scalar_eq hn σ nf,h f hf,div_self nf,one_mul]⟩

variable (w : Twist)

lemma rel (D : F → H → Prop)
    (one : D 1 1) (mul : ∀ ⦃x b y c⦄, D x b → D y c → D (x*y) (b*c))
    (act : ∀ ⦃x b⦄, D x b → D (σ x) (τ b))
    (h : D x b) : D (w.run σ x) (w.run τ b) := by
  have iterate (k : ℕ) : D ((σ ^ k) x) ((τ ^ k) b) := by
    induction k with
    | zero => simpa
    | succ k ih => rw [pow_succ',pow_succ']; exact act ih
  unfold run
  induction w.count with
  | zero => simpa
  | succ i ih =>
    rw [Finset.prod_range_succ,Finset.prod_range_succ]
    exact mul ih (iterate _)

lemma mem (r : Box R) (act : ∀ x ∈ R, σ x ∈ R) (hx : x ∈ R) :
    w.run σ x ∈ R :=
  w.rel (τ := σ) (b := x) (fun y _ => y ∈ R) r.one_mem
    (fun _ _ _ _ => r.mul_mem) (fun _ _ => act _) hx

lemma ne (σ : F ≃+* F) (nx : x ≠ 0) : w.run σ x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => (map_ne_zero _).mpr nx

lemma shift (σ : F ≃+* F) (x y : F) (n : ℕ) :
    w.run σ (x * y ^ n) = w.run σ x * w.run σ y ^ n := by
  simp only [run,map_mul,map_pow,Finset.prod_mul_distrib,Finset.prod_pow]

lemma map (φ : F →+* H) (e : ∀ x, φ (σ x) = τ (φ x)) (x : F) :
    φ (w.run σ x) = w.run τ (φ x) :=
  w.rel (fun y b => φ y = b)
    (map_one φ) (fun _ _ _ _ a b => by rw [map_mul,a,b]) (fun _ _ a => by rw [e,a]) rfl

end Twist

end OAI.NumberTheory.RankCircuits.XL.Silk
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Air -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K M N I J P Q m : Span F} {x y z f g t : F} {n : ℕ}

variable {H : Type*} [Field H] {b : H}
variable {Φ : Type*} [FunLike Φ F H] [RingHomClass Φ F H] (φ : Φ)

lemma box_top : Box (⊤ : Span F) :=
  ⟨le_top,le_top⟩


def air : Span F →+* Span H where
  toFun := send φ
  map_zero' := (box_top.onRing φ).send_zero
  map_one' := (box_top.onRing φ).send_one
  map_add' _ _ := (box_top.onRing φ).send_add le_top le_top
  map_mul' _ _ := (box_top.onRing φ).send_mul le_top le_top

lemma air_atom (x : F) : air φ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) = (OAI.NumberTheory.RankCircuits.XL.Silk.atom (φ x)) :=
  (box_top.onRing φ).send_atom (atom_le.mp le_top)

lemma mem_air : b ∈ air φ M ↔ ∃ x ∈ M, φ x = b :=
  (box_top.onRing φ).send_mem le_top

lemma air_mem : φ x ∈ air φ M ↔ x ∈ M := by
  have h : Function.Injective φ := (RingHomClass.toRingHom φ).injective
  simp [mem_air,h.eq_iff]

lemma air_le : air φ M ≤ air φ N ↔ M ≤ N :=
  ⟨fun g _ hx => (air_mem φ).mp (g ((air_mem φ).mpr hx)), send_mono φ⟩

lemma air_eq : air φ M = air φ N ↔ M = N := by
  simp only [le_antisymm_iff,air_le]

lemma air_div (one : 1 ≤ N) : air φ (M / N) = air φ M / air φ N := by
  refine le_antisymm (Span.le_div.mpr ?_) (fun z hz => ?_)
  · rw [← map_mul, air_le]
    focus (rename_i _ri0 _ _ _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (Weave.s_div M N) N; (fun h_1 ↦ h (Weave.forward _d0 M h_1)) (Weave.m_prod _d0 (Weave.s_one F) M (Weave.s_div M N) N (Weave.s_div M N) (Weave.ident _d0) (Weave.m_refl (Weave.s_div M N)) (Weave.m_swap (Weave.s_div M N) N M (Weave.divMul M N)))))
  · have hz' : z ∈ air φ M := by
      have : 1 ≤ air φ N := (map_one (air φ)) ▸ (air_le φ).mpr one
      focus (rename_i _ri0 _ri1 _ri2 _ri3; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_div (DFunLike.coe (air φ) M) (DFunLike.coe (air φ) N); (fun h_1 ↦ h (Weave.memForward z (DFunLike.coe (air φ) M) h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) (Weave.s_one H) (DFunLike.coe (air φ) M) _d0 (Weave.memBackward z _d0 hz) (Weave.m_swap (Weave.s_one H) _d0 (DFunLike.coe (air φ) M) (Weave.m_pre (Weave.s_one H) _d0 (DFunLike.coe (air φ) M) (DFunLike.coe (air φ) N) (Weave.backward (Weave.s_one H) (DFunLike.coe (air φ) N) this) (Weave.m_swap _d0 (DFunLike.coe (air φ) N) (DFunLike.coe (air φ) M) (Weave.divMul (DFunLike.coe (air φ) M) (DFunLike.coe (air φ) N))))))))
    obtain ⟨x,_,rfl⟩ := (mem_air φ).mp hz'
    rw [air_mem, ← atom_le, Span.le_div, ← air_le φ, map_mul,air_atom]
    focus (rename_i _ri0 _ri1 _ri2 _ri3 _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe φ x)) (DFunLike.coe (air φ) N); let _d1 := Weave.s_div (DFunLike.coe (air φ) M) (DFunLike.coe (air φ) N); (fun h_1 ↦ h (Weave.forward _d0 (DFunLike.coe (air φ) M) h_1)) (Weave.m_prod _d0 (Weave.s_one H) (DFunLike.coe (air φ) M) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe φ x)) (DFunLike.coe (air φ) N) _d1 (Weave.ident _d0) (Weave.memBackward (DFunLike.coe φ x) _d1 hz) (Weave.m_swap _d1 (DFunLike.coe (air φ) N) (DFunLike.coe (air φ) M) (Weave.divMul (DFunLike.coe (air φ) M) (DFunLike.coe (air φ) N))))))

lemma Box.air_box (r : Box R) : Box (air φ R) :=
  (r.onRing φ).box_send

lemma Pocket.air_pocket (p : Pocket R I) : Pocket (air φ R) (air φ I) := by
  refine ⟨?_, (air_le φ).mpr p.le⟩
  rw [Over,←map_mul,air_le]; exact p.over

lemma Safe.air_safe (s : Safe K) : Safe (air φ K) :=
  (s.box.onRing φ).safe_send s

lemma UnitAt.air_unit (u : UnitAt R x) : UnitAt (air φ R) (φ x) :=
  ⟨(map_ne_zero _).mpr u.ne,
    (air_mem φ).mpr u.mem,
    by rw [← map_inv₀, air_mem]; exact u.inv_mem⟩

lemma Local.air_local (l : Local R m) : Local (air φ R) (air φ m) where
  box := l.box.air_box φ
  pocket := l.pocket.air_pocket φ
  proper := by rw [← map_one (air φ), air_le]; exact l.proper
  inv y hy g := by
    obtain ⟨x,hx,rfl⟩ := (mem_air φ).mp hy
    rw [air_mem] at g
    rw [← map_inv₀, air_mem]
    exact l.inv hx g

lemma PrimeAt.air_prime (p : PrimeAt R P) : PrimeAt (air φ R) (air φ P) where
  box := p.box.air_box φ
  pocket := p.pocket.air_pocket φ
  proper := by rw [← map_one (air φ), air_le]; exact p.proper
  prime _ _ hx hy := by
    obtain ⟨x,xr,rfl⟩ := (mem_air φ).mp hx
    obtain ⟨y,yr,rfl⟩ := (mem_air φ).mp hy
    rw [← map_mul,air_mem,air_mem,air_mem]
    exact p.prime xr yr

lemma Box.air_noeth (r : Box R) (h : Noeth R R) : Noeth (air φ R) (air φ R) :=
  (r.onRing φ).noeth_send h

lemma Lace.air_lace (h : Lace R n M f) :
    Lace (air φ R) n (air φ M) (φ f) where
  box := h.box.air_box φ
  pos := h.pos
  one := by rw [←map_one (air φ),air_le]; exact h.one
  ne := (map_ne_zero _).mpr h.ne
  eqn := by rw [←map_pow, ←air_div φ (one_le_pow₀ h.one),h.eqn,map_mul,air_atom]

lemma air_dart (one : 1 ≤ M) :
    air φ (dart R n M f) = dart (air φ R) n (air φ M) (φ f) := by
  rw [dart,map_mul,map_pow,air_div φ one,air_atom,map_inv₀,dart]

lemma Unlaces.of_air {φ : F →+* H} {σ : F ≃+* F} {τ : H ≃+* H} {w : Twist}
    (eqv : ∀ x, φ (σ x) = τ (φ x))
    (u : Unlaces (air φ R) (air φ m) τ n w) :
    Unlaces R m σ n w := by
  intro x y f h g
  rw [← air_le φ, air_dart φ g.one,w.map φ eqv,map_add,map_one,air_atom]
  have h' := h.air_lace φ
  have g' := g.air_lace φ
  rw [map_add,map_one,air_atom] at h' g'
  rw [w.map φ eqv] at g'
  exact u h' g'

lemma Bond.air_bond (b : Bond R P) : Bond (air φ R) (air φ P) := by
  refine ⟨b.prime.air_prime φ, fun h => b.pulse ((air_le φ).mp (le_trans ?_ h))⟩
  rw [Span.le_div, ←map_mul,air_le]
  focus (rename_i _ri0 _ _ _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (Weave.s_div R P) P; (fun h_1 ↦ h (Weave.forward _d0 R h_1)) (Weave.m_prod _d0 (Weave.s_one F) R (Weave.s_div R P) P (Weave.s_div R P) (Weave.ident _d0) (Weave.m_refl (Weave.s_div R P)) (Weave.m_swap (Weave.s_div R P) P R (Weave.divMul R P)))))

lemma mem_air_equiv (σ : F ≃+* H) :
    b ∈ air σ M ↔ σ.symm b ∈ M := by
  simpa using (air_mem σ (x := σ.symm b) (M := M))

end OAI.NumberTheory.RankCircuits.XL.Silk
end
end
end


