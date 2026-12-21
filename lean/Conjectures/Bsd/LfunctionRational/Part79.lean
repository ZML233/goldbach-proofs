import Conjectures.Bsd.LfunctionRational.Part03
import Conjectures.Bsd.LfunctionRational.Part15
import Conjectures.Bsd.LfunctionRational.Part17
import Conjectures.Bsd.LfunctionRational.Part18
import Conjectures.Bsd.LfunctionRational.Part19
import Conjectures.Bsd.LfunctionRational.Part20
import Conjectures.Bsd.LfunctionRational.Part29
import Conjectures.Bsd.LfunctionRational.Part53
import Conjectures.Bsd.LfunctionRational.Part70
import Conjectures.Bsd.LfunctionRational.Part73
import Conjectures.Bsd.LfunctionRational.Part74
import Conjectures.Bsd.LfunctionRational.Part78
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.RingTheory.Localization.FractionRing

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Regular -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {K R I J M N m : Span F} {x y z f g : F} {n : ℕ}
variable {V : Set (AbsoluteValue F ℝ)} {v : AbsoluteValue F ℝ}

namespace Local



private lemma transverse (l : Local R m) (gen : m = R * ((OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))))
    (h : Noeth R J) (le : J ≤ frac R)
    (sat : ∀ a ∈ frac R, (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) * m ≤ J → a ∈ J)
    (o : Over R M) (u : M ≤ J) (p : Over R N) (w : N ≤ J)
    (e : M ⊓ (N + m*J) ≤ m*M) (f' : N ⊓ (M + m*J) ≤ m*N) :
    M ⊓ N = 0 := by
  have shift {M N : Span F} (o' : Over R M) (_ : M ≤ J)
      (p' : Over R N) (_ : N ≤ J)
      (_ : M ⊓ (N + m*J) ≤ m*M) (_ : N ⊓ (M + m*J) ≤ m*N) :
      M ⊓ N ≤ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) * M := by
    clear o u p w e f'
    let T := M ⊓ (N + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) * J)
    have small : FG R T := h.small (by focus (rename_i _ri0 _ _ _ _; exact (let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) J; let _d1 := Weave.s_add N _d0; let _d2 := Weave.s_inf M _d1; have _d3 := Weave.m_swap _d2 R; have _d4 := Weave.m_pre _d2 R; have _d5 := Weave.backward _d2; have _d6 := Weave.ident _d0; Weave.m_meet R _d2 _d2 M _d1 (Weave.ident _d2) (_d3 M (_d4 M M (_d5 M (Weave.infLeft M _d1)) (Weave.m_swap R M M o'))) (_d3 _d1 (_d4 _d1 _d1 (_d5 _d1 (Weave.infRight M _d1)) (Weave.m_join _d1 R _d1 N _d0 (Weave.ident _d1) (Weave.m_post N R _d1 N (Weave.m_swap R N N p') (Weave.backward N _d1 (Weave.addLeft N _d0))) (Weave.m_post _d0 R _d1 _d0 (Weave.m_prod' _d0 R _d0 J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) J _d6 (Weave.m_swap R J J h.1) _d6) (Weave.backward _d0 _d1 (Weave.addRight N _d0))))))))) (by focus (rename_i _ri0 _ri1 _ _ _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_add N (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) J); let _d1 := Weave.s_inf M _d0; (fun h_1 ↦ h (Weave.forward _d1 J h_1)) (Weave.m_pre _d1 (Weave.s_one F) J M (Weave.backward _d1 M (Weave.infLeft M _d0)) (Weave.backward M J _ri1)))))
    refine le_trans (by focus (rename_i _ri0 _ _ _ _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) J; let _d1 := Weave.s_add N _d0; let _d2 := Weave.s_inf M _d1; have _d3 := Weave.backward (Weave.s_inf M N); (fun h_1 ↦ h (Weave.forward (Weave.s_inf M N) _d2 h_1)) (Weave.m_meet (Weave.s_inf M N) (Weave.s_one F) _d2 M _d1 (Weave.ident _d2) (_d3 M (Weave.infLeft M N)) (Weave.m_pre (Weave.s_inf M N) (Weave.s_one F) _d1 N (_d3 N (Weave.infRight M N)) (Weave.backward N _d1 (Weave.addLeft N _d0))))))) (l.nak small (by focus (rename_i _ri0 _ _ _ _; exact (let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) M; have _d1 := Weave.ident _d0; Weave.m_swap _d0 R _d0 (Weave.m_prod' _d0 R _d0 M (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) M _d1 (Weave.m_swap R M M o') _d1)))) ?_)
    by_cases ny : y = 0
    · focus (rename_i _ri0 _ _ _ri3 _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d1 := _d0 J; let _d2 := Weave.s_add N _d1; let _d3 := Weave.s_inf M _d2; let _d4 := _d0 M; let _d5 := Weave.s_mul m _d3; let _d6 := Weave.s_add _d4 _d5; have _d7 := Weave.m_pre _d3 (Weave.s_one F); let _d8 := Weave.s_add N (Weave.s_mul m J); let _d9 := Weave.s_inf M _d8; have _d10 := Weave.backward _d3; let _d11 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); let _d12 := Weave.s_mul R _d11; have _d13 := Weave.ident _d12; have _d14 := Weave.m_swap _d12; (fun h_1 ↦ h (Weave.forward _d3 _d6 h_1)) (_d7 _d6 _d9 (Weave.m_meet _d3 (Weave.s_one F) _d9 M _d8 (Weave.ident _d9) (_d10 M (Weave.infLeft M _d2)) (_d7 _d8 _d2 (_d10 _d2 (Weave.infRight M _d2)) (Weave.m_join _d2 (Weave.s_one F) _d8 N _d1 (Weave.ident _d2) (Weave.backward N _d8 (Weave.addLeft N (Weave.s_mul m J))) (Weave.m_prod _d1 (Weave.s_one F) _d8 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) J _d12 (Weave.ident _d1) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one F) _d12 _d11 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d11 (Weave.addLeft (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)))) (Weave.m_swap (Weave.s_one F) _d11 _d12 (Weave.m_pre (Weave.s_one F) _d11 _d12 R (Weave.backward (Weave.s_one F) R (prime l).1.1) _d13))) (Weave.m_post J _d12 _d8 (Weave.s_mul m J) (_d14 J (Weave.s_mul m J) (Weave.m_pre _d12 J (Weave.s_mul m J) m (Weave.backward _d12 m (Weave.eqR m _d12 gen)) (Weave.ident (Weave.s_mul m J)))) (Weave.backward (Weave.s_mul m J) _d8 (Weave.addRight N (Weave.s_mul m J)))))))) (Weave.m_pre _d9 (Weave.s_one F) _d6 (Weave.s_mul m M) (Weave.backward _d9 (Weave.s_mul m M) _ri3) (Weave.m_prod (Weave.s_mul m M) (Weave.s_one F) _d6 m M _d12 (Weave.ident (Weave.s_mul m M)) (Weave.backward m _d12 (Weave.eqL m _d12 gen)) (_d14 M _d6 (Weave.m_prod _d12 M _d6 R _d11 M _d13 o' (Weave.m_join _d11 M _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.ident _d11) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) M _d6 _d4 (Weave.ident _d4) (Weave.backward _d4 _d6 (Weave.addLeft _d4 _d5))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) M _d6 (Weave.s_zero F) (Weave.memBackward y (Weave.s_zero F) ((Weave.van_iff y).mpr ny)) (Weave.m_zero M _d6))))))))))
    intro a ha
    obtain ⟨b,hb,_⟩ := Span.mem_add_iff.mp (Span.mem_inf.mp ha).2
    have a₀ : a ∈ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) * M + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) * M := by focus (rename_i _ri0 _ _ _ri3 _ _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) M; let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d2 := _d1 M; let _d3 := Weave.s_add _d0 _d2; have _d4 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (Weave.s_one F); let _d5 := Weave.s_add N (Weave.s_mul m J); let _d6 := Weave.s_inf M _d5; let _d7 := _d1 J; let _d8 := Weave.s_add N _d7; let _d9 := Weave.s_inf M _d8; have _d10 := Weave.memBackward a _d9 ha; have _d11 := Weave.backward _d9; let _d12 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); let _d13 := Weave.s_mul R _d12; have _d14 := Weave.ident _d13; have _d15 := Weave.m_swap _d13; (fun h_1 ↦ h (Weave.memForward a _d3 h_1)) (_d4 _d3 _d6 (Weave.m_meet (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (Weave.s_one F) _d6 M _d5 (Weave.ident _d6) (_d4 M _d9 _d10 (_d11 M (Weave.infLeft M _d8))) (_d4 _d5 _d8 (_d4 _d8 _d9 _d10 (_d11 _d8 (Weave.infRight M _d8))) (Weave.m_join _d8 (Weave.s_one F) _d5 N _d7 (Weave.ident _d8) (Weave.backward N _d5 (Weave.addLeft N (Weave.s_mul m J))) (Weave.m_prod _d7 (Weave.s_one F) _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) J _d13 (Weave.ident _d7) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one F) _d13 _d12 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d12 (Weave.addLeft (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)))) (Weave.m_swap (Weave.s_one F) _d12 _d13 (Weave.m_pre (Weave.s_one F) _d12 _d13 R (Weave.backward (Weave.s_one F) R (prime l).1.1) _d14))) (Weave.m_post J _d13 _d5 (Weave.s_mul m J) (_d15 J (Weave.s_mul m J) (Weave.m_pre _d13 J (Weave.s_mul m J) m (Weave.backward _d13 m (Weave.eqR m _d13 gen)) (Weave.ident (Weave.s_mul m J)))) (Weave.backward (Weave.s_mul m J) _d5 (Weave.addRight N (Weave.s_mul m J)))))))) (Weave.m_pre _d6 (Weave.s_one F) _d3 (Weave.s_mul m M) (Weave.backward _d6 (Weave.s_mul m M) _ri3) (Weave.m_prod (Weave.s_mul m M) (Weave.s_one F) _d3 m M _d13 (Weave.ident (Weave.s_mul m M)) (Weave.backward m _d13 (Weave.eqL m _d13 gen)) (_d15 M _d3 (Weave.m_prod _d13 M _d3 R _d12 M _d14 o' (Weave.m_join _d12 M _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.ident _d12) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) M _d3 _d2 (Weave.ident _d2) (Weave.backward _d2 _d3 (Weave.addRight _d0 _d2))) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) M _d3 _d0 (Weave.ident _d0) (Weave.backward _d0 _d3 (Weave.addLeft _d0 _d2)))))))))))
    have b₀ : b ∈ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) * N + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) * N := by focus (rename_i _ri0 _ _ _ _ri4 _ri5; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) N; let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d2 := _d1 N; let _d3 := Weave.s_add _d0 _d2; let _d4 := Weave.s_add M (Weave.s_mul m J); let _d5 := Weave.s_inf N _d4; let _d6 := _d1 J; let _d7 := Weave.s_add N _d6; let _d8 := Weave.s_inf M _d7; let _d9 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); let _d10 := Weave.s_mul R _d9; have _d11 := Weave.ident _d10; have _d12 := Weave.m_swap _d10; (fun h_1 ↦ h (Weave.memForward b _d3 h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) (Weave.s_one F) _d3 _d5 (Weave.m_meet (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) (Weave.s_one F) _d5 N _d4 (Weave.ident _d5) (Weave.memBackward b N hb) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) (Weave.s_one F) _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus a b)) (Weave.triangleY (Weave.minus a b) b a (Weave.minus_eq a b)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (Weave.s_one F) _d4 _d8 (Weave.memBackward a _d8 ha) (Weave.m_pre _d8 (Weave.s_one F) _d4 M (Weave.backward _d8 M (Weave.infLeft M _d7)) (Weave.backward M _d4 (Weave.addLeft M (Weave.s_mul m J))))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus a b)) (Weave.s_one F) _d4 _d6 (Weave.memBackward (Weave.minus a b) _d6 _ri5) (Weave.m_prod _d6 (Weave.s_one F) _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) J _d10 (Weave.ident _d6) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one F) _d10 _d9 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d9 (Weave.addLeft (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)))) (Weave.m_swap (Weave.s_one F) _d9 _d10 (Weave.m_pre (Weave.s_one F) _d9 _d10 R (Weave.backward (Weave.s_one F) R (prime l).1.1) _d11))) (Weave.m_post J _d10 _d4 (Weave.s_mul m J) (_d12 J (Weave.s_mul m J) (Weave.m_pre _d10 J (Weave.s_mul m J) m (Weave.backward _d10 m (Weave.eqR m _d10 gen)) (Weave.ident (Weave.s_mul m J)))) (Weave.backward (Weave.s_mul m J) _d4 (Weave.addRight M (Weave.s_mul m J)))))))) (Weave.m_pre _d5 (Weave.s_one F) _d3 (Weave.s_mul m N) (Weave.backward _d5 (Weave.s_mul m N) _ri4) (Weave.m_prod (Weave.s_mul m N) (Weave.s_one F) _d3 m N _d10 (Weave.ident (Weave.s_mul m N)) (Weave.backward m _d10 (Weave.eqL m _d10 gen)) (_d12 N _d3 (Weave.m_prod _d10 N _d3 R _d9 N _d11 p' (Weave.m_join _d9 N _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.ident _d9) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) N _d3 _d2 (Weave.ident _d2) (Weave.backward _d2 _d3 (Weave.addRight _d0 _d2))) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) N _d3 _d0 (Weave.ident _d0) (Weave.backward _d0 _d3 (Weave.addLeft _d0 _d2)))))))))))
    obtain ⟨_,ga,da⟩ := Span.mem_add_iff.mp a₀
    obtain ⟨_,gb,db⟩ := Span.mem_add_iff.mp b₀
    obtain ⟨c,hc,rfl⟩ := mem_atom_mul.mp ga
    obtain ⟨d,hd,rfl⟩ := mem_atom_mul.mp gb
    have rel : y * (c-d) ∈ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) * J := by
      rw [mul_sub]
      focus (rename_i _ri0 _ri1 _ri2 _ _ _ri5; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (Weave.times y c) (Weave.times y d); let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d2 := _d1 J; let _d3 := Weave.minus a (Weave.times y c); have _d4 := Weave.chord0 a (Weave.times y d); let _d5 := _d1 M; have _d6 := Weave.ident _d2; let _d7 := Weave.minus b (Weave.times y d); let _d8 := _d1 N; (fun h_1 ↦ h (Weave.memForward _d0 _d2 h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus a (Weave.times y d))) (Weave.chordThird (Weave.times y c) a (Weave.times y d) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus a (Weave.times y d))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.chordFlip a (Weave.times y c) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.chord0 a (Weave.times y c))) _d4 (Weave.chord0 (Weave.times y c) (Weave.times y d))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_one F) _d2 _d5 (Weave.memBackward _d3 _d5 da) (Weave.m_prod' _d5 (Weave.s_one F) _d2 M (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) J (Weave.ident _d5) (Weave.backward M J _ri1) _d6)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus a (Weave.times y d))) (Weave.s_one F) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus a b)) (Weave.chordThird (Weave.times y d) b a (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus a b)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus a (Weave.times y d))) (Weave.chordFlip b (Weave.times y d) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (Weave.chord0 b (Weave.times y d))) (Weave.chordFlip a b (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus a b)) (Weave.chord0 a b)) (Weave.chordFlip a (Weave.times y d) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus a (Weave.times y d))) _d4)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (Weave.s_one F) _d2 _d8 (Weave.memBackward _d7 _d8 db) (Weave.m_prod' _d8 (Weave.s_one F) _d2 N (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) J (Weave.ident _d8) (Weave.backward N J _ri2) _d6)) (Weave.memBackward (Weave.minus a b) _d2 _ri5)))))
    obtain ⟨t,ht,et⟩ := mem_atom_mul.mp rel
    have g : t/y ∈ J := by
      refine sat _ (by focus (rename_i _ri0 _ _ _ _ _; exact (Classical.byContradiction fun h ↦ have _d0 := l.box; have _d1 := Box.safe_frac _d0; have _d2 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.s_one F); let _d3 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); let _d4 := Weave.s_mul R _d3; have _d5 := prime l; (fun h_1 ↦ h (Weave.memForward (Weave.slash t y) (frac R) h_1)) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash t y)) (Weave.s_one F) (frac R) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (frac R) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash t y)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y))) (Weave.slash_atom t y)) (Weave.memBackward (Weave.inv y) (frac R) (Weave.safe_inv (frac R) y _d1 (Weave.memForward y (frac R) (_d2 (frac R) _d4 (_d2 _d4 _d3 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) _d3 (Weave.addRight (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)))) (Weave.m_swap (Weave.s_one F) _d3 _d4 (Weave.m_pre (Weave.s_one F) _d3 _d4 R (Weave.backward (Weave.s_one F) R _d5.1.1) (Weave.ident _d4)))) (Weave.m_pre _d4 (Weave.s_one F) (frac R) m (Weave.backward _d4 m (Weave.eqR m _d4 gen)) (Weave.m_pre m (Weave.s_one F) (frac R) R (Weave.backward m R _d5.2.2) (Weave.backward R (frac R) (Box.le_frac _d0)))))))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (frac R) (frac R) J (Weave.memBackward t J ht) (Weave.m_pre J (frac R) (frac R) (frac R) (Weave.backward J (frac R) le) _d1.1.2)))))) ?_
      focus (rename_i _ri0 _ri1 _ri2 _ _ _; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash t y)) m; let _d1 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); let _d2 := Weave.s_mul R _d1; have _d3 := Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash t y)); let _d4 := Weave.times y (Weave.minus c d); have _d5 := Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash t y)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y))) (Weave.slash_atom t y); let _d6 := Weave.minus (Weave.times x t) _d4; let _d7 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); let _d8 := _d7 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)); have _d9 := Weave.ident _d8; have _d10 := Weave.m_swap _d8; have _d11 := Weave.m_pre _d8; have _d12 := Weave.backward _d8 (Weave.s_one F) (Weave.inv_le y); (fun h ↦ h_1 (Weave.forward _d0 J h)) (Weave.m_prod' _d0 (Weave.s_one F) J m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash t y)) _d2 (Weave.ident _d0) (Weave.backward m _d2 (Weave.eqL m _d2 gen)) (Weave.m_swap _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash t y)) J (Weave.m_prod' _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash t y)) J _d1 R J (Weave.ident _d2) (Weave.m_join _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash t y)) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.ident _d1) (_d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) J (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash t y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) _d5 (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x t)) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x t)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x t)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t))) (atom_mul x t))) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x t)) (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.triangleZ _d6 _d4 (Weave.times x t) (Weave.minus_eq (Weave.times x t) _d4)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)) (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.s_zero F) (Weave.memBackward _d6 (Weave.s_zero F) ((Weave.van_iff _d6).mpr ((Weave.eqEl (Weave.times x t) _d4).mpr et))) (Weave.m_zero (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)))) (Weave.m_refl (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4))))) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus c d)) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus c d)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus c d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus c d)) _d8 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (_d7 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus c d))) (atom_mul y (Weave.minus c d))) _d9 (_d10 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus c d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus c d)) (_d11 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus c d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus c d)) (Weave.s_one F) _d12 (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus c d)) (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus c d)) (Weave.m_refl (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus c d)))))))) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus c d)) (Weave.s_one F) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (Weave.triangleX (Weave.minus c d) d c (Weave.minus_eq c d)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c)) (Weave.s_one F) J M (Weave.memBackward c M hc) (Weave.backward M J _ri1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (Weave.s_one F) J N (Weave.memBackward d N hd) (Weave.backward N J _ri2)))))) (_d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) J (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash t y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) _d8 _d5 (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)) _d8 _d9) (_d10 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) J (_d11 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) J (Weave.s_one F) _d12 (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (Weave.s_one F) J (Weave.memBackward t J ht))))))) h.1)))))
    focus (rename_i _ri0 _ _ _ _ _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d1 := _d0 M; let _d2 := _d0 J; let _d3 := Weave.s_add N _d2; let _d4 := Weave.s_inf M _d3; let _d5 := Weave.s_mul m _d4; let _d6 := Weave.s_add _d1 _d5; let _d7 := Weave.minus a (Weave.times y c); let _d8 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); let _d9 := _d8 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)); let _d10 := Weave.times y (Weave.minus c d); let _d11 := Weave.minus (Weave.times x t) _d10; have _d12 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); let _d13 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); let _d14 := Weave.s_mul R _d13; (fun h_1 ↦ h (Weave.memForward a _d6 h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (Weave.s_one F) _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times y c)) (Weave.triangleZ _d7 (Weave.times y c) a (Weave.minus_eq a (Weave.times y c))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (Weave.s_one F) _d6 _d1 (Weave.memBackward _d7 _d1 da) (Weave.backward _d1 _d6 (Weave.addLeft _d1 _d5))) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times y c)) (Weave.s_one F) _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) _d4 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times y c)) (_d8 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c))) (atom_mul y c)) (Weave.m_meet (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c)) (Weave.s_one F) _d4 M _d3 (Weave.ident _d4) (Weave.memBackward c M hc) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c)) (Weave.s_one F) _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus c d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (Weave.triangleZ (Weave.minus c d) d c (Weave.minus_eq c d)) (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus c d)) _d3 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus c d)) _d3 _d9 (Weave.backward (Weave.s_one F) _d9 (Weave.inv_ge y fun h ↦ (fun h ↦ ny ((Weave.van_iff y).mp (Weave.memForward y (Weave.s_zero F) h))) (Weave.memBackward y (Weave.s_zero F) ((Weave.van_iff y).mpr h)))) (Weave.m_prod _d9 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus c d)) _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x t)) (Weave.ident _d9) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus c d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d10)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d10)) (_d8 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus c d))) (atom_mul y (Weave.minus c d))) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d10)) (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d11)) (Weave.triangleY _d11 _d10 (Weave.times x t) (Weave.minus_eq (Weave.times x t) _d10)) (Weave.m_refl (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x t))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d11)) (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x t)) (Weave.s_zero F) (Weave.memBackward _d11 (Weave.s_zero F) ((Weave.van_iff _d11).mpr ((Weave.eqEl (Weave.times x t) _d10).mpr et))) (Weave.m_zero (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x t)))))) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)) _d3 (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)) _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) J (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x t)) (_d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t))) (atom_mul x t)) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash t y)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash t y)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y))) (Weave.slash_atom t y)) (Weave.memBackward (Weave.slash t y) J g)) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) J _d3 _d2 (Weave.ident _d2) (Weave.backward _d2 _d3 (Weave.addRight N _d2)))))))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (Weave.s_one F) _d3 N (Weave.memBackward d N hd) (Weave.backward N _d3 (Weave.addLeft N _d2))))) (_d12 _d4 _d6 _d14 (_d12 (Weave.s_one F) _d14 _d13 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) _d13 (Weave.addRight (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)))) (Weave.m_swap (Weave.s_one F) _d13 _d14 (Weave.m_pre (Weave.s_one F) _d13 _d14 R (Weave.backward (Weave.s_one F) R (prime l).1.1) (Weave.ident _d14)))) (Weave.m_pre _d14 _d4 _d6 m (Weave.backward _d14 m (Weave.eqR m _d14 gen)) (Weave.m_post m _d4 _d6 _d5 (Weave.ident _d5) (Weave.backward _d5 _d6 (Weave.addRight _d1 _d5)))))))))
  apply l.nak_zero (h.small (by focus (rename_i _ri0; exact (have _d0 := Weave.m_swap (Weave.s_inf M N) R; have _d1 := Weave.m_pre (Weave.s_inf M N) R; have _d2 := Weave.backward (Weave.s_inf M N); Weave.m_meet R (Weave.s_inf M N) (Weave.s_inf M N) M N (Weave.ident (Weave.s_inf M N)) (_d0 M (_d1 M M (_d2 M (Weave.infLeft M N)) (Weave.m_swap R M M o))) (_d0 N (_d1 N N (_d2 N (Weave.infRight M N)) (Weave.m_swap R N N p)))))) (by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ (fun h_1 ↦ h (Weave.forward (Weave.s_inf M N) J h_1)) (Weave.m_pre (Weave.s_inf M N) (Weave.s_one F) J N (Weave.backward (Weave.s_inf M N) N (Weave.infRight M N)) (Weave.backward N J w))))))
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul m (Weave.s_inf M N); let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d2 := _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)); have _d3 := Weave.m_pre (Weave.s_inf M N); have _d4 := _d3 (Weave.s_one F); let _d5 := _d1 N; have _d6 := Weave.ident (Weave.s_inf N M); have _d7 := Weave.backward (Weave.s_inf M N); have _d8 := Weave.backward (Weave.s_inf N M); have _d9 := _d4 _d5 (Weave.s_inf N M) (Weave.m_meet (Weave.s_inf M N) (Weave.s_one F) (Weave.s_inf N M) N M _d6 (_d7 N (Weave.infRight M N)) (_d7 M (Weave.infLeft M N))) (_d8 _d5 (shift p w o u f' e)); have _d10 := Weave.m_prod _d5; have _d11 := Weave.ident _d5; have _d12 := Weave.ident _d2; have _d13 := Weave.m_swap (Weave.s_inf M N) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)); have _d14 := _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)); have _d15 := Weave.m_swap _d2; have _d16 := Weave.m_pre _d2; have _d17 := Weave.backward _d2 (Weave.s_one F) (Weave.inv_le x); let _d18 := _d1 M; have _d19 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d20 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); let _d21 := Weave.s_mul R _d20; (fun h_1 ↦ h (Weave.forward (Weave.s_inf M N) _d0 h_1)) (Weave.m_swap (Weave.s_one F) (Weave.s_inf M N) _d0 (Weave.m_pre (Weave.s_one F) (Weave.s_inf M N) _d0 _d2 (Weave.backward (Weave.s_one F) _d2 (Weave.inv_ge x fun h_1 ↦ (fun h_2 ↦ (fun h_3 ↦ h (Weave.forward (Weave.s_inf M N) _d0 h_3)) (_d4 _d0 _d5 _d9 (_d10 (Weave.s_one F) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) N (Weave.s_zero F) _d11 h_2 (Weave.m_swap (Weave.s_zero F) N _d0 (Weave.m_zero N _d0))))) (Weave.memBackward x (Weave.s_zero F) ((Weave.van_iff x).mpr h_1)))) (Weave.m_prod' _d2 (Weave.s_inf M N) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_inf N M) _d12 (Weave.m_meet (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) (Weave.s_inf M N) (Weave.s_inf N M) N M _d6 (_d13 N (_d14 N _d5 _d9 (_d10 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) N (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) N _d2 _d11 _d12 (_d15 N N (_d16 N N (Weave.s_one F) _d17 (Weave.m_swap N (Weave.s_one F) N (Weave.m_refl N))))))) (_d13 M (_d14 M _d18 (_d7 _d18 (shift o u p w e f')) (Weave.m_prod _d18 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) M (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) M _d2 (Weave.ident _d18) _d12 (_d15 M M (_d16 M M (Weave.s_one F) _d17 (Weave.m_swap M (Weave.s_one F) M (Weave.m_refl M)))))))) (_d19 (Weave.s_inf N M) _d0 _d21 (_d19 (Weave.s_one F) _d21 _d20 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d20 (Weave.addLeft (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)))) (Weave.m_swap (Weave.s_one F) _d20 _d21 (Weave.m_pre (Weave.s_one F) _d20 _d21 R (Weave.backward (Weave.s_one F) R (prime l).1.1) (Weave.ident _d21)))) (Weave.m_swap (Weave.s_inf N M) _d21 _d0 (Weave.m_pre (Weave.s_inf N M) _d21 _d0 (Weave.s_inf M N) (Weave.m_meet (Weave.s_inf N M) (Weave.s_one F) (Weave.s_inf M N) M N (Weave.ident (Weave.s_inf M N)) (_d8 M (Weave.infRight N M)) (_d8 N (Weave.infLeft N M))) (Weave.m_swap _d21 (Weave.s_inf M N) _d0 (Weave.m_pre _d21 (Weave.s_inf M N) _d0 m (Weave.backward _d21 m (Weave.eqR m _d21 gen)) (Weave.ident _d0)))))))))))

lemma principal (l : Local R m) (gen : m = R * ((OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))))
    (h : Noeth R J) (le : J ≤ frac R)
    (sat : ∀ a ∈ frac R, (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) * m ≤ J → a ∈ J) :
    ∃ a ∈ J, J = R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) := by
  by_cases trivial : J ≤ m*J
  · exact ⟨0,by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ (fun h_1 ↦ h (Weave.memForward (Weave.cz F) J h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz F)) (Weave.s_one F) J (Weave.s_zero F) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz F)) (Weave.s_zero F) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz F)) (Weave.s_zero F) atom_zero)) (Weave.m_zero (Weave.s_one F) J)))),by focus (rename_i _ri0; exact (let _d0 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz F)); Weave.eqSpan J _d0 (Weave.forward J _d0 (Weave.m_pre J (Weave.s_one F) _d0 (Weave.s_zero F) (Weave.backward J (Weave.s_zero F) (Weave.eqL J (Weave.s_zero F) (nak_zero l (Noeth.fg h) trivial))) (Weave.m_zero (Weave.s_one F) _d0))) (Weave.forward _d0 J (Weave.m_prod' _d0 (Weave.s_one F) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz F)) R (Weave.s_zero F) (Weave.ident _d0) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz F)) (Weave.s_zero F) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cz F)) (Weave.s_zero F) atom_zero)) (Weave.m_swap (Weave.s_zero F) R J (Weave.m_zero R J))))))⟩
  obtain ⟨a,ha,na⟩ := SetLike.not_le_iff_exists.mp trivial
  let M := R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a))
  refine ⟨a,ha,le_antisymm (l.nak h.fg (show Over R M by focus (rename_i _ri0; exact (let _d0 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)); have _d1 := Weave.ident _d0; Weave.m_swap _d0 R _d0 (Weave.m_prod _d0 R _d0 R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) R _d1 (prime l).1.2 (Weave.m_swap R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) _d0 _d1))))) ?_) (by focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)); (fun h ↦ h_1 (Weave.forward _d0 J h)) (Weave.m_prod' _d0 (Weave.s_one F) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) R J (Weave.ident _d0) (Weave.memBackward a J ha) h.1))))⟩
  by_contra fail
  obtain ⟨b,hb,nb⟩ := SetLike.not_le_iff_exists.mp fail
  let N := R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b))
  have e : N ⊓ (M + m*J) ≤ m*N := by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := mem_mul_atom.mp (Span.mem_inf.mp hz).1
    focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)); let _d1 := Weave.s_add _d0 (Weave.s_mul m J); have _d2 := Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)); have _d3 := Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)); let _d4 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)); let _d5 := _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv d)); let _d6 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)); let _d7 := Weave.s_mul m _d6; have _d8 := Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d b)) (Weave.s_one F) _d7 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)); let _d9 := _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)); have _d10 := Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d b)) _d9 (atom_mul d b); let _d11 := Weave.s_inf _d6 _d1; have _d12 := prime l; have _d13 := Weave.ident _d0; have _d14 := Weave.ident (Weave.s_mul m J); (fun h ↦ nb (Weave.memForward b _d1 h)) (_d2 _d1 (_d3 _d1 _d5 (Weave.backward (Weave.s_one F) _d5 (Weave.inv_ge d fun h_1 ↦ (fun h_2 ↦ (fun h_3 ↦ h (Weave.memForward (Weave.times d b) _d7 h_3)) (_d8 (Weave.s_zero F) _d10 h_2 (Weave.m_swap (Weave.s_zero F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) _d7 (Weave.m_zero (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) _d7)))) (Weave.memBackward d (Weave.s_zero F) ((Weave.van_iff d).mpr h_1)))) (Weave.m_prod _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv d)) _d11 (Weave.ident _d5) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) _d11 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d b)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d b)) _d9 (atom_mul d b)) (Weave.memBackward (Weave.times d b) _d11 hz)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv d)) _d11 _d1 R (Weave.memBackward (Weave.inv d) R (Weave.local_inv R m d l (Weave.memForward d R (Weave.memBackward d R hd)) fun h_1 ↦ (fun h_2 ↦ (fun h_3 ↦ h (Weave.memForward (Weave.times d b) _d7 h_3)) (_d8 m _d10 h_2 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) m _d7 _d6 (_d2 _d6 (_d3 _d6 R (Weave.backward (Weave.s_one F) R _d12.1.1) (Weave.ident _d6))) (Weave.m_swap m _d6 _d7 (Weave.ident _d7))))) (Weave.memBackward d m h_1))) (Weave.m_swap _d11 R _d1 (Weave.m_pre _d11 R _d1 _d1 (Weave.backward _d11 _d1 (Weave.infRight _d6 _d1)) (Weave.m_join _d1 R _d1 _d0 (Weave.s_mul m J) (Weave.ident _d1) (Weave.m_post _d0 R _d1 _d0 (Weave.m_prod _d0 R _d0 R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) R _d13 _d12.1.2 (Weave.m_swap R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) _d0 _d13)) (Weave.backward _d0 _d1 (Weave.addLeft _d0 (Weave.s_mul m J)))) (Weave.m_post (Weave.s_mul m J) R _d1 (Weave.s_mul m J) (Weave.m_prod (Weave.s_mul m J) R (Weave.s_mul m J) m J m _d14 (Weave.m_swap R m m _d12.2.1) (Weave.m_swap m J (Weave.s_mul m J) _d14)) (Weave.backward (Weave.s_mul m J) _d1 (Weave.addRight _d0 (Weave.s_mul m J)))))))))))))
  have g : M ⊓ (N + m*J) ≤ m*M := by
    intro z hz
    obtain ⟨t,_,_⟩ := Span.mem_add_iff.mp (Span.mem_inf.mp hz).2
    obtain ⟨d,hd,rfl⟩ := mem_mul_atom.mp (Span.mem_inf.mp hz).1
    focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h_1 ↦ have _d0 := Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)); have _d1 := Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)); let _d2 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)); let _d3 := _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv d)); let _d4 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)); let _d5 := Weave.s_mul m _d4; have _d6 := Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) (Weave.s_one F) _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)); let _d7 := _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)); have _d8 := Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) _d7 (atom_mul d a); let _d9 := Weave.minus (Weave.times d a) t; have _d10 := Weave.minus_eq (Weave.times d a) t; have _d11 := Weave.memBackward _d9 (Weave.s_mul m J) _ri2; let _d12 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)); let _d13 := Weave.s_add _d4 (Weave.s_mul m J); let _d14 := Weave.s_inf _d12 _d13; let _d15 := Weave.s_add _d12 (Weave.s_mul m J); let _d16 := Weave.s_inf _d4 _d15; let _d17 := Weave.s_mul m _d12; have _d18 := Weave.ident (Weave.s_mul m J); have _d19 := prime l; (fun h ↦ na (Weave.memForward a (Weave.s_mul m J) h)) (_d0 (Weave.s_mul m J) (_d1 (Weave.s_mul m J) _d3 (Weave.backward (Weave.s_one F) _d3 (Weave.inv_ge d fun h ↦ (fun h ↦ (fun h ↦ h_1 (Weave.memForward (Weave.times d a) _d5 h)) (_d6 (Weave.s_zero F) _d8 h (Weave.m_swap (Weave.s_zero F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) _d5 (Weave.m_zero (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) _d5)))) (Weave.memBackward d (Weave.s_zero F) ((Weave.van_iff d).mpr h)))) (Weave.m_prod _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (Weave.s_mul m J) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv d)) (Weave.s_mul m J) (Weave.ident _d3) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (Weave.s_mul m J) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) _d7 (atom_mul d a)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) (Weave.s_one F) (Weave.s_mul m J) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (Weave.triangleZ _d9 t (Weave.times d a) _d10) _d11 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (Weave.s_one F) (Weave.s_mul m J) _d14 (Weave.m_meet (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (Weave.s_one F) _d14 _d12 _d13 (Weave.ident _d14) (Weave.memBackward t _d12 _ri1) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (Weave.s_one F) _d13 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (Weave.triangleY _d9 t (Weave.times d a) _d10) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) (Weave.s_one F) _d13 _d16 (Weave.memBackward (Weave.times d a) _d16 hz) (Weave.m_pre _d16 (Weave.s_one F) _d13 _d4 (Weave.backward _d16 _d4 (Weave.infLeft _d4 _d15)) (Weave.backward _d4 _d13 (Weave.addLeft _d4 (Weave.s_mul m J))))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (Weave.s_one F) _d13 (Weave.s_mul m J) _d11 (Weave.backward (Weave.s_mul m J) _d13 (Weave.addRight _d4 (Weave.s_mul m J)))))) (Weave.m_pre _d14 (Weave.s_one F) (Weave.s_mul m J) _d17 (Weave.backward _d14 _d17 e) (Weave.m_prod' _d17 (Weave.s_one F) (Weave.s_mul m J) _d12 m J (Weave.ident _d17) (Weave.m_prod' _d12 (Weave.s_one F) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) R J (Weave.ident _d12) (Weave.memBackward b J hb) h.1) _d18))))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv d)) (Weave.s_mul m J) (Weave.s_mul m J) R (Weave.memBackward (Weave.inv d) R (Weave.local_inv R m d l (Weave.memForward d R (Weave.memBackward d R hd)) fun h ↦ (fun h ↦ (fun h ↦ h_1 (Weave.memForward (Weave.times d a) _d5 h)) (_d6 m _d8 h (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) m _d5 _d4 (_d0 _d4 (_d1 _d4 R (Weave.backward (Weave.s_one F) R _d19.1.1) (Weave.ident _d4))) (Weave.m_swap m _d4 _d5 (Weave.ident _d5))))) (Weave.memBackward d m h))) (Weave.m_swap (Weave.s_mul m J) R (Weave.s_mul m J) (Weave.m_prod (Weave.s_mul m J) R (Weave.s_mul m J) m J m _d18 (Weave.m_swap R m m _d19.2.1) (Weave.m_swap m J (Weave.s_mul m J) _d18)))))))))
  have disj := l.transverse gen h le sat (by focus (rename_i _ri0; exact (let _d0 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)); have _d1 := Weave.ident _d0; Weave.m_swap _d0 R _d0 (Weave.m_prod _d0 R _d0 R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) R _d1 (prime l).1.2 (Weave.m_swap R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) _d0 _d1))))) (by focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)); (fun h ↦ h_1 (Weave.forward _d0 J h)) (Weave.m_prod' _d0 (Weave.s_one F) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) R J (Weave.ident _d0) (Weave.memBackward a J ha) h.1)))) (by focus (rename_i _ri0; exact (let _d0 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)); have _d1 := Weave.ident _d0; Weave.m_swap _d0 R _d0 (Weave.m_prod _d0 R _d0 R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) R _d1 (prime l).1.2 (Weave.m_swap R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) _d0 _d1))))) (by focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)); (fun h ↦ h_1 (Weave.forward _d0 J h)) (Weave.m_prod' _d0 (Weave.s_one F) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) R J (Weave.ident _d0) (Weave.memBackward b J hb) h.1)))) g e
  obtain ⟨d,_,_,_⟩ := l.box.mem_frac.mp
    (show a/b ∈ frac R by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ have _d0 := Box.safe_frac l.box; have _d1 := Weave.backward J (frac R) le; (fun h_1 ↦ h (Weave.memForward (Weave.slash a b) (frac R) h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash a b)) (Weave.s_one F) (frac R) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv b)) J (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash a b)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv b))) (Weave.slash_atom a b)) (Weave.memBackward a J ha) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv b)) J (frac R) (frac R) (Weave.memBackward (Weave.inv b) (frac R) (Weave.safe_inv (frac R) b _d0 (Weave.memForward b (frac R) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) (Weave.s_one F) (frac R) J (Weave.memBackward b J hb) _d1)))) (Weave.m_swap J (frac R) (frac R) (Weave.m_pre J (frac R) (frac R) (frac R) _d1 _d0.1.2)))))))
  focus (rename_i _ri0 _ri1 _ri2 _ri3; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)); let _d1 := _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)); let _d2 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv b)); let _d3 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)); let _d4 := Weave.s_add _d3 (Weave.s_mul m J); let _d5 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)); let _d6 := Weave.s_inf _d3 _d5; have _d7 := Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)); have _d8 := Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) _d1 (atom_mul d a); let _d9 := Weave.times d (Weave.slash a b); (fun h ↦ na (Weave.memForward a (Weave.s_mul m J) h)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (Weave.s_one F) (Weave.s_mul m J) (Weave.s_zero F) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (Weave.s_zero F) (Weave.noDiv (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (Weave.s_zero F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) _d1 (atom_mul d a)) (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) (Weave.s_zero F) (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) (Weave.s_zero F) _d2 (Weave.backward (Weave.s_one F) _d2 (Weave.inv_ge b fun h ↦ (fun h ↦ (fun h ↦ nb (Weave.memForward b _d4 h)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) (Weave.s_one F) _d4 (Weave.s_zero F) h (Weave.m_zero (Weave.s_one F) _d4))) (Weave.memBackward b (Weave.s_zero F) ((Weave.van_iff b).mpr h)))) (Weave.m_post _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) (Weave.s_zero F) _d6 (Weave.m_meet _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) _d6 _d3 _d5 (Weave.ident _d6) (Weave.m_pre _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) _d3 (Weave.s_one F) (Weave.backward _d2 (Weave.s_one F) (Weave.inv_le b)) (_d7 (Weave.s_one F) _d3 (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) (Weave.s_one F) _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) R _d8 (Weave.memBackward d R _ri1) (Weave.m_swap R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) _d3 (Weave.ident _d3))))) (Weave.m_prod' _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv b)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (Weave.ident _d2) (_d7 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv b)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv b)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash a b)) _d8 (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash a b)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv b))) (Weave.slash_atom a b)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (_d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash a b))) (atom_mul d (Weave.slash a b))))) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) _d5 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) _d5 R (Weave.memBackward _d9 R _ri3) (Weave.ident _d5))))) (Weave.backward _d6 (Weave.s_zero F) (Weave.eqL _d6 (Weave.s_zero F) disj)))))) fun h ↦ (fun h ↦ _ri2 ((Weave.van_iff d).mp (Weave.memForward d (Weave.s_zero F) h))) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (Weave.s_zero F) h))) (Weave.m_zero (Weave.s_one F) (Weave.s_mul m J)))))

end Local

lemma Sheet.regular (s : Sheet V K R m) (gen : m = R * ((OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))))
    (hn : 0 < n) (r : CutRoot V K n f) : Cartier K R n f := by
  have go (g : F) (rg : CutRoot V K n g) (hg : g ∈ R) : Cartier K R n g := by
    obtain ⟨p,hp,e⟩ := s.point.principal gen (s.noeth_vest hn rg hg)
      (by rw [s.cuts.field]; exact s.cuts.vest_le hn rg.mem)
      (fun _ h => s.saturate_vest hn rg.mem (s.cuts.field ▸ h))
    obtain ⟨pk,w⟩ := (s.cuts.mem_vest hn rg.mem).mp hp
    obtain ⟨t,ht,test⟩ := s.cuts.probe s.noeth hn rg hg
    have le := s.cuts.le_vest hn hg
    have b := s.cuts.box
    have np : p ≠ 0 := by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ have _d0 := Weave.m_pre (Weave.s_one F) (Weave.s_one F); let _d1 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (p)); (fun h ↦ Weave.nonzero F (Weave.forward (Weave.s_one F) (Weave.s_zero F) h)) (_d0 (Weave.s_zero F) _d1 (_d0 _d1 (vest K R n g) (_d0 (vest K R n g) R (Weave.backward (Weave.s_one F) R b.1) (Weave.backward R (vest K R n g) le)) (Weave.backward (vest K R n g) _d1 (Weave.eqL (vest K R n g) _d1 e))) (Weave.m_prod' _d1 (Weave.s_one F) (Weave.s_zero F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (p)) R (Weave.s_zero F) (Weave.ident _d1) (Classical.byContradiction fun h_1 ↦ h fun h ↦ h_1 (Weave.memBackward p (Weave.s_zero F) ((Weave.van_iff p).mpr h))) (Weave.m_swap (Weave.s_zero F) R (Weave.s_zero F) (Weave.m_zero R (Weave.s_zero F)))))))
    refine ⟨p,pk,mul_ne_zero rg.ne (pow_ne_zero n np),w,?_⟩
    rw [mul_inv_rev, ← div_eq_mul_inv, ← inv_pow]
    exact test _ (by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (p)); have _d1 := Weave.m_pre (Weave.s_one F) (Weave.s_one F); let _d2 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (p)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv p)); (fun h_1 ↦ h (Weave.memForward (Weave.inv p) R h_1)) (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv p)) R (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv p)) R _d0 (_d1 _d0 (vest K R n g) (_d1 (vest K R n g) R (Weave.backward (Weave.s_one F) R b.1) (Weave.backward R (vest K R n g) le)) (Weave.backward (vest K R n g) _d0 (Weave.eqL (vest K R n g) _d0 e))) (Weave.m_prod' _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv p)) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (p)) R _d2 (Weave.ident _d0) (Weave.ident _d2) (Weave.m_swap _d2 R R (Weave.m_pre _d2 R R (Weave.s_one F) (Weave.backward _d2 (Weave.s_one F) (Weave.inv_le p)) (Weave.m_swap R (Weave.s_one F) R (Weave.m_refl R)))))))))) (by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.times (Weave.inv p) t; let _d1 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (p)); let _d2 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (p)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv p)); (fun h_1 ↦ h (Weave.memForward _d0 R h_1)) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv p)) _d1 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv p)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t))) (atom_mul (Weave.inv p) t)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (Weave.s_one F) _d1 (vest K R n g) (Weave.memBackward t (vest K R n g) ht) (Weave.backward (vest K R n g) _d1 (Weave.eqL (vest K R n g) _d1 e))) (Weave.m_swap _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv p)) R (Weave.m_prod' _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv p)) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (p)) R _d2 (Weave.ident _d1) (Weave.ident _d2) (Weave.m_swap _d2 R R (Weave.m_pre _d2 R R (Weave.s_one F) (Weave.backward _d2 (Weave.s_one F) (Weave.inv_le p)) (Weave.m_swap R (Weave.s_one F) R (Weave.m_refl R))))))))))
  obtain ⟨x,hx,nx,h⟩ := s.cuts.twist_integral hn r.mem
  exact Cartier.untwist s.cuts.safe hx (go _ (r.twist s.cuts.safe nx hx) h)

end OAI.NumberTheory.RankCircuits.XL.Silk
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Ambient -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K M N I J P Q m : Span F} {x y z a b t ξ η θ : F} {n : ℕ}
variable {σ : F ≃+* F} {d r : ℕ} {w : Twist}

open Polynomial

lemma fresh_of_inj {H : Type*} [Field H]
    (u : F[X] →+* H) (inj : Function.Injective u) (p : Box R) :
    Fresh (frac (air (u.comp C) R)) (u X) := by
  let φ := u.comp C
  have s : Safe (⊤ : Span F) := ⟨box_top, fun _ _ => atom_le.mp le_top⟩
  refine Fresh.sub (K := air φ ⊤) ⟨?_,?_⟩
    (((p.air_box φ).frac_le (s.air_safe φ)).mpr ((air_le φ).mpr le_top))
  · exact fun e => X_ne_zero (inj (e.trans (map_zero u).symm))
  · intro q hq e
    have h : q ∈ (mapRingHom φ).range := by
      rw [mem_map_range]
      intro i
      obtain ⟨a,_,e⟩ := (mem_air φ).mp (hq i)
      exact ⟨a,e⟩
    obtain ⟨q,rfl⟩ := h
    have rel : (evalRingHom (u X)).comp (mapRingHom φ) = u := by
      ext <;> simp [φ]
    have z : q = 0 := inj (by rw [map_zero,←rel]; exact e)
    rw [z,map_zero]

private lemma polynomial_lift (σ : F ≃+* F) (h : ξ ≠ 0) :
    ∃ τ : F[X] ≃+* F[X], (∀ a, τ (C a) = C (σ a)) ∧ τ X = C ξ * X := by
  let u := eval₂RingHom (C.comp σ.toRingHom) (C ξ * X)
  let v := eval₂RingHom (C.comp σ.symm.toRingHom) (C (σ.symm ξ⁻¹) * X)
  have vu : v.comp u = RingHom.id _ := by
    ext
    · simp [v,u]
    · simp [v,u, ← mul_assoc, ← map_mul,h]
  have uv : u.comp v = RingHom.id _ := by
    ext
    · simp [v,u]
    · simp [v,u, ← mul_assoc, ← map_mul,h]
  refine ⟨{ u with
              invFun := v
              left_inv := DFunLike.congr_fun vu
              right_inv := DFunLike.congr_fun uv },fun a => ?_,?_⟩
  · change u _ = _
    simp [u]
  · change u _ = _
    simp [u]

private lemma base_change (σ : F ≃+* F) (h : ξ ≠ 0) (p : Box R) :
    ∃ (φ : F →+* FractionRing F[X]) (t : _) (τ : FractionRing F[X] ≃+* FractionRing F[X]),
      Fresh (frac (air φ R)) t ∧ (∀ a, φ (σ a) = τ (φ a)) ∧ τ t = φ ξ * t := by
  obtain ⟨u,c,e⟩ := polynomial_lift σ h
  let ι := algebraMap F[X] (FractionRing F[X])
  refine ⟨ι.comp C,ι X,IsFractionRing.ringEquivOfRingEquiv u,
    fresh_of_inj ι (IsFractionRing.injective ..) p,?_,?_⟩
  · intro a
    simp [ι,c]
  · simp [ι,e]

variable {V : Set (AbsoluteValue F ℝ)}

lemma Sheet.surface (s : Sheet V K R m) (ne : m ≠ 0) : Surface R m where
  point := s.point
  noeth := s.noeth
  broad x hx := by
    have l := s.point
    by_cases nx : x = 0
    · exact ⟨0,l.box.zero_prime,by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ (fun h_1 ↦ h (Weave.memForward x (Weave.s_zero F) h_1)) (Weave.memBackward x (Weave.s_zero F) ((Weave.van_iff x).mpr nx)))),by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ ne (Weave.eqSpan m (Weave.s_zero F) (Weave.forward m (Weave.s_zero F) (Classical.byContradiction fun h_1 ↦ h fun h ↦ h_1 (Weave.backward m (Weave.s_zero F) h))) (Weave.forward (Weave.s_zero F) m (Weave.m_zero (Weave.s_one F) m)))))⟩
    have w : ∃ v ∈ V, v x ≠ 1 := by
      by_contra! g
      focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ have _d0 := Local.prime l; let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)); have _d2 := s.cuts; (fun h ↦ _d0.3 (Weave.forward (Weave.s_one F) m h)) (Weave.m_pre (Weave.s_one F) (Weave.s_one F) m _d1 (Weave.backward (Weave.s_one F) _d1 (Weave.inv_ge x fun h ↦ (fun h ↦ nx ((Weave.van_iff x).mp (Weave.memForward x (Weave.s_zero F) h))) (Weave.memBackward x (Weave.s_zero F) ((Weave.van_iff x).mpr h)))) (Weave.m_prod _d1 (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) m (Weave.ident _d1) (Weave.memBackward x m hx) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) m m R (Weave.memBackward (Weave.inv x) R ((Cuts.unit_iff _d2).mpr (And.intro nx (And.intro (Cuts.le _d2 (l.pocket.le hx)) g))).3) _d0.2.1)))))
    obtain ⟨v,hv,d⟩ := w
    have h := l.pocket.le hx
    refine ⟨_, s.cuts.center hv,
      Span.mem_inf.mpr ⟨h,(s.cuts.mem_core hv).mpr ((s.cuts.bound hv h).lt_of_ne d)⟩,
      fun leak => ?_⟩
    obtain ⟨y,hy,e⟩ := s.below v hv
    exact ((s.cuts.mem_core hv).mp (Span.mem_inf.mp (leak hy)).2).ne e

lemma Sheet.reduceRees (goal : ReesGoal (FractionRing F[X]))
    (s : Sheet V K R m) (p : Petal R m x y z d r)
    (g : Spin R m x y z d σ ξ η)
    (k : Spoke R m r θ) (h : (n : F) ∉ m)
    (mode : (η = 1 ∧ w = Twist.scalar n) ∨ (η = θ ∧ w = Twist.norm r)) :
    0 < n ∧ Unlaces R m σ n w := by
  have pos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  have u : UnitAt R (n : F) := by focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ have _d0 := Weave.memForward (Weave.cn F n); have _d1 := Weave.memBackward (Weave.cn F n); have _d2 := s.point; have _d3 := _d0 R (_d1 R (Box.nat_mem _d2.box n)); let _d4 := Weave.inv (Weave.cn F n); (fun h_2 ↦ h (_d0 m h_2)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.cn F n)) (Weave.s_one F) m (Weave.s_zero F) (Classical.byContradiction fun h_2 ↦ h_1 (UnitAt.mk (fun h ↦ h_2 (_d1 (Weave.s_zero F) ((Weave.van_iff (Weave.cn F n)).mpr h))) _d3 (Weave.memForward _d4 R (Weave.memBackward _d4 R (Weave.local_inv R m (Weave.cn F n) _d2 _d3 fun h_3 ↦ (fun h_4 ↦ h (_d0 m h_4)) (_d1 m h_3)))))) (Weave.m_zero (Weave.s_one F) m))))
  obtain ⟨φ,t,τ,fresh,eqv,e⟩ := base_change σ g.unit.ne s.point.box
  refine ⟨pos, Unlaces.of_air eqv (goal ((s.surface p.ne).map φ) (p.map φ)
    (g.map φ eqv) (k.map φ) fresh e pos ?_ ?_)⟩
  · simpa using u.air_unit φ
  · rcases mode with ⟨rfl,e'⟩|⟨rfl,e'⟩
    · exact .inl ⟨map_one _,e'⟩
    · exact .inr ⟨rfl,e'⟩

theorem mic_of_rees (goal : ReesGoal (FractionRing F[X])) : MicAPI F where
  regular := Sheet.regular
  scalar s p g spoke h := by
    obtain ⟨_,k⟩ := spoke
    obtain ⟨pos,u⟩ := s.reduceRees goal p g k h (.inl ⟨rfl,rfl⟩)
    exact s.cartier_scalar pos (fun _ => g.maps s.point.pocket.le) u
  norm s p g k h := by
    obtain ⟨pos,u⟩ := s.reduceRees goal p g k h (.inr ⟨rfl,rfl⟩)
    exact s.cartier_norm pos (fun _ => g.maps s.point.pocket.le) u

end OAI.NumberTheory.RankCircuits.XL.Silk
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.ReesSpin -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

universe u
variable {F : Type u} [Field F]
variable {R m E P I S M : Span F} {X Y Z t a b c : F} {d r n : ℕ}

variable {σ : F ≃+* F} {ξ η θ : F} {w : Twist}
variable {L : Type*} [Field L] {G : Span L} {ρ : F → L} {τ : L ≃+* L}

lemma OnRing.intertwiner (a : OnRing E ρ) (σ : F ≃+* F) (τ : L ≃+* L) :
    ∃ S, Box S ∧ ∀ x, x ∈ S ↔ x ∈ E ∧ σ x ∈ E ∧ ρ (σ x) = τ (ρ x) := by
  let D := pull E σ E
  have f := a.box.onRing σ
  obtain ⟨lo,hi⟩ := f.le_pull.mp (le_refl D)
  have b := f.box_pull a.box
  obtain ⟨S,c,m⟩ := ((b.onRing σ).compose a hi).equalizer
    ((a.restrict b lo).post τ.toRingHom)
  exact ⟨S,c,fun x => (m x).trans ((and_congr_left' f.mem_pull).trans and_assoc)⟩

lemma Vertical.fit (v : Vertical E t ρ G)
    (ha : a ∈ E) (hb : b ∈ E)
    (d : σ a - b ∈ E * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t))) (e : τ (ρ a) = ρ b) :
    a ∈ E ∧ σ a ∈ E ∧ ρ (σ a) = τ (ρ a) := by
  have s : σ a ∈ E := by focus (rename_i _ri0 _ri1; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (DFunLike.coe σ a) b; let _d1 := Weave.s_mul E (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)); (fun h_1 ↦ h (Weave.memForward (DFunLike.coe σ a) E h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe σ a)) (Weave.s_one F) E (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) (Weave.triangleZ _d0 b (DFunLike.coe σ a) (Weave.minus_eq (DFunLike.coe σ a) b)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) E _d1 (Weave.memBackward _d0 _d1 d) (Weave.backward _d1 E (prime v).2.2)) (Weave.memBackward b E hb))))
  refine ⟨ha,s,?_⟩
  rw [e,←sub_eq_zero,←v.base.sub s hb,v.map_zero (sub_mem s hb)]
  exact d

namespace Rees

variable (h : Rees R m E X Y Z t d r)
  (g : Spin R m (t ^ d * X) (t ^ d * Y) (t * Z) d σ ξ η)
  (e : σ t = ξ*t)
include h g e

lemma torus_act : ∀ a ∈ torus R t, σ a ∈ torus R t := by
  have b := box_torus h.base t
  have l := Silk.le_torus R t
  have u := h.torus_unit
  have f := b.onRing σ
  have v : UnitAt (torus R t) (σ t) := by
    rw [e]
    exact UnitAt.mul b (by focus (rename_i _ri0; exact (have _d0 := g.unit; have _d1 := Weave.backward R (torus R t) l; UnitAt.mk (fun h ↦ (fun h ↦ _d0.1 ((Weave.van_iff ξ).mp (Weave.memForward ξ (Weave.s_zero F) h))) (Weave.memBackward ξ (Weave.s_zero F) ((Weave.van_iff ξ).mpr h))) (Weave.memForward ξ (torus R t) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ξ)) (Weave.s_one F) (torus R t) R (Weave.memBackward ξ R _d0.2) _d1)) (Weave.memForward (Weave.inv ξ) (torus R t) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv ξ)) (Weave.s_one F) (torus R t) R (Weave.memBackward (Weave.inv ξ) R _d0.3) _d1))))) u
  have le : torus R t ≤ pull (torus R t) σ (torus R t) :=
    (h.base.torus_le (f.box_pull b)).mpr ⟨fun _ ha =>
      f.mem_pull.mpr ⟨l ha,l (g.maps h.point.pocket.le ha)⟩,
      f.mem_pull.mpr ⟨u.mem,v.mem⟩,
      f.mem_pull.mpr ⟨u.inv_mem,by rw [map_inv₀]; exact v.inv_mem⟩⟩
  exact fun _ ha => (f.mem_pull.mp (le ha)).2

lemma initial :
    σ X - X ∈ E * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) ∧
    σ Y - η * Y ∈ E * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) ∧
    σ Z - Z ∈ E * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) := by
  have hx := g.onX
  have hy := g.onY
  have hz := g.onZ
  rw [mul_assoc η,←mul_assoc (ξ^d),mul_left_comm η] at hy
  rw [←mul_assoc (ξ^d)] at hx
  rw [map_mul,map_pow,e,mul_pow,←mul_sub,knot_scale] at hx hy
  rw [map_mul,e,←mul_assoc,←mul_sub] at hz
  focus (rename_i _ri0; exact (let _d0 := Weave.minus (DFunLike.coe σ X) X; let _d1 := Weave.s_mul E (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)); let _d2 := Weave.minus (DFunLike.coe σ Y) (Weave.times η Y); let _d3 := Weave.minus (DFunLike.coe σ Z) Z; let _d4 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow ξ d)); let _d5 := Weave.inv (Weave.pow ξ d); let _d6 := _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)); have _d7 := g.unit; have _d8 := UnitAt.pow (base h) _d7 d; have _d9 := Weave.van_iff (Weave.pow ξ d); have _d10 := Weave.backward (Weave.s_one F) _d6 (Weave.inv_ge (Weave.pow ξ d) fun h ↦ (fun h ↦ _d8.1 (_d9.mp (Weave.memForward (Weave.pow ξ d) (Weave.s_zero F) h))) (Weave.memBackward (Weave.pow ξ d) (Weave.s_zero F) (_d9.mpr h))); have _d11 := Weave.m_prod _d6; let _d12 := Weave.s_mul (knot R X Y Z d) m; have _d13 := Weave.ident _d6; let _d14 := _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)); have _d15 := Weave.ident _d14; let _d16 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)); let _d17 := _d16 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.pow t d))); let _d18 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) d; have _d19 := Weave.backward (Weave.s_one F) _d17 (Weave.inv_ge (Weave.pow t d) fun h_1 ↦ (fun h_2 ↦ (fun h_3 ↦ (fun h_4 ↦ ne h ((Weave.van_iff t).mp (Weave.memForward t (Weave.s_zero F) h_4))) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (Weave.s_zero F) (Weave.powZeroBack (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) d (Weave.forward _d18 (Weave.s_zero F) h_3)))) (Weave.m_pre _d18 (Weave.s_one F) (Weave.s_zero F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) (Weave.backward _d18 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) _d18 (atom_pow t d))) h_2)) (Weave.memBackward (Weave.pow t d) (Weave.s_zero F) ((Weave.van_iff (Weave.pow t d)).mpr h_1))); have _d20 := Weave.m_prod _d17; let _d21 := _d16 (knot R X Y Z d); let _d22 := Weave.s_mul m _d21; have _d23 := Weave.ident _d17; have _d24 := Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)); let _d25 := Weave.times (Weave.pow ξ d) (Weave.pow t d); let _d26 := Weave.times _d25; let _d27 := _d26 _d0; have _d28 := Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d25)) (_d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d))) (atom_mul (Weave.pow ξ d) (Weave.pow t d)); have _d29 := Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d25)); let _d30 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d25)); have _d31 := atom_mul _d25; have _d32 := Weave.m_swap _d12; have _d33 := Weave.m_swap _d22 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.pow t d))) _d12 (Weave.m_prod _d22 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.pow t d))) _d12 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) _d12 _d17 (Weave.rotateProd _d22 _d21 m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) (knot R X Y Z d) (Weave.flipProd _d22 m _d21 (Weave.ident _d22)) (Weave.ident _d21)) _d23 (Weave.m_swap _d17 _d12 _d12 (Weave.m_pre _d17 _d12 _d12 (Weave.s_one F) (Weave.backward _d17 (Weave.s_one F) (Weave.inv_le (Weave.pow t d))) (_d32 (Weave.s_one F) _d12 (Weave.m_refl _d12))))); have _d34 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)); have _d35 := Weave.backward R E (le h); have _d36 := Weave.backward m _d1 (center h); have _d37 := Weave.ident _d1; have _d38 := Weave.m_prod _d1 E _d1 E (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) E _d37 (box h).2 (Weave.m_swap E (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) _d1 _d37); have _d39 := Weave.m_prod _d12 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) _d1 (knot R X Y Z d) m E (Weave.ident _d12) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (knot R X Y Z d) E (_d34 (knot R X Y Z d) E E (_d34 (Weave.s_one F) E R (Weave.memBackward _d5 R _d8.3) _d35) (Weave.m_swap (knot R X Y Z d) E E (Weave.m_pre (knot R X Y Z d) E E E (Weave.backward (knot R X Y Z d) E (knot_le h)) (box h).2)))) (Weave.m_pre m E _d1 _d1 _d36 _d38); And.intro (Weave.memForward _d0 _d1 (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d1 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d1 _d6 _d10 (_d11 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow ξ d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) _d12 _d13 (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow ξ d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d12 _d14 _d15 (Weave.m_swap (Weave.s_one F) _d14 _d12 (Weave.m_pre (Weave.s_one F) _d14 _d12 _d17 _d19 (_d20 _d14 _d12 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.pow t d))) _d22 _d23 (_d24 _d14 _d22 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d27)) (Weave.m_swap _d14 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d27)) (Weave.m_prod _d14 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d27)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow ξ d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d25)) _d15 _d28 (_d29 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d27)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d27)) (_d30 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0))) (_d31 _d0))))) (Weave.memBackward _d27 _d22 hx)) _d33)))) (_d32 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) _d1 _d39))))) (And.intro (Weave.memForward _d2 _d1 (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) _d1 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) _d1 _d6 _d10 (_d11 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow ξ d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (_d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2))) _d13 (Weave.ident (_d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)))) (Weave.m_swap (_d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) _d1 (Weave.m_pre (_d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) _d1 _d12 (Weave.m_swap (Weave.s_one F) (_d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2))) _d12 (Weave.m_pre (Weave.s_one F) (_d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2))) _d12 _d17 _d19 (_d20 (_d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2))) _d12 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.pow t d))) _d22 _d23 (_d24 (_d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2))) _d22 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d26 _d2)) (Weave.m_swap (_d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d26 _d2)) (Weave.m_prod (_d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow t d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d26 _d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow ξ d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d25)) (Weave.ident (_d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)))) _d28 (_d29 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d26 _d2)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d26 _d2)) (_d30 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2))) (_d31 _d2))))) (Weave.memBackward (_d26 _d2) _d22 hy)) _d33))) _d39)))))) (Weave.memForward _d3 _d1 (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) _d1 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) _d1 (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ξ)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv ξ))) (Weave.backward (Weave.s_one F) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ξ)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv ξ))) (Weave.inv_ge ξ fun h ↦ (fun h ↦ _d7.1 ((Weave.van_iff ξ).mp (Weave.memForward ξ (Weave.s_zero F) h))) (Weave.memBackward ξ (Weave.s_zero F) ((Weave.van_iff ξ).mpr h)))) (Weave.m_prod (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ξ)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv ξ))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ξ)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv ξ)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ξ)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3))) (Weave.ident (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ξ)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv ξ)))) (Weave.ident (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ξ)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)))) (Weave.m_swap (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ξ)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv ξ)) _d1 (Weave.m_pre (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ξ)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv ξ)) _d1 _d1 (Weave.m_swap (Weave.s_one F) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ξ)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3))) _d1 (Weave.m_pre (Weave.s_one F) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ξ)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3))) _d1 (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t))) (Weave.backward (Weave.s_one F) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t))) (Weave.inv_ge t fun h_1 ↦ (fun h_2 ↦ ne h ((Weave.van_iff t).mp (Weave.memForward t (Weave.s_zero F) h_2))) (Weave.memBackward t (Weave.s_zero F) ((Weave.van_iff t).mpr h_1)))) (Weave.m_prod (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t))) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ξ)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3))) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t)) (Weave.s_pow m 2) (Weave.ident (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t)))) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ξ)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3))) (Weave.s_pow m 2) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times (Weave.times ξ t) _d3)) (Weave.m_swap (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ξ)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times (Weave.times ξ t) _d3)) (Weave.m_prod (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ξ)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times (Weave.times ξ t) _d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ξ)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times ξ t)) (Weave.ident (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ξ)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)))) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times ξ t)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ξ)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t))) (atom_mul ξ t)) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times ξ t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times (Weave.times ξ t) _d3)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times (Weave.times ξ t) _d3)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times ξ t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3))) (atom_mul (Weave.times ξ t) _d3))))) (Weave.memBackward (Weave.times (Weave.times ξ t) _d3) (Weave.s_pow m 2) hz)) (Weave.m_swap (Weave.s_pow m 2) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t)) _d1 (Weave.m_prod (Weave.s_pow m 2) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t)) _d1 (Weave.s_pow m 1) (Weave.s_pow m 1) E (Weave.eqL (Weave.s_pow m 2) (Weave.s_mul (Weave.s_pow m 1) (Weave.s_pow m 1)) (Weave.powAdd m 1 1)) (Weave.m_pre (Weave.s_pow m 1) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t)) E _d1 (Weave.m_pre (Weave.s_pow m 1) (Weave.s_one F) _d1 m (Weave.backward (Weave.s_pow m 1) m (Weave.eqL (Weave.s_pow m 1) m (Weave.powOneEx m))) _d36) (Weave.m_prod' _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t)) E (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) E (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t))) _d37 (Weave.ident (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t)))) (Weave.m_swap (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t))) E E (Weave.m_pre (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t))) E E (Weave.s_one F) (Weave.backward (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t))) (Weave.s_one F) (Weave.inv_le t)) (Weave.m_swap E (Weave.s_one F) E (Weave.m_refl E)))))) (Weave.m_pre (Weave.s_pow m 1) E _d1 _d1 (Weave.m_pre (Weave.s_pow m 1) (Weave.s_one F) _d1 m (Weave.backward (Weave.s_pow m 1) m (Weave.eqL (Weave.s_pow m 1) m (Weave.powOneEx m))) _d36) _d38)))))) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv ξ)) _d1 _d1 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv ξ)) _d1 _d1 E (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv ξ)) (Weave.s_one F) E R (Weave.memBackward (Weave.inv ξ) R _d7.3) _d35) (Weave.m_swap _d1 E _d1 _d38))))))))))))

lemma intertwine (he : η ∈ R) (v : Vertical E t ρ G)
    (base : ∀ x ∈ R, τ (ρ x) = ρ x)
    (tx : τ (ρ X) = ρ X) (ty : τ (ρ Y) = ρ η * ρ Y)
    (tz : τ (ρ Z) = ρ Z) :
    ∀ a ∈ E, σ a ∈ E ∧ ρ (σ a) = τ (ρ a) := by
  obtain ⟨S,c,iff⟩ := v.base.intertwiner σ τ
  have sub : R ≤ S := fun a ha => (iff a).mpr
    (v.fit (h.le ha) (h.le ha) (h.center (g.inertia a ha)) (base a ha))
  have ht : t ∈ S := by
    have zero := (v.map_zero h.t_mem).mpr (by focus (rename_i _ri0 _; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul E (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)); (fun h ↦ h_1 (Weave.memForward t _d0 h)) (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) _d0 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) _d0 E (Weave.backward (Weave.s_one F) E (box h).1) (Weave.ident _d0))))))
    exact (iff t).mpr (v.fit h.t_mem h.t_mem
      (by focus (rename_i _ri0 _; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.minus (DFunLike.coe σ t); let _d1 := _d0 t; let _d2 := Weave.s_mul E (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)); have _d3 := Weave.minus_eq (DFunLike.coe σ t); let _d4 := _d0 (Weave.times ξ t); have _d5 := Weave.ident _d2; (fun h ↦ h_1 (Weave.memForward _d1 _d2 h)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe σ t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (Weave.triangleX _d1 t (DFunLike.coe σ t) (_d3 t)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe σ t)) (Weave.s_one F) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times ξ t)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe σ t)) (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times ξ t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times ξ t)) (Weave.triangleZ _d4 (Weave.times ξ t) (DFunLike.coe σ t) (_d3 (Weave.times ξ t))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times ξ t)) (Weave.s_zero F) (Weave.memBackward _d4 (Weave.s_zero F) ((Weave.van_iff _d4).mpr ((Weave.eqEl (DFunLike.coe σ t) (Weave.times ξ t)).mpr e))) (Weave.m_zero (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times ξ t)))) (Weave.m_refl (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times ξ t)))) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times ξ t)) (Weave.s_one F) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ξ)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) R (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times ξ t)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (ξ)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t))) (atom_mul ξ t)) (Weave.memBackward ξ R g.unit.2) (Weave.m_swap R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) _d2 (Weave.m_pre R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) _d2 E (Weave.backward R E (le h)) _d5)))) (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) _d2 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) _d2 E (Weave.backward (Weave.s_one F) E (box h).1) _d5)))))) (by rw [zero,map_zero]))
  obtain ⟨hx,hy,hz⟩ := h.initial g e
  rw [←v.base.mul (h.le he) h.Y_mem] at ty
  have le : E ≤ S := (h.gen_iff c).mpr ⟨sub,ht,
    (iff _).mpr (v.fit h.X_mem h.X_mem hx tx),
    (iff _).mpr (v.fit h.Y_mem (h.box.mul_mem (h.le he) h.Y_mem) hy ty),
    (iff _).mpr (v.fit h.Z_mem h.Z_mem hz tz)⟩
  exact fun a ha => ((iff a).mp (le ha)).2

theorem unlaces (s : Spoke R m r θ)
    (hn : 0 < n) (u : UnitAt R (n:F))
    (hw : (η = 1 ∧ w = Twist.scalar n) ∨ (η = θ ∧ w = Twist.norm r)) :
    Unlaces R m σ n w := by
  have he : η ∈ R := hw.elim (fun p => p.1.symm ▸ h.base.one_mem)
    (fun p => p.1.symm ▸ s.unit.mem)
  obtain ⟨L,_,G,ρ,τ,v,burns,base,tx,ty,tz⟩ := h.realization s he hn hw
  have i := h.intertwine g e he v base tx ty tz
  exact v.unlaces h.point.pocket h.point.proper h.fresh h.le h.hi u
    (fun a ha => (i a ha).1) (h.torus_act g e) (fun a ha => (i a ha).2) burns

end Rees

theorem reesGoal (F : Type u) [Field F] : ReesGoal F := by
  intro R m x y z t d r σ ξ η θ n w h p g s f e hn u hw
  obtain ⟨X,rfl⟩ : ∃ X, x = t ^ d * X := ⟨_, (mul_inv_cancel_left₀ (pow_ne_zero _ f.ne) x).symm⟩
  obtain ⟨Y,rfl⟩ : ∃ Y, y = t ^ d * Y := ⟨_, (mul_inv_cancel_left₀ (pow_ne_zero _ f.ne) y).symm⟩
  obtain ⟨Z,rfl⟩ : ∃ Z, z = t * Z := ⟨_, (mul_inv_cancel_left₀ f.ne z).symm⟩
  exact Rees.unlaces ⟨h,p,f,rfl⟩ g e s hn u hw






theorem micAPI (F : Type*) [Field F] : MicAPI F :=
  mic_of_rees (reesGoal _)

end OAI.NumberTheory.RankCircuits.XL.Silk
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Chime -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Module Filter
open scoped Topology

open Auto

abbrev Fr (q : Primes) : GQ := loc q (frob q)

def conjFr (q : Primes) (g : GQ) := g * Fr q * g⁻¹

lemma frequently_conjFr [Chebot] (g : GQ) {P : GQ → Prop} (h : ∀ᶠ k in 𝓝 g, P k) :
    ∃ᶠ q in cofinite, ∃ s, P (conjFr q s) :=
  frequently_primes.mpr (Chebot.often g _ h)

lemma choose_conjFr [Chebot] (g : GQ) {P : GQ → Prop} (h : ∀ᶠ k in 𝓝 g, P k)
    {Q : Primes → Prop} (k : ∀ᶠ q in cofinite, Q q) :
    ∃ q s, P (conjFr q s) ∧ Q q := by
  obtain ⟨q, ⟨s,u⟩, v⟩ := ((frequently_conjFr g h).and_eventually k).exists
  exact ⟨q,s,u,v⟩

variable {p : Primes}

def clang (r : Anchor p) : GQ := conjInf * r.h * conjInf⁻¹ * r.h⁻¹

lemma clang_killed (r : Anchor p) {H : Type*} [CommMonoid H] (f : GQ →* H) :
    f (clang r) = 1 := by
  simp only [clang, map_mul]
  rw [mul_right_comm (f conjInf), ← map_mul _ conjInf, mul_inv_cancel, map_one, one_mul,
    ← map_mul, mul_inv_cancel, map_one]

lemma clang_trace (r : Anchor p) : r.bar.tr (clang r) ≠ 2 := by
  intro h
  have d : (r.bar.rho (clang r)).det = 1 := by
    rw [GRes.det_rho, clang_killed]; rfl
  have z : (r.bar.rho (clang r) - 1).det = 0 := by
    rw [Resid.tr, Matrix.trace_fin_two] at h
    rw [Matrix.det_fin_two] at d
    simp [Matrix.det_fin_two]
    linear_combination d - h
  have z' : ((r.bar.rho (clang r) - 1) * r.bar.rho (r.h * conjInf)).det = 0 := by
    rw [Matrix.det_mul, z, zero_mul]
  rw [sub_mul, ← map_mul, clang, ← mul_assoc, inv_mul_cancel_right, inv_mul_cancel_right, one_mul] at z'

  rw [map_mul, map_mul, r.sigma] at z'
  simp [Matrix.det_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, r.upper,
    -mul_eq_zero] at z'
  apply mul_ne_zero (pow_ne_zero 2 (two_ne_zero_mod p r.three_le)) r.lower
  linear_combination (-z')

lemma bar_disjoint (r : Anchor p) :
    ∃ g, r.bar.tr g ^ 2 ≠ ((cycl₁ p g : ZMod p) + 1)^2 := by
  by_contra! hit
  simp only [← GRes.det_rho r.bar, Resid.tr] at hit
  have e := hit r.h
  have d := hit (conjInf * r.h)
  rw [map_mul, r.sigma] at d
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two, r.upper] at d e
  apply mul_ne_zero (pow_ne_zero 2 (two_ne_zero_mod p r.three_le)) r.lower
  linear_combination e - d

lemma conj_kill {H : Type*} [CommMonoid H] (f : GQ →* H) (q) (s) :
    f (conjFr q s) = f (Fr q) := by
  rw [conjFr, map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]

def Knows : Prop := ∀ {q p : Primes}, q ≠ p → chi p (Fr q) = ((q : ℕ) : ℤ_[p])

lemma Knows.mod (k : Knows) {q} (hq : q ≠ p) (s) :
    (cycl₁ p (conjFr q s) : ZMod p) = (q : ℕ) := by
  rw [conj_kill, cycl₁_val]
  exact (congrArg PadicInt.toZMod (k hq)).trans (map_natCast ..)

lemma Knows.res (k : Knows) (N : ℕ) [NeZero N] {q : Primes} (hq : ¬ (q : ℕ) ∣ N) (s) :
    (UnitHat.res N (cyclHat (conjFr q s)) : ZMod N) = (q : ℕ) := by
  rw [conj_kill, UnitHat.val_res, ← map_natCast (ZHat.res N), ZHat.res_eq_iff]
  intro p
  by_cases h : q = p
  · subst p
    rw [Nat.factorization_eq_zero_of_not_dvd hq]
    have : Subsingleton (ZMod ((q : ℕ)^0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim ..
  · rw [Pi.natCast_apply, UnitHat.val_apply, cyclHat_apply]
    exact congrArg _ (k h)

lemma Bay.clang_unit (b : Bay p) :
    IsUnit (b.seed.tr (clang b.anchor) - 2) := by
  rw [padic_unit_iff, map_sub, map_ofNat, b.bar_trace]
  exact sub_ne_zero.mpr (clang_trace _)

lemma Bay.clangs [Chebot] (b : Bay p) (kn : Knows) (N : ℕ) (hN : N ≠ 0) :
    ∃ᶠ q : Primes in cofinite, (q.val ≡ 1 [MOD N]) ∧
      IsUnit (b.seed.trFr q - (q.val + 1 : ℤ_[p])) := by
  have : NeZero N := ⟨hN⟩
  have h : ∀ᶠ g in 𝓝 (clang b.anchor), UnitHat.res N (cyclHat g) = 1 ∧
      cycl₁ p g = 1 ∧ b.anchor.bar.tr g = b.anchor.bar.tr (clang b.anchor) := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · apply ((UnitHat.continuous_res N).comp continuous_cyclHat).continuousAt.eventually (p := (· = 1))
      simp [clang_killed]
    · apply (continuous_cycl₁ p).continuousAt.eventually (p := (· = 1))
      simp [clang_killed]
    · apply b.anchor.bar.continuous_tr.continuousAt.eventually (p := (· = b.anchor.bar.tr (clang b.anchor)))
      simp
  refine ((frequently_conjFr _ h).and_eventually ((large_not_dvd hN).and
    (eventually_cofinite_ne p))).mono ?_

  rintro q ⟨⟨s,u,c,t⟩,nd,nq⟩
  constructor
  · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one, ← kn.res N nd s, u]
    rfl
  rw [padic_unit_iff, map_sub, b.bar_traceFr, map_add, map_natCast, map_one,
    ← kn.mod nq s, c, Units.val_one, one_add_one_eq_two]
  rw [conjFr, Resid.tr_conj] at t
  exact sub_ne_zero.mpr (t.trans_ne (clang_trace _))

lemma Bay.skews [Chebot] (b : Bay p) (kn : Knows) :
    ∃ᶠ q : Primes in cofinite,
      IsUnit (b.seed.trFr q - (q.val + 1 : ℤ_[p])) ∧
      IsUnit (b.seed.trFr q - -(q.val + 1 : ℤ_[p])) := by
  obtain ⟨g,hg⟩ := bar_disjoint b.anchor
  have h : ∀ᶠ t in 𝓝 g, b.anchor.bar.tr t ^ 2 ≠ ((cycl₁ p t : ZMod p) + 1)^2 :=
    (isOpen_ne_fun (b.anchor.bar.continuous_tr.pow 2)
      (((Units.continuous_val.comp (continuous_cycl₁ p)).add continuous_const).pow 2)).eventually_mem hg
  refine ((frequently_conjFr _ h).and_eventually (eventually_cofinite_ne p)).mono ?_
  rintro q ⟨⟨s,hs⟩,nq⟩
  rw [kn.mod nq, conjFr, Resid.tr_conj] at hs
  change b.anchor.bar.trFr q ^ 2 ≠ _ at hs
  simp only [padic_unit_iff, map_sub, b.bar_traceFr, map_neg, map_add, map_natCast, map_one,
    ne_eq, sub_eq_zero]
  exact ⟨fun e => hs (by rw [e]), fun e => hs (by rw [e, neg_sq])⟩
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Clapper -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

variable {p : Primes}

lemma knows : Knows := fun h => North.cycl_frob h.symm

lemma chi_Fr {q} (h : q ≠ p) : chi p (Fr q) = q.val := knows h

lemma Bay.diagnostic [Chebot] (b : Bay p) :
    Diagnostic p b.seed.trFr := b.clangs knows

lemma Bay.supply (V : GRep p) (hp : 2 < p.val) (hi : V.Irred) :
    ∃ b : Bay p, b.seed = V ∧ b.anchor.Fits V.bar := by
  obtain ⟨a,f⟩ := V.bar.exists_anchor hp hi
  exact ⟨⟨a,V,fun g => (f.tr g).symm⟩,rfl,f⟩

theorem bell [Chebot] : Bell where
  diagnostic V hp hi := by
    obtain ⟨b,rfl,-⟩ := Bay.supply V hp hi
    exact b.diagnostic
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Dress -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open Auto Filter
open scoped Topology

def dress (Q : Finset Primes) (d : ℕ) (L : Level) : Level :=
  fun q => if q ∈ Q then cut q d else L q

abbrev rim (Q : Finset Primes) (L : Level) : Level := dress Q 1 L

variable {Q : Finset Primes} {q p : Primes} {d : ℕ} {L : Level}

@[simp] lemma dress_in (hq : q ∈ Q) : dress Q d L q = cut q d := ite_eq_left hq
@[simp] lemma dress_out (hq : q ∉ Q) : dress Q d L q = L q := ite_eq_right hq
@[simp] lemma rim_in (hq : q ∈ Q) : rim Q L q = flag q 1 := (dress_in hq).trans (cut_self _)
@[simp] lemma rim_out (hq : q ∉ Q) : rim Q L q = L q := dress_out hq

lemma dress_stock (h : Stock L) : Stock (dress Q d L) := by
  refine ⟨⟨fun q => ?_, ?_⟩, fun q => ?_⟩
  · by_cases hq : q ∈ Q
    · rw [dress_in hq]; exact open_cut ..
    rw [dress_out hq]; exact h.good.isOpen _
  · have : ∀ᶠ q in cofinite, q ∉ Q := Q.finite_toSet.eventually_cofinite_notMem
    filter_upwards [this, h.good.eventually_top] with q hq e
    exact (dress_out hq).trans e
  · by_cases hq : q ∈ Q
    · rw [dress_in hq]; exact center_le_cut ..
    rw [dress_out hq]; exact h.central _

lemma dress_le : dress Q d L ≤ rim Q L := by
  intro q
  by_cases hq : q ∈ Q
  · rw [dress_in hq, rim_in hq]; exact cut_le ..
  rw [dress_out hq, rim_out hq]

lemma rim_le (h : ∀ q ∈ Q, L q = ⊤) : rim Q L ≤ L := by
  intro q
  by_cases hq : q ∈ Q
  · rw [h _ hq]; exact le_top
  rw [rim_out hq]

lemma dress_set (hp : p ∉ Q) (U) :
    dress Q d (L.set p U) = (dress Q d L).set p U := by
  funext q
  rcases eq_or_ne q p with rfl | qp
  · simp [hp]
  simp [qp, dress]

lemma dress_blank (hp : p ∉ Q) : dress Q d (blank p L) = blank p (dress Q d L) := dress_set hp _

lemma rim_erase (L) (hq : q ∈ Q) :
    rim Q L = (rim (Q.erase q) L).set q (flag q 1) := by
  funext k
  rcases eq_or_ne k q with rfl | nk
  · rw [Level.set_self, rim_in hq]
  simp [nk, rim, dress]

lemma rim_empty (L) : rim ∅ L = L := funext fun _ => rim_out (Finset.notMem_empty _)

lemma dressed_erase {U : Finset Primes} (hq : q ∈ U) (nq : q ∉ Q) :
    dress Q d (rim U L) = (dress Q d (rim (U.erase q) L)).set q (flag q 1) := by
  rw [rim_erase _ hq, dress_set nq]

section
variable {X : Type*} [MulAction GA X] {x : X}

lemma dressed_cut (hx : Fixed (dress Q d L) x) (hq : q ∈ Q) :
    Stable q (cut q d) x := dress_in (L := L) hq ▸ hx q

lemma rim_iw (hx : Fixed (rim Q L) x) (hq : q ∈ Q) :
    Stable q (flag q 1) x := rim_in (L := L) hq ▸ hx q

lemma dressed_shift (hx : Fixed (dress Q d L) x) (hq : q ∈ Q) :
    Fixed (dress Q d L) (jewel q • x) := by
  intro k
  rcases eq_or_ne k q with rfl | nk
  · rw [dress_in hq]; exact cut_move (dressed_cut hx hq) (diamond_mem _)
  exact (hx k).away nk (kin _ _)

lemma dressed_pow (hx : Fixed (dress Q d L) x) (hq : q ∈ Q) (hd : d ∣ q.val - 1) :
    jewel q ^ d • x = x := cut_power (dressed_cut hx hq) hd

lemma rim_jewel (hx : Fixed (rim Q L) x) (hq : q ∈ Q) :
    jewel q • x = x := rim_iw hx hq _ (diamond_mem _)

lemma undress (ord : ∀ q, orderOf (gem q) = q.val - 1)
    (hd : ∀ q ∈ Q, d ∣ q.val - 1) (hx : Fixed (dress Q d L) x)
    (j : ∀ q ∈ Q, jewel q • x = x) :
    Fixed (rim Q L) x := by
  intro q
  by_cases hq : q ∈ Q
  · rw [rim_in hq]
    exact cut_restore (dressed_cut hx hq) (hd q hq) (ord q) (j q hq)
  rw [rim_out hq, ← dress_out (L := L) (d := d) hq]
  exact hx q
end
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Shore -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology
open Patch

variable {p : Primes}


structure Shore (p : Primes) (S R : Finset Primes) (L : Level) : Prop where
  mem : p ∈ S
  sub : R ⊆ S
  away : p ∉ R
  stock : Stock L
  clear (q) : q ∈ R → L q = ⊤
  outside (q) : q ∉ S → L q = ⊤

namespace Shore

variable {S R : Finset Primes} {L : Level} (s : Shore p S R L)
include s

lemma far {U : Finset Primes} (u : U ⊆ R) : p ∉ U := fun h => s.away (u h)

lemma ne {q} (hq : q ∈ R) : q ≠ p := fun h => s.away (h ▸ hq)


lemma tame_slots {U Q : Finset Primes} (u : U ⊆ R) (dq : Disjoint Q S)
    (d : ℕ) {q : Primes} (h : q ∉ S ∪ Q ∨ (q ∈ R ∧ q ∉ U)) :
    q ≠ p ∧ blank p (dress Q d (rim U L)) q = ⊤ := by
  rcases h with h | ⟨hr,hu⟩
  · obtain ⟨hs,hq⟩ := Finset.notMem_union.mp h
    have qp : q ≠ p := fun e => hs (e ▸ s.mem)
    have hu : q ∉ U := fun v => hs (s.sub (u v))
    exact ⟨qp,by simp [hq,hu,qp,s.outside q hs]⟩

  have qp := s.ne hr
  have hq := Finset.disjoint_right.mp dq (s.sub hr)
  exact ⟨qp,by simp [hq,hu,qp,s.clear q hr]⟩

lemma base_clear {U Q : Finset Primes} (u : U ⊆ R) (dq : Disjoint Q S)
    (q) (hq : q ∈ Q) :
    blank p (rim U L) q = ⊤ := by
  have hs := Finset.disjoint_left.mp dq hq
  have hu : q ∉ U := fun v => hs (s.sub (u v))
  have qp : q ≠ p := fun e => hs (e ▸ s.mem)
  simp [hu,qp,s.outside q hs]

lemma change {U Q : Finset Primes} (u : U ⊆ R) (dq : Disjoint Q S)
    (d : ℕ) {q} (hq : q ∈ U) :
    let B := blank p (dress Q d (rim (U.erase q) L))
    q ≠ p ∧ q ∉ Q ∧ B q = ⊤ ∧
      blank p (dress Q d (rim U L)) = B.set q (flag q 1) := by
  have hr := u hq
  have qp := s.ne hr
  have nq := Finset.disjoint_right.mp dq (s.sub hr)
  refine ⟨qp,nq,by simp [qp,nq,s.clear q hr],?_⟩
  rw [dressed_erase hq nq]
  funext k
  by_cases kq : k = q
  · subst k; simp [qp]
  by_cases kp : k = p
  · subst k; simp [kq]
  simp [kq,kp]
end Shore
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Heel -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open Auto Filter
open scoped Topology

def heel (T : Finset Primes) : GA :=
  GA.of (fun q => if q ∈ T then GL2.diagA (uniformizer q) else 1)
    (T.finite_toSet.eventually_cofinite_notMem.mono fun q hq => by
      rw [ite_eq_right (show q ∉ T from hq)]
      exact Subgroup.one_mem _)

variable {T : Finset Primes} {q : Primes}

lemma heel_in (hq : q ∈ T) : evG q (heel T) = GL2.diagA (uniformizer q) := ite_eq_left hq

lemma heel_out (hq : q ∉ T) : evG q (heel T) = 1 := ite_eq_right hq

lemma heel_conj (T) (hq : q ∈ T) (k : Kq q) (hk : k ∈ ball q 1) :
    (evG q (heel T))⁻¹ * kin q k * evG q (heel T) ∈ (flag q 2).map (kin q) := by
  obtain ⟨-,hb,hc,-⟩ := (mem_ball_entries ..).mp hk
  rw [residue_eq_zero_iff, pow_one] at hb hc
  obtain ⟨b,eb⟩ := hb
  let y : Kq q := ⟨k.a, b, k.c * q.val, k.d, by
    rw [show b * (k.c * q.val) = k.b * k.c by rw [eb]; ring]
    exact k.unit⟩
  refine ⟨y,?_,?_⟩
  · rw [SetLike.mem_coe, mem_flag, residue_eq_zero_iff, sq]
    exact mul_dvd_mul hc dvd_rfl
  rw [heel_in hq, mul_assoc, eq_inv_mul_iff_mul_eq]
  apply GL2.ext <;> simp [y, eb]
  ring

variable {X : Type*} [MulAction GA X] {x : X}

lemma heel_shift (hq : q ∈ T) (c : Centered x) (hx : Stable q (flag q 2) x) :
    Stable q (pool q 1) (heel T • x) :=
  pool_of_ball (c.shift _) (hx.shift _ (heel_conj T hq))

lemma heel_same (hq : q ∉ T) {U : Subgroup (Kq q)} (hx : Stable q U x) :
    Stable q U (heel T • x) :=
  hx.shift_of_one (heel_out hq)

lemma gamma0_ne {p : Primes} (qp : q ≠ p) (N e : ℕ) (hN : 0 < N) :
    Level.gamma0 (N * p.val ^ e) q = flag q (N.factorization q.val) := by
  have ne : q.val ≠ p.val := fun h => qp (Subtype.ext h)
  rw [Level.gamma0_apply, Nat.factorization_mul hN.ne' (pow_ne_zero _ p.property.ne_zero)]
  simp [p.property.factorization_pow, ne]

lemma flag_to_pool (c : Centered x) {n} (hx : Stable q (flag q n) x) :
    Stable q (pool q n) x :=
  pool_of_ball c (hx.mono (ball_le_flag ..))
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Voyage -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology
open Patch

variable {p : Primes}


structure Voyage (b : Bay p) (goal : GRep p) (N : ℕ) where
  launch : Launch b.seed goal N
  adequate : b.anchor.bar.Adequate
  mild : b.anchor.bar.Mild
  Z : b.packets
  source : Z.Fits b.seed
  Y : b.packets
  target : Y.Fits goal
  S : Finset Primes
  mem : p ∈ S
  level (q) : q ∉ S → N.factorization q.val = 0
  good (q) : q ∉ S → Y.Ur q

lemma Launch.voyage {seed goal : GRep p} {N} (h : Launch seed goal N) :
    ∃ b : Bay p, b.seed = seed ∧ Nonempty (Voyage b goal N) := by
  obtain ⟨a,f⟩ := GRes.exists_anchor goal.bar h.three_le h.adequate.irred
  obtain ⟨Z,fz⟩ := f.packet seed h.same
  obtain ⟨Y,fy⟩ := f.packet goal rfl
  let b : Bay p := ⟨a,seed,fun g => by rw [f.tr,h.same]⟩
  have hs := (eventually_cofinite_ne p).and ((large_not_dvd h.level.ne').and h.good)
  have fin : Set.Finite {q : Primes | ¬(q ≠ p ∧ (¬q.val ∣ N) ∧ goal.Ur q)} := hs
  let S := fin.toFinset
  have ok q (nq : q ∉ S) : q ≠ p ∧ (¬q.val ∣ N) ∧ goal.Ur q := by
    simpa [S] using nq

  exact ⟨b, rfl, ⟨⟨h,f.adequate.mpr h.adequate,f.mild.mpr h.mild,Z,fz,Y,fy,S,
    by simp [S], fun q hq => Nat.factorization_eq_zero_of_not_dvd (ok q hq).2.1,
    fun q hq => (fy.ur q).mpr (ok q hq).2.2⟩⟩⟩

namespace Voyage

variable {b : Bay p} {goal N} (v : Voyage b goal N) {q : Primes}

open scoped Classical
def R := v.S.filter (fun q => q ≠ p ∧ b.anchor.bar.Ur q)

lemma mem_R : q ∈ v.R ↔ q ∈ v.S ∧ q ≠ p ∧ b.anchor.bar.Ur q := Finset.mem_filter

lemma laws [Inertia] (hq : q ≠ p) : LodeLaw (b.anchor.bar.here q) :=
  Inertia.laws b.anchor.three_le hq _

lemma zone [Inertia] : Zone b.anchor v.S v.R where
  prime := v.launch.prime
  adequate := v.adequate
  mem := v.mem
  outside _ h := (v.good _ h).res
  sub _ h := (v.mem_R.mp h).1
  notMem h := (v.mem_R.mp h).2.1 rfl
  switch _ h := (v.mem_R.mp h).2.2
  fixed q hs hr qp hi := hr (v.mem_R.mpr ⟨hs,qp, (laws qp).scalar (v.mild q qp) hi⟩)

open scoped Classical in
def sites (W : b.packets) := v.R.filter (fun q => ¬W.Ur q)

abbrev sourceU := v.sites v.Z
abbrev targetU := v.sites v.Y

lemma sites_sub (W : b.packets) : v.sites W ⊆ v.R := Finset.filter_subset ..

lemma endpt [Inertia] (W : b.packets) (h : W.Solid) :
    Endpt v.R W (v.sites W) where
  sub := v.sites_sub _
  st q hq := by
    obtain ⟨hr,nu⟩ := Finset.mem_filter.mp hq
    obtain ⟨-,qp,ru⟩ := v.mem_R.mp hr
    exact ((laws qp).endpoints (W.here q) (h.here q) (v.mild q qp) ru).resolve_left nu
  ur _ hr hn := by_contra fun nn => hn (Finset.mem_filter.mpr ⟨hr,nn⟩)
  solid _ := h

lemma source_end [Inertia] : Endpt v.R v.Z v.sourceU :=
  v.endpt _ v.source.solid

lemma target_end [Inertia] : Endpt v.R v.Y v.targetU :=
  v.endpt _ v.target.solid

lemma source_finite (hp : p.val = 3) (qp : q ≠ p) : v.Z.FiniteAt q :=
  (v.source.finiteAt q).mpr (v.launch.finite hp q qp)

lemma source_empty [Inertia] (hp : p.val = 3) : v.sourceU = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨hr,nu⟩ := Finset.mem_filter.mp hq
  obtain ⟨-,qp,ru⟩ := v.mem_R.mp hr
  exact nu ((laws qp).solid_ur _ (v.source.solid.here q) ru (v.source_finite hp qp))

def locked := v.S.filter (fun q => q ∉ v.R ∧ q ≠ p)

lemma mem_locked : q ∈ v.locked ↔ q ∈ v.S ∧ q ∉ v.R ∧ q ≠ p := Finset.mem_filter

lemma away (hq : q ∈ v.locked) : q ≠ p := (v.mem_locked.mp hq).2.2

lemma nonscalar [Inertia] (hq : q ∈ v.locked) : ¬ b.anchor.bar.ScalarI q :=
  let h := v.mem_locked.mp hq
  v.zone.fixed _ h.1 h.2.1 h.2.2


def slots := v.locked.filter (fun q => p.val = 3 ∧ b.anchor.bar.Tame q)

lemma mem_slots : q ∈ v.slots ↔ q ∈ v.locked ∧ p.val = 3 ∧ b.anchor.bar.Tame q :=
  Finset.mem_filter


def L : Level :=
  fun q => if q ∈ v.locked then pool q (if q ∈ v.slots then 1 else N.factorization q.val) else ⊤

lemma slot_pool (hq : q ∈ v.slots) : v.L q = pool q 1 := by
  simp [L,hq,(v.mem_slots.mp hq).1]

lemma outside (hq : q ∉ v.S) : v.L q = ⊤ := by simp [L,v.mem_locked,hq]

lemma clear (hq : q ∈ v.R) : v.L q = ⊤ := by simp [L,v.mem_locked,hq]

lemma stock : Stock v.L := by
  refine ⟨⟨fun q => ?_,v.S.finite_toSet.eventually_cofinite_notMem.mono (fun _ => v.outside)⟩,
    fun q => ?_⟩
  · unfold L; split
    · exact open_pool ..
    · exact isOpen_univ
  · unfold L; split
    · exact center_le_pool ..
    · exact le_top

lemma shore [Inertia] : Shore p v.S v.R v.L :=
  ⟨v.mem,v.zone.sub,v.zone.notMem,v.stock,fun _ => v.clear,fun _ => v.outside⟩

variable [Inertia]

lemma slot_bound (hq : q ∈ v.slots) : N.factorization q.val ≤ 2 := by
  obtain ⟨locked,hp,tame⟩ := v.mem_slots.mp hq
  have qp := v.away locked
  exact v.launch.tame_bound hp q qp ((v.source.tame q).mp ((laws qp).tame _ tame))

lemma st_bound (hq : q ∈ v.sourceU) : N.factorization q.val ≤ 1 := by
  rcases v.zone.prime with hp|hp
  · simp [v.source_empty hp] at hq
  have qp := v.shore.ne (v.source_end.sub hq)
  obtain ⟨s,ep,_⟩ := (v.source_end.st q hq).1
  exact v.launch.inv_bound hp q qp ((v.source.hasInv q).mp ((laws qp).two_inv _ ep))

lemma free_bound (qp : q ≠ p) (nl : q ∉ v.locked) (nu : q ∉ v.sourceU) :
    N.factorization q.val = 0 := by
  by_cases hs : q ∈ v.S
  · have hr := by_contra fun nr => nl (v.mem_locked.mpr ⟨hs,nr,qp⟩)
    exact v.launch.good_bound q qp ((v.source.ur q).mp (v.source_end.ur q hr nu))
  exact v.level q hs

lemma heel_fixed {X : Type*} [MulAction GA X] {x : X} (c : Centered x) {e : ℕ}
    (hx : Fixed (Level.gamma0 (N * p.val ^ e)) x) :
    Fixed (blank p (rim v.sourceU v.L)) (heel v.slots • x) := by
  apply fixed_blank.mpr
  intro q qp
  have fx := hx q
  rw [gamma0_ne qp _ _ v.launch.level] at fx

  by_cases locked : q ∈ v.locked
  · have nu : q ∉ v.sourceU := fun hu => (v.mem_locked.mp locked).2.1 (v.source_end.sub hu)
    rw [rim_out nu]
    by_cases slot : q ∈ v.slots
    · rw [v.slot_pool slot]
      exact heel_shift slot c (fx.mono (flag_anti _ (v.slot_bound slot)))
    rw [L, ite_eq_left locked, ite_eq_right slot]
    exact heel_same slot (flag_to_pool c fx)
  have ns : q ∉ v.slots := fun slot => locked (v.mem_slots.mp slot).1
  refine heel_same ns ?_
  by_cases u : q ∈ v.sourceU
  · rw [rim_in u]
    exact fx.mono (flag_anti _ (v.st_bound u))
  · rw [v.free_bound qp locked u, flag_zero] at fx
    exact fx.mono le_top
end Voyage
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Tracks -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology
open Patch

variable {p : Primes} {a : Anchor p}

lemma tone_ink {V : Packet a} (h : V.Solid) (q : Primes) :
    IsInk (inertiaTone V q) :=
  h.tr _

lemma selector_here [Inertia] {q} (qp : q ≠ p)
    (V : Packet a) (solid : V.Solid) :
    ∃ f : Script p, ∀ W : Packet a,
      page W f ≠ 0 ↔ W.profile q = V.profile q := by
  obtain ⟨g,hg⟩ := (Inertia.laws a.three_le qp _).selector (V.here q) (solid.here q)
  let u : FreeAlgebra ℤ_[p] (GLoc q) →ₐ[ℤ_[p]] Script p :=
    FreeAlgebra.lift _ (fun x => FreeAlgebra.ι _ (loc q x))
  refine ⟨u g, fun W => ?_⟩
  have e : (page W).comp u = FreeAlgebra.lift _ (W.here q).tr := by
    ext x
    simp [u, page, Lifting.here_tr]
  rw [← AlgHom.comp_apply, e]
  exact hg _

lemma trace_conjInf (V : Packet a) : V.tr conjInf = 0 := by
  simp [Lifting.tr, V.sigma]

namespace Voyage

variable {b : Bay p} {goal N} (v : Voyage b goal N) {q : Primes}

def Tracks (W V : b.packets) : Prop :=
  ∀ q ∈ v.locked, W.profile q = V.profile q

variable [Inertia]

lemma selector :
    ∃ f : Script p, ∀ W, page W f ≠ 0 ↔ v.Tracks W v.Z := by
  unfold Tracks
  suffices ∀ t : Finset Primes, t ⊆ v.locked →
      ∃ f : Script p, ∀ W : b.packets, page W f ≠ 0 ↔
        ∀ q ∈ t, W.profile q = v.Z.profile q from this _ (fun _ => id)
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ => ⟨1,by simp⟩
  | @insert q t _ ih =>
    intro h
    obtain ⟨f,hf⟩ := selector_here (v.away (h (Finset.mem_insert_self ..))) v.Z v.source.solid
    obtain ⟨g,hg⟩ := ih (fun _ he => h (Finset.mem_insert_of_mem he))
    refine ⟨f*g, fun W => ?_⟩
    rw [map_mul, mul_ne_zero_iff, hf, hg, Finset.forall_mem_insert]

lemma five (hp : p.val = 5) : v.Tracks v.Z v.Y := by
  intro q hq
  have qp := v.away hq
  exact (laws qp).match_five hp (v.mild _ qp) (v.nonscalar hq)
    _ _ (v.source.solid.here q) (v.target.solid.here q)

lemma mismatch (hp : p.val = 3) (hq : q ∈ v.locked) (hne : v.Z.profile q ≠ v.Y.profile q) :
    b.anchor.bar.Tame q ∧ inertiaTone v.Z q = -1 ∧ inertiaTone v.Y q = 2 :=
  (laws (v.away hq)).mismatch hp (v.mild _ (v.away hq)) (v.nonscalar hq)
    _ _ (v.source.solid.here q) (v.target.solid.here q) (v.source_finite hp (v.away hq)) hne

lemma tone_match (hq : q ∈ v.slots) (V W : b.packets) :
    V.profile q = W.profile q ↔ inertiaTone V q = inertiaTone W q :=
  (laws (v.away (v.mem_slots.mp hq).1)).tame_match _ _ (v.mem_slots.mp hq).2.2

lemma test (hp : p.val = 3) :
    ∃ k : GQ, ∀ W : b.packets,
      (W.tr k = 0 ∨ W.tr k ^ 2 = 3) ∧
      (W.tr k = 0 ↔ ∀ q ∈ v.locked, ¬ b.anchor.bar.Tame q → W.profile q = v.Y.profile q) := by
  by_cases all : ∀ q ∈ v.locked, b.anchor.bar.Tame q
  · exact ⟨conjInf, fun W => ⟨.inl (trace_conjInf W), iff_of_true (trace_conjInf W)
      (fun q hq nt => (nt (all q hq)).elim)⟩⟩
  push Not at all
  have aux (q) (hq : q ∈ v.locked) (nt : ¬ b.anchor.bar.Tame q) :=
    (laws (v.away hq)).ambiguity hp (v.mild q (v.away hq)) nt (v.Y.here q) (v.target.solid.here q)
  obtain ⟨q,hq,nt⟩ := all
  obtain ⟨two,i,-,hi⟩ := aux q hq nt
  refine ⟨loc q i, fun W => ⟨or_iff_not_imp_left.mpr (hi (W.here q)).2, ?_⟩⟩
  refine (hi (W.here q)).1.trans ⟨fun e t ht wild => ?_, fun h => h q hq nt⟩
  have : t = q := Subtype.ext ((aux t ht wild).1.trans two.symm)
  subst t; exact e

lemma three (hp : p.val = 3) {n : ℕ} (hn : 2 ≤ n) {V} (hv : v.Tracks V v.Z) :
    ∃ k : GQ,
      Typhoon v.slots (plug p n (rim v.sourceU v.L)) (inertiaTone v.Y) k V ∧
      ∀ W, After v.slots (inertiaTone v.Y) k W → v.Tracks W v.Y := by
  rw [v.source_empty hp, rim_empty]
  obtain ⟨k,hk⟩ := v.test hp
  have sub : v.slots ⊆ v.locked := fun _ h => (v.mem_slots.mp h).1
  have tone (q) (h : q ∈ v.slots) := (v.tone_match h _ _).mp (hv q (sub h))
  refine ⟨k, ⟨hp,fun _ h => v.away (sub h), v.stock.calm _ hn,
    fun _ h => (plug_ne _ _ (v.away (sub h))).trans (v.slot_pool h),
    fun _ h => v.nonscalar (sub h), fun q h => by rw [tone q h]; exact tone_ink v.source.solid q,
    fun q h => ?_, fun W => (hk W).1, (hk V).2.mpr (fun q h nt => ?_)⟩, fun W w q h => ?_⟩
  · rw [tone q h]
    exact or_iff_not_imp_left.mpr (fun ne =>
      (v.mismatch hp (sub h) (mt (v.tone_match h _ _).mp ne)).2)
  · rw [hv q h]
    exact by_contra fun ne => nt (v.mismatch hp h ne).1
  · by_cases tame : b.anchor.bar.Tame q
    · have qslot := v.mem_slots.mpr ⟨h,hp,tame⟩
      exact (v.tone_match qslot _ _).mpr (w.1 q qslot)
    exact (hk W).2.mp w.2 q h tame
end Voyage
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

