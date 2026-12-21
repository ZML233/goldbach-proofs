import Conjectures.Bsd.LfunctionRational.Part03
import Conjectures.Bsd.LfunctionRational.Part11
import Conjectures.Bsd.LfunctionRational.Part21
import Conjectures.Bsd.LfunctionRational.Part38

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Cusps -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

namespace Page.Point

variable [FiberAPI] {A : Page q} {x : A.Point} {t : X}


lemma cusp_unique (p : BaseParam q t) (h : t ∈ x.m)
    {u} (p' : BaseParam q u) (h' : u ∈ x.m) : t = u := by
  have mem {c} (a : c ∈ tips (plinth q)) : c ∈ A.K :=
    Passive.tips_mem (pedestal q) A.roots_plinth a
  have sep := fun {c d} => Passive.tips_diff (pedestal q) (reduces q) (tame_plinth q)
    (c := c) (d := d)
  have r := x.ring
  have no {c} (a : c ∈ tips (plinth q)) :
      haupt (plinth q) - constX c ∈ x.m → (haupt (plinth q))⁻¹ ∉ x.m := by
    have : v q c ≤ 1 := by
      by_cases e : c = 0
      · simp [e]
      simpa only [sub_zero] using (sep a (Passive.tips_zero (pedestal q)) e).le
    have b := x.constants (A.integral (mem a) this)
    focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ have _d0 := Local.prime r; let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (haupt (plinth q))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (haupt (plinth q)))); let _d2 := Weave.minus (haupt (plinth q)) (DFunLike.coe constX c); (fun h ↦ _d0.3 (Weave.forward (Weave.s_one X) x.2 h)) (Weave.m_pre (Weave.s_one X) (Weave.s_one X) x.2 _d1 (Weave.backward (Weave.s_one X) _d1 (Weave.inv_ge (haupt (plinth q)) fun h ↦ (fun h ↦ Edge.ne_zero (haupt_edge (pedestal q)) (pedestal q) ((Weave.van_iff (haupt (plinth q))).mp (Weave.memForward (haupt (plinth q)) (Weave.s_zero X) h))) (Weave.memBackward (haupt (plinth q)) (Weave.s_zero X) ((Weave.van_iff (haupt (plinth q))).mpr h)))) (Weave.m_prod _d1 (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (haupt (plinth q))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (haupt (plinth q)))) x.1 (Weave.ident _d1) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (haupt (plinth q))) (Weave.s_one X) x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe constX c)) (Weave.triangleZ _d2 (DFunLike.coe constX c) (haupt (plinth q)) (Weave.minus_eq (haupt (plinth q)) (DFunLike.coe constX c))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one X) x.1 x.2 (Classical.byContradiction fun h_1 ↦ h (Weave.imp1 (Weave.s_mem _d2 x.2) (¬Weave.s_mem (Weave.inv (haupt (plinth q))) x.2) fun h ↦ h_1 (Weave.memBackward _d2 x.2 h))) (Weave.backward x.2 x.1 _d0.2.2)) (Weave.memBackward (DFunLike.coe constX c) x.1 b)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (haupt (plinth q)))) x.1 x.2 x.2 (Classical.byContradiction fun h_1 ↦ h (Weave.imp2 (Weave.s_mem _d2 x.2) (¬Weave.s_mem (Weave.inv (haupt (plinth q))) x.2) fun h ↦ h_1 (Weave.memBackward (Weave.inv (haupt (plinth q))) x.2 h))) (Weave.m_swap x.1 x.2 x.2 _d0.2.1))))))
  rcases p with rfl | ⟨c,a,rfl⟩ <;> rcases p' with rfl | ⟨d,b,rfl⟩
  · rfl
  · exact (no b h' h).elim
  · exact (no a h h').elim
  obtain e | e := eq_or_ne c d
  · rw [e]
  have small : constX (c-d) ∈ x.m := by rw [map_sub]; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.minus (DFunLike.coe constX c) (DFunLike.coe constX d); let _d1 := Weave.minus (haupt (plinth q)) (DFunLike.coe constX c); let _d2 := Weave.minus (haupt (plinth q)) (DFunLike.coe constX d); (fun h ↦ h_1 (Weave.memForward _d0 x.2 h)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.chordThird (DFunLike.coe constX c) (haupt (plinth q)) (DFunLike.coe constX d) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.chordFlip (haupt (plinth q)) (DFunLike.coe constX c) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.chord0 (haupt (plinth q)) (DFunLike.coe constX c))) (Weave.chord0 (haupt (plinth q)) (DFunLike.coe constX d)) (Weave.chord0 (DFunLike.coe constX c) (DFunLike.coe constX d))) (Weave.memBackward _d1 x.2 h) (Weave.memBackward _d2 x.2 h')))
  exact ((x.const_small (A.K.sub_mem (mem a) (mem b))).mp small).ne (sep a b e) |>.elim

lemma all_cusps (p : BaseParam q t) (h : t ∈ x.m)
    {r} (e : A.land r = x) (k : Cusp r.w) : r.w t < 1 := by
  obtain ⟨_,p',z⟩ := (Passive.cusp_iff (pedestal q) r.place).mp k
  rwa [cusp_unique p h p' (cusp_m e p' z)]

lemma riser {r : Seat q} (p : BaseParam q t) (above : r.w t < 1) (e : A.land r = x)
    {f R} (h : Riser (v q) A.M A.K t r.w f R)
    (eqn : R = f ^ (A.M / plinth q) / t) :
    UnitAt x.R R ∧ f ∈ x.m ∧ t ∈ x.R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f ^ (A.M / plinth q))) := by
  have Rflake : Flake (v q) R := eqn ▸ (h.flake.pow _).div p.sound
  have tm := cusp_m e p above
  have both {w} (hw : w ∈ beams q x.R) : w f ≤ 1 ∧ w R ≤ 1 := by
    rcases x.beam_cases hw with ⟨u,d,rfl⟩|⟨s,_,rfl⟩
    · by_cases k : Cusp u.w
      · exact h.bounds _ u.place (all_cusps p tm d k)
      exact ⟨(h.flake.horiz _ u.place k).le,(Rflake.horiz _ u.place k).le⟩
    exact ⟨(s.flake h.flake).le,(s.flake Rflake).le⟩
  have ff := A.mem_F.mpr h.mem
  have Rf : R ∈ A.F := by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.pow f (A.M / plinth q); let _d1 := Weave.slash _d0 t; let _d2 := Weave.minus R _d1; let _d3 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (A.M / plinth q); (fun h_1 ↦ h (Weave.memForward R A.F h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (R)) (Weave.s_one X) A.F (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (R)) (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.triangleZ _d2 _d1 R (Weave.minus_eq R _d1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_zero X) (Weave.memBackward _d2 (Weave.s_zero X) ((Weave.van_iff _d2).mpr ((Weave.eqEl R _d1).mpr eqn))) (Weave.m_zero (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)))) (Weave.m_refl (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)))) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one X) A.F (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t)) _d3 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t))) (Weave.slash_atom _d0 t)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d3 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d3 (atom_pow f (A.M / plinth q)))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t)) _d3 A.F A.F (Weave.memBackward (Weave.inv t) A.F (Weave.safe_inv A.F t (safe A) (Weave.memForward t A.F (Weave.memBackward t A.F (BaseParam.field p A))))) (Weave.m_swap _d3 A.F A.F (Weave.m_diag _d3 A.F (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (A.M / plinth q)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) A.F A.F A.F (Weave.memBackward f A.F ff) (safe A).1.2))))))))
  have fx := x.cuts.mem.mpr ⟨ff,fun _ i => (both i).1⟩
  have Rx := x.cuts.mem.mpr ⟨Rf,fun _ i => (both i).2⟩
  have n : R ∉ x.m := by
    obtain ⟨c,_,good,z⟩ := h.good
    have : x.m ≤ r.P := e ▸ A.land_P r
    exact (Classical.byContradiction fun h ↦ have _d0 := Local.prime (Seat.ring r); let _d1 := Weave.inv (DFunLike.coe constX c); let _d2 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe constX c)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)); have _d3 := (Seat.unit_const r).mpr good; have _d4 := Weave.van_iff (DFunLike.coe constX c); let _d5 := Weave.minus R (DFunLike.coe constX c); (fun h ↦ _d0.3 (Weave.forward (Weave.s_one X) r.P h)) (Weave.m_pre (Weave.s_one X) (Weave.s_one X) r.P _d2 (Weave.backward (Weave.s_one X) _d2 (Weave.inv_ge (DFunLike.coe constX c) fun h ↦ (fun h ↦ _d3.1 (_d4.mp (Weave.memForward (DFunLike.coe constX c) (Weave.s_zero X) h))) (Weave.memBackward (DFunLike.coe constX c) (Weave.s_zero X) (_d4.mpr h)))) (Weave.m_prod _d2 (Weave.s_one X) r.P (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe constX c)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) r.P (Weave.ident _d2) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe constX c)) (Weave.s_one X) r.P (OAI.NumberTheory.RankCircuits.XL.Silk.atom (R)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (Weave.triangleY _d5 (DFunLike.coe constX c) R (Weave.minus_eq R (DFunLike.coe constX c))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (R)) (Weave.s_one X) r.P x.2 (Classical.byContradiction fun h_1 ↦ h fun h ↦ h_1 (Weave.memBackward R x.2 h)) (Weave.backward x.2 r.P this)) (Weave.memBackward _d5 r.P (Seat.core r z))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) r.P r.P r.D (Weave.memBackward _d1 r.D _d3.3) _d0.2.1))))
  
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.pow f (A.M / plinth q); let _d1 := Weave.s_mul x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)); have _d2 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (R)); have _d3 := Weave.memBackward R x.1 Rx; have _d4 := Weave.memForward R x.1 _d3; have _d5 := Weave.memBackward (Weave.inv R) x.1 (Weave.local_inv x.1 x.2 R (ring x) _d4 fun h ↦ (fun h ↦ n (Weave.memForward R x.2 h)) (Weave.memBackward R x.2 h)); have _d6 := Local.prime (ring x); let _d7 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (A.M / plinth q); let _d8 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t)); let _d9 := Weave.slash _d0 t; have _d10 := Weave.ident _d8; let _d11 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t)); have _d12 := Weave.slash_atom _d0 t; let _d13 := Weave.minus R _d9; have _d14 := Weave.minus_eq R _d9; have _d15 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d13)); have _d16 := Weave.memBackward _d13 (Weave.s_zero X) ((Weave.van_iff _d13).mpr ((Weave.eqEl R _d9).mpr eqn)); let _d17 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (R)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv R)); have _d18 := Weave.ident _d1; (fun h_1 ↦ (fun h_2 ↦ h (And.intro (UnitAt.mk (fun h ↦ (fun h ↦ (fun h ↦ n (Weave.memForward R x.2 h)) (_d2 (Weave.s_one X) x.2 (Weave.s_zero X) h (Weave.m_zero (Weave.s_one X) x.2))) (Weave.memBackward R (Weave.s_zero X) ((Weave.van_iff R).mpr h))) _d4 (Weave.memForward (Weave.inv R) x.1 _d5)) h_2)) (And.intro (Weave.memForward f x.2 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) x.2 (Weave.prime_pow x.1 x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (A.M / plinth q) _d6 (Weave.forward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) x.1 (Weave.memBackward f x.1 fx)) (Weave.forward _d7 x.2 (Weave.m_swap (Weave.s_one X) _d7 x.2 (Weave.m_pre (Weave.s_one X) _d7 x.2 _d8 (Weave.backward (Weave.s_one X) _d8 (Weave.inv_ge t fun h ↦ (fun h ↦ BaseParam.ne p ((Weave.van_iff t).mp (Weave.memForward t (Weave.s_zero X) h))) (Weave.memBackward t (Weave.s_zero X) ((Weave.van_iff t).mpr h)))) (Weave.m_prod' _d8 _d7 x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) _d10 (Weave.m_swap _d7 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (Weave.m_pre _d7 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.backward _d7 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d7 (atom_pow f (A.M / plinth q)))) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) _d11 _d12))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) x.2 x.2 (Weave.memBackward t x.2 tm) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) x.2 x.2 (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) x.2 x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (R)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d13)) (Weave.triangleY _d13 _d9 R _d14) (_d2 x.2 x.2 x.1 _d3 _d6.2.1) (_d15 x.2 x.2 (Weave.s_zero X) _d16 (Weave.m_zero x.2 x.2)))))))))))) (Weave.memForward t _d1 h_1))) (Weave.m_swap (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) _d1 (Weave.m_pre (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) _d1 _d17 (Weave.backward (Weave.s_one X) _d17 (Weave.inv_ge R fun h ↦ (fun h ↦ (fun h ↦ n (Weave.memForward R x.2 h)) (_d2 (Weave.s_one X) x.2 (Weave.s_zero X) h (Weave.m_zero (Weave.s_one X) x.2))) (Weave.memBackward R (Weave.s_zero X) ((Weave.van_iff R).mpr h)))) (Weave.m_prod _d17 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (R)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv R)) _d1 (Weave.ident _d17) (_d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (R)) (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d13)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (Weave.triangleZ _d13 _d9 R _d14) (_d15 (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (Weave.s_zero X) _d16 (Weave.m_zero (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)))) (Weave.m_refl (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)))) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one X) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) _d11 _d12) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (Weave.s_one X) _d8 (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv t)) _d8 _d10) (Weave.backward _d8 (Weave.s_one X) (Weave.inv_le t))) (Weave.m_swap (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d1 (Weave.m_pre (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d1 x.1 (Weave.backward (Weave.s_one X) x.1 _d6.1.1) _d18)))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv R)) _d1 _d1 x.1 _d5 (Weave.m_swap _d1 x.1 _d1 (Weave.m_prod _d1 x.1 _d1 x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) x.1 _d18 _d6.1.2 (Weave.m_swap x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d1 _d18)))))))))

omit [FiberAPI] in
private lemma upper_code {m b : ℕ} [NeZero m] [NeZero b]
    (d : b ∣ m) {k} (h : KA.res b k = 1) {y}
    (u : KA.res m k = GL2.upper y) :
    ∃ i : Fin (m/b), KA.res m k = GL2.upper (b * (i.val : ZMod m)) := by
  have z := KA.cast_res d k
  rw [h,u,GL2.map_upper] at z
  have c : ZMod.castHom d (ZMod b) y = 0 := congrArg GL2.b z
  have div : b ∣ y.val := (ZMod.natCast_eq_zero_iff ..).mp (by
    rwa [← map_natCast (ZMod.castHom d (ZMod b)), ZMod.natCast_zmod_val])
  refine ⟨⟨y.val / b,?_⟩,?_⟩
  · rw [← mul_lt_mul_iff_right₀ (NeZero.pos b),
      Nat.mul_div_cancel' div,Nat.mul_div_cancel' d]
    exact y.val_lt
  change KA.res m k = GL2.upper (b * ((y.val / b : ℕ) : ZMod m))
  rwa [← Nat.cast_mul,Nat.mul_div_cancel' div,ZMod.natCast_zmod_val]

lemma sprue_thin {r : Seat q} {k} (p : BaseParam q t)
    (sprue : Sprue (v q) (plinth q) A.M A.K t r.w k)
    (e : A.land r = x) :
    x.Thin := by
  have test {a} (d : a ∈ deck (plinth q)) :=
    sprue.test a (Deck.base d) _ (Deck.ig_wind d).symm (Deck.level d)
  have cap : x.Cap (A.M / plinth q) := by
    refine x.cap (Fintype.card_fin _).le
      (fun a i => KA.res A.M (k*wind a*k⁻¹) =
        GL2.upper (plinth q * (i.val : ZMod A.M))) ?_ ?_
    · intro a h
      obtain ⟨d,s,_⟩ := mem_stop.mp h
      obtain ⟨_,_,eqn,b,detect⟩ := test d
      have u := s.unit (riser p sprue.above e b eqn).1
      obtain ⟨_,w⟩ := detect ((x.cuts.unit_iff.mp u).2.2 _ (x.seat_beam.mpr e)).ge
      apply upper_code A.plinth_dvd _ w
      rw [map_mul,map_mul,map_inv,(Level.mem_full _ _).mp (Deck.level d),
        mul_one,mul_inv_cancel]
    · intro _ _ _ _ _ u v
      simpa only [map_mul,mul_left_inj,mul_right_inj] using u.trans v.symm
  obtain ⟨_,_,eqn,b,_⟩ := test (one_mem _)
  obtain ⟨_,m,z⟩ := riser p sprue.above e b eqn
  exact x.thin_of_power cap p.needle (cusp_m e p sprue.above)
    (fun s => s.flake b.flake) m (by focus (rename_i _ri0 _ _ _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow _ri0 (A.M / plinth q))); let _d1 := Weave.s_mul x.1 _d0; let _d2 := Weave.s_mul x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow _ri0 (A.M / plinth q))); (fun h_1 ↦ h (Weave.memForward t _d1 h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (Weave.s_one X) _d1 _d2 (Weave.memBackward t _d2 z) (Weave.m_prod' _d2 (Weave.s_one X) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow _ri0 (A.M / plinth q))) x.1 _d0 (Weave.ident _d2) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow _ri0 (A.M / plinth q))) _d0 (Weave.addRight (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow _ri0 (A.M / plinth q))))) (Weave.ident _d1))))))

lemma cusp_thin (c : ¬ x.Clear) : x.Thin := by
  obtain ⟨_,p,m⟩ := cusp_param c
  obtain ⟨w,_,z⟩ := FiberAPI.cusp_packet (pedestal q) (reduces q) (tame_plinth q)
    A.plinth_dvd A.roots p
  let r : Seat q := ⟨w,z.place⟩
  obtain ⟨_,d,s⟩ := p.needle.conjugate (cusp_m (r := r) rfl p z.above) m
  exact Thin.move (sprue_thin (r := r) p z rfl) d s

lemma Clear.posts_le (c : x.Clear) : x.posts ≤ deck A.N := by
  intro a h
  obtain ⟨d,b⟩ := mem_deck.mp (stop_le h)
  refine mem_deck.mpr ⟨?_,b⟩
  by_contra n
  obtain ⟨_,f,g,u,w⟩ := FiberAPI.tame (pedestal q) (reduces q) A.step A.tame
    (A.roots.of_dvd A.N_dvd) d n
  have f' := fiber_mono A.N_dvd le_rfl f
  have g' := fiber_mono A.N_dvd le_rfl g
  have m := x.echo h (c.flake (A.mem_F.mpr f') u).mem
  have := c.flake (A.mem_F.mpr (sub_mem g' f')) w
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ have _d0 := Local.prime (ring x); let _d1 := Weave.minus (a • _ri0) _ri0; let _d2 := Weave.inv _d1; let _d3 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)); have _d4 := Weave.van_iff _d1; have _d5 := Weave.memBackward _d1; (fun h ↦ _d0.3 (Weave.forward (Weave.s_one X) x.2 h)) (Weave.m_pre (Weave.s_one X) (Weave.s_one X) x.2 _d3 (Weave.backward (Weave.s_one X) _d3 (Weave.inv_ge _d1 fun h ↦ (fun h ↦ this.1 (_d4.mp (Weave.memForward _d1 (Weave.s_zero X) h))) (_d5 (Weave.s_zero X) (_d4.mpr h)))) (Weave.m_prod _d3 (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) x.2 (Weave.ident _d3) (_d5 x.2 m) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) x.2 x.2 x.1 (Weave.memBackward _d2 x.1 this.3) _d0.2.1)))))

lemma tame_thin (x : A.Point) (z : A.n = 0) : x.Thin := by
  by_cases c : x.Clear
  · refine x.thin_one (x.cap (Fintype.card_fin _).le
      (fun a _ => KA.res A.M (wind a) = 1) ?_
      (fun _ _ _ _ _ u v => u.trans v.symm))
    intro a h
    refine ⟨0,?_⟩
    rw [← Level.mem_full]
    apply Deck.level
    apply Deck.anti _ (c.posts_le h)
    simp [M,z]
  exact cusp_thin c

end Page.Point

lemma Page.tame_panel [FiberAPI] (A : Page q) (z : A.n = 0) :
    Subsingleton A.Panel :=
  A.connected fun x _ _ => (x.tame_thin z).unique

end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Label -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Nat (Primes)
open Auto GL2


abbrev Vec (q : Primes) := ℤ_[q] × ℤ_[q]

variable {q : Primes}

def e₁ : Vec q := (1,0)
def e₂ : Vec q := (0,1)


def act (g : Kq q) (x : Vec q) : Vec q :=
  (g.a*x.1 + g.b*x.2, g.c*x.1 + g.d*x.2)

@[simp] lemma act_one (x : Vec q) : act 1 x = x := by simp [act]

lemma act_mul (g h : Kq q) (x) : act (g*h) x = act g (act h x) := by
  apply Prod.ext <;> simp [act] <;> ring

@[simp] lemma act_inv_act (g : Kq q) (x) : act g⁻¹ (act g x) = x := by
  rw [←act_mul,inv_mul_cancel,act_one]

@[simp] lemma act_act_inv (g : Kq q) (x) : act g (act g⁻¹ x) = x := by
  rw [←act_mul,mul_inv_cancel,act_one]

lemma act_e₁ (g : Kq q) : act g e₁ = (g.a,g.c) := by simp [act,e₁]
lemma act_e₂ (g : Kq q) : act g e₂ = (g.b,g.d) := by simp [act,e₂]


def line (n : ℕ) (g : Kq q) : Set (Vec q) :=
  {x | residue q n (act g⁻¹ x).2 = 0}

variable {n : ℕ} {g h : Kq q}

lemma mem_line {x} : x ∈ line n g ↔ residue q n (act g⁻¹ x).2 = 0 := Iff.rfl

lemma act_mem_line (k : Kq q) (x) : act k x ∈ line n (k*g) ↔ x ∈ line n g := by
  simp [mem_line, act_mul]

@[simp] lemma col_mem_line (x : Vec q) : act g x ∈ line n g ↔ residue q n x.2 = 0 := by
  simp [mem_line]

lemma col_in_line : act g e₁ ∈ line n g := by
  rw [col_mem_line]
  exact map_zero _

lemma line_mul_cancel (k : Kq q) :
    line n (k*g) = line n (k*h) ↔ line n g = line n h := by
  simp only [Set.ext_iff]
  rw [Function.Surjective.forall (f := act k)
    (show Function.Surjective (act k) from fun x => ⟨_, act_act_inv _ _⟩)]
  simp [act_mem_line]

lemma line_one {x} : x ∈ line n (1 : Kq q) ↔ residue q n x.2 = 0 := by
  simp [mem_line]

lemma line_eq_one : line n g = line n 1 ↔ residue q n g.c = 0 := by
  constructor
  · intro e
    have h := col_in_line (n := n) (g := g)
    rwa [e,line_one,act_e₁] at h
  · intro hc
    ext x
    constructor
    · intro h
      let y := act g⁻¹ x
      have hy : residue q n y.2 = 0 := h
      rw [←act_act_inv g x]
      change act g y ∈ _
      simp [line_one, act, hc, hy]
    · intro h
      simp [mem_line, act, inv_c, hc, line_one.mp h]

lemma line_eq : line n h = line n g ↔ residue q n (g⁻¹*h).c = 0 := by
  rw [←line_mul_cancel g⁻¹,inv_mul_cancel,line_eq_one]

lemma line_eq_iff : line n h = line n g ↔ act h e₁ ∈ line n g := by
  rw [line_eq,mem_line,←act_mul,act_e₁]

lemma line_eq_of_res (hh : Kq.res q n g = Kq.res q n h) : line n g = line n h := by
  rw [line_eq,←Kq.res_c,map_mul,map_inv,hh,inv_mul_cancel,one_c]


def Labels (q : Primes) (n : ℕ) : Type :=
  Set.range (line (q := q) n)

def label (n : ℕ) (g : Kq q) : Labels q n := ⟨_,g,rfl⟩

lemma label_eq : label n g = label n h ↔ line n g = line n h :=
  Subtype.ext_iff

namespace Labels

lemma exists_rep (x : Labels q n) : ∃ g : Kq q, label n g = x ∧ g.det = 1 := by
  obtain ⟨_,g,rfl⟩ := x
  change ∃ k, label n k = label n g ∧ _
  refine ⟨g * diagD g.det⁻¹, ?_, by simp⟩
  rw [label_eq,line_eq,inv_mul_cancel_left,diagD_c,map_zero]

def rep (x : Labels q n) : Kq q := (exists_rep x).choose

@[simp] lemma label_rep (x : Labels q n) : label n x.rep = x := (exists_rep x).choose_spec.1
lemma det_rep (x : Labels q n) : x.rep.det = 1 := (exists_rep x).choose_spec.2

instance instFinite : Finite (Labels q n) :=
  Finite.of_injective (fun x => Kq.res q n x.rep) fun x y h => by
    simpa using label_eq.mpr (line_eq_of_res h)

instance : Fintype (Labels q n) := Fintype.ofFinite _

end Labels

abbrev Dig (q : Primes) (n : ℕ) := ZMod (q.val^n)

lemma a_unit (hc : residue q n g.c = 0) : IsUnit (residue q n g.a) := by
  have u := g.unit.map (residue q n)
  simp only [map_sub,map_mul,hc,mul_zero,sub_zero] at u
  exact isUnit_of_mul_isUnit_left u

lemma res_trace (hc : residue q n g.c = 0) (hg : g.det = 1) :
    residue q n g.a * residue q n g.d = 1 := by
  simpa [val_det,hc] using congrArg (residue q n) (congrArg Units.val hg)

lemma res_eq_of_upper (gc : residue q n g.c = 0) (hc : residue q n h.c = 0)
    (gd : g.det = 1) (hd : h.det = 1)
    (ha : residue q n g.a = residue q n h.a)
    (hb : residue q n g.b = residue q n h.b) :
    Kq.res q n g = Kq.res q n h := by
  apply GL2.ext ha hb (gc.trans hc.symm)
  rw [Kq.res_d,Kq.res_d]
  apply (a_unit gc).mul_left_cancel
  rw [res_trace gc gd,ha,res_trace hc hd]

lemma rep_upper : residue q n ((label n g).rep⁻¹ * g).c = 0 := by
  rw [← line_eq,← label_eq]
  simp



def encode (n : ℕ) (g : Kq q) : Labels q n × (Dig q n)ˣ × Dig q n :=
  (label n g,(a_unit (rep_upper (g := g))).unit,residue q n ((label n g).rep⁻¹ * g).b)

lemma encode_separates (gd : g.det = 1) (hd : h.det = 1) (e : encode n g = encode n h) :
    Kq.res q n g = Kq.res q n h := by
  obtain ⟨l,a,b⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
  let k := (label n h).rep
  have dg : (k⁻¹*g).det = 1 := by simp [k, Labels.det_rep, gd]
  have dh : (k⁻¹*h).det = 1 := by simp [k, Labels.det_rep, hd]
  have gc : residue q n (k⁻¹*g).c = 0 := by unfold k; rw [←l]; exact rep_upper
  have ha : residue q n (k⁻¹*g).a = residue q n (k⁻¹*h).a := by
    have a' := congrArg Units.val a
    simp only [IsUnit.unit_spec,l] at a'
    exact a'
  rw [l] at b
  have h := res_eq_of_upper gc rep_upper dg dh ha b
  rw [map_mul,map_mul] at h
  exact mul_left_cancel h



def third (u : (Dig q n)ˣ) : Kq q := upper ((u : Dig q n).val : ℤ_[q]) * turn

lemma third_c (u : (Dig q n)ˣ) : (third u).c = 1 := by simp [third]
lemma third_digit (u : (Dig q n)ˣ) : residue q n (third u).a = u := by simp [third]

lemma third_unit_a (hn : n ≠ 0) (u : (Dig q n)ˣ) : IsUnit (third u).a := by
  rw [←isUnit_residue q n hn,third_digit]
  exact u.isUnit

lemma third_distinct {u v : (Dig q n)ˣ}
    (h : line n (third u) = line n (third v)) : u = v := by
  rw [line_eq] at h
  unfold third at h
  have det : (third v).det = 1 := by simp [third]
  unfold third at det
  rw [mul_c,inv_c,inv_d,det] at h
  apply Units.ext
  simp at h
  linear_combination -h



lemma line_or_all (H : Set (Vec q))
    (sub : ∀ ⦃x y⦄, x ∈ H → y ∈ H → x-y∈H)
    (e : line n 1 ⊆ H)
    (covered : ∀ x∈H, ∃ g, x ∈ line n g ∧ line n g ⊆ H) :
    H ⊆ line n 1 ∨ (∀ x, x ∈ H) := by
  have fst (a : ℤ_[q]) : (a,0) ∈ H := e (line_one.mpr (map_zero _))
  classical
  refine or_iff_not_imp_left.mpr ?_
  rw [Set.not_subset]
  rintro ⟨⟨a,b⟩,x,y⟩
  have nb : residue q n b ≠ 0 := fun h => y (line_one.mpr h)
  obtain ⟨g,hg,incl⟩ := covered (0,b) (by simpa using sub x (fst a))
  
  rw [mem_line] at hg
  simp [act] at hg
  let k := g⁻¹
  have kc : IsUnit k.c := by
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add
      (show IsUnit (k.a*k.d + -(k.b*k.c)) from by simpa [←sub_eq_add_neg] using k.unit)
      with u|u
    · exact absurd (((isUnit_of_mul_isUnit_right u).map (residue q n)).mul_left_cancel
        (hg.trans (mul_zero _).symm)) nb
    exact isUnit_of_mul_isUnit_right (show IsUnit (k.b*k.c) by simpa using u.neg)
  obtain ⟨v,hv⟩ := kc.exists_right_inv
  rintro ⟨s,t⟩
  let z := -v * (k.d*t)
  have : (z,t) ∈ H := by
    apply incl
    rw [mem_line]
    have : k.c*z + k.d*t = 0 := by dsimp [z]; linear_combination -(k.d*t)*hv
    change residue q n (k.c*z + k.d*t) = 0
    rw [this,map_zero]
  simpa using sub this (fst (z-s))

lemma exists_upper_turn (g : Kq q) (h : IsUnit g.c) :
    ∃ z : ℤ_[q], ((upper z * turn)⁻¹ * g).c = 0 := by
  obtain ⟨v,hv⟩ := h.exists_right_inv
  refine ⟨g.a*v, ?_⟩
  rw [mul_c,inv_c,inv_d]
  simp
  linear_combination g.a*hv

lemma exists_upper_conj (gd : g.det = 1) (hc : residue q n g.c = 0) (x : ℤ_[q]) :
    ∃ y : ℤ_[q], Kq.res q n (upper x * g) = Kq.res q n (g * upper y) := by
  refine ⟨g.d * (x*g.d), ?_⟩
  apply GL2.ext <;> simp only [Kq.res_a,Kq.res_b,Kq.res_c,Kq.res_d,
    mul_a,mul_b,mul_c,mul_d,upper_a,upper_b,upper_c,upper_d] <;> simp [hc]
  linear_combination -(residue q n x * residue q n g.d)*(res_trace hc gd)


lemma res_is_upper (gd : g.det = 1) (hc : residue q n g.c = 0)
    (hd : residue q n (g.d-1) = 0) :
    Kq.res q n g = upper (residue q n g.b) := by
  rw [map_sub,map_one,sub_eq_zero] at hd
  refine GL2.ext ?_ rfl hc hd
  change residue q n g.a = 1
  simpa [hd] using res_trace hc gd

lemma fixed_upper_line (gd : g.det = 1)
    (h : line (2*n) (upper 1 * g) = line (2*n) g) :
    residue q n g.c = 0 := by
  rw [line_eq] at h
  have e : (g⁻¹*(upper 1 * g)).c = -(g.c ^ 2) := by
    rw [mul_c,inv_c,inv_d,gd]
    simp
    ring
  rw [e, map_neg, neg_eq_zero, residue_eq_zero_iff, mul_comm 2 n, pow_mul] at h
  rw [residue_eq_zero_iff]
  exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide)).mp h

end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Spin -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

open Auto.GL2


abbrev Reel (q : Primes) := ↥(det.ker : Subgroup (Kq q))

namespace Reel

def turn : Reel q := ⟨GL2.turn,det_turn⟩

def upper (z : ℤ_[q]) : Reel q := ⟨_,det_upper z⟩

def lower (z : ℤ_[q]) : Reel q := ⟨_,det_lower z⟩

variable (g : Reel q)

lemma det : g.1.det = 1 := g.2

end Reel


def helm : Reel q →* CX where
  toFun g := ⟨hereK q g.1,1,by rw [map_one, dpos_hereK, Reel.det]; simp⟩
  map_one' := Duo.ext (map_one _) rfl
  map_mul' _ _ := Duo.ext (map_mul (hereK q) _ _) (mul_one _).symm

variable (g : Reel q)

lemma helm_ga : (helm g).ga = hereK q g.1 := rfl
lemma helm_base : (helm g).base = 1 := rfl

lemma helm_deck {n} (d : ¬ q.val ∣ n) : helm g ∈ deck n := by
  rw [mem_deck, helm_ga, Level.hereK_mem_ga, Level.full_of_not_dvd d]
  exact ⟨trivial,rfl⟩

lemma helm_mem : helm g ∈ deck (plinth q) :=
  helm_deck g (tame_plinth q)

lemma helm_harbor : helm g ∈ harbor q :=
  Deck.in_harbor (helm_mem g)

lemma wind_helm : wind (helm g) = KA.single q g.1 := by
  apply ig_injective
  rw [Deck.ig_wind (helm_mem g),helm_ga,ig_single]

lemma Deck.wind_det {n} {a : CX} (h : a ∈ deck n) (q : Primes) :
    (wind a q).det = 1 :=
  (KA.det_apply ..).symm.trans (congrFun (Deck.det h) q)


def whirl (g : Reel q) : Sail q :=
  (mast q).push (helm_harbor g)

lemma whirl_w (x) : (whirl g).w x = glow q (helm g⁻¹ • x) := by
  rw [map_inv]; rfl

lemma whirl_one : whirl 1 = mast q := by
  apply Sail.ext; ext x
  rw [whirl_w,inv_one,map_one,one_smul]; rfl

lemma push_whirl (h) : (whirl h).push (helm_harbor g) = whirl (g*h) := by
  apply Sail.ext; ext
  rw [Sail.push_w,whirl_w,whirl_w,mul_inv_rev,map_mul,mul_smul,map_inv _ g]

lemma whirl_action (h) (x) :
    (whirl g).w (helm h • x) = (whirl (h⁻¹*g)).w x := by
  rw [whirl_w,whirl_w,mul_inv_rev,inv_inv,map_mul,mul_smul]

namespace Page

variable (A : Page q)

lemma factor : A.M.factorization q.val = A.n := by
  simp [M,Nat.factorization_mul (NeZero.ne _) (NeZero.ne _),
    Nat.factorization_eq_zero_of_not_dvd A.tame,q.2.factorization_pow]

lemma slot : Level.full A.M q = ball q A.n := by
  rw [Level.full_apply,A.factor]

lemma factor_away {l : Primes} (ne : l ≠ q) :
    A.M.factorization l.val = A.N.factorization l.val := by
  have : l.val ≠ q.val := fun e => ne (Subtype.ext e)
  simp [M,Nat.factorization_mul (NeZero.ne _) (NeZero.ne _),
    q.2.factorization_pow,this.symm]

lemma slot_away {l : Primes} (ne : l ≠ q) :
    Level.full A.M l = Level.full A.N l := by
  rw [Level.full_apply,A.factor_away ne,Level.full_apply]

lemma wind_res {a b} (ha : a ∈ deck A.N) (hb : b ∈ deck A.N)
    (e : Kq.res q A.n (wind a q) = Kq.res q A.n (wind b q)) :
    KA.res A.M (wind a) = KA.res A.M (wind b) := by
  rw [KA.res_eq_iff]
  intro l
  by_cases h : l = q
  · rwa [h,A.factor]
  rw [A.factor_away h]
  exact (KA.res_eq_iff ..).mp
    (by rw [(Level.mem_full ..).mp (Deck.level ha), (Level.mem_full ..).mp (Deck.level hb)]) l

variable [FiberAPI]

lemma helm_agree {g h : Reel q} (e : Kq.res q A.n g.1 = Kq.res q A.n h.1)
    {x} (hx : x ∈ A.F) : helm g • x = helm h • x :=
  Deck.agree (helm_mem g) (helm_mem h)
    (A.wind_res (helm_deck g A.tame) (helm_deck h A.tame)
      (by simpa only [wind_helm,KA.single_self]))
    (A.level hx)

lemma whirling (s : Sail q) :
    ∃ g : Reel q, Like A.F s.w (whirl g).w := by
  have := A.plain.tame_panel rfl
  obtain ⟨a,d,e⟩ := A.conjugate_of s (mast q) A.N fun _ h =>
    (A.plain.same ..).mp (Subsingleton.elim ..) (A.plain.mem_F.mpr
      (by rw [A.plain_M]; exact h))
  let g : Reel q := ⟨_,Deck.wind_det (inv_mem d) q⟩
  refine ⟨g⁻¹, fun x hx => ?_⟩
  rw [e hx,slide_apply,whirl_w,inv_inv,
    Deck.agree (inv_mem d) (helm_deck g A.tame)
      (A.wind_res (inv_mem d) (helm_deck g A.tame) (by rw [wind_helm, KA.single_self]))
      (A.level hx)]
  rfl

namespace Point

variable {A}

lemma on_like {x : A.Point} {s u : Sail q}
    (e : Like A.F s.w u.w) : x.On s ↔ x.On u := by
  rw [x.on_panel,x.on_panel,(A.same ..).mpr e]


lemma all_beams {x : A.Point} (P : AV X → Prop)
    (closed : ∀ ⦃w w'⦄, Like A.F w w' → P w' → P w)
    (hor : ∀ r, A.land r = x → P r.w)
    (vert : ∀ g, x.On (whirl g) → P (whirl g).w)
    {w} (h : w ∈ beams q x.R) :
    P w := by
  rcases x.beam_cases h with ⟨r,e,rfl⟩|⟨s,i,rfl⟩
  · exact hor r e
  obtain ⟨g,l⟩ := A.whirling s
  exact closed l (vert g ((on_like l).mp i))

variable {x y : A.Point}

lemma exists_whirl (x : A.Point) : ∃ g, x.On (whirl g) := by
  obtain ⟨s,i⟩ := x.exists_on
  obtain ⟨g,l⟩ := A.whirling s
  exact ⟨g,(on_like l).mp i⟩

lemma on_rotate {g : Reel q} (s : Sends (helm g) x.R y.R)
    {h} (i : x.On (whirl h)) :
    y.On (whirl (g*h)) := by
  have k := (Deck.inverse (helm_mem g) s).pull_sail
    (inv_mem (helm_harbor g)) i
  simpa only [inv_inv,push_whirl] using k

lemma rotate (x : A.Point) :
    ∃ (g : Reel q) (y : A.Point), Sends (helm g) y.R x.R ∧ y.On (mast q) := by
  obtain ⟨g,i⟩ := x.exists_whirl
  obtain ⟨y,s⟩ := Deck.sends_some (helm_mem g⁻¹) x
  exact ⟨g,y,by simpa using Deck.inverse (helm_mem g⁻¹) s,
    by simpa only [inv_mul_cancel, whirl_one] using on_rotate s i⟩

end Point
end Page

lemma Reel.induct (P : Reel q → Prop) (u : ∀ a, P (Reel.upper a))
    (l : ∀ a, P (Reel.lower a))
    (mul : ∀ ⦃g h⦄, P g → P h → P (g*h)) (g) : P g := by
  obtain ⟨a,b,c,d,e⟩ := factor_SL _ (Reel.det g)
  rw [show g = Reel.lower a * (Reel.upper b * Reel.lower c * Reel.upper d)
    from Subtype.ext e]
  exact mul (l _) (mul (mul (u _) (l _)) (u _))

end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Teeth -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

lemma cycl_small {n} {ζ : ℂ} (h : ζ^(q.val ^ n) = 1) : v q (1 - ζ) < 1 := by
  by_cases z : n = 0
  · simp [z] at h
    simp [h]
  let e := arch (zeta (q.val ^ n))
  obtain ⟨i,_,rfl⟩ := (zeta_primitive _).eq_pow_of_pow_eq_one h
  have k := (mem_core (v_nonarch q)).mpr
    (uniformizer_cycl q z (zeta_primitive _)).2.2.1
  rw [← mem_core (v_nonarch q), show arch _ = e from rfl]
  nth_rw 1 [← one_pow (M := ℂ) i]
  exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (Weave.pow (Weave.co ℂ) i) (Weave.pow (DFunLike.coe arch (zeta (q.val ^ n))) i); let _d1 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co ℂ)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe arch (zeta (q.val ^ n)))); let _d2 := Weave.s_pow _d1 i.pred; let _d3 := Weave.minus (DFunLike.coe arch (zeta (q.val ^ n))) (Weave.co ℂ); have _d4 := Weave.memBackward _d3 (core (v q)) k; have _d5 := Local.prime (local_disk (v_nonarch q)); have _d6 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co ℂ)) (Weave.s_one ℂ) (disk (v q)) (Weave.s_one ℂ) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co ℂ)) (Weave.s_one ℂ) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co ℂ)) (Weave.s_one ℂ) atom_one)) (Weave.backward (Weave.s_one ℂ) (disk (v q)) _d5.1.1); (fun h_1 ↦ h (Weave.memForward _d0 (core (v q)) h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one ℂ) (core (v q)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus (Weave.co ℂ) (DFunLike.coe arch (zeta (q.val ^ n))))) _d2 (core (v q)) (Weave.diffPow (Weave.co ℂ) (DFunLike.coe arch (zeta (q.val ^ n))) i) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus (Weave.co ℂ) (DFunLike.coe arch (zeta (q.val ^ n))))) (Weave.s_one ℂ) (core (v q)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus (Weave.co ℂ) (DFunLike.coe arch (zeta (q.val ^ n))))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus (Weave.co ℂ) (DFunLike.coe arch (zeta (q.val ^ n))))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.chordSame (Weave.co ℂ) (DFunLike.coe arch (zeta (q.val ^ n))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus (Weave.co ℂ) (DFunLike.coe arch (zeta (q.val ^ n))))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.chord0 (Weave.co ℂ) (DFunLike.coe arch (zeta (q.val ^ n)))) (Weave.chordFlip (DFunLike.coe arch (zeta (q.val ^ n))) (Weave.co ℂ) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.chord0 (DFunLike.coe arch (zeta (q.val ^ n))) (Weave.co ℂ)))))) _d4) (Weave.m_diag _d2 (core (v q)) _d1 (Weave.powerDiag _d1 i.pred) (Weave.m_pre _d1 (core (v q)) (core (v q)) (disk (v q)) (Weave.m_join _d1 (Weave.s_one ℂ) (disk (v q)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co ℂ)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe arch (zeta (q.val ^ n)))) (Weave.ident _d1) _d6 (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe arch (zeta (q.val ^ n)))) (Weave.s_one ℂ) (disk (v q)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co ℂ)) (Weave.triangleZ _d3 (Weave.co ℂ) (DFunLike.coe arch (zeta (q.val ^ n))) (Weave.minus_eq (DFunLike.coe arch (zeta (q.val ^ n))) (Weave.co ℂ))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_one ℂ) (disk (v q)) (core (v q)) _d4 (Weave.backward (core (v q)) (disk (v q)) _d5.2.2)) _d6)) _d5.2.1))))

lemma frost_uniform {n} (nz : n ≠ 0) {ζ : ℂ} (h : IsPrimitiveRoot ζ (q.val ^ n)) :
    Uniformizer q (frostK q n) (ζ-1) := by
  suffices frostK q n = snow q ⊔ Subfield.closure {ζ} from
    this ▸ uniformizer_cycl q nz h
  apply le_antisymm
  · have roots := HasRoots.of_primitive h
      (Subfield.closure_le.mp
        (show Subfield.closure {ζ} ≤ snow q ⊔ _ from le_sup_right)
        (Set.mem_singleton _))
    exact sup_le le_sup_left (Subfield.closure_le.mpr
      (Set.singleton_subset_iff.mpr (roots _ (zeta_primitive _).pow_eq_one)))
  exact sup_le (snow_frostK ..) (Subfield.closure_le.mpr
    (Set.singleton_subset_iff.mpr (frost_roots _ _ _ h.pow_eq_one)))

lemma char_root {n} [NeZero n] (y : ZMod n) : ZMod.stdAddChar y ^ n = 1 := by
  simp [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul]

lemma char_primitive {n} [NeZero n] {y : ZMod n} (h : IsUnit y) :
    IsPrimitiveRoot (ZMod.stdAddChar y) n :=
  ⟨char_root y,fun _ e => (ZMod.natCast_eq_zero_iff ..).mp
    (h.mul_right_cancel (by
      rw [zero_mul,← nsmul_eq_mul]
      apply ZMod.injective_stdAddChar
      rw [AddChar.map_zero_eq_one,AddChar.map_nsmul_eq_pow,e]))⟩

namespace Page

variable (A : Page q)


def peg (T : Vec q) := tooth (plinth q) q A.n T

variable [FiberAPI]

lemma peg_mem (T) : A.peg T ∈ A.F :=
  let d := mul_dvd_mul A.step (dvd_refl (q.val ^ A.n))
  A.mem_F.mpr (fiber_mono d le_rfl <|
    Passive.tooth_mem (pedestal q) (tame_plinth q) A.n (A.roots.of_dvd d) T)

lemma peg_zero : A.peg 0 = 0 :=
  Passive.tooth_zero (pedestal q) (tame_plinth q) _

lemma peg_act {a : CX} {k} (e : a.ga = ig k)
    (h : k ∈ (Level.full (plinth q)).ka) (T) :
    a • A.peg T = A.peg (act (k q) T) :=
  FiberAPI.tooth_action (pedestal q) (tame_plinth q) _ _ e h

lemma peg_deck {a} (d : a ∈ deck (plinth q)) (T) :
    a • A.peg T = A.peg (act (wind a q) T) :=
  A.peg_act (Deck.ig_wind d).symm (Deck.level d) T

lemma peg_spin (g : Reel q) (T) :
    helm g • A.peg T = A.peg (act g.1 T) := by
  rw [A.peg_deck (helm_mem g),wind_helm,KA.single_self]

lemma peg_diff_w (g : Reel q) (S T) :
    (whirl g).w (A.peg S - A.peg T) =
      v q (dew q A.n (act g.1⁻¹ (S - T))) := by
  have e := FiberAPI.tooth_gauss (pedestal q) (reduces q)
    (tame_plinth q) A.n S T (a := helm g⁻¹)
    ((Deck.ig_wind (helm_mem g⁻¹)).symm)
  rw [wind_helm,KA.single_self] at e
  rw [whirl_w,glow_eq]
  exact e

lemma peg_w (g : Reel q) (T) :
    (whirl g).w (A.peg T) =
      v q (dew q A.n (act g.1⁻¹ T)) := by
  simpa only [peg_zero,sub_zero] using A.peg_diff_w g T 0

lemma peg_small (g : Reel q) (T) :
    (whirl g).w (A.peg T) < 1 ↔ T ∈ line A.n g.1 := by
  rw [peg_w,dew_eq,mem_line]
  split
  next h => exact iff_of_true (cycl_small (char_root _)) h
  next h => simp [h]

lemma peg_one {g : Reel q} {T} (n : T ∉ line A.n g.1) :
    (whirl g).w (A.peg T) = 1 := by
  rw [peg_w,dew_eq,ite_eq_right (mem_line.not.mp n),map_one]

lemma peg_le (g : Reel q) (T) : (whirl g).w (A.peg T) ≤ 1 := by
  classical
  exact if h : T ∈ line A.n g.1 then ((A.peg_small g T).mpr h).le else (A.peg_one h).le
lemma peg_null (T) :
    A.peg T = 0 ↔ dew q A.n T = 0 := by
  rw [← (whirl (1 : Reel q)).w.eq_zero,peg_w,(v q).eq_zero]
  simp

lemma peg_place {T} (ne : A.peg T ≠ 0) (r : Seat q)
    (c : ¬ Cusp r.w) : r.w (A.peg T) = 1 := by
  have d := (A.peg_null _).not.mp ne
  rw [← sub_zero (A.peg T),← peg_zero A]
  exact Passive.tooth_unit (pedestal q) (tame_plinth q) A.n T 0
    (by rwa [sub_zero]) r.place c

lemma peg_diff_place (S T) (r : Seat q)
    (c : ¬ Cusp r.w) : r.w (A.peg S - A.peg T) = r.w (A.peg (S-T)) := by
  by_cases e : A.peg (S-T) = 0
  · have z : A.peg S - A.peg T = 0 := by
      rw [← (whirl (1 : Reel q)).w.eq_zero,peg_diff_w,← peg_w,e,map_zero]
    rw [e,z]
  rw [A.peg_place e r c]
  exact Passive.tooth_unit (pedestal q) (tame_plinth q) _ _ _
    ((A.peg_null _).not.mp e) r.place c

namespace Point

variable {A} {x : A.Point}

lemma Clear.peg (c : x.Clear) (T) : A.peg T ∈ x.R := by
  by_cases e : A.peg T = 0
  · rw [e]; exact zero_mem _
  exact x.cuts.mem.mpr ⟨A.peg_mem _, fun _ =>
    all_beams (fun w => w (A.peg T) ≤ 1) (fun _ _ l => by rw [l (A.peg_mem _)]; exact id)
      (fun r t => (A.peg_place e _ (c r t)).le) (fun g _ => A.peg_le g T)⟩

lemma measure {f b} (mf : f ∈ A.F) (mb : b ∈ A.F)
    (hor : ∀ r, A.land r = x → r.w f ≤ r.w b)
    (vert : ∀ g, x.On (whirl g) → (whirl g).w f ≤ (whirl g).w b) :
    f ∈ x.R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) := by
  by_cases z : b = 0
  · have h := hor _ x.lands
    have : f = 0 := x.seat.w.eq_zero.mp (by rw [z,map_zero] at h; open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h_1 ↦ h_1 (Tropic.Step.sign_zero Mist.kit (x.seat.w f) (Mist.Abs.basic x.seat.w f).left h)))
    exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)); (fun h_1 ↦ h (Weave.memForward f _d0 h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (Weave.s_one X) _d0 (Weave.s_zero X) (Weave.memBackward f (Weave.s_zero X) ((Weave.van_iff f).mpr this)) (Weave.m_zero (Weave.s_one X) _d0)))
  refine x.scale mb z mf hor fun s i => ?_
  obtain ⟨g,l⟩ := A.whirling s
  rw [l mf,l mb]
  exact vert g ((on_like l).mp i)

lemma compare {f b} (mf : f ∈ A.F) (mb : b ∈ A.F)
    (hor : ∀ r, A.land r = x → r.w f = r.w b)
    (vert : ∀ g, x.On (whirl g) → (whirl g).w f = (whirl g).w b) :
    x.R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) = x.R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) := by
  have h := measure mf mb (fun r i => (hor r i).le) (fun g i => (vert g i).le)
  have k := measure mb mf (fun r i => (hor r i).ge) (fun g i => (vert g i).ge)
  exact (let _d0 := Weave.s_mul x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)); let _d1 := Weave.s_mul x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)); have _d2 := Weave.ident _d0; have _d3 := Weave.ident _d1; Weave.eqSpan _d0 _d1 (Weave.forward _d0 _d1 (Weave.m_prod' _d0 (Weave.s_one X) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) x.1 _d1 _d2 (Weave.memBackward f _d1 h) (Weave.m_swap _d1 x.1 _d1 (Weave.m_prod _d1 x.1 _d1 x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) x.1 _d3 (Local.prime (ring x)).1.2 (Weave.m_swap x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) _d1 _d3))))) (Weave.forward _d1 _d0 (Weave.m_prod' _d1 (Weave.s_one X) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) x.1 _d0 _d3 (Weave.memBackward b _d0 k) (Weave.m_swap _d0 x.1 _d0 (Weave.m_prod _d0 x.1 _d0 x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) x.1 _d2 (Local.prime (ring x)).1.2 (Weave.m_swap x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) _d0 _d2))))))

lemma Clear.peg_sub (c : x.Clear) (S T) :
    x.R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg (S-T))) = x.R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg S - A.peg T)) :=
  compare (A.peg_mem _) (sub_mem (A.peg_mem _) (A.peg_mem _))
    (fun r e => (A.peg_diff_place S T r (c r e)).symm)
    (by intros; rw [peg_diff_w,peg_w])

lemma Clear.vanish (c : x.Clear) (T) :
    A.peg T ∈ x.m ↔ ∃ g : Reel q, x.On (whirl g) ∧ T ∈ line A.n g.1 := by
  refine ⟨fun m => ?_,fun ⟨g,i,h⟩ =>
    x.small_mem i (c.peg T) ((A.peg_small g T).mpr h)⟩
  obtain ⟨_,hw,h⟩ := x.small m
  rcases x.beam_cases hw with ⟨r,e,rfl⟩|⟨s,i,rfl⟩
  · have z : A.peg T = 0 := by
      by_contra n
      exact h.ne (A.peg_place n r (c r e))
    obtain ⟨g,i⟩ := x.exists_whirl
    exact ⟨g,i,(A.peg_small ..).mp (by rw [z,map_zero]; exact one_pos)⟩
  obtain ⟨g,l⟩ := A.whirling s
  exact ⟨g,(on_like l).mp i,(A.peg_small ..).mp (by rwa [← l (A.peg_mem T)])⟩

lemma Clear.on_line (c : x.Clear) {g : Reel q} (i : x.On (whirl g))
    {T} (h : T ∈ line A.n g.1) : A.peg T ∈ x.m :=
  (c.vanish T).mpr ⟨g,i,h⟩



structure Knot (x : A.Point) : Prop where
  pos : A.n ≠ 0
  clear : x.Clear
  all (T) : A.peg T ∈ x.m


structure Slim (x : A.Point) : Prop where
  clear : x.Clear
  straight (T) : A.peg T ∈ x.m → T ∈ line A.n 1

lemma Clear.slim (c : x.Clear) (p : A.n ≠ 0) (k : ¬ x.Knot) (i : x.On (mast q)) :
    x.Slim := by
  rw [← whirl_one] at i
  refine ⟨c,(line_or_all {T | A.peg T ∈ x.m} ?_ (fun _ h => c.on_line i h) ?_
    (n := A.n)).resolve_right (fun h => k ⟨p,c,h⟩)⟩
  · simp only [Set.mem_ofPred_eq]
    intro S T s t
    focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ have _d0 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg (S - T))) (Weave.s_one X); let _d1 := Weave.minus (A.peg S) (A.peg T); let _d2 := Weave.s_mul x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)); let _d3 := Weave.s_mul x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg (S - T))); have _d4 := Local.prime (ring x); (fun h_1 ↦ h (Weave.memForward (A.peg (S - T)) x.2 h_1)) (_d0 x.2 _d2 (_d0 _d2 _d3 (Weave.m_swap (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg (S - T))) _d3 (Weave.m_pre (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg (S - T))) _d3 x.1 (Weave.backward (Weave.s_one X) x.1 _d4.1.1) (Weave.ident _d3))) (Weave.backward _d3 _d2 (Weave.eqL _d3 _d2 (peg_sub c S T)))) (Weave.m_prod' _d2 (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) x.1 x.2 (Weave.ident _d2) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg S)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg T)) (Weave.triangleX _d1 (A.peg T) (A.peg S) (Weave.minus_eq (A.peg S) (A.peg T))) (Weave.memBackward (A.peg S) x.2 s) (Weave.memBackward (A.peg T) x.2 t)) _d4.2.1))))
  · intro T m
    obtain ⟨g,j,h⟩ := (c.vanish T).mp m
    exact ⟨_,h,fun _ t => c.on_line j t⟩

lemma Slim.on {g : Reel q} (h : x.Slim) (i : x.On (whirl g)) :
    line A.n g.1 = line A.n 1 :=
  line_eq_iff.mpr (h.straight _ (h.clear.on_line i col_in_line))

lemma Knot.seen (k : x.Knot) (g : Kq q) :
    ∃ h : Reel q, x.On (whirl h) ∧ line A.n h.1 = line A.n g :=
  let ⟨_,i,e⟩ := (k.clear.vanish _).mp (k.all (act g e₁))
  ⟨_,i,(line_eq_iff.mpr e).symm⟩

end Point
end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Knots -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

open Auto.GL2

lemma upper_helm (z : ℤ_[q]) :
    (helm (Reel.upper z)).ga = hereG q (upper z) := by
  rw [helm_ga, ← hereG_kin]
  exact congrArg _ (kin_upper ..)

variable [FiberAPI]

lemma upper_small (z : ℤ_[q]) {f} (h : glow q f ≤ 1) :
    glow q (helm (Reel.upper z) • f - f) < 1 := by
  rw [glow_eq] at *
  exact residue_upper (reduces q) (upper_helm z) rfl h

lemma upper_same (z : ℤ_[q]) (f) :
    glow q (helm (Reel.upper z) • f) = glow q f := by
  rw [glow_eq]
  exact gauss_upper (reduces q).nonarch (upper_helm z) rfl f

namespace Page.Point

variable {A : Page q} {x : A.Point}


lemma Clear.post (c : x.Clear) {h : Reel q} (i : x.On (whirl h))
    {a : Reel q} (z : ℤ_[q])
    (e : Kq.res q A.n a.1 = Kq.res q A.n (h.1 * upper z * h.1⁻¹)) :
    Sends (helm a) x.R x.R := by
  refine c.by_power (helm_harbor a) (A.staysF _ (helm_mem a)) le_rfl i
    one_ne_zero (k := 1) ?_
  intro f hf
  have le := x.cuts.bound i hf
  rw [whirl_w] at le ⊢
  rw [pow_one,pow_one,smul_sub,
    A.helm_agree (h := h * Reel.upper z * h⁻¹) e (x.le hf),
    mul_assoc,map_mul,map_mul,mul_smul,map_inv,inv_smul_smul,mul_smul]
  exact upper_small z (by rwa [map_inv] at le)

lemma Knot.post (k : x.Knot) (g : Reel q) (t : ℤ_[q]) :
    Sends (helm (g * Reel.upper t * g⁻¹)) x.R x.R := by
  obtain ⟨h,i,j⟩ := k.seen g.1
  obtain ⟨z,e⟩ := exists_upper_conj (Reel.det (g⁻¹*h)) (line_eq.mp j) t
  refine k.clear.post i z ?_
  change Kq.res q A.n (g.1 * upper t * g.1⁻¹) = _
  change Kq.res q A.n (upper t * (g.1⁻¹ * h.1)) =
    Kq.res q A.n (g.1⁻¹ * h.1 * upper z) at e
  rw [← mul_right_inj (a := Kq.res q A.n g.1⁻¹),
    ← mul_left_inj (a := Kq.res q A.n h.1)]
  simpa only [← map_mul, mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using e

lemma Knot.spin (k : x.Knot) (g : Reel q) :
    Sends (helm g) x.R x.R := by
  induction g using Reel.induct with
  | u a => simpa using k.post 1 a
  | l a =>
    have e : Reel.lower a = Reel.turn * Reel.upper (-a) * Reel.turn⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]
      exact Subtype.ext (by change lower a * turn = turn * upper (-a); rw [turn_mul_upper,neg_neg])
    rw [e]; exact k.post ..
  | mul b c => rw [map_mul]; exact b.mul c

lemma Knot.on (k : x.Knot) (s : Sail q) : x.On s := by
  obtain ⟨g,l⟩ := A.whirling s
  apply (on_like l).mpr
  obtain ⟨h,i⟩ := x.exists_whirl
  simpa only [inv_mul_cancel_right] using on_rotate (k.spin (g*h⁻¹)) i

lemma Knot.fixed {y : A.Point} (k : x.Knot)
    {g : Reel q} (s : Sends (helm g) x.R y.R) : y = x :=
  (Deck.inverse (helm_mem g) s).unique (Deck.inverse (helm_mem g) (k.spin g))

omit [FiberAPI] in
lemma e₂_out (p : A.n ≠ 0) : e₂ ∉ line A.n (1 : Kq q) := by
  have : Fact (1 < q.val ^ A.n) := ⟨one_lt_pow₀ q.2.one_lt p⟩
  simp [line_one,e₂]

variable {E : Page q} {y : E.Point}

lemma Clear.le (h : A ≤ E) (le : x.R ≤ y.R) : x.Clear ↔ y.Clear :=
  Clear.motion (a := 1) (fun _ m => by rw [one_smul]; exact le m)
    (one_mem _) (fun _ m => by rw [one_smul]; exact Page.mono h m)


lemma Knot.up_std (k : x.Knot) (h : A ≤ E) (le : x.m ≤ y.m)
    (c : y.Clear) (i : y.On (mast q)) : y.Knot := by
  have p := mono_n h
  by_contra n
  have slim := c.slim (by have := k.pos; omega) n i
  have m := le (k.all e₂)
  have nz : A.peg e₂ ≠ 0 := by grind [A.peg_one (g := 1) (e₂_out k.pos)]
  have b := y.le (y.ring.pocket.le m)
  obtain ⟨_,hw,l⟩ := y.small m
  have one := all_beams (fun w => w (A.peg e₂) = 1)
    (fun _ _ e => by rw [e b]; exact id)
    (fun r t => A.peg_place nz r (c r t))
    (fun g j => A.peg_one (by
      have u := (mem_flag ..).mpr (line_eq_one.mp (slim.on j))
      rw [line_eq_one.mpr ((mem_flag ..).mp (flag_anti q p u))]
      exact e₂_out k.pos))
    hw
  exact l.ne one

lemma Knot.up {r} (k : (A.land r).Knot) (h : A ≤ E) :
    (E.land r).Knot := by
  have c := (Clear.le h (mono_land h r)).mp k.clear
  obtain ⟨g,y,s,i⟩ := (E.land r).rotate
  have d := helm_mem g
  have u := Deck.inverse d s
  have b := (Clear.motion s (helm_harbor g) (E.staysF _ d)).mpr c
  have l : (A.land r).m ≤ y.m := by
    intro f hf
    simpa using u.m (inv_mem (helm_harbor g))
      (mono_m h r ((k.spin g).m (helm_harbor g) hf))
  have z := k.up_std h l b i
  rwa [z.fixed s]

lemma Clear.knot_of_all (c : x.Clear) (p : A.n ≠ 0)
    (on : ∀ s, x.On s) : x.Knot := by
  by_contra n
  have h := c.slim p n (on _)
  have j := h.on (on (whirl Reel.turn))
  have t : act Reel.turn.1 e₁ ∈ line A.n (1 : Kq q) := line_eq_iff.mp j
  exact e₂_out p (by simpa [Reel.turn,act_e₁,e₂] using t)

lemma Knot.back {r} (k : (E.land r).Knot) (h : A ≤ E) (p : A.n ≠ 0) :
    (A.land r).Knot :=
  ((Clear.le h (mono_land h r)).mpr k.clear).knot_of_all p fun _ =>
    ⟨Sail.cut _,(mono_land h r).trans (k.on _).2⟩

end Page.Point

namespace Seat


def OverKnot (r : Seat q) : Prop := ∃ A : Page q, (A.land r).Knot

variable {r : Seat q}

lemma OverKnot.knot (k : r.OverKnot) {A : Page q} (p : A.n ≠ 0) :
    (A.land r).Knot :=
  let ⟨B,k⟩ := k
  let ⟨_,h,u⟩ := exists_ge_ge A B
  (k.up u).back h p

lemma OverKnot.all (k : r.OverKnot) (A : Page q) :
    (A.land r).Clear ∧ ∀ s, (A.land r).On s :=
  let ⟨B,k⟩ := k
  let ⟨_,h,u⟩ := exists_ge_ge A B
  have le := Page.mono_land h r
  have t := k.up u
  ⟨(Page.Point.Clear.le h le).mpr t.clear,fun _ => ⟨Sail.cut _,le.trans (t.on _).2⟩⟩

end Seat
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Frob -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

namespace Page

variable {A E : Page q} {a : CX}

lemma diag_res (A : Page q) {σ : Gal(ℂ/ℚ)} (h : ∀ c ∈ A.K, σ c = c) :
    UnitHat.res A.M (cyclC σ) = 1 := by
  rw [FieldChart.cyclC_res, FieldChart.cyc_fixed A.roots h]

lemma diag_mem (A : Page q) {σ : Gal(ℂ/ℚ)} (h : ∀ c ∈ A.K, σ c = c) :
    (Duo.diag cyclC σ).ga ∈ (Level.full A.M).ga := by
  rw [Duo.diag_ga,Level.ig_mem_ga,Level.mem_full,KA.res_diagA,A.diag_res h,map_one]

variable [FiberAPI]

lemma fixed (A : Page q) {x} :
    x ∈ A.F ↔ ∀ a : CX, a.ga ∈ (Level.full A.M).ga →
      (∀ c ∈ A.K, a.base c = c) → a • x = x :=
  ⟨fun hx _ => fiber_fixed (A.mem_F.mp hx),
   fun h => A.mem_F.mpr ⟨full_iff.mpr (fun b m e => h b m (by rw [e]; intros; rfl)),
     based_iff.mpr fun _ k => h _ (A.diag_mem k) k⟩⟩

lemma sends_page (h : ∀ g ∈ (Level.full E.M).ga,
      a.ga⁻¹ * g * a.ga ∈ (Level.full A.M).ga)
    (k : ∀ c ∈ A.K, a.base c ∈ E.K) :
    Sends a A.F E.F := by
  intro x hx
  refine E.fixed.mpr fun b d f => ?_
  rw [← inv_smul_eq_iff, ← mul_smul,← mul_smul]
  refine A.fixed.mp hx _ (h _ d) (fun c hc => ?_)
  change a.base.symm (b.base (a.base c)) = c
  rw [f _ (k _ hc),AlgEquiv.symm_apply_apply]

end Page


def gust (a : CV) (τ : GLoc q) (e : a.base = North.loc q τ) : CX :=
  ⟨a.ga,rise q τ,by rw [a.eqn,e,← resC_rise]; rfl⟩

lemma gust_cv (a : CV) (τ : GLoc q) (e) :
    cxCV (gust a τ e) = a :=
  Duo.ext rfl ((resC_rise q τ).trans e.symm)

lemma gust_mem (a : CV) (τ : GLoc q) (e) :
    gust a τ e ∈ harbor q := mem_harbor.mpr ⟨τ,rfl⟩


def dawn (q : Primes) : CX := gust (Glacier.skid q) (Glacier.glide q) rfl

lemma dawn_mem (q) : dawn q ∈ harbor q := gust_mem ..

lemma dawn_ga (q) :
    (dawn q).ga = hereG q (GL2.diagA (uniformizer q)⁻¹) := by
  rw [map_inv,map_inv]; rfl

namespace Dawn

lemma cst (q : Primes) (c) (h : v q c ≤ 1) :
    v q ((dawn q).base c - c ^ q.val) < 1 := by
  have k : v q ((dawn q).base c) ≤ 1 := (v_rise ..).trans_le h
  rw [← rem_eq_iff _ k (by rw [map_pow]; exact pow_le_one₀ ((v q).nonneg _) h)]
  change rem q (rise q _ _) = _
  rw [rem_pow, rem_rise,(air_eq_drift q).mpr (Glacier.glide_froben q),drift_apply]

variable [FiberAPI]

lemma glow_same (q) (x) : glow q (dawn q • x) = glow q x := by
  rw [glow_eq]
  exact gauss_froben (reduces q).nonarch (dawn_ga q) (v_rise _ _) _

lemma power {x} (h : glow q x ≤ 1) :
    glow q (dawn q • x - x ^ q.val) < 1 := by
  rw [glow_eq] at *
  exact residue_froben (reduces q) (dawn_ga q) (v_rise _ _) (cst q) h

lemma iter {x} (h : glow q x ≤ 1) (n : ℕ) :
    glow q (dawn q ^ n • x - x ^ (q.val ^ n)) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_smul,pow_succ,pow_mul]
    have a := power (show glow q (x ^ (q.val ^ n)) ≤ 1 by rw [map_pow]; exact pow_le_one₀ ((glow q).nonneg _) h)
    have b := glow_same q (dawn q ^ n • x - x ^ (q.val ^ n))
    rw [smul_sub] at b
    rw [← sub_add_sub_cancel _ (dawn q • (x ^ (q.val ^ n)))]
    exact (glow_na q _ _).trans_lt (max_lt (b.trans_lt ih) a)

end Dawn
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Shades -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

open Auto.GL2

namespace Page

variable (A : Page q)


def swing : CX :=
  helm (Reel.turn (q := q))⁻¹ * (dawn q ^ A.n)⁻¹

lemma swing_ga : A.swing.ga = Wq q A.n := by
  have p : (dawn q ^ A.n).ga = (dawn q).ga ^ A.n := map_pow (Duo.gaHom cyclC) _ _
  rw [swing,Duo.mul_ga,helm_ga,← hereG_kin,Subgroup.coe_inv,map_inv (kin q),
    Duo.inv_ga,p,dawn_ga,← map_pow (hereG q),← map_inv (hereG q),
    ← map_mul]
  unfold Reel.turn Wq Hecke.w
  simp

lemma swing_sq : (A.swing*A.swing).ga ∈ Subgroup.center GA := by
  rw [Duo.mul_ga,A.swing_ga]
  exact Wq_sq_center ..

lemma swing_mem : A.swing ∈ harbor q :=
  mul_mem (helm_harbor _) (inv_mem (pow_mem (dawn_mem _) _))

lemma swing_level {g} (h : g ∈ (Level.full (plinth q)).ga)
    (k : evG q g ∈ (flag q A.n).map (kin q)) :
    A.swing.ga⁻¹ * g * A.swing.ga ∈ (Level.full (plinth q)).ga := by
  rw [A.swing_ga,Level.mem_ga_iff]
  intro l
  rw [map_mul,map_mul,map_inv,Wq]
  by_cases e : l = q
  · subst l
    obtain ⟨_,m,t⟩ := k
    obtain ⟨_,_,u⟩ := Hecke.conjugate_w_exists _ _ _ m
    rw [Level.full_of_not_dvd (tame_plinth q), evG_hereG,
      ← t, mul_assoc, u, inv_mul_cancel_left]
    exact ⟨_,trivial,rfl⟩
  simpa [e] using (Level.mem_ga_iff ..).mp h l

def base (q) := first q 0

lemma baseK : (base q).K = snow q := frost_zero _

lemma baseM : (base q).M = plinth q := by simp [base,first,M]

lemma base_level : Level.full (base q).M = Level.full (plinth q) := by rw [baseM]

lemma base_le : base q ≤ A := A.first_le (Nat.zero_le _)

lemma base_keep {a : CX} (h : a ∈ harbor q) (c) (m : c ∈ (base q).K) :
    a.base c ∈ (base q).K := by
  rw [baseK] at *
  obtain ⟨_,e⟩ := mem_harbor.mp h
  rw [← e]
  exact rise_mem_snow _ _ m

variable [FiberAPI]

lemma swing_page : Sends A.swing (base q).F A.F := by
  refine sends_page ?_ (fun c h =>
    Terrace.mono A.base_le.2 (base_keep A.swing_mem c h))
  intro g h
  rw [base_level]
  exact A.swing_level
    (Level.ga_mono (Level.full_anti (NeZero.ne _) A.plinth_dvd) h)
    (Subgroup.map_mono (A.slot.symm ▸ ball_le_flag q A.n)
      ((Level.mem_ga_iff ..).mp h q))

lemma doubled : Sends (A.swing*A.swing) (base q).F (base q).F := by
  refine sends_page (fun g h => ?_) (base_keep (mul_mem A.swing_mem A.swing_mem))
  rwa [mul_assoc,Subgroup.mem_center_iff.mp A.swing_sq g,inv_mul_cancel_left]

lemma quiet_base {x} (h : x ∈ (base q).F) : Quiet (deck (plinth q)) x :=
  Deck.quiet.mpr (by rw [← baseM]; exact (base q).level h)


def yin (f : X) : X := (dawn q ^ A.n)⁻¹ • f


def yang (f : X) : X := A.swing • f


def shade (f : X) : X := (A.swing*A.swing) • f

omit [FiberAPI] in
lemma yin_turn (f) : A.yin f = helm (Reel.turn (q := q)) • A.yang f := by
  rw [yang,swing,mul_smul,map_inv,smul_inv_smul]; rfl

end Page

namespace Needle

variable [FiberAPI] {t f : X} (p : Needle q t f)
include p

variable (A : Page q)

lemma yin_shine : Shine q (A.yin f) :=
  p.shine.smul (inv_mem (pow_mem (dawn_mem _) _))

lemma yang_mem {x : A.Point} (c : x.Clear) : A.yang f ∈ x.R :=
  c.chart A.swing_mem A.swing_page p.param (p.affine _)

lemma yin_mem {x : A.Point} (c : x.Clear) : A.yin f ∈ x.R := by
  rw [A.yin_turn,Page.yang,← mul_smul]
  exact c.chart (mul_mem (helm_harbor _) A.swing_mem)
    ((show Sends _ A.F A.F from A.staysF _ (helm_mem _)).mul A.swing_page)
    p.param (p.affine _)

lemma shade_mem {x : A.Point} (c : x.Clear) : A.shade f ∈ x.R :=
  c.chart (mul_mem A.swing_mem A.swing_mem)
    (fun _ h => Page.mono A.base_le (A.doubled h))
    p.param (p.affine _)

lemma shade_quiet : Quiet (deck (plinth q)) (A.shade f) :=
  Page.quiet_base (A.doubled (p.field _))

lemma yang_dawn :
    A.yang f = dawn q ^ A.n • A.shade f := by
  rw [← inv_smul_eq_iff]
  change A.yin (A.yang f) = _
  rw [A.yin_turn,Page.yang,Page.yang,← mul_smul A.swing]
  exact p.shade_quiet A (helm_mem _)

lemma yang_flag {g : Reel q} (h : g.1 ∈ flag q A.n) :
    helm g • A.yang f = A.yang f := by
  rw [Page.yang, ← inv_smul_eq_iff, ← mul_smul, ← mul_smul]
  refine p.quiet (mem_deck.mpr
    ⟨A.swing_level (mem_deck.mp (helm_mem g)).1 ?_, by simp [helm_base]⟩)
  rw [helm_ga,← hereG_kin,evG_hereG]
  exact ⟨_,h,rfl⟩

lemma yang_power {g : Reel q} (e : line A.n g.1 = line A.n 1) :
    (whirl g).w (A.yang f - (A.shade f) ^ (q.val ^ A.n)) < 1 := by
  have h := (mem_flag ..).mpr (line_eq_one.mp e)
  have s := p.shine.smul (mul_mem A.swing_mem A.swing_mem)
  rw [whirl_w,smul_sub,p.yang_flag A (inv_mem h),smul_pow',
    p.shade_quiet A (helm_mem _),p.yang_dawn]
  exact Dawn.iter (s (mast q)).le _

lemma yin_mast :
    glow q (f - (A.yin f) ^ (q.val ^ A.n)) < 1 := by
  have h := (p.yin_shine A (mast q)).le
  have k := Dawn.iter h A.n
  rwa [Page.yin,smul_inv_smul] at k


lemma turned (g : Reel q) (h : IsUnit g.1.c) :
    ∃ z : ℤ_[q], helm g • A.yang f = helm (Reel.upper z) • A.yin f := by
  obtain ⟨z,e⟩ := exists_upper_turn _ h
  refine ⟨z,?_⟩
  rw [A.yin_turn,← mul_smul,← map_mul,← inv_smul_eq_iff,
    ← mul_smul,← map_inv,← map_mul]
  exact p.yang_flag A ((mem_flag ..).mpr (by
    change residue q A.n ((upper z * turn)⁻¹ * g.1).c = 0
    rw [e,map_zero]))

lemma yang_under (g : Reel q) (h : IsUnit g.1.c) :
    glow q (f - (helm g • A.yang f) ^ (q.val ^ A.n)) < 1 := by
  obtain ⟨z,e⟩ := p.turned A g h
  rw [e,← smul_pow']
  
  have k := p.yin_mast A
  rwa [← upper_same z,smul_sub,p.quiet (helm_mem _)] at k

lemma yin_power {g : Reel q} (h : IsUnit g.1.a) :
    (whirl g).w (f - (A.yin f) ^ (q.val ^ A.n)) < 1 := by
  rw [whirl_w,smul_sub,p.quiet (helm_mem _),smul_pow', A.yin_turn,
    ← mul_smul,← map_mul]
  refine p.yang_under A _ ?_
  change IsUnit (g.1⁻¹ * turn).c
  simpa [inv_d, Reel.det]

lemma across {g : Reel q} (a : IsUnit g.1.a) (c : IsUnit g.1.c) :
    (whirl g).w (A.yin f - A.yang f) < 1 := by
  rw [whirl_w,smul_sub,A.yin_turn,← mul_smul,← map_mul]
  obtain ⟨z,e⟩ := p.turned A g⁻¹ (by simpa [inv_c,Reel.det])
  obtain ⟨y,d⟩ := p.turned A (g⁻¹*Reel.turn) (by
    change IsUnit (g.1⁻¹ * turn).c
    simpa [inv_d,Reel.det])
  have h := (p.yin_shine A (mast q)).le
  rw [d,e,← sub_sub_sub_cancel_right _ _ (A.yin f)]
  focus (rename_i _ri0; open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h_1 ↦ let _d0 := Tropic.Basis.mk 13 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f))))) fun h ↦ Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f)))) (Tropic.fork Mist.kit 2 (fun h ↦ Real.log (Tropic.Step.one Mist.kit)) fun h ↦ Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f))))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h ↦ Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f))) fun h ↦ Tropic.Op.sub Mist.kit (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f)))) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f)))) (Tropic.fork Mist.kit 6 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f)))) (Tropic.fork Mist.kit 7 (fun h ↦ Real.log ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f))) fun h ↦ Tropic.Op.sub Mist.kit (Real.log ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f))) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f)))))))); have _d1 := Tropic.Lin.finish Mist.kit _d0 true; have _d2 := Tropic.spot_intro Mist.kit _d0; have _d3 := _d2 3 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f)))) 13 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f))))) (Eq.refl 13); have _d4 := Tropic.Lin.plus Mist.kit _d0 true; have _d5 := _d4 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f)))); have _d6 := Tropic.Lin.ofZero Mist.kit _d0 true; have _d7 := Tropic.Lin.rzPlus Mist.kit _d0; have _d8 := Tropic.Lin.radd Mist.kit _d0; have _d9 := _d2 0 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f))))) 13 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f)))))) (Eq.refl 13); have _d10 := _d2 1 (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f)))) 13 (Eq.refl (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f))))) (Eq.refl 13); have _d11 := _d2 2 (Real.log (Tropic.Step.one Mist.kit)) 13 (Eq.refl (Real.log (Tropic.Step.one Mist.kit))) (Eq.refl 13); have _d12 := _d7 (((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap) (_d8 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f))))) (Tropic.Pack.spot (Nat.pow 13 0)) _d9 (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f)))) (Tropic.Pack.spot (Nat.pow 13 1)) _d10 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 13 2)) _d11 (Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f)))))); have _d13 := Tropic.Lin.rzNeg Mist.kit _d0; have _d14 := _d2 4 (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f))) 13 (Eq.refl (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f)))) (Eq.refl 13); have _d15 := _d2 5 (Tropic.Op.sub Mist.kit (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f)))) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f)))) 13 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f)))) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f))))) (Eq.refl 13); have _d16 := Tropic.Lin.ofGood Mist.kit _d0 true; have _d17 := _d16 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f)))) true; have _d18 := Tropic.checked Mist.kit _d0; have _d19 := (Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f)))).mp ((fun h ↦ Classical.byContradiction fun h_2 ↦ h ((Tropic.Op.ltNot Mist.kit ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f))) (Tropic.Step.one Mist.kit)).mpr h_2)) h_1); have _d20 := (fun h h_2 ↦ h ((Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f))).mpr h_2)) ((Tropic.Op.ltNot Mist.kit ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f)) (Tropic.Step.one Mist.kit)).mp (upper_small y h)); have _d21 := Mist.Rule.bridge_pn (Tropic.Step.one Mist.kit) ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f)) false _d20 (Mist.Abs.basic (glow q) (helm (Reel.upper y) • A.yin f - A.yin f)).left; have _d22 := Mist.Rule.bridge_lr (Tropic.Step.one Mist.kit) ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f))) false _d19 _d21; have _d23 := _d2 6 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f)))) 13 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f))))) (Eq.refl 13); have _d24 := _d4 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f)))); have _d25 := _d2 7 (Real.log ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f))) 13 (Eq.refl (Real.log ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f)))) (Eq.refl 13); have _d26 := _d2 8 (Tropic.Op.sub Mist.kit (Real.log ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f))) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f))))) 13 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f))) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f)))))) (Eq.refl 13); have _d27 := _d16 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f)))); have _d28 := (fun h h_2 h_3 ↦ h_2 (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f))) true h h_3)) _d19 _d21; have _d29 := (Tropic.Op.leSub Mist.kit ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f))) ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f))).mp ((fun h h_2 ↦ Classical.byContradiction fun h_3 ↦ h_2 (Tropic.Op.orElim ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f)) ≤ (glow q) (helm (Reel.upper y) • A.yin f - A.yin f)) ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f) = (glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f))) h h_3)) (Mist.Ultra.sub (glow q) (helm (Reel.upper y) • A.yin f - A.yin f) (helm (Reel.upper z) • A.yin f - A.yin f)).left ((fun h h_2 ↦ h ((Tropic.Op.eqSub Mist.kit ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f)) ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f)))).mp h_2)) fun h_2 ↦ (fun h_3 ↦ (fun h h_4 h_5 ↦ _d1 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f)))) true (Tropic.Pack.spot (Nat.pow 13 6)) _d23 (((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).plus ((((Tropic.Pack.spot (Nat.pow 13 6)).plus (Tropic.Pack.spot (Nat.pow 13 7))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 13 8)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).swap)).plus ((Tropic.Pack.spot (Nat.pow 13 0)).swap.plus (Tropic.Pack.spot (Nat.pow 13 8)))) (_d24 ((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).plus ((((Tropic.Pack.spot (Nat.pow 13 6)).plus (Tropic.Pack.spot (Nat.pow 13 7))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 13 8)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).swap)) (_d6 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f)))) ((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).plus ((((Tropic.Pack.spot (Nat.pow 13 6)).plus (Tropic.Pack.spot (Nat.pow 13 7))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 13 8)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).swap)) (_d12 ((((Tropic.Pack.spot (Nat.pow 13 6)).plus (Tropic.Pack.spot (Nat.pow 13 7))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 13 8)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).swap) (_d7 (((Tropic.Pack.spot (Nat.pow 13 6)).plus (Tropic.Pack.spot (Nat.pow 13 7))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap (_d13 (((Tropic.Pack.spot (Nat.pow 13 6)).plus (Tropic.Pack.spot (Nat.pow 13 7))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap) (_d8 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f)))) (Tropic.Pack.spot (Nat.pow 13 6)) _d23 (Real.log ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f))) (Tropic.Pack.spot (Nat.pow 13 7)) _d25 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 13 2)) _d11 (Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f)))))) (((Tropic.Pack.spot (Nat.pow 13 8)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).swap (_d13 (((Tropic.Pack.spot (Nat.pow 13 8)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap) (_d8 (Tropic.Op.sub Mist.kit (Real.log ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f))) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f))))) (Tropic.Pack.spot (Nat.pow 13 8)) _d26 (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f)))) (Tropic.Pack.spot (Nat.pow 13 1)) _d10 (Real.log ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f))) (Tropic.Pack.spot (Nat.pow 13 7)) _d25 (Tropic.Op.subRow Mist.kit (Real.log ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f))) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f)))))))))) ((Tropic.Pack.spot (Nat.pow 13 0)).swap.plus (Tropic.Pack.spot (Nat.pow 13 8))) (_d24 (Tropic.Pack.spot (Nat.pow 13 0)).swap (_d27 true (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f))))) (Tropic.Pack.spot (Nat.pow 13 0)) _d9 h) (Tropic.Pack.spot (Nat.pow 13 8)) (_d27 false (Tropic.Op.sub Mist.kit (Real.log ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f))) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f))))) (Tropic.Pack.spot (Nat.pow 13 8)) _d26 h_4))) 0 (_d18 ((((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).plus ((((Tropic.Pack.spot (Nat.pow 13 6)).plus (Tropic.Pack.spot (Nat.pow 13 7))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 13 8)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).swap)).plus ((Tropic.Pack.spot (Nat.pow 13 0)).swap.plus (Tropic.Pack.spot (Nat.pow 13 8)))).plus ((Tropic.Pack.spot (Nat.pow 13 6)).swap.times 1).swap) 13 (Eq.refl 13) (Eq.refl true)) h_5) _d22 (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f))) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f))))) false (Mist.Rule.bridge_eq ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f)) ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f))) h_3)) (Mist.Rule.bridge_s (Tropic.Step.one Mist.kit) ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f)) false ((fun h h_4 ↦ h ((Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f))).mpr h_4)) ((Tropic.Op.ltNot Mist.kit ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f)) (Tropic.Step.one Mist.kit)).mp (upper_small z h))) (Mist.Rule.bridge_np ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f)) ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f))) false (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit ((glow q) (helm (Reel.upper z) • A.yin f - A.yin f)) ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f)))) false h_3) _d28))) h_2)); (fun h h_2 h_3 ↦ _d1 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f)))) true (Tropic.Pack.spot (Nat.pow 13 3)) _d3 (((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).plus ((((Tropic.Pack.spot (Nat.pow 13 3)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 13 5)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 1)).swap))).plus ((Tropic.Pack.spot (Nat.pow 13 0)).swap.plus (Tropic.Pack.spot (Nat.pow 13 5)).swap)) (_d5 ((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).plus ((((Tropic.Pack.spot (Nat.pow 13 3)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 13 5)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 1)).swap))) (_d6 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f)))) ((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).plus ((((Tropic.Pack.spot (Nat.pow 13 3)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 13 5)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 1)).swap))) (_d12 ((((Tropic.Pack.spot (Nat.pow 13 3)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 13 5)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 1)).swap)) (_d7 (((Tropic.Pack.spot (Nat.pow 13 3)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap (_d13 (((Tropic.Pack.spot (Nat.pow 13 3)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap) (_d8 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f)))) (Tropic.Pack.spot (Nat.pow 13 3)) _d3 (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f))) (Tropic.Pack.spot (Nat.pow 13 4)) _d14 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 13 2)) _d11 (Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f)))))) (((Tropic.Pack.spot (Nat.pow 13 5)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 1)).swap) (_d8 (Tropic.Op.sub Mist.kit (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f)))) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f)))) (Tropic.Pack.spot (Nat.pow 13 5)) _d15 (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f))) (Tropic.Pack.spot (Nat.pow 13 4)) _d14 (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f)))) (Tropic.Pack.spot (Nat.pow 13 1)) _d10 (Tropic.Op.subRow Mist.kit (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f)))) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f)))))))) ((Tropic.Pack.spot (Nat.pow 13 0)).swap.plus (Tropic.Pack.spot (Nat.pow 13 5)).swap) (_d5 (Tropic.Pack.spot (Nat.pow 13 0)).swap (_d17 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f))))) (Tropic.Pack.spot (Nat.pow 13 0)) _d9 h) (Tropic.Pack.spot (Nat.pow 13 5)).swap (_d17 (Tropic.Op.sub Mist.kit (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f)))) (Real.log ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f)))) (Tropic.Pack.spot (Nat.pow 13 5)) _d15 h_2))) 0 (_d18 ((((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).plus ((((Tropic.Pack.spot (Nat.pow 13 3)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 13 5)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 1)).swap))).plus ((Tropic.Pack.spot (Nat.pow 13 0)).swap.plus (Tropic.Pack.spot (Nat.pow 13 5)).swap)).plus ((Tropic.Pack.spot (Nat.pow 13 3)).swap.times 1).swap) 13 (Eq.refl 13) (Eq.refl true)) h_3) _d22 (Mist.Rule.bridge_lr ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f))) ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f)) false _d29 _d28) (Mist.Rule.bridge_s (Tropic.Step.one Mist.kit) ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f)) false _d20 ((fun h h_2 h_3 ↦ h_2 (Mist.Rule.bridge_nn ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f - (helm (Reel.upper z) • A.yin f - A.yin f))) ((glow q) (helm (Reel.upper y) • A.yin f - A.yin f)) true h h_3)) _d29 _d28))))

end Needle
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Bar -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

namespace Page.Point

variable [FiberAPI] {A : Page q}

structure Bar (x : A.Point) (f : X) (P : Reel q → Prop) : Prop where
  mem : f ∈ x.R
  seat : ∀ r, A.land r = x → r.w f = 1
  wall : ∀ g, x.On (whirl g) → P g → (whirl g).w f = (whirl g).w A.z
  away : ∀ g, x.On (whirl g) → ¬ P g → (whirl g).w f = 1

namespace Bar

variable {x : A.Point} {f t : X} {P Q : Reel q → Prop}
variable (h : x.Bar f P)
include h

lemma ne : f ≠ 0 := by grind [h.seat _ x.lands]

lemma small {g} (i : x.On (whirl g)) (p : P g) :
    (whirl g).w f < 1 := by rw [h.wall g i p]; exact (whirl g).small _

lemma cuts (m : t ∈ x.R)
    (w : ∀ g, x.On (whirl g) → P g → (whirl g).w t < 1) :
    t ∈ x.R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) := by
  refine measure (x.le m) (x.le h.mem) (fun r e => ?_) (fun g i => ?_)
  · rw [h.seat _ e]
    exact x.cuts.bound (x.seat_beam.mpr e) m
  by_cases p : P g
  · rw [h.wall g i p]
    exact (A.tick _).bound (x.le m) (w g i p)
  rw [h.away g i p]
  exact x.cuts.bound i m

lemma divides : A.z ∈ x.R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) :=
  h.cuts (x.ring.pocket.le x.z) fun _ _ _ => Sail.small ..

lemma eq (k : x.Bar t Q) (e : ∀ g, P g ↔ Q g) :
    x.R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) = x.R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) := by
  focus (rename_i _ri0; exact (let _d0 := Weave.s_mul x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)); let _d1 := Weave.s_mul x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)); have _d2 := Weave.ident _d0; have _d3 := Weave.ident _d1; Weave.eqSpan _d0 _d1 (Weave.forward _d0 _d1 (Weave.m_prod' _d0 (Weave.s_one X) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) x.1 _d1 _d2 (Weave.memBackward f _d1 (cuts k h.mem fun g i p ↦ small h i ((e g).mpr p))) (Weave.m_swap _d1 x.1 _d1 (Weave.m_prod _d1 x.1 _d1 x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) x.1 _d3 (Local.prime (ring x)).1.2 (Weave.m_swap x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) _d1 _d3))))) (Weave.forward _d1 _d0 (Weave.m_prod' _d1 (Weave.s_one X) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) x.1 _d0 _d3 (Weave.memBackward t _d0 (cuts h k.mem fun g i p ↦ small k i ((e g).mp p))) (Weave.m_swap _d0 x.1 _d0 (Weave.m_prod _d0 x.1 _d0 x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) x.1 _d2 (Local.prime (ring x)).1.2 (Weave.m_swap x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) _d0 _d2)))))))

lemma disjoint (m : t ∈ x.R) (d : ∀ g, x.On (whirl g) → P g → (whirl g).w t = 1) :
    (∀ w ∈ beams q x.R, w f = 1 ∨ w t = 1) := by
  intro w
  refine all_beams (fun w => w f = 1 ∨ w t = 1)
    (fun _ _ e => by rw [e (x.le m),e (x.le h.mem)]; exact id)
    (fun r e => .inl (h.seat _ e)) ?_
  intro g i
  by_cases p : P g
  · exact .inr (d g i p)
  exact .inl (h.away g i p)

lemma stiff_pair (k : x.Bar t Q) (d : ∀ g, P g → ¬ Q g) :
    Stiff x.R f t :=
  stiff x.cuts h.ne h.mem k.mem (h.disjoint k.mem (fun g i p => k.away g i (d g p)))

lemma stiff_shine (b : Shine q t) (m : t ∈ x.R) : Stiff x.R f t :=
  stiff x.cuts h.ne h.mem m (h.disjoint m fun _ _ _ => b _)

lemma stiff_against (b : Shine q t) (m : t ∈ x.R) : Stiff x.R t f :=
  stiff x.cuts b.ne m h.mem (fun _ i => (h.disjoint m (fun _ _ _ => b _) _ i).symm)

omit h in
lemma product {ι : Type*} [Fintype ι] (f : ι → X) (P : ι → Reel q → Prop)
    (bar : ∀ i, x.Bar (f i) (P i))
    (sep : ∀ g i j, P i g → P j g → i = j) :
    x.Bar (∏ i, f i) (fun g => ∃ i, P i g) where
  mem := x.ring.box.prod_mem (fun i _ => (bar i).mem)
  seat r e := by rw [map_prod,Finset.prod_eq_one (fun i _ => (bar i).seat r e)]
  wall g e p := by
    obtain ⟨i,m⟩ := p
    rw [map_prod, Fintype.prod_eq_single i, (bar i).wall g e m]
    exact fun j n => (bar j).away g e (fun k => n (sep g _ _ k m))
  away g e p := by
    rw [map_prod]
    exact Finset.prod_eq_one fun i _ => (bar i).away g e (fun k => p ⟨i,k⟩)

end Bar

lemma z_bar (x : A.Point) : x.Bar A.z (fun _ => True) where
  mem := x.ring.pocket.le x.z
  seat r _ := r.z _
  wall _ _ _ := rfl
  away _ _ n := (n trivial).elim

end Page.Point

namespace Page


def rib (A : Page q) (g : Kq q) := A.peg (act g e₁)

variable [FiberAPI] {A : Page q}

lemma rib_one {g} {s : Reel q} (e : line A.n s.1 ≠ line A.n g) :
    (whirl s).w (A.rib g) = 1 :=
  A.peg_one (line_eq_iff.not.mp (Ne.symm e))

lemma rib_small {g} {s : Reel q} (e : line A.n s.1 = line A.n g) :
    (whirl s).w (A.rib g) < 1 :=
  (A.peg_small ..).mpr (line_eq_iff.mp e.symm)


lemma rib_wall (m : A.Minimal) (p : A.n ≠ 0) {g} {s : Reel q}
    (e : line A.n s.1 = line A.n g) :
    (whirl s).w (A.rib g) = (whirl s).w A.z := by
  rw [rib,peg_w,← act_mul,act_e₁,dew_eq,ite_eq_left (line_eq.mp e.symm),
    ← neg_sub, AbsoluteValue.map_neg, A.z_eq, Sail.const]
  have k := frost_uniform p (char_primitive (a_unit (line_eq.mp e.symm)))
  rw [← A.minK m] at k
  exact (A.uniform.2.2.2 _ k.1 k.2.2.1).antisymm (k.2.2.2 _ A.uniform.1 A.uniform.2.2.1)

lemma rib_spin (A : Page q) (s : Reel q) (g) :
    helm s • A.rib g = A.rib (s.1*g) := by
  rw [rib,peg_spin,rib,act_mul]

namespace Point

variable {x : A.Point}

lemma Clear.rib (c : x.Clear) (g) : A.rib g ∈ x.R := c.peg _

lemma Knot.rib (k : x.Knot) (g) : A.rib g ∈ x.m := k.all _

lemma Knot.bar (k : x.Knot) (m : A.Minimal) (g) :
    x.Bar (A.rib g) (fun s => line A.n s.1 = line A.n g) where
  mem := k.clear.rib g
  seat r e := by
    obtain ⟨s,_,j⟩ := k.seen g
    have ne : A.rib g ≠ 0 := by focus (rename_i _ri0 _; open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ have _d0 := Mist.Abs.basic (whirl s).w; have _d1 := _d0 A.z; h ((Iff.refl ¬A.rib g = 0).mpr ((fun h h_1 h_2 ↦ h_1 (h.mpr h_2)) (_d0 (A.rib g)).right ((fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit ((whirl s).w (A.rib g)) true h_1)) ((fun h h_1 ↦ h ((Mist.Rule.eq_sign ((whirl s).w (A.rib g)) ((whirl s).w A.z) true (rib_wall m k.pos j)).mp h_1)) ((fun h h_1 h_2 ↦ h_1 (Tropic.Step.sign_zero Mist.kit ((whirl s).w A.z) h h_2)) _d1.left ((fun h h_1 h_2 ↦ h_1 (h.mp h_2)) _d1.right ((Iff.refl ¬A.z = 0).mp (Terrace.nz A.toTerrace))))))))))
    exact A.peg_place ne r (k.clear r e)
  wall _ _ := rib_wall m k.pos
  away _ _ := rib_one

lemma Knot.cover (k : x.Knot) (m : A.Minimal)
    {ι : Type*} [Fintype ι] (f : ι → Kq q)
    (sep : ∀ i j, line A.n (f i) = line A.n (f j) → i = j) :
    x.Bar (∏ i, A.rib (f i)) (fun s => ∃ i, line A.n s.1 = line A.n (f i)) :=
  Bar.product _ _ (fun _ => k.bar m _) fun _ _ _ a b => sep _ _ (a.symm.trans b)

lemma Knot.complete (k : x.Knot) (m : A.Minimal)
    {ι : Type*} [Fintype ι] (f : ι → Kq q)
    (sep : ∀ i j, line A.n (f i) = line A.n (f j) → i = j)
    (cov : ∀ g, ∃ i, line A.n g = line A.n (f i)) :
    x.R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (∏ i, A.rib (f i))) = x.R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)) :=
  (k.cover m f sep).eq x.z_bar (fun _ => iff_true_intro (cov _))

end Point
end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Trim -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

namespace Page.Point

variable [FiberAPI] {A : Page q} {x : A.Point}


lemma pin (x : A.Point) : ∃ t f, Needle q t f ∧ f ∈ x.m := by
  obtain ⟨_,p,h⟩ := x.chart
  obtain ⟨_,k,b,m⟩ := x.residue h
  exact ⟨_,_,⟨p,_,k,b,rfl⟩,m⟩

variable {t f : X}

lemma Bar.yin {b P} (h : x.Bar b P) (p : Needle q t f) (mf : f ∈ x.m)
    (mb : b ∈ x.m) (n : A.n ≠ 0) (c : x.Clear)
    (std : ∀ g, x.On (whirl g) → P g → line A.n g.1 = line A.n 1) :
    A.yin f ∈ x.m ∧ f ∈ x.R * ((OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom ((A.yin f) ^ (q.val ^ A.n)))) := by
  have z := h.cuts
    (show f - (A.yin f) ^ (q.val ^ A.n) ∈ x.R by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.pow (A.yin f) (q.val ^ A.n); let _d1 := Weave.minus f _d0; have _d2 := Local.prime (ring x); let _d3 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)) (q.val ^ A.n); (fun h_1 ↦ h (Weave.memForward _d1 x.1 h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one X) x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.triangleX _d1 _d0 f (Weave.minus_eq f _d0)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (Weave.s_one X) x.1 x.2 (Weave.memBackward f x.2 mf) (Weave.backward x.2 x.1 _d2.2.2)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one X) x.1 _d3 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d3 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d3 (atom_pow (A.yin f) (q.val ^ A.n)))) (Weave.m_swap (Weave.s_one X) _d3 x.1 (Weave.m_pre (Weave.s_one X) _d3 x.1 x.1 (Weave.backward (Weave.s_one X) x.1 _d2.1.1) (Weave.m_swap _d3 x.1 x.1 (Weave.m_diag _d3 x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)) (q.val ^ A.n)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)) x.1 x.1 x.1 (Weave.memBackward (A.yin f) x.1 (Needle.yin_mem p A c)) _d2.1.2))))))))))
    (fun g i k => p.yin_power A ((isUnit_residue q _ n _).mp
      (a_unit (line_eq_one.mp (std g i k)))))
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.pow (A.yin f) (q.val ^ A.n); let _d1 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)); let _d2 := Weave.s_mul x.1 _d1; let _d3 := Weave.minus f _d0; have _d4 := Weave.minus_eq f _d0; have _d5 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_one X); let _d6 := Weave.s_mul x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)); have _d7 := Weave.memBackward _d3 _d6 z; have _d8 := Weave.m_prod' _d6 (Weave.s_one X); have _d9 := Weave.ident _d6; have _d10 := Weave.ident _d2; have _d11 := Local.prime (ring x); let _d12 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)) (q.val ^ A.n); (fun h_1 ↦ (fun h_2 ↦ h (And.intro (Weave.memForward (A.yin f) x.2 h_2) (Weave.memForward f _d2 (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (Weave.s_one X) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.triangleZ _d3 _d0 f _d4) (_d5 _d2 _d6 _d7 (_d8 _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) x.1 _d1 _d9 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) _d1 (Weave.addLeft (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)))) _d10)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one X) _d2 _d1 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d1 (Weave.addRight (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)))) (Weave.m_swap (Weave.s_one X) _d1 _d2 (Weave.m_pre (Weave.s_one X) _d1 _d2 x.1 (Weave.backward (Weave.s_one X) x.1 _d11.1.1) _d10))))))) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)) x.2 (Weave.prime_pow x.1 x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)) (q.val ^ A.n) _d11 (Weave.forward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)) x.1 (Weave.memBackward (A.yin f) x.1 (Needle.yin_mem p A c))) (Weave.forward _d12 x.2 h_1)))) (Weave.m_pre _d12 (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.backward _d12 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d12 (atom_pow (A.yin f) (q.val ^ A.n)))) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.triangleY _d3 _d0 f _d4) (Weave.memBackward f x.2 mf) (_d5 x.2 _d6 _d7 (_d8 x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) x.1 x.2 _d9 (Weave.memBackward b x.2 mb) _d11.2.1))))))

namespace Slim

variable (h : x.Slim)
include h

lemma upper {a} (ha : a ∈ x.posts) :
    Kq.res q A.n (wind a q) = GL2.upper (Auto.residue q A.n (wind a q).b) := by
  
  have van (T) : act (wind a q) T - T ∈ line A.n 1 := by
    apply h.straight
    have e := x.echo ha (h.clear.peg T)
    rw [A.peg_deck (stop_le ha)] at e
    focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ have _d0 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg (act (wind a q) T - T))) (Weave.s_one X); let _d1 := Weave.minus (A.peg (act (wind a q) T)) (A.peg T); let _d2 := Weave.s_mul x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)); let _d3 := Weave.s_mul x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg (act (wind a q) T - T))); have _d4 := Local.prime (ring x); (fun h ↦ h_1 (Weave.memForward (A.peg (act (wind a q) T - T)) x.2 h)) (_d0 x.2 _d2 (_d0 _d2 _d3 (Weave.m_swap (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg (act (wind a q) T - T))) _d3 (Weave.m_pre (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg (act (wind a q) T - T))) _d3 x.1 (Weave.backward (Weave.s_one X) x.1 _d4.1.1) (Weave.ident _d3))) (Weave.backward _d3 _d2 (Weave.eqL _d3 _d2 (Clear.peg_sub h.clear (act (wind a q) T) T)))) (Weave.m_prod' _d2 (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) x.1 x.2 (Weave.ident _d2) (Weave.memBackward _d1 x.2 e) _d4.2.1))))
  apply res_is_upper (Deck.wind_det (stop_le ha) q)
  · simpa [line_one,e₁,act] using van e₁
  · simpa [line_one,e₂,act] using van e₂

lemma cap : x.Cap (q.val ^ A.n) :=
  x.cap (ZMod.card _).le (fun a z => Kq.res q A.n (wind a q) = GL2.upper z)
    (fun _ g => ⟨_,h.upper g⟩)
    (fun _ g _ j _ e d => A.wind_res (h.clear.posts_le g) (h.clear.posts_le j)
      (e.trans d.symm))

lemma thin (p : A.n ≠ 0) : x.Thin := by
  obtain ⟨_,_,n,m⟩ := x.pin
  obtain ⟨a,b⟩ := x.z_bar.yin n m x.z p h.clear fun _ i _ => h.on i
  exact x.thin_of_power h.cap n m (n.yin_shine A) a b

end Slim


lemma trim (k : ¬ x.Knot) : x.Thin := by
  by_cases c : x.Clear
  · by_cases z : A.n = 0
    · exact x.tame_thin z
    obtain ⟨g,y,s,i⟩ := x.rotate
    have d := helm_mem g
    have cy := (Clear.motion s (helm_harbor _) (A.staysF _ d)).mpr c
    have n (h : y.Knot) : False := k (by rw [h.fixed s]; exact h)
    exact ((cy.slim z n i).thin z).move d s
  exact cusp_thin c

end Page.Point
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


