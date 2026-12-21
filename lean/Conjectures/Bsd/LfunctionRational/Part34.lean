import Conjectures.Bsd.LfunctionRational.Part21
import Conjectures.Bsd.LfunctionRational.Part33

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Peak -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Silk


variable {F : Type*} [Field F] {G : Type*} [Group G] [MulSemiringAction G F]

def Sends (g : G) (R S : Span F) : Prop := ∀ ⦃a⦄, a ∈ R → g • a ∈ S

def Echo (g : G) (R m : Span F) : Prop := ∀ ⦃a⦄, a ∈ R → g • a - a ∈ m

variable {H : Subgroup G} {R m S : Span F} {x y : F} {g : G}

lemma Echo.sends (h : Echo g R m) (r : Local R m) : Sends g R R :=
  fun _ hx => by focus (rename_i _ri0 _ri1 _ri2 _ri3; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.minus (g • _ri3) _ri3; (fun h ↦ h_1 (Weave.memForward (g • _ri3) R h)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • _ri3)) (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri3)) (Weave.triangleZ _d0 _ri3 (g • _ri3) (Weave.minus_eq (g • _ri3) _ri3)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) R m (Weave.memBackward _d0 m (h hx)) (Weave.backward m R (Local.prime r).2.2)) (Weave.memBackward _ri3 R hx))))

lemma Echo.mul {k : G} (h : Echo g R m) (t : Echo k R m) (r : Local R m) :
    Echo (g*k) R m := fun _ hx => by
  rw [mul_smul]; focus (rename_i _ri0 _ri1 _ri2 _ri3; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.minus (g • k • _ri3); let _d1 := _d0 _ri3; let _d2 := _d0 (k • _ri3); let _d3 := Weave.minus (k • _ri3) _ri3; have _d4 := Weave.chord0 (g • k • _ri3); (fun h ↦ h_1 (Weave.memForward _d1 m h)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.chordThird (g • k • _ri3) (k • _ri3) _ri3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (_d4 (k • _ri3)) (Weave.chord0 (k • _ri3) _ri3) (_d4 _ri3)) (Weave.memBackward _d2 m (h (sends t r hx))) (Weave.memBackward _d3 m (t hx)))))

lemma Echo.one : Echo (1 : G) R m := fun _ _ => by rw [one_smul]; focus (rename_i _ri0 _ _ _ri3 _; exact (Classical.byContradiction fun h ↦ (fun h_1 ↦ h (Weave.memForward (Weave.minus _ri3 _ri3) m h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus _ri3 _ri3)) (Weave.s_one F) m (Weave.s_zero F) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus _ri3 _ri3)) (Weave.s_zero F) (Weave.chordLoop _ri3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus _ri3 _ri3)) (Weave.chord0 _ri3 _ri3))) (Weave.m_zero (Weave.s_one F) m))))

lemma Sends.unit (h : Sends g R S) (hx : UnitAt R x) : UnitAt S (g • x) := by
  have he : (g • x)⁻¹ = g • x⁻¹ :=
    (map_inv₀ (MulSemiringAction.toRingHom G F g) x).symm
  have hn : g • x ≠ 0 := by simpa using (MulAction.injective g).ne hx.ne
  focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h_1 ↦ have _d0 := Weave.van_iff (g • x); have _d1 := Weave.memForward (g • x); have _d2 := Weave.memBackward (g • x); let _d3 := Weave.inv (g • x); let _d4 := Weave.minus _d3 (g • x⁻¹); (fun h_2 ↦ h_1 (UnitAt.mk (fun h ↦ (fun h ↦ hn (_d0.mp (_d1 (Weave.s_zero F) h))) (_d2 (Weave.s_zero F) (_d0.mpr h))) (_d1 S (_d2 S (h hx.mem))) (Weave.memForward _d3 S h_2))) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_one F) S (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • x⁻¹)) (Weave.triangleZ _d4 (g • x⁻¹) _d3 (Weave.minus_eq _d3 (g • x⁻¹))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.s_one F) S (Weave.s_zero F) (Weave.memBackward _d4 (Weave.s_zero F) ((Weave.van_iff _d4).mpr ((Weave.eqEl _d3 (g • x⁻¹)).mpr he))) (Weave.m_zero (Weave.s_one F) S)) (Weave.memBackward (g • x⁻¹) S (h hx.inv_mem)))))

lemma Sends.mul {k : G} {T : Span F} (h : Sends g S T) (e : Sends k R S) :
    Sends (g*k) R T := fun _ ha => by rw [mul_smul]; exact h (e ha)

def stop (H : Subgroup G) (R : Span F) : Subgroup G where
  carrier := {g | g ∈ H ∧ Sends g R R ∧ Sends g⁻¹ R R}
  one_mem' := ⟨H.one_mem, fun _ h => by simpa, fun _ h => by simpa⟩
  mul_mem' := fun {a b} h e => ⟨H.mul_mem h.1 e.1, h.2.1.mul e.2.1, by
    rw [mul_inv_rev]; exact e.2.2.mul h.2.2⟩
  inv_mem' := fun {a} h => ⟨H.inv_mem h.1, h.2.2, by rw [inv_inv]; exact h.2.1⟩

lemma mem_stop : g ∈ stop H R ↔ g ∈ H ∧ Sends g R R ∧ Sends g⁻¹ R R := Iff.rfl

lemma stop_le : stop H R ≤ H := fun _ h => h.1
lemma stop_stays : Stays (stop H R) R := fun _ h => h.2.1

structure Perch (H : Subgroup G) (B R m : Span F) : Prop where
  box : Box B
  le : B ≤ R
  point : Local R m
  stays : Stays H B
  roll : Rolls H B
  clear : ∀ ⦃a⦄, a ∈ R → ∃ d ∈ B, d ∉ m ∧ d*a ∈ B
  match_res : ∀ ⦃a⦄, a ∈ R → ∃ c ∈ hush H B, a-c ∈ m

lemma Quiet.mul (hx : Quiet H x) (hy : Quiet H y) : Quiet H (x*y) :=
  fun _ h => by rw [smul_mul', hx h, hy h]

lemma Quiet.sub (hx : Quiet H x) (hy : Quiet H y) : Quiet H (x-y) :=
  fun _ h => by rw [smul_sub, hx h, hy h]

lemma Quiet.one : Quiet H (1 : F) := fun _ _ => smul_one _

lemma local_hush (H : Subgroup G) (r : Local R m) :
    Local (hush H R) (hush H m) where
  box := box_hush H r.box
  pocket := by
    refine ⟨Span.mul_le.mpr ?_, ?_⟩
    · simp only [mem_hush]
      exact fun _ _ a b => ⟨r.pocket.over.mul_mem a.1 b.1, a.2.mul b.2⟩
    · intro a ha; rw [mem_hush] at *
      exact ⟨r.pocket.le ha.1, ha.2⟩
  proper h := r.proper (Span.one_le.mpr (mem_hush.mp (Span.one_le.mp h)).1)
  inv a ha hn := by
    rw [mem_hush] at *
    exact ⟨r.inv ha.1 (fun h => hn ⟨h,ha.2⟩), by simpa using Quiet.one.div ha.2⟩


lemma mod1_mul (r : Local R m) (hx : x-1 ∈ m) (hy : y-1 ∈ m) :
    x*y-1 ∈ m := by
  nth_rw 1 [← mul_one (1 : F)]
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (Weave.times x y) (Weave.times (Weave.co F) (Weave.co F)); let _d1 := Weave.minus y (Weave.co F); let _d2 := Weave.times x _d1; let _d3 := Weave.minus x (Weave.co F); let _d4 := Weave.times _d3 (Weave.co F); have _d5 := Weave.memBackward _d3 m hx; have _d6 := Local.prime r; have _d7 := Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) atom_one); (fun h_1 ↦ h (Weave.memForward _d0 m h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.triangleZ _d2 _d4 _d0 (Weave.diffMul x y (Weave.co F) (Weave.co F))) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) R (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1))) (atom_mul x _d1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.triangleZ _d3 (Weave.co F) x (Weave.minus_eq x (Weave.co F))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_one F) R m _d5 (Weave.backward m R _d6.2.2)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) R (Weave.s_one F) _d7 (Weave.backward (Weave.s_one F) R _d6.1.1))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) R m m (Weave.memBackward _d1 m hy) (Weave.m_swap R m m _d6.2.1))) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_one F) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F))) (atom_mul _d3 (Weave.co F))) _d7 _d5))))

namespace Perch

variable {B J : Span F} (p : Perch H B R m)
include p

lemma extend (s : Local S J) (h : Sends g B S)
    (k : ∀ ⦃d⦄, d ∈ B → d ∉ m → g • d ∉ J) :
    Sends g R S := by
  intro a ha
  obtain ⟨d,hd,hn,e⟩ := p.clear ha
  have hh := h e
  rw [smul_mul'] at hh
  focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • d)); let _d1 := Weave.inv (g • d); let _d2 := _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)); have _d3 := Weave.memForward (g • d); have _d4 := Weave.memBackward (g • d); let _d5 := Weave.times (g • d) (g • a); (fun h ↦ h_1 (Weave.memForward (g • a) S h)) (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • a)) S (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • a)) S _d2 (Weave.backward (Weave.s_one F) _d2 (Weave.inv_ge (g • d) fun h ↦ (fun h ↦ (fun h ↦ k hd hn (_d3 J h)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • d)) (Weave.s_one F) J (Weave.s_zero F) h (Weave.m_zero (Weave.s_one F) J))) (_d4 (Weave.s_zero F) ((Weave.van_iff (g • d)).mpr h)))) (Weave.m_prod _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • a)) S (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) S (Weave.ident _d2) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • a)) S (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (_d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • a))) (atom_mul (g • d) (g • a))) (Weave.memBackward _d5 S hh)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) S S S (Weave.memBackward _d1 S (Weave.local_inv S J (g • d) s (_d3 S (_d4 S (h hd))) fun h ↦ (fun h ↦ k hd hn (_d3 J h)) (_d4 J h))) (Local.prime s).1.2))))))

lemma normalize (hx : x ∈ R) (hn : x ∉ m) :
    ∃ c ∈ hush H B, c*x-1 ∈ m := by
  obtain ⟨c,hc,e⟩ := p.match_res (p.point.inv hx hn)
  have ne : x ≠ 0 := by focus (rename_i _ri0 _ _; exact (Classical.byContradiction fun h ↦ (fun h ↦ hn (Weave.memForward x m h)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one F) m (Weave.s_zero F) (Classical.byContradiction fun h_1 ↦ h fun h ↦ h_1 (Weave.memBackward x (Weave.s_zero F) ((Weave.van_iff x).mpr h))) (Weave.m_zero (Weave.s_one F) m))))
  refine ⟨c,hc,?_⟩
  rw [← inv_mul_cancel₀ ne]
  focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (Weave.times c x) (Weave.times (Weave.inv x) x); let _d1 := Weave.minus c (Weave.inv x); let _d2 := Weave.times _d1 x; let _d3 := Weave.times c (Weave.minus x x); let _d4 := Weave.minus (Weave.inv x) c; (fun h_1 ↦ h (Weave.memForward _d0 m h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.triangleZ _d3 _d2 _d0 (Weave.diffMul c x (Weave.inv x) x)) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus x x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c)) (Weave.s_zero F) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus x x))) (atom_mul c (Weave.minus x x))) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus x x)) (Weave.s_zero F) (Weave.chordLoop x (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus x x)) (Weave.chord0 x x))) (Weave.m_swap (Weave.s_zero F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.m_zero (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2))))) (Weave.m_refl (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)))) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) m (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x))) (atom_mul _d1 x)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.chordSame c (Weave.inv x) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.chord0 c (Weave.inv x)) (Weave.chordFlip (Weave.inv x) c (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.chord0 (Weave.inv x) c))))) (Weave.memBackward _d4 m e)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) m m R (Weave.memBackward x R hx) (Local.prime p.point).2.1)))))

lemma sends_m (q : Perch H B S J) (hg : g ∈ H) (h : Sends g R S) :
    Sends g m J := by
  intro a ha
  have hx := h (p.point.pocket.le ha)
  by_contra nh
  obtain ⟨c,hc,e⟩ := q.normalize hx nh
  obtain ⟨hc,hfix⟩ := mem_hush.mp hc
  have u := h.unit (x := c*a-1) (by focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h ↦ have _d0 := p.point; have _d1 := Local.prime _d0; have _d2 := Weave.m_pre (Weave.s_one F) (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.backward (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) atom_one)); let _d3 := Weave.minus (Weave.times c a) (Weave.co F); have _d4 := Weave.minus_eq (Weave.times c a) (Weave.co F); have _d5 := Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times c a)) (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) R (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times c a)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a))) (atom_mul c a)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c)) (Weave.s_one F) R B (Weave.memBackward c B hc) (Weave.backward B R p.le)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) R m m (Weave.memBackward a m ha) (Weave.m_swap R m m _d1.2.1)); have _d6 := Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times c a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.triangleY _d3 (Weave.co F) (Weave.times c a) _d4) _d5; have _d7 := Weave.memBackward _d3; have _d8 := Weave.memForward _d3 R (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times c a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.triangleX _d3 (Weave.co F) (Weave.times c a) _d4) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times c a)) (Weave.s_one F) R m _d5 (Weave.backward m R _d1.2.2)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) R (Weave.s_one F) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) atom_one)) (Weave.backward (Weave.s_one F) R _d1.1.1))); let _d9 := Weave.inv _d3; (fun h ↦ _d1.3 (Weave.forward (Weave.s_one F) m h)) (_d2 (_d6 (Classical.byContradiction fun h_1 ↦ (fun h_2 ↦ h (UnitAt.mk (fun h ↦ (fun h ↦ (fun h ↦ _d1.3 (Weave.forward (Weave.s_one F) m h)) (_d2 (_d6 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_one F) m (Weave.s_zero F) h (Weave.m_zero (Weave.s_one F) m))))) (_d7 (Weave.s_zero F) ((Weave.van_iff _d3).mpr h))) _d8 (Weave.memForward _d9 R h_2))) (Weave.memBackward _d9 R (Weave.local_inv R m _d3 _d0 _d8 fun h ↦ h_1 (_d7 m h)))))))))
  rw [smul_sub, smul_one, smul_mul', hfix hg] at u
  focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h ↦ have _d0 := Local.prime q.point; let _d1 := Weave.minus (Weave.times c (g • a)) (Weave.co F); let _d2 := Weave.inv _d1; let _d3 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)); have _d4 := Weave.van_iff _d1; have _d5 := Weave.memBackward _d1; (fun h ↦ _d0.3 (Weave.forward (Weave.s_one F) J h)) (Weave.m_pre (Weave.s_one F) (Weave.s_one F) J _d3 (Weave.backward (Weave.s_one F) _d3 (Weave.inv_ge _d1 fun h ↦ (fun h ↦ u.1 (_d4.mp (Weave.memForward _d1 (Weave.s_zero F) h))) (_d5 (Weave.s_zero F) (_d4.mpr h)))) (Weave.m_prod _d3 (Weave.s_one F) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) J (Weave.ident _d3) (_d5 J e) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) J J S (Weave.memBackward _d2 S u.3) _d0.2.1)))))

lemma back (q : Perch H B S J) (hg : g ∈ H) (h : Sends g R S) :
    Sends g⁻¹ S R := by
  refine q.extend p.point (fun _ ha => p.le (p.stays (H.inv_mem hg) ha)) ?_
  intro d _ hd e
  exact hd (by simpa using p.sends_m q hg h e)

lemma stop_of (hg : g ∈ H) (h : Sends g R R) : g ∈ stop H R :=
  ⟨hg,h,p.back p hg h⟩

lemma echo (hg : g ∈ stop H R) : Echo g R m := by
  intro a ha
  obtain ⟨c,hc,e⟩ := p.match_res ha
  have hh := p.sends_m p hg.1 hg.2.1 e
  rw [smul_sub, (mem_hush.mp hc).2 hg.1] at hh
  focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (g • a); let _d1 := _d0 a; let _d2 := _d0 c; have _d3 := Weave.chord0 (g • a); (fun h_1 ↦ h (Weave.memForward _d1 m h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus a c)) (Weave.chordThird (g • a) c a (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus a c)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (_d3 c) (Weave.chordFlip a c (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus a c)) (Weave.chord0 a c)) (_d3 a)) (Weave.memBackward _d2 m hh) (Weave.memBackward (Weave.minus a c) m e))))

private lemma peak (q : Perch H B S J) :
    ∃ f ∈ B, f-1 ∈ m ∧ ∀ ⦃g⦄, g ∈ H → ¬Sends g R S → g • f ∈ J := by
  classical
  let bad := {g | g ∈ H ∧ ¬Sends g R S}
  have sub : bad ⊆ H := fun _ h => h.1
  have step (t : Finset G) (ht : ∀ ⦃g⦄, g ∈ t → g ∈ bad) :
      ∃ f ∈ B, f ∉ m ∧ ∀ g ∈ t, g • f ∈ J := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1,p.box.one_mem,by focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h ↦ (fun h ↦ (Local.prime p.point).3 (Weave.forward (Weave.s_one F) m h)) (Weave.m_pre (Weave.s_one F) (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.backward (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) atom_one)) (Classical.byContradiction fun h_1 ↦ h fun h ↦ h_1 (Weave.memBackward (Weave.co F) m h))))),by simp⟩
    | @insert g t _ ih =>
      obtain ⟨f,hf,hm,h⟩ := ih fun _ h => ht (Finset.mem_insert_of_mem h)
      obtain ⟨hg,b⟩ := ht (Finset.mem_insert_self ..)
      obtain ⟨d,hd,hn,e⟩ : ∃ d ∈ B, d ∉ m ∧ g • d ∈ J := by
        by_contra! c
        exact b (p.extend q.point (fun _ ha => q.le (q.stays hg ha)) c)
      refine ⟨d*f,p.box.mul_mem hd hf, by focus (rename_i _ri0 _ri1 _ri2 _; exact (Classical.byContradiction fun h ↦ have _d0 := Weave.backward B R p.le; (fun h ↦ hm (Weave.memForward f m h)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) m (Weave.prime_mul R m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (Local.prime p.point) (Weave.forward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) R (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (Weave.s_one F) R B (Weave.memBackward d B hd) _d0)) (Weave.forward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) R (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (Weave.s_one F) R B (Weave.memBackward f B hf) _d0)) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d f)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d f)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f))) (atom_mul d f)) (Classical.byContradiction fun h_1 ↦ h fun h ↦ h_1 (Weave.memBackward (Weave.times d f) m h))) fun h ↦ (fun h ↦ hn (Weave.memForward d m h)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) m h))))),fun k hk => ?_⟩
      rw [smul_mul']
      have hK := sub (ht hk)
      rcases Finset.mem_insert.mp hk with rfl|hk
      · focus (rename_i _ri0 _ri1 _ri2 _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.times (k • d) (k • f); (fun h_1 ↦ h (Weave.memForward _d0 J h_1)) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (k • f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (k • d)) S (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (k • d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (k • f))) (atom_mul (k • d) (k • f))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (k • f)) (Weave.s_one F) S B (Weave.memBackward (k • f) B (q.stays hg hf)) (Weave.backward B S q.le)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (k • d)) S J J (Weave.memBackward (k • d) J e) (Weave.m_swap S J J (Local.prime q.point).2.1)))))
      · focus (rename_i _ri0 _ri1 _ri2 _; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.times (k • d) (k • f); (fun h ↦ h_1 (Weave.memForward _d0 J h)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (k • d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (k • f)) S (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (k • d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (k • f))) (atom_mul (k • d) (k • f))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (k • d)) (Weave.s_one F) S B (Weave.memBackward (k • d) B (q.stays hK hd)) (Weave.backward B S q.le)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (k • f)) S J J (Weave.memBackward (k • f) J (h k hk)) (Weave.m_swap S J J (Local.prime q.point).2.1)))))
  obtain ⟨t,ht,get,_⟩ := samples (Set.Finite.subset p.roll (Set.image_mono sub))
  obtain ⟨f,hf,hm,h⟩ := step t ht
  obtain ⟨c,hc,e⟩ := p.normalize (p.le hf) hm
  have hc := (mem_hush.mp hc).1
  refine ⟨c*f,p.box.mul_mem hc hf,e,fun g hg bad => ?_⟩
  obtain ⟨k,hk,eq⟩ := get ⟨hg,bad⟩
  rw [smul_mul', show g • f = k • f from congrFun eq ⟨f,hf⟩]
  focus (rename_i _ri0 _ri1 _ri2 _; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.times (g • c) (k • f); (fun h ↦ h_1 (Weave.memForward _d0 J h)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • c)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (k • f)) S (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • c)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (k • f))) (atom_mul (g • c) (k • f))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • c)) (Weave.s_one F) S B (Weave.memBackward (g • c) B (q.stays hg hc)) (Weave.backward B S q.le)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (k • f)) S J J (Weave.memBackward (k • f) J (h k hk)) (Weave.m_swap S J J (Local.prime q.point).2.1)))))

private lemma norm {L : Subgroup G} (hl : L ≤ H) (q : Perch H B S J)
    (hx : x ∈ B)
    (rest : ∀ ⦃g⦄, g ∈ L → g • x ≠ x → g • x - 1 ∈ J) :
    ∃ d ∈ B, d-1 ∈ J ∧ d*x ∈ hush L B := by
  obtain ⟨t,ht,h⟩ := quiet_product ((p.roll.mono hl le_rfl).orbit hx)
  have hh : (∏ y ∈ t, y) ∈ B ∧ (∏ y ∈ t, y)-1 ∈ J :=
    Finset.prod_induction _ (fun y => y ∈ B ∧ y-1 ∈ J)
      (fun _ _ a b => ⟨p.box.mul_mem a.1 b.1, mod1_mul q.point a.2 b.2⟩)
      ⟨p.box.one_mem,by focus (rename_i _ri0 _ _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (Weave.co F) (Weave.co F); (fun h_1 ↦ h (Weave.memForward _d0 J h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) J (Weave.s_zero F) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_zero F) (Weave.chordLoop (Weave.co F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.chord0 (Weave.co F) (Weave.co F)))) (Weave.m_zero (Weave.s_one F) J))))⟩ (by
        intro y hy
        obtain ⟨hn,g,hg,rfl⟩ := ht hy
        exact ⟨p.stays (hl hg) hx,rest hg hn⟩)
  refine ⟨_,hh.1,hh.2,mem_hush.mpr ⟨p.box.mul_mem hh.1 hx,?_⟩⟩
  rwa [mul_comm]

lemma conjugate (q : Perch H B S J) (hover : m ⊓ hush H B ≤ J) :
    ∃ g ∈ H, Sends g R S := by
  by_contra! no
  obtain ⟨f,hf,e,h⟩ := p.peak q
  have rest {g} (hg : g ∈ H) : g • (1-f) - 1 ∈ J := by
    rw [smul_sub,smul_one]
    focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.minus (Weave.co F) (g • f); let _d1 := Weave.minus _d0 (Weave.co F); (fun h ↦ h_1 (Weave.memForward _d1 J h)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • f)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • f)) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • f)) (Weave.chordSame _d0 (Weave.co F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • f)) (Weave.chord0 _d0 (Weave.co F)) (Weave.chordFlip (Weave.co F) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • f)) (Weave.chord1 (Weave.co F) (g • f)))))) (Weave.memBackward (g • f) J (h hg (no g hg))))))
  have hf' : 1-f ∈ B := sub_mem p.box.one_mem hf
  obtain ⟨d,hd,he,hush⟩ := p.norm le_rfl q hf' (fun _ hg _ => rest hg)
  have t := rest H.one_mem
  rw [one_smul] at t
  focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h ↦ have _d0 := @point F _ri0 G _ri1 _ri2 H B; have _d1 := Local.prime (_d0 q); have _d2 := Weave.backward (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) atom_one); have _d3 := Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)); let _d4 := Weave.minus f (Weave.co F); have _d5 := Weave.minus_eq f (Weave.co F); have _d6 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)); let _d7 := Weave.minus (Weave.co F) f; let _d8 := Weave.minus _d7 (Weave.co F); have _d9 := _d6 (Weave.s_one F) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d8)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d8)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d8)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (Weave.chordSame _d7 (Weave.co F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d8)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (Weave.chord0 _d7 (Weave.co F)) (Weave.chordFlip (Weave.co F) _d7 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (Weave.chord1 (Weave.co F) f))))) (Weave.memBackward _d8 J t); let _d10 := Weave.minus d (Weave.co F); have _d11 := Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)); let _d12 := Weave.s_inf m (Fiber.hush H B); have _d13 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)); have _d14 := Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)); have _d15 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)); let _d16 := Weave.times d _d7; (fun h ↦ _d1.3 (Weave.forward (Weave.s_one F) J h)) (Weave.m_pre (Weave.s_one F) (Weave.s_one F) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) _d2 (_d3 (Weave.s_one F) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.triangleY _d4 (Weave.co F) f _d5) _d9 (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) J (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) _d2 (_d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d10)) (Weave.triangleY _d10 (Weave.co F) d (Weave.minus_eq d (Weave.co F))) (_d11 J _d12 (Weave.m_meet (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) _d12 m (Fiber.hush H B) (Weave.ident _d12) (_d13 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) m R (_d13 (Weave.s_one F) R B (Weave.memBackward d B hd) (Weave.backward B R p.le)) (_d14 R m (_d15 R m m (Weave.memBackward _d4 m e) (Weave.m_swap R m m (Local.prime (_d0 p)).2.1)))) (_d11 (Fiber.hush H B) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d16)) (_d14 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d16)) (_d15 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d16)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.chordSame (Weave.co F) f (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.chord0 (Weave.co F) f) (Weave.chordFlip f (Weave.co F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.chord0 f (Weave.co F)))))) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d16)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d16)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7))) (atom_mul d _d7))))) (Weave.memBackward _d16 (Fiber.hush H B) hush))) (Weave.backward _d12 J hover)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d10)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) J J (Weave.memBackward _d10 J he) (_d14 J J (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) J J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.triangleX _d4 (Weave.co F) f _d5) (_d6 J J J _d9 (Weave.m_pre J J J S (Weave.backward J S _d1.2.2) _d1.2.1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) J J (Weave.s_one F) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) atom_one)) (Weave.m_swap J (Weave.s_one F) J (Weave.m_refl J)))))))))))))

private lemma beacon (hx : x ∈ R) :
    ∃ d ∈ hush (stop H R) B, d-1 ∈ m ∧ d*x ∈ B ∧
      ∀ ⦃g⦄, g ∈ H → g ∉ stop H R → g • d ∈ m := by
  obtain ⟨a,ha,hn,ax⟩ := p.clear hx
  obtain ⟨c,hc,e⟩ := p.normalize (p.le ha) hn
  obtain ⟨f,hf,s,h⟩ := p.peak p
  have hc := (mem_hush.mp hc).1
  have hca := p.box.mul_mem hc ha
  have hu := p.box.mul_mem hf hca
  have su := mod1_mul p.point s e
  obtain ⟨d,hd,t,k⟩ := p.norm stop_le p hu (fun g hg _ => by
    focus (rename_i _ri0 _ri1 _ri2 _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (g • (f * (c * a))); let _d1 := _d0 (Weave.co F); let _d2 := Weave.times f (Weave.times c a); let _d3 := _d0 _d2; let _d4 := Weave.minus _d2 (Weave.co F); have _d5 := Weave.chord0 (g • (f * (c * a))); (fun h_1 ↦ h (Weave.memForward _d1 m h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.chordThird (g • (f * (c * a))) _d2 (Weave.co F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (_d5 _d2) (Weave.chord0 _d2 (Weave.co F)) (_d5 (Weave.co F))) (Weave.memBackward _d3 m (echo p hg (p.le hu))) (Weave.memBackward _d4 m su)))))
  refine ⟨_,k,mod1_mul p.point t su,by focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.times f (Weave.times c a); let _d1 := Weave.times d _d0; let _d2 := Weave.times _d1 x; (fun h_1 ↦ h (Weave.memForward _d2 B h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one F) B (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x))) (atom_mul _d1 x)) (Weave.m_refl (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1))) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) B (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) B (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) B (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0))) (atom_mul d _d0)) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) B (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times c a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) B (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times c a))) (atom_mul f (Weave.times c a))) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times c a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) B (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c)) B (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times c a)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a))) (atom_mul c a)) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) B (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times a x)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times a x)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x))) (atom_mul a x)) (Weave.memBackward (Weave.times a x) B ax)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c)) B B B (Weave.memBackward c B hc) p.box.2)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) B B B (Weave.memBackward f B hf) p.box.2)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) B B B (Weave.memBackward d B hd) p.box.2)))))),fun g hg gn => ?_⟩
  rw [smul_mul', smul_mul' g f]
  focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.times (g • f) (g • (c * a)); let _d1 := Weave.times (g • d) _d0; have _d2 := p.stays hg; have _d3 := Weave.backward B R p.le; (fun h ↦ h_1 (Weave.memForward _d1 m h)) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • d)) m (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0))) (atom_mul (g • d) _d0)) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • (c * a))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • f)) R (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • (c * a)))) (atom_mul (g • f) (g • (c * a)))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • (c * a))) (Weave.s_one F) R B (Weave.memBackward (g • (c * a)) B (_d2 hca)) _d3) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • f)) R m m (Weave.memBackward (g • f) m (h hg fun q ↦ gn (stop_of p hg q))) (Weave.m_swap R m m (Local.prime p.point).2.1))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • d)) m m B (Weave.memBackward (g • d) B (_d2 hd)) (Weave.m_pre B m m R _d3 (Local.prime p.point).2.1)))))

lemma localize {I : Span F} (h : m ⊓ hush H B ≤ hush H B * I) :
    hush (stop H R) m ≤ hush (stop H R) R * I := by
  let L := stop H R
  let A := hush L R
  have loc : Local A (hush L m) := local_hush _ p.point
  have inc (v : Span F) : hush L v ≤ v := fun _ h => (mem_hush.mp h).1
  have hb : hush L B ≤ A := fun _ h => mem_hush.mpr
    ⟨p.le ((inc B) h),(mem_hush.mp h).2⟩
  have big : hush H B ≤ A := fun _ h => by
    obtain ⟨hx,q⟩ := mem_hush.mp h
    exact mem_hush.mpr ⟨p.le hx,fun _ hg => q (stop_le hg)⟩
  have split {a} (ha : a ∈ B) (ma : a ∈ m) (qa : Quiet L a)
      (good : ∀ ⦃g⦄, g ∈ H → g ∉ L → g • a - 1 ∈ m) :
      a ∈ A * I := by
    by_cases na : a = 0
    · focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (hush L R) I; (fun h_1 ↦ h (Weave.memForward a _d0 h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (Weave.s_one F) _d0 (Weave.s_zero F) (Weave.memBackward a (Weave.s_zero F) ((Weave.van_iff a).mpr na)) (Weave.m_zero (Weave.s_one F) _d0))))
    obtain ⟨d,hd,e,k⟩ := p.norm le_rfl p ha (fun g hg gn =>
      good hg (fun l => gn (qa l)))
    have hh := (mem_hush.mp (big k)).2
    have qd := hh.div qa
    rw [mul_div_cancel_right₀ _ na] at qd
    have hda := hb (mem_hush.mpr ⟨hd,qd⟩)
    focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul (hush L R) I; let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)); let _d2 := _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv d)); have _d3 := Local.prime p.point; have _d4 := Weave.m_pre (Weave.s_one F) (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.backward (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) atom_one)); let _d5 := Weave.minus d (Weave.co F); have _d6 := Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (Weave.triangleY _d5 (Weave.co F) d (Weave.minus_eq d (Weave.co F))); have _d7 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (Weave.s_one F); have _d8 := _d7 m; have _d9 := Weave.memBackward _d5 m e; let _d10 := _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)); let _d11 := Weave.s_inf m (hush H B); let _d12 := Weave.s_mul (hush H B) I; have _d13 := Weave.ident _d0; have _d14 := Weave.m_swap (hush L R) I _d0 _d13; (fun h ↦ h_1 (Weave.memForward a _d0 h)) (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) _d0 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) _d0 _d2 (Weave.backward (Weave.s_one F) _d2 (Weave.inv_ge d fun h ↦ (fun h ↦ (fun h ↦ _d3.3 (Weave.forward (Weave.s_one F) m h)) (_d4 (_d6 (_d8 (Weave.s_zero F) h (Weave.m_zero (Weave.s_one F) m)) _d9))) (Weave.memBackward d (Weave.s_zero F) ((Weave.van_iff d).mpr h)))) (Weave.m_prod _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) (Weave.ident _d2) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) _d10 (atom_mul d a)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) _d0 (hush L R) (Weave.memBackward (Weave.inv d) (hush L R) (Weave.local_inv (hush L R) (hush L m) d loc (Weave.memForward d (hush L R) (Weave.memBackward d (hush L R) hda)) fun h ↦ (fun h ↦ (fun h ↦ (fun h ↦ _d3.3 (Weave.forward (Weave.s_one F) m h)) (_d4 (_d6 h _d9))) (_d8 (hush L m) h (Weave.backward (hush L m) m (inc m)))) (Weave.memBackward d (hush L m) h))) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) (hush L R) _d0 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) (hush L R) _d0 _d11 (Weave.m_meet (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) (Weave.s_one F) _d11 m (hush H B) (Weave.ident _d11) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) R (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) _d10 (atom_mul d a)) (_d7 R B (Weave.memBackward d B hd) (Weave.backward B R p.le)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) R m m (Weave.memBackward a m ma) (Weave.m_swap R m m _d3.2.1))) (Weave.memBackward (Weave.times d a) (hush H B) k)) (Weave.m_pre _d11 (hush L R) _d0 _d12 (Weave.backward _d11 _d12 h) (Weave.m_pre _d12 (hush L R) _d0 _d0 (Weave.m_prod _d12 (Weave.s_one F) _d0 (hush H B) I (hush L R) (Weave.ident _d12) (Weave.backward (hush H B) (hush L R) big) _d14) (Weave.m_prod _d0 (hush L R) _d0 (hush L R) I (hush L R) _d13 (Local.prime loc).1.2 _d14)))))))))))
  intro x hx
  obtain ⟨mx,qx⟩ := mem_hush.mp hx
  obtain ⟨d,hd,e,dx,off⟩ := p.beacon (p.point.pocket.le mx)
  obtain ⟨b,qd⟩ := mem_hush.mp hd
  have split' {a} (ha : a ∈ B) (ma : a ∈ m) (qa : Quiet L a) :
      1 - d * (1-a) ∈ A * I := by
    refine split (by focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (Weave.co F) a; let _d1 := Weave.times d _d0; let _d2 := Weave.minus (Weave.co F) _d1; have _d3 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)); have _d4 := Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) atom_one); have _d5 := p.box; (fun h_1 ↦ h (Weave.memForward _d2 B h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one F) B (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.triangleX _d2 _d1 (Weave.co F) (Weave.minus_eq (Weave.co F) _d1)) (_d3 (Weave.s_one F) B (Weave.s_one F) _d4 (Weave.backward (Weave.s_one F) B _d5.1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) B (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) B (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0))) (atom_mul d _d0)) (Weave.memBackward d B b) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) B B (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (Weave.triangleX _d0 a (Weave.co F) (Weave.minus_eq (Weave.co F) a)) (_d3 B B (Weave.s_one F) _d4 (Weave.m_swap B (Weave.s_one F) B (Weave.m_refl B))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) B B B (Weave.memBackward a B ha) _d5.2))))))) ?_ (Quiet.one.sub (qd.mul (Quiet.one.sub qa))) ?_
    · rw [mul_sub, mul_one]; focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus d (Weave.times d a); let _d1 := Weave.minus (Weave.co F) _d0; let _d2 := Weave.minus d (Weave.co F); (fun h_1 ↦ h (Weave.memForward _d1 m h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) (Weave.chordThird (Weave.co F) d _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.chordFlip d (Weave.co F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.chord0 d (Weave.co F))) (Weave.chord1 d (Weave.times d a)) (Weave.chord0 (Weave.co F) _d0)) (Weave.memBackward _d2 m e) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) R (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d a)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a))) (atom_mul d a)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (Weave.s_one F) R B (Weave.memBackward d B b) (Weave.backward B R p.le)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) R m m (Weave.memBackward a m ma) (Weave.m_swap R m m (Local.prime p.point).2.1))))))
    intro g hg hn
    rw [smul_sub,smul_one,smul_mul']
    focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.times (g • d) (g • (OfNat.ofNat 1 - a)); let _d1 := Weave.minus (Weave.co F) _d0; let _d2 := Weave.minus _d1 (Weave.co F); (fun h_1 ↦ h (Weave.memForward _d2 m h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.chordSame _d1 (Weave.co F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.chord0 _d1 (Weave.co F)) (Weave.chordFlip (Weave.co F) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.chord1 (Weave.co F) _d0))))) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • (OfNat.ofNat 1 - a))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • d)) R (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • (OfNat.ofNat 1 - a)))) (atom_mul (g • d) (g • (OfNat.ofNat 1 - a)))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • (OfNat.ofNat 1 - a))) (Weave.s_one F) R B (Weave.memBackward (g • (OfNat.ofNat 1 - a)) B (p.stays hg (sub_mem (Box.one_mem p.box) ha))) (Weave.backward B R p.le)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g • d)) R m m (Weave.memBackward (g • d) m (off hg hn)) (Weave.m_swap R m m (Local.prime p.point).2.1))))))
  have h0 := split' (zero_mem _) (zero_mem _) (fun _ _ => smul_zero _)
  rw [sub_zero,mul_one] at h0
  have h1 := split' dx (by focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h ↦ (fun h_1 ↦ h (Weave.memForward (Weave.times d x) m h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d x)) (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d x)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x))) (atom_mul d x)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (Weave.s_one F) R B (Weave.memBackward d B b) (Weave.backward B R p.le)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R m m (Weave.memBackward x m mx) (Weave.m_swap R m m (Local.prime p.point).2.1)))))) (qd.mul qx)
  rw [mul_sub,mul_one, sub_sub_eq_add_sub, add_sub_right_comm] at h1
  change x ∈ A * I
  focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (hush L R) I; have _d1 := Weave.backward (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) atom_one); have _d2 := Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)); let _d3 := Weave.minus d (Weave.co F); have _d4 := Weave.triangleY _d3 (Weave.co F) d (Weave.minus_eq d (Weave.co F)); have _d5 := Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)); let _d6 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)); let _d7 := _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d8 := Weave.times d (Weave.times d x); let _d9 := Weave.minus (Weave.co F) d; let _d10 := Weave.plus _d9 _d8; have _d11 := Weave.memBackward _d9 _d0 h0; have _d12 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)); have _d13 := _d12 (Weave.s_one F) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.chordSame (Weave.co F) d (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.chord0 (Weave.co F) d) (Weave.chordFlip d (Weave.co F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.chord0 d (Weave.co F)))))) _d11; have _d14 := Weave.m_swap (hush L R); have _d15 := Local.prime loc; have _d16 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (hush L R) (hush L m) (hush L m) (Weave.memBackward x (hush L m) hx) (_d14 (hush L m) (hush L m) _d15.2.1); have _d17 := Weave.m_pre (hush L m); have _d18 := Weave.backward (hush L m) (hush L R) _d15.2.2; have _d19 := Weave.m_prod _d0; have _d20 := Weave.ident _d0; (fun h_1 ↦ h (Weave.memForward x _d0 h_1)) (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d0 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) _d1 (_d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) _d4 (_d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d x)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d x)) _d7 (atom_mul d x)) (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d x)) _d0 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d x)) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) _d1 (_d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d x)) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) _d4 (_d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d x)) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d8)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d8)) (_d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d x))) (atom_mul d (Weave.times d x))) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d8)) (Weave.s_one F) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d10)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (Weave.triangleY _d9 _d8 _d10 (Weave.plus_eq _d9 _d8)) (Weave.memBackward _d10 _d0 h1) _d11)) (_d12 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d x)) _d0 _d0 _d13 (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d x)) _d0 _d0 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d x)) _d0 _d0 (hush L m) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d x)) (Weave.s_one F) (hush L m) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (hush L R) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times d x)) _d7 (atom_mul d x)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (Weave.s_one F) (hush L R) (hush L B) (Weave.memBackward d (hush L B) hd) (Weave.backward (hush L B) (hush L R) hb)) _d16) (_d17 _d0 _d0 (hush L R) _d18 (Weave.m_swap _d0 (hush L R) _d0 (_d19 (hush L R) _d0 (hush L R) I (hush L R) _d20 _d15.1.2 (_d14 I _d0 _d20))))))))))) (_d12 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d0 _d0 _d13 (_d19 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d0 (hush L R) I (hush L m) _d20 (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (hush L R) (hush L m) _d16) (Weave.m_swap (hush L m) I _d0 (_d17 I _d0 (hush L R) _d18 _d20)))))))))

end Perch
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Motion -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

variable [FiberAPI]

variable {a : CX}

namespace Seat
variable (r : Seat q)

lemma push_pull (a : CX) : (r.push a⁻¹).push a = r :=
  Seat.ext (slide_slide_inv a r.w)

lemma pull_push (a : CX) : (r.push a).push a⁻¹ = r :=
  Seat.ext (slide_inv_slide a r.w)

lemma cusp (a : CX) : Cusp (r.push a).w ↔ Cusp r.w :=
  cusp_ride r.place a⁻¹

end Seat

variable {A E : Page q} {x : A.Point} {y : E.Point}

namespace Sends

lemma pull_seat (h : Sends a x.R y.R)
    {r} (e : E.land r = y) :
    A.land (r.push a⁻¹) = x := by
  subst y
  refine Page.land_eq fun f hx => (mem_disk (Seat.na _)).mpr ?_
  rw [Seat.push_inv_w]
  exact (mem_disk r.na).mp (E.land_i r (h hx))

lemma unique (h : Sends a x.R y.R)
    {z : A.Point} (k : Sends a z.R y.R) : x = z :=
  (h.pull_seat y.lands).symm.trans (k.pull_seat y.lands)

lemma pull_sail (h : Sends a x.R y.R) (g : a ∈ harbor q)
    {s} (i : y.On s) : x.On (s.push (inv_mem g)) :=
  ⟨Sail.cut _, fun f hx => (mem_disk (Sail.na _)).mpr
    ((s.push_inv g f).trans_le (y.cuts.bound i (h hx)))⟩

lemma m (h : Sends a x.R y.R) (g : a ∈ harbor q) :
    Sends a x.m y.m := by
  intro f hx
  have : a • f ∈ y.seat.P :=
    y.seat.push_pull a ▸
      (y.seat.push a⁻¹).push_P g (A.land_P _ (by rw [h.pull_seat y.lands]; exact hx))
  rw [← y.center]
  exact Span.mem_inf.mpr ⟨h (x.ring.pocket.le hx),this⟩

lemma reflect (h : Sends a x.R y.R) (g : a ∈ harbor q)
    {f} (hf : f ∈ x.R) : a • f ∈ y.m ↔ f ∈ x.m :=
  ⟨fun k => by
    by_contra n
    have := h.unit (show UnitAt x.R f by exact (Classical.byContradiction fun h ↦ have _d0 := Weave.memForward f x.1 (Weave.memBackward f x.1 hf); (fun h ↦ n (Weave.memForward f x.2 h)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (Weave.s_one X) x.2 (Weave.s_zero X) (Classical.byContradiction fun h_1 ↦ h (UnitAt.mk (fun h ↦ h_1 (Weave.memBackward f (Weave.s_zero X) ((Weave.van_iff f).mpr h))) _d0 (Weave.memForward (Weave.inv f) x.1 (Weave.memBackward (Weave.inv f) x.1 (Weave.local_inv x.1 x.2 f (Page.Point.ring x) _d0 fun h ↦ (fun h ↦ n (Weave.memForward f x.2 h)) (Weave.memBackward f x.2 h)))))) (Weave.m_zero (Weave.s_one X) x.2))))
    exact (Classical.byContradiction fun h ↦ have _d0 := Local.prime (Page.Point.ring y); let _d1 := Weave.inv (a • f); let _d2 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a • f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)); have _d3 := Weave.van_iff (a • f); have _d4 := Weave.memBackward (a • f); (fun h ↦ _d0.3 (Weave.forward (Weave.s_one X) y.2 h)) (Weave.m_pre (Weave.s_one X) (Weave.s_one X) y.2 _d2 (Weave.backward (Weave.s_one X) _d2 (Weave.inv_ge (a • f) fun h ↦ (fun h ↦ this.1 (_d3.mp (Weave.memForward (a • f) (Weave.s_zero X) h))) (_d4 (Weave.s_zero X) (_d3.mpr h)))) (Weave.m_prod _d2 (Weave.s_one X) y.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a • f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) y.2 (Weave.ident _d2) (_d4 y.2 k) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) y.2 y.2 y.1 (Weave.memBackward _d1 y.1 this.3) _d0.2.1)))),
   fun n => h.m g n⟩

end Sends

namespace Page.Point

variable {t : X}


def Clear (x : A.Point) : Prop := ∀ r, A.land r = x → ¬ Cusp r.w

lemma Clear.flake (c : x.Clear) {f} (hf : f ∈ A.F)
    (flake : Flake (v q) f) : UnitAt x.R f := by
  refine x.cuts.unit_iff.mpr ⟨flake.ne_zero,hf,fun w hw => ?_⟩
  rcases x.beam_cases hw with ⟨r,e,rfl⟩|⟨s,_,rfl⟩
  · exact flake.horiz _ r.place (c r e)
  exact s.flake flake

lemma Clear.unit (c : x.Clear) (p : BaseParam q t) : UnitAt x.R t :=
  c.flake (p.field A) p.sound

lemma cusp_m {r} (e : A.land r = x)
    (p : BaseParam q t) (h : r.w t < 1) : t ∈ x.m := by
  subst x
  have k := r.core h
  exact (A.land_m _ ((A.land_mem p).mpr (r.ring.pocket.le k))).mpr k

lemma cusp_param (c : ¬ x.Clear) : ∃ t, BaseParam q t ∧ t ∈ x.m := by
  unfold Clear at c
  push Not at c
  obtain ⟨r,e,k⟩ := c
  obtain ⟨t,p,h⟩ := (Passive.cusp_iff (pedestal q) r.place).mp k
  exact ⟨t,p,cusp_m e p h⟩

lemma Clear.motion (h : Sends a x.R y.R) (g : a ∈ harbor q)
    (F : Sends a A.F E.F) : x.Clear ↔ y.Clear := by
  constructor
  · exact fun c r e => (r.cusp a⁻¹).not.mp (c _ (h.pull_seat e))
  intro c
  by_contra n
  obtain ⟨t,p,m⟩ := cusp_param n
  have := c.flake (F (p.field A)) (p.sound.smul a)
  focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ have _d0 := Local.prime (ring y); let _d1 := Weave.inv (a • t); let _d2 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a • t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)); have _d3 := Weave.van_iff (a • t); have _d4 := Weave.memBackward (a • t); (fun h ↦ _d0.3 (Weave.forward (Weave.s_one X) y.2 h)) (Weave.m_pre (Weave.s_one X) (Weave.s_one X) y.2 _d2 (Weave.backward (Weave.s_one X) _d2 (Weave.inv_ge (a • t) fun h ↦ (fun h ↦ this.1 (_d3.mp (Weave.memForward (a • t) (Weave.s_zero X) h))) (_d4 (Weave.s_zero X) (_d3.mpr h)))) (Weave.m_prod _d2 (Weave.s_one X) y.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a • t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) y.2 (Weave.ident _d2) (_d4 y.2 (Sends.m h g m)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) y.2 y.2 y.1 (Weave.memBackward _d1 y.1 this.3) _d0.2.1)))))

lemma perch (p : BaseParam q t) (ht : t ∈ x.R) :
    Perch (deck (plinth q)) (A.B t) x.R x.m where
  box := A.boxB t
  le := x.chart_le ht
  point := x.ring
  stays := A.staysB p
  roll := A.rollsB _ _
  clear := fun _ => x.den p ht
  match_res _ hf := by
    obtain ⟨_,c,s,k⟩ := x.residue hf
    exact ⟨_, mem_hush.mpr ⟨A.O_B _ (A.snowO c s),fun _ h => Deck.const h _⟩,k⟩

lemma seat_send {r} (g : a ∈ harbor q) (e : E.land r = y)
    (d : A.land (r.push a⁻¹) = x) (p : BaseParam q t) (ht : t ∈ x.R)
    (h : Sends a (A.B t) y.R) :
    Sends a x.R y.R := by
  subst x
  subst y
  refine (perch p ht).extend (Point.ring _) h (fun f hf n m => n ?_)
  apply (A.land_m _ ((A.land _).chart_le ht hf)).mpr
  simpa only [inv_smul_smul] using r.push_P (inv_mem g) (E.land_P _ m)

lemma Clear.chart (c : y.Clear) (g : a ∈ harbor q)
    (F : Sends a A.F E.F) (p : BaseParam q t) :
    Sends a (A.B t) y.R := by
  have u := c.flake (F (p.field A)) (p.sound.smul a)
  intro f hf
  refine y.cuts.mem.mpr ⟨F (A.B_le _ hf),fun w hw => ?_⟩
  rw [← slide_inv]
  exact (A.mem_B.mp hf).2 _
    ⟨sky_slide hw.1 (inv_mem g),by rw [slide_inv]; exact y.cuts.bound hw u.mem⟩

lemma Clear.sends (c : y.Clear) (g : a ∈ harbor q)
    (F : Sends a A.F E.F) {r} (e : E.land r = y) :
    Sends a (A.land (r.push a⁻¹)).R y.R := by
  obtain ⟨_,p,t⟩ := (A.land (r.push a⁻¹)).chart
  exact seat_send g e rfl p t (c.chart g F p)



lemma Clear.by_power (c : y.Clear) (g : a ∈ harbor q)
    (F : Sends a A.F E.F)
    (le : x.R ≤ y.R) {s} (i : y.On s) {j k : ℕ} (hj : j ≠ 0)
    (law : ∀ f ∈ x.R, s.w ((a • f)^j - f^k) < 1) :
    Sends a x.R y.R := by
  obtain ⟨t,p,ht⟩ := x.chart
  have h := c.chart g F p
  refine (perch p ht).extend y.ring h ?_
  intro f hf n
  have fx := x.chart_le ht hf
  have small := y.small_mem i
    (show (a • f)^j - f^k ∈ y.R by exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.pow (a • f) j; let _d1 := Weave.minus _d0 (Weave.pow f k); have _d2 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one X); let _d3 := Weave.ghost (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a • f)) j; let _d4 := Weave.s_mul _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a • f)); let _d5 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a • f)) j; have _d6 := Weave.memBackward (a • f) y.1 (h hf); let _d7 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) k; (fun h ↦ h_1 (Weave.memForward _d1 y.1 h)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one X) y.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow f k)) (Weave.triangleX _d1 (Weave.pow f k) _d0 (Weave.minus_eq _d0 (Weave.pow f k))) (_d2 y.1 _d4 (_d2 _d4 _d5 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d5 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d5 (atom_pow (a • f) j))) (Weave.backward _d5 _d4 (Weave.splitLE (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a • f)) j (Classical.byContradiction fun h ↦ hj ((Weave.zeroNat j).mp fun h_2 ↦ h h_2))))) (Weave.m_prod' _d4 (Weave.s_one X) y.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a • f)) _d3 y.1 (Weave.ident _d4) _d6 (Weave.m_diag _d3 y.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a • f)) (Weave.ghostDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a • f)) j) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a • f)) y.1 y.1 y.1 _d6 (Local.prime (ring y)).1.2)))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow f k)) (Weave.s_one X) y.1 _d7 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow f k)) _d7 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow f k)) _d7 (atom_pow f k))) (Weave.m_swap (Weave.s_one X) _d7 y.1 (Weave.m_pre (Weave.s_one X) _d7 y.1 y.1 (Weave.backward (Weave.s_one X) y.1 (Local.prime (ring y)).1.1) (Weave.m_swap _d7 y.1 y.1 (Weave.m_diag _d7 y.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) k) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) y.1 y.1 x.1 (Weave.memBackward f x.1 fx) (Weave.m_pre x.1 y.1 y.1 y.1 (Weave.backward x.1 y.1 le) (Local.prime (ring y)).1.2))))))))))
    (law f fx)
  exact (Classical.byContradiction fun h_1 ↦ have _d0 := Local.prime (ring y); let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)); have _d2 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (Weave.s_one X); have _d3 := Weave.memBackward f x.1 fx; have _d4 := Weave.backward x.1 y.1 le; let _d5 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) k; let _d6 := Weave.pow (a • f) j; let _d7 := Weave.minus _d6 (Weave.pow f k); have _d8 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)) (Weave.s_one X); let _d9 := Weave.ghost (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a • f)) j; let _d10 := Weave.s_mul _d9 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a • f)); let _d11 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a • f)) j; have _d12 := Weave.memBackward (a • f); have _d13 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)); (fun h ↦ _d0.3 (Weave.forward (Weave.s_one X) y.2 h)) (Weave.m_pre (Weave.s_one X) (Weave.s_one X) y.2 _d1 (Weave.backward (Weave.s_one X) _d1 (Weave.inv_ge f fun h ↦ (fun h ↦ (fun h ↦ n (Weave.memForward f x.2 h)) (_d2 x.2 (Weave.s_zero X) h (Weave.m_zero (Weave.s_one X) x.2))) (Weave.memBackward f (Weave.s_zero X) ((Weave.van_iff f).mpr h)))) (Weave.m_prod _d1 (Weave.s_one X) y.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) y.2 (Weave.ident _d1) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) y.2 (Weave.prime_pow y.1 y.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) k _d0 (Weave.forward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) y.1 (_d2 y.1 x.1 _d3 _d4)) (Weave.forward _d5 y.2 (Weave.m_pre _d5 (Weave.s_one X) y.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow f k)) (Weave.backward _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow f k)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow f k)) _d5 (atom_pow f k))) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow f k)) (Weave.s_one X) y.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d7)) (Weave.triangleY _d7 (Weave.pow f k) _d6 (Weave.minus_eq _d6 (Weave.pow f k))) (_d8 y.2 _d10 (_d8 _d10 _d11 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)) _d11 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)) _d11 (atom_pow (a • f) j))) (Weave.backward _d11 _d10 (Weave.splitLE (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a • f)) j (Classical.byContradiction fun h ↦ hj ((Weave.zeroNat j).mp fun h_2 ↦ h h_2))))) (Weave.m_prod' _d10 (Weave.s_one X) y.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a • f)) _d9 y.2 (Weave.ident _d10) (Classical.byContradiction fun h ↦ h_1 fun h_2 ↦ h (_d12 y.2 h_2)) (Weave.m_diag _d9 y.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a • f)) (Weave.ghostDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a • f)) j) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a • f)) y.2 y.2 y.1 (_d12 y.1 (h hf)) _d0.2.1)))) (Weave.memBackward _d7 y.2 small)))))) (_d13 y.2 y.2 y.1 (_d13 (Weave.s_one X) y.1 x.1 (Weave.memBackward (Weave.inv f) x.1 (Weave.local_inv x.1 x.2 f (ring x) (Weave.memForward f x.1 _d3) fun h ↦ (fun h ↦ n (Weave.memForward f x.2 h)) (Weave.memBackward f x.2 h))) _d4) _d0.2.1))))

end Page.Point

namespace Deck
open Page
variable (d : a ∈ deck (plinth q))
include d

lemma sends (A : Page q) (r : Seat q) :
    Sends a (A.land r).R (A.land (r.push a)).R := by
  obtain ⟨t,p,ht⟩ := r.param
  have u := r.push_D (in_harbor d) ht
  rw [p.quiet d] at u
  exact Point.seat_send (in_harbor d) rfl (by rw [r.pull_push]) p
    ((A.land_mem p).mpr ht)
    (fun _ h => (A.land _).chart_le ((A.land_mem p).mpr u) (A.staysB p d h))

lemma inverse {z : A.Point} (h : Sends a x.R z.R) :
    Sends a⁻¹ z.R x.R := by
  have k := sends (inv_mem d) A z.seat
  rwa [z.lands,h.pull_seat z.lands] at k

lemma sends_some (x : A.Point) : ∃ z : A.Point, Sends a x.R z.R :=
  ⟨_, by simpa only [x.lands] using sends d A x.seat⟩

lemma mem_stop_of (h : Sends a x.R x.R) :
    a ∈ stop (deck (plinth q)) x.R := ⟨d,h,inverse d h⟩

end Deck

namespace Page

open Filter



lemma raise (g : a ∈ harbor q) (A : Page q) :
    ∀ᶠ E : Page q in atTop, Sends a A.F E.F := by
  have p := axis_param q
  obtain ⟨u,fin⟩ := (A.smallB p).fg
  obtain ⟨s,hs,k⟩ := A.toTerrace.small
  have evu : ∀ᶠ E : Page q in atTop, ∀ x ∈ u, a • x ∈ E.F :=
    (eventually_all_finset u).mpr fun _ _ => eventual _ _
  have evs : ∀ᶠ E : Page q in atTop, ∀ c ∈ s, a • constX c ∈ E.F :=
    (eventually_all_finite hs).mpr fun _ _ => eventual _ _
  filter_upwards [evu,evs,eventual q (a • axis q)] with E U S T
  let K := (fiber E.M E.K).comap (companion a)
  let R := subfield K
  have safe : Safe R := safe_subfield _
  have mem {x} : x ∈ R ↔ a • x ∈ E.F := mem_subfield.trans E.mem_F.symm
  have s' : snow q ≤ K.comap constX := by
    obtain ⟨τ,e⟩ := mem_harbor.mp g
    intro c hc
    change a • constX c ∈ fiber E.M E.K
    rw [smul_constX,constX_mem_fiber,← e]
    exact E.snow_le (rise_mem_snow _ _ hc)
  have cst : A.K ≤ K.comap constX := by
    rw [k]
    exact sup_le s' (Subfield.closure_le.mpr fun c h => E.mem_F.mp (S c h))
  have o : A.O ≤ R := by
    intro x hx
    obtain ⟨_,h,rfl⟩ := A.mem_C.mp (A.integers.le hx)
    exact mem_subfield.mpr (cst h)
  have le := (A.boxO.adj_le safe.box).mpr ⟨o,mem.mpr T⟩
  have ul : hull u ≤ R := hull_le.mpr fun x h => mem.mpr (U x h)
  have field : A.F ≤ R := by
    rw [← (A.cutsB p).field, (A.boxB _).frac_le safe]
    rw [← fin]; exact Span.mul_le.mpr fun _ _ ha hb => safe.box.mul_mem (le ha) (ul hb)
  exact fun _ h => mem.mp (field h)

end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


