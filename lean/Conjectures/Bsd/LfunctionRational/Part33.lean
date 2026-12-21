import Conjectures.Bsd.LfunctionRational.Part32

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Point -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

variable {t : X}

variable [FiberAPI]

lemma tip_integral {c} (h : c ∈ tips (plinth q)) :
    c ∈ snow q ∧ v q c ≤ 1 := by
  refine ⟨Passive.tips_mem (pedestal q) (roots_away (tame_plinth q)) h,?_⟩
  by_cases n : c = 0
  · simp [n]
  simpa only [sub_zero] using (Passive.tips_diff (pedestal q) (reduces q)
    (tame_plinth q) h (Passive.tips_zero (pedestal q)) n).le

lemma BaseParam.forms (p : BaseParam q t) :
    t = (axis q)⁻¹ ∨ ∃ c ∈ snow q, v q c ≤ 1 ∧ t = axis q - constX c :=
  p.imp_right fun ⟨_,h,e⟩ => ⟨_,(tip_integral h).1,(tip_integral h).2,e⟩

lemma Seat.param (r : Seat q) : ∃ t, BaseParam q t ∧ t ∈ r.D := by
  rcases r.either (axis q) with h | h
  · exact ⟨_,axis_param q,h⟩
  exact ⟨_,inverse_axis q,r.ring.pocket.le h⟩

namespace Page

variable {A : Page q} {R M : Span X} {r s : Seat q}

structure Reads (A : Page q) (R M : Span X) : Prop where
  ring : Local R M
  pair : axis q ∈ R ∨ (axis q)⁻¹ ∈ R
  cuts : Cuts (beams q R) A.F R

namespace Reads

variable (h : A.Reads R M)
include h

lemma constants : A.O ≤ R :=
  fun _ x => h.cuts.mem.mpr ⟨A.O_le x,fun _ b => sky_const b.1 _ x⟩

lemma specialize (i : R ≤ disk r.w) : M ≤ r.P :=
  r.specialize h.ring h.constants i

lemma captures (i : R ≤ disk r.w) (p : BaseParam q t) (td : t ∈ r.D) :
    t ∈ R := by
  have spe := h.specialize i
  have pair := h.pair
  have rng := h.ring
  have nz := (axis_param q).ne
  have d := r.ring
  rcases p.forms with e | ⟨c,cx,cv,e⟩
  · subst t
    exact (Classical.byContradiction fun h ↦ have _d0 := Local.prime d; let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (axis q)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (axis q))); have _d2 := Weave.memBackward (Weave.inv (axis q)); have _d3 := _d2 R; (fun h ↦ _d0.3 (Weave.forward (Weave.s_one X) r.P h)) (Weave.m_pre (Weave.s_one X) (Weave.s_one X) r.P _d1 (Weave.backward (Weave.s_one X) _d1 (Weave.inv_ge (axis q) fun h ↦ (fun h ↦ nz ((Weave.van_iff (axis q)).mp (Weave.memForward (axis q) (Weave.s_zero X) h))) (Weave.memBackward (axis q) (Weave.s_zero X) ((Weave.van_iff (axis q)).mpr h)))) (Weave.m_prod _d1 (Weave.s_one X) r.P (OAI.NumberTheory.RankCircuits.XL.Silk.atom (axis q)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (axis q))) r.P (Weave.ident _d1) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (axis q)) (Weave.s_one X) r.P M (Classical.byContradiction fun h_1 ↦ (fun h_2 ↦ h (Weave.memForward (Weave.inv (axis q)) R h_2)) (_d3 (Weave.local_inv R M (axis q) rng (Weave.memForward (axis q) R (Weave.memBackward (axis q) R (Weave.select (Weave.s_mem (axis q) R) (Weave.s_mem (Weave.inv (axis q)) R) pair fun h_2 ↦ (fun h_3 ↦ h (Weave.memForward (Weave.inv (axis q)) R h_3)) (_d3 h_2)))) fun h ↦ h_1 (Weave.memBackward (axis q) M h)))) (Weave.backward M r.P spe)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (axis q))) r.P r.P r.D (_d2 r.D td) _d0.2.1))))
  subst t
  focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.minus (axis q) (DFunLike.coe constX c); have _d1 := Weave.minus_eq (axis q) (DFunLike.coe constX c); have _d2 := Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one X) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (axis q)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe constX c)) (Weave.triangleX _d0 (DFunLike.coe constX c) (axis q) _d1); have _d3 := Local.prime d; have _d4 := Weave.m_pre (Weave.s_one X) (Weave.s_one X); let _d5 := Weave.inv (Weave.inv (axis q)); let _d6 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (axis q))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)); let _d7 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (axis q)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (axis q))); have _d8 := Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (axis q)) (Weave.s_one X); let _d9 := Weave.minus _d5 (axis q); have _d10 := Weave.minus_eq _d5 (axis q); have _d11 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (Weave.s_one X); have _d12 := Weave.memBackward _d9 (Weave.s_zero X) ((Weave.van_iff _d9).mpr ((Weave.eqEl _d5 (axis q)).mpr (inv_inv (axis q)))); have _d13 := Weave.ident _d6; have _d14 := Weave.memBackward (DFunLike.coe constX c); have _d15 := Weave.memBackward (Weave.inv (axis q)); have _d16 := _d14 R (constants h (Terrace.snowO A.toTerrace cx cv)); (fun h ↦ h_1 (Weave.memForward _d0 R h)) (_d2 (Weave.memBackward (axis q) R (Weave.select (Weave.s_mem (axis q) R) (Weave.s_mem (Weave.inv (axis q)) R) pair fun h ↦ (fun h ↦ (fun h ↦ h_1 (Weave.memForward _d0 R h)) (_d2 (Weave.memBackward (axis q) R (Weave.local_inv' R M (axis q) rng (Weave.memForward (Weave.inv (axis q)) R h) fun h ↦ (fun h ↦ (fun h ↦ _d3.3 (Weave.forward (Weave.s_one X) r.P h)) (_d4 r.P _d6 (_d4 _d6 _d7 (Weave.backward (Weave.s_one X) _d7 (Weave.inv_ge (axis q) fun h ↦ (fun h ↦ nz ((Weave.van_iff (axis q)).mp (Weave.memForward (axis q) (Weave.s_zero X) h))) (Weave.memBackward (axis q) (Weave.s_zero X) ((Weave.van_iff (axis q)).mpr h)))) (Weave.m_prod _d7 (Weave.s_one X) _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (axis q)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (axis q))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (Weave.ident _d7) (_d8 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (Weave.triangleY _d9 (axis q) _d5 _d10) (Weave.m_refl (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5))) (_d11 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (Weave.s_zero X) _d12 (Weave.m_zero (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5))))) _d13)) (Weave.m_prod _d6 (Weave.s_one X) r.P (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (axis q))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) M _d13 h (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) M r.P r.D (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (Weave.s_one X) r.D (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (axis q)) (Weave.triangleZ _d9 (axis q) _d5 _d10) (_d11 r.D (Weave.s_zero X) _d12 (Weave.m_zero (Weave.s_one X) r.D)) (_d8 r.D (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe constX c)) (Weave.triangleZ _d0 (DFunLike.coe constX c) (axis q) _d1) (Weave.memBackward _d0 r.D td) (_d14 r.D ((Seat.Dconst r).mpr cv)))) (Weave.m_swap M r.D r.P (Weave.m_pre M r.D r.P r.P (Weave.backward M r.P spe) (Weave.m_swap r.D r.P r.P _d3.2.1))))))) (_d15 M h))) _d16)) (_d15 R h))) _d16)))

lemma chart_le (tR : t ∈ R) : A.B t ≤ R :=
  fun _ b => h.cuts.mem.mpr ⟨A.B_le _ b,fun _ w =>
    (A.mem_B.mp b).2 _ ⟨w.1,h.cuts.bound w tR⟩⟩

end Reads

lemma reads_loc (p : BaseParam q t) {I} (g : PrimeAt (A.B t) I) :
    A.Reads (loc (A.B t) I) (loc (A.B t) I * I) where
  ring := g.local_loc
  cuts := A.cuts_beams (U := incident (roof q t) (surround (A.B t) I)) (fun _ w => w.1.1) ((A.cutsB p).loc g)
  pair := by
    rcases p.forms with e | ⟨c,h,k,e⟩
    · exact .inr (g.le_loc (show (axis q)⁻¹ ∈ A.B t by rw [← e]; exact A.t_B p))
    refine .inl (g.le_loc ?_)
    focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.minus (axis q) (DFunLike.coe constX c); let _d1 := Weave.minus t _d0; (fun h ↦ h_1 (Weave.memForward (axis q) (A.B t) h)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (axis q)) (Weave.s_one X) (A.B t) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe constX c)) (Weave.triangleZ _d0 (DFunLike.coe constX c) (axis q) (Weave.minus_eq (axis q) (DFunLike.coe constX c))) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one X) (A.B t) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.triangleY _d1 _d0 t (Weave.minus_eq t _d0)) (Weave.memBackward t (A.B t) (t_B A p)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one X) (A.B t) (Weave.s_zero X) (Weave.memBackward _d1 (Weave.s_zero X) ((Weave.van_iff _d1).mpr ((Weave.eqEl t _d0).mpr e))) (Weave.m_zero (Weave.s_one X) (A.B t)))) (Weave.memBackward (DFunLike.coe constX c) (A.B t) (O_B A t (Terrace.snowO A.toTerrace h k))))))


structure Point (A : Page q) where
  R : Span X
  m : Span X
  reads : A.Reads R m
  spec : ∃ r : Seat q, R ≤ disk r.w ∧
    ∀ ⦃S N⦄, A.Reads S N → S ≤ disk r.w → R ≤ S

namespace Point

variable {x y : A.Point}

omit [FiberAPI] in
lemma ring (x : A.Point) : Local x.R x.m := x.reads.ring

omit [FiberAPI] in
lemma ext (e : x.R = y.R) : x = y := by
  have x' := e ▸ x.ring
  have y' := y.ring
  have d := le_antisymm (y'.closed x'.pocket x'.proper) (x'.closed y'.pocket y'.proper)
  cases x; cases y; cases e; cases d; rfl

omit [FiberAPI] in
lemma eq (h : x.R ≤ y.R) : x = y := by
  obtain ⟨_,i,g⟩ := y.spec
  exact ext (le_antisymm h (g x.reads (h.trans i)))

end Point

lemma center_prime (A : Page q) (p : BaseParam q t) (td : t ∈ r.D) :
    PrimeAt (A.B t) (A.B t ⊓ r.P) :=
  r.ring.prime.contract (A.boxB _) (A.seatB p td)


lemma localized (A : Page q) (p : BaseParam q t) (td : t ∈ r.D) :
    ∃ x : A.Point, x.R = loc (A.B t) (A.B t ⊓ r.P) ∧
      x.R ≤ r.D ∧ x.R ≤ disk r.w ∧
      ∀ ⦃S N⦄, A.Reads S N → S ≤ disk r.w → x.R ≤ S := by
  let L := loc (A.B t) (A.B t ⊓ r.P)
  have g := A.center_prime p td
  have d : L ≤ r.D := (g.loc_le_local r.ring).mpr ⟨A.seatB p td,le_rfl⟩
  have i : L ≤ disk r.w :=
    fun _ h => (mem_disk r.na).mpr (r.bound (d h))
  have least : ∀ ⦃S N⦄, A.Reads S N → S ≤ disk r.w → L ≤ S :=
    fun _ _ b j => (g.loc_le_local b.ring).mpr
      ⟨b.chart_le (b.captures j p td),inf_le_inf le_rfl (b.specialize j)⟩
  exact ⟨⟨_,_,reads_loc p g,r,i,least⟩,rfl,d,i,least⟩

lemma landing (A : Page q) (r : Seat q) :
    ∃ x : A.Point, x.R ≤ r.D ∧ x.R ≤ disk r.w ∧
      ∀ ⦃S N⦄, A.Reads S N → S ≤ disk r.w → x.R ≤ S := by

  obtain ⟨_,p,td⟩ := r.param
  obtain ⟨x,_,h⟩ := A.localized p td
  exact ⟨x,h⟩


def land (A : Page q) (r : Seat q) := stopDelta (A.landing r).choose

lemma land_spec (A : Page q) (r : Seat q) :
    (A.land r).R ≤ r.D ∧ (A.land r).R ≤ disk r.w ∧
      ∀ ⦃S N⦄, A.Reads S N → S ≤ disk r.w → (A.land r).R ≤ S := by
  rw [land,stopDelta_eq]; exact (A.landing r).choose_spec

lemma land_D (A : Page q) (r : Seat q) : (A.land r).R ≤ r.D := (A.land_spec r).1

lemma land_i (A : Page q) (r : Seat q) : (A.land r).R ≤ disk r.w := (A.land_spec r).2.1

lemma land_P (A : Page q) (r : Seat q) : (A.land r).m ≤ r.P :=
  (A.land r).reads.specialize (A.land_i r)

lemma Reads.least (h : A.Reads R M) (i : R ≤ disk r.w) : (A.land r).R ≤ R :=
  (A.land_spec r).2.2 h i

lemma land_eq {x : A.Point} (i : x.R ≤ disk r.w) : A.land r = x :=
  Point.eq (x.reads.least i)

lemma Reads.single (h : A.Reads R M) (i : R ≤ disk r.w) (j : R ≤ disk s.w) :
    A.land r = A.land s := land_eq ((h.least j).trans i)

lemma land_loc (A : Page q) (p : BaseParam q t) (td : t ∈ r.D) :
    (A.land r).R = loc (A.B t) (A.B t ⊓ r.P) := by
  obtain ⟨x,e,_,i,_⟩ := A.localized p td
  rw [land_eq i]
  exact e

lemma land_mem (A : Page q) (p : BaseParam q t) :
    t ∈ (A.land r).R ↔ t ∈ r.D :=
  ⟨fun h => A.land_D r h, (A.land r).reads.captures (A.land_i r) p⟩

lemma land_m (A : Page q) (r : Seat q) {f} (h : f ∈ (A.land r).R) :
    f ∈ (A.land r).m ↔ f ∈ r.P := by
  focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ have _d0 := Local.prime (Seat.ring r); let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)); have _d2 := Iff.intro; have _d3 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (Weave.s_one X); (fun h ↦ _d0.3 (Weave.forward (Weave.s_one X) r.P h)) (Weave.m_pre (Weave.s_one X) (Weave.s_one X) r.P _d1 (Weave.backward (Weave.s_one X) _d1 (Weave.inv_ge f fun h ↦ (fun h ↦ (fun h ↦ (fun h_2 ↦ (fun h_3 ↦ h_1 (_d2 h_3 (Weave.imp2 (Weave.s_mem f r.P) (Weave.s_mem f (A.land r).2) (Weave.memForward f (A.land r).2 h)))) (Weave.imp2 (Weave.s_mem f (A.land r).2) (Weave.s_mem f r.P) (Weave.memForward f r.P h_2))) (_d3 r.P (A.land r).2 h (Weave.backward (A.land r).2 r.P (land_P A r)))) (_d3 (A.land r).2 (Weave.s_zero X) h (Weave.m_zero (Weave.s_one X) (A.land r).2))) (Weave.memBackward f (Weave.s_zero X) ((Weave.van_iff f).mpr h)))) (Weave.m_prod _d1 (Weave.s_one X) r.P (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) r.P (Weave.ident _d1) (Classical.byContradiction fun h ↦ (fun h ↦ h_1 (_d2 (Weave.imp1 (Weave.s_mem f (A.land r).2) (Weave.s_mem f r.P) fun h ↦ (fun h ↦ (fun h_2 ↦ (fun h_3 ↦ h_1 (_d2 h_3 (Weave.imp2 (Weave.s_mem f r.P) (Weave.s_mem f (A.land r).2) (Weave.memForward f (A.land r).2 h)))) (Weave.imp2 (Weave.s_mem f (A.land r).2) (Weave.s_mem f r.P) (Weave.memForward f r.P h_2))) (_d3 r.P (A.land r).2 h (Weave.backward (A.land r).2 r.P (land_P A r)))) (Weave.memBackward f (A.land r).2 h)) h)) (Weave.imp1 (Weave.s_mem f r.P) (Weave.s_mem f (A.land r).2) fun h_2 ↦ h (Weave.memBackward f r.P h_2))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) r.P r.P (A.land r).1 (Weave.memBackward (Weave.inv f) (A.land r).1 (Weave.local_inv (A.land r).1 (A.land r).2 f (Point.ring (A.land r)) (Weave.memForward f (A.land r).1 (Weave.memBackward f (A.land r).1 h)) fun h ↦ (fun h ↦ (fun h_2 ↦ (fun h_3 ↦ h_1 (_d2 h_3 (Weave.imp2 (Weave.s_mem f r.P) (Weave.s_mem f (A.land r).2) (Weave.memForward f (A.land r).2 h)))) (Weave.imp2 (Weave.s_mem f (A.land r).2) (Weave.s_mem f r.P) (Weave.memForward f r.P h_2))) (_d3 r.P (A.land r).2 h (Weave.backward (A.land r).2 r.P (land_P A r)))) (Weave.memBackward f (A.land r).2 h))) (Weave.m_pre (A.land r).1 r.P r.P r.D (Weave.backward (A.land r).1 r.D (land_D A r)) _d0.2.1))))))

lemma mono_land {B : Page q} (h : A ≤ B) (r : Seat q) :
    (A.land r).R ≤ (B.land r).R := by
  obtain ⟨_,p,td⟩ := r.param
  rw [A.land_loc p td]
  exact ((A.center_prime p td).loc_le_local (B.land r).ring).mpr
    ⟨(mono_B h _).trans ((B.land r).reads.chart_le ((B.land_mem p).mpr td)),
      inf_le_inf le_rfl (B.land_P r)⟩

lemma mono_m {B : Page q} (h : A ≤ B) (r : Seat q) :
    (A.land r).m ≤ (B.land r).m :=
  fun _ f => (B.land_m r (mono_land h r ((A.land r).ring.pocket.le f))).mpr (A.land_P r f)

namespace Point

variable (x : A.Point) {f : X}

def seat := stopDelta x.spec.choose

lemma lands : A.land x.seat = x := by
  apply land_eq
  rw [seat,stopDelta_eq]
  exact x.spec.choose_spec.1

lemma refines : x.R ≤ x.seat.D := by
  simpa only [x.lands] using A.land_D x.seat

lemma center : x.R ⊓ x.seat.P = x.m := by
  have k := A.land_P x.seat
  rw [x.lands] at k
  apply le_antisymm
  · intro f
    focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ have _d0 := Local.prime (Seat.ring x.seat); let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)); let _d2 := Weave.s_inf x.1 x.seat.P; have _d3 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (Weave.s_one X); have _d4 := Classical.byContradiction fun h_1 ↦ h (Weave.imp1 (Weave.s_mem f _d2) (Weave.s_mem f x.2) fun h ↦ h_1 (Weave.memBackward f _d2 h)); have _d5 := Weave.backward _d2; (fun h ↦ _d0.3 (Weave.forward (Weave.s_one X) x.seat.P h)) (Weave.m_pre (Weave.s_one X) (Weave.s_one X) x.seat.P _d1 (Weave.backward (Weave.s_one X) _d1 (Weave.inv_ge f fun h_1 ↦ (fun h_2 ↦ (fun h_3 ↦ h (Weave.imp2 (Weave.s_mem f _d2) (Weave.s_mem f x.2) (Weave.memForward f x.2 h_3))) (_d3 x.2 (Weave.s_zero X) h_2 (Weave.m_zero (Weave.s_one X) x.2))) (Weave.memBackward f (Weave.s_zero X) ((Weave.van_iff f).mpr h_1)))) (Weave.m_prod _d1 (Weave.s_one X) x.seat.P (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) x.seat.P (Weave.ident _d1) (_d3 x.seat.P _d2 _d4 (_d5 x.seat.P (Weave.infRight x.1 x.seat.P))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) x.seat.P x.seat.P x.1 (Weave.memBackward (Weave.inv f) x.1 (Weave.local_inv x.1 x.2 f (ring x) (Weave.memForward f x.1 (_d3 x.1 _d2 _d4 (_d5 x.1 (Weave.infLeft x.1 x.seat.P)))) fun h_1 ↦ (fun h_2 ↦ h (Weave.imp2 (Weave.s_mem f _d2) (Weave.s_mem f x.2) (Weave.memForward f x.2 h_2))) (Weave.memBackward f x.2 h_1))) (Weave.m_pre x.1 x.seat.P x.seat.P x.seat.D (Weave.backward x.1 x.seat.D (refines x)) _d0.2.1))))))
  exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_inf x.1 x.seat.P; (fun h_1 ↦ h (Weave.forward x.2 _d0 h_1)) (Weave.m_meet x.2 (Weave.s_one X) _d0 x.1 x.seat.P (Weave.ident _d0) (Weave.backward x.2 x.1 (Local.prime (ring x)).2.2) (Weave.backward x.2 x.seat.P k)))

omit [FiberAPI] in
lemma cuts : Cuts (beams q x.R) A.F x.R := x.reads.cuts

omit [FiberAPI] in
lemma le : x.R ≤ A.F := x.cuts.le

lemma constants : A.O ≤ x.R := x.reads.constants

lemma z : A.z ∈ x.m := by
  rw [← x.center,Span.mem_inf]
  exact ⟨x.constants A.integers.rz,x.seat.zP _⟩

lemma kit : Local x.R x.m ∧ A.z ≠ 0 ∧ A.z ∈ x.m ∧
    A.O ≤ x.R ∧ x.R ≤ A.F ∧ Box A.O ∧ Safe A.F :=
  ⟨x.ring,A.nz,x.z,x.constants,x.le,A.boxO,A.safe⟩

lemma chart_le (h : t ∈ x.R) : A.B t ≤ x.R := x.reads.chart_le h

lemma chart : ∃ t, BaseParam q t ∧ t ∈ x.R :=
  x.reads.pair.elim (fun h => ⟨_,axis_param q,h⟩) (fun h => ⟨_,inverse_axis q,h⟩)

lemma prime (h : t ∈ x.R) : PrimeAt (A.B t) (A.B t ⊓ x.m) :=
  x.ring.prime.contract (A.boxB _) (x.chart_le h)

lemma localize (p : BaseParam q t) (h : t ∈ x.R) :
    x.R = loc (A.B t) (A.B t ⊓ x.m) := by
  have e := A.land_loc p (x.refines h)
  have k : A.B t ⊓ x.seat.P = A.B t ⊓ x.m := by rw [← x.center]; focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_inf (A.B t); let _d1 := _d0 x.seat.P; let _d2 := Weave.s_inf x.1 x.seat.P; let _d3 := _d0 _d2; have _d4 := Weave.backward _d3; have _d5 := Weave.infLeft (A.B t); have _d6 := Weave.infRight (A.B t); have _d7 := Weave.m_meet _d1 (Weave.s_one X); have _d8 := Weave.backward _d1; have _d9 := _d8 (A.B t) (_d5 x.seat.P); (fun h ↦ h_1 (Weave.eqSpan _d1 _d3 (Weave.forward _d1 _d3 h) (Weave.forward _d3 _d1 (Weave.m_meet _d3 (Weave.s_one X) _d1 (A.B t) x.seat.P (Weave.ident _d1) (_d4 (A.B t) (_d5 _d2)) (Weave.m_pre _d3 (Weave.s_one X) x.seat.P _d2 (_d4 _d2 (_d6 _d2)) (Weave.backward _d2 x.seat.P (Weave.infRight x.1 x.seat.P))))))) (_d7 _d3 (A.B t) _d2 (Weave.ident _d3) _d9 (_d7 _d2 x.1 x.seat.P (Weave.ident _d2) (Weave.m_pre _d1 (Weave.s_one X) x.1 (A.B t) _d9 (Weave.backward (A.B t) x.1 (chart_le x h))) (_d8 x.seat.P (_d6 x.seat.P))))))
  rwa [x.lands,k] at e

lemma den (p : BaseParam q t) (h : t ∈ x.R) (hf : f ∈ x.R) :
    ∃ d ∈ A.B t, d ∉ x.m ∧ d*f ∈ A.B t := by
  rw [x.localize p h,(x.prime h).mem_loc] at hf
  obtain ⟨d,b,n,c⟩ := hf
  exact ⟨_,b,by exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_inf (A.B t) x.2; (fun h ↦ n (Weave.memForward d _d0 h)) (Weave.m_meet (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d)) (Weave.s_one X) _d0 (A.B t) x.2 (Weave.ident _d0) (Weave.memBackward d (A.B t) b) (Classical.byContradiction fun h_1 ↦ h fun h ↦ h_1 (Weave.memBackward d x.2 h)))),c⟩

lemma noeth : Noeth x.R x.R := by
  obtain ⟨_,p,h⟩ := x.chart
  rw [x.localize p h]
  exact (A.noethB p).loc_self (x.prime h)

lemma integral {c} (h : c ∈ snow q) (s : v q c ≤ 1) : constX c ∈ x.R :=
  x.constants (A.snowO h s)

lemma residue (hf : f ∈ x.R) :
    ∃ c ∈ snow q, v q c ≤ 1 ∧ f - constX c ∈ x.m := by
  obtain ⟨c,h,s,e⟩ := x.seat.residue (x.refines hf)
  rw [← x.center]
  exact ⟨_,h,s,by focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.minus f (DFunLike.coe constX c); let _d1 := Weave.s_inf x.1 x.seat.P; (fun h ↦ h_1 (Weave.memForward _d0 _d1 h)) (Weave.m_meet (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one X) _d1 x.1 x.seat.P (Weave.ident _d1) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one X) x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe constX c)) (Weave.triangleX _d0 (DFunLike.coe constX c) f (Weave.minus_eq f (DFunLike.coe constX c))) (Weave.memBackward f x.1 hf) (Weave.memBackward (DFunLike.coe constX c) x.1 (integral x h s))) (Weave.memBackward _d0 x.seat.P e))))⟩

lemma const_small {c} (h : c ∈ A.K) : constX c ∈ x.m ↔ v q c < 1 := by
  rw [← x.center,Span.mem_inf,x.seat.Pconst]
  exact and_iff_right_of_imp (fun g => x.constants (A.integral h g.le))


def On (s : Sail q) : Prop := s.w ∈ beams q x.R

omit [FiberAPI] in
lemma on_panel (s) : x.On s ↔ x.R ≤ (A.panel s).W := by
  rw [On,beams,Set.mem_ofPred, and_iff_right s.cut,A.panel_W]
  exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_inf A.F (disk s.w); have _d1 := Iff.intro; (fun h_1 ↦ (fun h_2 ↦ (fun h_3 ↦ h (_d1 h_3 (Weave.imp2 (Weave.s_le x.1 _d0) (Weave.s_le x.1 (disk s.w)) (Weave.forward x.1 (disk s.w) h_1)))) (Weave.imp2 (Weave.s_le x.1 (disk s.w)) (Weave.s_le x.1 _d0) (Weave.forward x.1 _d0 h_2))) (Weave.m_meet x.1 (Weave.s_one X) _d0 A.F (disk s.w) (Weave.ident _d0) (Weave.backward x.1 A.F (le x)) h_1)) (Weave.m_pre x.1 (Weave.s_one X) (disk s.w) _d0 (Classical.byContradiction fun h_1 ↦ (fun h_2 ↦ h (_d1 (Weave.imp1 (Weave.s_le x.1 (disk s.w)) (Weave.s_le x.1 _d0) fun h_3 ↦ (fun h_4 ↦ (fun h_5 ↦ (fun h_6 ↦ h (_d1 h_6 (Weave.imp2 (Weave.s_le x.1 _d0) (Weave.s_le x.1 (disk s.w)) (Weave.forward x.1 (disk s.w) h_4)))) (Weave.imp2 (Weave.s_le x.1 (disk s.w)) (Weave.s_le x.1 _d0) (Weave.forward x.1 _d0 h_5))) (Weave.m_meet x.1 (Weave.s_one X) _d0 A.F (disk s.w) (Weave.ident _d0) (Weave.backward x.1 A.F (le x)) h_4)) (Weave.backward x.1 (disk s.w) h_3)) h_2)) (Weave.imp1 (Weave.s_le x.1 _d0) (Weave.s_le x.1 (disk s.w)) fun h ↦ h_1 (Weave.backward x.1 _d0 h))) (Weave.backward _d0 (disk s.w) (Weave.infRight A.F (disk s.w)))))

lemma on_sail (i : A.Panel) : x.On i.sail ↔ x.R ≤ i.W := by
  rw [x.on_panel,i.back]

lemma seat_beam : r.w ∈ beams q x.R ↔ A.land r = x :=
  ⟨fun h => land_eq h.2, fun e => e ▸ (show r.w ∈ beams q (A.land r).R from
    ⟨r.cut,A.land_i r⟩)⟩

lemma beam_cases {w} (hw : w ∈ beams q x.R) :
    (∃ r, A.land r = x ∧ r.w = w) ∨ (∃ s, x.On s ∧ s.w = w) := by
  rcases hw.1 with ⟨r,rfl⟩ | ⟨s,rfl⟩
  · exact .inl ⟨_,x.seat_beam.mp hw,rfl⟩
  exact .inr ⟨_,hw,rfl⟩

lemma mem (hf : f ∈ A.F)
    (h : ∀ r, A.land r = x → r.w f ≤ 1) (k : ∀ s, x.On s → s.w f ≤ 1) :
    f ∈ x.R := by
  refine x.cuts.mem.mpr ⟨hf,fun w hw => ?_⟩
  rcases x.beam_cases hw with ⟨_,e,rfl⟩|⟨_,e,rfl⟩
  · exact h _ e
  exact k _ e

lemma small (hm : f ∈ x.m) : ∃ w ∈ beams q x.R, w f < 1 := by
  by_contra! k
  have n : f ≠ 0 := by grind [k _ (x.seat_beam.mpr x.lands)]
  have r := x.ring.pocket.le hm
  have := x.cuts.unit_iff.mpr ⟨n,x.le r,fun _ h => (x.cuts.bound h r).antisymm (k _ h)⟩
  exact (Classical.byContradiction fun h ↦ have _d0 := Local.prime (ring x); let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)); (fun h ↦ _d0.3 (Weave.forward (Weave.s_one X) x.2 h)) (Weave.m_pre (Weave.s_one X) (Weave.s_one X) x.2 _d1 (Weave.backward (Weave.s_one X) _d1 (Weave.inv_ge f fun h ↦ (fun h ↦ n ((Weave.van_iff f).mp (Weave.memForward f (Weave.s_zero X) h))) (Weave.memBackward f (Weave.s_zero X) ((Weave.van_iff f).mpr h)))) (Weave.m_prod _d1 (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) x.2 (Weave.ident _d1) (Weave.memBackward f x.2 hm) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv f)) x.2 x.2 x.1 (Weave.memBackward (Weave.inv f) x.1 this.3) _d0.2.1))))

omit [FiberAPI] in
lemma small_mem {w} (hw : w ∈ beams q x.R) (hf : f ∈ x.R) (h : w f < 1) : f ∈ x.m := by
  by_contra n
  exact h.ne (x.cuts.unit hw (by exact (Classical.byContradiction fun h ↦ have _d0 := Weave.memForward f x.1 (Weave.memBackward f x.1 hf); (fun h ↦ n (Weave.memForward f x.2 h)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (Weave.s_one X) x.2 (Weave.s_zero X) (Classical.byContradiction fun h_1 ↦ h (UnitAt.mk (fun h ↦ h_1 (Weave.memBackward f (Weave.s_zero X) ((Weave.van_iff f).mpr h))) _d0 (Weave.memForward (Weave.inv f) x.1 (Weave.memBackward (Weave.inv f) x.1 (Weave.local_inv x.1 x.2 f (ring x) _d0 fun h ↦ (fun h ↦ n (Weave.memForward f x.2 h)) (Weave.memBackward f x.2 h)))))) (Weave.m_zero (Weave.s_one X) x.2)))))

lemma exists_on : ∃ s, x.On s := by
  obtain ⟨w,h,k⟩ := x.small x.z
  rcases x.beam_cases h with ⟨r,_,rfl⟩|⟨_,e,rfl⟩
  · exact (k.ne (r.z _)).elim
  exact ⟨_,e⟩

lemma sheet : Sheet (beams q x.R) A.F x.R x.m where
  cuts := x.cuts
  noeth := x.noeth
  point := x.ring
  below w h := by
    rcases x.beam_cases h with ⟨r,_,rfl⟩|⟨s,_,rfl⟩
    · exact ⟨_,x.z,r.z _⟩
    obtain ⟨t,p,k⟩ := x.chart
    obtain ⟨c,hc,b,e⟩ := x.residue k
    exact ⟨_,e, (x.cuts.bound h (x.ring.pocket.le e)).antisymm ((p.crisp s).lower c)⟩

lemma scale {g} (hg : g ∈ A.F) (n : g ≠ 0) (hf : f ∈ A.F)
    (h : ∀ r, A.land r = x → r.w f ≤ r.w g) (k : ∀ s, x.On s → s.w f ≤ s.w g) :
    f ∈ x.R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g)) := by
  have : f / g ∈ x.R :=
    x.mem (by exact (Classical.byContradiction fun h ↦ (fun h_1 ↦ h (Weave.memForward (Weave.slash f g) A.F h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash f g)) (Weave.s_one X) A.F (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv g)) A.F (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash f g)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv g))) (Weave.slash_atom f g)) (Weave.memBackward f A.F hf) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv g)) A.F A.F A.F (Weave.memBackward (Weave.inv g) A.F (Weave.safe_inv A.F g (safe A) (Weave.memForward g A.F (Weave.memBackward g A.F hg)))) (safe A).1.2))))
      (fun _ e => by focus (rename_i _ri0; open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h_1 ↦ let _d0 := Tropic.Basis.mk 23 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (_ri0.w (f / g))) (Real.log (Tropic.Step.one Mist.kit))) fun h ↦ Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h ↦ Real.log (_ri0.w (f / g))) (Tropic.fork Mist.kit 3 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (_ri0.w f)) (Real.log (_ri0.w g))) fun h ↦ Real.log (_ri0.w g)))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h ↦ Real.log (_ri0.w f)) (Tropic.fork Mist.kit 6 (fun h ↦ Real.log (Tropic.Op.inv Mist.kit (_ri0.w g))) fun h ↦ Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 8 (fun h ↦ Tropic.Op.add Mist.kit (Real.log (_ri0.w f)) (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g)))) (Tropic.fork Mist.kit 9 (fun h ↦ Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (_ri0.w f)) (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g)))) (Real.log (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g)))) fun h ↦ Real.log (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g)))))); have _d1 := Tropic.spot_intro Mist.kit _d0; have _d2 := _d1 0 (Tropic.Op.sub Mist.kit (Real.log (_ri0.w (f / g))) (Real.log (Tropic.Step.one Mist.kit))) 23 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (_ri0.w (f / g))) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 23); have _d3 := Tropic.Lin.plus Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (_ri0.w (f / g))) (Real.log (Tropic.Step.one Mist.kit))); have _d4 := Tropic.Lin.rzPlus Mist.kit _d0; have _d5 := Tropic.Lin.rzNeg Mist.kit _d0; have _d6 := Tropic.Lin.radd Mist.kit _d0; have _d7 := _d1 1 (Real.log (Tropic.Step.one Mist.kit)) 23 (Eq.refl (Real.log (Tropic.Step.one Mist.kit))) (Eq.refl 23); have _d8 := _d1 2 (Real.log (_ri0.w (f / g))) 23 (Eq.refl (Real.log (_ri0.w (f / g)))) (Eq.refl 23); have _d9 := _d1 3 (Tropic.Op.sub Mist.kit (Real.log (_ri0.w f)) (Real.log (_ri0.w g))) 23 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (_ri0.w f)) (Real.log (_ri0.w g)))) (Eq.refl 23); have _d10 := _d1 4 (Real.log (_ri0.w g)) 23 (Eq.refl (Real.log (_ri0.w g))) (Eq.refl 23); have _d11 := _d1 5 (Real.log (_ri0.w f)) 23 (Eq.refl (Real.log (_ri0.w f))) (Eq.refl 23); have _d12 := _d1 6 (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g))) 23 (Eq.refl (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g)))) (Eq.refl 23); have _d13 := _d1 7 (Tropic.Step.zero Mist.kit) 23 (Eq.refl (Tropic.Step.zero Mist.kit)) (Eq.refl 23); have _d14 := Eq.refl (Tropic.Op.add Mist.kit (Real.log (_ri0.w f)) (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g)))); have _d15 := _d1 8 (Tropic.Op.add Mist.kit (Real.log (_ri0.w f)) (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g)))) 23 _d14 (Eq.refl 23); have _d16 := _d1 9 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (_ri0.w f)) (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g)))) (Real.log (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g)))) 23 (Eq.refl (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (_ri0.w f)) (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g)))) (Real.log (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g))))) (Eq.refl 23); have _d17 := _d1 10 (Real.log (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g))) 23 (Eq.refl (Real.log (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g)))) (Eq.refl 23); have _d18 := Mist.Abs.div _ri0.w f g; have _d19 := Tropic.Lin.ofGood Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (_ri0.w (f / g))) (Real.log (Tropic.Step.one Mist.kit))); have _d20 := _d19 true; have _d21 := _d19 false; have _d22 := Tropic.Op.divRow Mist.kit (_ri0.w f) (_ri0.w g); have _d23 := Tropic.Step.inv_good Mist.kit (_ri0.w g) (Tropic.Op.inv Mist.kit (_ri0.w g)) (Eq.refl (Tropic.Op.inv Mist.kit (_ri0.w g))); have _d24 := Mist.Abs.basic _ri0.w g; have _d25 := (fun h h_2 ↦ h ((Tropic.Op.leSub Mist.kit (_ri0.w (f / g)) (Tropic.Step.one Mist.kit)).mpr h_2)) h_1; have _d26 := (fun h h_2 h_3 ↦ h_2 (Tropic.Step.prod_sign Mist.kit (_ri0.w f) (Tropic.Op.inv Mist.kit (_ri0.w g)) (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g)) _d22 true false h_3 h)) ((_d23 true false).mpr _d24.left) ((fun h h_2 ↦ h ((Mist.Rule.eq_sign (_ri0.w (f / g)) (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g)) true _d18).mpr h_2)) (Mist.Rule.bridge_np (_ri0.w (f / g)) (Tropic.Step.one Mist.kit) false ((fun h ↦ Classical.byContradiction fun h_2 ↦ h (Tropic.Step.sign_cover Mist.kit (Tropic.Op.sub Mist.kit (_ri0.w (f / g)) (Tropic.Step.one Mist.kit)) h_2)) _d25) (Tropic.Step.pos_one Mist.kit))); (fun h h_2 h_3 h_4 h_5 ↦ Tropic.Lin.finish Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (_ri0.w (f / g))) (Real.log (Tropic.Step.one Mist.kit))) true (Tropic.Pack.spot (Nat.pow 23 0)) _d2 (((((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 5)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 6)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap)).plus ((((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 9)).plus (Tropic.Pack.spot (Nat.pow 23 10))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 10)).swap).swap))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).plus ((Tropic.Pack.spot (Nat.pow 23 1)).plus ((Tropic.Pack.spot (Nat.pow 23 3)).swap.plus (Tropic.Pack.spot (Nat.pow 23 9))))) (_d3 ((((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 5)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 6)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap)).plus ((((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 9)).plus (Tropic.Pack.spot (Nat.pow 23 10))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 10)).swap).swap))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap) (_d3 (((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 5)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 6)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap)).plus ((((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 9)).plus (Tropic.Pack.spot (Nat.pow 23 10))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 10)).swap).swap))) (Tropic.Lin.ofZero Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (_ri0.w (f / g))) (Real.log (Tropic.Step.one Mist.kit))) (((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 5)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 6)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap)).plus ((((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 9)).plus (Tropic.Pack.spot (Nat.pow 23 10))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 10)).swap).swap))) (_d4 ((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 5)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 6)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap)) (_d4 (((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (_ri0.w (f / g))) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 23 0)) _d2 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 23 1)) _d7 (Real.log (_ri0.w (f / g))) (Tropic.Pack.spot (Nat.pow 23 2)) _d8 (Tropic.Op.subRow Mist.kit (Real.log (_ri0.w (f / g))) (Real.log (Tropic.Step.one Mist.kit))))) ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 5)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 6)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap) (_d4 (((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 5)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (_ri0.w f)) (Real.log (_ri0.w g))) (Tropic.Pack.spot (Nat.pow 23 3)) _d9 (Real.log (_ri0.w g)) (Tropic.Pack.spot (Nat.pow 23 4)) _d10 (Real.log (_ri0.w f)) (Tropic.Pack.spot (Nat.pow 23 5)) _d11 (Tropic.Op.subRow Mist.kit (Real.log (_ri0.w f)) (Real.log (_ri0.w g)))) (((Tropic.Pack.spot (Nat.pow 23 6)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 23 6)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap) (_d6 (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g))) (Tropic.Pack.spot (Nat.pow 23 6)) _d12 (Real.log (_ri0.w g)) (Tropic.Pack.spot (Nat.pow 23 4)) _d10 (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 23 7)) _d13 (Mist.Rule.log_inv (_ri0.w g)))))) ((((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 9)).plus (Tropic.Pack.spot (Nat.pow 23 10))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 10)).swap).swap)) (_d4 (((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap) (_d6 (Real.log (_ri0.w f)) (Tropic.Pack.spot (Nat.pow 23 5)) _d11 (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g))) (Tropic.Pack.spot (Nat.pow 23 6)) _d12 (Tropic.Op.add Mist.kit (Real.log (_ri0.w f)) (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g)))) (Tropic.Pack.spot (Nat.pow 23 8)) _d15 _d14) ((((Tropic.Pack.spot (Nat.pow 23 9)).plus (Tropic.Pack.spot (Nat.pow 23 10))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 10)).swap).swap) (_d4 (((Tropic.Pack.spot (Nat.pow 23 9)).plus (Tropic.Pack.spot (Nat.pow 23 10))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 23 9)).plus (Tropic.Pack.spot (Nat.pow 23 10))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap) (_d6 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (_ri0.w f)) (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g)))) (Real.log (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g)))) (Tropic.Pack.spot (Nat.pow 23 9)) _d16 (Real.log (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g))) (Tropic.Pack.spot (Nat.pow 23 10)) _d17 (Tropic.Op.add Mist.kit (Real.log (_ri0.w f)) (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g)))) (Tropic.Pack.spot (Nat.pow 23 8)) _d15 (Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log (_ri0.w f)) (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g)))) (Real.log (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g)))))) ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 10)).swap).swap (_d5 ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 10)).swap) (Tropic.Lin.req Mist.kit _d0 (Real.log (_ri0.w (f / g))) (Tropic.Pack.spot (Nat.pow 23 2)) _d8 (Real.log (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g))) (Tropic.Pack.spot (Nat.pow 23 10)) _d17 (Mist.Rule.eq_log (_ri0.w (f / g)) (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g)) _d18))))))) (Tropic.Pack.spot (Nat.pow 23 7)).swap (_d20 (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 23 7)) _d13 h)) ((Tropic.Pack.spot (Nat.pow 23 1)).plus ((Tropic.Pack.spot (Nat.pow 23 3)).swap.plus (Tropic.Pack.spot (Nat.pow 23 9)))) (_d3 (Tropic.Pack.spot (Nat.pow 23 1)) (_d21 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 23 1)) _d7 h_2) ((Tropic.Pack.spot (Nat.pow 23 3)).swap.plus (Tropic.Pack.spot (Nat.pow 23 9))) (_d3 (Tropic.Pack.spot (Nat.pow 23 3)).swap (_d20 (Tropic.Op.sub Mist.kit (Real.log (_ri0.w f)) (Real.log (_ri0.w g))) (Tropic.Pack.spot (Nat.pow 23 3)) _d9 h_3) (Tropic.Pack.spot (Nat.pow 23 9)) (_d21 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (_ri0.w f)) (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g)))) (Real.log (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g)))) (Tropic.Pack.spot (Nat.pow 23 9)) _d16 h_4)))) 0 (Tropic.checked Mist.kit _d0 ((((((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 5)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 6)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap)).plus ((((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 9)).plus (Tropic.Pack.spot (Nat.pow 23 10))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 10)).swap).swap))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).plus ((Tropic.Pack.spot (Nat.pow 23 1)).plus ((Tropic.Pack.spot (Nat.pow 23 3)).swap.plus (Tropic.Pack.spot (Nat.pow 23 9))))).plus ((Tropic.Pack.spot (Nat.pow 23 0)).swap.times 1).swap) 23 (Eq.refl 23) (Eq.refl true)) h_5) (Tropic.Step.of_zero Mist.kit (Tropic.Step.zero Mist.kit) true (Eq.refl (Tropic.Step.zero Mist.kit))) (Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one) (Mist.Rule.bridge_lr (_ri0.w f) (_ri0.w g) false ((Tropic.Op.leSub Mist.kit (_ri0.w f) (_ri0.w g)).mp (h _ri0 e)) _d26) (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (_ri0.w f)) (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g)))) (Real.log (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g)))) false (Mist.Rule.log_mul (_ri0.w f) (Tropic.Op.inv Mist.kit (_ri0.w g)) (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g)) _d22 (Tropic.Step.prod_nz Mist.kit (_ri0.w f) (Tropic.Op.inv Mist.kit (_ri0.w g)) (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g)) _d22 ((fun h h_2 ↦ h (Tropic.Step.of_zero Mist.kit (_ri0.w f) true h_2)) _d26) ((fun h h_2 ↦ h ((_d23 false false).mp h_2)) ((fun h h_2 h_3 ↦ h_2 (h.mp h_3)) _d24.right ((Iff.refl ¬g = 0).mp n)))))) (Mist.Rule.bridge_s (_ri0.w (f / g)) (Tropic.Step.one Mist.kit) false _d25 (Tropic.Step.pos_one Mist.kit))))) (fun _ e => by focus (rename_i _ri0; open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ let _d0 := Tropic.Basis.mk 23 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (_ri0.w (f / g))) (Real.log (Tropic.Step.one Mist.kit))) fun h ↦ Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h ↦ Real.log (_ri0.w (f / g))) (Tropic.fork Mist.kit 3 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (_ri0.w f)) (Real.log (_ri0.w g))) fun h ↦ Real.log (_ri0.w g)))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h ↦ Real.log (_ri0.w f)) (Tropic.fork Mist.kit 6 (fun h ↦ Real.log (Tropic.Op.inv Mist.kit (_ri0.w g))) fun h ↦ Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 8 (fun h ↦ Tropic.Op.add Mist.kit (Real.log (_ri0.w f)) (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g)))) (Tropic.fork Mist.kit 9 (fun h ↦ Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (_ri0.w f)) (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g)))) (Real.log (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g)))) fun h ↦ Real.log (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g)))))); have _d1 := Tropic.spot_intro Mist.kit _d0; have _d2 := _d1 0 (Tropic.Op.sub Mist.kit (Real.log (_ri0.w (f / g))) (Real.log (Tropic.Step.one Mist.kit))) 23 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (_ri0.w (f / g))) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 23); have _d3 := Tropic.Lin.plus Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (_ri0.w (f / g))) (Real.log (Tropic.Step.one Mist.kit))); have _d4 := Tropic.Lin.rzPlus Mist.kit _d0; have _d5 := Tropic.Lin.rzNeg Mist.kit _d0; have _d6 := Tropic.Lin.radd Mist.kit _d0; have _d7 := _d1 1 (Real.log (Tropic.Step.one Mist.kit)) 23 (Eq.refl (Real.log (Tropic.Step.one Mist.kit))) (Eq.refl 23); have _d8 := _d1 2 (Real.log (_ri0.w (f / g))) 23 (Eq.refl (Real.log (_ri0.w (f / g)))) (Eq.refl 23); have _d9 := _d1 3 (Tropic.Op.sub Mist.kit (Real.log (_ri0.w f)) (Real.log (_ri0.w g))) 23 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (_ri0.w f)) (Real.log (_ri0.w g)))) (Eq.refl 23); have _d10 := _d1 4 (Real.log (_ri0.w g)) 23 (Eq.refl (Real.log (_ri0.w g))) (Eq.refl 23); have _d11 := _d1 5 (Real.log (_ri0.w f)) 23 (Eq.refl (Real.log (_ri0.w f))) (Eq.refl 23); have _d12 := _d1 6 (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g))) 23 (Eq.refl (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g)))) (Eq.refl 23); have _d13 := _d1 7 (Tropic.Step.zero Mist.kit) 23 (Eq.refl (Tropic.Step.zero Mist.kit)) (Eq.refl 23); have _d14 := Eq.refl (Tropic.Op.add Mist.kit (Real.log (_ri0.w f)) (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g)))); have _d15 := _d1 8 (Tropic.Op.add Mist.kit (Real.log (_ri0.w f)) (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g)))) 23 _d14 (Eq.refl 23); have _d16 := _d1 9 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (_ri0.w f)) (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g)))) (Real.log (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g)))) 23 (Eq.refl (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (_ri0.w f)) (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g)))) (Real.log (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g))))) (Eq.refl 23); have _d17 := _d1 10 (Real.log (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g))) 23 (Eq.refl (Real.log (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g)))) (Eq.refl 23); have _d18 := Mist.Abs.div _ri0.w f g; have _d19 := Tropic.Lin.ofGood Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (_ri0.w (f / g))) (Real.log (Tropic.Step.one Mist.kit))); have _d20 := _d19 true; have _d21 := _d19 false; have _d22 := Tropic.Op.divRow Mist.kit (_ri0.w f) (_ri0.w g); have _d23 := Tropic.Step.inv_good Mist.kit (_ri0.w g) (Tropic.Op.inv Mist.kit (_ri0.w g)) (Eq.refl (Tropic.Op.inv Mist.kit (_ri0.w g))); have _d24 := Mist.Abs.basic _ri0.w g; have _d25 := (fun h h_1 ↦ h ((Tropic.Op.leSub Mist.kit (_ri0.w (f / g)) (Tropic.Step.one Mist.kit)).mpr h_1)) h; have _d26 := (fun h h_1 h_2 ↦ h_1 (Tropic.Step.prod_sign Mist.kit (_ri0.w f) (Tropic.Op.inv Mist.kit (_ri0.w g)) (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g)) _d22 true false h_2 h)) ((_d23 true false).mpr _d24.left) ((fun h h_1 ↦ h ((Mist.Rule.eq_sign (_ri0.w (f / g)) (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g)) true _d18).mpr h_1)) (Mist.Rule.bridge_np (_ri0.w (f / g)) (Tropic.Step.one Mist.kit) false ((fun h ↦ Classical.byContradiction fun h_1 ↦ h (Tropic.Step.sign_cover Mist.kit (Tropic.Op.sub Mist.kit (_ri0.w (f / g)) (Tropic.Step.one Mist.kit)) h_1)) _d25) (Tropic.Step.pos_one Mist.kit))); (fun h h_1 h_2 h_3 h_4 ↦ Tropic.Lin.finish Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (_ri0.w (f / g))) (Real.log (Tropic.Step.one Mist.kit))) true (Tropic.Pack.spot (Nat.pow 23 0)) _d2 (((((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 5)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 6)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap)).plus ((((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 9)).plus (Tropic.Pack.spot (Nat.pow 23 10))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 10)).swap).swap))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).plus ((Tropic.Pack.spot (Nat.pow 23 1)).plus ((Tropic.Pack.spot (Nat.pow 23 3)).swap.plus (Tropic.Pack.spot (Nat.pow 23 9))))) (_d3 ((((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 5)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 6)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap)).plus ((((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 9)).plus (Tropic.Pack.spot (Nat.pow 23 10))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 10)).swap).swap))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap) (_d3 (((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 5)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 6)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap)).plus ((((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 9)).plus (Tropic.Pack.spot (Nat.pow 23 10))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 10)).swap).swap))) (Tropic.Lin.ofZero Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (_ri0.w (f / g))) (Real.log (Tropic.Step.one Mist.kit))) (((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 5)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 6)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap)).plus ((((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 9)).plus (Tropic.Pack.spot (Nat.pow 23 10))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 10)).swap).swap))) (_d4 ((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 5)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 6)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap)) (_d4 (((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (_ri0.w (f / g))) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 23 0)) _d2 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 23 1)) _d7 (Real.log (_ri0.w (f / g))) (Tropic.Pack.spot (Nat.pow 23 2)) _d8 (Tropic.Op.subRow Mist.kit (Real.log (_ri0.w (f / g))) (Real.log (Tropic.Step.one Mist.kit))))) ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 5)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 6)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap) (_d4 (((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 5)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (_ri0.w f)) (Real.log (_ri0.w g))) (Tropic.Pack.spot (Nat.pow 23 3)) _d9 (Real.log (_ri0.w g)) (Tropic.Pack.spot (Nat.pow 23 4)) _d10 (Real.log (_ri0.w f)) (Tropic.Pack.spot (Nat.pow 23 5)) _d11 (Tropic.Op.subRow Mist.kit (Real.log (_ri0.w f)) (Real.log (_ri0.w g)))) (((Tropic.Pack.spot (Nat.pow 23 6)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 23 6)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap) (_d6 (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g))) (Tropic.Pack.spot (Nat.pow 23 6)) _d12 (Real.log (_ri0.w g)) (Tropic.Pack.spot (Nat.pow 23 4)) _d10 (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 23 7)) _d13 (Mist.Rule.log_inv (_ri0.w g)))))) ((((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 9)).plus (Tropic.Pack.spot (Nat.pow 23 10))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 10)).swap).swap)) (_d4 (((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap) (_d6 (Real.log (_ri0.w f)) (Tropic.Pack.spot (Nat.pow 23 5)) _d11 (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g))) (Tropic.Pack.spot (Nat.pow 23 6)) _d12 (Tropic.Op.add Mist.kit (Real.log (_ri0.w f)) (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g)))) (Tropic.Pack.spot (Nat.pow 23 8)) _d15 _d14) ((((Tropic.Pack.spot (Nat.pow 23 9)).plus (Tropic.Pack.spot (Nat.pow 23 10))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 10)).swap).swap) (_d4 (((Tropic.Pack.spot (Nat.pow 23 9)).plus (Tropic.Pack.spot (Nat.pow 23 10))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 23 9)).plus (Tropic.Pack.spot (Nat.pow 23 10))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap) (_d6 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (_ri0.w f)) (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g)))) (Real.log (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g)))) (Tropic.Pack.spot (Nat.pow 23 9)) _d16 (Real.log (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g))) (Tropic.Pack.spot (Nat.pow 23 10)) _d17 (Tropic.Op.add Mist.kit (Real.log (_ri0.w f)) (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g)))) (Tropic.Pack.spot (Nat.pow 23 8)) _d15 (Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log (_ri0.w f)) (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g)))) (Real.log (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g)))))) ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 10)).swap).swap (_d5 ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 10)).swap) (Tropic.Lin.req Mist.kit _d0 (Real.log (_ri0.w (f / g))) (Tropic.Pack.spot (Nat.pow 23 2)) _d8 (Real.log (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g))) (Tropic.Pack.spot (Nat.pow 23 10)) _d17 (Mist.Rule.eq_log (_ri0.w (f / g)) (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g)) _d18))))))) (Tropic.Pack.spot (Nat.pow 23 7)).swap (_d20 (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 23 7)) _d13 h)) ((Tropic.Pack.spot (Nat.pow 23 1)).plus ((Tropic.Pack.spot (Nat.pow 23 3)).swap.plus (Tropic.Pack.spot (Nat.pow 23 9)))) (_d3 (Tropic.Pack.spot (Nat.pow 23 1)) (_d21 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 23 1)) _d7 h_1) ((Tropic.Pack.spot (Nat.pow 23 3)).swap.plus (Tropic.Pack.spot (Nat.pow 23 9))) (_d3 (Tropic.Pack.spot (Nat.pow 23 3)).swap (_d20 (Tropic.Op.sub Mist.kit (Real.log (_ri0.w f)) (Real.log (_ri0.w g))) (Tropic.Pack.spot (Nat.pow 23 3)) _d9 h_2) (Tropic.Pack.spot (Nat.pow 23 9)) (_d21 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (_ri0.w f)) (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g)))) (Real.log (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g)))) (Tropic.Pack.spot (Nat.pow 23 9)) _d16 h_3)))) 0 (Tropic.checked Mist.kit _d0 ((((((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 5)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 6)).plus (Tropic.Pack.spot (Nat.pow 23 4))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap)).plus ((((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 9)).plus (Tropic.Pack.spot (Nat.pow 23 10))).plus (Tropic.Pack.spot (Nat.pow 23 8)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 10)).swap).swap))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).plus ((Tropic.Pack.spot (Nat.pow 23 1)).plus ((Tropic.Pack.spot (Nat.pow 23 3)).swap.plus (Tropic.Pack.spot (Nat.pow 23 9))))).plus ((Tropic.Pack.spot (Nat.pow 23 0)).swap.times 1).swap) 23 (Eq.refl 23) (Eq.refl true)) h_4) (Tropic.Step.of_zero Mist.kit (Tropic.Step.zero Mist.kit) true (Eq.refl (Tropic.Step.zero Mist.kit))) (Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one) (Mist.Rule.bridge_lr (_ri0.w f) (_ri0.w g) false ((Tropic.Op.leSub Mist.kit (_ri0.w f) (_ri0.w g)).mp (k _ri0 e)) _d26) (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (_ri0.w f)) (Real.log (Tropic.Op.inv Mist.kit (_ri0.w g)))) (Real.log (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g)))) false (Mist.Rule.log_mul (_ri0.w f) (Tropic.Op.inv Mist.kit (_ri0.w g)) (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g)) _d22 (Tropic.Step.prod_nz Mist.kit (_ri0.w f) (Tropic.Op.inv Mist.kit (_ri0.w g)) (Tropic.Op.div Mist.kit (_ri0.w f) (_ri0.w g)) _d22 ((fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit (_ri0.w f) true h_1)) _d26) ((fun h h_1 ↦ h ((_d23 false false).mp h_1)) ((fun h h_1 h_2 ↦ h_1 (h.mp h_2)) _d24.right ((Iff.refl ¬g = 0).mp n)))))) (Mist.Rule.bridge_s (_ri0.w (f / g)) (Tropic.Step.one Mist.kit) false _d25 (Tropic.Step.pos_one Mist.kit)))))
  exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g)); let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv g)); (fun h_1 ↦ h (Weave.memForward f _d0 h_1)) (Weave.m_swap (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) _d0 (Weave.m_pre (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) _d0 _d1 (Weave.backward (Weave.s_one X) _d1 (Weave.inv_ge g fun h ↦ (fun h ↦ n ((Weave.van_iff g).mp (Weave.memForward g (Weave.s_zero X) h))) (Weave.memBackward g (Weave.s_zero X) ((Weave.van_iff g).mpr h)))) (Weave.m_prod' _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv g)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash f g)) (Weave.ident _d1) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv g)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash f g)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash f g)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv g))) (Weave.slash_atom f g))) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash f g)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g)) _d0 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash f g)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (g)) _d0 x.1 (Weave.memBackward (Weave.slash f g) x.1 this) (Weave.ident _d0)))))))

lemma detect (n : ℕ) (hf : f ∈ x.R)
    (h : ∀ i : A.Panel, x.R ≤ i.W → f ∈ i.W * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z ^ n))) :
    f ∈ x.R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z ^ n)) := by
  have zf := A.safe.box.pow_mem A.zf n
  refine x.scale zf (pow_ne_zero _ A.nz) (x.le hf)
    (fun r e => ?_) (fun s e => ?_)
  · rw [map_pow,r.z,one_pow]
    exact x.cuts.bound (x.seat_beam.mpr e) hf
  exact (((A.tick s).scale zf).mp (h _ ((x.on_panel s).mp e))).2

end Point

end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


