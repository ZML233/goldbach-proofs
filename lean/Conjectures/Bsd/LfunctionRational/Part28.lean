import Conjectures.Bsd.LfunctionRational.Part01
import Conjectures.Bsd.LfunctionRational.Part21
import Conjectures.Bsd.LfunctionRational.Part22
import Conjectures.Bsd.LfunctionRational.Part27
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Topology.Algebra.Ring.Basic

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Approx -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Silk

abbrev AV (F : Type*) [Field F] := AbsoluteValue F ℝ

variable {F : Type*} [Field F]


def Live (K : Span F) (v : AV F) : Prop := ∃ z ∈ K, z ≠ 0 ∧ v z < 1


def Like (K : Span F) (v w : AV F) : Prop := ∀ ⦃x⦄, x ∈ K → v x = w x

variable {K : Span F} {v w : AV F}

private def stage (h : Safe K) : Subfield F where
        carrier := K
        zero_mem' := zero_mem _
        one_mem' := h.box.one_mem
  /- -/ add_mem' := add_mem
        mul_mem' := h.box.mul_mem
        neg_mem' := neg_mem
        inv_mem' := h.inv

private def restr (h : Safe K) (v : AV F) : AV (stage h) :=
  v.comp (stage h).subtype.injective


def Twins (K : Span F) (v w : AV F) := cutBall K v = cutBall K w

lemma Twins.symm (h : Twins K v w) : Twins K w v := Eq.symm h

lemma twins_iff :
    Twins K v w ↔ ∀ ⦃x⦄, x ∈ K → (v x ≤ 1 ↔ w x ≤ 1) := by
  unfold Twins cutBall
  simp only [Set.ext_iff, Set.mem_ofPred_eq]
  exact ⟨fun h x hx => by simpa only [hx, true_and] using h x,
    fun h x => and_congr_right fun hx => h hx⟩

lemma Twins.le (e : Twins K v w) {x} (hx : x ∈ K) :
    v x ≤ 1 ↔ w x ≤ 1 := twins_iff.mp e hx

lemma Twins.lt (e : Twins K v w) (h : Safe K) {x} (hx : x ∈ K) :
    v x < 1 ↔ w x < 1 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · have he := e.le (h.inv hx)
    rw [map_inv₀, map_inv₀, inv_le_one₀ (v.pos hx0), inv_le_one₀ (w.pos hx0)] at he
    exact not_iff_not.mp (by simpa [not_lt] using he)

lemma Twins.unit (e : Twins K v w) (h : Safe K) {x} (hx : x ∈ K) :
    v x = 1 ↔ w x = 1 := by
  have h1 := e.le hx
  have h2 := e.lt h hx
  constructor <;> intro hv
  · exact le_antisymm (h1.mp hv.le) (not_lt.mp fun g => hv.not_lt (h2.mpr g))
  · exact le_antisymm (h1.mpr hv.le) (not_lt.mp fun g => hv.not_lt (h2.mp g))

private lemma twins_restr (h : Safe K) :
    Twins K v w ↔ (restr h v).IsEquiv (restr h w) :=
  ⟨fun e => AbsoluteValue.isEquiv_iff_lt_one_iff.mpr fun x => e.lt h x.property,
   fun e => twins_iff.mpr fun x hx => e.le_one_iff (x := ⟨x,hx⟩)⟩

lemma Twins.like (e : Twins K v w) (h : Safe K) {z} (hz : z ∈ K)
    (nz : z ≠ 0) (sm : v z < 1) (eq : v z = w z) : Like K v w := by
  obtain ⟨c, _, p⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp ((twins_restr h).mp e)
  have pow {x} (hx : x ∈ K) : v x ^ c = w x := congrFun p ⟨x,hx⟩
  have hc : c = 1 := (Real.rpow_right_inj (v.pos nz) sm.ne).mp (by rw [pow hz,Real.rpow_one,eq])
  intro x hx
  simpa only [hc,Real.rpow_one] using pow hx

lemma Like.twins (e : Like K v w) : Twins K v w :=
  twins_iff.mpr fun _ hx => by rw [e hx]

lemma Like.symm (e : Like K v w) : Like K w v := fun _ hx => (e hx).symm
lemma Like.trans (e : Like K v w) {u} (h : Like K w u) : Like K v u :=
  fun _ hx => (e hx).trans (h hx)

private lemma weak {ι : Type*} [Finite ι] {v : ι → AV F}
    (h : ∀ i, (v i).IsNontrivial) (sep : Pairwise (fun i j => ¬(v i).IsEquiv (v j)))
    (x : ι → F) (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ y, ∀ i, v i (y - x i) < r i := by
  let z (i : ι) := (WithAbs.equiv (v i)).symm (x i)
  have hopen : IsOpen (Set.univ.pi fun i => Metric.ball (z i) (r i)) :=
    isOpen_set_pi (Set.finite_univ) (fun _ _ => Metric.isOpen_ball)
  obtain ⟨y,hy⟩ := (AbsoluteValue.denseRange_algebraMap_pi h sep).exists_mem_open hopen
    ⟨z,fun i _ => Metric.mem_ball_self (hr i)⟩
  refine ⟨y, fun i => ?_⟩
  have hh := Metric.mem_ball.mp (hy i (Set.mem_univ i))
  rw [dist_eq_norm] at hh
  exact hh



theorem patch (hk : Safe K) {S : Set (AV F)} (fin : (cutBall K '' S).Finite)
    (live : ∀ v ∈ S, Live K v)
    (P : AV F → F → Prop)
    (h : ∀ v ∈ S, ∃ x ∈ K, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ K, v (y - x) < r →
      ∀ w ∈ S, Twins K v w → P w y) :
    ∃ y ∈ K, ∀ v ∈ S, P v y := by
  obtain ⟨t,mem,get,inj⟩ := samples fin
  choose x hx r hr loc using fun v : t => h v (mem v.property)
  obtain ⟨y,hy⟩ := weak (v := fun v : t => restr hk v) (by
      intro v
      obtain ⟨z,hz,nz,sm⟩ := live v (mem v.property)
      exact ⟨⟨z,hz⟩,fun e => nz (congrArg Subtype.val e), sm.ne⟩)
    (fun v w hn e => hn (Subtype.ext (inj v.property w.property ((twins_restr hk).mpr e))))
    (fun v => ⟨x v,hx v⟩) r hr
  refine ⟨y,y.property,fun v hv => ?_⟩
  obtain ⟨u,hu,e⟩ := get hv
  exact loc ⟨u,hu⟩ y y.property (hy _) v hv e.symm

variable {G : Type*} [Group G] [MulSemiringAction G F]


def slide (g : G) (v : AV F) : AV F :=
  v.comp (MulSemiringAction.toRingHom G F g⁻¹).injective

lemma slide_apply (g : G) (v : AV F) (x : F) :
    slide g v x = v (g⁻¹ • x) := rfl

@[simp] lemma slide_one (v : AV F) : slide (1 : G) v = v :=
  AbsoluteValue.ext fun _ => by simp [slide_apply]

lemma slide_mul (g h : G) (v : AV F) : slide (g*h) v = slide g (slide h v) :=
  AbsoluteValue.ext fun _ => by simp [slide_apply,mul_smul]

@[simp] lemma slide_inv_slide (g : G) (v : AV F) : slide g⁻¹ (slide g v) = v := by
  rw [← slide_mul, inv_mul_cancel, slide_one]

@[simp] lemma slide_slide_inv (g : G) (v : AV F) : slide g (slide g⁻¹ v) = v := by
  rw [← slide_mul, mul_inv_cancel, slide_one]

@[simp] lemma slide_smul (g : G) (v : AV F) (x : F) : slide g v (g • x) = v x := by
  rw [slide_apply, inv_smul_smul]

lemma slide_inv (g : G) (v : AV F) (x : F) : slide g⁻¹ v x = v (g • x) := by
  rw [slide_apply, inv_inv]

lemma slide_na (g : G) (hv : IsNonarchimedean v) : IsNonarchimedean (slide g v) :=
  fun _ _ => by rw [slide_apply,smul_add]; exact hv ..

variable {H : Subgroup G}

lemma Like.slide (e : Like K v w) (stay : Stays H K) {g} (hg : g ∈ H) :
    Like K (slide g v) (slide g w) :=
  fun _ hx => e (stay (H.inv_mem hg) hx)

lemma Rolls.slide_finite (h : Rolls H K) (v : AV F) :
    (cutBall K '' ((fun g : G => slide g v) '' H)).Finite := by
  rw [← Set.image_comp]
  have ff : ((fun g : G => cutBall K (slide g⁻¹ v)) '' H).Finite :=
    h.finite fun g _ k _ e => twins_iff.mpr fun _ hx => by rw [slide_inv,slide_inv,e hx]
  apply ff.subset
  rintro _ ⟨g,hg,rfl⟩
  exact ⟨_, H.inv_mem hg, by simp⟩

section products

variable {ι : Type*} {t : Finset ι} {f : ι → F}

lemma box_prod_mem (h : Box K) (hf : ∀ i ∈ t, f i ∈ K) : ∏ i ∈ t, f i ∈ K :=
  Finset.prod_induction _ (· ∈ K) (fun _ _ => h.mul_mem) h.one_mem hf

lemma prod_abs_le_one (h : ∀ i ∈ t, v (f i) ≤ 1) : v (∏ i ∈ t, f i) ≤ 1 := by
  rw [map_prod]
  exact Finset.prod_le_one₀ (fun _ _ => v.nonneg _) h

lemma prod_abs_one (h : ∀ i ∈ t, v (f i) = 1) : v (∏ i ∈ t, f i) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one h

end products



lemma Rolls.conjugate (h : Rolls H K) (hk : Safe K) (stay : Stays H K)
    (nv : IsNonarchimedean v) (nw : IsNonarchimedean w)
    (agree : Like (hush H K) v w) (live : Live (hush H K) v) :
    ∃ g ∈ H, Like K v (slide g w) := by
  let S := ((fun g : G => slide g v) '' H) ∪ ((fun g : G => slide g w) '' H)
  have fin : (cutBall K '' S).Finite := (Set.image_union ..).symm ▸
    (h.slide_finite v).union (h.slide_finite w)
  obtain ⟨z,hz,nz,sm⟩ := live
  have qw : w z = v z := (agree hz).symm
  obtain ⟨hz',qz⟩ := mem_hush.mp hz
  have sz (u) (hu : u ∈ S) : u z = v z := by
    rcases hu with ⟨g,hg,rfl⟩ | ⟨g,hg,rfl⟩ <;> rw [slide_apply,qz (H.inv_mem hg)]
    exact qw
  have alive (u) (hu : u ∈ S) : Live K u := ⟨z,hz',nz,by rw [sz u hu]; exact sm⟩
  obtain ⟨f,hf,r⟩ := patch hk fin alive
    (fun u y => u y ≤ 1 ∧ (u y < 1 ↔ cutBall K v = cutBall K u)) fun u hu => by
      have : Mist.Ultra u := by
        rcases hu with ⟨g,_,rfl⟩ | ⟨g,_,rfl⟩
        · exact ⟨slide_na g nv⟩
        · exact ⟨slide_na g nw⟩
      by_cases e : cutBall K v = cutBall K u
      · refine ⟨0, zero_mem _, 1, zero_lt_one, fun y hy sm' a _ eq => ?_⟩
        rw [← (show cutBall K u = _ from eq), ← eq.le hy, ← eq.lt hk hy]
        rw [sub_zero] at sm'
        exact ⟨sm'.le, iff_of_true sm' e⟩
      · refine ⟨1, hk.box.one_mem, 1, zero_lt_one, fun y hy sm' a _ eq => ?_⟩
        rw [← (show cutBall K u = _ from eq), ← eq.le hy, ← eq.lt hk hy]
        focus (rename_i _ri0 _ _ _; open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ let _d0 := Tropic.Basis.mk 11 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (u (y - 1)))) fun h ↦ Real.log (u (y - 1))) (Tropic.fork Mist.kit 2 (fun h ↦ Real.log (Tropic.Step.one Mist.kit)) fun h ↦ Tropic.Op.sub Mist.kit (Real.log (u 1)) (Real.log (u (y - 1))))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h ↦ Real.log (u 1)) fun h ↦ Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (u y))) (Tropic.fork Mist.kit 6 (fun h ↦ Real.log (u y)) (Tropic.fork Mist.kit 7 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (u y)) (Real.log (u 1))) fun h ↦ Tropic.Op.sub Mist.kit (Real.log (u y)) (Real.log (Tropic.Step.one Mist.kit)))))); have _d1 := Tropic.Lin.finish Mist.kit _d0 true; have _d2 := Tropic.spot_intro Mist.kit _d0; have _d3 := _d2 0 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (u (y - 1)))) 11 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (u (y - 1))))) (Eq.refl 11); have _d4 := Tropic.Lin.plus Mist.kit _d0 true; have _d5 := Tropic.Lin.ofZero Mist.kit _d0 true; have _d6 := Tropic.Lin.rzPlus Mist.kit _d0; have _d7 := Tropic.Lin.rzNeg Mist.kit _d0; have _d8 := Tropic.Lin.radd Mist.kit _d0; have _d9 := _d2 1 (Real.log (u (y - 1))) 11 (Eq.refl (Real.log (u (y - 1)))) (Eq.refl 11); have _d10 := _d2 2 (Real.log (Tropic.Step.one Mist.kit)) 11 (Eq.refl (Real.log (Tropic.Step.one Mist.kit))) (Eq.refl 11); have _d11 := _d2 3 (Tropic.Op.sub Mist.kit (Real.log (u 1)) (Real.log (u (y - 1)))) 11 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (u 1)) (Real.log (u (y - 1))))) (Eq.refl 11); have _d12 := _d2 4 (Real.log (u 1)) 11 (Eq.refl (Real.log (u 1))) (Eq.refl 11); have _d13 := Tropic.Lin.req Mist.kit _d0 (Real.log (u 1)) (Tropic.Pack.spot (Nat.pow 11 4)) _d12 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 11 2)) _d10 (Mist.Rule.eq_log (u 1) (Tropic.Step.one Mist.kit) (Mist.Abs.one u)); have _d14 := Tropic.Lin.ofGood Mist.kit _d0 true; have _d15 := Tropic.checked Mist.kit _d0; have _d16 := _d2 8 (Tropic.Op.sub Mist.kit (Real.log (u y)) (Real.log (Tropic.Step.one Mist.kit))) 11 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (u y)) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 11); have _d17 := _d2 6 (Real.log (u y)) 11 (Eq.refl (Real.log (u y))) (Eq.refl 11); have _d18 := Tropic.Op.subRow Mist.kit (Real.log (u y)); have _d19 := _d2 7 (Tropic.Op.sub Mist.kit (Real.log (u y)) (Real.log (u 1))) 11 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (u y)) (Real.log (u 1)))) (Eq.refl 11); have _d20 := _d8 (Tropic.Op.sub Mist.kit (Real.log (u y)) (Real.log (u 1))) (Tropic.Pack.spot (Nat.pow 11 7)) _d19 (Real.log (u 1)) (Tropic.Pack.spot (Nat.pow 11 4)) _d12 (Real.log (u y)) (Tropic.Pack.spot (Nat.pow 11 6)) _d17 (_d18 (Real.log (u 1))); have _d21 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log (u y)) (Real.log (u 1))); have _d22 := (fun h h_1 ↦ h ((Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) (u (y - 1))).mpr h_1)) ((Tropic.Op.ltNot Mist.kit (u (y - 1)) (Tropic.Step.one Mist.kit)).mp sm'); have _d23 := Mist.Rule.bridge_pn (Tropic.Step.one Mist.kit) (u (y - 1)) false _d22 (Mist.Abs.basic u (y - 1)).left; have _d24 := (fun h h_1 ↦ h ((Mist.Rule.eq_sign (u 1) (Tropic.Step.one Mist.kit) true (Mist.Abs.one u)).mp h_1)) _d23; have _d25 := _d2 5 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (u y))) 11 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (u y)))) (Eq.refl 11); have _d26 := (Tropic.Op.leSub Mist.kit (u 1) (u (y - 1))).mp ((fun h h_1 ↦ Classical.byContradiction fun h_2 ↦ h_1 (Tropic.Op.orElim (u 1 ≤ u (y - 1)) (u y = u 1) h h_2)) (Mist.Ultra.sub u y 1).right.left ((fun h h_1 ↦ h ((Tropic.Op.eqSub Mist.kit (u y) (u 1)).mp h_1)) fun h_1 ↦ (fun h_2 ↦ (fun h h_3 ↦ _d1 (Tropic.Op.sub Mist.kit (Real.log (u y)) (Real.log (Tropic.Step.one Mist.kit))) true (Tropic.Pack.spot (Nat.pow 11 8)) _d16 (((((Tropic.Pack.spot (Nat.pow 11 8)).plus (Tropic.Pack.spot (Nat.pow 11 2))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 11 7)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).plus ((Tropic.Pack.spot (Nat.pow 11 4)).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap).swap)).plus (Tropic.Pack.spot (Nat.pow 11 7)).swap) (_d4 (Tropic.Op.sub Mist.kit (Real.log (u y)) (Real.log (Tropic.Step.one Mist.kit))) ((((Tropic.Pack.spot (Nat.pow 11 8)).plus (Tropic.Pack.spot (Nat.pow 11 2))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 11 7)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).plus ((Tropic.Pack.spot (Nat.pow 11 4)).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap).swap)) (_d5 (Tropic.Op.sub Mist.kit (Real.log (u y)) (Real.log (Tropic.Step.one Mist.kit))) ((((Tropic.Pack.spot (Nat.pow 11 8)).plus (Tropic.Pack.spot (Nat.pow 11 2))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 11 7)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).plus ((Tropic.Pack.spot (Nat.pow 11 4)).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap).swap)) (_d6 (((Tropic.Pack.spot (Nat.pow 11 8)).plus (Tropic.Pack.spot (Nat.pow 11 2))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).swap (_d7 (((Tropic.Pack.spot (Nat.pow 11 8)).plus (Tropic.Pack.spot (Nat.pow 11 2))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap) (_d8 (Tropic.Op.sub Mist.kit (Real.log (u y)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 11 8)) _d16 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 11 2)) _d10 (Real.log (u y)) (Tropic.Pack.spot (Nat.pow 11 6)) _d17 (_d18 (Real.log (Tropic.Step.one Mist.kit))))) ((((Tropic.Pack.spot (Nat.pow 11 7)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).plus ((Tropic.Pack.spot (Nat.pow 11 4)).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap).swap) (_d6 (((Tropic.Pack.spot (Nat.pow 11 7)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap) _d20 ((Tropic.Pack.spot (Nat.pow 11 4)).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap).swap (_d7 ((Tropic.Pack.spot (Nat.pow 11 4)).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap) _d13)))) (Tropic.Pack.spot (Nat.pow 11 7)).swap (_d14 (Tropic.Op.sub Mist.kit (Real.log (u y)) (Real.log (Tropic.Step.one Mist.kit))) true (Tropic.Op.sub Mist.kit (Real.log (u y)) (Real.log (u 1))) (Tropic.Pack.spot (Nat.pow 11 7)) _d19 h)) 0 (_d15 ((((((Tropic.Pack.spot (Nat.pow 11 8)).plus (Tropic.Pack.spot (Nat.pow 11 2))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 11 7)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).plus ((Tropic.Pack.spot (Nat.pow 11 4)).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap).swap)).plus (Tropic.Pack.spot (Nat.pow 11 7)).swap).plus ((Tropic.Pack.spot (Nat.pow 11 8)).swap.times 1).swap) 11 (Eq.refl 11) (Eq.refl true)) h_3) (_d21 true (Mist.Rule.bridge_eq (u y) (u 1) h_2)) (Mist.Rule.bridge_s (u y) (Tropic.Step.one Mist.kit) false ((fun h h_3 ↦ h ((Tropic.Op.leSub Mist.kit (u y) (Tropic.Step.one Mist.kit)).mpr h_3)) ((fun h h_3 h_4 ↦ h_3 (And.intro h_4 h)) (Tropic.Op.iffNeg (u y < 1) (cutBall K v = cutBall K u) ((fun h h_3 ↦ (Tropic.Op.ltNot Mist.kit (u y) (Tropic.Step.one Mist.kit)).mp h_3 h) ((Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) (u y)).mpr ((fun h h_3 ↦ Classical.byContradiction fun h_4 ↦ Mist.Rule.bridge_s (Tropic.Step.one Mist.kit) (u y) false h_4 h h_3) (Mist.Rule.bridge_np (u y) (u 1) false (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (u y) (u 1)) false h_2) _d24) ((fun h ↦ Classical.byContradiction fun h_3 ↦ (fun h h_4 ↦ (fun h h_5 ↦ _d1 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (u y))) true (Tropic.Pack.spot (Nat.pow 11 5)) _d25 (((((Tropic.Pack.spot (Nat.pow 11 5)).plus (Tropic.Pack.spot (Nat.pow 11 6))).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 11 7)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 11 4)).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap))).plus (Tropic.Pack.spot (Nat.pow 11 7))) (_d4 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (u y))) ((((Tropic.Pack.spot (Nat.pow 11 5)).plus (Tropic.Pack.spot (Nat.pow 11 6))).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 11 7)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 11 4)).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap))) (_d5 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (u y))) ((((Tropic.Pack.spot (Nat.pow 11 5)).plus (Tropic.Pack.spot (Nat.pow 11 6))).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 11 7)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 11 4)).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap))) (_d6 (((Tropic.Pack.spot (Nat.pow 11 5)).plus (Tropic.Pack.spot (Nat.pow 11 6))).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap).swap (_d7 (((Tropic.Pack.spot (Nat.pow 11 5)).plus (Tropic.Pack.spot (Nat.pow 11 6))).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap) (_d8 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (u y))) (Tropic.Pack.spot (Nat.pow 11 5)) _d25 (Real.log (u y)) (Tropic.Pack.spot (Nat.pow 11 6)) _d17 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 11 2)) _d10 (Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (u y))))) ((((Tropic.Pack.spot (Nat.pow 11 7)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 11 4)).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap)) (_d6 (((Tropic.Pack.spot (Nat.pow 11 7)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).swap (_d7 (((Tropic.Pack.spot (Nat.pow 11 7)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap) _d20) ((Tropic.Pack.spot (Nat.pow 11 4)).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap) _d13))) (Tropic.Pack.spot (Nat.pow 11 7)) (_d14 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (u y))) false (Tropic.Op.sub Mist.kit (Real.log (u y)) (Real.log (u 1))) (Tropic.Pack.spot (Nat.pow 11 7)) _d19 h)) 0 (_d15 ((((((Tropic.Pack.spot (Nat.pow 11 5)).plus (Tropic.Pack.spot (Nat.pow 11 6))).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 11 7)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 11 4)).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap))).plus (Tropic.Pack.spot (Nat.pow 11 7))).plus ((Tropic.Pack.spot (Nat.pow 11 5)).swap.times 1).swap) 11 (Eq.refl 11) (Eq.refl true)) h_5) h h_4) h h_3) (_d21 false (Mist.Rule.bridge_eq (u y) (u 1) h_2)))))) ((Iff.refl ¬cutBall K v = cutBall K u).mp e)) h)) _d23)) h_1)); (fun h h_1 ↦ _d1 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (u (y - 1)))) true (Tropic.Pack.spot (Nat.pow 11 0)) _d3 (((((Tropic.Pack.spot (Nat.pow 11 0)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 11 3)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 4)).swap).plus ((Tropic.Pack.spot (Nat.pow 11 4)).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap))).plus (Tropic.Pack.spot (Nat.pow 11 3)).swap) (_d4 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (u (y - 1)))) ((((Tropic.Pack.spot (Nat.pow 11 0)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 11 3)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 4)).swap).plus ((Tropic.Pack.spot (Nat.pow 11 4)).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap))) (_d5 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (u (y - 1)))) ((((Tropic.Pack.spot (Nat.pow 11 0)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 11 3)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 4)).swap).plus ((Tropic.Pack.spot (Nat.pow 11 4)).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap))) (_d6 (((Tropic.Pack.spot (Nat.pow 11 0)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap).swap (_d7 (((Tropic.Pack.spot (Nat.pow 11 0)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap) (_d8 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (u (y - 1)))) (Tropic.Pack.spot (Nat.pow 11 0)) _d3 (Real.log (u (y - 1))) (Tropic.Pack.spot (Nat.pow 11 1)) _d9 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 11 2)) _d10 (Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (u (y - 1)))))) ((((Tropic.Pack.spot (Nat.pow 11 3)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 4)).swap).plus ((Tropic.Pack.spot (Nat.pow 11 4)).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap)) (_d6 (((Tropic.Pack.spot (Nat.pow 11 3)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 4)).swap) (_d8 (Tropic.Op.sub Mist.kit (Real.log (u 1)) (Real.log (u (y - 1)))) (Tropic.Pack.spot (Nat.pow 11 3)) _d11 (Real.log (u (y - 1))) (Tropic.Pack.spot (Nat.pow 11 1)) _d9 (Real.log (u 1)) (Tropic.Pack.spot (Nat.pow 11 4)) _d12 (Tropic.Op.subRow Mist.kit (Real.log (u 1)) (Real.log (u (y - 1))))) ((Tropic.Pack.spot (Nat.pow 11 4)).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap) _d13))) (Tropic.Pack.spot (Nat.pow 11 3)).swap (_d14 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (u (y - 1)))) true (Tropic.Op.sub Mist.kit (Real.log (u 1)) (Real.log (u (y - 1)))) (Tropic.Pack.spot (Nat.pow 11 3)) _d11 h)) 0 (_d15 ((((((Tropic.Pack.spot (Nat.pow 11 0)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 11 3)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 4)).swap).plus ((Tropic.Pack.spot (Nat.pow 11 4)).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap))).plus (Tropic.Pack.spot (Nat.pow 11 3)).swap).plus ((Tropic.Pack.spot (Nat.pow 11 0)).swap.times 1).swap) 11 (Eq.refl 11) (Eq.refl true)) h_1) (Mist.Rule.bridge_lr (u 1) (u (y - 1)) false _d26 _d24) (Mist.Rule.bridge_s (Tropic.Step.one Mist.kit) (u (y - 1)) false _d22 ((fun h h_1 h_2 ↦ h_1 (Mist.Rule.bridge_nn (u 1) (u (y - 1)) true h h_2)) _d26 _d24))))
  obtain ⟨t,mem,quiet⟩ := quiet_product (h.orbit hf)
  let d := ∏ y ∈ t, y
  have hd : d ∈ K := box_prod_mem hk.box fun y hy => by
    obtain ⟨g,hg,rfl⟩ := (mem hy).2
    exact stay hg hf
  have vw : v (f*d) = w (f*d) := agree (mem_hush.mpr ⟨hk.box.mul_mem hf hd,quiet⟩)
  have vf : v f < 1 := (r v (.inl ⟨1,H.one_mem,slide_one _⟩)).2.mpr rfl
  have vd : v d ≤ 1 := prod_abs_le_one fun y hy => by
    obtain ⟨g,hg,rfl⟩ := (mem hy).2
    rw [← slide_inv]
    exact (r _ (.inl ⟨_,H.inv_mem hg,rfl⟩)).1
  by_contra! fail
  have unit (g) (hg : g ∈ H) : slide g w f = 1 := by
    have mem' : slide g w ∈ S := .inr ⟨g,hg,rfl⟩
    obtain ⟨le,lt⟩ := r _ mem'
    apply le.eq_or_lt.resolve_right
    intro sm'
    exact fail g hg (Twins.like (lt.mp sm') hk hz' nz sm (sz _ mem').symm)
  have wf : w f = 1 := by simpa using unit 1 H.one_mem
  have wd : w d = 1 := prod_abs_one fun y hy => by
    obtain ⟨g,hg,rfl⟩ := (mem hy).2
    rw [← slide_inv, unit _ (H.inv_mem hg)]
  focus (rename_i _ri0 _ _; open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ let _d0 := Tropic.Basis.mk 33 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (v f))) (Tropic.fork Mist.kit 1 (fun h ↦ Real.log (v f)) fun h ↦ Real.log (Tropic.Step.one Mist.kit))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (v d)) (Real.log (Tropic.Step.one Mist.kit))) fun h ↦ Real.log (v d)) (Tropic.fork Mist.kit 5 (fun h ↦ Real.log (v (f * d))) fun h ↦ Real.log (w (f * d))))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h ↦ Real.log (w f)) fun h ↦ Real.log (w d)) (Tropic.fork Mist.kit 9 (fun h ↦ Tropic.Op.add Mist.kit (Real.log (v f)) (Real.log (v d))) fun h ↦ Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (v f)) (Real.log (v d))) (Real.log (Tropic.Op.mul Mist.kit (v f) (v d))))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h ↦ Real.log (Tropic.Op.mul Mist.kit (v f) (v d))) fun h ↦ Tropic.Op.add Mist.kit (Real.log (w f)) (Real.log (w d))) (Tropic.fork Mist.kit 13 (fun h ↦ Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w f)) (Real.log (w d))) (Real.log (Tropic.Op.mul Mist.kit (w f) (w d)))) fun h ↦ Real.log (Tropic.Op.mul Mist.kit (w f) (w d)))))); have _d1 := Tropic.spot_intro Mist.kit _d0; have _d2 := _d1 0 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (v f))) 33 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (v f)))) (Eq.refl 33); have _d3 := Tropic.Lin.plus Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (v f))); have _d4 := Tropic.Lin.rzPlus Mist.kit _d0; have _d5 := Tropic.Lin.rzNeg Mist.kit _d0; have _d6 := Tropic.Lin.radd Mist.kit _d0; have _d7 := _d1 1 (Real.log (v f)) 33 (Eq.refl (Real.log (v f))) (Eq.refl 33); have _d8 := _d1 2 (Real.log (Tropic.Step.one Mist.kit)) 33 (Eq.refl (Real.log (Tropic.Step.one Mist.kit))) (Eq.refl 33); have _d9 := _d1 3 (Tropic.Op.sub Mist.kit (Real.log (v d)) (Real.log (Tropic.Step.one Mist.kit))) 33 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (v d)) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 33); have _d10 := _d1 4 (Real.log (v d)) 33 (Eq.refl (Real.log (v d))) (Eq.refl 33); have _d11 := Tropic.Lin.req Mist.kit _d0; have _d12 := _d11 (Real.log (v (f * d))) (Tropic.Pack.spot (Nat.pow 33 5)) (_d1 5 (Real.log (v (f * d))) 33 (Eq.refl (Real.log (v (f * d)))) (Eq.refl 33)); have _d13 := _d1 6 (Real.log (w (f * d))) 33 (Eq.refl (Real.log (w (f * d)))) (Eq.refl 33); have _d14 := Mist.Rule.eq_log (v (f * d)); have _d15 := _d1 7 (Real.log (w f)) 33 (Eq.refl (Real.log (w f))) (Eq.refl 33); have _d16 := _d1 8 (Real.log (w d)) 33 (Eq.refl (Real.log (w d))) (Eq.refl 33); have _d17 := Eq.refl (Tropic.Op.add Mist.kit (Real.log (v f)) (Real.log (v d))); have _d18 := _d1 9 (Tropic.Op.add Mist.kit (Real.log (v f)) (Real.log (v d))) 33 _d17 (Eq.refl 33); have _d19 := _d1 10 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (v f)) (Real.log (v d))) (Real.log (Tropic.Op.mul Mist.kit (v f) (v d)))) 33 (Eq.refl (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (v f)) (Real.log (v d))) (Real.log (Tropic.Op.mul Mist.kit (v f) (v d))))) (Eq.refl 33); have _d20 := _d1 11 (Real.log (Tropic.Op.mul Mist.kit (v f) (v d))) 33 (Eq.refl (Real.log (Tropic.Op.mul Mist.kit (v f) (v d)))) (Eq.refl 33); have _d21 := Mist.Abs.mul v f d; have _d22 := Eq.refl (Tropic.Op.add Mist.kit (Real.log (w f)) (Real.log (w d))); have _d23 := _d1 12 (Tropic.Op.add Mist.kit (Real.log (w f)) (Real.log (w d))) 33 _d22 (Eq.refl 33); have _d24 := _d1 13 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w f)) (Real.log (w d))) (Real.log (Tropic.Op.mul Mist.kit (w f) (w d)))) 33 (Eq.refl (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w f)) (Real.log (w d))) (Real.log (Tropic.Op.mul Mist.kit (w f) (w d))))) (Eq.refl 33); have _d25 := _d1 14 (Real.log (Tropic.Op.mul Mist.kit (w f) (w d))) 33 (Eq.refl (Real.log (Tropic.Op.mul Mist.kit (w f) (w d)))) (Eq.refl 33); have _d26 := Mist.Abs.mul w f d; have _d27 := Tropic.Lin.ofGood Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (v f))); have _d28 := _d27 true; have _d29 := Eq.refl (Tropic.Op.mul Mist.kit (v f) (v d)); have _d30 := (Mist.Abs.basic v f).left; have _d31 := Mist.Rule.eq_sign (v (f * d)); have _d32 := Eq.refl (Tropic.Op.mul Mist.kit (w f) (w d)); have _d33 := Mist.Rule.eq_sign (w f) (Tropic.Step.one Mist.kit); have _d34 := Mist.Rule.eq_sign (w d) (Tropic.Step.one Mist.kit); have _d35 := (Mist.Abs.basic w (∏ y ∈ t, y)).left; have _d36 := (fun h h_1 ↦ h ((Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) (v f)).mpr h_1)) ((Tropic.Op.ltNot Mist.kit (v f) (Tropic.Step.one Mist.kit)).mp vf); have _d37 := Mist.Rule.bridge_pn (Tropic.Step.one Mist.kit) (v f) false _d36 _d30; have _d38 := (fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit (w f) true h_1)) ((fun h h_1 ↦ h ((_d33 true wf).mp h_1)) _d37); have _d39 := Tropic.Step.prod_nz Mist.kit (w f) (w d) (Tropic.Op.mul Mist.kit (w f) (w d)) _d32 _d38 ((fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit (w d) true h_1)) ((fun h h_1 ↦ h ((_d34 true wd).mp h_1)) _d37)); (fun h h_1 h_2 h_3 ↦ Tropic.Lin.finish Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (v f))) true (Tropic.Pack.spot (Nat.pow 33 0)) _d2 ((((((((Tropic.Pack.spot (Nat.pow 33 0)).plus (Tropic.Pack.spot (Nat.pow 33 1))).plus (Tropic.Pack.spot (Nat.pow 33 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 33 3)).plus (Tropic.Pack.spot (Nat.pow 33 2))).plus (Tropic.Pack.spot (Nat.pow 33 4)).swap)).plus (((Tropic.Pack.spot (Nat.pow 33 5)).plus (Tropic.Pack.spot (Nat.pow 33 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 33 7)).plus (Tropic.Pack.spot (Nat.pow 33 2)).swap).plus ((Tropic.Pack.spot (Nat.pow 33 8)).plus (Tropic.Pack.spot (Nat.pow 33 2)).swap)))).plus (((((Tropic.Pack.spot (Nat.pow 33 1)).plus (Tropic.Pack.spot (Nat.pow 33 4))).plus (Tropic.Pack.spot (Nat.pow 33 9)).swap).plus ((((Tropic.Pack.spot (Nat.pow 33 10)).plus (Tropic.Pack.spot (Nat.pow 33 11))).plus (Tropic.Pack.spot (Nat.pow 33 9)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 33 5)).plus (Tropic.Pack.spot (Nat.pow 33 11)).swap).swap)).plus ((((Tropic.Pack.spot (Nat.pow 33 7)).plus (Tropic.Pack.spot (Nat.pow 33 8))).plus (Tropic.Pack.spot (Nat.pow 33 12)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 33 13)).plus (Tropic.Pack.spot (Nat.pow 33 14))).plus (Tropic.Pack.spot (Nat.pow 33 12)).swap).plus ((Tropic.Pack.spot (Nat.pow 33 6)).plus (Tropic.Pack.spot (Nat.pow 33 14)).swap))))).plus (Tropic.Pack.spot (Nat.pow 33 3)).swap).plus ((Tropic.Pack.spot (Nat.pow 33 10)).plus (Tropic.Pack.spot (Nat.pow 33 13)).swap)) (_d3 (((((((Tropic.Pack.spot (Nat.pow 33 0)).plus (Tropic.Pack.spot (Nat.pow 33 1))).plus (Tropic.Pack.spot (Nat.pow 33 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 33 3)).plus (Tropic.Pack.spot (Nat.pow 33 2))).plus (Tropic.Pack.spot (Nat.pow 33 4)).swap)).plus (((Tropic.Pack.spot (Nat.pow 33 5)).plus (Tropic.Pack.spot (Nat.pow 33 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 33 7)).plus (Tropic.Pack.spot (Nat.pow 33 2)).swap).plus ((Tropic.Pack.spot (Nat.pow 33 8)).plus (Tropic.Pack.spot (Nat.pow 33 2)).swap)))).plus (((((Tropic.Pack.spot (Nat.pow 33 1)).plus (Tropic.Pack.spot (Nat.pow 33 4))).plus (Tropic.Pack.spot (Nat.pow 33 9)).swap).plus ((((Tropic.Pack.spot (Nat.pow 33 10)).plus (Tropic.Pack.spot (Nat.pow 33 11))).plus (Tropic.Pack.spot (Nat.pow 33 9)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 33 5)).plus (Tropic.Pack.spot (Nat.pow 33 11)).swap).swap)).plus ((((Tropic.Pack.spot (Nat.pow 33 7)).plus (Tropic.Pack.spot (Nat.pow 33 8))).plus (Tropic.Pack.spot (Nat.pow 33 12)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 33 13)).plus (Tropic.Pack.spot (Nat.pow 33 14))).plus (Tropic.Pack.spot (Nat.pow 33 12)).swap).plus ((Tropic.Pack.spot (Nat.pow 33 6)).plus (Tropic.Pack.spot (Nat.pow 33 14)).swap))))).plus (Tropic.Pack.spot (Nat.pow 33 3)).swap) (_d3 ((((((Tropic.Pack.spot (Nat.pow 33 0)).plus (Tropic.Pack.spot (Nat.pow 33 1))).plus (Tropic.Pack.spot (Nat.pow 33 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 33 3)).plus (Tropic.Pack.spot (Nat.pow 33 2))).plus (Tropic.Pack.spot (Nat.pow 33 4)).swap)).plus (((Tropic.Pack.spot (Nat.pow 33 5)).plus (Tropic.Pack.spot (Nat.pow 33 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 33 7)).plus (Tropic.Pack.spot (Nat.pow 33 2)).swap).plus ((Tropic.Pack.spot (Nat.pow 33 8)).plus (Tropic.Pack.spot (Nat.pow 33 2)).swap)))).plus (((((Tropic.Pack.spot (Nat.pow 33 1)).plus (Tropic.Pack.spot (Nat.pow 33 4))).plus (Tropic.Pack.spot (Nat.pow 33 9)).swap).plus ((((Tropic.Pack.spot (Nat.pow 33 10)).plus (Tropic.Pack.spot (Nat.pow 33 11))).plus (Tropic.Pack.spot (Nat.pow 33 9)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 33 5)).plus (Tropic.Pack.spot (Nat.pow 33 11)).swap).swap)).plus ((((Tropic.Pack.spot (Nat.pow 33 7)).plus (Tropic.Pack.spot (Nat.pow 33 8))).plus (Tropic.Pack.spot (Nat.pow 33 12)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 33 13)).plus (Tropic.Pack.spot (Nat.pow 33 14))).plus (Tropic.Pack.spot (Nat.pow 33 12)).swap).plus ((Tropic.Pack.spot (Nat.pow 33 6)).plus (Tropic.Pack.spot (Nat.pow 33 14)).swap))))) (Tropic.Lin.ofZero Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (v f))) ((((((Tropic.Pack.spot (Nat.pow 33 0)).plus (Tropic.Pack.spot (Nat.pow 33 1))).plus (Tropic.Pack.spot (Nat.pow 33 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 33 3)).plus (Tropic.Pack.spot (Nat.pow 33 2))).plus (Tropic.Pack.spot (Nat.pow 33 4)).swap)).plus (((Tropic.Pack.spot (Nat.pow 33 5)).plus (Tropic.Pack.spot (Nat.pow 33 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 33 7)).plus (Tropic.Pack.spot (Nat.pow 33 2)).swap).plus ((Tropic.Pack.spot (Nat.pow 33 8)).plus (Tropic.Pack.spot (Nat.pow 33 2)).swap)))).plus (((((Tropic.Pack.spot (Nat.pow 33 1)).plus (Tropic.Pack.spot (Nat.pow 33 4))).plus (Tropic.Pack.spot (Nat.pow 33 9)).swap).plus ((((Tropic.Pack.spot (Nat.pow 33 10)).plus (Tropic.Pack.spot (Nat.pow 33 11))).plus (Tropic.Pack.spot (Nat.pow 33 9)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 33 5)).plus (Tropic.Pack.spot (Nat.pow 33 11)).swap).swap)).plus ((((Tropic.Pack.spot (Nat.pow 33 7)).plus (Tropic.Pack.spot (Nat.pow 33 8))).plus (Tropic.Pack.spot (Nat.pow 33 12)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 33 13)).plus (Tropic.Pack.spot (Nat.pow 33 14))).plus (Tropic.Pack.spot (Nat.pow 33 12)).swap).plus ((Tropic.Pack.spot (Nat.pow 33 6)).plus (Tropic.Pack.spot (Nat.pow 33 14)).swap))))) (_d4 (((((Tropic.Pack.spot (Nat.pow 33 0)).plus (Tropic.Pack.spot (Nat.pow 33 1))).plus (Tropic.Pack.spot (Nat.pow 33 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 33 3)).plus (Tropic.Pack.spot (Nat.pow 33 2))).plus (Tropic.Pack.spot (Nat.pow 33 4)).swap)).plus (((Tropic.Pack.spot (Nat.pow 33 5)).plus (Tropic.Pack.spot (Nat.pow 33 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 33 7)).plus (Tropic.Pack.spot (Nat.pow 33 2)).swap).plus ((Tropic.Pack.spot (Nat.pow 33 8)).plus (Tropic.Pack.spot (Nat.pow 33 2)).swap)))) (_d4 ((((Tropic.Pack.spot (Nat.pow 33 0)).plus (Tropic.Pack.spot (Nat.pow 33 1))).plus (Tropic.Pack.spot (Nat.pow 33 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 33 3)).plus (Tropic.Pack.spot (Nat.pow 33 2))).plus (Tropic.Pack.spot (Nat.pow 33 4)).swap)) (_d4 (((Tropic.Pack.spot (Nat.pow 33 0)).plus (Tropic.Pack.spot (Nat.pow 33 1))).plus (Tropic.Pack.spot (Nat.pow 33 2)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 33 0)).plus (Tropic.Pack.spot (Nat.pow 33 1))).plus (Tropic.Pack.spot (Nat.pow 33 2)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (v f))) (Tropic.Pack.spot (Nat.pow 33 0)) _d2 (Real.log (v f)) (Tropic.Pack.spot (Nat.pow 33 1)) _d7 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 33 2)) _d8 (Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (v f))))) (((Tropic.Pack.spot (Nat.pow 33 3)).plus (Tropic.Pack.spot (Nat.pow 33 2))).plus (Tropic.Pack.spot (Nat.pow 33 4)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (v d)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 33 3)) _d9 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 33 2)) _d8 (Real.log (v d)) (Tropic.Pack.spot (Nat.pow 33 4)) _d10 (Tropic.Op.subRow Mist.kit (Real.log (v d)) (Real.log (Tropic.Step.one Mist.kit))))) (((Tropic.Pack.spot (Nat.pow 33 5)).plus (Tropic.Pack.spot (Nat.pow 33 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 33 7)).plus (Tropic.Pack.spot (Nat.pow 33 2)).swap).plus ((Tropic.Pack.spot (Nat.pow 33 8)).plus (Tropic.Pack.spot (Nat.pow 33 2)).swap))) (_d4 ((Tropic.Pack.spot (Nat.pow 33 5)).plus (Tropic.Pack.spot (Nat.pow 33 6)).swap) (_d12 (Real.log (w (f * d))) (Tropic.Pack.spot (Nat.pow 33 6)) _d13 (_d14 (w (f * d)) vw)) (((Tropic.Pack.spot (Nat.pow 33 7)).plus (Tropic.Pack.spot (Nat.pow 33 2)).swap).plus ((Tropic.Pack.spot (Nat.pow 33 8)).plus (Tropic.Pack.spot (Nat.pow 33 2)).swap)) (_d4 ((Tropic.Pack.spot (Nat.pow 33 7)).plus (Tropic.Pack.spot (Nat.pow 33 2)).swap) (_d11 (Real.log (w f)) (Tropic.Pack.spot (Nat.pow 33 7)) _d15 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 33 2)) _d8 (Mist.Rule.eq_log (w f) (Tropic.Step.one Mist.kit) wf)) ((Tropic.Pack.spot (Nat.pow 33 8)).plus (Tropic.Pack.spot (Nat.pow 33 2)).swap) (_d11 (Real.log (w d)) (Tropic.Pack.spot (Nat.pow 33 8)) _d16 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 33 2)) _d8 (Mist.Rule.eq_log (w d) (Tropic.Step.one Mist.kit) wd))))) (((((Tropic.Pack.spot (Nat.pow 33 1)).plus (Tropic.Pack.spot (Nat.pow 33 4))).plus (Tropic.Pack.spot (Nat.pow 33 9)).swap).plus ((((Tropic.Pack.spot (Nat.pow 33 10)).plus (Tropic.Pack.spot (Nat.pow 33 11))).plus (Tropic.Pack.spot (Nat.pow 33 9)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 33 5)).plus (Tropic.Pack.spot (Nat.pow 33 11)).swap).swap)).plus ((((Tropic.Pack.spot (Nat.pow 33 7)).plus (Tropic.Pack.spot (Nat.pow 33 8))).plus (Tropic.Pack.spot (Nat.pow 33 12)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 33 13)).plus (Tropic.Pack.spot (Nat.pow 33 14))).plus (Tropic.Pack.spot (Nat.pow 33 12)).swap).plus ((Tropic.Pack.spot (Nat.pow 33 6)).plus (Tropic.Pack.spot (Nat.pow 33 14)).swap)))) (_d4 ((((Tropic.Pack.spot (Nat.pow 33 1)).plus (Tropic.Pack.spot (Nat.pow 33 4))).plus (Tropic.Pack.spot (Nat.pow 33 9)).swap).plus ((((Tropic.Pack.spot (Nat.pow 33 10)).plus (Tropic.Pack.spot (Nat.pow 33 11))).plus (Tropic.Pack.spot (Nat.pow 33 9)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 33 5)).plus (Tropic.Pack.spot (Nat.pow 33 11)).swap).swap)) (_d4 (((Tropic.Pack.spot (Nat.pow 33 1)).plus (Tropic.Pack.spot (Nat.pow 33 4))).plus (Tropic.Pack.spot (Nat.pow 33 9)).swap) (_d6 (Real.log (v f)) (Tropic.Pack.spot (Nat.pow 33 1)) _d7 (Real.log (v d)) (Tropic.Pack.spot (Nat.pow 33 4)) _d10 (Tropic.Op.add Mist.kit (Real.log (v f)) (Real.log (v d))) (Tropic.Pack.spot (Nat.pow 33 9)) _d18 _d17) ((((Tropic.Pack.spot (Nat.pow 33 10)).plus (Tropic.Pack.spot (Nat.pow 33 11))).plus (Tropic.Pack.spot (Nat.pow 33 9)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 33 5)).plus (Tropic.Pack.spot (Nat.pow 33 11)).swap).swap) (_d4 (((Tropic.Pack.spot (Nat.pow 33 10)).plus (Tropic.Pack.spot (Nat.pow 33 11))).plus (Tropic.Pack.spot (Nat.pow 33 9)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 33 10)).plus (Tropic.Pack.spot (Nat.pow 33 11))).plus (Tropic.Pack.spot (Nat.pow 33 9)).swap) (_d6 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (v f)) (Real.log (v d))) (Real.log (Tropic.Op.mul Mist.kit (v f) (v d)))) (Tropic.Pack.spot (Nat.pow 33 10)) _d19 (Real.log (Tropic.Op.mul Mist.kit (v f) (v d))) (Tropic.Pack.spot (Nat.pow 33 11)) _d20 (Tropic.Op.add Mist.kit (Real.log (v f)) (Real.log (v d))) (Tropic.Pack.spot (Nat.pow 33 9)) _d18 (Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log (v f)) (Real.log (v d))) (Real.log (Tropic.Op.mul Mist.kit (v f) (v d)))))) ((Tropic.Pack.spot (Nat.pow 33 5)).plus (Tropic.Pack.spot (Nat.pow 33 11)).swap).swap (_d5 ((Tropic.Pack.spot (Nat.pow 33 5)).plus (Tropic.Pack.spot (Nat.pow 33 11)).swap) (_d12 (Real.log (Tropic.Op.mul Mist.kit (v f) (v d))) (Tropic.Pack.spot (Nat.pow 33 11)) _d20 (_d14 (Tropic.Op.mul Mist.kit (v f) (v d)) _d21))))) ((((Tropic.Pack.spot (Nat.pow 33 7)).plus (Tropic.Pack.spot (Nat.pow 33 8))).plus (Tropic.Pack.spot (Nat.pow 33 12)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 33 13)).plus (Tropic.Pack.spot (Nat.pow 33 14))).plus (Tropic.Pack.spot (Nat.pow 33 12)).swap).plus ((Tropic.Pack.spot (Nat.pow 33 6)).plus (Tropic.Pack.spot (Nat.pow 33 14)).swap))) (_d4 (((Tropic.Pack.spot (Nat.pow 33 7)).plus (Tropic.Pack.spot (Nat.pow 33 8))).plus (Tropic.Pack.spot (Nat.pow 33 12)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 33 7)).plus (Tropic.Pack.spot (Nat.pow 33 8))).plus (Tropic.Pack.spot (Nat.pow 33 12)).swap) (_d6 (Real.log (w f)) (Tropic.Pack.spot (Nat.pow 33 7)) _d15 (Real.log (w d)) (Tropic.Pack.spot (Nat.pow 33 8)) _d16 (Tropic.Op.add Mist.kit (Real.log (w f)) (Real.log (w d))) (Tropic.Pack.spot (Nat.pow 33 12)) _d23 _d22)) ((((Tropic.Pack.spot (Nat.pow 33 13)).plus (Tropic.Pack.spot (Nat.pow 33 14))).plus (Tropic.Pack.spot (Nat.pow 33 12)).swap).plus ((Tropic.Pack.spot (Nat.pow 33 6)).plus (Tropic.Pack.spot (Nat.pow 33 14)).swap)) (_d4 (((Tropic.Pack.spot (Nat.pow 33 13)).plus (Tropic.Pack.spot (Nat.pow 33 14))).plus (Tropic.Pack.spot (Nat.pow 33 12)).swap) (_d6 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w f)) (Real.log (w d))) (Real.log (Tropic.Op.mul Mist.kit (w f) (w d)))) (Tropic.Pack.spot (Nat.pow 33 13)) _d24 (Real.log (Tropic.Op.mul Mist.kit (w f) (w d))) (Tropic.Pack.spot (Nat.pow 33 14)) _d25 (Tropic.Op.add Mist.kit (Real.log (w f)) (Real.log (w d))) (Tropic.Pack.spot (Nat.pow 33 12)) _d23 (Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log (w f)) (Real.log (w d))) (Real.log (Tropic.Op.mul Mist.kit (w f) (w d))))) ((Tropic.Pack.spot (Nat.pow 33 6)).plus (Tropic.Pack.spot (Nat.pow 33 14)).swap) (_d11 (Real.log (w (f * d))) (Tropic.Pack.spot (Nat.pow 33 6)) _d13 (Real.log (Tropic.Op.mul Mist.kit (w f) (w d))) (Tropic.Pack.spot (Nat.pow 33 14)) _d25 (Mist.Rule.eq_log (w (f * d)) (Tropic.Op.mul Mist.kit (w f) (w d)) _d26))))))) (Tropic.Pack.spot (Nat.pow 33 3)).swap (_d28 (Tropic.Op.sub Mist.kit (Real.log (v d)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 33 3)) _d9 h)) ((Tropic.Pack.spot (Nat.pow 33 10)).plus (Tropic.Pack.spot (Nat.pow 33 13)).swap) (_d3 (Tropic.Pack.spot (Nat.pow 33 10)) (_d27 false (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (v f)) (Real.log (v d))) (Real.log (Tropic.Op.mul Mist.kit (v f) (v d)))) (Tropic.Pack.spot (Nat.pow 33 10)) _d19 h_1) (Tropic.Pack.spot (Nat.pow 33 13)).swap (_d28 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w f)) (Real.log (w d))) (Real.log (Tropic.Op.mul Mist.kit (w f) (w d)))) (Tropic.Pack.spot (Nat.pow 33 13)) _d24 h_2))) 0 (Tropic.checked Mist.kit _d0 (((((((((Tropic.Pack.spot (Nat.pow 33 0)).plus (Tropic.Pack.spot (Nat.pow 33 1))).plus (Tropic.Pack.spot (Nat.pow 33 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 33 3)).plus (Tropic.Pack.spot (Nat.pow 33 2))).plus (Tropic.Pack.spot (Nat.pow 33 4)).swap)).plus (((Tropic.Pack.spot (Nat.pow 33 5)).plus (Tropic.Pack.spot (Nat.pow 33 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 33 7)).plus (Tropic.Pack.spot (Nat.pow 33 2)).swap).plus ((Tropic.Pack.spot (Nat.pow 33 8)).plus (Tropic.Pack.spot (Nat.pow 33 2)).swap)))).plus (((((Tropic.Pack.spot (Nat.pow 33 1)).plus (Tropic.Pack.spot (Nat.pow 33 4))).plus (Tropic.Pack.spot (Nat.pow 33 9)).swap).plus ((((Tropic.Pack.spot (Nat.pow 33 10)).plus (Tropic.Pack.spot (Nat.pow 33 11))).plus (Tropic.Pack.spot (Nat.pow 33 9)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 33 5)).plus (Tropic.Pack.spot (Nat.pow 33 11)).swap).swap)).plus ((((Tropic.Pack.spot (Nat.pow 33 7)).plus (Tropic.Pack.spot (Nat.pow 33 8))).plus (Tropic.Pack.spot (Nat.pow 33 12)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 33 13)).plus (Tropic.Pack.spot (Nat.pow 33 14))).plus (Tropic.Pack.spot (Nat.pow 33 12)).swap).plus ((Tropic.Pack.spot (Nat.pow 33 6)).plus (Tropic.Pack.spot (Nat.pow 33 14)).swap))))).plus (Tropic.Pack.spot (Nat.pow 33 3)).swap).plus ((Tropic.Pack.spot (Nat.pow 33 10)).plus (Tropic.Pack.spot (Nat.pow 33 13)).swap)).plus ((Tropic.Pack.spot (Nat.pow 33 0)).swap.times 1).swap) 33 (Eq.refl 33) (Eq.refl true)) h_3) (Mist.Rule.bridge_lr (v d) (Tropic.Step.one Mist.kit) false ((Tropic.Op.leSub Mist.kit (v d) (Tropic.Step.one Mist.kit)).mp vd) ((fun h h_1 h_2 ↦ h_1 (Tropic.Step.prod_sign Mist.kit (v f) (v d) (Tropic.Op.mul Mist.kit (v f) (v d)) _d29 false true h h_2)) _d30 ((fun h h_1 ↦ h ((_d31 (Tropic.Op.mul Mist.kit (v f) (v d)) true _d21).mpr h_1)) ((fun h h_1 ↦ h ((_d31 (w (f * d)) true vw).mp h_1)) ((fun h h_1 ↦ h ((Mist.Rule.eq_sign (w (f * d)) (Tropic.Op.mul Mist.kit (w f) (w d)) true _d26).mp h_1)) ((fun h h_1 h_2 ↦ h_1 (Tropic.Step.sign_zero Mist.kit (Tropic.Op.mul Mist.kit (w f) (w d)) h h_2)) (Tropic.Step.prod_sign Mist.kit (w f) (w d) (Tropic.Op.mul Mist.kit (w f) (w d)) _d32 false false ((_d33 false wf).mpr ((_d34 false wd).mp _d35)) _d35) _d39)))))) (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (v f)) (Real.log (v d))) (Real.log (Tropic.Op.mul Mist.kit (v f) (v d)))) false (Mist.Rule.log_mul (v f) (v d) (Tropic.Op.mul Mist.kit (v f) (v d)) _d29 (Tropic.Step.prod_nz Mist.kit (v f) (v d) (Tropic.Op.mul Mist.kit (v f) (v d)) _d29 ((fun h h_1 h_2 ↦ h_1 (h.mp h_2)) (Mist.Abs.basic v f).right ((fun h h_1 h_2 ↦ h_1 (h.mpr h_2)) (Mist.Abs.basic w f).right _d38)) ((fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit (v d) true h_1)) ((fun h h_1 h_2 ↦ h_1 (Tropic.Step.prod_sign Mist.kit (v f) (v d) (Tropic.Op.mul Mist.kit (v f) (v d)) _d29 false true h h_2)) _d30 ((fun h h_1 ↦ h ((_d31 (Tropic.Op.mul Mist.kit (v f) (v d)) true _d21).mpr h_1)) ((fun h h_1 ↦ h ((_d31 (w (f * d)) true vw).mp h_1)) ((fun h h_1 ↦ h ((Mist.Rule.eq_sign (w (f * d)) (Tropic.Op.mul Mist.kit (w f) (w d)) true _d26).mp h_1)) ((fun h h_1 h_2 ↦ h_1 (Tropic.Step.sign_zero Mist.kit (Tropic.Op.mul Mist.kit (w f) (w d)) h h_2)) (Tropic.Step.prod_sign Mist.kit (w f) (w d) (Tropic.Op.mul Mist.kit (w f) (w d)) _d32 false false ((_d33 false wf).mpr ((_d34 false wd).mp _d35)) _d35) _d39))))))))) (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (w f)) (Real.log (w d))) (Real.log (Tropic.Op.mul Mist.kit (w f) (w d)))) true (Mist.Rule.log_mul (w f) (w d) (Tropic.Op.mul Mist.kit (w f) (w d)) _d32 _d39)) (Mist.Rule.bridge_s (Tropic.Step.one Mist.kit) (v f) false _d36 ((fun h h_1 h_2 ↦ h_1 (Tropic.Step.sign_zero Mist.kit (v f) h h_2)) _d30 ((fun h h_1 h_2 ↦ h_1 (h.mp h_2)) (Mist.Abs.basic v f).right ((fun h h_1 h_2 ↦ h_1 (h.mpr h_2)) (Mist.Abs.basic w f).right _d38))))))

end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Crisp -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Silk


open Polynomial

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {v w : AbsoluteValue F ℝ} {t : F} {p : Polynomial k}

structure Crisp (k : Type*) [Field k] [Algebra k F]
    (v : AbsoluteValue F ℝ) (t : F) : Prop where
  na : IsNonarchimedean v
  one : v t = 1
  lower : ∀ c, 1 ≤ v (t - algebraMap k F c)

lemma Crisp.add (h : Crisp k v t) (c : k) :
    v (t + algebraMap k F c) = max 1 (v (algebraMap k F c)) := by
  have : Mist.Ultra v := ⟨h.na⟩
  have e := h.lower (-c)
  rw [map_neg,sub_neg_eq_add] at e
  apply le_antisymm
  · exact (h.na _ _).trans (by rw [h.one])
  · refine max_le e ?_
    have h1 := h.na (t + algebraMap k F c) (-t)
    rw [show t + algebraMap k F c + -t = algebraMap k F c by abel, v.map_neg, h.one] at h1
    exact h1.trans (max_le le_rfl e)

lemma Crisp.same (h : Crisp k v t) (g : Crisp k w t)
    (base : ∀ c, v (algebraMap k F c) = w (algebraMap k F c))
    (sp : p.Splits) :
    v (aeval t p) = w (aeval t p) := by
  induction sp using Submonoid.closure_induction with
  | one => simp
  | mul _ _ _ _ ih jh => simp [ih,jh]
  | mem _ gen =>
    rcases gen with ⟨a,rfl⟩|⟨a,rfl⟩
    · simp [base]
    · simp [h.add,g.add,base]

lemma bound_sum (na : IsNonarchimedean v) {c : ℝ} (hc : 0 ≤ c)
    {α : Type*} (s : Finset α) (f : α → F) (hf : ∀ i ∈ s, v (f i) ≤ c) :
    v (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at hf
    exact (na ..).trans (max_le hf.1 (ih hf.2))

lemma Crisp.coeff (h : Crisp k v t) (sp : p.Splits) (n : ℕ) :
    v (algebraMap k F (p.coeff n)) ≤ v (aeval t p) := by
  have : Mist.Ultra v := ⟨h.na⟩
  induction sp using Submonoid.closure_induction generalizing n with
  | one =>
    rw [coeff_one,map_one]; split <;> simp
  | mul _ _ _ _ ih jh =>
    rw [coeff_mul,map_sum,map_mul]
    refine bound_sum h.na (v.nonneg _) _ _ (fun i _ => ?_)
    rw [map_mul]
    focus (rename_i _ri0 _ri1 _ri2 _ri3 _ri4 _ _ _; open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ let _d0 := Tropic.Basis.mk 31 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (v ((algebraMap k F) (_ri3.coeff i.1) * (algebraMap k F) (_ri4.coeff i.2)))) (Real.log (v ((aeval t) _ri3 * (aeval t) _ri4)))) (Tropic.fork Mist.kit 1 (fun h ↦ Real.log (v ((aeval t) _ri3 * (aeval t) _ri4))) fun h ↦ Real.log (v ((algebraMap k F) (_ri3.coeff i.1) * (algebraMap k F) (_ri4.coeff i.2))))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (v ((algebraMap k F) (_ri3.coeff i.1)))) (Real.log (v ((aeval t) _ri3)))) fun h ↦ Real.log (v ((aeval t) _ri3))) (Tropic.fork Mist.kit 5 (fun h ↦ Real.log (v ((algebraMap k F) (_ri3.coeff i.1)))) fun h ↦ Tropic.Op.sub Mist.kit (Real.log (v ((algebraMap k F) (_ri4.coeff i.2)))) (Real.log (v ((aeval t) _ri4)))))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h ↦ Real.log (v ((aeval t) _ri4))) fun h ↦ Real.log (v ((algebraMap k F) (_ri4.coeff i.2)))) (Tropic.fork Mist.kit 9 (fun h ↦ Tropic.Op.add Mist.kit (Real.log (v ((algebraMap k F) (_ri3.coeff i.1)))) (Real.log (v ((algebraMap k F) (_ri4.coeff i.2))))) fun h ↦ Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (v ((algebraMap k F) (_ri3.coeff i.1)))) (Real.log (v ((algebraMap k F) (_ri4.coeff i.2))))) (Real.log (Tropic.Op.mul Mist.kit (v ((algebraMap k F) (_ri3.coeff i.1))) (v ((algebraMap k F) (_ri4.coeff i.2))))))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h ↦ Real.log (Tropic.Op.mul Mist.kit (v ((algebraMap k F) (_ri3.coeff i.1))) (v ((algebraMap k F) (_ri4.coeff i.2))))) fun h ↦ Tropic.Op.add Mist.kit (Real.log (v ((aeval t) _ri3))) (Real.log (v ((aeval t) _ri4)))) (Tropic.fork Mist.kit 13 (fun h ↦ Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (v ((aeval t) _ri3))) (Real.log (v ((aeval t) _ri4)))) (Real.log (Tropic.Op.mul Mist.kit (v ((aeval t) _ri3)) (v ((aeval t) _ri4))))) fun h ↦ Real.log (Tropic.Op.mul Mist.kit (v ((aeval t) _ri3)) (v ((aeval t) _ri4))))))); have _d1 := Tropic.spot_intro Mist.kit _d0; have _d2 := _d1 0 (Tropic.Op.sub Mist.kit (Real.log (v ((algebraMap k F) (_ri3.coeff i.1) * (algebraMap k F) (_ri4.coeff i.2)))) (Real.log (v ((aeval t) _ri3 * (aeval t) _ri4)))) 31 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (v ((algebraMap k F) (_ri3.coeff i.1) * (algebraMap k F) (_ri4.coeff i.2)))) (Real.log (v ((aeval t) _ri3 * (aeval t) _ri4))))) (Eq.refl 31); have _d3 := Tropic.Lin.plus Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (v ((algebraMap k F) (_ri3.coeff i.1) * (algebraMap k F) (_ri4.coeff i.2)))) (Real.log (v ((aeval t) _ri3 * (aeval t) _ri4)))); have _d4 := Tropic.Lin.rzPlus Mist.kit _d0; have _d5 := Tropic.Lin.rzNeg Mist.kit _d0; have _d6 := Tropic.Lin.radd Mist.kit _d0; have _d7 := _d1 1 (Real.log (v ((aeval t) _ri3 * (aeval t) _ri4))) 31 (Eq.refl (Real.log (v ((aeval t) _ri3 * (aeval t) _ri4)))) (Eq.refl 31); have _d8 := _d1 2 (Real.log (v ((algebraMap k F) (_ri3.coeff i.1) * (algebraMap k F) (_ri4.coeff i.2)))) 31 (Eq.refl (Real.log (v ((algebraMap k F) (_ri3.coeff i.1) * (algebraMap k F) (_ri4.coeff i.2))))) (Eq.refl 31); have _d9 := _d1 3 (Tropic.Op.sub Mist.kit (Real.log (v ((algebraMap k F) (_ri3.coeff i.1)))) (Real.log (v ((aeval t) _ri3)))) 31 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (v ((algebraMap k F) (_ri3.coeff i.1)))) (Real.log (v ((aeval t) _ri3))))) (Eq.refl 31); have _d10 := _d1 4 (Real.log (v ((aeval t) _ri3))) 31 (Eq.refl (Real.log (v ((aeval t) _ri3)))) (Eq.refl 31); have _d11 := _d1 5 (Real.log (v ((algebraMap k F) (_ri3.coeff i.1)))) 31 (Eq.refl (Real.log (v ((algebraMap k F) (_ri3.coeff i.1))))) (Eq.refl 31); have _d12 := _d1 6 (Tropic.Op.sub Mist.kit (Real.log (v ((algebraMap k F) (_ri4.coeff i.2)))) (Real.log (v ((aeval t) _ri4)))) 31 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (v ((algebraMap k F) (_ri4.coeff i.2)))) (Real.log (v ((aeval t) _ri4))))) (Eq.refl 31); have _d13 := _d1 7 (Real.log (v ((aeval t) _ri4))) 31 (Eq.refl (Real.log (v ((aeval t) _ri4)))) (Eq.refl 31); have _d14 := _d1 8 (Real.log (v ((algebraMap k F) (_ri4.coeff i.2)))) 31 (Eq.refl (Real.log (v ((algebraMap k F) (_ri4.coeff i.2))))) (Eq.refl 31); have _d15 := Eq.refl (Tropic.Op.add Mist.kit (Real.log (v ((algebraMap k F) (_ri3.coeff i.1)))) (Real.log (v ((algebraMap k F) (_ri4.coeff i.2))))); have _d16 := _d1 9 (Tropic.Op.add Mist.kit (Real.log (v ((algebraMap k F) (_ri3.coeff i.1)))) (Real.log (v ((algebraMap k F) (_ri4.coeff i.2))))) 31 _d15 (Eq.refl 31); have _d17 := _d1 10 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (v ((algebraMap k F) (_ri3.coeff i.1)))) (Real.log (v ((algebraMap k F) (_ri4.coeff i.2))))) (Real.log (Tropic.Op.mul Mist.kit (v ((algebraMap k F) (_ri3.coeff i.1))) (v ((algebraMap k F) (_ri4.coeff i.2)))))) 31 (Eq.refl (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (v ((algebraMap k F) (_ri3.coeff i.1)))) (Real.log (v ((algebraMap k F) (_ri4.coeff i.2))))) (Real.log (Tropic.Op.mul Mist.kit (v ((algebraMap k F) (_ri3.coeff i.1))) (v ((algebraMap k F) (_ri4.coeff i.2))))))) (Eq.refl 31); have _d18 := _d1 11 (Real.log (Tropic.Op.mul Mist.kit (v ((algebraMap k F) (_ri3.coeff i.1))) (v ((algebraMap k F) (_ri4.coeff i.2))))) 31 (Eq.refl (Real.log (Tropic.Op.mul Mist.kit (v ((algebraMap k F) (_ri3.coeff i.1))) (v ((algebraMap k F) (_ri4.coeff i.2)))))) (Eq.refl 31); have _d19 := Tropic.Lin.req Mist.kit _d0; have _d20 := Mist.Abs.mul v ((algebraMap k F) (_ri3.coeff i.1)) ((algebraMap k F) (_ri4.coeff i.2)); have _d21 := Eq.refl (Tropic.Op.add Mist.kit (Real.log (v ((aeval t) _ri3))) (Real.log (v ((aeval t) _ri4)))); have _d22 := _d1 12 (Tropic.Op.add Mist.kit (Real.log (v ((aeval t) _ri3))) (Real.log (v ((aeval t) _ri4)))) 31 _d21 (Eq.refl 31); have _d23 := _d1 13 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (v ((aeval t) _ri3))) (Real.log (v ((aeval t) _ri4)))) (Real.log (Tropic.Op.mul Mist.kit (v ((aeval t) _ri3)) (v ((aeval t) _ri4))))) 31 (Eq.refl (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (v ((aeval t) _ri3))) (Real.log (v ((aeval t) _ri4)))) (Real.log (Tropic.Op.mul Mist.kit (v ((aeval t) _ri3)) (v ((aeval t) _ri4)))))) (Eq.refl 31); have _d24 := _d1 14 (Real.log (Tropic.Op.mul Mist.kit (v ((aeval t) _ri3)) (v ((aeval t) _ri4)))) 31 (Eq.refl (Real.log (Tropic.Op.mul Mist.kit (v ((aeval t) _ri3)) (v ((aeval t) _ri4))))) (Eq.refl 31); have _d25 := Mist.Abs.mul v ((aeval t) _ri3) ((aeval t) _ri4); have _d26 := Tropic.Lin.ofGood Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (v ((algebraMap k F) (_ri3.coeff i.1) * (algebraMap k F) (_ri4.coeff i.2)))) (Real.log (v ((aeval t) _ri3 * (aeval t) _ri4)))); have _d27 := _d26 true; have _d28 := (Tropic.Op.leSub Mist.kit (v ((algebraMap k F) (_ri3.coeff i.1))) (v ((aeval t) _ri3))).mp (ih i.1); have _d29 := Eq.refl (Tropic.Op.mul Mist.kit (v ((algebraMap k F) (_ri3.coeff i.1))) (v ((algebraMap k F) (_ri4.coeff i.2)))); have _d30 := Tropic.Step.prod_sign Mist.kit (v ((algebraMap k F) (_ri3.coeff i.1))) (v ((algebraMap k F) (_ri4.coeff i.2))) (Tropic.Op.mul Mist.kit (v ((algebraMap k F) (_ri3.coeff i.1))) (v ((algebraMap k F) (_ri4.coeff i.2)))) _d29; have _d31 := (fun h h_1 ↦ h ((Tropic.Op.leSub Mist.kit (v ((algebraMap k F) (_ri3.coeff i.1) * (algebraMap k F) (_ri4.coeff i.2))) (v ((aeval t) _ri3 * (aeval t) _ri4))).mpr h_1)) h; have _d32 := Mist.Rule.eq_sign (v ((aeval t) _ri3 * (aeval t) _ri4)) (Tropic.Op.mul Mist.kit (v ((aeval t) _ri3)) (v ((aeval t) _ri4))); have _d33 := Eq.refl (Tropic.Op.mul Mist.kit (v ((aeval t) _ri3)) (v ((aeval t) _ri4))); have _d34 := Tropic.Step.prod_sign Mist.kit (v ((aeval t) _ri3)) (v ((aeval t) _ri4)) (Tropic.Op.mul Mist.kit (v ((aeval t) _ri3)) (v ((aeval t) _ri4))) _d33 false false (Mist.Abs.basic v ((aeval t) _ri3)).left (Mist.Abs.basic v ((aeval t) _ri4)).left; have _d35 := (fun h h_1 ↦ h ((Mist.Rule.eq_sign (v ((algebraMap k F) (_ri3.coeff i.1) * (algebraMap k F) (_ri4.coeff i.2))) (Tropic.Op.mul Mist.kit (v ((algebraMap k F) (_ri3.coeff i.1))) (v ((algebraMap k F) (_ri4.coeff i.2)))) true _d20).mpr h_1)) (Mist.Rule.bridge_pn (v ((algebraMap k F) (_ri3.coeff i.1) * (algebraMap k F) (_ri4.coeff i.2))) (v ((aeval t) _ri3 * (aeval t) _ri4)) false _d31 ((_d32 false _d25).mpr _d34)); have _d36 := (fun h h_1 h_2 ↦ h_1 (_d30 true false h_2 h)) (Mist.Abs.basic v ((algebraMap k F) (_ri4.coeff i.2))).left _d35; have _d37 := (Tropic.Op.leSub Mist.kit (v ((algebraMap k F) (_ri4.coeff i.2))) (v ((aeval t) _ri4))).mp (jh i.2); have _d38 := (fun h h_1 h_2 ↦ h_1 (_d30 false true h h_2)) (Mist.Abs.basic v ((algebraMap k F) (_ri3.coeff i.1))).left _d35; have _d39 := Tropic.Step.prod_nz Mist.kit (v ((aeval t) _ri3)) (v ((aeval t) _ri4)) (Tropic.Op.mul Mist.kit (v ((aeval t) _ri3)) (v ((aeval t) _ri4))) _d33 ((fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit (v ((aeval t) _ri3)) true h_1)) ((fun h h_1 h_2 ↦ h_1 (Mist.Rule.bridge_nn (v ((algebraMap k F) (_ri3.coeff i.1))) (v ((aeval t) _ri3)) true h h_2)) _d28 _d36)) ((fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit (v ((aeval t) _ri4)) true h_1)) ((fun h h_1 h_2 ↦ h_1 (Mist.Rule.bridge_nn (v ((algebraMap k F) (_ri4.coeff i.2))) (v ((aeval t) _ri4)) true h h_2)) _d37 _d38)); (fun h h_1 h_2 h_3 h_4 ↦ Tropic.Lin.finish Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (v ((algebraMap k F) (_ri3.coeff i.1) * (algebraMap k F) (_ri4.coeff i.2)))) (Real.log (v ((aeval t) _ri3 * (aeval t) _ri4)))) true (Tropic.Pack.spot (Nat.pow 31 0)) _d2 ((((((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 5)).swap)).plus ((((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 7))).plus (Tropic.Pack.spot (Nat.pow 31 8)).swap).plus (((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 8))).plus (Tropic.Pack.spot (Nat.pow 31 9)).swap))).plus (((((Tropic.Pack.spot (Nat.pow 31 10)).plus (Tropic.Pack.spot (Nat.pow 31 11))).plus (Tropic.Pack.spot (Nat.pow 31 9)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 31 2)).plus (Tropic.Pack.spot (Nat.pow 31 11)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 4)).plus (Tropic.Pack.spot (Nat.pow 31 7))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 31 13)).plus (Tropic.Pack.spot (Nat.pow 31 14))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 1)).plus (Tropic.Pack.spot (Nat.pow 31 14)).swap))))).plus (Tropic.Pack.spot (Nat.pow 31 3)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 6)).swap.plus ((Tropic.Pack.spot (Nat.pow 31 10)).plus (Tropic.Pack.spot (Nat.pow 31 13)).swap))) (_d3 (((((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 5)).swap)).plus ((((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 7))).plus (Tropic.Pack.spot (Nat.pow 31 8)).swap).plus (((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 8))).plus (Tropic.Pack.spot (Nat.pow 31 9)).swap))).plus (((((Tropic.Pack.spot (Nat.pow 31 10)).plus (Tropic.Pack.spot (Nat.pow 31 11))).plus (Tropic.Pack.spot (Nat.pow 31 9)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 31 2)).plus (Tropic.Pack.spot (Nat.pow 31 11)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 4)).plus (Tropic.Pack.spot (Nat.pow 31 7))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 31 13)).plus (Tropic.Pack.spot (Nat.pow 31 14))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 1)).plus (Tropic.Pack.spot (Nat.pow 31 14)).swap))))).plus (Tropic.Pack.spot (Nat.pow 31 3)).swap) (_d3 ((((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 5)).swap)).plus ((((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 7))).plus (Tropic.Pack.spot (Nat.pow 31 8)).swap).plus (((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 8))).plus (Tropic.Pack.spot (Nat.pow 31 9)).swap))).plus (((((Tropic.Pack.spot (Nat.pow 31 10)).plus (Tropic.Pack.spot (Nat.pow 31 11))).plus (Tropic.Pack.spot (Nat.pow 31 9)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 31 2)).plus (Tropic.Pack.spot (Nat.pow 31 11)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 4)).plus (Tropic.Pack.spot (Nat.pow 31 7))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 31 13)).plus (Tropic.Pack.spot (Nat.pow 31 14))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 1)).plus (Tropic.Pack.spot (Nat.pow 31 14)).swap))))) (Tropic.Lin.ofZero Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (v ((algebraMap k F) (_ri3.coeff i.1) * (algebraMap k F) (_ri4.coeff i.2)))) (Real.log (v ((aeval t) _ri3 * (aeval t) _ri4)))) ((((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 5)).swap)).plus ((((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 7))).plus (Tropic.Pack.spot (Nat.pow 31 8)).swap).plus (((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 8))).plus (Tropic.Pack.spot (Nat.pow 31 9)).swap))).plus (((((Tropic.Pack.spot (Nat.pow 31 10)).plus (Tropic.Pack.spot (Nat.pow 31 11))).plus (Tropic.Pack.spot (Nat.pow 31 9)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 31 2)).plus (Tropic.Pack.spot (Nat.pow 31 11)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 4)).plus (Tropic.Pack.spot (Nat.pow 31 7))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 31 13)).plus (Tropic.Pack.spot (Nat.pow 31 14))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 1)).plus (Tropic.Pack.spot (Nat.pow 31 14)).swap))))) (_d4 (((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 5)).swap)).plus ((((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 7))).plus (Tropic.Pack.spot (Nat.pow 31 8)).swap).plus (((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 8))).plus (Tropic.Pack.spot (Nat.pow 31 9)).swap))) (_d4 ((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 5)).swap)) (_d4 (((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (v ((algebraMap k F) (_ri3.coeff i.1) * (algebraMap k F) (_ri4.coeff i.2)))) (Real.log (v ((aeval t) _ri3 * (aeval t) _ri4)))) (Tropic.Pack.spot (Nat.pow 31 0)) _d2 (Real.log (v ((aeval t) _ri3 * (aeval t) _ri4))) (Tropic.Pack.spot (Nat.pow 31 1)) _d7 (Real.log (v ((algebraMap k F) (_ri3.coeff i.1) * (algebraMap k F) (_ri4.coeff i.2)))) (Tropic.Pack.spot (Nat.pow 31 2)) _d8 (Tropic.Op.subRow Mist.kit (Real.log (v ((algebraMap k F) (_ri3.coeff i.1) * (algebraMap k F) (_ri4.coeff i.2)))) (Real.log (v ((aeval t) _ri3 * (aeval t) _ri4)))))) (((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 5)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (v ((algebraMap k F) (_ri3.coeff i.1)))) (Real.log (v ((aeval t) _ri3)))) (Tropic.Pack.spot (Nat.pow 31 3)) _d9 (Real.log (v ((aeval t) _ri3))) (Tropic.Pack.spot (Nat.pow 31 4)) _d10 (Real.log (v ((algebraMap k F) (_ri3.coeff i.1)))) (Tropic.Pack.spot (Nat.pow 31 5)) _d11 (Tropic.Op.subRow Mist.kit (Real.log (v ((algebraMap k F) (_ri3.coeff i.1)))) (Real.log (v ((aeval t) _ri3)))))) ((((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 7))).plus (Tropic.Pack.spot (Nat.pow 31 8)).swap).plus (((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 8))).plus (Tropic.Pack.spot (Nat.pow 31 9)).swap)) (_d4 (((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 7))).plus (Tropic.Pack.spot (Nat.pow 31 8)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (v ((algebraMap k F) (_ri4.coeff i.2)))) (Real.log (v ((aeval t) _ri4)))) (Tropic.Pack.spot (Nat.pow 31 6)) _d12 (Real.log (v ((aeval t) _ri4))) (Tropic.Pack.spot (Nat.pow 31 7)) _d13 (Real.log (v ((algebraMap k F) (_ri4.coeff i.2)))) (Tropic.Pack.spot (Nat.pow 31 8)) _d14 (Tropic.Op.subRow Mist.kit (Real.log (v ((algebraMap k F) (_ri4.coeff i.2)))) (Real.log (v ((aeval t) _ri4))))) (((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 8))).plus (Tropic.Pack.spot (Nat.pow 31 9)).swap) (_d6 (Real.log (v ((algebraMap k F) (_ri3.coeff i.1)))) (Tropic.Pack.spot (Nat.pow 31 5)) _d11 (Real.log (v ((algebraMap k F) (_ri4.coeff i.2)))) (Tropic.Pack.spot (Nat.pow 31 8)) _d14 (Tropic.Op.add Mist.kit (Real.log (v ((algebraMap k F) (_ri3.coeff i.1)))) (Real.log (v ((algebraMap k F) (_ri4.coeff i.2))))) (Tropic.Pack.spot (Nat.pow 31 9)) _d16 _d15))) (((((Tropic.Pack.spot (Nat.pow 31 10)).plus (Tropic.Pack.spot (Nat.pow 31 11))).plus (Tropic.Pack.spot (Nat.pow 31 9)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 31 2)).plus (Tropic.Pack.spot (Nat.pow 31 11)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 4)).plus (Tropic.Pack.spot (Nat.pow 31 7))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 31 13)).plus (Tropic.Pack.spot (Nat.pow 31 14))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 1)).plus (Tropic.Pack.spot (Nat.pow 31 14)).swap)))) (_d4 ((((Tropic.Pack.spot (Nat.pow 31 10)).plus (Tropic.Pack.spot (Nat.pow 31 11))).plus (Tropic.Pack.spot (Nat.pow 31 9)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 31 2)).plus (Tropic.Pack.spot (Nat.pow 31 11)).swap).swap) (_d4 (((Tropic.Pack.spot (Nat.pow 31 10)).plus (Tropic.Pack.spot (Nat.pow 31 11))).plus (Tropic.Pack.spot (Nat.pow 31 9)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 31 10)).plus (Tropic.Pack.spot (Nat.pow 31 11))).plus (Tropic.Pack.spot (Nat.pow 31 9)).swap) (_d6 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (v ((algebraMap k F) (_ri3.coeff i.1)))) (Real.log (v ((algebraMap k F) (_ri4.coeff i.2))))) (Real.log (Tropic.Op.mul Mist.kit (v ((algebraMap k F) (_ri3.coeff i.1))) (v ((algebraMap k F) (_ri4.coeff i.2)))))) (Tropic.Pack.spot (Nat.pow 31 10)) _d17 (Real.log (Tropic.Op.mul Mist.kit (v ((algebraMap k F) (_ri3.coeff i.1))) (v ((algebraMap k F) (_ri4.coeff i.2))))) (Tropic.Pack.spot (Nat.pow 31 11)) _d18 (Tropic.Op.add Mist.kit (Real.log (v ((algebraMap k F) (_ri3.coeff i.1)))) (Real.log (v ((algebraMap k F) (_ri4.coeff i.2))))) (Tropic.Pack.spot (Nat.pow 31 9)) _d16 (Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log (v ((algebraMap k F) (_ri3.coeff i.1)))) (Real.log (v ((algebraMap k F) (_ri4.coeff i.2))))) (Real.log (Tropic.Op.mul Mist.kit (v ((algebraMap k F) (_ri3.coeff i.1))) (v ((algebraMap k F) (_ri4.coeff i.2)))))))) ((Tropic.Pack.spot (Nat.pow 31 2)).plus (Tropic.Pack.spot (Nat.pow 31 11)).swap).swap (_d5 ((Tropic.Pack.spot (Nat.pow 31 2)).plus (Tropic.Pack.spot (Nat.pow 31 11)).swap) (_d19 (Real.log (v ((algebraMap k F) (_ri3.coeff i.1) * (algebraMap k F) (_ri4.coeff i.2)))) (Tropic.Pack.spot (Nat.pow 31 2)) _d8 (Real.log (Tropic.Op.mul Mist.kit (v ((algebraMap k F) (_ri3.coeff i.1))) (v ((algebraMap k F) (_ri4.coeff i.2))))) (Tropic.Pack.spot (Nat.pow 31 11)) _d18 (Mist.Rule.eq_log (v ((algebraMap k F) (_ri3.coeff i.1) * (algebraMap k F) (_ri4.coeff i.2))) (Tropic.Op.mul Mist.kit (v ((algebraMap k F) (_ri3.coeff i.1))) (v ((algebraMap k F) (_ri4.coeff i.2)))) _d20)))) ((((Tropic.Pack.spot (Nat.pow 31 4)).plus (Tropic.Pack.spot (Nat.pow 31 7))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 31 13)).plus (Tropic.Pack.spot (Nat.pow 31 14))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 1)).plus (Tropic.Pack.spot (Nat.pow 31 14)).swap))) (_d4 (((Tropic.Pack.spot (Nat.pow 31 4)).plus (Tropic.Pack.spot (Nat.pow 31 7))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 31 4)).plus (Tropic.Pack.spot (Nat.pow 31 7))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap) (_d6 (Real.log (v ((aeval t) _ri3))) (Tropic.Pack.spot (Nat.pow 31 4)) _d10 (Real.log (v ((aeval t) _ri4))) (Tropic.Pack.spot (Nat.pow 31 7)) _d13 (Tropic.Op.add Mist.kit (Real.log (v ((aeval t) _ri3))) (Real.log (v ((aeval t) _ri4)))) (Tropic.Pack.spot (Nat.pow 31 12)) _d22 _d21)) ((((Tropic.Pack.spot (Nat.pow 31 13)).plus (Tropic.Pack.spot (Nat.pow 31 14))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 1)).plus (Tropic.Pack.spot (Nat.pow 31 14)).swap)) (_d4 (((Tropic.Pack.spot (Nat.pow 31 13)).plus (Tropic.Pack.spot (Nat.pow 31 14))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap) (_d6 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (v ((aeval t) _ri3))) (Real.log (v ((aeval t) _ri4)))) (Real.log (Tropic.Op.mul Mist.kit (v ((aeval t) _ri3)) (v ((aeval t) _ri4))))) (Tropic.Pack.spot (Nat.pow 31 13)) _d23 (Real.log (Tropic.Op.mul Mist.kit (v ((aeval t) _ri3)) (v ((aeval t) _ri4)))) (Tropic.Pack.spot (Nat.pow 31 14)) _d24 (Tropic.Op.add Mist.kit (Real.log (v ((aeval t) _ri3))) (Real.log (v ((aeval t) _ri4)))) (Tropic.Pack.spot (Nat.pow 31 12)) _d22 (Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log (v ((aeval t) _ri3))) (Real.log (v ((aeval t) _ri4)))) (Real.log (Tropic.Op.mul Mist.kit (v ((aeval t) _ri3)) (v ((aeval t) _ri4)))))) ((Tropic.Pack.spot (Nat.pow 31 1)).plus (Tropic.Pack.spot (Nat.pow 31 14)).swap) (_d19 (Real.log (v ((aeval t) _ri3 * (aeval t) _ri4))) (Tropic.Pack.spot (Nat.pow 31 1)) _d7 (Real.log (Tropic.Op.mul Mist.kit (v ((aeval t) _ri3)) (v ((aeval t) _ri4)))) (Tropic.Pack.spot (Nat.pow 31 14)) _d24 (Mist.Rule.eq_log (v ((aeval t) _ri3 * (aeval t) _ri4)) (Tropic.Op.mul Mist.kit (v ((aeval t) _ri3)) (v ((aeval t) _ri4))) _d25))))))) (Tropic.Pack.spot (Nat.pow 31 3)).swap (_d27 (Tropic.Op.sub Mist.kit (Real.log (v ((algebraMap k F) (_ri3.coeff i.1)))) (Real.log (v ((aeval t) _ri3)))) (Tropic.Pack.spot (Nat.pow 31 3)) _d9 h)) ((Tropic.Pack.spot (Nat.pow 31 6)).swap.plus ((Tropic.Pack.spot (Nat.pow 31 10)).plus (Tropic.Pack.spot (Nat.pow 31 13)).swap)) (_d3 (Tropic.Pack.spot (Nat.pow 31 6)).swap (_d27 (Tropic.Op.sub Mist.kit (Real.log (v ((algebraMap k F) (_ri4.coeff i.2)))) (Real.log (v ((aeval t) _ri4)))) (Tropic.Pack.spot (Nat.pow 31 6)) _d12 h_1) ((Tropic.Pack.spot (Nat.pow 31 10)).plus (Tropic.Pack.spot (Nat.pow 31 13)).swap) (_d3 (Tropic.Pack.spot (Nat.pow 31 10)) (_d26 false (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (v ((algebraMap k F) (_ri3.coeff i.1)))) (Real.log (v ((algebraMap k F) (_ri4.coeff i.2))))) (Real.log (Tropic.Op.mul Mist.kit (v ((algebraMap k F) (_ri3.coeff i.1))) (v ((algebraMap k F) (_ri4.coeff i.2)))))) (Tropic.Pack.spot (Nat.pow 31 10)) _d17 h_2) (Tropic.Pack.spot (Nat.pow 31 13)).swap (_d27 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (v ((aeval t) _ri3))) (Real.log (v ((aeval t) _ri4)))) (Real.log (Tropic.Op.mul Mist.kit (v ((aeval t) _ri3)) (v ((aeval t) _ri4))))) (Tropic.Pack.spot (Nat.pow 31 13)) _d23 h_3)))) 0 (Tropic.checked Mist.kit _d0 (((((((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 5)).swap)).plus ((((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 7))).plus (Tropic.Pack.spot (Nat.pow 31 8)).swap).plus (((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 8))).plus (Tropic.Pack.spot (Nat.pow 31 9)).swap))).plus (((((Tropic.Pack.spot (Nat.pow 31 10)).plus (Tropic.Pack.spot (Nat.pow 31 11))).plus (Tropic.Pack.spot (Nat.pow 31 9)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 31 2)).plus (Tropic.Pack.spot (Nat.pow 31 11)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 4)).plus (Tropic.Pack.spot (Nat.pow 31 7))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 31 13)).plus (Tropic.Pack.spot (Nat.pow 31 14))).plus (Tropic.Pack.spot (Nat.pow 31 12)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 1)).plus (Tropic.Pack.spot (Nat.pow 31 14)).swap))))).plus (Tropic.Pack.spot (Nat.pow 31 3)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 6)).swap.plus ((Tropic.Pack.spot (Nat.pow 31 10)).plus (Tropic.Pack.spot (Nat.pow 31 13)).swap))).plus ((Tropic.Pack.spot (Nat.pow 31 0)).swap.times 1).swap) 31 (Eq.refl 31) (Eq.refl true)) h_4) (Mist.Rule.bridge_lr (v ((algebraMap k F) (_ri3.coeff i.1))) (v ((aeval t) _ri3)) false _d28 _d36) (Mist.Rule.bridge_lr (v ((algebraMap k F) (_ri4.coeff i.2))) (v ((aeval t) _ri4)) false _d37 _d38) (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (v ((algebraMap k F) (_ri3.coeff i.1)))) (Real.log (v ((algebraMap k F) (_ri4.coeff i.2))))) (Real.log (Tropic.Op.mul Mist.kit (v ((algebraMap k F) (_ri3.coeff i.1))) (v ((algebraMap k F) (_ri4.coeff i.2)))))) false (Mist.Rule.log_mul (v ((algebraMap k F) (_ri3.coeff i.1))) (v ((algebraMap k F) (_ri4.coeff i.2))) (Tropic.Op.mul Mist.kit (v ((algebraMap k F) (_ri3.coeff i.1))) (v ((algebraMap k F) (_ri4.coeff i.2)))) _d29 (Tropic.Step.prod_nz Mist.kit (v ((algebraMap k F) (_ri3.coeff i.1))) (v ((algebraMap k F) (_ri4.coeff i.2))) (Tropic.Op.mul Mist.kit (v ((algebraMap k F) (_ri3.coeff i.1))) (v ((algebraMap k F) (_ri4.coeff i.2)))) _d29 ((fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit (v ((algebraMap k F) (_ri3.coeff i.1))) true h_1)) _d36) ((fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit (v ((algebraMap k F) (_ri4.coeff i.2))) true h_1)) _d38)))) (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (v ((aeval t) _ri3))) (Real.log (v ((aeval t) _ri4)))) (Real.log (Tropic.Op.mul Mist.kit (v ((aeval t) _ri3)) (v ((aeval t) _ri4))))) true (Mist.Rule.log_mul (v ((aeval t) _ri3)) (v ((aeval t) _ri4)) (Tropic.Op.mul Mist.kit (v ((aeval t) _ri3)) (v ((aeval t) _ri4))) _d33 _d39)) (Mist.Rule.bridge_s (v ((algebraMap k F) (_ri3.coeff i.1) * (algebraMap k F) (_ri4.coeff i.2))) (v ((aeval t) _ri3 * (aeval t) _ri4)) false _d31 ((fun h h_1 ↦ h ((_d32 true _d25).mp h_1)) ((fun h h_1 h_2 ↦ h_1 (Tropic.Step.sign_zero Mist.kit (Tropic.Op.mul Mist.kit (v ((aeval t) _ri3)) (v ((aeval t) _ri4))) h h_2)) _d34 _d39)))))
  | mem _ gen =>
    rcases gen with ⟨a,rfl⟩|⟨a,rfl⟩
    · rw [aeval_C,coeff_C]; split
      · exact le_rfl
      · rw [map_zero]; simp
    · rw [map_add,aeval_X,aeval_C,h.add,coeff_add,coeff_X,coeff_C,map_add]
      split_ifs <;> simp only [map_zero,map_one] <;> (first | linarith | simp)

lemma in_adj {R : Span F} (hp : ∀ i, algebraMap k F (p.coeff i) ∈ R) :
    aeval t p ∈ adj R t := by
  rw [p.as_sum_support_C_mul_X_pow, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul,map_pow,aeval_C,aeval_X]
  exact Span.mul_mem (hp i) (range_mem_hull (fun n : ℕ => t ^ n) i)

end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Sail -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}


structure Sail (q : Primes) where
  w : AV X
  gust : ∃ a ∈ harbor q, slide a (glow q) = w

theorem Sail.ext {q : Primes} {x y : Sail q} (hw : x.w = y.w) : x = y := by cases x; cases y; congr
theorem Sail.ext_iff {q : Primes} {x y : Sail q} : x = y ↔ x.w = y.w := ⟨fun h => h ▸ rfl, Sail.ext⟩


def mast (q) : Sail q := ⟨glow q,1,one_mem _,slide_one _⟩

namespace Sail

variable (s : Sail q)


def push {a} (h : a ∈ harbor q) : Sail q where
  w := slide a s.w
  gust := by
    obtain ⟨b,hb,e⟩ := s.gust
    exact ⟨_,mul_mem h hb,by rw [slide_mul,e]⟩

lemma push_w {a} (h : a ∈ harbor q) (x) : (s.push h).w x = s.w (a⁻¹ • x) := rfl

lemma push_inv {a} (h : a ∈ harbor q) (x) :
    (s.push (inv_mem h)).w x = s.w (a • x) := by rw [push_w,inv_inv]

variable [FiberAPI]

lemma na : IsNonarchimedean s.w := by
  obtain ⟨a,_,e⟩ := s.gust
  rw [← e]
  exact slide_na a (glow_na q)

lemma const (c : ℂ) : s.w (constX c) = v q c := by
  obtain ⟨a,h,e⟩ := s.gust
  rw [← e,slide_apply,smul_constX,glow_const,harbor_isometry (inv_mem h)]

lemma agrees {A : Terrace q} {x} (h : x ∈ A.C) :
    s.w x = glow q x := by
  obtain ⟨_,_,rfl⟩ := A.mem_C.mp h
  rw [const,glow_const]

lemma z (A : Terrace q) : s.w A.z = glow q A.z := s.agrees A.zc

lemma small (A : Terrace q) : s.w A.z < 1 := by rw [z]; exact A.small_z

lemma bound {A : Terrace q} {x} (h : x ∈ A.O) : s.w x ≤ 1 := by
  rw [s.agrees (A.integers.le h)]
  exact A.integers.val h

omit [FiberAPI] in
lemma flake {x} (h : Flake (v q) x) : s.w x = 1 := by
  obtain ⟨a,_,e⟩ := s.gust
  rw [← e,slide_apply,glow_eq]
  exact h.vert _

end Sail

scoped instance [FiberAPI] (s : Sail q) : Mist.Ultra s.w := ⟨s.na⟩


abbrev BaseParam (q : Primes) (t : X) := Edge (plinth q) t

def axis (q) := haupt (plinth q)

lemma inverse_axis (q) : BaseParam q (axis q)⁻¹ := Edge.inv_haupt

variable [FiberAPI]

lemma axis_param (q) : BaseParam q (axis q) := haupt_edge (pedestal q)

namespace BaseParam

variable {t : X} (h : BaseParam q t)
include h

lemma ne : t ≠ 0 := h.ne_zero (pedestal q)

lemma base : t ∈ fiber (plinth q) (snow q) :=
  h.mem_fiber (pedestal q) (roots_away (tame_plinth q))

lemma field (A : Page q) : t ∈ A.F :=
  A.mem_F.mpr (fiber_mono A.plinth_dvd A.snow_le h.base)

lemma quiet : Quiet (deck (plinth q)) t :=
  Deck.quiet.mpr h.base.1

lemma guard (A : Terrace q) : Quiet A.guard t :=
  A.quiet.mpr (based_mono A.snow_le h.base.2)

lemma sound : Flake (v q) t :=
  h.flake (pedestal q) (reduces q) (tame_plinth q)

lemma one (s : Sail q) : s.w t = 1 := s.flake h.sound

lemma crisp (s : Sail q) : Crisp ℂ s.w t := by
  refine ⟨s.na,h.one s,fun c => ?_⟩
  obtain ⟨a,_,e⟩ := s.gust
  rw [← e,slide_apply,smul_sub,smul_constX,glow_eq]
  exact (FiberAPI.edge_gauss (pedestal q) (reduces q) (tame_plinth q) h _).2 _

end BaseParam

namespace Sail

variable (s u : Sail q)

lemma same_base {x} (hx : x ∈ full (plinth q)) : s.w x = u.w x := by
  have h := axis_param q
  have eq (p : Polynomial ℂ) :=
    (h.crisp s).same (h.crisp u)
      (fun c => (s.const c).trans (u.const c).symm)
      (IsAlgClosed.splits p)
  have fx : x ∈ fiber (plinth q) ⊤ := ⟨hx,by rw [based_top]; trivial⟩
  obtain ⟨_,_,_,_,_,rfl⟩ := Passive.rational (pedestal q) h (HasRoots.top _) fx
  rw [map_div₀,map_div₀,eq,eq]

end Sail

namespace Page

variable (A : Page q)

lemma conjugate_of (s u : Sail q) (m : ℕ) [NeZero m]
    (eq : ∀ x ∈ fiber m A.K, s.w x = u.w x) :
    ∃ a ∈ deck m, Like A.F s.w (slide a u.w) := by
  apply (A.rollsF m).conjugate A.safe (A.staysF m) s.na u.na
  · intro x hx
    obtain ⟨f,h⟩ := mem_hush.mp hx
    exact eq x ⟨Deck.quiet.mp h,A.coeff f⟩
  exact ⟨_,mem_hush.mpr ⟨A.zf,fun _ h => Deck.const h _⟩, A.nz,s.small _⟩

lemma conjugate (s u : Sail q) :
    ∃ a ∈ deck (plinth q), Like A.F s.w (slide a u.w) :=
  A.conjugate_of s u _ (fun _ hx => s.same_base u hx.1)

lemma ticks_value (s : Sail q) {x} (h : x ∈ A.F) :
    ∃ c ∈ A.K, s.w x = v q c := by
  obtain ⟨a,g,e⟩ := A.conjugate s (mast q)
  rw [e h,slide_apply]
  change ∃ c ∈ A.K, glow q _ = _
  rw [glow_eq]
  exact Passive.gauss_value (v_nonarch _) (A.coeff (A.staysF _ (inv_mem g) h))

lemma like {s u : Sail q} (h : Twins A.F s.w u.w) : Like A.F s.w u.w :=
  h.like A.safe A.zf A.nz (s.small _) (by rw [s.z,u.z])

lemma finite_vertical :
    (cutBall A.F '' Set.range (@Sail.w q)).Finite := by
  apply ((A.rollsF (plinth q)).slide_finite (mast q).w).subset
  rintro _ ⟨_,⟨s,rfl⟩,rfl⟩
  obtain ⟨a,g,e⟩ := A.conjugate s (mast q)
  exact ⟨_,⟨a,g,rfl⟩,e.symm.twins⟩


structure Panel (A : Page q) where
  W : Span X
  spec : ∃ s : Sail q, W = A.F ⊓ disk s.w

theorem Panel.ext {q : Primes} {A : Page q} {x y : Panel A} (hW : x.W = y.W) : x = y := by cases x; cases y; congr
theorem Panel.ext_iff {q : Primes} {A : Page q} {x y : Panel A} : x = y ↔ x.W = y.W := ⟨fun h => h ▸ rfl, Panel.ext⟩


def panel (s : Sail q) : Panel A :=
  stopDelta ⟨_,s,rfl⟩

instance : Nonempty (Panel A) := ⟨A.panel (mast q)⟩

omit [FiberAPI] in
lemma panel_W (s) : (A.panel s).W = A.F ⊓ disk s.w := by rw [panel,stopDelta_eq]

lemma tick (s) : Tick s.w A.F (A.panel s).W A.z where
  safe := A.safe
  mem {_} := by rw [panel_W,Span.mem_inf,mem_disk s.na]
  zf := A.zf
  nz := A.nz
  small := s.small A.toTerrace
  bound := by
    intro x h
    obtain ⟨c,hc,e⟩ := A.ticks_value s h
    rw [e,A.z_eq,s.const]
    exact A.uniform.2.2.2 c hc

lemma panel_eq (s u) : A.panel s = A.panel u ↔ Twins A.F s.w u.w := by
  rw [Panel.ext_iff,SetLike.ext_iff,Twins,Set.ext_iff]
  simp only [(A.tick s).mem,(A.tick u).mem]
  rfl

lemma same (s u) : A.panel s = A.panel u ↔ Like A.F s.w u.w :=
  (A.panel_eq s u).trans ⟨A.like,Like.twins⟩

namespace Panel

variable {A} (i : A.Panel)

def sail := stopDelta i.spec.choose

lemma back : A.panel i.sail = i :=
  Panel.ext ((A.panel_W _).trans (by rw [sail,stopDelta_eq]; exact i.spec.choose_spec.symm))

lemma tick : Tick i.sail.w A.F i.W A.z :=
  (congrArg W i.back) ▸ A.tick i.sail

end Panel

instance : Finite A.Panel := by
  let := A.finite_vertical.fintype
  exact Finite.of_injective (fun i =>
    (⟨_,_,⟨i.sail,rfl⟩,rfl⟩ : ↥(cutBall A.F '' Set.range (@Sail.w q))))
    (fun i j e => by
      rw [← i.back,← j.back]
      exact (A.panel_eq ..).mpr (congrArg Subtype.val e))

lemma approximate (f : A.Panel → X) (hf : ∀ i, f i ∈ A.F)
    (r : A.Panel → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ y ∈ A.F, ∀ s : Sail q, s.w (y - f (A.panel s)) < r (A.panel s) := by
  obtain ⟨y,hy,h⟩ := patch A.safe A.finite_vertical
    (by rintro _ ⟨s,rfl⟩; exact ⟨_,A.zf,A.nz,s.small _⟩)
    (fun w x => ∀ s : Sail q, s.w = w → w (x - f (A.panel s)) < r (A.panel s)) (by
      rintro _ ⟨s,rfl⟩
      refine ⟨_,hf (A.panel s),_,hr (A.panel s),?_⟩
      rintro x hx h _ _ t u rfl
      rw [← (A.panel_eq ..).mpr t,← A.like t (sub_mem hx (hf _))]
      exact h)
  exact ⟨y,hy,fun s => h _ ⟨s,rfl⟩ s rfl⟩

lemma weak (f : A.Panel → X) (hf : ∀ i, f i ∈ i.W) :
    ∃ y, ∀ i, y - f i ∈ i.W * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)) := by
  have mem (i : A.Panel) := i.tick.le (hf i)
  obtain ⟨y,hy,h⟩ := A.approximate f mem (fun _ => 1) (fun _ => one_pos)
  exact ⟨y,fun i => i.tick.vanishes.mpr ⟨sub_mem hy (mem _),by
    simpa only [i.back] using h i.sail⟩⟩

end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Bridge -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K L M N I J P Q m : Span F} {x y z : F}

def Box.ring (r : Box R) : Subring F where
        carrier := R
        zero_mem' := zero_mem R
  /- -/ add_mem' := add_mem
        neg_mem' := neg_mem
        one_mem' := r.one_mem
        mul_mem' := r.mul_mem

def Safe.field (s : Safe K) : Subfield F where
  __ := s.box.ring
  inv_mem' := s.inv

lemma Box.mem_ring (r : Box R) : x ∈ r.ring ↔ x ∈ R := Iff.rfl
lemma Safe.mem_field (s : Safe K) : x ∈ s.field ↔ x ∈ K := Iff.rfl

lemma Safe.subfield_field (s : Safe K) : subfield s.field = K :=
  Span.ext fun _ => mem_subfield

def Over.module (m : Over R M) (r : Box R) : Submodule r.ring F where
        carrier := M
        zero_mem' := zero_mem M
  /- -/ add_mem' := add_mem
        smul_mem' x _ h := m.mul_mem x.prop h

def Pocket.ideal (p : Pocket R I) (r : Box R) : Ideal r.ring where
        carrier := {x | (x : F) ∈ I}
        zero_mem' := zero_mem I
  /- -/ add_mem' := fun {x y} hx hy => show (x:F) + (y:F) ∈ I from add_mem hx hy
        smul_mem' x _ h := p.over.mul_mem x.prop h

lemma Over.mem_module (m : Over R M) (r : Box R) : x ∈ m.module r ↔ x ∈ M := Iff.rfl
lemma Pocket.mem_ideal (p : Pocket R I) (r : Box R) {x : r.ring} :
    x ∈ p.ideal r ↔ (x : F) ∈ I := Iff.rfl

lemma UnitAt.isUnit (u : UnitAt R x) (r : Box R) :
    IsUnit (⟨x,u.mem⟩ : r.ring) := by
  exact isUnit_iff_exists_inv.mpr ⟨⟨_,u.inv_mem⟩, Subtype.ext (mul_inv_cancel₀ u.ne)⟩

lemma Box.isUnit_iff (r : Box R) (x : r.ring) : IsUnit x ↔ UnitAt R (x : F) := by
  refine ⟨fun h => ?_, fun g => g.isUnit r⟩
  obtain ⟨y,e⟩ := isUnit_iff_exists_inv.mp h
  have : (x : F) * (y : F) = 1 := congrArg Subtype.val e
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ have _d0 := Weave.m_pre (Weave.s_one F) (Weave.s_one F); have _d1 := Weave.backward (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) atom_one); let _d2 := Weave.minus (Weave.times x.1 y.1) (Weave.co F); have _d3 := Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x.1 y.1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x.1 y.1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.triangleY _d2 (Weave.co F) (Weave.times x.1 y.1) (Weave.minus_eq (Weave.times x.1 y.1) (Weave.co F))) (Weave.m_refl (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x.1 y.1))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x.1 y.1)) (Weave.s_zero F) (Weave.memBackward _d2 (Weave.s_zero F) ((Weave.van_iff _d2).mpr ((Weave.eqEl (Weave.times x.1 y.1) (Weave.co F)).mpr this))) (Weave.m_zero (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x.1 y.1)))); have _d4 := Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x.1 y.1)); let _d5 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x.1)); have _d6 := Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x.1 y.1)) (_d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y.1))) (atom_mul x.1 y.1); have _d7 := Subtype.prop; let _d8 := _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x.1)); (fun h ↦ Weave.nonzero F (Weave.forward (Weave.s_one F) (Weave.s_zero F) h)) (_d0 (Weave.s_zero F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x.1 y.1)) (_d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x.1 y.1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) _d1 _d3) (_d4 (Weave.s_one F) (Weave.s_zero F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x.1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y.1)) (Weave.s_zero F) _d6 (Classical.byContradiction fun h_1 ↦ h (UnitAt.mk (fun h ↦ h_1 (Weave.memBackward x.1 (Weave.s_zero F) ((Weave.van_iff x.1).mpr h))) (Weave.memForward x.1 R (Weave.memBackward x.1 R (have this := _d7 x; this))) (Weave.memForward (Weave.inv x.1) R (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x.1)) R (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x.1)) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) _d1 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x.1)) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times x.1 y.1)) _d3 (_d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x.1)) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x.1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y.1)) _d8 _d6 (Weave.ident _d8) (Weave.m_swap _d8 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y.1)) R (Weave.m_pre _d8 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y.1)) R (Weave.s_one F) (Weave.backward _d8 (Weave.s_one F) (Weave.inv_le x.1)) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y.1)) (Weave.s_one F) R (Weave.memBackward y.1 R (have this := _d7 y; this)))))))))))) (Weave.m_swap (Weave.s_zero F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y.1)) (Weave.s_zero F) (Weave.m_zero (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y.1)) (Weave.s_zero F)))))))

namespace Box
variable (r : Box R)

def unpack (m : Submodule r.ring F) : Span F :=
  Span.ofPred (· ∈ m) m.zero_mem (fun _ _ => sub_mem)

lemma mem_unpack {m : Submodule r.ring F} : x ∈ r.unpack m ↔ x ∈ m := Span.mem_ofPred

lemma over_unpack (m : Submodule r.ring F) : Over R (r.unpack m) :=
  Span.mul_le.mpr fun _ _ h g =>
    r.mem_unpack.mpr (m.smul_mem (⟨_,h⟩ : r.ring) (r.mem_unpack.mp g))

lemma unpack_module (m : Over R M) : r.unpack (m.module r) = M :=
  Span.ext fun _ => r.mem_unpack

lemma module_unpack (m : Submodule r.ring F) : (r.over_unpack m).module r = m :=
  SetLike.ext fun _ => r.mem_unpack

variable {m n : Submodule r.ring F}

lemma unpack_le : r.unpack m ≤ r.unpack n ↔ m ≤ n :=
  ⟨fun h _ g => r.mem_unpack.mp (h (r.mem_unpack.mpr g)),
   fun h _ g => r.mem_unpack.mpr (h (r.mem_unpack.mp g))⟩

lemma unpack_injective : Function.Injective r.unpack := by
  intro m n e
  exact le_antisymm (r.unpack_le.mp e.le) (r.unpack_le.mp e.ge)

lemma unpack_sup (m n : Submodule r.ring F) :
    r.unpack (m ⊔ n) = r.unpack m + r.unpack n :=
  Span.ext fun _ => by simp only [mem_unpack, Submodule.mem_sup, Span.mem_add]

lemma unpack_inf (m n : Submodule r.ring F) :
    r.unpack (m ⊓ n) = r.unpack m ⊓ r.unpack n :=
  Span.ext fun _ => by simp [mem_unpack]

lemma unpack_bot : r.unpack ⊥ = 0 :=
  Span.ext fun _ => by simp [mem_unpack]

lemma unpack_span (s : Set F) :
    r.unpack (Submodule.span r.ring s) = R * hull s := by
  let m : Over R (R * hull s) := by focus (rename_i _ri0; exact (let _d0 := Weave.s_mul R (hull s); have _d1 := Weave.ident _d0; Weave.m_swap _d0 R _d0 (Weave.m_prod _d0 R _d0 R (hull s) R _d1 r.2 (Weave.m_swap R (hull s) _d0 _d1))))
  refine le_antisymm ?_
    ((r.over_unpack _).hull_le fun _ h => r.mem_unpack.mpr (Submodule.subset_span h))
  rw [← r.unpack_module m, r.unpack_le, Submodule.span_le]
  intro x hx
  show x ∈ R * hull s
  focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul R (hull s); (fun h_1 ↦ h (Weave.memForward x _d0 h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one F) _d0 (hull s) (Weave.memBackward x (hull s) (mem_hull hx)) (Weave.m_swap (Weave.s_one F) (hull s) _d0 (Weave.m_pre (Weave.s_one F) (hull s) _d0 R (Weave.backward (Weave.s_one F) R r.1) (Weave.ident _d0))))))

lemma fg_unpack : FG R (r.unpack m) ↔ m.FG :=
  exists_congr fun _ => by rw [← r.unpack_span, r.unpack_injective.eq_iff]

lemma fg_module (h : Over R M) : (h.module r).FG ↔ FG R M := by
  rw [← r.fg_unpack, r.unpack_module]

lemma finite_module (h : Over R M) : Module.Finite r.ring (h.module r) ↔ FG R M :=
  Module.Finite.iff_fg.trans (r.fg_module h)

lemma noeth_unpack : Noeth R (r.unpack m) ↔ IsNoetherian r.ring m := by
  rw [isNoetherian_submodule]
  refine ⟨fun h n le => r.fg_unpack.mp (h.small (r.over_unpack n) (r.unpack_le.mpr le)),
    fun h => ⟨r.over_unpack m, fun _ n le => (r.fg_module n).mp (h _ (r.unpack_le.mp ?_))⟩⟩
  rwa [r.unpack_module]

lemma noetherian_module (h : Over R M) : IsNoetherian r.ring (h.module r) ↔ Noeth R M := by
  rw [← r.noeth_unpack, r.unpack_module]

lemma noetherian_ring : IsNoetherianRing r.ring ↔ Noeth R R :=
  r.noetherian_module r.over

lemma unpack_smul (p : Pocket R I) (m : Submodule r.ring F) :
    r.unpack (p.ideal r • m) = I * r.unpack m := by
  refine le_antisymm ?_ (Span.mul_le.mpr fun _ _ hx hy =>
    r.mem_unpack.mpr (Submodule.smul_mem_smul
      ((p.mem_ideal r (x := ⟨_,p.le hx⟩)).mpr hx) (r.mem_unpack.mp hy)))
  have g : Over R (I * r.unpack m) := by focus (rename_i _ri0; exact (let _d0 := Weave.s_mul I (r.unpack m); have _d1 := Weave.ident _d0; Weave.m_swap _d0 R _d0 (Weave.m_prod _d0 R _d0 I (r.unpack m) I _d1 (Weave.m_swap R I I p.1) (Weave.m_swap I (r.unpack m) _d0 _d1))))
  rw [← r.unpack_module g, r.unpack_le]
  exact Submodule.smul_le.mpr fun a ha y hy =>
    Span.mul_mem ((p.mem_ideal r).mp ha) (r.mem_unpack.mpr hy)

lemma unpack_pow_smul (p : Pocket R I) (m : Submodule r.ring F) (n : ℕ) :
    r.unpack (p.ideal r ^ n • m) = I ^ n * r.unpack m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, r.unpack_smul, ih, ← mul_assoc, ← pow_succ']

def unpackIdeal (i : Ideal r.ring) : Span F :=
  r.unpack (Submodule.map (Algebra.linearMap r.ring F) i)

variable {i j : Ideal r.ring}

lemma mem_unpackIdeal : x ∈ r.unpackIdeal i ↔ ∃ h : x ∈ R, (⟨x,h⟩ : r.ring) ∈ i := by
  rw [unpackIdeal, r.mem_unpack]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a.prop,ha⟩
  · rintro ⟨h,g⟩
    exact ⟨⟨x,h⟩,g,rfl⟩

lemma coe_mem_unpackIdeal {x : r.ring} : (x : F) ∈ r.unpackIdeal i ↔ x ∈ i :=
  r.mem_unpackIdeal.trans ⟨fun ⟨_,g⟩ => g, fun g => ⟨x.prop,g⟩⟩

lemma pocket_unpackIdeal (i : Ideal r.ring) : Pocket R (r.unpackIdeal i) :=
  ⟨r.over_unpack _, fun _ h => by obtain ⟨hx,_⟩ := r.mem_unpackIdeal.mp h; exact hx⟩

lemma ideal_unpackIdeal (i : Ideal r.ring) : (r.pocket_unpackIdeal i).ideal r = i :=
  SetLike.ext fun _ => r.coe_mem_unpackIdeal

lemma unpackIdeal_ideal (p : Pocket R I) : r.unpackIdeal (p.ideal r) = I :=
  Span.ext fun _ => r.mem_unpackIdeal.trans ⟨fun ⟨_,g⟩ => g, fun g => ⟨p.le g,g⟩⟩

lemma unpackIdeal_le : r.unpackIdeal i ≤ r.unpackIdeal j ↔ i ≤ j :=
  ⟨fun h _ g => r.coe_mem_unpackIdeal.mp (h (r.coe_mem_unpackIdeal.mpr g)),
    fun h => r.unpack_le.mpr (Submodule.map_mono h)⟩

lemma ideal_le (p : Pocket R I) (q : Pocket R J) : p.ideal r ≤ q.ideal r ↔ I ≤ J := by
  rw [← r.unpackIdeal_le, r.unpackIdeal_ideal, r.unpackIdeal_ideal]

lemma ideal_top (p : Pocket R I) : p.ideal r = ⊤ ↔ 1 ≤ I := by
  rw [Ideal.eq_top_iff_one, Span.one_le]
  rfl

lemma fg_unpackIdeal : FG R (r.unpackIdeal i) ↔ i.FG :=
  r.fg_unpack.trans (Submodule.fg_map_iff _ Subtype.val_injective)

lemma fg_ideal (p : Pocket R I) : (p.ideal r).FG ↔ FG R I := by
  rw [← r.fg_unpackIdeal, r.unpackIdeal_ideal]

lemma prime_ideal (p : Pocket R I) : (p.ideal r).IsPrime ↔ PrimeAt R I := by
  rw [Ideal.isPrime_iff, ne_eq, r.ideal_top]
  exact ⟨fun ⟨n,h⟩ => ⟨r,p,n,fun x y a b => h (x := ⟨x,a⟩) (y := ⟨y,b⟩)⟩,
    fun g => ⟨g.proper, fun {x y} => g.prime x.prop y.prop⟩⟩

lemma maximal_ideal (p : Pocket R I) : (p.ideal r).IsMaximal ↔ MaxAt R I := by
  constructor
  · intro h
    refine ⟨r,p,mt (r.ideal_top p).mpr h.out.1, fun _ q le n => ?_⟩
    exact (r.ideal_le q p).mp ((h.eq_of_le (J := q.ideal r)
      (mt (r.ideal_top q).mp n) ((r.ideal_le p q).mpr le)).ge)
  · intro h
    refine Ideal.isMaximal_def.mpr ⟨mt (r.ideal_top p).mp h.proper, fun j => ?_⟩
    rw [← r.ideal_unpackIdeal j, lt_iff_le_not_ge, r.ideal_le, r.ideal_le, r.ideal_top]
    exact fun ⟨le,g⟩ => by_contra fun n => g (h.maximal (r.pocket_unpackIdeal _) le n)

end Box

end OAI.NumberTheory.RankCircuits.XL.Silk
end
end
end


