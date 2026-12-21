import Conjectures.Bsd.LfunctionRational.Part19
import Conjectures.Bsd.LfunctionRational.Part39
import Conjectures.Bsd.LfunctionRational.Part46
import Mathlib.FieldTheory.Finite.Basic

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Fleet -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {p q : Primes}

variable {n d : ℕ} {w : V p} {f : X}

namespace Page

variable {j : ℕ}


def pare (A : Page q) (l : j ≤ A.n) : Page q :=
  ⟨A.toTerrace,A.N,A.tame,A.step,j,(frost_mono l).trans A.ground⟩

variable {A : Page q}

lemma pare_n (l : j ≤ A.n) : (A.pare l).n = j := rfl

lemma pare_le (l : j ≤ A.n) : A.pare l ≤ A :=
  ⟨mul_dvd_mul dvd_rfl (pow_dvd_pow _ l),le_rfl⟩


def convoy (A : Page q) (j : ℕ) (f : X) :=
  ∏ i : A.Fleet j, helm i.reel • f


def passengers (A : Page q) (j : ℕ) (w : V p) :=
  ∑ i : A.Fleet j, cxCV (helm i.reel) • w

variable [FiberAPI]

lemma lower_depth (l : j ≤ A.n) (m : f ∈ A.F)
    (h : ∀ g : Reel q, g.1 ∈ ball q j → helm g • f = f) :
    f ∈ (A.pare l).F := by
  refine (A.pare l).mem_F.mpr ⟨Deck.quiet.mp (fun a d => ?_), A.coeff m⟩
  let g : Reel q := ⟨_,Deck.wind_det d q⟩
  have g0 : g.1 ∈ Level.full (A.pare l).M q := Deck.level d q trivial
  rw [(A.pare l).slot] at g0
  have d0 : a ∈ deck A.N := Deck.anti (A.pare l).N_dvd d
  have d1 := helm_deck g A.tame
  exact (Deck.agree d0 d1
    (A.wind_res d0 d1 (by rw [wind_helm, KA.single_self])) (A.level m)).trans (h g g0)

lemma held_of (r : Rep n w f) (ne : n ≠ 0) (m : f ∈ A.F) :
    Glacier.Held q (ball q A.n) w := by
  intro k e z
  have d : helm (q := q) ⟨k,e⟩ ∈ deck A.M := by
    rw [mem_deck,helm_ga,Level.hereK_mem_ga,A.slot]
    exact ⟨z,rfl⟩
  have t := r.smul (helm (q := q) ⟨k,e⟩)
  rw [Deck.fixed d (A.level m),helm_cv] at t
  exact t.unique r ne

lemma convoy_mem (l : j ≤ A.n) (m : f ∈ A.F) : A.convoy j f ∈ (A.pare l).F := by
  refine lower_depth l (A.safe.box.prod_mem (fun _ _ => A.staysF _ (helm_mem _) m)) (fun g k => ?_)
  rw [convoy,← companion_apply,map_prod]
  refine Eq.trans ?_ (Equiv.prod_comp (Equiv.mulLeft (A.join g k)) (fun i : A.Fleet j => helm i.reel • f))
  apply Finset.prod_congr rfl
  intro i _
  rw [companion_apply,← mul_smul, ← map_mul]
  refine A.helm_agree ?_ m
  rw [Fleet.res,Subgroup.coe_mul (H := GL2.det.ker),map_mul,Fleet.res]
  rfl

end Page

lemma rep_sum {ι : Type*} (s : Finset ι)
    (f : ι → X) (w : ι → V p) (h : ∀ i ∈ s, Rep n (w i) (f i)) :
    Rep n (∑ i ∈ s, w i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.prod_empty]; exact .one
  | insert _ _ u ih =>
    rw [Finset.sum_insert u, Finset.prod_insert u]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

namespace Page
variable {j : ℕ} {A : Page q} [FiberAPI]

lemma caravan (A : Page q) (j : ℕ) (r : Rep n w f) :
    Rep n (A.passengers j w) (A.convoy j f) :=
  rep_sum _ _ _ (fun _ _ => r.smul _)

omit [FiberAPI] in
lemma passenger_count (A : Page q) (h : Glacier.Held q (ball q j) w) :
    A.passengers j w = Nat.card (A.Fleet j) • w := by
  unfold passengers
  calc
    _ = ∑ _i : A.Fleet j, w :=
      Finset.sum_congr rfl fun i _ => by rw [helm_cv]; exact h _ _ i.deep
    _ = _ := by simp [Nat.card_eq_fintype_card]

lemma Mild.simultaneous (h : A.Mild n f) (pos : 0 < n)
    {S : Set (AV X)} (fin : S.Finite) (cuts : S ⊆ sky q) :
    ∃ y ∈ A.F, ∀ v ∈ S, v (f * y^n) = 1 := by
  let T := {v ∈ S | Live A.F v}
  by_cases nt : T.Nonempty
  · obtain ⟨y,m,k⟩ := patch (S := T) A.safe
      ((fin.subset (Set.sep_subset _ _)).image _) (fun _ t => t.2)
      (fun w y => w (f * y^n) = 1)
      (fun v t => by
        have hv := cuts t.1
        obtain ⟨x,hx,e⟩ := h.root v hv
        refine ⟨_,hx,v x, by open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ have _d0 := Mist.Rule.eq_sign (v (f * x ^ n)); Tropic.Step.pos_one Mist.kit ((_d0 (Tropic.Step.one Mist.kit) true e).mp ((_d0 (Tropic.Op.mul Mist.kit (v f) (v (x ^ n))) true (Mist.Abs.mul v f (x ^ n))).mpr (Tropic.Step.prod_sign Mist.kit (v f) (v (x ^ n)) (Tropic.Op.mul Mist.kit (v f) (v (x ^ n))) (Eq.refl (Tropic.Op.mul Mist.kit (v f) (v (x ^ n)))) false true (Mist.Abs.basic v f).left ((Mist.Rule.eq_sign (v (x ^ n)) (v x ^ n) true (Mist.Abs.pow v x n)).mpr (Tropic.Step.of_zero Mist.kit (v x ^ n) true ((Mist.powFacts (v x) n).left.mpr (And.intro (Tropic.Step.sign_zero Mist.kit (v x) (Mist.Abs.basic v x).left ((fun h ↦ Classical.byContradiction fun h_1 ↦ h ((Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) (v x)).mpr h_1)) h)) ((Iff.refl ¬n = 0).mpr ((fun h h_1 ↦ h ((Mist.DiscreteLift.eq Mist.liftN n 0).mp h_1)) ((fun h h_1 ↦ h ((Tropic.Op.eqSub Mist.kit (↑n) (Mist.Rule.nat 0)).mp h_1)) ((fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (↑n) (Mist.Rule.nat 0)) true h_1)) ((fun h h_1 ↦ h ((Tropic.Op.leSub Mist.kit (↑n) (Mist.Rule.nat 0)).mpr h_1)) ((Tropic.Op.ltNot Mist.kit (Mist.Rule.nat 0) ↑n).mp ((Mist.DiscreteLift.lt Mist.liftN 0 n).mp pos))))))))))))))), fun y hy close w _ u =>
          (u.unit A.safe (by exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.times f (Weave.pow y n); let _d1 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) n; (fun h ↦ h_1 (Weave.memForward _d0 A.F h)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one X) A.F (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n)) A.F (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n))) (atom_mul f (Weave.pow y n))) (Weave.memBackward f A.F h.mem) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n)) A.F A.F _d1 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n)) _d1 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n)) _d1 (atom_pow y n))) (Weave.m_diag _d1 A.F (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) n) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) A.F A.F A.F (Weave.memBackward y A.F hy) (safe A).1.2))))))).mp ?_⟩
        have eq : v y = v x := by
          have : Mist.Ultra v := ⟨sky_na hv⟩
          open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ have _d0 := Tropic.Op.eqSub Mist.kit (v y) (v x); have _d1 := Tropic.Op.leSub Mist.kit (v x) (v (y - x)); h (_d0.mpr (_d0.mp (Tropic.Op.orElim (v x ≤ v (y - x)) (v y = v x) (Mist.Ultra.sub v y x).right.left ((fun h h_1 ↦ h (_d1.mp h_1)) ((fun h h_1 ↦ h (_d1.mpr h_1)) ((Tropic.Op.ltNot Mist.kit (v (y - x)) (v x)).mp close)))))))
        simpa only [map_mul,map_pow,eq] using e)
    obtain ⟨_,u⟩ := nt
    have z : f * y^n ≠ 0 := by grind
    refine ⟨_,m,fun v t => ?_⟩
    by_cases l : Live A.F v
    · exact k v ⟨t,l⟩
    exact dead A.safe l (by exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.times f (Weave.pow y n); let _d1 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) n; (fun h ↦ h_1 (Weave.memForward _d0 A.F h)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one X) A.F (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n)) A.F (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n))) (atom_mul f (Weave.pow y n))) (Weave.memBackward f A.F h.mem) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n)) A.F A.F _d1 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n)) _d1 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n)) _d1 (atom_pow y n))) (Weave.m_diag _d1 A.F (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) n) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) A.F A.F A.F (Weave.memBackward y A.F m) (safe A).1.2)))))) z
  refine ⟨_, A.safe.box.one_mem,fun v t => ?_⟩
  rw [one_pow,mul_one]
  exact dead A.safe (fun l => nt ⟨v,t,l⟩) h.mem h.ne
where
  dead {K : Span X} {v} (s : Safe K) (l : ¬ Live K v)
      {x} (m : x ∈ K) (z : x ≠ 0) : v x = 1 :=
    le_antisymm
      (le_of_not_gt fun e => l ⟨_,s.inv m, inv_ne_zero z, by open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ let _d0 := Tropic.Basis.mk 17 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (v x⁻¹))) (Tropic.fork Mist.kit 1 (fun h ↦ Real.log (v x⁻¹)) fun h ↦ Real.log (Tropic.Step.one Mist.kit))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (v x)) (Real.log (Tropic.Step.one Mist.kit))) fun h ↦ Real.log (v x)) (Tropic.fork Mist.kit 5 (fun h ↦ Real.log (Tropic.Op.inv Mist.kit (v x))) fun h ↦ Tropic.Step.zero Mist.kit))); have _d1 := Tropic.spot_intro Mist.kit _d0; have _d2 := _d1 3 (Tropic.Op.sub Mist.kit (Real.log (v x)) (Real.log (Tropic.Step.one Mist.kit))) 17 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (v x)) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 17); have _d3 := Tropic.Lin.plus Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (v x)) (Real.log (Tropic.Step.one Mist.kit))); have _d4 := Tropic.Lin.rzPlus Mist.kit _d0; have _d5 := Tropic.Lin.radd Mist.kit _d0; have _d6 := _d1 0 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (v x⁻¹))) 17 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (v x⁻¹)))) (Eq.refl 17); have _d7 := _d1 1 (Real.log (v x⁻¹)) 17 (Eq.refl (Real.log (v x⁻¹))) (Eq.refl 17); have _d8 := _d1 2 (Real.log (Tropic.Step.one Mist.kit)) 17 (Eq.refl (Real.log (Tropic.Step.one Mist.kit))) (Eq.refl 17); have _d9 := Tropic.Lin.rzNeg Mist.kit _d0; have _d10 := _d1 4 (Real.log (v x)) 17 (Eq.refl (Real.log (v x))) (Eq.refl 17); have _d11 := _d1 5 (Real.log (Tropic.Op.inv Mist.kit (v x))) 17 (Eq.refl (Real.log (Tropic.Op.inv Mist.kit (v x)))) (Eq.refl 17); have _d12 := _d1 6 (Tropic.Step.zero Mist.kit) 17 (Eq.refl (Tropic.Step.zero Mist.kit)) (Eq.refl 17); have _d13 := Tropic.Lin.ofGood Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (v x)) (Real.log (Tropic.Step.one Mist.kit))); have _d14 := _d13 true; (fun h h_1 h_2 h_3 ↦ Tropic.Lin.finish Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (v x)) (Real.log (Tropic.Step.one Mist.kit))) true (Tropic.Pack.spot (Nat.pow 17 3)) _d2 (((((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 4))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 17 1)).plus (Tropic.Pack.spot (Nat.pow 17 5)).swap).swap)).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 2)).times 2).plus (Tropic.Pack.spot (Nat.pow 17 0)).swap)) (_d3 ((((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 4))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 17 1)).plus (Tropic.Pack.spot (Nat.pow 17 5)).swap).swap)).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap) (_d3 (((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 4))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 17 1)).plus (Tropic.Pack.spot (Nat.pow 17 5)).swap).swap)) (Tropic.Lin.ofZero Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (v x)) (Real.log (Tropic.Step.one Mist.kit))) (((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 4))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 17 1)).plus (Tropic.Pack.spot (Nat.pow 17 5)).swap).swap)) (_d4 ((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap) (_d4 (((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap) (_d5 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (v x⁻¹))) (Tropic.Pack.spot (Nat.pow 17 0)) _d6 (Real.log (v x⁻¹)) (Tropic.Pack.spot (Nat.pow 17 1)) _d7 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 17 2)) _d8 (Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (v x⁻¹)))) (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap (_d9 (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap) (_d5 (Tropic.Op.sub Mist.kit (Real.log (v x)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 17 3)) _d2 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 17 2)) _d8 (Real.log (v x)) (Tropic.Pack.spot (Nat.pow 17 4)) _d10 (Tropic.Op.subRow Mist.kit (Real.log (v x)) (Real.log (Tropic.Step.one Mist.kit)))))) ((((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 4))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 17 1)).plus (Tropic.Pack.spot (Nat.pow 17 5)).swap).swap) (_d4 (((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 4))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).swap (_d9 (((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 4))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap) (_d5 (Real.log (Tropic.Op.inv Mist.kit (v x))) (Tropic.Pack.spot (Nat.pow 17 5)) _d11 (Real.log (v x)) (Tropic.Pack.spot (Nat.pow 17 4)) _d10 (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 17 6)) _d12 (Mist.Rule.log_inv (v x)))) ((Tropic.Pack.spot (Nat.pow 17 1)).plus (Tropic.Pack.spot (Nat.pow 17 5)).swap).swap (_d9 ((Tropic.Pack.spot (Nat.pow 17 1)).plus (Tropic.Pack.spot (Nat.pow 17 5)).swap) (Tropic.Lin.req Mist.kit _d0 (Real.log (v x⁻¹)) (Tropic.Pack.spot (Nat.pow 17 1)) _d7 (Real.log (Tropic.Op.inv Mist.kit (v x))) (Tropic.Pack.spot (Nat.pow 17 5)) _d11 (Mist.Rule.eq_log (v x⁻¹) (Tropic.Op.inv Mist.kit (v x)) (Mist.Abs.inv v x))))))) (Tropic.Pack.spot (Nat.pow 17 6)).swap (_d14 (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 17 6)) _d12 h)) (((Tropic.Pack.spot (Nat.pow 17 2)).times 2).plus (Tropic.Pack.spot (Nat.pow 17 0)).swap) (_d3 ((Tropic.Pack.spot (Nat.pow 17 2)).times 2) (Tropic.Lin.times Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (v x)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 17 2)) (_d13 false (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 17 2)) _d8 h_1) 2) (Tropic.Pack.spot (Nat.pow 17 0)).swap (_d14 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (v x⁻¹))) (Tropic.Pack.spot (Nat.pow 17 0)) _d6 h_2))) 0 (Tropic.checked Mist.kit _d0 ((((((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 4))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 17 1)).plus (Tropic.Pack.spot (Nat.pow 17 5)).swap).swap)).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 2)).times 2).plus (Tropic.Pack.spot (Nat.pow 17 0)).swap)).plus ((Tropic.Pack.spot (Nat.pow 17 3)).swap.times 1).swap) 17 (Eq.refl 17) (Eq.refl true)) h_3) (Tropic.Step.of_zero Mist.kit (Tropic.Step.zero Mist.kit) true (Eq.refl (Tropic.Step.zero Mist.kit))) (Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one) (Mist.Rule.bridge_lr (Tropic.Step.one Mist.kit) (v x⁻¹) false ((Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) (v x⁻¹)).mp ((fun h ↦ Classical.byContradiction fun h_1 ↦ h ((Tropic.Op.ltNot Mist.kit (v x⁻¹) (Tropic.Step.one Mist.kit)).mpr h_1)) h)) (Tropic.Step.pos_one Mist.kit)) (Mist.Rule.bridge_s (v x) (Tropic.Step.one Mist.kit) false ((fun h h_1 ↦ h ((Tropic.Op.leSub Mist.kit (v x) (Tropic.Step.one Mist.kit)).mpr h_1)) ((Tropic.Op.ltNot Mist.kit (Tropic.Step.one Mist.kit) (v x)).mp e)) (Tropic.Step.pos_one Mist.kit)))⟩)
      (le_of_not_gt fun e => l ⟨_,m,z,e⟩)

lemma Mild.convoy (h : A.Mild n f) (pos : 0 < n) (l : j ≤ A.n) :
    (A.pare l).Mild n (A.convoy j f) := by
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun _ _ => puff_ne _ h.ne),
    convoy_mem l h.mem,fun v hv => ?_⟩
  obtain ⟨_,m,k⟩ := h.simultaneous pos
    (Set.finite_range (fun i : A.Fleet j => slide (helm i.reel)⁻¹ v))
    (by rintro _ ⟨_,rfl⟩; exact sky_slide hv (inv_mem (helm_harbor _)))
  refine ⟨_,convoy_mem l m,?_⟩
  rw [Page.convoy, Page.convoy, ← Finset.prod_pow, ← Finset.prod_mul_distrib,map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← smul_pow',← smul_mul', ← slide_inv]
  exact k _ ⟨i,rfl⟩

omit [FiberAPI] in
lemma Round.up (h : A.Round n f) {B} (l : A ≤ B) : B.Round n f :=
  h.mono (fiber_mono l.1 (Terrace.mono l.2))

open Filter

lemma Round.eventual_mild (h : A.Round n f) (pos : 0 < n) :
    ∀ᶠ B : Page q in atTop, B.Mild n f := by
  choose c _ e using fun i : A.Panel => A.ticks_value i.sail (A.safe.inv h.memF)
  choose a k using fun i => IsAlgClosed.exists_pow_nat_eq (c i) pos
  have u : ∀ᶠ B : Page q in atTop, ∀ i, constX (a i) ∈ B.F :=
    eventually_all.mpr fun i => eventual _ _
  filter_upwards [u,eventually_ge_atTop A] with B m l
  refine (h.up l).to_mild (fun s => ⟨_,m (A.panel s),?_⟩)
  rw [map_mul,← map_pow,k,s.const,← e,
    (A.same ..).mp (A.panel s).back (A.safe.inv h.memF),← map_mul,mul_inv_cancel₀ h.ne,map_one]

lemma begin_at (q) (w : V p) (j : ℕ) :
    ∃ n, Octave p n ∧ ∃ f, Rep n w f ∧ ∃ A : Page q, j ≤ A.n ∧ A.Mild n f := by
  obtain ⟨N,nN,k,f,r,h⟩ := at_cover w
  obtain ⟨B,z⟩ := cover q f
  obtain ⟨A,d,e⟩ := cofinal q N nN.ne' B.toTerrace
  have t := h.mono (full_mono d)
  have a := round (A := A) (A.mem_F.mpr ⟨t.mem,based_mono (Terrace.mono e) (B.coeff z)⟩) t
  have o := Octave.pow p k
  obtain ⟨_,l,m⟩ := ((eventually_ge_atTop (first q j)).and (a.eventual_mild o.pos)).exists
  exact ⟨_,o,_,r,_,mono_n l,m⟩

omit [FiberAPI] in
lemma Mild.pow (h : A.Mild n f) (d : ℕ) : A.Mild n (f^d) := by
  induction d with
  | zero => rw [pow_zero]; exact one
  | succ d ih => rw [pow_succ]; exact ih.mul h

lemma lower (pq : p ≠ q) (h : Glacier.Held q (ball q j) w)
    (b) (fees : ∀ A : Page q, 1 ≤ A.n → Fees q b (Nat.card (A.Fleet j))) :
    ∃ n, Octave p n ∧ ∃ f, Rep n (b • w) f ∧ ∃ A : Page q, A.n = j ∧ A.Mild n f := by
  obtain ⟨_,o,_,r,A,u,k⟩ := begin_at q w (max 1 j)
  obtain ⟨pos,l⟩ := max_le_iff.mp u
  obtain ⟨d,e⟩ := (fees A pos).pay (o.cool pq) r.kill
  rw [← e, ← A.passenger_count h]
  exact ⟨_,o,_,(A.caravan j r).nsmul d,_,pare_n l,(k.convoy o.pos l).pow d⟩

lemma depth_one (pq : p ≠ q) (h : Glacier.Held q (ball q 1) w) :
    ∃ n, Octave p n ∧ ∃ f, Rep n w f ∧ ∃ A : Page q, A.n = 1 ∧ A.Mild n f := by
  simpa only [one_smul] using lower pq h 1 fleet_one

variable [MicAPI X]

lemma Mild.depth_zero (h : A.Mild n f) (pos : 0 < n) (u : A.n = 0) :
    A.Cover n f :=
  h.cover pos fun _ k => (k.pos u).elim

end Page

lemma plain_cart [FiberAPI] [MicAPI X] (pq : p ≠ q)
    (w : V p) (h : Glacier.Held q ⊤ w) : toll q • w ∈ cart p q := by
  obtain ⟨_,o,_,r,_,z,m⟩ := Page.lower pq (j := 0)
    (fun g e _ => h g e trivial) _ (fun A d => A.fleet_size d 0)
  exact (m.depth_zero o.pos z).cartier o r

end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Beacon -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {p q : Primes}

variable {n d : ℕ} {w : V p} {f : X}

namespace Page


def staff (A : Page q) : Subgroup (A.Fleet 0) :=
  (GL2.borel _).comap (A.fleet 0).subtype

lemma staff_cost (A : Page q) (pos : 1 ≤ A.n) :
    Fees q (toll q) (Nat.card A.staff) :=
  (A.fleet_size pos 0).of_dvd (A.staff.card_subgroup_dvd_card)

variable {A : Page q}

lemma staff_iff (i : A.Fleet 0) : i ∈ A.staff ↔ i.reel.1 ∈ flag q A.n := by
  change i.1 ∈ GL2.borel _ ↔ _
  rw [← i.res]
  rfl

variable [FiberAPI]

lemma staff_panel (i : A.Fleet 0) :
    A.panel (whirl i.reel⁻¹) = A.panel (mast q) ↔ i ∈ A.staff := by
  rw [staff_iff, ← inv_mem_iff, mem_flag, ← whirl_one, ← A.line_panel,
    Subgroup.coe_one, line_eq_one]
  rfl

lemma close_read {z g} (o : Octave p n)
    (r : Rep n w f) (t : Rep n z g) (i : A.Fleet 0)
    (u : UnitAt (A.panel (whirl i.reel⁻¹)).W g)
    (h : f-g ∈ (A.panel (whirl i.reel⁻¹)).dust) :
    cxCV (helm i.reel) • w - cxCV (helm i.reel) • z ∈ asleep p q := by
  rw [← smul_sub]
  refine hush_at o ((r.sub t).smul _) (x := 1) ?_
  rw [one_pow]
  apply Tint.make (mast q).fine.ring
  rw [div_one, ← smul_one (helm i.reel), ← smul_sub, div_sub_one t.ne]
  have a : (f-g)/g ∈ (A.panel (whirl i.reel⁻¹)).dust := by
    focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.slash (Weave.minus f g) g; let _d1 := Weave.s_mul (A.panel (whirl i.reel⁻¹)).1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)); (fun h ↦ h_1 (Weave.memForward _d0 _d1 h)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one X) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus f g)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv g)) _d1 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus f g)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv g))) (Weave.slash_atom (Weave.minus f g) g)) (Weave.memBackward (Weave.minus f g) _d1 h) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv g)) _d1 _d1 (A.panel (whirl i.reel⁻¹)).1 (Weave.memBackward (Weave.inv g) (A.panel (whirl i.reel⁻¹)).1 u.3) (Local.prime (Panel.fine (A.panel (whirl i.reel⁻¹))).ring).2.1))))
  have b := (whirl i.reel⁻¹).mem_dust.mp (A.dust_le _ a)
  rw [whirl_w,inv_inv] at b
  exact (mast q).mem_dust.mpr b

lemma Bark.signal (hf : A.Bark n f) (pq : p ≠ q) (o : Octave p n) (r : Rep n w f)
    (pos : 1 ≤ A.n) (h : Glacier.Held q (flag q 1) w) :
    ∃ z g, Rep n z g ∧ A.Bark n g ∧
      A.passengers 0 z - Nat.card A.staff • w ∈ asleep p q := by
  classical
  obtain ⟨_,k,t,u⟩ := Fabric.switch A.smooth (A.tamed (o.cool pq)) hf.fabric (A.panel (mast q))
  have b := Bark.make k
  obtain ⟨_,e⟩ := b.nice.mild.round.wave o
  refine ⟨_,_,e,b,?_⟩
  have sz : Nat.card A.staff = _ :=
    (Nat.card_eq_fintype_card (α := {i // i ∈ A.staff})).trans (Fintype.card_subtype _)
  rw [sz,← Finset.sum_const, Finset.sum_filter, passengers, ← Finset.sum_sub_distrib]
  refine (asleep p q).sum_mem (fun i _ => ?_)
  split
  next m =>
    have fix : cxCV (helm i.reel) • w = w := by
      rw [helm_cv]
      exact h _ _ (flag_anti q pos ((staff_iff i).mp m))
    rw [← fix]
    refine close_read o e r i (hf.vu _) ?_
    rw [(staff_panel i).mpr m]
    exact t
  next m =>
    have one : UnitAt (A.panel (whirl i.reel⁻¹)).W 1 := by
      focus (rename_i _ri0 _ _ _; exact (Classical.byContradiction fun h ↦ have _d0 := Weave.backward (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) atom_one); have _d1 := Weave.backward (Weave.s_one X) (A.panel (whirl i.reel⁻¹)).1 (Local.prime (Panel.fine (A.panel (whirl i.reel⁻¹))).ring).1.1; let _d2 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.co X))); (fun h ↦ Weave.nonzero X (Weave.forward (Weave.s_one X) (Weave.s_zero X) h)) (Weave.m_pre (Weave.s_one X) (Weave.s_one X) (Weave.s_zero X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) _d0 (Classical.byContradiction fun h_1 ↦ h (UnitAt.mk (fun h ↦ h_1 (Weave.memBackward (Weave.co X) (Weave.s_zero X) ((Weave.van_iff (Weave.co X)).mpr h))) (Weave.memForward (Weave.co X) (A.panel (whirl i.reel⁻¹)).1 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) (A.panel (whirl i.reel⁻¹)).1 (Weave.s_one X) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) atom_one)) _d1)) (Weave.memForward (Weave.inv (Weave.co X)) (A.panel (whirl i.reel⁻¹)).1 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.co X))) (Weave.s_one X) (A.panel (whirl i.reel⁻¹)).1 _d2 (Weave.m_swap (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.co X))) _d2 (Weave.m_pre (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.co X))) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) _d0 (Weave.ident _d2))) (Weave.m_pre _d2 (Weave.s_one X) (A.panel (whirl i.reel⁻¹)).1 (Weave.s_one X) (Weave.backward _d2 (Weave.s_one X) (Weave.inv_le (Weave.co X))) _d1))))))))
    simpa only [smul_zero] using close_read o e Rep.one i one (u _ ((staff_panel i).not.mpr m))

end Page

theorem lift_mast [FiberAPI] [MicAPI X] (pq : p ≠ q)
    (w : V p) (hw : w ∈ cart p q) (h : Glacier.Held q (flag q 1) w) :
    ∃ y ∈ cart p q, Glacier.Held q ⊤ y ∧ y - toll q • w ∈ asleep p q := by
  obtain ⟨_,o,_,r,B,k⟩ := Cart.bark hw
  obtain ⟨A,l,e⟩ := exists_ge_ge B (Page.first q 1)
  have pos : 1 ≤ A.n := Page.mono_n e
  obtain ⟨d,t⟩ := (A.staff_cost pos).pay (o.cool pq) r.kill
  obtain ⟨_,_,s,b,a⟩ := (k.up l).signal pq o r pos h
  have r' := (A.caravan 0 s).nsmul d
  have c := ((b.nice.mild.convoy o.pos (Nat.zero_le _)).pow d).depth_zero o.pos rfl
  refine ⟨_, c.cartier o r', ?_, ?_⟩
  · have f := Page.held_of r' o.ne c.mem
    rwa [Page.pare_n, ball_zero] at f
  rw [← t, ← smul_sub]
  exact (asleep p q).nsmul_mem a _

end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Rotor -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Rotor

open Nat (Primes)
open Auto North

variable (q : Primes)


def a : kL q := small q (via q (zeta (q.val^2-1)))

def b : kL q := a q ^ q.val

lemma a_prim : IsPrimitiveRoot (a q) (q.val^2-1) :=
  primitive_small_zeta (tame_degree q (by decide))

lemma a_ne : a q ≠ 0 := (a_prim q).ne_zero (level_ne_zero (tame_degree q (by decide)))

lemma b_ne : b q ≠ 0 := pow_ne_zero _ (a_ne q)

lemma b_pow : b q ^ q.val = a q := by
  have h := q.2.one_lt
  have sq : 1 ≤ q.val^2 := Nat.one_le_pow _ _ h.le
  rw [b, ← pow_mul, ← pow_two, ← Nat.sub_add_cancel sq, pow_succ, (a_prim q).pow_eq_one, one_mul]

lemma ratio_prim : IsPrimitiveRoot (b q / a q) (q.val+1) := by
  rw [show b q / a q = a q ^ (q.val-1) by rw [b, pow_sub₀ _ (a_ne q) q.2.one_lt.le, pow_one, div_eq_mul_inv]]
  exact (a_prim q).pow (Nat.pos_of_ne_zero (level_ne_zero (tame_degree q (by decide))))
    (by simpa [mul_comm] using Nat.sq_sub_sq q.val 1)

lemma different : b q ≠ a q := by
  rw [Ne, ← div_eq_one_iff_eq (a_ne q)]
  exact (ratio_prim q).ne_one (Nat.succ_lt_succ q.2.pos)


def read : ℤ_[q] →+* kL q := (algebraMap (ZMod q.val) (kL q)).comp PadicInt.toZMod

lemma read_eq (x) :
    read q x = algebraMap (ZMod q.val) (kL q) (PadicInt.toZMod x) := rfl

lemma read_pow (x : ℤ_[q]) : read q x ^ q.val = read q x := by
  rw [read_eq, ← map_pow, ZMod.pow_card]

lemma read_eq_read {x y : ℤ_[q]} : read q x = read q y ↔
    PadicInt.toZMod x = PadicInt.toZMod y :=
  (algebraMap (ZMod q.val) (kL q)).injective.eq_iff

lemma read_zero (x) : read q x = 0 ↔ residue q 1 x = 0 := by
  rw [← map_zero (read q), read_eq_read, map_zero, residue_eq_zero_iff, pow_one, toZMod_eq_zero]

lemma trace_lift : ∃ x, read q x = a q + b q := by
  have e : (a q + b q) ^ q.val = a q + b q := by
    rw [add_pow_char,b_pow,add_comm]
    rfl
  have h := (Subfield.mem_bot_iff_pow_eq_self _ _).mpr e
  have incl : (⊥ : Subfield (kL q)) ≤ (algebraMap (ZMod q.val) (kL q)).fieldRange := bot_le
  obtain ⟨x,hx⟩ := incl h
  exact ⟨x.val, by simpa [read_eq] using hx⟩

def chi : ℤ_[q]ˣ := cycl q (loc q (tau q))

lemma read_chi : read q (chi q) = b q * a q := by
  rw [read_eq, chi, ← cycl₁_val, cycl₁_tau_level_two,pow_succ]
  rfl

def rotor : Kq q :=
  ⟨0, -(chi q : ℤ_[q]), 1, (trace_lift q).choose, by simp⟩

lemma det_rotor : (rotor q).det = chi q := by
  apply Units.ext
  simp [GL2.val_det,rotor]

lemma rotor_e : act (rotor q) e₁ = e₂ := by rw [act_e₁]; rfl


def needle (x : Vec q) : kL q := read q x.1 + read q x.2 * a q

lemma needle_pow (x : Vec q) :
    needle q x ^ q.val = read q x.1 + read q x.2 * b q := by
  rw [needle,add_pow_char,mul_pow,read_pow,read_pow]; rfl

lemma needle_rotor (x) : needle q (act (rotor q) x) = a q * needle q x := by
  simp [needle,act,rotor,read_chi,(trace_lift q).choose_spec]
  ring

lemma needle_act (i : ℕ) (x) :
    needle q (act (rotor q ^ i) x) = a q ^ i * needle q x := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', act_mul, needle_rotor, ih, pow_succ', mul_assoc]

lemma needle_inj {x y} (h : needle q x = needle q y) :
    read q x.1 = read q y.1 ∧ read q x.2 = read q y.2 := by
  have p := congrArg (· ^ q.val) h
  simp only [needle_pow] at p
  unfold needle at h
  have hy : read q x.2 = read q y.2 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (different q))
    linear_combination p - h
  rw [hy] at h
  exact ⟨add_right_cancel h,hy⟩

lemma needle_col (i : ℕ) : needle q (act (rotor q ^ i) e₁) = a q ^ i := by
  rw [needle_act]; simp [needle,e₁]

lemma needle_nonzero (g : Kq q) : needle q (act g e₁) ≠ 0 := by
  intro h
  obtain ⟨ha,hc⟩ := needle_inj q (y := (0,0)) (h.trans (by simp [needle]))
  rw [act_e₁] at ha hc
  simp only [map_zero] at ha hc
  have n := (g.unit.map (read q)).ne_zero
  simp [ha,hc] at n

def phase (g : Kq q) := needle q (act g e₁) ^ q.val / needle q (act g e₁)

lemma phase_root (g : Kq q) : phase q g ^ (q.val+1) = 1 := by
  have e (x) : (needle q x ^ q.val)^q.val = needle q x := by
    rw [needle_pow, add_pow_char,mul_pow,b_pow,read_pow,read_pow]; rfl
  rw [phase, div_pow, div_eq_one_iff_eq (pow_ne_zero _ (needle_nonzero _ _)),
    pow_succ,pow_succ,e, mul_comm]

lemma phase_one (g : Kq q) : phase q g = 1 ↔ line 1 g = line 1 1 := by
        rw [phase, div_eq_one_iff_eq (needle_nonzero _ _), needle_pow, needle, act_e₁,
    /- -/ add_right_inj, ← sub_eq_zero, ← mul_sub,mul_eq_zero,
          or_iff_left (sub_ne_zero.mpr (different q)),line_eq_one]
        exact read_zero q _

lemma phase_mul (i : ℕ) (g : Kq q) :
    phase q (rotor q ^ i * g) = (b q / a q) ^ i * phase q g := by
  rw [phase, act_mul, needle_act, mul_pow,pow_right_comm (a q), phase, b, div_pow,div_mul_div_comm]

lemma phase_iff (i : ℕ) (g : Kq q) :
    phase q g = (b q / a q) ^ i ↔ line 1 g = line 1 (rotor q ^ i) := by
  obtain ⟨k,rfl⟩ : ∃ k, g = rotor q ^ i * k := ⟨_,(mul_inv_cancel_left _ _).symm⟩
  have ne : (b q / a q) ^ i ≠ 0 := pow_ne_zero _ (div_ne_zero (b_ne q) (a_ne q))
  rw [phase_mul,mul_eq_left₀ ne,phase_one,← line_mul_cancel (rotor q ^ i),mul_one]


lemma cycle (g : Kq q) :
    ∃! i : Fin (q.val+1), line 1 g = line 1 (rotor q ^ i.val) := by
  obtain ⟨i,hi,e⟩ := (ratio_prim q).eq_pow_of_pow_eq_one (phase_root q g)
  exact ⟨⟨i,hi⟩, (phase_iff ..).mp e.symm, fun j hj =>
    Fin.ext ((ratio_prim q).pow_inj j.isLt hi (((phase_iff ..).mpr hj).symm.trans e.symm))⟩


lemma order_rotor : orderOf (GL2.map PadicInt.toZMod (rotor q)) = q.val^2 - 1 := by
  rw [orderOf_eq_iff (Nat.pos_of_ne_zero (level_ne_zero (tame_degree q (by decide))))]
  simp_rw [← map_pow]
  constructor
  · have e (x) : needle q (act (rotor q ^ (q.val^2 - 1)) x) =
        needle q (act 1 x) := by rw [needle_act,(a_prim q).pow_eq_one,one_mul,act_one]
    obtain ⟨ha,hc⟩ := needle_inj q (e e₁)
    obtain ⟨hb,hd⟩ := needle_inj q (e e₂)
    rw [act_e₁,act_e₁,read_eq_read] at ha hc
    rw [act_e₂,act_e₂,read_eq_read] at hb hd
    rw [← map_one (GL2.map PadicInt.toZMod)]
    exact GL2.ext ha hb hc hd
  · intro i hi pos h
    rw [← map_one (GL2.map PadicInt.toZMod)] at h
    have ha := (read_eq_read q).mpr (congrArg GL2.a h)
    have hc := (read_eq_read q).mpr (congrArg GL2.c h)
    apply hi.not_ge
    apply Nat.le_of_dvd pos
    apply (a_prim q).dvd_of_pow_eq_one
    rw [← needle_col, needle, act_e₁]
    simp only [ha,hc,GL2.one_a,GL2.one_c,map_one,map_zero,zero_mul,add_zero]

end OAI.NumberTheory.RankCircuits.XL.Fiber.Rotor
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glint -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

open Rotor


def Glint (A : Page q) (f : X) (r : kL q) : Prop :=
  ∃ c ∈ A.K, v q c ≤ 1 ∧ f = constX c ∧ rem q c = r

namespace Glint

variable {A : Page q} {f g : X} {r s : kL q}

lemma add (h : Glint A f r) (k : Glint A g s) : Glint A (f+g) (r+s) := by
  obtain ⟨_,c,x,rfl,rfl⟩ := h
  obtain ⟨_,d,y,rfl,rfl⟩ := k
  exact ⟨_,add_mem c d,by focus (rename_i _ri0 _ri1; open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ let _d0 := Tropic.Basis.mk 13 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 + _ri1))) (Real.log (Tropic.Step.one Mist.kit))) fun h ↦ Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h ↦ Real.log ((v q) (_ri0 + _ri1))) fun h ↦ Tropic.Op.sub Mist.kit (Real.log ((v q) _ri0)) (Real.log (Tropic.Step.one Mist.kit)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h ↦ Real.log ((v q) _ri0)) fun h ↦ Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 + _ri1))) (Real.log ((v q) _ri0))) (Tropic.fork Mist.kit 6 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log ((v q) _ri1)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.fork Mist.kit 7 (fun h ↦ Real.log ((v q) _ri1)) fun h ↦ Tropic.Op.sub Mist.kit (Real.log ((v q) _ri1)) (Real.log ((v q) (_ri0 + _ri1))))))); have _d1 := Tropic.spot_intro Mist.kit _d0; have _d2 := _d1 0 (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 + _ri1))) (Real.log (Tropic.Step.one Mist.kit))) 13 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 + _ri1))) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 13); have _d3 := Tropic.Lin.finish Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 + _ri1))) (Real.log (Tropic.Step.one Mist.kit))) true (Tropic.Pack.spot (Nat.pow 13 0)) _d2; have _d4 := Tropic.Lin.plus Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 + _ri1))) (Real.log (Tropic.Step.one Mist.kit))); have _d5 := Tropic.Lin.ofZero Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 + _ri1))) (Real.log (Tropic.Step.one Mist.kit))); have _d6 := Tropic.Lin.rzPlus Mist.kit _d0; have _d7 := Tropic.Lin.rzNeg Mist.kit _d0; have _d8 := Tropic.Lin.radd Mist.kit _d0; have _d9 := _d1 1 (Real.log (Tropic.Step.one Mist.kit)) 13 (Eq.refl (Real.log (Tropic.Step.one Mist.kit))) (Eq.refl 13); have _d10 := _d1 2 (Real.log ((v q) (_ri0 + _ri1))) 13 (Eq.refl (Real.log ((v q) (_ri0 + _ri1)))) (Eq.refl 13); have _d11 := Tropic.Op.subRow Mist.kit (Real.log ((v q) (_ri0 + _ri1))); have _d12 := _d6 (((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap (_d7 (((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap) (_d8 (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 + _ri1))) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 13 0)) _d2 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 13 1)) _d9 (Real.log ((v q) (_ri0 + _ri1))) (Tropic.Pack.spot (Nat.pow 13 2)) _d10 (_d11 (Real.log (Tropic.Step.one Mist.kit))))); have _d13 := _d1 3 (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri0)) (Real.log (Tropic.Step.one Mist.kit))) 13 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri0)) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 13); have _d14 := _d1 4 (Real.log ((v q) _ri0)) 13 (Eq.refl (Real.log ((v q) _ri0))) (Eq.refl 13); have _d15 := _d1 5 (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 + _ri1))) (Real.log ((v q) _ri0))) 13 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 + _ri1))) (Real.log ((v q) _ri0)))) (Eq.refl 13); have _d16 := Tropic.Lin.ofGood Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 + _ri1))) (Real.log (Tropic.Step.one Mist.kit))); have _d17 := _d16 true; have _d18 := Tropic.checked Mist.kit _d0; have _d19 := Tropic.Op.leSub Mist.kit ((v q) (_ri0 + _ri1)); have _d20 := _d1 6 (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri1)) (Real.log (Tropic.Step.one Mist.kit))) 13 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri1)) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 13); have _d21 := _d1 7 (Real.log ((v q) _ri1)) 13 (Eq.refl (Real.log ((v q) _ri1))) (Eq.refl 13); have _d22 := Tropic.Op.subRow Mist.kit (Real.log ((v q) _ri1)); have _d23 := _d1 8 (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri1)) (Real.log ((v q) (_ri0 + _ri1)))) 13 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri1)) (Real.log ((v q) (_ri0 + _ri1))))) (Eq.refl 13); have _d24 := (Tropic.Op.leSub Mist.kit ((v q) _ri1) (Tropic.Step.one Mist.kit)).mp y; have _d25 := Mist.Rule.bridge_np ((v q) _ri1); have _d26 := (fun h h_1 ↦ h ((_d19 (Tropic.Step.one Mist.kit)).mpr h_1)) h; have _d27 := Mist.Rule.bridge_pn ((v q) (_ri0 + _ri1)) (Tropic.Step.one Mist.kit) false _d26 ((fun h h_1 ↦ Classical.byContradiction fun h_2 ↦ _d25 (Tropic.Step.one Mist.kit) true h h_2 h_1) _d24 (Mist.Abs.basic (v q) _ri1).left); have _d28 := Mist.Rule.bridge_s ((v q) (_ri0 + _ri1)) (Tropic.Step.one Mist.kit) false _d26 (Tropic.Step.pos_one Mist.kit); have _d29 := (_d19 ((v q) _ri0)).mp ((fun h h_1 ↦ Classical.byContradiction fun h_2 ↦ h_1 (Tropic.Op.orElim ((v q) (_ri0 + _ri1) ≤ (v q) _ri0) ((v q) _ri1 = (v q) (_ri0 + _ri1)) h h_2)) (Mist.Ultra.add (v q) _ri0 _ri1).left ((fun h h_1 ↦ h ((Tropic.Op.eqSub Mist.kit ((v q) _ri1) ((v q) (_ri0 + _ri1))).mp h_1)) fun h ↦ (fun h ↦ (fun h h_1 h_2 ↦ _d3 (((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 13 6)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).plus (((Tropic.Pack.spot (Nat.pow 13 8)).plus (Tropic.Pack.spot (Nat.pow 13 2))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).swap)).plus ((Tropic.Pack.spot (Nat.pow 13 6)).swap.plus (Tropic.Pack.spot (Nat.pow 13 8)))) (_d4 ((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 13 6)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).plus (((Tropic.Pack.spot (Nat.pow 13 8)).plus (Tropic.Pack.spot (Nat.pow 13 2))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).swap)) (_d5 ((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 13 6)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).plus (((Tropic.Pack.spot (Nat.pow 13 8)).plus (Tropic.Pack.spot (Nat.pow 13 2))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).swap)) (_d12 ((((Tropic.Pack.spot (Nat.pow 13 6)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).plus (((Tropic.Pack.spot (Nat.pow 13 8)).plus (Tropic.Pack.spot (Nat.pow 13 2))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).swap) (_d6 (((Tropic.Pack.spot (Nat.pow 13 6)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap) (_d8 (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri1)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 13 6)) _d20 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 13 1)) _d9 (Real.log ((v q) _ri1)) (Tropic.Pack.spot (Nat.pow 13 7)) _d21 (_d22 (Real.log (Tropic.Step.one Mist.kit)))) (((Tropic.Pack.spot (Nat.pow 13 8)).plus (Tropic.Pack.spot (Nat.pow 13 2))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).swap (_d7 (((Tropic.Pack.spot (Nat.pow 13 8)).plus (Tropic.Pack.spot (Nat.pow 13 2))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap) (_d8 (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri1)) (Real.log ((v q) (_ri0 + _ri1)))) (Tropic.Pack.spot (Nat.pow 13 8)) _d23 (Real.log ((v q) (_ri0 + _ri1))) (Tropic.Pack.spot (Nat.pow 13 2)) _d10 (Real.log ((v q) _ri1)) (Tropic.Pack.spot (Nat.pow 13 7)) _d21 (_d22 (Real.log ((v q) (_ri0 + _ri1))))))))) ((Tropic.Pack.spot (Nat.pow 13 6)).swap.plus (Tropic.Pack.spot (Nat.pow 13 8))) (_d4 (Tropic.Pack.spot (Nat.pow 13 6)).swap (_d17 (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri1)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 13 6)) _d20 h) (Tropic.Pack.spot (Nat.pow 13 8)) (_d16 false (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri1)) (Real.log ((v q) (_ri0 + _ri1)))) (Tropic.Pack.spot (Nat.pow 13 8)) _d23 h_1))) 0 (_d18 ((((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 13 6)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).plus (((Tropic.Pack.spot (Nat.pow 13 8)).plus (Tropic.Pack.spot (Nat.pow 13 2))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).swap)).plus ((Tropic.Pack.spot (Nat.pow 13 6)).swap.plus (Tropic.Pack.spot (Nat.pow 13 8)))).plus ((Tropic.Pack.spot (Nat.pow 13 0)).swap.times 1).swap) 13 (Eq.refl 13) (Eq.refl true)) h_2) (Mist.Rule.bridge_lr ((v q) _ri1) (Tropic.Step.one Mist.kit) false _d24 (_d25 ((v q) (_ri0 + _ri1)) false (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit ((v q) _ri1) ((v q) (_ri0 + _ri1))) false h) _d27)) (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri1)) (Real.log ((v q) (_ri0 + _ri1)))) false (Mist.Rule.bridge_eq ((v q) _ri1) ((v q) (_ri0 + _ri1)) h)) _d28) h)); (fun h h_1 h_2 ↦ _d3 (((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 13 3)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 13 5)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap))).plus ((Tropic.Pack.spot (Nat.pow 13 3)).swap.plus (Tropic.Pack.spot (Nat.pow 13 5)).swap)) (_d4 ((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 13 3)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 13 5)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap))) (_d5 ((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 13 3)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 13 5)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap))) (_d12 ((((Tropic.Pack.spot (Nat.pow 13 3)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 13 5)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap)) (_d6 (((Tropic.Pack.spot (Nat.pow 13 3)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 4)).swap) (_d8 (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri0)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 13 3)) _d13 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 13 1)) _d9 (Real.log ((v q) _ri0)) (Tropic.Pack.spot (Nat.pow 13 4)) _d14 (Tropic.Op.subRow Mist.kit (Real.log ((v q) _ri0)) (Real.log (Tropic.Step.one Mist.kit)))) (((Tropic.Pack.spot (Nat.pow 13 5)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap) (_d8 (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 + _ri1))) (Real.log ((v q) _ri0))) (Tropic.Pack.spot (Nat.pow 13 5)) _d15 (Real.log ((v q) _ri0)) (Tropic.Pack.spot (Nat.pow 13 4)) _d14 (Real.log ((v q) (_ri0 + _ri1))) (Tropic.Pack.spot (Nat.pow 13 2)) _d10 (_d11 (Real.log ((v q) _ri0))))))) ((Tropic.Pack.spot (Nat.pow 13 3)).swap.plus (Tropic.Pack.spot (Nat.pow 13 5)).swap) (_d4 (Tropic.Pack.spot (Nat.pow 13 3)).swap (_d17 (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri0)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 13 3)) _d13 h) (Tropic.Pack.spot (Nat.pow 13 5)).swap (_d17 (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 + _ri1))) (Real.log ((v q) _ri0))) (Tropic.Pack.spot (Nat.pow 13 5)) _d15 h_1))) 0 (_d18 ((((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 13 3)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 13 5)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap))).plus ((Tropic.Pack.spot (Nat.pow 13 3)).swap.plus (Tropic.Pack.spot (Nat.pow 13 5)).swap)).plus ((Tropic.Pack.spot (Nat.pow 13 0)).swap.times 1).swap) 13 (Eq.refl 13) (Eq.refl true)) h_2) (Mist.Rule.bridge_lr ((v q) _ri0) (Tropic.Step.one Mist.kit) false ((Tropic.Op.leSub Mist.kit ((v q) _ri0) (Tropic.Step.one Mist.kit)).mp x) ((fun h h_1 h_2 ↦ h_1 (Mist.Rule.bridge_nn ((v q) (_ri0 + _ri1)) ((v q) _ri0) true h h_2)) _d29 _d27)) (Mist.Rule.bridge_lr ((v q) (_ri0 + _ri1)) ((v q) _ri0) false _d29 _d27) _d28)),(map_add ..).symm,rem_add q x y⟩

lemma sub (h : Glint A f r) (k : Glint A g s) : Glint A (f-g) (r-s) := by
  obtain ⟨_,c,x,rfl,rfl⟩ := h
  obtain ⟨_,d,y,rfl,rfl⟩ := k
  exact ⟨_,sub_mem c d,by focus (rename_i _ri0 _ri1; open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ let _d0 := Tropic.Basis.mk 13 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 - _ri1))) (Real.log (Tropic.Step.one Mist.kit))) fun h ↦ Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h ↦ Real.log ((v q) (_ri0 - _ri1))) fun h ↦ Tropic.Op.sub Mist.kit (Real.log ((v q) _ri0)) (Real.log (Tropic.Step.one Mist.kit)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h ↦ Real.log ((v q) _ri0)) fun h ↦ Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 - _ri1))) (Real.log ((v q) _ri0))) (Tropic.fork Mist.kit 6 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log ((v q) _ri1)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.fork Mist.kit 7 (fun h ↦ Real.log ((v q) _ri1)) fun h ↦ Tropic.Op.sub Mist.kit (Real.log ((v q) _ri1)) (Real.log ((v q) (_ri0 - _ri1))))))); have _d1 := Tropic.spot_intro Mist.kit _d0; have _d2 := _d1 0 (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 - _ri1))) (Real.log (Tropic.Step.one Mist.kit))) 13 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 - _ri1))) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 13); have _d3 := Tropic.Lin.finish Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 - _ri1))) (Real.log (Tropic.Step.one Mist.kit))) true (Tropic.Pack.spot (Nat.pow 13 0)) _d2; have _d4 := Tropic.Lin.plus Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 - _ri1))) (Real.log (Tropic.Step.one Mist.kit))); have _d5 := Tropic.Lin.ofZero Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 - _ri1))) (Real.log (Tropic.Step.one Mist.kit))); have _d6 := Tropic.Lin.rzPlus Mist.kit _d0; have _d7 := Tropic.Lin.rzNeg Mist.kit _d0; have _d8 := Tropic.Lin.radd Mist.kit _d0; have _d9 := _d1 1 (Real.log (Tropic.Step.one Mist.kit)) 13 (Eq.refl (Real.log (Tropic.Step.one Mist.kit))) (Eq.refl 13); have _d10 := _d1 2 (Real.log ((v q) (_ri0 - _ri1))) 13 (Eq.refl (Real.log ((v q) (_ri0 - _ri1)))) (Eq.refl 13); have _d11 := Tropic.Op.subRow Mist.kit (Real.log ((v q) (_ri0 - _ri1))); have _d12 := _d6 (((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap (_d7 (((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap) (_d8 (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 - _ri1))) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 13 0)) _d2 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 13 1)) _d9 (Real.log ((v q) (_ri0 - _ri1))) (Tropic.Pack.spot (Nat.pow 13 2)) _d10 (_d11 (Real.log (Tropic.Step.one Mist.kit))))); have _d13 := _d1 3 (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri0)) (Real.log (Tropic.Step.one Mist.kit))) 13 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri0)) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 13); have _d14 := _d1 4 (Real.log ((v q) _ri0)) 13 (Eq.refl (Real.log ((v q) _ri0))) (Eq.refl 13); have _d15 := _d1 5 (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 - _ri1))) (Real.log ((v q) _ri0))) 13 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 - _ri1))) (Real.log ((v q) _ri0)))) (Eq.refl 13); have _d16 := Tropic.Lin.ofGood Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 - _ri1))) (Real.log (Tropic.Step.one Mist.kit))); have _d17 := _d16 true; have _d18 := Tropic.checked Mist.kit _d0; have _d19 := Tropic.Op.leSub Mist.kit ((v q) (_ri0 - _ri1)); have _d20 := _d1 6 (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri1)) (Real.log (Tropic.Step.one Mist.kit))) 13 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri1)) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 13); have _d21 := _d1 7 (Real.log ((v q) _ri1)) 13 (Eq.refl (Real.log ((v q) _ri1))) (Eq.refl 13); have _d22 := Tropic.Op.subRow Mist.kit (Real.log ((v q) _ri1)); have _d23 := _d1 8 (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri1)) (Real.log ((v q) (_ri0 - _ri1)))) 13 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri1)) (Real.log ((v q) (_ri0 - _ri1))))) (Eq.refl 13); have _d24 := (Tropic.Op.leSub Mist.kit ((v q) _ri1) (Tropic.Step.one Mist.kit)).mp y; have _d25 := Mist.Rule.bridge_np ((v q) _ri1); have _d26 := (fun h h_1 ↦ h ((_d19 (Tropic.Step.one Mist.kit)).mpr h_1)) h; have _d27 := Mist.Rule.bridge_pn ((v q) (_ri0 - _ri1)) (Tropic.Step.one Mist.kit) false _d26 ((fun h h_1 ↦ Classical.byContradiction fun h_2 ↦ _d25 (Tropic.Step.one Mist.kit) true h h_2 h_1) _d24 (Mist.Abs.basic (v q) _ri1).left); have _d28 := Mist.Rule.bridge_s ((v q) (_ri0 - _ri1)) (Tropic.Step.one Mist.kit) false _d26 (Tropic.Step.pos_one Mist.kit); have _d29 := (_d19 ((v q) _ri0)).mp ((fun h h_1 ↦ Classical.byContradiction fun h_2 ↦ h_1 (Tropic.Op.orElim ((v q) (_ri0 - _ri1) ≤ (v q) _ri0) ((v q) _ri1 = (v q) (_ri0 - _ri1)) h h_2)) (Mist.Ultra.sub (v q) _ri0 _ri1).left ((fun h h_1 ↦ h ((Tropic.Op.eqSub Mist.kit ((v q) _ri1) ((v q) (_ri0 - _ri1))).mp h_1)) fun h ↦ (fun h ↦ (fun h h_1 h_2 ↦ _d3 (((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 13 6)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).plus (((Tropic.Pack.spot (Nat.pow 13 8)).plus (Tropic.Pack.spot (Nat.pow 13 2))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).swap)).plus ((Tropic.Pack.spot (Nat.pow 13 6)).swap.plus (Tropic.Pack.spot (Nat.pow 13 8)))) (_d4 ((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 13 6)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).plus (((Tropic.Pack.spot (Nat.pow 13 8)).plus (Tropic.Pack.spot (Nat.pow 13 2))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).swap)) (_d5 ((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 13 6)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).plus (((Tropic.Pack.spot (Nat.pow 13 8)).plus (Tropic.Pack.spot (Nat.pow 13 2))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).swap)) (_d12 ((((Tropic.Pack.spot (Nat.pow 13 6)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).plus (((Tropic.Pack.spot (Nat.pow 13 8)).plus (Tropic.Pack.spot (Nat.pow 13 2))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).swap) (_d6 (((Tropic.Pack.spot (Nat.pow 13 6)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap) (_d8 (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri1)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 13 6)) _d20 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 13 1)) _d9 (Real.log ((v q) _ri1)) (Tropic.Pack.spot (Nat.pow 13 7)) _d21 (_d22 (Real.log (Tropic.Step.one Mist.kit)))) (((Tropic.Pack.spot (Nat.pow 13 8)).plus (Tropic.Pack.spot (Nat.pow 13 2))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).swap (_d7 (((Tropic.Pack.spot (Nat.pow 13 8)).plus (Tropic.Pack.spot (Nat.pow 13 2))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap) (_d8 (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri1)) (Real.log ((v q) (_ri0 - _ri1)))) (Tropic.Pack.spot (Nat.pow 13 8)) _d23 (Real.log ((v q) (_ri0 - _ri1))) (Tropic.Pack.spot (Nat.pow 13 2)) _d10 (Real.log ((v q) _ri1)) (Tropic.Pack.spot (Nat.pow 13 7)) _d21 (_d22 (Real.log ((v q) (_ri0 - _ri1))))))))) ((Tropic.Pack.spot (Nat.pow 13 6)).swap.plus (Tropic.Pack.spot (Nat.pow 13 8))) (_d4 (Tropic.Pack.spot (Nat.pow 13 6)).swap (_d17 (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri1)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 13 6)) _d20 h) (Tropic.Pack.spot (Nat.pow 13 8)) (_d16 false (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri1)) (Real.log ((v q) (_ri0 - _ri1)))) (Tropic.Pack.spot (Nat.pow 13 8)) _d23 h_1))) 0 (_d18 ((((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 13 6)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).plus (((Tropic.Pack.spot (Nat.pow 13 8)).plus (Tropic.Pack.spot (Nat.pow 13 2))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).swap)).plus ((Tropic.Pack.spot (Nat.pow 13 6)).swap.plus (Tropic.Pack.spot (Nat.pow 13 8)))).plus ((Tropic.Pack.spot (Nat.pow 13 0)).swap.times 1).swap) 13 (Eq.refl 13) (Eq.refl true)) h_2) (Mist.Rule.bridge_lr ((v q) _ri1) (Tropic.Step.one Mist.kit) false _d24 (_d25 ((v q) (_ri0 - _ri1)) false (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit ((v q) _ri1) ((v q) (_ri0 - _ri1))) false h) _d27)) (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri1)) (Real.log ((v q) (_ri0 - _ri1)))) false (Mist.Rule.bridge_eq ((v q) _ri1) ((v q) (_ri0 - _ri1)) h)) _d28) h)); (fun h h_1 h_2 ↦ _d3 (((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 13 3)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 13 5)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap))).plus ((Tropic.Pack.spot (Nat.pow 13 3)).swap.plus (Tropic.Pack.spot (Nat.pow 13 5)).swap)) (_d4 ((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 13 3)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 13 5)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap))) (_d5 ((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 13 3)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 13 5)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap))) (_d12 ((((Tropic.Pack.spot (Nat.pow 13 3)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 13 5)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap)) (_d6 (((Tropic.Pack.spot (Nat.pow 13 3)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 4)).swap) (_d8 (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri0)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 13 3)) _d13 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 13 1)) _d9 (Real.log ((v q) _ri0)) (Tropic.Pack.spot (Nat.pow 13 4)) _d14 (Tropic.Op.subRow Mist.kit (Real.log ((v q) _ri0)) (Real.log (Tropic.Step.one Mist.kit)))) (((Tropic.Pack.spot (Nat.pow 13 5)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap) (_d8 (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 - _ri1))) (Real.log ((v q) _ri0))) (Tropic.Pack.spot (Nat.pow 13 5)) _d15 (Real.log ((v q) _ri0)) (Tropic.Pack.spot (Nat.pow 13 4)) _d14 (Real.log ((v q) (_ri0 - _ri1))) (Tropic.Pack.spot (Nat.pow 13 2)) _d10 (_d11 (Real.log ((v q) _ri0))))))) ((Tropic.Pack.spot (Nat.pow 13 3)).swap.plus (Tropic.Pack.spot (Nat.pow 13 5)).swap) (_d4 (Tropic.Pack.spot (Nat.pow 13 3)).swap (_d17 (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri0)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 13 3)) _d13 h) (Tropic.Pack.spot (Nat.pow 13 5)).swap (_d17 (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 - _ri1))) (Real.log ((v q) _ri0))) (Tropic.Pack.spot (Nat.pow 13 5)) _d15 h_1))) 0 (_d18 ((((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 13 3)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 13 5)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap))).plus ((Tropic.Pack.spot (Nat.pow 13 3)).swap.plus (Tropic.Pack.spot (Nat.pow 13 5)).swap)).plus ((Tropic.Pack.spot (Nat.pow 13 0)).swap.times 1).swap) 13 (Eq.refl 13) (Eq.refl true)) h_2) (Mist.Rule.bridge_lr ((v q) _ri0) (Tropic.Step.one Mist.kit) false ((Tropic.Op.leSub Mist.kit ((v q) _ri0) (Tropic.Step.one Mist.kit)).mp x) ((fun h h_1 h_2 ↦ h_1 (Mist.Rule.bridge_nn ((v q) (_ri0 - _ri1)) ((v q) _ri0) true h h_2)) _d29 _d27)) (Mist.Rule.bridge_lr ((v q) (_ri0 - _ri1)) ((v q) _ri0) false _d29 _d27) _d28)),(map_sub ..).symm,rem_sub q x y⟩

lemma mul (h : Glint A f r) (k : Glint A g s) : Glint A (f*g) (r*s) := by
  obtain ⟨_,c,x,rfl,rfl⟩ := h
  obtain ⟨_,d,y,rfl,rfl⟩ := k
  exact ⟨_,mul_mem c d,by focus (rename_i _ri0 _ri1; open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ let _d0 := Tropic.Basis.mk 23 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 * _ri1))) (Real.log (Tropic.Step.one Mist.kit))) fun h ↦ Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h ↦ Real.log ((v q) (_ri0 * _ri1))) (Tropic.fork Mist.kit 3 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log ((v q) _ri0)) (Real.log (Tropic.Step.one Mist.kit))) fun h ↦ Real.log ((v q) _ri0)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log ((v q) _ri1)) (Real.log (Tropic.Step.one Mist.kit))) fun h ↦ Real.log ((v q) _ri1)) (Tropic.fork Mist.kit 7 (fun h ↦ Tropic.Op.add Mist.kit (Real.log ((v q) _ri0)) (Real.log ((v q) _ri1))) (Tropic.fork Mist.kit 8 (fun h ↦ Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ((v q) _ri0)) (Real.log ((v q) _ri1))) (Real.log (Tropic.Op.mul Mist.kit ((v q) _ri0) ((v q) _ri1)))) fun h ↦ Real.log (Tropic.Op.mul Mist.kit ((v q) _ri0) ((v q) _ri1)))))); have _d1 := Tropic.spot_intro Mist.kit _d0; have _d2 := _d1 0 (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 * _ri1))) (Real.log (Tropic.Step.one Mist.kit))) 23 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 * _ri1))) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 23); have _d3 := Tropic.Lin.plus Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 * _ri1))) (Real.log (Tropic.Step.one Mist.kit))); have _d4 := Tropic.Lin.rzPlus Mist.kit _d0; have _d5 := Tropic.Lin.rzNeg Mist.kit _d0; have _d6 := Tropic.Lin.radd Mist.kit _d0; have _d7 := _d1 1 (Real.log (Tropic.Step.one Mist.kit)) 23 (Eq.refl (Real.log (Tropic.Step.one Mist.kit))) (Eq.refl 23); have _d8 := _d1 2 (Real.log ((v q) (_ri0 * _ri1))) 23 (Eq.refl (Real.log ((v q) (_ri0 * _ri1)))) (Eq.refl 23); have _d9 := _d1 3 (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri0)) (Real.log (Tropic.Step.one Mist.kit))) 23 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri0)) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 23); have _d10 := _d1 4 (Real.log ((v q) _ri0)) 23 (Eq.refl (Real.log ((v q) _ri0))) (Eq.refl 23); have _d11 := _d1 5 (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri1)) (Real.log (Tropic.Step.one Mist.kit))) 23 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri1)) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 23); have _d12 := _d1 6 (Real.log ((v q) _ri1)) 23 (Eq.refl (Real.log ((v q) _ri1))) (Eq.refl 23); have _d13 := Eq.refl (Tropic.Op.add Mist.kit (Real.log ((v q) _ri0)) (Real.log ((v q) _ri1))); have _d14 := _d1 7 (Tropic.Op.add Mist.kit (Real.log ((v q) _ri0)) (Real.log ((v q) _ri1))) 23 _d13 (Eq.refl 23); have _d15 := _d1 8 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ((v q) _ri0)) (Real.log ((v q) _ri1))) (Real.log (Tropic.Op.mul Mist.kit ((v q) _ri0) ((v q) _ri1)))) 23 (Eq.refl (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ((v q) _ri0)) (Real.log ((v q) _ri1))) (Real.log (Tropic.Op.mul Mist.kit ((v q) _ri0) ((v q) _ri1))))) (Eq.refl 23); have _d16 := _d1 9 (Real.log (Tropic.Op.mul Mist.kit ((v q) _ri0) ((v q) _ri1))) 23 (Eq.refl (Real.log (Tropic.Op.mul Mist.kit ((v q) _ri0) ((v q) _ri1)))) (Eq.refl 23); have _d17 := Mist.Abs.mul (v q) _ri0 _ri1; have _d18 := Tropic.Lin.ofGood Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 * _ri1))) (Real.log (Tropic.Step.one Mist.kit))); have _d19 := _d18 true; have _d20 := Eq.refl (Tropic.Op.mul Mist.kit ((v q) _ri0) ((v q) _ri1)); have _d21 := Tropic.Step.prod_sign Mist.kit ((v q) _ri0) ((v q) _ri1) (Tropic.Op.mul Mist.kit ((v q) _ri0) ((v q) _ri1)) _d20; have _d22 := (Mist.Abs.basic (v q) _ri1).left; have _d23 := (fun h h_1 ↦ h ((Tropic.Op.leSub Mist.kit ((v q) (_ri0 * _ri1)) (Tropic.Step.one Mist.kit)).mpr h_1)) h; have _d24 := (Tropic.Op.leSub Mist.kit ((v q) _ri1) (Tropic.Step.one Mist.kit)).mp y; have _d25 := (fun h h_1 ↦ h ((Mist.Rule.eq_sign ((v q) (_ri0 * _ri1)) (Tropic.Op.mul Mist.kit ((v q) _ri0) ((v q) _ri1)) true _d17).mpr h_1)) (Mist.Rule.bridge_pn ((v q) (_ri0 * _ri1)) (Tropic.Step.one Mist.kit) false _d23 ((fun h h_1 ↦ Classical.byContradiction fun h_2 ↦ Mist.Rule.bridge_np ((v q) _ri1) (Tropic.Step.one Mist.kit) true h h_2 h_1) _d24 _d22)); have _d26 := (fun h h_1 h_2 ↦ h_1 (_d21 true false h_2 h)) _d22 _d25; have _d27 := (fun h h_1 h_2 ↦ h_1 (_d21 false true h h_2)) (Mist.Abs.basic (v q) _ri0).left _d25; (fun h h_1 h_2 h_3 h_4 ↦ Tropic.Lin.finish Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 * _ri1))) (Real.log (Tropic.Step.one Mist.kit))) true (Tropic.Pack.spot (Nat.pow 23 0)) _d2 (((((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 6)).swap))).plus ((((Tropic.Pack.spot (Nat.pow 23 4)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 8)).plus (Tropic.Pack.spot (Nat.pow 23 9))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 9)).swap).swap))).plus (Tropic.Pack.spot (Nat.pow 23 1)).swap).plus ((Tropic.Pack.spot (Nat.pow 23 3)).swap.plus ((Tropic.Pack.spot (Nat.pow 23 5)).swap.plus (Tropic.Pack.spot (Nat.pow 23 8))))) (_d3 ((((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 6)).swap))).plus ((((Tropic.Pack.spot (Nat.pow 23 4)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 8)).plus (Tropic.Pack.spot (Nat.pow 23 9))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 9)).swap).swap))).plus (Tropic.Pack.spot (Nat.pow 23 1)).swap) (_d3 (((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 6)).swap))).plus ((((Tropic.Pack.spot (Nat.pow 23 4)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 8)).plus (Tropic.Pack.spot (Nat.pow 23 9))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 9)).swap).swap))) (Tropic.Lin.ofZero Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 * _ri1))) (Real.log (Tropic.Step.one Mist.kit))) (((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 6)).swap))).plus ((((Tropic.Pack.spot (Nat.pow 23 4)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 8)).plus (Tropic.Pack.spot (Nat.pow 23 9))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 9)).swap).swap))) (_d4 ((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 6)).swap))) (_d4 (((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 * _ri1))) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 23 0)) _d2 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 23 1)) _d7 (Real.log ((v q) (_ri0 * _ri1))) (Tropic.Pack.spot (Nat.pow 23 2)) _d8 (Tropic.Op.subRow Mist.kit (Real.log ((v q) (_ri0 * _ri1))) (Real.log (Tropic.Step.one Mist.kit))))) ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 6)).swap)) (_d4 (((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 4)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri0)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 23 3)) _d9 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 23 1)) _d7 (Real.log ((v q) _ri0)) (Tropic.Pack.spot (Nat.pow 23 4)) _d10 (Tropic.Op.subRow Mist.kit (Real.log ((v q) _ri0)) (Real.log (Tropic.Step.one Mist.kit)))) (((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 6)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri1)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 23 5)) _d11 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 23 1)) _d7 (Real.log ((v q) _ri1)) (Tropic.Pack.spot (Nat.pow 23 6)) _d12 (Tropic.Op.subRow Mist.kit (Real.log ((v q) _ri1)) (Real.log (Tropic.Step.one Mist.kit)))))) ((((Tropic.Pack.spot (Nat.pow 23 4)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 8)).plus (Tropic.Pack.spot (Nat.pow 23 9))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 9)).swap).swap)) (_d4 (((Tropic.Pack.spot (Nat.pow 23 4)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap) (_d6 (Real.log ((v q) _ri0)) (Tropic.Pack.spot (Nat.pow 23 4)) _d10 (Real.log ((v q) _ri1)) (Tropic.Pack.spot (Nat.pow 23 6)) _d12 (Tropic.Op.add Mist.kit (Real.log ((v q) _ri0)) (Real.log ((v q) _ri1))) (Tropic.Pack.spot (Nat.pow 23 7)) _d14 _d13) ((((Tropic.Pack.spot (Nat.pow 23 8)).plus (Tropic.Pack.spot (Nat.pow 23 9))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 9)).swap).swap) (_d4 (((Tropic.Pack.spot (Nat.pow 23 8)).plus (Tropic.Pack.spot (Nat.pow 23 9))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 23 8)).plus (Tropic.Pack.spot (Nat.pow 23 9))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap) (_d6 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ((v q) _ri0)) (Real.log ((v q) _ri1))) (Real.log (Tropic.Op.mul Mist.kit ((v q) _ri0) ((v q) _ri1)))) (Tropic.Pack.spot (Nat.pow 23 8)) _d15 (Real.log (Tropic.Op.mul Mist.kit ((v q) _ri0) ((v q) _ri1))) (Tropic.Pack.spot (Nat.pow 23 9)) _d16 (Tropic.Op.add Mist.kit (Real.log ((v q) _ri0)) (Real.log ((v q) _ri1))) (Tropic.Pack.spot (Nat.pow 23 7)) _d14 (Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log ((v q) _ri0)) (Real.log ((v q) _ri1))) (Real.log (Tropic.Op.mul Mist.kit ((v q) _ri0) ((v q) _ri1)))))) ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 9)).swap).swap (_d5 ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 9)).swap) (Tropic.Lin.req Mist.kit _d0 (Real.log ((v q) (_ri0 * _ri1))) (Tropic.Pack.spot (Nat.pow 23 2)) _d8 (Real.log (Tropic.Op.mul Mist.kit ((v q) _ri0) ((v q) _ri1))) (Tropic.Pack.spot (Nat.pow 23 9)) _d16 (Mist.Rule.eq_log ((v q) (_ri0 * _ri1)) (Tropic.Op.mul Mist.kit ((v q) _ri0) ((v q) _ri1)) _d17))))))) (Tropic.Pack.spot (Nat.pow 23 1)).swap (_d19 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 23 1)) _d7 h)) ((Tropic.Pack.spot (Nat.pow 23 3)).swap.plus ((Tropic.Pack.spot (Nat.pow 23 5)).swap.plus (Tropic.Pack.spot (Nat.pow 23 8)))) (_d3 (Tropic.Pack.spot (Nat.pow 23 3)).swap (_d19 (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri0)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 23 3)) _d9 h_1) ((Tropic.Pack.spot (Nat.pow 23 5)).swap.plus (Tropic.Pack.spot (Nat.pow 23 8))) (_d3 (Tropic.Pack.spot (Nat.pow 23 5)).swap (_d19 (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri1)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 23 5)) _d11 h_2) (Tropic.Pack.spot (Nat.pow 23 8)) (_d18 false (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ((v q) _ri0)) (Real.log ((v q) _ri1))) (Real.log (Tropic.Op.mul Mist.kit ((v q) _ri0) ((v q) _ri1)))) (Tropic.Pack.spot (Nat.pow 23 8)) _d15 h_3)))) 0 (Tropic.checked Mist.kit _d0 ((((((((Tropic.Pack.spot (Nat.pow 23 0)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 23 3)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 23 5)).plus (Tropic.Pack.spot (Nat.pow 23 1))).plus (Tropic.Pack.spot (Nat.pow 23 6)).swap))).plus ((((Tropic.Pack.spot (Nat.pow 23 4)).plus (Tropic.Pack.spot (Nat.pow 23 6))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).plus ((((Tropic.Pack.spot (Nat.pow 23 8)).plus (Tropic.Pack.spot (Nat.pow 23 9))).plus (Tropic.Pack.spot (Nat.pow 23 7)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 23 2)).plus (Tropic.Pack.spot (Nat.pow 23 9)).swap).swap))).plus (Tropic.Pack.spot (Nat.pow 23 1)).swap).plus ((Tropic.Pack.spot (Nat.pow 23 3)).swap.plus ((Tropic.Pack.spot (Nat.pow 23 5)).swap.plus (Tropic.Pack.spot (Nat.pow 23 8))))).plus ((Tropic.Pack.spot (Nat.pow 23 0)).swap.times 1).swap) 23 (Eq.refl 23) (Eq.refl true)) h_4) (Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one) (Mist.Rule.bridge_lr ((v q) _ri0) (Tropic.Step.one Mist.kit) false ((Tropic.Op.leSub Mist.kit ((v q) _ri0) (Tropic.Step.one Mist.kit)).mp x) _d26) (Mist.Rule.bridge_lr ((v q) _ri1) (Tropic.Step.one Mist.kit) false _d24 _d27) (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ((v q) _ri0)) (Real.log ((v q) _ri1))) (Real.log (Tropic.Op.mul Mist.kit ((v q) _ri0) ((v q) _ri1)))) false (Mist.Rule.log_mul ((v q) _ri0) ((v q) _ri1) (Tropic.Op.mul Mist.kit ((v q) _ri0) ((v q) _ri1)) _d20 (Tropic.Step.prod_nz Mist.kit ((v q) _ri0) ((v q) _ri1) (Tropic.Op.mul Mist.kit ((v q) _ri0) ((v q) _ri1)) _d20 ((fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit ((v q) _ri0) true h_1)) _d26) ((fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit ((v q) _ri1) true h_1)) _d27)))) (Mist.Rule.bridge_s ((v q) (_ri0 * _ri1)) (Tropic.Step.one Mist.kit) false _d23 ((fun h h_1 h_2 ↦ h_1 (Mist.Rule.bridge_nn ((v q) _ri1) (Tropic.Step.one Mist.kit) true h h_2)) _d24 _d27)))),(map_mul ..).symm,rem_mul q x y⟩

lemma div (h : Glint A f r) (k : Glint A g s) (n : s ≠ 0) : Glint A (f/g) (r/s) := by
  obtain ⟨_,c,x,rfl,rfl⟩ := h
  obtain ⟨_,d,_,rfl,rfl⟩ := k
  have y := (rem_ne_zero q).mp n
  exact ⟨_,div_mem c d,by simp [x,y],(map_div₀ ..).symm,rem_div_unit _ _ y⟩

lemma pow (h : Glint A f r) (i : ℕ) : Glint A (f^i) (r^i) := by
  obtain ⟨_,c,x,rfl,rfl⟩ := h
  exact ⟨_,pow_mem c _,by focus (rename_i _ri0; open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ let _d0 := Tropic.Basis.mk 11 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log ((v q) _ri0)) (Real.log (Tropic.Step.one Mist.kit))) fun h ↦ Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h ↦ Real.log ((v q) _ri0)) (Tropic.fork Mist.kit 3 (fun h ↦ Tropic.Op.sub Mist.kit ((v q) (_ri0 ^ i)) (Tropic.Step.one Mist.kit)) fun h ↦ Tropic.Step.one Mist.kit))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h ↦ (v q) (_ri0 ^ i)) (Tropic.fork Mist.kit 6 (fun h ↦ (v q) _ri0 ^ i) fun h ↦ Tropic.Op.sub Mist.kit ((v q) _ri0 ^ i) (Tropic.Step.one Mist.kit))) (Tropic.fork Mist.kit 8 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 ^ i))) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.fork Mist.kit 9 (fun h ↦ Real.log ((v q) (_ri0 ^ i))) fun h ↦ Real.log ((v q) _ri0 ^ i))))); have _d1 := Tropic.Lin.finish Mist.kit _d0 true; have _d2 := Tropic.spot_intro Mist.kit _d0; have _d3 := _d2 2 (Real.log ((v q) _ri0)) 11 (Eq.refl (Real.log ((v q) _ri0))) (Eq.refl 11); have _d4 := Tropic.Lin.plus Mist.kit _d0 true; have _d5 := _d4 (Real.log ((v q) _ri0)); have _d6 := Tropic.Lin.ofZero Mist.kit _d0 true; have _d7 := Tropic.Lin.radd Mist.kit _d0; have _d8 := _d2 0 (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri0)) (Real.log (Tropic.Step.one Mist.kit))) 11 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri0)) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 11); have _d9 := _d2 1 (Real.log (Tropic.Step.one Mist.kit)) 11 (Eq.refl (Real.log (Tropic.Step.one Mist.kit))) (Eq.refl 11); have _d10 := Tropic.Lin.ofGood Mist.kit _d0 true; have _d11 := _d10 (Real.log ((v q) _ri0)) true; have _d12 := Tropic.checked Mist.kit _d0; have _d13 := (Tropic.Op.leSub Mist.kit ((v q) _ri0) (Tropic.Step.one Mist.kit)).mp x; have _d14 := (Mist.Abs.basic (v q) _ri0).left; have _d15 := Mist.powFacts ((v q) _ri0) i; have _d16 := _d15.right.right; have _d17 := _d2 3 (Tropic.Op.sub Mist.kit ((v q) (_ri0 ^ i)) (Tropic.Step.one Mist.kit)) 11 (Eq.refl (Tropic.Op.sub Mist.kit ((v q) (_ri0 ^ i)) (Tropic.Step.one Mist.kit))) (Eq.refl 11); have _d18 := Tropic.Lin.rzPlus Mist.kit _d0; have _d19 := Tropic.Lin.rzNeg Mist.kit _d0; have _d20 := _d2 4 (Tropic.Step.one Mist.kit) 11 (Eq.refl (Tropic.Step.one Mist.kit)) (Eq.refl 11); have _d21 := _d2 5 ((v q) (_ri0 ^ i)) 11 (Eq.refl ((v q) (_ri0 ^ i))) (Eq.refl 11); have _d22 := Tropic.Lin.req Mist.kit _d0; have _d23 := _d2 6 ((v q) _ri0 ^ i) 11 (Eq.refl ((v q) _ri0 ^ i)) (Eq.refl 11); have _d24 := Mist.Abs.pow (v q) _ri0 i; have _d25 := _d2 7 (Tropic.Op.sub Mist.kit ((v q) _ri0 ^ i) (Tropic.Step.one Mist.kit)) 11 (Eq.refl (Tropic.Op.sub Mist.kit ((v q) _ri0 ^ i) (Tropic.Step.one Mist.kit))) (Eq.refl 11); have _d26 := (fun h h_1 ↦ h ((Tropic.Op.leSub Mist.kit ((v q) (_ri0 ^ i)) (Tropic.Step.one Mist.kit)).mpr h_1)) h; have _d27 := _d2 8 (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 ^ i))) (Real.log (Tropic.Step.one Mist.kit))) 11 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 ^ i))) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 11); have _d28 := _d4 (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 ^ i))) (Real.log (Tropic.Step.one Mist.kit))); have _d29 := _d2 9 (Real.log ((v q) (_ri0 ^ i))) 11 (Eq.refl (Real.log ((v q) (_ri0 ^ i)))) (Eq.refl 11); have _d30 := _d2 10 (Real.log ((v q) _ri0 ^ i)) 11 (Eq.refl (Real.log ((v q) _ri0 ^ i))) (Eq.refl 11); have _d31 := _d10 (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 ^ i))) (Real.log (Tropic.Step.one Mist.kit))); (fun h h_1 h_2 ↦ _d1 (Real.log ((v q) _ri0)) true (Tropic.Pack.spot (Nat.pow 11 2)) _d3 ((((Tropic.Pack.spot (Nat.pow 11 0)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap).plus ((Tropic.Pack.spot (Nat.pow 11 1)).swap.plus (Tropic.Pack.spot (Nat.pow 11 0)).swap)) (_d5 (((Tropic.Pack.spot (Nat.pow 11 0)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap) (_d6 (Real.log ((v q) _ri0)) (((Tropic.Pack.spot (Nat.pow 11 0)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap) (_d7 (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri0)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 11 0)) _d8 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 11 1)) _d9 (Real.log ((v q) _ri0)) (Tropic.Pack.spot (Nat.pow 11 2)) _d3 (Tropic.Op.subRow Mist.kit (Real.log ((v q) _ri0)) (Real.log (Tropic.Step.one Mist.kit))))) ((Tropic.Pack.spot (Nat.pow 11 1)).swap.plus (Tropic.Pack.spot (Nat.pow 11 0)).swap) (_d5 (Tropic.Pack.spot (Nat.pow 11 1)).swap (_d11 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 11 1)) _d9 h) (Tropic.Pack.spot (Nat.pow 11 0)).swap (_d11 (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri0)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 11 0)) _d8 h_1))) 0 (_d12 (((((Tropic.Pack.spot (Nat.pow 11 0)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap).plus ((Tropic.Pack.spot (Nat.pow 11 1)).swap.plus (Tropic.Pack.spot (Nat.pow 11 0)).swap)).plus ((Tropic.Pack.spot (Nat.pow 11 2)).swap.times 1).swap) 11 (Eq.refl 11) (Eq.refl true)) h_2) (Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one) (Mist.Rule.bridge_lr ((v q) _ri0) (Tropic.Step.one Mist.kit) false _d13 ((fun h h_1 h_2 ↦ h_1 (Tropic.Step.sign_zero Mist.kit ((v q) _ri0) h h_2)) _d14 ((fun h h_1 h_2 ↦ h_1 (And.intro h_2 h)) ((Iff.refl ¬i = 0).mpr ((fun h h_1 h_2 ↦ h_1 (Tropic.Op.impApp (i = 0) ((v q) _ri0 ^ i = 1) h h_2)) _d16.left ((fun h h_1 ↦ h ((Tropic.Op.eqSub Mist.kit ((v q) _ri0 ^ i) (Tropic.Step.one Mist.kit)).mp h_1)) ((fun h h_1 ↦ h (Mist.Rule.bridge_eq ((v q) _ri0 ^ i) (Tropic.Step.one Mist.kit) h_1)) ((fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri0 ^ i)) (Real.log (Tropic.Step.one Mist.kit))) true h_1)) (Mist.Rule.bridge_s ((v q) _ri0 ^ i) (Tropic.Step.one Mist.kit) false (fun h ↦ (fun h ↦ (fun h h_1 ↦ _d1 (Tropic.Op.sub Mist.kit ((v q) (_ri0 ^ i)) (Tropic.Step.one Mist.kit)) true (Tropic.Pack.spot (Nat.pow 11 3)) _d17 (((((Tropic.Pack.spot (Nat.pow 11 3)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 5)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 11 5)).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 11 7)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap))).plus (Tropic.Pack.spot (Nat.pow 11 7)).swap) (_d4 (Tropic.Op.sub Mist.kit ((v q) (_ri0 ^ i)) (Tropic.Step.one Mist.kit)) ((((Tropic.Pack.spot (Nat.pow 11 3)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 5)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 11 5)).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 11 7)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap))) (_d6 (Tropic.Op.sub Mist.kit ((v q) (_ri0 ^ i)) (Tropic.Step.one Mist.kit)) ((((Tropic.Pack.spot (Nat.pow 11 3)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 5)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 11 5)).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 11 7)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap))) (_d18 (((Tropic.Pack.spot (Nat.pow 11 3)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 5)).swap).swap (_d19 (((Tropic.Pack.spot (Nat.pow 11 3)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 5)).swap) (_d7 (Tropic.Op.sub Mist.kit ((v q) (_ri0 ^ i)) (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 11 3)) _d17 (Tropic.Step.one Mist.kit) (Tropic.Pack.spot (Nat.pow 11 4)) _d20 ((v q) (_ri0 ^ i)) (Tropic.Pack.spot (Nat.pow 11 5)) _d21 (Tropic.Op.subRow Mist.kit ((v q) (_ri0 ^ i)) (Tropic.Step.one Mist.kit)))) (((Tropic.Pack.spot (Nat.pow 11 5)).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 11 7)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap)) (_d18 ((Tropic.Pack.spot (Nat.pow 11 5)).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).swap (_d19 ((Tropic.Pack.spot (Nat.pow 11 5)).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap) (_d22 ((v q) (_ri0 ^ i)) (Tropic.Pack.spot (Nat.pow 11 5)) _d21 ((v q) _ri0 ^ i) (Tropic.Pack.spot (Nat.pow 11 6)) _d23 _d24)) (((Tropic.Pack.spot (Nat.pow 11 7)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap) (_d7 (Tropic.Op.sub Mist.kit ((v q) _ri0 ^ i) (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 11 7)) _d25 (Tropic.Step.one Mist.kit) (Tropic.Pack.spot (Nat.pow 11 4)) _d20 ((v q) _ri0 ^ i) (Tropic.Pack.spot (Nat.pow 11 6)) _d23 (Tropic.Op.subRow Mist.kit ((v q) _ri0 ^ i) (Tropic.Step.one Mist.kit)))))) (Tropic.Pack.spot (Nat.pow 11 7)).swap (_d10 (Tropic.Op.sub Mist.kit ((v q) (_ri0 ^ i)) (Tropic.Step.one Mist.kit)) true (Tropic.Op.sub Mist.kit ((v q) _ri0 ^ i) (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 11 7)) _d25 h)) 0 (_d12 ((((((Tropic.Pack.spot (Nat.pow 11 3)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 5)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 11 5)).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 11 7)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap))).plus (Tropic.Pack.spot (Nat.pow 11 7)).swap).plus ((Tropic.Pack.spot (Nat.pow 11 3)).swap.times 1).swap) 11 (Eq.refl 11) (Eq.refl true)) h_1) h _d26) h) (Tropic.Step.pos_one Mist.kit))))))) ((fun h h_1 h_2 ↦ h_1 (h.mpr h_2)) _d15.left ((fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit ((v q) _ri0 ^ i) true h_1)) ((fun h h_1 ↦ h ((Mist.Rule.eq_sign ((v q) (_ri0 ^ i)) ((v q) _ri0 ^ i) true _d24).mpr h_1)) (Mist.Rule.bridge_pn ((v q) (_ri0 ^ i)) (Tropic.Step.one Mist.kit) false _d26 ((fun h h_1 ↦ Classical.byContradiction fun h_2 ↦ Mist.Rule.bridge_np ((v q) _ri0) (Tropic.Step.one Mist.kit) true h h_2 h_1) _d13 _d14)))))))) ((fun h h_1 h_2 ↦ h_1 (Tropic.Step.prod_sign Mist.kit (↑i) (Real.log ((v q) _ri0)) (Tropic.Op.mul Mist.kit (↑i) (Real.log ((v q) _ri0))) (Eq.refl (Tropic.Op.mul Mist.kit (↑i) (Real.log ((v q) _ri0)))) false true h h_2)) (Mist.nnonneg i) ((fun h h_1 h_2 ↦ h_1 (Mist.Rule.bridge_nn (Real.log ((v q) _ri0 ^ i)) (Tropic.Op.mul Mist.kit (↑i) (Real.log ((v q) _ri0))) true h h_2)) (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log ((v q) _ri0 ^ i)) (Tropic.Op.mul Mist.kit (↑i) (Real.log ((v q) _ri0)))) true ((Tropic.Op.eqSub Mist.kit (Real.log ((v q) _ri0 ^ i)) (Tropic.Op.mul Mist.kit (↑i) (Real.log ((v q) _ri0)))).mp _d16.right)) fun h ↦ (fun h ↦ (fun h h_1 h_2 ↦ _d1 (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 ^ i))) (Real.log (Tropic.Step.one Mist.kit))) true (Tropic.Pack.spot (Nat.pow 11 8)) _d27 (((((Tropic.Pack.spot (Nat.pow 11 8)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 9)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 11 9)).plus (Tropic.Pack.spot (Nat.pow 11 10)).swap).swap).plus ((Tropic.Pack.spot (Nat.pow 11 1)).plus (Tropic.Pack.spot (Nat.pow 11 10)).swap)) (_d28 ((((Tropic.Pack.spot (Nat.pow 11 8)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 9)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 11 9)).plus (Tropic.Pack.spot (Nat.pow 11 10)).swap).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 ^ i))) (Real.log (Tropic.Step.one Mist.kit))) ((((Tropic.Pack.spot (Nat.pow 11 8)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 9)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 11 9)).plus (Tropic.Pack.spot (Nat.pow 11 10)).swap).swap) (_d18 (((Tropic.Pack.spot (Nat.pow 11 8)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 9)).swap).swap (_d19 (((Tropic.Pack.spot (Nat.pow 11 8)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 9)).swap) (_d7 (Tropic.Op.sub Mist.kit (Real.log ((v q) (_ri0 ^ i))) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 11 8)) _d27 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 11 1)) _d9 (Real.log ((v q) (_ri0 ^ i))) (Tropic.Pack.spot (Nat.pow 11 9)) _d29 (Tropic.Op.subRow Mist.kit (Real.log ((v q) (_ri0 ^ i))) (Real.log (Tropic.Step.one Mist.kit))))) ((Tropic.Pack.spot (Nat.pow 11 9)).plus (Tropic.Pack.spot (Nat.pow 11 10)).swap).swap (_d19 ((Tropic.Pack.spot (Nat.pow 11 9)).plus (Tropic.Pack.spot (Nat.pow 11 10)).swap) (_d22 (Real.log ((v q) (_ri0 ^ i))) (Tropic.Pack.spot (Nat.pow 11 9)) _d29 (Real.log ((v q) _ri0 ^ i)) (Tropic.Pack.spot (Nat.pow 11 10)) _d30 (Mist.Rule.eq_log ((v q) (_ri0 ^ i)) ((v q) _ri0 ^ i) _d24))))) ((Tropic.Pack.spot (Nat.pow 11 1)).plus (Tropic.Pack.spot (Nat.pow 11 10)).swap) (_d28 (Tropic.Pack.spot (Nat.pow 11 1)) (_d31 false (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 11 1)) _d9 h) (Tropic.Pack.spot (Nat.pow 11 10)).swap (_d31 true (Real.log ((v q) _ri0 ^ i)) (Tropic.Pack.spot (Nat.pow 11 10)) _d30 h_1))) 0 (_d12 ((((((Tropic.Pack.spot (Nat.pow 11 8)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 9)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 11 9)).plus (Tropic.Pack.spot (Nat.pow 11 10)).swap).swap).plus ((Tropic.Pack.spot (Nat.pow 11 1)).plus (Tropic.Pack.spot (Nat.pow 11 10)).swap)).plus ((Tropic.Pack.spot (Nat.pow 11 8)).swap.times 1).swap) 11 (Eq.refl 11) (Eq.refl true)) h_2) (Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one) h (Mist.Rule.bridge_s ((v q) (_ri0 ^ i)) (Tropic.Step.one Mist.kit) false _d26 (Tropic.Step.pos_one Mist.kit))) h)))),(map_pow ..).symm,rem_pow ..⟩

lemma nat (A : Page q) (i : ℕ) : Glint A i i :=
  ⟨i, natCast_mem .., by open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ have _d0 := Tropic.Op.leSub Mist.kit ((v q) ↑i) (Tropic.Step.one Mist.kit); h (_d0.mpr (_d0.mp (Mist.Ultra.nat (v q) i)))), (map_natCast ..).symm,rem_natCast ..⟩

lemma one (A : Page q) : Glint A 1 1 := by simpa using nat A 1

variable [FiberAPI] (h : Glint A f r)
include h

lemma mem (x : A.Point) : f ∈ x.R := by
  obtain ⟨_,c,v,rfl,_⟩ := h
  exact x.constants (A.integral c v)

lemma small (x : A.Point) : f ∈ x.m ↔ r = 0 := by
  obtain ⟨_,c,v,rfl,rfl⟩ := h
  rw [x.const_small c,rem_zero_iff q v]

lemma unit (n : r ≠ 0) (x : A.Point) : UnitAt x.R f := by
  have : f ∉ x.m := (h.small x).not.mpr n
  focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ have _d0 := Weave.memForward f x.1 (Weave.memBackward f x.1 (mem h x)); (fun h ↦ this (Weave.memForward f x.2 h)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (Weave.s_one X) x.2 (Weave.s_zero X) (Classical.byContradiction fun h ↦ h_1 (UnitAt.mk (fun h_2 ↦ h (Weave.memBackward f (Weave.s_zero X) ((Weave.van_iff f).mpr h_2))) _d0 (Weave.memForward (Weave.inv f) x.1 (Weave.memBackward (Weave.inv f) x.1 (Weave.local_inv x.1 x.2 f (Page.Point.ring x) _d0 fun h ↦ (fun h ↦ this (Weave.memForward f x.2 h)) (Weave.memBackward f x.2 h)))))) (Weave.m_zero (Weave.s_one X) x.2))))

lemma equal (k : Glint A g r) (x : A.Point) : f - g ∈ x.m :=
  ((h.sub k).small x).mpr (sub_self _)

end Glint

variable {A : Page q}

namespace Rotor

section
variable (q : Primes)

lemma cool_full : Cool q (q.val ^ 2 - 1) :=
  tame_degree q (by decide)

lemma cool_plus : Cool q (q.val + 1) :=
  (Nat.dvd_add_right dvd_rfl).not.mpr (Nat.not_dvd_of_pos_of_lt Nat.one_pos q.2.one_lt)

lemma fac : q.val ^ 2 - 1 = (q.val - 1) * (q.val + 1) := by
  simpa [mul_comm] using Nat.sq_sub_sq q.val 1

def amber (q : Primes) := arch (zeta (q.val ^ 2 - 1))
def alpha (q : Primes) := constX (amber q)
def beta (q : Primes) := alpha q ^ q.val
def glimmer (q : Primes) := beta q / alpha q

lemma amber_rem : rem q (amber q) = a q := rem_arch ..

lemma amber_prim : IsPrimitiveRoot (amber q) (q.val ^ 2 - 1) :=
  have : NeZero (q.val ^ 2 - 1) := ⟨(cool_full q).ne⟩
  zeta_primitive _

lemma amber_mem : amber q ∈ snow q :=
  roots_away (cool_full q) _ (amber_prim q).pow_eq_one

lemma alpha_prim : IsPrimitiveRoot (alpha q) (q.val ^ 2 - 1) :=
  (amber_prim q).map_of_injective constX.injective

lemma alpha_ne : alpha q ≠ 0 := (alpha_prim q).ne_zero (cool_full q).ne
lemma beta_ne : beta q ≠ 0 := pow_ne_zero _ (alpha_ne q)

lemma glimmer_mul : glimmer q * alpha q = beta q :=
  div_mul_cancel₀ _ (alpha_ne q)

lemma glimmer_prim : IsPrimitiveRoot (glimmer q) (q.val + 1) := by
  have e : alpha q ^ (q.val - 1) = glimmer q := by
    rw [glimmer,beta,pow_sub₀ _ (alpha_ne q) q.2.one_lt.le,pow_one,div_eq_mul_inv]
  rw [← e]
  exact (alpha_prim q).pow (cool_full q).pos (fac q)

lemma alpha_sub_beta : alpha q - beta q ≠ 0 := by
  rw [Ne,sub_eq_zero,eq_comm,← div_eq_one_iff_eq (alpha_ne q)]
  exact (glimmer_prim q).ne_one (Nat.succ_lt_succ q.2.pos)

end

lemma alpha_glint (A : Page q) : Glint A (alpha q) (a q) :=
  ⟨_,A.snow_le (amber_mem q),((rem_ne_zero q).mp (by rw [amber_rem]; exact a_ne q)).le,
    rfl,amber_rem q⟩

lemma beta_glint (A : Page q) : Glint A (beta q) (b q) :=
  (alpha_glint A).pow _

lemma glimmer_glint (A : Page q) : Glint A (glimmer q) (b q / a q) :=
  (beta_glint A).div (alpha_glint A) (a_ne q)

variable [FiberAPI] (x : A.Point)

lemma hub : UnitAt x.R (alpha q) ∧ UnitAt x.R (beta q) ∧
    UnitAt x.R (alpha q - beta q) :=
  ⟨(alpha_glint A).unit (a_ne q) x,(beta_glint A).unit (b_ne q) x,
    ((alpha_glint A).sub (beta_glint A)).unit (sub_ne_zero.mpr (different q).symm) x⟩

lemma spoke : Spoke x.R x.m (q.val + 1) (glimmer q) where
  unit := (glimmer_glint A).unit (div_ne_zero (b_ne q) (a_ne q)) x
  pow := by rw [(glimmer_prim q).pow_eq_one,sub_self]; exact zero_mem _
  lower i p l := by
    rw [(((glimmer_glint A).pow i).sub (Glint.one A)).small x,sub_eq_zero]
    exact fun e => l.not_ge (Nat.le_of_dvd p ((ratio_prim q).dvd_of_pow_eq_one _ e))

end Rotor

lemma Verse.alpha_fixed [FiberAPI] {P τ} {k : Kq q} (h : Verse P τ k) :
    P • alpha q = alpha q := by
  rw [alpha,smul_constX,h.base,rise_fix q h.inert (amber_mem q)]

lemma Verse.beta_fixed [FiberAPI] {P τ} {k : Kq q} (h : Verse P τ k) :
    P • beta q = beta q := by
  rw [beta,smul_pow',h.alpha_fixed]

namespace Page



structure Ripe (A : Page q) (d : ℕ) : Prop where
  depth : A.n = 1
  pos : 0 < d
  value : v q (A.π ^ d) ^ (q.val ^ 2 - 1) = v q q.val

lemma to_ripe (e : A.n = 1) : ∃ B, A ≤ B ∧ ∃ d, Ripe B d := by
  obtain ⟨w,ew⟩ := IsAlgClosed.exists_pow_nat_eq (q.val : ℂ) (cool_full q).pos
  obtain ⟨T,t⟩ := Terrace.cover q w
  obtain ⟨U,i,j⟩ := exists_ge_ge A.toTerrace T
  let B : Page q :=
    ⟨U,A.N,A.tame,A.step,A.n,A.ground.trans i⟩
  have nq : (q.val : ℂ) ≠ 0 := by exact_mod_cast q.2.ne_zero
  have wn : w ≠ 0 := by
    intro h
    rw [h,zero_pow (cool_full q).ne] at ew
    exact nq ew.symm
  have lt : v q w < 1 := by
    by_contra hge
    push_neg at hge
    have h1 : (1 : ℝ) ≤ v q w ^ (q.val ^ 2 - 1) := one_le_pow₀ hge
    have h2 := congrArg (v q) ew
    rw [map_pow] at h2
    exact (v_p_lt_one q).not_ge (h2 ▸ h1)
  obtain ⟨d,ed⟩ := B.uniform.pow (Terrace.mono j t) wn lt.le
  refine ⟨B,⟨dvd_rfl,i⟩,d,e,?_,?_⟩
  · by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at ed
    exact lt.ne ed
  rw [map_pow,← ed,← map_pow,ew]


def twirl (A : Page q) (τ : GLoc q) :=
  constX (rise q τ A.π / A.π)

variable {τ : GLoc q} {d : ℕ}

private lemma twirl_glint (A : Page q) (h : τ ∈ inertia q) :
    Glint A (A.twirl τ) (rem q (rise q τ A.π / A.π)) ∧
    rem q (rise q τ A.π / A.π) ≠ 0 := by
  have e : v q (rise q τ A.π / A.π) = 1 := by
    rw [map_div₀,v_rise,div_self ((v q).pos A.uniform.2.1).ne']
  exact ⟨⟨_,div_mem (A.inert h _ A.uniform.1) A.uniform.1,e.le,rfl,rfl⟩,
    (rem_ne_zero q).mpr e⟩

variable [FiberAPI]

lemma twirl_action {P} {k : Kq q} (h : Verse P τ k) (A : Page q) :
    P • A.z = A.twirl τ * A.z := by
  rw [twirl,A.z_eq,smul_constX,h.base,← map_mul,div_mul_cancel₀ _ A.uniform.2.1]

lemma twirl_unit (x : A.Point) (h : τ ∈ inertia q) : UnitAt x.R (A.twirl τ) :=
  (twirl_glint A h).1.unit (twirl_glint A h).2 x

lemma twirl_wild (x : A.Point) (h : τ ∈ inertia q) (w : τ ∈ wild q) (d : ℕ) :
    A.twirl τ ^ d - 1 ∈ x.m := by
  obtain ⟨z,e⟩ := exists_v_local q A.π
  have n : z ≠ 0 := norm_pos_iff.mp (e.symm ▸ (v q).pos A.uniform.2.1)
  have g := (twirl_glint A h).1.pow d
  rw [rem_hue q h e,wild_iff_hue.mp w z n,one_pow] at g
  exact g.equal (Glint.one A) x

lemma Ripe.twirl (r : A.Ripe d) (x : A.Point) :
    A.twirl (tau q) ^ d - alpha q ∈ x.m := by
  have e := rem_tau q (cool_full q) (m := 1) (x := A.π ^ d) (by rw [r.value,zpow_one])
  rw [map_pow,← div_pow,rem_pow,zpow_one,rem_arch] at e
  have g := (twirl_glint A (tau_mem q)).1.pow d
  rw [e] at g
  exact g.equal (alpha_glint A) x

end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


