import Conjectures.Bsd.LfunctionRational.Part01
import Conjectures.Bsd.LfunctionRational.Part03
import Conjectures.Bsd.LfunctionRational.Part11
import Conjectures.Bsd.LfunctionRational.Part12
import Conjectures.Bsd.LfunctionRational.Part19
import Conjectures.Bsd.LfunctionRational.Part20
import Conjectures.Bsd.LfunctionRational.Part57
import Conjectures.Bsd.LfunctionRational.Part58
import Conjectures.Bsd.LfunctionRational.Part59
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.Padics.RingHoms

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.EC.Start -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC
open Curve Polynomial

namespace Curve

variable {a b : ℤ} {F G : Type*} [Field F] [AddCommGroup G] (E : Curve a b F G)
  {L U V D : F[X]}

lemma rank_one (mon : L.Monic) (e : L*D = U*V) :
    ∃ A B Y T : F[X], A.Monic ∧ Y.Monic ∧ L=A*Y ∧ U=A*T ∧ V=B*Y ∧ D=B*T := by
  classical
  obtain ⟨x,y,h,g,k⟩ := DecompositionMonoid.primal L (show L ∣ U*V from ⟨_,e.symm⟩)
  have kk : x*y ≠ 0 := k ▸ mon.ne_zero
  obtain ⟨T,t⟩ := normalize_dvd_iff.mpr h
  obtain ⟨B,s⟩ := normalize_dvd_iff.mpr g
  have l : L = normalize x * normalize y := by
    rw [←normalize_mul,←k,mon.normalize_eq_self]
  refine ⟨_,B,_,T,monic_normalize (left_ne_zero_of_mul kk),
    monic_normalize (right_ne_zero_of_mul kk),l,t,s.trans (mul_comm ..),?_⟩
  apply mul_left_cancel₀ mon.ne_zero
  rw [e,l,s,t]; ring

lemma rank_tensor [IsAlgClosed F] {f g : G → G} {d}
    (l : Head L d 1) (u : Head U d 0) (v : Head V d 0)
    (ev : ∀ P, P ≠ 0 → E.Tensor (f P) (g P) (L.eval (E.x P)) (U.eval (E.x P))
      (V.eval (E.x P)) (D.eval (E.x P))) :
    ∃ i j A B Y T, E.Represents f A B i ∧ E.Represents g Y T j ∧
      i+j = d ∧ B*T = D := by
  have det : L*D = U*V := E.poly_ext fun P p => by simpa using (ev P p).det
  obtain ⟨A,B,Y,T,ma,my,rfl,rfl,rfl,rfl⟩ := rank_one l.monic det
  simp only [eval_mul] at ev
  have ha := Head.of_monic ma
  have hy := Head.of_monic my
  have dd := l.natDegree one_ne_zero
  rw [natDegree_mul ma.ne_zero my.ne_zero] at dd
  subst d
  rw [mul_comm,add_comm] at u
  exact ⟨_,_,_,_,_,_,⟨ha,v.cancel hy,fun p => (ev _ p).left⟩,
    ⟨hy,u.cancel ha,fun p => (ev _ p).right⟩,rfl,rfl⟩

end Curve

namespace Model.Good

variable {E : Model} {p : Nat.Primes} (h : E.Good p)

lemma frob_represents : h.fiber.Represents h.frob (X^p.val) 1 p.val where
  num := by simpa using (Head.var (F := RF p)).pow p.val
  den := .of_lt (by simpa using p.prop.pos)
  eval {P} hp := by
    simpa [h.frob_x] using Lift.aff h.fiber ((h.frob_zero P).not.mpr hp)

lemma frob_degree : h.fiber.HasDegree h.frob p.val :=
  ⟨map_zero _,_,_,_,rfl,h.frob_represents⟩

lemma ordinate : ∃ W : (RF p)[X], Head W (2*(1+p.val)) 0 ∧ ∀ P, P ≠ 0 →
    W.eval (h.fiber.x P) = 2*h.fiber.y P * h.fiber.y (h.frob P) := by
  obtain ⟨k,hk⟩ := p.prop.odd_of_ne_two (by have := h.1; omega)
  let A : (RF p)[X] := X^3 + C (E.a : RF p)*X + C (E.b : RF p)
  have ad : A.natDegree ≤ 3 := by unfold A; compute_degree!
  have small : (A^(k+1)).natDegree < 2*(1+p.val) :=
    lt_of_le_of_lt (natDegree_pow_le.trans (Nat.mul_le_mul_left _ ad)) (by omega)
  refine ⟨C 2 * A^(k+1), ?_, fun P hp => ?_⟩
  · exact (show Head (C 2 * A^(k+1)) (2*(1+p.val)) 0 by
      simpa using (Head.of_lt small).scale 2)
  · have on : A.eval (h.fiber.x P) = h.fiber.y P^2 := by rw [h.fiber.on hp]; simp [A]
    rw [eval_mul,eval_C,eval_pow,on,←pow_mul,frob_y,
      show 2*(k+1) = 1+p.val by omega,pow_add,pow_one,mul_assoc]

lemma start :
    ∃ i j A B Y T, h.fiber.Represents (fun P => P+h.frob P) A B i ∧
      h.fiber.Represents (fun P => P-h.frob P) Y T j ∧
      i+j = 2*(1+p.val) ∧ B*T = (X-X^p.val)^2 := by
  obtain ⟨W,hw,we⟩ := h.ordinate
  have den : Head (1:(RF p)[X]) 1 0 := .of_lt (by simp)
  have m := kmid_head E.a E.b Head.var den h.frob_represents.num h.frob_represents.den
  have u := m.sub hw
  rw [sub_zero] at u
  have v := m.add hw
  rw [add_zero] at v
  apply h.fiber.rank_tensor (kxx_head E.a E.b Head.var den
    h.frob_represents.num h.frob_represents.den) u v
  intro P hp
  simpa [eval_kxx,eval_kmid,we P hp,frob_x,kss] using
    h.fiber.k_tensor hp ((h.frob_zero P).not.mpr hp)

end Model.Good
end OAI.NumberTheory.RankCircuits.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.EC.Count -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Model.Good
open Curve Polynomial

variable {E : Model} {p : Nat.Primes} (h : E.Good p)

lemma fixed_set :
    ∃ S : Finset (E.Fiber p), S.card = E.count p ∧ ∀ P, P ∈ S ↔ h.frob P = P := by
  have := h.small.finite
  let := Fintype.ofFinite (E.Small p)
  exact ⟨Finset.univ.map (⟨h.smallMap,h.smallMap_injective⟩ : E.Small p ↪ E.Fiber p),
    by simp [count,Nat.card_eq_fintype_card],
    fun P => by simp [h.smallMap_range]⟩

lemma diff_sq_degree :
    ((X-X^p.val)^2 : (RF p)[X]).natDegree = 2*p.val := by
  rw [natDegree_pow,natDegree_sub_eq_right_of_natDegree_lt,natDegree_X_pow]
  simpa using p.prop.one_lt

lemma diff_sq_ne : ((X-X^p.val)^2 : (RF p)[X]) ≠ 0 := by
  intro e
  have := diff_sq_degree (p := p)
  rw [e,natDegree_zero] at this
  have := p.prop.pos
  omega

lemma diff_sq_mult {x : RF p} (hx : x^p.val = x) :
    rootMultiplicity x ((X-X^p.val)^2) = 2 := by
  have sep : (X-X^p.val : (RF p)[X]).Separable := by
    unfold Separable
    simp [derivative_X_pow]
    exact ⟨0,1,by simp⟩
  have m := rootMultiplicity_le_one_of_separable sep x
  have pos : 0 < rootMultiplicity x (X-X^p.val) :=
    (rootMultiplicity_pos sep.ne_zero).mpr (by simp [IsRoot,hx])
  rw [sq,rootMultiplicity_mul (mul_ne_zero sep.ne_zero sep.ne_zero)]
  omega

lemma start_degree :
    h.fiber.HasDegree (fun P => P-h.frob P) (E.count p) := by
  classical
  obtain ⟨i,j,A,B,Y,T,r,s,d,e⟩ := h.start
  have ne : B*T ≠ 0 := by rw [e]; exact diff_sq_ne
  have nb := left_ne_zero_of_mul ne
  have nt := right_ne_zero_of_mul ne
  have td : T.natDegree + 1 = j := by
    have := diff_sq_degree (p := p)
    rw [←e,natDegree_mul nb nt] at this
    have := r.den.lt nb
    have := s.den.lt nt
    omega
  obtain ⟨S,c,mem⟩ := h.fixed_set
  have roots : T.roots = (S.erase 0).val.map h.fiber.x := by
    apply Multiset.ext.mpr
    intro x
    obtain ⟨P,hp,rfl⟩ := h.fiber.exists_x x
    rw [count_roots,Multiset.count_map,←Finset.filter_val,←Finset.card_def]
    let H := {Q ∈ S.erase 0 | h.fiber.x P = h.fiber.x Q}
    change rootMultiplicity _ T = H.card
    have pos : 0 < rootMultiplicity (h.fiber.x P) T ↔ h.frob P = P := by
      rw [rootMultiplicity_pos nt,IsRoot,(s.eval hp).zero,sub_eq_zero,eq_comm]
    have hm Q : Q ∈ H ↔ h.frob P = P ∧ (Q=P ∨ Q= -P) := by
      unfold H
      rw [ Finset.mem_filter, Finset.mem_erase, mem]

      constructor
      · rintro ⟨⟨q,f⟩,x⟩
        have z := (h.fiber.x_eq_iff q hp).mp x.symm
        refine ⟨?_,z⟩
        rcases z with rfl|rfl <;> simpa using f
      · rintro ⟨f,rfl|rfl⟩ <;> simp [hp,f]
    rcases ne_or_eq (h.frob P) P with n|fix
    · rw [show H = ∅ by ext; simp [hm,n],Finset.card_empty]
      exact Nat.eq_zero_of_not_pos (mt pos.mp n)
    have mt := pos.mpr fix
    have mb : 0 < rootMultiplicity (h.fiber.x P) B ↔ P = -P := by
      rw [rootMultiplicity_pos nb,IsRoot,(r.eval hp).zero,fix,eq_neg_iff_add_eq_zero]
    have sum := diff_sq_mult ((h.frob_fixed P).mp fix).1
    rw [←e,rootMultiplicity_mul ne] at sum
    rw [show H = {P,-P} by ext; simp [hm,fix]]
    rcases eq_or_ne P (-P) with z|z
    · have := mb.mpr z
      rw [←z]; simp; omega
    · have := mb.not.mpr z
      rw [Finset.card_pair z]; omega
  have deg : j = E.count p := by
    rw [←td,(IsAlgClosed.splits T).natDegree_eq_card_roots,roots, Multiset.card_map,
      ← Finset.card_def, Finset.card_erase_add_one ((mem 0).mpr (map_zero _)),c]
  exact ⟨by simp,_,_,_,by rw [deg],s⟩

end OAI.NumberTheory.RankCircuits.EC.Model.Good
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.EC.Hasse -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC
open Curve

namespace Curve.HasDegree

variable {a b : ℤ} {F G : Type*} [Field F] [AddCommGroup G] {E : Curve a b F G}
  {f g : G → G} {i j k : ℤ}

lemma congr (h : E.HasDegree f i) (eq : ∀ P, f P = g P) (d : i = j) : E.HasDegree g j :=
  (funext eq) ▸ (d ▸ h)

variable [IsAlgClosed F]

lemma line (hf : E.HasDegree f i) (hg : E.HasDegree g j)
    (hk : E.HasDegree (fun P => f P-g P) k) (m : ℤ) :
    E.HasDegree (fun P => f P + m • g P) (i + (i+j-k)*m + j*m^2) := by
  let H (n : ℤ) := E.HasDegree (fun P => f P + n • g P) (i + (i+j-k)*n + j*n^2)
  suffices H m ∧ H (m-1) from this.1
  unfold H
  induction m using Int.induction_on with
  | zero =>
    exact ⟨hf.congr (fun _ => by simp) (by ring),
      hk.congr (fun _ => by simp [sub_eq_add_neg]) (by ring)⟩
  | succ n ih =>
    refine ⟨?_,by simpa using ih.1⟩
    exact (ih.1.reflect hg (ih.2.congr (fun _ => by module) rfl)).congr
      (fun _ => by module) (by ring)

  | pred n ih =>
    refine ⟨ih.2,?_⟩
    exact (ih.2.reflect hg.neg (ih.1.congr (fun _ => by module) rfl)).congr
      (fun _ => by module) (by ring)

lemma plane (hf : E.HasDegree f i) (hg : E.HasDegree g j)
    (hk : E.HasDegree (fun P => f P-g P) k) (r m : ℤ) :
    E.HasDegree (fun P => r • f P + m • g P) (i*r^2 + (i+j-k)*r*m + j*m^2) := by
  have axis := (zero E).line hg (hg.neg.congr (fun _ => by simp) rfl) m
  have start := hf.line hg hk m
  exact (start.line hf (axis.congr (fun _ => by abel) rfl) (r-1)).congr
    (fun _ => by module) (by ring)

end Curve.HasDegree

namespace Model.Good

variable {E : Model} {p : Nat.Primes} (h : E.Good p)

theorem degree (r m : ℤ) :
    h.fiber.HasDegree (fun P => r • P + m • h.frob P)
      (r^2 + E.tr p * r * m + p.val*m^2) :=
  ((HasDegree.id _).plane h.frob_degree h.start_degree r m).congr
    (fun _ => rfl) (by rw [tr_count]; ring)

include h in
theorem hasse : E.tr p ^ 2 ≤ 4 * p.val := by
  linarith [(h.degree (-E.tr p) 2).nonneg]



lemma degree_char_double : h.fiber.HasDegree
    (fun P => (2:ℤ) • (h.frob (h.frob P) - E.tr p • h.frob P + (p.val:ℤ) • P)) 0 := by
  have H := (h.degree (1-p.val-E.tr p) 2).comp h.frob_degree
  have V := h.degree (2*p.val) (p.val-1-E.tr p)
  have O := (h.degree 2 2).comp (h.degree (-(p.val:ℤ)) 1)
  exact (H.reflect V (O.congr (fun P => by rw [map_add,map_zsmul,map_zsmul]; module) rfl)).congr
    (fun P => by module) (by ring)

include h in
lemma fiber_divisible (n : ℤ) (hn : n ≠ 0) (P : E.Fiber p) : ∃ Q, n • Q = P := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (ℂ ≃+* Cp p))
  obtain ⟨X,rfl⟩ := h.reduce_surj e P
  exact ⟨h.reduce e (DivisibleBy.div X n), by rw [←map_zsmul,DivisibleBy.div_cancel X hn]⟩

theorem frob_char (P : E.Fiber p) :
    h.frob (h.frob P) - E.tr p • h.frob P + p.val • P = 0 := by
  obtain ⟨Q,rfl⟩ := h.fiber_divisible 2 (by decide) P
  rw [map_zsmul,map_zsmul,←h.degree_char_double.eq_zero Q]
  module

end Model.Good
end OAI.NumberTheory.RankCircuits.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Island -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open WeierstrassCurve
variable {q : Nat.Primes} (D : WeierstrassCurve (ZMod q.val))
  (K : Type*) [Field K] [CharP K q.val]

def echo : ℤ := (q.val : ℤ) + 1 - Nat.card (Pt D)

abbrev surf (q : Nat.Primes) (K : Type*) [Field K] [CharP K q.val] :
    ZMod q.val →+* K := ZMod.castHom dvd_rfl _

abbrev island := D.map (surf q K)

lemma pow_fixed_iff (x : K) : x^q.val = x ↔ x ∈ Set.range (surf q K) := by
  constructor
  · exact fun h => (bot_le : ⊥ ≤ (surf q K).fieldRange)
      ((Subfield.mem_bot_iff_pow_eq_self _ _).mpr h)
  · rintro ⟨a,rfl⟩; rw [← map_pow, ZMod.pow_card]

namespace Island

lemma frob_ok : (island D K).map (frobenius K q.val) = island D K := by
  rw [island,D.map_map]
  exact congrArg D.map (Subsingleton.elim ..)


def fr : Pt (island D K) →+ Pt (island D K) :=
  Pt.map _ (frob_ok D K)

def plus : Set (Pt (island D K)) := {P | fr D K P = P}
def minus : Set (Pt (island D K)) := {P | fr D K P = -P}

variable {D K}

lemma x_fr (P : Pt (island D K)) : (fr D K P).x = P.x ^ q.val := Pt.x_map ..
lemma y_fr (P : Pt (island D K)) : (fr D K P).y = P.y ^ q.val := Pt.y_map ..
@[simp] lemma fr_eq_zero (P : Pt (island D K)) : fr D K P = 0 ↔ P = 0 := Pt.map_eq_zero ..

lemma fr_injective : Function.Injective (fr D K) := Pt.map_injective ..

variable (D K)

lemma plus_range :
    plus D K = Set.range (Pt.map (surf q K) (rfl : D.map _ = _)) := by
  ext P
  constructor
  · intro (h : fr D K P = P)
    exact Pt.exists_map _ _ ((pow_fixed_iff K _).mp (by rw [← x_fr,h]))
      ((pow_fixed_iff K _).mp (by rw [← y_fr,h]))
  · rintro ⟨P,rfl⟩
    show fr D K _ = _
    apply Pt.ext
    · exact fr_eq_zero _
    · rw [x_fr, Pt.x_map, ← map_pow, ZMod.pow_card]
    · rw [y_fr, Pt.y_map, ← map_pow, ZMod.pow_card]

lemma card_plus : (plus D K).ncard = Nat.card (Pt D) := by
  rw [plus_range]
  exact Set.ncard_range_of_injective (Pt.map_injective ..)

lemma plus_finite : (plus D K).Finite := by rw [plus_range]; exact Set.finite_range _

end Island

open Polynomial in
lemma exists_x {k : Type*} [Field k] [IsAlgClosed k] (E : WeierstrassCurve k)
    [E.IsElliptic] (x : k) : ∃ P : Pt E, P ≠ 0 ∧ P.x = x := by
  let a := E.a₁*x+E.a₃
  let b := -(x^3 + E.a₂*x^2 + E.a₄*x + E.a₆)
  let p : Polynomial k := C 1*X^2 + C a*X + C b
  have hd : p.degree = 2 := degree_quadratic one_ne_zero
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root p (by rw [hd]; norm_num)
  refine ⟨Pt.mk E x y ?_, Pt.mk_ne _ _ _ _, rfl⟩
  have : y^2 + (E.a₁*x+E.a₃)*y + -(x^3 + E.a₂*x^2 + E.a₄*x + E.a₆) = 0 := by
    simpa [IsRoot,p,a,b] using hy
  linear_combination this

namespace Island
open Set

private def slice : Option (ZMod q.val) → Set (Pt (island D K))
  | none => {0}
  | some a => {P | P ≠ 0 ∧ P.x = surf q K a}

private lemma unique {P : Pt (island D K)} {a b}
    (ha : P ∈ slice D K a) (hb : P ∈ slice D K b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact (hb.1 ha).elim
  · exact (ha.1 hb).elim
  · exact congrArg some ((surf q K).injective (ha.2.symm.trans hb.2))

private lemma rel (P : Pt (island D K)) :
    P ∈ plus D K ∪ minus D K ↔ ∃ a, P ∈ slice D K a := by
  change fr D K P = P ∨ fr D K P = -P ↔ _
  by_cases hp : P = 0
  · subst P
    exact iff_of_true (.inl (map_zero _)) ⟨none,rfl⟩
  rw [← Pt.x_eq_iff ((fr_eq_zero _).not.mpr hp) hp, x_fr, pow_fixed_iff]
  exact ⟨fun ⟨a,h⟩ => ⟨some a,hp,h.symm⟩, by
    rintro ⟨_|a,h⟩
    · exact (hp h).elim
    · exact ⟨a,h.2.symm⟩⟩

variable [D.IsElliptic] [IsAlgClosed K]

private lemma pair (a) : ∃ P, slice D K a = {P,-P} := by
  cases a with
  | none => exact ⟨0, by simp [slice]⟩
  | some a =>
    obtain ⟨P,hp,hx⟩ := exists_x (island D K) (surf q K a)
    refine ⟨P, Set.ext fun Q => ?_⟩
    change Q ≠ 0 ∧ Q.x = surf q K a ↔ Q = P ∨ Q = -P
    constructor
    · exact fun h => (Pt.x_eq_iff h.1 hp).mp (h.2.trans hx.symm)
    · rintro (rfl|rfl)
      · exact ⟨hp,hx⟩
      · exact ⟨neg_ne_zero.mpr hp,(Pt.x_neg _).trans hx⟩

private lemma slice_finite (a) : (slice D K a).Finite := by
  obtain ⟨_,e⟩ := pair D K a
  rw [e]; exact (finite_singleton _).insert _

private lemma double (a) :
    (plus D K ∩ slice D K a).ncard + (minus D K ∩ slice D K a).ncard = 2 := by
  have hs : slice D K a ⊆ plus D K ∪ minus D K :=
    fun _ h => (rel D K _).mpr ⟨a,h⟩
  have hf (s) : (s ∩ slice D K a).Finite := (slice_finite D K a).subset inter_subset_right
  obtain ⟨P,e⟩ := pair D K a
  by_cases hp : P = -P
  · have es : slice D K a = {P} := by rwa [← hp, pair_eq_singleton] at e
    have h : fr D K P = P ∨ fr D K P = -P := hs (by rw [es]; rfl)
    have h₁ : P ∈ plus D K := h.elim id (fun h => h.trans hp.symm)
    have h₂ : P ∈ minus D K := h.elim (fun h => h.trans hp) id
    rw [es, inter_eq_self_of_subset_right (singleton_subset_iff.mpr h₁),
      inter_eq_self_of_subset_right (singleton_subset_iff.mpr h₂), ncard_singleton]
  · have hd : Disjoint (plus D K ∩ slice D K a) (minus D K ∩ slice D K a) := by
      refine disjoint_left.mpr ?_
      rintro Q ⟨h₁,hQ⟩ ⟨h₂,-⟩
      have h : Q = -Q := Eq.trans (Eq.symm h₁) h₂
      apply hp
      rw [e] at hQ
      rcases (hQ : Q = P ∨ Q = -P) with rfl | rfl
      · exact h
      · exact (neg_neg _).symm.trans h.symm
    rw [← ncard_union_eq hd (hf _) (hf _), ← union_inter_distrib_right,
      inter_eq_self_of_subset_right hs, e, ncard_pair hp]

lemma minus_finite : (minus D K).Finite :=
  (finite_iUnion (slice_finite D K)).subset
    (fun _ h => mem_iUnion.mpr ((rel D K _).mp (.inr h)))

lemma card_total : (plus D K).ncard + (minus D K).ncard = (q.val + 1) * 2 := by
  have h (s) (hs : s ⊆ plus D K ∪ minus D K) :
      s.ncard = ∑ a, (s ∩ slice D K a).ncard := by
    calc s.ncard = (⋃ a, s ∩ slice D K a).ncard := congrArg ncard (by
          refine Subset.antisymm ?_ (iUnion_subset fun _ => inter_subset_left)
          intro P hP
          obtain ⟨a,ha⟩ := (rel D K P).mp (hs hP)
          exact mem_iUnion.mpr ⟨a,hP,ha⟩)
         _ = _ := by
          rw [ncard_iUnion_of_finite (fun a => (slice_finite D K a).subset inter_subset_right),
            finsum_eq_sum_of_fintype]
          exact fun _ _ hab => disjoint_left.mpr fun _ ha hb => hab (unique D K ha.2 hb.2)
  rw [h _ subset_union_left, h _ subset_union_right, ← Finset.sum_add_distrib]
  simp [double,ZMod.card]

lemma card_minus : ((minus D K).ncard : ℤ) = (q.val : ℤ) + 1 + echo D := by
  have h := card_total D K
  rw [card_plus] at h
  unfold echo
  omega

end Island

private lemma echo_hasse_short [D.IsElliptic] [D.IsShortNF] (hq : 5 ≤ q.val) :
    (echo D)^2 ≤ 4 * (q.val : ℤ) := by
  let a : ℤ := D.a₄.cast
  let b : ℤ := D.a₆.cast
  have ha : (a : ZMod q.val) = D.a₄ := ZMod.intCast_zmod_cast _
  have hb : (b : ZMod q.val) = D.a₆ := ZMod.intCast_zmod_cast _
  have e : (EC.shortCurve a b).map (Int.castRingHom (ZMod q.val)) = D := by
    ext <;> simp [EC.shortCurve,ha,hb]
  have hp : ¬(q.val : ℤ) ∣ 4*a^3+27*b^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ha,hb]
    intro h
    exact D.isUnit_Δ.ne_zero (by rw [D.Δ_of_isShortNF, h, mul_zero])
  have hne : 4*a^3+27*b^2 ≠ 0 := fun h => hp (by rw [h]; exact dvd_zero _)
  obtain ⟨_,f⟩ := EC.exists_fits hne
  have hg : f.model.Good q := ⟨hq,hp⟩
  rw [← e]
  exact hg.hasse

theorem echo_hasse [D.IsElliptic] : (echo D)^2 ≤ 4 * (q.val : ℤ) := by
  by_cases hq : 5 ≤ q.val
  · have hn (n : ℕ) (h : 0 < n) (h' : n < q.val) : (n : ZMod q.val) ≠ 0 :=
      fun he => h'.not_ge (Nat.le_of_dvd h ((CharP.cast_eq_zero_iff _ q.val n).mp he))
    let : Invertible (2 : ZMod q.val) :=
      invertibleOfNonzero (by exact_mod_cast hn 2 (by decide) (by omega))
    let : Invertible (3 : ZMod q.val) :=
      invertibleOfNonzero (by exact_mod_cast hn 3 (by decide) (by omega))
    obtain ⟨c,hc⟩ := D.exists_variableChange_isShortNF
    unfold echo
    rw [Nat.card_congr (Pt.change c rfl).toEquiv]
    exact echo_hasse_short _ hq

  let L := AlgebraicClosure (ZMod q.val)
  have hm := Island.card_minus D L
  have hpos : 0 < (Island.minus D L).ncard :=
    (Set.ncard_pos (Island.minus_finite D L)).mpr ⟨0, by show Island.fr D L 0 = -0; simp⟩
  have hp : 0 < Nat.card (Pt D) := Nat.card_pos
  have hup : echo D ≤ (q.val : ℤ) := by unfold echo; omega
  have hlo : -(q.val : ℤ) ≤ echo D := by omega
  have h4 : (q.val : ℤ) ≤ 4 := by omega
  nlinarith

end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Shift -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open WeierstrassCurve
variable {R S : Type*} [CommRing R] [CommRing S]

def slide (x y : R) : VariableChange R := ⟨1,x,0,y⟩

abbrev move (E : WeierstrassCurve R) (x y : R) := slide x y • E

section
variable (E : WeierstrassCurve R) (x y : R)

lemma map_move (f : R →+* S) :
    (move E x y).map f = move (E.map f) (f x) (f y) := by
  unfold move
  rw [← map_variableChange]
  congr 1
  ext <;> simp [VariableChange.map,slide]

lemma move_move (u v) :
    move (move E x y) u v = move E (x+u) (y+v) := by
  unfold move
  rw [← mul_smul]
  congr 1
  ext <;> simp [VariableChange.mul_def,slide,add_comm]

lemma move_a₁ : (move E x y).a₁ = E.a₁ := by
  simp [move,variableChange_a₁,slide]

lemma move_a₂ : (move E x y).a₂ = E.a₂ + 3*x := by
  simp [move,variableChange_a₂,slide]

lemma move_a₃ : (move E x y).a₃ = E.a₃ + x*E.a₁ + 2*y := by
  simp [move,variableChange_a₃,slide]

lemma move_a₄ : (move E x y).a₄ = E.a₄ + 2*x*E.a₂ - y*E.a₁ + 3*x^2 := by
  simp [move,variableChange_a₄,slide]

lemma move_a₆ : (move E x y).a₆ = E.a₆ + x*E.a₄ + x^2*E.a₂ + x^3 - y*E.a₃ - y^2 - x*y*E.a₁ := by
  simp [move,variableChange_a₆,slide]

lemma move_Δ : (move E x y).Δ = E.Δ := by
  simp [move,variableChange_Δ,slide]

lemma move_c₄ : (move E x y).c₄ = E.c₄ := by
  simp [move,variableChange_c₄,slide]

lemma move_b₂ : (move E x y).b₂ = E.b₂ + 12*x := by
  simp [move,variableChange_b₂,slide]

lemma move_b₄ : (move E x y).b₄ = E.b₄ + x*E.b₂ + 6*x^2 := by
  simp [move,variableChange_b₄,slide]

lemma move_b₆ : (move E x y).b₆ = E.b₆ + 2*x*E.b₄ + x^2*E.b₂ + 4*x^3 := by
  simp [move,variableChange_b₆,slide]

end

namespace Hinge
variable {F : Type*} [Field F] {E : WeierstrassCurve F}

variable {x y : F}

lemma b4 (h : Hinge E) : E.b₄ = 0 := by simp [b₄,h.a₃,h.a₄]
lemma b6 (h : Hinge E) : E.b₆ = 0 := by simp [b₆,h.a₃,h.a₆]
lemma c4 (h : Hinge E) : E.c₄ = (E.a₁^2 + 4*E.a₂)^2 := by simp [c₄,h.b4,b₂]

lemma map_iff {K : Type*} [Field K] (f : F →+* K) :
    Hinge (E.map f) ↔ Hinge E := by
  exact ⟨fun h => ⟨by simpa using h.a₃,by simpa using h.a₄,by simpa using h.a₆⟩,
    fun h => ⟨by simp [h.a₃],by simp [h.a₄],by simp [h.a₆]⟩⟩

lemma eqn (h : Hinge (move E x y)) : E.toAffine.Equation x y := by
  rw [Affine.equation_iff]; unfold toAffine
  have h6 := h.a₆
  rw [move_a₆] at h6
  linear_combination -h6

lemma not_ns (h : Hinge (move E x y)) : ¬E.toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff']; unfold toAffine
  have h3 := h.a₃
  have h4 := h.a₄
  rw [move_a₃] at h3
  rw [move_a₄] at h4
  rintro ⟨-,h'|h'⟩
  · apply h'; linear_combination -h4
  · apply h'; linear_combination h3

private lemma unique_zero (h : Hinge E) (hx : Hinge (move E x y)) :
    x = 0 ∧ y = 0 := by
  have hz : x = 0 := of_not_not (fun ne => hx.not_ns (h.smooth hx.eqn ne))
  exact ⟨hz,h.y_zero hx.eqn hz⟩

lemma unique {u v} (h : Hinge (move E x y)) (hu : Hinge (move E u v)) :
    x = u ∧ y = v := by
  rw [← sub_eq_zero,← sub_eq_zero (a:=y)]
  apply unique_zero hu
  rwa [move_move,add_sub_cancel,add_sub_cancel]

lemma numerator (h : Hinge (move E x y)) : 18*E.b₆ - E.b₂*E.b₄ = x*E.c₄ := by
  have h4 := h.b4
  have h6 := h.b6
  rw [move_b₄] at h4
  rw [move_b₆] at h6
  rw [c₄]
  linear_combination 18*h6 - (E.b₂ + 12*x)*h4

variable [IsAlgClosed F]

private lemma repeated (P : Cubic F) (ha : P.a ≠ 0) (hd : P.discr = 0) :
    ∃ x y, (Cubic.map (RingHom.id F) P).roots = {x,x,y} := by
  obtain ⟨x,y,z,e⟩ := (Cubic.splits_iff_roots_eq_three (φ := RingHom.id F) ha).mp
    (IsAlgClosed.splits _)
  by_cases h : x = y
  · subst y; exact ⟨x,z,e⟩
  by_cases h' : x = z
  · subst z
    exact ⟨x,y,e.trans (congrArg (Multiset.cons x) (Multiset.cons_swap y x 0))⟩
  by_cases h'' : y = z
  · subst z
    exact ⟨y,x,e.trans ((Multiset.cons_swap x y {y}).trans
      (congrArg (Multiset.cons y) (Multiset.cons_swap x y 0)))⟩
  exact ((Cubic.discr_ne_zero_iff_roots_ne ha e).mpr ⟨h,h',h''⟩ hd).elim

private lemma locate_odd (hd : E.Δ = 0) (h2 : (2:F) ≠ 0) :
    ∃ x y, Hinge (move E x y) := by
  have ha : (4:F) ≠ 0 := by rw [show (4:F) = 2*2 by ring]; exact mul_ne_zero h2 h2
  have ha' : E.twoTorsionPolynomial.a ≠ 0 := ha
  obtain ⟨x,u,e⟩ := repeated _ ha' (by rw [twoTorsionPolynomial_discr,hd,mul_zero])
  have hb : E.b₂ = 4 * -(x+x+u) := Cubic.b_eq_three_roots ha' e
  have hc : 2 * E.b₄ = 4 * (x*x + x*u + x*u) := Cubic.c_eq_three_roots ha' e
  have hd' : E.b₆ = 4 * -(x*x*u) := Cubic.d_eq_three_roots ha' e
  let y := -(E.a₃ + x*E.a₁)/2
  have h3 : (move E x y).a₃ = 0 := by
    rw [move_a₃]; unfold y
    field_simp; ring
  refine ⟨x,y,h3,?_,?_⟩
  · have h4 : (move E x y).b₄ = 0 := by
      rw [move_b₄,hb]
      apply mul_left_cancel₀ h2
      linear_combination hc
    simpa [b₄,h3,h2] using h4
  · have h6 : (move E x y).b₆ = 0 := by
      rw [move_b₆,hb,hd']
      linear_combination x*hc
    simpa [b₆,h3,ha] using h6

private lemma locate_two [CharP F 2] (hd : E.Δ = 0) : ∃ x y, Hinge (move E x y) := by
  have h2 : (2:F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 2
  have h3 : (3:F) = 1 := by linear_combination h2
  by_cases h : E.a₁ = 0
  · have ha : E.a₃ = 0 := by simpa [Δ_of_char_two,h] using hd
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (-E.a₄) (by decide : 0 < 2)
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq
      (E.a₆ + x*E.a₄ + x^2*E.a₂ + x^3) (by decide : 0 < 2)
    exact ⟨x,y,by simp [move_a₃,h,ha,h2],by simp [move_a₄,h,h2,h3,hx],
      by rw [move_a₆,hy,ha,h]; ring⟩
  let x := -E.a₃ / E.a₁
  let y := (E.a₄ + x^2) / E.a₁
  have e₃ : (move E x y).a₃ = 0 := by
    rw [move_a₃,h2]
    unfold x; rw [div_mul_cancel₀ _ h]; ring
  have e₄ : (move E x y).a₄ = 0 := by
    rw [move_a₄,h2,h3]
    unfold y; rw [div_mul_cancel₀ _ h]; ring
  refine ⟨x,y,e₃,e₄,?_⟩
  have hzero : (move E x y).Δ = 0 := (move_Δ ..).trans hd
  simpa [Δ_of_char_two,b₈_of_char_two,e₃,e₄,move_a₁,h] using hzero

lemma locate {q : Nat.Primes} (D : WeierstrassCurve (ZMod q.val)) (hd : D.Δ = 0) :
    ∃ x y, Hinge (move D x y) := by
  let K := AlgebraicClosure (ZMod q.val)
  have h : (island D K).Δ = 0 := by rw [island,map_Δ,hd,map_zero]
  obtain ⟨x,y,he⟩ : ∃ x y, Hinge (move (island D K) x y) := by
    by_cases hq : q.val = 2
    · have : CharP K 2 := hq ▸ (inferInstance : CharP K q.val)
      exact locate_two h
    apply locate_odd h
    have hne : ¬ q.val ∣ 2 := by
      rwa [Nat.prime_dvd_prime_iff_eq q.prop Nat.prime_two]
    exact_mod_cast (CharP.cast_eq_zero_iff K q.val 2).not.mpr hne
  have he' := (map_iff (frobenius K q.val)).mpr he
  rw [map_move,Island.frob_ok] at he'
  obtain ⟨hx,hy⟩ := he'.unique he
  obtain ⟨x,rfl⟩ := (pow_fixed_iff K x).mp hx
  obtain ⟨y,rfl⟩ := (pow_fixed_iff K y).mp hy
  exact ⟨x,y,(map_iff (surf q K)).mp (by rw [map_move]; exact he)⟩

end Hinge
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Tangent -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open WeierstrassCurve
variable {R S : Type*} [CommRing R] [CommRing S]

open Polynomial


def fork (D : WeierstrassCurve R) : R[X] :=
  C D.c₄ * X^2 + C (D.a₁ * D.c₄) * X -
    C (54*D.b₆ - 3*D.b₂*D.b₄ + D.a₂*D.c₄)

lemma fork_map (D : WeierstrassCurve R) (f : R →+* S) : (fork D).map f = fork (D.map f) := by
  simp [fork,map_ofNat]

def shear (a : R) : VariableChange R := ⟨1,0,a,0⟩
abbrev leanBy (E : WeierstrassCurve R) (a : R) := shear a • E

lemma map_leanBy (E : WeierstrassCurve R) (a) (f : R →+* S) :
    (leanBy E a).map f = leanBy (E.map f) (f a) := by
  unfold leanBy
  rw [← map_variableChange]
  congr 1
  ext <;> simp [VariableChange.map,shear]

section

open WeierstrassCurve
variable {F : Type*} [Field F] {E : WeierstrassCurve F}

variable {x y a b : F}

lemma Hinge.fork_splits (h : Hinge (move E x y)) (hc : E.c₄ ≠ 0) :
    (fork E).Splits ↔ ∃ a, Root (move E x y) a := by
  have hn : 54*E.b₆ - 3*E.b₂*E.b₄ + E.a₂*E.c₄ = (E.a₂+3*x)*E.c₄ := by
    linear_combination 3*h.numerator
  simp only [fork,hn,Root,move_a₁,move_a₂]
  constructor
  · intro hs
    obtain ⟨a,ha⟩ := hs.exists_eval_eq_zero (by
      rw [sub_eq_add_neg,← map_neg,degree_quadratic hc]
      decide)
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at ha
    exact ⟨a,mul_left_cancel₀ hc (by linear_combination ha)⟩
  · rintro ⟨a,ha⟩
    rw [show E.a₂ + 3*x = a^2 + E.a₁*a by linear_combination -ha]
    convert! (Splits.C E.c₄).mul ((Splits.X_sub_C a).mul (Splits.X_sub_C (-a-E.a₁))) using 1
    simp only [map_add,map_mul,map_pow,map_sub,map_neg]
    ring

lemma Root.alt (ha : Root E a) (hb : Root E b) : a = b ∨ a = -b-E.a₁ := by
  unfold Root at ha hb
  rw [← sub_eq_zero, ← sub_eq_zero (a:=a) (b := -b-_), ← mul_eq_zero]
  linear_combination ha - hb

lemma Root.map_iff {K : Type*} [Field K] (f : F →+* K) :
    Root (E.map f) (f a) ↔ Root E a := by
  rw [Root,Root,map_a₁,map_a₂,← map_pow,← map_mul,← map_add,← map_sub]
  exact map_eq_zero f

lemma Root.exists [IsAlgClosed F] (E : WeierstrassCurve F) : ∃ a, Root E a := by
  obtain ⟨a,ha⟩ := (IsAlgClosed.splits
    (C 1 * X^2 + C E.a₁ * X + C (-E.a₂))).exists_eval_eq_zero
      (by rw [degree_quadratic one_ne_zero]; decide)
  exact ⟨a, by simpa [Root,sub_eq_add_neg] using ha⟩

lemma Hinge.double_iff (h : Hinge E) (ha : Root E a) :
    2*a+E.a₁ = 0 ↔ E.c₄ = 0 := by
  unfold Root at ha
  rw [h.c4, show E.a₁^2 + 4*E.a₂ = (2*a+E.a₁)^2 by linear_combination -4*ha]
  simp

structure Flat (E : WeierstrassCurve F) : Prop extends Hinge E where
  a₁ : E.a₁ = 0
  a₂ : E.a₂ = 0

lemma Flat.map {K : Type*} [Field K] (h : Flat E) (f : F →+* K) : Flat (E.map f) :=
  ⟨(Hinge.map_iff f).mpr h.toHinge,by simp [h.a₁],by simp [h.a₂]⟩

lemma Flat.no_torsion (h : Flat E) {P : Pt E} {n : ℕ} (hn : (n:F) ≠ 0)
    (hp : n • P = 0) : P = 0 :=
  h.toHinge.cusp (α := 0) (by simp [Root,h.a₂]) (by simp [h.a₁]) hn hp

lemma Hinge.flatten (h : Hinge E) (hc : E.c₄ = 0) (ha : Root E a) :
    Flat (leanBy E a) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;>
    simp [leanBy,shear,variableChange_def,h.a₃,h.a₄,h.a₆]
  · rw [add_comm]; exact (h.double_iff ha).mpr hc
  · unfold Root at ha
    linear_combination -ha

end


open WeierstrassCurve
variable {q : Nat.Primes} (D : WeierstrassCurve (ZMod q.val))
  (K : Type*) [Field K] [CharP K q.val]

variable {D K}

private lemma root_fr {a : K} (ha : Root (island D K) a) :
    Root (island D K) (a^q.val) := by
  have h := (Root.map_iff (frobenius K q.val)).mpr ha
  rwa [Island.frob_ok] at h

lemma Hinge.can_flatten (h : Hinge D) (hc : D.c₄ = 0) :
    ∃ a, Flat (leanBy D a) := by
  let L := AlgebraicClosure (ZMod q.val)
  obtain ⟨a,ha⟩ := Root.exists (island D L)
  have hd := (((map_iff (surf q L)).mpr h).double_iff ha).mpr
    (by rw [map_c₄,hc,map_zero])
  have he : a^q.val = a := by
    rcases (root_fr ha).alt ha with he | he
    · exact he
    · linear_combination he - hd
  obtain ⟨a,rfl⟩ := (pow_fixed_iff L _).mp he
  exact ⟨a,h.flatten hc ((Root.map_iff _).mp ha)⟩

open scoped Classical in
def pitch (D : WeierstrassCurve (ZMod q.val)) : ℤ :=
  if ∃ a, Root D a then 1 else -1

lemma pitch_sq : pitch D * pitch D = 1 := by
  unfold pitch; split <;> norm_num

lemma Hinge.fr [IsAlgClosed K] (h : Hinge D) (hc : D.c₄ ≠ 0) (P : Pt (island D K)) :
    Island.fr D K P = ((q.val:ℤ) * pitch D) • P := by
  have hh := (map_iff (surf q K)).mpr h
  have hn (a) (ha : Root (island D K) a) : 2*a+(island D K).a₁ ≠ 0 :=
    (hh.double_iff ha).not.mpr (by rw [map_c₄]; exact fun h => hc ((surf q K).injective (h.trans (map_zero _).symm)))
  by_cases hs : ∃ a, Root D a
  · rw [pitch, ite_eq_left hs, mul_one, natCast_zsmul]
    obtain ⟨a,ha⟩ := hs
    have ha' := (Root.map_iff (surf q K)).mpr ha
    exact hh.froben_split ha' (hn _ ha') _ (Island.frob_ok D K) (fun _ => rfl)
      ((pow_fixed_iff K _).mpr ⟨a,rfl⟩) P
  · rw [pitch, ite_eq_right hs, mul_neg_one,neg_smul,natCast_zsmul]
    obtain ⟨a,ha⟩ := Root.exists (island D K)
    rcases (root_fr ha).alt ha with he | he
    · obtain ⟨a,rfl⟩ := (pow_fixed_iff K _).mp he
      exact (hs ⟨a,(Root.map_iff (surf q K)).mp ha⟩).elim
    · exact hh.froben_nonsplit ha (hn _ ha) _ (Island.frob_ok D K) (fun _ => rfl) he P

end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Analytic.HW.Reduction -/
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW.VC

open WeierstrassCurve
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]


lemma good_of_iso (W : WeierstrassCurve R) [W.IsElliptic] (E : WeierstrassCurve K)
    [E.IsMinimal R] (c : VariableChange K) (h : c • E = W.map (algebraMap R K)) :
    HasGoodReduction R E := by
  have hint : WeierstrassCurve.IsIntegral R (c • E) := ⟨W, h⟩
  have eq : (valuation_Δ_aux R (c • E)).val = 1 := by
    rw [valuation_Δ_aux_eq_of_isIntegral, h, map_Δ, valuation_eq_one_iff_notMem]
    exact IsLocalRing.notMem_maximalIdeal.mpr W.isUnit_Δ
  constructor
  rw [← valuation_Δ_aux_eq_of_isIntegral]
  apply le_antisymm (valuation_Δ_aux R E).property
  have le := IsMinimal.val_Δ_maximal.2 hint
  simp only [one_smul] at le
  change (valuation_Δ_aux R E).val ≤ _ → (valuation_Δ_aux R (c • E)).val ≤ _ at le
  rw [eq] at le
  exact le (valuation_Δ_aux R E).property



lemma iso_lift (h₂ : IsUnit (2 : R)) (h₃ : IsUnit (3 : R))
    (V W : WeierstrassCurve R) [V.IsElliptic] [W.IsElliptic] (c : VariableChange K)
    (h : c • V.map (algebraMap R K) = W.map (algebraMap R K)) : ∃ C : VariableChange R, C • V = W := by
  have hval (v : IsDedekindDomain.HeightOneSpectrum R) : valuation K v c.u = 1 := by
    have hunit (U : WeierstrassCurve R) [U.IsElliptic] :
        valuation K v (U.map (algebraMap R K)).Δ = 1 := by
      rw [map_Δ, valuation_eq_one_iff_notMem]
      exact fun he => v.isPrime.ne_top (v.asIdeal.eq_top_of_isUnit_mem he U.isUnit_Δ)
    have hw := hunit W
    rw [← h, variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, hunit, mul_one,
      map_pow, map_inv₀, pow_eq_one_iff_of_nonneg zero_le (by decide), inv_eq_one] at hw
    exact hw
  obtain ⟨u₀, hu₀⟩ := mem_integers_of_valuation_le_one K _ (fun v => (hval v).le)
  have hu : IsUnit u₀ := IsLocalRing.notMem_maximalIdeal.mp
    ((valuation_eq_one_iff_notMem (maximalIdeal R)).mp (hu₀.symm ▸ hval _))
  let u := hu.unit
  have eu : (algebraMap R K) u = c.u := hu₀

  have dv {x : R} (hx : IsUnit x) (y : R) {z : K} (e : (algebraMap R K) x * z = (algebraMap R K) y) :
      ∃ t : R, (algebraMap R K) t = z := by
    refine ⟨↑hx.unit⁻¹ * y, ?_⟩
    rw [map_mul, ← e, ← mul_assoc, ← map_mul, hx.val_inv_mul, map_one, one_mul]
  obtain ⟨s, es⟩ := dv h₂ (u * W.a₁ - V.a₁) (z := c.s) (by
    simp only [map_ofNat, map_sub, map_mul, eu]
    rw [← map_a₁, ← h, variableChange_a₁, Units.val_inv_eq_inv_val, map_a₁]
    field_simp
    ring)
  obtain ⟨r, er⟩ := dv h₃ (u^2 * W.a₂ - V.a₂ + s * V.a₁ + s^2) (z := c.r) (by
    simp only [map_ofNat, map_sub, map_add, map_mul, map_pow, eu, es]
    rw [← map_a₂, ← h, variableChange_a₂, Units.val_inv_eq_inv_val, map_a₂, map_a₁]
    field_simp
    ring)
  obtain ⟨t, et⟩ := dv h₂ (u^3 * W.a₃ - V.a₃ - r * V.a₁) (z := c.t) (by
    simp only [map_ofNat, map_sub, map_mul, map_pow, eu, er]
    rw [← map_a₃, ← h, variableChange_a₃, Units.val_inv_eq_inv_val, map_a₃, map_a₁]
    field_simp
    ring)
  let C : VariableChange R := ⟨u,r,s,t⟩
  have e : C.map (algebraMap R K) = c := by ext <;> assumption

  refine ⟨C, map_injective (IsFractionRing.injective R K) ?_⟩
  simp only [← map_variableChange, e, h]

theorem reduction_card (h₂ : IsUnit (2 : R)) (h₃ : IsUnit (3 : R))
    (W : WeierstrassCurve R) [W.IsElliptic] (E : WeierstrassCurve K) (c : VariableChange K)
    (h : c • E = W.map (algebraMap R K)) :
    HasGoodReduction R (E.minimal R) ∧
      Nat.card ((E.minimal R).reduction R).toAffine.Point =
        Nat.card (W.map (IsLocalRing.residue R)).toAffine.Point := by
  let M := E.minimal R
  let c' := c * (E.exists_isMinimal R).choose⁻¹
  have h' : c' • M = W.map (algebraMap R K) := by
    unfold c' M minimal
    rw [mul_smul, inv_smul_smul, h]
  have hg := good_of_iso W _ c' h'
  let V := M.integralModel R
  have eV : V.map (algebraMap R K) = M := M.baseChange_integralModel_eq R
  have : V.IsElliptic := by
    rw [isElliptic_iff, ← IsLocalRing.notMem_maximalIdeal]
    exact (valuation_eq_one_iff_notMem (K := K) (maximalIdeal R)).mp (by
      rw [← map_Δ, eV]; exact hg.goodReduction)
  obtain ⟨C,e⟩ := iso_lift h₂ h₃ V W c' (by rwa [eV])
  refine ⟨hg, ?_⟩
  rw [← e, ← map_variableChange]
  exact (Nat.card_congr (Equiv.ofBijective _ (bij_point (V.map _) _))).symm


open WeierstrassCurve.Affine

theorem point_card_congr {L : Type*} [Field L] (e : K ≃+* L) (W : WeierstrassCurve K) :
    Nat.card W.toAffine.Point = Nat.card (W.map e.toRingHom).toAffine.Point := by
  rw [Nat.card_congr (nonsingularPointEquiv _), Nat.card_congr (nonsingularPointEquiv _)]
  exact Nat.card_congr (Equiv.optionCongr ((Equiv.prodCongr e.toEquiv e.toEquiv).subtypeEquiv
    (fun _ => (map_nonsingular _ (f := e.toRingHom) e.injective _ _).symm)))

theorem point_card_bound [Finite K] (W : WeierstrassCurve K) :
    0 < Nat.card W.toAffine.Point ∧ Nat.card W.toAffine.Point ≤ 2 * Nat.card K + 1 := by
  classical
  let pts := {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2}
  rw [Nat.card_congr (nonsingularPointEquiv _)]
  change 0 < Nat.card (Option pts) ∧ Nat.card (Option pts) ≤ _
  let y₀ (x : K) := Classical.epsilon (W.toAffine.Equation x)
  let f : pts → Bool × K := fun ⟨(x,y),_⟩ => (decide (y = y₀ x), x)
  have hy (x y : K) (h : W.toAffine.Equation x y) (hne : y ≠ y₀ x) :
      y = W.toAffine.negY x (y₀ x) := by
    by_contra! h'
    exact hne (Y_eq_of_Y_ne h (Classical.epsilon_spec ⟨y,h⟩) rfl h')
  have inj : Function.Injective f := by
    rintro ⟨⟨x,y⟩,h⟩ ⟨⟨x',y'⟩,h'⟩ he
    simp only [f, Prod.mk.injEq, decide_eq_decide] at he
    obtain ⟨he,rfl⟩ := he
    have : y = y' := by
      by_cases hy' : y' = y₀ x
      · exact (he.mpr hy').trans hy'.symm
      · exact (hy x y h.1 (mt he.mp hy')).trans (hy x y' h'.1 hy').symm
    subst y'
    rfl
  let := Fintype.ofFinite K
  refine ⟨Nat.card_pos, ?_⟩
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f inj

end OAI.NumberTheory.RankCircuits.HW.VC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Analytic.HW.Local -/
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW

open Polynomial

abbrev pFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

local instance (p : Nat.Primes) : Fact p.val.Prime := pFact p

def lp (E : WeierstrassCurve ℚ) (p : Nat.Primes) : ℤ[X] :=
  (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val)

def basePow (p : Nat.Primes) (s : ℂ) : ℂ := (p.val : ℂ) ^ (-s)

def den (E : WeierstrassCurve ℚ) (p : Nat.Primes) (s : ℂ) : ℂ :=
  (lp E p).eval₂ (Int.castRingHom ℂ) (basePow p s)

lemma res_card (p : Nat.Primes) : Nat.card (IsLocalRing.ResidueField (PadicInt p.val)) = p.val :=
  (Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod _)


private lemma quad {p a : ℝ} {z : ℂ} (hp : 1 < p) (ha : |a| ≤ p) (hz : ‖z‖ ≤ p⁻¹) :
    1 - (a:ℂ)*z + p*z^2 ≠ 0 := by
  intro e
  have hr := congrArg Complex.re e
  have hi := congrArg Complex.im e
  simp [pow_two] at hr hi
  have h₁ := Complex.abs_re_le_norm z
  by_cases him : z.im = 0
  · rw [him] at hr
    have hzre : |z.re| ≤ p⁻¹ := h₁.trans hz
    have hprod : a * z.re ≤ 1 := by
      have h0 : |a| * |z.re| ≤ p * p⁻¹ := mul_le_mul ha hzre (abs_nonneg _) (by linarith)
      rw [mul_inv_cancel₀ (by linarith)] at h0
      exact (le_abs_self _).trans (by rwa [abs_mul])
    have hz0 : z.re ≠ 0 := by intro h0; rw [h0] at hr; norm_num at hr
    have hsq : 0 < p * (z.re * z.re) := mul_pos (by linarith) (mul_self_pos.mpr hz0)
    linarith
  have hr' : 2*p*z.re = a := mul_right_cancel₀ him (by linarith)
  have hs : ‖z‖^2 = z.re*z.re + z.im*z.im := by rw [Complex.sq_norm]; rfl
  have hnorm : p*‖z‖^2 = 1 := by rw [← hr'] at hr; nlinarith
  have hle : p*‖z‖ ≤ 1 := by
    rw [← mul_inv_cancel₀ (show p ≠ 0 by linarith)]
    exact mul_le_mul_of_nonneg_left hz (by linarith)
  have : ‖z‖ < 1 := hz.trans_lt (inv_lt_one_of_one_lt₀ hp)
  rw [sq, ← mul_assoc] at hnorm
  exact (not_le_of_gt this) (hnorm ▸ (mul_le_of_le_one_left (norm_nonneg _) hle))


lemma den_ne (E : WeierstrassCurve ℚ) (p : Nat.Primes) {s : ℂ} (hs : 1 ≤ s.re) :
    den E p s ≠ 0 := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hz : ‖basePow p s‖ ≤ (p.val : ℝ)⁻¹ := by
    rw [basePow, Complex.norm_natCast_cpow_of_pos p.property.pos, Complex.neg_re, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp.le (neg_le_neg hs)
  have hz1 := hz.trans_lt (inv_lt_one_of_one_lt₀ hp)
  unfold den lp WeierstrassCurve.localPolynomial
  rw [res_card]
  split
  · let W := ((E.baseChange (Padic p.val)).minimal (PadicInt p.val)).reduction (PadicInt p.val)
    have : Finite (IsLocalRing.ResidueField (PadicInt p.val)) :=
      Nat.finite_of_card_ne_zero ((res_card p).symm ▸ p.property.ne_zero)
    have h := VC.point_card_bound W
    rw [res_card] at h
    have ha : |(p.val : ℝ) + 1 - Nat.card W.toAffine.Point| ≤ p.val := by
      have h1 : (1 : ℝ) ≤ Nat.card W.toAffine.Point := by exact_mod_cast h.1
      have h2 : (Nat.card W.toAffine.Point : ℝ) ≤ 2 * p.val + 1 := by exact_mod_cast h.2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    simpa [W, eval₂_mul] using quad hp ha hz

  · split
    · rw [eval₂_sub, eval₂_one, eval₂_X]
      intro h
      rw [← sub_eq_zero.mp h] at hz1
      simp at hz1
    split
    · rw [eval₂_add, eval₂_one, eval₂_X]
      intro h
      rw [eq_neg_of_add_eq_zero_right h] at hz1
      simp at hz1
    · simp

lemma basePow_eq (p : Nat.Primes) (s : ℂ) :
    basePow p s = Complex.exp ((Real.log p.val : ℂ) * -s) := by
  rw [basePow, Complex.cpow_def_of_ne_zero (by exact_mod_cast p.property.ne_zero),
    Complex.ofReal_log (by positivity), Complex.ofReal_natCast]

lemma localFactor_reg (E : WeierstrassCurve ℚ) (p : Nat.Primes) {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (fun z => localFactor E z p) s ∧ localFactor E s p ≠ 0 := by
  refine ⟨AnalyticAt.inv ?_ (den_ne E p hs), inv_ne_zero (den_ne E p hs)⟩
  change AnalyticAt ℂ (den E p) s
  rw [show den E p = fun z => _ from funext (den.eq_def E p)]
  simp_rw [eval₂_eq_eval_map, basePow_eq]
  exact Differentiable.analyticAt (by fun_prop) _


def Nice (E : WeierstrassCurve ℚ) (p : Nat.Primes) (θ : ℝ) : Prop :=
  ∀ s, den E p s =
    1 - ((2 * Real.sqrt p.val * Real.cos θ : ℝ) : ℂ) * basePow p s + p.val * (basePow p s)^2

end OAI.NumberTheory.RankCircuits.HW
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Analytic.HW.Model -/
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW

open WeierstrassCurve Filter

local instance (p : Nat.Primes) : Fact p.val.Prime := pFact p

private lemma clear_denom (x y : ℚ) :
    ∃ (u : ℚˣ) (a b : ℤ), u^4 * x = a ∧ u^6 * y = b := by
  refine ⟨Units.mk0 (x.den * (y.den : ℚ)) (by positivity),
    x.den^3 * y.den^4 * x.num, x.den^6 * y.den^5 * y.num, ?_, ?_⟩
  all_goals
    rw [Units.val_mk0]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring


theorem exists_short (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (W : WeierstrassCurve ℤ), EC.Admissible W ∧
      ∃ c : VariableChange ℚ, c • E = W.map (Int.castRingHom ℚ) := by
  let : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)
  let : Invertible (3:ℚ) := invertibleOfNonzero (by norm_num)
  obtain ⟨c, hc⟩ := E.exists_variableChange_isShortNF
  obtain ⟨u, a, b, ha, hb⟩ := clear_denom (c • E).a₄ (c • E).a₆
  let s : VariableChange ℚ := ⟨u⁻¹,0,0,0⟩
  let W := EC.shortCurve a b
  have e : (s * c) • E = W.map (Int.castRingHom ℚ) := by
    rw [mul_smul]
    generalize h : c • E = F at *
    ext <;> simp [variableChange_def, W, EC.shortCurve, s,
      a₂_of_isShortNF, ha, hb]
  refine ⟨W, ⟨rfl, rfl, rfl, fun h => ?_⟩, _, e⟩
  exact ((s*c) • E).isUnit_Δ.ne_zero (by rw [e, map_Δ, h, map_zero])


lemma eventually_large (n : ℕ) : ∀ᶠ p : Nat.Primes in cofinite, n < p.val :=
  (Set.finite_Iic n).preimage Subtype.val_injective.injOn |>.subset
    (fun p hp => show p.val ≤ n from not_lt.mp hp)

private lemma eventually_unit (n : ℤ) (hn : n ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, IsUnit (n : PadicInt p.val) := by
  filter_upwards [eventually_large n.natAbs] with p hp
  rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
  intro he
  have h := congrArg PadicInt.residueField he
  rw [map_intCast, map_intCast, map_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
    (by simpa using Int.natAbs_dvd_natAbs.mpr h))


open Polynomial in
theorem eventually_lp {E : WeierstrassCurve ℚ} {W : WeierstrassCurve ℤ} (hW : W.Δ ≠ 0)
    (c : VariableChange ℚ) (e : c • E = W.map (Int.castRingHom ℚ)) :
    ∀ᶠ p in cofinite, lp E p =
      1 - C (EC.curveTrace W p) * X + C (p.val : ℤ) * X^2 := by
  filter_upwards [eventually_unit _ hW, eventually_unit 2 (by decide), eventually_unit 3 (by decide)]
    with p h h₂ h₃
  norm_num at h₂ h₃
  let V := W.map (Int.castRingHom (PadicInt p.val))
  have : V.IsElliptic := by simpa [V, isElliptic_iff] using h
  obtain ⟨hg,he⟩ := VC.reduction_card h₂ h₃ V (E.baseChange (Padic p.val))
    (c.map (algebraMap _ _)) (by
      rw [baseChange, map_variableChange, e, WeierstrassCurve.map_map]
      unfold V
      rw [WeierstrassCurve.map_map, Subsingleton.elim (RingHom.comp _ _) (RingHom.comp _ _)])
  rw [lp, WeierstrassCurve.localPolynomial, ite_eq_left hg, he, res_card,
    VC.point_card_congr PadicInt.residueField]
  unfold V EC.curveTrace
  rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map,
    Subsingleton.elim (RingHom.comp _ _) (Int.castRingHom _)]


theorem exists_env (hec : EC.Existence) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (r : ℕ) (hr : (r : Cardinal) ≤ pointRank E) :
    ∃ e : EC.Env, (r = 0 ∨ (r = e.r ∧ e.Untwisted)) ∧
      ∀ᶠ p in cofinite, Nice E p (e.angle p) ∧
        ∃ a : ℤ, 2 * Real.sqrt p.val * Real.cos (e.angle p) = a := by
  obtain ⟨W,hW,c,hc⟩ := exists_short E
  have hle : (r : Cardinal) ≤ pointRank (W.map (Int.castRingHom ℚ)) := by
    rwa [← hc, pointRank, (VC.equiv E c).toIntLinearEquiv.rank_eq]
  obtain ⟨P,hP⟩ := Module.le_rank_iff.mp hle
  obtain ⟨e,he⟩ := hec W hW r P hP
  refine ⟨e,he.rank_or,?_⟩
  have hcof : ∀ᶠ p in cofinite, p ∉ e.bad :=
    e.bad.finite_toSet.subset (fun _ h => not_not.mp h)
  filter_upwards [eventually_lp hW.2.2.2 c hc, hcof] with p hp hp'
  refine ⟨fun s => ?_, _, he.cos p hp'⟩
  rw [he.cos p hp', den, hp]
  rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  simp [Polynomial.eval₂_mul]

end OAI.NumberTheory.RankCircuits.HW
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Pier -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open WeierstrassCurve
variable {q : Nat.Primes}
variable {E : WeierstrassCurve ℚ} {W : WeierstrassCurve ℤ_[q]}

abbrev shoal (W : WeierstrassCurve ℤ_[q]) := W.map PadicInt.toZMod
abbrev pond (W : WeierstrassCurve ℤ_[q]) := W.map (algebraMap _ ℚ_[q])


def Tight (W : WeierstrassCurve ℤ_[q]) :=
  ∀ c : VariableChange ℚ_[q], (c.u : ℚ_[q]) = q.val →
    ¬ WeierstrassCurve.IsIntegral ℤ_[q] (c • pond W)

def Hosts (E : WeierstrassCurve ℚ) (W : WeierstrassCurve ℤ_[q]) :=
  ∃ c : VariableChange ℚ_[q], c • spread E ℚ_[q] = pond W

lemma Hosts.elliptic [E.IsElliptic] (h : Hosts E W) : (pond W).IsElliptic := by
  obtain ⟨c,e⟩ := h
  rw [← e]; infer_instance

lemma Hosts.act (h : Hosts E W) (c : VariableChange ℤ_[q]) : Hosts E (c • W) := by
  obtain ⟨d,e⟩ := h
  refine ⟨c.map (algebraMap _ _) * d, ?_⟩
  rw [mul_smul,e,pond,map_variableChange]

lemma Tight.act (h : Tight W) (c : VariableChange ℤ_[q]) (hc : c.u = 1) :
    Tight (c • W) := by
  intro d hd
  rw [pond,← map_variableChange,← mul_smul]
  exact h _ (by simp [VariableChange.mul_def,VariableChange.map,hc,hd])


def Shape (W : WeierstrassCurve ℤ_[q]) (g : Prop) (a : ℤ) :=
  ((shoal W).IsElliptic ∧ g ∧ a = echo (shoal W)) ∨
  (Hinge (shoal W) ∧ (shoal W).c₄ ≠ 0 ∧ ¬g ∧ a = pitch (shoal W)) ∨
  (Flat (shoal W) ∧ ¬g ∧ a = 0)

def Pier (E : WeierstrassCurve ℚ) (q : Nat.Primes) (g : Prop) (a : ℤ) :=
  ∃ W : WeierstrassCurve ℤ_[q], Hosts E W ∧ Tight W ∧ Shape W g a

namespace Pier

lemma bad {g a} (h : Pier E q g a) (hg : ¬g) : |a| ≤ 1 := by
  obtain ⟨W,-,-,hs⟩ := h
  rcases hs with ⟨-,e,-⟩ | ⟨-,-,-,rfl⟩ | ⟨-,-,rfl⟩
  · exact (hg e).elim
  · unfold pitch; split <;> decide
  · decide

lemma hasse {g a} (h : Pier E q g a) : a^2 ≤ 4 * (q.val : ℤ) := by
  by_cases hg : g
  · obtain ⟨W,-,-,hs⟩ := h
    rcases hs with ⟨he,-,rfl⟩ | ⟨-,-,hn,-⟩ | ⟨-,hn,-⟩
    · exact echo_hasse _
    · exact (hn hg).elim
    · exact (hn hg).elim
  · have hq : (1:ℤ) < q.val := by exact_mod_cast q.prop.one_lt
    nlinarith [abs_le.mp (bad h hg)]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

private lemma valq : valuation ℚ_[q] (maximalIdeal ℤ_[q]) q.val < 1 := by
  have h : (q.val : ℤ_[q]) ∈ IsLocalRing.maximalIdeal ℤ_[q] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span rfl
  rw [← map_natCast (algebraMap ℤ_[q] ℚ_[q])]
  exact (valuation_lt_one_iff_mem _ _).mpr h

private lemma tight (D : WeierstrassCurve ℚ_[q]) [D.IsElliptic] [D.IsMinimal ℤ_[q]] :
    Tight (D.integralModel ℤ_[q]) := by
  intro c hc
  have e : pond (D.integralModel ℤ_[q]) = D := D.baseChange_integralModel_eq _
  rw [e]
  intro hi
  have hmax : (valuation_Δ_aux ℤ_[q] (c • D)).val ≤
      (valuation_Δ_aux ℤ_[q] ((1 : VariableChange ℚ_[q]) • D)).val :=
    (IsMinimal.val_Δ_maximal (W := D)).le hi
  rw [one_smul,valuation_Δ_aux_eq_of_isIntegral,valuation_Δ_aux_eq_of_isIntegral,
    variableChange_Δ,map_mul,map_pow,Units.val_inv_eq_inv_val,map_inv₀,hc] at hmax
  let v := valuation ℚ_[q] (maximalIdeal ℤ_[q])
  have hv : 0 < v D.Δ := pos_iff_ne_zero.mpr ((map_ne_zero v).mpr D.isUnit_Δ.ne_zero)
  have hq : 0 < v q.val := pos_iff_ne_zero.mpr
    ((map_ne_zero v).mpr (Nat.cast_ne_zero.mpr q.prop.ne_zero))
  have hs : 1 < (v q.val)⁻¹ ^ 12 :=
    one_lt_pow₀ ((one_lt_inv₀ hq).mpr valq) (by decide)
  exact (lt_mul_of_one_lt_left hv hs).not_ge hmax

section
variable (D : WeierstrassCurve ℚ_[q]) [D.IsMinimal ℤ_[q]]

private lemma reduce :
    (D.reduction ℤ_[q]).map PadicInt.residueField.toRingHom = (shoal (integralModel ℤ_[q] D)) := by
  rw [reduction,WeierstrassCurve.map_map,← PadicInt.toZMod_eq_residueField_comp_residue]

private lemma cardD :
    Nat.card (D.reduction ℤ_[q]).toAffine.Point = Nat.card (Pt (shoal (integralModel ℤ_[q] D))) := by
  rw [HW.VC.point_card_congr PadicInt.residueField,reduce]
  rfl

private lemma good : D.HasGoodReduction ℤ_[q] ↔ ((shoal (integralModel ℤ_[q] D))).IsElliptic := by
  rw [hasGoodReduction_iff_isElliptic_reduction,← reduce,isElliptic_iff,isElliptic_iff,
    map_Δ,isUnit_iff_ne_zero,isUnit_iff_ne_zero,map_ne_zero]

private lemma cval :
    valuation ℚ_[q] (maximalIdeal ℤ_[q]) D.c₄ = 1 ↔ ((shoal (integralModel ℤ_[q] D))).c₄ ≠ 0 := by
  rw [← integralModel_c₄_eq ℤ_[q] D,valuation_eq_one_iff_notMem,
    ← reduce,map_c₄,map_ne_zero,reduction,map_c₄,Ne,IsLocalRing.residue_eq_zero_iff]
  rfl

private lemma mult (hn : ¬D.HasGoodReduction ℤ_[q]) :
    D.HasMultiplicativeReduction ℤ_[q] ↔ ((shoal (integralModel ℤ_[q] D))).c₄ ≠ 0 := by
  rw [← cval]
  rcases D.hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction ℤ_[q] with
    h|h|h
  · exact (hn h).elim
  · exact iff_of_true h h.multiplicativeReduction
  · exact ⟨fun m => m.multiplicativeReduction,fun e => (h.additiveReduction.ne e).elim⟩

private lemma split_test (hm : D.HasMultiplicativeReduction ℤ_[q]) :
    D.HasSplitMultiplicativeReduction ℤ_[q] ↔ (fork (shoal (integralModel ℤ_[q] D))).Splits := by
  have t : D.HasSplitMultiplicativeReduction ℤ_[q] ↔
      (fork (D.reduction ℤ_[q])).Splits := by
    rw [reduction,← fork_map]
    exact ⟨fun h => h.splitMultiplicativeReduction,fun h => ⟨h⟩⟩
  rw [t,← reduce,← fork_map]
  constructor
  · exact fun h => h.map _
  · intro h
    have h' := h.map PadicInt.residueField.symm.toRingHom
    rwa [Polynomial.map_map,
      show RingHom.comp _ _ = RingHom.id _ from DFunLike.ext _ _
        (fun x => PadicInt.residueField.symm_apply_apply x),
      Polynomial.map_id] at h'

end

private lemma lift (x : ZMod q.val) : ∃ x' : ℤ_[q], PadicInt.toZMod x' = x :=
  ⟨x.val, (map_natCast _ _).trans (ZMod.natCast_zmod_val _)⟩

open scoped Classical in
private lemma bad_shape (hh : Hosts E W) (ht : Tight W) (hd : (shoal W).Δ = 0) :
    Pier E q False
      (if (shoal W).c₄ = 0 then 0 else if (fork (shoal W)).Splits then 1 else -1) := by
  obtain ⟨x,y,h⟩ := Hinge.locate _ hd
  obtain ⟨r,hr⟩ := lift x
  obtain ⟨t,ht'⟩ := lift y
  let W' := move W r t
  have hh' : Hosts E W' := hh.act _
  have hu : Tight W' := ht.act _ rfl
  have e : shoal W' = move (shoal W) x y := by
    rw [shoal,map_move,hr,ht']
  split
  next hc =>
    obtain ⟨a,ha⟩ := h.can_flatten (by rw [move_c₄,hc])
    obtain ⟨s,hs⟩ := lift a
    refine ⟨leanBy W' s,hh'.act _,hu.act _ rfl,.inr (.inr ⟨?_,id,rfl⟩)⟩
    rw [shoal,map_leanBy,hs]
    change Flat (leanBy (shoal W') a)
    rwa [e]
  next hc =>
    refine ⟨W',hh',hu,.inr (.inl ?_)⟩
    rw [e, move_c₄]
    exact ⟨h,hc,id, if_congr (h.fork_splits hc) rfl rfl⟩

open Polynomial
open scoped Classical

private lemma shape_at (E : WeierstrassCurve ℚ) [E.IsElliptic] (q : Nat.Primes) :
    ∃ g a, Pier E q g a ∧
      HW.lp E q = 1 - C a * X + C (if g then (q.val : ℤ) else 0) * X^2 := by
  let D := (E.baseChange ℚ_[q]).minimal ℤ_[q]
  let W := integralModel ℤ_[q] D
  have : D.IsElliptic := by unfold D minimal baseChange; infer_instance
  have ht : Tight W := tight D
  have eh : spread E ℚ_[q] = E.baseChange ℚ_[q] :=
    congrArg E.map (Subsingleton.elim ..)
  have hh : Hosts E W :=
    ⟨(exists_isMinimal ℤ_[q] (E.baseChange ℚ_[q])).choose, by
      rw [eh]
      exact (D.baseChange_integralModel_eq _).symm⟩
  rw [HW.lp,localPolynomial,HW.res_card]
  by_cases hg : D.HasGoodReduction ℤ_[q]
  · refine ⟨True,echo (shoal W), ⟨W,hh,ht,.inl ⟨(good D).mp hg,trivial,rfl⟩⟩,?_⟩
    rw [ite_eq_left hg,cardD,ite_eq_left trivial]
    rfl
  have hd : (shoal W).Δ = 0 :=
    of_not_not (fun h => hg ((good D).mpr
      ((shoal W).isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr h))))
  refine ⟨False,_,bad_shape hh ht hd, ?_⟩
  rw [ite_eq_right hg,ite_eq_right id,map_zero,zero_mul,add_zero]
  by_cases hc : (shoal W).c₄ = 0
  · have nm : ¬D.HasMultiplicativeReduction ℤ_[q] := (mult D hg).not.mpr (not_not.mpr hc)
    have ns : ¬D.HasSplitMultiplicativeReduction ℤ_[q] := fun _ => nm inferInstance
    rw [ite_eq_left hc,map_zero,zero_mul,sub_zero,ite_eq_right ns,ite_eq_right nm]
  have hm := (mult D hg).mpr hc
  rw [ite_eq_right hc,ite_eq_left hm]
  by_cases hs : (fork (shoal W)).Splits
  · rw [ite_eq_left hs,ite_eq_left ((split_test D hm).mpr hs),map_one,one_mul]
  · rw [ite_eq_right hs,ite_eq_right ((split_test D hm).not.mpr hs),map_neg,map_one,
      neg_mul,one_mul,sub_neg_eq_add]

private lemma coeff_quad (a b : ℤ) :
    (1 - C a * X + C b * X^2).coeff 2 = b := by
  norm_num only [coeff_add,coeff_sub,coeff_C_mul,coeff_one,coeff_X,coeff_X_pow]
  simp

open Filter in
theorem exists_atlas (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ A : Classic.Atlas,
      (∀ q, Pier E q (A.good q) (A.trace q)) ∧
      ∀ q : Nat.Primes, (E.baseChange ℚ_[q]).localPolynomial ℤ_[q] = A.poly q := by
  choose g a h e using shape_at E
  have ho : ∀ᶠ q in cofinite, g q := by
    obtain ⟨W,hw,c,he⟩ := HW.exists_short E
    filter_upwards [HW.eventually_lp hw.2.2.2 c he] with q hq
    have hc := congrArg (fun f : ℤ[X] => f.coeff 2) ((e q).symm.trans hq)
    rw [coeff_quad, coeff_quad] at hc
    by_contra hn
    rw [ite_eq_right hn] at hc
    exact (Nat.cast_ne_zero.mpr q.prop.ne_zero) hc.symm
  exact ⟨⟨g,a,ho,fun q => hasse (h q),fun q => bad (h q)⟩,h,e⟩

end Pier
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Gulf -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal Matrix WeierstrassCurve

variable {p q : Nat.Primes} {E : WeierstrassCurve ℚ} {W : WeierstrassCurve ℤ_[q]} {V : GRep p}

abbrev gulf (W : WeierstrassCurve ℤ_[q]) := W.map (algebraMap _ (QL q))
abbrev isle (W : WeierstrassCurve ℤ_[q]) := island (shoal W) (kL q)

lemma sub_bound {x y : QL q} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x-y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx (by rwa [norm_neg]))


def spray (q : Nat.Primes) : Lagoon (QL q) (kL q) where
  Res x a := ‖x‖ ≤ 1 ∧ small q x = a
  unique' h h' := h.2.symm.trans h'.2
  one := by simp
  sub' := by
    rintro x y a b ⟨hx,rfl⟩ ⟨hy,rfl⟩
    exact ⟨sub_bound hx hy, small_sub q hx hy⟩
  mul' := by
    rintro x y a b ⟨hx,rfl⟩ ⟨hy,rfl⟩
    exact ⟨by rw [norm_mul]; exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (norm_nonneg _) hy, small_mul q hx hy⟩
  huge_inv {x} h := by
    have hx : 1 < ‖x‖ := lt_of_not_ge (fun h' => h ⟨_,h',rfl⟩)
    have hi : ‖x⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hx
    exact ⟨hi.le,(small_zero_iff q hi.le).mpr hi⟩

lemma spray_zero {x} : (spray q).Res x 0 ↔ ‖x‖ < 1 :=
  ⟨fun h => (small_zero_iff q h.1).mp h.2,
   fun h => ⟨h.le,(small_zero_iff q h.le).mpr h⟩⟩

lemma spray_bdd {x} : (spray q).Bdd x ↔ ‖x‖ ≤ 1 :=
  ⟨fun ⟨_,h⟩ => h.1,fun h => ⟨_,h,rfl⟩⟩

lemma sea (W : WeierstrassCurve ℤ_[q]) : (spray q).Coast (gulf W) (isle W) := by
  rw [isle,island,shoal,WeierstrassCurve.map_map]
  apply Lagoon.Coast.of_map
  intro x
  refine ⟨bound_intQL q x, ?_⟩
  rw [RingHom.comp_apply,small_int,
    show surf q (kL q) = algebraMap _ _ from Subsingleton.elim ..]

lemma pond_gulf (W : WeierstrassCurve ℤ_[q]) :
    (pond W).map (algebraMap _ (QL q)) = gulf W := by
  rw [pond,gulf,WeierstrassCurve.map_map,
    ← IsScalarTower.algebraMap_eq ℤ_[q] ℚ_[q] (QL q)]

lemma Hosts.gulf_elliptic [E.IsElliptic] (h : Hosts E W) : (gulf W).IsElliptic := by
  have := h.elliptic
  rw [← pond_gulf]; infer_instance

private lemma gulf_comm (g : GLoc q) :
    RingHom.comp (g : QL q →+* QL q) (algebraMap ℚ_[q] (QL q)) = algebraMap _ _ :=
  DFunLike.ext _ _ g.commutes

lemma gulf_action_ok (g : GLoc q) : (gulf W).map (g : QL q →+* QL q) = gulf W := by
  rw [← pond_gulf,WeierstrassCurve.map_map,gulf_comm]


def ride (g : GLoc q) : Pt (gulf W) →+ Pt (gulf W) := Pt.map _ (gulf_action_ok g)

variable {P Q : Pt (gulf W)} {P' : Pt (isle W)}

@[simp] lemma ride_zero_iff (g : GLoc q) : ride g P = 0 ↔ P = 0 := Pt.map_eq_zero ..

@[simp] lemma ride_x (g : GLoc q) : (ride g P).x = g P.x := Pt.x_map ..
@[simp] lemma ride_y (g : GLoc q) : (ride g P).y = g P.y := Pt.y_map ..
@[simp] lemma ride_dy (g : GLoc q) : (ride g P).dy = g P.dy := Pt.dy_map ..

lemma ride_mul (g h : GLoc q) (P : Pt (gulf W)) :
    ride (g*h) P = ride g (ride h P) := by
  apply Pt.ext <;> simp

lemma spec_frob (h : (spray q).Spec P P') :
    (spray q).Spec (ride (frob q) P) (Island.fr _ _ P') := by
  apply h.map
  rintro x _ ⟨hx,rfl⟩
  exact ⟨(norm_gloc _ x).le.trans hx,small_frob q x⟩

lemma spec_inertia {g : GLoc q} (hg : g ∈ inertia q) (h : (spray q).Spec P P') :
    (spray q).Spec (ride g P) P' := by
  let i := RingHom.id (kL q)
  have hi : (isle W).map i = isle W := by ext <;> rfl
  have he : Pt.map i hi P' = P' := by apply Pt.ext <;> simp [i]
  rw [← he]
  apply h.map
  rintro x _ ⟨hx,rfl⟩
  exact ⟨(norm_gloc _ x).le.trans hx,small_inertia q hg x⟩

abbrev coast (W : WeierstrassCurve ℤ_[q]) := (sea W).shore

lemma coast_frob (h : P ∈ coast W) : ride (frob q) P ∈ coast W := by
  obtain ⟨_,h⟩ := h
  exact ⟨_,spec_frob h⟩

abbrev fro (q : Nat.Primes) (V : GRep p) := V.rho (loc q (frob q))


structure Buoy (W : WeierstrassCurve ℤ_[q]) (V : GRep p)
    extends Mesh p (Pt (gulf W)) where
  large : 2 < p.val
  ne : q ≠ p
  action (g : GLoc q) (k v) : ride g (node k v) = node k (V.rho (loc q g) *ᵥ v)

private abbrev actG (g : GLoc q) := Pt.act (A := E) (g : QL q →+* QL q)

private lemma link [E.IsElliptic] (h : Hosts E W) :
    ∃ f : Pt (spread E QB) →+ Pt (gulf W), Function.Injective f ∧
      ∀ (g : GLoc q) (P), ride g (f P) = f (Pt.act (loc q g : QB →+* QB) P) := by
  obtain ⟨c,hc⟩ := h
  let d := c.map (algebraMap _ (QL q))
  have hd : d • spread E (QL q) = gulf W := by
    rw [← pond_gulf, ← hc, ← map_variableChange, spread_map]
  let e := Pt.change d hd
  have pass (g : GLoc q) (P) : ride g (e P) = e (actG g P) := by
    apply Pt.map_change
    unfold d
    rw [VariableChange.map_map,gulf_comm]
  refine ⟨e.toAddMonoidHom.comp (Pt.act (via q)), e.injective.comp (Pt.act_injective _),
    fun g P => ?_⟩
  change ride g (e (Pt.act (via q) P)) = e (Pt.act (via q) (Pt.act (loc q g) P))
  rw [pass]
  apply congrArg e
  unfold actG
  rw [Pt.act_act,Pt.act_act]
  congr 2
  exact DFunLike.ext _ _ (fun x => (via_loc q g x).symm)

lemma Realizes.buoy [Geometry] [E.IsElliptic] (r : Realizes E V) (h : Hosts E W)
    (hp : 2 < p.val) (hn : q ≠ p) : Nonempty (Buoy W V) := by
  obtain ⟨f,hf,ha⟩ := link h
  obtain ⟨r⟩ := r
  have := h.gulf_elliptic
  refine ⟨⟨r.push (Geometry.fibrous _) (Geometry.fibrous _) f hf,hp,hn,fun g k v => ?_⟩⟩
  exact (ha g _).trans (congrArg f (r.action _ k v))

namespace Buoy
variable (b : Buoy W V)
include b

lemma probe : Probe q (fro q V) := ⟨b.ne,(V.det _).trans (cycl_frob b.ne.symm)⟩

lemma ink (k : ℕ) : (((p.val ^ k : ℕ)) : kL q) ≠ 0 := by
  rw [Nat.cast_pow]
  exact pow_ne_zero k ((CharP.cast_eq_zero_iff _ q.val _).not.mpr
    (fun h => b.ne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp h))))

lemma odd_pow (k : ℕ) : Odd (p.val ^ k) :=
  (p.prop.odd_of_ne_two b.large.ne').pow

end Buoy
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Calm -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal Matrix WeierstrassCurve

variable {p q : Nat.Primes} {E : WeierstrassCurve ℚ} {W : WeierstrassCurve ℤ_[q]} {V : GRep p}

variable {P Q : Pt (gulf W)}

def Still (x : QL q) := ∀ g ∈ inertia q, g x = x

def Quiet (P : Pt (gulf W)) := ∀ g ∈ inertia q, ride g P = P

lemma Quiet.x (h : Quiet P) : Still P.x :=
  fun g hg => by rw [← ride_x,h g hg]
lemma Quiet.y (h : Quiet P) : Still P.y :=
  fun g hg => by rw [← ride_y,h g hg]
lemma Quiet.dy (h : Quiet P) : Still P.dy :=
  fun g hg => by rw [← ride_dy,h g hg]

lemma Quiet.act (h : Quiet P) (g : GLoc q) : Quiet (ride g P) := by
  intro s hs
  rw [← ride_mul, show s*g = g*(g⁻¹*s*g) by rw [← mul_assoc,mul_inv_cancel_left],
    ride_mul,h _ ((inferInstance : (inertia q).Normal).conj_mem' _ hs g)]

lemma Quiet.chord (hp : Quiet P) (hq : Quiet Q) {m} (h : Pt.Chord P Q m) : Still m := by
  intro g hg
  by_cases hx : P.x = Q.x
  · obtain rfl := h.eq_of_x hx
    have hx : g P.dx = P.dx := by
      have e (a : ℤ_[q]) : g (algebraMap ℤ_[q] (QL q) a) = algebraMap ℤ_[q] (QL q) a := by
        rw [IsScalarTower.algebraMap_eq ℤ_[q] ℚ_[q] (QL q),RingHom.comp_apply,g.commutes]
      simp only [Pt.dx,map_sub,map_mul,map_add,map_ofNat,map_pow,
        hp.x g hg,hp.y g hg,gulf,map_a₁,map_a₂,map_a₄,e]
    apply mul_right_cancel₀ ((Pt.dy_eq_zero_iff h.left).not.mpr h.ne)
    rw [h.tangent_eq, ← hx, ← h.tangent_eq,map_mul,hp.dy g hg]
  · apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
    have e := congrArg g h.through
    rw [map_mul,map_sub,map_sub,hp.x g hg,hp.y g hg,hq.x g hg,hq.y g hg] at e
    rw [e,h.through]


def sprayTor (p : Nat.Primes) (W : WeierstrassCurve ℤ_[q]) : AddSubgroup (Pt (gulf W)) where
        carrier := {P | ∃ k : ℕ, (p.val^k : ℕ) • P = 0}
        zero_mem' := ⟨0,smul_zero _⟩
  /- -/ add_mem' := by
          rintro P Q ⟨k,hk⟩ ⟨l,hl⟩
          exact ⟨l+k,by rw [pow_add,smul_add,mul_smul,hk,smul_zero,
            zero_add,mul_comm,mul_smul,hl,smul_zero]⟩
        neg_mem' := by
          rintro P ⟨k,hk⟩
          exact ⟨k,by rw [smul_neg,hk,neg_zero]⟩

lemma ride_tor (h : P ∈ sprayTor p W) (g : GLoc q) : ride g P ∈ sprayTor p W :=
  let ⟨k,hk⟩ := h
  ⟨k,by rw [← map_nsmul,hk,map_zero]⟩


def cove (p : Nat.Primes) (W : WeierstrassCurve ℤ_[q]) : AddSubgroup (Pt (gulf W)) where
        carrier := {P | P ∈ sprayTor p W ∧ Quiet P}
        zero_mem' := ⟨AddSubgroup.zero_mem _,fun _ _ => map_zero _⟩
  /- -/ add_mem' h k := ⟨AddSubgroup.add_mem _ h.1 k.1,fun g hg =>
          by rw [map_add,h.2 g hg,k.2 g hg]⟩
        neg_mem' h := ⟨AddSubgroup.neg_mem _ h.1,fun g hg => by rw [map_neg,h.2 g hg]⟩

lemma ride_cove (h : P ∈ cove p W) (g : GLoc q) : ride g P ∈ cove p W :=
  ⟨ride_tor h.1 g,h.2.act g⟩

def FixedLane (q : Nat.Primes) (V : GRep p) (v : Lane p) :=
  ∀ g ∈ inertia q, V.rho (loc q g) *ᵥ v = v

lemma all_fixed_iff : (∀ v, FixedLane q V v) ↔ V.Ur q := by
  refine ⟨fun h g hg => ext_of_mulVec_single (fun _ => by rw [h _ g hg,one_mulVec]),
    fun h _ g hg => ?_⟩
  rw [h g hg,one_mulVec]

namespace Buoy
variable (b : Buoy W V)
include b

lemma twice_preimage (h : P ∈ sprayTor p W) :
    ∃ j : ℕ, j • (P+P) = P := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨n,hn⟩ := b.odd_pow k
  exact ⟨n+1,by rw [← two_nsmul,← mul_smul,
    show (n+1)*2 = p.val^k + 1 by omega,add_smul,hk,zero_add,one_smul]⟩

lemma twice_ne (h : P ∈ sprayTor p W) (hp : P ≠ 0) : P+P ≠ 0 := by
  intro he
  obtain ⟨_,hj⟩ := b.twice_preimage h
  exact hp (by rw [← hj,he,smul_zero])

lemma cove_half (h : P ∈ cove p W) : ∃ Q ∈ cove p W, Q+Q = P := by
  obtain ⟨j,hj⟩ := b.twice_preimage h.1
  exact ⟨_,(cove p W).nsmul_mem h j, (smul_add j P P).symm.trans hj⟩

lemma node_tor (k v) : b.node k v ∈ sprayTor p W := ⟨k,b.kill k v⟩

lemma node_cove {v} (h : FixedLane q V v) (k) : b.node k v ∈ cove p W :=
  ⟨b.node_tor k v,fun g hg => by rw [b.action,h g hg]⟩

lemma infinite_cove (h : V.HasInv q) : (cove p W : Set (Pt (gulf W))).Infinite := by
  obtain ⟨v,hv,hv'⟩ := h
  intro hf
  apply hv
  refine b.detect fun k => ?_
  rw [map_zero]
  exact b.finite_thread_zero (AddMonoidHom.id _) v (hf.subset
    (Set.range_subset_iff.mpr (b.node_cove hv'))) k


def Moored (v : Lane p) := ∀ k, b.node k v ∈ coast W

variable [(gulf W).IsElliptic]

lemma fixed {v} (hv : b.Moored v) : FixedLane q V v := by
  intro g hg
  apply b.detect
  intro k
  obtain ⟨P,hP⟩ := hv k
  apply (sea W).spec_inj (b.ink k) (b.kill ..) (b.kill ..) _ hP
  rw [← b.action]
  exact spec_inertia hg hP

omit b [(gulf W).IsElliptic] in
private lemma spec_zsmul {P' : Pt (isle W)} (h : (spray q).Spec P P') (n : ℤ) :
    (spray q).Spec (n • P) (n • P') := by
  rcases n with n|n
  · exact (sea W).spec_nsmul h n
  · exact (sea W).spec_neg ((sea W).spec_nsmul h (n+1))

lemma eigen (hh : Hinge (shoal W)) (hc : (shoal W).c₄ ≠ 0) {v} (hv : b.Moored v) :
    fro q V *ᵥ v = (q.val * (pitch (shoal W) : ℤ_[p])) • v := by
  apply b.detect
  intro k
  obtain ⟨P,hP⟩ := hv k
  refine (sea W).spec_inj (P' := Island.fr _ _ P) (b.ink k) (b.kill ..) (b.kill ..) ?_ ?_
  · rw [fro, ← b.action]; exact spec_frob hP
  · rw [hh.fr hc, show q.val * (pitch (shoal W) : ℤ_[p]) =
        ((q.val * pitch (shoal W) : ℤ) : ℤ_[p]) by simp,
      Int.cast_smul_eq_zsmul,map_zsmul]
    exact spec_zsmul hP _

end Buoy
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Depth -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal Matrix WeierstrassCurve

variable {p q : Nat.Primes} {E : WeierstrassCurve ℚ} {W : WeierstrassCurve ℤ_[q]} {V : GRep p}

variable {P Q : Pt (gulf W)}

variable {x y : QL q} {m n : ℕ}

def Low (n : ℕ) (x : QL q) := ‖x‖ ≤ ‖(q.val : QL q)‖ ^ n

lemma low_zero : Low n (0 : QL q) := by
  unfold Low; rw [norm_zero]; exact pow_nonneg (norm_nonneg _) _

lemma low_base : Low 0 x ↔ ‖x‖ ≤ 1 := by rw [Low,pow_zero]

lemma low_bdd : Low 0 x ↔ (spray q).Bdd x := by rw [low_base,spray_bdd]

lemma low_nat (j : ℕ) : Low 0 (j : QL q) := low_bdd.mpr ((spray q).bdd_natCast _)

lemma low_num (j : ℕ) [j.AtLeastTwo] : Low 0 (ofNat(j) : QL q) := low_nat j

namespace Low

lemma down (hx : Low n x) (h : m ≤ n) : Low m x :=
  le_trans hx (pow_le_pow_of_le_one (norm_nonneg _) (norm_p_lt_one q).le h)

lemma add (hx : Low n x) (hy : Low n y) : Low n (x+y) :=
  (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)

lemma sub (hx : Low n x) (hy : Low n y) : Low n (x-y) := sub_bound hx hy

lemma neg (hx : Low n x) : Low n (-x) := by rwa [Low,norm_neg]

lemma mul (hx : Low m x) (hy : Low n y) : Low (m+n) (x*y) := by
  rw [Low,norm_mul,pow_add]
  exact mul_le_mul hx hy (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)

lemma right (hx : Low m x) (hy : Low n y) : Low n (x*y) := (hx.mul hy).down (by omega)

lemma pow (hx : Low m x) (j : ℕ) : Low (m*j) (x^j) := by
  rw [Low,norm_pow,pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) hx _

end Low

lemma low_succ : Low (n+1) x ↔ Low n (x/(q.val : QL q)) := by
  rw [Low,Low,norm_div,div_le_iff₀ (norm_p_pos q),pow_succ]

lemma low_shift : Low n x ↔ ‖(q.val : QL q)⁻¹^n * x‖ ≤ 1 := by
  rw [Low,norm_mul,norm_pow,norm_inv,inv_pow,inv_mul_le_iff₀ (pow_pos (norm_p_pos q) _),mul_one]

lemma Still.low (hx : Still x) (hs : (spray q).Res x 0) : Low 1 x := by
  rw [Low,pow_one]
  exact unram_bound hx (spray_zero.mp hs)

lemma Still.approximate (hx : Still x) (hb : Low 0 x)
    (hf : Low n (frob q x - x)) :
    ∃ z : ℕ, Low n (x - (z : QL q)) := by
  induction n generalizing x with
  | zero => exact ⟨0,by simpa⟩
  | succ n ih =>
    have hn : ‖frob q x - x‖ < 1 := lt_of_le_of_lt hf
      (pow_lt_one₀ (norm_nonneg _) (norm_p_lt_one q) (Nat.succ_ne_zero n))
    obtain ⟨a,ha⟩ := (pow_fixed_iff (q := q) (kL q) (small q x)).mp
      (by rw [← small_frob]; exact small_of_close q hn)
    have hc : ‖x - (a.val : QL q)‖ < 1 := by
      rw [← small_eq_iff q (low_base.mp hb) (low_base.mp (low_nat _)),
        small_natCast,← ha,← map_natCast (surf q (kL q)), ZMod.natCast_zmod_val]
    have hs : Still (x - (a.val : QL q)) :=
      fun g hg => by rw [map_sub,hx g hg,map_natCast]
    have he := hs.low (spray_zero.mpr hc)
    obtain ⟨z,hz⟩ := ih (x := (x - (a.val : QL q))/(q.val : QL q))
      (fun g hg => by rw [map_div₀,hs g hg,map_natCast])
      (low_succ.mp he)
      (by rw [map_div₀,map_sub,map_natCast,map_natCast,← sub_div,sub_sub_sub_cancel_right]
          exact low_succ.mp hf)
    refine ⟨a.val + z*q.val, low_succ.mpr ?_⟩
    rwa [Nat.cast_add,Nat.cast_mul,← sub_sub,sub_div,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr q.prop.ne_zero)]

lemma Still.finite_band {r : ℝ} (hr : 0 < r) :
    (Set.image (fun x : QL q => ‖x‖) {x | Still x ∧ r ≤ ‖x‖ ∧ ‖x‖ ≤ 1}).Finite := by
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hr (norm_p_lt_one q)
  let f (n : ℤ) := ‖(q.val : QL q)‖ ^ n
  have hf : StrictAnti f := zpow_right_strictAnti₀ (norm_p_pos q) (norm_p_lt_one q)
  apply ((Set.finite_Ico 0 (N:ℤ)).image f).subset
  rintro _ ⟨x,⟨hx,h₁,h₂⟩,rfl⟩
  obtain ⟨n,hn⟩ := unram_zpow (norm_pos_iff.mp (hr.trans_le h₁)) hx
  change ‖x‖ = f n at hn
  have n0 : 0 ≤ n := by
    have : f n ≤ f 0 := by rw [← hn]; simpa [f]
    exact le_of_not_gt (fun e => this.not_gt (hf e))
  have nb : n < N := by
    have : f N < f n := by rw [← hn]; exact lt_of_lt_of_le (by simpa [f]) h₁
    exact lt_of_not_ge (fun e => this.not_ge (hf.antitone e))
  exact ⟨n,⟨n0,nb⟩,hn.symm⟩

lemma still_coord (a : ℤ_[q]) : Still (algebraMap _ (QL q) a) := by
  intro g _
  rw [IsScalarTower.algebraMap_eq ℤ_[q] ℚ_[q] (QL q),RingHom.comp_apply,g.commutes]

end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Ash -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal Matrix WeierstrassCurve

variable {p q : Nat.Primes} {E : WeierstrassCurve ℚ} {W : WeierstrassCurve ℤ_[q]} {V : GRep p}

variable {P Q : Pt (gulf W)}

abbrev Ash (P : Pt (gulf W)) := P ∉ coast W

lemma Ash.ne (h : Ash P) : P ≠ 0 := fun e => h (e.symm ▸ (coast W).zero_mem)

lemma Ash.neg (h : Ash P) : Ash (-P) := (coast W).neg_mem_iff.not.mpr h

namespace Hinge

lemma offshore {D : WeierstrassCurve (ZMod q.val)} (h : Hinge D) :
    Hinge (island D (kL q)) := (map_iff _).mpr h

variable (s : Hinge (shoal W))
include s

lemma ash (h : Ash P) : (spray q).Wet P 0 0 := by
  have hd : ¬(spray q).Disk P :=
    fun e => h ⟨0,Lagoon.spec_zero_iff.mpr e⟩
  obtain ⟨x,y,he⟩ := (sea W).exists_wet hd
  have eq := (sea W).equation_wet he
  by_cases hx : x = 0
  · rwa [hx,s.offshore.y_zero eq hx] at he
  have hn := s.offshore.smooth eq hx
  exact (h ⟨Pt.ofNS hn, .inr ⟨Pt.ofNS_ne _,he⟩⟩).elim

lemma ash_of (h : (spray q).Wet P 0 0) : Ash P := by
  rintro ⟨P',hp⟩
  have hn : P' ≠ 0 := hp.zero_iff.not.mpr h.not_disk
  exact s.offshore.x_ne hn ((hp.wet hn).x.unique h.x)

lemma ash_act (h : Ash P) (g : GLoc q) : Ash (ride g P) := by
  apply s.ash_of
  have he := s.ash h
  exact ⟨(ride_zero_iff g).not.mpr h.ne,
    by rw [ride_x,spray_zero,norm_gloc]; exact spray_zero.mp he.x,
    by rw [ride_y,spray_zero,norm_gloc]; exact spray_zero.mp he.y⟩

lemma ash_dy (h : Ash P) : (spray q).Res P.dy 0 := by
  rw [Pt.dy_eq_sub h.ne]
  simpa using (s.ash h).y.sub (s.ash h.neg).y

lemma ash_chord (hp : Ash P) (hq : Ash Q) (ha : Ash (P+Q)) {m}
    (c : Pt.Chord P Q m) : ∃ a, Root (isle W) a ∧ (spray q).Res m a := by
  have h₁ := (s.ash hp).x
  have h₂ := (s.ash hq).x
  have h₃ := (s.ash ha).x
  obtain ⟨a,hm⟩ := (sea W).slope_bdd c h₁.bdd h₂.bdd h₃.bdd
  have e := (spray q).transfer c.x_add h₃
    (((((hm.pow 2).add ((sea W).a₁.mul hm)).sub (sea W).a₂).sub h₁).sub h₂)
  rw [sub_zero,sub_zero] at e
  exact ⟨a,e.symm,hm⟩

end Hinge

lemma Buoy.ash_twice (b : Buoy W V) (ht : P ∈ sprayTor p W) (hp : Ash P) :
    Ash (P+P) := by
  obtain ⟨j,hj⟩ := b.twice_preimage ht
  exact fun h => hp (hj ▸ (coast W).nsmul_mem h j)

end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Node -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal Matrix WeierstrassCurve

variable {p q : Nat.Primes} {E : WeierstrassCurve ℚ} {W : WeierstrassCurve ℤ_[q]} {V : GRep p}

variable {P Q : Pt (gulf W)}

namespace Hinge


lemma separate (s : Hinge (shoal W)) (hc : (shoal W).c₄ ≠ 0)
    (hp : Ash P) (hq : Ash Q) (he : ‖P.dy‖ = ‖Q.dy‖) :
    P+Q ∈ coast W ∨ P-Q ∈ coast W := by
  by_contra! hf
  have hf₁ : Ash (P+Q) := hf.1
  have hf₂ : Ash (-P+Q) := by
    rw [show -P+Q = -(P-Q) by abel]; exact Ash.neg hf.2
  obtain ⟨m,c⟩ := Pt.exists_chord hp.ne hq.ne hf₁.ne
  obtain ⟨m',c'⟩ := Pt.exists_chord hp.neg.ne hq.ne hf₂.ne
  have hx : P.x - Q.x ≠ 0 := sub_ne_zero.mpr
    (fun e => hf₂.ne (by rw [c.eq_of_x e, neg_add_cancel]))
  have ht := c'.through
  rw [Pt.x_neg] at ht
  have u : P.dy = (m-m')*(P.x-Q.x) := by
    rw [Pt.dy_eq_sub hp.ne]; linear_combination ht - c.through
  have v : Q.dy = -((m+m'+(gulf W).a₁)*(P.x-Q.x)) := by
    rw [Pt.y_neg hp.ne] at ht
    rw [Pt.dy]; linear_combination ht + c.through
  rw [u,v,norm_neg,norm_mul,norm_mul] at he
  have ee := mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) he
  obtain ⟨a,ha,hm⟩ := s.ash_chord hp hq hf₁ c
  obtain ⟨a',ha',hm'⟩ := s.ash_chord hp.neg hq hf₂ c'
  have test {x y} (h : (spray q).Res x y) : y = 0 ↔ ‖x‖ < 1 :=
    (show y = 0 ↔ (spray q).Res x 0 from
      ⟨fun e => e ▸ h,fun h' => h.unique h'⟩).trans spray_zero
  have e : a-a' = 0 ↔ a+a'+(isle W).a₁ = 0 := by
    rw [test (hm.sub hm'), test ((hm.add hm').add (sea W).a₁),ee]
  have ea : a-a' = 0 := by
    rcases ha.alt ha' with e' | e'
    · exact sub_eq_zero.mpr e'
    · rw [e,e']; ring
  have ec : (isle W).c₄ = 0 :=
    (s.offshore.double_iff ha).mp (by linear_combination ea + e.mp ea)
  apply hc
  exact (map_eq_zero (surf q (kL q))).mp (by rwa [← map_c₄])

end Hinge

private lemma deep_disc (E : WeierstrassCurve (QL q)) {n : ℕ}
    (h1 : Low 0 E.a₁) (h2 : Low 0 E.a₂) (h3 : Low n E.a₃) (h4 : Low n E.a₄)
    (h6 : E.a₆ = 0) : Low n E.Δ := by
  have hb : Low 0 E.b₂ := (h1.pow 2).add ((low_num 4).mul h2)
  have hc : Low n E.b₄ := ((low_num 2).right h4).add (h1.right h3)
  have hd : Low n E.b₆ := by
    rw [b₆,h6,mul_zero,add_zero,sq]
    exact h3.right h3
  have he : Low n E.b₈ := by
    rw [b₈,h6,mul_zero,mul_zero,add_zero,zero_sub,sq E.a₃,sq E.a₄]
    exact (((h1.mul h3).right h4).neg.add (h2.right (h3.right h3))).sub (h4.right h4)
  rw [Δ]
  have hc3 := (hc.pow 3).down (m := n) (by omega)
  have hd2 := (hd.pow 2).down (m := n) (by omega)
  exact ((((hb.pow 2).neg.right he).sub ((low_num 8).right hc3)).sub
    ((low_num 27).right hd2)).add ((((low_num 9).mul hb).mul hc).right hd)

namespace Buoy

variable (b : Buoy W V) (s : Hinge (shoal W))
include b s

private lemma deep {n} (ht : P ∈ sprayTor p W) (hp : Ash P) (hd : Low n P.dy) :
    Low n (gulf W).Δ := by
  have ht' := b.ash_twice ht hp
  obtain ⟨m,c⟩ := Pt.exists_chord hp.ne hp.ne ht'.ne
  obtain ⟨_,_,hm⟩ := s.ash_chord hp hp ht' c
  rw [← move_Δ _ P.x P.y]
  apply deep_disc
  · rw [move_a₁,low_bdd]; exact (sea W).a₁.bdd
  · rw [move_a₂,low_bdd]
    exact (sea W).a₂.bdd.add (((spray q).bdd_ofNat 3).mul (s.ash hp).x.bdd)
  · rw [move_a₃]
    convert hd using 1
    rw [Pt.dy]; ring
  · rw [move_a₄]
    convert (low_bdd.mpr hm.bdd).right hd using 1
    rw [c.tangent_eq,Pt.dx]; ring
  · rw [move_a₆]
    linear_combination -Pt.eqn hp.ne

private lemma finite_depth [(gulf W).IsElliptic] :
    (Set.image (fun P => ‖P.dy‖) {P | P ∈ cove p W ∧ Ash P}).Finite := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (norm_pos_iff.mpr (gulf W).isUnit_Δ.ne_zero) (norm_p_lt_one q)
  apply (Still.finite_band (q := q) (pow_pos (norm_p_pos q) n)).subset
  rintro _ ⟨P, ⟨ht,hp⟩, rfl⟩
  exact ⟨P.dy,⟨ht.2.dy,
    le_of_not_ge (fun hd => hn.not_ge (b.deep s ht.1 hp hd)),
    (s.ash_dy hp).1⟩,rfl⟩

variable (hc : (shoal W).c₄ ≠ 0)
include hc

lemma moored_of_fixed [(gulf W).IsElliptic] {v} (hv : FixedLane q V v) : b.Moored v := by
  let D := Set.image (fun P => ‖P.dy‖) {P | P ∈ cove p W ∧ Ash P}
  have : Fintype D := (b.finite_depth s).fintype
  choose r hr er using (fun d : D => d.prop)
  let f := QuotientAddGroup.mk' (coast W)
  have hz (P) : f P = 0 ↔ P ∈ coast W := QuotientAddGroup.eq_zero_iff _
  have hf := (Set.finite_iUnion (fun d => (Set.finite_singleton (f (r d))).insert (-f (r d)))).insert 0
  intro k
  rw [← hz]
  refine b.finite_thread_zero f v (hf.subset ?_) k
  rintro _ ⟨i,rfl⟩
  let P := b.node i v
  by_cases h : P ∈ coast W
  · exact .inl ((hz P).mpr h)
  right
  let d : D := ⟨‖P.dy‖,P,⟨b.node_cove hv i,h⟩,rfl⟩
  apply Set.mem_iUnion.mpr
  refine ⟨d,?_⟩
  rcases s.separate hc h (hr d).2 (er d).symm with e | e
  · left
    change f P = -f (r d)
    rwa [← add_eq_zero_iff_eq_neg,← map_add,hz]
  · right
    change f P = f (r d)
    rwa [← sub_eq_zero,← map_sub,hz]

omit b in
private lemma coast_square (P : Pt (gulf W)) :
    ride (frob q) (ride (frob q) P) - P ∈ coast W := by
  by_cases h : P ∈ coast W
  · exact (coast W).sub_mem (coast_frob (coast_frob h)) h
  rcases s.separate hc (s.ash_act h (frob q)) h (by rw [ride_dy,norm_gloc]) with e | e
  · have t := (coast W).sub_mem (coast_frob e) e
    rwa [map_add,add_comm (ride (frob q) P),add_sub_add_right_eq_sub] at t
  · have t := (coast W).add_mem (coast_frob e) e
    rwa [map_sub,sub_add_sub_cancel] at t

lemma multiplicative [(gulf W).IsElliptic] :
    ¬ V.Ur q ∧ V.HasInv q ∧
    V.trFr q = (q.val + 1 : ℤ_[p]) * pitch (shoal W) := by
  have hs : (pitch (shoal W) : ℤ_[p]) * pitch (shoal W) = 1 := by
    rw [← Int.cast_mul,pitch_sq,Int.cast_one]
  constructor
  · intro hur
    exact b.probe.not_scalar hs (fun v => b.eigen s hc
      (b.moored_of_fixed s hc (all_fixed_iff.mpr hur v)))
  obtain ⟨v,hv⟩ := b.probe.not_involution
  let w := fro q V *ᵥ (fro q V *ᵥ v) - v
  have hw : b.Moored w := by
    intro k
    unfold w fro
    rw [map_sub,← b.action,← b.action]
    exact coast_square s hc _
  have hn : w ≠ 0 := sub_ne_zero.mpr hv
  exact ⟨⟨w,hn,b.fixed hw⟩,b.probe.mult_trace hs hn (b.eigen s hc hw)⟩

end Buoy
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Cusp -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal Matrix WeierstrassCurve

variable {p q : Nat.Primes} {E : WeierstrassCurve ℚ} {W : WeierstrassCurve ℤ_[q]} {V : GRep p}

variable {P Q : Pt (gulf W)}


structure Heavy (E : WeierstrassCurve (QL q)) : Prop where
  a₁ : Low 1 E.a₁
  a₂ : Low 2 E.a₂
  a₃ : Low 3 E.a₃
  a₄ : Low 4 E.a₄
  a₆ : Low 6 E.a₆

lemma Heavy.slide {D : WeierstrassCurve (QL q)} (h : Heavy D) {x y : QL q}
    (hx : Low 2 x) (hy : Low 3 y) : Heavy (move D x y) where
  a₁ := by rw [move_a₁]; exact h.a₁
  a₂ := by rw [move_a₂]; exact h.a₂.add ((low_num 3).mul hx)
  a₃ := by rw [move_a₃]; exact (h.a₃.add (hx.mul h.a₁)).add ((low_num 2).mul hy)
  a₄ := by
    rw [move_a₄]
    exact ((h.a₄.add (((low_num 2).mul hx).mul h.a₂)).sub (hy.mul h.a₁)).add
      ((low_num 3).mul (hx.pow 2))
  a₆ := by
    rw [move_a₆]
    have hh := (h.a₆.add (hx.mul h.a₄)).add ((hx.pow 2).mul h.a₂)
    exact (((hh.add (hx.pow 3)).sub (hy.mul h.a₃)).sub (hy.pow 2)).sub ((hx.mul hy).mul h.a₁)

lemma Tight.not_heavy (h : Tight W) : ¬Heavy (gulf W) := by
  rw [← pond_gulf]
  intro hd
  let u := Units.mk0 (q.val : ℚ_[q]) (Nat.cast_ne_zero.mpr q.prop.ne_zero)
  have lift {x : ℚ_[q]} {n : ℕ} (hx : Low n (algebraMap _ (QL q) x)) :
      ∃ z : ℤ_[q], algebraMap ℤ_[q] ℚ_[q] z = (q.val : ℚ_[q])⁻¹ ^ n * x := by
    have he : ‖(q.val : ℚ_[q])⁻¹ ^ n * x‖ ≤ 1 := by
      rw [← norm_ratQL q,map_mul,map_pow,map_inv₀,map_natCast]
      exact low_shift.mp hx
    exact ⟨⟨_,he⟩,rfl⟩
  apply h (shrink u) rfl
  rw [shrink_eq]
  exact isIntegral_of_exists_lift _
    (by simpa only [pow_one] using! lift hd.a₁)
    (lift hd.a₂) (lift hd.a₃) (lift hd.a₄) (lift hd.a₆)

lemma Tight.no_move (h : Tight W) (x y : ℕ) : ¬Heavy (move (gulf W) x y) := by
  have h' : Tight (move W x y) := h.act _ rfl
  have hn := h'.not_heavy
  rwa [gulf,map_move,map_natCast,map_natCast] at hn

namespace Buoy

variable (b : Buoy W V) (s : Flat (shoal W)) [(gulf W).IsElliptic]
include b s

omit b [(gulf W).IsElliptic] in
private lemma low_a₁ : Low 1 (gulf W).a₁ := by
  apply Still.low (still_coord W.a₁)
  have h : Flat (isle W) := s.map _
  exact h.a₁ ▸ (sea W).a₁

private lemma ash (hp : P ∈ cove p W) (np : P ≠ 0) : Ash P := by
  rintro ⟨P',hp'⟩
  obtain ⟨k,hk⟩ := hp.1
  have h : Flat (isle W) := s.map _
  have e := h.no_torsion (b.ink k) ((sea W).spec_torsion hp' hk)
  exact np ((sea W).disk_torsion (b.ink k) hk (hp'.zero_iff.mp e))

private lemma slope_low (hp : P ∈ cove p W) (hq : Q ∈ cove p W)
    {m} (c : Pt.Chord P Q m) : Low 1 m := by
  obtain ⟨a,ha,hm⟩ := s.toHinge.ash_chord (b.ash s hp c.left) (b.ash s hq c.right)
    (b.ash s ((cove p W).add_mem hp hq) c.ne) c
  have h : Flat (isle W) := s.map _
  rw [Root,h.a₁,h.a₂] at ha
  have : a = 0 := by simpa using ha
  exact (hp.2.chord hq.2 c).low (this ▸ hm)

private lemma x_sum (hp : P ∈ cove p W) (hq : Q ∈ cove p W)
    (np : P ≠ 0) (nq : Q ≠ 0) (na : P+Q ≠ 0) :
    Low 2 (P.x + Q.x + (P+Q).x + (gulf W).a₂) := by
  obtain ⟨m,c⟩ := Pt.exists_chord np nq na
  have hm := b.slope_low s hp hq c
  convert (hm.pow 2).add ((low_a₁ s).mul hm) using 1
  rw [c.x_add]; ring

private lemma x_close (hp : P ∈ cove p W) (hq : Q ∈ cove p W)
    (np : P ≠ 0) (nq : Q ≠ 0) : Low 2 (P.x-Q.x) := by
  obtain ⟨S,hS,e⟩ := b.cove_half ((cove p W).add_mem hp hq)
  let R := P-S
  have hR := (cove p W).sub_mem hp hS
  have e₁ : S + R = P := by unfold R; abel
  have e₂ : S + -R = Q := by
    unfold R; rw [neg_sub, ← add_sub_assoc,e]; abel
  by_cases hs : S = 0
  · rw [← e₁,← e₂,hs,zero_add,zero_add,Pt.x_neg,sub_self]
    exact low_zero
  by_cases hr : R = 0
  · rw [← e₁,← e₂,hr,neg_zero,sub_self]
    exact low_zero
  have l := b.x_sum s hS (show R ∈ _ from hR) hs hr (by rwa [e₁])
  have j := b.x_sum s hS ((cove p W).neg_mem (show R ∈ _ from hR)) hs
    (neg_ne_zero.mpr hr) (by rwa [e₂])
  rw [e₁] at l
  rw [e₂,Pt.x_neg] at j
  simpa using l.sub j

private lemma y_pair (hp : P ∈ cove p W) (hq : Q ∈ cove p W)
    (np : P ≠ 0) (nq : Q ≠ 0) (na : P+Q ≠ 0) : Low 3 (P.y-Q.y) := by
  obtain ⟨m,c⟩ := Pt.exists_chord np nq na
  rw [← c.through]
  exact (b.slope_low s hp hq c).mul (b.x_close s hp hq np nq)

variable (hi : (cove p W : Set (Pt (gulf W))).Infinite)
include hi

private lemma y_close (hp : P ∈ cove p W) (hq : Q ∈ cove p W)
    (np : P ≠ 0) (nq : Q ≠ 0) : Low 3 (P.y-Q.y) := by
  obtain ⟨R,hR,hr⟩ := (hi.sdiff (((Set.finite_singleton (-Q)).insert (-P)).insert 0)).nonempty
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hr
  have rP := b.y_pair s hR hp hr.1 np (add_eq_zero_iff_eq_neg.not.mpr hr.2.1)
  have rQ := b.y_pair s hR hq hr.1 nq (add_eq_zero_iff_eq_neg.not.mpr hr.2.2)
  convert rQ.sub rP using 1; ring

private lemma heavy (hp : P ∈ cove p W) (np : P ≠ 0) :
    Heavy (move (gulf W) P.x P.y) := by
  have nt := b.twice_ne hp.1 np
  obtain ⟨m,c⟩ := Pt.exists_chord np np nt
  have hd : Low 3 P.dy := by
    rw [Pt.dy_eq_sub np]
    exact b.y_close s hi hp ((cove p W).neg_mem hp) np (neg_ne_zero.mpr np)
  constructor
  · rw [move_a₁]; exact low_a₁ s
  · rw [move_a₂]
    have e := b.x_close s hp ((cove p W).add_mem hp hp) np nt
    convert (b.x_sum s hp hp np np nt).add e using 1; ring
  · rw [move_a₃]
    convert hd using 1
    rw [Pt.dy]; ring
  · rw [move_a₄]
    convert (b.slope_low s hp hp c).mul hd using 1
    rw [c.tangent_eq,Pt.dx]; ring
  · rw [move_a₆]
    convert low_zero using 1
    linear_combination -Pt.eqn np

omit hi in
lemma additive (ht : Tight W) : ¬ V.HasInv q := by
  intro h
  have hi := b.infinite_cove h
  obtain ⟨P,hp,np⟩ := (hi.sdiff (Set.finite_singleton 0)).nonempty
  change P ≠ 0 at np
  have he := s.toHinge.ash (b.ash s hp np)
  have fh := ride_cove hp (frob q)
  have fn := (ride_zero_iff (frob q)).not.mpr np
  have hx := b.x_close s fh hp fn np
  have hy := b.y_close s hi fh hp fn np
  rw [ride_x] at hx
  rw [ride_y] at hy
  obtain ⟨x,hx⟩ := hp.2.x.approximate (low_bdd.mpr he.x.bdd) hx
  obtain ⟨y,hy⟩ := hp.2.y.approximate (low_bdd.mpr he.y.bdd) hy
  have heavy' := (b.heavy s hi hp np).slide hx.neg hy.neg
  rw [move_move,neg_sub,neg_sub,add_sub_cancel,add_sub_cancel] at heavy'
  exact ht.no_move x y heavy'

end Buoy
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Miller -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef
namespace Miller

open WeierstrassCurve
variable {F : Type*} [Field F] {E : WeierstrassCurve F}

variable {P Q : Pt E}
open Polynomial Affine
open Affine.CoordinateRing

abbrev RingOf (E : WeierstrassCurve F) := E.toAffine.CoordinateRing


def wt (f : RingOf E) : WithBot ℕ := (Algebra.norm F[X] f).degree

lemma wt_mul (f g : RingOf E) : wt (f*g) = wt f + wt g := by
  rw [wt,map_mul,degree_mul]; rfl

lemma wt_pow (f : RingOf E) (n : ℕ) : wt (f^n) = n • wt f := by
  rw [wt,map_pow,degree_pow]; rfl

private lemma wt_formula (p q : F[X]) :
    wt (p • (1 : RingOf E) + q • CoordinateRing.mk E.toAffine X) =
      max (2 • p.degree) (2 • q.degree + 3) :=
  degree_norm_smul_basis p q

lemma wt_sub (f g : RingOf E) : wt (f-g) ≤ max (wt f) (wt g) := by
  obtain ⟨p,q,rfl⟩ := exists_smul_basis_eq f
  obtain ⟨r,s,rfl⟩ := exists_smul_basis_eq g
  rw [wt_formula,wt_formula,add_sub_add_comm,← sub_smul,← sub_smul,wt_formula]
  rw [max_max_max_comm]
  apply max_le_max
  · rcases le_max_iff.mp (degree_sub_le p r) with h | h
    · exact le_max_of_le_left (nsmul_le_nsmul_right h _)
    · exact le_max_of_le_right (nsmul_le_nsmul_right h _)
  · rcases le_max_iff.mp (degree_sub_le q s) with h | h
    · exact le_max_of_le_left (add_le_add_left (nsmul_le_nsmul_right h _) _)
    · exact le_max_of_le_right (add_le_add_left (nsmul_le_nsmul_right h _) _)

lemma wt_sub_right {f g : RingOf E} (h : wt f < wt g) : wt (f-g) = wt g := by
  apply le_antisymm ((wt_sub f g).trans (max_eq_right h.le).le)
  exact (le_max_iff.mp (show wt g ≤ max (wt f) (wt (f-g)) by
    simpa using wt_sub f (f-g))).resolve_left h.not_ge

lemma wt_X (x : F) : wt (XClass E.toAffine x) = 2 := by
  have h := wt_formula (E := E) (X-C x) 0
  rw [zero_smul, add_zero, CoordinateRing.smul, mul_one,
    degree_X_sub_C,degree_zero] at h
  exact h

lemma wt_Y {p : F[X]} (hp : p.degree ≤ 1) : wt (YClass E.toAffine p) = 3 := by
  have h := wt_formula (E := E) (-p) 1
  rw [one_smul,CoordinateRing.smul,mul_one,map_neg,map_neg,neg_add_eq_sub,
    ← map_sub,degree_neg,degree_one,smul_zero,zero_add] at h
  exact h.trans (max_eq_right ((nsmul_le_nsmul_right hp 2).trans (by decide)))

private lemma degree_line (x y m : F) : (linePolynomial x y m).degree ≤ 1 := by
  unfold linePolynomial
  refine (degree_add_le ..).trans (max_le ?_ (degree_C_le.trans (by decide)))
  rw [degree_mul,degree_X_sub_C]
  exact (add_le_add_left degree_C_le 1).trans (zero_add _).le

def mark (P : Pt E) : Ideal (RingOf E) := XYIdeal E.toAffine P.x (C P.y)

private lemma mark_neg (hp : P ≠ 0) : mark (-P) * mark P = XIdeal E.toAffine P.x := by
  unfold mark
  rw [Pt.x_neg,Pt.y_neg hp]
  exact XYIdeal_neg_mul (Pt.ns hp)

private lemma mark_add (hp : P ≠ 0) (hq : Q ≠ 0) (ha : P+Q ≠ 0) :
    XIdeal E.toAffine (P+Q).x * (mark P * mark Q) =
      YIdeal E.toAffine (linePolynomial P.x P.y (P.slope Q)) * mark (P+Q) := by
  classical
  have c := Pt.chord hp hq ha
  unfold mark
  rw [c.y_add,c.x_add]
  exact XYIdeal_mul_XYIdeal (Pt.ns hp).1 (Pt.ns hq).1 ((Pt.add_eq_zero_iff hp hq).not.mp ha)

def row (S : Multiset (Pt E)) : Ideal (RingOf E) := (S.map mark).prod

lemma row_add (S T : Multiset (Pt E)) : row (S+T) = row S * row T := by simp [row]
lemma row_cons (P : Pt E) (S : Multiset (Pt E)) : row (P ::ₘ S) = mark P * row S := by simp [row]


def Packed (S : Multiset (Pt E)) := ∃ f ∈ row S, wt f = (S.card : WithBot ℕ)

namespace Packed
variable {S : Multiset (Pt E)}

private lemma drop (hp : P ≠ 0) (h : Packed (-P ::ₘ P ::ₘ S)) : Packed S := by
  obtain ⟨f,hf,hw⟩ := h
  rw [row_cons,row_cons,← mul_assoc,mark_neg hp] at hf
  obtain ⟨g,hg,rfl⟩ := Ideal.mem_span_singleton_mul.mp hf
  rw [wt_mul,wt_X,Multiset.card_cons,Multiset.card_cons,add_assoc,add_comm _ (1+1),
    Nat.cast_add] at hw
  exact ⟨g,hg,WithBot.add_left_cancel (show 2 ≠ (⊥ : WithBot ℕ) by decide) hw⟩

private lemma combine (hp : P ≠ 0) (hq : Q ≠ 0) (ha : P+Q ≠ 0)
          (h : Packed (P ::ₘ Q ::ₘ S)) : Packed ((P+Q) ::ₘ S) := by
        obtain ⟨f,hf,hw⟩ := h
        have hc : XClass E.toAffine (P+Q).x * f ∈ XIdeal E.toAffine (P+Q).x * row (P ::ₘ Q ::ₘ S) :=
          Ideal.mul_mem_mul (Ideal.subset_span rfl) hf
        rw [row_cons,row_cons,← mul_assoc (mark P),← mul_assoc,mark_add hp hq ha,
          mul_assoc,← row_cons] at hc
        obtain ⟨g,hg,he⟩ := Ideal.mem_span_singleton_mul.mp hc
        refine ⟨g,hg,WithBot.add_left_cancel (show 3 ≠ (⊥ : WithBot ℕ) by decide) ?_⟩
        have e := congrArg wt he
        rw [wt_mul,wt_mul,wt_X,wt_Y (degree_line ..),hw] at e
        rw [e,Multiset.card_cons,Multiset.card_cons,Multiset.card_cons,
    /- -/ add_comm (_ + 1) 1,Nat.cast_add,← add_assoc]
        rfl

lemma sum (h : Packed S) (hz : 0 ∉ S) : S.sum = 0 := by
  induction S using (measure Multiset.card).wf.induction with
  | h S ih =>
    cases S using Multiset.induction_on with
    | empty => simp
    | cons P T =>
      cases T using Multiset.induction_on with
      | empty =>
        obtain ⟨f,_,hw⟩ := h
        exact (degree_norm_ne_one f hw).elim
      | cons Q S =>
        simp only [Multiset.mem_cons,not_or] at hz
        have hp : P ≠ 0 := Ne.symm hz.1
        have hq : Q ≠ 0 := Ne.symm hz.2.1
        rw [Multiset.sum_cons,Multiset.sum_cons,← add_assoc]
        by_cases ha : P + Q = 0
        · rw [ha, zero_add]
          obtain rfl := add_eq_zero_iff_eq_neg.mp ha
          exact ih S (show S.card < _ by simp) (drop hq h) hz.2.2
        · rw [← Multiset.sum_cons]
          exact ih _ (show Multiset.card _ < _ by simp) (combine hp hq ha h)
            (Multiset.mem_cons.not.mpr (not_or.mpr ⟨Ne.symm ha,hz.2.2⟩))

end Packed

def xc (P : Pt E) : RingOf E := XClass E.toAffine P.x
def yc (P : Pt E) : RingOf E := YClass E.toAffine (C P.y)

def konst (E : WeierstrassCurve F) : F →+* RingOf E :=
  (CoordinateRing.mk E.toAffine).comp (C.comp C)

lemma xc_sub (P Q : Pt E) : xc P - xc Q = konst E (Q.x - P.x) := by
  rw [xc,xc,XClass,XClass,← map_sub,← map_sub,sub_sub_sub_cancel_left,← map_sub]; rfl

lemma yc_sub (P Q : Pt E) : yc P - yc Q = konst E (Q.y - P.y) := by
  rw [yc,yc,YClass,YClass,← map_sub,sub_sub_sub_cancel_left,← map_sub,← map_sub]; rfl

lemma xc_mem (P : Pt E) : xc P ∈ mark P :=
  Ideal.subset_span (Set.mem_insert ..)

lemma yc_mem (P : Pt E) : yc P ∈ mark P :=
  Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

lemma mark_coprime (hp : P ≠ 0) (hq : Q ≠ 0) (hne : P ≠ Q) :
    IsCoprime (mark P) (mark Q) := by
  let I := mark P ⊔ mark Q
  have sub {x y} (hx : x ∈ mark P) (hy : y ∈ mark Q) : x - y ∈ I :=
    I.sub_mem ((show mark P ≤ I from le_sup_left) hx) ((show mark Q ≤ I from le_sup_right) hy)
  rw [Ideal.isCoprime_iff_sup_eq]
  by_cases h : Q.x = P.x
  · have hy : Q.y ≠ P.y := fun e => hne (Pt.eq_of_xy hq hp h e).symm
    have e := sub (yc_mem P) (yc_mem Q)
    rw [yc_sub] at e
    exact I.eq_top_of_isUnit_mem e ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hy)).map _)
  · have e := sub (xc_mem P) (xc_mem Q)
    rw [xc_sub] at e
    exact I.eq_top_of_isUnit_mem e ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)).map _)

private lemma mark_row (hp : P ≠ 0) {S : Multiset (Pt E)} (hz : 0 ∉ S) (h : P ∉ S) :
    IsCoprime (mark P) (row S) := by
  induction S using Multiset.induction_on with
  | empty => simp [row,Ideal.isCoprime_iff_sup_eq]
  | cons Q S ih =>
    simp only [Multiset.mem_cons,not_or] at hz h
    rw [row_cons]
    exact (mark_coprime hp (Ne.symm hz.1) h.1).mul_right (ih hz.2 h.2)

private lemma mem_row {f : RingOf E} {S : Multiset (Pt E)} (hz : 0 ∉ S) (hd : S.Nodup)
    (hf : ∀ P ∈ S, f ∈ mark P) : f ∈ row S := by
  induction S using Multiset.induction_on with
  | empty =>
    have : row (0 : Multiset (Pt E)) = ⊤ := by simp [row]
    rw [this]; trivial
  | cons P S ih =>
    simp only [Multiset.mem_cons,not_or] at hz
    obtain ⟨hne,hd⟩ := Multiset.nodup_cons.mp hd
    rw [row_cons, Ideal.mul_eq_inf_of_coprime
      (Ideal.isCoprime_iff_sup_eq.mp (mark_row (Ne.symm hz.1) hz.2 hne))]
    exact ⟨hf _ (by simp),ih hz.2 hd (fun Q h => hf _ (Multiset.mem_cons.mpr (.inr h)))⟩

theorem squeeze {S : Multiset (Pt E)} (hz : 0 ∉ S) (hd : S.Nodup)
    {W : Pt E} (hw : W ≠ 0) (hn : W ∉ S) {q : ℕ} {f : RingOf E}
    (hf : ∀ P ∈ S, f ∈ mark P) (hm : f ∈ (mark W)^q)
    (hdg : wt f = ((S.card + q : ℕ) : WithBot ℕ)) :
    S.sum + q • W = 0 := by
  have he : row (Multiset.replicate q W) = mark W ^ q := by simp [row]
  have hc : IsCoprime (row S) (mark W ^ q) := (mark_row hw hz hn).symm.pow_right
  have hp : Packed (S + Multiset.replicate q W) := by
    refine ⟨f,?_,by simpa⟩
    rw [row_add,he, Ideal.mul_eq_inf_of_coprime (Ideal.isCoprime_iff_sup_eq.mp hc)]
    exact ⟨mem_row hz hd hf,hm⟩
  simpa using hp.sum (by simp [hz,Multiset.mem_replicate,hw.symm])

end Miller
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.ChordSum -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open WeierstrassCurve
variable {q : Nat.Primes} (D : WeierstrassCurve (ZMod q.val))
  (K : Type*) [Field K] [CharP K q.val]

namespace Island

open Miller
variable {D K}

private def beacon (T W : (Pt (island D K))) : RingOf (island D K) :=
  xc W ^ q.val * yc T - xc T * yc W ^ q.val

private lemma wt_beacon (T W : (Pt (island D K))) :
    wt (beacon T W) = ((2 + q.val * 3 : ℕ) : WithBot ℕ) := by
  have hx (P : (Pt (island D K))) : wt (xc P) = 2 := wt_X _
  have hy (P : (Pt (island D K))) : wt (yc P) = 3 :=
    wt_Y (Polynomial.degree_C_le.trans (by decide))
  have hh : q.val * 2 + 3 < 2 + q.val * 3 := by have := q.prop.one_lt; omega
  rw [beacon,wt_sub_right]
  · rw [wt_mul,wt_pow,hx,hy]
    rw [Nat.cast_add,Nat.cast_mul,nsmul_eq_mul]
    rfl
  rw [wt_mul,wt_mul,wt_pow,wt_pow,hx,hx,hy,hy]
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,nsmul_eq_mul] using
    (show ((q.val * 2 + 3 : ℕ) : WithBot ℕ) < ((2 + q.val * 3 : ℕ) : WithBot ℕ)
      from WithBot.coe_lt_coe.mpr hh)

private lemma high (T W : (Pt (island D K))) : beacon T W ∈ mark W ^ q.val :=
  (mark W ^ q.val).sub_mem
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (xc_mem W) _))
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (yc_mem W) _))

private lemma vanish {P T W : (Pt (island D K))} (he : (fr D K) W = T)
    (heq : (((fr D K) P).x - T.x)*(P.y - T.y) = (P.x - T.x)*(((fr D K) P).y - T.y)) :
    beacon T W ∈ mark P := by
  let e := Ideal.Quotient.mk (mark P)
  let f := e.comp (konst (island D K))
  have x (Q : (Pt (island D K))) : e (xc Q) = f (P.x - Q.x) := by
    have hz : e (xc P) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (xc_mem P)
    rw [← sub_zero (e (xc Q)), ← hz, ← map_sub, xc_sub]
    rfl
  have y (Q : (Pt (island D K))) : e (yc Q) = f (P.y - Q.y) := by
    have hz : e (yc P) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (yc_mem P)
    rw [← sub_zero (e (yc Q)), ← hz, ← map_sub, yc_sub]
    rfl
  rw [← he,x_fr,y_fr,x_fr,y_fr] at heq
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change e (beacon T W) = 0
  rw [beacon,map_sub,map_mul,map_mul,map_pow,map_pow,x,x,y,y,
    ← map_pow,← map_pow,← map_mul,← map_mul,
    ← he,x_fr,y_fr,sub_pow_char,sub_pow_char,heq,sub_self]

private lemma aligned {P T W : (Pt (island D K))} (he : (fr D K) W = T) (ht : T ≠ 0)
    (hp : P ≠ 0) (ha : P + (fr D K) P + T = 0) : beacon T W ∈ mark P := by
  apply vanish he
  have h : -(T+P) = (fr D K) P := by rw [neg_eq_iff_add_eq_zero,add_assoc,add_comm T]; exact ha
  obtain ⟨m,c⟩ := Pt.exists_chord ht hp
    (neg_ne_zero.mp (by rw [h]; exact (fr_eq_zero P).not.mpr hp))
  rw [← c.symm.through,← h,Pt.x_neg,c.third,add_sub_cancel_right]
  ring

private lemma sum_neg (s : Finset (Pt (island D K))) (h : ∀ P ∈ s, -P ∈ s) : (2 : ℕ) • ∑ P ∈ s, P = 0 := by
  rw [two_smul,add_eq_zero_iff_eq_neg,← Finset.sum_neg_distrib]
  exact Finset.sum_bij' (fun P _ => -P) (fun P _ => -P) h h
    (fun P _ => neg_neg P) (fun P _ => neg_neg P) (fun P _ => (neg_neg P).symm)

variable (D K) in
private lemma first_batch :
    ∃ S : Multiset (Pt (island D K)), S.Nodup ∧ S.card + 1 = (plus D K).ncard ∧
      (∀ P ∈ S, P ≠ 0 ∧ (fr D K) P = P) ∧ (2 : ℕ) • S.sum = 0 := by
  classical
  let s := (plus_finite D K).toFinset
  have mem (P) : P ∈ s ↔ (fr D K) P = P := Set.Finite.mem_toFinset _
  have hz : 0 ∈ s := (mem 0).mpr (map_zero _)
  refine ⟨(s.erase 0).val, (s.erase 0).nodup, ?_, ?_, ?_⟩
  · rw [Set.ncard_eq_toFinset_card _ (plus_finite D K)]
    exact Finset.card_erase_add_one hz
  · intro P hp
    obtain ⟨hne,hp⟩ := Finset.mem_erase.mp hp
    exact ⟨hne,(mem P).mp hp⟩
  · rw [Finset.sum_val,Finset.sum_erase_eq_sub hz,id_eq,sub_zero]
    exact sum_neg s (fun P hp => (mem _).mpr (by rw [map_neg,(mem _).mp hp]))

variable [D.IsElliptic] [IsAlgClosed K]

private lemma second_batch {T V : (Pt (island D K))} (hV : V + (fr D K) V + T = 0) :
    ∃ S : Multiset (Pt (island D K)), S.Nodup ∧ S.card = (minus D K).ncard ∧
      (∀ P ∈ S, P + (fr D K) P + T = 0) ∧ (2 : ℕ) • S.sum = (2 : ℕ) • ((minus D K).ncard • V) := by
  let s := (minus_finite D K).toFinset
  have mem (P) : P ∈ s ↔ (fr D K) P = -P := Set.Finite.mem_toFinset _
  rw [Set.ncard_eq_toFinset_card _ (minus_finite D K)]
  refine ⟨s.val.map (V + ·), s.nodup.map (fun _ _ => add_left_cancel),
    Multiset.card_map .., ?_, ?_⟩
  · intro P hp
    obtain ⟨Q,hq,rfl⟩ := Multiset.mem_map.mp hp
    rw [map_add,(mem Q).mp hq,add_add_add_comm,add_neg_cancel,add_zero,hV]
  · change (2 : ℕ) • (∑ P ∈ s, (V + P)) = (2 : ℕ) • (s.card • V)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_add, sum_neg, add_zero]
    exact fun P hp => (mem _).mpr (by rw [map_neg,(mem _).mp hp])

private lemma weighted_sum {T V W : (Pt (island D K))} (hV : V + (fr D K) V + T = 0) (hW : (fr D K) W = T)
    (ht : (fr D K) T ≠ T) (h₁ : T + (fr D K) T + T ≠ 0) (h₂ : T + (fr D K) T + (fr D K) T ≠ 0) :
    (2 : ℕ) • (T + (minus D K).ncard • V + q.val • W) = 0 := by
  have nt : T ≠ 0 := fun e => ht (by rw [e,map_zero])
  have nw : W ≠ 0 := fun e => nt (by rw [← hW,e,map_zero])
  obtain ⟨s,sd,sc,sa,sn⟩ := first_batch D K
  obtain ⟨r,rd,rc,ra,rn⟩ := second_batch hV
  let S := T ::ₘ (s+r)
  have rnz (P) (hp : P ∈ r) : P ≠ 0 := by
    intro hz
    exact nt (by simpa [hz] using ra P hp)
  have sz : 0 ∉ S := by
    intro e
    rcases Multiset.mem_cons.mp e with e | e
    · exact nt e.symm
    rcases Multiset.mem_add.mp e with e | e
    · exact (sa _ e).1 rfl
    · exact rnz _ e rfl
  have nd : S.Nodup := by
    refine Multiset.nodup_cons.mpr ⟨?_,Multiset.nodup_add.mpr
      ⟨sd,rd,Multiset.disjoint_left.mpr ?_⟩⟩
    · intro e
      rcases Multiset.mem_add.mp e with e | e
      · exact ht (sa _ e).2
      · exact h₁ (ra _ e)
    · intro P hp hp'
      have e := ra _ hp'
      rw [(sa _ hp).2] at e
      have e' := congrArg (fr D K) e
      rw [map_add,map_add,map_zero,(sa _ hp).2] at e'
      exact ht (add_left_cancel (e'.trans e.symm))
  have wo : W ∉ S := by
    intro e
    rcases Multiset.mem_cons.mp e with e | e
    · exact ht ((congrArg (fr D K) e.symm).trans hW)
    rcases Multiset.mem_add.mp e with e | e
    · have ew := (sa _ e).2
      exact ht (by rw [← hW,ew,ew])
    · have ew := congrArg (fr D K) (ra _ e)
      rw [map_add,map_add,map_zero,hW] at ew
      exact h₂ ew
  have mem (P) (hp : P ∈ S) : beacon T W ∈ mark P := by
    rcases Multiset.mem_cons.mp hp with rfl | e
    · exact vanish hW (by simp)
    rcases Multiset.mem_add.mp e with e | e
    · exact vanish hW (by rw [(sa _ e).2])
    · exact aligned hW nt (rnz _ e) (ra _ e)
  have card : S.card + q.val = 2 + q.val * 3 := by
    rw [Multiset.card_cons,Multiset.card_add]
    have := card_total D K
    omega
  have e := squeeze sz nd nw wo mem (high T W) (by rw [card,wt_beacon])
  rw [Multiset.sum_cons,Multiset.sum_add] at e
  have e' := congrArg ((2 : ℕ) • ·) e
  rw [smul_add,smul_add,smul_add,sn,zero_add,rn,smul_zero] at e'
  rw [smul_add,smul_add,e']



theorem characteristic (U T : (Pt (island D K))) (hT : T = (fr D K) U + (fr D K) ((fr D K) U))
    (ht : (fr D K) T ≠ T) (h₁ : T + (fr D K) T + T ≠ 0) (h₂ : T + (fr D K) T + (fr D K) T ≠ 0) :
    (2 : ℕ) • ((fr D K) ((fr D K) U) - (echo D) • (fr D K) U + q.val • U) = 0 := by
  have h := weighted_sum (V := -(fr D K) U) (W := U + (fr D K) U)
    (by rw [map_neg,hT]; abel) (by rw [map_add,hT]) ht h₁ h₂
  rw [hT,smul_add q.val, smul_neg, ← natCast_zsmul ((fr D K) U) (minus D K).ncard,
    card_minus,add_smul,add_smul,one_smul, natCast_zsmul] at h
  rw [← h]
  congr 1
  abel

end Island
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.GoodTrace -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal Matrix
variable {p q : Nat.Primes}
variable {A : Mat ℤ_[p]}

namespace Probe

private lemma two_plus (h : Probe q A) : ∃ v, v + A *ᵥ v + v ≠ 0 := by
  by_contra! he
  have ha : A = (-2 : ℤ_[p]) • (1 : Mat ℤ_[p]) := by
    apply ext_of_mulVec_single
    intro i
    generalize (Pi.single i 1 : Lane p) = v
    rw [smul_mulVec,one_mulVec,neg_smul,two_smul,← add_eq_zero_iff_eq_neg,
      ← add_assoc,add_comm (A *ᵥ v),he]
  have ed := congrArg Matrix.det ha
  rw [h.det,det_smul,Fintype.card_fin,det_one,mul_one,neg_sq] at ed
  have : q.val = 2^2 := by exact_mod_cast ed
  have hq := q.prop
  rw [this] at hq
  exact (by decide : ¬Nat.Prime 4) hq

private lemma plus_two (h : Probe q A) : ∃ v, v + A *ᵥ v + A *ᵥ v ≠ 0 := by
  by_contra! he
  have ha : (2 : ℤ_[p]) • A = -(1 : Mat ℤ_[p]) := by
    apply ext_of_mulVec_single
    intro i
    rw [smul_mulVec,neg_mulVec,one_mulVec,two_smul,← add_eq_zero_iff_eq_neg,
/- -/ add_comm,← add_assoc,he]
  have ed := congrArg Matrix.det ha
  rw [det_smul,h.det,det_neg,det_one,Fintype.card_fin,neg_sq,one_pow,mul_one] at ed
  have : 2^2 * q.val = 1 := by exact_mod_cast ed
  omega

private lemma both (h : Probe q A) : ∃ v, v + A *ᵥ v + v ≠ 0 ∧ v + A *ᵥ v + A *ᵥ v ≠ 0 := by
  obtain ⟨v,hv⟩ := h.two_plus
  obtain ⟨w,hw⟩ := h.plus_two
  by_cases e : v + A *ᵥ v + A *ᵥ v ≠ 0
  · exact ⟨v,hv,e⟩
  by_cases e' : w + A *ᵥ w + w ≠ 0
  · exact ⟨w,e',hw⟩
  refine ⟨v+w,?_⟩
  rw [mulVec_add,add_add_add_comm v w]
  exact ⟨by rw [add_add_add_comm,not_ne_iff.mp e',add_zero]; exact hv,
    by rw [add_add_add_comm,not_ne_iff.mp e,zero_add]; exact hw⟩

private def drift (A : Mat ℤ_[p]) : Lane p →+ Lane p :=
  let a := (toLin' A).toAddMonoidHom
  a + a.comp a

private lemma regular (h : Probe q A)
    (plus : ∀ v, A *ᵥ v = v → v = 0)
    (minus : ∀ v, A *ᵥ v = -v → v = 0) :
    ∃ v t, v ≠ 0 ∧ t = A *ᵥ v + A *ᵥ (A *ᵥ v) ∧
      A *ᵥ t - t ≠ 0 ∧ t + A *ᵥ t + t ≠ 0 ∧ t + A *ᵥ t + A *ᵥ t ≠ 0 := by
  have pass (v) : A *ᵥ drift A v = drift A (A *ᵥ v) := mulVec_add ..
  have nz {v} (hv : v ≠ 0) : drift A v ≠ 0 :=
    fun e => h.output_ne hv (minus _ (by rw [← add_eq_zero_iff_eq_neg,add_comm]; exact e))
  obtain ⟨v,h₁,h₂⟩ := h.both
  have hv : v ≠ 0 := fun e => h₁ (by rw [e,mulVec_zero,add_zero,add_zero])
  refine ⟨v,drift A v,hv,rfl,sub_ne_zero.mpr (fun e => nz hv (plus _ e)), ?_,?_⟩
  · rw [pass, ← map_add, ← map_add]
    exact nz h₁
  · rw [pass, ← map_add, ← map_add]
    exact nz h₂

open Filter
open Island

variable {D : WeierstrassCurve (ZMod q.val)} [D.IsElliptic]
  {K : Type} [Field K] [CharP K q.val] [IsAlgClosed K]
  {G : Type} [AddCommGroup G]

theorem good_trace (h : Probe q A) (m : Mesh p G) (f : G →+ Pt (island D K))
    (hf : ∀ k v, f (m.node k v) = 0 → m.node k v = 0)
    (act : ∀ k v, f (m.node k (A *ᵥ v)) = fr D K (f (m.node k v))) :
    A.trace = echo D := by
  let u k := f.comp (m.node k)
  change ∀ k v, u k (A *ᵥ v) = fr D K (u k v) at act
  have sep {v} (hv : v ≠ 0) : ∀ᶠ k in atTop, u k v ≠ 0 := by
    filter_upwards [m.eventually_ne hv] with k hk e
    exact hk (hf k v e)
  have crash (v) (hv : (Set.range (fun k => u k v)).Finite) : v = 0 :=
    m.zero_of_frequently (Eventually.of_forall
      (fun k => hf k v (m.finite_thread_zero f v hv k))).frequently
  have hp (v) (e : A *ᵥ v = v) : v = 0 := by
    refine crash v ((plus_finite D K).subset ?_)
    rintro _ ⟨k,rfl⟩
    change fr D K (u k v) = u k v
    rw [← act,e]
  have hn (v) (e : A *ᵥ v = -v) : v = 0 := by
    refine crash v ((minus_finite D K).subset ?_)
    rintro _ ⟨k,rfl⟩
    change fr D K (u k v) = -u k v
    rw [← act,e,map_neg]
  obtain ⟨v,t,hv,ht,ha,hb,hc⟩ := h.regular hp hn
  apply h.trace hv
  rw [Int.cast_smul_eq_zsmul,Nat.cast_smul_eq_nsmul]
  apply smul_right_injective _ (by decide : (2:ℕ) ≠ 0)
  dsimp only
  rw [smul_zero]
  apply m.zero_of_frequently
  apply Eventually.frequently
  filter_upwards [sep ha,sep hb,sep hc] with k a b c
  apply hf
  change u k _ = 0
  rw [map_nsmul,map_add,map_sub,map_zsmul,map_nsmul,act,act]
  apply characteristic (T := u k t)
  · rw [ht,map_add, act k (A *ᵥ v),act]
  · rwa [map_sub,act,Ne,sub_eq_zero] at a
  · rwa [map_add,map_add,act] at b
  · rwa [map_add,map_add,act] at c

end Probe
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

