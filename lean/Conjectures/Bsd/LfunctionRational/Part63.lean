import Conjectures.Bsd.LfunctionRational.Part01
import Conjectures.Bsd.LfunctionRational.Part12
import Conjectures.Bsd.LfunctionRational.Part61
import Conjectures.Bsd.LfunctionRational.Part62
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.RingTheory.RootsOfUnity.Complex

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Effective -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical



variable {K : Type} [Field K] [NumberField K]


abbrev deg (K : Type) [Field K] [NumberField K] := Module.finrank ℚ K
lemma deg_pos (K : Type) [Field K] [NumberField K] : 0 < deg K := Module.finrank_pos

namespace D

variable {I J : D K} {p : Nat.Primes}

lemma size_dvd (hi : 0 ≤ I) (h : I ≤ J) : I.size ∣ J.size :=
  ⟨_,by simpa using size_add hi (sub_nonneg.mpr h)⟩

lemma size_le (hi : 0 ≤ I) (h : I ≤ J) : I.size ≤ J.size :=
  Nat.le_of_dvd (size_pos (hi.trans h)) (size_dvd hi h)

lemma size_one (h : 0 ≤ I) (e : I.size = 1) : I = 0 := by
  ext v
  refine zero_off h (fun hv ↦ ?_)
  have := size_le v.atom_nn (v.atom_le h |>.mpr (mem_bad.mp hv))
  rw [size_atom,e] at this
  exact v.one_lt_q.not_ge this

lemma no_dvd (h : 0 ≤ I) (a : Away (above K p) I) : ¬ p.val ∣ I.size := by
  suffices M : 0 ≤ I ∧ ¬ p.val ∣ I.size by exact M.2
  refine pos_ind (motive := fun J ↦ 0 ≤ J ∧ ¬ p.val ∣ J.size) h
    ⟨le_rfl,by rw [size_zero]; exact p.prop.not_dvd_one⟩ ?_ ?_
  · rintro _ _ ⟨h,i⟩ ⟨g,j⟩
    exact ⟨add_nonneg h g,by rw [size_add h g,p.prop.dvd_mul]; exact not_or.mpr ⟨i,j⟩⟩
  · intro v hv
    refine ⟨v.atom_nn, fun d ↦ a.notMem hv (mem_above.mpr (Subtype.ext ?_))⟩
    rw [size_atom,v.q_eq] at d
    exact ((Nat.prime_dvd_prime_iff_eq p.prop v.p.prop).mp (p.prop.dvd_of_dvd_pow d)).symm

lemma peel (h : 0 ≤ I) (d : p.val ∣ I.size) :
    ∃ v ∈ above K p, ∃ J ≥ 0, J.size = I.size / v.q ∧ I = v.atom + J := by
  have : ¬ Away (above K p) I := fun a ↦ no_dvd h a d
  unfold Away at this
  push Not at this
  obtain ⟨v,hv,ne⟩ := this
  have hj := sub_nonneg.mpr ((v.atom_le h).mpr
    (show 0 < I v from (h v).lt_of_ne' ne))
  refine ⟨v,hv,_,hj,?_,by abel⟩
  have e := size_add v.atom_nn hj
  rw [add_sub_cancel,size_atom] at e
  rw [e,Nat.mul_div_cancel_left _ v.q_pos]

lemma shelf_finite (n : ℕ) : {I : D K | 0 ≤ I ∧ I.size = n}.Finite := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n.eq_zero_or_pos with rfl|hn
    · exact Set.finite_empty.subset (fun I ⟨h,e⟩ ↦ ((size_pos h).ne' e).elim)
    by_cases e : n = 1
    · subst n
      exact (Set.finite_singleton 0).subset (fun I ⟨h,e⟩ ↦ size_one h e)
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd e
    exact (Set.Finite.biUnion (above K ⟨p,hp⟩).finite_toSet (fun v _ ↦
      (ih (n/v.q) (Nat.div_lt_self hn v.one_lt_q)).image (v.atom + ·))).subset (by
        rintro I ⟨h,rfl⟩
        obtain ⟨v,hv,J,hj,eq,e'⟩ := peel (p := ⟨p,hp⟩) h d
        exact Set.mem_iUnion₂.mpr ⟨v,hv,J,⟨hj,eq⟩,e'.symm⟩)

def shelf (K : Type) [Field K] [NumberField K] (n : ℕ) : Finset (D K) :=
  (shelf_finite n).toFinset

@[simp] lemma mem_shelf {n : ℕ} : I ∈ shelf K n ↔ 0 ≤ I ∧ I.size = n := by simp [shelf]

@[simp] lemma shelf_zero : shelf K 0 = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ h ↦
    (size_pos (mem_shelf.mp h).1).ne' (mem_shelf.mp h).2

@[simp] lemma shelf_one : shelf K 1 = {0} := by
  ext; rw [mem_shelf,Finset.mem_singleton]
  exact ⟨fun h ↦ size_one h.1 h.2, by rintro rfl; simp⟩

lemma divisor_nat_nn (n : ℕ) : 0 ≤ divisor (n : K) := by
  simpa using divisor_int (n : 𝓞 K)

lemma size_nat {n : ℕ} (hn : 0 < n) : size (divisor (n : K)) = n ^ deg K := by
  have e := norm_divisor (Units.mk0 (n : K) (Nat.cast_ne_zero.mpr hn.ne'))
  rw [Units.val_mk0, Algebra.norm_natCast, abs_of_pos (by positivity)] at e
  exact Nat.cast_injective (R := ℚ) (by rw [cast_size (divisor_nat_nn _),e,Nat.cast_pow])

lemma size_sum {α : Type*} (t : Finset α) (f : α → D K) (h : ∀ a, 0 ≤ f a) :
    size (∑ a ∈ t, f a) = ∏ a ∈ t, (f a).size := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha,size_add (h _) (Finset.sum_nonneg (fun _ _ ↦ h _)),
      ih,Finset.prod_insert ha]

end D

lemma degree_bound (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :
    ∑ v ∈ above K p, v.f ≤ deg K := by
  have le : ∑ v ∈ above K p, v.atom ≤ divisor (p.val : K) := by
    intro v
    simp only [Finsupp.finsetSum_apply,V.atom_apply,Finset.sum_ite_eq',mem_above]
    split
    · subst p
      exact v.ord_p_pos
    exact D.divisor_nat_nn _ v
  have := D.size_le (Finset.sum_nonneg (fun v _ ↦ V.atom_nn v)) le
  rw [D.size_sum _ _ V.atom_nn,D.size_nat p.prop.pos] at this
  rw [← pow_le_pow_iff_right₀ p.prop.one_lt, ← Finset.prod_pow_eq_pow_sum]
  exact le_trans (le_of_eq (Finset.prod_congr rfl (fun v hv ↦ by
    rw [D.size_atom,v.q_eq,mem_above.mp hv]))) this
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Primary -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical



variable {K : Type} [Field K] [NumberField K]

variable {A : Type*} [AddCommGroup A]
variable {q : D K →+ A} {F G : D K} {x y : Kˣ}


structure Primary (F : D K) (q : D K →+ A) : Prop where
  nn : 0 ≤ F
  respects : Respects F q
  witness : ∀ v ∈ F.bad, ∃ x : Kˣ,
    Near (F-v.atom) x ∧ Away F.bad (divisor (x : K)) ∧ q (divisor (x : K)) ≠ 0

lemma Respects.units (h : Respects F q)
    (hx : Away F.bad (divisor (x : K)))
    (close : ∀ v ∈ F.bad, v.Halo (F v) ((y : K)-x)) :
    q (divisor (y : K)) = q (divisor (x : K)) := by
  have t : Tight F.bad 0 x := fun v hv ↦ ⟨x.ne_zero,hx v hv⟩
  rw [← sub_eq_zero,← map_sub,← divisor_div y.ne_zero x.ne_zero,← Units.val_div_eq_div_val]
  apply h
  rw [Units.val_div_eq_div_val]
  exact t.near_div (fun v hv ↦ by simpa using close v hv)

omit [NumberField K] in
lemma D.atom_le {v : V K} (h : 0 ≤ F) (hv : v ∈ F.bad) : v.atom ≤ F :=
  (v.atom_le h).mpr (D.mem_bad.mp hv)

lemma Primary.integral (h : Primary F q) {v : V K} (hv : v ∈ F.bad) :
    ∃ u : Kˣ, Tight F.bad 0 u ∧ (u : K) ∈ D.lat 0 ∧
      (u : K)-1 ∈ D.lat (F-v.atom) ∧ q (divisor (u : K)) ≠ 0 := by
  obtain ⟨x,n,a,ne⟩ := h.witness v hv
  obtain ⟨u,t,le,close⟩ := approximate_tight (t := F.bad) (J := 0) (a := fun _ ↦ (x : K))
    (fun w hw ↦ ⟨x.ne_zero,a w hw⟩) F
  have hu := (lat_iff u.ne_zero).mpr le
  refine ⟨u,t,hu,V.lat.mpr (fun w ↦ ?_),by rwa [h.respects.units a close]⟩
  have l := sub_le_self F v.atom_nn
  by_cases hw : w ∈ D.bad (F-v.atom)
  · exact (n.close (fun w hw ↦ (close w (D.bad_mono l hw)).mono (l w))) w hw
  exact ((V.lat.mp hu w).sub w.one_at.halo).mono (not_lt.mp (mt D.mem_bad.mpr hw))

private lemma lower {v : V K} (hv : v ∈ F.bad)
    (kills : ∀ x : Kˣ, Near (F-v.atom) x → Away F.bad (divisor (x : K)) →
      q (divisor (x : K)) = 0) :
    ∃ q', Respects (F-v.atom) q' ∧ ∀ I, Away F.bad I → q' I = q I := by
  set G := F - v.atom
  have other {w : V K} (hw : w ∈ F.bad) (hne : v ≠ w) : w ∈ G.bad := by
    simpa [G,V.atom_apply,hne] using hw
  by_cases inG : v ∈ G.bad
  · exact ⟨q, fun x n ↦ kills x n (n.away.mono fun w hw ↦ by
      by_cases h : v = w
      · exact h ▸ inG
      exact other hw h),fun _ _ ↦ rfl⟩
  obtain ⟨u,near,a,_⟩ := (Away.atom inG).neg.move F.bad
  have one : divisor (u : K) v = 1 := by
    have := a v hv
    simp [V.atom_apply] at this
    omega
  let f : D K →+ D K :=
    { toFun := fun I ↦ I - I v • divisor (u : K)
      map_zero' := by simp
      map_add' := by intros; rw [Finsupp.add_apply,add_smul]; abel }
  refine ⟨q.comp f, fun x n ↦ ?_, fun I h ↦ ?_⟩
  · let b := divisor (x : K) v
    let y := x / u^b
    have ny : Near G y := by simpa [y] using n.div (near.zpow b)
    have eq : divisor (y : K) = divisor (x : K) - b • divisor (u : K) := by
      rw [show (y : K) = (x : K) / (u : K)^b by simp [y],
        divisor_div x.ne_zero (zpow_ne_zero _ u.ne_zero), divisor_zpow]
    change q (divisor (x : K) - b • _) = 0
    rw [← eq]
    apply kills y ny
    intro w hw
    by_cases h : v = w
    · rw [← h,eq]; simp [one,b]
    exact ny.away w (other hw h)
  · change q (I - I v • _) = _
    rw [h v hv,zero_smul,sub_zero]

lemma Respects.primary (h : Respects F q) (nn : 0 ≤ F) :
    ∃ G ≤ F, ∃ q', Primary G q' ∧ ∀ I, Away F.bad I → q' I = q I := by
  induction e : F.size using Nat.strong_induction_on generalizing F q with
  | ind n ih =>
    by_cases pr : Primary F q
    · exact ⟨_,le_rfl,_,pr,fun _ _ ↦ rfl⟩
    replace pr := mt (Primary.mk nn h) pr
    push Not at pr
    obtain ⟨v,hv,kills⟩ := pr
    obtain ⟨q',h',a⟩ := lower hv kills
    have nn' := sub_nonneg.mpr (D.atom_le nn hv)
    have le := sub_le_self F v.atom_nn
    have lt : (F-v.atom).size < n := by
      calc
        _ < (F-v.atom).size * v.atom.size :=
          lt_mul_of_one_lt_right (D.size_pos nn') (by rw [D.size_atom]; exact v.one_lt_q)
        _ = n := by rw [← D.size_add nn' v.atom_nn, sub_add_cancel,e]
    obtain ⟨G,le',r,p,a'⟩ := ih _ lt h' nn' rfl
    exact ⟨G,le'.trans le,r,p,fun I hi ↦
      (a' I (hi.mono (D.bad_mono le))).trans (a I hi)⟩

lemma Smooth.primary {t : Finset (V K)} (h : Smooth t q) :
    ∃ F : D K, F.bad ⊆ t ∧ ∃ q', Primary F q' ∧ ∀ I, Away t I → q' I = q I := by
  obtain ⟨n,h⟩ := h
  obtain ⟨F,le,r⟩ := h.primary (deep_nn _ _)
  exact ⟨F,by simpa using D.bad_mono le,by simpa using r⟩

lemma Primary.of_zero (h : Respects 0 q) : Primary 0 q :=
  ⟨le_rfl,h,by simp⟩

lemma Primary.zero : Primary (0 : D K) (0 : D K →+ A) :=
  of_zero (fun _ _ ↦ rfl)

lemma Primary.neg (h : Primary F q) : Primary F (-q) where
  nn := h.nn
  respects x n := by simp [h.respects x n]
  witness v hv := by simpa using h.witness v hv

lemma Primary.eq_zero (h : Primary F q) (z : ∀ I, Away F.bad I → q I = 0) :
    F = 0 ∧ q = 0 := by
  have : F = 0 := by
    ext v
    apply D.zero_off h.nn
    intro hv
    obtain ⟨x,_,a,ne⟩ := h.witness v hv
    exact ne (z _ a)
  subst F
  exact ⟨rfl, AddMonoidHom.ext (fun I ↦ z I (by simpa using Away.empty I))⟩

private lemma witness_add {r : D K →+ A}
    (h : Primary F q) (g : Primary G r) (d : Disjoint F.bad G.bad)
    {v : V K} (hv : v ∈ F.bad) :
    ∃ y : Kˣ, Near (F+G-v.atom) y ∧ Away (D.bad (F+G)) (divisor (y : K)) ∧
      (q+r) (divisor (y : K)) ≠ 0 := by
  obtain ⟨x,n,a,ne⟩ := h.witness v hv
  obtain ⟨y,close,_⟩ := approximate 0 (F.bad ∪ G.bad)
    (fun w ↦ if w ∈ F.bad then (x : K) else 1) (fun w ↦ F w + G w)
  have gzero : ∀ w ∈ F.bad, G w = 0 :=
    fun _ hw ↦ D.zero_off g.nn (Finset.disjoint_left.mp d hw)
  have cf : ∀ w ∈ F.bad, w.Halo (F w) ((y : K)-x) := by
    intro w hw
    simpa only [ite_eq_left hw, gzero w hw, add_zero] using close w (Finset.mem_union_left _ hw)
  have ty : Tight F.bad 0 y :=
    Tight.close (x := (x : K)) (fun w hw ↦ ⟨x.ne_zero,a w hw⟩) (by simpa using cf)
  have ng : Near G y := by
    intro w hw
    have hf := Finset.disjoint_left.mp d.symm hw
    simpa only [ite_eq_right hf, D.zero_off h.nn hf, zero_add] using close w (Finset.mem_union_right _ hw)
  rw [D.bad_add h.nn g.nn]
  refine ⟨y,fun w hw ↦ ?_, Away.union (fun w hw ↦ (ty w hw).2) ng.away, ?_⟩
  · by_cases hf : w ∈ F.bad
    · have le := sub_le_self F v.atom_nn
      have near : Near (F-v.atom) y :=
        n.close (fun w hw ↦ (cf w (D.bad_mono le hw)).mono (le w))
      have eq : (F+G-v.atom) w = (F-v.atom) w := by simp [gzero w hf]
      rw [eq]
      exact near w (D.mem_bad.mpr (eq ▸ D.mem_bad.mp hw))
    · have le : (F+G-v.atom) w ≤ G w := by simpa [D.zero_off h.nn hf] using v.atom_nn w
      exact (ng w (D.mem_bad.mpr ((D.mem_bad.mp hw).trans_le le))).mono le
  · rwa [AddMonoidHom.add_apply, h.respects.units a cf, g.respects y ng, add_zero]

lemma Primary.add {r : D K →+ A} (h : Primary F q) (g : Primary G r)
    (d : Disjoint F.bad G.bad) : Primary (F+G) (q+r) where
  nn := add_nonneg h.nn g.nn
  respects x n := by
    rw [AddMonoidHom.add_apply, h.respects x (n.mono (le_add_of_nonneg_right g.nn)),
      g.respects x (n.mono (le_add_of_nonneg_left h.nn)), add_zero]
  witness v hv := by
    rw [D.bad_add h.nn g.nn,Finset.mem_union] at hv
    rcases hv with hv|hv
    · exact witness_add h g d hv
    rw [add_comm F,add_comm q]
    exact witness_add g h d.symm hv
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Paint -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical



open DirSeries Filter
open scoped Topology ComplexConjugate


abbrev Phase := Additive Circle

def glow (z : Phase) : ℂ := z.toMul

lemma glow_injective : Function.Injective glow := fun _ _ h ↦ Subtype.ext h

@[simp] lemma glow_zero : glow 0 = 1 := rfl
lemma glow_add (x y : Phase) : glow (x+y) = glow x * glow y := rfl
lemma glow_neg (x : Phase) : glow (-x) = conj (glow x) := Circle.coe_inv_eq_conj _
lemma glow_sub (x y : Phase) : glow (x-y) = glow x / glow y := by simp [glow]
lemma glow_nsmul (n : ℕ) (x : Phase) : glow (n • x) = glow x ^ n := by simp [glow]
lemma glow_zsmul (n : ℤ) (x : Phase) : glow (n • x) = glow x ^ n := by simp [glow]

@[simp] lemma norm_glow (x : Phase) : ‖glow x‖ = 1 := by simp [glow]
lemma glow_ne (x : Phase) : glow x ≠ 0 := by simp [glow]
@[simp] lemma glow_eq_one {x : Phase} : glow x = 1 ↔ x = 0 := by
  rw [← glow_zero, glow_injective.eq_iff]

abbrev Tint (K : Type) [Field K] := D K →+ Phase

namespace Paint

variable {K : Type} [Field K]
variable (t : Finset (V K)) (χ : Tint K)


def val (J : D K) := if Away t J then glow (χ J) else 0

lemma norm_val_le (J : D K) : ‖val t χ J‖ ≤ 1 := by unfold val; split <;> simp

@[simp] lemma val_zero : val t χ 0 = 1 := by simp [val,Away.zero]

lemma val_conj (J : D K) : val t (-χ) J = conj (val t χ J) := by
  unfold val; split <;> simp [glow_neg]

lemma away_add {I J : D K} (hi : 0 ≤ I) (hj : 0 ≤ J) :
    Away t (I+J) ↔ Away t I ∧ Away t J := by
  refine ⟨fun h ↦ ?_,fun h ↦ h.1.add h.2⟩
  have e := fun v hv ↦ (add_eq_zero_iff_of_nonneg (hi v) (hj v)).mp (h v hv)
  exact ⟨fun v hv ↦ (e v hv).1,fun v hv ↦ (e v hv).2⟩

lemma val_add {I J : D K} (hi : 0 ≤ I) (hj : 0 ≤ J) :
    val t χ (I+J) = val t χ I * val t χ J := by
  by_cases h : Away t I <;> simp [val,away_add t hi hj,h,glow_add]

lemma val_atom (v : V K) :
    val t χ v.atom = if v ∈ t then 0 else glow (χ v.atom) := by
  unfold val
  split
  next a =>
    rw [ite_eq_right]
    intro hv
    simpa [V.atom_apply] using a v hv
  next a => rw [ite_eq_left (by_contra fun hv ↦ a (Away.atom hv))]

variable [NumberField K]

def leaf (v : V K) : Leaf :=
  ⟨v.p,v.f,v.f_pos,val t χ v.atom,norm_val_le ..⟩

lemma leaf_n (v : V K) : (leaf t χ v).n = v.q := v.q_eq.symm

lemma leaf_apply (v : V K) (q : PP) :
    (leaf t χ v).echo q = if q.p = v.p ∧ v.f ∣ q.k then
      v.f * val t χ v.atom ^ (q.k / v.f) else 0 := rfl

lemma leaf_zero {v : V K} (hv : v ∈ t) : (leaf t χ v).echo = 0 :=
  Leaf.echo_zero _ (show val _ _ _ = _ by rw [val_atom,ite_eq_left hv])

def pulse (q : PP) := ∑ v ∈ above K q.p, (leaf t χ v).echo q

lemma pulse_bound (q : PP) : ‖pulse t χ q‖ ≤ deg K :=
  (norm_sum_le ..).trans ((Finset.sum_le_sum
    (fun v _ ↦ (show ‖(leaf t χ v).echo q‖ ≤ (v.f : ℝ) from Leaf.wtAt_bound ..))).trans
      (by exact_mod_cast degree_bound K q.p))

def echo : Echo := ⟨pulse t χ,_,Nat.cast_nonneg _,pulse_bound t χ⟩

lemma echo_apply (q : PP) : echo t χ q = ∑ v ∈ above K q.p, (leaf t χ v).echo q := rfl

lemma echo_part (p : Nat.Primes) :
    Echo.part p (echo t χ) = ∑ v ∈ above K p, (leaf t χ v).echo := by
  apply Echo.ext; intro q
  rw [Echo.part_apply,Echo.sum_apply]
  split
  · subst p; rfl
  · exact (Finset.sum_eq_zero (fun v hv ↦ by
      rw [leaf_apply,ite_eq_right]; rw [mem_above.mp hv]; exact fun h ↦ ‹q.p ≠ p› h.1)).symm

lemma echo_bar : echo t (-χ) = (echo t χ).bar := by
  apply Echo.ext; intro q
  rw [echo_apply,Echo.bar_apply,echo_apply,map_sum]
  refine Finset.sum_congr rfl (fun v hv ↦ ?_)
  rw [leaf_apply,leaf_apply,val_conj]
  split <;> simp

lemma echo_congr (η : Tint K) (h : ∀ v ∉ t, χ v.atom = η v.atom) :
    echo t χ = echo t η := by
  apply Echo.ext; intro q
  rw [echo_apply,echo_apply]
  refine Finset.sum_congr rfl (fun v _ ↦ ?_)
  rw [leaf_apply,leaf_apply,val_atom,val_atom]
  by_cases hv : v ∈ t <;> simp [hv,h]

lemma spark (h : Smooth t χ) {J : D K} (a : Away t J) : Spark (glow (χ J)) := by
  have := h.toImage_quot.finite
  let := Fintype.ofFinite (awayImage t χ)
  have e : Nat.card (awayImage t χ) • toImage t χ J = 0 := by
    rw [Nat.card_eq_fintype_card,card_nsmul_eq_zero]
  refine ⟨Nat.card (awayImage t χ),Nat.card_pos,?_⟩
  rw [← glow_nsmul,glow_eq_one, ← a.toImage_val]
  exact congrArg Subtype.val e

lemma organic (h : Smooth t χ) : echo t χ ∈ Echo.organic := by
  intro p
  rw [echo_part]
  apply sum_mem
  intro v _
  by_cases hv : v ∈ t
  · rw [leaf_zero _ _ hv]
    exact zero_mem _
  apply Echo.leaf_finite
  change Spark (val _ _ _)
  rw [val_atom,ite_eq_right hv]
  exact spark _ _ h (Away.atom hv)

lemma leaf_insert (v w : V K) (ne : w ≠ v) :
    (leaf (insert v t) χ w).echo = (leaf t χ w).echo := by
  apply Echo.ext; intro q
  simp [leaf_apply,val_atom,ne]

lemma echo_insert (v : V K) :
    echo (insert v t) χ = echo t χ - (leaf t χ v).echo := by
  apply Echo.ext; intro q
  rw [Echo.sub_apply, eq_sub_iff_add_eq, add_comm,eq_comm, ← sub_eq_iff_eq_add]
  have one (w : V K) :
      (leaf t χ w).echo q - (leaf (insert v t) χ w).echo q =
        if w = v then (leaf t χ v).echo q else 0 := by
    split
    · subst w; rw [leaf_zero _ _ (Finset.mem_insert_self ..), Echo.zero_apply,sub_zero]
    · rw [leaf_insert _ _ _ _ ‹_›,sub_self]
  rw [echo_apply,echo_apply, ← Finset.sum_sub_distrib]
  simp_rw [one]
  simp only [Finset.sum_ite_eq',mem_above]
  split
  · rfl
  rw [leaf_apply,ite_eq_right]
  exact fun h ↦ ‹v.p ≠ q.p› h.1.symm

def count (n : ℕ) := ∑ J ∈ D.shelf K n, val t χ J

lemma count_insert (v : V K) (n : ℕ) :
    count (insert v t) χ n = count t χ n - (leaf t χ v).u * pushCoeff v.q (count t χ) n := by
  rw [eq_sub_iff_add_eq, add_comm,eq_comm, ← sub_eq_iff_eq_add,
    count,count,← Finset.sum_sub_distrib]
  have step (J : D K) (h : 0 ≤ J) :
      val t χ J - val (insert v t) χ J = if v.atom ≤ J then val t χ J else 0 := by
    have e : Away (insert v t) J ↔ J v = 0 ∧ Away t J := by simp [Away]
    rw [v.atom_le h]
    have : 0 ≤ J v := h v
    rcases this.eq_or_lt with hv|hv
    · simp [val,e,← hv]
    · rw [ite_eq_left (show 1 ≤ J v from hv)]
      simp [val,e,hv.ne']
  rw [Finset.sum_congr rfl (fun J hj ↦ step J (D.mem_shelf.mp hj).1),
    ← Finset.sum_filter]
  by_cases d : v.q ∣ n
  · rw [pushCoeff,ite_eq_left d,count, Finset.mul_sum]
    refine (Finset.sum_bij (fun J _ ↦ v.atom + J) ?_ ?_ ?_ ?_).symm
    · intro J h
      obtain ⟨hj,e⟩ := D.mem_shelf.mp h
      rw [Finset.mem_filter,D.mem_shelf,D.size_add v.atom_nn hj,D.size_atom,e,Nat.mul_div_cancel' d]
      exact ⟨⟨add_nonneg v.atom_nn hj,rfl⟩,le_add_of_nonneg_right hj⟩
    · exact fun _ _ _ _ ↦ add_left_cancel
    · intro I hi
      rw [Finset.mem_filter,D.mem_shelf] at hi
      have h := sub_nonneg.mpr hi.2
      have e := D.size_add v.atom_nn h
      rw [D.size_atom,add_sub_cancel,hi.1.2] at e
      exact ⟨_,D.mem_shelf.mpr ⟨h,by rw [e,Nat.mul_div_cancel_left _ v.q_pos]⟩,
  /- -/ add_sub_cancel ..⟩
    · exact fun J h ↦ (val_add t χ v.atom_nn (D.mem_shelf.mp h).1).symm
  rw [pushCoeff,ite_eq_right d,mul_zero]
  apply Finset.sum_eq_zero
  intro I hi
  rw [Finset.mem_filter,D.mem_shelf] at hi
  have := D.size_dvd v.atom_nn hi.2
  rw [D.size_atom,hi.1.2] at this
  exact (d this).elim

lemma coeff (n : ℕ) : (echo t χ).coeff n = count t χ n := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    rcases n.eq_zero_or_pos with rfl|hn
    · simp [count]
    by_cases o : n = 1
    · subst n; simp [count]
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd o
    let l : Nat.Primes := ⟨p,hp⟩
    let P (u : Finset (V K)) := (echo u χ).coeff n = count u χ n
    have ins (u) (v) : P (insert v u) → P u := by
      unfold P
      have push : pushCoeff v.q (echo u χ).coeff n = pushCoeff v.q (count u χ) n := by
        rw [pushCoeff,pushCoeff,ih _ (Nat.div_lt_self hn v.one_lt_q)]
      rw [echo_insert,Leaf.coeff_sub,count_insert,leaf_n,push]
      exact sub_left_inj.mp
    have more (s : Finset (V K)) : P (s ∪ t) → P t := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert v s _ hs => rw [Finset.insert_union]; exact hs ∘ ins _ _
    apply more (above K l)
    unfold P
    rw [Echo.coeff_fade _ l _ d]
    · refine (Finset.sum_eq_zero (fun I hi ↦ ?_)).symm
      apply ite_eq_right
      rw [D.mem_shelf] at hi
      exact fun a ↦ D.no_dvd hi.1 (a.mono Finset.subset_union_left) (hi.2.symm ▸ d)
    · intro q e
      rw [echo_apply,e]
      apply Finset.sum_eq_zero
      intro v hv
      rw [leaf_zero _ _ (Finset.mem_union_left _ hv)]
      rfl

def ink (J : D K) := if 0 ≤ J then val t χ J else 0

private lemma card_coeff (n : ℕ) :
    (echo ∅ (0 : Tint K)).coeff n = (D.shelf K n).card := by
  rw [coeff,count]
  simp [val,Away.empty]

lemma hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun J : D K ↦ ink t χ J * Complex.exp (-s * Real.log J.norm))
      ((echo t χ).L s) := by
  let f (x : Σ n, D.shelf K n) := val t χ x.2 * wt s x.1
  have normSum : Summable (fun x : Σ n, D.shelf K n ↦ ‖wt s x.1‖) := by
    rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun n ↦ (hasSum_fintype _).summable, ?_⟩
    apply ((echo ∅ (0 : Tint K)).hasSum hs).summable.norm.congr
    intro n
    rw [norm_mul,card_coeff]
    simp
  have sum : Summable f := normSum.of_norm_bounded fun x ↦ by
    unfold f
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_val_le ..)
  have total : HasSum f ((echo t χ).L s) := by
    apply ((echo t χ).hasSum hs).sigma_of_hasSum _ sum
    intro n
    rw [coeff,count,← Finset.sum_attach,Finset.sum_mul]
    exact hasSum_fintype _
  let i (x : Σ n, D.shelf K n) := x.2.val
  have inj : Function.Injective i := by
    rintro ⟨_,I,h⟩ ⟨_,J,j⟩ (e : I = J)
    subst J
    obtain ⟨_,rfl⟩ := D.mem_shelf.mp h
    obtain ⟨_,rfl⟩ := D.mem_shelf.mp j
    rfl
  rw [← inj.hasSum_iff]
  · apply total.congr_fun
    rintro ⟨n,I,h⟩
    obtain ⟨hi,rfl⟩ := D.mem_shelf.mp h
    simp [f,i,ink,hi,wt, ← D.cast_size hi]
  · intro I h
    have ne : ¬0 ≤ I := fun hi ↦ h ⟨⟨_,I,D.mem_shelf.mpr ⟨hi,rfl⟩⟩,rfl⟩
    rw [ink,ite_eq_right ne,zero_mul]

end Paint
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Hum -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North Filter Topology


structure Hum (K : Type) [Field K] where
  val : Emb K → GQ → Phase
  mul {a : Emb K} {g h : GQ} (hg : g ∈ a.den) (hh : h ∈ a.den) :
    val a (g*h) = val a g + val a h
  move {a : Emb K} (h : GQ) {g} (hg : g ∈ (h • a).den) :
    val (h • a) g = val a (h⁻¹*g*h)
  quiet (a : Emb K) : ∀ᶠ g in 𝓝 1, g ∈ a.den → val a g = 0

namespace Hum
variable {K : Type} [Field K] (χ η : Hum K)

lemma one (a) : χ.val a 1 = 0 := (χ.quiet a).self_of_nhds (one_mem _)

lemma inv {a : Emb K} {g} (hg : g ∈ a.den) : χ.val a g⁻¹ = -χ.val a g :=
  eq_neg_of_add_eq_zero_left (by rw [← χ.mul (a.den.inv_mem hg) hg, inv_mul_cancel,χ.one])

instance : Sub (Hum K) where
  sub χ η := {
    val a g := χ.val a g - η.val a g
    mul hg hh := by rw [χ.mul hg hh,η.mul hg hh]; abel
    move h _ hg := by rw [χ.move h hg,η.move h hg]
    quiet a := ((χ.quiet a).and (η.quiet a)).mono fun _ m hg ↦ by rw [m.1 hg,m.2 hg,sub_self]
  }

lemma sub_val (a g) : (χ-η).val a g = χ.val a g - η.val a g := rfl

def hush (a : Emb K) : Subgroup GQ where
  carrier := {g | g ∈ a.den ∧ χ.val a g = 0}
  one_mem' := ⟨one_mem _, χ.one _⟩
  mul_mem' hg hh := ⟨a.den.mul_mem hg.1 hh.1, (χ.mul hg.1 hh.1).trans (by rw [hg.2,hh.2,zero_add])⟩
  inv_mem' hg := ⟨a.den.inv_mem hg.1, (χ.inv hg.1).trans (by rw [hg.2,neg_zero])⟩

lemma hush_smul (a : Emb K) (h g : GQ) :
    g ∈ χ.hush (h • a) ↔ h⁻¹*g*h ∈ χ.hush a := by
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [← Emb.den_smul]
  exact and_congr_right fun e ↦ by rw [χ.move h e]

def Pure (p : Nat.Primes) :=
  ∀ g ∈ inertia p, ∀ a : Emb K, loc p g ∈ χ.hush a

def On (S : Finset Nat.Primes) := ∀ p ∉ S, χ.Pure p

lemma Pure.glass {χ : Hum K} {p} (h : χ.Pure p) : Glassy K p :=
  fun g hg a ↦ (h g hg a).1

lemma Pure.sub {χ η : Hum K} {p} (h : χ.Pure p) (k : η.Pure p) : (χ-η).Pure p :=
  fun g hg a ↦ ⟨(h g hg a).1, by rw [sub_val,(h g hg a).2,(k g hg a).2,sub_self]⟩

variable [NumberField K]

lemma hush_open (a : Emb K) : IsOpen (χ.hush a : Set GQ) :=
  Subgroup.isOpen_of_mem_nhds _ (((a.den_open.eventually_mem (one_mem _)).and
    (χ.quiet a)).mono fun _ e ↦ ⟨e.1,e.2 e.1⟩)

lemma usual : ∀ᶠ p in cofinite, χ.Pure p := by
  obtain ⟨a⟩ : Nonempty (Emb K) := inferInstance
  refine (eventual_inertia _ ((χ.hush_open a).mem_nhds (one_mem _))).mono
    (fun p hp g hg b ↦ ?_)
  obtain ⟨t,rfl⟩ := a.trans b
  exact (χ.hush_smul ..).mpr (hp g hg t)

def ping (v : V K) : Phase :=
  if Glassy K v.p then χ.val (send (v := v) rfl).choose (fr v.p ^ v.f) else 0

def tint : Tint K :=
  Finsupp.liftAddHom fun v ↦ {
    toFun := (· • χ.ping v)
    map_zero' := zero_smul ..
    map_add' _ _ := add_smul ..
  }

lemma atom (v : V K) : χ.tint v.atom = χ.ping v := by
  rw [tint,V.atom,Finsupp.liftAddHom_apply_single]
  exact one_smul ..

lemma sub_ping (v) : (χ-η).ping v = χ.ping v - η.ping v := by
  unfold ping; split
  · rfl
  · simp

lemma ping_eq {p} (g : Glassy K p) {v : V K} (a : Emb K) (e : post p a = v) :
    χ.ping v = χ.val a (fr p ^ v.f) := by
  obtain rfl : p = v.p := by rw [← e,post_p]
  let b := (send (v := v) rfl).choose
  have eb : post v.p b = v := (send (v := v) rfl).choose_spec
  obtain ⟨z,rfl⟩ := (g.fiber b a).mp (eb.trans e.symm)
  have fix : fr v.p ^ v.f ∈ (fr v.p ^ z • b).den := by
    change _ • _ = _
    simpa [e] using g.fixes (fr v.p ^ z • b)
  rw [ping,ite_eq_left g,χ.move _ fix,mul_assoc,((Commute.refl _).pow_left _).zpow_right z |>.eq,
    inv_mul_cancel_left]

lemma across (a b : Emb K) {g} (hg : g ∈ b.den) :
    ∃ t ∈ a.den, χ.val a t = χ.val b g := by
  obtain ⟨u,rfl⟩ := a.trans b
  exact ⟨_, (a.den_smul ..).mp hg, (χ.move u hg).symm⟩

def tones : AddSubgroup Phase where
        carrier := {x | ∀ a, ∃ t ∈ a.den, χ.val a t = x}
        zero_mem' a := ⟨_,one_mem _,χ.one a⟩
  /- -/ add_mem' hx hy a :=
          let ⟨g,hg,e⟩ := hx a; let ⟨h,hh,f⟩ := hy a
          ⟨_,a.den.mul_mem hg hh,by rw [χ.mul hg hh,e,f]⟩
        neg_mem' hx a :=
          let ⟨g,hg,e⟩ := hx a; ⟨_,a.den.inv_mem hg,by rw [χ.inv hg,e]⟩

lemma tone {a : Emb K} {g} (hg : g ∈ a.den) : χ.val a g ∈ χ.tones :=
  fun b ↦ χ.across b a hg

omit [NumberField K] in
lemma hits (a) (x : χ.tones) : ∃ t ∈ a.den, χ.val a t = x.val :=
  x.prop a

lemma ping_tone : ∀ v, χ.ping v ∈ χ.tones :=
  every_post fun p a ↦ by
    by_cases g : Glassy K p
    · rw [χ.ping_eq g a rfl]; exact χ.tone (g.fixes _)
    · rw [ping,ite_eq_right (by simpa)]
      exact zero_mem _

def order := Nat.card χ.tones

lemma extend (a : Emb K) (v : GQ → Phase)
    (mul : ∀ g ∈ a.den, ∀ h ∈ a.den, v (g*h) = v g + v h)
    (quiet : ∀ᶠ g in 𝓝 1, g ∈ a.den → v g = 0) :
    ∃ χ : Hum K, ∀ g ∈ a.den, χ.val a g = v g := by
  choose f e using a.trans
  have mem {b g} (hg : g ∈ b.den) : (f b)⁻¹*g*f b ∈ a.den := (a.den_smul ..).mp (by rwa [e])
  let val (b : Emb K) (g) := v ((f b)⁻¹*g*f b)
  have at' (x : GQ) (g) (hg : g ∈ (x • a).den) : val (x • a) g = v (x⁻¹*g*x) := by
    let t := f (x • a)
    have mt : t⁻¹*x ∈ a.den := by
      change (f (x • a))⁻¹ * x ∈ a.den
      change _ • a = a
      rw [mul_smul,inv_smul_eq_iff,e]
    apply add_right_cancel (b := v (t⁻¹*x))
    rw [add_comm (v (x⁻¹*g*x)), ← mul _ mt _ ((a.den_smul ..).mp hg)]
    unfold val
    rw [← mul _ (mem hg) _ mt]
    congr 1; dsimp only [t]; group
  refine ⟨{
    val := val
    mul hg hh := by
      unfold val
      rw [← mul _ (mem hg) _ (mem hh)]
      congr 1; group
    move {b} y {g} hg := by
      obtain ⟨x,rfl⟩ := a.trans b
      rw [at' x _ ((Emb.den_smul ..).mp hg)]
      rw [← mul_smul] at hg ⊢
      rw [at' _ _ hg]
      rw [mul_inv_rev]; simp only [mul_assoc]
    quiet b := by
      have t : Tendsto (fun g ↦ (f b)⁻¹*g*f b) (𝓝 1) (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (f b)⁻¹)).mul
          (tendsto_id (x := 𝓝 (1:GQ)))).mul (tendsto_const_nhds (x := f b))
      exact (t.eventually quiet).mono fun _ h m ↦ h (mem m)
  }, fun g hg ↦ ?_⟩
  simpa using at' 1 g (by simpa)

end Hum
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Load -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Filter Topology DirSeries



namespace Echo

variable {E F : Echo} {z w : ℂ}

def Load (E : Echo) (z : ℂ) :=
  Tendsto (fun x : ℝ ↦ (x - 1 : ℂ) * E.slope x) (𝓝[>] 1) (𝓝 z)

lemma Load.add (h : E.Load z) (g : F.Load w) : (E+F).Load (z+w) := by
  refine (Tendsto.add h g).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
  have hx' : 1 < (x:ℂ).re := hx
  rw [← mul_add]
  exact congrArg _ ((E.slope_hasSum hx').add (F.slope_hasSum hx') |>.unique
    ((slope_hasSum (E+F) hx').congr_fun fun _ ↦ by simp [add_mul]))

lemma Load.mul (h : E.Load z) (c : ℂ) : (c • E).Load (c*z) := by
  refine (Tendsto.const_mul c h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
  have hx' : 1 < (x:ℂ).re := hx
  rw [mul_left_comm]
  exact congrArg _ (((E.slope_hasSum hx').mul_left c).unique
    ((slope_hasSum (c • E) hx').congr_fun fun _ ↦ by simp [mul_assoc]))

lemma Load.sub (h : E.Load z) (g : F.Load w) : (E-F).Load (z-w) := by
  simpa [sub_eq_add_neg] using h.add (g.mul (-1))

lemma load_small (h : ∀ᶠ p in cofinite, E (p,1) = 0) : E.Load 0 := by
  have ha : Abs E.logWt (2/3) := by
    obtain ⟨B,hB,b⟩ := E.bound
    have tail : Abs (fun q ↦ if q.k = 1 then 0 else E.logWt q) (2/3) :=
      abs_of_power_bound 2 (by norm_num) (by norm_num) B hB fun q ↦ by
        split
        · simp
        · intro _
          refine ⟨by exact_mod_cast (by have := q.k_pos; omega : 2 ≤ q.k), ?_⟩
          rw [logWt,norm_div,Complex.norm_natCast]
          exact (div_le_self (norm_nonneg _) (by exact_mod_cast q.k_pos)).trans (b q)
    refine Summable.congr_cofinite tail
      ((h.image (fun p ↦ ((p,1) : PP))).subset ?_)
    rintro ⟨p,k⟩ hn
    by_cases hk : k = 1
    · subst k
      exact ⟨p,fun (he : E (p,1) = 0) ↦ hn (by simp [logWt,he]),rfl⟩
    · exact (hn (by simp [PP.k,hk])).elim
  have hc : ContinuousAt E.slope 1 :=
    ((ha.diff (by norm_num : (2:ℝ)/3 < 3/4)).hasDerivAt (by norm_num)).continuousAt
  have t : Tendsto Complex.ofReal (𝓝[>] 1) (𝓝 1) := by
    simpa [ContinuousWithinAt] using (Complex.continuous_ofReal.continuousWithinAt (x := 1) (s := Set.Ioi 1))
  simpa [Load] using (t.sub_const 1).mul (hc.tendsto.comp t)

lemma Load.nn_all (h : E.Load z) (hn : ∀ q, 0 ≤ (E q).re) : 0 ≤ z.re := by
  refine ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp h) ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
  have hs := Complex.reCLM.hasSum (E.slope_hasSum (show 1 < (x:ℂ).re from hx))
  have hp : 0 ≤ (E.slope x).re := hs.nonneg (fun q ↦ by
    have hw : wt x (ppn q) = ↑(Real.exp (-x * Real.log (ppn q))) := by simp [wt]
    simpa [hw, Complex.mul_re, -Complex.ofReal_exp] using mul_nonneg (hn q)
      (mul_nonneg (PNT.logp_pos q.p).le (Real.exp_pos (-x * Real.log (ppn q))).le))
  simpa [Complex.mul_re] using mul_nonneg (sub_nonneg.mpr hx.le) hp

lemma Load.nn (h : E.Load z) (hn : ∀ᶠ p in cofinite, 0 ≤ (E (p,1)).re) : 0 ≤ z.re := by
  obtain ⟨B,hB,b⟩ := E.bound
  let F : Echo := ⟨fun q ↦ if 0 ≤ (E q).re then 0 else E q,B,hB,
    fun q ↦ by beta_reduce; split; simpa; exact b q⟩
  have hf : F.Load 0 := load_small (hn.mono fun p hp ↦ ite_eq_left hp)
  rw [← sub_zero z]
  refine (h.sub hf).nn_all fun q ↦ ?_
  change 0 ≤ (E q - if 0 ≤ (E q).re then 0 else E q).re
  split <;> simp_all

end Echo


def Score (f : Nat.Primes → ℂ) (z : ℂ) : Prop :=
  ∃ E : Echo, E.Load z ∧ ∀ᶠ p in cofinite, E (p,1) = f p

namespace Score

variable {f g : Nat.Primes → ℂ} {z w : ℂ}

lemma congr (h : Score f z) (e : f =ᶠ[cofinite] g) : Score g z :=
  let ⟨E,h,a⟩ := h; ⟨E,h, (a.and e).mono (fun _ h ↦ h.1.trans h.2)⟩

lemma zero : Score (fun _ ↦ 0) 0 := ⟨0,Echo.load_small (by simp),by simp⟩

lemma add (a : Score f z) (b : Score g w) : Score (fun p ↦ f p + g p) (z+w) :=
  let ⟨E,h,u⟩ := a; let ⟨F,j,v⟩ := b
  ⟨_,h.add j,(u.and v).mono fun _ k ↦ by rw [Echo.add_apply,k.1,k.2]⟩

lemma mul (a : Score f z) (c : ℂ) : Score (fun p ↦ c * f p) (c*z) :=
  let ⟨_,h,u⟩ := a; ⟨_,h.mul c,u.mono fun _ k ↦ by rw [Echo.smul_apply,k]⟩

lemma sum {ι : Type*} {F : ι → Nat.Primes → ℂ} {z : ι → ℂ}
    (t : Finset ι) (h : ∀ i ∈ t, Score (F i) (z i)) :
    Score (fun p ↦ ∑ i ∈ t, F i p) (∑ i ∈ t, z i) := by
  induction t using Finset.induction with
  | empty => simpa using zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

lemma le (a : Score f z) (b : Score g w)
    (h : ∀ᶠ p in cofinite, (f p).re ≤ (g p).re) : z.re ≤ w.re := by
  obtain ⟨E,hE,u⟩ := a
  obtain ⟨F,hF,v⟩ := b
  rw [← sub_nonneg, ← Complex.sub_re]
  apply (hF.sub hE).nn
  filter_upwards [h,u,v] with p hp hx hy
  simpa [hx,hy]

lemma freq (h : Score f z) (pos : 0 < z.re) : ∃ᶠ p in cofinite, f p ≠ 0 :=
  fun e ↦ pos.not_ge (h.le zero (e.mono fun p hp ↦ by simp [not_ne_iff.mp hp]))

end Score

lemma load_entire (P : Prop) (E : Echo) {f : ℂ → ℂ} (d : Differentiable ℂ f) (n : f 1 ≠ 0)
    (h : ∀ s : ℂ, 1 < s.re → f s = E.L s * (if P then s-1 else 1)) :
    E.Load (if P then 1 else 0) := by
  have t : Tendsto Complex.ofReal (𝓝[>] 1) (𝓝 1) := by
    simpa [ContinuousWithinAt] using
      (Complex.continuous_ofReal.continuousWithinAt (x := 1) (s := Set.Ioi 1))
  let c : ℂ := if P then 1 else 0
  have tz : Tendsto (fun x : ℝ ↦ c - (x-1) * (deriv f x / f x)) (𝓝[>] 1) (𝓝 c) := by
    have dc : ContinuousAt (deriv f) 1 := (d.analyticAt 1).deriv.continuousAt
    simpa [Function.comp_def] using ((t.sub_const 1).mul
      ((dc.div (d 1).continuousAt n).tendsto.comp t)).const_sub c
  refine tz.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
  have he : f =ᶠ[𝓝 (x:ℂ)] (fun s ↦ E.L s * (if P then s-1 else 1)) :=
    (show ∀ᶠ s in 𝓝 (x:ℂ), 1 < s.re from
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hx).mono h
  have hp := E.hasDerivAt (s := x) hx
  have ne := E.L_ne x
  have nx : (x:ℂ)-1 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hx.ne'
  rw [he.self_of_nhds,he.deriv_eq]
  by_cases hc : P
  · simp only [c, hc, ite_true]
    rw [(hp.fun_mul ((hasDerivAt_id' _).sub_const 1)).deriv]
    field_simp; ring
  · simp only [c, hc, ite_false,mul_one]
    rw [hp.deriv]
    field_simp; ring
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Torsion -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical



open Real

def twine (n : ℕ) : Phase := .ofMul (Circle.exp (2*π / n))

lemma glow_twine (n : ℕ) :
    glow (twine n) = Complex.exp (2*π*Complex.I / n) := by
  simp [glow, twine]; ring_nf

variable {n : ℕ} {x : Phase}

lemma twine_root (h : 0 < n) : IsPrimitiveRoot (glow (twine n)) n := by
  rw [glow_twine]; exact Complex.isPrimitiveRoot_exp n h.ne'

lemma twine_order (h : 0 < n) : addOrderOf (twine n) = n := by
  rw [addOrderOf_eq_iff h]
  refine ⟨?_, fun m lt pos e ↦ lt.not_ge (Nat.le_of_dvd pos
    ((twine_root h).dvd_of_pow_eq_one _ (by rw [← glow_nsmul,e,glow_zero])))⟩
  rw [← glow_eq_one, glow_nsmul]
  exact (twine_root h).pow_eq_one

lemma twine_multiple (h : 0 < n) (e : n • x = 0) : ∃ k : ℕ, x = k • twine n := by
  have : NeZero n := ⟨h.ne'⟩
  rw [← glow_eq_one, glow_nsmul] at e
  obtain ⟨k,_,hk⟩ := (twine_root h).eq_pow_of_pow_eq_one e
  exact ⟨k,glow_injective (by rw [glow_nsmul,hk])⟩

def knots (n : ℕ) := AddSubgroup.zmultiples (twine n)

lemma knots_card (h : 0 < n) : Nat.card (knots n) = n :=
  (Nat.card_zmultiples _).trans (twine_order h)

lemma knots_finite (h : 0 < n) : Finite (knots n) :=
  (Nat.card_pos_iff.mp (by rwa [knots_card h])).2

lemma sub_card_kill {A : Type*} [AddGroup A] {H : AddSubgroup A} {x : A}
    (hx : x ∈ H) : Nat.card H • x = 0 :=
  congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨x,hx⟩ : H)))

lemma knots_iff (h : 0 < n) : x ∈ knots n ↔ n • x = 0 :=
  ⟨fun hx ↦ by simpa [knots_card h] using sub_card_kill hx, fun e ↦ by
    obtain ⟨k,rfl⟩ := twine_multiple h e
    exact (knots n).nsmul_mem (AddSubgroup.mem_zmultiples _) _⟩

lemma phase_iff (H : AddSubgroup Phase) [Finite H] :
    x ∈ H ↔ Nat.card H • x = 0 := by
  have h : 0 < Nat.card H := Nat.card_pos
  have := knots_finite h
  have e : H = knots (Nat.card H) :=
    AddSubgroup.eq_of_le_of_card_ge
      (fun _ hx ↦ (knots_iff h).mpr (sub_card_kill hx)) (knots_card h).le
  rw [← knots_iff h, ← e]

variable {A : Type*} [AddCommGroup A] [Finite A]

def toneEquiv : (A →+ Phase) ≃ AddChar A ℂ :=
  AddChar.toAddMonoidHomEquiv.symm.trans AddChar.circleEquivComplex.toEquiv

lemma tone_apply (χ : A →+ Phase) (a : A) : toneEquiv χ a = glow (χ a) := rfl

instance tones_finite : Finite (A →+ Phase) :=
  Finite.of_equiv _ toneEquiv.symm

lemma tone_sum [Fintype (A →+ Phase)] (a : A) :
    ∑ χ : A →+ Phase, glow (χ a) = if a = 0 then (Nat.card A : ℂ) else 0 := by
  let := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card, ← AddChar.sum_apply_eq_ite, ← toneEquiv.sum_comp]
  rfl

lemma tone_separate {a : A} (h : ∀ χ : A →+ Phase, χ a = 0) : a = 0 := by
  refine AddChar.forall_apply_eq_zero.mp fun ψ ↦ ?_
  obtain ⟨χ,rfl⟩ := toneEquiv.surjective ψ
  rw [tone_apply,h,glow_zero]

lemma tone_hit (a : A) (h : addOrderOf a • x = 0) :
    ∃ χ : A →+ Phase, χ a = x := by
  let f : (A →+ Phase) →+ Phase := ⟨⟨fun χ ↦ χ a,rfl⟩,fun _ _ ↦ rfl⟩
  have d : addOrderOf a ∣ Nat.card f.range :=
    addOrderOf_dvd_of_nsmul_eq_zero (tone_separate fun χ ↦ by
      rw [map_nsmul]
      exact sub_card_kill (H := f.range) ⟨χ,rfl⟩)
  change x ∈ f.range
  obtain ⟨k,hk⟩ := d
  have : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  rw [phase_iff,hk,mul_comm, mul_smul,h,smul_zero]
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Hecke -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical



open scoped ComplexConjugate

structure Hecke (K : Type) [Field K] [NumberField K] where
  F : D K
  χ : Tint K
  prim : Primary F χ

theorem Hecke.ext {K : Type} [Field K] [NumberField K] {x y : Hecke K}
    (hF : x.F = y.F) (hχ : x.χ = y.χ) : x = y := by cases x; cases y; congr
theorem Hecke.ext_iff {K : Type} [Field K] [NumberField K] {x y : Hecke K} :
    x = y ↔ x.F = y.F ∧ x.χ = y.χ := ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => Hecke.ext h.1 h.2⟩


variable {K : Type} [Field K] [NumberField K]


lemma Tight.mul_iff {t : Finset (V K)} {I J : D K} {x y : K}
    (hx : Tight t I x) : Tight t (I+J) (x*y) ↔ Tight t J y := by
  refine ⟨fun h v hv ↦ ?_,hx.mul⟩
  have := (h v hv).div (hx v hv)
  rwa [mul_div_cancel_left₀ _ (hx v hv).1,Finsupp.add_apply,add_sub_cancel_left] at this

namespace Hecke

variable (H G : Hecke K)

instance : Zero (Hecke K) := ⟨⟨0,0,Primary.zero⟩⟩
@[simp] lemma F_zero : (0 : Hecke K).F = 0 := rfl
@[simp] lemma χ_zero : (0 : Hecke K).χ = 0 := rfl

lemma nn : 0 ≤ H.F := H.prim.nn
lemma smooth : Smooth H.F.bad H.χ := H.prim.respects.smooth le_rfl

lemma eq_zero (h : ∀ I, Away H.F.bad I → H.χ I = 0) : H = 0 :=
  let ⟨i,j⟩ := H.prim.eq_zero h
  Hecke.ext i j

def combine (d : Disjoint H.F.bad G.F.bad) : Hecke K :=
  ⟨_,_,H.prim.add G.prim d⟩

def echo := Paint.echo H.F.bad H.χ

lemma organic : H.echo ∈ Echo.organic := Paint.organic _ _ H.smooth

lemma bad_some (ne : H.F ≠ 0) : H.F.bad.Nonempty := by
  by_contra h
  exact ne (Finsupp.ext (fun v ↦ D.zero_off H.nn (fun hv ↦ h ⟨v,hv⟩)))

def paint (J : D K) (x : K) :=
  if Tight H.F.bad J x then glow (H.χ (divisor x-J)) else 0

lemma paint_val (J : D K) (x : Kˣ) :
    H.paint J x = Paint.val H.F.bad H.χ (divisor (x : K)-J) := by
  unfold paint Paint.val
  simp only [show Tight H.F.bad J x ↔ Away H.F.bad (divisor (x : K)-J) from
    ⟨Tight.away,Tight.of_away x.ne_zero⟩]

lemma paint_unram (u : H.F = 0) (J : D K) (x : K) :
    H.paint J x = glow (H.χ (-J)) := by
  have hd : H.χ (divisor x) = 0 := by
    by_cases h : x = 0
    · simp [h]
    exact H.prim.respects (Units.mk0 x h) (by rw [u]; exact Near.empty _)
  simp [paint,Tight,u,hd]

lemma paint_origin (r : H.F ≠ 0) (J : D K) : H.paint J 0 = 0 := by
  obtain ⟨v,hv⟩ := H.bad_some r
  exact ite_eq_right (fun t ↦ (t v hv).1 rfl)

lemma paint_zero (J : D K) (x : K) : (0 : Hecke K).paint J x = 1 := by
  simp [(0 : Hecke K).paint_unram rfl]

lemma paint_bound (J : D K) (x : K) : ‖H.paint J x‖ ≤ 1 := by
  unfold paint; split <;> simp

variable {I J : D K} {x y : K}

lemma paint_unit (t : Tight H.F.bad J x) : ‖H.paint J x‖ = 1 := by simp [paint,t]

lemma paint_mul (tx : Tight H.F.bad I x) (J : D K) (y : K) :
    H.paint (I+J) (x*y) = H.paint I x * H.paint J y := by
  by_cases u : H.F = 0
  · simp [H.paint_unram u,glow_add,mul_comm]
  obtain ⟨v,hv⟩ := H.bad_some u
  unfold paint
  rw [ite_eq_left tx]
  simp only [tx.mul_iff]
  split
  next ty =>
    rw [divisor_mul (tx v hv).1 (ty v hv).1, add_sub_add_comm,map_add,glow_add]
  rw [mul_zero]

lemma paint_close (h : ∀ v ∈ H.F.bad, v.Halo (J v + H.F v) (x-y)) :
    H.paint J x = H.paint J y := by
  by_cases u : H.F = 0
  · simp [H.paint_unram u]
  obtain ⟨v,hv⟩ := H.bad_some u
  by_cases t : Tight H.F.bad J y
  · have s := t.close h
    have near := t.near_div h
    have e := H.prim.respects (Units.mk0 (x/y) (div_ne_zero (s v hv).1 (t v hv).1)) near
    rw [Units.val_mk0,divisor_div (s v hv).1 (t v hv).1,map_sub,sub_eq_zero] at e
    simp [paint,s,t,e]
  have s : ¬ Tight H.F.bad J x :=
    fun s ↦ t (s.close (fun v hv ↦ by simpa using (h v hv).neg))
  simp [paint,t,s]

lemma paint_period (h : x-y ∈ D.lat (J+H.F)) : H.paint J x = H.paint J y :=
  H.paint_close (fun v _ ↦ V.lat.mp h v)

lemma paint_shift (J : D K) (a : Away H.F.bad I) (x : K) :
    H.paint (J-I) x = glow (H.χ I) * H.paint J x := by
  have : Tight H.F.bad (-I) 1 :=
    fun v hv ↦ by rw [Finsupp.neg_apply,a v hv,neg_zero]; exact v.one_at
  rw [sub_eq_add_neg,add_comm, ← one_mul x, H.paint_mul this,paint,ite_eq_left this,
    divisor_one,zero_sub,neg_neg,one_mul]

lemma combine_paint (d : Disjoint H.F.bad G.F.bad) (J : D K) (x : K) :
    (H.combine G d).paint J x = H.paint J x * G.paint J x := by
  have : Tight (H.combine G d).F.bad J x ↔ Tight H.F.bad J x ∧ Tight G.F.bad J x := by
    simp only [combine,D.bad_add H.nn G.nn,Tight, Finset.mem_union,
      or_imp,forall_and]
  unfold paint
  simp only [this]
  by_cases t : Tight H.F.bad J x <;> simp [t,combine,glow_add]

def cellSum (J : D K) (f : K → ℂ) : ℂ := ∑ i, f (J.rep H.nn i)

lemma cell_mul {L : D K} (e : L = I + J) (f : K → ℂ)
    (period : ∀ x ∈ L.lat, ∀ y ∈ L.lat, x-y ∈ D.lat (L+H.F) → f x = f y)
    (tx : Tight H.F.bad I x) (hx : x ∈ I.lat) :
    H.cellSum L f = H.cellSum J (fun y ↦ f (x*y)) := by
  subst L
  refine D.sum_rep _ _ f period (fun i ↦ x * J.rep H.nn i) (Fintype.card_fin _)
    (fun i ↦ D.mul_lat hx (J.rep_mem ..)) (fun i j eq ↦ ?_)
  exact J.rep_sep _ (tx.cancel (sub_mem (J.rep_mem _ i) (J.rep_mem _ j))
    (by rw [mul_sub]; exact eq))

lemma cell_congr {f g : K → ℂ} (h : ∀ x ∈ J.lat, f x = g x) :
    H.cellSum J f = H.cellSum J g :=
  Finset.sum_congr rfl (fun i _ ↦ h _ (J.rep_mem _ i))

lemma mul_cell (z : ℂ) (J : D K) (f : K → ℂ) :
    z * H.cellSum J f = H.cellSum J (fun x ↦ z * f x) := Finset.mul_sum ..

lemma cell_const (z : ℂ) (J : D K) :
    H.cellSum J (fun _ ↦ z) = H.F.size * z := by simp [cellSum]

end Hecke
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Analytic.Hartley -/
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module

variable {K : Type*} [Field K]


def hart (σ : Arch K) : K →+ ℝ where
  toFun x := (σ x).re + (σ x).im
  map_zero' := by simp
  map_add' := by intros; simp; ring

theorem hart_def (σ : Arch K) (x : K) : hart σ x = (σ x).re + (σ x).im := rfl


def har (σ : Arch K) : 𝓞 K →+ ℝ where
  toFun x := hart σ x
  map_zero' := by simp
  map_add' := by simp

theorem har_def (σ : Arch K) (x : 𝓞 K) : har σ x = hart σ x := rfl

theorem hart_star (σ : Arch K) (x : K) :
    hart (star σ) x = (σ x).re - (σ x).im := by
  simp [hart_def, sub_eq_add_neg]

theorem abs_hart_le (σ : Arch K) (x : K) : |hart σ x| ≤ 2 * ‖σ x‖ := by
  rw [hart_def, two_mul]
  exact (abs_add_le ..).trans (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _))

theorem norm_sq_hart (σ : Arch K) (x : K) :
    ‖σ x‖ ^ 2 = (hart σ x ^ 2 + hart (star σ) x ^ 2) / 2 := by
  rw [hart_star, hart_def, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem norm_le_hart {σ : Arch K} {x : K} {r : ℝ}
    (h : |hart σ x| ≤ r) (h' : |hart (star σ) x| ≤ r) :
    ‖σ x‖ ≤ r := by
  apply le_of_sq_le_sq _ ((abs_nonneg _).trans h)
  rw [norm_sq_hart]
  linarith [sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2,
    sq_le_sq' (abs_le.mp h').1 (abs_le.mp h').2]

theorem abs_har_le (σ : Arch K) (x : 𝓞 K) : |har σ x| ≤ 2 * ‖σ x‖ :=
  abs_hart_le ..

theorem norm_sq_har (σ : Arch K) (x : 𝓞 K) :
    ‖σ x‖ ^ 2 = (har σ x ^ 2 + har (star σ) x ^ 2) / 2 := norm_sq_hart ..

theorem norm_le_har {σ : Arch K} {x : 𝓞 K} {r : ℝ}
    (h : |har σ x| ≤ r) (h' : |har (star σ) x| ≤ r) :
    ‖σ x‖ ≤ r := norm_le_hart h h'


def unhart (σ : Arch K) : (Arch K → ℝ) →+ ℂ where
  toFun y := ⟨(y σ + y (star σ))/2, (y σ - y (star σ))/2⟩
  map_zero' := by apply Complex.ext <;> simp
  map_add' := by intros; apply Complex.ext <;> simp <;> ring

theorem unhart_hart (σ : Arch K) (x : K) :
    unhart σ (fun τ ↦ hart τ x) = σ x := by
  apply Complex.ext <;> simp [unhart, hart_star] <;> rw [hart_def] <;> ring

theorem unhart_har (σ : Arch K) (x : 𝓞 K) :
    unhart σ (fun τ ↦ har τ x) = σ x := unhart_hart ..

theorem norm_unhart_sq (σ : Arch K) (y : Arch K → ℝ) :
    ‖unhart σ y‖ ^ 2 = (y σ ^ 2 + y (star σ) ^ 2) / 2 := by
  simp [unhart, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem norm_unhart_le {σ : Arch K} {y : Arch K → ℝ} {r : ℝ}
    (h : |y σ| ≤ r) (h' : |y (star σ)| ≤ r) :
    ‖unhart σ y‖ ≤ r := by
  apply le_of_sq_le_sq _ ((abs_nonneg _).trans h)
  rw [norm_unhart_sq]
  linarith [sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2,
    sq_le_sq' (abs_le.mp h').1 (abs_le.mp h').2]

variable [NumberField K]

private theorem sum_avg_star (f : Arch K → ℝ) :
    ∑ σ, f σ = ∑ σ, (f σ + f (star σ))/2 := by
  have h : ∑ σ, f (star σ) = ∑ σ, f σ := Equiv.sum_comp (star_involutive.toPerm _) f
  rw [← Finset.sum_div, Finset.sum_add_distrib, h]
  ring

theorem hart_pairing (x y : K) :
    ∑ σ : Arch K, hart σ x * hart (star σ) y = (Algebra.trace ℚ K (x*y) : ℝ) := by
  have h : (Algebra.trace ℚ K (x*y) : ℂ) = ∑ σ : Arch K, σ (x*y) := by
    simpa using (trace_eq_sum_embeddings ℂ (K := ℚ) (x := x*y)).trans
      (Equiv.sum_comp (RingHom.equivRatAlgHom K ℂ).symm (fun σ : Arch K ↦ σ (x*y)))
  rw [sum_avg_star, ← Complex.ratCast_re, h, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [star_star, hart_star, hart_star, hart_def, hart_def, map_mul, Complex.mul_re]
  ring

theorem sum_weight_hart_sq (x : K) (w : Arch K → ℝ) (hw : ∀ σ, w (star σ) = w σ) :
    ∑ σ : Arch K, w σ * hart σ x ^ 2 = ∑ σ : Arch K, w σ * ‖σ x‖ ^ 2 := by
  rw [sum_avg_star]
  apply Finset.sum_congr rfl
  intro σ _
  rw [norm_sq_hart, hw]
  ring

omit [NumberField K] in
theorem arch_star_ne [IsTotallyComplex K] (σ : Arch K) : star σ ≠ σ :=
  ComplexEmbedding.isReal_iff.not.mp (IsTotallyComplex.complexEmbedding_not_isReal σ)

variable (K)


def rdLog : ℝ := Real.log |(discr K : ℝ)| / finrank ℚ K

lemma rdLog_nonneg : 0 ≤ rdLog K :=
  div_nonneg
    (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K)))
    (by positivity)

lemma deg_cast_pos : 0 < (finrank ℚ K : ℝ) := by
  exact_mod_cast (finrank_pos (R := ℚ) (M := K))

lemma exp_rdLog : Real.exp (finrank ℚ K * rdLog K) = |(discr K : ℝ)| := by
  rw [rdLog, mul_div_cancel₀ _ (deg_cast_pos K).ne', Real.exp_log]
  exact abs_pos.mpr (by exact_mod_cast discr_ne_zero K)

end OAI.NumberTheory.RankCircuits
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Analytic.Tiling -/
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HR

open Set MeasureTheory
open scoped ENNReal

variable {G E : Type*} [NormedAddCommGroup E] [MeasureSpace E]


structure Tiling (e : G → E) (v : ℝ) where
  base : Set E
  rad : ℝ
  one_le_rad : 1 ≤ rad
  norm_le_rad (y) : y ∈ base → ‖y‖ ≤ rad
  meas : MeasurableSet base
  vol : volume base = ENNReal.ofReal (Real.exp v)
  partitions (x : E) : ∃! g, x - e g ∈ base

namespace Tiling

variable {e : G → E} {v : ℝ} (T : Tiling e v)


def cell (g : G) : Set E := (fun x ↦ x - e g) ⁻¹' T.base

lemma cell_disjoint : Pairwise (Function.onFun Disjoint T.cell) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun {x} h h' ↦
    hne ((T.partitions x).unique h h')

variable [BorelSpace E] [Measure.IsAddRightInvariant (volume : Measure E)]

omit [Measure.IsAddRightInvariant (volume : Measure E)] in
lemma cell_meas (g : G) : MeasurableSet (T.cell g) :=
  T.meas.preimage (measurable_id'.sub_const _)

lemma cell_vol (g : G) : volume (T.cell g) = ENNReal.ofReal (Real.exp v) := by
  simpa [cell, sub_eq_add_neg] using T.vol

lemma finiteUnion_vol (s : Finset G) :
    volume (⋃ g ∈ s, T.cell g) = s.card * ENNReal.ofReal (Real.exp v) := by
  rw [measure_biUnion_finset _ (fun _ _ ↦ T.cell_meas _)]
  · simp [T.cell_vol]
  · exact fun _ _ _ _ hne ↦ T.cell_disjoint hne

lemma card_upper (s : Finset G) (b : Set E)
    (hs : ∀ g ∈ s, ∀ x, ‖x - e g‖ ≤ T.rad → x ∈ b) :
    s.card * ENNReal.ofReal (Real.exp v) ≤ volume b := by
  rw [← T.finiteUnion_vol]
  exact measure_mono (iUnion₂_subset fun g hg _ hx ↦ hs g hg _ (T.norm_le_rad _ hx))

lemma card_lower (s : Finset G) (b : Set E)
    (hs : ∀ x ∈ b, ∀ g, ‖x - e g‖ ≤ T.rad → g ∈ s) :
    volume b ≤ s.card * ENNReal.ofReal (Real.exp v) := by
  rw [← T.finiteUnion_vol]
  refine measure_mono fun x hx ↦ ?_
  obtain ⟨g, hg, -⟩ := T.partitions x
  exact mem_iUnion₂.mpr ⟨g, hs x hx g (T.norm_le_rad _ hg), hg⟩

lemma log_upper (s : Finset G) (hsne : s.Nonempty) (b : Set E)
    (hs : ∀ g ∈ s, ∀ x, ‖x - e g‖ ≤ T.rad → x ∈ b)
    (a : ℝ) (hb : volume b ≤ ENNReal.ofReal (Real.exp a)) :
    Real.log s.card + v ≤ a := by
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log (by exact_mod_cast hsne.card_pos)]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact (T.card_upper s b hs).trans hb

lemma log_lower (s : Finset G) (b : Set E)
    (hs : ∀ x ∈ b, ∀ g, ‖x - e g‖ ≤ T.rad → g ∈ s)
    (a : ℝ) (hb : ENNReal.ofReal (Real.exp a) ≤ volume b) :
    s.Nonempty ∧ a ≤ Real.log s.card + v := by
  have h : Real.exp a ≤ s.card * Real.exp v := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    exact hb.trans (T.card_lower s b hs)
  have hc : 0 < (s.card : ℝ) := pos_of_mul_pos_left ((Real.exp_pos _).trans_le h)
    (by positivity)
  refine ⟨Finset.card_pos.mp (by exact_mod_cast hc), ?_⟩
  rwa [← Real.exp_le_exp, Real.exp_add, Real.exp_log hc]

end Tiling


def Tiling.power {e : G → E} {v : ℝ} [SigmaFinite (volume : Measure E)]
    (T : Tiling e v) (ι : Type*) [Fintype ι] :
    Tiling (fun (g : ι → G) (i : ι) ↦ e (g i)) (Fintype.card ι * v) where
  base := univ.pi (fun _ ↦ T.base)
  rad := T.rad
  one_le_rad := T.one_le_rad
  norm_le_rad y hy := by
    rw [pi_norm_le_iff_of_nonneg (zero_le_one.trans T.one_le_rad)]
    exact fun i ↦ T.norm_le_rad _ (hy i trivial)
  meas := MeasurableSet.univ_pi (fun _ ↦ T.meas)
  vol := by
    simp [volume_pi, Measure.pi_pi, T.vol, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos _).le]
  partitions x := by
    choose g hg hu using fun i ↦ T.partitions (x i)
    exact ⟨g, fun i _ ↦ hg i, fun _ h ↦ funext fun i ↦ hu i _ (h i trivial)⟩

variable {ι : Type*} [Fintype ι]


theorem tiling_basis [DecidableEq ι] [AddCommGroup G] (e : ι → G →+ ℝ)
    (b : Module.Basis ι ℤ G) (v : ℝ)
    (h : |(Matrix.of fun i j ↦ e i (b j)).det| = Real.exp v) :
    ∃ T : Tiling (fun g i ↦ e i g) v, T.rad = 1 + ∑ j, ‖fun i ↦ e i (b j)‖ := by
  let A := Matrix.of fun i j ↦ e i (b j)
  have hA : |LinearMap.det (A.toLin')| = Real.exp v := by
    rwa [← LinearMap.det_toMatrix', LinearMap.toMatrix'_toLin']
  have hne : LinearMap.det A.toLin' ≠ 0 :=
    abs_pos.mp (hA ▸ Real.exp_pos _)
  let f := (A.toLin'.equivOfDetNeZero hne).toContinuousLinearEquiv
  have hf (g : G) : f.symm (fun i ↦ e i g) = fun j ↦ (b.equivFun g j : ℝ) := by
    apply f.injective
    rw [f.apply_symm_apply]
    obtain ⟨y, rfl⟩ := b.equivFun.symm.surjective g
    rw [b.equivFun.apply_symm_apply, Module.Basis.equivFun_symm_apply]
    funext i
    change _ = ∑ j, e i (b j) * (y j)
    simp [mul_comm]
  let U : Set (ι → ℝ) := univ.pi fun _ ↦ Ico 0 1
  have hrad : 0 ≤ ∑ j, ‖fun i ↦ e i (b j)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨⟨f.symm ⁻¹' U, 1 + ∑ j, ‖fun i ↦ e i (b j)‖, le_add_of_nonneg_right hrad,
    ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro y hy
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    rw [← f.apply_symm_apply y, pi_norm_le_iff_of_nonneg hrad]
    intro i
    change ‖∑ j, e i (b j) * f.symm y j‖ ≤ _
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hj := hy j trivial
    rw [norm_mul, Real.norm_of_nonneg hj.1]
    exact (mul_le_of_le_one_right (norm_nonneg _) hj.2.le).trans
      (norm_le_pi_norm (fun i ↦ e i (b j)) i)
  · exact (MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ico)).preimage f.symm.continuous.measurable
  · have heq : f.symm ⁻¹' U = f '' U := by
      ext y; constructor
      · exact fun hy ↦ ⟨_, hy, f.apply_symm_apply _⟩
      · rintro ⟨x, hx, rfl⟩
        simpa
    rw [heq]
    change volume (A.toLin' '' U) = _
    rw [Measure.addHaar_image_linearMap, hA]
    simp [U, volume_pi, Measure.pi_pi]
  · intro x
    simp only [mem_preimage, map_sub, hf, U, mem_univ_pi, Pi.sub_apply, mem_Ico, sub_nonneg,
      sub_lt_iff_lt_add', ← Int.floor_eq_iff]
    refine (existsUnique_congr ?_).mp (b.equivFun.bijective.existsUnique (fun i ↦ ⌊f.symm x i⌋))
    intro g
    rw [eq_comm, funext_iff]

end OAI.NumberTheory.RankCircuits.HR
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Analytic.Box -/
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HR

open NumberField Module Real

variable {K : Type*} [Field K] [NumberField K]


lemma hart_det [DecidableEq (Arch K)] (b : Arch K → K) :
    |(Matrix.of fun σ i ↦ hart σ (b i)).det| ^ 2 = |(Algebra.discr ℚ b : ℝ)| := by
  let A := Matrix.of fun σ i ↦ hart σ (b i)
  let P : Equiv.Perm (Arch K) := star_involutive.toPerm _
  rw [Algebra.discr_def]
  change |A.det| ^ 2 = |(algebraMap ℚ ℝ) _|
  rw [RingHom.map_det]
  have heq : (algebraMap ℚ ℝ).mapMatrix (Algebra.traceMatrix ℚ b) =
      A.transpose * A.submatrix P id := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
      Matrix.map_apply, Matrix.mul_apply]
    exact (hart_pairing ..).symm
  rw [heq, Matrix.det_mul, Matrix.det_transpose, Matrix.det_permute, abs_mul, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign P) with h | h <;> rw [h] <;> simp [sq]


def archIdx {ι : Type*} [Fintype ι] (b : Basis ι ℚ K) : ι ≃ Arch K :=
  Fintype.equivOfCardEq (((finrank_eq_card_basis b).symm.trans (Embeddings.card K ℂ).symm))

private lemma integerTiles_basis (b : Basis (Arch K) ℤ (𝓞 K)) :
    ∃ T : Tiling (fun g (σ : Arch K) ↦ har σ g) (finrank ℚ K * rdLog K / 2),
      T.rad = 1 + ∑ i, ‖fun σ ↦ har σ (b i)‖ := by
  classical
  apply tiling_basis har b
  apply (sq_eq_sq₀ (abs_nonneg _) (exp_pos _).le).mp
  have h (i) : b.localizationLocalization ℚ (nonZeroDivisors ℤ) K i = (b i : K) := by
    rw [Basis.localizationLocalization_apply]
  simp only [har_def, ← h]
  rw [hart_det, Algebra.discr_localizationLocalization, discr_eq_discr,
    sq, ← exp_add, add_halves, exp_rdLog]
  simp

lemma integerTiles_exists :
    ∃ T : Tiling (fun g (σ : Arch K) ↦ har σ g) (finrank ℚ K * rdLog K / 2),
      ∀ R : Tiling (fun g (σ : Arch K) ↦ har σ g) (finrank ℚ K * rdLog K / 2),
         T.rad ≤ R.rad + 1 := by
  let e := archIdx (integralBasis K)
  obtain ⟨T, -⟩ := integerTiles_basis ((RingOfIntegers.basis K).reindex e)
  obtain ⟨_, ⟨U, rfl⟩, h⟩ := exists_lt_of_csInf_lt
    ⟨_, Set.mem_range_self (f := Tiling.rad) T⟩ (lt_add_one _)
  refine ⟨U, fun R ↦ h.le.trans (add_le_add (csInf_le ⟨1, ?_⟩ (Set.mem_range_self R)) le_rfl)⟩
  rintro _ ⟨X, rfl⟩
  exact X.one_le_rad

variable (K)


def tiles := (integerTiles_exists (K := K)).choose


def rad : ℝ := (tiles K).rad

lemma one_le_rad : 1 ≤ rad K := (tiles K).one_le_rad
lemma rad_pos : 0 < rad K := zero_lt_one.trans_le (one_le_rad K)

variable {K}

lemma rad_bound {I : Type*} (b : Basis I ℤ (𝓞 K)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i (σ : Arch K), ‖σ (b i)‖ ≤ exp B) :
    rad K ≤ 10 * finrank ℚ K * exp B := by
  let e := (b.indexEquiv (RingOfIntegers.basis K)).trans (archIdx (integralBasis K))
  obtain ⟨T, h⟩ := integerTiles_basis (b.reindex e)
  refine ((integerTiles_exists (K := K)).choose_spec T).trans ?_
  rw [h]
  have h1 (i) : ‖fun σ ↦ har σ ((b.reindex e) i)‖ ≤ 2 * exp B := by
    rw [pi_norm_le_iff_of_nonneg (by positivity), Basis.reindex_apply]
    intro σ
    exact (abs_har_le ..).trans (mul_le_mul_of_nonneg_left (hb _ σ) (by norm_num))
  have h2 := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h1 i)
  rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul] at h2
  have h3 : 1 ≤ (finrank ℚ K : ℝ) := by exact_mod_cast (finrank_pos (R := ℚ) (M := K))
  nlinarith [one_le_exp_iff.mpr hB]

lemma exists_har_close (c : Arch K → ℝ) :
    ∃ x : 𝓞 K, ∀ σ, |har σ x - c σ| ≤ rad K := by
  obtain ⟨x, h, -⟩ := (tiles K).partitions c
  refine ⟨x, fun σ ↦ ?_⟩
  rw [abs_sub_comm]
  exact (norm_le_pi_norm (c - fun τ ↦ har τ x) σ).trans ((tiles K).norm_le_rad _ h)


def approx (c : Arch K → ℝ) : 𝓞 K := (exists_har_close c).choose

lemma approx_close (c : Arch K → ℝ) (σ) :
    |har σ (approx c) - c σ| ≤ rad K := (exists_har_close c).choose_spec σ

theorem box_finite (c s : Arch K → ℝ) :
    Set.Finite {x : 𝓞 K | ∀ σ, |har σ x - c σ| ≤ s σ / 2} := by
  obtain ⟨b, hb⟩ := (Set.finite_range (fun σ ↦ s σ / 2 + |c σ|)).bddAbove
  have hi : Function.Injective (fun x : 𝓞 K ↦ (x : K)) := Subtype.val_injective
  apply ((Embeddings.finite_of_norm_le K ℂ b).preimage hi.injOn).subset
  intro x hx
  have bd (σ) : |har σ x| ≤ b := by
    refine le_trans ?_ (hb (Set.mem_range_self σ))
    rw [← sub_add_cancel (har σ x) (c σ)]
    exact (abs_add_le ..).trans (add_le_add (hx σ) le_rfl)
  exact ⟨x.2, fun _ ↦ norm_le_har (bd _) (bd _)⟩


def box (c s : Arch K → ℝ) : Finset (𝓞 K) := (box_finite c s).toFinset

lemma mem_box {c s : Arch K → ℝ} {x : 𝓞 K} :
    x ∈ box c s ↔ ∀ σ, |har σ x - c σ| ≤ s σ / 2 :=
  Set.Finite.mem_toFinset ..


def ball (c : Arch K → ℝ) (s : ℝ) := box c (fun _ ↦ s)

lemma mem_ball {c : Arch K → ℝ} {s : ℝ} {x : 𝓞 K} :
    x ∈ ball c s ↔ ∀ σ, |har σ x - c σ| ≤ s / 2 := mem_box

open MeasureTheory

private def rect (c w : Arch K → ℝ) : Set (Arch K → ℝ) :=
  Set.univ.pi (fun σ ↦ Set.Icc (c σ - exp (w σ) / 2) (c σ + exp (w σ) / 2))

private lemma vol_rect (c w : Arch K → ℝ) :
    volume (rect c w) = ENNReal.ofReal (exp (∑ σ, w σ)) := by
  rw [rect, volume_pi, Measure.pi_pi, exp_sum,
    ENNReal.ofReal_prod_of_nonneg (by intros; positivity)]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  rw [volume_Icc]
  congr 1
  ring

lemma box_upper (c s w : Arch K → ℝ) (hne : (box c s).Nonempty)
    (h : ∀ σ, s σ + 2 * rad K ≤ exp (w σ)) :
    log (box c s).card ≤ (∑ σ, w σ) - finrank ℚ K * rdLog K / 2 := by
  rw [le_sub_iff_add_le]
  refine (tiles K).log_upper _ hne _ ?_ _ (vol_rect c w).le
  intro g hg x hx σ _
  have h' : |x σ - har σ g| ≤ rad K :=
    (norm_le_pi_norm (x - fun τ ↦ har τ g) σ).trans hx
  constructor <;> linarith [abs_le.mp h', abs_le.mp (mem_box.mp hg σ), h σ]

lemma box_lower (c s w : Arch K → ℝ)
    (h : ∀ σ, exp (w σ) + 2 * rad K ≤ s σ) :
    (box c s).Nonempty ∧
      (∑ σ, w σ) - finrank ℚ K * rdLog K / 2 ≤ log (box c s).card := by
  rw [sub_le_iff_le_add]
  refine (tiles K).log_lower _ _ ?_ _ (vol_rect c w).ge
  intro x hx g hg
  rw [mem_box]
  intro σ
  have h' : |x σ - har σ g| ≤ rad K :=
    (norm_le_pi_norm (x - fun τ ↦ har τ g) σ).trans hg
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h', (hx σ trivial).1, (hx σ trivial).2, h σ]


lemma box_exp (c w : Arch K → ℝ) (h : ∀ σ, 4 * rad K ≤ exp (w σ)) :
    (box c (fun σ ↦ exp (w σ))).Nonempty ∧
      |log (box c (fun σ ↦ exp (w σ))).card - ((∑ σ, w σ) - finrank ℚ K * rdLog K / 2)| ≤
      ∑ σ, 4 * rad K / exp (w σ) := by
  obtain ⟨hne, lo⟩ := box_lower c (fun σ ↦ exp (w σ))
    (fun σ ↦ w σ - 4 * rad K / exp (w σ)) (by
      intro σ
      rw [← le_sub_iff_add_le, exp_sub, div_le_iff₀ (exp_pos _)]
      have : 0 ≤ exp (w σ) - 2*rad K := by linarith [h σ, rad_pos K]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) this)
      field_simp
      nlinarith [rad_pos K, h σ])
  have hi := box_upper c (fun σ ↦ exp (w σ))
    (fun σ ↦ w σ + 4 * rad K / exp (w σ)) hne (by
      intro σ
      rw [exp_add]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (exp_pos _).le)
      rw [mul_add, mul_div_cancel₀ _ (exp_pos _).ne']
      linarith [rad_pos K])
  rw [Finset.sum_add_distrib] at hi
  rw [Finset.sum_sub_distrib] at lo
  exact ⟨hne, abs_le.mpr ⟨by linarith, by linarith⟩⟩

lemma ball_exp (c : Arch K → ℝ) (w : ℝ) (h : 4 * rad K ≤ exp w) :
    (ball c (exp w)).Nonempty ∧
      |log (ball c (exp w)).card - finrank ℚ K * (w - rdLog K / 2)| ≤
      finrank ℚ K * (4 * rad K / exp w) := by
  rw [mul_sub, ← mul_div_assoc]
  simpa [Embeddings.card, ball] using box_exp c (fun _ ↦ w) (fun _ ↦ h)

end OAI.NumberTheory.RankCircuits.HR
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Analytic.Zeta.Ideals -/
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta

open NumberField Module Real
open scoped nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]

abbrev FI := (FractionalIdeal (𝓞 K)⁰ K)ˣ

variable {K}

def mass (J : FI K) := log (FractionalIdeal.absNorm J.val)

lemma absNorm_pos (J : FI K) : 0 < (FractionalIdeal.absNorm J.val : ℝ) :=
  Rat.cast_pos.mpr (lt_of_le_of_ne' (FractionalIdeal.absNorm_nonneg _)
    (fun h ↦ J.ne_zero (FractionalIdeal.absNorm_eq_zero_iff.mp h)))

lemma mass_mul (J I : FI K) : mass (J * I) = mass J + mass I := by
  rw [mass, Units.val_mul, map_mul, Rat.cast_mul,
    log_mul (absNorm_pos J).ne' (absNorm_pos I).ne']
  rfl

lemma mass_inv (J : FI K) : mass J⁻¹ = -mass J := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mass_mul, inv_mul_cancel, mass, Units.val_one, map_one, Rat.cast_one, log_one]

def dual (J : FI K) : FI K :=
  Units.mk0 (FractionalIdeal.dual ℤ ℚ J.val)
    (FractionalIdeal.dual_ne_zero _ _ J.ne_zero)

lemma dual_dual (J : FI K) : dual (dual J) = J :=
  Units.ext (FractionalIdeal.dual_dual ..)

lemma dual_mul (J I : FI K) : dual (J * I) = dual J * I⁻¹ := by
  apply Units.ext
  simp only [dual, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
  rw [FractionalIdeal.dual_eq_mul_inv _ _ (J.val * I.val),
    FractionalIdeal.dual_eq_mul_inv _ _ J.val, mul_inv, ← mul_assoc]

lemma mass_dual (J : FI K) :
    mass (dual J) = -(finrank ℚ K * rdLog K) - mass J := by
  have hd : (dual (1 : FI K))⁻¹.val = ↑(differentIdeal ℤ (𝓞 K)) :=
    (coeIdeal_differentIdeal ℤ ℚ K (𝓞 K)).symm
  have h : mass ((dual (1 : FI K))⁻¹) = finrank ℚ K * rdLog K := by
    rw [mass, hd, FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal K]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs, ← exp_rdLog, log_exp]
  rw [mass_inv] at h
  have d := dual_mul 1 J
  rw [one_mul] at d
  rw [d, mass_mul, mass_inv, ← h]
  ring

def prin : Kˣ →* FI K where
  toFun x := Units.mk0 (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K))
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero)
  map_one' := Units.ext FractionalIdeal.spanSingleton_one
  map_mul' _ _ := Units.ext (FractionalIdeal.spanSingleton_mul_spanSingleton ..).symm

def archLog (x : Kˣ) (w : InfinitePlace K) := log (w x)

omit [NumberField K] in
lemma norm_place_pos (w : InfinitePlace K) (x : Kˣ) : 0 < w x :=
  w.val.pos x.ne_zero

lemma mass_prin (x : Kˣ) :
    mass (prin x) = ∑ w, w.mult * archLog x w := by
  change log ↑(FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K))) = _
  rw [FractionalIdeal.absNorm_span_singleton, ← InfinitePlace.prod_eq_abs_norm,
    log_prod (fun w _ ↦ (pow_pos (norm_place_pos w x) _).ne')]
  simp_rw [log_pow]
  rfl

lemma prin_le (x : Kˣ) (J : FI K) : prin x ≤ J ↔ (x : K) ∈ J.val :=
  FractionalIdeal.spanSingleton_le_iff_mem

lemma one_le_div (J I : FI K) : 1 ≤ J / I ↔ I ≤ J := by
  change (1 : FractionalIdeal (𝓞 K)⁰ K) ≤ (J / I).val ↔ I.val ≤ J.val
  rw [Units.val_div_eq_div_val, FractionalIdeal.le_div_iff_mul_le I.ne_zero, one_mul]

lemma one_le_inv (J : FI K) : 1 ≤ J⁻¹ ↔ J ≤ 1 := by rw [← one_div, one_le_div]

abbrev II (K : Type*) [Field K] := (Ideal (𝓞 K))⁰

def fromII (I : II K) : FI K :=
  Units.mk0 _ (FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero I.property))


def entire : II K ≃ {J : FI K // 1 ≤ J} :=
  Equiv.ofBijective (fun I ↦ ⟨(fromII I)⁻¹, (one_le_inv _).mpr FractionalIdeal.coeIdeal_le_one⟩)
    (by
      constructor
      · intro I J h
        exact Subtype.ext (FractionalIdeal.coeIdeal_injective (K := K)
          (congrArg Units.val (inv_inj.mp (congrArg Subtype.val h))))
      · rintro ⟨J,hJ⟩
        have h : J⁻¹ ≤ 1 := (one_le_inv _).mp (by rwa [inv_inv])
        obtain ⟨I,hI⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp h
        have hn : I ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mp (hI.symm ▸ J⁻¹.ne_zero)
        exact ⟨⟨I,mem_nonZeroDivisors_of_ne_zero hn⟩,
          Subtype.ext (inv_eq_iff_eq_inv.mpr (Units.ext hI))⟩)

lemma entire_mass (I : II K) : mass (entire I).val = -log (Ideal.absNorm I.val) := by
  change mass (fromII I)⁻¹ = _
  rw [mass_inv]
  change -log ↑(FractionalIdeal.absNorm (I.val : FractionalIdeal (𝓞 K)⁰ K)) = _
  rw [FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]


abbrev Node (J : FI K) := ↥(J.val : Submodule (𝓞 K) K)

def latBasis (J : FI K) : Basis (Arch K) ℤ (Node J) :=
  (fractionalIdealBasis K J.val).reindex (HR.archIdx (basisOfFractionalIdeal K J))

lemma countable_field (K : Type*) [Field K] [NumberField K] : Countable K :=
  (integralBasis K).equivFun.injective.countable

lemma countable_fi (K : Type*) [Field K] [NumberField K] : Countable (FI K) := by
  have := countable_field K
  let f (J : FI K) (i) := ((latBasis J) i).val
  have mono (J I) (h : f J = f I) : J ≤ I := by
    intro x hx
    let z : Node J := ⟨x,hx⟩
    let a := (latBasis J).repr z
    have e : (∑ i, a i • f J i) = x := by
      simpa [f, a, z, -Basis.sum_repr] using congrArg Subtype.val ((latBasis J).sum_repr z)
    rw [← e, h]
    exact I.val.val.sum_mem (fun i _ ↦ zsmul_mem ((latBasis I) i).property _)
  exact Function.Injective.countable (f := f) fun _ _ h ↦ le_antisymm (mono _ _ h) (mono _ _ h.symm)

lemma countable_ii (K : Type*) [Field K] [NumberField K] : Countable (II K) := by
  have := countable_fi K
  exact entire.injective.countable

end OAI.NumberTheory.RankCircuits.Zeta
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Gauss -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical



open scoped ComplexConjugate Real nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]


def different (K : Type) [Field K] [NumberField K] : D K :=
  -FI.fac (Zeta.dual 1)

lemma fi_different :
    (different K).fi.val = (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [different,D.fi_neg,D.fi_fac]
  exact (coeIdeal_differentIdeal ℤ ℚ K (𝓞 K)).symm

lemma different_nn : 0 ≤ different K := by
  rw [← D.fi_le,D.fi_zero]
  change (different K).fi.val ≤ 1
  rw [fi_different]
  exact FractionalIdeal.coeIdeal_le_one

lemma different_norm : (different K).norm = (NumberField.discr K).natAbs := by
  rw [D.norm,fi_different,FractionalIdeal.coeIdeal_absNorm,absNorm_differentIdeal K]

lemma fi_dual (J : D K) : D.fi (-different K - J) = Zeta.dual J.fi := by
  rw [different,neg_neg,D.fi_sub,D.fi_fac,div_eq_mul_inv,
    ← Zeta.dual_mul,one_mul]

def buzz (x : K) := Complex.exp (2 * π * Complex.I * Algebra.trace ℚ K x)

lemma buzz_add (x y : K) : buzz (x+y) = buzz x * buzz y := by
  rw [buzz,buzz,buzz,map_add,Rat.cast_add,mul_add,Complex.exp_add]

lemma trace_int {x : K} (h : x ∈ D.lat (-different K)) :
    ∃ n : ℤ, (n : ℚ) = Algebra.trace ℚ K x := by
  unfold D.lat at h
  rw [different,neg_neg,D.fi_fac] at h
  have one : (1 : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) :=
    (FractionalIdeal.mem_one_iff _).mpr ⟨1,map_one _⟩
  obtain ⟨n,e⟩ :=
    (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ)
      (I := (1 : FractionalIdeal (𝓞 K)⁰ K)) (by exact (1 : FI K).ne_zero)).mp h 1 one
  exact ⟨n,by simpa [Algebra.traceForm_apply] using e⟩

lemma buzz_unit {x : K} (h : x ∈ D.lat (-different K)) : buzz x = 1 :=
  let ⟨n,e⟩ := trace_int h
  by rw [buzz,← e,Rat.cast_intCast,mul_comm,Complex.exp_int_mul_two_pi_mul_I]

lemma buzz_period {x y : K} (h : x-y ∈ D.lat (-different K)) : buzz x = buzz y :=
  calc _ = buzz ((x-y)+y) := by rw [sub_add_cancel]
       _ = _ := by rw [buzz_add,buzz_unit h,one_mul]

lemma buzz_norm (x : K) : ‖buzz x‖ = 1 := by simp [buzz,Complex.norm_exp,Complex.mul_re]

namespace Hecke

variable (H : Hecke K)

def pad : D K := -different K - H.F

lemma pad_add : H.pad + H.F = -different K := sub_add_cancel ..

def gauss : ℂ :=
  H.cellSum H.pad (fun x ↦ H.paint H.pad x * buzz x)

lemma gauss_period (x y : K) (e : x-y ∈ D.lat (H.pad+H.F)) :
    H.paint H.pad x * buzz x = H.paint H.pad y * buzz y := by
  rw [H.paint_period e, buzz_period (by rwa [H.pad_add] at e)]

lemma gauss_sum {α : Type*} [Fintype α]
    (r : α → K) (ca : Fintype.card α = H.F.size)
    (mem : ∀ i, r i ∈ H.pad.lat)
    (sep : ∀ i j, r i - r j ∈ D.lat (-different K) → i = j) :
    H.gauss = ∑ i, H.paint H.pad (r i) * buzz (r i) :=
  D.sum_rep _ _ (fun x ↦ H.paint H.pad x * buzz x)
    (fun x _ y _ ↦ H.gauss_period x y) r ca mem
    (by rw [H.pad_add]; exact sep)

lemma gauss_unram (u : H.F = 0) : H.gauss = glow (H.χ (different K)) := by
  rw [gauss]
  have e : H.pad = -different K := by rw [pad,u,sub_zero]
  have aux (x : K) (h : x ∈ H.pad.lat) :
      H.paint H.pad x * buzz x = glow (H.χ (different K)) := by
    rw [buzz_unit (e ▸ h), mul_one, H.paint_unram u, e, neg_neg]
  rw [H.cell_congr aux,H.cell_const,u,D.size_zero,Nat.cast_one,one_mul]

variable {I J : D K} {y : K}

def four (J : D K) (y : K) := H.cellSum J (fun x ↦ H.paint J x * buzz (y*x))

lemma four_tight (e : H.pad = I+J) (hy : y ∈ I.lat) (t : Tight H.F.bad I y) :
    H.paint I y * H.four J y = H.gauss := by
  rw [gauss, H.cell_mul e _ (fun x _ z _ ↦ H.gauss_period x z) t hy, four,H.mul_cell]
  apply H.cell_congr
  intro x _
  rw [e,H.paint_mul t,mul_assoc]

lemma lose (hy : y ∈ I.lat) (nt : ¬ Tight H.F.bad I y) :
    ∃ v ∈ H.F.bad, y ∈ D.lat (I+v.atom) := by
  unfold Tight at nt
  push Not at nt
  obtain ⟨v,hv,ne⟩ := nt
  refine ⟨v,hv,V.lat.mpr fun w ↦ ?_⟩
  have h := V.lat.mp hy w
  rw [Finsupp.add_apply,V.atom_apply]
  split
  · subst w
    exact not_not.mp (mt h.at_iff.mpr ne)
  · simpa

lemma four_miss (e : H.pad = I+J) (hy : y ∈ I.lat) (nt : ¬ Tight H.F.bad I y) :
    H.four J y = 0 := by
  obtain ⟨v,hv,hy'⟩ := H.lose hy nt
  obtain ⟨u,t,hu,hu',ne⟩ := H.prim.integral hv
  have p : H.paint 0 u ≠ 1 := by simp [paint,t,ne]
  suffices H.four J y = H.paint 0 u * H.four J y by
    by_contra nz
    exact p (mul_right_cancel₀ nz (by rw [one_mul]; exact this.symm))
  unfold four
  rw [H.mul_cell]
  have eq : I + (J + H.F) = -different K := by rw [← add_assoc,← e,H.pad_add]
  refine (H.cell_mul (show J = (0:D K)+J by simp) _ ?_ t hu).trans ?_
  · intro x _ z _ h
    rw [H.paint_period h]
    have b := D.mul_lat hy h
    rw [eq,mul_sub] at b
    rw [buzz_period b]
  apply H.cell_congr
  intro x hx
  have b := D.mul_lat hy' (D.mul_lat hu' hx)
  rw [show I+v.atom+(H.F-v.atom+J) = -different K by rw [← eq]; abel,
    sub_mul,one_mul,mul_sub] at b
  rw [buzz_period b, ← mul_assoc (H.paint ..), ← H.paint_mul t,zero_add]

lemma four_eq (e : H.pad = I+J) (hy : y ∈ I.lat) :
    H.four J y = H.gauss * conj (H.paint I y) := by
  by_cases t : Tight H.F.bad I y
  · rw [← H.four_tight e hy t, mul_comm (H.paint I y), mul_assoc,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,H.paint_unit t]
    simp
  · rw [H.four_miss e hy t,paint,ite_eq_right t,map_zero,mul_zero]

def cond : ℚ := (different K).norm * H.F.norm

def root : ℂ := H.gauss / Real.sqrt (H.F.norm : ℝ)

lemma cond_pos : 0 < H.cond := mul_pos (D.norm_pos _) (D.norm_pos _)

lemma norm_pad : H.pad.norm = H.cond⁻¹ := by
  rw [pad,D.norm_sub,D.norm_neg,div_eq_mul_inv,cond,mul_inv]

@[simp] lemma root_zero : (0 : Hecke K).root = 1 := by
  simp [root, (0 : Hecke K).gauss_unram rfl]

end Hecke
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Analytic.Zeta.Period -/
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HR.Tiling

open Set MeasureTheory

variable {G E F : Type*} [Countable G]
variable [NormedAddCommGroup E] [MeasureSpace E] [BorelSpace E]
variable [Measure.IsAddRightInvariant (volume : Measure E)]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {e : G → E} {v : ℝ} (T : Tiling e v)

lemma hasSum_integral_add {f : E → F} (hf : Integrable f) :
    HasSum (fun g ↦ ∫ x in T.base, f (x + e g)) (∫ x, f x) := by
  have hu : ⋃ g, T.cell g = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr (T.partitions x).exists
  have h (g) : (∫ x in T.base, f (x + e g)) = ∫ x in T.cell g, f x := by
    simpa [cell, preimage_preimage] using
      (measurePreserving_add_right volume (e g)).setIntegral_preimage_emb
        (Homeomorph.addRight _).measurableEmbedding f (T.cell g)
  simp_rw [h]
  simpa [hu] using hasSum_integral_iUnion T.cell_meas T.cell_disjoint hf.integrableOn

lemma integral_period {f : E → F} (hf : Integrable f) :
    (∫ x in T.base, ∑' g, f (x + e g)) = ∫ x, f x := by
  exact (integral_tsum_of_summable_integral_norm
    (F := fun g x ↦ f (x + e g)) (μ := volume.restrict T.base)
    (fun _ ↦ (hf.comp_add_right _).integrableOn)
    (T.hasSum_integral_add hf.norm).summable).symm.trans (T.hasSum_integral_add hf).tsum_eq

lemma integral_shift_invariant [AddGroup G] (e : G →+ E) (S : Tiling e v)
    {f : E → F} (hf : IntegrableOn f S.base)
    (hp : ∀ x g, f (x + e g) = f x) (y : E) :
    (∫ x in S.base, f (x + y)) = ∫ x in S.base, f x := by
  let h (x : E) := S.base.indicator f (x + y)
  have hi : Integrable h :=
    ((integrable_indicator_iff S.meas).mpr hf).comp_add_right _
  have eqn : (∫ x, h x) = ∫ x in S.base, f x :=
    (integral_add_right_eq_self _ _).trans (integral_indicator S.meas)
  rw [← eqn, ← S.integral_period hi]
  refine setIntegral_congr_fun S.meas fun x _ ↦ ?_
  obtain ⟨g, hg, hu⟩ := S.partitions (x + y)
  rw [tsum_eq_single (-g)]
  · unfold h
    rw [add_right_comm x (e _) y, indicator_of_mem, hp]
    simpa [sub_eq_add_neg] using hg
  · intro a ha
    refine indicator_of_notMem ?_ _
    intro hm
    obtain rfl := hu (-a) (by simpa [add_right_comm] using hm)
    simp at ha

omit [Countable G] [BorelSpace E] [Measure.IsAddRightInvariant (volume : Measure E)] in
lemma vol_real : volume.real T.base = Real.exp v := by
  rw [measureReal_def, T.vol, ENNReal.toReal_ofReal (Real.exp_pos _).le]

omit [Countable G] [BorelSpace E] [Measure.IsAddRightInvariant (volume : Measure E)] in
lemma vol_lt_top : volume T.base < ⊤ := T.vol ▸ ENNReal.ofReal_lt_top

lemma sample {f : E → ℝ} (hf : ∀ x, 0 ≤ f x)
    (a : E → ℝ) (ha : Integrable a)
    (hd : ∀ x y, y ∈ T.base → f x ≤ a (y + x)) :
    ∃ C : ℝ, ∀ x : E, Summable (fun g ↦ f (x + e g)) ∧ ∑' g, f (x + e g) ≤ C := by
  refine ⟨(Real.exp v)⁻¹ * ∫ x, a x, fun x ↦ ?_⟩
  have h := T.hasSum_integral_add (ha.comp_add_right x)
  rw [integral_add_right_eq_self] at h
  have he (g) : f (x + e g) ≤ (Real.exp v)⁻¹ * ∫ y in T.base, a (y + e g + x) := by
    rw [le_inv_mul_iff₀ (Real.exp_pos _), ← T.vol_real]
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const T.vol_lt_top.ne)
      (((ha.comp_add_right _).comp_add_right _).integrableOn) T.meas fun y hy ↦ by
        rw [add_right_comm, add_assoc]
        exact hd _ _ hy
  have hs := Summable.of_nonneg_of_le (fun g ↦ hf (x + e g)) he
    (h.summable.mul_left _)
  exact ⟨hs, hasSum_le he hs.hasSum (h.mul_left _)⟩

end OAI.NumberTheory.RankCircuits.HR.Tiling
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Analytic.Zeta.Bessel -/
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

variable {X I : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma bessel_abstract {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    [DecidableEq I] {V : ℝ} (hV : 0 < V) (w : I → E)
    (hw : ∀ i j, ⟪w i, w j⟫_ℂ = if i = j then (V:ℂ) else 0) (p : E) :
    ∑' i, ‖⟪w i, p⟫_ℂ‖^2 ≤ V * ‖p‖^2 := by
  have ho : Orthonormal ℂ (fun i ↦ (↑(√V) : ℂ)⁻¹ • w i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_smul_left, inner_smul_right, hw, map_inv₀, Complex.conj_ofReal]
    split
    · exact_mod_cast show (√V)⁻¹ * ((√V)⁻¹ * V) = 1 by grind
    · simp
  have h := ho.tsum_inner_products_le p
  simp_rw [inner_smul_left, map_inv₀, Complex.conj_ofReal, norm_mul, norm_inv,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hV.le,
    tsum_mul_left] at h
  exact (inv_mul_le_iff₀ hV).mp h

lemma inner_two {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp _, hg.toLp _⟫_ℂ = ∫ x, g x * conj (f x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hx'
  rw [hx, hx', RCLike.inner_apply]

lemma norm_two {f : X → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp _‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [← Complex.ofReal_inj, Complex.ofReal_pow]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hf.toLp _)).symm.trans ?_
  rw [inner_two,
    ← integral_complex_ofReal]
  simp_rw [Complex.mul_conj, Complex.sq_norm]

lemma bessel [DecidableEq I] {V : ℝ} (hV : 0 < V)
    (w : I → X → ℂ) (hw : ∀ i, MemLp (w i) 2 μ)
    (ho : ∀ i j, (∫ x, w j x * conj (w i x) ∂μ) = if i = j then (V:ℂ) else 0)
    (f : X → ℂ) (hf : MemLp f 2 μ) :
    ∑' i, ‖∫ x, f x * conj (w i x) ∂μ‖^2 ≤ V * ∫ x, ‖f x‖^2 ∂μ := by
  have h := bessel_abstract hV (fun i ↦ (hw i).toLp _)
    (fun i j ↦ (inner_two ..).trans (ho i j)) (hf.toLp _)
  simpa only [inner_two, norm_two] using h

end OAI.NumberTheory.RankCircuits.Zeta
end
end
end


