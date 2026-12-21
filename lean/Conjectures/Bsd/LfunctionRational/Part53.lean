import Conjectures.Bsd.LfunctionRational.Part14
import Conjectures.Bsd.LfunctionRational.Part17
import Conjectures.Bsd.LfunctionRational.Part19
import Conjectures.Bsd.LfunctionRational.Part20
import Conjectures.Bsd.LfunctionRational.Part51
import Conjectures.Bsd.LfunctionRational.Part52
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.Slope -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : Fin 3 → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

def cylinder (D : Fin 3 → End ℤ_[p] H) (k : ℕ) : End ℤ_[p] H :=
  drum (ink D) (stud 0 k) (stud 1 k) (stud 2 k)

lemma cylinder_from (D : Fin 3 → End ℤ_[p] H) (k : ℕ) (i : Fin 3) :
    ∃ j l, cylinder D k = drum (ink D) (stud i k) (stud j k) (stud l k) := by
  unfold cylinder
  fin_cases i
  · exact ⟨1,2,rfl⟩
  · exact ⟨2,0,drum_cycle ..⟩
  · exact ⟨0,1,(drum_cycle ..).symm⟩

lemma long_block (a : Multiset (Option (Fin 3))) (k : ℕ) (ha : 16*k ≤ a.card) :
    ∃ i, Multiset.replicate (4*k) i ≤ a := by
  by_contra! h
  have lt (i) : a.count i < 4*k := by
    by_contra! ge
    exact h i (Multiset.le_count_iff_replicate_le.mp ge)
  exact lt_irrefl _ (calc
    16*k ≤ a.card := ha
    _ = ∑ i, a.count i := (Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _)).symm
    _ < ∑ _i : Option (Fin 3), 4*k :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => lt i)
    _ = 16*k := by simp; omega)

variable {k t : ℕ}

lemma Thin.lift (h : Thin D E t) (hk : 0 < k) (lock : Locked D E k)
    (holds : Holds D M) (sub : ∀ x ∈ M, p.val • x = 0 → x ∈ E)
    (xm : x ∈ M) (cx : Cool D d (p.val • x)) (z : cylinder D k x = 0) :
    Cool D (d + 16*k) x := by
  apply h.grade.descend (h.depth x)
  intro a ha hx
  by_cases hn : none ∈ a
  · obtain ⟨b, rfl⟩ := peel_mem hn
    rw [Multiset.card_add, Multiset.card_singleton] at ha hx
    rw [h.grade.peel_p hx b le_rfl]
    exact cx.blank b (by omega)
  obtain ⟨i, hi⟩ := long_block a k (by omega)
  cases i with
  | none =>
    exact (hn (Multiset.count_pos.mp (lt_of_lt_of_le (by omega)
      (Multiset.le_count_iff_replicate_le.mpr hi)))).elim
  | some i =>
    obtain ⟨r, rfl⟩ := exists_add_of_le (show stud i (4*k) ≤ a from hi)
    rw [Multiset.card_add, stud_card] at ha hx
    obtain ⟨j, l, e⟩ := cylinder_from D k i
    rw [e] at z
    refine drum_vanish i j l h.grade lock hx (fun u => sub _ (holds.tint xm _) ?_) z
    rw [← map_nsmul]
    exact cx.blank _ (by rw [Multiset.card_add, stud_card]; omega)

lemma Thin.roll (h : Thin D E t) : ∃ b C, Roller D E b C := by
  obtain ⟨k, hk, lock⟩ := h.lock
  refine ⟨cylinder D k, 16*k, rolls_drum D hk 0 1 2, ?_, ?_⟩
  · apply (h.finite (0 + 16*k)).subset
    rintro x ⟨xe, z⟩
    exact ⟨xe, h.lift hk lock h.holds (fun _ h _ => h) xe (cool_zero_iff.mpr (h.tor x xe)) z⟩
  · intro F holds sub m
    induction m with
    | zero =>
      intro x _ hx _
      rw [pow_zero, one_smul] at hx
      rw [hx]
      exact cool_zero _ _
    | succ m ih =>
      intro x xm hx z
      rw [Nat.mul_succ]
      refine h.lift hk lock holds sub xm (ih _ (F.nsmul_mem xm _) ?_ ?_) z
      · rwa [← mul_smul, ← pow_succ]
      · rw [map_nsmul, z, smul_zero]

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.GearProof -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

theorem gear : Gear where
  cool hp s := s.cool hp
  roll hp s holds tor h := by
    obtain ⟨C, bound⟩ := h
    obtain ⟨t, thin⟩ := s.thin hp holds tor C bound
    exact thin.roll
  amplify hp s h holds sa cf xm hx ne t budget :=
    (sa.loft hp s h holds).fire.flare (h.grade s hp) holds cf xm hx ne t _
      (by simp; omega) budget

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Modularity -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL

open Classic







def Modularity : Prop :=
  ∀ (E : WeierstrassCurve ℚ), E.IsElliptic →
    ∃ A : Atlas, A.Strong ∧ ∀ q : Nat.Primes,
      (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q

theorem Modularity.completion (h : Modularity) : CompletionExistence := by
  intro E hE
  obtain ⟨A, hA, hpoly⟩ := h E hE
  exact hA.complete E hpoly

end OAI.NumberTheory.RankCircuits.XL
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Patch.Tag -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Wash

noncomputable section
variable {α β : Type} (t : Tone α β)

abbrev Tag (β : Type) := ℕ ×ₗ Lex (β → ℤ)

def Tone.tag (l : Line α) : Tag β := toLex (t.mass l, toLex (t.tail l))

namespace Tag

def mass (r : Tag β) : ℕ := (ofLex r).1
def tail (r : Tag β) : β → ℤ := ofLex (ofLex r).2

theorem ext {r s : Tag β} (hm : r.mass = s.mass) (ht : r.tail = s.tail) :
    r = s := ofLex.injective (Prod.ext hm (ofLex.injective ht))

theorem lt_of_mass_lt [LinearOrder β] {r s : Tag β} (h : r.mass < s.mass) : r < s :=
  Prod.Lex.left _ _ h

end Tag

namespace Tone

@[simp] theorem tag_mass (l) : (t.tag l).mass = t.mass l := rfl
@[simp] theorem tag_tail (l) : (t.tag l).tail = t.tail l := rfl

theorem tag_append (l m) : t.tag (l ++ m) = t.tag l + t.tag m := by
  rw [tag, Weight.mass_append, tail_append]; rfl

theorem tag_lt_of_mass_lt [LinearOrder β] {l m} (h : t.mass l < t.mass m) :
    t.tag l < t.tag m := Tag.lt_of_mass_lt h

theorem tag_cons_gt [LinearOrder β] (i l) :
    t.tag l < t.tag (i :: l) :=
  t.tag_lt_of_mass_lt (by rw [Weight.mass_cons]; exact Nat.lt_add_of_pos_left (t.weight_pos i))

theorem tag_append_lt [Finite β] [LinearOrder β] {l m} (h : t.tag l < t.tag m) (k) :
    t.tag (l ++ k) < t.tag (m ++ k) := by
  simp only [tag, Prod.Lex.toLex_lt_toLex] at *
  simp only [Weight.mass_append, tail_append, add_lt_add_iff_right, add_left_inj,
    toLex_add]
  exact h

section
variable [Finite α] [Finite β]

theorem exists_bound :
    ∃ C, (∀ i, t.weight i ≤ C) ∧ (∀ i j, (t.paint i j).natAbs ≤ C) := by
  obtain ⟨a, ha⟩ := (Set.finite_range t.toWeight.weight).bddAbove
  obtain ⟨b, hb⟩ := (Set.finite_range (fun x : Option α × β => (t.paint x.1 x.2).natAbs)).bddAbove
  exact ⟨a+b, fun i => (ha (Set.mem_range_self i)).trans (Nat.le_add_right ..),
    fun i j => (hb (Set.mem_range_self (i, j))).trans (Nat.le_add_left ..)⟩

def bound : ℕ := t.exists_bound.choose

theorem mass_le (l : Line α) : t.mass l ≤ l.length * t.bound := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [Weight.mass_cons, List.length_cons, add_mul, one_mul]
    exact (Nat.add_le_add (t.exists_bound.choose_spec.1 i) ih).trans (Nat.add_comm ..).le

theorem tail_le (l : Line α) (j : β) : (t.tail l j).natAbs ≤ t.mass l * t.bound := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (t.length_le_mass l))
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [tail_cons, Pi.add_apply, List.length_cons, add_mul, one_mul]
    exact (Int.natAbs_add_le ..).trans ((Nat.add_le_add
      (t.exists_bound.choose_spec.2 i j) ih).trans (Nat.add_comm ..).le)
end

def low (U : ℕ) : Set (Tag β) := {r | r.mass < U ∧ r ∈ Set.range t.tag}

theorem low_mono : Monotone t.low :=
  fun _ _ h _ hx => ⟨hx.1.trans_le h, hx.2⟩

variable [Finite α] [Finite β]

private theorem box_est (U D : ℕ) (S : Set (Tag β))
    (h : ∀ r ∈ S, r ∈ t.low U ∧ U ≤ r.mass + D) :
    S.Finite ∧ S.ncard ≤ D * (2 * (U * t.bound) + 1)^Nat.card β := by
  let T := U * t.bound
  have hM (r : S) : U - (r.val.mass + 1) < D := by
    have h1 := (h _ r.property).1.1
    have h2 := (h _ r.property).2
    omega
  have hT (r : S) (j : β) : (r.val.tail j).natAbs ≤ T := by
    rcases r with ⟨r, hr⟩
    obtain ⟨hu, l, rfl⟩ := (h r hr).1
    exact (t.tail_le l j).trans (Nat.mul_le_mul_right _ hu.le)
  let f (r : S) : Fin D × (β → Fin (2*T+1)) :=
    (⟨_, hM r⟩, fun j => ⟨(r.val.tail j + T).toNat, by have := hT r j; omega⟩)

  have inj : Function.Injective f := by
    intro r s e
    refine Subtype.ext (Tag.ext ?_ (funext fun j => ?_))
    · have ee : U - (r.val.mass + 1) = U - (s.val.mass + 1) :=
        congrArg (fun x => x.1.val) e
      have hr := (h _ r.property).1.1
      have hs := (h _ s.property).1.1
      omega
    · have ee : (r.val.tail j + T).toNat = (s.val.tail j + T).toNat :=
        congrArg (fun x => (x.2 j).val) e
      have hr := hT r j
      have hs := hT s j
      omega
  refine ⟨Finite.of_injective f inj, ?_⟩
  simpa [Nat.card_prod, Nat.card_fun] using Nat.card_le_card_of_injective f inj

theorem low_finite (U : ℕ) : (t.low U).Finite :=
  (t.box_est U U _ fun _ hr => ⟨hr, Nat.le_add_left ..⟩).1



theorem boundary (U D : ℕ) (S : Set (Tag β)) (hS : S ⊆ t.low U)
    (l : Line α) (hl : t.mass l ≤ D)
    (hm : ∀ m, t.tag (l ++ m) ∉ S) :
    S.ncard ≤ D * (2 * (U * t.bound) + 1)^Nat.card β := by
  have inj : (t.low (U-D)).ncard ≤ (t.low U \ S).ncard := by
    refine Set.ncard_le_ncard_of_injOn (t.tag l + ·) ?_
      (fun _ _ _ _ => add_left_cancel) ((t.low_finite U).sdiff)
    rintro _ ⟨hu, m, rfl⟩
    rw [← tag_append]
    refine ⟨⟨?_, Set.mem_range_self _⟩, hm _⟩
    rw [tag_mass] at hu
    rw [tag_mass, Weight.mass_append]
    omega
  have hsdiff := (t.box_est U D (t.low U \ t.low (U-D)) (by
    rintro r ⟨hr, hn⟩
    refine ⟨hr, ?_⟩
    by_contra! hs
    exact hn ⟨by omega, hr.2⟩)).2
  rw [Set.ncard_sdiff (t.low_mono (Nat.sub_le ..)) (t.low_finite _)] at hsdiff
  rw [Set.ncard_sdiff hS ((t.low_finite _).subset hS)] at inj
  have := Set.ncard_le_ncard hS (t.low_finite _)
  omega

end Tone

end
end OAI.NumberTheory.RankCircuits.XL.Wash
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Patch.Active -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Wash

noncomputable section
variable {p : Nat.Primes}
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
variable {X : Type} [AddCommGroup X] [Module ℤ_[p] X]
variable (ev : A →ₐ[ℤ_[p]] ℤ_[p]) (act : A →ₐ[ℤ_[p]] Module.End ℤ_[p] X)
variable {α β : Type} (t : Tone α β) (f : α → A)


def crown : Set X :=
  {x | p.val • x = 0 ∧ ∀ a, act a x = ev a • x}


structure Dry (n : ℕ) : Prop where
  gen : Algebra.adjoin ℤ_[p] (Set.range f) = ⊤
  small : ∀ i, ‖ev (f i)‖ < 1
  ties : Ties p t f
  nil : ∀ l : List A, n ≤ l.length → (∀ a ∈ l, ‖ev a‖ < 1) → act l.prod = 0

section
variable [LinearOrder β]


def Pale (x : X) (r : Tag β) : Prop :=
  ∀ l, r < t.tag l → act (stain p f l) x = 0

def Bright (l : Line α) : Prop :=
  ∃ x, Pale act t f x (t.tag l) ∧ act (stain p f l) x ≠ 0

def active : Set (Tag β) := t.tag '' {l | Bright act t f l}

end

namespace Dry
variable {ev act t f} {n : ℕ}
variable (h : Dry ev act t f n)
include h

theorem small_drop (i : Option α) : ‖ev (drop p f i)‖ < 1 := by
  cases i with
  | none => rw [drop_none, map_natCast, PadicInt.norm_lt_one_iff_dvd]
  | some i => exact h.small i

theorem crown_mem (x : X) (hx : ∀ i, act (drop p f i) x = 0) :
    x ∈ crown ev act := by
  have hx0 := hx none
  rw [drop_none, map_natCast, Module.End.natCast_apply] at hx0
  refine ⟨hx0, fun a => ?_⟩
  have ha : a ∈ Algebra.adjoin ℤ_[p] (Set.range f) := by rw [h.gen]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem b hb =>
    obtain ⟨i, rfl⟩ := hb
    have hi := hx (some i)
    obtain ⟨c, hc⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp (h.small i)
    rw [drop_some] at hi
    rw [hi, hc, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul, hx0, smul_zero]
  | algebraMap => simp
  | add _ _ _ _ h1 h2 => simp [add_smul, h1, h2]
  | mul _ _ _ _ h1 h2 =>
    rw [map_mul, map_mul, mul_apply_eq_comp, h2, map_smul, h1, smul_smul, mul_comm]

variable [LinearOrder β]

theorem crown_of_pale {x : X} {l} (hp : Pale act t f x (t.tag l)) :
    act (stain p f l) x ∈ crown ev act :=
  h.crown_mem _ fun i => by
    rw [← mul_apply_eq_comp, ← map_mul, ← stain_cons]
    exact hp _ (t.tag_cons_gt ..)

theorem bright_of_same {l m} (e : t.tag l = t.tag m)
    {x : X} (hp : Pale act t f x (t.tag l)) (hx : act (stain p f l) x ≠ 0) :
    act (stain p f m) x ≠ 0 := by
  obtain ⟨_, u, hu⟩ := h.ties (congrArg Tag.mass e) (congrArg Tag.tail e)
  have hd : t.deep p f (t.mass l + 1) ≤ LinearMap.ker (act.toLinearMap.flip x) :=
    Weight.deep_le fun _ hk => hp _ (t.tag_lt_of_mass_lt hk)
  have H : act _ x = 0 := hd hu
  intro h0
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h0, smul_zero, sub_zero] at H
  exact hx H

theorem active_iff (l) : t.tag l ∈ active act t f ↔ Bright act t f l := by
  refine ⟨?_, fun b => ⟨_, b, rfl⟩⟩
  rintro ⟨m, ⟨x, hp, hx⟩, e⟩
  exact ⟨x, e ▸ hp, h.bright_of_same e hp hx⟩

variable [Finite α] [Finite β]

omit [Finite α] in
theorem active_prefix {l m} (b : t.tag (l ++ m) ∈ active act t f) :
    Bright act t f l := by
  obtain ⟨x, hp, hx⟩ := (h.active_iff _).mp b
  rw [stain_append, map_mul, mul_apply_eq_comp] at hx
  refine ⟨_, fun k hk => ?_, hx⟩
  rw [← mul_apply_eq_comp, ← map_mul, ← stain_append]
  exact hp _ (t.tag_append_lt hk m)

omit [LinearOrder β] in
theorem low_of_nonzero {x : X} {l} (hx : act (stain p f l) x ≠ 0) :
    t.tag l ∈ t.low (n * t.bound + 1) := by
  have hl : l.length < n := by
    by_contra! he
    apply hx
    rw [stain, h.nil, LinearMap.zero_apply]
    · simpa using he
    · intro a ha
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      exact h.small_drop i
  exact ⟨Nat.lt_succ_of_le ((t.mass_le _).trans (Nat.mul_le_mul_right _ hl.le)), Set.mem_range_self _⟩

theorem active_subset : active act t f ⊆ t.low (n * t.bound + 1) := by
  rintro _ ⟨l, ⟨x, _, hx⟩, rfl⟩
  exact h.low_of_nonzero hx

theorem active_finite : (active act t f).Finite :=
  (t.low_finite _).subset h.active_subset

theorem top {x : X} (hx : x ≠ 0) :
    ∃ l, Pale act t f x (t.tag l) ∧ act (stain p f l) x ≠ 0 := by
  let S := t.tag '' {l | act (stain p f l) x ≠ 0}
  have hS : S.Finite := (t.low_finite (n * t.bound + 1)).subset (by
    rintro _ ⟨l, hl, rfl⟩; exact h.low_of_nonzero hl)
  have hN : S.Nonempty :=
    ⟨_, [], by simpa using hx, rfl⟩
  obtain ⟨_, ⟨l, hl, rfl⟩, hs⟩ := Set.exists_max_image _ id hS hN
  exact ⟨l, fun k hk => not_ne_iff.mp fun hk' => (hs _ ⟨k, hk', rfl⟩).not_gt hk, hl⟩

theorem sep (x : X) (hx : x ≠ 0) :
    ∃ a, act a x ∈ crown ev act ∧ act a x ≠ 0 :=
  let ⟨_, hp, hne⟩ := h.top hx
  ⟨_, h.crown_of_pale hp, hne⟩


theorem card_le [Finite X] :
    Nat.card X ≤ Nat.card (crown ev act) ^ (active act t f).ncard := by
  let I := active act t f
  have : Finite I := h.active_finite
  choose rep hrep using show ∀ r : I, ∃ l, t.tag l = r.val from fun r =>
    let ⟨l, _, e⟩ := r.property
    ⟨l, e⟩
  let above (r : I) (x : X) (l : {l // r.val < t.tag l}) := act (stain p f l.val) x
  let code (x : X) (r : I) : crown ev act :=
    ⟨act (stain p f (rep r)) (x - Function.invFun (above r) (above r x)),
      h.crown_of_pale (by
        rw [hrep]; intro l hl; rw [map_sub, sub_eq_zero]
        exact congrFun (Function.apply_invFun_apply (f := above r) (a := x)).symm ⟨l, hl⟩)⟩
  have hinj : Function.Injective code := by
    intro x y e
    by_contra hxy
    obtain ⟨l, hp, hl⟩ := h.top (sub_ne_zero.mpr hxy)
    let r : I := ⟨t.tag l, l, ⟨_, hp, hl⟩, rfl⟩
    have he : above r x = above r y :=
      funext fun k => sub_eq_zero.mp (by unfold above; rw [← map_sub]; exact hp _ k.property)
    have ec := congrArg Subtype.val (congrFun e r)
    dsimp only [code] at ec
    rw [he, ← sub_eq_zero, ← map_sub, sub_sub_sub_cancel_right] at ec
    exact h.bright_of_same (hrep r).symm hp hl ec
  simpa [Nat.card_fun, I] using Nat.card_le_card_of_injective code hinj

end Dry
end
end OAI.NumberTheory.RankCircuits.XL.Wash
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Patch.Det -/
section
namespace OAI.NumberTheory.RankCircuits.XL.Wash

noncomputable section
variable {p : Nat.Primes}
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
variable {X : Type} [AddCommGroup X] [Module ℤ_[p] X]
variable (ev : A →ₐ[ℤ_[p]] ℤ_[p]) (act : A →ₐ[ℤ_[p]] Module.End ℤ_[p] X)

namespace Dual

theorem ann [Finite X] (S : AddSubgroup (AddChar X ℂ)) (χ : AddChar X ℂ)
    (h : ∀ x, (∀ ψ ∈ S, ψ x = 1) → χ x = 1) : χ ∈ S := by
  rw [← QuotientAddGroup.eq_zero_iff]
  change (QuotientAddGroup.mk' S) χ = 0
  rw [← AddChar.forall_apply_eq_zero]
  intro τ
  obtain ⟨x, hx⟩ := AddChar.doubleDualEmb_bijective.2
    (τ.compAddMonoidHom (QuotientAddGroup.mk' S))
  have hx' (ψ : AddChar X ℂ) : ψ x = τ (QuotientAddGroup.mk' S ψ) :=
    DFunLike.congr_fun hx ψ
  rw [← hx']
  apply h
  intro ψ hψ
  have : QuotientAddGroup.mk' S ψ = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hψ
  rw [hx', this]
  simp

variable {ι : Type} [Fintype ι] (τ : ι → AddChar X ℂ)

def combo : (ι → A) →+ AddChar X ℂ where
  toFun v := ∑ i, (τ i).compAddMonoidHom ((act (v i)).toAddMonoidHom)
  map_zero' := by
    ext x
    simp [AddChar.sum_apply]
  map_add' v w := by
    ext x
    simp [AddChar.sum_apply, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

theorem combo_apply (v : ι → A) (x) :
    combo act τ v x = ∏ i, τ i (act (v i) x) := by
  simp [combo, AddChar.sum_apply]

theorem combo_smul (a : A) (v : ι → A) (x) :
    combo act τ (a • v) x = combo act τ v (act a x) := by
  simp [combo_apply, mul_comm a]

theorem combo_single [DecidableEq ι] (i : ι) (a : A) (x) :
    combo act τ (Pi.single i a) x = τ i (act a x) := by
  rw [combo_apply, Finset.prod_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

variable (d : A)
variable (sep : ∀ x : X, (∀ i a, τ i (act a x) = 1) → x = 0)
variable (fail : ∀ x, (∀ a : A, ev a = 0 → act a x = 0) → act d x = 0)
include sep fail

theorem row [Finite X] [DecidableEq ι] (i : ι) :
    ∃ r, combo act τ r = 0 ∧ (∀ j, ev (r j) = if i = j then ev d else 0) := by
  let S : AddSubgroup (ι → A) :=
    { carrier := {b | ∀ j, ev (b j) = 0}
      zero_mem' := fun _ => map_zero _
/- -/ add_mem' := fun hv hw j => by rw [Pi.add_apply, map_add, hv, hw, zero_add]
      neg_mem' := fun hv j => by rw [Pi.neg_apply, map_neg, hv, neg_zero] }
  have H : combo act τ (Pi.single i d) ∈ S.map (combo act τ) := by
    refine ann _ _ fun x hx => ?_
    rw [combo_single, fail]
    · simp
    intro a ha
    apply sep
    intro j b
    rw [← mul_apply_eq_comp, ← map_mul, ← combo_single]
    refine hx _ ⟨_, ?_, rfl⟩
    intro k
    by_cases hk : k = j
    · simp [hk, ha]
    · rw [Pi.single_eq_of_ne hk, map_zero]
  obtain ⟨b, hb, e⟩ := H
  refine ⟨Pi.single i d - b, by rw [map_sub, e, sub_self], fun j => ?_⟩
  rw [Pi.sub_apply, map_sub, hb, sub_zero, Pi.single_apply]
  simp only [eq_comm (a := j)]
  split
  · rfl
  · exact map_zero _

theorem det [Finite X] :
    ∃ f, ev f = ev d ^ Fintype.card ι ∧ act f = 0 := by
  classical
  choose r hr hr' using row ev act τ d sep fail
  let M := Matrix.of r
  have h : ev.mapMatrix M = ev d • 1 := by
    apply Matrix.ext; intro i j
    change ev (r i j) = _
    simp [hr', Matrix.one_apply]
  refine ⟨M.det, by rw [ev.map_det, h, Matrix.det_smul, Matrix.det_one, mul_one], ?_⟩
  apply LinearMap.ext
  intro x
  refine sep _ (fun i a => ?_)
  rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp, ← combo_single]
  have v : Pi.single i M.det = ∑ j, M.adjugate i j • r j := by
    funext k
    rw [Pi.single_apply, Finset.sum_apply]
    change _ = (M.adjugate * M) i k
    rw [Matrix.adjugate_mul]
    simp [Matrix.one_apply, eq_comm]
  rw [v, map_sum, AddChar.sum_apply]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [combo_smul, hr]
  rfl

end Dual

theorem det_trick [Finite X] (S : Set X) (B : ℕ) (hB : Nat.card S ≤ B)
    (sep : ∀ x : X, x ≠ 0 → ∃ a, act a x ∈ S ∧ act a x ≠ 0)
    (c : ℤ_[p])
    (fail : ∀ x : X, (∀ a, act a x = ev a • x) → c • x = 0) :
    ∃ f, ev f = c ^ B ∧ act f = 0 := by
  classical
  let := Fintype.ofFinite S
  have H (x : S) : ∃ χ : AddChar X ℂ, x.val ≠ 0 → χ x.val ≠ 1 := by
    by_cases h : x.val = 0
    · exact ⟨0, fun hn => (hn h).elim⟩
    obtain ⟨χ, hχ⟩ := AddChar.exists_apply_ne_zero.mpr h
    exact ⟨χ, fun _ => hχ⟩
  choose τ hτ using H
  let d := algebraMap ℤ_[p] A c
  obtain ⟨f, he, hf⟩ := Dual.det ev act τ d (by
    intro x hx
    by_contra h
    obtain ⟨a, ha, hne⟩ := sep x h
    exact hτ ⟨_, ha⟩ hne (hx ..)) (by
    intro x hx
    rw [act.commutes, Module.algebraMap_end_apply]
    refine fail x fun a => ?_
    have k := hx (a - algebraMap ℤ_[p] A (ev a)) (by simp)
    rwa [map_sub, LinearMap.sub_apply, act.commutes, Module.algebraMap_end_apply, sub_eq_zero] at k)
  rw [Nat.card_eq_fintype_card] at hB
  refine ⟨f * d ^ (B - Fintype.card S), ?_, by rw [map_mul, hf, zero_mul]⟩
  rw [map_mul, map_pow, he, ← pow_add, Nat.add_sub_of_le hB, ev.commutes, Algebra.algebraMap_self_apply]

end
end OAI.NumberTheory.RankCircuits.XL.Wash
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Patch.Entropy -/
section
namespace OAI.NumberTheory.RankCircuits.XL.Wash

noncomputable section
variable {p : Nat.Primes}
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
variable {X : Type} [AddCommGroup X] [Module ℤ_[p] X]
variable (ev : A →ₐ[ℤ_[p]] ℤ_[p]) (act : A →ₐ[ℤ_[p]] Module.End ℤ_[p] X)
variable {α β : Type} (t : Tone α β) (f : α → A)

namespace Dry

variable (p)

def stack (s : Set (Tag β)) : Submodule ℤ_[p] A :=
  Submodule.span _ (stain p f '' (t.tag ⁻¹' s))

variable {p t f}

theorem stack_mem {s : Set (Tag β)} {l} (h : t.tag l ∈ s) :
    stain p f l ∈ stack p t f s :=
  Submodule.subset_span ⟨_, h, rfl⟩

theorem stack_le {s : Set (Tag β)} {P : Submodule ℤ_[p] A}
    (h : ∀ l, t.tag l ∈ s → stain p f l ∈ P) :
    stack p t f s ≤ P := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l, hl, rfl⟩
  exact h l hl

variable {ev act} {n : ℕ} (h : Dry ev act t f n)
include h

section
variable [LinearOrder β]

theorem eliminate {l} (b : Bright act t f l) {g : A}
    (hg : g ∈ stack p t f (Set.Ici (t.tag l))) (ha : act g = 0) :
    g ∈ stack p t f (Set.Ioi (t.tag l)) := by
  let P := stack p t f (Set.Ioi (t.tag l))
  have sub : stack p t f (Set.Ici (t.tag l)) ≤
      (ℤ_[p] ∙ stain p f l) ⊔ P := by
    refine stack_le fun k hk => ?_
    rcases lt_or_eq_of_le (Set.mem_Ici.mp hk) with hlt | he
    · exact Submodule.mem_sup_right (stack_mem hlt)
    obtain ⟨hm, u, hu⟩ := h.ties (congrArg Tag.mass he.symm) (congrArg Tag.tail he.symm)
    refine Submodule.mem_sup.mpr ⟨_, Submodule.mem_span_singleton.mpr ⟨(u : ℤ_[p]), rfl⟩,
      _, ?_, add_sub_cancel ..⟩
    rw [hm] at hu
    exact Weight.deep_le (fun _ hx => stack_mem (t.tag_lt_of_mass_lt hx)) hu
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (sub hg)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨x, hp, hx⟩ := b
  have sub' : P ≤ LinearMap.ker (act.toLinearMap.flip x) :=
    stack_le hp
  have hz' : act z x = 0 := sub' hz
  rw [map_add, map_smul] at ha
  have he := DFunLike.congr_fun ha x
  rw [LinearMap.zero_apply, LinearMap.add_apply, LinearMap.smul_apply, hz', add_zero] at he

  have hc : (p.val : ℤ_[p]) ∣ c := by
    rw [← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff]
    exact fun hu => hx (hu.smul_eq_zero.mp he)
  refine add_mem ?_ hz
  obtain ⟨d, rfl⟩ := hc
  rw [mul_comm, mul_smul]
  apply Submodule.smul_mem
  simpa [Algebra.smul_def] using
    (stack_mem (p := p) (t := t) (f := f) (s := Set.Ioi (t.tag l)) (t.tag_cons_gt none l))

end

theorem dvd_eval (l : Line α) :
    (p.val : ℤ_[p]) ^ l.length ∣ ev (stain p f l) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [stain_cons, map_mul, List.length_cons, pow_succ']
    exact mul_dvd_mul ((PadicInt.norm_lt_one_iff_dvd _).mp (h.small_drop i)) ih

variable [Finite α] [Finite β]

section
variable [LinearOrder β] {g : A} {E : ℕ}
variable (he : ev g = p.val ^ E)
include he

theorem advance (s : Set (Tag β)) (hg : g ∈ stack p t f s) :
    ∃ r ∈ t.low (E * t.bound + 1), r ∈ s ∧ g ∈ stack p t f (Set.Ici r) := by
  let L := t.low (E * t.bound + 1)
  have hn : (L ∩ s).Nonempty := by
    by_contra hn
    let P : Ideal ℤ_[p] := Ideal.span {(p.val : ℤ_[p]) ^ (E+1)}
    have sub : stack p t f s ≤ Submodule.comap ev.toLinearMap P := by
      refine stack_le fun l hl => ?_
      have hlen : E+1 ≤ l.length := by
        by_contra! hs
        exact hn ⟨t.tag l, ⟨Nat.lt_add_one_of_le ((t.mass_le _).trans
          (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp hs))), Set.mem_range_self _⟩, hl⟩
      exact Ideal.mem_span_singleton.mpr ((pow_dvd_pow _ hlen).trans (h.dvd_eval _))
    have hd := (Ideal.mem_span_singleton.mp (show ev g ∈ P from sub hg))
    rw [he, pow_succ] at hd
    apply (PadicInt.prime_p (p := p.val)).not_isUnit
    rw [isUnit_iff_dvd_one]
    obtain ⟨a, ha⟩ := hd
    refine ⟨a, mul_left_cancel₀ (pow_ne_zero E PadicInt.prime_p.ne_zero) ?_⟩
    rw [mul_one, ←mul_assoc]
    exact ha
  obtain ⟨r, ⟨hr, hs⟩, hm⟩ := Set.exists_min_image _ id ((t.low_finite _).inter_of_left _) hn
  refine ⟨r, hr, hs, stack_le ?_ hg⟩
  intro l hl
  refine stack_mem ?_

  rcases lt_or_ge (t.tag l).mass (E * t.bound + 1) with hm' | hm'
  · exact hm _ ⟨⟨hm', Set.mem_range_self _⟩, hl⟩
  · exact (Tag.lt_of_mass_lt (hr.1.trans_le hm')).le



theorem dull (ha : act g = 0) :
    ∃ l, t.mass l ≤ E * t.bound ∧ ¬ Bright act t f l := by
  let s := t.low (E * t.bound + 1) ∩ {r | g ∈ stack p t f (Set.Ici r)}
  have hn : s.Nonempty := by
    have hg : g ∈ stack p t f Set.univ := by
      have : g ∈ t.deep p f 0 := by rw [Weight.deep_zero, h.gen]; trivial
      exact Weight.deep_le (fun _ _ => stack_mem (Set.mem_univ _)) this
    obtain ⟨r, hr, _, hg⟩ := h.advance he _ hg
    exact ⟨r, hr, hg⟩
  obtain ⟨_, ⟨⟨hlo, l, rfl⟩, hg⟩, hm⟩ :=
    Set.exists_max_image s id ((t.low_finite _).inter_of_left _) hn
  refine ⟨l, Nat.lt_succ_iff.mp hlo, fun b => ?_⟩
  obtain ⟨r, hr, hlt, hg'⟩ := h.advance he _ (h.eliminate b hg ha)
  exact (hm r ⟨hr, hg'⟩).not_gt hlt

end

end Dry

variable [Finite α] [Finite β]

def Tone.cost (B N : ℕ) : ℕ :=
  B * (N * B * t.bound * (2 * ((t.bound + 1)*t.bound) + 1)^Nat.card β)

variable {ev act t f} {n : ℕ}







theorem Dry.eigen [Finite X] (h : Dry ev act t f n) (B N : ℕ)
    (hB : Nat.card (crown ev act) ≤ B)
    (hX : p.val ^ (t.cost B N * (n+1)^Nat.card β) < Nat.card X) :
    ∃ x : X, p.val ^ N • x ≠ 0 ∧ ∀ a, act a x = ev a • x := by
  by_contra! hv
  let := Fintype.ofFinite β
  let := LinearOrder.lift' _ (Fintype.equivFin β).injective
  obtain ⟨g, he, ha⟩ := det_trick ev act _ B hB h.sep (p.val ^ N) (by
    intro x hx
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    by_contra hn
    obtain ⟨_, hbad⟩ := hv x hn
    exact hbad (hx _))
  rw [← pow_mul] at he
  obtain ⟨l, hl, hb⟩ := h.dull he ha
  have thin := t.boundary _ _ _ h.active_subset l hl (fun _ hm => hb (h.active_prefix hm))

  apply hX.not_ge
  have bound : Nat.card (crown ev act) ≤ p.val ^ B :=
    hB.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left p.property.two_le _))
  rw [Tone.cost, mul_assoc, mul_assoc (N * B * _), ← mul_pow, pow_mul]
  refine h.card_le.trans ((Nat.pow_le_pow_left bound _).trans
    (Nat.pow_le_pow_right (Nat.pow_pos p.property.pos) (thin.trans ?_)))
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
  generalize t.bound = k
  rw [add_mul _ _ (n+1), one_mul, mul_assoc 2, mul_right_comm (k+1)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (by rw [add_mul, mul_add, mul_comm k n, one_mul]; omega))) (by omega)

end
end OAI.NumberTheory.RankCircuits.XL.Wash
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Patch.Standard -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Patch

open Nat (Primes)
open Module (End)
open Gal North Iw Auto

noncomputable section
variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]

variable (a : Anchor p) (S R : Finset Primes)


structure Zone : Prop where
  prime : p.val = 3 ∨ p.val = 5
  adequate : a.bar.Adequate
  mem : p ∈ S
  outside : ∀ q ∉ S, a.bar.Ur q
  sub : R ⊆ S
  notMem : p ∉ R
  switch : ∀ q ∈ R, a.bar.Ur q
  fixed : ∀ q ∈ S, q ∉ R → q ≠ p → ¬ a.bar.ScalarI q

variable {a} in
structure Endpt (Z : Packet a) (U : Finset Primes) : Prop where
  sub : U ⊆ R
  st : ∀ q ∈ U, Z.Strict q
  ur : ∀ q ∈ R, q ∉ U → Z.Ur q
  solid : U.Nonempty → Z.Solid

abbrev Script (p : Primes) := FreeAlgebra ℤ_[p] GQ

variable {a} in

abbrev page (Z : Packet a) : Script p →ₐ[ℤ_[p]] QL p :=
  FreeAlgebra.lift _ Z.tr

def resTr (g : GQ) : ℤ_[p] := (a.bar.tr g).val

variable {a} in
def ownTr (Z : Packet a) (g : GQ) : ℤ_[p] := unink (Z.tr g)

variable (wheel : Kq p →* End ℤ_[p] H) (tr : GQ → End ℤ_[p] H)


abbrev play : Script p →ₐ[ℤ_[p]] End ℤ_[p] H := FreeAlgebra.lift _ tr

def Eigen (v : GQ → ℤ_[p]) (x : H) : Prop :=
  ∀ g, tr g x = v g • x

variable {a} in

def Visible (M : Submodule ℤ_[p] H) (Z : Packet a) : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∃ s : Finset H, (∀ x ∈ s, x ∈ M) ∧
    ∀ f, (∀ x ∈ s, play tr f x = 0) → ‖page Z f‖ < ε

variable {a} in

def Supported (s : Finset (Packet a)) (x : H) : Prop :=
  ∀ f, (∀ Z ∈ s, page Z f = 0) → play tr f x = 0

variable {a} in
def Sun (M : Submodule ℤ_[p] H) (Y : Packet a) : Prop :=
  ∃ C : ℕ, ∀ m : ℕ, ∃ x ∈ M, addOrderOf x = p.val ^ m ∧
    Cool (kPieces wheel) (C*m) x ∧ Eigen tr (ownTr Y) x


structure Test (q : Primes) (x : H) : Prop where
  sign : ∃ s : ℤˣ, tr (loc q (frob q)) x = ((s : ℤ) * ((q.val : ℤ) + 1)) • x
  fixed : ∀ i ∈ inertia q, ∀ g : GQ, tr (loc q i * g) x = tr g x



def Pass {ι : Type} (J : ι → End ℤ_[p] H) (q : Primes) (loss : ℕ → ℕ)
    (M M' : Submodule ℤ_[p] H) : Prop :=
  ∀ (m d : ℕ) (v : GQ → ℤ_[p]), ∀ x ∈ M,
    Cool (gust wheel J) d x → Eigen tr v x → p.val ^ loss m • x ≠ 0 → Test tr q x →
    ∃ x' ∈ M', Cool (gust wheel J) d x' ∧ Eigen tr v x' ∧ p.val ^ m • x' ≠ 0


structure Base (M : Submodule ℤ_[p] H) : Prop where
  holds_wheel : Holds (⇑wheel) M
  holds_tr : Holds tr M
  finite : {x | x ∈ M ∧ p.val • x = 0 ∧ FixedBall wheel 2 x}.Finite
  gk : ∃ C : ℕ, ∀ (m : ℕ) (s : Finset H),
    (∀ x ∈ s, x ∈ M ∧ p.val • x = 0 ∧ Eigen tr (resTr a) x ∧ FixedBall wheel (m+2) x) →
    s.card ≤ p.val ^ (C * p.val ^ m * (m+1)^C)

section
variable {a} in

structure Allowed (Q U : Finset Primes) (thin : Option Primes) (Z : Packet a) : Prop where
  outside : ∀ q ∉ S ∪ Q, Z.Ur q
  ur : ∀ q ∈ R, q ∉ U → Z.Ur q
  st : ∀ q, thin = some q → Z.St q

variable (n : ℕ) {Q : Finset Primes} (J : Q → End ℤ_[p] H)


structure Layer (U : Finset Primes) (thin : Option Primes) (M : Submodule ℤ_[p] H) : Prop where
  holds_wheel : Holds (⇑wheel) M
  holds_tr : Holds tr M
  holds_diam : Holds J M
  sail : Sail wheel J n M
  spectral : ∀ x ∈ M, ∃ s : Finset (Packet a),
    (∀ Z ∈ s, Allowed S R Q U thin Z) ∧ Supported tr s x


structure Control (V W : Submodule ℤ_[p] H) : Prop where
  sub : V ≤ W
  fixed : ∀ x ∈ V, ∀ i, J i x = x
  descend : ∃ s : Finset (End ℤ_[p] H), s.card ≤ 2 ^ Q.card ∧
    (∀ f ∈ s, (∀ g, Commute f (wheel g)) ∧ ∀ g, Commute f (tr g)) ∧
    ∀ x ∈ W, (∀ i, J i x = x) →
      (∀ f ∈ s, f x ∈ V) ∧ ((∀ f ∈ s, f x = 0) → x = 0)
  inertia_tr : ∀ i : Q, ∃ g ∈ inertia i.val, ∀ x ∈ W,
    J i (J i x) + x = J i (tr (loc i.val g) x)

end

variable (V : Finset Primes → Submodule ℤ_[p] H)


structure Season (loss : Primes → ℕ → ℕ) (n : ℕ) (Q : Finset Primes) where
  J : Q → End ℤ_[p] H
  diamonds : Diamonds wheel J
  comm_tr (i g) : Commute (J i) (tr g)
  W : Finset Primes → Submodule ℤ_[p] H
  T : Primes → Finset Primes → Submodule ℤ_[p] H
  main {U} (h : U ⊆ R) : Layer a S R wheel tr n J U none (W U)
  thin {U q} (h : U ⊆ R) (hq : q ∈ U) : Layer a S R wheel tr n J U (some q) (T q U)
  sub {U q} (h : U ⊆ R) (hq : q ∈ U) : T q U ≤ W U
  control {U} (h : U ⊆ R) : Control wheel tr J (V U) (W U)
  raise {U q} (h : U ⊆ R) (hq : q ∈ U) :
    Pass wheel tr J q (loss q) (W (U.erase q)) (T q U)
  lower {U q} (h : U ⊆ R) (hq : q ∈ U) :
    Pass wheel tr J q (loss q) (W U) (W (U.erase q))


structure Spring : Prop where
  spin : Spin wheel
  wheel_tr (k g) : Commute (wheel k) (tr g)
  pair (g g') : Commute (tr g) (tr g')
  base {U} (h : U ⊆ R) : Base a wheel tr (V U)
  seasons : ∃ loss, ∀ n ≥ 1, ∀ Q, a.Aux S n Q →
    Nonempty (Season a S R wheel tr V loss n Q)


class Standard : Prop where
  lift {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
      {a : Anchor p} {S R : Finset Primes} (zone : Zone a S R)
      {wheel : Kq p →* End ℤ_[p] H} {tr : GQ → End ℤ_[p] H}
      {V : Finset Primes → Submodule ℤ_[p] H} (spring : Spring a S R wheel tr V)
      {Z Y : Packet a} {U L : Finset Primes} (start : Endpt R Z U)
      (detect : Visible tr (V U) Z) (goal : Endpt R Y L) (solid : Y.Solid)
      (good : ∀ q ∉ S, Y.Ur q)
      (profiles : ∀ q ∈ S, q ∉ R → q ≠ p → Z.profile q = Y.profile q) :
    Sun wheel tr (V L) Y

end
end OAI.NumberTheory.RankCircuits.XL.Patch
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Patch.Script -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Patch

open Nat (Primes)
open Module (End)
open Gal North Iw Auto

noncomputable section
variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
variable {a : Anchor p}
variable {wheel : Kq p →* End ℤ_[p] H} {tr : GQ → End ℤ_[p] H}
variable {M : Submodule ℤ_[p] H}

abbrev score (v : GQ → ℤ_[p]) : Script p →ₐ[ℤ_[p]] ℤ_[p] := FreeAlgebra.lift _ v
abbrev muted (a : Anchor p) (f : Script p) : Prop := ‖score (resTr a) f‖ < 1

variable {x : H} {v : GQ → ℤ_[p]}

theorem resTr_val (a : Anchor p) (g) : PadicInt.toZMod (resTr a g) = a.bar.tr g := by
  simp [resTr]

theorem ownTr_val {Z : Packet a} (h : Z.Solid) (g) :
    PadicInt.toZMod (ownTr Z g) = a.bar.tr g :=
  ink_reduces_iff.mp (by rw [ownTr, (h.tr g).eq]; exact Z.reduces_tr g)

theorem page_reduces (Z : Packet a) (f : Script p) :
    Reduces (page Z f) (PadicInt.toZMod (score (resTr a) f)) := by
  induction f using FreeAlgebra.induction with
  | grade0 => rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self_apply]; exact ink_reduces _
  | grade1 =>
    rw [page, FreeAlgebra.lift_ι_apply, score, FreeAlgebra.lift_ι_apply, resTr_val]
    exact Z.reduces_tr _
  | add _ _ h g => rw [map_add, map_add, map_add]; exact h.add g
  | mul _ _ h g => rw [map_mul, map_mul, map_mul]; exact h.mul g

theorem page_small_iff (Z : Packet a) (f : Script p) :
    ‖page Z f‖ < 1 ↔ muted a f := by
  rw [← reduces_zero, muted, ← padic_zero_iff]
  exact ⟨(page_reduces Z f).unique, fun h => h ▸ page_reduces Z f⟩

theorem Eigen.play_eq (h : Eigen tr v x) (f : Script p) :
    play tr f x = score v f • x := by
  induction f using FreeAlgebra.induction with
  | grade0 => simp
  | grade1 => simpa [play, score] using h _
  | add _ _ h g => rw [map_add, map_add, LinearMap.add_apply, h, g, add_smul]
  | mul _ _ h g => rw [map_mul, map_mul, End.mul_apply, g, map_smul, h, smul_smul, mul_comm]

theorem comm_play {δ : End ℤ_[p] H} (h : ∀ g, Commute δ (tr g)) (f : Script p) :
    Commute δ (play tr f) := by
  induction f using FreeAlgebra.induction with
  | grade0 => rw [AlgHom.commutes]; exact (Algebra.commutes ..).symm
  | grade1 => simpa [play] using h _
  | add _ _ h g => rw [map_add]; exact h.add_right g
  | mul _ _ h g => rw [map_mul]; exact h.mul_right g

theorem holds_play (h : Holds tr M) : Holds (⇑(play tr)) M := by
  intro f
  induction f using FreeAlgebra.induction with
  | grade0 => intro x hx; rw [AlgHom.commutes, Module.algebraMap_end_apply]; exact M.smul_mem _ hx
  | grade1 => rw [play, FreeAlgebra.lift_ι_apply]; exact h _
  | add _ _ h g => intro x hx; rw [map_add]; exact M.add_mem (h hx) (g hx)
  | mul _ _ h g => intro x hx; rw [map_mul]; exact h (g hx)

private theorem page_inv (Z : Packet a) {f : Script p} (hf : ‖page Z f‖ = 1) :
    ∃ g, page Z g * page Z f = 1 := by
  let ι := IsScalarTower.toAlgHom ℤ_[p] (OL p) (QL p)
  let S := (page Z).range.comap ι
  let y := OL.mk (page Z f) hf.le
  have hy : ι y = page Z f := OL.coe_mk ..
  have ys : y ∈ S := ⟨_, hy.symm⟩
  let : Algebra.IsIntegral S (OL p) := Algebra.IsIntegral.tower_top ℤ_[p]
  have hu : IsUnit (⟨y, ys⟩ : S) := by
    apply IsLocalHom.map_nonunit (S := OL p) (f := algebraMap S (OL p))
    change IsUnit y
    rw [OL.isUnit_iff, ← OL.norm_coe]
    exact hy.symm ▸ hf
  obtain ⟨u, he⟩ := hu
  let z : S := ↑u⁻¹
  obtain ⟨g, hg⟩ := z.property
  refine ⟨g, ?_⟩
  have hm : z * ⟨y, ys⟩ = 1 := he ▸ u.inv_mul
  change page Z g = ι z.val at hg
  rw [hg, ← hy, ← map_mul]
  exact (congrArg (fun w : S => ι w.val) hm).trans (map_one _)

namespace Supported
variable {s t : Finset (Packet a)}

theorem mono (h : Supported tr s x) (hs : s ⊆ t) : Supported tr t x :=
  fun f hf => h f fun _ hs' => hf _ (hs hs')

theorem rel (h : Supported tr s x) {f g : Script p} (hf : ∀ Z ∈ s, page Z f = page Z g) :
    play tr f x = play tr g x := by
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]
  exact h _ (fun Z hz => by rw [map_sub, hf Z hz, sub_self])


theorem mask (h : Supported tr s x) (f : Script p)
    (hf : ∀ Z ∈ s, page Z f ≠ 0 → Z ∈ t) : Supported tr t (play tr f x) := by
  intro g hg
  rw [← End.mul_apply, ← map_mul]
  refine h _ fun Z hz => ?_
  rw [map_mul]
  by_cases h0 : page Z f = 0
  · rw [h0, mul_zero]
  · rw [hg _ (hf Z hz h0), zero_mul]

theorem eq_zero (h : Supported (a := a) tr ∅ x) : x = 0 := by
  simpa using h 1 (by simp)




theorem no_cycle (h : Supported tr s x) {f : Script p} (hf : muted a f)
    (he : play tr f x = x) : x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact h.eq_zero
  | insert Z s _ ih =>
    apply ih
    have hz : Reduces (page Z (1-f)) 1 := by
      rw [map_sub, map_one]
      exact Reduces.one.of_near (by simpa using (page_small_iff Z f).mpr hf)
    obtain ⟨g, hg⟩ := page_inv Z (hz.norm_eq one_ne_zero)
    have mx : play tr (1 - g * (1-f)) x = x := by simp [he]
    rw [← mx]
    refine h.mask _ fun Y hy hne => ?_
    rcases Finset.mem_insert.mp hy with rfl | h
    · exact False.elim (hne (by rw [map_sub, map_one, map_mul, hg, sub_self]))
    · exact h

end Supported


theorem Supported.kill {s : Finset (Packet a)} (h : Supported tr s x)
    (l : List (Script p)) (hl : ∀ f ∈ l, muted a f)
    (t : Set H) (fin : t.Finite) (ht : t.ncard ≤ l.length)
    (horb : ∀ f, play tr f x ∈ t) : play tr l.prod x = 0 := by
  have hx : x ∈ t := by simpa using horb 1
  induction l using List.reverseRecOn generalizing x t with
  | nil =>
    have : 0 < t.ncard := Set.ncard_pos fin |>.mpr ⟨_, hx⟩
    exact False.elim (this.not_ge ht)
  | append_singleton l f ih =>
    by_cases h0 : x = 0
    · simp [h0]
    have hf := hl f (by simp)
    have horb' (g) : play tr g (play tr f x) ∈ t \ {x} := by
      rw [← End.mul_apply, ← map_mul]
      refine ⟨horb _, fun he => h0 (h.no_cycle ?_ he)⟩
      rw [muted, map_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt hf
    rw [List.prod_append, List.prod_singleton, map_mul, End.mul_apply]
    have hs : (t \ {x}).ncard < t.ncard :=
      Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun g => (g hx).2 rfl⟩ fin
    simp only [List.length_append, List.length_singleton] at ht
    exact ih (h.mask f (fun _ hz _ => hz)) (fun _ hm => hl _ (by simp [hm]))
      _ fin.sdiff (by omega) horb' (by simpa using horb' 1)

variable {ι : Type} {D : ι → End ℤ_[p] H}


theorem play_kill {C : ℕ} (fin : Finite (M ⊓ chill D 1 : Submodule ℤ_[p] H))
    (num : Nat.card (M ⊓ chill D 1 : Submodule ℤ_[p] H) ≤ C)
    (hD : Holds D M) (ht : Holds tr M) (hc : ∀ i g, Commute (D i) (tr g))
    (hs : ∀ x ∈ M, ∃ s, Supported (a := a) tr s x)
    (d : ℕ) (hx : x ∈ M) (hk : Cool D d x)
    (l : List (Script p)) (len : C * d ≤ l.length) (hl : ∀ f ∈ l, muted a f) :
    play tr l.prod x = 0 := by
  induction d generalizing x l with
  | zero => rw [cool_zero_iff.mp hk, map_zero]
  | succ d ih =>
    rw [Nat.mul_succ] at len
    let y := play tr (l.drop C).prod x
    have hy : y ∈ M := holds_play ht _ hx
    have cold : Cool D 1 y := by
      refine cool_one_iff.mpr fun i => ?_
      dsimp only [y]
      rw [← End.mul_apply,
        ← (commute_letter (fun j => (comm_play (hc j) _).symm) i).eq, End.mul_apply]
      exact ih (hD.hit i hx) (hk.hit i) _ (by rw [List.length_drop]; omega)
        (fun _ h => hl _ (List.mem_of_mem_drop h))
    obtain ⟨s, hs⟩ := hs _ hy
    rw [← List.take_append_drop C l, List.prod_append, map_mul, End.mul_apply]
    refine hs.kill _ (fun _ h => hl _ (List.mem_of_mem_take h))
      ((M ⊓ chill D 1 : Submodule ℤ_[p] H) : Set H) fin ?_ ?_
    · rw [List.length_take_of_le (by omega), ← Nat.card_coe_set_eq]
      exact num
    · exact fun f => ⟨holds_play ht _ hy, cold.map fun j => (comm_play (hc j) _).symm⟩

end
end OAI.NumberTheory.RankCircuits.XL.Patch
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Patch.Tiny -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Patch
open Module (End)
open Iw

def Tiny (X : Type) (n : ℕ) : Prop := Finite X ∧ Nat.card X ≤ n

namespace Tiny

variable {X Y ι : Type} {m n : ℕ}

theorem of_fin (h : Finite X) : Tiny X (Nat.card X) := ⟨h, le_rfl⟩

theorem mono (h : Tiny X m) (hm : m ≤ n) : Tiny X n := ⟨h.1, h.2.trans hm⟩

theorem pos [Nonempty X] (h : Tiny X m) : 0 < m := by
  have := h.1
  exact Nat.card_pos.trans_le h.2

theorem pull (h : Tiny X m) (f : Y → X) (hi : Function.Injective f) : Tiny Y m := by
  have := h.1
  exact ⟨Finite.of_injective _ hi, (Nat.card_le_card_of_injective f hi).trans h.2⟩

theorem fn [Finite ι] (h : Tiny X m) : Tiny (ι → X) (m ^ Nat.card ι) := by
  have := h.1
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_fun]
  exact Nat.pow_le_pow_left h.2 _

theorem prod (hx : Tiny X m) (hy : Tiny Y n) : Tiny (X × Y) (m * n) := by
  have := hx.1
  have := hy.1
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_prod]
  exact Nat.mul_le_mul hx.2 hy.2

variable {p : Nat.Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
variable {M N K : Submodule ℤ_[p] H}

theorem of_le (h : Tiny N m) (hs : M ≤ N) : Tiny M m :=
  h.pull (fun x => ⟨x.val, hs x.property⟩) (fun _ _ e => Subtype.ext (congrArg (fun z : N => z.val) e))

theorem zero (h : ∀ x ∈ M, x = 0) : Tiny M 1 := by
  have : Subsingleton M := ⟨fun x y => Subtype.ext ((h _ x.property).trans (h _ y.property).symm)⟩
  exact ⟨inferInstance, by simp⟩

theorem partition (hx : Tiny X m) (hk : Tiny K n) (f : M → X)
    (h : ∀ x y, f x = f y → x.val - y.val ∈ K) :
    Tiny M (m * n) := by
  refine (hx.prod hk).pull (fun x => (f x, ⟨_, h x _ Function.apply_invFun_apply.symm⟩)) ?_
  intro x y e
  rw [Prod.mk.injEq] at e
  have hc := congrArg Subtype.val e.2
  change x.val - (Function.invFun f (f x)).val = y.val - (Function.invFun f (f y)).val at hc
  rw [e.1, sub_left_inj] at hc
  exact Subtype.ext hc

theorem step (hn : Tiny N m) (hk : Tiny K n) (f : End ℤ_[p] H)
    (moves : ∀ x ∈ M, f x ∈ N) (detect : ∀ x ∈ M, f x = 0 → x ∈ K) :
    Tiny M (m * n) :=
  hn.partition hk (fun x => ⟨_, moves _ x.property⟩) (fun x y e =>
    detect _ (M.sub_mem x.property y.property) (by
      rw [map_sub, sub_eq_zero]; exact congrArg (fun z : N => z.val) e))

theorem finite_depth {D : ι → End ℤ_[p] H} [Finite ι] (hM : Holds D M)
    (fin : Finite (M ⊓ chill D 1 : Submodule ℤ_[p] H)) (d : ℕ) :
    Finite (M ⊓ chill D d : Submodule ℤ_[p] H) := by
  induction d with
  | zero => exact (zero (M := M ⊓ chill D 0) (fun _ hx => cool_zero_iff.mp hx.2)).1
  | succ d ih =>
    refine ((of_fin ih).fn.partition (M := M ⊓ chill D (d+1)) (of_fin fin) (fun x i =>
      ⟨letter D i x.val, hM.hit _ x.property.1,
        (mem_chill.mp x.property.2).hit i⟩) ?_).1
    intro x y e
    refine ⟨M.sub_mem x.property.1 y.property.1, cool_one_iff.mpr fun i => ?_⟩
    have := congrArg Subtype.val (congrFun e i)
    rw [map_sub, sub_eq_zero]
    exact this

theorem slope {D : ι → End ℤ_[p] H} (hk : Tiny K n)
    (f : End ℤ_[p] H) (moves : ∀ x ∈ M, f x ∈ M)
    (detect : ∀ x ∈ M, f x = 0 → x ∈ K)
    (down : ∀ d x, Cool D (d+1) x → Cool D d (f x)) (d : ℕ) :
    Tiny (M ⊓ chill D d : Submodule ℤ_[p] H) (n^d) := by
  induction d with
  | zero => rw [pow_zero]; exact zero (fun _ hx => cool_zero_iff.mp hx.2)
  | succ d ih =>
    rw [pow_succ]
    exact ih.step hk f (fun _ hx => ⟨moves _ hx.1, down _ _ hx.2⟩)
      (fun _ hx => detect _ hx.1)

end Tiny

variable {p : Nat.Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H] {ι : Type}
variable {M : Submodule ℤ_[p] H} {J : ι → End ℤ_[p] H}

structure Feather (J : ι → End ℤ_[p] H) (M : Submodule ℤ_[p] H) : Prop where
  holds : Holds J M
  pair : ∀ i j, Commute (J i) (J j)
  fixed : ∀ i, ∀ x ∈ M, J i (J i x - x) = J i x - x

noncomputable def fixedPart (J : ι → End ℤ_[p] H) (M : Submodule ℤ_[p] H) : Submodule ℤ_[p] H :=
  M ⊓ ⨅ i, LinearMap.ker (J i - 1)

theorem mem_fixedPart {x : H} :
    x ∈ fixedPart J M ↔ x ∈ M ∧ ∀ i, J i x = x := by
  simp [fixedPart, sub_eq_zero]

namespace Feather

private theorem induction_aux (P : Submodule ℤ_[p] H → ℕ → Prop)
    (step : ∀ N K e, P K e → ∀ f : End ℤ_[p] H,
      (∀ x ∈ N, f x ∈ K) → (∀ x ∈ N, f x = 0 → x ∈ K) → P N (2 * e))
    (h : Feather J M) (l : List ι)
    (base : P (M ⊓ ⨅ i ∈ l, LinearMap.ker (J i - 1)) 1) :
    P M (2 ^ l.length) := by
  classical
  induction l generalizing M with
  | nil => simpa using base
  | cons i l ih =>
    let K := M ⊓ LinearMap.ker (J i - 1)
    have hk : Feather J K := by
      refine ⟨fun j x hx => ⟨h.holds j hx.1, ?_⟩, h.pair, fun j x hx => h.fixed j x hx.1⟩
      have he : (J i - 1) x = 0 := hx.2
      change (J i - 1) (J j x) = 0
      rw [← End.mul_apply, ← ((h.pair j i).sub_right
        (Commute.one_right _)).eq, End.mul_apply, he, map_zero]
    have hb : P K (2 ^ l.length) := by
      apply ih hk
      convert base using 1
      ext
      simp [K, and_assoc]
    rw [List.length_cons, pow_succ']
    refine step M K _ hb (J i - 1) (fun x hx => ⟨M.sub_mem (h.holds i hx) hx, ?_⟩)
      (fun _ hx h0 => ⟨hx, h0⟩)
    exact sub_eq_zero.mpr (h.fixed i x hx)

variable [Fintype ι]

theorem tiny {m} (h : Feather J M) (ht : Tiny (fixedPart J M) m) :
    Tiny M (m ^ (2 ^ Fintype.card ι : ℕ)) := by
  rw [← Finset.card_univ, ← Finset.length_toList]
  exact induction_aux (fun N e => Tiny N (m ^ e)) (fun _ _ e hyp f hf hg => by
    rw [two_mul, pow_add]
    exact hyp.step hyp f hf hg) h _
    (by simpa [fixedPart] using ht)

theorem killed (n : ℕ) (h : Feather J M)
    (ht : ∀ x ∈ fixedPart J M, p.val ^ n • x = 0) :
    ∀ x ∈ M, p.val ^ (n * 2 ^ Fintype.card ι) • x = 0 := by
  rw [← Finset.card_univ, ← Finset.length_toList]
  refine induction_aux (fun N e => ∀ x ∈ N, p.val ^ (n * e) • x = 0) ?_ h _
    (by simpa [fixedPart] using ht)
  intro N K e hyp f hf hg x hx
  rw [two_mul, mul_add, pow_add, mul_smul]
  exact hyp _ (hg _ (N.nsmul_mem hx _) (by rw [map_nsmul]; exact hyp _ (hf x hx)))

end Feather
end OAI.NumberTheory.RankCircuits.XL.Patch
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Patch.Uniform -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Patch

open Nat (Primes)
open Module (End)
open Gal North Iw Auto

noncomputable section
variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
variable {a : Anchor p}
variable {wheel : Kq p →* End ℤ_[p] H} {tr : GQ → End ℤ_[p] H}
variable {M : Submodule ℤ_[p] H}

variable {x : H} {v : GQ → ℤ_[p]} {b : End ℤ_[p] H}

variable (tr v) in
def eig : Submodule ℤ_[p] H where
        carrier := {x | Eigen tr v x}
        zero_mem' g := by simp
  /- -/ add_mem' hx hy g := by rw [map_add, hx g, hy g, smul_add]
        smul_mem' c _ hx g := by rw [map_smul, hx g, smul_comm]

theorem mem_eig : x ∈ eig tr v ↔ Eigen tr v x := Iff.rfl

theorem Eigen.map {f : End ℤ_[p] H} (h : Eigen tr v x)
    (hc : ∀ g, Commute f (tr g)) : Eigen tr v (f x) := by
  intro g; rw [← End.mul_apply, ← (hc _).eq, End.mul_apply, h g, map_smul]

variable (a tr) in
def gray : Submodule ℤ_[p] H :=
  eig tr (resTr a) ⊓ LinearMap.ker (p.val : End ℤ_[p] H)

theorem mem_gray : x ∈ gray a tr ↔ Eigen tr (resTr a) x ∧ p.val • x = 0 := by
  simp [gray, mem_eig, End.natCast_apply]

theorem map_gray (hx : x ∈ gray a tr) {f : End ℤ_[p] H}
    (hc : ∀ g, Commute f (tr g)) : f x ∈ gray a tr := by
  obtain ⟨e, h⟩ := mem_gray.mp hx
  rw [mem_gray, ← map_nsmul, h, map_zero]
  exact ⟨e.map hc, rfl⟩

theorem smul_eq_res (hx : p.val • x = 0) {z w : ℤ_[p]}
    (e : PadicInt.toZMod z = PadicInt.toZMod w) : z • x = w • x := by
  have : (p.val : ℤ_[p]) ∣ z - w := by
    rw [← PadicInt.norm_lt_one_iff_dvd, ← padic_zero_iff, map_sub, e, sub_self]
  obtain ⟨c, hc⟩ := this
  rw [← sub_eq_zero, ← sub_smul, hc, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul, hx, smul_zero]

theorem Eigen.gray (h : Eigen tr v x) (hx : p.val • x = 0)
    (hv : ∀ g, PadicInt.toZMod (v g) = a.bar.tr g) : x ∈ gray a tr :=
  mem_gray.mpr ⟨fun g => (h g).trans (smul_eq_res hx ((hv g).trans (resTr_val a g).symm)), hx⟩

variable (a wheel tr M b) in

structure Primer (c F G : ℕ) : Prop where
  wheel_tr (k g) : Commute (wheel k) (tr g)
  holds_wheel : Holds (⇑wheel) M
  roll : Roller (kPieces wheel) (M ⊓ gray a tr) b c
  head : Tiny (M ⊓ chill (kPieces wheel) 1 : Submodule ℤ_[p] H) F
  core : Tiny (M ⊓ (gray a tr ⊓ b.ker) : Submodule ℤ_[p] H) G

variable {S R U : Finset Primes} {V : Finset Primes → Submodule ℤ_[p] H}

theorem Spring.primer [Gear] (s : Spring a S R wheel tr V) (h : U ⊆ R) :
    ∃ b c F G, Primer a wheel tr (V U) b c F G := by
  have m := s.base h
  have hD : Holds (⇑wheel) (V U ⊓ gray a tr) :=
    fun k _ hx => ⟨m.holds_wheel k hx.1, map_gray hx.2 (s.wheel_tr _)⟩
  obtain ⟨b, c, hb⟩ := Gear.roll a.three_le s.spin (holds_pieces hD)
    (fun _ hx => (mem_gray.mp hx.2).2) (by
      obtain ⟨C, hC⟩ := m.gk
      refine ⟨C, fun n t ht => hC n t (fun x hx => ?_)⟩
      obtain ⟨⟨h1, h2⟩, h3⟩ := ht x hx
      obtain ⟨e, hp⟩ := mem_gray.mp h2
      exact ⟨h1, hp, e, h3⟩)
  refine ⟨b, c, _, _, s.wheel_tr, m.holds_wheel, hb, Tiny.of_fin ?_, Tiny.of_fin ?_⟩
  · change (((V U ⊓ chill _ _ : Submodule ℤ_[p] H) : Set H)).Finite
    exact m.finite.subset (fun _ hx => ⟨hx.1, (s.spin.one a.three_le).mp hx.2⟩)
  · change (((V U ⊓ _ : Submodule ℤ_[p] H) : Set H)).Finite
    exact hb.finite.subset (fun _ hx => ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩)

variable {c F G : ℕ} {Q : Finset Primes} {J : Q → End ℤ_[p] H}
variable {W : Submodule ℤ_[p] H}
namespace Control
variable (ctl : Control wheel tr J M W)
include ctl

theorem tiny {N N' : Submodule ℤ_[p] H} {m}
    (sub : N' ≤ W) (fix : ∀ x ∈ N', ∀ i, J i x = x)
    (tn : Tiny N m)
    (map : ∀ f, (∀ g, Commute f (wheel g)) → (∀ g, Commute f (tr g)) →
      ∀ x ∈ N', f x ∈ M → f x ∈ N) :
    Tiny N' (m ^ (2 ^ Q.card : ℕ)) := by
  obtain ⟨s, num, cmm, iso⟩ := ctl.descend
  have maps (x : N') (f : s) : f.val x.val ∈ N :=
    map _ (cmm _ f.property).1 (cmm _ f.property).2 _ x.property
      ((iso _ (sub x.property) (fix _ x.property)).1 _ f.property)
  have ts : Tiny (s → N) (m ^ (2 ^ Q.card : ℕ)) :=
    tn.fn.mono (Nat.pow_le_pow_right tn.pos (by simpa using num))
  refine ts.pull (fun x f => ⟨_, maps x f⟩) ?_
  intro x y e
  have h := (x-y).property
  apply Subtype.ext
  exact sub_eq_zero.mp ((iso _ (sub h) (fix _ h)).2 (fun f hf => by
    have := congrArg Subtype.val (congrFun e ⟨f, hf⟩)
    rw [Submodule.coe_sub, map_sub, sub_eq_zero]
    exact this))

def headBill (F h : ℕ) : ℕ := F ^ (2 ^ h : ℕ)
def coreBill (G h : ℕ) : ℕ := (G ^ (2 ^ h : ℕ)) ^ (2 ^ h : ℕ)

theorem head (pr : Primer a wheel tr M b c F G) :
    Tiny (W ⊓ chill (gust wheel J) 1 : Submodule ℤ_[p] H) (headBill F Q.card) := by
  refine ctl.tiny inf_le_left (fun _ hx => (gust_one.mp hx.2).2) pr.head ?_
  intro f fw _ x hx fm
  exact ⟨fm, (mem_chill.mp hx.2).shed.map (commute_pieces fw)⟩

theorem feather {N : Submodule ℤ_[p] H}
    (dia : Diamonds wheel J) (sub : N ≤ W) (hJ : Holds J N)
    (trace : ∀ x ∈ N, ∀ i : Q, ∀ g ∈ inertia i.val, tr (loc i.val g) x = x + x) :
    Feather J N := by
  refine ⟨hJ, dia.pair, fun i x hx => ?_⟩
  obtain ⟨g, hg, hh⟩ := ctl.inertia_tr i
  have hi := hh x (sub hx)
  rw [trace x hx i g hg, map_add] at hi
  rw [map_sub, sub_eq_sub_iff_add_eq_add]
  exact hi

omit ctl in
theorem carry (pr : Primer a wheel tr M b c F G) {f : End ℤ_[p] H}
    (fw : ∀ k, Commute f (wheel k)) (hx : b x = 0) : b (f x) = 0 := by
  rw [← End.mul_apply, ← (pr.roll.rolls.commutes (commute_pieces fw)).eq,
    End.mul_apply, hx, map_zero]

theorem core (pr : Primer a wheel tr M b c F G)
    (dia : Diamonds wheel J) (dia_tr : ∀ i g, Commute (J i) (tr g))
    (hJ : Holds J W)
    (hur : ∀ q ∈ Q, a.bar.Ur q) :
    Tiny (W ⊓ (gray a tr ⊓ b.ker) : Submodule ℤ_[p] H) (coreBill G Q.card) := by
  have hF : Feather J (W ⊓ (gray a tr ⊓ b.ker)) := by
    refine ctl.feather dia inf_le_left (fun i _ hx => ⟨hJ i hx.1,
      map_gray hx.2.1 (dia_tr i), carry pr (dia.wheel i) hx.2.2⟩) ?_
    intro x hx q g hg
    obtain ⟨e, hp⟩ := mem_gray.mp hx.2.1
    rw [e, ← two_smul ℤ_[p]]
    refine smul_eq_res hp ?_
    rw [resTr_val, map_ofNat]
    change (a.bar.here q.val).tr g = 2
    rw [Resid.tr, hur _ q.property g hg]
    simp
  have tinyF := hF.tiny (m := G ^ (2 ^ Q.card : ℕ))
  rw [Fintype.card_coe] at tinyF
  apply tinyF
  refine ctl.tiny (fun _ hx => hx.1.1) (fun _ hx => (mem_fixedPart.mp hx).2)
    pr.core ?_
  exact fun _ fw ft _ hx fm => ⟨fm, map_gray hx.1.2.1 ft, carry pr fw hx.1.2.2⟩

theorem terminal (pr : Primer a wheel tr M b c F G)
    (dia : Diamonds wheel J) (dia_tr : ∀ i g, Commute (J i) (tr g))
    (hJ : Holds J W)
    {Y : Packet a} (solid : Y.Solid) (ur : ∀ q ∈ Q, Y.Ur q)
    (m : ℕ) (hx : x ∈ W) (hb : b x = 0) (e : Eigen tr (ownTr Y) x)
    (hne : p.val ^ (m * 2 ^ Q.card) • x ≠ 0) :
    ∃ y ∈ M, b y = 0 ∧ Eigen tr (ownTr Y) y ∧ p.val ^ m • y ≠ 0 := by
  by_contra! h
  have hF : Feather J (W ⊓ (eig tr (ownTr Y) ⊓ b.ker)) := by
    refine ctl.feather dia inf_le_left (fun i _ hx => ⟨hJ i hx.1,
      (mem_eig.mp hx.2.1).map (dia_tr i), carry pr (dia.wheel i) hx.2.2⟩) ?_
    intro z hz q g hg
    have two : ownTr Y (loc q.val g) = 2 := by
      apply ink_injective p
      rw [ownTr, (solid.tr _).eq, map_ofNat]
      change (Y.here q.val).tr g = 2
      rw [Lifting.tr, ur _ q.property g hg]
      simp
    rw [mem_eig.mp hz.2.1, two, two_smul]
  apply hne
  rw [← Fintype.card_coe]
  refine hF.killed m ?_ x ⟨hx, e, hb⟩
  intro z hz
  obtain ⟨⟨hz, he, hb⟩, hf⟩ := mem_fixedPart.mp hz
  obtain ⟨s, _, cmm, iso⟩ := ctl.descend
  refine (iso _ (W.nsmul_mem hz _) (fun _ => by rw [map_nsmul, hf])).2 ?_
  intro f hfs
  obtain ⟨fw, ft⟩ := cmm _ hfs
  rw [map_nsmul]
  exact h _ ((iso _ hz hf).1 _ hfs) (carry pr fw hb) ((mem_eig.mp he).map ft)

end Control

theorem Primer.sun (pr : Primer a wheel tr M b c F G) (spin : Spin wheel)
    {Y : Packet a} (solid : Y.Solid)
    (many : ∀ m : ℕ, ∃ y ∈ M, b y = 0 ∧ Eigen tr (ownTr Y) y ∧ p.val ^ m • y ≠ 0) :
    Sun wheel tr M Y := by
  refine ⟨c, fun m => ?_⟩
  let N := M ⊓ eig tr (ownTr Y)
  have holds : Holds (⇑wheel) N :=
    fun k _ hx => ⟨pr.holds_wheel k hx.1, (mem_eig.mp hx.2).map (pr.wheel_tr k)⟩
  obtain ⟨y, hy, hb, he, hm⟩ := many m
  obtain ⟨n, hn⟩ := spin.torsion y
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow p.property).mp (addOrderOf_dvd_of_nsmul_eq_zero hn)
  have mk : m < k := by
    by_contra! h
    rw [Ne, ← addOrderOf_dvd_iff_nsmul_eq_zero, hk] at hm
    exact hm (pow_dvd_pow _ h)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le mk.le
  rw [pow_add] at hk
  let z := p.val ^ d • y
  have hz : z ∈ N := N.nsmul_mem ⟨hy, he⟩ _
  have ho : addOrderOf z = p.val ^ m := by
    have pos : 0 < p.val ^ d := pow_pos p.property.pos d
    have dv : p.val ^ d ∣ addOrderOf y := hk.symm ▸ dvd_mul_left _ _
    rw [addOrderOf_nsmul_of_dvd pos.ne' dv, hk, Nat.mul_div_cancel _ pos]
  refine ⟨z, hz.1, ho, pr.roll.slope N (holds_pieces holds) ?_ m z hz
      (addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho)) ?_, hz.2⟩
  · exact fun x hx hp => ⟨hx.1, (mem_eig.mp hx.2).gray hp (ownTr_val solid)⟩
  · simp [z, hb]

end
end OAI.NumberTheory.RankCircuits.XL.Patch
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Patch.Garden -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Patch

open Nat (Primes)
open Module (End)
open Gal North Iw Auto

noncomputable section
variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
variable {a : Anchor p}
variable {wheel : Kq p →* End ℤ_[p] H} {tr : GQ → End ℤ_[p] H}
variable {M : Submodule ℤ_[p] H}

variable {S R U : Finset Primes} {thin : Option Primes}
variable {V : Finset Primes → Submodule ℤ_[p] H}
variable {loss : Primes → ℕ → ℕ} {n h : ℕ} {Q : Finset Primes}



structure Garden (tr : GQ → End ℤ_[p] H) (s : Finset (Packet a)) (X : Submodule ℤ_[p] H)
    (B L r t : ℕ) : Prop where
  fin : Finite X
  held : Holds tr X
  support : ∀ x ∈ X, Supported tr s x
  tiny : Tiny (X ⊓ gray a tr : Submodule ℤ_[p] H) B
  big : p.val ^ (L * (t+1)^r) < Nat.card X
  nil : ∀ l : List (Script p), t ≤ l.length →
    (∀ f ∈ l, muted a f) → ∀ x ∈ X, play tr l.prod x = 0

namespace Season
variable (π : Season a S R wheel tr V loss n Q)

abbrev ops := gust wheel π.J

def level (U : Finset Primes) : Option Primes → Submodule ℤ_[p] H
  | none => π.W U
  | some q => π.T q U

theorem facts (hu : U ⊆ R) (ht : ∀ q, thin = some q → q ∈ U) :
    Layer a S R wheel tr n π.J U thin (π.level U thin) ∧ π.level U thin ≤ π.W U := by
  cases thin with
  | none => exact ⟨π.main hu, le_rfl⟩
  | some q => exact ⟨π.thin hu (ht q rfl), π.sub hu (ht q rfl)⟩



def On (U : Finset Primes) (thin : Option Primes) (δ : Packet a → QL p) (d : ℕ) : Prop :=
  ∀ s : Finset (Packet a),
    ∃ f, (∀ Z ∈ s, page Z f = δ Z) ∧
      ∃ x ∈ π.level U thin, Cool π.ops d x ∧ play tr f x ≠ 0

private theorem depth_choice (h d C L : ℕ) :
    ∃ T k, T = d + (h+4) * k ∧
      (L * (C*T + 1)^(h+2)) * T < k^(h+4) := by
  let a := d+(h+4)
  let b := C*a+1
  let k := L * b^(h+2) * a + 1
  have hk : 1 ≤ k := Nat.succ_pos _
  let T := d + (h+4) * k
  have ha : T ≤ a * k := by
    dsimp only [a]; rw [add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hk) _
  have hb : C*T + 1 ≤ b*k := by
    dsimp only [b]
    rw [add_mul, mul_assoc, one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ha) hk
  refine ⟨T, k, rfl, lt_of_le_of_lt
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)) ha) ?_⟩
  calc
    _ = (L * b^(h+2) * a) * k^(h+3) := by rw [mul_pow, pow_succ k (h+2)]; ac_rfl
    _ < k * k^(h+3) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos hk _)
    _ = _ := (pow_succ' ..).symm


theorem harvest [Gear] (sp : Spring a S R wheel tr V)
    (hu : U ⊆ R) (ht : ∀ q, thin = some q → q ∈ U)
    {b : End ℤ_[p] H} {c F G : ℕ} (pr : Primer a wheel tr (V U) b c F G)
    (h d L : ℕ) :
    ∃ T, ∀ ⦃n Q⦄ (π : Season a S R wheel tr V loss n Q)
      (δ : Packet a → QL p),
      T ≤ n → Q.card = h → (∀ q ∈ Q, a.bar.Ur q) → π.On U thin δ d →
      ∃ t s X,
        Garden tr s X (Control.coreBill G h) L (h + 2) t ∧
        (∀ Z ∈ s, Allowed S R Q U thin Z ∧ δ Z ≠ 0) ∧
        X ≤ (π.level U thin ⊓ chill π.ops T) ⊓ b.ker := by
  classical
  let C := Control.headBill F h
  obtain ⟨T, k, hT, hk⟩ := depth_choice h d C L
  refine ⟨T, ?_⟩
  intro n Q π δ hn size ur on
  let M := π.level U thin
  obtain ⟨lay, sub⟩ := π.facts hu ht
  have head : Tiny (M ⊓ chill π.ops 1 : Submodule ℤ_[p] H) C := by
    dsimp only [C]
    rw [← size]
    exact ((π.control hu).head pr).of_le (inf_le_inf_right _ sub)
  have hD : Holds π.ops M := holds_gust lay.holds_wheel lay.holds_diam
  let Mt := M ⊓ chill π.ops T
  have fin : Finite Mt := Tiny.finite_depth hD head.1 T
  
  let := Fintype.ofFinite Mt
  choose samples ok supports using fun x : Mt => lay.spectral x.val x.property.1
  let s := Finset.univ.biUnion samples
  have sup (x) (hx : x ∈ Mt) : Supported tr s x :=
    (supports ⟨x, hx⟩).mono (fun _ h => Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, h⟩)
  obtain ⟨f, hf, x, hx, cd, hne⟩ := on s
  have comm (g i) : Commute (tr g) (π.ops i) :=
    commute_gust (fun k => (sp.wheel_tr k g).symm) (fun j => (π.comm_tr j g).symm) i
  have cf (i) : Commute (play tr f) (π.ops i) :=
    (comm_play (fun g => (comm g i).symm) f).symm
  have amp := Gear.amplify a.three_le sp.spin π.diamonds hD lay.sail cf hx cd hne k
  rw [Fintype.card_coe, size, ← hT] at amp
  let Y := Mt.map (play tr f)
  have mth : Holds tr Mt :=
    fun g _ hx => ⟨lay.holds_tr g hx.1, (mem_chill.mp hx.2).map (comm g)⟩
  have ys : Y ≤ Mt := Submodule.map_le_iff_le_comap.mpr (holds_play mth f)
  let X := Y ⊓ b.ker
  have xs : X ≤ Mt := inf_le_left.trans ys
  have fx : Finite X := ((Tiny.of_fin fin).of_le xs).1
  have roll : Rolls π.ops b := pr.roll.rolls.gusts
  
  have big : p.val ^ (L * (C*T+1)^(h+2)) < Nat.card X := by
    have by_ (y) (hy : y ∈ Y) : b y ∈ Y := by
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨_, roll.holds (hD.inf holds_chill) hz, DFunLike.congr_fun (roll.commutes cf).eq z⟩
    have sizeY := (Tiny.of_fin fx).slope b by_ (fun _ hy hb => ⟨hy, hb⟩)
      (fun _ _ hc => roll.down hc) T
    obtain ⟨ss, hss, mem⟩ := amp hn
    have hss' : (ss : Set H) ⊆ (Y ⊓ chill π.ops T : Submodule ℤ_[p] H) := by
      intro y hy
      obtain ⟨z, hz, hc, rfl⟩ := mem y hy
      exact ⟨⟨z, ⟨hz, hc⟩, rfl⟩, hc.map cf⟩
    have sb : Tiny ss (Nat.card X ^ T) := sizeY.pull (Set.inclusion hss') (Set.inclusion_injective _)
    have sble := sb.2
    rw [Nat.card_eq_finsetCard] at sble
    by_contra! hbad
    have := hss.trans (sble.trans (Nat.pow_le_pow_left hbad T))
    rw [← pow_mul] at this
    exact (pow_lt_pow_right₀ p.property.one_lt hk).not_ge this
  refine ⟨C*T, s.filter (fun Z => δ Z ≠ 0), X, ⟨fx, ?_, ?_, ?_, big, ?_⟩, ?_,
    fun _ hz => ⟨xs hz, hz.2⟩⟩
  · intro g z hz
    refine ⟨?_, Control.carry pr (fun k => (sp.wheel_tr k g).symm) hz.2⟩
    obtain ⟨w, hw, rfl⟩ := hz.1
    exact ⟨_, mth g hw, DFunLike.congr_fun (comm_play (sp.pair g) f).eq.symm w⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := hz.1
    exact (sup w hw).mask f fun Z hZ hv => Finset.mem_filter.mpr ⟨hZ, hf Z hZ ▸ hv⟩
  · rw [← size]
    exact ((π.control hu).core pr π.diamonds π.comm_tr
      (π.main hu).holds_diam ur).of_le (fun _ hz => ⟨sub (xs hz.1).1, hz.2, hz.1.2⟩)
  · intro l len hm z hz
    refine play_kill head.1 head.2 hD lay.holds_tr (fun i g => (comm g i).symm)
      ?_ T (xs hz).1 (xs hz).2 l len hm
    intro w hw
    obtain ⟨s, _, h⟩ := lay.spectral w hw
    exact ⟨s, h⟩
  · intro Z hz
    obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hz
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hs
    exact ⟨ok x Z hx, hd⟩

end Season
end
end OAI.NumberTheory.RankCircuits.XL.Patch
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Patch.Exhibit -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Patch

open Nat (Primes)
open Module (End)
open Gal North Iw Auto

noncomputable section
variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
variable {a : Anchor p}
variable {tr : GQ → End ℤ_[p] H}
variable (s : Finset (Packet a))


def pages : Script p →ₐ[ℤ_[p]] (s → QL p) :=
  AlgHom.pi (fun Z => page Z.val)

def Pages := (pages s).range

def atom (g : GQ) : Script p := FreeAlgebra.ι _ g

theorem pages_apply (f) (Z) : pages s f Z = page Z.val f := rfl

theorem pages_atom (g : GQ) :
    pages s (atom g) = fun Z => Z.val.tr g :=
  funext fun Z => FreeAlgebra.lift_ι_apply (R := ℤ_[p]) Z.val.tr g

theorem play_atom (g : GQ) : play tr (atom g) = tr g :=
  FreeAlgebra.lift_ι_apply ..

theorem Pages_le {D : Subalgebra ℤ_[p] (s → QL p)} :
    Pages s ≤ D ↔ ∀ g, (fun Z : s => Z.val.tr g) ∈ D := by
  refine ⟨fun h g => h ⟨_, pages_atom s g⟩, ?_⟩
  rintro h _ ⟨f, rfl⟩
  change pages s f ∈ D
  induction f using FreeAlgebra.induction with
  | grade0 => rw [AlgHom.commutes]; exact D.algebraMap_mem _
  | grade1 g => exact (pages_atom s g).symm ▸ h g
  | add _ _ a b => rw [map_add]; exact D.add_mem a b
  | mul _ _ a b => rw [map_mul]; exact D.mul_mem a b

variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
variable {X : Submodule ℤ_[p] H} {B L r t : ℕ}

namespace Garden
variable {s} (g : Garden tr s X B L r t)
include g

theorem mono {s'} (h : s ⊆ s') : Garden tr s' X B L r t :=
  {g with support := fun _ hx => (g.support _ hx).mono h}

theorem nonempty : s.Nonempty := by
  have := g.fin
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp
    (lt_of_le_of_lt (Nat.one_le_pow _ _ p.property.pos) g.big)
  by_contra! h
  subst s
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  exact hx (Subtype.ext (g.support _ x.property).eq_zero)


private theorem representation (π : A →ₐ[ℤ_[p]] (s → QL p))
    (hπ : π.range ≤ Pages s) :
    ∃ act : A →ₐ[ℤ_[p]] End ℤ_[p] X,
      ∀ (a : A) (f : Script p), pages s f = π a →
        ∀ x : X, (act a x).val = play tr f x.val := by
  choose rep hr using show ∀ a, ∃ f, pages s f = π a from fun a => hπ ⟨a, rfl⟩
  let op (a : A) : End ℤ_[p] X :=
    (play tr (rep a)).restrict (fun _ hx => holds_play g.held _ hx)
  have run (a f) (e : pages s f = π a) (x) :
      (op a x).val = play tr f x.val :=
    (g.support _ x.property).rel (fun Z hZ => congrFun ((hr a).trans e.symm) ⟨Z, hZ⟩)
  refine ⟨{ toFun := op
            map_one' := ?_
            map_mul' := ?_
            map_zero' := ?_
            map_add' := ?_
            commutes' := ?_ }, run⟩
  · refine DFunLike.ext _ _ fun x => Subtype.ext ?_
    rw [run 1 1 (by simp), map_one]; rfl
  · intro a b
    refine DFunLike.ext _ _ fun x => Subtype.ext ?_
    rw [run _ (rep a * rep b) (by rw [map_mul, hr, hr, map_mul]), map_mul]; rfl
  · refine DFunLike.ext _ _ fun x => Subtype.ext ?_
    rw [run 0 0 (by simp), map_zero]; rfl
  · intro a b
    refine DFunLike.ext _ _ fun x => Subtype.ext ?_
    rw [run _ (rep a + rep b) (by rw [map_add, hr, hr, map_add]), map_add]; rfl
  · intro z
    refine DFunLike.ext _ _ fun x => Subtype.ext ?_
    rw [run _ (algebraMap _ _ z) (by simp), AlgHom.commutes,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply]; rfl

end Garden

open Wash




theorem Garden.specialize {s : Finset (Packet a)}
    (π : A →ₐ[ℤ_[p]] (s → QL p)) (ev : A →ₐ[ℤ_[p]] ℤ_[p])
    (hπ : π.range = Pages s)
    (red : ∀ a Z, Reduces (π a Z) (PadicInt.toZMod (ev a)))
    {α β : Type} [Finite α] [Finite β] (w : Tone α β) (c : α → A)
    (gen : Algebra.adjoin ℤ_[p] (Set.range c) = ⊤)
    (small : ∀ i, ‖ev (c i)‖ < 1)
    (ties : Ties p w c)
    {N : ℕ} (g : Garden tr s X B (w.cost B N) (Nat.card β) t) :
    ∃ x ∈ X, p.val ^ N • x ≠ 0 ∧
      ∀ a f, pages s f = π a → play tr f x = ev a • x := by
  have := g.fin
  obtain ⟨act, run⟩ := g.representation π hπ.le
  obtain ⟨Z, hZ⟩ := g.nonempty
  have compat (r f) (h : pages s f = π r) :
      PadicInt.toZMod (ev r) = PadicInt.toZMod (score (resTr a) f) :=
    (red r ⟨Z, hZ⟩).unique (by rw [← h]; exact page_reduces _ _)
  have dry : Dry ev act w c t := by
    refine ⟨gen, small, ties, ?_⟩
    choose rep hr using show ∀ a, ∃ f, pages s f = π a from fun a => hπ.le ⟨a, rfl⟩
    intro l len hl
    refine DFunLike.ext _ _ fun x => Subtype.ext ?_
    rw [run _ (l.map rep).prod (by simp [map_list_prod, List.map_map, Function.comp_def, hr])]
    refine g.nil _ (by simpa) ?_ _ x.property
    intro f hf
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
    rw [muted, ← padic_zero_iff, ← compat _ _ (hr a), padic_zero_iff]; exact hl _ ha
  have smallc : Tiny (crown ev act) B := by
    refine g.tiny.pull (fun x => ⟨x.val.val, x.val.property, ?_⟩)
      (fun _ _ h => by have := congrArg Subtype.val h; exact Subtype.ext (Subtype.ext this))
    have hx : p.val • x.val.val = 0 := congrArg Subtype.val x.property.1
    refine mem_gray.mpr ⟨fun j => ?_, hx⟩
    obtain ⟨r, hr⟩ := hπ.ge (show pages s (atom j) ∈ Pages s from ⟨_, rfl⟩)
    rw [← play_atom (tr := tr), ← run r _ hr.symm, x.property.2]
    exact smul_eq_res hx (by rw [compat _ _ hr.symm, atom, score, FreeAlgebra.lift_ι_apply])
  obtain ⟨x, hx, h⟩ := dry.eigen B N smallc.2 g.big
  exact ⟨x.val, x.property, fun e => hx (Subtype.ext e), fun a f hf => by rw [← run _ _ hf, h]; rfl⟩

end
end OAI.NumberTheory.RankCircuits.XL.Patch
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Patch.Site -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Patch

open Nat (Primes)
open Module (End)
open Gal North Iw Auto

noncomputable section
variable {p : Primes} {a : Anchor p} {S : Finset Primes}




structure Site (a : Anchor p) (S : Finset Primes) where
  here (q : S) : Lifting (a.bar.here q.val)
  extra : GQ → QL p
  red (g) : Reduces (extra g) (a.bar.tr g)

namespace Site

structure Solid (y : Site a S) : Prop where
  here (q) : (y.here q).Solid
  extra (g) : IsInk (y.extra g)

def localize (z : ∀ q : S, Lifting (a.bar.here q.val)) : Site a S where
  here := z
  extra g := ink p (resTr a g)
  red _ := ink_reduces_iff.mpr (resTr_val _ _)

theorem localize_solid {z : ∀ q : S, Lifting (a.bar.here q.val)}
    (h : ∀ q, (z q).Solid) : (localize z).Solid :=
  ⟨h, fun _ => isInk_ink _⟩
end Site

def actual (S : Finset Primes) (Z : Packet a) : Site a S where
  here q := Z.here q.val
  extra := Z.tr
  red := Z.reduces_tr

theorem actual_solid {Z : Packet a} (h : Z.Solid) : (actual S Z).Solid :=
  ⟨fun q => h.here q.val, h.tr⟩

abbrev Gauges (a : Anchor p) (S : Finset Primes) := ∀ q : S, Gauge (a.bar.here q.val)
variable {b : Gauges a S}


structure Cot {q : Primes} {r : LRes p q} (gauge : Gauge r) where
  chamber : Set (Lifting r)
  chartable : Nonempty (Chart gauge chamber)
  mark : Lifting r → QL p
  gen : gauge.Generates mark

abbrev Bed (b : Gauges a S) := ∀ q, Cot (b q)

variable {ι : Type} (s : Finset (Packet a))

theorem pages_packets [Loom] : EntriesIn (Pages s) (fun Z => Z.val.toLifting) :=
  Loom.trace_gen _ ((Pages_le s).mp le_rfl)

theorem pages_here [Loom] (q : Primes) :
    EntriesIn (Pages s) (fun Z => Z.val.here q) :=
  fun g => pages_packets s (loc q g)

theorem pages_slice [Loom] (b : Gauges a S) (q : S) :
    EntriesIn (Pages s) (fun Z => (b q).slice (Z.val.here q.val)) :=
  (b q).entries_slice (pages_here s _)

namespace Bed
variable (d : Bed b)

def Fits (y : Site a S) : Prop := ∀ q, y.here q ∈ (d q).chamber

def mark (y : Site a S) : QL p := ∏ q, (d q).mark (y.here q)

def marker (Z : Packet a) : QL p := mark d (actual S Z)

theorem mark_ne {y : Site a S} :
    mark d y ≠ 0 ↔ ∀ q, (d q).mark (y.here q) ≠ 0 := by
  simp [mark, Finset.prod_ne_zero_iff]

theorem ink {y : Site a S} (h : y.Solid) : IsInk (d.mark y) :=
  (⊥ : Subalgebra ℤ_[p] (QL p)).prod_mem (fun q _ => (d q).gen.ink (h.here q))

theorem gen [Finite ι] {D : Subalgebra ℤ_[p] (ι → QL p)} {z : ι → Site a S}
    (h : ∀ q, EntriesIn D (fun i => (b q).slice ((z i).here q))) :
    d.mark ∘ z ∈ D := by
  have hm := D.prod_mem (t := Finset.univ) (fun q _ => (d q).gen (h q))
  convert hm using 1
  funext i
  rw [Finset.prod_apply]; rfl


theorem script [Loom] :
    ∃ f, ∀ Z ∈ s, page Z f = d.marker Z := by
  obtain ⟨f, hf⟩ := d.gen (z := fun Z : s => actual S Z.val) (pages_slice s b)
  exact ⟨f, fun Z hZ => congrFun hf ⟨Z, hZ⟩⟩

end Bed
end
end OAI.NumberTheory.RankCircuits.XL.Patch
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Patch.Plot -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Patch

open Nat (Primes)
open Module (End)
open Gal North Iw Auto

noncomputable section
variable {p : Primes} {a : Anchor p} {S : Finset Primes}

structure Plot (b : Gauges a S) (e : ℕ) where
  s : Finset (Packet a)
  y : Site a S
  solid : y.Solid
  gs : Fin e → GQ

namespace Plot
variable {b : Gauges a S} {e : ℕ} (P : Plot b e)

open Classical in
def sites := insert P.y (P.s.image (actual S))

open Classical in
def root : P.sites := ⟨P.y, Finset.mem_insert_self ..⟩

open Classical in
def packet (Z : P.s) : P.sites :=
  ⟨actual S Z.val, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ Z.property)⟩

theorem all {c : Site a S → Prop} (hy : c P.y) (hz : ∀ Z ∈ P.s, c (actual S Z)) :
    ∀ i : P.sites, c i.val := by
  classical
  rintro ⟨z, h⟩
  rcases Finset.mem_insert.mp h with rfl | h
  · exact hy
  · obtain ⟨Z, hZ, rfl⟩ := Finset.mem_image.mp h
    exact hz Z hZ

def here (q : S) (i : P.sites) := i.val.here q

def slice (q : S) := (b q).slice ∘ P.here q

def extra (j : Fin e) (i : P.sites) := i.val.extra (P.gs j)


def ring : Subalgebra ℤ_[p] (P.sites → QL p) :=
  Algebra.adjoin ℤ_[p] ({x | ∃ q g a b, x = fun i => (P.slice q i).rho g a b} ∪ Set.range P.extra)

theorem slice_mem (q) : EntriesIn P.ring (P.slice q) :=
  fun g a b => Algebra.subset_adjoin (.inl ⟨q, g, a, b, rfl⟩)

theorem extra_mem (j) : P.extra j ∈ P.ring :=
  Algebra.subset_adjoin (.inr ⟨j, rfl⟩)

theorem ring_le {D : Subalgebra ℤ_[p] (P.sites → QL p)}
    (he : ∀ q, EntriesIn D (P.slice q)) (hx : ∀ j, P.extra j ∈ D) : P.ring ≤ D := by
  refine Algebra.adjoin_le ?_
  rintro _ (⟨q, g, a, b, rfl⟩|⟨j, rfl⟩)
  · exact he q g a b
  · exact hx j


theorem control {x} (hx : x ∈ P.ring) :
    IsInk (x P.root) ∧ ∃ r, ∀ i, Reduces (x i) r := by
  induction hx using Algebra.adjoin_induction with
  | mem x hm =>
    rcases hm with ⟨q, g, a', b', rfl⟩ | ⟨j, rfl⟩
    · exact ⟨(b q).slice_solid (P.solid.here q) g a' b',
        _, fun i => (P.slice q i).reduction g a' b'⟩
    · exact ⟨P.solid.extra _, _, fun i => i.val.red _⟩
  | algebraMap => exact ⟨isInk_ink _, _, fun _ => ink_reduces _⟩
  | add _ _ _ _ h h' =>
    obtain ⟨h, _, r⟩ := h
    obtain ⟨h', _, r'⟩ := h'
    exact ⟨h.add h', _, fun i => (r i).add (r' i)⟩
  | mul _ _ _ _ h h' =>
    obtain ⟨h, _, r⟩ := h
    obtain ⟨h', _, r'⟩ := h'
    exact ⟨h.mul h', _, fun i => (r i).mul (r' i)⟩

def value (x : P.ring) : ℤ_[p] := unink (x.val P.root)

theorem ink_value (x : P.ring) : ink p (P.value x) = x.val P.root :=
  (P.control x.property).1.eq

def eval : P.ring →ₐ[ℤ_[p]] ℤ_[p] where
  toFun := P.value
  map_one' := ink_injective p (by rw [ink_value, map_one]; rfl)
  map_zero' := ink_injective p (by rw [ink_value, map_zero]; rfl)
  map_add' _ _ := ink_injective p (by rw [ink_value, map_add, ink_value, ink_value]; rfl)
  map_mul' _ _ := ink_injective p (by rw [ink_value, map_mul, ink_value, ink_value]; rfl)
  commutes' _ := ink_injective p (by rw [ink_value]; rfl)

theorem ink_eval (x : P.ring) : ink p (P.eval x) = x.val P.root :=
  P.ink_value x

theorem red (x : P.ring) (i) : Reduces (x.val i) (PadicInt.toZMod (P.eval x)) := by
  obtain ⟨_, r, h⟩ := P.control x.property
  have : PadicInt.toZMod (P.eval x) = r := ink_reduces_iff.mp (by rw [ink_eval]; exact h _)
  rw [this]; exact h i

def view : (P.sites → QL p) →ₐ[ℤ_[p]] (P.s → QL p) :=
  AlgHom.pi fun Z => Pi.evalAlgHom _ _ (P.packet Z)

def proj := P.view.comp P.ring.val

theorem proj_apply (x : P.ring) (Z) : P.proj x Z = x.val (P.packet Z) := rfl

def Exact : Prop := P.proj.range = Pages P.s


theorem exact_of_power [Loom] {Q} (hp : Anchor.Power b Q P.gs)
    (hu : ∀ Z ∈ P.s, ∀ q ∉ S ∪ Q, Z.Ur q) : P.Exact := by
  apply le_antisymm
  · have h : P.ring ≤ (Pages P.s).comap P.view :=
      P.ring_le (fun q g a b' => pages_slice P.s b q g a b')
        (fun j => (Pages_le _).mp le_rfl (P.gs j))
    rintro _ ⟨x, rfl⟩
    exact h x.property
  · refine (Pages_le _).mpr (hp Subtype.val (fun Z => hu _ Z.property) _ ?_ ?_)
    · exact fun q g a b => ⟨⟨_, P.slice_mem q g a b⟩, rfl⟩
    · exact fun j => ⟨⟨_, P.extra_mem j⟩, rfl⟩

end Plot
end
end OAI.NumberTheory.RankCircuits.XL.Patch
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Patch.WashMerge -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Wash
noncomputable section

variable {p : Nat.Primes}
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]



section Pull
variable {α β : Type}
variable {B : Type} [CommRing B] [Algebra ℤ_[p] B]
variable (φ : A →ₐ[ℤ_[p]] B) (f : α → A)

theorem map_stain (l : Line α) :
    φ (stain p f l) = stain p (φ ∘ f) l := by
  induction l with
  | nil => simp
  | cons i _ ih =>
    rw [stain_cons, stain_cons, map_mul, ih]
    cases i <;> simp

theorem map_deep (w : Weight α) (n : ℕ) :
    (w.deep p f n).map φ.toLinearMap = w.deep p (φ ∘ f) n := by
  apply le_antisymm
  · refine Submodule.map_le_iff_le_comap.mpr (Weight.deep_le fun l hl => ?_)
    change φ (stain p f l) ∈ w.deep p _ n
    rw [map_stain]
    exact w.stain_mem_deep p _ hl
  · refine Weight.deep_le fun l hl => ?_
    exact ⟨_, w.stain_mem_deep p _ hl, map_stain φ f l⟩

variable {f}
theorem Ties.pull (hi : Function.Injective φ) {t : Tone α β}
    (h : Ties p t (φ ∘ f)) : Ties p t f := by
  intro l m hl hm
  obtain ⟨_, u, hu⟩ := h hl hm
  refine ⟨hl, u, ?_⟩
  rw [← map_deep, ← map_stain, ← map_stain, ← map_smul, ← map_sub] at hu
  obtain ⟨x, hx, hx'⟩ := hu
  rwa [← hi hx']

end Pull

variable {ι : Type} {α β : ι → Type} (t : ∀ i, Tone (α i) (β i))

open Classical in
def merge : Tone (Sigma α) (Sigma β) where
  val x := (t x.1).val x.2
  pos x := (t x.1).pos x.2
  color
    | ⟨i, a⟩, ⟨j, b⟩ => if h : j = i then (t i).color a (h ▸ b) else 0

namespace merge

variable (f : Sigma α → A) {i : ι}

def send (l : Line (α i)) : Line (Sigma α) := l.map (Option.map (Sigma.mk i))

theorem mass_send (l : Line (α i)) : (merge t).mass (send l) = (t i).mass l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (merge t).mass (_ :: send l) = _
    rw [Weight.mass_cons, ih]; cases x <;> rfl

omit [Algebra ℤ_[p] A] in
theorem stain_send (l : Line (α i)) :
    stain p f (send l) = stain p (f ∘ Sigma.mk i) l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change stain p f (_ :: send l) = _
    rw [stain_cons, ih]; cases x <;> rfl

open Classical in
theorem tail_send (l : Line (α i)) (j : ι) (b : β j) :
    (merge t).tail (send l) ⟨j, b⟩ = if h : j = i then (t i).tail l (h ▸ b) else 0 := by
  induction l with
  | nil => simp [send]
  | cons x l ih =>
    change (merge t).tail (_ :: send l) _ = _
    rw [Tone.tail_cons, Pi.add_apply, ih]
    by_cases h : j = i
    · subst j; cases x <;> simp [merge]
    · cases x <;> simp [merge, h]

theorem dye_send {l m : Line (α i)} (h : Dye p (t i).toWeight (f ∘ Sigma.mk i) l m) :
    Dye p (merge t).toWeight f (send l) (send m) := by
  obtain ⟨hm, u, hu⟩ := h
  refine ⟨by rw [mass_send, mass_send, hm], u, ?_⟩
  rw [mass_send, stain_send, stain_send]
  refine Weight.deep_le ?_ hu
  intro k hk
  rw [← stain_send]
  exact Weight.stain_mem_deep _ _ _ (by rw [mass_send]; exact hk)

def supported (s : Finset ι) (l : Line (Sigma α)) : Prop :=
  ∀ ⦃x : Sigma α⦄, some x ∈ l → x.1 ∈ s

theorem tail_zero {s : Finset ι} {l : Line (Sigma α)}
    (hl : supported s l) (hi : i ∉ s) (b : β i) :
    (merge t).tail l ⟨i, b⟩ = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [Tone.tail_cons, Pi.add_apply, ih (fun _ h => hl (by simp [h])), add_zero]
    rcases x with _ | ⟨j, x⟩
    · rfl
    · have hj : j ∈ s := hl (List.mem_cons_self ..)
      have hij : i ≠ j := by rintro rfl; contradiction
      simp [merge, hij]

theorem singleton {l : Line (Sigma α)} (hl : supported {i} l) :
    ∃ k : Line (α i), l = send k := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons x l ih =>
    obtain ⟨k, rfl⟩ := ih (fun _ h => hl (List.mem_cons_of_mem _ h))
    rcases x with _ | ⟨j, x⟩
    · exact ⟨none :: k, rfl⟩
    · have : j = i := Finset.mem_singleton.mp (hl (List.mem_cons_self ..))
      subst j
      exact ⟨some x :: k, rfl⟩

theorem split [DecidableEq ι] {s : Finset ι} {l : Line (Sigma α)}
    (hl : supported (insert i s) l) :
    ∃ (k : Line (α i)) (r : Line (Sigma α)), none ∉ k ∧ supported s r ∧ l.Perm (send k ++ r) := by
  induction l with
  | nil => exact ⟨[], [], by simp, (fun _ h => by cases h), .refl _⟩
  | cons x l ih =>
    obtain ⟨k, r, hk, hr, hp⟩ := ih (fun _ h => hl (List.mem_cons_of_mem _ h))
    by_cases h : ∃ a, x = some (Sigma.mk i a)
    · obtain ⟨a, rfl⟩ := h
      exact ⟨some a :: k, r, by simp [hk], hr, hp.cons _⟩
    · refine ⟨k, x :: r, hk, ?_, (hp.cons _).trans List.perm_middle.symm⟩
      rintro ⟨j, y⟩ hy
      rcases List.mem_cons.mp hy with rfl | hy
      · have hj : j ∈ insert i s := hl (List.mem_cons_self ..)
        apply (Finset.mem_insert.mp hj).resolve_left
        rintro rfl
        exact h ⟨_, rfl⟩
      · exact hr hy

theorem ties [Finite ι] (o : ι) (hc : ∀ i, i ≠ o → (t i).Clear)
    (ht : ∀ i, Ties p (t i) (f ∘ Sigma.mk i)) :
    Ties p (merge t) f := by
  classical
  let := Fintype.ofFinite ι
  intro l m hm ht'l
  suffices ∀ s : Finset ι, supported (insert o s) l → supported (insert o s) m →
      Dye p (merge t).toWeight f l m from this Finset.univ (fun _ _ => by simp) (fun _ _ => by simp)
  intro s
  induction s using Finset.induction_on generalizing l m with
  | empty =>
    intro hl hm'
    obtain ⟨k, rfl⟩ := singleton hl
    obtain ⟨j, rfl⟩ := singleton hm'
    rw [mass_send, mass_send] at hm
    refine dye_send t f (ht o hm (funext fun b => ?_))
    simpa [tail_send] using congrFun ht'l ⟨o, b⟩
  | insert i s his ih =>
    rw [Finset.insert_comm]
    by_cases hio : i = o
    · rw [hio, Finset.insert_idem]; exact ih hm ht'l
    intro hl hm'
    have hi : i ∉ insert o s := by simp [hio, his]
    obtain ⟨k, r, hk, hr, pl⟩ := split hl
    obtain ⟨j, r', hj, hr', pm⟩ := split hm'
    rw [Weight.mass_perm _ pl, Weight.mass_perm _ pm, Weight.mass_append,
      Weight.mass_append, mass_send, mass_send] at hm
    rw [Tone.tail_perm _ pl, Tone.tail_perm _ pm, Tone.tail_append, Tone.tail_append] at ht'l
    have kt : (t i).tail k = (t i).tail j := by
      funext b
      simpa [tail_zero t hr hi, tail_zero t hr' hi, tail_send] using congrFun ht'l ⟨i, b⟩
    have km := hc i hio hk hj kt
    rw [km, add_right_inj] at hm
    have kt' : (merge t).tail (send k) = (merge t).tail (send j) := by
      funext ⟨a, b⟩
      rw [tail_send, tail_send, kt]
    rw [kt', add_right_inj] at ht'l
    exact (Dye.perm pl).trans (((dye_send t f (ht i km kt)).append
      (ih hm ht'l hr hr')).trans (Dye.perm pm.symm))

end merge
end
end OAI.NumberTheory.RankCircuits.XL.Wash
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Patch.Scale -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Patch

open Nat (Primes)
open Module (End)
open Gal North Iw Auto

noncomputable section
variable {p : Primes} {a : Anchor p} {S : Finset Primes}

variable {b : Gauges a S}
open Wash

def quota (a : Anchor p) (S : Finset Primes) (e : ℕ) :=
  e + (∑ q : S, (a.bar.here q.val).h0) + 1

namespace Bed
variable (d : Bed b) (e : ℕ)

def chart (q : S) : Chart (b q) (d q).chamber := (d q).chartable.some

def Index : Option S → Type
  | none => Fin e
  | some q => (d.chart q).Index

def Labels : Option S → Type
  | none => Fin e
  | some q => (d.chart q).Labels

instance (i : Option S) : Finite (d.Index e i) := by cases i <;> unfold Index <;> infer_instance
instance (i : Option S) : Finite (d.Labels e i) := by cases i <;> unfold Labels <;> infer_instance

def block : ∀ i, Tone (d.Index e i) (d.Labels e i)
  | none => Tone.free (Fin e)
  | some q => (d.chart q).tone

def tone := merge (d.block e)

theorem dim (hp : p ∈ S) :
    Nat.card (Sigma (d.Labels e)) = quota a S e + 2 := by
  have h (q : S) : q.val = p ↔ q = ⟨p, hp⟩ := ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩
  simp [Nat.card_sigma, Fintype.sum_option, Labels, Chart.dim, h,
    Finset.sum_add_distrib, quota, add_assoc]

def cost (B N : ℕ) := (d.tone e).cost B N

theorem clear (hp : p ∈ S) : ∀ i, i ≠ some (⟨p, hp⟩ : S) → (d.block e i).Clear
  | none, _ => Tone.clear_free (Fin e)
  | some q, h => (d.chart q).clear (fun he => h (congrArg _ (Subtype.ext he)))

end Bed

namespace Plot
variable {e : ℕ} (P : Plot b e) (d : Bed b)

def Fits : Prop := ∀ i : P.sites, d.Fits i.val

def baseline (j : Fin e) (_ : P.sites) := ink p (resTr a (P.gs j))

def coord : Sigma (d.Index e) → (P.sites → QL p)
  | ⟨none, j⟩ => P.extra j - P.baseline j
  | ⟨some q, j⟩ => (d.chart q).coord j ∘ P.here q

namespace Fits
variable {P d} (fit : P.Fits d)
include fit

theorem here (q : S) : ∀ i, P.here q i ∈ (d q).chamber := fun i => fit i q

theorem gen {D : Subalgebra ℤ_[p] (P.sites → QL p)} :
    P.ring ≤ D ↔ ∀ j, P.coord d j ∈ D := by
  have hbase (j) : P.baseline j ∈ D := sample_ink _ _
  constructor
  · rintro h (⟨_|q, j⟩)
    · exact D.sub_mem (h (P.extra_mem j)) (hbase j)
    · exact ((d.chart q).generation (fit.here q)).mp
        (fun g a b => h (P.slice_mem q g a b)) j
  · intro h
    refine P.ring_le (fun q => ((d.chart q).generation (fit.here q)).mpr
      (fun j => h ⟨some q, j⟩)) ?_
    intro j
    rw [← sub_add_cancel (P.extra j) (P.baseline j)]
    exact D.add_mem (h ⟨none, j⟩) (hbase j)

def c (j : Sigma (d.Index e)) : P.ring := ⟨P.coord d j, fit.gen.mp le_rfl j⟩

theorem adjoin :
    Algebra.adjoin ℤ_[p] (Set.range fit.c) = ⊤ := by
  let D := Algebra.adjoin ℤ_[p] (Set.range fit.c)
  have h : P.ring ≤ D.map P.ring.val :=
    fit.gen.mpr (fun j => ⟨fit.c j, Algebra.subset_adjoin (Set.mem_range_self _), rfl⟩)
  refine top_unique ?_
  intro x _
  obtain ⟨y, hy, he⟩ := h x.property
  rwa [← show y = x from Subtype.ext he]

theorem small (j) : ‖P.eval (fit.c j)‖ < 1 := by
  rw [← ink_norm, ink_eval]
  rcases j with ⟨_|q, j⟩
  · exact (P.y.red (P.gs j)).close (ink_reduces_iff.mpr (resTr_val _ _))
  · exact (d.chart q).small (fit.here q _) _

theorem ties (hp : p ∈ S) : Ties p (d.tone e) fit.c := by
  refine Ties.pull P.ring.val Subtype.val_injective ?_
  refine merge.ties (d.block e) (P.coord d) _ (d.clear e hp) ?_
  rintro (_|q)
  · exact ties_free p _
  · exact (d.chart q).ties (fit.here q)

end Fits

variable {H : Type} [AddCommGroup H] [Module ℤ_[p] H]


structure Witness (tr : GQ → End ℤ_[p] H) (x : H) : Prop where
  proj : P.Exact
  run (a f) : pages P.s f = P.proj a → play tr f x = P.eval a • x

variable {tr : GQ → End ℤ_[p] H} {X : Submodule ℤ_[p] H}
variable {P d}


theorem witness {B N t} (hp : p ∈ S) (fit : P.Fits d) (he : P.Exact)
    (g : Garden tr P.s X B (d.cost e B N) (quota a S e + 2) t) :
    ∃ x ∈ X, p.val ^ N • x ≠ 0 ∧ P.Witness tr x := by
  rw [← d.dim e hp] at g
  obtain ⟨x, hx, hN, h⟩ := Garden.specialize P.proj P.eval he
    (fun x Z => P.red x (P.packet Z))
    (d.tone e) fit.c fit.adjoin fit.small (fit.ties hp) g
  exact ⟨x, hx, hN, he, h⟩

end Plot
end
end OAI.NumberTheory.RankCircuits.XL.Patch
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Patch.Witness -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Patch

open Nat (Primes)
open Module (End)
open Gal North Iw Auto

noncomputable section
variable {p : Primes} {a : Anchor p} {S : Finset Primes}
variable {b : Gauges a S} {e : ℕ}
variable {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
variable {tr : GQ → End ℤ_[p] H} {x : H}


structure Echo (b : Gauges a S) (tr : GQ → End ℤ_[p] H) (y : Site a S) (x : H) : Prop where
  eigen : ∃ v, Eigen tr v x
  test (q : S) : (y.here q).St → (y.here q).Ur → Test tr q.val x
  marked (d : Bed b) (s : Finset (Packet a)) :
    ∃ f, (∀ Z ∈ s, page Z f = d.marker Z) ∧ play tr f x = unink (d.mark y) • x

namespace Plot

theorem Exact.mat {P : Plot b e} (h : P.Exact) {f : P.s → Mat (QL p)}
    (hf : MatIn (Pages P.s) f) :
    ∃ m, MatIn P.ring m ∧ ∀ Z, m (P.packet Z) = f Z := by
  choose r hr using show ∀ i j, ∃ r, P.proj r = fun Z => f Z i j from fun i j => h.ge (hf i j)
  exact ⟨fun k => Matrix.of fun i j => (r i j).val k, fun i j => (r i j).property,
    fun Z => Matrix.ext fun i j => congrFun (hr i j) Z⟩

namespace Witness
variable {P : Plot b e} (w : P.Witness tr x)
include w

theorem run' {r} (hr : r ∈ P.ring) (f)
    (hf : ∀ Z : P.s, page Z.val f = r (P.packet Z)) :
    play tr f x = unink (r P.root) • x :=
  w.run ⟨r, hr⟩ f (funext hf)

theorem trace {r} (hr : r ∈ P.ring) (g)
    (hf : ∀ Z : P.s, r (P.packet Z) = Z.val.tr g) :
    tr g x = unink (r P.root) • x := by
  rw [← play_atom (tr := tr)]
  exact w.run' hr _ (fun Z => (congrFun (pages_atom _ g) Z).trans (hf Z).symm)

private theorem tracks (g) :
    ∃ r ∈ P.ring, ∀ Z : P.s, r (P.packet Z) = Z.val.tr g := by
  obtain ⟨r, hr⟩ := w.proj.ge ((Pages_le _).mp le_rfl g)
  exact ⟨_, r.property, congrFun hr⟩

theorem eigen : ∃ v, Eigen tr v x := by
  choose r hr hf using w.tracks
  exact ⟨_, fun g => w.trace (hr g) g (hf g)⟩

theorem actual_eigen {Y : Packet a} (hy : Y ∈ P.s) (he : P.y = actual S Y) :
    Eigen tr (ownTr Y) x := by
  intro g
  obtain ⟨r, hr, hf⟩ := w.tracks g
  have e : P.root = P.packet ⟨Y, hy⟩ := Subtype.ext he
  rw [w.trace hr g hf, e, hf]; rfl

theorem local_trace (q : S) (g) :
    tr (loc q.val g) x = unink ((P.y.here q).tr g) • x :=
  w.trace ((b q).traces_of_slice (P.slice_mem q) g) _ (fun _ => rfl)

variable [Loom]



theorem mixed (q : S) (g : GQ) {i}
    (hi : (P.y.here q).rho i = 1) :
    tr (loc q.val i * g) x = tr g x := by
  obtain ⟨hspin, hback⟩ := (b q).generate (pages_here P.s q.val)
  obtain ⟨s, hs, es⟩ := w.proj.mat hspin
  obtain ⟨d, hd, ed⟩ := w.proj.mat hback
  obtain ⟨r, hr, er⟩ := w.proj.mat (pages_packets P.s g)
  have aux (i) :
      tr (loc q.val i * g) x = unink
        ((d P.root * (P.slice q P.root).rho i * s P.root * r P.root).trace) • x := by
    refine w.trace (((hd.mul (P.slice_mem q i)).mul hs).mul hr).trace _ ?_
    intro Z
    rw [ed, es, er, Lifting.tr, map_mul]
    exact congrArg (fun m => (m * Z.val.rho g).trace)
      ((b q).unslice_rho (Z.val.here q.val) i)
  have he : (P.slice q P.root).rho i = 1 := ((b q).slice_rho_eq_one _ _).mpr hi
  rw [aux i, he]
  simpa only [map_one, one_mul] using (aux 1).symm

theorem echo : Echo b tr P.y x := by
  classical
  refine ⟨w.eigen, ?_, ?_⟩
  · rintro q ⟨s, _, hs⟩ hu
    refine ⟨⟨s, ?_⟩, fun i hi g => w.mixed q g (hu i hi)⟩
    rw [w.local_trace]
    let z : ℤ := s.val * ((q.val.val : ℤ) + 1)
    have he : ink p (z : ℤ_[p]) = (P.y.here q).tr (frob q.val) := by simp [z, hs]
    rw [← he, unink_ink, Int.cast_smul_eq_zsmul]
  · intro d s
    obtain ⟨f, hf⟩ := d.script (s ∪ P.s)
    refine ⟨f, fun Z h => hf Z (Finset.mem_union_left _ h), ?_⟩
    have hm := d.gen (z := Subtype.val) P.slice_mem
    exact w.run' hm f (fun Z => hf _ (Finset.mem_union_right _ Z.property))

end Witness
end Plot
end
end OAI.NumberTheory.RankCircuits.XL.Patch
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Patch.Calendar -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Patch

open Nat (Primes)
open Module (End)
open Gal North Iw Auto

noncomputable section
variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
variable {a : Anchor p}
variable {wheel : Kq p →* End ℤ_[p] H} {tr : GQ → End ℤ_[p] H}

variable {S R U : Finset Primes} {thin : Option Primes}
variable {V : Finset Primes → Submodule ℤ_[p] H}
variable {b : Gauges a S}

variable (wheel tr V) in

structure Calendar (b : Gauges a S) (R : Finset Primes) where
  zone : Zone a S R
  spring : Spring a S R wheel tr V
  e : ℕ
  loss : Primes → ℕ → ℕ
  Q : ℕ → Finset Primes
  gs : ℕ → Fin e → GQ
  size (n) : (Q n).card = quota a S e
  power (n) : Anchor.Power b (Q n) (gs n)
  outside (n q) : q ∈ Q n → q ∉ S
  π (n : ℕ) : Season a S R wheel tr V loss (n+1) (Q n)

theorem Spring.calendar [Loom] (sp : Spring a S R wheel tr V)
    (z : Zone a S R) (b : Gauges a S) : Nonempty (Calendar wheel tr V b R) := by
  obtain ⟨e, h, rfl, hh⟩ := Loom.auxiliary z.prime a z.adequate S z.mem z.outside b
  choose Q size aux gs power using fun n : ℕ => hh (n+1) (Nat.succ_pos _)
  obtain ⟨loss, hl⟩ := sp.seasons
  exact ⟨⟨z, sp, e, loss, Q, gs, size, power,
    fun n _ hq => Finset.disjoint_left.mp (aux n).1 hq,
    fun n => (hl _ (Nat.succ_pos _) _ (aux n)).some⟩⟩


structure Bed.Safe (d : Bed b) (R U : Finset Primes) (thin : Option Primes) : Prop where
  sub : U ⊆ R
  mem : ∀ q, thin = some q → q ∈ U
  fit : ∀ Q Z, Allowed S R Q U thin Z → d.marker Z ≠ 0 → d.Fits (actual S Z)

open Filter

namespace Calendar
variable (K : Calendar wheel tr V b R)


def Lit (U : Finset Primes) (thin : Option Primes) (d : Bed b) : Prop :=
  ∃ D, ∀ᶠ n in atTop, (K.π n).On U thin d.marker D

variable [Loom] [Gear] {d : Bed b}


theorem light (hu : U ⊆ R) {Z : Packet a} (hz : Visible tr (V U) Z)
    (hm : d.marker Z ≠ 0) : K.Lit U none d := by
  classical
  obtain ⟨s, hs, detect⟩ := hz _ (norm_pos_iff.mpr hm)
  choose dep cool using Gear.cool a.three_le K.spring.spin
  refine ⟨s.sup dep, Eventually.of_forall ?_⟩
  intro n t
  obtain ⟨f, hf⟩ := d.script (insert Z t)
  have : ∃ x ∈ s, play tr f x ≠ 0 := by
    by_contra! h
    exact (detect f h).ne (congrArg _ (hf Z (Finset.mem_insert_self ..)))
  obtain ⟨x, hx, hne⟩ := this
  have ctl := (K.π n).control hu
  exact ⟨f, fun Z h => hf Z (Finset.mem_insert_of_mem h), x, ctl.sub (hs _ hx),
    ((cool x).mono (Finset.le_sup hx)).blow (K.π n).diamonds (ctl.fixed x (hs x hx)), hne⟩

namespace Lit
variable {K}
variable (lit : K.Lit U thin d) (safe : d.Safe R U thin)
include lit safe
variable {y : Site a S}



private theorem move (solid : y.Solid) (fit : d.Fits y)
    {r : End ℤ_[p] H} {c F G} (pr : Primer a wheel tr (V U) r c F G)
    (s : Finset (Packet a))
    (sfit : ∀ Z ∈ s, d.Fits (actual S Z))
    (sur : ∀ Z ∈ s, ∀ q ∉ S, Z.Ur q)
    (N : ℕ) :
    ∃ T, ∀ᶠ n in atTop,
      ∃ x ∈ (K.π n).level U thin,
        Cool (K.π n).ops T x ∧ r x = 0 ∧ p.val ^ N • x ≠ 0 ∧
        Echo b tr y x ∧ ∀ Z ∈ s, y = actual S Z → Eigen tr (ownTr Z) x := by
  classical
  obtain ⟨D, on⟩ := lit
  let h := quota a S K.e
  obtain ⟨T, got⟩ := Season.harvest (loss := K.loss)
    K.spring safe.sub safe.mem pr h D (d.cost K.e (Control.coreBill G h) N)
  refine ⟨T, (on.and (eventually_ge_atTop T)).mono ?_⟩
  rintro n ⟨on, hn⟩
  obtain ⟨t, u, X, g, hu, hX⟩ := got (K.π n) d.marker
    (Nat.le_succ_of_le hn) (K.size n)
    (fun q h => K.zone.outside q (K.outside _ q h)) on
  let P : Plot b K.e := ⟨u ∪ s, y, solid, K.gs n⟩
  have fits : P.Fits d := by
    refine P.all fit ?_
    intro Z hz
    rcases Finset.mem_union.mp hz with hz|hz
    · exact safe.fit _ Z (hu Z hz).1 (hu Z hz).2
    · exact sfit Z hz
  have he : P.Exact := by
    refine P.exact_of_power (K.power n) ?_
    intro Z hz q hq
    rcases Finset.mem_union.mp hz with hz|hz
    · exact (hu Z hz).1.outside _ hq
    · exact sur Z hz q (fun h => hq (Finset.mem_union_left _ h))
  obtain ⟨x, hx, hN, w⟩ := Plot.witness K.zone.mem fits he (g.mono Finset.subset_union_left)
  exact ⟨x, (hX hx).1.1, (hX hx).1.2, (hX hx).2, hN, w.echo,
    fun _ hz => w.actual_eigen (Finset.mem_union_right _ hz)⟩


theorem echoes (solid : y.Solid) (fit : d.Fits y) (N : ℕ) :
    ∃ T, ∀ᶠ n in atTop,
      ∃ x ∈ (K.π n).level U thin,
        Cool (K.π n).ops T x ∧ p.val ^ N • x ≠ 0 ∧ Echo b tr y x := by
  obtain ⟨_, _, _, _, pr⟩ := K.spring.primer safe.sub
  obtain ⟨T, h⟩ := lit.move safe solid fit pr ∅ (by simp) (by simp) N
  refine ⟨T, h.mono ?_⟩
  rintro n ⟨x, hx, hc, _, hN, e, _⟩
  exact ⟨x, hx, hc, hN, e⟩


theorem sun {Y : Packet a} (solid : Y.Solid)
    (good : ∀ q ∉ S, Y.Ur q) (fit : d.Fits (actual S Y)) :
    Sun wheel tr (V U) Y := by
  obtain ⟨_, _, _, _, pr⟩ := K.spring.primer safe.sub
  refine pr.sun K.spring.spin solid (fun m => ?_)
  obtain ⟨_, h⟩ := lit.move safe (actual_solid solid) fit pr {Y}
    (by simpa) (by simpa) (m * 2 ^ quota a S K.e)
  obtain ⟨n, x, hx, _, hr, hN, _, e⟩ := h.exists
  let π := K.π n
  exact (π.control safe.sub).terminal pr π.diamonds π.comm_tr
    (π.main safe.sub).holds_diam solid (fun q h => good q (K.outside _ _ h))
    m ((π.facts safe.sub safe.mem).2 hx) hr
    (e Y (by simp) rfl) (by rwa [K.size])

end Lit
end Calendar
end
end OAI.NumberTheory.RankCircuits.XL.Patch
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Patch.Passage -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Patch

open Nat (Primes)
open Module (End)
open Gal North Iw Auto

noncomputable section
variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
variable {a : Anchor p}
variable {wheel : Kq p →* End ℤ_[p] H} {tr : GQ → End ℤ_[p] H}

variable {S R U : Finset Primes} {thin : Option Primes}
variable {V : Finset Primes → Submodule ℤ_[p] H}
variable {b : Gauges a S}

variable {U' : Finset Primes} {thin' : Option Primes}
variable {d d' : Bed b} {y : Site a S}

section
variable {x x' : H} {z w : ℤ_[p]}

private theorem sticks (hx : z • x ≠ 0) (hx' : z • x' ≠ 0)
    (h : w • x = z • x) : w • x' ≠ 0 := by
  intro he
  rcases ValuationRing.dvd_total w (z - w) with ⟨c, hc⟩ | ⟨c, hc⟩
  · apply hx'
    rw [← sub_add_cancel z w, hc, add_smul, mul_comm, mul_smul, he, smul_zero, add_zero]
  · apply hx
    rw [← h]
    conv_lhs => rw [hc]
    rw [mul_comm, mul_smul, sub_smul, h, sub_self, smul_zero]

private theorem wears (hz : z ≠ 0) (hx : p.val ^ z.valuation • x ≠ 0) :
    z • x ≠ 0 := by
  rw [PadicInt.unitCoeff_spec hz, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  exact fun h => hx ((PadicInt.unitCoeff hz).isUnit.smul_eq_zero.mp h)

omit [Module ℤ_[p] H] in
private theorem mono' {m n : ℕ} (h : m ≤ n) (hx : p.val ^ n • x ≠ 0) :
    p.val ^ m • x ≠ 0 :=
  fun e => hx (addOrderOf_dvd_iff_nsmul_eq_zero.mp
    ((addOrderOf_dvd_of_nsmul_eq_zero e).trans (pow_dvd_pow _ h)))

end


structure Via (d d' : Bed b) (y : Site a S) : Prop where
  solid : y.Solid
  fit : d.Fits y
  ne : d'.mark y ≠ 0


def Crossing (q : S) (d d' : Bed b) : Prop :=
  ∃ y, Via d d' y ∧ (y.here q).St ∧ (y.here q).Ur

namespace Calendar.Lit
variable [Loom] [Gear]
variable {K : Calendar wheel tr V b R}

private theorem moveVia (lit : K.Lit U thin d) (safe : d.Safe R U thin)
    (via : Via d d' y)
    (trans : ∀ m : ℕ, ∃ k : ℕ, ∀ n T v, ∀ x ∈ (K.π n).level U thin,
      Cool (K.π n).ops T x → Eigen tr v x → p.val ^ k • x ≠ 0 → Echo b tr y x →
      ∃ x' ∈ (K.π n).level U' thin', Cool (K.π n).ops T x' ∧
        Eigen tr v x' ∧ p.val ^ m • x' ≠ 0) :
    K.Lit U' thin' d' := by
  have ne : unink (d'.mark y) ≠ 0 := by
    intro h
    apply via.ne
    rw [← (d'.ink via.solid).eq, h, map_zero]
  let m := (unink (d'.mark y)).valuation
  obtain ⟨k, hk⟩ := trans m
  obtain ⟨T, h⟩ := lit.echoes safe via.solid via.fit (max k m)
  refine ⟨T, h.mono ?_⟩
  rintro n ⟨x, hx, cold, high, e⟩ s
  obtain ⟨v, hv⟩ := e.eigen
  obtain ⟨x', hx', cold', hv', high'⟩ := hk _ _ _ _ hx cold hv (mono' (le_max_left ..) high) e
  obtain ⟨f, hf, eq⟩ := e.marked d' s
  refine ⟨f, hf, x', hx', cold', ?_⟩
  rw [hv'.play_eq]
  rw [hv.play_eq] at eq
  exact sticks (wears ne (mono' (le_max_right ..) high)) (wears ne high') eq

private theorem pass (lit : K.Lit U thin d) (safe : d.Safe R U thin)
    {q : S} (cross : Crossing q d d')
    (trans : ∀ n, Pass wheel tr (K.π n).J q.val (K.loss q.val)
      ((K.π n).level U thin) ((K.π n).level U' thin')) :
    K.Lit U' thin' d' := by
  obtain ⟨_, via, st, ur⟩ := cross
  exact lit.moveVia safe via (fun m => ⟨_, fun n _ _ _ hx hc hv hn e =>
    trans n m _ _ _ hx hc hv hn (e.test q st ur)⟩)

theorem widen (lit : K.Lit U thin d) (safe : d.Safe R U thin)
    (step : ∃ y, Via d d' y) : K.Lit U none d' :=
  let ⟨_, v⟩ := step
  lit.moveVia safe v (fun m => ⟨m, fun n _ _ _ hx hc hv hn _ =>
    ⟨_, ((K.π n).facts safe.sub safe.mem).2 hx, hc, hv, hn⟩⟩)



theorem edge (K : Calendar wheel tr V b R)
    {q : S} (hq : q.val ∈ U) {low high midst : Bed b}
    (lowOk : low.Safe R (U.erase q.val) none)
    (highOk : high.Safe R U none)
    (midOk : midst.Safe R U (some q.val))
    (down : Crossing q high low)
    (up : Crossing q low midst)
    (out : ∃ y, Via midst high y) :
    K.Lit U none high ↔ K.Lit (U.erase q.val) none low :=
  ⟨fun h => h.pass highOk down (fun n => (K.π n).lower highOk.sub hq),
   fun h => widen (h.pass (thin' := some q.val) lowOk up
      (fun n => (K.π n).raise highOk.sub hq)) midOk out⟩

end Calendar.Lit
end
end OAI.NumberTheory.RankCircuits.XL.Patch
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Patch.Cube -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Patch

open Nat (Primes)
open Module (End)
open Gal North Iw Auto

noncomputable section
variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
variable {a : Anchor p}
variable {wheel : Kq p →* End ℤ_[p] H} {tr : GQ → End ℤ_[p] H}

variable {S R U : Finset Primes} {thin : Option Primes}
variable {V : Finset Primes → Submodule ℤ_[p] H}
variable {b : Gauges a S}

namespace Cot
variable {q : Primes} {r : LRes p q} {g : Gauge r}

def Step (c d : Cot g) (Y : Lifting r) : Prop :=
  Y.Solid ∧ Y ∈ c.chamber ∧ d.mark Y ≠ 0

def Cross (c d : Cot g) : Prop :=
  ∃ Y, c.Step d Y ∧ Y.St ∧ Y.Ur

def Ready (c : Cot g) : Prop := ∃ Y, c.Step c Y

def Hits (c : Cot g) (Y : Lifting r) : Prop := Y ∈ c.chamber ∧ c.mark Y ≠ 0

structure Low (c : Cot g) (R : Finset Primes) : Prop where
  ready : c.Ready
  select (Y) : (q ∈ R → Y.Ur) → c.mark Y ≠ 0 → Y ∈ c.chamber


structure Change (lo hi mid : Cot g) : Prop where
  ready : hi.Ready
  select (Y) : hi.mark Y ≠ 0 → Y ∈ hi.chamber
  thin (Y) : Y.St → mid.mark Y ≠ 0 → Y ∈ mid.chamber
  down : hi.Cross lo
  up : lo.Cross mid
  out : ∃ Y, mid.Step hi Y

end Cot

namespace Via
variable {q : S} {d d' : Bed b}


theorem fill {Y} (step : (d q).Step (d' q) Y)
    (off : ∀ r, r ≠ q → d r = d' r ∧ (d r).Ready) :
    ∃ y, Via d d' y ∧ y.here q = Y := by
  have (r : S) : ∃ z, (d r).Step (d' r) z ∧ ∀ h : q = r, z = h ▸ Y := by
    by_cases h : r = q
    · subst r; exact ⟨Y, step, fun _ => rfl⟩
    obtain ⟨e, z, hz⟩ := off r h
    rw [← e]
    exact ⟨z, hz, fun h' => False.elim (h h'.symm)⟩
  choose z hz h using this
  exact ⟨Site.localize z, ⟨Site.localize_solid (fun r => (hz r).1),
    fun r => (hz r).2.1, d'.mark_ne.mpr (fun r => (hz r).2.2)⟩, h q rfl⟩

theorem crossing (step : (d q).Cross (d' q))
    (off : ∀ r, r ≠ q → d r = d' r ∧ (d r).Ready) :
    Crossing q d d' := by
  obtain ⟨_, h, st, ur⟩ := step
  obtain ⟨_, v, rfl⟩ := fill h off
  exact ⟨_, v, st, ur⟩

end Via

structure Cube (lo : Bed b) (R L : Finset Primes) where
  hi : Bed b
  mid : Bed b
  sub : L ⊆ R
  low (q) : (lo q).Low R
  change (q : S) : q.val ∈ L → (lo q).Change (hi q) (mid q)

namespace Cube
variable {lo : Bed b} {L : Finset Primes}
variable (C : Cube lo R L)

def mix (U : Finset Primes) (thin : Option Primes) : Bed b :=
  fun q => if q.val ∈ U then
    (if thin = some q.val then C.mid q else C.hi q) else lo q

theorem safe (hu : U ⊆ L) (ht : ∀ q, thin = some q → q ∈ U) :
    (C.mix U thin).Safe R U thin := by
  refine ⟨hu.trans C.sub, ht, fun Q Z hz ne q => ?_⟩
  have hn := (C.mix U thin).mark_ne.mp ne q
  unfold mix at *
  by_cases h : q.val ∈ U
  · rw [ite_eq_left h] at hn ⊢
    have c := C.change q (hu h)
    by_cases he : thin = some q.val
    · rw [ite_eq_left he] at hn ⊢
      exact c.thin _ (hz.st _ he) hn
    · rw [ite_eq_right he] at hn ⊢
      exact c.select _ hn
  · rw [ite_eq_right h] at hn ⊢
    exact (C.low q).select _ (fun hr => hz.ur _ hr h) hn

theorem ready (hu : U ⊆ L) (q) : (C.mix U none q).Ready := by
  by_cases h : q.val ∈ U
  · simpa [mix, h] using (C.change q (hu h)).ready
  · simpa [mix, h] using (C.low q).ready

variable [Loom] [Gear] (K : Calendar wheel tr V b R)

theorem edge (hu : U ⊆ L) (q : S) (hq : q.val ∈ U) :
    K.Lit U none (C.mix U none) ↔ K.Lit (U.erase q.val) none (C.mix (U.erase q.val) none) := by
  have c := C.change q (hu hq)
  have he := (Finset.erase_subset q.val U).trans hu
  have off (r) (h : r ≠ q) :
      C.mix U none r = C.mix (U.erase q.val) none r ∧
      C.mix U (some q.val) r = C.mix U none r := by
    have hn : r.val ≠ q.val := fun e => h (Subtype.ext e)
    simp [mix, hn, hn.symm]
  rw [show lo q = C.mix (U.erase q.val) none q by simp [mix],
      show C.hi q = C.mix U none q by simp [mix, hq],
      show C.mid q = C.mix U (some q.val) q by simp [mix, hq]] at c
  refine Calendar.Lit.edge K hq (C.safe he (by simp)) (C.safe hu (by simp))
    (C.safe hu (by simpa)) (Via.crossing c.down ?_) (Via.crossing c.up ?_) ?_
  · exact fun r h => ⟨(off r h).1, C.ready hu r⟩
  · exact fun r h => ⟨((off r h).2.trans (off r h).1).symm, C.ready he r⟩
  · obtain ⟨_, step⟩ := c.out
    obtain ⟨_, v, _⟩ := Via.fill step (fun r h => ⟨(off r h).2,
      by rw [(off r h).2]; exact C.ready hu r⟩)
    exact ⟨_, v⟩


theorem iff_light (hu : U ⊆ L) :
    K.Lit U none (C.mix U none) ↔ K.Lit ∅ none lo := by
  induction U using Finset.induction_on with
  | empty => rw [show C.mix ∅ none = lo by funext; simp [mix]]
  | insert q U h ih =>
    have hq := Finset.mem_insert_self q U
    have hm : q ∈ S := K.zone.sub (C.sub (hu hq))
    have e := C.edge K hu ⟨q, hm⟩ hq
    simp only [Finset.erase_insert h] at e
    exact e.trans (ih ((Finset.subset_insert _ _).trans hu))

end Cube
end
end OAI.NumberTheory.RankCircuits.XL.Patch
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Patch.Gate -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Patch

open Nat (Primes)
open Module (End)
open Gal North Iw Auto

noncomputable section
variable {p : Primes} {a : Anchor p} {S : Finset Primes}

namespace Cot
variable {q : Primes} {r : LRes p q} {g : Gauge r}
variable {R : Finset Primes}



structure Gate (lo : Cot g) (R : Finset Primes) (Y : Lifting r) : Prop where
  low : lo.Low R
  hit (Z : Lifting r) (hu : q ∈ R → Z.Ur)
      (he : q ∉ R → q ≠ p → Z.profile = Y.profile) : lo.Hits Z
  change (h : q ∈ R) (Z : Lifting r) (hs : Z.Solid) (hv : Z.Strict) :
    ∃ hi mid, lo.Change hi mid ∧ hi.Hits Z

def plain {c : Set (Lifting r)} (chart : Nonempty (Chart g c)) : Cot g where
  chamber := c
  chartable := chart
  mark _ := 1
  gen := fun _ _ D _ _ => D.one_mem

variable {Y : Lifting r}

theorem open_gate (h : q ∉ R) (chart : Nonempty (Chart g Set.univ)) (hy : Y.Solid) :
    ∃ lo : Cot g, lo.Gate R Y :=
  ⟨plain chart, ⟨⟨Y, hy, Set.mem_univ _, one_ne_zero⟩, fun _ _ _ => Set.mem_univ _⟩,
    fun _ _ _ => ⟨Set.mem_univ _, one_ne_zero⟩, fun hh => False.elim (h hh)⟩

variable (away : g.Away)

include away in
theorem fixed_gate (h : q ∉ R) (hp : q ≠ p) (hr : ¬ r.ScalarI) (hy : Y.Solid) :
    ∃ lo : Cot g, lo.Gate R Y := by
  obtain ⟨f, hf, he⟩ := away.profile_select hy
  exact ⟨⟨_, away.profile hr hy, f, hf⟩,
    ⟨⟨Y, hy, rfl, (he Y).mpr rfl⟩, fun Z _ => (he Z).mp⟩,
    fun Z _ hh => ⟨hh h hp, (he Z).mpr (hh h hp)⟩,
    fun hh => False.elim (h hh)⟩



private theorem thin_marker (g : Gauge r) (s : ℤˣ) :
    ∃ f, g.Generates f ∧ (∀ Z, Z.StSign s → f Z ≠ 0) ∧
      (∀ Z, Z.St → f Z ≠ 0 → Z.StSign s) := by
  refine ⟨fun Z => Z.tr (frob q) + ((s.val : ℤ) : QL p) * ((q.val : QL p) + 1), ?_, ?_, ?_⟩
  · intro ι _ D z h
    have hconst := sample_ink D ((s.val : ℤ_[p]) * ((q.val : ℤ_[p]) + 1))
    simp only [map_mul, map_intCast, map_add, map_natCast, map_one] at hconst
    exact D.add_mem (g.traces_of_slice h _) hconst
  · rintro Z ⟨_, hz⟩
    dsimp only
    rw [hz, ← two_mul, ← Nat.cast_add_one]
    exact mul_ne_zero two_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr s.ne_zero)
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))
  · rintro Z ⟨t, ht⟩ ne
    have : t = s ∨ t = -s := by
      rcases Int.units_eq_one_or t with rfl|rfl <;>
        rcases Int.units_eq_one_or s with rfl|rfl <;> simp
    rcases this with rfl|rfl
    · exact ht
    · simp [ht.2] at ne

include away in
theorem switch_gate (h : q ∈ R) (hr : r.Ur) (hy : Y.Solid) (hy' : Y.Ur ∨ Y.St) :
    ∃ lo : Cot g, lo.Gate R Y := by
  obtain ⟨G, hG, u⟩ : ∃ G : Lifting r, G.Solid ∧ G.Ur := by
    rcases hy' with u|⟨_, h⟩
    · exact ⟨Y, hy, u⟩
    · obtain ⟨G, hG, _, u⟩ := away.interface hr hy h
      exact ⟨G, hG, u⟩
  refine ⟨plain (away.ur hr), ⟨⟨G, hG, u, one_ne_zero⟩, fun _ hu _ => hu h⟩,
    fun _ hu _ => ⟨hu h, one_ne_zero⟩, ?_⟩
  rintro _ Z hs ⟨⟨s, v⟩, nu⟩
  have chart := away.st hr hs v
  obtain ⟨f, hf, fn, fsel⟩ := away.st_select hr hs v nu
  obtain ⟨W, ws, wv, wu⟩ := away.interface hr hs v
  obtain ⟨t, ht, tn, tsel⟩ := thin_marker g s
  exact ⟨⟨_, chart, f, hf⟩, ⟨_, chart, t, ht⟩,
    ⟨⟨Z, hs, v, fn⟩, fsel, tsel,
      ⟨W, ⟨ws, wv, one_ne_zero⟩, ⟨_, wv⟩, wu⟩,
      ⟨W, ⟨ws, wu, tn W wv⟩, ⟨_, wv⟩, wu⟩,
      Z, hs, v, fn⟩, v, fn⟩

end Cot

variable {R L U : Finset Primes} {b : Gauges a S}

def Bed.Gate (lo : Bed b) (R : Finset Primes) (Y : Packet a) : Prop :=
  ∀ q, (lo q).Gate R (Y.here q.val)

variable {Z Y : Packet a}


theorem Zone.gate [Loom] (z : Zone a S R) (goal : Endpt R Y L) (solid : Y.Solid) :
    ∃ b : Gauges a S, ∃ lo : Bed b, lo.Gate R Y := by
  choose b hp ha using fun q : S => Loom.gauges z.prime (a.bar.here q.val)
  have (q : S) : ∃ l : Cot (b q), l.Gate R (Y.here q.val) := by
    have hy := solid.here q.val
    by_cases hqp : q.val = p
    · exact Cot.open_gate (hqp.symm ▸ z.notMem) (hp q hqp) hy
    by_cases hr : q.val ∈ R
    · refine Cot.switch_gate (ha q hqp) hr (z.switch _ hr) hy ?_
      by_cases hl : q.val ∈ L
      · exact Or.inr (goal.st _ hl).1
      · exact Or.inl (goal.ur _ hr hl)
    · exact Cot.fixed_gate (ha q hqp) hr hqp (z.fixed _ q.property hr hqp) hy
  choose lo hlo using this
  exact ⟨b, lo, hlo⟩


theorem Bed.Gate.cube {lo : Bed b} (gate : lo.Gate R Y) (z : Endpt R Z U)
    (profiles : ∀ q ∈ S, q ∉ R → q ≠ p → Z.profile q = Y.profile q) :
    ∃ C : Cube lo R U, (C.mix U none).Fits (actual S Z) ∧ (C.mix U none).marker Z ≠ 0 := by
  have (q : S) : ∃ hi mid, (q.val ∈ U → (lo q).Change hi mid) ∧
      (if q.val ∈ U then hi else lo q).Hits (Z.here q.val) := by
    by_cases hu : q.val ∈ U
    · obtain ⟨hi, mid, h, hz⟩ := (gate q).change (z.sub hu) (Z.here q.val)
        ((z.solid ⟨_, hu⟩).here q.val) (z.st _ hu)
      exact ⟨hi, mid, fun _ => h, by simpa only [ite_eq_left hu]⟩
    · exact ⟨lo q, lo q, fun h => False.elim (hu h), by
        rw [ite_eq_right hu]
        exact (gate q).hit _ (fun hr => z.ur _ hr hu) (profiles _ q.property)⟩
  choose hi mid hc hit using this
  let C : Cube lo R U := ⟨hi, mid, z.sub, fun q => (gate q).low, hc⟩
  have hz (q) : (C.mix U none q).Hits (Z.here q.val) := by simpa [Cube.mix, C] using hit q
  exact ⟨C, fun q => (hz q).1, (C.mix U none).mark_ne.mpr (fun q => (hz q).2)⟩


theorem standard [Loom] [Gear] : Standard where
  lift zone _ _ _ spring _ _ _ _ start detect goal solid good profiles := by
    obtain ⟨b, lo, gate⟩ := zone.gate goal solid
    obtain ⟨K⟩ := spring.calendar zone b
    
    obtain ⟨C, _, hit⟩ := gate.cube start profiles
    have light := (C.iff_light K (Finset.Subset.refl _)).mp
      (K.light start.sub detect hit)
    obtain ⟨D, fit, _⟩ := gate.cube goal (fun _ _ _ _ => rfl)
    have lit := (D.iff_light K (Finset.Subset.refl _)).mpr light
    exact lit.sun (D.safe (Finset.Subset.refl _) (by simp)) solid good fit

end
end OAI.NumberTheory.RankCircuits.XL.Patch
end
end

