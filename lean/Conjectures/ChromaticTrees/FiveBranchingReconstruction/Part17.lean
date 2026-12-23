import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part16

/- TrioWeight -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Coin
namespace Panel


variable (h : Panel G H k x y)
include h

lemma weighBCD (a : x.A = y.A) (e : x.E = y.E) :
    (x.B = y.B ∨ x.C = y.C ∨ x.D = y.D) ∨ (x.B.w = x.C.w ∧ x.B.w = x.D.w) := by
  have holdB (u0 : x.C.w ≠ x.B.w) (u1 : x.D.w ≠ x.B.w) : x.B = y.B := by
    have g := h.bags x.B.w
    simp only [byWeight,a,e,← h.w.b,← h.w.c,← h.w.d,assign_eq,
      assign_ne u0,assign_ne u1,add_zero,zero_add] at g
    apply Site.eq h.w.b
    apply Multiset.ext.mpr
    intro j
    have t := congrArg (Multiset.count j) g
    simp only [Multiset.count_add] at t
    omega
  have holdC (u0 : x.B.w ≠ x.C.w) (u1 : x.D.w ≠ x.C.w) : x.C = y.C := by
    have g := h.bags x.C.w
    simp only [byWeight,a,e,← h.w.b,← h.w.c,← h.w.d,assign_eq,
      assign_ne u0,assign_ne u1,add_zero,zero_add] at g
    apply Site.eq h.w.c
    apply Multiset.ext.mpr
    intro j
    have t := congrArg (Multiset.count j) g
    simp only [Multiset.count_add] at t
    omega
  have holdD (u0 : x.B.w ≠ x.D.w) (u1 : x.C.w ≠ x.D.w) : x.D = y.D := by
    have g := h.bags x.D.w
    simp only [byWeight,a,e,← h.w.b,← h.w.c,← h.w.d,assign_eq,
      assign_ne u0,assign_ne u1,add_zero,zero_add] at g
    apply Site.eq h.w.d
    apply Multiset.ext.mpr
    intro j
    have t := congrArg (Multiset.count j) g
    simp only [Multiset.count_add] at t
    omega
  by_cases u : x.B.w = x.C.w
  · by_cases v : x.B.w = x.D.w
    · exact Or.inr ⟨u,v⟩
    exact Or.inl (.inr (.inr (holdD v (by omega))))
  by_cases v : x.B.w = x.D.w
  · exact Or.inl (.inr (.inl (holdC u (by omega))))
  exact Or.inl (.inl (holdB (Ne.symm u) (Ne.symm v)))

lemma weighCDE (a : x.A = y.A) (b : x.B = y.B) :
    (x.C = y.C ∨ x.D = y.D ∨ x.E = y.E) ∨ (x.C.w = x.D.w ∧ x.C.w = x.E.w) := by
  have holdC (u0 : x.D.w ≠ x.C.w) (u1 : x.E.w ≠ x.C.w) : x.C = y.C := by
    have g := h.bags x.C.w
    simp only [byWeight,a,b,← h.w.c,← h.w.d,← h.w.e,assign_eq,
      assign_ne u0,assign_ne u1,add_zero,zero_add] at g
    apply Site.eq h.w.c
    apply Multiset.ext.mpr
    intro j
    have t := congrArg (Multiset.count j) g
    simp only [Multiset.count_add] at t
    omega
  have holdD (u0 : x.C.w ≠ x.D.w) (u1 : x.E.w ≠ x.D.w) : x.D = y.D := by
    have g := h.bags x.D.w
    simp only [byWeight,a,b,← h.w.c,← h.w.d,← h.w.e,assign_eq,
      assign_ne u0,assign_ne u1,add_zero,zero_add] at g
    apply Site.eq h.w.d
    apply Multiset.ext.mpr
    intro j
    have t := congrArg (Multiset.count j) g
    simp only [Multiset.count_add] at t
    omega
  have holdE (u0 : x.C.w ≠ x.E.w) (u1 : x.D.w ≠ x.E.w) : x.E = y.E := by
    have g := h.bags x.E.w
    simp only [byWeight,a,b,← h.w.c,← h.w.d,← h.w.e,assign_eq,
      assign_ne u0,assign_ne u1,add_zero,zero_add] at g
    apply Site.eq h.w.e
    apply Multiset.ext.mpr
    intro j
    have t := congrArg (Multiset.count j) g
    simp only [Multiset.count_add] at t
    omega
  by_cases u : x.C.w = x.D.w
  · by_cases v : x.C.w = x.E.w
    · exact Or.inr ⟨u,v⟩
    exact Or.inl (.inr (.inr (holdE v (by omega))))
  by_cases v : x.C.w = x.E.w
  · exact Or.inl (.inr (.inl (holdD u (by omega))))
  exact Or.inl (.inl (holdC (Ne.symm u) (Ne.symm v)))

lemma weighACE (b : x.B = y.B) (d : x.D = y.D) :
    (x.A = y.A ∨ x.C = y.C ∨ x.E = y.E) ∨ (x.A.w = x.C.w ∧ x.A.w = x.E.w) := by
  have holdA (u0 : x.C.w ≠ x.A.w) (u1 : x.E.w ≠ x.A.w) : x.A = y.A := by
    have g := h.bags x.A.w
    simp only [byWeight,b,d,← h.w.a,← h.w.c,← h.w.e,assign_eq,
      assign_ne u0,assign_ne u1,add_zero,zero_add] at g
    apply Site.eq h.w.a
    apply Multiset.ext.mpr
    intro j
    have t := congrArg (Multiset.count j) g
    simp only [Multiset.count_add] at t
    omega
  have holdC (u0 : x.A.w ≠ x.C.w) (u1 : x.E.w ≠ x.C.w) : x.C = y.C := by
    have g := h.bags x.C.w
    simp only [byWeight,b,d,← h.w.a,← h.w.c,← h.w.e,assign_eq,
      assign_ne u0,assign_ne u1,add_zero,zero_add] at g
    apply Site.eq h.w.c
    apply Multiset.ext.mpr
    intro j
    have t := congrArg (Multiset.count j) g
    simp only [Multiset.count_add] at t
    omega
  have holdE (u0 : x.A.w ≠ x.E.w) (u1 : x.C.w ≠ x.E.w) : x.E = y.E := by
    have g := h.bags x.E.w
    simp only [byWeight,b,d,← h.w.a,← h.w.c,← h.w.e,assign_eq,
      assign_ne u0,assign_ne u1,add_zero,zero_add] at g
    apply Site.eq h.w.e
    apply Multiset.ext.mpr
    intro j
    have t := congrArg (Multiset.count j) g
    simp only [Multiset.count_add] at t
    omega
  by_cases u : x.A.w = x.C.w
  · by_cases v : x.A.w = x.E.w
    · exact Or.inr ⟨u,v⟩
    exact Or.inl (.inr (.inr (holdE v (by omega))))
  by_cases v : x.A.w = x.E.w
  · exact Or.inl (.inr (.inl (holdC u (by omega))))
  exact Or.inl (.inl (holdA (Ne.symm u) (Ne.symm v)))

lemma weighBCE (a : x.A = y.A) (d : x.D = y.D) :
    (x.B = y.B ∨ x.C = y.C ∨ x.E = y.E) ∨ (x.B.w = x.C.w ∧ x.B.w = x.E.w) := by
  have holdB (u0 : x.C.w ≠ x.B.w) (u1 : x.E.w ≠ x.B.w) : x.B = y.B := by
    have g := h.bags x.B.w
    simp only [byWeight,a,d,← h.w.b,← h.w.c,← h.w.e,assign_eq,
      assign_ne u0,assign_ne u1,add_zero,zero_add] at g
    apply Site.eq h.w.b
    apply Multiset.ext.mpr
    intro j
    have t := congrArg (Multiset.count j) g
    simp only [Multiset.count_add] at t
    omega
  have holdC (u0 : x.B.w ≠ x.C.w) (u1 : x.E.w ≠ x.C.w) : x.C = y.C := by
    have g := h.bags x.C.w
    simp only [byWeight,a,d,← h.w.b,← h.w.c,← h.w.e,assign_eq,
      assign_ne u0,assign_ne u1,add_zero,zero_add] at g
    apply Site.eq h.w.c
    apply Multiset.ext.mpr
    intro j
    have t := congrArg (Multiset.count j) g
    simp only [Multiset.count_add] at t
    omega
  have holdE (u0 : x.B.w ≠ x.E.w) (u1 : x.C.w ≠ x.E.w) : x.E = y.E := by
    have g := h.bags x.E.w
    simp only [byWeight,a,d,← h.w.b,← h.w.c,← h.w.e,assign_eq,
      assign_ne u0,assign_ne u1,add_zero,zero_add] at g
    apply Site.eq h.w.e
    apply Multiset.ext.mpr
    intro j
    have t := congrArg (Multiset.count j) g
    simp only [Multiset.count_add] at t
    omega
  by_cases u : x.B.w = x.C.w
  · by_cases v : x.B.w = x.E.w
    · exact Or.inr ⟨u,v⟩
    exact Or.inl (.inr (.inr (holdE v (by omega))))
  by_cases v : x.B.w = x.E.w
  · exact Or.inl (.inr (.inl (holdC u (by omega))))
  exact Or.inl (.inl (holdB (Ne.symm u) (Ne.symm v)))

lemma weighADE (b : x.B = y.B) (c : x.C = y.C) :
    (x.A = y.A ∨ x.D = y.D ∨ x.E = y.E) ∨ (x.A.w = x.D.w ∧ x.A.w = x.E.w) := by
  have holdA (u0 : x.D.w ≠ x.A.w) (u1 : x.E.w ≠ x.A.w) : x.A = y.A := by
    have g := h.bags x.A.w
    simp only [byWeight,b,c,← h.w.a,← h.w.d,← h.w.e,assign_eq,
      assign_ne u0,assign_ne u1,add_zero,zero_add] at g
    apply Site.eq h.w.a
    apply Multiset.ext.mpr
    intro j
    have t := congrArg (Multiset.count j) g
    simp only [Multiset.count_add] at t
    omega
  have holdD (u0 : x.A.w ≠ x.D.w) (u1 : x.E.w ≠ x.D.w) : x.D = y.D := by
    have g := h.bags x.D.w
    simp only [byWeight,b,c,← h.w.a,← h.w.d,← h.w.e,assign_eq,
      assign_ne u0,assign_ne u1,add_zero,zero_add] at g
    apply Site.eq h.w.d
    apply Multiset.ext.mpr
    intro j
    have t := congrArg (Multiset.count j) g
    simp only [Multiset.count_add] at t
    omega
  have holdE (u0 : x.A.w ≠ x.E.w) (u1 : x.D.w ≠ x.E.w) : x.E = y.E := by
    have g := h.bags x.E.w
    simp only [byWeight,b,c,← h.w.a,← h.w.d,← h.w.e,assign_eq,
      assign_ne u0,assign_ne u1,add_zero,zero_add] at g
    apply Site.eq h.w.e
    apply Multiset.ext.mpr
    intro j
    have t := congrArg (Multiset.count j) g
    simp only [Multiset.count_add] at t
    omega
  by_cases u : x.A.w = x.D.w
  · by_cases v : x.A.w = x.E.w
    · exact Or.inr ⟨u,v⟩
    exact Or.inl (.inr (.inr (holdE v (by omega))))
  by_cases v : x.A.w = x.E.w
  · exact Or.inl (.inr (.inl (holdD u (by omega))))
  exact Or.inl (.inl (holdA (Ne.symm u) (Ne.symm v)))

lemma weighABD (c : x.C = y.C) (e : x.E = y.E) :
    (x.A = y.A ∨ x.B = y.B ∨ x.D = y.D) ∨ (x.A.w = x.B.w ∧ x.A.w = x.D.w) := by
  have holdA (u0 : x.B.w ≠ x.A.w) (u1 : x.D.w ≠ x.A.w) : x.A = y.A := by
    have g := h.bags x.A.w
    simp only [byWeight,c,e,← h.w.a,← h.w.b,← h.w.d,assign_eq,
      assign_ne u0,assign_ne u1,add_zero,zero_add] at g
    apply Site.eq h.w.a
    apply Multiset.ext.mpr
    intro j
    have t := congrArg (Multiset.count j) g
    simp only [Multiset.count_add] at t
    omega
  have holdB (u0 : x.A.w ≠ x.B.w) (u1 : x.D.w ≠ x.B.w) : x.B = y.B := by
    have g := h.bags x.B.w
    simp only [byWeight,c,e,← h.w.a,← h.w.b,← h.w.d,assign_eq,
      assign_ne u0,assign_ne u1,add_zero,zero_add] at g
    apply Site.eq h.w.b
    apply Multiset.ext.mpr
    intro j
    have t := congrArg (Multiset.count j) g
    simp only [Multiset.count_add] at t
    omega
  have holdD (u0 : x.A.w ≠ x.D.w) (u1 : x.B.w ≠ x.D.w) : x.D = y.D := by
    have g := h.bags x.D.w
    simp only [byWeight,c,e,← h.w.a,← h.w.b,← h.w.d,assign_eq,
      assign_ne u0,assign_ne u1,add_zero,zero_add] at g
    apply Site.eq h.w.d
    apply Multiset.ext.mpr
    intro j
    have t := congrArg (Multiset.count j) g
    simp only [Multiset.count_add] at t
    omega
  by_cases u : x.A.w = x.B.w
  · by_cases v : x.A.w = x.D.w
    · exact Or.inr ⟨u,v⟩
    exact Or.inl (.inr (.inr (holdD v (by omega))))
  by_cases v : x.A.w = x.D.w
  · exact Or.inl (.inr (.inl (holdB u (by omega))))
  exact Or.inl (.inl (holdA (Ne.symm u) (Ne.symm v)))

lemma flipBCD (a : x.A = y.E) (e : x.E = y.A) :
    (x.B = y.B ∨ x.C = y.C ∨ x.D = y.D) ∨ (x.B.w = x.C.w ∧ x.B.w = x.D.w) := by
  have holdB (u0 : x.C.w ≠ x.B.w) (u1 : x.D.w ≠ x.B.w) : x.B = y.B := by
    have g := h.bags x.B.w
    simp only [byWeight,a,e,← h.w.b,← h.w.c,← h.w.d,assign_eq,
      assign_ne u0,assign_ne u1,add_zero,zero_add] at g
    apply Site.eq h.w.b
    apply Multiset.ext.mpr
    intro j
    have t := congrArg (Multiset.count j) g
    simp only [Multiset.count_add] at t
    omega
  have holdC (u0 : x.B.w ≠ x.C.w) (u1 : x.D.w ≠ x.C.w) : x.C = y.C := by
    have g := h.bags x.C.w
    simp only [byWeight,a,e,← h.w.b,← h.w.c,← h.w.d,assign_eq,
      assign_ne u0,assign_ne u1,add_zero,zero_add] at g
    apply Site.eq h.w.c
    apply Multiset.ext.mpr
    intro j
    have t := congrArg (Multiset.count j) g
    simp only [Multiset.count_add] at t
    omega
  have holdD (u0 : x.B.w ≠ x.D.w) (u1 : x.C.w ≠ x.D.w) : x.D = y.D := by
    have g := h.bags x.D.w
    simp only [byWeight,a,e,← h.w.b,← h.w.c,← h.w.d,assign_eq,
      assign_ne u0,assign_ne u1,add_zero,zero_add] at g
    apply Site.eq h.w.d
    apply Multiset.ext.mpr
    intro j
    have t := congrArg (Multiset.count j) g
    simp only [Multiset.count_add] at t
    omega
  by_cases u : x.B.w = x.C.w
  · by_cases v : x.B.w = x.D.w
    · exact Or.inr ⟨u,v⟩
    exact Or.inl (.inr (.inr (holdD v (by omega))))
  by_cases v : x.B.w = x.D.w
  · exact Or.inl (.inr (.inl (holdC u (by omega))))
  exact Or.inl (.inl (holdB (Ne.symm u) (Ne.symm v)))

end Panel

end Atlas
end LeafSplit
end

/- Tunnel -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Avenue
open Patch

open Dial


lemma fare_reduced {L : Block} (m : TwigTree.good L) {p : ℕ} (h : 0 < p) (d : ℕ) :
    fare U d p L * (1-U) * U^d =
      (1-U)^L.card * (base L * ((U^p)⁻¹-U⁻¹)) := by
  obtain _|p := p
  · omega
  rw [fare,mul_right_comm _ _ (1-U),geo_identity,Nat.add_sub_cancel,
    Dial.base,level_steps,pow_add,pow_succ]
  have a := steps_ne (u:=U) pin_free m
  have b : U ≠ 0 := pin_ne
  have c : 1-U ≠ 0 := pin_free.one
  field_simp
  <;> ring

lemma inside_reverse (u : K) (x : Plan) : inside u x.reverse = inside u x := by
  simp only [inside,Plan.reverse]
  rw [show x.C.L+x.B.L+x.A.L=x.A.L+x.B.L+x.C.L by ac_rfl,
    show x.E.L+x.D.L+x.C.L=x.C.L+x.D.L+x.E.L by ac_rfl,
    Nat.add_comm x.q x.p,Nat.add_comm x.s x.r]
  abel

lemma near_inner (u : K) (a : x.p = x.s) :
    coeff x.p (inside u x) =
      fare u x.p x.q (x.A.L+x.B.L) + fare u x.p x.r (x.E.L+x.D.L) := by
  have r := x.hr
  have q := x.hq
  simp (disch := omega) only [inside,map_add,← a,Beacon.low,add_zero,Beacon.first Site.to_good]

lemma paired_deep (b : x.A.w+x.B.w = x.E.w+x.D.w) :
    coeff (x.A.w+x.B.w) (deep U x) =
      chase U x.A x.B x.p x.q + chase U x.E x.D x.s x.r := by
  rw [deep_low x U le_rfl b.le,b,assign_eq,assign_eq]

lemma inv_powers {q r : ℕ} (h : q ≠ r) : (U^q)⁻¹ ≠ (U^r)⁻¹ := by
  intro v
  have a := Tip.degree (K:=ℚ) q
  have e := inv_injective v
  unfold U at e
  rw [e] at a
  have z := a.index (Tip.degree r) one_ne_zero one_ne_zero
  omega

lemma two_tests {p q : ℕ} (h : p ≠ q)
    {a b v w : FieldU}
    (r : a*((U^p)⁻¹-1)+b*((U^q)⁻¹-1) = v*((U^p)⁻¹-1)+w*((U^q)⁻¹-1))
    (s : a*((U^p)⁻¹-U⁻¹)+b*((U^q)⁻¹-U⁻¹) =
        v*((U^p)⁻¹-U⁻¹)+w*((U^q)⁻¹-U⁻¹)) : a = v ∧ b = w := by
  have t : a+b = v+w := by
    have z : U⁻¹-1 ≠ 0 := by simpa only [pow_one,U] using inc_nonzero (K:=ℚ) Nat.zero_lt_one
    apply mul_right_cancel₀ z
    linear_combination r-s
  have u : a = v := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (inv_powers h))
    linear_combination r-((U^q)⁻¹-1)*t
  rw [u] at t
  exact ⟨u,add_left_cancel t⟩
end Avenue


end Atlas
end LeafSplit
end

/- CrossBeam -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Coin
namespace Panel

open Avenue Patch Dial

variable (h : Panel G H .path x y)
include h


lemma frame (a : x.A.w = x.E.w) (p : x.p = x.s) : EqualEnds x y :=
  ⟨h.w,a,h.j.p,p,p.trans h.j.s⟩

lemma left_union (r : rind U x = rind U y) (f : x.A.w+x.B.w < x.E.w+x.D.w) :
    x.A.L+x.B.L = y.A.L+y.B.L := by
  have e := congrArg (coeff (x.A.w+x.B.w)) (deep_read h.t pin_free pin_ne r)
  have g := f
  rw [h.w.a,h.w.b,h.w.e,h.w.d] at g
  rw [deep_first _ f,h.w.a,h.w.b,deep_first _ g,h.j.p,h.j.q] at e
  exact chase_inj y.p y.hq e

lemma left_fixed (a : x.A = y.A) (e : x.E = y.E) (f : x.A.w+x.B.w < x.E.w+x.D.w) :
    x.B = y.B := by
  have v := h.left_union (rind_eq U a e h.j.p h.j.s) f
  rw [a] at v
  exact Site.eq h.w.b (add_left_cancel v)

lemma side_balance (f : x.A.w+x.B.w = x.E.w+x.D.w) :
    y.A.w+y.B.w = y.E.w+y.D.w :=
  by rw [← h.w.a,← h.w.b,← h.w.d,← h.w.e]; exact f

lemma beam (p : x.p = x.s) (r : rind U x = rind U y)
    (f : x.A.w+x.B.w = x.E.w+x.D.w) :
    base (x.A.L+x.B.L) * ((U^x.q)⁻¹-1) + base (x.E.L+x.D.L) * ((U^x.r)⁻¹-1) =
    base (y.A.L+y.B.L) * ((U^x.q)⁻¹-1) + base (y.E.L+y.D.L) * ((U^x.r)⁻¹-1) := by
  have e := congrArg (coeff (x.A.w+x.B.w)) (deep_read h.t pin_free pin_ne r)
  rw [paired_deep f,h.w.a,h.w.b,paired_deep (h.side_balance f),
    chase_fact,chase_fact,chase_fact,chase_fact,← h.j.p,← h.j.q,← h.j.r,← h.j.s,← p] at e
  apply mul_left_cancel₀ (inv_ne_zero (pow_ne_zero x.p (pin_ne (K:=ℚ))))
  unfold U at *
  linear_combination e

lemma shares (p : x.p = x.s) (r : EndsSame x y) : inside U x = inside U y := by
  rcases r with ⟨a,e⟩|⟨a,e⟩
  · exact inner h.t ⟨⟨h.j.p,fun _ => congrArg Site.L a⟩,
      ⟨h.j.s,fun _ => congrArg Site.L e⟩⟩ pin_free pin_ne
  have v : Margins x y.reverse := ⟨⟨p.trans h.j.s,fun _ => congrArg Site.L a⟩,
    ⟨p.symm.trans h.j.p,fun _ => congrArg Site.L e⟩⟩
  exact (inner h.t.turn.reverse.turn v pin_free pin_ne).trans (inside_reverse _ _)

lemma shaft (p : x.p = x.s) (r : EndsSame x y)
    (f : x.A.w+x.B.w = x.E.w+x.D.w) :
    base (x.A.L+x.B.L) * ((U^x.q)⁻¹-U⁻¹) + base (x.E.L+x.D.L) * ((U^x.r)⁻¹-U⁻¹) =
    base (y.A.L+y.B.L) * ((U^x.q)⁻¹-U⁻¹) + base (y.E.L+y.D.L) * ((U^x.r)⁻¹-U⁻¹) := by
  have e := congrArg (fun v => coeff x.p v * (1-U) * U^x.p) (h.shares p r)
  have m : y.p = y.s := h.j.p.symm.trans (p.trans h.j.s)
  rw [near_inner U p,h.j.p,near_inner U m,← h.j.p,← h.j.q,← h.j.r] at e
  simp only [add_mul,fare_reduced Site.to_good x.hq,fare_reduced Site.to_good x.hr] at e
  have a : (x.A.L+x.B.L).card = (x.E.L+x.D.L).card := by
    rw [Multiset.card_add,Multiset.card_add]
    change x.A.m+x.B.m = x.E.m+x.D.m
    rw [h.t.row.fst,h.t.row.last,h.t.row.mid.1,h.t.row.mid.2.2]
    omega
  have b : (x.A.L+x.B.L).card = (y.A.L+y.B.L).card := by
    rw [Multiset.card_add,Multiset.card_add]
    change x.A.m+x.B.m = y.A.m+y.B.m
    rw [h.t.row.fst,h.t.col.fst,h.t.row.mid.1,h.t.col.mid.1,h.w.a,h.w.b]
  have d : (x.E.L+x.D.L).card = (y.E.L+y.D.L).card := by
    rw [Multiset.card_add,Multiset.card_add]
    change x.E.m+x.D.m = y.E.m+y.D.m
    rw [h.t.row.last,h.t.col.last,h.t.row.mid.2.2,h.t.col.mid.2.2,h.w.e,h.w.d]
  rw [← b,← d,← a,← mul_add,← mul_add] at e
  exact mul_left_cancel₀ (pow_ne_zero _ (show 1-U ≠ 0 from pin_free.one)) e

end Panel

end Atlas
end LeafSplit
end

/- BeamEnds -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Coin
namespace Panel

open Avenue Patch Dial

variable (h : Panel G H .path x y)
include h


lemma extract_center (g : (x.A.L+x.B.L)+(x.E.L+x.D.L) = (y.A.L+y.B.L)+(y.E.L+y.D.L)) :
    x.C = y.C := by
  have s := h.t.arms
  apply Site.eq h.w.c
  apply Multiset.ext.mpr
  intro i
  have d := congrArg (Multiset.count i) s
  have e := congrArg (Multiset.count i) g
  simp only [Plan.arms,Multiset.count_add] at d e
  omega

lemma bySides (p : x.p = x.s) (e : EndsSame x y) (c : x.C = y.C)
    {u z : K} (g : OpenAt u z) (b : x.B.w = x.D.w) :
    intens u z x.B (x.p ::ₘ x.q ::ₘ 0) + intens u z x.D (x.r ::ₘ x.s ::ₘ 0) =
    intens u z y.B (x.p ::ₘ x.q ::ₘ 0) + intens u z y.D (x.r ::ₘ x.s ::ₘ 0) := by
  let m : Mask := ⟨false,true,false,true,false⟩
  have j : Allowed m x x.B.w := ⟨by simp [m],fun _ => le_rfl,by simp [m],
    fun _ => b.le,by simp [m]⟩
  have s : board (onset u z) x .path m = board (onset u z) y .path m := by
    rcases e with ⟨a,e⟩|⟨a,e⟩
    · exact h.keep _ (by simp [Known,m,a,c,e])
    simp only [board,m,Coin.mix,wing,Coin.rest,colors,seats,links,hold,ite_true,
      Bool.false_eq_true,ite_false,mul_zero,zero_mul,add_zero,← h.j.p,← h.j.q,← h.j.r,← h.j.s,p,a,e,c]
    ring
  have w := g.read h.t j (h.issue j) s
  simp only [Coin.response,Coin.mass,Coin.watch,Coin.listen,Coin.weights,shades,seats,m,
    Bool.false_eq_true,ite_true,ite_false,add_zero,zero_add,← h.j.p,← h.j.q,← h.j.r,← h.j.s,
    ← h.w.b,← h.w.d,b,assign_eq] at w
  exact w

lemma unpaired (p : x.p = x.s) (q : x.q ≠ x.r) (e : EndsSame x y)
    (b : x.B.w = x.D.w) (c : x.C = y.C) : x.B = y.B ∧ x.D = y.D := by
  have v : x.B.L+x.D.L = y.B.L+y.D.L := by
    apply Multiset.ext.mpr
    intro i
    have s := congrArg (Multiset.count i) h.t.arms
    rcases e with ⟨a,e⟩|⟨a,e⟩ <;>
      simp only [Plan.arms,Multiset.count_add,a,e,c] at s ⊢ <;> omega
  rcases Gauge.paired (Gauge.two_roads x.hp x.hq) (Gauge.two_roads x.hr x.hs) h.w.b h.w.d
      v b (h.bySides p e c Gauge.valid b) with w|⟨_,_,r⟩
  · exact w
  have z := Gauge.roads r
  omega

lemma separate_sides (a : x.A.w = x.E.w) (p : x.p = x.s)
    (b : x.B.w = x.D.w) (q : x.q ≠ x.r) (e : EndsSame x y) : Nonempty (G ≃g H) := by
  have u : x.A.w+x.B.w = x.E.w+x.D.w := by rw [a,b]
  have r := (h.frame a p).packet e
  obtain ⟨s,t⟩ := two_tests q (h.beam p r u) (h.shaft p e u)
  have i := base_unique Site.to_good Site.to_good s
  have j := base_unique Site.to_good Site.to_good t
  have c := h.extract_center (by rw [i,j])
  obtain ⟨v,w⟩ := h.unpaired p q e b c
  exact h.checkAE Gauge.clear v c w

end Panel

end Atlas
end LeafSplit
end

/- ThreeArms -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Coin
namespace Panel


lemma pathBCD_observe (h : Panel G H .path x y)
    (a : x.A = y.A) (e : x.E = y.E)
    (t : x.B.w = x.C.w) (r : x.B.w = x.D.w) {u z : K} (g : OpenAt u z) :
    intens u z x.B (x.p ::ₘ x.q ::ₘ 0) + intens u z x.C (x.q ::ₘ x.r ::ₘ 0) + intens u z x.D (x.r ::ₘ x.s ::ₘ 0) =
    intens u z y.B (x.p ::ₘ x.q ::ₘ 0) + intens u z y.C (x.q ::ₘ x.r ::ₘ 0) + intens u z y.D (x.r ::ₘ x.s ::ₘ 0) := by
  let m : Mask := ⟨false,true,true,true,false⟩
  have o : Known x y m := by simp [Known,m,a,e]
  have j : Allowed m x x.B.w :=
    ⟨by simp [m],fun _ => le_rfl,fun _ => t.le,fun _ => r.le,by simp [m]⟩
  have a := h.read g o j
  simp only [Coin.response,Coin.mass,Coin.watch,Coin.listen,Coin.weights,shades,seats,m,
    Bool.false_eq_true,ite_true,ite_false,add_zero,zero_add,← h.j.p,← h.j.q,← h.j.r,← h.j.s,
    ← h.w.b,← h.w.c,← h.w.d,← t,← r,assign_eq] at a
  exact a

lemma pathBCD (h : Panel G H .path x y)
    (a : x.A = y.A) (e : x.E = y.E)
    (t : x.B.w = x.C.w) (r : x.B.w = x.D.w) :
    Triad x.B x.C x.D y.B y.C y.D
      (x.p ::ₘ x.q ::ₘ 0) (x.q ::ₘ x.r ::ₘ 0) (x.r ::ₘ x.s ::ₘ 0) :=
  fun i => h.pathBCD_observe a e t r (Gleam.Probe.valid i)

lemma pathCDE_observe (h : Panel G H .path x y)
    (a : x.A = y.A) (b : x.B = y.B)
    (t : x.C.w = x.D.w) (r : x.C.w = x.E.w) {u z : K} (g : OpenAt u z) :
    intens u z x.C (x.q ::ₘ x.r ::ₘ 0) + intens u z x.D (x.r ::ₘ x.s ::ₘ 0) + intens u z x.E (x.s ::ₘ 0) =
    intens u z y.C (x.q ::ₘ x.r ::ₘ 0) + intens u z y.D (x.r ::ₘ x.s ::ₘ 0) + intens u z y.E (x.s ::ₘ 0) := by
  let m : Mask := ⟨false,false,true,true,true⟩
  have o : Known x y m := by simp [Known,m,a,b]
  have j : Allowed m x x.C.w :=
    ⟨by simp [m],by simp [m],fun _ => le_rfl,fun _ => t.le,fun _ => r.le⟩
  have a := h.read g o j
  simp only [Coin.response,Coin.mass,Coin.watch,Coin.listen,Coin.weights,shades,seats,m,
    Bool.false_eq_true,ite_true,ite_false,add_zero,zero_add,← h.j.p,← h.j.q,← h.j.r,← h.j.s,
    ← h.w.c,← h.w.d,← h.w.e,← t,← r,assign_eq] at a
  exact a

lemma pathCDE (h : Panel G H .path x y)
    (a : x.A = y.A) (b : x.B = y.B)
    (t : x.C.w = x.D.w) (r : x.C.w = x.E.w) :
    Triad x.C x.D x.E y.C y.D y.E
      (x.q ::ₘ x.r ::ₘ 0) (x.r ::ₘ x.s ::ₘ 0) (x.s ::ₘ 0) :=
  fun i => h.pathCDE_observe a b t r (Gleam.Probe.valid i)

lemma pathACE_observe (h : Panel G H .path x y)
    (b : x.B = y.B) (d : x.D = y.D)
    (t : x.A.w = x.C.w) (r : x.A.w = x.E.w) {u z : K} (g : OpenAt u z) :
    intens u z x.A (x.p ::ₘ 0) + intens u z x.C (x.q ::ₘ x.r ::ₘ 0) + intens u z x.E (x.s ::ₘ 0) =
    intens u z y.A (x.p ::ₘ 0) + intens u z y.C (x.q ::ₘ x.r ::ₘ 0) + intens u z y.E (x.s ::ₘ 0) := by
  let m : Mask := ⟨true,false,true,false,true⟩
  have o : Known x y m := by simp [Known,m,b,d]
  have j : Allowed m x x.A.w :=
    ⟨fun _ => le_rfl,by simp [m],fun _ => t.le,by simp [m],fun _ => r.le⟩
  have a := h.read g o j
  simp only [Coin.response,Coin.mass,Coin.watch,Coin.listen,Coin.weights,shades,seats,m,
    Bool.false_eq_true,ite_true,ite_false,add_zero,zero_add,← h.j.p,← h.j.q,← h.j.r,← h.j.s,
    ← h.w.a,← h.w.c,← h.w.e,← t,← r,assign_eq] at a
  exact a

lemma pathACE (h : Panel G H .path x y)
    (b : x.B = y.B) (d : x.D = y.D)
    (t : x.A.w = x.C.w) (r : x.A.w = x.E.w) :
    Triad x.A x.C x.E y.A y.C y.E
      (x.p ::ₘ 0) (x.q ::ₘ x.r ::ₘ 0) (x.s ::ₘ 0) :=
  fun i => h.pathACE_observe b d t r (Gleam.Probe.valid i)

end Panel

end Atlas
end LeafSplit
end

/- PathRows -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Coin
namespace Panel

open Avenue Patch Dial

variable (h : Panel G H .path x y)
include h


open Gauge

lemma complete_left (a : x.A = y.A) (b : x.B = y.B) : Nonempty (G ≃g H) := by
  apply h.byLeft a b
  rcases h.weighCDE a b with r|⟨t,u⟩
  · exact r
  have v := (h.pathCDE a b t u).cycle.cycle
  exact Or.inr (.inr (Site.eq h.w.e (v.short (one_road x.hs) (two_roads x.hq x.hr)
    (two_roads x.hr x.hs) (by simp) (by simp))))

lemma complete_middle (b : x.B = y.B) (d : x.D = y.D) (p : x.p = x.s) :
    Nonempty (G ≃g H) := by
  apply h.byMiddle b d
  rcases h.weighACE b d with r|⟨t,u⟩
  · exact r
  have v := (h.pathACE b d t u).cycle
  apply Or.inr
  apply Or.inl
  apply Site.eq h.w.c
  by_cases f : x.q = x.p
  · apply v.peak (two_roads x.hq x.hr) (one_road x.hs) (one_road x.hp) x.hr
    all_goals simp only [Multiset.count_cons,Multiset.count_zero,ite_true]; split_ifs <;> omega
  apply v.peak (two_roads x.hq x.hr) (one_road x.hs) (one_road x.hp) x.hq
  all_goals simp only [Multiset.count_cons,Multiset.count_zero,ite_true]; split_ifs <;> omega

lemma small_gap (a : x.A = y.A) (e : x.E = y.E)
    (f : x.B.w = x.C.w) (b : x.B.w = x.D.w)
    (p : x.p < x.s) : Nonempty (G ≃g H) := by
  apply h.byEnds a e
  rcases eq_or_lt_of_le (show 1 ≤ x.q from x.hq) with q|q
  · have v := (h.pathBCD a e f b).cycle.cycle
    have pos := x.hp
    apply Or.inr
    apply Or.inr
    apply Site.eq h.w.d
    apply v.peak (two_roads x.hr x.hs) (two_roads x.hp x.hq) (two_roads x.hq x.hr) x.hs
    all_goals simp only [Multiset.count_cons,Multiset.count_zero,ite_true]; split_ifs <;> omega
  exact Or.inl (h.fix_close a e p q)

omit h in
lemma one_length {s t : Site} (m : s.m = 1) (n : t.m = 1)
    (a : s.size = t.size) : s.L = t.L := by
  obtain ⟨i,u⟩ := Multiset.card_eq_one.mp m
  obtain ⟨j,v⟩ := Multiset.card_eq_one.mp n
  simp only [Site.size,u,v,Multiset.sum_singleton] at a
  rw [u,v,a]

lemma tiny_center (a : x.A = y.A) (e : x.E = y.E)
    (m : x.A.w = x.E.w) (b : x.B.w = x.D.w) (u : x.C.w = 1) : x.C = y.C := by
  have v := Avenue.same_center h.t h.w (by rw [m,b]) (middle_reads h.t a e h.j.p h.j.s)
    (by rw [h.j.p,h.j.s])
  exact Site.eq h.w.c (one_length (h.t.row.mid.2.1.trans u)
    (h.t.col.mid.2.1.trans (h.w.c.symm.trans u)) v)

end Panel

end Atlas
end LeafSplit
end

/- NextSide -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Avenue
open Patch

open Dial


def sideBase (x : Plan) := base (x.A.L+x.B.L)
def sideDer (x : Plan) := derivative (x.A.L+x.B.L)
def residue (x : Plan) := sideBase x * base x.E.L + sideBase x.reverse * base x.A.L

def differenceRate (x : Plan) :=
  -(sideDer x + sideDer x.reverse) + assign 1 x.A.w (residue x * ((U^x.p)⁻¹-1))

set_option maxHeartbeats 3600000 in
lemma deep_second (a : x.A.w = x.E.w) (b : x.B.w = x.D.w)
    (c : 1 < x.C.w) (p : x.p = x.s) (q : x.q = x.r) :
    coeff (x.A.w+x.B.w+1) (deep U x) =
      differenceRate x * ((U^x.p)⁻¹*((U^x.q)⁻¹-1)) := by
  have g := x.A.pos
  have m := x.B.pos
  have y : X^(x.A.w+x.E.w) *
      ((disc U x.A.L)⁻¹*(disc U x.E.L)⁻¹*(dist U x.p-1)*(dist U x.s-1)) =
      strike U x.A x.p * strike U x.E x.s := by
    rw [pow_add,strike,strike]
    ring
  have f : coeff (x.A.w+x.B.w+1) (follow U x.E x.D x.s x.r) =
      -derivative (x.E.L+x.D.L) * ((U^x.s)⁻¹*((U^x.r)⁻¹-1)) := by
    rw [a,b,second_step]
  rw [deep,path_drop,y,rind,one_add_mul,mul_add,mul_one]
  simp (disch := omega) only [map_add,map_sub,above,add_zero,second_step,f]
  simp (disch := omega) only [Patch.next,map_mul,base_at,map_sub,Patch.dist,constantCoeff_C,map_one,
    differenceRate,sideDer,residue,sideBase,Plan.reverse,base_add,← p,← q]
  by_cases v : x.A.w = 1
  · simp (disch := omega) only [assign,ite_eq_left]
    ring
  simp (disch := omega) only [assign,ite_eq_right]
  ring
end Avenue


end Atlas
end LeafSplit
end

/- Slip -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Dial

variable {L M A₁ A₂ B₁ B₂ : Block} {j d : ℕ}


lemma transfer {i : ℤ} {v : ℚ} (m : TwigTree.good L) (n : TwigTree.good M)
    (e : Tip (base L - base M) i v) (g : v ≠ 0) :
    Tip (derivative L - derivative M) i v := by
  have r : L ≠ M := by
    rintro rfl
    exact e.ne g (sub_self _)
  obtain ⟨j,h⟩ := first_of_ne r
  have b := base_delta m n h.prev
  have w := e.index b g h.coef
  subst i
  rw [e.unique b]
  exact velocity.delta m n h.prev

lemma compensated (m : TwigTree.good A₁) (n : TwigTree.good A₂)
    (k : TwigTree.good B₁) (l : TwigTree.good B₂)
    (r : base A₁ + base A₂ = base B₁ + base B₂)
    {p q : FieldU} (g : Tip p 0 1) (h : Tip q 0 1)
    (z : 0 < d)
    (e : (derivative A₁ + derivative A₂ - (derivative B₁ + derivative B₂)) * p =
     (base A₁ * base A₂ - base B₁ * base B₂) * q * ((U^d)⁻¹-1)) :
    A₁+A₂ = B₁+B₂ := by
  by_cases a : A₁ = B₁
  · rw [a] at r ⊢
    rw [base_unique n l (add_left_cancel r)]
  by_cases b : A₂ = B₁
  · rw [b,add_comm] at r ⊢
    rw [base_unique m l (add_left_cancel r)]
  obtain ⟨i,u⟩ := first_of_ne a
  obtain ⟨j,v⟩ := first_of_ne b
  have w := (base_delta m k u.prev).times (base_delta n k v.prev)
  have y : (base A₁ - base B₁) * (base A₂ - base B₁) =
      base A₁ * base A₂ - base B₁ * base B₂ := by linear_combination -base B₁*r
  rw [y] at w
  have f := (w.mul h).times (Avenue.shift_spot z)
  rw [← e,mul_one,mul_one] at f
  rw [← base_add,← base_add] at w
  have ne : inc A₁ B₁ i * inc A₂ B₁ j ≠ 0 := mul_ne_zero u.coef v.coef
  have t := transfer ((good_plus _ _).mpr ⟨m,n⟩) ((good_plus _ _).mpr ⟨k,l⟩) w ne
  have h₁ := ((velocity.delta m k u.prev).times (base_delta n k v.prev)).plus
    ((base_delta m k u.prev).times (velocity.delta n k v.prev))
  change Tip ((derivative A₁-derivative B₁)*(base A₂-base B₁) +
    (base A₁-base B₁)*(derivative A₂-derivative B₁)) _ _ at h₁
  have a' := (t.minus h₁).mul (base_tip k).unit_inv
  have iden : derivative (A₁+A₂)-derivative (B₁+B₂) -
      ((derivative A₁-derivative B₁)*(base A₂-base B₁) +
      (base A₁-base B₁)*(derivative A₂-derivative B₁)) =
      (derivative A₁ + derivative A₂ - (derivative B₁ + derivative B₂)) * base B₁ := by
    rw [derivative_add,derivative_add]
    linear_combination derivative B₁*r
  rw [iden,mul_assoc,mul_inv_cancel₀ (base_ne k),mul_one] at a'
  have r := (a'.mul g).down (show (i:ℤ)+j+ -(d:ℤ) < (i:ℤ)+j by omega)
  exact (ne (f.unique r)).elim
end Dial


end Atlas
end LeafSplit
end

/- Coupled -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Coin
namespace Panel

open Avenue Patch Dial

variable (h : Panel G H .path x y)
include h


lemma two_bases (a : x.A = y.A) (e : x.E = y.E)
    (m : x.A.w = x.E.w) (b : x.B.w = x.D.w)
    (p : x.p = x.s) (q : x.q = x.r) :
    base (x.A.L+x.B.L)+base (x.E.L+x.D.L) =
    base (y.A.L+y.B.L)+base (y.E.L+y.D.L) := by
  have v := h.beam p (rind_eq _ a e h.j.p h.j.s) (by rw [m,b])
  rw [← q,← add_mul,← add_mul] at v
  exact mul_right_cancel₀ (inc_nonzero x.hq) v

lemma rates (a : x.A = y.A) (e : x.E = y.E)
    (m : x.A.w = x.E.w) (b : x.B.w = x.D.w) (v : 1 < x.C.w)
    (p : x.p = x.s) (q : x.q = x.r) : differenceRate x = differenceRate y := by
  have r := rind_eq U a e h.j.p h.j.s
  have z := congrArg (coeff (x.A.w+x.B.w+1)) (deep_read h.t pin_free pin_ne r)
  rw [deep_second m b v p q,h.w.a,h.w.b,deep_second
    (h.w.a.symm.trans (m.trans h.w.e)) (h.w.b.symm.trans (b.trans h.w.d))
    (by rw [← h.w.c]; exact v) (h.j.p.symm.trans (p.trans h.j.s)) (h.j.q.symm.trans (q.trans h.j.r)),
    h.j.p,h.j.q] at z
  exact mul_right_cancel₀ (mul_ne_zero (inv_ne_zero (pow_ne_zero _ pin_ne))
    (inc_nonzero y.hq)) z

set_option maxHeartbeats 1400000 in
lemma force_center (a : x.A = y.A) (e : x.E = y.E)
    (m : x.A.w = x.E.w) (b : x.B.w = x.D.w) (v : 1 < x.C.w)
    (p : x.p = x.s) (q : x.q = x.r)
    (s : base x.B.L + base x.C.L + base x.D.L = base y.B.L + base y.C.L + base y.D.L) :
    x.C = y.C := by
  have r := h.two_bases a e m b p q
  have f := h.rates a e m b v p q
  simp only [differenceRate,sideDer,Plan.reverse,← h.w.a,← h.j.p] at f
  apply h.extract_center
  by_cases j : x.A.w = 1
  · rw [j,assign_eq,assign_eq] at f
    have z : base x.B.L * base x.C.L * base x.D.L =
        base y.B.L * base y.C.L * base y.D.L := by
      have l : x.B.L+x.C.L+x.D.L = y.B.L+y.C.L+y.D.L := by
        have y := h.t.arms
        rw [Plan.arms,Plan.arms,a,e,add_right_cancel_iff] at y
        simp only [add_assoc,add_left_cancel_iff] at y
        simpa only [add_assoc] using y
      rw [← base_add,← base_add,← base_add,← base_add,l]
    apply compensated Site.to_good Site.to_good Site.to_good Site.to_good r
      (base_tip (L:=y.B.L+y.D.L) Site.to_good) (base_tip x.C.good) x.hp
    simp only [residue,sideBase,Plan.reverse,base_add,a,e] at f ⊢
    linear_combination -base y.B.L*base y.D.L*f +
      base y.A.L*base y.E.L*((U^x.p)⁻¹-1)*(base y.B.L*base y.D.L*s-z)
  rw [assign_ne j,assign_ne j,add_zero,add_zero,neg_inj] at f
  rcases velocity.identify Site.to_good Site.to_good Site.to_good Site.to_good r f with
    ⟨u,w⟩|⟨u,w⟩
  · rw [u,w]
  rw [u,w,add_comm]

end Panel

end Atlas
end LeafSplit
end

/- TwoEnds -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Coin
namespace Panel

open Avenue Patch Dial

variable (h : Panel G H .path x y)
include h


lemma round_center (a : x.A = y.A) (e : x.E = y.E)
    (m : x.A.w = x.E.w) (f : x.B.w = x.C.w) (b : x.B.w = x.D.w)
    (p : x.p = x.s) (q : x.q = x.r) : x.C = y.C := by
  rcases eq_or_lt_of_le (show 1 ≤ x.C.w from x.C.pos) with g|g
  · exact h.tiny_center a e m b g.symm
  have t := h.pathBCD a e f b
  by_cases j : x.p = x.q
  · apply h.force_center a e m b g p q
    rw [← p,← q,← j] at t
    exact t.uniform (Gauge.two_roads x.hp x.hp)
  apply Site.eq h.w.c
  apply t.cycle.peak (Gauge.two_roads x.hq x.hr) (Gauge.two_roads x.hr x.hs)
    (Gauge.two_roads x.hp x.hq) x.hq
  all_goals simp only [Multiset.count_cons,Multiset.count_zero,ite_true]; split_ifs <;> omega

theorem two_ends (a : x.A = y.A) (e : x.E = y.E) : Nonempty (G ≃g H) := by
  rcases h.weighBCD a e with r|⟨f,b⟩
  · exact h.byEnds a e r
  rcases lt_trichotomy x.A.w x.E.w with m|m|m
  · exact h.byEnds a e (.inl (h.left_fixed a e (by omega)))
  · rcases lt_trichotomy x.p x.s with p|p|p
    · exact h.small_gap a e f b p
    · by_cases q : x.q = x.r
      · exact h.byEnds a e (.inr (.inl (h.round_center a e m f b p q)))
      exact h.separate_sides m p b q (.inl ⟨a,e⟩)
    exact h.reverse.small_gap e a (b.symm.trans f) b.symm p
  exact h.byEnds a e (.inr (.inr
    (h.reverse.left_fixed e a (show x.E.w+x.D.w < x.A.w+x.B.w by omega))))

theorem unordered_square (m : x.A.w = x.E.w) (b : x.B.w = x.D.w)
    (p : x.p = x.s) (e : EndsSame x y) : Nonempty (G ≃g H) := by
  by_cases q : x.q = x.r
  · rcases e with ⟨a,e⟩|⟨a,e⟩
    · exact h.two_ends a e
    have g : Panel G H .path x y.reverse :=
      ⟨h.t.turn.reverse.turn,
        ⟨m.trans h.w.e,b.trans h.w.d,h.w.c,b.symm.trans h.w.b,m.symm.trans h.w.a⟩,
        ⟨p.trans h.j.s,q.trans h.j.r,q.symm.trans h.j.q,p.symm.trans h.j.p⟩⟩
    exact g.two_ends a e
  exact h.separate_sides m p b q e

end Panel

end Atlas
end LeafSplit
end

/- Plateau -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Avenue
open Patch

open Dial


open Plot

structure Plateau (x y : Plan) : Prop where
  w : x.A.w = x.E.w
  p : x.p = x.s
  a : x.A.size = y.A.size
  e : x.E.size = y.E.size
  m : x.A.size = x.E.size
  reads : Reads x y

lemma Plateau.reverse (p : Plateau x y) : Plateau x.reverse y.reverse := by
  refine ⟨p.w.symm,p.p.symm,p.e,p.a,p.m.symm,?_⟩
  intro f
  have m (z : Plan) : sectionRead f z.reverse = sectionRead f z := by
    have u : z.reverse.body+z.reverse.span = z.body+z.span := by
      simp only [Plan.body,Plan.span,Plan.reverse]; omega
    have v : z.reverse.total = z.total := by simp only [Plan.total,Plan.reverse]; omega
    rw [sectionRead,sectionRead,u,v,add_comm]
    rfl
  rw [m x,m y,p.reads f]

lemma read_flat (w : Weights x y) (j : Joint x y) (t : Contest G H .path .path x y)
    (a : x.A.size = y.A.size) (e : x.E.size = y.E.size) : Reads x y := by
  intro f
  have g := Plot.invariant f t
  simp only [Plot.trace,Plan.limbs,Multiset.map_cons,Multiset.map_zero,
    Multiset.sum_cons,Multiset.sum_zero,add_zero,← t.body,← t.span,← t.total] at g
  have cut {s z : Site} {p q : ℕ} (w : s.w = z.w) (a : s.size = z.size) (b : p = q) :
      bar f (x.body+x.span) x.total (twig s p) = bar f (x.body+x.span) x.total (twig z q) := by
    unfold Site.size at a
    simp only [bar,twig,Prong.base,w,a,b]
  rw [cut w.a a j.p,cut w.e e j.s] at g
  rw [sectionRead,sectionRead,← t.body,← t.span,← t.total]
  exact add_left_cancel (add_left_cancel g)

theorem EqualEnds.aligned (h : EqualEnds x y)
    (t : Contest G H .path .path x y) (j : Joint x y) :
    EndsSame x y ∨ Plateau x y := by
  have p := readings t h.a h.w.a (h.a.trans h.w.e)
  have b : x.A.m = x.E.m := by rw [t.row.fst,t.row.last,h.a]
  have c : x.A.m = y.A.m := by rw [t.row.fst,t.col.fst,h.w.a]
  have d : x.A.m = y.E.m := by rw [b,t.row.last,t.col.last,h.w.e]
  have r := minimum_sizes t h.a h.w.a (h.a.trans h.w.e)
  have u := minimum_sizes t.reverse h.a.symm (h.a.symm.trans h.w.a) h.w.e
  by_cases a : x.A.size = y.A.size
  · by_cases v : x.E.size = y.A.size
    · have w := Plot.invariant (pay x.A.w (fun d => (d:ℤ))) t
      rw [row_eq _ rfl h.a.symm,t.total,row_eq _ h.w.a.symm (h.a.trans h.w.e).symm] at w
      have s : x.E.size = y.E.size := by omega
      exact Or.inr ⟨h.a,h.ps,a,s,by omega,read_flat h.w j t a s⟩
    have l := (u v).1
    exact Or.inl (h.from_lists (.inl (packet_sums b c d a l
      (by omega) (fun _ f z => (p _ f z).low))))
  obtain ⟨v,w⟩ := r a
  exact Or.inl (h.from_lists (.inr (packet_sums b d c v w
      (by omega) (fun _ f z => (p _ f z).low.trans (add_comm _ _)))))
end Avenue


end Atlas
end LeafSplit
end
