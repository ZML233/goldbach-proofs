import Conjectures.Goldbach.TgfqtShort.ToricWeight
import Mathlib.Algebra.CharP.Two

/- ShortDFan -/
section
/-!
# Cubic extension of a homogeneous fan

Attach each new ray at height one above two copies of one old ray and
one copy of another old ray. The added axis has grading coefficient −2.
The original fan is a face, giving a projection on the finite models.

Adapted from goldbach-proofs, Conjectures/Goldbach/TgfqtShort/ToricWeight.lean
(Apache-2.0). The change to degree three is specific to the characteristic
two extension of the torus estimate.
-/

noncomputable section
namespace TgfqtShortProof
open Finset Filter Module Dwork HilbertStep
open scoped Classical BigOperators Topology

namespace Toric
section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T : Type} [Fintype I] (F : Fan I S)
namespace Fan
variable (u v : T → S)

def cubeCombo (t : T) := F.ray (u t) + F.ray (u t) + F.ray (v t)
def cubeRays : S ⊕ T → Option I → ℤ :=
  Sum.elim (pad I ℤ ∘ F.ray) (fun t => attach (F.cubeCombo u v t) 1)

theorem cubeRays_left (s : S) :
    F.cubeRays u v (.inl s) = pad I ℤ (F.ray s) := rfl
theorem cubeRays_right (t : T) :
    F.cubeRays u v (.inr t) = attach (F.cubeCombo u v t) 1 := rfl

theorem cubeRays_unit (e : S ⊕ T) :
    ∑ i, (attach F.linear (-2) i) * F.cubeRays u v e i = 1 := by
  rw [Fintype.sum_option]
  cases e with
  | inl s =>
    rw [cubeRays_left]
    simp only [(attach_at _ _).1,(attach_at _ _).2]
    change (-2:ℤ)*0 + ∑ i, F.linear i * F.ray s i = 1
    rw [F.unit,mul_zero,zero_add]
  | inr t =>
    rw [cubeRays_right]
    simp only [(attach_at _ _).1,(attach_at _ _).2,cubeCombo,Pi.add_apply,mul_add,sum_add_distrib,F.unit]
    norm_num

theorem cubeRays_full [Nonempty T] :
    Submodule.span ℚ (Set.range (castQ (Option I) ∘ F.cubeRays u v)) = ⊤ := by
  let W := Submodule.span ℚ (Set.range (castQ (Option I) ∘ F.cubeRays u v))
  have h₁ (x : I → ℚ) : pad I ℚ x ∈ W := by
    have hW : ⊤ ≤ W.comap (pad I ℚ) := by
      rw [← F.full,Submodule.span_le]
      rintro _ ⟨s,rfl⟩
      change pad I ℚ (castQ I (F.ray s)) ∈ W
      rw [← pad_cast,← F.cubeRays_left u v]
      exact Submodule.subset_span ⟨Sum.inl s,rfl⟩
    exact hW (Submodule.mem_top (x:=x))
  have h₂ : top I ℚ ∈ W := by
    obtain ⟨t⟩ := (inferInstance : Nonempty T)
    have ht : castQ (Option I) (F.cubeRays u v (.inr t)) ∈ W :=
      Submodule.subset_span ⟨Sum.inr t,rfl⟩
    rw [cubeRays_right,attach_cast,attach,one_smul] at ht
    exact (W.add_mem_iff_right (h₁ _)).mp ht
  refine top_unique fun x _ => ?_
  rw [← reconstruct x,attach]
  exact W.add_mem (h₁ _) (W.smul_mem _ h₂)

def cubeLift [Nonempty T] : Fan (Option I) (S ⊕ T) where
  ray := F.cubeRays u v
  linear := attach F.linear (-2)
  unit := F.cubeRays_unit u v
  full := F.cubeRays_full u v
end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T : Type} [Fintype I] (F : Fan I S)
namespace Fan
variable (u v : T → S)
variable [Nonempty T]

theorem cubePad_mem (x : F.cone) : pad I ℤ x.val ∈ (F.cubeLift u v).cone := by
  intro f hf
  rw [pad_cast]
  refine x.property (f.comp (pad I ℚ)) (fun s => ?_)
  have h := hf (Sum.inl s)
  change 0 ≤ f (castQ (Option I) (pad I ℤ (F.ray s))) at h
  rw [pad_cast] at h
  exact h

theorem cubeStrip_mem (x : (F.cubeLift u v).cone) : strip I ℤ x.val ∈ F.cone := by
  intro f hf
  have he : castQ I (strip I ℤ x.val) = strip I ℚ (castQ (Option I) x.val) := rfl
  rw [he]
  apply x.property (f.comp (strip I ℚ))
  intro e
  change 0 ≤ f (strip I ℚ (castQ (Option I) (F.cubeRays u v e)))
  cases e with
  | inl e => rw [cubeRays_left,pad_cast,strip_pad];exact hf e
  | inr t =>
    have ht : strip I ℚ (top I ℚ) = 0 := rfl
    rw [cubeRays_right,attach_cast,attach,one_smul,map_add,ht,add_zero,strip_pad,cubeCombo,
       map_add,map_add,map_add,map_add]
    exact add_nonneg (add_nonneg (hf _) (hf _)) (hf _)

theorem cubeNone_nonneg (x : (F.cubeLift u v).cone) : 0 ≤ x.val none := by
  have h (e : S ⊕ T) : (0:ℚ) ≤ castQ (Option I) (F.cubeRays u v e) none := by
    rw [coord_cast]
    cases e with
    | inl e =>
      rw [cubeRays_left]
      change (0:ℚ) ≤ ((0:ℤ):ℚ)
      norm_num
    | inr t => rw [cubeRays_right,(attach_at _ _).1];norm_num
  have hh := x.property (LinearMap.proj none) h
  change (0:ℚ) ≤ (x.val none:ℚ) at hh
  exact_mod_cast hh

def cubeIns : F.cone →+ (F.cubeLift u v).cone where
  toFun x := ⟨pad I ℤ x.val,F.cubePad_mem u v x⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

def cubeEdge : (F.cubeLift u v).cone →+ ℕ where
  toFun x := (x.val none).toNat
  map_zero' := rfl
  map_add' x y := Int.toNat_add (F.cubeNone_nonneg u v x) (F.cubeNone_nonneg u v y)
end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T : Type} [Fintype I] (F : Fan I S)
namespace Fan
variable (u v : T → S)
variable [Nonempty T]

theorem cubeIns_val (x : F.cone) : (F.cubeIns u v x).val = pad I ℤ x.val := rfl

theorem cubeIns_degree (x : F.cone) :
    (F.cubeLift u v).degree (F.cubeIns u v x) = F.degree x := by
  apply Nat.cast_injective (R:=ℤ)
  rw [cast_degree,cast_degree,cubeIns_val]
  change (∑ i, attach F.linear (-2) i * pad I ℤ x.val i) = _
  rw [Fintype.sum_option]
  simp only [(attach_at _ _).1,(attach_at _ _).2]
  change (-2:ℤ)*0 + F.height x.val = F.height x.val
  rw [mul_zero,zero_add]

theorem cubeEdge_zero (x : (F.cubeLift u v).cone) :
    F.cubeEdge u v x = 0 ↔ x ∈ Set.range (F.cubeIns u v) := by
  constructor
  · intro h
    have he : x.val none = 0 := by
      have hh : (x.val none).toNat = 0 := h
      have := F.cubeNone_nonneg u v x
      omega
    exact ⟨⟨_,F.cubeStrip_mem u v x⟩,Subtype.ext (pad_eq he)⟩
  · rintro ⟨y,rfl⟩
    rfl

def cubeFace : Face F (F.cubeLift u v) where
  ins := F.cubeIns u v
  inj := by
    intro x y h
    exact Subtype.ext (congrArg (strip I ℤ) (congrArg Subtype.val h))
  level := F.cubeIns_degree u v
  enter _ := rfl
  edge := F.cubeEdge u v
  low := F.cubeEdge_zero u v
  high t := by
    change 0 < (attach (F.cubeCombo u v t) 1 none).toNat
    rw [(attach_at _ _).1]
    decide
  axis j := by
    cases j with
    | none => exact Or.inl fun _ => rfl
    | some i => exact Or.inr ⟨i,fun _ => rfl⟩
end Fan

end
section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] [Fintype S]
namespace Fan
variable (F : Fan I S) (a : I → S) (k : ℕ)

def cubeStack [Nonempty S] : Fan (Option (Fin (k+1) × I)) (Pieces I S k) :=
  (F.spread (Fin (k+1))).cubeLift (left a k) (right a k)

def cubeStackFace [Nonempty S] : Face (F.spread (Fin (k+1))) (F.cubeStack a k) :=
  (F.spread (Fin (k+1))).cubeFace (left a k) (right a k)

def goodCubePath [Nonempty S] (b : S → Bar p) : Prop :=
  ∀ k : ℕ, ∃ c : Copies S k → Bar p, (F.cubeStack a k).ND (residue (ink (paint k I b c)))

end Fan

end

end Toric

end TgfqtShortProof
end
end

/- ShortDGeneric -/
section
/-!
# Generic cubic coefficients

At a nonzero stationary character, the diagonal cubic values restrict to
a face. Solving for the perturbation coefficients on its integral basis
forces algebraic independence of the corresponding monomial values.
Normalizing a nonzero diagonal value contradicts that independence when
the linear terms vanish. In the other case the linear terms give a
nontrivial Laurent relation.

Adapted from goldbach-proofs, Conjectures/Goldbach/TgfqtShort/ToricWeight.lean
(Apache-2.0). The change to degree three is specific to the characteristic
two extension of the torus estimate.
-/

noncomputable section
namespace TgfqtShortProof
open Finset Filter Module Dwork HilbertStep
open scoped Classical BigOperators Topology

namespace Toric
section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem acl_cube [Fintype I] {u : I → L} (hu : AlgebraicIndependent k u) (B : Finset I)
    (x : I → L) (h : ∀ A : IntermediateField k L,
      (∀ i ∈ B, x i ∈ A) → (∀ i ∉ B, u i ∈ A) →
      (∀ z : L, z^3 ∈ A → z ∈ A) → ∀ i ∈ B, u i ∈ A) :
    AlgebraicIndependent k (fun i : ↥B => x i.val) := by
  let v (i) := if i ∈ B then x i else u i
  have hx (i) (hi : i ∈ B) : x i ∈ acl k v := by simpa [v,hi] using acl_self (k:=k) v i
  have hy (i) (hi : i ∉ B) : u i ∈ acl k v := by simpa [v,hi] using acl_self (k:=k) v i
  have hall := h (acl k v) hx hy (fun _ => acl_power (by decide))
  have hw : AlgebraicIndependent k v :=
    acl_exchange hu fun i => if hi : i ∈ B then hall i hi else hy i hi
  have he : v ∘ (Subtype.val : ↥B → I) = fun i : ↥B => x i.val :=
    funext fun i => ite_eq_left i.property
  rw [← he]
  exact hw.comp _ Subtype.val_injective

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T L : Type} [Field L] [Fintype I] [Fintype S] [Fintype T]
variable {F : Fan I S} {u v : T → S} {b c : S → L}

def cubeGradient (F : Fan I S) (u v : T → S) (b c X Y : S → L) (Z : T → L)
    (f : (I → ℤ) →+ ℤ) :=
  (∑ i, ((f (F.ray i) : L) * (3 * X i)) * c i) +
  ((∑ i, ((f (F.ray i) : L) * b i) * Y i) +
   ∑ t, (f (F.cubeCombo u v t) : L) * Z t)

structure CubeBad (F : Fan I S) (u v : T → S) (b c : S → L) where
  X : S → L
  Y : S → L
  Z : T → L
  xGood : agrees F X
  yGood : agrees F Y
  nz : ∃ i, X i ≠ 0
  cross : ∀ t, Z t ^ 3 = X (u t) ^ 2 * X (v t)
  mixed : ∀ i j, Y i ^ 3 * X j = Y j ^ 3 * X i
  base : (∑ i, b i * Y i) = 0
  vanishes : ∀ f, cubeGradient F u v b c X Y Z f = 0

namespace CubeBad
variable (D : CubeBad F u v b c)

def dilate (a : L) (ha : a ≠ 0) : CubeBad F u v b c where
  X i := D.X i * a
  Y i := D.Y i * a
  Z t := D.Z t * a
  xGood := agrees_smul D.xGood _
  yGood := agrees_smul D.yGood _
  nz := by obtain ⟨i,h⟩ := D.nz;exact ⟨i,mul_ne_zero h ha⟩
  cross t := by rw [mul_pow,D.cross];ring
  mixed i j := by rw [mul_pow,mul_pow];linear_combination a^4 * D.mixed i j
  base := by simp only [← mul_assoc,← sum_mul,D.base,zero_mul]
  vanishes f := by
    have he := congrArg (· * a) (D.vanishes f)
    simp only [cubeGradient,add_mul,sum_mul,zero_mul,mul_assoc,mul_comm a] at he ⊢
    exact he
end CubeBad

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T L : Type} [Field L] [Fintype I] [Fintype S] [Fintype T]
variable {F : Fan I S} {u v : T → S} {b c : S → L}
variable {k : Type} [Field k] [Algebra k L] {β : S → k}
namespace CubeBad
variable (D : CubeBad F u v (algebraMap k L ∘ β) c)

theorem solve (h3 : (3:L) ≠ 0) {P : Mask F.cone} (E : IntegralFace F P)
    (hn : ∀ i ∈ E.box, D.X i ≠ 0) (A : IntermediateField k L)
    (hx : ∀ i, D.X i ∈ A) (hy : ∀ i, D.Y i ∈ A) (hs : ∀ z : L, z^3 ∈ A → z ∈ A)
    (hc : ∀ i ∉ E.box, c i ∈ A) (i : S) (hi : i ∈ E.box) : c i ∈ A := by
  have hz (t) : D.Z t ∈ A := hs _ (by rw [D.cross]; exact A.mul_mem (A.toSubfield.pow_mem (hx _) 2) (hx _))
  let f := E.dual i
  let g (j : S) := ((f (F.ray j) : L) * (3 * D.X j)) * c j
  have he : ∑ j ∈ E.box, g j = 3 * D.X i * c i := by
    rw [sum_eq_single_of_mem i hi]
    · unfold g f
      rw [E.unit i hi i hi,ite_eq_left rfl,Int.cast_one,one_mul]
    intro j hj hji
    unfold g f
    rw [E.unit i hi j hj,ite_eq_right (Ne.symm hji),Int.cast_zero,zero_mul,zero_mul]
  have hu := D.vanishes f
  rw [cubeGradient,← sum_add_sum_compl E.box g,he,add_assoc] at hu
  have h₃ : (3:L) ∈ A := by simp
  refine mem_solve (A.mul_mem h₃ (hx i)) (mul_ne_zero h3 (hn i hi)) ?_ hu
  refine A.add_mem (A.sum_mem fun j hj => ?_) (A.add_mem (A.sum_mem fun j _ => ?_)
    (A.sum_mem fun t _ => ?_))
  · exact A.mul_mem (A.mul_mem (intCast_mem _ _) (A.mul_mem h₃ (hx j))) (hc j (mem_compl.mp hj))
  · exact A.mul_mem (A.mul_mem (intCast_mem _ _) (A.algebraMap_mem _)) (hy j)
  · exact A.mul_mem (intCast_mem _ _) (hz t)

theorem both {i j : S} (hi : D.X i ≠ 0) (hj : D.Y j ≠ 0) :
    D.Y i ≠ 0 ∧ D.X j ≠ 0 := by
  have he : D.Y i ^ 3 * D.X j ≠ 0 := by
    rw [D.mixed]
    exact mul_ne_zero (pow_ne_zero 3 hj) hi
  exact ⟨fun h => he (by rw [h,zero_pow (by decide : 3 ≠ 0),zero_mul]),
    (mul_ne_zero_iff.mp he).2⟩
end CubeBad

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T L : Type} [Field L] [Fintype I] [Fintype S] [Fintype T]
variable {F : Fan I S} {u v : T → S} {b c : S → L}
variable {k : Type} [Field k] [Algebra k L] {β : S → k}
namespace CubeBad
variable (D : CubeBad F u v (algebraMap k L ∘ β) c)

variable {P : Mask F.cone} (E : IntegralFace F P)
variable (hX : ∀ i, P.onFace (F.point i) ↔ D.X i ≠ 0)
variable (h3 : (3:L) ≠ 0) (hc : AlgebraicIndependent k c)

include hX h3 hc in
theorem dead (hy : ∀ i, D.Y i = 0) (a : S) (ha : a ∈ E.box) (hx : D.X a = 1) :
    False := by
  obtain ⟨χ,hχ⟩ := D.xGood
  have hp (j) : P.onFace (F.point j) ↔ χ (F.point j) ≠ 0 := by rw [hχ];exact hX j
  have hn (i) (hi : i ∈ E.box) := (hX i).mp (E.supported i hi)
  have hi : AlgebraicIndependent k (fun i : ↥E.box => D.X i.val) := by
    refine acl_cube hc E.box D.X (fun A H H' H'' => D.solve h3 E hn A ?_ ?_ H'' H')
    · intro i
      rw [← hχ]
      exact E.in_field χ hp A (fun j hj => by rw [hχ]; exact H j hj) i
    · intro i
      rw [hy]
      exact A.zero_mem
  exact independent_not_one hi ⟨a,ha⟩ hx

include hX h3 hc in
theorem alive (hi : Function.Injective F.ray) (hb : ∀ i, β i ≠ 0)
    (j : S) (hj : D.Y j ≠ 0) (a : S) (ha : a ∈ E.box) (hx : D.X a = 1) : False := by
  obtain ⟨χ,hχ⟩ := D.yGood
  have hp (i) : P.onFace (F.point i) ↔ χ (F.point i) ≠ 0 := by
    rw [hχ,hX]
    exact ⟨fun he => (D.both he hj).1,fun he => (D.both (one_ne_zero ∘ (hx.symm.trans ·)) he).2⟩
  have hn (i) (hi : i ∈ E.box) := (hX i).mp (E.supported i hi)
  have h₁ := (D.both (hn a ha) hj).1
  have ht : AlgebraicIndependent k (fun i : ↥E.box => χ (F.point i.val)) := by
    refine acl_cube hc E.box (fun i => χ (F.point i)) (fun A H H' H'' => ?_)
    have hm (i) : D.Y i ∈ A := by rw [← hχ]; exact E.in_field χ hp A H i
    refine D.solve h3 E hn A (fun i => ?_) hm H'' H'
    have hmul := D.mixed i a
    rw [hx,mul_one] at hmul
    rw [show D.X i = (D.Y i)^3 / (D.Y a)^3 from
      (eq_div_iff (pow_ne_zero _ h₁)).mpr ((mul_comm _ _).trans hmul.symm)]
    exact A.div_mem (A.toSubfield.pow_mem (hm _) 3) (A.toSubfield.pow_mem (hm _) 3)
  apply E.independent_no_zero χ hp hi β hb ⟨a,E.supported a ha⟩ ht
  simp only [hχ]
  exact D.base
end CubeBad

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T L : Type} [Field L] [Fintype I] [Fintype S] [Fintype T]
variable {F : Fan I S} {u v : T → S} {b c : S → L}
variable {k : Type} [Field k] [Algebra k L] {β : S → k}
namespace CubeBad
variable (D : CubeBad F u v (algebraMap k L ∘ β) c)

include D in
theorem impossible (h3 : (3:L) ≠ 0) (hc : AlgebraicIndependent k c)
    (hF : F.unimod) (hi : Function.Injective F.ray) (hb : ∀ i, β i ≠ 0) : False := by
  obtain ⟨χ,hχ⟩ := D.xGood
  let P := live χ
  have hp (i) : P.onFace (F.point i) ↔ D.X i ≠ 0 := by
    change χ _ ≠ 0 ↔ _
    rw [hχ]
  obtain ⟨E⟩ := hF P
  obtain ⟨j,hj⟩ := D.nz
  obtain ⟨a,ha⟩ := E.has_index ((hp j).mpr hj)
  have hz := (hp a).mp (E.supported a ha)
  let G := D.dilate (D.X a)⁻¹ (inv_ne_zero hz)
  have hX (i) : P.onFace (F.point i) ↔ G.X i ≠ 0 := by
    change _ ↔ D.X i * (D.X a)⁻¹ ≠ 0
    rw [hp,mul_ne_zero_iff,and_iff_left (inv_ne_zero hz)]
  have hx : G.X a = 1 := mul_inv_cancel₀ hz
  by_cases hy : ∀ i, G.Y i = 0
  · exact G.dead E hX h3 hc hy a ha hx
  · obtain ⟨e,he⟩ := not_forall.mp hy
    exact G.alive E hX h3 hc hi hb e he a ha hx
end CubeBad

end

end Toric

end TgfqtShortProof
end
end

/- ShortDPath -/
section
/-!
# Nondegeneracy of the cubic path

The top monomials are X³ on individual rays and X²Y on adjacent copies.
The cone relations give Z³ = X²Y on the links, so the algebraic closure
argument for the generic coefficients applies on every face.

Adapted from goldbach-proofs, Conjectures/Goldbach/TgfqtShort/ToricWeight.lean
(Apache-2.0). The change to degree three is specific to the characteristic
two extension of the torus estimate.
-/

noncomputable section
namespace TgfqtShortProof
open Finset Filter Module Dwork HilbertStep
open scoped Classical BigOperators Topology

namespace Toric
section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T : Type} [Fintype I] [Nonempty S]
namespace Fan
variable (F : Fan I S) (u v : T → S)
abbrev cubic := F.cubeLift (addSquare u) (addSquare v)

def cubeLow := F.cubeIns (addSquare u) (addSquare v)

def cubeMap (x : F.cone) : Option I → ℤ := attach (x.val + x.val + x.val) (F.height x.val)

def cubeMapQ : (I → ℚ) →ₗ[ℚ] Option I → ℚ where
  toFun x := attach (x+x+x) (F.realDeg x)
  map_add' x y := by
    simp only [attach,map_add,add_smul];abel
  map_smul' a x := by
    simp only [RingHom.id_apply,attach,map_smul,smul_eq_mul,smul_add,map_add,mul_smul]

omit [Nonempty S] in
theorem cubeMap_cast (x : F.cone) :
    castQ _ (F.cubeMap x) = F.cubeMapQ (castQ _ x.val) := by
  change castQ _ (F.cubeMap x) = attach _ _
  rw [F.real_height]
  funext j
  rw [coord_cast,cubeMap]
  cases j with
  | none => rw [(attach_at _ _).1,(attach_at _ _).1]
  | some j => rw [(attach_at _ _).2,(attach_at _ _).2];simp [coord_cast]

theorem cubeMap_mem (x : F.cone) : F.cubeMap x ∈ (F.cubic u v).cone := by
  intro f hf
  rw [cubeMap_cast]
  apply x.property (f.comp F.cubeMapQ)
  intro e
  have h := hf (Sum.inr (Sum.inl e))
  rw [LinearMap.comp_apply]
  change 0 ≤ f (F.cubeMapQ (castQ _ (F.point e).val))
  rw [← cubeMap_cast,cubeMap,show F.height (F.point e).val = 1 from F.height_ray e]
  exact h

def cubeDiagonal : F.cone →+ (F.cubic u v).cone where
  toFun x := ⟨F.cubeMap x,F.cubeMap_mem u v x⟩
  map_zero' := by apply Subtype.ext;change F.cubeMap 0 = 0;simp [cubeMap,attach]
  map_add' x y := by
    apply Subtype.ext
    change F.cubeMap (x+y) = F.cubeMap x + F.cubeMap y
    simp only [cubeMap,attach,AddSubmonoid.coe_add,map_add,add_smul];abel

theorem cubeDiagonal_pt (i : S) :
    F.cubeDiagonal u v (F.point i) = (F.cubic u v).point (.inr (.inl i)) := by
  apply Subtype.ext
  change F.cubeMap (F.point i) = _
  rw [cubeMap,show F.height (F.point i).val = 1 from F.height_ray i]
  rfl

end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T : Type} [Fintype I] [Nonempty S]
namespace Fan
variable (F : Fan I S) (u v : T → S)
variable {L : Type} [Field L] (χ : AddChar (F.cubic u v).cone L)

def cubeX (i : S) := χ ((F.cubic u v).point (.inr (.inl i)))
def cubeY (i : S) := χ ((F.cubic u v).point (.inl i))
def cubeZ (t : T) := χ ((F.cubic u v).point (.inr (.inr t)))

theorem cubeX_good : agrees F (F.cubeX u v χ) :=
  ⟨χ.compAddMonoidHom (F.cubeDiagonal u v),fun i => congrArg χ (F.cubeDiagonal_pt u v i)⟩

theorem cubeY_good : agrees F (F.cubeY u v χ) :=
  ⟨χ.compAddMonoidHom (F.cubeLow u v),fun _ => rfl⟩

theorem cube_cross (t : T) : F.cubeZ u v χ t ^ 3 =
    F.cubeX u v χ (u t) ^ 2 * F.cubeX u v χ (v t) := by
  simp only [cubeZ,cubeX,pow_succ,pow_zero,one_mul,← AddChar.map_add_eq_mul]
  apply congrArg χ
  apply Subtype.ext
  let x := F.ray (u t)
  let y := F.ray (v t)
  change attach (x+x+y) 1 + attach (x+x+y) 1 + attach (x+x+y) 1 =
    attach (x+x+x) 1 + attach (x+x+x) 1 + attach (y+y+y) 1
  simp only [attach,map_add,one_smul]
  abel

theorem cube_mixed (i j : S) : F.cubeY u v χ i ^ 3 * F.cubeX u v χ j =
    F.cubeY u v χ j ^ 3 * F.cubeX u v χ i := by
  simp only [cubeY,cubeX,pow_succ,pow_zero,one_mul,← AddChar.map_add_eq_mul]
  apply congrArg χ
  apply Subtype.ext
  let x := F.ray i
  let y := F.ray j
  change pad I ℤ x + pad I ℤ x + pad I ℤ x + attach (y+y+y) 1 = pad I ℤ y + pad I ℤ y + pad I ℤ y + attach (x+x+x) 1
  simp only [attach,map_add,one_smul]
  abel

end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T : Type} [Fintype I] [Nonempty S]
namespace Fan
variable (F : Fan I S) (u v : T → S)
variable {L : Type} [Field L] (χ : AddChar (F.cubic u v).cone L)
variable [Fintype S] [Fintype T] (b c : S → L)

theorem cube_grad (h : stationary (F.cubic u v) (qCoeff T b c) χ)
    (f : (I → ℤ) →+ ℤ) :
    cubeGradient F u v b c (F.cubeX u v χ) (F.cubeY u v χ) (F.cubeZ u v χ) f = 0 := by
  have e := stationary_along h (f.comp (strip I ℤ).toAddMonoidHom)
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at e
  have hh (x : I → ℤ) : strip I ℤ (attach x 1) = x := funext (attach_at x 1).2
  simp only [AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,cubic,cubeLift,cubeRays,
    Sum.elim_inl,Sum.elim_inr,Function.comp_apply,strip_pad,hh] at e
  change (∑ i, ((f (F.ray i):L) * b i) * F.cubeY u v χ i) +
    ((∑ i, ((f (F.ray i + F.ray i + F.ray i):L) * c i) * F.cubeX u v χ i) +
    ∑ t, ((f (F.cubeCombo u v t):L) * 1) * F.cubeZ u v χ t) = 0 at e
  rw [cubeGradient,add_left_comm]
  refine Eq.trans ?_ e
  simp only [map_add,Int.cast_add,mul_one]
  congr 2
  exact sum_congr rfl fun i _ => by ring

def cubeTest : (Option I → ℤ) →+ ℤ :=
  F.height.comp (strip I ℤ).toAddMonoidHom - 3 • (LinearMap.proj (R:=ℤ) none).toAddMonoidHom

omit [Nonempty S] [Fintype S] [Fintype T] in
theorem cubeTest_low (e : S) : F.cubeTest (pad I ℤ (F.ray e)) = 1 := by
  change F.height (F.ray e) - 3 • (0:ℤ) = 1
  simp [F.height_ray]

omit [Nonempty S] [Fintype S] [Fintype T] in
theorem cubeTest_high (e j : S) : F.cubeTest (attach (F.ray e + F.ray e + F.ray j) 1) = 0 := by
  change F.height (strip I ℤ (attach (F.ray e + F.ray e + F.ray j) 1)) -
    (3:ℕ) • (attach (F.ray e + F.ray e + F.ray j) 1 none) = 0
  rw [(attach_at _ _).1]
  have hh (x : I → ℤ) : strip I ℤ (attach x 1) = x := funext (attach_at x 1).2
  rw [hh,map_add,map_add,F.height_ray,F.height_ray]
  norm_num

theorem cube_base (h : stationary (F.cubic u v) (qCoeff T b c) χ) :
    (∑ i, b i * F.cubeY u v χ i) = 0 := by
  have e := stationary_along h F.cubeTest
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at e
  simp only [cubic,cubeLift,cubeRays,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
    qCoeff,cubeCombo,cubeTest_high,cubeTest_low,Int.cast_one,Int.cast_zero,one_mul,zero_mul,
    sum_const_zero,add_zero] at e
  exact e

end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T : Type} [Fintype I] [Nonempty S]
namespace Fan
variable (F : Fan I S) (u v : T → S)
variable {L : Type} [Field L] (χ : AddChar (F.cubic u v).cone L)
variable [Fintype S] [Fintype T] (b c : S → L)

theorem cube_base_forces (h : stationary (F.cubic u v) (qCoeff T b c) χ)
    (hn : F.ND b) (hx : ∀ i, F.cubeX u v χ i = 0) (e : S ⊕ S ⊕ T) :
    χ ((F.cubic u v).point e) = 0 := by
  have hz (t) : F.cubeZ u v χ t = 0 := by
    have he := F.cube_cross u v χ t
    rw [hx,zero_pow (by decide : 2 ≠ 0),zero_mul] at he
    exact eq_zero_of_pow_eq_zero he
  have hy (i) : F.cubeY u v χ i = 0 := by
    obtain ⟨φ,hφ⟩ := F.cubeY_good u v χ
    rw [← hφ]
    refine hn φ φ.map_zero_eq_one φ.map_add_eq_mul ?_ i
    intro j
    have he := F.cube_grad u v χ b c h (LinearMap.proj (R:=ℤ) j).toAddMonoidHom
    simp only [cubeGradient,hx,hz,mul_zero,zero_mul,sum_const_zero,zero_add,add_zero] at he
    simp only [hφ]
    exact he
  rcases e with i|i|t
  · exact hy i
  · exact hx i
  · exact hz t

theorem cube_obstruct (hn : F.ND b) (h : ¬ (F.cubic u v).ND (qCoeff T b c)) :
    Nonempty (CubeBad F u v b c) := by
  unfold ND at h
  push Not at h
  obtain ⟨x,h0,hm,hg,e,he⟩ := h
  let φ : AddChar (F.cubic u v).cone L := ⟨x,h0,hm⟩
  have hh : stationary (F.cubic u v) (qCoeff T b c) φ := hg
  refine ⟨⟨F.cubeX u v φ,F.cubeY u v φ,F.cubeZ u v φ,F.cubeX_good u v φ,F.cubeY_good u v φ,
    ?_,F.cube_cross u v φ,F.cube_mixed u v φ,F.cube_base u v φ b c hh,F.cube_grad u v φ b c hh⟩⟩
  by_contra! h'
  exact he (F.cube_base_forces u v φ b c hh hn h' e)
end Fan

end
section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T L : Type} [Field L] [Fintype I] [Fintype S] [Fintype T]
variable {F : Fan I S} {u v : T → S} {b c : S → L}

namespace CubeBad
variable (U : Ultrafilter M) {g : M → S → L} (D : ∀ m, CubeBad F u v b (g m))

def ultraBad : CubeBad F u v (fun i => collect U (fun _ => b i))
    (fun i => collect U (fun m => g m i)) where
  X i := collect U (fun m => (D m).X i)
  Y i := collect U (fun m => (D m).Y i)
  Z t := collect U (fun m => (D m).Z t)
  xGood := collect_agrees U (x:=fun m => (D m).X) (fun m => (D m).xGood)
  yGood := collect_agrees U (x:=fun m => (D m).Y) (fun m => (D m).yGood)
  nz := collect_nz U (f:=fun m => (D m).X) (fun m => (D m).nz)
  cross t := by
    rw [← map_pow,← map_pow,← map_mul,collect_eq]
    exact Eventually.of_forall (fun m => (D m).cross t)
  mixed i j := by
    rw [← map_pow,← map_pow,← map_mul,← map_mul,collect_eq]
    exact Eventually.of_forall (fun m => (D m).mixed i j)
  base := by
    simp only [← map_mul,collect_sum,collect_zero]
    exact Eventually.of_forall (fun m => (D m).base)
  vanishes f := by
    have h3 : (3:ultra U L) = collect U (fun _ => (3:L)) := by
      simpa using collect_integer (K:=L) U 3
    simp only [cubeGradient,h3,collect_integer U,← map_mul,collect_sum,← map_add,collect_zero]
    exact Eventually.of_forall (fun m => (D m).vanishes f)
end CubeBad

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T k L : Type} [Fintype I] [Fintype S] [Fintype T] [Nonempty S]
variable [Field k] [Field L] [Infinite k] (i : k →+* L)
namespace Fan
variable (F : Fan I S) (u v : T → S) (β : S → k)

theorem good_cube (h3 : (3:k) ≠ 0) (hF : F.unimod) (hi : Function.Injective F.ray)
    (hb : ∀ e, β e ≠ 0) (hn : F.ND (i ∘ β)) :
    ∃ c : S → k, (F.cubic u v).ND (qCoeff T (i ∘ β) (i ∘ c)) := by
  by_contra! h
  let U := testFilter S k
  let _ : Algebra k (ultra U L) := (constantMap U i).toAlgebra
  obtain ⟨x,hx⟩ := generic_coord S i rfl
  have H (m : Tests S k) : Nonempty (CubeBad F u v (i ∘ β) (i ∘ x m)) :=
    F.cube_obstruct u v _ _ hn (h _)
  let D := fun m => Classical.choice (H m)
  have ht : (3:ultra U L) ≠ 0 := by
    simpa only [map_ofNat] using ((map_ne_zero (algebraMap k (ultra U L))).mpr h3)
  exact CubeBad.impossible (β:=β) (k:=k) (CubeBad.ultraBad U D) ht hx hF hi hb

end Fan

end
section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] {F : Fan I S}

namespace Fan
variable [Fintype S] [Nonempty S] (b : S → Bar p)

theorem unimod_cube (a : I → S) (h3 : (3 : Bar p) ≠ 0) (hF : F.unimod)
    (hi : Function.Injective F.ray) (hb : ∀ e, b e ≠ 0) (hn : F.ND (residue (ink b))) :
    F.goodCubePath a b := by
  intro k
  let A := Fin (k+1)
  let u (e : Fin k × I) := (e.1.castSucc,a e.2)
  let v (e : Fin k × I) := (e.1.succ,a e.2)
  have hs : (F.spread A).ND (padicResidueLift p ∘ replicate A b) := by
    rw [← res_map]
    exact F.spread_residue b hn
  obtain ⟨c,hc⟩ := (F.spread A).good_cube (padicResidueLift p) u v (replicate A b)
    h3 (unimod_spread hF A) (F.spread_inj A hi) (fun e => hb e.2) hs
  refine ⟨c,?_⟩
  have he : padicResidueLift p ∘ paint k I b c =
      qCoeff (Fin k × I) (padicResidueLift p ∘ replicate A b) (padicResidueLift p ∘ c) := by
    funext e
    rcases e with i | i | t
    · rfl
    · rfl
    · exact map_one _
  rw [res_map,he]
  exact hc
end Fan

end

end Toric

end TgfqtShortProof
end
end

/- ShortDTransfer -/
section
/-!
# Transfer bound in characteristic two

The left factor of each link is squared. As Frobenius is injective, the
rows of the transfer matrix remain orthogonal. The spectral argument then
bounds the original operator by taking paths of unbounded length.

Adapted from goldbach-proofs, Conjectures/Goldbach/TgfqtShort/ToricWeight.lean
(Apache-2.0). The change to degree three is specific to the characteristic
two extension of the torus estimate.
-/

noncomputable section
namespace TgfqtShortProof
open Finset Filter Module Dwork HilbertStep
open scoped Classical BigOperators Topology
section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open scoped ComplexConjugate

namespace PhasePath
variable {A U : Type} [Fintype A] [Fintype U] {k : ℕ}
variable {K I : Type} [Field K] [Fintype K] [Fintype I] {ψ : AddChar K ℂ}

def cubeChain (x : A → I → K) (z : Fin (k+1) → A) :=
  ∑ i : Fin k, (fun j => x (z i.castSucc) j ^ 2) ⬝ᵥ x (z i.succ)

def cubeCombined (F D : Fin (k+1) → A → K) (x : A → I → K) (z : Fin (k+1) → A) (h : K) :=
  (∑ i, F i (z i)) + h * ((∑ i, D i (z i)) + cubeChain x z)

theorem cubePhase_bound [CharP K 2] (hψ : ψ ≠ 1) {h : K} (hh : h ≠ 0)
    {x : A → I → K} (hx : Function.Injective x) (F D : Fin (k+1) → A → K) :
    ‖∑ z, ψ (cubeCombined F D x z h)‖ ≤ (Real.sqrt (Fintype.card K)^Fintype.card I)^(k+2) := by
  let f := fun (i : Fin (k+1)) a => ψ (F i a + h*D i a)
  have he : (∑ z, ψ (cubeCombined F D x z h)) =
      path f (fun a b => ψ (h*((fun j => x a j ^ 2) ⬝ᵥ x b))) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold term f cubeCombined cubeChain
    rw [mul_add,← add_assoc,mul_sum,← sum_add_distrib,mul_sum,ψ.map_add_eq_mul,on_sum,on_sum]
  have hq : Real.sqrt (Fintype.card (I → K)) =
      Real.sqrt (Fintype.card K)^Fintype.card I := by
    rw [Fintype.card_fun,Nat.cast_pow]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (Fintype.card K)^Fintype.card I),
      ← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by positivity)]
  rw [he,← hq]
  have hx2 : Function.Injective (fun a j => x a j ^ 2) := by
    intro u v h
    exact hx (funext fun j => (frobenius K 2).injective (congrFun h j))
  exact norm_path (dot_orth hψ hh hx2) hx f fun _ _ => (AddChar.norm_apply _ _).le

theorem cubeCombined_bound [CharP K 2] (hψ : ψ ≠ 1)
    {x : A → I → K} (hx : Function.Injective x) (F D : Fin (k+1) → A → K) :
    ‖∑ h : Kˣ, ∑ z, ψ (cubeCombined F D x z h)‖ ≤
      (Fintype.card K:ℝ) * (Real.sqrt (Fintype.card K)^Fintype.card I)^(k+2) := by
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ _ (fun h _ => cubePhase_bound hψ h.ne_zero hx F D)).trans ?_
  rw [nsmul_eq_mul,card_univ]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Fintype.card_le_of_injective _ Units.val_injective)) (by positivity)

end PhasePath

end
section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

namespace PhasePath
variable {q k N d r : ℕ} {z : ℂ}

def cubePhased (k N Q : ℕ) (w : ℂ) : Prop :=
  ‖w‖ ≤ (Q:ℝ) * (Real.sqrt Q^N)^(k+2)

def cubeCaptures (q N k : ℕ) (z : ℂ) : Prop :=
  ∃ d r : ℕ, 0 < d ∧ ∃ (eig : Fin r → ℂ) (i : Fin r), eig i = z^((k+1)*d) ∧
    ∀ s : ℕ, 1 ≤ s → cubePhased k N (q^(d*s)) (powers eig s)

theorem cubeCaptures.bound (hq : 0 < q) (h : cubeCaptures q N k z) :
    ‖z‖^(k+1) ≤ q * (Real.sqrt q^N)^(k+2) := by
  obtain ⟨d,r,hd,eig,i,hi,ht⟩ := h
  have hh (s : ℕ) (hs : 1 ≤ s) :
      ‖powers eig s‖ ≤ 1 * (((q:ℝ)*(Real.sqrt q^N)^(k+2))^d)^s := by
    rw [one_mul,← pow_mul,← rearrange q (by positivity)]
    simpa only [cubePhased,Nat.cast_pow] using ht s hs
  have hw := positive_poles (by norm_num) (by positivity) hh i
  rw [hi,norm_pow,pow_mul] at hw
  exact le_of_pow_le_pow_left₀ hd.ne' (by positivity) hw

theorem cubeTensor_bound (hq : 0 < q) (h : ∀ k, cubeCaptures q N k z) :
    ‖z‖ ≤ Real.sqrt q^N := by
  by_contra! hh
  have hw := one_lt_div (show 0 < Real.sqrt q^N by positivity) |>.2 hh
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((q:ℝ)*Real.sqrt q^N) hw
  have he := hk.trans_le (pow_le_pow_right₀ hw.le (Nat.le_succ k))
  rw [div_pow,lt_div_iff₀ (by positivity)] at he
  have hb := (h k).bound hq
  rw [show k+2 = 1+(k+1) by omega, pow_add _ 1, pow_one,← mul_assoc] at hb
  exact he.not_ge hb

end PhasePath

end
section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

namespace PhasePath
open Module
open scoped QuotientGroup

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

variable [IsAlgClosed K] [CharZero K]
variable [FiniteDimensional K V] [FiniteDimensional K W]
variable {T : Module.End K V} {S : Module.End K W} {a : K} {q N k d : ℕ}

def cubeLink (ι : K →+* ℂ) (q N k : ℕ) (T : Module.End K V) : Prop :=
  ∃ d : ℕ, 0 < d ∧
  ∃ (U W : Type) (_ : AddCommGroup U) (_ : AddCommGroup W) (_ : Module K U)
    (_ : Module K W) (_ : FiniteDimensional K U) (_ : FiniteDimensional K W)
    (R : Module.End K U) (S : Module.End K W) (π : U →ₗ[K] W),
    Function.Surjective π ∧ (∀ x, π (R x) = S (π x)) ∧
    (∀ s : ℕ, 1 ≤ s → LinearMap.trace K W (S^s) =
      (LinearMap.trace K V (T^(d*s)))^(k+1)) ∧
    ∀ s : ℕ, 1 ≤ s → cubePhased k N (q^(d*s)) (ι (LinearMap.trace K U (R^s)))

theorem cubeLink.capture {ι : K →+* ℂ} (h : cubeLink ι q N k T) (ha : T.HasEigenvalue a) (h0 : a ≠ 0) :
    cubeCaptures q N k (ι a) := by
  obtain ⟨d,hd,U,E,_,_,_,_,_,_,R,S,π,hp,hr,ht,hs⟩ := h
  have hm := eigen_up π hp hr (tensor_eigen ha h0 ht)
  obtain ⟨α,hα,he⟩ := log_spectrum _ U rfl R
  obtain ⟨i,hi⟩ := (hα _).mp hm
  refine ⟨d,finrank K U,hd,(fun i => ι (α i)),i,by simp only [hi,map_pow],?_⟩
  intro s h1
  have hu : powers (fun i => ι (α i)) s = -ι (LinearMap.trace K U (R^s)) := by
    rw [he,map_sum,← sum_neg_distrib]
    simp only [powers,map_pow]

  unfold cubePhased
  rw [hu,norm_neg]
  exact hs s h1

theorem cubeLinked_bound (ι : K →+* ℂ) (hq : 0 < q) (h : ∀ k, cubeLink ι q N k T) :
    ‖ι (LinearMap.trace K V T)‖ ≤ (finrank K V:ℝ) * Real.sqrt q^N := by
  obtain ⟨α,hα,he⟩ := log_spectrum _ V rfl T
  have ht := he 1
  simp only [pow_one] at ht
  rw [ht,map_sum]
  have hβ (i) : ‖ι (α i)‖ ≤ Real.sqrt q^N := by
    by_cases hz : α i = 0
    · rw [hz,map_zero,norm_zero]; positivity
    exact cubeTensor_bound hq fun k => (h k).capture ((hα _).mpr ⟨i,rfl⟩) hz
  exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ (fun i _ => hβ i)).trans_eq
    (by rw [nsmul_eq_mul,card_univ,Fintype.card_fin]))

end PhasePath

end

end TgfqtShortProof
end
end

/- ShortD -/
section
/-!
# Square root bound for homogeneous toric sums over all finite fields

In characteristic two use a diagonal cubic at each vertex and a squared
first factor along the links. The finite model of the original face is
a quotient of the resulting model. For odd primes the original quadratic
argument applies unchanged.

Adapted from goldbach-proofs, Conjectures/Goldbach/TgfqtShort/ToricWeight.lean
(Apache-2.0). The change to degree three is specific to the characteristic
two extension of the torus estimate.
-/

noncomputable section
namespace TgfqtShortProof
open Finset Filter Module Dwork HilbertStep
open scoped Classical BigOperators Topology

namespace Toric

theorem cap_cube {I K : Type} [Field K] [Fintype I] (h : Kˣ) (x : I → Kˣ)
    (m n : I → ℤ) :
    monom (capTor h x) (attach (m+m+n) 1) = (h:K) * (monom x m ^ 2 * monom x n) := by
  rw [cap_quad, AddChar.map_add_eq_mul, sq]

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] [Fintype S] [Nonempty S]
variable {d s k : ℕ} (F : Fan I S) (a : I → S) (b : S → Bar p)
namespace Spin
open Fan PhasePath

variable (c : Copies S k → Bar p) (hd : 1 ≤ d) (hs : 1 ≤ s)
    (h : fixed (paint k I b c) (p^d))

def cubes (i : Fin (k+1)) (x : Tor I p d s) : Ext p d s :=
  ∑ e, fieldCoeff (paint k I b c) hd hs h (.inr (.inl (i,e))) * monom x (F.ray e) ^ 3

def cubeWeightedRay (x : Tor (Option (Fin (k+1) × I)) p d s) (e : Pieces I S k) :=
  fieldCoeff (paint k I b c) hd hs h e * monom x ((F.cubeStack a k).ray e)

variable (z : (Ext p d s)ˣ) (x : Fin (k+1) → Tor I p d s)

omit [Fintype S] in
theorem cube_old_part (i : Fin (k+1)) (e : S) :
    cubeWeightedRay F a b c hd hs h (capTor z (Function.uncurry x)) (.inl (i,e)) =
      fieldCoeff b hd hs (color_fixed b c h) e * monom (x i) (F.ray e) := by
  change fieldCoeff b hd hs (color_fixed b c h) e *
    monom (capTor z (Function.uncurry x)) (pad _ ℤ (send I ℤ i (F.ray e))) = _
  rw [cap_pad,mono_send]

omit [Fintype S] in
theorem cube_part (i : Fin (k+1)) (e : S) :
    cubeWeightedRay F a b c hd hs h (capTor z (Function.uncurry x)) (.inr (.inl (i,e))) =
      z.val * (fieldCoeff (paint k I b c) hd hs h (.inr (.inl (i,e))) * monom (x i) (F.ray e) ^ 3) := by
  rw [cubeWeightedRay]
  change _ * monom (capTor z (Function.uncurry x))
    (attach (send I ℤ i (F.ray e) + send I ℤ i (F.ray e) + send I ℤ i (F.ray e)) 1) = _
  rw [cap_cube,mono_send,pow_succ _ 2,mul_left_comm]

omit [Fintype S] in
theorem cube_cross_part (i : Fin k) (j : I) :
    cubeWeightedRay F a b c hd hs h (capTor z (Function.uncurry x)) (.inr (.inr (i,j))) =
      z.val * (markCoord F a (x i.castSucc) j ^ 2 * markCoord F a (x i.succ) j) := by
  have he : fieldCoeff (paint k I b c) hd hs h (.inr (.inr (i,j))) = 1 := Subtype.ext rfl
  rw [cubeWeightedRay,he,one_mul]
  change monom (capTor z (Function.uncurry x))
    (attach (send I ℤ i.castSucc (F.ray (a j)) + send I ℤ i.castSucc (F.ray (a j)) + send I ℤ i.succ (F.ray (a j))) 1) = _
  rw [cap_cube,mono_send,mono_send]
  rfl
end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] [Fintype S] [Nonempty S]
variable {d s k : ℕ} (F : Fan I S) (a : I → S) (b : S → Bar p)
namespace Spin
open Fan PhasePath

variable (c : Copies S k → Bar p) (hd : 1 ≤ d) (hs : 1 ≤ s)
    (h : fixed (paint k I b c) (p^d))

theorem cubeEvaluation (z : (Ext p d s)ˣ) (x : Fin (k+1) → Tor I p d s) :
    fieldVal (paint k I b c) (F.cubeStack a k) hd hs h (capTor z (Function.uncurry x)) =
      cubeCombined (fun _ : Fin (k+1) => fieldVal b F hd hs (color_fixed b c h))
      (cubes F b c hd hs h) (markCoord F a) x z := by
  change (∑ e, cubeWeightedRay F a b c hd hs h (capTor z (Function.uncurry x)) e) = _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type,cube_old_part,cube_part,cube_cross_part,cubeCombined,cubes,cubeChain,
    dotProduct,mul_add,Finset.mul_sum,fieldVal]

end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] [Fintype S] [Nonempty S]
variable {d s k : ℕ} (F : Fan I S) (a : I → S) (b : S → Bar p)
namespace Spin
open Fan PhasePath

variable (c : Copies S k → Bar p) (hd : 1 ≤ d) (hs : 1 ≤ s)
    (h : fixed (paint k I b c) (p^d))

variable (ι : ℂ_[p] ≃+* ℂ)

theorem cubeStack_sum :
    ι (∑ x, phaseChar p d s (fieldVal (paint k I b c) (F.cubeStack a k) hd hs h x)) =
      ∑ z : (Ext p d s)ˣ, ∑ x, castPhase ι d s
        (cubeCombined (fun _ : Fin (k+1) => fieldVal b F hd hs (color_fixed b c h))
          (cubes F b c hd hs h) (markCoord F a) x z) := by
  rw [map_sum,← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_bijective _ (glueTor (Fin (k+1)) I (Ext p d s)).bijective
  rintro ⟨z,x⟩
  exact congrArg (fun y => ι (phaseChar p d s y)) (cubeEvaluation F a b c hd hs h z x).symm

include hd hs h in
theorem cubePhased_trace (hp : p = 2) (ha : F.marking (p:=p) a) {B : Type} [Fintype B]
    (N : Model ((F.cubeStack a k).D (ink (paint k I b c))) B) :
    cubePhased k (Fintype.card I) (p^(d*s)) (ι (LinearMap.trace ℂ_[p] _
      ((neutral (F.cubeStack a k)).matrix _ N d ^ s))) := by

  unfold cubePhased
  rw [neutral_trace _ ι N hd hs h,map_mul,map_pow,map_neg,map_one,
    norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]

  refine le_trans ?_ (show (Fintype.card (Ext p d s) : ℝ) *
      (Real.sqrt (Fintype.card (Ext p d s)) ^ Fintype.card I) ^ (k+2) ≤ _ from
      le_of_eq (by rw [card_fqSubfield p d s hd hs]))
  let : CharP (Ext p d s) 2 := (congrArg (CharP (Ext p d s)) hp).mp inferInstance
  have hc := cubeCombined_bound (nontriv ι d s) (mark_inj (p:=p) (d:=d) (s:=s) F a ha)
    (fun _ : Fin (k+1) => fieldVal b F hd hs (color_fixed b c h)) (cubes F b c hd hs h)
  refine le_trans (le_of_eq ?_) hc
  congr 1
  convert cubeStack_sum F a b c hd hs h ι using 1
  all_goals congr!
end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] [Fintype S] [Nonempty S]
variable {F : Fan I S} {a : I → S} {d k : ℕ} (b : S → Bar p)
namespace Spin
open Fan PhasePath

variable (R : Spin F) (ι : ℂ_[p] ≃+* ℂ) {B : Type} [Fintype B]
    (N : Model (F.D (ink b)) B)

theorem cubeStack_link (hp : p = 2) (hd : 1 ≤ d) (h : R.valid b (p^d))
    (hn : F.ND (residue (ink b))) (ha : F.marking (p:=p) a)
    (hc : F.goodCubePath a b) (k : ℕ) :
    cubeLink ι.toRingHom (p^d) (Fintype.card I) k (R.matrix _ N d) := by
  obtain ⟨c,hc⟩ := hc k
  obtain ⟨m,hm,hl,hb,hf⟩ := fixed_common R b (paint k I b c) d
  obtain ⟨B₁,h₁,_,⟨P⟩⟩ := (F.cubeStack a k).model (ink (paint k I b c)) hc
  obtain ⟨B₂,h₂,_,⟨Q⟩⟩ := (F.spread (Fin (k+1))).model (ink (replicate (Fin (k+1)) b))
    (F.spread_residue b hn)
  obtain ⟨π,hπ,he⟩ := (F.cubeStackFace a k).projection (ink (paint k I b c)) (ink_period _ hf) P Q
  refine ⟨m,hm,(B₁ → ℂ_[p]),(B₂ → ℂ_[p]),inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,(neutral (F.cubeStack a k)).matrix _ P (d*m),
    (neutral (F.spread (Fin (k+1)))).matrix _ Q (d*m),π,hπ,he,?_,?_⟩
  · intro s hs
    have ht := mat_spread b ι N Q R hd hm hs h hl hb
    rwa [Fintype.card_fin] at ht
  · intro s hs
    rw [← pow_mul,← mul_assoc]
    exact cubePhased_trace F a b c (Nat.mul_pos hd hm) hs hf ι hp ha P
end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] [Fintype S] [Nonempty S]
variable {F : Fan I S} {a : I → S} {d k : ℕ} (b : S → Bar p)
namespace Spin
open Fan PhasePath

variable (R : Spin F) (ι : ℂ_[p] ≃+* ℂ) {B : Type} [Fintype B]
    (N : Model (F.D (ink b)) B)

theorem cubeWeight_model (hp : p = 2) (hd : 1 ≤ d) (h : R.valid b (p^d))
    (hn : F.ND (residue (ink b))) (ha : F.marking (p:=p) a)
    (hc : F.goodCubePath a b) :
    ‖ι (LinearMap.trace ℂ_[p] _ (R.matrix _ N d))‖ ≤
      Fintype.card B * Real.sqrt ((p^d:ℕ):ℝ) ^ Fintype.card I := by
  have ht := cubeLinked_bound ι.toRingHom (pow_pos (Fact.out : p.Prime).pos d)
    (R.cubeStack_link b ι N hp hd h hn ha hc)
  rw [Module.finrank_pi] at ht
  exact ht

theorem cubeWeight (hp : p = 2) (hd : 1 ≤ d) {s : ℕ} (hs : 1 ≤ s) (h : R.valid b (p^(d*s)))
    (hn : F.ND (residue (ink b))) (ha : F.marking (p:=p) a)
    (hc : F.goodCubePath a b) :
    ‖ι (R.phaseSum b hd hs h)‖ ≤
      F.bound * Real.sqrt ((p^(d*s):ℕ):ℝ) ^ Fintype.card I := by
  obtain ⟨B,hB,hsize,⟨N⟩⟩ := F.model _ hn
  rw [R.phase_norm b ι N hd hs h]
  exact (R.cubeWeight_model b ι N hp (Nat.mul_pos hd hs) h hn ha hc).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsize) (by positivity))
end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] [Fintype S] [Nonempty S]
variable {F : Fan I S} {a : I → S} {d k : ℕ} (b : S → Bar p)
namespace Spin
open Fan PhasePath

variable (R : Spin F) (ι : ℂ_[p] ≃+* ℂ) {B : Type} [Fintype B]
    (N : Model (F.D (ink b)) B)

theorem bound_any (hd : 1 ≤ d) {s : ℕ} (hs : 1 ≤ s) (h : R.valid b (p^(d*s)))
    (hu : F.unimod) (hi : Function.Injective F.ray)
    (hb : ∀ e, b e ≠ 0) (hn : F.ND (residue (ink b))) (ha : F.marking (p:=p) a) :
    ‖ι (R.phaseSum b hd hs h)‖ ≤
      F.bound * Real.sqrt ((p^(d*s):ℕ):ℝ) ^ Fintype.card I :=
by
  rcases (Fact.out : p.Prime).eq_two_or_odd with hp | ho
  · have h3 : (3 : Bar p) ≠ 0 := by
      have h : ¬ p ∣ 3 := by rw [hp]; decide
      simpa only [Nat.cast_ofNat] using mt (CharP.cast_eq_zero_iff (Bar p) p 3).mp h
    exact R.cubeWeight b ι hp hd hs h hn ha (unimod_cube b a h3 hu hi hb hn)
  · exact R.bound b ι hd hs h (Nat.odd_iff.mpr ho) hu hi hb hn ha
end Spin

end

end Toric

end TgfqtShortProof
end
end
