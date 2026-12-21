import Conjectures.Cuts.Refuted2b46e117c8f7ef20b929a15.Unit01

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/QuotientGrading.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.QuotientGrading
open DirectSum
variable {k R Q ι : Type*} [CommRing k] [CommRing R] [CommRing Q]
  [Algebra k R] [Algebra k Q] [AddCommMonoid ι] [DecidableEq ι]
  (G : ι → Submodule k R) [GradedAlgebra G]
  (q : R →ₐ[k] Q)

def pieces (i : ι) : Submodule k Q := (G i).map q.toLinearMap

def componentMap (i : ι) : G i →ₗ[k] pieces G q i :=
  (q.toLinearMap.comp (G i).subtype).codRestrict _ (fun r => ⟨r, r.2, rfl⟩)

def sourceDecompose : R →ₗ[k] ⨁ i, pieces G q i :=
  (DirectSum.lmap (componentMap G q)).comp (decomposeLinearEquiv G).toLinearMap

lemma sourceDecompose_apply (r : R) (i : ι) :
    ((sourceDecompose G q r i : pieces G q i) : Q) = q (decompose G r i) := rfl

lemma sourceDecompose_zero (hK : (RingHom.ker q).IsHomogeneous G) {r : R}
    (hr : q r = 0) : sourceDecompose G q r = 0 := by
  ext i
  change q (decompose G r i) = 0
  exact (hK.mem_iff.mp hr) i

lemma sourceDecompose_eq (hK : (RingHom.ker q).IsHomogeneous G)
    {a b : R} (hab : q a = q b) : sourceDecompose G q a = sourceDecompose G q b := by
  ext i
  have hz : q (a-b) = 0 := by rw [map_sub, hab, sub_self]
  have hh := (hK.mem_iff.mp hz) i
  change q (decompose G (a-b) i) = 0 at hh
  rw [decompose_sub] at hh
  change q (decompose G a i) = q (decompose G b i)
  simpa only [DirectSum.sub_apply, Submodule.coe_sub, map_sub, sub_eq_zero] using hh

def decomposeMap (hq : Function.Surjective q)
    (hK : (RingHom.ker q).IsHomogeneous G) : Q →ₗ[k] ⨁ i, pieces G q i where
  toFun r := sourceDecompose G q (Classical.choose (hq r))
  map_add' r s := by
    rw [← map_add]
    apply sourceDecompose_eq G q hK
    simp only [map_add, Classical.choose_spec (hq _)]
  map_smul' a r := by
    change sourceDecompose G q (Classical.choose (hq (a • r))) =
      a • sourceDecompose G q (Classical.choose (hq r))
    rw [← map_smul]
    apply sourceDecompose_eq G q hK
    simp only [map_smul, Classical.choose_spec (hq _)]

@[simp] lemma decomposeMap_q (hq : Function.Surjective q)
    (hK : (RingHom.ker q).IsHomogeneous G) (r : R) :
    decomposeMap G q hq hK (q r) = sourceDecompose G q r :=
  sourceDecompose_eq G q hK (Classical.choose_spec (hq (q r)))

lemma coe_sourceDecompose (r : R) :
    coeLinearMap (pieces G q) (sourceDecompose G q r) = q r := by
  induction r using DirectSum.Decomposition.inductionOn G with
  | zero => simp
  | @homogeneous i r =>
    change coeLinearMap (pieces G q) (DirectSum.lmap (componentMap G q)
      (decompose G (r : R))) = _
    rw [decompose_coe, DirectSum.lmap_of]
    change coeLinearMap (pieces G q)
      (DirectSum.lof k ι (fun i => pieces G q i) i (componentMap G q i r)) = _
    rw [coeLinearMap_lof]
    rfl
  | add r s hr hs => simp [hr, hs]

lemma decomposeMap_homogeneous (hq : Function.Surjective q)
    (hK : (RingHom.ker q).IsHomogeneous G) (i : ι) (r : pieces G q i) :
    decomposeMap G q hq hK r = DirectSum.lof k ι (fun i => pieces G q i) i r := by
  obtain ⟨s, hs, hsr⟩ := r.2
  have he : (r : Q) = q s := hsr.symm
  rw [he, decomposeMap_q]
  change DirectSum.lmap (componentMap G q) (decompose G s) = _
  rw [decompose_of_mem G hs, DirectSum.lmap_of]
  apply congrArg (DirectSum.of (fun i => pieces G q i) i)
  exact Subtype.ext hsr

abbrev decomposition (hq : Function.Surjective q)
    (hK : (RingHom.ker q).IsHomogeneous G) : Decomposition (pieces G q) :=
  Decomposition.ofLinearMap (pieces G q) (decomposeMap G q hq hK)
    (by
      ext r
      obtain ⟨s, rfl⟩ := hq r
      exact (congrArg (coeLinearMap (pieces G q)) (decomposeMap_q G q hq hK s)).trans
        (coe_sourceDecompose G q s))
    (by
      apply DirectSum.linearMap_ext k
      intro i
      apply LinearMap.ext
      intro r
      change decomposeMap G q hq hK
        (coeLinearMap (pieces G q) (DirectSum.lof k ι (fun i => pieces G q i) i r)) = _
      rw [coeLinearMap_lof]
      exact decomposeMap_homogeneous G q hq hK i r)

abbrev grading (hq : Function.Surjective q)
    (hK : (RingHom.ker q).IsHomogeneous G) : GradedAlgebra (pieces G q) where
  toDecomposition := decomposition G q hq hK
  one_mem := ⟨1, SetLike.one_mem_graded G, map_one q⟩
  mul_mem := by
    intro i j r s hr hs
    obtain ⟨a, ha, rfl⟩ := hr
    obtain ⟨b, hb, rfl⟩ := hs
    exact ⟨a*b, SetLike.mul_mem_graded ha hb, map_mul q a b⟩

lemma projection_q (hq : Function.Surjective q)
    (hK : (RingHom.ker q).IsHomogeneous G) (r : R) (i : ι) :
    letI : GradedAlgebra (pieces G q) := grading G q hq hK
    GradedAlgebra.proj (pieces G q) i (q r) = q (GradedAlgebra.proj G i r) := by
  let : GradedAlgebra (pieces G q) := grading G q hq hK
  change ((decomposeMap G q hq hK (q r) i : pieces G q i) : Q) = _
  rw [decomposeMap_q]
  rfl

end ComplexCancellation.QuotientGrading

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/RelativeClearing.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.RelativeClearing
variable {k A B R : Type*} [CommRing k] [CommRing A] [IsDomain A] [CommRing B] [CommRing R]
  [Algebra k A] [Algebra k B] [Algebra k R]
variable (h : A →ₐ[k] B) (f : B →ₐ[k] R) (D : Derivation k A A)
def subalgebra : Subalgebra k R :=
  { add_mem' := by
      rintro r s ⟨c,b,hc,hcn,hcb⟩ ⟨d,e,hd,hdn,hde⟩
      refine ⟨c*d,h d*b+h c*e,?_,mul_ne_zero hcn hdn,?_⟩
      · rw [Derivation.leibniz,hc,hd,smul_zero,smul_zero,add_zero]
      · simp only [map_mul,map_add]
        calc f (h c)*f (h d)*(r+s)=f (h d)*(f (h c)*r)+f (h c)*(f (h d)*s) := by ring
          _ = _ := by rw [hcb,hde]
    carrier := {r | ∃ c : A, ∃ b : B, D c=0 ∧ c≠0 ∧ f (h c)*r=f b}
    algebraMap_mem' a := ⟨1,algebraMap k B a,D.map_one_eq_zero,one_ne_zero,by simp⟩
    mul_mem' := by
      rintro r s ⟨c,b,hc,hcn,hcb⟩ ⟨d,e,hd,hdn,hde⟩
      refine ⟨c*d,b*e,?_,mul_ne_zero hcn hdn,?_⟩
      · rw [Derivation.leibniz,hc,hd,smul_zero,smul_zero,add_zero]
      · simp only [map_mul]
        calc f (h c)*f (h d)*(r*s)=(f (h c)*r)*(f (h d)*s) := by ring
          _ = _ := by rw [hcb,hde] }
lemma image_mem (b : B) : f b ∈ subalgebra h f D := ⟨1,b,D.map_one_eq_zero,one_ne_zero,by simp⟩
lemma uniform (s : Finset B) (E : Derivation k R R)
    (hc : ∀ b, E (f b) ∈ subalgebra h f D) :
    ∃ c : A, D c=0 ∧ c≠0 ∧ ∀ b∈s, ∃ t : B, f (h c)*E (f b)=f t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,D.map_one_eq_zero,one_ne_zero,by simp⟩
  | @insert b s hbs ih =>
    obtain ⟨c,t,hc,hcn,hct⟩ := hc b
    obtain ⟨d,hd,hdn,hds⟩ := ih
    refine ⟨c*d,?_,mul_ne_zero hcn hdn,?_⟩
    · rw [Derivation.leibniz,hc,hd,smul_zero,smul_zero,add_zero]
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · refine ⟨h d*t,?_⟩
        simp only [map_mul]
        calc f (h c)*f (h d)*E (f a)=f (h d)*(f (h c)*E (f a)) := by ring
          _ = _ := by rw [hct]
      · obtain ⟨u,hu⟩ := hds a ha
        refine ⟨h c*u,?_⟩
        simp only [map_mul]
        rw [mul_assoc,hu]
end ComplexCancellation.RelativeClearing

namespace ComplexCancellation.DerivationRange
variable {k B R : Type*} [CommRing k] [CommRing B] [CommRing R] [Algebra k B] [Algebra k R]
def stable (f : B →ₐ[k] R) (E : Derivation k R R) : Subalgebra k B :=
  { add_mem' := by
      rintro r s ⟨t,ht⟩ ⟨u,hu⟩
      exact ⟨t+u,by rw [map_add,map_add,ht,hu,map_add]⟩
    carrier := {b | ∃ t : B, E (f b)=f t}
    algebraMap_mem' a := ⟨0,by rw [f.commutes,E.map_algebraMap,map_zero]⟩
    mul_mem' := by
      rintro r s ⟨t,ht⟩ ⟨u,hu⟩
      exact ⟨r*u+s*t,by rw [map_mul,Derivation.leibniz,ht,hu,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]⟩ }
lemma stable_of_generators (f : B →ₐ[k] R) (E : Derivation k R R) (s : Set B)
    (hs : Algebra.adjoin k s=⊤) (he : ∀ b∈s, ∃ t, E (f b)=f t) : ∀ b, ∃ t, E (f b)=f t := by
  have h : Algebra.adjoin k s ≤ stable f E := Algebra.adjoin_le he
  rw [hs] at h
  exact fun b => h (show b∈(⊤ : Subalgebra k B) from trivial)
end ComplexCancellation.DerivationRange

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/Rigidity.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

/-! Polynomial orbit rigidity from the Mason–Stothers theorem. -/
namespace ComplexCancellation.Rigidity
open Polynomial UniqueFactorizationMonoid UniqueFactorizationDomain

variable {k : Type*} [Field k]

/-- A polynomial of degree at most one has no nonunit square divisor. -/
lemma isUnit_of_square_dvd {n t : k[X]} (hn : n ≠ 0) (hdeg : n.natDegree ≤ 1)
    (ht : t ^ 2 ∣ n) : IsUnit t := by
  have ht0 : t ≠ 0 := by
    intro h
    simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_dvd_iff] at ht
    exact hn ht
  have hb := natDegree_le_of_dvd ht hn
  rw [natDegree_pow] at hb
  have htdeg : t.natDegree = 0 := by omega
  rw [Polynomial.isUnit_iff_degree_eq_zero, degree_eq_natDegree ht0, htdeg]
  rfl

/-- Coprimality of the square and cube terms of an affine-linear orbit sum. -/
lemma orbit_coprime {a d u n : k[X]} (hn : n ≠ 0) (hdeg : n.natDegree ≤ 1)
    (heq : d ^ 2 + a ^ 2 * u ^ 3 = n) : IsCoprime (d ^ 2) (a ^ 2 * u ^ 3) := by
  have hda : IsRelPrime d a := by
    intro t htd hta
    apply isUnit_of_square_dvd hn hdeg
    rw [← heq]
    exact dvd_add (pow_dvd_pow_of_dvd htd 2)
      (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hta 2) _)
  have hdu : IsRelPrime d u := by
    intro t htd htu
    apply isUnit_of_square_dvd hn hdeg
    rw [← heq]
    apply dvd_add (pow_dvd_pow_of_dvd htd 2)
    exact dvd_mul_of_dvd_right
      ((pow_dvd_pow_of_dvd htu 2).trans (pow_dvd_pow u (by decide : 2 ≤ 3))) _
  exact (hda.isCoprime.pow_left.pow_right).mul_right (hdu.isCoprime.pow_left.pow_right)

/-- The polynomial degree bound expressed with radicals. -/
lemma radical_orbit_bound [DecidableEq k] (a d u n : k[X]) :
    (radical (d ^ 2 * (a ^ 2 * u ^ 3) * (-n))).natDegree ≤
    d.natDegree + a.natDegree + u.natDegree + n.natDegree := by
  classical
  have hdvd : radical (d ^ 2 * (a ^ 2 * u ^ 3) * (-n)) ∣
      radical d * (radical a * radical u) * radical n := by
    apply radical_mul_dvd.trans
    apply mul_dvd_mul
    · apply radical_mul_dvd.trans
      apply mul_dvd_mul
      · rw [radical_pow d (by decide : 2 ≠ 0)]
      · apply radical_mul_dvd.trans
        rw [radical_pow a (by decide : 2 ≠ 0), radical_pow u (by decide : 3 ≠ 0)]
    · rw [radical_neg]
  have hb := natDegree_le_of_dvd hdvd
    (mul_ne_zero (mul_ne_zero radical_ne_zero (mul_ne_zero radical_ne_zero radical_ne_zero))
      radical_ne_zero)
  rw [natDegree_mul (mul_ne_zero radical_ne_zero (mul_ne_zero radical_ne_zero radical_ne_zero))
      radical_ne_zero,
    natDegree_mul radical_ne_zero (mul_ne_zero radical_ne_zero radical_ne_zero),
    natDegree_mul radical_ne_zero radical_ne_zero] at hb
  have ha : (radical a).natDegree ≤ a.natDegree := natDegree_radical_le
  have hd : (radical d).natDegree ≤ d.natDegree := natDegree_radical_le
  have hu : (radical u).natDegree ≤ u.natDegree := natDegree_radical_le
  have hn : (radical n).natDegree ≤ n.natDegree := natDegree_radical_le
  omega

/-- A nonsquare obstruction over the coefficient field forces constant polynomial orbits. -/
theorem orbit_constant [CharZero k] {a d u n : k[X]}
    (ha : a ≠ 0) (hd : d ≠ 0) (hu : u ≠ 0) (hn : n ≠ 0)
    (hdeg : n.natDegree ≤ 1) (heq : d ^ 2 + a ^ 2 * u ^ 3 = n)
    (hns : ∀ z : k, z ^ 2 ≠ -(u.coeff 0) ^ 3) :
    a = C (a.coeff 0) ∧ d = C (d.coeff 0) ∧ u = C (u.coeff 0) := by
  classical
  have hdn : d ^ 2 ≠ 0 := pow_ne_zero _ hd
  have haun : a ^ 2 * u ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hu)
  have hp := Polynomial.abc hdn haun (neg_ne_zero.mpr hn)
    (orbit_coprime hn hdeg heq) (by rw [heq]; ring)
  have hda : d.natDegree = a.natDegree ∧ u.natDegree = 0 := by
    rcases hp with hp | hp
    · have hb := radical_orbit_bound a d u n
      have h1 := hp.1.trans hb
      have h2 := hp.2.1.trans hb
      rw [natDegree_pow] at h1
      rw [natDegree_mul (pow_ne_zero _ ha) (pow_ne_zero _ hu),
        natDegree_pow, natDegree_pow] at h2
      omega
    · have h1 := derivative_eq_zero.mp hp.1
      have h2 := derivative_eq_zero.mp hp.2.1
      rw [natDegree_pow] at h1
      rw [natDegree_mul (pow_ne_zero _ ha) (pow_ne_zero _ hu),
        natDegree_pow, natDegree_pow] at h2
      omega
  have hd0 : d.natDegree = 0 := by
    by_contra hdpos
    have hlt : n.natDegree < 2 * d.natDegree := by omega
    have hc := congrArg (fun p : k[X] => p.coeff (2 * d.natDegree)) heq
    rw [coeff_add, coeff_eq_zero_of_natDegree_lt hlt] at hc
    have hcd : (d ^ 2).coeff (2 * d.natDegree) = d.leadingCoeff ^ 2 := by
      rw [← natDegree_pow d 2, coeff_natDegree, leadingCoeff_pow]
    have hcau : (a ^ 2 * u ^ 3).coeff (2 * d.natDegree) =
        a.leadingCoeff ^ 2 * (u.coeff 0) ^ 3 := by
      have hdegau : (a ^ 2 * u ^ 3).natDegree = 2 * d.natDegree := by
        rw [natDegree_mul (pow_ne_zero _ ha) (pow_ne_zero _ hu),
          natDegree_pow, natDegree_pow, hda.2, ← hda.1]
        omega
      rw [← hdegau, coeff_natDegree, leadingCoeff_mul, leadingCoeff_pow,
        leadingCoeff_pow]
      congr 2
      exact congrArg (fun m : ℕ => u.coeff m) hda.2
    rw [hcd, hcau] at hc
    apply hns (d.leadingCoeff / a.leadingCoeff)
    rw [div_pow, div_eq_iff (pow_ne_zero 2 (leadingCoeff_ne_zero.mpr ha))]
    linear_combination hc
  exact ⟨eq_C_of_natDegree_eq_zero (hda.1.symm.trans hd0),
    eq_C_of_natDegree_eq_zero hd0, eq_C_of_natDegree_eq_zero hda.2⟩

end ComplexCancellation.Rigidity

namespace ComplexCancellation.Rigidity

lemma ratFunc_intDegree_pow {K : Type*} [Field K] {z : RatFunc K}
    (hz : z ≠ 0) (n : ℕ) : (z ^ n).intDegree = (n : ℤ) * z.intDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero n hz) hz, ih]
    push_cast
    ring

/-- The cube of the rational parameter is not the negative of a square. -/
theorem ratFunc_X_cube_nonsquare {K : Type*} [Field K] (z : RatFunc K) :
    z ^ 2 ≠ -(RatFunc.X : RatFunc K) ^ 3 := by
  intro hz
  have hz0 : z ≠ 0 := by
    intro h
    simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_eq_neg, pow_eq_zero_iff] at hz
    exact RatFunc.X_ne_zero hz
  have he := congrArg RatFunc.intDegree hz
  rw [ratFunc_intDegree_pow hz0, RatFunc.intDegree_neg,
    ratFunc_intDegree_pow RatFunc.X_ne_zero, RatFunc.intDegree_X] at he
  omega

end ComplexCancellation.Rigidity

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/CylinderMaps.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.Cylinder
variable {R S : Type*} [CommRing R] [CommRing S]

def encode (q : Point R) (w : R) : Frame R × R :=
  let t := q.shift (-w)
  (t.frame, t.frame.e t.linear w)

def decode (t : Frame R) (z : R) : Point R × R :=
  ((t.point (t.L z)).shift (t.W z), t.W z)

lemma decode_equation (t : Frame R) (z : R) : (decode t z).1.equation = 0 := by
  change ((t.point (t.L z)).shift (t.W z)).equation = 0
  rw [Point.shift_equation]
  exact t.coordinate_equation z

lemma encode_decode (t : Frame R) (z : R) :
    encode (decode t z).1 (decode t z).2 = (t, z) := by
  simp only [decode, encode, Point.shift_neg_shift, Frame.frame_point,
    Frame.linear_point, Frame.e_coordinates]

lemma decode_encode (q : Point R) (w : R) (hq : q.equation = 0)
    (hp : ∀ r : R, q.p ^ 3 * r = 0 → r = 0) :
    decode (encode q w).1 (encode q w).2 = (q, w) := by
  let r := q.shift (-w)
  let t := r.frame
  let l := r.linear
  let z := t.e l w
  have hpt : t.p = q.p := rfl
  have htl : t.point l = r := r.point_frame
  have heq : (t.point l).equation + t.p ^ 3 * w = 0 := by
    rw [htl]
    change (q.shift (-w)).equation + q.p ^ 3 * w = 0
    rw [Point.shift_equation, hq]
    ring
  have hL : t.L z = l := by
    have hc := t.e_certificate l w
    rw [heq, mul_zero] at hc
    change t.root + t.p ^ 3 * t.e l w = l
    linear_combination hc
  have hW : t.W z = w := by
    have h := t.coordinate_equation z
    rw [hL] at h
    apply sub_eq_zero.mp
    apply hp
    rw [← hpt, mul_sub]
    linear_combination h - heq
  change (((t.point (t.L z)).shift (t.W z)), t.W z) = (q, w)
  rw [hL, hW, htl]
  congr 1
  change (q.shift (-w)).shift w = q
  rw [Point.shift_add, neg_add_cancel, Point.shift_zero]

namespace Point

def map (q : Point R) (g : R →+* S) : Point S :=
  ⟨g q.p, g q.s, g q.u, g q.f, g q.j⟩

@[simp] lemma map_x (q : Point R) (g : R →+* S) : (q.map g).x = g q.x := by
  simp [map, x]

@[simp] lemma map_equation (q : Point R) (g : R →+* S) :
    (q.map g).equation = g q.equation := by
  simp [equation, map, x, map_ofNat]

@[simp] lemma map_shift (q : Point R) (w : R) (g : R →+* S) :
    (q.shift w).map g = (q.map g).shift (g w) := by
  apply Point.ext <;> simp [map, shift, cubicDiff, x, map_ofNat]

end Point
namespace Frame

def map (t : Frame R) (g : R →+* S) : Frame S := ⟨g t.p, g t.s, g t.u, g t.m⟩

@[simp] lemma map_point (t : Frame R) (l : R) (g : R →+* S) :
    (t.point l).map g = (t.map g).point (g l) := by
  apply Point.ext <;> simp [Point.map, map, point, f, j, f₁, f₀, j₁, j₀, x₀, map_ofNat]

@[simp] lemma map_L (t : Frame R) (z : R) (g : R →+* S) :
    g (t.L z) = (t.map g).L (g z) := by
  simp [map, L, root, c, Q, f, j, f₁, f₀, j₁, j₀, x₀, map_ofNat]

@[simp] lemma map_W (t : Frame R) (z : R) (g : R →+* S) :
    g (t.W z) = (t.map g).W (g z) := by
  simp [W, map_L, map, c, Q, Q₁, q₁, q₂, f, j, f₁, f₀, j₁, j₀, x₀, map_ofNat]

end Frame

lemma decode_map (t : Frame R) (z : R) (g : R →+* S) :
    ((decode t z).1.map g, g (decode t z).2) = decode (t.map g) (g z) := by
  simp [decode]

lemma encode_map (q : Point R) (w : R) (g : R →+* S) :
    ((encode q w).1.map g, g (encode q w).2) = encode (q.map g) (g w) := by
  simp only [encode, ← Point.map_shift, ← map_neg]
  apply Prod.ext
  · apply Frame.ext <;> simp [Point.frame, Frame.map, Point.map, map_ofNat]
  · simp [Frame.e, Frame.h, Frame.Q₁, Frame.q₁, Frame.q₂, Frame.Q, Frame.f, Frame.j,
      Frame.f₀, Frame.f₁, Frame.j₀, Frame.j₁, Frame.x₀, Point.linear, Point.frame, Point.map, map_ofNat]

end ComplexCancellation.Cylinder

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/GradedCommutation.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.GradedLND
variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
variable (G : ℤ → Submodule k R) [GradedAlgebra G]
lemma linear_projection (H : R →ₗ[k] R) (hH : ∀ i r, r ∈ G i → H r ∈ G i) (i : ℤ) (r : R) :
    H (proj G i r)=proj G i (H r) := by
  induction r using DirectSum.Decomposition.inductionOn G with
  | zero => simp only [map_zero]
  | @homogeneous j r =>
    by_cases hj : j=i
    · subst j
      rw [proj_of_mem G r.2,proj_of_mem G (hH i r r.2)]
    · rw [proj_of_mem_ne G r.2 hj,proj_of_mem_ne G (hH j r r.2) hj,map_zero]
  | add r s hr hs => simp only [map_add,hr,hs]
lemma component_commute (D H : Derivation k R R) (hH : ∀ i r, r ∈ G i → H r ∈ G i)
    (hc : ∀ r, H (D r)=D (H r)) (j : ℤ) (r : R) :
    H (component G D j r)=component G D j (H r) := by
  induction r using DirectSum.Decomposition.inductionOn G with
  | zero => simp only [map_zero]
  | @homogeneous i r =>
    rw [component_of_mem G D j r.2,component_of_mem G D j (hH i r r.2)]
    exact (linear_projection G H.toLinearMap hH (i+j) (D r)).trans (congrArg (proj G (i+j)) (hc r))
  | add r s hr hs => simp only [map_add,hr,hs]
end ComplexCancellation.GradedLND

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/LaurentEuler.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.LaurentEuler
open LaurentPolynomial
variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
def linear : LaurentPolynomial R →ₗ[k] LaurentPolynomial R :=
  (Finsupp.lsum k (fun n : ℤ => n • (AddMonoidAlgebra.lsingle n : R →ₗ[k] LaurentPolynomial R))) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
lemma linear_single (n : ℤ) (r : R) : linear (k := k) (C r*T n)=n • (C r*T n) := by
  rw [← single_eq_C_mul_T]
  change Finsupp.lsum k _ (Finsupp.single n r)=_
  rw [Finsupp.lsum_single]
  rfl
lemma linear_mul (r s : LaurentPolynomial R) :
    linear (k := k) (r*s)=r*linear (k := k) s+s*linear (k := k) r := by
  induction r using LaurentPolynomial.induction_on' with
  | add r s hr hs => simp only [add_mul,map_add,hr,hs]; ring
  | C_mul_T n a =>
    induction s using LaurentPolynomial.induction_on' with
    | add r s hr hs => simp only [mul_add,map_add,hr,hs]; ring
    | C_mul_T m b =>
      have he : C a*T n*(C b*T m)=C (a*b)*T (n+m) := by rw [map_mul,T_add]; ring
      rw [he,linear_single,linear_single,linear_single,← he,add_zsmul]
      simp only [mul_smul_comm]
      rw [mul_comm (C b*T m),add_comm]
def derivation : Derivation k (LaurentPolynomial R) (LaurentPolynomial R) :=
  Derivation.mk' linear (by intro r s; exact linear_mul r s)
@[simp] lemma monomial (n : ℤ) (r : R) : derivation (k := k) (C r*T n)=n • (C r*T n) := linear_single n r
@[simp] lemma coefficient (r : R) : derivation (k := k) (C r)=0 := by simpa using monomial (k := k) 0 r
@[simp] lemma T_apply (n : ℤ) : derivation (k := k) (T n : LaurentPolynomial R)=n • T n := by simpa using monomial (k := k) n (1 : R)
end ComplexCancellation.LaurentEuler

namespace ComplexCancellation.LaurentEuler
open LaurentPolynomial
variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
lemma commute_extension (D : Derivation k R R) (r : LaurentPolynomial R) :
    derivation (k := k) (LaurentDerivation.extension D r)=LaurentDerivation.extension D (derivation (k := k) r) := by
  induction r using LaurentPolynomial.induction_on' with
  | add r s hr hs => simp only [map_add,hr,hs]
  | C_mul_T n a => rw [LaurentDerivation.extension_monomial (k := k),monomial (k := k),monomial (k := k),map_zsmul,LaurentDerivation.extension_monomial (k := k)]
lemma commute_replica (D : Derivation k R R) (c : R) (r : LaurentPolynomial R) :
    derivation (k := k) (C c*LaurentDerivation.extension D r)=C c*LaurentDerivation.extension D (derivation (k := k) r) := by
  rw [Derivation.leibniz,coefficient,smul_zero,add_zero,smul_eq_mul,commute_extension]
end ComplexCancellation.LaurentEuler

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/OrbitRigidity.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.LND
open Polynomial
variable {k R K : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [Field K] [CharZero K] [Algebra k K]

/-- Orbit rigidity for a locally nilpotent derivation, with the nonsquare condition
in the original coefficient field. -/
theorem fixed_of_square_cube (D : Derivation k R R) (hD : LocallyNilpotent D)
    (f : R →ₐ[k] K) (hf : Function.Injective f) {a d u : R}
    (ha : a ≠ 0) (hd : d ≠ 0) (hu : u ≠ 0) (hn : d ^ 2 + a ^ 2 * u ^ 3 ≠ 0)
    (hlin : D (D (d ^ 2 + a ^ 2 * u ^ 3)) = 0)
    (hns : ∀ z : K, z ^ 2 ≠ -(f u) ^ 3) : D a = 0 ∧ D d = 0 ∧ D u = 0 := by
  let φ : R →ₐ[k] K[X] :=
    (Polynomial.mapAlgHom f).comp (orbitHom D hD)
  have hφ (r : R) : φ r = (orbit D hD r).map f.toRingHom := rfl
  have hφinj : Function.Injective φ :=
    (Polynomial.map_injective f.toRingHom hf).comp (orbit_injective D hD)
  have hφ0 (r : R) : (φ r).coeff 0 = f r := by simp [hφ]
  have hφ1 (r : R) : (φ r).coeff 1 = f (D r) := by simp [hφ]
  have hdeg : (φ (d ^ 2 + a ^ 2 * u ^ 3)).natDegree ≤ 1 :=
    (Polynomial.natDegree_map_le).trans (orbit_degree_le_one D hD hlin)
  have h := Rigidity.orbit_constant
    (a := φ a) (d := φ d) (u := φ u) (n := φ (d ^ 2 + a ^ 2 * u ^ 3))
    (by intro he; apply ha; apply hφinj; simpa only [map_zero] using he)
    (by intro he; apply hd; apply hφinj; simpa only [map_zero] using he)
    (by intro he; apply hu; apply hφinj; simpa only [map_zero] using he)
    (by intro he; apply hn; apply hφinj; simpa only [map_zero] using he)
    hdeg (by simp) (by simpa only [hφ0] using hns)
  have hc (r : R) (hr : φ r = C ((φ r).coeff 0)) : D r = 0 := by
    apply hf
    have hh := congrArg (fun p : K[X] => p.coeff 1) hr
    simpa [hφ1] using hh
  exact ⟨hc a h.1, hc d h.2.1, hc u h.2.2⟩

end ComplexCancellation.LND

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/Cylinder.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.Cylinder

/-- Saturation needed at p=0. It does not assume the hypersurface is integral. -/
lemma regular_quotient_of_prime {R : Type*} [CommRing R] [IsDomain R]
    {p h : R} (hp : Prime p) (hph : ¬p ∣ h) :
    IsLeftRegular (Ideal.Quotient.mk (Ideal.span {h}) p) := by
  apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
  intro q hq
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq
  obtain ⟨c, hc⟩ := hq
  have hpc : p ∣ c := (hp.dvd_or_dvd (show p ∣ h * c by rw [← hc]; exact dvd_mul_right _ _)).resolve_left hph
  obtain ⟨d, rfl⟩ := hpc
  have hr : r = h * d := by
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination hc
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hr]
  exact dvd_mul_right _ _

lemma polynomial_C_regular {R : Type*} [CommRing R] {r : R} (hr : IsLeftRegular r) :
    IsLeftRegular (Polynomial.C r) := by
  intro f g hfg
  apply Polynomial.ext
  intro n
  apply hr
  simpa using congrArg (fun f : Polynomial R => f.coeff n) hfg

end ComplexCancellation.Cylinder

namespace ComplexCancellation.Cylinder

open MvPolynomial

def universal : Point P := ⟨p, s, u, F, J⟩
def parameters : Frame P := ⟨p, s, u, F⟩

namespace Point
variable {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

def eval (q : Point R) : P →ₐ[ℂ] R := MvPolynomial.aeval ![q.p, q.s, q.u, q.f, q.j]

@[simp] lemma universal_eval (q : Point R) : universal.map q.eval.toRingHom = q := by
  apply Point.ext <;> simp [universal, map, eval, ComplexCancellation.p, ComplexCancellation.s, ComplexCancellation.u, F, J]

lemma eval_equation (q : Point R) : q.eval H = q.equation := by
  have h := universal.map_equation q.eval.toRingHom
  rw [universal_eval] at h
  exact h.symm

lemma map_eval (q : Point R) (g : R →ₐ[ℂ] S) :
    g.comp q.eval = (q.map g.toRingHom).eval := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [eval, map]

@[simp] lemma universal_eval_id : universal.eval = AlgHom.id ℂ P := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [eval, universal, ComplexCancellation.p, ComplexCancellation.s, ComplexCancellation.u, F, J]

end Point

def paramPoint {R : Type*} (t : Frame R) (z : R) : Point R := ⟨t.p, t.s, t.u, t.m, z⟩

lemma paramPoint_map {R S : Type*} [CommRing R] [CommRing S]
    (t : Frame R) (z : R) (g : R →+* S) :
    (paramPoint t z).map g = paramPoint (t.map g) (g z) := rfl

lemma parameters_eval {R : Type*} [CommRing R] [Algebra ℂ R] (t : Frame R) (z : R) :
    parameters.map (paramPoint t z).eval.toRingHom = t ∧
    (paramPoint t z).eval J = z := by
  constructor
  · apply Frame.ext <;> simp [parameters, Frame.map, paramPoint, Point.eval, p, s, u, F]
  · simp [paramPoint, Point.eval, J]

lemma p_not_dvd : ¬ p ∣ H := by
  intro h
  let q : Point ℂ := ⟨0, 0, 0, 0, 1⟩
  have h' := map_dvd q.eval h
  have hp : q.eval p = 0 := by simp [Point.eval, p, q]
  have hh : q.eval H = -1 := by rw [q.eval_equation]; norm_num [Point.equation, Point.x, q]
  rw [hp, hh, zero_dvd_iff] at h'
  norm_num at h'

lemma p_regular : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {H}) p) :=
  regular_quotient_of_prime (MvPolynomial.X_prime (i := 0)) p_not_dvd

def sourcePoint : Point (Polynomial A) :=
  universal.map ((Polynomial.CAlgHom : A →ₐ[ℂ] Polynomial A).comp
    (Ideal.Quotient.mkₐ ℂ (Ideal.span {H}))).toRingHom

lemma source_equation : sourcePoint.equation = 0 := by
  rw [sourcePoint, Point.map_equation]
  change Polynomial.C (Ideal.Quotient.mk (Ideal.span {H}) H) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton H)), Polynomial.C_0]

lemma source_p_regular : IsLeftRegular sourcePoint.p := polynomial_C_regular p_regular

lemma source_p_cube (r : Polynomial A) (h : sourcePoint.p ^ 3 * r = 0) : r = 0 :=
  isLeftRegular_iff_right_eq_zero_of_mul.mp (source_p_regular.pow 3) r h

def model : Point P × P := decode parameters J

lemma model_equation : model.1.equation = 0 := decode_equation _ _

def coefficientMap : A →ₐ[ℂ] P :=
  Ideal.Quotient.liftₐ (Ideal.span {H}) model.1.eval (by
    have hle : Ideal.span {H} ≤ RingHom.ker model.1.eval.toRingHom := by
      apply Ideal.span_le.mpr
      intro r hr
      rw [Set.mem_singleton_iff] at hr
      subst r
      change model.1.eval H = 0
      rw [Point.eval_equation, model_equation]
    exact fun r hr => hle hr)

def forward : Polynomial A →ₐ[ℂ] P :=
  Polynomial.eval₂AlgHom coefficientMap model.2 (fun _ => Commute.all _ _)

def backward : P →ₐ[ℂ] Polynomial A :=
  (paramPoint (encode sourcePoint Polynomial.X).1 (encode sourcePoint Polynomial.X).2).eval

@[simp] lemma forward_X : forward Polynomial.X = model.2 := by simp [forward]

@[simp] lemma coefficientMap_mk (r : P) :
    coefficientMap (Ideal.Quotient.mk (Ideal.span {H}) r) = model.1.eval r := by
  exact Ideal.Quotient.lift_mk _ _ _

@[simp] lemma forward_C (r : A) : forward (Polynomial.C r) = coefficientMap r := by
  simp [forward]

lemma forward_source : sourcePoint.map forward.toRingHom = model.1 := by
  apply Point.ext <;>
    simp [sourcePoint, Point.map, universal, Point.eval, p, s, u, F, J]

lemma forward_backward : forward.comp backward = AlgHom.id ℂ P := by
  have he := encode_map sourcePoint Polynomial.X forward.toRingHom
  rw [forward_source] at he
  change ((encode sourcePoint Polynomial.X).1.map forward.toRingHom,
    forward (encode sourcePoint Polynomial.X).2) = encode model.1 (forward Polynomial.X) at he
  rw [forward_X] at he
  change _ = encode (decode parameters J).1 (decode parameters J).2 at he
  rw [encode_decode] at he
  unfold backward
  rw [Point.map_eval (R := Polynomial A) (S := P) _ forward, paramPoint_map]
  have he₁ : (encode sourcePoint Polynomial.X).1.map forward.toRingHom = parameters :=
    congrArg Prod.fst he
  have he₂ : forward.toRingHom (encode sourcePoint Polynomial.X).2 = J :=
    congrArg Prod.snd he
  rw [he₁, he₂]
  exact Point.universal_eval_id

lemma backward_model :
    (model.1.map backward.toRingHom, backward model.2) = (sourcePoint, Polynomial.X) := by
  have hp := parameters_eval (encode sourcePoint Polynomial.X).1 (encode sourcePoint Polynomial.X).2
  have hd := decode_map (R := P) (S := Polynomial A) parameters J backward.toRingHom
  have hp₁ : parameters.map backward.toRingHom = (encode sourcePoint Polynomial.X).1 := hp.1
  have hp₂ : backward.toRingHom J = (encode sourcePoint Polynomial.X).2 := hp.2
  rw [hp₁, hp₂] at hd
  exact hd.trans (decode_encode sourcePoint Polynomial.X source_equation source_p_cube)

lemma backward_forward : backward.comp forward = AlgHom.id ℂ (Polynomial A) := by
  apply Polynomial.algHom_ext'
  · apply Ideal.Quotient.algHom_ext ℂ
    apply MvPolynomial.algHom_ext
    intro i
    have h := congrArg (fun q : Point (Polynomial A) =>
      ![q.p, q.s, q.u, q.f, q.j] i) (congrArg Prod.fst backward_model)
    simp only [AlgHom.comp_apply, Polynomial.CAlgHom_apply, Ideal.Quotient.mkₐ_eq_mk,
      forward_C, coefficientMap_mk, AlgHom.id_apply]
    fin_cases i <;>
      simpa [Point.eval, sourcePoint, Point.map, universal, p, s, u, F, J] using h
  · simpa using congrArg Prod.snd backward_model

/-- The explicit scalar-preserving polynomial cylinder isomorphism. -/
def equivalence : Polynomial A ≃ₐ[ℂ] P :=
  AlgEquiv.ofAlgHom forward backward forward_backward backward_forward

end ComplexCancellation.Cylinder

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/Kernel.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.LND
open Polynomial
variable {k R : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R]

lemma inv_factorial_succ (n : ℕ) :
    ((n + 1 : ℕ) : k) * ((n + 1).factorial : k)⁻¹ = (n.factorial : k)⁻¹ := by
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
  have hn : ((n + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

lemma derivative_orbit (D : Derivation k R R) (hD : LocallyNilpotent D) (r : R) :
    (orbit D hD r).derivative = orbit D hD (D r) := by
  ext n
  rw [Polynomial.coeff_derivative, orbit_coeff, orbit_coeff,
    ← Function.iterate_succ_apply]
  rw [mul_comm, ← Nat.cast_succ, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    inv_factorial_succ]

lemma kernel_factorially_closed [IsDomain R] (D : Derivation k R R)
    (hD : LocallyNilpotent D) {r s : R} (hr : r ≠ 0) (hs : s ≠ 0)
    (hrs : D (r * s) = 0) : D r = 0 ∧ D s = 0 := by
  have hor : orbit D hD r ≠ 0 := by
    intro h
    have := congrArg (fun p : R[X] => p.coeff 0) h
    simp at this
    exact hr this
  have hos : orbit D hD s ≠ 0 := by
    intro h
    have := congrArg (fun p : R[X] => p.coeff 0) h
    simp at this
    exact hs this
  have hp := (orbit_constant_iff D hD (r*s)).mpr hrs
  rw [orbit_mul] at hp
  have hn := congrArg Polynomial.natDegree hp
  rw [natDegree_mul hor hos, natDegree_C] at hn
  have hnr : (orbit D hD r).natDegree = 0 := by omega
  have hns : (orbit D hD s).natDegree = 0 := by omega
  constructor
  · apply (orbit_constant_iff D hD r).mp
    simpa using eq_C_of_natDegree_eq_zero hnr
  · apply (orbit_constant_iff D hD s).mp
    simpa using eq_C_of_natDegree_eq_zero hns

end ComplexCancellation.LND
namespace ComplexCancellation.LND
open Polynomial
variable {k R : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R] [IsDomain R]

lemma fixed_of_dvd (D : Derivation k R R) (hD : LocallyNilpotent D)
    {r : R} (hr : r ∣ D r) : D r = 0 := by
  obtain ⟨s, hs⟩ := hr
  have hdvd : orbit D hD r ∣ (orbit D hD r).derivative := by
    rw [derivative_orbit, hs, orbit_mul]
    exact dvd_mul_right _ _
  have hz := Polynomial.dvd_derivative_iff.mp hdvd
  rw [derivative_orbit] at hz
  apply orbit_injective D hD
  change orbitHom D hD (D r) = orbitHom D hD 0
  rw [map_zero]
  exact hz

lemma polynomial_dX_constant (D : Derivation k k[X] k[X]) (hD : LocallyNilpotent D) :
    D X = C ((D X).coeff 0) := by
  have hformula (f : k[X]) : D f = f.derivative * D X := by
    have he : Polynomial.mkDerivation k (D X) = D := by ext; simp
    calc D f = Polynomial.mkDerivation k (D X) f := congrArg (fun E : Derivation k k[X] k[X] => E f) he.symm
      _ = _ := by simp [Polynomial.mkDerivation_apply, smul_eq_mul]
  have hzero : D (D X) = 0 := fixed_of_dvd D hD (by
    rw [hformula (D X)]; exact dvd_mul_left _ _)
  by_cases hx : D X = 0
  · simp [hx]
  · have hp : (D X).derivative = 0 := by
      rw [hformula, mul_eq_zero] at hzero
      exact hzero.resolve_right hx
    exact Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hp)

end ComplexCancellation.LND

namespace ComplexCancellation.LND
variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

lemma nilpotent_add (D : Derivation k R R) {r s : R}
    (hr : ∃ n, (D : R → R)^[n] r = 0) (hs : ∃ n, (D : R → R)^[n] s = 0) :
    ∃ n, (D : R → R)^[n] (r+s) = 0 := by
  obtain ⟨n, hn⟩ := hr
  obtain ⟨m, hm⟩ := hs
  refine ⟨n+m, ?_⟩
  rw [iterate_add, iterate_eq_zero_of_le D hn (Nat.le_add_right _ _),
    iterate_eq_zero_of_le D hm (Nat.le_add_left _ _), add_zero]

lemma nilpotent_mul (D : Derivation k R R) {r s : R}
    (hr : ∃ n, (D : R → R)^[n] r = 0) (hs : ∃ n, (D : R → R)^[n] s = 0) :
    ∃ n, (D : R → R)^[n] (r*s) = 0 := by
  obtain ⟨n, hn⟩ := hr
  obtain ⟨m, hm⟩ := hs
  refine ⟨n+m, ?_⟩
  rw [iterate_leibniz]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ hij
  have hij' : i+j = n+m := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  by_cases hi : n ≤ i
  · rw [iterate_eq_zero_of_le D hn hi, zero_mul, nsmul_zero]
  · rw [iterate_eq_zero_of_le D hm (by omega : m ≤ j), mul_zero, nsmul_zero]

lemma mvPolynomial_locallyNilpotent {σ : Type*}
    (D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k))
    (hX : ∀ i, ∃ n : ℕ, (D : _ → _)^[n] (MvPolynomial.X i) = 0) :
    LocallyNilpotent D := by
  intro r
  induction r using MvPolynomial.induction_on with
  | C c => exact ⟨1, by simp⟩
  | add r s hr hs => exact nilpotent_add D hr hs
  | mul_X r i hr => exact nilpotent_mul D hr (hX i)

end ComplexCancellation.LND

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/Dimension.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation

theorem finiteType : Algebra.FiniteType ℂ A := inferInstance

instance domain : IsDomain A :=
  Function.Injective.isDomain Cylinder.coefficientMap (by
    intro r s hrs
    apply Polynomial.C_injective
    apply Cylinder.equivalence.injective
    simpa only [Cylinder.equivalence, AlgEquiv.ofAlgHom_apply,
      Cylinder.forward_C] using hrs)

instance noetherian : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A

theorem dimension : ringKrullDim A = 4 := by
  have hd : ringKrullDim A + 1 = 5 := by
    rw [← Polynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_of_ringEquiv Cylinder.equivalence.toRingEquiv,
      MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field, zero_add]
    simp
  generalize ringKrullDim A = d at *
  induction d using WithBot.recBotCoe with
  | bot => simp at hd
  | coe d =>
    have hd' : d + 1 = 5 := WithBot.coe_inj.mp (by
      simpa only [WithBot.coe_add, WithBot.coe_one, WithBot.coe_ofNat] using hd)
    induction d using ENat.recTopCoe with
    | top => simp at hd'
    | coe n =>
      have hd'' : n + 1 = 5 := by exact_mod_cast hd'
      have hn : n = 4 := by omega
      subst n
      rfl

theorem stabilization : Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 5) ℂ) :=
  ⟨Cylinder.equivalence⟩

end ComplexCancellation

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/DeterminantRigidity.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.Determinant
open MvPolynomial

def δP : Derivation ℂ Poly Poly := MvPolynomial.mkDerivation ℂ ![0,0,X 0,X 1,0]
def ηP : Derivation ℂ Poly Poly := MvPolynomial.mkDerivation ℂ ![X 2,X 3,0,0,0]

lemma δP_relation : δP relation = 0 := by
  simp [δP, relation, Derivation.leibniz, smul_eq_mul]
  ring
lemma ηP_relation : ηP relation = 0 := by
  simp [ηP, relation, Derivation.leibniz, smul_eq_mul]
  ring

def δ : Derivation ℂ T T := QuotientDerivation.derivation _ δP
  (QuotientDerivation.span_singleton_stable δP (by rw [δP_relation]; exact Ideal.zero_mem _))
def η : Derivation ℂ T T := QuotientDerivation.derivation _ ηP
  (QuotientDerivation.span_singleton_stable ηP (by rw [ηP_relation]; exact Ideal.zero_mem _))
def Euler : Derivation ℂ T T := ⁅δ,η⁆

@[simp] lemma δ_π (r : Poly) : δ (π r) = π (δP r) := rfl
@[simp] lemma η_π (r : Poly) : η (π r) = π (ηP r) := rfl
@[simp] lemma δ_a : δ a = 0 := by simp [a, δP]
@[simp] lemma δ_d : δ d = 0 := by simp [d, δP]
@[simp] lemma δ_b : δ b = a := by simp [a, b, δP]
@[simp] lemma δ_c : δ c = d := by simp [d, c, δP]
@[simp] lemma δ_u : δ u = 0 := by simp [u, δP]
@[simp] lemma η_a : η a = b := by simp [a, b, ηP]
@[simp] lemma η_d : η d = c := by simp [d, c, ηP]
@[simp] lemma η_b : η b = 0 := by simp [b, ηP]
@[simp] lemma η_c : η c = 0 := by simp [c, ηP]
@[simp] lemma η_u : η u = 0 := by simp [u, ηP]
@[simp] lemma Euler_a : Euler a = a := by simp [Euler, Derivation.commutator_apply]
@[simp] lemma Euler_d : Euler d = d := by simp [Euler, Derivation.commutator_apply]
@[simp] lemma Euler_b : Euler b = -b := by simp [Euler, Derivation.commutator_apply]
@[simp] lemma Euler_c : Euler c = -c := by simp [Euler, Derivation.commutator_apply]
@[simp] lemma Euler_u : Euler u = 0 := by simp [Euler, Derivation.commutator_apply]

lemma derivation_ext {D₁ D₂ : Derivation ℂ T T}
    (hX : ∀ i : Fin 5, D₁ (π (X i)) = D₂ (π (X i))) : D₁ = D₂ := by
  apply Derivation.ext
  intro r
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (Ideal.span {relation}) r
  change D₁ (π r) = D₂ (π r)
  induction r using MvPolynomial.induction_on with
  | C z => simp [π]
  | add r s hr hs => simp only [map_add, hr, hs]
  | mul_X r i hr => simp only [map_mul, Derivation.leibniz, hr, hX]

lemma η_locallyNilpotent : LND.LocallyNilpotent η := by
  apply QuotientDerivation.locallyNilpotent
  apply LND.mvPolynomial_locallyNilpotent
  intro i
  refine ⟨2, ?_⟩
  fin_cases i <;> simp [Function.iterate_succ_apply', ηP]

lemma Euler_η (r : T) : Euler (η r) = η (Euler r) - (2 : ℂ) • η r := by
  have h : ⁅Euler,η⁆ = (-2 : ℂ) • η := by
    apply derivation_ext
    intro i
    fin_cases i <;>
      simp [Euler, Derivation.commutator_apply, δ_π, η_π, δP, ηP, Derivation.smul_apply] <;>
      module
  have hr := DFunLike.congr_fun h r
  simp only [Derivation.commutator_apply, Derivation.smul_apply] at hr
  rw [neg_smul] at hr
  linear_combination hr

/-- Exact infinitesimal formulation of a fixed fiber-weight shift. -/
def FiberShift (E : Derivation ℂ T T) (e : ℤ) : Prop :=
  ∀ r, Euler (E r) - E (Euler r) = (e : ℂ) • E r

lemma fixed_coefficients_contradiction (E : Derivation ℂ T T)
    (hE : E ≠ 0) (hln : LND.LocallyNilpotent E) (e : ℤ) (he : e ≤ 0)
    (hshift : FiberShift E e) (ha : E a = 0) (hd : E d = 0) (hu : E u = 0) : False := by
  let h := c * E b - b * E c
  have hrel : a * E c = d * E b := by
    have hh := congrArg E determinant
    simp only [map_sub, Derivation.leibniz, ha, hd, smul_eq_mul, mul_zero, add_zero, zero_add, Derivation.map_one_eq_zero] at hh
    linear_combination hh
  have hb : E b = h*a := by dsimp [h]; linear_combination -(E b) * determinant + b * hrel
  have hc : E c = h*d := by dsimp [h]; linear_combination -(E c) * determinant + c * hrel
  have hder : E = h • δ := by
    apply derivation_ext
    intro i
    fin_cases i
    · change E a = h * δ a; simp only [ha, δ_a, mul_zero]
    · change E d = h * δ d; simp only [hd, δ_d, mul_zero]
    · change E b = h * δ b; simpa only [δ_b] using hb
    · change E c = h * δ c; simpa only [δ_c] using hc
    · change E u = h * δ u; simp only [hu, δ_u, mul_zero]
  have hn : h ≠ 0 := by
    intro hh
    apply hE
    rw [hder, hh]
    apply Derivation.ext
    intro r
    change (0:T) * δ r = 0
    exact zero_mul _
  have hfix : δ h = 0 := by
    have hh : E h = 0 := LND.fixed_of_dvd E hln (by
      rw [hder, Derivation.smul_apply, smul_eq_mul]
      exact dvd_mul_right _ _)
    rw [hder, Derivation.smul_apply, smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left hn
  have hweight : Euler h = ((e-2 : ℤ) : ℂ) • h := by
    have hb' := hshift b
    have hc' := hshift c
    simp only [Euler_b, Euler_c, map_neg] at hb' hc'
    dsimp [h]
    simp only [map_sub, Derivation.leibniz, Euler_b, Euler_c, smul_eq_mul]
    simp only [Int.cast_smul_eq_zsmul, zsmul_eq_mul] at hb' hc' ⊢
    push_cast
    linear_combination c * hb' - b * hc'
  exact hn (SL2.no_negative_highest δ.toLinearMap η.toLinearMap Euler.toLinearMap
    (fun r => rfl) Euler_η h (e-2) (by omega) hfix hweight (η_locallyNilpotent h))

end ComplexCancellation.Determinant

namespace ComplexCancellation.Determinant
open MvPolynomial
local instance instWeightedCompat {ι : Type*} {S : Type*} [CommSemiring S] (w : ι → ℤ) :
    GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule S w) :=
  MvPolynomial.weightedGradedAlgebra S w

def auxWeight : Fin 5 → ℤ := ![0,3,-3,0,2]
abbrev auxPoly : ℤ → Submodule ℂ Poly := weightedHomogeneousSubmodule ℂ auxWeight
abbrev aux : ℤ → Submodule ℂ T := QuotientGrading.pieces auxPoly π

lemma relation_aux : relation ∈ auxPoly 0 := by
  have h1 := (isWeightedHomogeneous_X (R := ℂ) auxWeight 0).mul
    (isWeightedHomogeneous_X (R := ℂ) auxWeight 3)
  have h2 := (isWeightedHomogeneous_X (R := ℂ) auxWeight 2).mul
    (isWeightedHomogeneous_X (R := ℂ) auxWeight 1)
  have h1' : IsWeightedHomogeneous auxWeight (X 0 * X 3 : Poly) 0 := by
    simpa [auxWeight] using h1
  have h2' : IsWeightedHomogeneous auxWeight (X 2 * X 1 : Poly) 0 := by
    simpa [auxWeight] using h2
  exact (h1'.sub h2').sub (isWeightedHomogeneous_one ℂ auxWeight)

lemma aux_ker : (RingHom.ker π).IsHomogeneous auxPoly := by
  change (RingHom.ker (Ideal.Quotient.mk (Ideal.span {relation}))).IsHomogeneous _
  rw [Ideal.mk_ker]
  apply Ideal.homogeneous_span
  intro r hr
  have hr' : r = relation := Set.mem_singleton_iff.mp hr
  subst r
  exact ⟨0, relation_aux⟩

instance auxGrading : GradedAlgebra aux :=
  QuotientGrading.grading auxPoly π (Ideal.Quotient.mkₐ_surjective _ _) aux_ker

lemma aux_X (i : Fin 5) : π (X i) ∈ aux (auxWeight i) :=
  ⟨X i, isWeightedHomogeneous_X (R := ℂ) auxWeight i, rfl⟩
lemma aux_a : a ∈ aux 0 := aux_X 0
lemma aux_d : d ∈ aux 3 := aux_X 1
lemma aux_b : b ∈ aux (-3) := aux_X 2
lemma aux_c : c ∈ aux 0 := aux_X 3
lemma aux_u : u ∈ aux 2 := aux_X 4
lemma aux_N : d ^ 2 + a ^ 2 * u ^ 3 ∈ aux 6 := by
  have hd := SetLike.pow_mem_graded 2 aux_d
  have ha := SetLike.pow_mem_graded 2 aux_a
  have hu := SetLike.pow_mem_graded 3 aux_u
  have hi := SetLike.mul_mem_graded ha hu
  norm_num at hd hi
  exact Submodule.add_mem _ hd hi
lemma aux_a3b : a ^ 3 * b ∈ aux (-3) := by
  have ha := SetLike.pow_mem_graded 3 aux_a
  have hi := SetLike.mul_mem_graded ha aux_b
  norm_num at hi
  exact hi

lemma Euler_aux {r : T} {i : ℤ} (hr : r ∈ aux i) : Euler r ∈ aux i := by
  have he : Euler = GradedLND.component aux Euler 0 := by
    apply derivation_ext
    intro j
    rw [GradedLND.component_of_mem aux Euler 0 (aux_X j), add_zero]
    apply (GradedLND.proj_of_mem aux _).symm
    fin_cases j
    · change Euler a ∈ aux 0
      simpa only [Euler_a] using aux_a
    · change Euler d ∈ aux 3
      simpa only [Euler_d] using aux_d
    · change Euler b ∈ aux (-3)
      simpa only [Euler_b] using Submodule.neg_mem (aux (-3)) aux_b
    · change Euler c ∈ aux 0
      simpa only [Euler_c] using Submodule.neg_mem (aux 0) aux_c
    · change Euler u ∈ aux 2
      simpa only [Euler_u] using Submodule.zero_mem (aux 2)
  rw [he]
  simpa only [add_zero] using GradedLND.component_homogeneous aux Euler 0 hr

lemma Euler_proj (r : T) (i : ℤ) :
    Euler (GradedLND.proj aux i r) = GradedLND.proj aux i (Euler r) := by
  induction r using DirectSum.Decomposition.inductionOn aux with
  | zero => simp
  | @homogeneous j r =>
    by_cases hji : j = i
    · subst j
      rw [GradedLND.proj_of_mem aux r.2, GradedLND.proj_of_mem aux (Euler_aux r.2)]
    · rw [GradedLND.proj_of_mem_ne aux r.2 hji,
        GradedLND.proj_of_mem_ne aux (Euler_aux r.2) hji, map_zero]
  | add r s hr hs => simp only [map_add, hr, hs]

lemma component_fiberShift {E : Derivation ℂ T T} {e : ℤ} (hE : FiberShift E e)
    (j : ℤ) : FiberShift (GradedLND.component aux E j) e := by
  intro r
  induction r using DirectSum.Decomposition.inductionOn aux with
  | zero => simp
  | @homogeneous i r =>
    rw [GradedLND.component_of_mem aux E j r.2,
      GradedLND.component_of_mem aux E j (Euler_aux r.2), Euler_proj,
      ← map_sub, hE, map_smul]
  | add r s hr hs => simp only [map_add, smul_add]; linear_combination hr + hs

lemma nonzero_base_X (i : Fin 4) : baseMap (X i) ≠ 0 := by
  intro h
  exact X_ne_zero i (baseMap_injective (h.trans (map_zero _).symm))
lemma a_ne_zero : a ≠ 0 := by simpa [baseMap, baseValues] using nonzero_base_X 1
lemma d_ne_zero : d ≠ 0 := by simpa [baseMap, baseValues] using nonzero_base_X 2
lemma u_ne_zero : u ≠ 0 := by simpa [baseMap, baseValues] using nonzero_base_X 0
lemma N_ne_zero : d ^ 2 + a ^ 2 * u ^ 3 ≠ 0 := by
  intro h
  have he : baseMap (X 2 ^ 2 + X 1 ^ 2 * X 0 ^ 3) = 0 := by
    simpa [baseMap, baseValues] using h
  have hp : (X 2 ^ 2 + X 1 ^ 2 * X 0 ^ 3 : Base) = 0 :=
    baseMap_injective (he.trans (map_zero _).symm)
  have hz := congrArg (MvPolynomial.eval (fun i : Fin 4 => if i = 2 then (1 : ℂ) else 0)) hp
  simp at hz

lemma nonsquare_u (z : K) : z ^ 2 ≠ -(embedding u) ^ 3 := by
  have he : embedding u = RatFunc.X := by
    change embedding (π (X 4)) = _
    rw [embedding_π]
    simp only [eval, aeval_X]
    change baseEmbedding (X 0) = _
    exact baseEmbedding_X_zero
  rw [he]
  exact Rigidity.ratFunc_X_cube_nonsquare z

/-- Rigidity for the determinant algebra with its fiber Euler operator. -/
theorem rigidity (E : Derivation ℂ T T) (hln : LND.LocallyNilpotent E)
    (e : ℤ) (he : e ≤ 0) (hshift : FiberShift E e) (hv : E (E v) = 0) : E = 0 := by
  by_contra hE
  obtain ⟨j, hj, hbound, htopln⟩ := GradedLND.highest aux E hE hln
  let E' := GradedLND.component aux E j
  have hN : E' (E' (d ^ 2 + a ^ 2 * u ^ 3)) = 0 := by
    have ht := (GradedLND.iterate_top aux hbound aux_N 2).2
    have hl := (GradedLND.iterate_top aux hbound aux_a3b 2).1
    have hlow : GradedLND.proj aux (6+2*j) (E (E (a^3*b))) = 0 := by
      apply GradedLND.proj_filtration aux hl
      omega
    have heq : E (E (d ^ 2 + a ^ 2 * u ^ 3)) = E (E (a^3*b)) := by
      dsimp [v] at hv
      simp only [map_sub, map_add] at hv ⊢
      linear_combination -hv
    change GradedLND.proj aux (6+2*j) (E (E (d^2+a^2*u^3))) = E' (E' _) at ht
    rw [heq, hlow] at ht
    exact ht.symm
  obtain ⟨ha, hd, hu⟩ := LND.fixed_of_square_cube E' htopln embedding embedding_injective
    a_ne_zero d_ne_zero u_ne_zero N_ne_zero hN nonsquare_u
  exact fixed_coefficients_contradiction E' hj htopln e he (component_fiberShift hshift j) ha hd hu

end ComplexCancellation.Determinant

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/Order.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.LND
open Polynomial
variable {k R : Type*} [Field k] [CharZero k] [CommRing R] [IsDomain R] [Algebra k R]

omit [CharZero k] [IsDomain R] in
lemma orbit_ne_zero (D : Derivation k R R) (hD : LocallyNilpotent D) {r : R} (hr : r ≠ 0) :
    orbit D hD r ≠ 0 := by
  intro h
  apply hr
  simpa using congrArg (fun f : R[X] => f.coeff 0) h

def order (D : Derivation k R R) (hD : LocallyNilpotent D) (r : R) : ℕ :=
  (orbit D hD r).natDegree

lemma order_mul (D : Derivation k R R) (hD : LocallyNilpotent D) {r s : R}
    (hr : r ≠ 0) (hs : s ≠ 0) : order D hD (r*s) = order D hD r + order D hD s := by
  exact (congrArg natDegree (orbit_mul D hD r s)).trans
    (natDegree_mul (orbit_ne_zero D hD hr) (orbit_ne_zero D hD hs))

omit [CharZero k] [IsDomain R] in
lemma order_zero_iff (D : Derivation k R R) (hD : LocallyNilpotent D) (r : R) :
    order D hD r = 0 ↔ D r = 0 := by
  rw [← orbit_constant_iff D hD r]
  constructor
  · intro hr
    simpa using eq_C_of_natDegree_eq_zero hr
  · intro h
    simp only [order, h, natDegree_C]

lemma order_derivative (D : Derivation k R R) (hD : LocallyNilpotent D) {r : R}
    (hr : D r ≠ 0) : order D hD (D r) + 1 = order D hD r := by
  let : CharZero R := Algebra.charZero_of_charZero k R
  have hpos : 0 < order D hD r := Nat.pos_of_ne_zero (mt (order_zero_iff D hD r).mp hr)
  change (orbit D hD (D r)).natDegree+1 = _
  rw [← derivative_orbit, natDegree_derivative]
  change order D hD r - 1 + 1 = order D hD r
  omega

/-- Dividing a locally nilpotent derivation by a nonzero common factor still
produces a locally nilpotent derivation, even if the factor is not invariant. -/
lemma cancel_factor_locallyNilpotent {S : Type*} [CommRing S] [Algebra k S]
    (f : S →ₐ[k] R) (hf : Function.Injective f)
    (D : Derivation k R R) (hD : LocallyNilpotent D)
    (E : Derivation k S S) {c : R} (hc : c ≠ 0)
    (h : ∀ r : S, D (f r) = c * f (E r)) : LocallyNilpotent E := by
  intro r
  induction hn : order D hD (f r) using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    by_cases her : E r = 0
    · exact ⟨1, her⟩
    · have hfer : f (E r) ≠ 0 := by simpa only [map_zero] using hf.ne her
      have hdr : D (f r) ≠ 0 := by rw [h]; exact mul_ne_zero hc hfer
      have ho := order_derivative D hD hdr
      rw [h, order_mul D hD hc hfer, hn] at ho
      obtain ⟨m, hm⟩ := ih (order D hD (f (E r))) (by omega) (E r) rfl
      exact ⟨m+1, by simpa only [Function.iterate_succ_apply] using hm⟩

end ComplexCancellation.LND

namespace ComplexCancellation.LND
variable {k R S : Type*} [Field k] [CharZero k] [CommRing R] [IsDomain R]
  [CommRing S] [Algebra k S] [Algebra k R]
lemma cancel_factor_square_zero
    (f : S →ₐ[k] R) (hf : Function.Injective f)
    (D : Derivation k R R) (hD : LocallyNilpotent D)
    (E : Derivation k S S) {c : R} (hc : c ≠ 0)
    (h : ∀ r : S, D (f r)=c*f (E r)) (v : S)
    (ho : order D hD (f v) ≤ 2*order D hD c) : E (E v)=0 := by
  by_contra hEE
  have hE : E v ≠ 0 := by intro he; apply hEE; rw [he,map_zero]
  have hn (r : S) (hr : E r ≠ 0) :
      order D hD c + order D hD (f (E r)) + 1 = order D hD (f r) := by
    have hfr : f (E r) ≠ 0 := by simpa only [map_zero] using hf.ne hr
    have hdr : D (f r) ≠ 0 := by rw [h]; exact mul_ne_zero hc hfr
    have he := order_derivative D hD hdr
    rwa [h,order_mul D hD hc hfr] at he
  have h₁ := hn v hE
  have h₂ := hn (E v) hEE
  omega
end ComplexCancellation.LND

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/Rees.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.Rees
open MvPolynomial
abbrev Poly := MvPolynomial (Fin 6) ℂ
def xp : Poly := X 2^2+X 3^3+X 1^2*X 4
def relation : Poly := xp^2*X 4-(1+2*X 2*xp)*X 5-X 1^2*X 5^2-X 0^3*X 1*X 3
abbrev B := Poly ⧸ Ideal.span {relation}
def π : Poly →ₐ[ℂ] B := Ideal.Quotient.mkₐ ℂ _
def q : B := π (X 0)
lemma relation_zero : π relation=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
lemma q_regular : IsLeftRegular q := by
  apply Cylinder.regular_quotient_of_prime (MvPolynomial.X_prime (i := 0))
  intro h
  have he := map_dvd (MvPolynomial.eval (fun i : Fin 6 => if i=5 then (1:ℂ) else 0)) h
  norm_num [relation,xp,Fin.ext_iff] at he
abbrev L := LaurentPolynomial A
def c : A →ₐ[ℂ] L := IsScalarTower.toAlgHom ℂ A L
def aπ : P →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ _
def a (i : Fin 5) : L := c (aπ (X i))
def values : Fin 6 → L := ![LaurentPolynomial.T 1,a 0*LaurentPolynomial.T (-1),
  a 1,a 2,a 3*LaurentPolynomial.T 2,a 4*LaurentPolynomial.T 2]
def eval : Poly →ₐ[ℂ] L := aeval values
lemma eval_xp : eval xp = c (aπ ComplexCancellation.x) := by
  simp only [xp,eval,aeval_X,values,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one,
    ComplexCancellation.x,ComplexCancellation.s,ComplexCancellation.p,ComplexCancellation.u,
    ComplexCancellation.F,map_add,map_mul,map_pow,a]
  have ht : (LaurentPolynomial.T (-1):L)^2*LaurentPolynomial.T 2=1 := by
    rw [LaurentPolynomial.T_pow,← LaurentPolynomial.T_add]; norm_num
  linear_combination c (aπ (X 0))^2*c (aπ (X 3))*ht
lemma eval_relation : eval relation = 0 := by
  have h : c (aπ H) = 0 := by
    rw [show aπ H=0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)),map_zero]
  have hh : eval relation = c (aπ H)*LaurentPolynomial.T 2 := by
    simp only [relation,map_sub,map_mul,map_add,map_pow,map_one,map_ofNat,eval_xp]
    simp only [eval,aeval_X,values,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one]
    simp only [H,ComplexCancellation.F,ComplexCancellation.J,ComplexCancellation.p,
      ComplexCancellation.s,ComplexCancellation.u,map_sub,map_mul,map_add,map_pow,map_one,map_ofNat,a]
    have ht : (LaurentPolynomial.T (-1):L)^2*LaurentPolynomial.T 2=1 := by
      rw [LaurentPolynomial.T_pow,← LaurentPolynomial.T_add]; norm_num
    have ht' : (LaurentPolynomial.T 1:L)^3*LaurentPolynomial.T (-1)=LaurentPolynomial.T 2 := by
      rw [LaurentPolynomial.T_pow,← LaurentPolynomial.T_add]; norm_num
    linear_combination
      -(c (aπ (X 0)))^2*c (aπ (X 4))^2*LaurentPolynomial.T 2*ht -
      c (aπ (X 0))*c (aπ (X 2))*ht'

  rw [hh,h,zero_mul]
def embedding : B →ₐ[ℂ] L := Ideal.Quotient.liftₐ _ eval (by
  intro r hr
  obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hr
  rw [map_mul,eval_relation,zero_mul])
@[simp] lemma embedding_π (r : Poly) : embedding (π r)=eval r := Ideal.Quotient.lift_mk _ _ _

abbrev Bq := Localization.Away q
def loc : B →ₐ[ℂ] Bq := IsScalarTower.toAlgHom ℂ B Bq
def Q : Bqˣ := (IsLocalization.Away.algebraMap_isUnit q).unit
lemma Q_val : (Q : Bq)=loc q := IsUnit.unit_spec _
lemma loc_injective : Function.Injective loc := by
  apply IsLocalization.injectiveₛ (M := Submonoid.powers q) Bq
  rintro r ⟨n,rfl⟩
  exact isLeftRegular_iff_isRegular.mp (q_regular.pow n)
def backValues : Fin 5 → Bq := ![(Q:Bq)*loc (π (X 1)),loc (π (X 2)),
  loc (π (X 3)),(↑(Q⁻¹):Bq)^2*loc (π (X 4)),(↑(Q⁻¹):Bq)^2*loc (π (X 5))]
def backEval : P →ₐ[ℂ] Bq := aeval backValues
lemma backEval_x : backEval ComplexCancellation.x = loc (π xp) := by
  simp only [ComplexCancellation.x,ComplexCancellation.p,ComplexCancellation.s,
    ComplexCancellation.u,ComplexCancellation.F,backEval,map_add,map_mul,map_pow,aeval_X,
    backValues,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one,xp]
  simp only [mul_pow]
  have h : (Q:Bq)^2*(↑(Q⁻¹):Bq)^2=1 := by rw [← mul_pow,Units.mul_inv,one_pow]
  linear_combination loc (π (X 1))^2*loc (π (X 4))*h
lemma backEval_H : backEval H=0 := by
  have h : loc (π relation)=0 := by rw [relation_zero,map_zero]
  have he : (Q:Bq)^2*backEval H=loc (π relation) := by
    simp only [H,map_sub,map_mul,map_add,map_pow,map_one,map_ofNat,backEval_x]
    simp only [ComplexCancellation.p,ComplexCancellation.s,ComplexCancellation.u,
      ComplexCancellation.F,ComplexCancellation.J,backEval,aeval_X,backValues,
      Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one]
    simp only [relation,map_sub,map_mul,map_add,map_pow,map_one,map_ofNat]
    rw [show loc (π (X 0))=(Q:Bq) from Q_val.symm]
    have h2 : (Q:Bq)^2*(↑(Q⁻¹):Bq)^2=1 := by rw [← mul_pow,Units.mul_inv,one_pow]
    have h4 : (Q:Bq)^4*(↑(Q⁻¹):Bq)^4=1 := by rw [← mul_pow,Units.mul_inv,one_pow]
    linear_combination
      (loc (π xp)^2*loc (π (X 4))-(1+2*loc (π (X 2))*loc (π xp))*loc (π (X 5)))*h2-
      loc (π (X 1))^2*loc (π (X 5))^2*h4
  apply (Q.isUnit.pow 2).mul_right_inj.mp
  rw [mul_zero,he,h]
def backCoefficients : A →ₐ[ℂ] Bq := Ideal.Quotient.liftₐ _ backEval (by
  intro r hr
  obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hr
  rw [map_mul,backEval_H,zero_mul])
@[simp] lemma backCoefficients_aπ (r : P) : backCoefficients (aπ r)=backEval r :=
  Ideal.Quotient.lift_mk _ _ _
def backward : L →ₐ[ℂ] Bq where
  __ := LaurentPolynomial.eval₂ backCoefficients.toRingHom Q
  commutes' r := by
    change LaurentPolynomial.eval₂ backCoefficients.toRingHom Q (LaurentPolynomial.C (algebraMap ℂ A r)) = _
    rw [LaurentPolynomial.eval₂_C]
    exact backCoefficients.commutes r
lemma backward_embedding : backward.comp embedding=loc := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  change backward (eval (X i))=loc (π (X i))
  fin_cases i <;> simp [eval,values,Matrix.cons_val,backward,a,c,backEval,backValues,
    backCoefficients_aπ,IsScalarTower.toAlgHom]
  · exact Q_val
  · rw [mul_right_comm,Units.mul_inv,one_mul]
  · rw [mul_right_comm,← mul_pow,Units.inv_mul,one_pow,one_mul]
  · rw [mul_right_comm,← mul_pow,Units.inv_mul,one_pow,one_mul]
lemma embedding_injective : Function.Injective embedding := by
  apply Function.Injective.of_comp (f := backward)
  rw [← AlgHom.coe_comp,backward_embedding]
  exact loc_injective
instance : IsDomain B := Function.Injective.isDomain embedding embedding_injective
instance : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℂ B
end ComplexCancellation.Rees

end

end OAI
