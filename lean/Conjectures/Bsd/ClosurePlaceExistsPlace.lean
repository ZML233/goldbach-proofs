import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.Ring

namespace LocalPlace
open Polynomial IsLocalRing
variable {K k : Type*} [Field K] [Field k]

def Good (R : Subring (K × k)) : Prop := ∀ z ∈ R, z.1 = 0 → z.2 = 0

lemma enlarge (T : Subring (K × k)) (ht : Good T) :
    ∃ R, T ≤ R ∧ Maximal Good R := by
  refine zorn_le_nonempty₀ {R | Good R} ?_ T ht
  intro c hc hchain S hs
  refine ⟨sSup c, ?_, fun _ ha => le_sSup ha⟩
  intro z hz
  obtain ⟨B,hB,hz'⟩ := (Subring.mem_sSup_of_directedOn ⟨S,hs⟩ hchain.directedOn).mp hz
  exact hc hB z hz'

lemma localP (R : Subring (K × k)) (hr : Maximal Good R) :
    IsLocalHom ((RingHom.snd K k).comp R.subtype) := by
  let S : Subring (K × k) :=
    { add_mem' := by
        rintro x y ⟨r,hR,h0,hx⟩ ⟨s,hS,hs,hy⟩
        refine ⟨r*s,R.mul_mem hR hS,mul_ne_zero h0 hs,?_⟩
        rw [mul_add,mul_assoc r s y,mul_comm r s,mul_assoc]
        exact R.add_mem (R.mul_mem hS hx) (R.mul_mem hR hy)
      carrier := {z | ∃ r ∈ R, r.2 ≠ 0 ∧ r*z ∈ R}
      zero_mem' := ⟨1,R.one_mem,one_ne_zero,by simp⟩
      one_mem' := ⟨1,R.one_mem,one_ne_zero,by simp⟩
      neg_mem' := by
        rintro x ⟨r,hR,h0,hx⟩
        exact ⟨r,hR,h0,by rw [mul_neg];exact R.neg_mem hx⟩
      mul_mem' := by
        rintro x y ⟨r,hR,h0,hx⟩ ⟨s,hS,hs,hy⟩
        exact ⟨r*s,R.mul_mem hR hS,mul_ne_zero h0 hs,by rw [mul_mul_mul_comm];exact R.mul_mem hx hy⟩ }
  have hg : Good S := by
    rintro z ⟨r,hr',h0,hz⟩ hz0
    have h := hr.1 _ hz (by simp [hz0])
    exact (mul_eq_zero.mp h).resolve_left h0
  have hs : S ≤ R := hr.2 hg (fun z hz => ⟨1,R.one_mem,one_ne_zero,by simpa⟩)
  constructor
  intro r hu
  have h2 : r.val.2 ≠ 0 := hu.ne_zero
  have h1 : r.val.1 ≠ 0 := fun he => h2 (hr.1 _ r.property he)
  let z : K × k := (r.val.1⁻¹,r.val.2⁻¹)
  have he : r.val * z = 1 := Prod.ext (mul_inv_cancel₀ h1) (mul_inv_cancel₀ h2)
  have hz : z ∈ R := hs ⟨_,r.property,h2,by rw [he]; exact R.one_mem⟩
  exact isUnit_iff_exists_inv.mpr ⟨⟨z,hz⟩, Subtype.ext he⟩

lemma root {B L : Type*} [Field B] [Field L] [IsAlgClosed k]
    (f : B →+* L) (g : B →+* k) (x : L) :
    ∃ y : k, ∀ p : B[X], p.eval₂ f x = 0 → p.eval₂ g y = 0 := by
  let : Algebra B L := f.toAlgebra
  have hn : (minpoly B x).degree ≠ 0 := by
    by_cases hx : IsIntegral B x
    · exact (minpoly.degree_pos hx).ne'
    · simp [minpoly.eq_zero hx]
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_eval₂_eq_zero g _ hn
  refine ⟨y,fun p hp => ?_⟩
  have hd : minpoly B x ∣ p := minpoly.dvd B x (show aeval x p = 0 from hp)
  obtain ⟨q,rfl⟩ := hd
  rw [eval₂_mul,hy,zero_mul]

lemma spec {B S : Type*} [CommRing B] [CommRing S] [IsLocalRing B] [IsLocalRing S]
    [IsAlgClosed k] (i : B →+* S) (g : B →+* k) [IsLocalHom i] [IsLocalHom g] (x : S) :
    ∃ y : k, ∀ p : B[X], p.eval₂ i x = 0 → p.eval₂ g y = 0 := by
  obtain ⟨y,hy⟩ := root (ResidueField.map i) (ResidueField.lift g) (residue S x)
  refine ⟨y,fun p hp => ?_⟩
  have hz := hy (p.map (residue B))
  rw [eval₂_map,eval₂_map,ResidueField.map_comp_residue,ResidueField.lift_comp_residue] at hz
  apply hz
  rw [← hom_eval₂,hp,map_zero]

lemma surj [IsAlgClosed k] (R : Subring (K × k)) (hr : Maximal Good R)
    [IsLocalRing R] (V : ValuationSubring K) (i : R →+* V) [IsLocalHom i]
    (hi : ∀ r : R, (i r).val = r.val.1) : Function.Surjective i := by
  let g := (RingHom.snd K k).comp R.subtype
  have : IsLocalHom g := localP R hr
  intro x
  obtain ⟨y,hy⟩ := spec i g x
  let H : R[X] →+* (K × k) := (V.subtype.comp (eval₂RingHom i x)).prod (eval₂RingHom g y)
  have hs : Good H.range := by
    rintro _ ⟨p,rfl⟩ hp
    apply hy p
    apply V.subtype_injective
    rw [map_zero]
    exact hp
  have hle : R ≤ H.range := by
    intro z hz
    let r : R := ⟨z,hz⟩
    refine ⟨C r,Prod.ext ?_ ?_⟩
    · change (eval₂ i x (C r)).val = z.1
      rw [eval₂_C,hi]
    · change eval₂ g y (C r) = z.2
      rw [eval₂_C]
      rfl
  have hX : H X ∈ R := hr.2 hs hle ⟨X,rfl⟩
  refine ⟨⟨H X,hX⟩,Subtype.ext ?_⟩
  rw [hi]
  change (eval₂ i x (X : R[X])).val = x.val
  rw [eval₂_X]


end LocalPlace

theorem Conjectures.Bsd.ClosurePlaceExistsPlace : (by classical exact ∀ {A : Type*} {K : Type*} {k : Type*} [CommRing A] [Field K] [Field k] [IsLocalRing A] [IsAlgClosed k] (f : A →+* K) (g : A →+* k) [IsLocalHom g], ∃ (V : ValuationSubring K) (i : A →+* V) (p : V →+* k), (∀ a : A, ↑(i a) = f a) ∧ ∀ a : A, p (i a) = g a) := by
  classical
  intro A K k _ _ _ _ _ f g _
  have hg : LocalPlace.Good (f.prod g).range := by
    rintro _ ⟨a,rfl⟩ ha
    change f a = 0 at ha
    change g a = 0
    by_contra he
    exact ((isUnit_of_map_unit g a (isUnit_iff_ne_zero.mpr he)).map f).ne_zero ha
  obtain ⟨R,hR,hr⟩ := LocalPlace.enlarge _ hg
  let π := (RingHom.fst K k).comp R.subtype
  let ρ := (RingHom.snd K k).comp R.subtype
  have : IsLocalHom ρ := LocalPlace.localP R hr
  have : IsLocalRing R := ρ.domain_isLocalRing
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing π
  let i : R →+* V := π.codRestrict V.toSubring hV
  have : IsLocalHom i := hloc
  have hsur := LocalPlace.surj R hr V i (fun _ => rfl)
  have hinj : Function.Injective i := by
    intro r s hrs
    have he : r.val.1 = s.val.1 := congrArg Subtype.val hrs
    have he' := hr.1 _ (R.sub_mem r.property s.property) (sub_eq_zero.mpr he)
    exact Subtype.ext (Prod.ext he (sub_eq_zero.mp he'))
  let e := RingEquiv.ofBijective i ⟨hinj,hsur⟩
  let j := (f.prod g).codRestrict R (fun a => hR ⟨a,rfl⟩)
  refine ⟨V,i.comp j,ρ.comp e.symm.toRingHom,fun _ => rfl,?_⟩
  intro a
  change ρ (e.symm (e (j a))) = g a
  rw [e.symm_apply_apply]
  rfl
