import Conjectures.Goldbach.FnsIrreducibility.GoodAway

/- LineSet -/
section
namespace Mazur9
open FNS29 WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

def LineXs {a b : ℤ} (P : GeometricPoint (frey a b)) (x : (AlgebraicClosure ℚ)) : Prop :=
  ∃ (k : ℤ) (y : (AlgebraicClosure ℚ)) (h : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular x y),
    k • P = Point.some x y h

private theorem half_representative {M : Type*} [AddCommGroup M] {p : ℕ} [Fact p.Prime]
    {P : M} (ho : addOrderOf P = p) (k : ℤ) (hn : k • P ≠ 0) :
    ∃ i : Fin (p/2), (i.val+1) • P = k • P ∨ (i.val+1) • P = -(k • P) := by
  let n := (k : ZMod p).val
  have hlt : n < p := (k : ZMod p).val_lt
  have he : n • P = k • P := by
    rw [← natCast_zsmul, eq_comm, ← addOrderOf_dvd_sub_iff_zsmul_eq_zsmul, ho,
      ← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast]
    exact ZMod.natCast_zmod_val _
  have hn0 : n ≠ 0 := fun h => hn (by rw [← he, h, zero_smul])
  by_cases h : n ≤ p/2
  · refine ⟨⟨n-1, by omega⟩, Or.inl ?_⟩
    dsimp only
    rwa [Nat.sub_add_cancel (by omega)]
  · refine ⟨⟨p-n-1, by omega⟩, Or.inr ?_⟩
    dsimp only
    rw [← he]
    apply eq_neg_of_add_eq_zero_left
    rw [← add_smul, show p-n-1+1+n = p by omega, ← ho]
    exact addOrderOf_nsmul_eq_zero _

private theorem half_unique {M : Type*} [AddCommGroup M] {p : ℕ} {P : M}
    (ho : addOrderOf P = p) (hodd : Odd p) (i j : Fin (p/2))
    (h : (i.val+1) • P = (j.val+1) • P ∨ (i.val+1) • P = -((j.val+1) • P)) :
    i = j := by
  rcases h with he | he
  · have hij := nsmul_inj_mod.mp he
    rw [ho, Nat.mod_eq_of_lt (by omega : i.val+1 < p),
      Nat.mod_eq_of_lt (by omega : j.val+1 < p)] at hij
    exact Fin.ext (by omega)
  · obtain ⟨k,hk⟩ := hodd
    have hd : p ∣ (i.val+1) + (j.val+1) := by
      rw (occs := .pos [1]) [← ho]
      rw [addOrderOf_dvd_iff_nsmul_eq_zero, add_smul, he, neg_add_cancel]
    have := Nat.le_of_dvd (by omega) hd
    omega

variable {p : ℕ} {a b : ℤ}

theorem LineXs.map {P : GeometricPoint (frey a b)} {x : (AlgebraicClosure ℚ)} (hx : LineXs P x)
    (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) {m : ℤ} (hm : Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P) :
    LineXs P (g x) := by
  obtain ⟨k,y,h,hk⟩ := hx
  have he := congrArg (Point.map (W' := (frey a b).toAffine) g.toAlgHom) hk
  rw [map_zsmul, hm, ← mul_smul, Point.map_some] at he
  exact ⟨k*m,g y,_,he⟩

theorem line_set (hp : p.Prime) (hp11 : 11 ≤ p)
    (P : GeometricPoint (frey a b)) (hn : P ≠ 0) (ht : p • P = 0)
    (hs : ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P) :
    ∃ s : Finset (AlgebraicClosure ℚ), s.card = p/2 ∧ (∀ x : (AlgebraicClosure ℚ), x ∈ s ↔ LineXs P x) ∧
      (∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∀ x : (AlgebraicClosure ℚ), x ∈ s → g x ∈ s) := by
  let : Fact p.Prime := ⟨hp⟩
  have ho := addOrderOf_eq_prime ht hn
  have hcoord (i : Fin (p/2)) :
      ∃ (x y : (AlgebraicClosure ℚ)) (h : ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular x y),
        (i.val+1) • P = Point.some x y h := by
    cases hQ : (i.val+1) • P with
    | zero =>
      have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hQ
      rw [ho] at hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    | some x y h => exact ⟨x,y,h,rfl⟩
  choose X Y hXY he using hcoord
  have hi : Function.Injective X := by
    intro i j hij
    apply half_unique ho (hp.odd_of_ne_two (by omega)) i j
    rw [he i, he j]
    exact Point.X_eq_iff.mp hij
  let s := Finset.univ.image X
  have hmem (x : (AlgebraicClosure ℚ)) : x ∈ s ↔ LineXs P x := by
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨↑(i.val+1 : ℕ), Y i, hXY i, by rw [natCast_zsmul, he]⟩
    · rintro ⟨k,y,h,hk⟩
      have hkn : k • P ≠ 0 := by rw [hk]; exact Point.some_ne_zero h
      obtain ⟨i,hr⟩ := half_representative ho k hkn
      rw [he i, hk] at hr
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Point.X_eq_iff.mpr hr⟩
  refine ⟨s, ?_, hmem, ?_⟩
  · rw [show s = _ from rfl, Finset.card_image_of_injective _ hi,
      Finset.card_univ, Fintype.card_fin]
  · intro g x hx
    obtain ⟨m,hm⟩ := hs g
    exact (hmem _).mpr (((hmem x).mp hx).map g hm)

end Mazur9
end
