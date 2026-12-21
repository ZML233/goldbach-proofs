import Conjectures.ArxivProblems.BinaryMatching.Pfaffian
import Mathlib.Algebra.MvPolynomial.Eval

open scoped BigOperators

namespace GlynnPfaffDet

open OMA.BGS

abbrev Slot (m : ℕ) := Fin m × Fin 2

/-- One signed product per fixed-point-free involution, with no division. -/
noncomputable def raw {m : ℕ} {R : Type*} [CommRing R] (A : Matrix (Slot m) (Slot m) R) : R :=
  ∑ σ ∈ fpfInvolutions (Slot m), pfTerm A σ

theorem map_term {m : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Slot m) (Slot m) R) (σ : Equiv.Perm (Slot m)) :
    f (pfTerm A σ) = pfTerm (f.mapMatrix A) σ := by
  classical
  unfold pfTerm
  split <;> simp [RingHom.mapMatrix, Matrix.map, map_prod]

theorem map_raw {m : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Slot m) (Slot m) R) :
    f (raw A) = raw (f.mapMatrix A) := by
  classical
  simp only [raw, map_sum, map_term]

private abbrev ord {m : ℕ} : Slot m ≃ Fin (m*2) := finProdFinEquiv

private def make {m : ℕ} {R : Type*} [CommRing R]
    (v : Slot m × Slot m → R) : Matrix (Slot m) (Slot m) R :=
  fun i j => if i = j then 0 else if ord i < ord j then v (i,j) else -v (j,i)

private theorem make_diag {m : ℕ} {R : Type*} [CommRing R]
    (v : Slot m × Slot m → R) (i : Slot m) : make v i i = 0 := by simp [make]

private theorem make_skew {m : ℕ} {R : Type*} [CommRing R]
    (v : Slot m × Slot m → R) (i j : Slot m) : make v j i = -make v i j := by
  by_cases hij : i = j
  · subst j
    simp [make]
  have hne : ord i ≠ ord j := fun h => hij (ord.injective h)
  rcases lt_or_gt_of_ne hne with h | h <;>
    simp [make, hij, Ne.symm hij, h, not_lt_of_ge h.le]

private theorem map_make {m : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (v : Slot m × Slot m → R) : f.mapMatrix (make v) = make (f ∘ v) := by
  ext i j
  change f (make v i j) = make (f ∘ v) i j
  unfold make
  split
  · simp
  · split <;> simp

private theorem make_eq {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Slot m) (Slot m) R)
    (hdiag : ∀ x, A x x = 0) (hskew : ∀ x y, A y x = -A x y) :
    make (fun z => A z.1 z.2) = A := by
  ext i j
  simp only [make]
  split
  · rename_i h
    subst j
    exact (hdiag i).symm
  · split
    · rfl
    · rw [hskew i j, neg_neg]

private theorem universal {m : ℕ} :
    let A : Matrix (Slot m) (Slot m) (MvPolynomial (Slot m × Slot m) ℤ) :=
      make MvPolynomial.X
    raw A ^ 2 = A.det := by
  classical
  let B : Matrix (Slot m) (Slot m) (MvPolynomial (Slot m × Slot m) ℚ) :=
    make MvPolynomial.X
  let f : MvPolynomial (Slot m × Slot m) ℤ →+* MvPolynomial (Slot m × Slot m) ℚ :=
    MvPolynomial.map (Int.castRingHom ℚ)
  let A : Matrix (Slot m) (Slot m) (MvPolynomial (Slot m × Slot m) ℤ) :=
    make MvPolynomial.X
  change raw A ^ 2 = A.det
  have hi : Function.Injective f :=
    MvPolynomial.map_injective (Int.castRingHom ℚ) Rat.intCast_injective
  have hmap : f.mapMatrix A = B := by
    unfold A B
    rw [map_make]
    congr 1
    funext z
    exact MvPolynomial.map_X _ z
  have hb : raw B ^ 2 = B.det := by
    have h := zz20 (A := B) (make_diag _) (make_skew _)
    rw [zz0w (make_skew MvPolynomial.X)] at h
    exact h
  apply hi
  simpa only [map_pow, map_raw, RingHom.map_det, hmap] using hb

/-- The Pfaffian–determinant identity for alternating matrices over *any*
commutative ring, specialized from the universal integral polynomial. -/
theorem raw_sq_eq_det {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Slot m) (Slot m) R)
    (hdiag : ∀ x, A x x = 0) (hskew : ∀ x y, A y x = -A x y) :
    raw A ^ 2 = A.det := by
  classical
  let e : MvPolynomial (Slot m × Slot m) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (fun z => A z.1 z.2)
  let U : Matrix (Slot m) (Slot m) (MvPolynomial (Slot m × Slot m) ℤ) :=
    make MvPolynomial.X
  have hu : raw U ^ 2 = U.det := universal
  have hm : e.mapMatrix U = A := by
    unfold U
    rw [map_make, ← make_eq A hdiag hskew]
    congr 1
    funext z
    exact MvPolynomial.eval₂Hom_X' _ _ _
  simpa only [map_pow, map_raw, RingHom.map_det, hm] using congrArg e hu

/-- Same identity with the vertices ordered on Fin (m*2). -/
noncomputable def pfaff {m : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin (m*2)) (Fin (m*2)) R) : R :=
  raw (Matrix.reindex ord.symm ord.symm A)

theorem pfaff_sq_eq_det {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m*2)) (Fin (m*2)) R)
    (hdiag : ∀ x, A x x = 0) (hskew : ∀ x y, A y x = -A x y) :
    pfaff A ^ 2 = A.det := by
  unfold pfaff
  calc
    _ = (Matrix.reindex ord.symm ord.symm A).det :=
      raw_sq_eq_det _ (by intro x; exact hdiag (ord x))
        (by intro x y; exact hskew (ord x) (ord y))
    _ = _ := Matrix.det_reindex_self _ _


end GlynnPfaffDet
