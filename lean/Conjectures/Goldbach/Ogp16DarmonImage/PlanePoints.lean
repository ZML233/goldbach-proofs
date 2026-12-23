import Conjectures.Goldbach.Ogp16DarmonImage.LargePlane

noncomputable section
namespace Large
open Matrix Module NumberField ProfiniteInt Cyc
variable {κ : Type} [Fintype κ] [DecidableEq κ]
variable {L : Type} [Field L] [NumberField L]
variable {j : Matrix κ κ ℝ} {R : Subring (RingOfIntegers L)}
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
variable {p : ℕ} [Fact p.Prime]
open scoped MatrixGroups
variable {k : Type} [Field k] [CharP k p] {π : RingOfIntegers L →+* k}
variable {Γ : Type} [Group Γ]
open CategoryTheory AlgebraicGeometry AbelianVariety
variable {A : AbelianVariety K}
variable {e : R ≃+* RM.End A.periodMap.complexStructure}
variable {f : R → (A.toOver ⟶ A.toOver)}

open scoped Classical

omit [NumberField K] [NumberField L] [CharP k p] in
theorem fiber_iff (act : ∀ r, RM.Acts A (f r) (e r)) (a : A.PeriodIndex → ℤ) :
    ((Int.cast : ℤ → ZMod p) ∘ a) ∈ fiber p e π ↔
    ∀ r : R, π r.val = 0 →
      Additive.ofMul (Additive.toMul (A.torsionPoint p a) ≫ f r) =
        (0 : A.points (algebraMap K ℂ)) := by
  rw [mem_fiber]
  refine forall_congr' fun r => forall_congr' fun _ => ?_
  rw [← torsion_acts (act r) a, ← map_zero (A.torsionPoint p)]
  change _ ↔ A.torsionPoint p ((e r).val *ᵥ a) = A.torsionPoint p 0
  rw [AbelianVariety.torsionPoint_eq_iff, redMat, int_mulVec_red]
  simp

omit [NumberField K] [NumberField L] in
theorem transfer_plane
    (act : ∀ r, RM.Acts A (f r) (e r))
    {G : Gal(ℂ/K) →* GL (Fin 2) k}
    (c : Coordinates e π (rho p A) G) (contains : GeneralLinearGroup.det.ker ≤ G.range) :
    let W := fun x : A.points (algebraMap K ℂ) => ∀ a : R, π a.val = 0 →
      Additive.ofMul (Additive.toMul x ≫ f a) = (0 : A.points (algebraMap K ℂ))
    ∃ v : A.points (algebraMap K ℂ) → (Fin 2 → k),
      (∀ x y, W x → W y → v (x+y) = v x + v y) ∧
      (∀ x y, W x → W y → v x = v y → x = y) ∧
      (∀ u, ∃ x, W x ∧ v x = u) ∧
      (∀ x, W x → ∀ a : R, v (Additive.ofMul (Additive.toMul x ≫ f a)) = π a.val • v x) ∧
      ∀ M : Matrix (Fin 2) (Fin 2) k, M.det = 1 → ∃ σ : Gal(ℂ/K),
        ∀ x, W x → v (σ • x) = M.mulVec (v x) := by
  intro W
  let point := A.torsionPoint p
  let red (a : A.PeriodIndex → ℤ) := (Int.cast : ℤ → ZMod p) ∘ a
  let v (P : A.points (algebraMap K ℂ)) :=
    if h : ∃ a, P = point a then c.v (red h.choose) else 0
  have value (a) : v (point a) = c.v (red a) := by
    have h : ∃ b, point a = point b := ⟨a,rfl⟩
    exact (dite_eq_left h).trans (congrArg c.v (torsionPoint_eq_iff.mp h.choose_spec.symm))
  have lifts {x} (hx : W x) : ∃ a, x = point a ∧ red a ∈ fiber p e π := by
    obtain ⟨a, rfl⟩ := nsmul_eq_zero_iff_exists_eq_torsionPoint.mp
      (killed_by_p act π (CharP.cast_eq_zero k p) x hx)
    exact ⟨a, rfl, (fiber_iff act a).mpr hx⟩
  refine ⟨v, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨a,rfl,_⟩ := lifts hx
    obtain ⟨b,rfl,_⟩ := lifts hy
    have add : red (a+b) = red a + red b := by ext; simp [red]
    rw [← map_add, value, value, value, add, map_add]
  · intro x y hx hy eq
    obtain ⟨a,rfl,ha⟩ := lifts hx
    obtain ⟨b,rfl,hb⟩ := lifts hy
    rw [value, value] at eq
    exact torsionPoint_eq_iff.mpr (c.bij.injOn ha hb eq)
  · intro u
    obtain ⟨x,hx,eq⟩ := c.bij.surjOn (Set.mem_univ u)
    let a : A.PeriodIndex → ℤ := fun i => (x i).val
    have ea : red a = x := by ext; simp [red,a]
    refine ⟨point a, (fiber_iff act a).mp (show red a ∈ fiber p e π from ea.symm ▸ hx), ?_⟩
    rw [value, ea, eq]
  · intro x hx r
    obtain ⟨a,rfl,ha⟩ := lifts hx
    have mul : red ((e r).val *ᵥ a) = redMat p e r *ᵥ red a := (int_mulVec_red p _ _).symm
    rw [← torsion_acts (act r) a (n := p), value, value, mul, c.mul _ ha]
  · intro M hm
    obtain ⟨σ,hσ⟩ := c.realize contains M hm
    refine ⟨σ, ?_⟩
    intro x hx
    obtain ⟨a,rfl,ha⟩ := lifts hx
    obtain ⟨b,hb⟩ := exists_mulVecModEq p (A.tateRepresentation σ) a
    have move : σ • point a = point b := smul_torsionPoint_eq_iff.mpr hb
    have actb : rho p A σ *ᵥ red a = red b := hb
    rw [move, value, value, ← actb, hσ _ ha]

end Large
end
