import Conjectures.Goldbach.Ogp15Cyclic.CycOrbit

/- Rectangular variants of the constructions in Ogp15Cyclic.MatScalar. -/
noncomputable section
namespace Subq
open Matrix ProfiniteInt SiegelSpace AbelianVariety Cyc
variable {K : Type} [Field K] [Algebra K ℂ] {A B : AbelianVariety K}

abbrev PM (A B : AbelianVariety K) := Matrix B.PeriodIndex A.PeriodIndex ℤ
abbrev PH (A B : AbelianVariety K) (z : PM A B) :=
  IsComplexTorusHom A.periodMap.complexStructure B.periodMap.complexStructure z

def Acts (z : PM A B) (e : CP A →+ CP B) : Prop :=
  ∀ x, e (A.expRealCoord x) = B.expRealCoord (z.map (↑) *ᵥ x)

def Realized (e : CP A →+ CP B) : Prop := ∃ z, PH A B z ∧ Acts z e

theorem realize (A B : AbelianVariety K) (z : PM A B) : ∃ e : CP A →+ CP B, Acts z e := by
  obtain ⟨r,hr⟩ := A.expRealCoord_surjective.hasRightInverse
  let E (p) := B.expRealCoord (z.map (↑) *ᵥ r p)
  have he (x) : E (A.expRealCoord x) = B.expRealCoord (z.map (↑) *ᵥ x) := by
    unfold E
    rw [← AddMonoidHom.sub_mem_ker_iff, B.ker_expRealCoord, ← mulVec_sub]
    apply mulVec_mem_intVectors
    rw [← A.ker_expRealCoord, AddMonoidHom.sub_mem_ker_iff]
    exact hr _
  refine ⟨AddMonoidHom.mk' E ?_, he⟩
  intro p q
  obtain ⟨x, rfl⟩ := A.expRealCoord_surjective p
  obtain ⟨y, rfl⟩ := A.expRealCoord_surjective q
  rw [← map_add, he, he, he, mulVec_add, map_add]

variable {z w : PM A B} {e f : CP A →+ CP B}

theorem Acts.torsion (he : Acts z e) (p : ℕ) [NeZero p] (v) :
    e (A.torsionPoint p v) = B.torsionPoint p (z *ᵥ v) := by
  simpa only [torsionPoint, AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply,
    map_intCast_mulVec_div] using he (fun i ↦ (v i : ℝ) / p)

theorem Acts.unique (he : Acts z e) (hf : Acts z f) : e = f := by
  ext x
  obtain ⟨x,rfl⟩ := A.expRealCoord_surjective x
  exact (he x).trans (hf x).symm

theorem zero_acts : Acts (A := A) (B := B) 0 0 := by
  intro x
  simp

theorem Realized.add (he : Realized e) (hf : Realized f) : Realized (e+f) := by
  obtain ⟨z,hz,h⟩ := he
  obtain ⟨w,hw,k⟩ := hf
  refine ⟨z+w,hz.add hw,fun x ↦ ?_⟩
  simp only [AddMonoidHom.add_apply, h x, k x, ← map_add]
  congr 1
  rw [show (z+w).map (Int.cast : ℤ → ℝ) = z.map (↑) + w.map (↑) by ext; simp, add_mulVec]

theorem realized_sum {ι : Type} [Fintype ι] (a : ι → CP A →+ CP B)
    (ha : ∀ i, Realized (a i)) : Realized (∑ i, a i) := by
  classical
  refine Finset.sum_induction a Realized (fun _ _ ↦ Realized.add)
    ⟨0, by simp [PH, IsComplexTorusHom], zero_acts⟩ (fun i _ ↦ ha i)

def conjHom (σ : Gal(ℂ/K)) (e : CP A →+ CP B) : CP A →+ CP B :=
  AddMonoidHom.mk' (fun x ↦ σ • e (σ⁻¹ • x)) (by intros; simp [smul_add])

theorem conj_apply (σ : Gal(ℂ/K)) (e : CP A →+ CP B) (x) :
    conjHom σ e x = σ • e (σ⁻¹ • x) := rfl

theorem Realized.conj (he : Realized e) (σ : Gal(ℂ/K)) : Realized (conjHom σ e) := by
  obtain ⟨z,hz,h⟩ := he
  obtain ⟨a⟩ := A.exists_finiteMorphismToProj
  let Z := a.zarhinModel
  obtain ⟨u,hu,action,-⟩ := a.exists_isMarking σ
  obtain ⟨w,hw,image⟩ := B.exists_isComplexTorusHom_conjugate
    σ.toAlgHom.comp_algebraMap hu (hz.mul Z.isComplexTorusHom_proj)
  refine ⟨w * Z.incl, hw.mul Z.isComplexTorusHom_incl, fun x ↦ ?_⟩
  obtain ⟨y,hy⟩ := A.expRealCoord_surjective (σ⁻¹ • A.expRealCoord x)
  have moves := (action y x).mpr (by rw [hy,smul_inv_smul])
  have eq := image moves
  rw [conj_apply, ← hy, h y, map_mul_intCast, ← mulVec_mulVec]
  simpa only [Z, map_mul_intCast, ← mulVec_mulVec, ZarhinModel.proj_mulVec_incl_mulVec] using! eq

theorem Realized.level (he : Realized e) (σ : Gal(ℂ/K))
    (ha : σ ∈ (A.torsionField 32).fixingSubgroup)
    (hb : σ ∈ (B.torsionField 32).fixingSubgroup) (x) : σ • e x = e (σ • x) := by
  obtain ⟨z,hz,h⟩ := he
  obtain ⟨a⟩ := A.exists_finiteMorphismToProj
  obtain ⟨b⟩ := B.exists_finiteMorphismToProj
  obtain ⟨u,hu,act,lu⟩ := a.exists_isMarking σ
  obtain ⟨v,hv,act',lv⟩ := b.exists_isMarking σ
  obtain ⟨s,rfl⟩ := A.expRealCoord_surjective x
  obtain ⟨t,ht⟩ := A.expRealCoord_surjective (σ • A.expRealCoord s)
  rw [← ht, h s, h t]
  apply (act' _ _).mp
  have m := ((act s t).mpr ht.symm).mulVec_of_reduce_eq_one hu hv (lu 32 ha) (lv 32 hb)
    ((b.zarhinModel.isComplexTorusHom_incl.mul hz).mul a.zarhinModel.isComplexTorusHom_proj)
  simpa only [map_mul_intCast, ← mulVec_mulVec, ZarhinModel.proj_mulVec_incl_mulVec] using m

theorem tate_comm (he : Acts z e) (hf : Acts w f) (σ : Gal(ℂ/K))
    (eq : ∀ x, σ • e x = f (σ • x)) :
    B.tateRepresentation σ * z.map (Int.cast : ℤ → ProfiniteInt) =
      w.map (↑) * A.tateRepresentation σ := by
  refine mul_eq_mul_iff_forall_mulVecModEq.2 fun n _ u v h ↦ ?_
  rw [← B.smul_torsionPoint_eq_iff, ← he.torsion, ← hf.torsion, eq,
    (A.smul_torsionPoint_eq_iff (N := n) (σ := σ)).2 h]

end Subq
end
