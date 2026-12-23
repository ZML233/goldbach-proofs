import Conjectures.Goldbach.Ogp16Subquotient.Average
import Conjectures.Goldbach.Ogp16Subquotient.Lattice

noncomputable section
namespace Subq
open Matrix ProfiniteInt Cyc AbelianVariety

abbrev PI (a b : ℕ) := (Fin a ⊕ Fin a) ⊕ (Fin b ⊕ Fin b)

variable {K : Type} [Field K] [Algebra K ℂ] {A B : AbelianVariety K} {p N : ℕ}
variable [NeZero p]

def pair (A B : AbelianVariety K) (p : ℕ) [NeZero p] :
    (PI A.dim B.dim → ℤ) →+ CP A × CP B :=
  AddMonoidHom.mk' (fun v ↦ (A.torsionPoint p (v ∘ Sum.inl), B.torsionPoint p (v ∘ Sum.inr)))
    (by
      intro v w
      have add (α : Type) (f : α → PI A.dim B.dim) : (v+w) ∘ f = v ∘ f + w ∘ f := rfl
      simp only [add, map_add]
      rfl)

def grid (L : Link A B p) := L.D.comap (pair A B p)

abbrev jPair (A B : AbelianVariety K) :=
  fromBlocks A.periodMap.complexStructure 0 0 B.periodMap.complexStructure

theorem pair_elim (a : A.PeriodIndex → ℤ) (b : B.PeriodIndex → ℤ) :
    pair A B p (Sum.elim a b) = (A.torsionPoint p a,B.torsionPoint p b) := rfl

theorem pair_kill (v) : pair A B p (p • v) = 0 := by
  rw [map_nsmul]
  exact Prod.ext (A.nsmul_eq_zero_iff_exists_eq_torsionPoint.mpr ⟨_, rfl⟩)
    (B.nsmul_eq_zero_iff_exists_eq_torsionPoint.mpr ⟨_, rfl⟩)

theorem grid_stable (L : Link A B p) (σ : Gal(ℂ/K)) (v) (hv : v ∈ grid L) :
    ∃ w ∈ grid L, MulVecModEq p (fromBlocks (A.tateRepresentation σ) 0 0
      (B.tateRepresentation σ)) v w := by
  obtain ⟨a,ha⟩ := exists_mulVecModEq p (A.tateRepresentation σ) (v ∘ Sum.inl)
  obtain ⟨b,hb⟩ := exists_mulVecModEq p (B.tateRepresentation σ) (v ∘ Sum.inr)
  refine ⟨Sum.elim a b, ?_, ?_⟩
  · change (A.torsionPoint p a, B.torsionPoint p b) ∈ L.D
    have ha := (A.smul_torsionPoint_eq_iff (N := p) (σ := σ)).mpr ha
    have hb := (B.smul_torsionPoint_eq_iff (N := p) (σ := σ)).mpr hb
    rw [← ha, ← hb]
    exact L.stable σ _ _ hv
  · unfold MulVecModEq at *
    rw [fromBlocks_map, fromBlocks_mulVec]
    simp only [Matrix.map_zero _ (map_zero _), zero_mulVec, add_zero, zero_add, Function.comp_assoc,
      ha, hb]
    funext i
    cases i <;> rfl

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def toRight (m : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) : Matrix κ ι ℤ :=
  (fromCols 0 1 : Matrix κ (ι ⊕ κ) ℤ) * m * (fromRows 1 0 : Matrix (ι ⊕ κ) ι ℤ)
def toLeft (m : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) : Matrix ι κ ℤ :=
  (fromCols 1 0 : Matrix ι (ι ⊕ κ) ℤ) * m * (fromRows 0 1 : Matrix (ι ⊕ κ) κ ℤ)

theorem toRight_apply (m : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) (a : ι → ℤ) :
    toRight m *ᵥ a = (m *ᵥ Sum.elim a 0) ∘ Sum.inr := by
  simp [toRight, ← mulVec_mulVec, fromRows_mulVec, fromCols_mulVec]

theorem toLeft_apply (m : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) (b : κ → ℤ) :
    toLeft m *ᵥ b = (m *ᵥ Sum.elim 0 b) ∘ Sum.inl := by
  simp [toLeft, ← mulVec_mulVec, fromRows_mulVec, fromCols_mulVec]

set_option maxHeartbeats 1200000 in
theorem cross_hom {j : Matrix ι ι ℝ} {k : Matrix κ κ ℝ} {m}
    (hm : IsComplexTorusHom (fromBlocks j 0 0 k) (fromBlocks j 0 0 k) m) :
    IsComplexTorusHom j k (toRight m) ∧ IsComplexTorusHom k j (toLeft m) := by
  have l : IsComplexTorusHom j (fromBlocks j 0 0 k)
      (fromRows 1 0 : Matrix (ι ⊕ κ) ι ℤ) := by
    simp [IsComplexTorusHom, fromRows_map, fromBlocks_mul_fromRows, fromRows_mul]
  have r : IsComplexTorusHom k (fromBlocks j 0 0 k)
      (fromRows 0 1 : Matrix (ι ⊕ κ) κ ℤ) := by
    simp [IsComplexTorusHom, fromRows_map, fromBlocks_mul_fromRows, fromRows_mul]
  have u : IsComplexTorusHom (fromBlocks j 0 0 k) j
      (fromCols 1 0 : Matrix ι (ι ⊕ κ) ℤ) := by
    simp [IsComplexTorusHom, fromCols_map, fromCols_mul_fromBlocks, mul_fromCols]
  have v : IsComplexTorusHom (fromBlocks j 0 0 k) k
      (fromCols 0 1 : Matrix κ (ι ⊕ κ) ℤ) := by
    simp [IsComplexTorusHom, fromCols_map, fromCols_mul_fromBlocks, mul_fromCols]
  exact ⟨(v.mul hm).mul l, (u.mul hm).mul r⟩

set_option maxHeartbeats 1200000 in
theorem cross_relation (L : Link A B p) (proj : Projects (jPair A B) (grid L) p N) :
    ∃ (e : CP A →+ CP B) (f : CP B →+ CP A), Realized e ∧ Realized f ∧
      ∀ x y, (x,y) ∈ L.D → (N • x - f y, e x) ∈ L.D := by
  obtain ⟨m,hm,lands,fixes⟩ := proj
  obtain ⟨e,he⟩ := realize A B (toRight m)
  obtain ⟨f,hf⟩ := realize B A (toLeft m)
  have both := cross_hom hm
  refine ⟨e,f,⟨_,both.1,he⟩,⟨_,both.2,hf⟩,?_⟩
  intro x y h
  obtain ⟨a,rfl⟩ := A.nsmul_eq_zero_iff_exists_eq_torsionPoint.mp (L.killed x y h).1
  obtain ⟨b,rfl⟩ := B.nsmul_eq_zero_iff_exists_eq_torsionPoint.mp (L.killed _ y h).2
  obtain ⟨u,hu⟩ := fixes (Sum.elim a b) h
  let t := pair A B p
  let v := Sum.elim a (0 : B.PeriodIndex → ℤ)
  let w := Sum.elim (0 : A.PeriodIndex → ℤ) b
  have eq : t (m *ᵥ v) + t (m *ᵥ w) = N • (A.torsionPoint p a, B.torsionPoint p b) := by
    have vw : v + w = Sum.elim a b := by ext i; cases i <;> simp [v,w]
    dsimp only [t]
    rw [← map_add, ← mulVec_add, vw, hu, map_add, pair_kill, add_zero, map_nsmul, pair_elim]
  have fst : (t (m *ᵥ v)).1 = N • A.torsionPoint p a - f (B.torsionPoint p b) := by
    rw [hf.torsion, toLeft_apply]
    exact eq_sub_of_add_eq (congrArg Prod.fst eq)
  have snd : (t (m *ᵥ v)).2 = e (A.torsionPoint p a) := by rw [he.torsion, toRight_apply]; rfl
  rw [← fst, ← snd]
  exact lands v

end Subq
end
