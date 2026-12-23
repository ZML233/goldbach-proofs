import Conjectures.Goldbach.Ogp16DarmonImage.ColumnBound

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

section
variable {e : R ≃+* RM.End j} {U : Γ → Matrix κ κ (ZMod p)}
    {G : Γ →* GL (Fin 2) k}

structure Coordinates (e : R ≃+* RM.End j) (π : RingOfIntegers L →+* k)
    (U : Γ → Matrix κ κ (ZMod p)) (G : Γ →* GL (Fin 2) k) where
  v : (κ → ZMod p) →+ (Fin 2 → k)
  bij : Set.BijOn v (fiber p e π) Set.univ
  mul : ∀ x ∈ fiber p e π, ∀ r : R, v (redMat p e r *ᵥ x) = π r.val • v x
  move : ∀ σ, ∀ x ∈ fiber p e π, U σ *ᵥ x ∈ fiber p e π
  image : ∀ σ, ∀ x ∈ fiber p e π, v (U σ *ᵥ x) = (G σ).val *ᵥ v x

omit [NumberField L] [Fact p.Prime] [CharP k p] in
lemma mem_mul {x : κ → ZMod p} (hx : x ∈ fiber p e π) (r : R) :
    redMat p e r *ᵥ x ∈ fiber p e π := by
  intro a ha
  have eq : (e a).val * (e r).val = (e r).val * (e a).val :=
    congrArg Subtype.val (show e a * e r = e r * e a by rw [← map_mul, ← map_mul, mul_comm])
  have eq' : redMat p e a * redMat p e r = redMat p e r * redMat p e a := by
    exact
      (show (Int.castRingHom (ZMod p)).mapMatrix (e a).val *
          (Int.castRingHom (ZMod p)).mapMatrix (e r).val =
        (Int.castRingHom (ZMod p)).mapMatrix (e r).val *
          (Int.castRingHom (ZMod p)).mapMatrix (e a).val by rw [← map_mul, eq, map_mul])
  rw [mulVec_mulVec, eq', ← mulVec_mulVec, mem_fiber.mp hx a ha, mulVec_zero]

omit [NumberField L] [CharP k p] [Group Γ] in
lemma mem_action (comm : ∀ σ r, Commute (U σ) (redMat p e r))
    (σ : Γ) {x : κ → ZMod p} (hx : x ∈ fiber p e π) : U σ *ᵥ x ∈ fiber p e π := by
  intro a ha
  rw [mulVec_mulVec, ← (comm σ a).eq, ← mulVec_mulVec, mem_fiber.mp hx a ha, mulVec_zero]

omit [NumberField L] [CharP k p] [Group Γ] in
lemma point_matrix
    (onto : Function.Surjective (fun r : R => π r.val))
    (v : (κ → ZMod p) →+ (Fin 2 → k))
    (bij : Set.BijOn v (fiber p e π) Set.univ)
    (mul : ∀ x ∈ fiber p e π, ∀ r : R, v (redMat p e r *ᵥ x) = π r.val • v x)
    (comm : ∀ σ r, Commute (U σ) (redMat p e r)) (σ : Γ) :
    ∃ M : Matrix (Fin 2) (Fin 2) k, ∀ x ∈ fiber p e π, v (U σ *ᵥ x) = M *ᵥ v x := by
  choose t ht he using fun y : Fin 2 → k => bij.surjOn (Set.mem_univ y)
  have unique (x) (hx : x ∈ fiber p e π) : t (v x) = x :=
    bij.injOn (ht _) hx (he _)
  let f : (Fin 2 → k) →ₗ[k] (Fin 2 → k) :=
    { toFun := fun y => v (U σ *ᵥ t y)
      map_add' := by
        intro y z
        have eq : t (y + z) = t y + t z := by
          apply bij.injOn (ht _) ((fiber p e π).add_mem (ht _) (ht _))
          rw [map_add, he, he, he]
        rw [eq, mulVec_add, map_add]
      map_smul' := by
        intro b y
        obtain ⟨r,rfl⟩ := onto b
        have eq : t (π r.val • y) = redMat p e r *ᵥ t y := by
          apply bij.injOn (ht _) (mem_mul (ht _) r)
          rw [he, mul _ (ht _) r, he]
        dsimp
        rw [eq, mulVec_mulVec, (comm σ r).eq, ← mulVec_mulVec,
          mul _ (mem_action comm σ (ht _)) r]
        }
  refine ⟨f.toMatrix', ?_⟩
  intro x hx
  rw [LinearMap.toMatrix'_mulVec]
  change _ = v (U σ *ᵥ t (v x))
  rw [unique x hx]

omit [NumberField L] [CharP k p] in
theorem representation
    (onto : Function.Surjective (fun r : R => π r.val))
    (v : (κ → ZMod p) →+ (Fin 2 → k))
    (bij : Set.BijOn v (fiber p e π) Set.univ)
    (mul : ∀ x ∈ fiber p e π, ∀ r : R, v (redMat p e r *ᵥ x) = π r.val • v x)
    (comm : ∀ σ r, Commute (U σ) (redMat p e r))
    (one : U 1 = 1) (prod : ∀ σ τ, U (σ * τ) = U σ * U τ) :
    ∃ G : Γ →* GL (Fin 2) k, ∀ σ, ∀ x ∈ fiber p e π,
      v (U σ *ᵥ x) = (G σ).val *ᵥ v x := by
  choose M act using point_matrix onto v bij mul comm
  let φ : Γ →* Matrix (Fin 2) (Fin 2) k :=
    { toFun := M
      map_one' := by
        apply Matrix.ext_of_mulVec_single
        intro i
        obtain ⟨x,hx,h⟩ := bij.surjOn (Set.mem_univ (Pi.single i 1))
        rw [← h, ← act 1 x hx, one, one_mulVec, one_mulVec]
      map_mul' := by
        intro σ τ
        apply Matrix.ext_of_mulVec_single
        intro i
        obtain ⟨x,hx,h⟩ := bij.surjOn (Set.mem_univ (Pi.single i 1))
        rw [← h, ← act _ x hx, prod, ← mulVec_mulVec, ← mulVec_mulVec,
          ← act τ x hx, act σ _ (mem_action comm τ hx)] }
  exact ⟨φ.toHomUnits, act⟩

end
end Large
end
