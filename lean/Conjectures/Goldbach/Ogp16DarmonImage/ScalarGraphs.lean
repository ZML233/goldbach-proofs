import Conjectures.Goldbach.Ogp16DarmonImage.PlaneAction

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
variable {e : R ≃+* RM.End j} {U : Γ → Matrix κ κ (ZMod p)}
    {G : Γ →* GL (Fin 2) k} {m : ℕ}

/-- Every nonzero projection of a stable additive relation contains a scalar graph. -/
def Graphs (H : Subgroup (GL (Fin 2) k)) (m : ℕ) : Prop :=
  ∀ J : Subgroup H, J.index ≤ m → ∀ V : AddSubgroup ((Fin 2 → k) × (Fin 2 → k)),
  (∀ g : H, g ∈ J → ∀ x y, (x,y) ∈ V → (g.val.val *ᵥ x, g.val.val *ᵥ y) ∈ V) →
  ∀ x y, (x,y) ∈ V → x ≠ 0 → ∃ a : k, ∀ v : Fin 2 → k, (v, a • v) ∈ V

omit [NumberField L] [CharP k p] in
def Coordinates.pull (c : Coordinates e π U G) (V : AddSubgroup ((Fin 2 → k) × (Fin 2 → k))) :
    AddSubgroup ((κ → ZMod p) × (κ → ZMod p)) where
  toAddSubmonoid := AddSubmonoid.mk (AddSubsemigroup.mk {t | t.1 ∈ fiber p e π ∧ t.2 ∈ fiber p e π ∧ (c.v t.1, c.v t.2) ∈ V} (by
    rintro x y ⟨hx,hx',hxv⟩ ⟨hy,hy',hyv⟩
    refine ⟨(fiber p e π).add_mem hx hy, (fiber p e π).add_mem hx' hy', ?_⟩
    rw [Prod.fst_add, Prod.snd_add, map_add, map_add]
    exact V.add_mem hxv hyv)) (by
    exact ⟨(fiber p e π).zero_mem, (fiber p e π).zero_mem, by simp; exact V.zero_mem⟩)
  neg_mem' := by
    rintro x ⟨hx,hx',hxv⟩
    refine ⟨(fiber p e π).neg_mem hx, (fiber p e π).neg_mem hx', ?_⟩
    rw [Prod.fst_neg, Prod.snd_neg, map_neg, map_neg]
    exact V.neg_mem hxv

omit [NumberField L] in
theorem Coordinates.graphs [Finite k] (c : Coordinates e π U G)
    (D : ResidueData p e π) (cols : HasColumns p j e U m) : Graphs G.range m := by
  intro J index V stable x y hxy hx
  let H := J.comap G.rangeRestrict
  have idx : H.index ∈ Set.Icc 1 m := by
    rw [show H.index = J.index from J.index_comap_of_surjective G.rangeRestrict_surjective]
    exact ⟨Subgroup.index_pos, index⟩
  have invariant : ∀ σ ∈ H, ∀ u v, (u,v) ∈ c.pull V → (U σ *ᵥ u, U σ *ᵥ v) ∈ c.pull V := by
    rintro σ hσ u v ⟨hu,hv,mem⟩
    refine ⟨c.move σ u hu, c.move σ v hv, ?_⟩
    change (c.v (U σ *ᵥ u), c.v (U σ *ᵥ v)) ∈ V
    rw [c.image σ u hu, c.image σ v hv]
    exact stable (G.rangeRestrict σ) hσ _ _ mem
  obtain ⟨u,hu,rfl⟩ := c.bij.surjOn (Set.mem_univ x)
  obtain ⟨v,hv,rfl⟩ := c.bij.surjOn (Set.mem_univ y)
  have un : u ≠ 0 := fun h => hx (h ▸ map_zero c.v)
  obtain ⟨z,w,nz,pair⟩ := cols H idx _ invariant u v ⟨hu,hv,hxy⟩ un
  have hz : π z.val ≠ 0 := (D.full z (fun x => (pair x).1) nz).1
  refine ⟨π w.val * (π z.val)⁻¹, ?_⟩
  intro t
  obtain ⟨b,hb,eb⟩ := c.bij.surjOn (Set.mem_univ ((π z.val)⁻¹ • t))
  have mem : (c.v (redMat p e z *ᵥ b),c.v (redMat p e w *ᵥ b)) ∈ V := (pair b).2.2
  rw [c.mul b hb, c.mul b hb, eb, smul_inv_smul₀ hz, ← mul_smul] at mem
  exact mem


variable {H : Subgroup (GL (Fin 2) k)}

theorem Graphs.irr (col : Graphs H m) (J : Subgroup H) (idx : J.index ≤ m)
    (V : AddSubgroup (Fin 2 → k))
    (act : ∀ g : H, g ∈ J → ∀ v ∈ V, g.val.val *ᵥ v ∈ V) :
    V = ⊥ ∨ V = ⊤ := by
  by_cases h : V = ⊥
  · exact Or.inl h
  obtain ⟨x,hx,hn⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr h)
  let W := V.prod (⊤ : AddSubgroup (Fin 2 → k))
  obtain ⟨a, ha⟩ := col J idx W (fun g hg v _ hv => ⟨act g hg v hv.1, trivial⟩)
    x 0 ⟨hx,trivial⟩ hn
  exact Or.inr (top_unique fun v _ => (ha v).1)

theorem Graphs.cent (col : Graphs H m) (J : Subgroup H) (idx : J.index ≤ m)
    (g : H) (comm : ∀ h : H, h ∈ J → Commute g h) :
    ∃ a : k, ∀ v : Fin 2 → k, g.val.val *ᵥ v = a • v := by
  let V : AddSubgroup ((Fin 2 → k) × (Fin 2 → k)) :=
    { toAddSubmonoid := AddSubmonoid.mk (AddSubsemigroup.mk {t | g.val.val *ᵥ t.1 = t.2} (by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [Prod.fst_add, Prod.snd_add, mulVec_add, hx, hy])) (mulVec_zero _)
      neg_mem' := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [Prod.fst_neg, Prod.snd_neg, mulVec_neg, hx] }
  have stable : ∀ h : H, h ∈ J → ∀ x y, (x,y) ∈ V →
      (h.val.val *ᵥ x, h.val.val *ᵥ y) ∈ V := by
    intro h hh x y xy
    have eq : g.val.val * h.val.val = h.val.val * g.val.val :=
      congrArg (fun r : H => r.val.val) (comm h hh).eq
    change g.val.val *ᵥ x = y at xy
    change g.val.val *ᵥ h.val.val *ᵥ x = h.val.val *ᵥ y
    rw [mulVec_mulVec, eq, ← mulVec_mulVec, xy]
  exact col J idx V stable 1 (g.val.val *ᵥ 1) rfl one_ne_zero

end Large
end
