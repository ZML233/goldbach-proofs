import Conjectures.Goldbach.Ogp16DarmonImage.WildAffine

noncomputable section
namespace Large.Wild
open MulAction
open scoped Classical Pointwise

variable {E : Type} [Field E] (Γ : Subgroup (Equiv.Perm (Option E)))

def chartSet : Set E := some ⁻¹' orbit Γ (none : Option E)

theorem chart_card :
    (chartSet Γ).ncard = (orbit Γ (none : Option E)).ncard - 1 := by
  have he : some '' (chartSet Γ) = orbit Γ (none : Option E) \ {none} := by
    ext y
    cases y <;> simp [chartSet]
  rw [← Set.ncard_image_of_injective _ (Option.some_injective E), he,
    Set.ncard_sdiff_singleton_of_mem (mem_orbit_self _)]

theorem chart_add {x t : E} (hx : x ∈ chartSet Γ) (ht : t ∈ U Γ) :
    x+t ∈ chartSet Γ := by
  have hs : some (x+t) ∈ orbit Γ (some x) :=
    ⟨⟨tr t,ht⟩, tr_some _ _⟩
  exact mem_orbit_trans hs hx

theorem chart_dvd :
    Nat.card (U Γ) ∣ (orbit Γ (none : Option E)).ncard - 1 := by
  have he : chartSet Γ + (U Γ : Set E) = chartSet Γ := by
    ext x
    rw [Set.mem_add]
    exact ⟨by rintro ⟨y, hy, t, ht, rfl⟩; exact chart_add Γ hy ht,
      fun hx => ⟨x, hx, 0, (U Γ).zero_mem, add_zero x⟩⟩
  have := (U Γ).card_add_eq_card_addSubgroup_add_card_quotient (chartSet Γ)
  rw [he, Nat.card_coe_set_eq, chart_card] at this
  exact ⟨_, this⟩

/-- Multipliers preserving the additive set of translations. -/
def scalars : AddSubgroup E where
  toAddSubmonoid := AddSubmonoid.mk (AddSubsemigroup.mk {a | ∀ t ∈ U Γ, a*t ∈ U Γ} (by
    intro x y hx hy t ht
    rw [add_mul]
    exact (U Γ).add_mem (hx t ht) (hy t ht))) (by simp)
  neg_mem' := by
    intro x hx t ht
    rw [neg_mul]
    exact (U Γ).neg_mem (hx t ht)

theorem scalars_sub (one : 1 ∈ U Γ) : scalars Γ ≤ U Γ := fun a ha => by
  simpa only [mul_one] using ha 1 one

theorem slopes_sub : insert 0 (slopes Γ) ⊆ (scalars Γ : Set E) := by
  rintro t (rfl|ht)
  · exact (scalars Γ).zero_mem
  · exact fun _ hu => slope_mem ht hu

variable [Finite Γ]

theorem slope_lt (one : 1 ∈ U Γ) : (slopes Γ).ncard < Nat.card (U Γ) := by
  have hn : (0 : E) ∉ slopes Γ := by
    rintro ⟨_,_,_,h⟩
    exact h.ne rfl
  have hs := Set.Subset.trans (slopes_sub Γ) (show (scalars Γ : Set E) ⊆ U Γ from scalars_sub Γ one)
  have h := Set.ncard_le_ncard hs (finite_U Γ)
  rw [Set.ncard_insert_of_notMem hn (((finite_U Γ).subset hs).subset (Set.subset_insert _ _))] at h
  exact h

theorem scalars_eq (one : 1 ∈ U Γ) (big : Nat.card (U Γ) ≤ 2 * (slopes Γ).ncard + 1) :
    scalars Γ = U Γ := by
  have hn : (0 : E) ∉ slopes Γ := by
    rintro ⟨_,_,_,h⟩
    exact h.ne rfl
  have sub := scalars_sub Γ one
  have hs : (scalars Γ : Set E).Finite := (finite_U Γ).subset sub
  have h := Set.ncard_le_ncard (slopes_sub Γ) hs
  rw [Set.ncard_insert_of_notMem hn ((hs.subset (slopes_sub Γ)).subset (Set.subset_insert _ _))] at h
  have : Finite (U Γ) := (finite_U Γ).to_subtype
  have eq : Nat.card (U Γ) = Nat.card (scalars Γ) := by
    apply Nat.eq_of_dvd_of_lt_two_mul Nat.card_pos.ne' (AddSubgroup.card_dvd_of_le sub)
    change (slopes Γ).ncard + 1 ≤ Nat.card (scalars Γ) at h
    omega
  exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le sub eq.le (finite_U Γ))

theorem subfield_of_big (one : 1 ∈ U Γ) (big : Nat.card (U Γ) ≤ 2 * (slopes Γ).ncard + 1) :
    ∃ F : Subfield E, (F : Set E) = U Γ := by
  have mul {x y : E} (hx : x ∈ U Γ) (hy : y ∈ U Γ) : x*y ∈ U Γ :=
    (show x ∈ scalars Γ from (scalars_eq Γ one big).symm ▸ hx) y hy
  have inv (x : E) (hx : x ∈ U Γ) : x⁻¹ ∈ U Γ := by
    by_cases hn : x = 0
    · simp [hn]
    let f : U Γ → U Γ := fun t => ⟨x*t.val, mul hx t.property⟩
    have inj : Function.Injective f := fun _ _ eq =>
      Subtype.ext (mul_left_cancel₀ hn (congrArg Subtype.val eq))
    have : Finite (U Γ) := (finite_U Γ).to_subtype
    obtain ⟨t,ht⟩ := Finite.surjective_of_injective inj ⟨1,one⟩
    have he : x*t.val = 1 := congrArg Subtype.val ht
    exact (inv_eq_of_mul_eq_one_right he).symm ▸ t.property
  exact ⟨{ toAddSubgroup := U Γ, one_mem' := one, mul_mem' := mul, inv_mem' := inv }, rfl⟩

variable {p : ℕ} [Fact p.Prime] [CharP E p]

theorem translation_lower (one : 1 ∈ U Γ) : p ≤ Nat.card (U Γ) := by
  have : Finite (U Γ) := (finite_U Γ).to_subtype
  let f : ZMod p →+* E := ZMod.castHom (dvd_refl p) E
  have inside (x : ZMod p) : f x ∈ U Γ := by
    have he : f x = x.val • (1 : E) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      rw [map_natCast, nsmul_one]
    rw [he]
    exact (U Γ).nsmul_mem one _
  have h := Nat.card_le_card_of_injective (fun x => (⟨f x, inside x⟩ : U Γ))
    (fun _ _ he => f.injective (congrArg Subtype.val he))
  simpa [Nat.card_eq_fintype_card, ZMod.card] using h

/-- The finite part of the orbit is exactly the translation subgroup.
It is a field once the translation by 1 has been normalized. -/
theorem chart_field (hp : 5 < p) (bal : Balanced Γ (Option E) p) (ha : AtInfinity Γ)
    (zero : 0 ∈ chartSet Γ) (one : 1 ∈ U Γ) :
    ∃ F : Subfield E, (F : Set E) = U Γ ∧ chartSet Γ = U Γ := by
  let := Fintype.ofFinite Γ
  have hs : (chartSet Γ).Finite :=
    Set.Finite.preimage (Option.some_injective E).injOn (Finite.finite_mulAction_orbit _)
  have hl : 1 < (orbit Γ (none : Option E)).ncard := by
    have hh := (Set.ncard_pos hs).mpr ⟨_, zero⟩
    rw [chart_card] at hh
    omega
  obtain ⟨size, big⟩ := count bal none hl (hp.trans_le (translation_lower Γ one))
    (card_wild Γ ha) (card_stab Γ ha) (slope_lt Γ one) (chart_dvd Γ)
  obtain ⟨F,hF⟩ := subfield_of_big Γ one big
  refine ⟨F,hF, Eq.symm (Set.eq_of_subset_of_ncard_le ?_ ?_ hs)⟩
  · intro t ht
    simpa only [zero_add] using chart_add Γ zero ht
  · rw [chart_card, size, Nat.add_sub_cancel]
    exact le_rfl

end Large.Wild
end
