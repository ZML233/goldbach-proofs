import Conjectures.Goldbach.Ogp16DarmonImage.WildBalance

noncomputable section
namespace Large.Wild
open Matrix MulAction
open scoped MatrixGroups Classical Pointwise

variable {E : Type} [Field E]

def tr (t : E) := rho (shift t)
theorem tr_none (t : E) : tr t none = none := rho_shift_none t
theorem tr_some (t z : E) : tr t (some z) = some (z + t) := rho_shift t z

theorem tr_inj : Function.Injective (tr : E → Equiv.Perm (Option E)) := by
  intro t u h
  have e := DFunLike.congr_fun h (some 0)
  simpa only [tr_some, zero_add, Option.some.injEq] using e

theorem tr_zero : tr (0:E) = 1 := by
  apply Equiv.ext
  rintro (_|z)
  · exact tr_none _
  · simp [tr_some]

theorem tr_add (t u : E) : tr (t+u) = tr t * tr u := by
  apply Equiv.ext
  rintro (_|z) <;> simp [tr_none, tr_some, add_assoc, add_comm u]

variable (Γ : Subgroup (Equiv.Perm (Option E)))

def U : AddSubgroup E where
  toAddSubmonoid := AddSubmonoid.mk (AddSubsemigroup.mk {t | tr t ∈ Γ} (by
    intro x y hx hy
    change tr (x+y) ∈ Γ
    rw [tr_add]
    exact Γ.mul_mem hx hy)) (by show tr 0 ∈ Γ; rw [tr_zero]; exact Γ.one_mem)
  neg_mem' := by
    intro x hx
    have h : tr (-x) * tr x = 1 := by rw [← tr_add, neg_add_cancel, tr_zero]
    change tr (-x) ∈ Γ
    rw [eq_inv_of_mul_eq_one_left h]
    exact Γ.inv_mem hx

theorem mem_U (t : E) : t ∈ U Γ ↔ tr t ∈ Γ := Iff.rfl

theorem finite_U [Finite Γ] : (U Γ : Set E).Finite :=
  Set.finite_coe_iff.mp (Finite.of_injective
    (fun t : U Γ => (⟨tr t, t.property⟩ : Γ)) fun _ _ h =>
      Subtype.ext (tr_inj (congrArg Subtype.val h)))

def Aff (σ : Equiv.Perm (Option E)) (a b : E) : Prop :=
  σ none = none ∧ ∀ z, σ (some z) = some (a*z+b)

def AtInfinity : Prop := ∀ σ ∈ Γ, σ none = none → ∃ a b, Aff σ a b

def slopes : Set E := {a | ∃ σ ∈ Γ, ∃ b, Aff σ a b}

variable {Γ} {σ σ' : Equiv.Perm (Option E)} {a b a' b' : E}

theorem Aff.unique (h : Aff σ a b) (h' : Aff σ a' b') : a = a' ∧ b = b' := by
  have eq (x : E) := Option.some.inj ((h.2 x).symm.trans (h'.2 x))
  have hb : b = b' := by simpa using eq 0
  exact ⟨by simpa [hb] using eq 1, hb⟩

theorem Aff.unique_perm (h : Aff σ a b) (h' : Aff σ' a b) : σ = σ' := by
  apply Equiv.ext
  rintro (_|z)
  · exact h.1.trans h'.1.symm
  · exact (h.2 z).trans (h'.2 z).symm

theorem Aff.ne (h : Aff σ a b) : a ≠ 0 := by
  rintro rfl
  have e : σ (some 1) = σ (some 0) := by simp [h.2]
  exact one_ne_zero (Option.some.inj (σ.injective e))

theorem Aff.translate (h : Aff σ a b) (t : E) : Aff (tr t * σ) a (b+t) := by
  refine ⟨by simp [h.1, tr_none], fun z => ?_⟩
  simp [h.2, tr_some, add_assoc]

theorem Aff.translate_eq (h : Aff σ a b) (h' : Aff σ' a b') :
    tr (b'-b) * σ = σ' := by
  apply Aff.unique_perm _ h'
  simpa using h.translate (b'-b)

theorem Aff.mul_translation (h : Aff σ a b) (t : E) :
    tr (a*t) * σ = σ * tr t := by
  apply Equiv.ext
  rintro (_|z)
  · simp [h.1, tr_none]
  · simp [h.2, tr_some, mul_add, add_right_comm]

theorem slope_mem {t : E} (ha : a ∈ slopes Γ) (ht : t ∈ U Γ) :
    a*t ∈ U Γ := by
  obtain ⟨σ, hs, b, h⟩ := ha
  have e := eq_mul_inv_of_mul_eq (h.mul_translation t)
  rw [mem_U, e]
  exact Γ.mul_mem (Γ.mul_mem hs ht) (Γ.inv_mem hs)

theorem atInfinity_image {k : Type} [Field k] [Algebra k E] (H : Subgroup (GL (Fin 2) k)) :
    AtInfinity (H.map (action E)) := by
  rintro _ ⟨g, _, rfl⟩ hn
  exact ⟨_, _, hn, act_aff E ((act_none_iff E g).mp hn)⟩

variable (Γ)

theorem card_wild {p : ℕ} [Fact p.Prime] [CharP E p] (ha : AtInfinity Γ) :
    (wildSet p Γ (none : Option E)).ncard = Nat.card (U Γ) := by
  have eq : Subtype.val '' (wildSet p Γ (none : Option E)) = tr '' (U Γ : Set E) := by
    ext σ
    constructor
    · rintro ⟨s, ⟨hn,hp⟩,rfl⟩
      obtain ⟨a,b,h⟩ := ha s s.property hn
      have he : s.val^p = 1 := congrArg Subtype.val hp
      have e : a = 1 := (affine_power _ _ _ h.1 h.2).mp he
      subst a
      have hb : tr b = s.val :=
        Aff.unique_perm ⟨tr_none b, fun z => by simp [tr_some]⟩ h
      exact ⟨b, by change tr b ∈ Γ; rw [hb]; exact s.property, hb⟩
    · rintro ⟨t, ht, rfl⟩
      have he : tr t ^ p = 1 := (affine_power (tr t) 1 t (tr_none t)
        (fun z => by simp [tr_some])).mpr rfl
      exact ⟨⟨tr t, ht⟩, ⟨tr_none t, Subtype.ext he⟩, rfl⟩
  rw [← Set.ncard_image_of_injective _ (Subtype.val_injective (p := fun g => g ∈ Γ)), eq,
    Set.ncard_image_of_injective _ tr_inj]
  rfl

theorem card_stab (ha : AtInfinity Γ) :
    Nat.card (stabilizer Γ (none : Option E)) = Nat.card (U Γ) * (slopes Γ).ncard := by
  choose σ hσ b hb using fun a : slopes Γ => a.property
  let f : U Γ × slopes Γ → stabilizer Γ (none : Option E) := fun z =>
    ⟨⟨tr z.1.val * σ z.2, Γ.mul_mem z.1.property (hσ z.2)⟩, ((hb z.2).translate z.1.val).1⟩
  have inj : Function.Injective f := by
    rintro ⟨u,a⟩ ⟨v,c⟩ h
    have e : tr u.val * σ a = tr v.val * σ c := congrArg (fun z => z.val.val) h
    have h' := (hb a).translate u.val
    rw [e] at h'
    obtain ⟨hac,huv⟩ := h'.unique ((hb c).translate v.val)
    obtain rfl : a = c := Subtype.ext hac
    exact Prod.ext (Subtype.ext (add_left_cancel huv)) rfl
  have onto : Function.Surjective f := by
    rintro ⟨⟨g,hg⟩,hn⟩
    obtain ⟨a,c,h⟩ := ha g hg hn
    let t : slopes Γ := ⟨a,g,hg,c,h⟩
    have he : tr (c-b t) * σ t = g := (hb t).translate_eq h
    have hu : c-b t ∈ U Γ := by
      rw [mem_U, eq_mul_inv_of_mul_eq he]
      exact Γ.mul_mem hg (Γ.inv_mem (hσ t))
    exact ⟨(⟨_, hu⟩, t), Subtype.ext (Subtype.ext he)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩), Nat.card_prod, Nat.card_coe_set_eq]

end Large.Wild
end
