import Conjectures.Goldbach.Ogp16DarmonImage.WildLine
import Conjectures.Goldbach.Ogp16DarmonImage.WildOrbit

noncomputable section
namespace Large.Wild
open Matrix MulAction
open scoped MatrixGroups Classical
variable {E : Type} [Field E] {p : ℕ} [Fact p.Prime] [CharP E p]

theorem affine_power (σ : Equiv.Perm (Option E)) (a b : E)
    (hn : σ none = none) (hv : ∀ z, σ (some z) = some (a*z+b)) : σ ^ p = 1 ↔ a = 1 := by
  constructor
  · intro hp
    have step (n : ℕ) (u v : E) :
        ∃ t, (σ ^ n) (some u) = some (a^n * (u-v) + t) ∧ (σ ^ n) (some v) = some t := by
      induction n with
      | zero => exact ⟨v, by simp⟩
      | succ n ih =>
        obtain ⟨t, ht, hh⟩ := ih
        refine ⟨a*t+b, ?_⟩
        rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ht, hh, hv, hv, pow_succ']
        exact ⟨by congr 1; ring, rfl⟩
    obtain ⟨t,ht,hh⟩ := step p 1 0
    simp only [hp, Equiv.Perm.one_apply, Option.some.injEq] at ht hh
    rw [← hh] at ht
    have hpow : a^p = 1 := by simpa using ht.symm
    apply sub_eq_zero.mp
    by_contra h
    exact pow_ne_zero p h (by rw [sub_pow_char, hpow, one_pow, sub_self])
  · rintro rfl
    have step (n : ℕ) (z : E) : (σ ^ n) (some z) = some (z + (n:E) * b) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, hv, Nat.cast_succ]
        congr 1
        ring
    have fix (n : ℕ) : (σ ^ n) none = none := by
      induction n <;> simp [pow_succ', *]
    apply Equiv.ext
    intro t
    cases t with
    | none => exact fix p
    | some t => simp [step]

theorem balanced_affine (σ : Equiv.Perm (Option E)) (hne : σ ≠ 1)
    (a b : E) (hn : σ none = none) (hv : ∀ z, σ (some z) = some (a*z+b)) :
    weight p σ * (fixedBy (Option E) σ).ncard = 2 := by
  unfold weight
  rw [affine_power σ a b hn hv]
  by_cases ha : a = 1
  · have hb : b ≠ 0 := by
      intro h
      apply hne
      ext x
      cases x <;> simp [hv, hn, ha, h]
    have eq : fixedBy (Option E) σ = {none} := by
      ext x
      change σ x = x ↔ x = none
      cases x <;> simp [hv, hn, ha, hb]
    simp [eq, ha]
  · let z := b/(1-a)
    have he : 1-a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
    have eq : fixedBy (Option E) σ = {none, some z} := by
      ext x
      change σ x = x ↔ x = none ∨ x = some z
      cases x with
      | none => simp [hn]
      | some x =>
        simp [hv, z, eq_div_iff he]
        constructor <;> intro h <;> linear_combination -h
    rw [eq, Set.ncard_pair (by simp), ite_eq_right ha, one_mul]

theorem exists_fixed [IsAlgClosed E] (g : GL (Fin 2) E) :
    ∃ t, rho g t = t := by
  obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue (Matrix.toLin' g.val)
  obtain ⟨v,hv⟩ := ha.exists_hasEigenvector
  have h : g.val *ᵥ v = a • v := Module.End.mem_eigenspace_iff.mp hv.1
  have hn : a ≠ 0 := fun he => mat_ne g hv.2 (by rw [h, he, zero_smul])
  exact ⟨chart v, by rw [rho_chart g hv.2, h, chart_smul hn]⟩

theorem balanced_rho [IsAlgClosed E] (g : GL (Fin 2) E) (hne : rho g ≠ 1) :
    weight p (rho g) * (fixedBy (Option E) (rho g)).ncard = 2 := by
  obtain ⟨x,hx⟩ := exists_fixed g
  let d := (atInfinity x)⁻¹
  let u := d * g * d⁻¹
  have he : rho u = MulAut.conj (rho d) (rho g) := by simp [u, MulAut.conj_apply]
  have hn : rho u none = none := by
    simp [u,d,rho_atInfinity,hx]
    exact (rho (atInfinity x)).symm_apply_eq.mpr (rho_atInfinity x).symm
  have hc : weight p (rho u) = weight p (rho g) := by
    unfold weight
    rw [he, ← map_pow, map_eq_one_iff _ (MulAut.conj (rho d)).injective]
  have hf : fixedBy (Option E) (rho u) = (rho d) '' fixedBy (Option E) (rho g) := by
    ext y
    obtain ⟨y,rfl⟩ := (rho d).surjective y
    simp only [Set.mem_image, (rho d).injective.eq_iff, exists_eq_right]
    change rho u (rho d y) = rho d y ↔ rho g y = y
    simp [he, MulAut.conj_apply]
  have hne' : rho u ≠ 1 := by
    rwa [he, Ne, map_eq_one_iff _ (MulAut.conj (rho d)).injective]
  rw [← hc, ← Set.ncard_image_of_injective _ (rho d).injective, ← hf]
  exact balanced_affine (rho u) hne' _ _ hn (rho_aff ((rho_none_iff u).mp hn))

variable {k : Type} [Field k] [Algebra k E]
theorem balanced_action [IsAlgClosed E] (H : Subgroup (GL (Fin 2) k)) :
    Balanced (H.map (action E)) (Option E) p := by
  intro σ hn
  have hs : weight p σ = weight p σ.val := by
    unfold weight
    have he : σ ^ p = 1 ↔ σ.val ^ p = 1 := ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
    simp only [he]
  rw [hs]
  change weight p σ.val * (fixedBy (Option E) σ.val).ncard = 2
  have hne : σ.val ≠ 1 := fun h => hn (Subtype.ext h)
  obtain ⟨g,_,e⟩ := σ.property
  rw [← e] at hne ⊢
  exact balanced_rho _ hne

end Large.Wild
end
