import Mathlib

open Polynomial

theorem Conjectures.Goldbach.DswSharedPrimeFiberCount : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K] (b H j : ℕ) (U V : Polynomial K),
    b < H → U.Monic → V.Monic → U.natDegree = b → V.natDegree = b → IsCoprime U V →
    let W := fun (k : ℕ) (P : Polynomial K) => P = 0 ∨ P.natDegree < k
    let m := H + b - j
    let S := {p : Polynomial K × Polynomial K | W H p.1 ∧ W H p.2 ∧
      p.1 * V - p.2 * U ≠ 0 ∧ W m (p.1 * V - p.2 * U)}
    S.Finite ∧ S.ncard = Fintype.card K ^ (H - b) * (Fintype.card K ^ m - 1)) := by
  classical
  intro K _ _ b H j U V hb hU hV du dv hc W m S
  let D (n : ℕ) := {p : K[X] | W n p}
  have he (n : ℕ) : D n = ↑(degreeLT K n) := by
    ext p
    change (p = 0 ∨ p.natDegree < n) ↔ p ∈ degreeLT K n
    rw [mem_degreeLT]
    by_cases hp : p = 0
    · simp [hp]
    simp [degree_eq_natDegree hp, hp]
  have hf (n : ℕ) : (D n).Finite := by
    rw [he]
    exact Finite.of_injective _ (degreeLTEquiv K n).injective
  have hn (n : ℕ) : (D n).ncard = Fintype.card K ^ n := by
    rw [he, ← Nat.card_coe_set_eq]
    change Nat.card (degreeLT K n) = _
    rw [Nat.card_congr (degreeLTEquiv K n).toEquiv, Nat.card_fun]
    simp [Nat.card_eq_fintype_card]
  let f (p : K[X] × K[X]) := (p.1 /ₘ U, p.1 * V - p.2 * U)
  have hi : Function.Injective f := by
    intro p q hp
    have heq : p.1 * V - p.2 * U = q.1 * V - q.2 * U := congrArg Prod.snd hp
    have hd : U ∣ (p.1 - q.1) * V := by
      refine ⟨p.2 - q.2, ?_⟩
      linear_combination heq
    obtain ⟨z, hz⟩ := hc.dvd_of_dvd_mul_right hd
    have hq : p.1 /ₘ U = q.1 /ₘ U := congrArg Prod.fst hp
    rw [← sub_eq_zero, ← sub_divByMonic, hz, mul_divByMonic_cancel_left _ hU] at hq
    rw [hq, mul_zero, sub_eq_zero] at hz
    rw [hz] at heq
    exact Prod.ext hz (mul_right_cancel₀ hU.ne_zero (by linear_combination -heq))
  have hdeg {p : K[X]} (hp : W H p) : p.natDegree < H := by
    rcases hp with rfl|h
    · rw [natDegree_zero]; omega
    exact h
  have im : f '' (D H ×ˢ D H) = D (H-b) ×ˢ D (H+b) := by
    apply Set.eq_of_subset_of_ncard_le _ _ ((hf _).prod (hf _))
    · rintro _ ⟨⟨p,q⟩, ⟨hp,hq⟩, rfl⟩
      have hp' : p.natDegree < H := hdeg hp
      have hq' : q.natDegree < H := hdeg hq
      constructor
      · right
        change (p /ₘ U).natDegree < _
        rw [natDegree_divByMonic _ hU]
        omega
      · right
        apply lt_of_le_of_lt (natDegree_sub_le (p * V) (q * U))
        exact max_lt (natDegree_mul_le.trans_lt (by omega))
          (natDegree_mul_le.trans_lt (by omega))
    · rw [(hi.injOn).ncard_image, Set.ncard_prod, Set.ncard_prod, hn, hn, hn,
        ← pow_add, ← pow_add, show H-b+(H+b) = H+H by omega]
  have hs : S ⊆ D H ×ˢ D H := fun _ hp => ⟨hp.1,hp.2.1⟩
  refine ⟨((hf H).prod (hf H)).subset hs, ?_⟩
  have im' : f '' S = D (H-b) ×ˢ (D m \ {0}) := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨(show f q ∈ D (H-b) ×ˢ D (H+b) from im ▸ Set.mem_image_of_mem f (hs hq)).1,
        hq.2.2.2, hq.2.2.1⟩
    · rintro ⟨hp,hp',hnz⟩
      have hm : p.2 ∈ D (H+b) := Or.imp_right (fun h => lt_of_lt_of_le h
        (Nat.sub_le _ _)) hp'
      obtain ⟨q,hq,rfl⟩ := (show p ∈ f '' (D H ×ˢ D H) from im.symm ▸ ⟨hp,hm⟩)
      exact ⟨q,⟨hq.1,hq.2,hnz,hp'⟩,rfl⟩
  rw [← (hi.injOn (s := S)).ncard_image, im', Set.ncard_prod, Set.ncard_sdiff
    (Set.singleton_subset_iff.mpr (show (0 : K[X]) ∈ D m from Or.inl rfl)), hn, hn,
    Set.ncard_singleton]
