import Mathlib

open Finset

private theorem commonKernel : (by
  classical
  exact
    ∀ (n t : ℕ) (S : Finset ℕ)
        (A : ℕ → ((Fin n → ZMod 2) →ₗ[ZMod 2] (Fin t → ZMod 2))),
      2^(n-t*S.card) - 1 ≤
        (Finset.univ.filter (fun x : Fin n → ZMod 2 => x ≠ 0 ∧ ∀ i ∈ S, A i x = 0)).card) := by
  classical
  intro n t S A
  let F : (Fin n → ZMod 2) →ₗ[ZMod 2] (↥S → Fin t → ZMod 2) :=
    LinearMap.pi (fun i : ↥S => A i.val)
  have h := F.finrank_range_add_finrank_ker
  have l := F.range.finrank_le
  rw [Module.finrank_pi, Fintype.card_fin] at h
  rw [Module.finrank_pi_fintype] at l
  simp only [Module.finrank_pi, Fintype.card_fin, sum_const, card_univ,
    Fintype.card_coe, smul_eq_mul] at l
  rw [mul_comm S.card t] at l
  let K := univ.filter (fun x => x ∈ F.ker)
  have sz : K.card = 2 ^ Module.finrank (ZMod 2) F.ker := by
    have q := Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥F.ker)
    rw [ZMod.card] at q
    rw [← q]
    exact (Fintype.card_subtype (fun x => x ∈ F.ker)).symm
  have hz : 0 ∈ K := mem_filter.mpr ⟨mem_univ _, F.ker.zero_mem⟩
  have sub : K.erase 0 ⊆ univ.filter (fun x => x ≠ 0 ∧ ∀ i ∈ S, A i x = 0) := by
    intro x hx
    obtain ⟨hn,hm⟩ := mem_erase.mp hx
    have eq := LinearMap.mem_ker.mp (mem_filter.mp hm).2
    exact mem_filter.mpr ⟨mem_univ _, hn, fun i hi => congrFun eq ⟨i,hi⟩⟩
  apply le_trans _ (card_le_card sub)
  rw [card_erase_of_mem hz, sz]
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) 1


theorem Conjectures.Goldbach.Hpz47mBudget : (by
  classical
  exact
    ∀ (n t k b : ℕ) (S : Finset ℕ)
        (A : ℕ → ((Fin n → ZMod 2) →ₗ[ZMod 2] (Fin t → ZMod 2))),
      (∀ x : Fin n → ZMod 2, x ≠ 0 → (S.filter (fun i => A i x = 0)).card ≤ b) →
      S.card.choose k * (2^(n-k*t) - 1) ≤ (2^n - 1) * b.choose k) := by
  classical
  intro n t k b S A h
  let V := univ.erase (0 : Fin n → ZMod 2)
  let P := S.powersetCard k
  let Z (x : Fin n → ZMod 2) := S.filter fun i => A i x = 0
  have sz : V.card = 2^n-1 := by
    rw [show V = _ from rfl,card_erase_of_mem (mem_univ _),card_univ,
      Fintype.card_fun,ZMod.card,Fintype.card_fin]
  have lo (T : Finset ℕ) (ht : T ∈ P) :
      2^(n-k*t)-1 ≤ ∑ x ∈ V, if T ⊆ Z x then 1 else 0 := by
    rw [← card_filter, mul_comm k t,← (mem_powersetCard.mp ht).2]
    apply le_trans (commonKernel n t T A)
    apply card_le_card
    intro x hx
    obtain ⟨hm,hn,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hn,hm⟩,
      fun i hi => mem_filter.mpr ⟨(mem_powersetCard.mp ht).1 hi,he i hi⟩⟩
  have up (x : Fin n → ZMod 2) (hx : x ∈ V) :
      (∑ T ∈ P, if T ⊆ Z x then 1 else 0) ≤ b.choose k := by
    rw [← card_filter]
    apply le_trans _ (Nat.choose_le_choose k (h x (mem_erase.mp hx).1))
    rw [← card_powersetCard]
    apply card_le_card
    intro T ht
    exact mem_powersetCard.mpr ⟨(mem_filter.mp ht).2,(mem_powersetCard.mp (mem_filter.mp ht).1).2⟩
  have e := sum_le_sum lo
  rw [sum_comm] at e
  have r := e.trans (sum_le_sum up)
  simp only [P, sum_const, smul_eq_mul, card_powersetCard, sz] at r
  exact r
