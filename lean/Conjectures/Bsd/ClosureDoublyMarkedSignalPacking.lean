import Mathlib

namespace ClosureDoublyMarkedSignalPackingProof

private lemma bernoulli_clear_denom (m : ℕ) :
    ∀ k : ℕ, k ≤ m + 1 → (m + 1 - k) * (m + 1) ^ k ≤ (m + 1) * m ^ k
  | 0, _ => by simp
  | k + 1, hk => by
      have ih := bernoulli_clear_denom m k (by omega)
      set d := m - k
      have hsub1 : m + 1 - (k + 1) = d := by omega
      have hsub2 : m + 1 - k = d + 1 := by omega
      have hd_le : d ≤ m := Nat.sub_le m k
      rw [hsub1]
      rw [hsub2] at ih
      have hstep1 : d * (m + 1) ≤ m * (d + 1) := by nlinarith
      calc
        d * (m + 1) ^ (k + 1) = (d * (m + 1)) * (m + 1) ^ k := by rw [pow_succ']; ring
        _ ≤ (m * (d + 1)) * (m + 1) ^ k := Nat.mul_le_mul_right _ hstep1
        _ = m * ((d + 1) * (m + 1) ^ k) := by ring
        _ ≤ m * ((m + 1) * m ^ k) := Nat.mul_le_mul_left m ih
        _ = (m + 1) * m ^ (k + 1) := by rw [pow_succ']; ring

private lemma succ_pow_le_two_mul_pow {n m : ℕ} (h : 2 * n ≤ m) :
    (m + 1) ^ n ≤ 2 * m ^ n := by
  have h1 := bernoulli_clear_denom m n (by omega)
  have h2 : m + 1 ≤ 2 * (m + 1 - n) := by omega
  have h3 : (m + 1) * (m + 1) ^ n ≤ (m + 1) * (2 * m ^ n) :=
    calc
      (m + 1) * (m + 1) ^ n ≤ (2 * (m + 1 - n)) * (m + 1) ^ n :=
        Nat.mul_le_mul_right _ h2
      _ = 2 * ((m + 1 - n) * (m + 1) ^ n) := by ring
      _ ≤ 2 * ((m + 1) * m ^ n) := Nat.mul_le_mul_left 2 h1
      _ = (m + 1) * (2 * m ^ n) := by ring
  exact Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos m)

private lemma extend_inj_to_perm {P : Type*} [Fintype P]
    (q : P → Prop) [DecidablePred q]
    (f : {x : P // q x} → P) (hf : Function.Injective f) :
    ∃ p : Equiv.Perm P, ∀ (x : P) (hx : q x), p x = f ⟨x, hx⟩ := by
  classical
  let r : P → Prop := fun y => ∃ s : {x : P // q x}, f s = y
  let e1 : {x : P // q x} ≃ {y : P // r y} :=
    { toFun := fun s => ⟨f s, ⟨s, rfl⟩⟩
      invFun := fun y => Classical.choose y.2
      left_inv := fun s => hf (Classical.choose_spec (⟨s, rfl⟩ : r (f s)))
      right_inv := fun y => Subtype.ext (Classical.choose_spec y.2) }
  have hcard1 : Fintype.card {x : P // q x} = Fintype.card {y : P // r y} :=
    Fintype.card_congr e1
  have hsum_q : Fintype.card {x : P // q x} + Fintype.card {x : P // ¬ q x} = Fintype.card P := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl q)
  have hsum_r : Fintype.card {y : P // r y} + Fintype.card {y : P // ¬ r y} = Fintype.card P := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl r)
  have hcard2 : Fintype.card {x : P // ¬ q x} = Fintype.card {y : P // ¬ r y} := by
    omega
  let e2 : {x : P // ¬ q x} ≃ {y : P // ¬ r y} := Fintype.equivOfCardEq hcard2
  let p : Equiv.Perm P :=
    (Equiv.sumCompl q).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl r))
  refine ⟨p, fun x hx => ?_⟩
  dsimp only [p, Equiv.trans_apply]
  have hsymm : (Equiv.sumCompl q).symm x = Sum.inl ⟨x, hx⟩ := by
    apply (Equiv.sumCompl q).injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [hsymm]
  rfl

end ClosureDoublyMarkedSignalPackingProof

open ClosureDoublyMarkedSignalPackingProof in
theorem Conjectures.Bsd.ClosureDoublyMarkedSignalPacking : (by classical exact ∀ {n : ℕ} {A : Type*} [Finite A] (a : A), 2 * n ≤ Nat.card A → ∀ (D : ((Fin n → A) × (Fin n → A)) → Fin n → Bool), (∀ x i, D x i = true → x.1 i = a ∧ x.2 i = a) → ∃ p : Equiv.Perm ((Fin n → A) × (Fin n → A)), ∃ g : (Fin n → A) → Fin n → Bool, ∀ x, D x ≠ (fun _ => false) → g (p x).1 = D x ∧ g (p x).2 = D x) := by
  classical
  intro n A _ a hcardA D hD
  cases nonempty_fintype A
  have hm : 2 * n ≤ Fintype.card A := by
    rwa [← Nat.card_eq_fintype_card]
  let T := {y : Fin n → Option A // ∃ i : Fin n, y i = none}
  let eNoNone : {y : Fin n → Option A // ¬ ∃ i : Fin n, y i = none} ≃ (Fin n → A) :=
    { toFun := fun y i => Option.getD (y.1 i) a
      invFun := fun f => ⟨fun i => some (f i), fun ⟨i, hi⟩ => by simp at hi⟩
      left_inv := fun y => by
        apply Subtype.ext
        funext i
        dsimp only
        cases h : y.1 i with
        | none => exact False.elim (y.2 ⟨i, h⟩)
        | some v => rfl
      right_inv := fun f => rfl }
  have hsumT : Fintype.card T + Fintype.card (Fin n → A) = Fintype.card (Fin n → Option A) := by
    have h1 : Fintype.card T + Fintype.card {y : Fin n → Option A // ¬ ∃ i : Fin n, y i = none} =
        Fintype.card (Fin n → Option A) := by
      rw [← Fintype.card_sum]
      exact Fintype.card_congr (Equiv.sumCompl (fun y : Fin n → Option A => ∃ i : Fin n, y i = none))
    have h2 : Fintype.card {y : Fin n → Option A // ¬ ∃ i : Fin n, y i = none} =
        Fintype.card (Fin n → A) := Fintype.card_congr eNoNone
    omega
  have hcard_fun : Fintype.card (Fin n → A) = (Fintype.card A) ^ n := by
    simp [Fintype.card_fin]
  have hcard_opt : Fintype.card (Fin n → Option A) = (Fintype.card A + 1) ^ n := by
    simp [Fintype.card_fin, Fintype.card_option]
  have hpow : (Fintype.card A + 1) ^ n ≤ 2 * (Fintype.card A) ^ n :=
    succ_pow_le_two_mul_pow hm
  have hcardT : Fintype.card T ≤ Fintype.card (Fin n → A) := by
    omega
  let e : T → (Fin n → A) := fun t =>
    (Fintype.equivFin (Fin n → A)).symm (Fin.castLE hcardT (Fintype.equivFin T t))
  have he_inj : Function.Injective e :=
    (Fintype.equivFin (Fin n → A)).symm.injective.comp
      ((Fin.castLE_injective hcardT).comp (Fintype.equivFin T).injective)
  let q : ((Fin n → A) × (Fin n → A)) → Prop := fun x => D x ≠ (fun _ => false)
  have hex_true : ∀ s : {x : (Fin n → A) × (Fin n → A) // q x}, ∃ i : Fin n, D s.1 i = true := by
    intro s
    by_contra hno
    apply s.2
    funext i
    cases hdi : D s.1 i
    · rfl
    · exact False.elim (hno ⟨i, hdi⟩)
  let enc : (Fin n → A) → (Fin n → Bool) → (Fin n → Option A) :=
    fun row mask i => if mask i = true then none else some (row i)
  have henc_none : ∀ (row : Fin n → A) (s : {x : (Fin n → A) × (Fin n → A) // q x}),
      ∃ i : Fin n, enc row (D s.1) i = none := by
    intro row s
    rcases hex_true s with ⟨i, hi⟩
    exact ⟨i, by simp [enc, hi]⟩
  have henc_isNone : ∀ (row : Fin n → A) (mask : Fin n → Bool) (i : Fin n),
      (enc row mask i).isNone = mask i := by
    intro row mask i
    cases hm_i : mask i <;> simp [enc, hm_i]
  have henc_getD : ∀ (row : Fin n → A) (mask : Fin n → Bool),
      (∀ i : Fin n, mask i = true → row i = a) →
      ∀ i : Fin n, Option.getD (enc row mask i) a = row i := by
    intro row mask hrow i
    cases hm_i : mask i
    · simp [enc, hm_i]
    · simp [enc, hm_i, hrow i hm_i]
  let c1 : {x : (Fin n → A) × (Fin n → A) // q x} → T :=
    fun s => ⟨enc s.1.1 (D s.1), henc_none s.1.1 s⟩
  let c2 : {x : (Fin n → A) × (Fin n → A) // q x} → T :=
    fun s => ⟨enc s.1.2 (D s.1), henc_none s.1.2 s⟩
  let f : {x : (Fin n → A) × (Fin n → A) // q x} → (Fin n → A) × (Fin n → A) :=
    fun s => (e (c1 s), e (c2 s))
  have hf_inj : Function.Injective f := by
    intro s1 s2 hfs
    have h1 : c1 s1 = c1 s2 := he_inj (congr_arg Prod.fst hfs)
    have h2 : c2 s1 = c2 s2 := he_inj (congr_arg Prod.snd hfs)
    have hrow1 : s1.1.1 = s2.1.1 := by
      funext i
      have hi := congr_fun (congr_arg Subtype.val h1) i
      have hget := congr_arg (fun o => Option.getD o a) hi
      dsimp only [c1] at hget
      rwa [henc_getD s1.1.1 (D s1.1) (fun j hj => (hD s1.1 j hj).1) i,
        henc_getD s2.1.1 (D s2.1) (fun j hj => (hD s2.1 j hj).1) i] at hget
    have hrow2 : s1.1.2 = s2.1.2 := by
      funext i
      have hi := congr_fun (congr_arg Subtype.val h2) i
      have hget := congr_arg (fun o => Option.getD o a) hi
      dsimp only [c2] at hget
      rwa [henc_getD s1.1.2 (D s1.1) (fun j hj => (hD s1.1 j hj).2) i,
        henc_getD s2.1.2 (D s2.1) (fun j hj => (hD s2.1 j hj).2) i] at hget
    exact Subtype.ext (Prod.ext hrow1 hrow2)
  rcases extend_inj_to_perm q f hf_inj with ⟨p, hp⟩
  let g : (Fin n → A) → Fin n → Bool := fun y =>
    if hy : ∃ t : T, e t = y then fun i => ((Classical.choose hy).1 i).isNone else fun _ => false
  have hg_eval : ∀ t : T, g (e t) = fun i => (t.1 i).isNone := by
    intro t
    have hex : ∃ t' : T, e t' = e t := ⟨t, rfl⟩
    have hchoose : Classical.choose hex = t := he_inj (Classical.choose_spec hex)
    simp only [g, hex, ↓reduceDIte, hchoose]
  refine ⟨p, g, fun x hx => ?_⟩
  rw [hp x hx]
  dsimp only [f]
  rw [hg_eval (c1 ⟨x, hx⟩), hg_eval (c2 ⟨x, hx⟩)]
  refine ⟨?_, ?_⟩
  · funext i
    exact henc_isNone x.1 (D x) i
  · funext i
    exact henc_isNone x.2 (D x) i
