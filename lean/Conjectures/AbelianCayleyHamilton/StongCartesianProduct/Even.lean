import Conjectures.AbelianCayleyHamilton.ProductAndQuotientEngine

namespace HamDecomp.StongEven
open SimpleGraph

/-! ### A parity lemma for choices in triples -/

section Parity
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- the weight of a map together with two choices -/
def weight (S : ι × Fin 3 → ι × Fin 3 → ZMod 2) (f : ι → ι) (x : (ι → Fin 3) × (ι → Fin 3)) :
    ZMod 2 :=
  ∏ P, if x.2 P = x.1 P then (if f P = P then 1 else 0) else S (P, x.2 P) (f P, x.1 (f P))

lemma weight_swap (S : ι × Fin 3 → ι × Fin 3 → ZMod 2) (hS : ∀ a b, S a b = S b a)
    (e : Equiv.Perm ι) (s l : ι → Fin 3) :
    weight S (⇑e⁻¹) (l, s) = weight S (⇑e) (s, l) := by
  unfold weight
  by_cases hc : ∀ P, l P = s P → e P = P
  · rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun Q _ => ?_
    have hi : e⁻¹ (e Q) = Q := by simp
    dsimp only
    rw [hi]
    by_cases hQ : e Q = Q
    · rw [hQ]
      by_cases h : l Q = s Q
      · simp [h]
      · simp [h, Ne.symm h, hS (Q, s Q)]
    · have h1 : ¬ l Q = s Q := fun h => hQ (hc Q h)
      have h2 : ¬ s (e Q) = l (e Q) := fun h => hQ (e.injective (hc _ h.symm))
      simp [h1, h2, hS (e Q, s (e Q))]
  · obtain ⟨P, hP⟩ := not_forall.1 hc
    obtain ⟨h1, h2⟩ := Classical.not_imp.1 hP
    rw [Finset.prod_eq_zero (Finset.mem_univ P), Finset.prod_eq_zero (Finset.mem_univ P)]
    · simp [h1, h2]
    · have : ¬ (Equiv.symm e) P = P := fun h => h2 ((Equiv.symm_apply_eq e).1 h).symm
      simp [h1, this]

lemma weight_zero (S : ι × Fin 3 → ι × Fin 3 → ZMod 2) (f : ι → ι)
    (hf : ¬ Function.Surjective f) : ∑ x, weight S f x = 0 := by
  obtain ⟨P, hP⟩ := not_forall.1 hf
  have hP' : ∀ Q, f Q ≠ P := fun Q h => hP ⟨Q, h⟩
  have key : ∀ (s l : ι → Fin 3) (c : Fin 3), s P ≠ l P → c ≠ l P →
      weight S f (Function.update s P c, l) = weight S f (s, l) := by
    intro s l c h1 h2
    unfold weight
    refine Finset.prod_congr rfl fun Q _ => ?_
    dsimp only
    rw [Function.update_of_ne (hP' Q)]
    by_cases hQ : Q = P
    · subst hQ
      simp [h1.symm, h2.symm]
    · simp only [Function.update_of_ne hQ]
  have third : ∀ a b : Fin 3, a ≠ b → (-(a + b) ≠ a ∧ -(a + b) ≠ b ∧ -(-(a + b) + b) = a) := by
    decide
  refine Finset.sum_involution
    (fun x _ => (Function.update x.1 P (-(x.1 P + x.2 P)), x.2)) ?_ ?_ ?_ ?_
  · rintro ⟨s, l⟩ _
    by_cases h : s P = l P
    · have z : ∀ s' : ι → Fin 3, s' P = l P → weight S f (s', l) = 0 := by
        intro s' h'
        unfold weight
        exact Finset.prod_eq_zero (Finset.mem_univ P) (by simp [h', hP' P])
      have e3 : ∀ a : Fin 3, -(a + a) = a := by decide
      rw [z s h, z _ (by simp [h, e3]), add_zero]
    · dsimp only
      rw [key s l _ h (third _ _ h).2.1, CharTwo.add_self_eq_zero]
  · rintro ⟨s, l⟩ _ hne heq
    by_cases h : s P = l P
    · refine hne ?_
      unfold weight
      exact Finset.prod_eq_zero (Finset.mem_univ P) (by simp [h, hP' P])
    · have := congrFun (congrArg Prod.fst heq) P
      simp only [Function.update_self] at this
      exact (third _ _ h).1 this
  · intro _ _; exact Finset.mem_univ _
  · rintro ⟨s, l⟩ _
    simp

lemma weight_total (S : ι × Fin 3 → ι × Fin 3 → ZMod 2) (hS : ∀ a b, S a b = S b a) :
    ∑ f : ι → ι, ∑ x, weight S f x = 1 := by
  rw [← Fintype.sum_of_injective (fun e : Equiv.Perm ι => (⇑e : ι → ι)) DFunLike.coe_injective
    (fun e => ∑ x, weight S (⇑e) x) _ ?_ (fun _ => rfl)]
  swap
  · intro f hf
    refine weight_zero S f fun hs => hf ⟨Equiv.ofBijective f
      ⟨Finite.injective_iff_surjective.2 hs, hs⟩, rfl⟩
  rw [← Fintype.sum_prod_type']
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun y : Equiv.Perm ι × ((ι → Fin 3) × (ι → Fin 3)) => y.1 = 1 ∧ y.2.1 = y.2.2)]
  have h0 : ∑ y ∈ Finset.univ.filter
      (fun y : Equiv.Perm ι × ((ι → Fin 3) × (ι → Fin 3)) => ¬ (y.1 = 1 ∧ y.2.1 = y.2.2)),
      weight S (⇑y.1) y.2 = 0 := by
    refine Finset.sum_involution (fun y _ => (y.1⁻¹, (y.2.2, y.2.1))) ?_ ?_ ?_ ?_
    · rintro ⟨e, s, l⟩ _
      dsimp only
      rw [weight_swap S hS, CharTwo.add_self_eq_zero]
    · rintro ⟨e, s, l⟩ hy hne heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨h1, h2, _⟩ := heq
      have hy := (Finset.mem_filter.1 hy).2
      dsimp only at hy hne
      apply hne
      subst h2
      have : ¬ e = 1 := fun h => hy ⟨h, rfl⟩
      obtain ⟨P, hP⟩ : ∃ P, e P ≠ P := by
        by_contra hh
        exact this (Equiv.ext fun P => by simpa using not_not.1 (not_exists.1 hh P))
      unfold weight
      exact Finset.prod_eq_zero (Finset.mem_univ P) (by simp [hP])
    · rintro ⟨e, s, l⟩ hy
      have hy := (Finset.mem_filter.1 hy).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      dsimp only at hy ⊢
      exact fun h => hy ⟨inv_eq_one.1 h.1, h.2.symm⟩
    · rintro ⟨e, s, l⟩ _
      simp
  rw [h0, add_zero]
  have h1 : ∑ y ∈ Finset.univ.filter
      (fun y : Equiv.Perm ι × ((ι → Fin 3) × (ι → Fin 3)) => y.1 = 1 ∧ y.2.1 = y.2.2),
      weight S (⇑y.1) y.2 = ∑ _s : ι → Fin 3, (1 : ZMod 2) := by
    symm
    refine Finset.sum_bij (fun s _ => (1, (s, s))) ?_ ?_ ?_ ?_
    · intro s _; simp
    · intro s _ s' _ h; simpa using h
    · rintro ⟨e, s, l⟩ hy
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hy).2
      dsimp only at h1 h2
      exact ⟨s, Finset.mem_univ _, by rw [h1, h2]⟩
    · intro s _; simp [weight]
  rw [h1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Nat.cast_pow]
  rw [show ((3 : ℕ) : ZMod 2) = 1 by decide, one_pow]

/-- In a symmetric system on triples one vertex of each triple can be chosen such that the two
other vertices have the same parity of connection to the chosen set. -/
theorem odd_choice (S : ι × Fin 3 → ι × Fin 3 → ZMod 2) (hS : ∀ a b, S a b = S b a) :
    ∃ s : ι → Fin 3, ∀ P, ∑ P', ∑ l ∈ Finset.univ.erase (s P), S (P, l) (P', s P') = 0 := by
  by_contra hno
  have h2 : ∀ z : ZMod 2, z ≠ 0 → 1 + z = 0 := by decide
  have hz : ∑ s : ι → Fin 3, ∏ P,
      (1 + ∑ P', ∑ l ∈ Finset.univ.erase (s P), S (P, l) (P', s P')) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    obtain ⟨P, hP⟩ := not_forall.1 (not_exists.1 hno s)
    exact Finset.prod_eq_zero (Finset.mem_univ P) (h2 _ hP)
  have hx : ∀ s : ι → Fin 3, ∏ P,
      (1 + ∑ P', ∑ l ∈ Finset.univ.erase (s P), S (P, l) (P', s P')) =
      ∑ f : ι → ι, ∑ l : ι → Fin 3, weight S f (s, l) := by
    intro s
    have h1 : ∀ P, 1 + ∑ P', ∑ l ∈ Finset.univ.erase (s P), S (P, l) (P', s P') =
        ∑ q : ι × Fin 3, if q.2 = s P then (if q.1 = P then 1 else 0)
          else S (P, q.2) (q.1, s q.1) := by
      intro P
      rw [Fintype.sum_prod_type]
      have : ∀ P', (∑ l, if l = s P then (if P' = P then (1 : ZMod 2) else 0)
          else S (P, l) (P', s P')) =
          (if P' = P then 1 else 0) + ∑ l ∈ Finset.univ.erase (s P), S (P, l) (P', s P') := by
        intro P'
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (s P))]
        congr 1
        · simp
        · exact Finset.sum_congr rfl fun l hl => by simp [Finset.ne_of_mem_erase hl]
      simp only [this]
      rw [Finset.sum_add_distrib]
      simp
    simp only [h1]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow ι (fun _ => ι) (fun _ => Fin 3)) _ _ ?_
    intro φ
    rfl
  simp only [hx] at hz
  rw [Finset.sum_comm] at hz
  have := weight_total S hS
  simp only [Fintype.sum_prod_type] at this
  rw [hz] at this
  exact zero_ne_one this

/-- the same with a balanced correction inside every triple -/
theorem odd_choice' (S : ι × Fin 3 → ι × Fin 3 → ZMod 2)
    (hS : ∀ a b, a.1 ≠ b.1 → S a b = S b a) (d : ι → Fin 3 → ZMod 2)
    (hd : ∀ P, d P 0 + d P 1 + d P 2 = 0) :
    ∃ s : ι → Fin 3, ∀ P, d P (s P) +
      ∑ P' ∈ Finset.univ.erase P, ∑ l ∈ Finset.univ.erase (s P), S (P, l) (P', s P') = 0 := by
  obtain ⟨s, hs⟩ := odd_choice
    (fun a b => if a.1 = b.1 then d a.1 (-(a.2 + b.2)) else S a b) (by
      rintro ⟨P, l⟩ ⟨Q, i⟩
      by_cases h : P = Q
      · subst h; simp [add_comm]
      · simp only [h, Ne.symm h, ite_false]
        exact hS _ _ h)
  refine ⟨s, fun P => ?_⟩
  have h := hs P
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P)] at h
  have h1 : ∀ i : Fin 3, ∑ l ∈ Finset.univ.erase i, d P (-(l + i)) = d P i := by
    have hdP := hd P
    generalize d P = g at hdP
    revert g
    decide
  rw [← h]
  congr 1
  · rw [← h1 (s P)]
    exact Finset.sum_congr rfl fun l _ => by simp only [ite_true]
  · refine Finset.sum_congr rfl fun P' hP' => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [(Finset.ne_of_mem_erase hP').symm]

end Parity

/-! ### A rainbow star forest -/

section Stars
variable {V : Type} [Fintype V] [DecidableEq V] {s : ℕ}

/-- a subset choice of leaves `l` and centres `c`, defined on the colours of `S` -/
structure Good (τ : Fin s → Equiv.Perm V) (u v : V) (S : Finset (Fin s)) (l c : Fin s → V) :
    Prop where
  lf : ∀ j ∈ S, l j ≠ u ∧ l j ≠ v
  ce : ∀ j ∈ S, c j ≠ u ∧ c j ≠ v
  re : ∀ j ∈ S, c j = τ j (l j) ∨ l j = τ j (c j)
  inj : ∀ j ∈ S, ∀ k ∈ S, l j = l k → j = k
  ne : ∀ j ∈ S, ∀ k ∈ S, l j ≠ c k
  two : ∀ x, (S.filter fun k => c k = x).card ≤ 2

omit [Fintype V] in
lemma Good.mono {τ : Fin s → Equiv.Perm V} {u v : V} {S S' : Finset (Fin s)} {l c : Fin s → V}
    (h : Good τ u v S l c) (hs : S' ⊆ S) : Good τ u v S' l c where
  lf j hj := h.lf j (hs hj)
  ce j hj := h.ce j (hs hj)
  re j hj := h.re j (hs hj)
  inj j hj k hk := h.inj j (hs hj) k (hs hk)
  ne j hj k hk := h.ne j (hs hj) k (hs hk)
  two x := (Finset.card_le_card (Finset.filter_subset_filter _ hs)).trans (h.two x)

omit [Fintype V] in
lemma Good.extend {τ : Fin s → Equiv.Perm V} {u v : V} {S : Finset (Fin s)} {l c : Fin s → V}
    (h : Good τ u v S l c) {j : Fin s} (hj : j ∉ S) {z w : V}
    (hz : z ≠ u ∧ z ≠ v) (hw : w ≠ u ∧ w ≠ v) (hzl : ∀ k ∈ S, l k ≠ z) (hzc : ∀ k ∈ S, c k ≠ z)
    (hwl : ∀ k ∈ S, l k ≠ w) (hzw : z ≠ w) (hf : (S.filter fun k => c k = w).card ≤ 1)
    (hr : w = τ j z ∨ z = τ j w) :
    Good τ u v (insert j S) (Function.update l j z) (Function.update c j w) := by
  have hne : ∀ k ∈ S, k ≠ j := fun k hk e => hj (e ▸ hk)
  constructor
  · intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · simpa using hz
    · rw [Function.update_of_ne (hne k hk)]; exact h.lf k hk
  · intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · simpa using hw
    · rw [Function.update_of_ne (hne k hk)]; exact h.ce k hk
  · intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · simpa using hr
    · rw [Function.update_of_ne (hne k hk), Function.update_of_ne (hne k hk)]; exact h.re k hk
  · intro k hk k' hk'
    rcases Finset.mem_insert.1 hk with rfl | h1 <;> rcases Finset.mem_insert.1 hk' with rfl | h2
    · exact fun _ => rfl
    · rw [Function.update_self, Function.update_of_ne (hne k' h2)]
      exact fun e => absurd e.symm (hzl k' h2)
    · rw [Function.update_self, Function.update_of_ne (hne k h1)]
      exact fun e => absurd e (hzl k h1)
    · rw [Function.update_of_ne (hne k h1), Function.update_of_ne (hne k' h2)]
      exact h.inj k h1 k' h2
  · intro k hk k' hk'
    rcases Finset.mem_insert.1 hk with rfl | h1 <;> rcases Finset.mem_insert.1 hk' with rfl | h2
    · simpa using hzw
    · rw [Function.update_self, Function.update_of_ne (hne k' h2)]
      exact (hzc k' h2).symm
    · rw [Function.update_self, Function.update_of_ne (hne k h1)]
      exact hwl k h1
    · rw [Function.update_of_ne (hne k h1), Function.update_of_ne (hne k' h2)]
      exact h.ne k h1 k' h2
  · intro x
    by_cases hx : x = w
    · subst hx
      calc _ ≤ (insert j (S.filter fun k => c k = x)).card := by
            refine Finset.card_le_card fun k hk => ?_
            obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
            rcases Finset.mem_insert.1 h1 with rfl | h1
            · exact Finset.mem_insert_self _ _
            · rw [Function.update_of_ne (hne k h1)] at h2
              exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨h1, h2⟩)
        _ ≤ _ := (Finset.card_insert_le _ _).trans (by omega)
    · refine le_trans (Finset.card_le_card fun k hk => ?_) (h.two x)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
      rcases Finset.mem_insert.1 h1 with rfl | h1
      · rw [Function.update_self] at h2
        exact absurd h2.symm hx
      · rw [Function.update_of_ne (hne k h1)] at h2
        exact Finset.mem_filter.2 ⟨h1, h2⟩

/-- if a colour is missing, the subset choice can be improved -/
lemma Good.improve {τ : Fin s → Equiv.Perm V} {u v : V} (hfix : ∀ j x, τ j x ≠ x)
    (hn : 2 * s + 3 ≤ Fintype.card V) {S : Finset (Fin s)} {l c : Fin s → V}
    (h : Good τ u v S l c) {j : Fin s} (hj : j ∉ S) :
    ∃ S' l' c', Good τ u v S' l' c' ∧
      (S.card < S'.card ∨ S.card = S'.card ∧ (S.image c).card < (S'.image c').card) := by
  classical
  by_contra hno
  have hno : ∀ S' l' c', Good τ u v S' l' c' → ¬ S.card < S'.card ∧
      ¬ (S.card = S'.card ∧ (S.image c).card < (S'.image c').card) := fun S' l' c' g =>
    ⟨fun e => hno ⟨S', l', c', g, Or.inl e⟩, fun e => hno ⟨S', l', c', g, Or.inr e⟩⟩
  let M : Finset V := (S.image c).filter fun x => (S.filter fun k => c k = x).card = 2
  let Z : Finset V := Finset.univ \ ({u, v} ∪ (S.image l ∪ S.image c))
  have hM : S.card = (S.image c).card + M.card := by
    rw [Finset.card_eq_sum_card_image c S, Finset.card_filter, Finset.card_eq_sum_ones,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have h2 := h.two x
    have h1 : 0 < (S.filter fun k => c k = x).card := by
      obtain ⟨k, hk, e⟩ := Finset.mem_image.1 hx
      exact Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨hk, e⟩⟩
    split_ifs <;> omega
  have hS : S.card < s := by
    simpa using Finset.card_lt_univ_of_notMem hj
  have hZ : Fintype.card V ≤ Z.card + (2 + (S.card + (S.image c).card)) := by
    change _ ≤ (Finset.univ \ ({u, v} ∪ (S.image l ∪ S.image c))).card + _
    have h1 := Finset.card_sdiff_add_card (Finset.univ : Finset V)
      ({u, v} ∪ (S.image l ∪ S.image c))
    rw [Finset.union_eq_left.2 (Finset.subset_univ _), Finset.card_univ] at h1
    have h2 := Finset.card_union_le ({u, v} : Finset V) (S.image l ∪ S.image c)
    have h3 := Finset.card_union_le (S.image l) (S.image c)
    have h4 : (S.image l).card ≤ S.card := Finset.card_image_le
    have h5 : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  have key : ∀ z ∈ Z, τ j z ∈ ({u, v} : Finset V) ∪ M := by
    intro z hz
    have hz' := (Finset.mem_sdiff.1 hz).2
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      not_or, not_exists, not_and] at hz'
    obtain ⟨huv, hzl, hzc⟩ := hz'
    by_contra hw
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    obtain ⟨hw, hwM⟩ := hw
    have hzw : z ≠ τ j z := (hfix j z).symm
    by_cases hl : ∃ i ∈ S, l i = τ j z
    · obtain ⟨i, hi, e⟩ := hl
      have hij : j ≠ i := fun e => hj (e ▸ hi)
      have g0 := h.mono (S' := S.erase i) (Finset.erase_subset _ _)
      by_cases h1 : (S.filter fun k => c k = c i).card = 1
      · have hu : ∀ k ∈ S.erase i, c k ≠ c i := by
          intro k hk e'
          obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
          have p1 : k ∈ ({a} : Finset (Fin s)) :=
            ha ▸ Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hk, e'⟩
          have p2 : i ∈ ({a} : Finset (Fin s)) := ha ▸ Finset.mem_filter.2 ⟨hi, rfl⟩
          exact Finset.ne_of_mem_erase hk
            ((Finset.mem_singleton.1 p1).trans (Finset.mem_singleton.1 p2).symm)
        have hcl : ∀ k ∈ S.erase i, c k ≠ l i :=
          fun k hk e => h.ne i hi k (Finset.mem_of_mem_erase hk) e.symm
        have g1 := g0.extend (Finset.notMem_erase i S) (z := c i) (w := l i) (h.ce i hi) (h.lf i hi)
          (fun k hk => h.ne k (Finset.mem_of_mem_erase hk) i hi) hu
          (fun k hk e => Finset.ne_of_mem_erase hk (h.inj k (Finset.mem_of_mem_erase hk) i hi e))
          (h.ne i hi i hi).symm
          (by rw [Finset.filter_eq_empty_iff.2 fun k hk => hcl k hk]; simp) (h.re i hi).symm
        rw [Finset.insert_erase hi] at g1
        have g2 := g1.extend hj (z := z) (w := τ j z) huv hw
          (by
            intro k hk
            by_cases hki : k = i
            · subst hki; rw [Function.update_self]; exact hzc k hk
            · rw [Function.update_of_ne hki]; exact hzl k hk)
          (by
            intro k hk
            by_cases hki : k = i
            · subst hki; rw [Function.update_self]; exact hzl k hk
            · rw [Function.update_of_ne hki]; exact hzc k hk)
          (by
            intro k hk
            by_cases hki : k = i
            · subst hki; rw [Function.update_self, ← e]; exact (h.ne k hk k hk).symm
            · rw [Function.update_of_ne hki, ← e]
              exact fun e' => hki (h.inj k hk i hi e'))
          hzw
          (by
            refine (Finset.card_le_card (t := {i}) fun k hk => ?_).trans (by simp)
            obtain ⟨hk, e'⟩ := Finset.mem_filter.1 hk
            by_contra hki
            rw [Finset.mem_singleton] at hki
            rw [Function.update_of_ne hki, ← e] at e'
            exact h.ne i hi k hk e'.symm)
          (Or.inl rfl)
        exact (hno _ _ _ g2).1 (by rw [Finset.card_insert_of_notMem hj]; omega)
      · obtain ⟨i', hi', hne, hc⟩ : ∃ i' ∈ S, i' ≠ i ∧ c i' = c i := by
          have p : 1 < (S.filter fun k => c k = c i).card := by
            have : 0 < (S.filter fun k => c k = c i).card :=
              Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hi, rfl⟩⟩
            omega
          obtain ⟨i', hi', hne⟩ := Finset.exists_mem_ne p i
          exact ⟨i', (Finset.mem_filter.1 hi').1, hne, (Finset.mem_filter.1 hi').2⟩
        have hj' : j ∉ S.erase i := fun e => hj (Finset.mem_of_mem_erase e)
        have g2 := g0.extend hj' (z := z) (w := τ j z) huv hw
          (fun k hk => hzl k (Finset.mem_of_mem_erase hk))
          (fun k hk => hzc k (Finset.mem_of_mem_erase hk))
          (fun k hk e' => Finset.ne_of_mem_erase hk
            (h.inj k (Finset.mem_of_mem_erase hk) i hi (e'.trans e.symm)))
          hzw
          (by
            rw [Finset.filter_eq_empty_iff.2 fun k hk e' =>
              h.ne i hi k (Finset.mem_of_mem_erase hk) (e.trans e'.symm)]
            simp)
          (Or.inl rfl)
        refine (hno _ _ _ g2).2 ⟨?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hj', Finset.card_erase_of_mem hi]
          have : 0 < S.card := Finset.card_pos.2 ⟨i, hi⟩
          omega
        · have hw' : τ j z ∉ S.image c := by
            intro e'
            obtain ⟨k, hk, e'⟩ := Finset.mem_image.1 e'
            exact h.ne i hi k hk (e.trans e'.symm)
          rw [← Nat.add_one_le_iff, ← Finset.card_insert_of_notMem hw']
          refine Finset.card_le_card fun x hx => ?_
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact Finset.mem_image.2 ⟨j, Finset.mem_insert_self _ _, by simp⟩
          · obtain ⟨k, hk, e'⟩ := Finset.mem_image.1 hx
            have : ∃ k' ∈ S.erase i, c k' = x := by
              by_cases hki : k = i
              · subst hki
                exact ⟨i', Finset.mem_erase.2 ⟨hne, hi'⟩, hc.trans e'⟩
              · exact ⟨k, Finset.mem_erase.2 ⟨hki, hk⟩, e'⟩
            obtain ⟨k', hk', e''⟩ := this
            refine Finset.mem_image.2 ⟨k', Finset.mem_insert_of_mem hk', ?_⟩
            have hkj : k' ≠ j := by
              rintro rfl
              exact hj' hk'
            rw [Function.update_of_ne hkj]
            exact e''
    · have hl : ∀ k ∈ S, l k ≠ τ j z := fun k hk e => hl ⟨k, hk, e⟩
      have g2 := h.extend hj (z := z) (w := τ j z) huv hw hzl hzc hl hzw
        (by
          by_contra hc
          have h2 := h.two (τ j z)
          obtain ⟨k, hk⟩ : (S.filter fun k => c k = τ j z).Nonempty :=
            Finset.card_pos.1 (by omega)
          exact hwM (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨k, Finset.mem_filter.1 hk⟩,
            by omega⟩))
        (Or.inl rfl)
      exact (hno _ _ _ g2).1 (by rw [Finset.card_insert_of_notMem hj]; omega)
  have h1 := Finset.card_le_card_of_injOn (τ j) key ((τ j).injective.injOn)
  have h2 := Finset.card_union_le ({u, v} : Finset V) M
  have h3 : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
  omega

theorem star_forest (τ : Fin s → Equiv.Perm V) (u v : V) (hfix : ∀ j x, τ j x ≠ x)
    (hn : 2 * s + 3 ≤ Fintype.card V) :
    ∃ l c : Fin s → V, (∀ j, l j ≠ u ∧ l j ≠ v) ∧ (∀ j, c j ≠ u ∧ c j ≠ v) ∧
      (∀ j, c j = τ j (l j) ∨ l j = τ j (c j)) ∧ Function.Injective l ∧ (∀ j k, l j ≠ c k) ∧
      ∀ i j k, c i = c j → c i = c k → i = j ∨ i = k ∨ j = k := by
  classical
  let F : Finset (Finset (Fin s) × (Fin s → V) × (Fin s → V)) :=
    Finset.univ.filter fun p => Good τ u v p.1 p.2.1 p.2.2
  have hF : F.Nonempty := by
    refine ⟨(∅, fun _ => u, fun _ => u), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    constructor <;> simp
  obtain ⟨⟨S, l, c⟩, hm, hmax⟩ := Finset.exists_max_image F
    (fun p => p.1.card * (Fintype.card V + 1) + (p.1.image p.2.2).card) hF
  have h : Good τ u v S l c := (Finset.mem_filter.1 hm).2
  have hall : ∀ j, j ∈ S := by
    by_contra hc
    obtain ⟨j, hj⟩ := not_forall.1 hc
    obtain ⟨S', l', c', g, hlt⟩ := h.improve hfix hn hj
    have h1 := hmax (S', l', c') (Finset.mem_filter.2 ⟨Finset.mem_univ _, g⟩)
    dsimp only at h1
    have h2 : (S.image c).card ≤ Fintype.card V := Finset.card_le_univ _
    rcases hlt with hlt | ⟨he, hlt⟩
    · have := Nat.mul_le_mul_right (Fintype.card V + 1) (Nat.succ_le_iff.2 hlt)
      rw [Nat.succ_mul] at this
      omega
    · rw [he] at h1
      omega
  refine ⟨l, c, fun j => h.lf j (hall j), fun j => h.ce j (hall j), fun j => h.re j (hall j),
    fun j k => h.inj j (hall j) k (hall k), fun j k => h.ne j (hall j) k (hall k), ?_⟩
  intro i j k h1 h2
  by_contra hc
  simp only [not_or] at hc
  have := h.two (c i)
  have h3 : 2 < (S.filter fun k => c k = c i).card :=
    Finset.two_lt_card.2 ⟨i, Finset.mem_filter.2 ⟨hall i, rfl⟩, j,
      Finset.mem_filter.2 ⟨hall j, h1.symm⟩, k, Finset.mem_filter.2 ⟨hall k, h2.symm⟩,
      hc.1, hc.2.1, hc.2.2⟩
  omega

end Stars

/-! ### Layouts and connectivity -/

section Layout
variable {V : Type} {s : ℕ}

/-- both ring edges at `x` are in the raised position -/
def Bf (ρ : Equiv.Perm V) (up : V → Prop) (x : V) : Prop := up (ρ⁻¹ x) ∧ up x

/-- both ring edges at `x` are in the lowered position -/
def Af (ρ : Equiv.Perm V) (up : V → Prop) (x : V) : Prop := ¬ up (ρ⁻¹ x) ∧ ¬ up x

/-- the combinatorial data that determine the decomposition -/
structure Layout (ρ : Equiv.Perm V) (τ : Fin s → Equiv.Perm V) (u v : V) (up : V → Prop)
    (a b : Fin s → V) : Prop where
  hv : ρ u = v
  uv : u ≠ v
  ai : Function.Injective a
  bi : Function.Injective b
  au : ∀ j, a j ≠ u
  av : ∀ j, a j ≠ v
  bu : ∀ j, b j ≠ u
  bv : ∀ j, b j ≠ v
  step : ∀ j, τ j (a j) = b j
  upv : ¬ up v
  upu : up u ↔ up (ρ⁻¹ u)
  arc : ∀ j, Bf ρ up (a j) ↔ ¬ Af ρ up (b j)
  covB : ∀ x, x ≠ u → x ≠ v → Bf ρ up x → ∃ j, a j = x
  covA : ∀ x, x ≠ u → x ≠ v → Af ρ up x → ∃ j, b j = x
  ht : ∃ h : V → ℕ, (∀ x, h x ≤ 2) ∧ ∀ j, h (b j) = h (a j) + 1

variable {ρ : Equiv.Perm V} {τ : Fin s → Equiv.Perm V} {u v : V} {up : V → Prop} {a b : Fin s → V}

lemma Af.not_Bf {x : V} (h : Af ρ up x) : ¬ Bf ρ up x := fun h' => h.2 h'.2

lemma Layout.fwd (L : Layout ρ τ u v up a b) (Q : V → Prop)
    (h : ∀ x, (∀ j, a j = x → Q (b j)) → Q x) : ∀ x, Q x := by
  obtain ⟨g, g2, hg⟩ := L.ht
  have : ∀ k x, 2 - g x = k → Q x := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hx
      refine h x fun j hj => ih (2 - g (b j)) ?_ _ rfl
      have h1 := hg j
      have h2 := g2 (b j)
      rw [hj] at h1
      omega
  exact fun x => this _ x rfl

lemma Layout.bwd (L : Layout ρ τ u v up a b) (Q : V → Prop)
    (h : ∀ x, (∀ j, b j = x → Q (a j)) → Q x) : ∀ x, Q x := by
  obtain ⟨g, g2, hg⟩ := L.ht
  have : ∀ k x, g x = k → Q x := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hx
      refine h x fun j hj => ih (g (a j)) ?_ _ rfl
      have h1 := hg j
      rw [hj] at h1
      omega
  exact fun x => this _ x rfl

/-- induction along a cyclic permutation that starts after the point `x₀` -/
lemma cycle_ind [Finite V] {σ : Equiv.Perm V} (hσ : σ.IsCycleOn (Set.univ : Set V)) {x₀ y₀ : V}
    (h0 : σ x₀ = y₀) (Q : V → Prop) (hQ : Q y₀) (go : ∀ x, x ≠ x₀ → Q x → Q (σ x)) :
    ∀ x, Q x := by
  have key : ∀ k : ℕ, Q ((σ ^ k) y₀) := by
    intro k
    induction k with
    | zero => simpa using hQ
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      by_cases h : (σ ^ k) y₀ = x₀
      · rw [h, h0]; exact hQ
      · exact go _ h ih
  intro x
  obtain ⟨k, hk⟩ := hσ.2 (Set.mem_univ y₀) (Set.mem_univ x)
  have : Fintype V := Fintype.ofFinite V
  classical
  have hp : ∃ n : ℕ, (σ ^ n) y₀ = x := by
    have hs : σ.SameCycle y₀ x := ⟨k, hk⟩
    obtain ⟨n, _, hn⟩ := hs.exists_pow_eq'
    exact ⟨n, hn⟩
  obtain ⟨n, hn⟩ := hp
  exact hn ▸ key n

section Conn
variable {m : ℕ} {E : ℕ × V → ℕ × V → Prop}

/-- connectivity of a winding colour -/
lemma conn_wind [Finite V] (hE : Equivalence E) (hm : m % 2 = 0) {σ : Equiv.Perm V}
    (hσ : σ.IsCycleOn (Set.univ : Set V)) {p q : V} (hpq : σ p = q)
    (h1 : ∀ r x, r < m → x ≠ p → E (r, x) (r, σ x))
    (h2 : ∀ r, r < m → r % 2 = 0 → E (r, p) (r + 1, p))
    (h3 : ∀ r, r < m → r % 2 = 1 → E (r, q) (r + 1, q)) :
    ∀ r x, r < m → E (0, q) (r, x) := by
  have row : ∀ r, r < m → ∀ x, E (r, q) (r, x) := fun r hr =>
    cycle_ind hσ hpq _ (hE.refl _) fun x hx h => hE.trans h (h1 r x hr hx)
  have col : ∀ r, r < m → E (0, q) (r, q) := by
    intro r
    induction r with
    | zero => exact fun _ => hE.refl _
    | succ r ih =>
      intro hr
      refine hE.trans (ih (by omega)) ?_
      rcases Nat.mod_two_eq_zero_or_one r with h | h
      · exact hE.trans (row r (by omega) p) (hE.trans (h2 r (by omega) h)
          (hE.symm (row (r + 1) hr p)))
      · exact h3 r (by omega) h
  exact fun r x hr => hE.trans (col r hr) (row r hr x)

/-- connectivity of the first ring colour -/
lemma conn_zero [Finite V] (L : Layout ρ τ u v up a b) (hρ : ρ.IsCycleOn (Set.univ : Set V))
    (hE : Equivalence E) (hm : m % 2 = 0) (hm4 : 4 ≤ m) (wrap : ∀ x, E (m, x) (0, x))
    (h1 : ∀ x, x ≠ u → E (1, x) (1, ρ x))
    (h20 : ∀ x, x ≠ u → ¬ up x → E (0, x) (0, ρ x))
    (h22 : ∀ x, x ≠ u → up x → E (2, x) (2, ρ x))
    (h3 : ∀ r, 2 ≤ r → r < m → E (r, u) (r, v))
    (ha1 : ∀ j r, Af ρ up (b j) → 2 ≤ r → r < m → E (r, a j) (r, b j))
    (ha2 : ∀ j r, ¬ Af ρ up (b j) → r ≠ 1 → r ≠ 2 → r < m → E (r, a j) (r, b j))
    (hv0 : ∀ x r, x ≠ u → x ≠ v → (∀ j, a j ≠ x) → r % 2 = 0 → 2 ≤ r → r < m →
      E (r, x) (r + 1, x))
    (hv1 : ∀ x r, x ≠ u → x ≠ v → (∀ j, b j ≠ x) → r % 2 = 1 → 2 ≤ r → r < m →
      E (r, x) (r + 1, x))
    (hu0 : ¬ up u → ∀ r, r < m → r % 2 = 0 → E (r, u) (r + 1, u))
    (hw0 : ¬ up u → ∀ r, r < m → r % 2 = 1 → E (r, v) (r + 1, v))
    (hu1 : up u → ∀ r, r < m → r = 0 ∨ r % 2 = 1 ∧ 2 ≤ r → E (r, u) (r + 1, u))
    (hw1 : up u → ∀ r, r < m → r % 2 = 0 → E (r, v) (r + 1, v)) :
    ∀ r x, r < m → E (0, v) (r, x) := by
  have U1 : ∀ x, x ≠ u → x ≠ v → ¬ Bf ρ up x → ∀ r, r % 2 = 0 → 2 ≤ r → r < m →
      E (r, x) (r + 1, x) := by
    refine L.fwd _ fun x ih hu hv hB r hr h2 hrm => ?_
    by_cases h : ∃ j, a j = x
    · obtain ⟨j, rfl⟩ := h
      have hA : Af ρ up (b j) := by
        by_contra hA
        exact hB ((L.arc j).2 hA)
      exact hE.trans (ha1 j r hA h2 hrm) (hE.trans (ih j rfl (L.bu j) (L.bv j) hA.not_Bf r hr h2 hrm)
        (hE.symm (ha1 j (r + 1) hA (by omega) (by omega))))
    · exact hv0 x r hu hv (fun j hj => h ⟨j, hj⟩) hr h2 hrm
  have ha2' : ∀ j r, ¬ Af ρ up (b j) → 3 ≤ r → r ≤ m → E (r, a j) (r, b j) := by
    intro j r hA h3 hr
    by_cases h : r = m
    · subst h
      exact hE.trans (wrap _) (hE.trans (ha2 j 0 hA (by omega) (by omega) (by omega))
        (hE.symm (wrap _)))
    · exact ha2 j r hA (by omega) (by omega) (by omega)
  have U2 : ∀ x, x ≠ u → x ≠ v → ¬ Af ρ up x → ∀ r, r % 2 = 1 → 2 ≤ r → r < m →
      E (r, x) (r + 1, x) := by
    refine L.bwd _ fun x ih hu hv hA r hr h2 hrm => ?_
    by_cases h : ∃ j, b j = x
    · obtain ⟨j, rfl⟩ := h
      have hB : Bf ρ up (a j) := (L.arc j).2 hA
      exact hE.trans (hE.symm (ha2' j r hA (by omega) (by omega)))
        (hE.trans (ih j rfl (L.au j) (L.av j) (fun h => h.not_Bf hB) r hr h2 hrm)
          (ha2' j (r + 1) hA (by omega) (by omega)))
    · exact hv1 x r hu hv (fun j hj => h ⟨j, hj⟩) hr h2 hrm
  have T : ∀ x, x ≠ u → x ≠ v → ¬ Bf ρ up x → ¬ Af ρ up x → ∀ r, 2 ≤ r → r ≤ m →
      E (2, x) (r, x) := by
    intro x hu hv hB hA r h2
    induction r, h2 using Nat.le_induction with
    | base => exact fun _ => hE.refl _
    | succ r h2 ih =>
      intro hr
      refine hE.trans (ih (by omega)) ?_
      rcases Nat.mod_two_eq_zero_or_one r with h | h
      · exact U1 x hu hv hB r h h2 (by omega)
      · exact U2 x hu hv hA r h h2 (by omega)
  have T0 : ∀ x, x ≠ u → x ≠ v → ¬ Bf ρ up x → ¬ Af ρ up x → E (2, x) (0, x) :=
    fun x hu hv hB hA => hE.trans (T x hu hv hB hA m (by omega) le_rfl) (wrap x)
  have A : ∀ x, (up x → E (0, v) (2, x)) ∧ (¬ up x → E (0, v) (0, x)) := by
    refine cycle_ind hρ L.hv _ ⟨fun h => absurd h L.upv, fun _ => hE.refl _⟩ ?_
    rintro x hx ⟨i1, i2⟩
    have e : ρ⁻¹ (ρ x) = x := by simp
    have hyv : ρ x ≠ v := fun h => hx (ρ.injective (h.trans L.hv.symm))
    by_cases hyu : ρ x = u
    · have := L.upu
      rw [← hyu, e] at this
      exact ⟨fun h => hE.trans (i1 (this.1 h)) (h22 x hx (this.1 h)),
        fun h => hE.trans (i2 fun h' => h (this.2 h')) (h20 x hx fun h' => h (this.2 h'))⟩
    · constructor
      · intro hy
        by_cases h : up x
        · exact hE.trans (i1 h) (h22 x hx h)
        · refine hE.trans (hE.trans (i2 h) (h20 x hx h)) (hE.symm (T0 _ hyu hyv ?_ ?_))
          · exact fun hB => h (e ▸ hB.1)
          · exact fun hA => hA.2 hy
      · intro hy
        by_cases h : up x
        · refine hE.trans (hE.trans (i1 h) (h22 x hx h)) (T0 _ hyu hyv ?_ ?_)
          · exact fun hB => hy hB.2
          · exact fun hA => hA.1 (e.symm ▸ h)
        · exact hE.trans (i2 h) (h20 x hx h)
  have B : ∀ x, E (1, v) (1, x) :=
    cycle_ind hρ L.hv _ (hE.refl _) fun x hx h => hE.trans h (h1 x hx)
  have TT : ∀ x, x ≠ u → x ≠ v → ¬ Bf ρ up x → ¬ Af ρ up x → ∀ r, r ≠ 1 → r < m →
      E (0, v) (r, x) := by
    intro x hu hv hB hA r h hr
    have e0 : E (0, v) (2, x) := by
      by_cases hx : up x
      · exact (A x).1 hx
      · exact hE.trans ((A x).2 hx) (hE.symm (T0 x hu hv hB hA))
    rcases Nat.lt_or_ge r 2 with h' | h'
    · obtain rfl : r = 0 := by omega
      exact hE.trans e0 (T0 x hu hv hB hA)
    · exact hE.trans e0 (T x hu hv hB hA r h' hr.le)
  have NB : ∀ x, x ≠ u → x ≠ v → ¬ Af ρ up x → ∀ r, r ≠ 1 → r < m → E (0, v) (r, x) := by
    refine L.fwd _ fun x ih hu hv hA r h hr => ?_
    by_cases hB : Bf ρ up x
    · by_cases h2 : r = 2
      · subst h2; exact (A x).1 hB.2
      · obtain ⟨j, rfl⟩ := L.covB x hu hv hB
        have hA' := (L.arc j).1 hB
        exact hE.trans (ih j rfl (L.bu j) (L.bv j) hA' r h hr) (hE.symm (ha2 j r hA' h h2 hr))
    · exact TT x hu hv hB hA r h hr
  have NA : ∀ x, x ≠ u → x ≠ v → ¬ Bf ρ up x → ∀ r, r ≠ 1 → r < m → E (0, v) (r, x) := by
    refine L.bwd _ fun x ih hu hv hB r h hr => ?_
    by_cases hA : Af ρ up x
    · by_cases h2 : r = 0
      · subst h2; exact (A x).2 hA.2
      · obtain ⟨j, rfl⟩ := L.covA x hu hv hA
        have hB' : ¬ Bf ρ up (a j) := fun h => (L.arc j).1 h hA
        exact hE.trans (ih j rfl (L.au j) (L.av j) hB' r h hr) (ha1 j r hA (by omega) hr)
    · exact TT x hu hv hB hA r h hr
  have N : ∀ x, x ≠ u → x ≠ v → ∀ r, r ≠ 1 → r < m → E (0, v) (r, x) := by
    intro x hu hv
    by_cases hB : Bf ρ up x
    · exact NB x hu hv fun h => h.not_Bf hB
    · exact NA x hu hv hB
  have main : E (0, v) (1, v) ∧ ∀ r, r ≠ 1 → r < m → E (0, v) (r, u) ∧ E (0, v) (r, v) := by
    by_cases hu : up u
    · have z : ∀ r, 2 ≤ r → r < m → E (0, v) (r, u) ∧ E (0, v) (r, v) := by
        intro r h2
        induction r, h2 using Nat.le_induction with
        | base => exact fun h => ⟨(A u).1 hu, hE.trans ((A u).1 hu) (h3 2 le_rfl h)⟩
        | succ r h2 ih =>
          intro hr
          obtain ⟨i1, i2⟩ := ih (by omega)
          rcases Nat.mod_two_eq_zero_or_one r with h | h
          · have := hE.trans i2 (hw1 hu r (by omega) h)
            exact ⟨hE.trans this (hE.symm (h3 _ (by omega) hr)), this⟩
          · have := hE.trans i1 (hu1 hu r (by omega) (Or.inr ⟨h, h2⟩))
            exact ⟨this, hE.trans this (h3 _ (by omega) hr)⟩
      refine ⟨hw1 hu 0 (by omega) rfl, fun r h1 hr => ?_⟩
      rcases Nat.lt_or_ge r 2 with h' | h'
      · obtain rfl : r = 0 := by omega
        refine ⟨?_, hE.refl _⟩
        have := hu1 hu (m - 1) (by omega) (Or.inr ⟨by omega, by omega⟩)
        rw [Nat.sub_add_cancel (by omega)] at this
        exact hE.trans (z (m - 1) (by omega) (by omega)).1 (hE.trans this (wrap u))
      · exact z r h' hr
    · have o : E (0, v) (1, v) := hE.trans ((A u).2 hu)
        (hE.trans (hu0 hu 0 (by omega) rfl) (hE.symm (B u)))
      have z : ∀ r, 2 ≤ r → r < m → E (0, v) (r, u) ∧ E (0, v) (r, v) := by
        intro r h2
        induction r, h2 using Nat.le_induction with
        | base =>
          intro h
          have := hE.trans o (hw0 hu 1 (by omega) rfl)
          exact ⟨hE.trans this (hE.symm (h3 2 le_rfl h)), this⟩
        | succ r h2 ih =>
          intro hr
          obtain ⟨i1, i2⟩ := ih (by omega)
          rcases Nat.mod_two_eq_zero_or_one r with h | h
          · have := hE.trans i1 (hu0 hu r (by omega) h)
            exact ⟨this, hE.trans this (h3 _ (by omega) hr)⟩
          · have := hE.trans i2 (hw0 hu r (by omega) h)
            exact ⟨hE.trans this (hE.symm (h3 _ (by omega) hr)), this⟩
      refine ⟨o, fun r h1 hr => ?_⟩
      rcases Nat.lt_or_ge r 2 with h' | h'
      · obtain rfl : r = 0 := by omega
        exact ⟨(A u).2 hu, hE.refl _⟩
      · exact z r h' hr
  intro r x hr
  by_cases h : r = 1
  · subst h
    exact hE.trans main.1 (B x)
  · by_cases hu : x = u
    · subst hu; exact (main.2 r h hr).1
    · by_cases hv : x = v
      · subst hv; exact (main.2 r h hr).2
      · exact N x hu hv r h hr

/-- connectivity of the second ring colour -/
lemma conn_one [Finite V] (L : Layout ρ τ u v up a b) (hρ : ρ.IsCycleOn (Set.univ : Set V))
    (hE : Equivalence E) (hm : m % 2 = 0) (hm4 : 4 ≤ m)
    (h1 : ∀ r x, x ≠ u → 3 ≤ r → r < m → E (r, x) (r, ρ x))
    (h20 : ∀ x, x ≠ u → up x → E (0, x) (0, ρ x))
    (h22 : ∀ x, x ≠ u → ¬ up x → E (2, x) (2, ρ x))
    (h3 : ∀ r, r < 2 → E (r, u) (r, v))
    (ha1 : ∀ j r, Af ρ up (b j) → r < 2 → E (r, a j) (r, b j))
    (ha2 : ∀ j r, ¬ Af ρ up (b j) → r = 1 ∨ r = 2 → E (r, a j) (r, b j))
    (hv0 : ∀ x, x ≠ u → x ≠ v → (∀ j, a j ≠ x) → E (0, x) (1, x))
    (hv1 : ∀ x, x ≠ u → x ≠ v → (∀ j, b j ≠ x) → E (1, x) (2, x))
    (hu0 : ¬ up u → ∀ r, r < m → r % 2 = 1 → E (r, u) (r + 1, u))
    (hw0 : ¬ up u → ∀ r, r < m → r % 2 = 0 → E (r, v) (r + 1, v))
    (hu1 : up u → ∀ r, r < m → r = 1 ∨ r % 2 = 0 ∧ 2 ≤ r → E (r, u) (r + 1, u))
    (hw1 : up u → ∀ r, r < m → r % 2 = 1 → E (r, v) (r + 1, v)) :
    ∀ r x, r < m → E (2, v) (r, x) := by
  have U1 : ∀ x, x ≠ u → x ≠ v → ¬ Bf ρ up x → E (0, x) (1, x) := by
    refine L.fwd _ fun x ih hu hv hB => ?_
    by_cases h : ∃ j, a j = x
    · obtain ⟨j, rfl⟩ := h
      have hA : Af ρ up (b j) := by
        by_contra hA
        exact hB ((L.arc j).2 hA)
      exact hE.trans (ha1 j 0 hA (by omega)) (hE.trans (ih j rfl (L.bu j) (L.bv j) hA.not_Bf)
        (hE.symm (ha1 j 1 hA (by omega))))
    · exact hv0 x hu hv fun j hj => h ⟨j, hj⟩
  have U2 : ∀ x, x ≠ u → x ≠ v → ¬ Af ρ up x → E (1, x) (2, x) := by
    refine L.bwd _ fun x ih hu hv hA => ?_
    by_cases h : ∃ j, b j = x
    · obtain ⟨j, rfl⟩ := h
      have hB : Bf ρ up (a j) := (L.arc j).2 hA
      exact hE.trans (hE.symm (ha2 j 1 hA (Or.inl rfl)))
        (hE.trans (ih j rfl (L.au j) (L.av j) fun h => h.not_Bf hB) (ha2 j 2 hA (Or.inr rfl)))
    · exact hv1 x hu hv fun j hj => h ⟨j, hj⟩
  have T0 : ∀ x, x ≠ u → x ≠ v → ¬ Bf ρ up x → ¬ Af ρ up x → E (2, x) (0, x) :=
    fun x hu hv hB hA => hE.symm (hE.trans (U1 x hu hv hB) (U2 x hu hv hA))
  have A : ∀ x, (up x → E (2, v) (0, x)) ∧ (¬ up x → E (2, v) (2, x)) := by
    refine cycle_ind hρ L.hv _ ⟨fun h => absurd h L.upv, fun _ => hE.refl _⟩ ?_
    rintro x hx ⟨i1, i2⟩
    have e : ρ⁻¹ (ρ x) = x := by simp
    have hyv : ρ x ≠ v := fun h => hx (ρ.injective (h.trans L.hv.symm))
    by_cases hyu : ρ x = u
    · have := L.upu
      rw [← hyu, e] at this
      exact ⟨fun h => hE.trans (i1 (this.1 h)) (h20 x hx (this.1 h)),
        fun h => hE.trans (i2 fun h' => h (this.2 h')) (h22 x hx fun h' => h (this.2 h'))⟩
    · constructor
      · intro hy
        by_cases h : up x
        · exact hE.trans (i1 h) (h20 x hx h)
        · refine hE.trans (hE.trans (i2 h) (h22 x hx h)) (T0 _ hyu hyv ?_ ?_)
          · exact fun hB => h (e ▸ hB.1)
          · exact fun hA => hA.2 hy
      · intro hy
        by_cases h : up x
        · refine hE.trans (hE.trans (i1 h) (h20 x hx h)) (hE.symm (T0 _ hyu hyv ?_ ?_))
          · exact fun hB => hy hB.2
          · exact fun hA => hA.1 (e.symm ▸ h)
        · exact hE.trans (i2 h) (h22 x hx h)
  have R : ∀ r, 3 ≤ r → r < m → ∀ x, E (r, v) (r, x) := fun r h3 hr =>
    cycle_ind hρ L.hv _ (hE.refl _) fun x hx h => hE.trans h (h1 r x hx h3 hr)
  have TT : ∀ x, x ≠ u → x ≠ v → ¬ Bf ρ up x → ¬ Af ρ up x → ∀ r, r < 3 →
      E (2, v) (r, x) := by
    intro x hu hv hB hA r hr
    have e0 : E (2, v) (2, x) := by
      by_cases hx : up x
      · exact hE.trans ((A x).1 hx) (hE.symm (T0 x hu hv hB hA))
      · exact (A x).2 hx
    obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    · exact hE.trans e0 (T0 x hu hv hB hA)
    · exact hE.trans e0 (hE.symm (U2 x hu hv hA))
    · exact e0
  have NB : ∀ x, x ≠ u → x ≠ v → ¬ Af ρ up x → ∀ r, r < 3 → E (2, v) (r, x) := by
    refine L.fwd _ fun x ih hu hv hA r hr => ?_
    by_cases hB : Bf ρ up x
    · by_cases h2 : r = 0
      · subst h2; exact (A x).1 hB.2
      · obtain ⟨j, rfl⟩ := L.covB x hu hv hB
        have hA' := (L.arc j).1 hB
        exact hE.trans (ih j rfl (L.bu j) (L.bv j) hA' r hr) (hE.symm (ha2 j r hA' (by omega)))
    · exact TT x hu hv hB hA r hr
  have NA : ∀ x, x ≠ u → x ≠ v → ¬ Bf ρ up x → ∀ r, r < 3 → E (2, v) (r, x) := by
    refine L.bwd _ fun x ih hu hv hB r hr => ?_
    by_cases hA : Af ρ up x
    · by_cases h2 : r = 2
      · subst h2; exact (A x).2 hA.2
      · obtain ⟨j, rfl⟩ := L.covA x hu hv hA
        have hB' : ¬ Bf ρ up (a j) := fun h => (L.arc j).1 h hA
        exact hE.trans (ih j rfl (L.au j) (L.av j) hB' r hr) (ha1 j r hA (by omega))
    · exact TT x hu hv hB hA r hr
  have N : ∀ x, x ≠ u → x ≠ v → ∀ r, r < 3 → E (2, v) (r, x) := by
    intro x hu hv
    by_cases hB : Bf ρ up x
    · exact NB x hu hv fun h => h.not_Bf hB
    · exact NA x hu hv hB
  have main : (∀ r, r < 3 → E (2, v) (r, u) ∧ E (2, v) (r, v)) ∧
      ∀ r, 3 ≤ r → r < m → E (2, v) (r, v) := by
    by_cases hu : up u
    · have o1 : E (2, v) (1, v) := hE.symm (hw1 hu 1 (by omega) rfl)
      have o2 : E (2, v) (1, u) := hE.trans o1 (hE.symm (h3 1 (by omega)))
      have o3 : E (2, v) (2, u) := hE.trans o2 (hu1 hu 1 (by omega) (Or.inl rfl))
      have z : ∀ r, 3 ≤ r → r < m → E (2, v) (r, v) := by
        intro r h2
        induction r, h2 using Nat.le_induction with
        | base =>
          intro h
          exact hE.trans (hE.trans o3 (hu1 hu 2 (by omega) (Or.inr ⟨rfl, le_rfl⟩)))
            (hE.symm (R 3 le_rfl h u))
        | succ r h2 ih =>
          intro hr
          have i := ih (by omega)
          rcases Nat.mod_two_eq_zero_or_one r with h | h
          · exact hE.trans (hE.trans (hE.trans i (R r h2 (by omega) u))
              (hu1 hu r (by omega) (Or.inr ⟨h, by omega⟩))) (hE.symm (R (r + 1) (by omega) hr u))
          · exact hE.trans i (hw1 hu r (by omega) h)
      refine ⟨fun r hr => ?_, z⟩
      obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      · exact ⟨(A u).1 hu, hE.trans ((A u).1 hu) (h3 0 (by omega))⟩
      · exact ⟨o2, o1⟩
      · exact ⟨o3, hE.refl _⟩
    · have o1 : E (2, v) (2, u) := (A u).2 hu
      have o2 : E (2, v) (1, u) := hE.trans o1 (hE.symm (hu0 hu 1 (by omega) rfl))
      have o3 : E (2, v) (1, v) := hE.trans o2 (h3 1 (by omega))
      have o4 : E (2, v) (0, v) := hE.trans o3 (hE.symm (hw0 hu 0 (by omega) rfl))
      have z : ∀ r, 3 ≤ r → r < m → E (2, v) (r, v) := by
        intro r h2
        induction r, h2 using Nat.le_induction with
        | base => exact fun h => hw0 hu 2 (by omega) rfl
        | succ r h2 ih =>
          intro hr
          have i := ih (by omega)
          rcases Nat.mod_two_eq_zero_or_one r with h | h
          · exact hE.trans i (hw0 hu r (by omega) h)
          · exact hE.trans (hE.trans (hE.trans i (R r h2 (by omega) u))
              (hu0 hu r (by omega) h)) (hE.symm (R (r + 1) (by omega) hr u))
      refine ⟨fun r hr => ?_, z⟩
      obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      · exact ⟨hE.trans o4 (hE.symm (h3 0 (by omega))), o4⟩
      · exact ⟨o2, o3⟩
      · exact ⟨o1, hE.refl _⟩
  intro r x hr
  rcases Nat.lt_or_ge r 3 with h | h
  · by_cases hu : x = u
    · subst hu; exact (main.1 r h).1
    · by_cases hv : x = v
      · subst hv; exact (main.1 r h).2
      · exact N x hu hv r h
  · exact hE.trans (main.2 r h hr) (R r h hr x)

end Conn
end Layout

/-! ### From local colours to a decomposition -/

section Local
variable {W D C : Type} [Fintype W] [Fintype D] [Fintype C] [DecidableEq D] [DecidableEq C]

/-- the graph of the edges with colour `c` -/
def part (nb : W → D → W) (cd : W → D → C) (op : D → D) (h1 : ∀ p d, nb (nb p d) (op d) = p)
    (h2 : ∀ p d, cd (nb p d) (op d) = cd p d) (h3 : ∀ p d, nb p d ≠ p) (c : C) :
    SimpleGraph W where
  Adj p q := ∃ d, nb p d = q ∧ cd p d = c
  symm := ⟨by
    rintro p q ⟨d, rfl, h⟩
    exact ⟨op d, h1 p d, (h2 p d).trans h⟩⟩
  loopless := ⟨by
    rintro p ⟨d, h, _⟩
    exact h3 p d h⟩

theorem local_decomp (G : SimpleGraph W) (nb : W → D → W) (cd : W → D → C) (op : D → D)
    (h1 : ∀ p d, nb (nb p d) (op d) = p) (h2 : ∀ p d, cd (nb p d) (op d) = cd p d)
    (h3 : ∀ p d, nb p d ≠ p) (inj : ∀ p, Function.Injective (nb p))
    (adj : ∀ p q, G.Adj p q ↔ ∃ d, nb p d = q) (card : Fintype.card D = 2 * Fintype.card C)
    (two : ∀ p c, ∃ d d', d ≠ d' ∧ cd p d = c ∧ cd p d' = c)
    (conn : ∀ c, ∀ E : W → W → Prop, Equivalence E → (∀ p d, cd p d = c → E p (nb p d)) →
      ∃ p, ∀ q, E p q) {k : ℕ} (hk : Fintype.card C = k) : PermDecomp G k := by
  let e : Fin k ≃ C := (Fintype.equivFinOfCardEq hk).symm
  have fib : ∀ p c, (Finset.univ.filter fun d => cd p d = c).card = 2 := by
    intro p c
    have ge : ∀ c, 2 ≤ (Finset.univ.filter fun d => cd p d = c).card := by
      intro c
      obtain ⟨d, d', hne, hd, hd'⟩ := two p c
      rw [← Finset.card_pair hne]
      refine Finset.card_le_card fun z hz => ?_
      rcases Finset.mem_insert.1 hz with rfl | hz
      · simpa using hd
      · obtain rfl := Finset.mem_singleton.1 hz
        simpa using hd'
    have sum : Fintype.card D = ∑ c, (Finset.univ.filter fun d => cd p d = c).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
    by_contra hc
    have : ∑ _c : C, 2 < ∑ c, (Finset.univ.filter fun d => cd p d = c).card :=
      Finset.sum_lt_sum (fun c _ => ge c) ⟨c, Finset.mem_univ c, lt_of_le_of_ne (ge c) (Ne.symm hc)⟩
    rw [← sum, card, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at this
    exact lt_irrefl _ this
  refine factorDecomp (fun i => part nb cd op h1 h2 h3 (e i)) ?_ ?_ ?_ ?_
  · intro i
    obtain ⟨p, hp⟩ := conn (e i) (fun p q => (part nb cd op h1 h2 h3 (e i)).Reachable p q)
      ⟨fun _ => Reachable.refl _, fun h => h.symm, fun h h' => h.trans h'⟩
      (fun p d hd => SimpleGraph.Adj.reachable ⟨d, rfl, hd⟩)
    have : Nonempty W := ⟨p⟩
    exact ⟨fun x y => (hp x).symm.trans (hp y)⟩
  · intro i p
    obtain ⟨d, d', hne, hd⟩ := Finset.card_eq_two.1 (fib p (e i))
    refine ⟨nb p d, nb p d', fun h => hne (inj p h), fun q => ?_⟩
    have mem : ∀ z, cd p z = e i ↔ z = d ∨ z = d' := by
      intro z
      have := Finset.ext_iff.1 hd z
      simpa using this
    constructor
    · rintro ⟨z, rfl, hz⟩
      exact ((mem z).1 hz).imp (congrArg _) (congrArg _)
    · rintro (rfl | rfl)
      · exact ⟨d, rfl, (mem d).2 (Or.inl rfl)⟩
      · exact ⟨d', rfl, (mem d').2 (Or.inr rfl)⟩
  · intro p q
    rw [adj]
    constructor
    · rintro ⟨d, hd⟩
      exact ⟨e.symm (cd p d), d, hd, (e.apply_symm_apply _).symm⟩
    · rintro ⟨i, d, hd, _⟩
      exact ⟨d, hd⟩
  · rintro i j hij p q ⟨d, hd, hc⟩ ⟨d', hd', hc'⟩
    obtain rfl := inj p (hd.trans hd'.symm)
    exact hij (e.injective (hc.symm.trans hc'))

end Local

/-! ### The colouring of a layout -/

section Colour
variable {V : Type} {s : ℕ}

/-- colours: `none`, `some none` are the two ring colours, `some (some j)` winds.
Edge types: `none` is vertical, `some none` is the ring, `some (some j)` is the `j`-th cycle. -/
abbrev Co (s : ℕ) : Type := Option (Option (Fin s))

open Classical in
/-- one of the two ring colours -/
noncomputable def fc (s : ℕ) (p : Prop) : Co s := if p then none else some none

variable (ρ : Equiv.Perm V) (u v : V) (up : V → Prop) (a b : Fin s → V)

open Classical in
/-- colour of the ring edge `x — ρ x` in row `r` -/
noncomputable def cR (r : ℕ) (x : V) : Co s :=
  if x = u then fc s (2 ≤ r) else fc s (r = 1 ∨ r = 0 ∧ ¬ up x ∨ r = 2 ∧ up x)

open Classical in
/-- colour of the edge `x — τ j x` in row `r` -/
noncomputable def cT (j : Fin s) (r : ℕ) (x : V) : Co s :=
  if x = a j then (if Af ρ up (b j) then fc s (2 ≤ r) else fc s (r ≠ 1 ∧ r ≠ 2)) else some (some j)

open Classical in
/-- colour of the vertical edge from row `r` to row `r + 1` at `x` -/
noncomputable def cV (r : ℕ) (x : V) : Co s :=
  if x = u then fc s (up u ∧ (r = 0 ∨ r % 2 = 1 ∧ 2 ≤ r) ∨ ¬ up u ∧ r % 2 = 0)
  else if x = v then fc s (up u ∧ r % 2 = 0 ∨ ¬ up u ∧ r % 2 = 1)
  else if r % 2 = 0 then
    (if h : ∃ j, a j = x then some (some h.choose) else fc s (2 ≤ r))
  else (if h : ∃ j, b j = x then some (some h.choose) else fc s (2 ≤ r))

variable {ρ u v up a b} {τ : Fin s → Equiv.Perm V}

lemma fc_true {p : Prop} (h : p) : fc s p = none := by simp [fc, h]
lemma fc_false {p : Prop} (h : ¬ p) : fc s p = some none := by simp [fc, h]

lemma cV_a (L : Layout ρ τ u v up a b) (j : Fin s) {r : ℕ} (hr : r % 2 = 0) :
    cV u v up a b r (a j) = some (some j) := by
  have h : ∃ i, a i = a j := ⟨j, rfl⟩
  have := L.ai h.choose_spec
  simp [cV, L.au j, L.av j, hr, this]

lemma cV_b (L : Layout ρ τ u v up a b) (j : Fin s) {r : ℕ} (hr : r % 2 = 1) :
    cV u v up a b r (b j) = some (some j) := by
  have h : ∃ i, b i = b j := ⟨j, rfl⟩
  have := L.bi h.choose_spec
  simp [cV, L.bu j, L.bv j, hr, this]

lemma cV_even {x : V} {r : ℕ} (hu : x ≠ u) (hv : x ≠ v) (h : ∀ j, a j ≠ x) (hr : r % 2 = 0) :
    cV u v up a b r x = fc s (2 ≤ r) := by
  simp [cV, hu, hv, hr, h]

lemma cV_odd {x : V} {r : ℕ} (hu : x ≠ u) (hv : x ≠ v) (h : ∀ j, b j ≠ x) (hr : r % 2 = 1) :
    cV u v up a b r x = fc s (2 ≤ r) := by
  simp [cV, hu, hv, hr, h]

variable (ρ τ u v up a b) in
/-- the colours of the edges at a vertex, `r` is its row and `q` the previous row -/
noncomputable def loc (r q : ℕ) (x : V) : Bool × Co s → Co s
  | (true, none) => cV u v up a b r x
  | (false, none) => cV u v up a b q x
  | (true, some none) => cR u up r x
  | (false, some none) => cR u up r (ρ⁻¹ x)
  | (true, some (some j)) => cT ρ up a b j r x
  | (false, some (some j)) => cT ρ up a b j r ((τ j)⁻¹ x)

lemma pick {K : Bool × Co s → Co s} {d₁ d₂ d₃ d₄ : Bool × Co s} {p₁ p₂ p₃ p₄ : Prop}
    (h₁ : K d₁ = fc s p₁) (h₂ : K d₂ = fc s p₂) (h₃ : K d₃ = fc s p₃) (h₄ : K d₄ = fc s p₄)
    (n₁₂ : d₁ ≠ d₂) (n₁₃ : d₁ ≠ d₃) (n₁₄ : d₁ ≠ d₄) (n₂₃ : d₂ ≠ d₃) (n₂₄ : d₂ ≠ d₄) (n₃₄ : d₃ ≠ d₄)
    (h : p₁ ∧ p₂ ∧ ¬ p₃ ∧ ¬ p₄ ∨ p₁ ∧ ¬ p₂ ∧ p₃ ∧ ¬ p₄ ∨ p₁ ∧ ¬ p₂ ∧ ¬ p₃ ∧ p₄ ∨
      ¬ p₁ ∧ p₂ ∧ p₃ ∧ ¬ p₄ ∨ ¬ p₁ ∧ p₂ ∧ ¬ p₃ ∧ p₄ ∨ ¬ p₁ ∧ ¬ p₂ ∧ p₃ ∧ p₄) :
    (∃ d d', d ≠ d' ∧ K d = none ∧ K d' = none) ∧
      ∃ d d', d ≠ d' ∧ K d = some none ∧ K d' = some none := by
  rcases h with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ |
    ⟨a, b, c, d⟩
  · exact ⟨⟨_, _, n₁₂, h₁.trans (fc_true a), h₂.trans (fc_true b)⟩,
      _, _, n₃₄, h₃.trans (fc_false c), h₄.trans (fc_false d)⟩
  · exact ⟨⟨_, _, n₁₃, h₁.trans (fc_true a), h₃.trans (fc_true c)⟩,
      _, _, n₂₄, h₂.trans (fc_false b), h₄.trans (fc_false d)⟩
  · exact ⟨⟨_, _, n₁₄, h₁.trans (fc_true a), h₄.trans (fc_true d)⟩,
      _, _, n₂₃, h₂.trans (fc_false b), h₃.trans (fc_false c)⟩
  · exact ⟨⟨_, _, n₂₃, h₂.trans (fc_true b), h₃.trans (fc_true c)⟩,
      _, _, n₁₄, h₁.trans (fc_false a), h₄.trans (fc_false d)⟩
  · exact ⟨⟨_, _, n₂₄, h₂.trans (fc_true b), h₄.trans (fc_true d)⟩,
      _, _, n₁₃, h₁.trans (fc_false a), h₃.trans (fc_false c)⟩
  · exact ⟨⟨_, _, n₃₄, h₃.trans (fc_true c), h₄.trans (fc_true d)⟩,
      _, _, n₁₂, h₁.trans (fc_false a), h₂.trans (fc_false b)⟩

lemma loc_wind (L : Layout ρ τ u v up a b) (hfix : ∀ j x, τ j x ≠ x) {r q : ℕ}
    (par : r % 2 = 0 ∧ q % 2 = 1 ∨ r % 2 = 1 ∧ q % 2 = 0) (x : V) (j : Fin s) :
    ∃ d d', d ≠ d' ∧ loc ρ u v up a b τ r q x d = some (some j) ∧
      loc ρ u v up a b τ r q x d' = some (some j) := by
  by_cases ha : x = a j
  · subst ha
    have h : cT ρ up a b j r ((τ j)⁻¹ (a j)) = some (some j) := by
      have : (τ j)⁻¹ (a j) ≠ a j := fun h => hfix j (a j) ((Equiv.Perm.inv_eq_iff_eq.1 h).symm)
      simp only [cT, this, ite_false]
    rcases par with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(false, some (some j)), (true, none), by simp, h, cV_a L j h1⟩
    · exact ⟨(false, some (some j)), (false, none), by simp, h, cV_a L j h2⟩
  · have h : cT ρ up a b j r x = some (some j) := by simp only [cT, ha, ite_false]
    by_cases hb : x = b j
    · subst hb
      rcases par with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨(true, some (some j)), (false, none), by simp, h, cV_b L j h2⟩
      · exact ⟨(true, some (some j)), (true, none), by simp, h, cV_b L j h1⟩
    · refine ⟨(true, some (some j)), (false, some (some j)), by simp, h, ?_⟩
      have : (τ j)⁻¹ x ≠ a j := fun h => hb (by rw [← L.step, ← h]; simp)
      change cT ρ up a b j r ((τ j)⁻¹ x) = _
      simp only [cT, this, ite_false]

/-- both ring colours occur twice -/
def Both (K : Bool × Co s → Co s) : Prop :=
  (∃ d d', d ≠ d' ∧ K d = none ∧ K d' = none) ∧
    ∃ d d', d ≠ d' ∧ K d = some none ∧ K d' = some none

lemma loc_u (L : Layout ρ τ u v up a b) {r q : ℕ}
    (rows : r = 0 ∧ q % 2 = 1 ∧ 3 ≤ q ∨ r = 1 ∧ q = 0 ∨ r = 2 ∧ q = 1 ∨
      3 ≤ r ∧ 2 ≤ q ∧ (r % 2 = 0 ∧ q % 2 = 1 ∨ r % 2 = 1 ∧ q % 2 = 0)) :
    Both (loc ρ u v up a b τ r q u) := by
  have hi : ρ⁻¹ u ≠ u := by
    intro h
    exact L.uv ((Equiv.Perm.inv_eq_iff_eq.1 h).trans L.hv)
  refine pick (d₁ := (true, none)) (d₂ := (false, none)) (d₃ := (true, some none))
    (d₄ := (false, some none)) (by simp only [loc, cV, ite_true]; rfl)
    (by simp only [loc, cV, ite_true]; rfl) (by simp only [loc, cR, ite_true]; rfl)
    (by simp only [loc, cR, hi, ite_false]; rfl)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) ?_
  rw [← L.upu]
  rcases rows with ⟨rfl, h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
  · have : 2 ≤ q := by omega
    by_cases h : up u <;> simp [h, h1, this]
  · by_cases h : up u <;> simp [h]
  · by_cases h : up u <;> simp [h]
  · have e1 : 2 ≤ r := by omega
    have e2 : r ≠ 0 := by omega
    have e3 : r ≠ 1 := by omega
    have e4 : r ≠ 2 := by omega
    by_cases h : up u <;> simp [h, h2, h3, h4, e1, e2, e3, e4]
  · have e1 : 2 ≤ r := by omega
    have e2 : r ≠ 0 := by omega
    have e3 : r ≠ 1 := by omega
    have e4 : r ≠ 2 := by omega
    have e5 : q ≠ 0 := by omega
    by_cases h : up u <;> simp [h, h2, h3, h4, e1, e2, e3, e4, e5]

lemma loc_v (L : Layout ρ τ u v up a b) {r q : ℕ}
    (rows : r = 0 ∧ q % 2 = 1 ∧ 3 ≤ q ∨ r = 1 ∧ q = 0 ∨ r = 2 ∧ q = 1 ∨
      3 ≤ r ∧ 2 ≤ q ∧ (r % 2 = 0 ∧ q % 2 = 1 ∨ r % 2 = 1 ∧ q % 2 = 0)) :
    Both (loc ρ u v up a b τ r q v) := by
  have hu : v ≠ u := L.uv.symm
  have hi : ρ⁻¹ v = u := by rw [← L.hv]; simp
  refine pick (d₁ := (true, none)) (d₂ := (false, none)) (d₃ := (true, some none))
    (d₄ := (false, some none)) (by simp only [loc, cV, hu, ite_true, ite_false]; rfl)
    (by simp only [loc, cV, hu, ite_true, ite_false]; rfl)
    (by simp only [loc, cR, hu, ite_false]; rfl)
    (by simp only [loc, cR, hi, ite_true]; rfl)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) ?_
  have hv := L.upv
  rcases rows with ⟨rfl, h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
  · by_cases h : up u <;> simp [h, hv, h1]
  · by_cases h : up u <;> simp [h, hv]
  · by_cases h : up u <;> simp [h, hv]
  · have e1 : 2 ≤ r := by omega
    have e2 : r ≠ 0 := by omega
    have e3 : r ≠ 1 := by omega
    by_cases h : up u <;> simp [h, hv, h3, h4, e1, e2, e3]
  · have e1 : 2 ≤ r := by omega
    have e2 : r ≠ 0 := by omega
    have e3 : r ≠ 1 := by omega
    by_cases h : up u <;> simp [h, hv, h3, h4, e1, e2, e3]

lemma loc_np (L : Layout ρ τ u v up a b) {r q : ℕ}
    (par : r % 2 = 0 ∧ q % 2 = 1 ∨ r % 2 = 1 ∧ q % 2 = 0) (h2 : r % 2 = 1 → (2 ≤ q ↔ 2 ≤ r))
    {x : V} (hu : x ≠ u) (hv : x ≠ v) :
    ∃ d, (d = (true, none) ∧ r % 2 = 0 ∨ d = (false, none) ∧ r % 2 = 1 ∨
      ∃ j, d = (true, some (some j))) ∧ loc ρ u v up a b τ r q x d =
      fc s (Bf ρ up x ∧ r ≠ 1 ∧ r ≠ 2 ∨ ¬ Bf ρ up x ∧ 2 ≤ r) := by
  by_cases h : ∃ j, a j = x
  · obtain ⟨j, rfl⟩ := h
    refine ⟨(true, some (some j)), Or.inr (Or.inr ⟨j, rfl⟩), ?_⟩
    have := L.arc j
    by_cases hA : Af ρ up (b j)
    · have hB : ¬ Bf ρ up (a j) := fun h => this.1 h hA
      simp [loc, cT, hA, hB]
    · have hB := this.2 hA
      simp [loc, cT, hA, hB]
  · have hj : ∀ j, a j ≠ x := fun j hj => h ⟨j, hj⟩
    have hB : ¬ Bf ρ up x := fun hB => h (L.covB x hu hv hB)
    rcases par with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · refine ⟨(true, none), Or.inl ⟨rfl, h1⟩, ?_⟩
      simp [loc, cV_even hu hv hj h1, hB]
    · refine ⟨(false, none), Or.inr (Or.inl ⟨rfl, h1⟩), ?_⟩
      simp [loc, cV_even hu hv hj h3, hB, h2 h1]

lemma loc_nm (L : Layout ρ τ u v up a b) {r q : ℕ}
    (par : r % 2 = 0 ∧ q % 2 = 1 ∨ r % 2 = 1 ∧ q % 2 = 0)
    (h2 : r % 2 = 0 → (2 ≤ q ↔ r ≠ 1 ∧ r ≠ 2)) (h2' : r % 2 = 1 → (2 ≤ r ↔ r ≠ 1 ∧ r ≠ 2))
    {x : V} (hu : x ≠ u) (hv : x ≠ v) :
    ∃ d, (d = (true, none) ∧ r % 2 = 1 ∨ d = (false, none) ∧ r % 2 = 0 ∨
      ∃ j, d = (false, some (some j))) ∧ loc ρ u v up a b τ r q x d =
      fc s (Af ρ up x ∧ 2 ≤ r ∨ ¬ Af ρ up x ∧ r ≠ 1 ∧ r ≠ 2) := by
  by_cases h : ∃ j, b j = x
  · obtain ⟨j, rfl⟩ := h
    refine ⟨(false, some (some j)), Or.inr (Or.inr ⟨j, rfl⟩), ?_⟩
    have e : (τ j)⁻¹ (b j) = a j := by rw [← L.step]; simp
    change cT ρ up a b j r ((τ j)⁻¹ (b j)) = _
    rw [e]
    by_cases hA : Af ρ up (b j) <;> simp [cT, hA]
  · have hj : ∀ j, b j ≠ x := fun j hj => h ⟨j, hj⟩
    have hA : ¬ Af ρ up x := fun hA => h (L.covA x hu hv hA)
    rcases par with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · refine ⟨(false, none), Or.inr (Or.inl ⟨rfl, h1⟩), ?_⟩
      simp [loc, cV_odd hu hv hj h3, hA, h2 h1]
    · refine ⟨(true, none), Or.inl ⟨rfl, h1⟩, ?_⟩
      simp [loc, cV_odd hu hv hj h1, hA, h2' h1]

lemma loc_x (L : Layout ρ τ u v up a b) {r q : ℕ}
    (rows : r = 0 ∧ q % 2 = 1 ∧ 3 ≤ q ∨ r = 1 ∧ q = 0 ∨ r = 2 ∧ q = 1 ∨
      3 ≤ r ∧ 2 ≤ q ∧ (r % 2 = 0 ∧ q % 2 = 1 ∨ r % 2 = 1 ∧ q % 2 = 0))
    {x : V} (hu : x ≠ u) (hv : x ≠ v) : Both (loc ρ u v up a b τ r q x) := by
  have hi : ρ⁻¹ x ≠ u := fun h => hv (by rw [← L.hv, ← h]; simp)
  have par : r % 2 = 0 ∧ q % 2 = 1 ∨ r % 2 = 1 ∧ q % 2 = 0 := by omega
  obtain ⟨d₁, k1, e1⟩ := loc_np L par (by omega) hu hv
  obtain ⟨d₂, k2, e2⟩ := loc_nm L par (by omega) (by omega) hu hv
  refine pick (d₃ := (true, some none)) (d₄ := (false, some none)) e1 e2
    (by simp only [loc, cR, hu, ite_false]; rfl)
    (by simp only [loc, cR, hi, ite_false]; rfl) ?_ ?_ ?_ ?_ ?_ (by simp) ?_
  · rintro rfl
    rcases k1 with ⟨h, h1⟩ | ⟨h, h1⟩ | ⟨j, h⟩ <;> rcases k2 with ⟨h', h2⟩ | ⟨h', h2⟩ | ⟨j', h'⟩
    all_goals first | omega | (rw [h] at h'; simp at h')
  · rcases k1 with ⟨h, h1⟩ | ⟨h, h1⟩ | ⟨j, h⟩ <;> simp [h]
  · rcases k1 with ⟨h, h1⟩ | ⟨h, h1⟩ | ⟨j, h⟩ <;> simp [h]
  · rcases k2 with ⟨h, h1⟩ | ⟨h, h1⟩ | ⟨j, h⟩ <;> simp [h]
  · rcases k2 with ⟨h, h1⟩ | ⟨h, h1⟩ | ⟨j, h⟩ <;> simp [h]
  · have : r = 0 ∨ r = 1 ∨ r = 2 ∨ 2 ≤ r ∧ r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 2 := by omega
    unfold Af Bf
    clear e1 e2 k1 k2
    generalize up (ρ⁻¹ x) = P
    generalize up x = Q
    rcases this with rfl | rfl | rfl | ⟨e1, e2, e3, e4⟩
    · by_cases h : P <;> by_cases h' : Q <;> simp [h, h']
    · by_cases h : P <;> by_cases h' : Q <;> simp [h, h']
    · by_cases h : P <;> by_cases h' : Q <;> simp [h, h']
    · by_cases h : P <;> by_cases h' : Q <;> simp [h, h', e1, e2, e3, e4]

lemma loc_two (L : Layout ρ τ u v up a b) (hfix : ∀ j x, τ j x ≠ x) {m r q : ℕ} (hm : m % 2 = 0)
    (hm4 : 4 ≤ m) (hq : r = 0 ∧ q = m - 1 ∨ 0 < r ∧ q = r - 1) (x : V) (c : Co s) :
    ∃ d d', d ≠ d' ∧ loc ρ u v up a b τ r q x d = c ∧ loc ρ u v up a b τ r q x d' = c := by
  have rows : r = 0 ∧ q % 2 = 1 ∧ 3 ≤ q ∨ r = 1 ∧ q = 0 ∨ r = 2 ∧ q = 1 ∨
      3 ≤ r ∧ 2 ≤ q ∧ (r % 2 = 0 ∧ q % 2 = 1 ∨ r % 2 = 1 ∧ q % 2 = 0) := by omega
  have goal : Both (loc ρ u v up a b τ r q x) := by
    by_cases hu : x = u
    · subst hu; exact loc_u L rows
    · by_cases hv : x = v
      · subst hv; exact loc_v L rows
      · exact loc_x L rows hu hv
  match c with
  | some (some j) => exact loc_wind L hfix (by omega) x j
  | none => exact goal.1
  | some none => exact goal.2

end Colour

/-! ### The product of an even cycle with a layout -/

section Product
variable {V : Type} {s n : ℕ}

lemma self_inv {W : Type} (p : Equiv.Perm W) (x : W) : p (p⁻¹ x) = x := by
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]

lemma inv_self {W : Type} (p : Equiv.Perm W) (x : W) : p⁻¹ (p x) = x := by
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]

/-- the neighbour of a vertex of the product in a given direction -/
def nbr (σ : Option (Fin s) → Equiv.Perm V) (p : Fin (n + 2) × V) : Bool × Co s → Fin (n + 2) × V
  | (true, none) => (p.1 + 1, p.2)
  | (false, none) => (p.1 - 1, p.2)
  | (true, some i) => (p.1, σ i p.2)
  | (false, some i) => (p.1, (σ i)⁻¹ p.2)

lemma pred_val (r : Fin (n + 2)) :
    r.val = 0 ∧ (r - 1).val = n + 2 - 1 ∨ 0 < r.val ∧ (r - 1).val = r.val - 1 := by
  by_cases h : r = 0
  · subst h
    left
    exact ⟨rfl, by simp⟩
  · right
    have h0 : r.val ≠ 0 := fun h' => h (Fin.ext h')
    exact ⟨by omega, by simp [Fin.coe_sub_one, h]⟩

lemma ofNat_add_one (r : ℕ) : Fin.ofNat (n + 2) (r + 1) = Fin.ofNat (n + 2) r + 1 := by
  apply Fin.ext
  simp [Fin.val_add]

variable {σ : Option (Fin s) → Equiv.Perm V} {u v : V} {up : V → Prop} {a b : Fin s → V}

lemma up_edge {E : Fin (n + 2) × V → Fin (n + 2) × V → Prop} {c : Co s}
    (hc : ∀ p d, loc (σ none) u v up a b (fun j => σ (some j)) p.1.val (p.1 - 1).val p.2 d = c →
      E p (nbr σ p d)) {r : ℕ} (hr : r < n + 2) {x : V} (h : cV u v up a b r x = c) :
    E (Fin.ofNat (n + 2) r, x) (Fin.ofNat (n + 2) (r + 1), x) := by
  have := hc (Fin.ofNat (n + 2) r, x) (true, none)
  simp only [loc, nbr, Fin.val_ofNat, Nat.mod_eq_of_lt hr] at this
  rw [ofNat_add_one]
  exact this h

lemma ring_edge {E : Fin (n + 2) × V → Fin (n + 2) × V → Prop} {c : Co s}
    (hc : ∀ p d, loc (σ none) u v up a b (fun j => σ (some j)) p.1.val (p.1 - 1).val p.2 d = c →
      E p (nbr σ p d)) {r : ℕ} (hr : r < n + 2) {x : V} (h : cR u up r x = c) :
    E (Fin.ofNat (n + 2) r, x) (Fin.ofNat (n + 2) r, σ none x) := by
  have := hc (Fin.ofNat (n + 2) r, x) (true, some none)
  simp only [loc, nbr, Fin.val_ofNat, Nat.mod_eq_of_lt hr] at this
  exact this h

lemma wind_edge {E : Fin (n + 2) × V → Fin (n + 2) × V → Prop} {c : Co s}
    (hc : ∀ p d, loc (σ none) u v up a b (fun j => σ (some j)) p.1.val (p.1 - 1).val p.2 d = c →
      E p (nbr σ p d)) {r : ℕ} (hr : r < n + 2) {x : V} {j : Fin s}
    (h : cT (σ none) up a b j r x = c) :
    E (Fin.ofNat (n + 2) r, x) (Fin.ofNat (n + 2) r, σ (some j) x) := by
  have := hc (Fin.ofNat (n + 2) r, x) (true, some (some j))
  simp only [loc, nbr, Fin.val_ofNat, Nat.mod_eq_of_lt hr] at this
  exact this h

theorem product_decomp [Fintype V] {H : SimpleGraph V} (hn : 2 ≤ n) (he : (n + 2) % 2 = 0)
    (L : Layout (σ none) (fun j => σ (some j)) u v up a b)
    (cyc : ∀ i, (σ i).IsCycleOn (Set.univ : Set V))
    (adj : ∀ x y, H.Adj x y ↔ ∃ i, y = σ i x ∨ y = (σ i)⁻¹ x)
    (dis : ∀ i j, i ≠ j → ∀ x, σ j x ≠ σ i x ∧ σ j x ≠ (σ i)⁻¹ x)
    (two : ∀ i x, σ i x ≠ (σ i)⁻¹ x) :
    PermDecomp (boxProd (cycleGraph (n + 2)) H) (s + 2) := by
  have fix : ∀ i x, σ i x ≠ x := fun i x h =>
    ((adj x x).2 ⟨i, Or.inl h.symm⟩).ne rfl
  have fix' : ∀ i x, (σ i)⁻¹ x ≠ x := fun i x h => fix i x (Equiv.Perm.inv_eq_iff_eq.1 h).symm
  have dis' : ∀ i j, i ≠ j → ∀ x, (σ j)⁻¹ x ≠ (σ i)⁻¹ x := by
    intro i j hij x h
    refine (dis i j hij ((σ i)⁻¹ x)).1 ?_
    rw [self_inv, ← h, self_inv]
  have one : (1 : Fin (n + 2)) ≠ 0 := by simp
  have ne2 : ∀ r : Fin (n + 2), r + 1 ≠ r - 1 := by
    intro r h
    have h2 := congrArg (fun z => z - r + 1) h
    have h3 : (1 + 1 : Fin (n + 2)) = 0 := by
      have e1 : r + 1 - r + 1 = 1 + 1 := by abel
      have e2 : r - 1 - r + 1 = 0 := by abel
      simpa only [e1, e2] using h2
    have h4 := congrArg Fin.val h3
    rw [Fin.val_add] at h4
    simp only [Fin.val_one, Fin.val_zero] at h4
    rw [Nat.mod_eq_of_lt (by omega)] at h4
    omega
  refine local_decomp _ (nbr σ)
    (fun p d => loc (σ none) u v up a b (fun j => σ (some j)) p.1.val (p.1 - 1).val p.2 d)
    (fun d => (!d.1, d.2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
  · rintro ⟨r, x⟩ ⟨_ | _, _ | i⟩ <;> simp [nbr]
  · rintro ⟨r, x⟩ ⟨_ | _, _ | _ | j⟩ <;> simp [nbr, loc]
  · rintro ⟨r, x⟩ ⟨_ | _, _ | i⟩ h
    · have := congrArg Prod.fst h
      simp [nbr] at this
    · exact fix' i x (congrArg Prod.snd h)
    · have := congrArg Prod.fst h
      simp [nbr] at this
    · exact fix i x (congrArg Prod.snd h)
  · rintro ⟨r, x⟩ ⟨_ | _, _ | i⟩ ⟨_ | _, _ | j⟩ h
    · rfl
    · exact absurd (congrArg Prod.snd h).symm (fix' j x)
    · exact absurd (congrArg Prod.fst h).symm (ne2 r)
    · exact absurd (congrArg Prod.snd h).symm (fix j x)
    · exact absurd (congrArg Prod.snd h) (fix' i x)
    · by_cases hij : i = j
      · rw [hij]
      · exact absurd (congrArg Prod.snd h).symm (dis' i j hij x)
    · exact absurd (congrArg Prod.snd h) (fix' i x)
    · by_cases hij : i = j
      · subst hij; exact absurd (congrArg Prod.snd h).symm (two i x)
      · exact absurd (congrArg Prod.snd h).symm (dis i j hij x).2
    · exact absurd (congrArg Prod.fst h) (ne2 r)
    · exact absurd (congrArg Prod.snd h).symm (fix' j x)
    · rfl
    · exact absurd (congrArg Prod.snd h).symm (fix j x)
    · exact absurd (congrArg Prod.snd h) (fix i x)
    · by_cases hij : i = j
      · subst hij; exact absurd (congrArg Prod.snd h) (two i x)
      · exact absurd (congrArg Prod.snd h) (dis j i (Ne.symm hij) x).2
    · exact absurd (congrArg Prod.snd h) (fix i x)
    · by_cases hij : i = j
      · rw [hij]
      · exact absurd (congrArg Prod.snd h).symm (dis i j hij x).1
  · rintro ⟨r, x⟩ ⟨r', x'⟩
    rw [boxProd_adj, cycleGraph_adj, adj]
    constructor
    · rintro (⟨h | h, h'⟩ | ⟨⟨i, h | h⟩, h'⟩)
      · refine ⟨(false, none), Prod.ext ?_ h'⟩
        change r - 1 = r'
        rw [← h]; abel
      · refine ⟨(true, none), Prod.ext ?_ h'⟩
        change r + 1 = r'
        rw [← h]; abel
      · exact ⟨(true, some i), Prod.ext h' h.symm⟩
      · exact ⟨(false, some i), Prod.ext h' h.symm⟩
    · rintro ⟨⟨_ | _, _ | i⟩, h⟩
      · have h1 : r - 1 = r' := congrArg Prod.fst h
        have h2 : x = x' := congrArg Prod.snd h
        exact Or.inl ⟨Or.inl (by rw [← h1, sub_sub_cancel]), h2⟩
      · have h1 : r = r' := congrArg Prod.fst h
        exact Or.inr ⟨⟨i, Or.inr (congrArg Prod.snd h).symm⟩, h1⟩
      · have h1 : r + 1 = r' := congrArg Prod.fst h
        have h2 : x = x' := congrArg Prod.snd h
        exact Or.inl ⟨Or.inr (by rw [← h1, add_sub_cancel_left]), h2⟩
      · have h1 : r = r' := congrArg Prod.fst h
        exact Or.inr ⟨⟨i, Or.inl (congrArg Prod.snd h).symm⟩, h1⟩
  · simp
  · rintro ⟨r, x⟩ c
    exact loc_two L (fun j => fix (some j)) he (by omega) (pred_val r) x c
  · intro c E hE hc
    have hE' : Equivalence fun p q : ℕ × V =>
        E (Fin.ofNat (n + 2) p.1, p.2) (Fin.ofNat (n + 2) q.1, q.2) :=
      ⟨fun _ => hE.refl _, fun h => hE.symm h, fun h h' => hE.trans h h'⟩
    have fin : ∀ y₀ r₀, (∀ r x, r < n + 2 →
        E (Fin.ofNat (n + 2) r₀, y₀) (Fin.ofNat (n + 2) r, x)) → ∃ p, ∀ q, E p q := by
      intro y₀ r₀ h
      refine ⟨(Fin.ofNat (n + 2) r₀, y₀), fun q => ?_⟩
      have := h q.1.val q.2 q.1.isLt
      rwa [show Fin.ofNat (n + 2) q.1.val = q.1 from
        Fin.ext (by simp)] at this
    have wr : ∀ x, E (Fin.ofNat (n + 2) (n + 2), x) (Fin.ofNat (n + 2) 0, x) := by
      intro x
      rw [show Fin.ofNat (n + 2) (n + 2) = Fin.ofNat (n + 2) 0 from Fin.ext (by simp)]
      exact hE.refl _
    have vu : v ≠ u := L.uv.symm
    have ringu : ∀ r, r < n + 2 → cR u up r u = c →
        E (Fin.ofNat (n + 2) r, u) (Fin.ofNat (n + 2) r, v) := by
      intro r hr h
      have := ring_edge hc hr h
      rwa [L.hv] at this
    have winda : ∀ j r, r < n + 2 → cT (σ none) up a b j r (a j) = c →
        E (Fin.ofNat (n + 2) r, a j) (Fin.ofNat (n + 2) r, b j) := by
      intro j r hr h
      have := wind_edge hc hr h
      rwa [show σ (some j) (a j) = b j from L.step j] at this
    match c with
    | some (some j) =>
      refine fin (b j) 0 (conn_wind hE' he (cyc (some j)) (L.step j) ?_ ?_ ?_)
      · intro r x hr hx
        exact wind_edge hc hr (by simp only [cT, hx, ite_false])
      · exact fun r hr h => up_edge hc hr (cV_a L j h)
      · exact fun r hr h => up_edge hc hr (cV_b L j h)
    | none =>
      refine fin v 0 (conn_zero L (cyc none) hE' he (by omega) wr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · exact fun x hx => ring_edge hc (by omega) (by simp [cR, hx, fc])
      · exact fun x hx h => ring_edge hc (by omega) (by simp [cR, hx, fc, h])
      · exact fun x hx h => ring_edge hc (by omega) (by simp [cR, hx, fc, h])
      · exact fun r h hr => ringu r hr (by simp [cR, fc, h])
      · exact fun j r hA h hr => winda j r hr (by simp [cT, fc, hA, h])
      · exact fun j r hA h h' hr => winda j r hr (by simp [cT, fc, hA, h, h'])
      · exact fun x r hu hv hj h h2 hr =>
          up_edge hc hr ((cV_even hu hv hj h).trans (fc_true h2))
      · exact fun x r hu hv hj h h2 hr =>
          up_edge hc hr ((cV_odd hu hv hj h).trans (fc_true h2))
      · exact fun hu r hr h => up_edge hc hr (by simp [cV, fc, hu, h])
      · exact fun hu r hr h => up_edge hc hr (by simp [cV, fc, hu, h, vu])
      · exact fun hu r hr h => up_edge hc hr (by simp [cV, fc, hu, h])
      · exact fun hu r hr h => up_edge hc hr (by simp [cV, fc, hu, h, vu])
    | some none =>
      refine fin v 2 (conn_one L (cyc none) hE' he (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · intro r x hx h3 hr
        have e0 : r ≠ 0 := by omega
        have e1 : r ≠ 1 := by omega
        have e2 : r ≠ 2 := by omega
        exact ring_edge hc hr (by simp [cR, hx, fc, e0, e1, e2])
      · exact fun x hx h => ring_edge hc (by omega) (by simp [cR, hx, fc, h])
      · exact fun x hx h => ring_edge hc (by omega) (by simp [cR, hx, fc, h])
      · exact fun r h => ringu r (by omega) (by simp [cR, fc, h])
      · exact fun j r hA h => winda j r (by omega) (by simp [cT, fc, hA, h])
      · intro j r hA h
        refine winda j r (by omega) ?_
        rcases h with rfl | rfl <;> simp [cT, fc, hA]
      · exact fun x hu hv hj =>
          up_edge hc (by omega) ((cV_even hu hv hj rfl).trans (fc_false (by omega)))
      · exact fun x hu hv hj =>
          up_edge hc (by omega) ((cV_odd hu hv hj rfl).trans (fc_false (by omega)))
      · exact fun hu r hr h => up_edge hc hr (by simp [cV, fc, hu, h])
      · exact fun hu r hr h => up_edge hc hr (by simp [cV, fc, hu, h, vu])
      · intro hu r hr h
        refine up_edge hc hr ?_
        rcases h with rfl | ⟨h, h2⟩
        · simp [cV, fc, hu]
        · have : r ≠ 0 := by omega
          simp [cV, fc, hu, h, this]
      · exact fun hu r hr h => up_edge hc hr (by simp [cV, fc, hu, h, vu])

end Product

/-! ### Choice of the toggles -/

section Toggle
variable {V : Type} [Fintype V] [DecidableEq V] {s : ℕ}

/-- positions along a cyclic permutation -/
lemma exists_pos {ρ : Equiv.Perm V} (hρ : ρ.IsCycleOn (Set.univ : Set V)) (v : V) :
    ∃ pos : V → ℕ, Function.Injective pos ∧ pos v = 0 ∧ ∀ x, x ≠ v → pos x = pos (ρ⁻¹ x) + 1 := by
  have ex : ∀ x, ∃ n : ℕ, (ρ ^ n) v = x := by
    intro x
    obtain ⟨k, hk⟩ := hρ.2 (Set.mem_univ v) (Set.mem_univ x)
    have hs : ρ.SameCycle v x := ⟨k, hk⟩
    obtain ⟨n, _, hn⟩ := hs.exists_pow_eq'
    exact ⟨n, hn⟩
  have sp : ∀ x, (ρ ^ (Nat.find (ex x))) v = x := fun x => Nat.find_spec (ex x)
  refine ⟨fun x => Nat.find (ex x), ?_, ?_, ?_⟩
  · intro x y h
    dsimp only at h
    rw [← sp x, ← sp y, h]
  · exact (Nat.find_eq_zero (ex v)).2 (by simp)
  · intro x hx
    have h0 : Nat.find (ex x) ≠ 0 := by
      intro h
      have := sp x
      rw [h] at this
      exact hx (by simpa using this.symm)
    apply le_antisymm
    · refine Nat.find_min' (ex x) ?_
      rw [pow_succ', Equiv.Perm.mul_apply, sp, self_inv]
    · have h1 : Nat.find (ex (ρ⁻¹ x)) ≤ Nat.find (ex x) - 1 := by
        refine Nat.find_min' (ex (ρ⁻¹ x)) ?_
        apply ρ.injective
        rw [self_inv, ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega), sp]
      dsimp only
      omega

/-- the pairs of arcs with the same centre -/
abbrev Pr (c : Fin s → V) : Type := {p : Fin s × Fin s // p.1 < p.2 ∧ c p.1 = c p.2}

/-- the vertices of a star with two leaves, the centre has index 1 -/
def vtx (l c : Fin s → V) (P : Pr c) : Fin 3 → V := ![l P.1.1, c P.1.1, l P.1.2]

omit [Fintype V] [DecidableEq V] in
lemma pr_ext {c : Fin s → V} (h3 : ∀ i j k, c i = c j → c i = c k → i = j ∨ i = k ∨ j = k)
    (P Q : Pr c) (h : c P.1.1 = c Q.1.1) : P = Q := by
  obtain ⟨⟨p, p'⟩, hp, hp'⟩ := P
  obtain ⟨⟨q, q'⟩, hq, hq'⟩ := Q
  dsimp only at hp hp' hq hq' h
  have h1 := h3 p p' q hp' h
  have h2 := h3 p p' q' hp' (h.trans hq')
  have : p = q ∧ p' = q' := by
    simp only [Fin.ext_iff, Fin.lt_def] at *
    omega
  obtain ⟨rfl, rfl⟩ := this
  rfl

omit [Fintype V] [DecidableEq V] in
lemma vtx_inj {l c : Fin s → V} (hl : Function.Injective l) (hlc : ∀ j k, l j ≠ c k)
    (h3 : ∀ i j k, c i = c j → c i = c k → i = j ∨ i = k ∨ j = k) (P Q : Pr c) (i j : Fin 3)
    (h : vtx l c P i = vtx l c Q j) : P = Q ∧ i = j := by
  have hP := P.2
  have hQ := Q.2
  have key : P = Q := by
    apply pr_ext h3
    fin_cases i <;> fin_cases j
    · exact congrArg c (hl h)
    · exact absurd h (hlc _ _)
    · exact (congrArg c (hl h)).trans hQ.2.symm
    · exact absurd h.symm (hlc _ _)
    · exact h
    · exact absurd h.symm (hlc _ _)
    · exact hP.2.trans (congrArg c (hl h))
    · exact absurd h (hlc _ _)
    · exact hP.2.trans ((congrArg c (hl h)).trans hQ.2.symm)
  subst key
  refine ⟨rfl, ?_⟩
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd h (hlc _ _)
  · exact absurd (hl h) hP.1.ne
  · exact absurd h.symm (hlc _ _)
  · rfl
  · exact absurd h.symm (hlc _ _)
  · exact absurd (hl h).symm hP.1.ne
  · exact absurd h (hlc _ _)
  · rfl

lemma toggles {ρ : Equiv.Perm V} (hρ : ρ.IsCycleOn (Set.univ : Set V)) {u v : V}
    {l c : Fin s → V} (lu : ∀ j, l j ≠ u ∧ l j ≠ v) (cu : ∀ j, c j ≠ u ∧ c j ≠ v)
    (hl : Function.Injective l) (hlc : ∀ j k, l j ≠ c k)
    (h3 : ∀ i j k, c i = c j → c i = c k → i = j ∨ i = k ∨ j = k) :
    ∃ t st : V → ZMod 2, st v = 0 ∧ t u = 0 ∧ (∀ x, x ≠ v → st x = st (ρ⁻¹ x) + t x) ∧
      (∀ x, x ≠ u → x ≠ v → (∀ j, l j ≠ x) → (∀ j, c j ≠ x) → t x = 1) ∧
      (∀ j, (∀ i, c i = c j → i = j) → t (c j) = 1 ∧ t (l j) = 0) ∧
      ∀ i j, i ≠ j → c i = c j →
        t (c j) = 1 ∧ t (l i) = 0 ∧ t (l j) = 0 ∧ st (l i) + st (l j) = 1 ∨
        t (c j) = 0 ∧ t (l i) = 1 ∧ t (l j) = 0 ∧ st (c j) + st (l j) = 0 ∨
        t (c j) = 0 ∧ t (l i) = 0 ∧ t (l j) = 1 ∧ st (c j) + st (l i) = 0 := by
  classical
  obtain ⟨pos, pinj, pv, pstep⟩ := exists_pos hρ v
  let w : Pr c → Fin 3 → V := vtx l c
  have winj : ∀ P Q i j, w P i = w Q j → P = Q ∧ i = j := vtx_inj hl hlc h3
  let F : V → ZMod 2 := fun y =>
    if y ≠ u ∧ y ≠ v ∧ (∀ j, l j ≠ y) ∧ ∀ P : Pr c, w P 1 ≠ y then 1 else 0
  let g : V → V → ZMod 2 := fun y x => if pos y ≤ pos x then 1 else 0
  let ext : V → ZMod 2 := fun x => ∑ y, if pos y ≤ pos x then F y else 0
  let k : Pr c → Pr c → ZMod 2 := fun Q P => if pos (w Q 1) < pos (w P 1) then 1 else 0
  have one_one : (1 : ZMod 2) + 1 = 0 := by decide
  have gsymm : ∀ x y, x ≠ y → g x y + g y x = 1 := by
    intro x y h
    have : pos x ≠ pos y := fun h' => h (pinj h')
    dsimp only [g]
    rcases Nat.lt_or_gt_of_ne this with h1 | h1
    · simp [h1.le, h1]
    · simp [h1.le, h1]
  have ksymm : ∀ P Q, P ≠ Q → k P Q + k Q P = 1 := by
    intro P Q h
    have : pos (w P 1) ≠ pos (w Q 1) := fun h' => h (winj _ _ _ _ (pinj h')).1
    dsimp only [k]
    rcases Nat.lt_or_gt_of_ne this with h1 | h1
    · simp [h1, h1.le]
    · simp [h1, h1.le]
  have er : ∀ f : Fin 3 → ZMod 2, ∑ i ∈ Finset.univ.erase 0, f i = f 1 + f 2 ∧
      ∑ i ∈ Finset.univ.erase 1, f i = f 0 + f 2 ∧ ∑ i ∈ Finset.univ.erase 2, f i = f 0 + f 1 := by
    decide
  have tri : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have erc : ∀ (i : Fin 3) (z : ZMod 2), ∑ _l ∈ Finset.univ.erase i, z = 0 := by decide
  obtain ⟨ch, hch⟩ := odd_choice'
    (fun a b => g (w b.1 b.2) (w a.1 a.2) + k b.1 a.1) (by
      rintro ⟨P, i⟩ ⟨Q, j⟩ hPQ
      dsimp only at hPQ ⊢
      have h1 := gsymm (w P i) (w Q j) fun h => hPQ (winj _ _ _ _ h).1
      have h2 := ksymm P Q hPQ
      generalize g (w P i) (w Q j) = x1 at *
      generalize g (w Q j) (w P i) = x2 at *
      generalize k P Q = x3 at *
      generalize k Q P = x4 at *
      revert x1 x2 x3 x4
      decide)
    (fun P i => (if i = 1 then 1 else 0) +
      ∑ q ∈ Finset.univ.erase i, (ext (w P q) + g (w P i) (w P q))) (by
      intro P
      have h1 := gsymm (w P 0) (w P 1) fun h => absurd (winj _ _ _ _ h).2 (by decide)
      have h2 := gsymm (w P 0) (w P 2) fun h => absurd (winj _ _ _ _ h).2 (by decide)
      have h4 := gsymm (w P 1) (w P 2) fun h => absurd (winj _ _ _ _ h).2 (by decide)
      rw [(er _).1, (er _).2.1, (er _).2.2]
      rw [show (if (0 : Fin 3) = 1 then (1 : ZMod 2) else 0) = 0 by decide,
        show (if (1 : Fin 3) = 1 then (1 : ZMod 2) else 0) = 1 by decide,
        show (if (2 : Fin 3) = 1 then (1 : ZMod 2) else 0) = 0 by decide]
      have e0 := CharTwo.add_self_eq_zero (ext (w P 0))
      have e1 := CharTwo.add_self_eq_zero (ext (w P 1))
      have e2 := CharTwo.add_self_eq_zero (ext (w P 2))
      linear_combination h1 + h2 + h4 + e0 + e1 + e2 + 2 * one_one)
  let t : V → ZMod 2 := fun y => F y + ∑ Q, if w Q (ch Q) = y then 1 else 0
  let st : V → ZMod 2 := fun x => ∑ y, if pos y ≤ pos x then t y else 0
  have st_eq : ∀ x, st x = ext x + ∑ Q, g (w Q (ch Q)) x := by
    intro x
    have h1 : ∀ y, (if pos y ≤ pos x then t y else 0) = (if pos y ≤ pos x then F y else 0) +
        ∑ Q, if w Q (ch Q) = y then g y x else 0 := by
      intro y
      by_cases h : pos y ≤ pos x
      · simp only [h, t, g, ite_true]
      · simp only [h, g, ite_false, ite_self, Finset.sum_const_zero, add_zero]
    dsimp only [st]
    simp only [h1]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ext]
  have tw : ∀ P i, t (w P i) = if i = ch P then 1 else 0 := by
    intro P i
    have hF : F (w P i) = 0 := by
      dsimp only [F]
      refine ite_eq_right_iff.2 fun h => ?_
      exfalso
      fin_cases i
      · exact h.2.2.1 P.1.1 rfl
      · exact h.2.2.2 P rfl
      · exact h.2.2.1 P.1.2 rfl
    dsimp only [t]
    rw [hF, zero_add, Finset.sum_eq_single P]
    · by_cases h : i = ch P
      · simp [h]
      · have : w P (ch P) ≠ w P i := fun h' => h (winj _ _ _ _ h').2.symm
        simp [h, this]
    · intro Q _ hQ
      have : w Q (ch Q) ≠ w P i := fun h' => hQ (winj _ _ _ _ h').1
      simp [this]
    · intro h; exact absurd (Finset.mem_univ P) h
  have tn : ∀ x, (∀ P i, w P i ≠ x) → t x = F x := by
    intro x h
    dsimp only [t]
    simp [h]
  have wu : ∀ P i, w P i ≠ u ∧ w P i ≠ v := by
    intro P i
    fin_cases i
    · exact lu _
    · exact cu _
    · exact lu _
  have cond : ∀ P, ∑ q ∈ Finset.univ.erase (ch P), st (w P q) = if ch P = 1 then 1 else 0 := by
    intro P
    have h := hch P
    dsimp only at h
    have h1 : ∑ Q ∈ Finset.univ.erase P, ∑ q ∈ Finset.univ.erase (ch P),
        (g (w Q (ch Q)) (w P q) + k Q P) =
        ∑ q ∈ Finset.univ.erase (ch P), ∑ Q ∈ Finset.univ.erase P, g (w Q (ch Q)) (w P q) := by
      rw [Finset.sum_comm' (t' := Finset.univ.erase (ch P)) (s' := fun _ => Finset.univ.erase P)
        (by simp [and_comm])]
      simp only [Finset.sum_add_distrib, erc, add_zero]
    rw [h1, add_assoc, ← Finset.sum_add_distrib] at h
    have h2 : ∀ q, st (w P q) = ext (w P q) + g (w P (ch P)) (w P q) +
        ∑ Q ∈ Finset.univ.erase P, g (w Q (ch Q)) (w P q) := by
      intro q
      rw [st_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ P), add_assoc]
    simp only [← h2] at h
    exact (CharTwo.add_eq_zero.1 h).symm
  have pair : ∀ P : Pr c, t (w P 1) = 1 ∧ t (w P 0) = 0 ∧ t (w P 2) = 0 ∧
        st (w P 0) + st (w P 2) = 1 ∨
      t (w P 1) = 0 ∧ t (w P 0) = 1 ∧ t (w P 2) = 0 ∧ st (w P 1) + st (w P 2) = 0 ∨
      t (w P 1) = 0 ∧ t (w P 0) = 0 ∧ t (w P 2) = 1 ∧ st (w P 1) + st (w P 0) = 0 := by
    intro P
    have h := cond P
    rw [tw, tw, tw]
    generalize ch P = i at h ⊢
    rcases tri i with rfl | rfl | rfl
    · rw [(er _).1] at h
      exact Or.inr (Or.inl ⟨by decide, by decide, by decide, h⟩)
    · rw [(er _).2.1] at h
      exact Or.inl ⟨by decide, by decide, by decide, h⟩
    · rw [(er _).2.2, add_comm] at h
      exact Or.inr (Or.inr ⟨by decide, by decide, by decide, h⟩)
  refine ⟨t, st, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [st]
    refine Finset.sum_eq_zero fun y _ => ?_
    refine ite_eq_right_iff.2 fun h => ?_
    rw [pv] at h
    obtain rfl : y = v := pinj (by omega)
    rw [tn y fun P i => (wu P i).2]
    simp [F]
  · rw [tn u fun P i => (wu P i).1]
    simp [F]
  · intro x hx
    have h1 : ∀ y, (if pos y ≤ pos x then t y else 0) =
        (if pos y ≤ pos (ρ⁻¹ x) then t y else 0) + if y = x then t y else 0 := by
      intro y
      have hp := pstep x hx
      by_cases h : y = x
      · subst h
        have h' : ¬ pos y ≤ pos (ρ⁻¹ y) := by omega
        simp only [h', le_refl, ite_true, ite_false, zero_add]
      · have hne : pos y ≠ pos x := fun h' => h (pinj h')
        have : pos y ≤ pos x ↔ pos y ≤ pos (ρ⁻¹ x) := by omega
        simp only [this, h, ite_false, add_zero]
    dsimp only [st]
    simp only [h1]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · intro x hu hv hx hx'
    rw [tn x]
    · dsimp only [F]
      exact ite_eq_left_iff.2 fun h => absurd ⟨hu, hv, hx, fun P => hx' _⟩ h
    · intro P i
      fin_cases i
      · exact hx _
      · exact hx' _
      · exact hx _
  · intro j hj
    constructor
    · rw [tn]
      · dsimp only [F]
        refine ite_eq_left_iff.2 fun h => absurd ⟨(cu j).1, (cu j).2, fun i => hlc i j, ?_⟩ h
        intro P hP
        have h1 := hj _ hP
        have h2 := hj _ (P.2.2.symm.trans hP)
        exact P.2.1.ne (h1.trans h2.symm)
      · intro P i hP
        fin_cases i
        · exact hlc _ _ hP
        · have h1 := hj _ hP
          have h2 := hj _ (P.2.2.symm.trans hP)
          exact P.2.1.ne (h1.trans h2.symm)
        · exact hlc _ _ hP
    · rw [tn]
      · dsimp only [F]
        exact ite_eq_right_iff.2 fun h => absurd rfl (h.2.2.1 j)
      · intro P i hP
        have : c P.1.1 = c j := by
          fin_cases i
          · exact congrArg c (hl hP)
          · exact absurd hP.symm (hlc _ _)
          · exact P.2.2.trans (congrArg c (hl hP))
        have h1 := hj _ this
        have h2 := hj _ (P.2.2.symm.trans this)
        exact P.2.1.ne (h1.trans h2.symm)
  · intro i j hij hc
    rcases lt_or_gt_of_ne hij with h | h
    · have := pair ⟨(i, j), h, hc⟩
      change t (c i) = 1 ∧ t (l i) = 0 ∧ t (l j) = 0 ∧ st (l i) + st (l j) = 1 ∨
        t (c i) = 0 ∧ t (l i) = 1 ∧ t (l j) = 0 ∧ st (c i) + st (l j) = 0 ∨
        t (c i) = 0 ∧ t (l i) = 0 ∧ t (l j) = 1 ∧ st (c i) + st (l i) = 0 at this
      rwa [hc] at this
    · have := pair ⟨(j, i), h, hc.symm⟩
      change t (c j) = 1 ∧ t (l j) = 0 ∧ t (l i) = 0 ∧ st (l j) + st (l i) = 1 ∨
        t (c j) = 0 ∧ t (l j) = 1 ∧ t (l i) = 0 ∧ st (c j) + st (l i) = 0 ∨
        t (c j) = 0 ∧ t (l j) = 0 ∧ t (l i) = 1 ∧ st (c j) + st (l j) = 0 at this
      rcases this with ⟨h1, h2, h4, h5⟩ | ⟨h1, h2, h4, h5⟩ | ⟨h1, h2, h4, h5⟩
      · exact Or.inl ⟨h1, h4, h2, by rw [add_comm]; exact h5⟩
      · exact Or.inr (Or.inr ⟨h1, h4, h2, h5⟩)
      · exact Or.inr (Or.inl ⟨h1, h4, h2, h5⟩)

lemma opp_aux : ∀ x1 x2 x3 x4 x5 x6 : ZMod 2,
    x1 = 1 ∧ x2 = 0 ∧ x3 = 0 ∧ x5 + x6 = 1 ∨ x1 = 0 ∧ x2 = 1 ∧ x3 = 0 ∧ x4 + x6 = 0 ∨
      x1 = 0 ∧ x2 = 0 ∧ x3 = 1 ∧ x4 + x5 = 0 →
    (x2 = 0 ∧ x5 = 1 ∨ x2 = 1 ∧ x4 = 0 ↔ ¬ (x3 = 0 ∧ x6 = 1 ∨ x3 = 1 ∧ x4 = 0)) := by
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  intro x1 x2 x3 x4 x5 x6
  rcases h01 x1 with rfl | rfl <;> rcases h01 x2 with rfl | rfl <;>
    rcases h01 x3 with rfl | rfl <;> rcases h01 x4 with rfl | rfl <;>
    rcases h01 x5 with rfl | rfl <;> rcases h01 x6 with rfl | rfl <;> simp [h11]

theorem exists_layout {ρ : Equiv.Perm V} (hρ : ρ.IsCycleOn (Set.univ : Set V)) {u v : V}
    (huv : ρ u = v) (hne : u ≠ v) (τ : Fin s → Equiv.Perm V) (hfix : ∀ j x, τ j x ≠ x)
    (hn : 2 * s + 3 ≤ Fintype.card V) :
    ∃ (τ' : Fin s → Equiv.Perm V) (up : V → Prop) (a b : Fin s → V),
      (∀ j, τ' j = τ j ∨ τ' j = (τ j)⁻¹) ∧ Layout ρ τ' u v up a b := by
  classical
  obtain ⟨l, c, lu, cu, hE, hl, hlc, h3⟩ := star_forest τ u v hfix hn
  obtain ⟨t, st, sv, tu, step, iso, single, pair⟩ := toggles hρ lu cu hl hlc h3
  have z2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  let O : Fin s → Prop := fun j => t (l j) = 0 ∧ st (l j) = 1 ∨ t (l j) = 1 ∧ st (c j) = 0
  let up : V → Prop := fun x => st x = 1
  have bf : ∀ x, x ≠ v → (Bf ρ up x ↔ t x = 0 ∧ st x = 1) := by
    intro x hx
    have := step x hx
    dsimp only [Bf, up]
    generalize st (ρ⁻¹ x) = p at *
    generalize st x = q at *
    generalize t x = r at *
    revert p q r
    decide
  have af : ∀ x, x ≠ v → (Af ρ up x ↔ t x = 0 ∧ st x = 0) := by
    intro x hx
    have := step x hx
    dsimp only [Af, up]
    generalize st (ρ⁻¹ x) = p at *
    generalize st x = q at *
    generalize t x = r at *
    revert p q r
    decide
  have opp : ∀ i j, i ≠ j → c i = c j → (O i ↔ ¬ O j) := by
    intro i j hij hc
    have := pair i j hij hc
    dsimp only [O]
    rw [hc]
    exact opp_aux _ _ _ _ _ _ this
  have arcs : ∀ j, (O j → (Bf ρ up (l j) ↔ ¬ Af ρ up (c j))) ∧
      (¬ O j → (Bf ρ up (c j) ↔ ¬ Af ρ up (l j))) := by
    intro j
    rw [bf _ (lu j).2, bf _ (cu j).2, af _ (lu j).2, af _ (cu j).2]
    have h : t (c j) = 1 ∧ t (l j) = 0 ∨ t (c j) = 0 ∧ t (l j) = 1 ∨
        t (c j) = 0 ∧ t (l j) = 0 ∧ st (c j) + st (l j) = 0 := by
      by_cases h : ∀ i, c i = c j → i = j
      · exact Or.inl (single j h)
      · obtain ⟨i, hi⟩ := not_forall.1 h
        obtain ⟨hc, hij⟩ := Classical.not_imp.1 hi
        rcases pair i j hij hc with ⟨h1, _, h2, _⟩ | ⟨h1, _, h2, h4⟩ | ⟨h1, _, h2, _⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Or.inr ⟨h1, h2, h4⟩)
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
    dsimp only [O]
    generalize t (c j) = x1 at *
    generalize t (l j) = x2 at *
    generalize st (c j) = x3 at *
    generalize st (l j) = x4 at *
    revert x1 x2 x3 x4
    decide
  have cen : ∀ j, t (c j) = 0 → ∃ i, c i = c j ∧ t (l i) = 1 := by
    intro j h0
    by_cases h : ∀ i, c i = c j → i = j
    · rw [(single j h).1] at h0
      exact absurd h0 (by decide)
    · obtain ⟨i, hi⟩ := not_forall.1 h
      obtain ⟨hc, hij⟩ := Classical.not_imp.1 hi
      rcases pair i j hij hc with ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h2, _⟩
      · rw [h1] at h0
        exact absurd h0 (by decide)
      · exact ⟨i, hc, h2⟩
      · exact ⟨j, rfl, h2⟩
  let a : Fin s → V := fun j => if O j then l j else c j
  let b : Fin s → V := fun j => if O j then c j else l j
  have a1 : ∀ j, O j → a j = l j := fun j h => by simp only [a, h, ite_true]
  have a2 : ∀ j, ¬ O j → a j = c j := fun j h => by simp only [a, h, ite_false]
  have b1 : ∀ j, O j → b j = c j := fun j h => by simp only [b, h, ite_true]
  have b2 : ∀ j, ¬ O j → b j = l j := fun j h => by simp only [b, h, ite_false]
  have ex : ∀ j, ∃ p : Equiv.Perm V, (p = τ j ∨ p = (τ j)⁻¹) ∧ p (a j) = b j := by
    intro j
    by_cases h : O j
    · rw [a1 j h, b1 j h]
      rcases hE j with h' | h'
      · exact ⟨τ j, Or.inl rfl, h'.symm⟩
      · exact ⟨(τ j)⁻¹, Or.inr rfl, by rw [h', inv_self]⟩
    · rw [a2 j h, b2 j h]
      rcases hE j with h' | h'
      · exact ⟨(τ j)⁻¹, Or.inr rfl, by rw [h', inv_self]⟩
      · exact ⟨τ j, Or.inl rfl, h'.symm⟩
  choose τ' ht hs using ex
  have cover : ∀ x, x ≠ u → x ≠ v → t x = 0 → (∃ j, l j = x) ∨ ∃ j, c j = x := by
    intro x hu hv h0
    by_contra h
    have := iso x hu hv (fun j hj => h (Or.inl ⟨j, hj⟩)) (fun j hj => h (Or.inr ⟨j, hj⟩))
    rw [this] at h0
    exact absurd h0 (by decide)
  have ne01 : (0 : ZMod 2) ≠ 1 := by decide
  refine ⟨τ', up, a, b, ht, ?_⟩
  exact {
    hv := huv
    uv := hne
    ai := by
      intro i j h
      by_contra hij
      by_cases hi : O i <;> by_cases hj : O j
      · rw [a1 i hi, a1 j hj] at h; exact hij (hl h)
      · rw [a1 i hi, a2 j hj] at h; exact hlc _ _ h
      · rw [a2 i hi, a1 j hj] at h; exact hlc _ _ h.symm
      · rw [a2 i hi, a2 j hj] at h; exact hi ((opp i j hij h).2 hj)
    bi := by
      intro i j h
      by_contra hij
      by_cases hi : O i <;> by_cases hj : O j
      · rw [b1 i hi, b1 j hj] at h; exact (opp i j hij h).1 hi hj
      · rw [b1 i hi, b2 j hj] at h; exact hlc _ _ h.symm
      · rw [b2 i hi, b1 j hj] at h; exact hlc _ _ h
      · rw [b2 i hi, b2 j hj] at h; exact hij (hl h)
    au := fun j => by
      by_cases h : O j
      · rw [a1 j h]; exact (lu j).1
      · rw [a2 j h]; exact (cu j).1
    av := fun j => by
      by_cases h : O j
      · rw [a1 j h]; exact (lu j).2
      · rw [a2 j h]; exact (cu j).2
    bu := fun j => by
      by_cases h : O j
      · rw [b1 j h]; exact (cu j).1
      · rw [b2 j h]; exact (lu j).1
    bv := fun j => by
      by_cases h : O j
      · rw [b1 j h]; exact (cu j).2
      · rw [b2 j h]; exact (lu j).2
    step := hs
    upv := by
      dsimp only [up]
      rw [sv]
      exact ne01
    upu := by
      have := step u hne
      rw [tu, add_zero] at this
      dsimp only [up]
      rw [this]
    arc := fun j => by
      by_cases h : O j
      · rw [a1 j h, b1 j h]; exact (arcs j).1 h
      · rw [a2 j h, b2 j h]; exact (arcs j).2 h
    covB := by
      intro x hu hv hB
      obtain ⟨h0, h1⟩ := (bf x hv).1 hB
      rcases cover x hu hv h0 with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨j, a1 j (Or.inl ⟨h0, h1⟩)⟩
      · obtain ⟨i, hc, h2⟩ := cen j h0
        refine ⟨i, (a2 i ?_).trans hc⟩
        rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact ne01 (h.symm.trans h2)
        · rw [hc] at h; exact ne01 (h.symm.trans h1)
    covA := by
      intro x hu hv hA
      obtain ⟨h0, h1⟩ := (af x hv).1 hA
      rcases cover x hu hv h0 with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · refine ⟨j, b2 j ?_⟩
        rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact ne01 (h1.symm.trans h)
        · exact ne01 (h0.symm.trans h)
      · obtain ⟨i, hc, h2⟩ := cen j h0
        exact ⟨i, (b1 i (Or.inr ⟨h2, by rw [hc]; exact h1⟩)).trans hc⟩
    ht := by
      refine ⟨fun x => if ∃ j, l j = x ∧ O j then 0 else if ∃ j, l j = x then 2 else 1, ?_, ?_⟩
      · intro x
        dsimp only
        split_ifs <;> omega
      · intro j
        have hc1 : ¬ ∃ i, l i = c j ∧ O i := fun ⟨i, h, _⟩ => hlc _ _ h
        have hc2 : ¬ ∃ i, l i = c j := fun ⟨i, h⟩ => hlc _ _ h
        by_cases h : O j
        · have h1 : ∃ i, l i = l j ∧ O i := ⟨j, rfl, h⟩
          rw [a1 j h, b1 j h]
          simp only [hc1, hc2, h1, ite_true, ite_false]
        · have h1 : ¬ ∃ i, l i = l j ∧ O i := fun ⟨i, h1, h2⟩ => h (hl h1 ▸ h2)
          have h2 : ∃ i, l i = l j := ⟨j, rfl⟩
          rw [a2 j h, b2 j h]
          simp only [hc1, hc2, h1, h2, ite_true, ite_false] }

end Toggle

/-! ### The theorem -/

lemma card_ge {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (h : HasHamiltonDecomp G k) : 3 ≤ Fintype.card V := by
  obtain ⟨u, c, hc, _⟩ := h
  have := (hc ⟨0, hk⟩).isCycle.three_le_length
  rwa [(hc ⟨0, hk⟩).length_eq] at this

lemma degree_bound {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s : ℕ}
    (h3 : 3 ≤ Fintype.card V) (h : PermDecomp G s) : 2 * s + 1 ≤ Fintype.card V := by
  obtain ⟨π, hc, ha, hdis, _⟩ := h
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨x⟩ := hne
  have hsq : ∀ i, π i x ≠ (π i)⁻¹ x := by
    intro i h
    have hp' : (π i).IsCycleOn ((Finset.univ : Finset V) : Set V) := by simpa using hc i
    have h2 : ((π i) ^ 2) x = x := by
      rw [pow_two, Equiv.Perm.mul_apply, h, self_inv]
    have := (hp'.pow_apply_eq (Finset.mem_univ x)).1 h2
    rw [Finset.card_univ] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  let f : Option (Fin s × Bool) → V := fun o => match o with
    | none => x
    | some (i, true) => π i x
    | some (i, false) => (π i)⁻¹ x
  have hx : ∀ i, (π i)⁻¹ x ≠ x := by
    intro i h
    have := ha i ((π i)⁻¹ x)
    rw [self_inv, h] at this
    exact this.ne rfl
  have hinv : ∀ i j, (π i)⁻¹ x = (π j)⁻¹ x → i = j := by
    intro i j h
    by_contra hij
    refine (hdis i j hij ((π i)⁻¹ x)).1 ?_
    rw [self_inv, h, self_inv]
  have hf : Function.Injective f := by
    rintro (_ | ⟨i, _ | _⟩) (_ | ⟨j, _ | _⟩) h
    · rfl
    · exact absurd h.symm (hx j)
    · exact absurd h (ha j x).ne
    · exact absurd h (hx i)
    · rw [hinv i j h]
    · by_cases hij : i = j
      · subst hij; exact absurd h.symm (hsq i)
      · exact absurd h.symm (hdis i j hij x).2
    · exact absurd h.symm (ha i x).ne
    · by_cases hij : i = j
      · subst hij; exact absurd h (hsq i)
      · exact absurd h (hdis j i (Ne.symm hij) x).2
    · by_cases hij : i = j
      · rw [hij]
      · exact absurd h.symm (hdis i j hij x).1
  have := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
  omega

lemma sq_ne {V : Type} [Fintype V] {p : Equiv.Perm V} (h3 : 3 ≤ Fintype.card V)
    (hp : p.IsCycleOn (Set.univ : Set V)) (x : V) : p x ≠ p⁻¹ x := by
  classical
  intro h
  have hp' : p.IsCycleOn ((Finset.univ : Finset V) : Set V) := by simpa using hp
  have h2 : (p ^ 2) x = x := by
    rw [pow_two, Equiv.Perm.mul_apply, h, self_inv]
  have h4 := (hp'.pow_apply_eq (Finset.mem_univ x)).1 h2
  rw [Finset.card_univ] at h4
  have := Nat.le_of_dvd (by norm_num) h4
  omega

/-- Stong's theorem for the product with a single even cycle -/
theorem cycleCase_even :
    ∀ (m t : ℕ) (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V),
      3 ≤ m → 3 ≤ t → Even m →
      HamDecomp.HasHamiltonDecomp H t →
      HamDecomp.HasHamiltonDecomp (boxProd (cycleGraph m) H) (t + 1) := by
  intro m t V _ _ H hm ht he h
  rw [Nat.even_iff] at he
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have h3 : 3 ≤ Fintype.card V := card_ge (by omega) h
  have pd := (perm_iff H (s + 1) h3).1 h
  have hd := degree_bound h3 pd
  obtain ⟨π, hc, ha, hdis, hcov⟩ := pd
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨u⟩ := hne
  obtain ⟨τ', up, a, b, hτ, L⟩ := exists_layout (hc 0) (u := u) rfl (ha 0 u).ne
    (fun j : Fin s => π j.succ) (fun j x => (ha _ x).ne') (by omega)
  let σ : Option (Fin s) → Equiv.Perm V := fun o => o.elim (π 0) τ'
  let idx : Option (Fin s) → Fin (s + 1) := fun o => o.elim 0 Fin.succ
  have idx_inj : ∀ o o', idx o = idx o' → o = o' := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd h.symm (Fin.succ_ne_zero j)
    · exact absurd h (Fin.succ_ne_zero i)
    · exact congrArg some (Fin.succ_injective _ h)
  have idx_surj : ∀ i, ∃ o, idx o = i := by
    intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some j, rfl⟩
  have hσ : ∀ o, σ o = π (idx o) ∨ σ o = (π (idx o))⁻¹ := by
    rintro (_ | j)
    · exact Or.inl rfl
    · exact hτ j
  have key := product_decomp (σ := σ) (H := H) (by omega) he L ?_ ?_ ?_ ?_
  · refine (perm_iff _ _ ?_).2 key
    rw [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  · intro o
    rcases hσ o with h' | h' <;> rw [h']
    · exact hc _
    · exact (hc _).inv
  · intro x y
    have back : ∀ i z, H.Adj z ((π i)⁻¹ z) := by
      intro i z
      have := ha i ((π i)⁻¹ z)
      rw [self_inv] at this
      exact this.symm
    constructor
    · intro hxy
      obtain ⟨i, z, hz⟩ := hcov s(x, y) hxy
      obtain ⟨o, rfl⟩ := idx_surj i
      refine ⟨o, ?_⟩
      rcases Sym2.eq_iff.1 hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hσ o with h' | h' <;> rw [h']
      · exact Or.inl rfl
      · exact Or.inr (by rw [inv_inv])
      · exact Or.inr (inv_self _ _).symm
      · exact Or.inl (inv_self _ _).symm
    · rintro ⟨o, h' | h'⟩ <;> rcases hσ o with h2 | h2 <;> rw [h', h2]
      · exact ha _ _
      · exact back _ _
      · exact back _ _
      · rw [inv_inv]; exact ha _ _
  · intro o o' hoo x
    have hi : idx o ≠ idx o' := fun h' => hoo (idx_inj _ _ h')
    have d1 := hdis _ _ hi x
    have d2 := hdis _ _ hi.symm x
    have d3 : (π (idx o'))⁻¹ x ≠ (π (idx o))⁻¹ x := by
      intro h'
      refine (hdis _ _ hi ((π (idx o))⁻¹ x)).1 ?_
      rw [self_inv, ← h', self_inv]
    rcases hσ o with h1 | h1 <;> rcases hσ o' with h2 | h2 <;> rw [h1, h2]
    · exact d1
    · exact ⟨d2.2.symm, d3⟩
    · rw [inv_inv]; exact ⟨d1.2, d1.1⟩
    · rw [inv_inv]; exact ⟨d3, d2.2.symm⟩
  · intro o x
    rcases hσ o with h1 | h1 <;> rw [h1]
    · exact sq_ne h3 (hc _) x
    · rw [inv_inv]; exact (sq_ne h3 (hc _) x).symm

end HamDecomp.StongEven
