import Mathlib

namespace BsdBenesAux

private def toggle {X : Type*} (z : X → Bool) : Equiv.Perm (X × Bool) where
  toFun u := (u.1, z u.1 ^^ u.2)
  invFun u := (u.1, z u.1 ^^ u.2)
  left_inv u := by
    ext
    · rfl
    · simp
  right_inv u := by
    ext
    · rfl
    · simp

private lemma toggle_mul_self {X : Type*} (z : X → Bool) : toggle z * toggle z = 1 := by
  ext u
  · rfl
  · simp [toggle]

private lemma pairing {X : Type*} [Fintype X] [DecidableEq X] (p : Equiv.Perm (X × Bool)) :
    ∃ l r : X → Bool, ∀ u : X × Bool, (toggle r (p (toggle l u))).2 = u.2 := by
  classical
  let near : X → Finset X := fun x => Finset.univ.image (fun b : Bool => (p (x, b)).1)
  have hhall : ∀ s : Finset X, s.card ≤ (s.biUnion near).card := by
    intro s
    have hsub : (s ×ˢ (Finset.univ : Finset Bool)).image p ⊆
        (s.biUnion near) ×ˢ (Finset.univ : Finset Bool) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      rcases Finset.mem_product.mp hu with ⟨hu1, _⟩
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
      refine Finset.mem_biUnion.mpr ⟨u.1, hu1, ?_⟩
      exact Finset.mem_image.mpr ⟨u.2, Finset.mem_univ _, by cases u; rfl⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ p.injective, Finset.card_product, Finset.card_product] at hcard
    have hb : (Finset.univ : Finset Bool).card = 2 := by decide
    rw [hb] at hcard
    omega
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective near).mp hhall
  let g : Equiv.Perm X := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hg_mem : ∀ x : X, ∃ b : Bool, (p (x, b)).1 = g x := by
    intro x
    have hm : g x ∈ near x := hf_mem x
    rcases Finset.mem_image.mp hm with ⟨b, _, hb⟩
    exact ⟨b, hb⟩
  choose l hl using hg_mem
  let r : X → Bool := fun y => (p (g.symm y, l (g.symm y))).2
  refine ⟨l, r, ?_⟩
  let core : Equiv.Perm (X × Bool) := toggle r * p * toggle l
  have hfalse : ∀ x : X, core (x, false) = (g x, false) := by
    intro x
    have h1 : toggle l (x, false) = (x, l x) := by
      ext <;> simp [toggle]
    have h2 : p (x, l x) = (g x, r (g x)) := by
      ext
      · exact hl x
      · simp [r]
    change toggle r (p (toggle l (x, false))) = (g x, false)
    rw [h1, h2]
    ext <;> simp [toggle]
  intro u
  rcases u with ⟨x, b⟩
  cases b with
  | false =>
    change (core (x, false)).2 = false
    rw [hfalse x]
  | true =>
    change (core (x, true)).2 = true
    by_contra hne
    have hf2 : (core (x, true)).2 = false := by cases h : (core (x, true)).2 <;> simp_all
    let y : X := (core (x, true)).1
    have heq : core (x, true) = core (g.symm y, false) := by
      rw [hfalse (g.symm y), g.apply_symm_apply]
      exact Prod.ext rfl hf2
    have hpair := core.injective heq
    have : true = false := congrArg Prod.snd hpair
    exact Bool.noConfusion this

private def Layer {n : ℕ} (g : Equiv.Perm (Fin n → Bool)) : Prop :=
  ∃ z : Fin n → Bool, ∀ x : Fin n → Bool, g x = x ∨ g x = (fun i : Fin n => z i ^^ x i)

private lemma layer_of_agree {n : ℕ} (k : Fin n) (g : Equiv.Perm (Fin n → Bool))
    (h : ∀ x i, i ≠ k → g x i = x i) : Layer g := by
  refine ⟨fun i => decide (i = k), fun x => ?_⟩
  by_cases hx : g x k = x k
  · left
    funext i
    by_cases hi : i = k
    · subst hi; exact hx
    · exact h x i hi
  · right
    funext i
    by_cases hi : i = k
    · subst hi
      simp only [decide_true, Bool.true_xor]
      cases h1 : g x i <;> cases h2 : x i <;> simp_all
    · simp only [decide_eq_false hi, Bool.false_xor]
      exact h x i hi

private def splitEquiv {n : ℕ} (k : Fin n) :
    (Fin n → Bool) ≃ ({j : Fin n // j ≠ k} → Bool) × Bool where
  toFun x := (fun j => x j.1, x k)
  invFun u := fun i => if h : i = k then u.2 else u.1 ⟨i, h⟩
  left_inv x := by
    funext i
    by_cases h : i = k
    · subst h; simp
    · simp [h]
  right_inv u := by
    ext j
    · simp [j.2]
    · simp

private lemma benes_ind (n : ℕ) :
    ∀ (k : ℕ), k ≤ n → ∀ (p : Equiv.Perm (Fin n → Bool)),
      (∀ (x : Fin n → Bool) (i : Fin n), k ≤ i.val → p x i = x i) →
      ∃ a : ℕ → Equiv.Perm (Fin n → Bool),
        a 0 = 1 ∧ a (2 * k) = p ∧
        ∀ j < 2 * k, ∃ g : Equiv.Perm (Fin n → Bool), Layer g ∧ a (j + 1) = g * a j := by
  intro k
  induction k with
  | zero =>
    intro _ p hp
    have hp1 : p = 1 := by
      ext x i
      exact hp x i (Nat.zero_le _)
    refine ⟨fun _ => 1, rfl, hp1.symm, fun j hj => by omega⟩
  | succ k ih =>
    intro hk p hp
    let kFin : Fin n := ⟨k, by omega⟩
    let e := splitEquiv kFin
    obtain ⟨l, r, hlr⟩ := pairing (e.permCongr p)
    let L : Equiv.Perm (Fin n → Bool) := e.symm.permCongr (toggle l)
    let R : Equiv.Perm (Fin n → Bool) := e.symm.permCongr (toggle r)
    have hL_act : ∀ x, e (L x) = toggle l (e x) := by
      intro x
      simp [L, Equiv.permCongr_apply]
    have hR_act : ∀ x, e (R x) = toggle r (e x) := by
      intro x
      simp [R, Equiv.permCongr_apply]
    have hL_sq : L * L = 1 := by
      refine Equiv.ext fun x => e.injective ?_
      change e (L (L x)) = e x
      rw [hL_act, hL_act]
      exact congrArg (fun q : Equiv.Perm _ => q (e x)) (toggle_mul_self l)
    have hR_sq : R * R = 1 := by
      refine Equiv.ext fun x => e.injective ?_
      change e (R (R x)) = e x
      rw [hR_act, hR_act]
      exact congrArg (fun q : Equiv.Perm _ => q (e x)) (toggle_mul_self r)
    have hL_agree : ∀ x i, i ≠ kFin → L x i = x i := by
      intro x i hi
      have h1 := congrArg (fun u => u.1 ⟨i, hi⟩) (hL_act x)
      simpa [e, splitEquiv, toggle] using h1
    have hR_agree : ∀ x i, i ≠ kFin → R x i = x i := by
      intro x i hi
      have h1 := congrArg (fun u => u.1 ⟨i, hi⟩) (hR_act x)
      simpa [e, splitEquiv, toggle] using h1
    have hLayerL : Layer L := layer_of_agree kFin L hL_agree
    have hLayerR : Layer R := layer_of_agree kFin R hR_agree
    let p' : Equiv.Perm (Fin n → Bool) := R * p * L
    have hp' : ∀ (x : Fin n → Bool) (i : Fin n), k ≤ i.val → p' x i = x i := by
      intro x i hi
      by_cases hik : i = kFin
      · subst hik
        change (e (R (p (L x)))).2 = (e x).2
        rw [hR_act]
        have hpe : e (p (L x)) = (e.permCongr p) (e (L x)) := by
          simp [Equiv.permCongr_apply]
        rw [hpe, hL_act]
        exact hlr (e x)
      · have hgt : k + 1 ≤ i.val := by
          have hne : i.val ≠ k := fun h => hik (Fin.ext h)
          omega
        change R (p (L x)) i = x i
        rw [hR_agree _ i hik, hp _ i hgt, hL_agree _ i hik]
    obtain ⟨a', ha'0, ha'end, ha'step⟩ := ih (by omega) p' hp'
    let a : ℕ → Equiv.Perm (Fin n → Bool) := fun j =>
      if j = 0 then 1
      else if j ≤ 2 * k + 1 then a' (j - 1) * L
      else p
    refine ⟨a, by simp [a], ?_, ?_⟩
    · simp only [a]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · intro j hj
      by_cases hj0 : j = 0
      · subst hj0
        refine ⟨L, hLayerL, ?_⟩
        simp only [a, Nat.zero_add, one_ne_zero, ↓reduceIte, ha'0, one_mul, mul_one]
        rw [ite_eq_left (by omega)]
      · by_cases hjm : j < 2 * k + 1
        · obtain ⟨g', hg'L, hg'eq⟩ := ha'step (j - 1) (by omega)
          refine ⟨g', hg'L, ?_⟩
          have h1 : a (j + 1) = a' j * L := by
            simp only [a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            rw [ite_eq_left (by omega)]
            simp
          have h2 : a j = a' (j - 1) * L := by
            simp only [a, hj0, ↓reduceIte]
            rw [ite_eq_left (by omega)]
          have h3 : a' j = a' (j - 1 + 1) := congrArg a' (by omega)
          rw [h1, h2, h3, hg'eq, mul_assoc]
        · have hj_eq : j = 2 * k + 1 := by omega
          subst hj_eq
          refine ⟨R, hLayerR, ?_⟩
          have h1 : a (2 * k + 1 + 1) = p := by
            simp only [a]
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          have h2 : a (2 * k + 1) = a' (2 * k) * L := by
            simp only [a]
            rw [ite_eq_right (by omega), ite_eq_left (by omega)]
            simp
          rw [h1, h2, ha'end]
          dsimp only [p']
          calc
            p = 1 * p * 1 := by simp
            _ = (R * R) * p * (L * L) := by rw [hR_sq, hL_sq]
            _ = R * (R * p * L * L) := by group

end BsdBenesAux

theorem Conjectures.Bsd.ClosureBenesPath : (by classical exact ∀ (n k : ℕ) (hk : k ≤ n) (p : Equiv.Perm (Fin n → Bool)), (∀ (x : Fin n → Bool) (i : Fin n), k ≤ i.val → p x i = x i) → ∃ a : ℕ → Equiv.Perm (Fin n → Bool), a 0 = 1 ∧ a (2 * k) = p ∧ ∀ j < 2 * k, ∃ g : Equiv.Perm (Fin n → Bool), (∃ z : Fin n → Bool, ∀ x : Fin n → Bool, g x = x ∨ g x = (fun i : Fin n => z i ^^ x i)) ∧ a (j + 1) = g * a j) := by
  exact BsdBenesAux.benes_ind
