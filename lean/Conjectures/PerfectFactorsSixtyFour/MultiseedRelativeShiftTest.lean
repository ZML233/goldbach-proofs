import Mathlib

theorem Conjectures.PerfectFactorsSixtyFour.MultiseedRelativeShiftTest : (by
  classical
  exact ∀ (p r : ℕ) [NeZero p] (V : Type) [Fintype V]
    (T : ZMod p → Equiv.Perm V) (seed : Fin r → V → V),
    let row := fun (idx : Fin r) (shift : ZMod p) (vertex : V) =>
      T shift (seed idx ((T shift).symm vertex))
    let joined := fun first second : V → V => ∀ color : V → Bool,
      (∀ vertex, color (first vertex) = color vertex) →
      (∀ vertex, color (second vertex) = color vertex) →
      ∀ left right, color left = color right
    (∀ vertex, T 0 vertex = vertex) →
    (∀ first second vertex, T (first + second) vertex = T first (T second vertex)) →
    (∀ idx, Function.Involutive (seed idx) ∧ ∀ vertex, seed idx vertex ≠ vertex) →
    ((∀ (first second : Fin r) (left right : ZMod p),
       (first ≠ second ∨ left ≠ right) →
       joined (row first left) (row second right)) ↔
     ((∀ (idx : Fin r) (shift : ZMod p),
         1 ≤ shift.val → shift.val ≤ p / 2 → joined (seed idx) (row idx shift)) ∧
      (∀ (first second : Fin r), first < second →
         ∀ shift : ZMod p, joined (seed first) (row second shift))))) := by
  intro p r _ V _ T seed row joined h0 hadd _
  have zero (i : Fin r) : row i 0 = seed i := by
    funext x
    change T 0 (seed i ((T 0).symm x)) = seed i x
    rw [h0, show (T 0).symm x = x from (T 0).symm_apply_eq.mpr (h0 x).symm]
  constructor
  · intro h
    simp_rw [← zero]
    constructor
    · intro i s h1 _
      exact h i i 0 s (.inr (Ne.symm (ZMod.val_pos.mp h1)))
    intro i j hij s
    exact h i j 0 s (.inl hij.ne)
  rintro ⟨hs,hp⟩
  have move (i : Fin r) (a b : ZMod p) (x : V) :
      row i b (T a x) = T a (row i (b-a) x) := by
    have he (y : V) : T b y = T a (T (b-a) y) := by
      rw [← hadd, add_sub_cancel]
    have hi : (T b).symm (T a x) = (T (b-a)).symm x := by
      apply (T b).injective
      rw [Equiv.apply_symm_apply, he, Equiv.apply_symm_apply]
    dsimp only [row]
    rw [hi,he]
  have shift (i j : Fin r) (a b : ZMod p)
      (h : joined (seed i) (row j (b-a))) : joined (row i a) (row j b) := by
    intro c h1 h2 x y
    have l (v : V) : c (T a (seed i v)) = c (T a v) := by
      have u := h1 (T a v)
      rwa [move,sub_self,zero] at u
    have m (v : V) : c (T a (row j (b-a) v)) = c (T a v) := by
      rw [← move,h2]
    simpa using h (fun z => c (T a z)) l m ((T a).symm x) ((T a).symm y)
  have rev (f g : V → V) (h : joined g f) : joined f g := fun c p q => h c q p
  intro i j a b h
  rcases lt_trichotomy i j with e | e | e
  · exact shift i j a b (hp i j e _)
  · subst j
    have ne : a ≠ b := h.resolve_left (not_not.mpr rfl)
    have pn := ZMod.val_pos.mpr (sub_ne_zero.mpr ne.symm)
    by_cases le : (b-a).val ≤ p/2
    · exact shift i i a b (hs i _ pn le)
    haveI : NeZero (b-a) := ⟨sub_ne_zero.mpr ne.symm⟩
    have hneg := ZMod.val_neg_of_ne_zero (b-a)
    rw [neg_sub] at hneg
    exact rev _ _ (shift i i b a (hs i _ (ZMod.val_pos.mpr (sub_ne_zero.mpr ne)) (by omega)))
  exact rev _ _ (shift j i b a (hp j i e _))
