import Mathlib
import Conjectures.PerfectFactorsSixtyFour.PerfectOneFactorization

/-!
从主线已经核验的 K₆₄ 完美一因子分解中，取第 0 个匹配作为锚，
删去其中一条边的两端。其余每个匹配保留原来的接法，
所以所有三元组可以同时取两个方向位为 false。
-/
namespace Anchor64
open scoped Classical
noncomputable section

private abbrev X := Fin 31 × Bool
private abbrev Y := X ⊕ Bool
private def flip (x : X) : X := (x.1, !x.2)
private def anchor : Y → Y
  | .inl x => .inl (flip x)
  | .inr t => .inr (!t)

-- 以每条边的较小端点作为代表。
private def reps {V : Type} [LinearOrder V] (g : V → V) := {x : V // x < g x}

private def pairEquiv {V : Type} [LinearOrder V] (g : V → V)
    (hg : Function.Involutive g) (hn : ∀ x, g x ≠ x) : (reps g × Bool) ≃ V where
  toFun p := if p.2 then g p.1.val else p.1.val
  invFun x := if h : x < g x then (⟨x,h⟩,false)
    else (⟨g x, by rw [hg x]; exact lt_of_le_of_ne (le_of_not_gt h) (hn x)⟩,true)
  left_inv := by
    rintro ⟨⟨x,hx⟩,b⟩
    cases b
    · simp [hx]
    · simp [hg x, not_lt_of_ge hx.le]
  right_inv := by
    intro x
    by_cases h : x < g x <;> simp [h, hg x]

private theorem anchor_equiv (g : Fin 64 → Fin 64) (hg : Function.Involutive g)
    (hn : ∀ x, g x ≠ x) :
    ∃ e : Y ≃ Fin 64, ∀ v, e (anchor v) = g (e v) := by
  let E := pairEquiv g hg hn
  let : Fintype (reps g) := inferInstanceAs (Fintype {x : Fin 64 // x < g x})
  have hc := Fintype.card_congr E
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hc
  let r : Option (Fin 31) ≃ reps g := Fintype.equivOfCardEq (by
    rw [Fintype.card_option, Fintype.card_fin]; omega)
  let split : Y ≃ (Option (Fin 31) × Bool) :=
    { toFun := Sum.elim (fun x => (some x.1,x.2)) (fun b => (none,b))
      invFun := fun p => match p.1 with
        | none => Sum.inr p.2
        | some i => Sum.inl (i,p.2)
      left_inv := by rintro (⟨i,b⟩|b) <;> rfl
      right_inv := by rintro ⟨(_|i),b⟩ <;> rfl }
  refine ⟨(split.trans (r.prodCongr (Equiv.refl Bool))).trans E, ?_⟩
  rintro (⟨i,b⟩|b) <;> cases b <;> simp [E, split, anchor, flip, pairEquiv, hg _]

-- 在无不动点的匹配上，沿边不变的自然数权重总和为偶数。
private theorem even_sum {V : Type} [LinearOrder V] [Fintype V] (g : V → V)
    (hg : Function.Involutive g) (hn : ∀ x, g x ≠ x) (c : V → ℕ)
    (hc : ∀ x, c (g x) = c x) : Even (∑ v, c v) := by
  let : Fintype (reps g) := inferInstanceAs (Fintype {x : V // x < g x})
  let E := pairEquiv g hg hn
  rw [← Equiv.sum_comp E c, Fintype.sum_prod_type]
  refine ⟨∑ x : reps g, c x.val, ?_⟩
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp [E, pairEquiv, hc]


-- 删点后，将原来与两极相接的顶点改作不动点。
private theorem cut (g : Y → Y) (hg : Function.Involutive g)
    (hn : ∀ x, g x ≠ x) (ha : ∀ x, g x ≠ anchor x) :
    ∃ (f : X → X) (p : Bool → X),
      (Function.Involutive f ∧ Function.Injective p ∧
        ∀ x, f x = x ↔ x = p false ∨ x = p true) ∧
      (∀ c : Y → Bool, (∀ x, c (.inl (f x)) = c (.inl x)) →
        (∀ t, c (.inr t) = c (.inl (p t))) → ∀ y, c (g y) = c y) := by
  have h (t : Bool) : ∃ x : X, g (.inr t) = .inl x := by
    cases he : g (.inr t) with
    | inl x => exact ⟨x,rfl⟩
    | inr b =>
      have h1 := hn (.inr t)
      have h2 := ha (.inr t)
      cases t <;> cases b <;> simp_all [anchor]
  choose p hp using h
  have hback (t : Bool) : g (.inl (p t)) = .inr t := by rw [← hp, hg]
  have fp (x : X) (t : Bool) : g (.inl x) = .inr t ↔ x = p t := by
    constructor
    · intro he
      exact Sum.inl.inj (hg.injective (he.trans (hback t).symm))
    · rintro rfl; exact hback t
  let f (x : X) := Sum.elim id (fun _ => x) (g (.inl x))
  refine ⟨f,p,⟨?_,?_,?_⟩,?_⟩
  · intro x
    cases he : g (.inl x) with
    | inl y =>
      have hy : g (.inl y) = .inl x := by rw [← he, hg]
      simp [f, he, hy]
    | inr t => simp [f, he]
  · intro s t hst
    exact Sum.inr.inj (hg.injective (by rw [hp, hp, hst]))
  · intro x
    constructor
    · intro hx
      cases he : g (.inl x) with
      | inl y =>
        have hy : y = x := by simpa [f, he] using hx
        exact (hn (.inl x) (by rw [he, hy])).elim
      | inr t =>
        have ht := (fp x t).mp he
        cases t
        · exact Or.inl ht
        · exact Or.inr ht
    · rintro (rfl|rfl) <;> simp [f, hback]
  · intro c hc ht y
    cases y with
    | inr t => rw [hp, ht]
    | inl x =>
      cases he : g (.inl x) with
      | inl z => simpa [f, he] using hc x
      | inr t => rw [ht, (fp x t).mp he]

private theorem endpoints (e : Y ≃ Fin 64) (g : Fin 64 → Fin 64)
    (hg : Function.Involutive g) (hn : ∀ x, g x ≠ x) (c : Y → Bool)
    (hi : ∀ y, c (e.symm (g (e y))) = c y)
    (ha : ∀ x, c (.inl (flip x)) = c (.inl x)) :
    c (.inr false) = c (.inr true) := by
  let w (y : Y) := (c y).toNat
  have ht : Even (∑ y, w y) := by
    rw [← Equiv.sum_comp e.symm w]
    apply even_sum g hg hn
    intro x
    have h := hi (e.symm x)
    rw [e.apply_symm_apply] at h
    exact congrArg Bool.toNat h
  have hx : Even (∑ x : X, w (.inl x)) := by
    rw [Fintype.sum_prod_type]
    refine ⟨∑ i : Fin 31, w (.inl (i,false)), ?_⟩
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hi' : c (.inl (i,true)) = c (.inl (i,false)) := ha (i,false)
    simp [w, hi']
  rw [Fintype.sum_sum_type, Fintype.sum_bool] at ht
  obtain ⟨m,hm⟩ := ht
  obtain ⟨n,hn'⟩ := hx
  rw [hn'] at hm
  unfold w at hm
  cases h0 : c (.inr false) <;> cases h1 : c (.inr true) <;>
    simp [h0,h1] at hm ⊢ <;> omega

end
end Anchor64
open Anchor64
theorem Conjectures.PerfectFactorsSixtyFour.TripleRestorableAnchorPaths : (by
    classical
    exact
      let X := Fin 31 × Bool
      let A : X → X := fun x => (x.1, Bool.not x.2)
      ∃ (f : Fin 62 → X → X) (p : Fin 62 → Bool → X),
        let shape : Prop :=
          ∀ i : Fin 62, Function.Involutive (f i) ∧ Function.Injective (p i) ∧
            (∀ x : X, f i x = x ↔ (x = p i false ∨ x = p i true))
        let row := fun (i : Fin 62) (b : Bool) (c : (X ⊕ Bool) → Bool) =>
          (∀ x : X, c (.inl (f i x)) = c (.inl x)) ∧
          (∀ t : Bool, c (.inr t) = c (.inl (p i (if b = true then Bool.not t else t))))
        let joined := fun (i : Fin 62) (b : Bool) (j : Fin 62) (e : Bool) =>
          ∀ c : (X ⊕ Bool) → Bool, row i b c → row j e c → ∀ u v, c u = c v
        let D := fun (i j : Fin 62) (d : Bool) => joined i false j d
        let paths : Prop :=
          ∀ (i : Fin 62) (c : X → Bool),
            (∀ x, c (A x) = c x) → (∀ x, c (f i x) = c x) → ∀ a b, c a = c b
        shape ∧ paths ∧
        ∀ i j k : Fin 62, i ≠ j → i ≠ k → j ≠ k →
          ∃ x y : Bool, D i j x ∧ D i k y ∧ D j k (if y = true then Bool.not x else x)) := by
  classical
  obtain ⟨m,hM,hU,hC⟩ := Conjectures.PerfectFactorsSixtyFour.PerfectOneFactorization
  obtain ⟨e,he⟩ := anchor_equiv (m 0) (hM 0).1 (hM 0).2
  let g (i : Fin 63) (v : Y) := e.symm (m i (e v))
  have hg (i) : Function.Involutive (g i) := by
    intro v
    simp only [g, Equiv.apply_symm_apply, (hM i).1 _, Equiv.symm_apply_apply]
  have hn (i) (v) : g i v ≠ v := by
    intro h
    exact (hM i).2 (e v) (by simpa [g] using congrArg e h)
  have h0 (v) : g 0 v = anchor v := by simp [g, ← he]
  have ha (i : Fin 62) (v) : g i.succ v ≠ anchor v := by
    intro h
    rw [← h0] at h
    have heq : m i.succ (e v) = m 0 (e v) := e.symm.injective h
    exact i.succ_ne_zero ((hU (e v) (m 0 (e v)) (Ne.symm ((hM 0).2 _))).unique heq rfl)
  have conn (i j : Fin 63) (hij : i ≠ j) (c : Y → Bool)
      (hi : ∀ v, c (g i v) = c v) (hj : ∀ v, c (g j v) = c v)
      (a b : Y) : c a = c b := by
    have H := hC i j hij (fun x => c (e.symm x))
      (fun x => by simpa [g] using hi (e.symm x))
      (fun x => by simpa [g] using hj (e.symm x)) (e a) (e b)
    simpa using H
  choose f p hf using fun i : Fin 62 => cut (g i.succ) (hg _) (hn _) (ha i)
  intro _ _
  refine ⟨f,p,?_⟩
  intro shape row joined D paths
  refine ⟨fun i => (hf i).1,?_,?_⟩
  · intro i c hA hi a b
    let C : Y → Bool := Sum.elim c (fun t => c (p i t))
    have hi' : ∀ y, C (g i.succ y) = C y := (hf i).2 C hi (fun _ => rfl)
    have heq := endpoints e (m i.succ) (hM _).1 (hM _).2 C hi' hA
    have hA' (v) : C (g 0 v) = C v := by
      rw [h0]
      rcases v with x|t
      · exact hA x
      · cases t
        · exact heq.symm
        · exact heq
    exact conn _ _ i.succ_ne_zero C hi' hA' (.inl a) (.inl b)
  · have hd (i j : Fin 62) (hij : i ≠ j) : D i j false := by
      intro c hi hj
      exact conn i.succ j.succ (fun h => hij (Fin.succ_injective _ h)) c
        ((hf i).2 c hi.1 hi.2) ((hf j).2 c hj.1 hj.2)
    intro i j k hij hik hjk
    exact ⟨false,false,hd i j hij,hd i k hik,hd j k hjk⟩
