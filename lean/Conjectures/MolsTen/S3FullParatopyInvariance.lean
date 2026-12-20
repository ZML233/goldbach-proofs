import Mathlib

theorem Conjectures.MolsTen.S3FullParatopyInvariance : (by
  classical
  let Label : Type := Fin 10
  let Axis : Type := Fin 3
  let Point : Type := Label × Label
  let Levels : Type := Axis → Point → Label
  let IsArray : Levels → Prop := fun L =>
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
    (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))
  let HasBlock3 : Levels → Prop := fun L =>
    ∀ p : Point, ((((L 0 p).val < 3 ∧ (L 1 p).val < 3) → (L 2 p).val < 3) ∧
      (((L 0 p).val < 3 ∧ (L 2 p).val < 3) → (L 1 p).val < 3) ∧
      (((L 1 p).val < 3 ∧ (L 2 p).val < 3) → (L 0 p).val < 3))
  let Blk3 : Levels → Finset Point := fun L =>
    Finset.univ.filter (fun p : Point => (L 0 p).val < 3 ∧ (L 1 p).val < 3 ∧ (L 2 p).val < 3)
  let Far3 : Levels → Finset Point := fun L =>
    Finset.univ.filter (fun p : Point => 3 ≤ (L 0 p).val ∧ 3 ≤ (L 1 p).val ∧ 3 ≤ (L 2 p).val)
  let coord : Bool → Equiv.Perm Label → Equiv.Perm Label → Point → Point :=
    fun sw τB τC p => if sw then (τB p.2, τC p.1) else (τB p.1, τC p.2)
  let fullParatopy : Levels → Equiv.Perm Axis → (Axis → Equiv.Perm Label) →
      Equiv.Perm Label → Equiv.Perm Label → Bool → Levels :=
    fun L σ π τB τC sw a p => π a (L (σ a) (coord sw τB τC p))
  exact (∀ (L : Levels) (σ : Equiv.Perm Axis) (π : Axis → Equiv.Perm Label)
      (τB τC : Equiv.Perm Label) (sw : Bool),
    (IsArray L → IsArray (fullParatopy L σ π τB τC sw)) ∧
    ((∀ a : Axis, ∀ v : Label, (((π a v).val < 3) ↔ (v.val < 3))) →
      (HasBlock3 L → HasBlock3 (fullParatopy L σ π τB τC sw)) ∧
      (Blk3 (fullParatopy L σ π τB τC sw)).card = (Blk3 L).card ∧
      (∀ p : Point, ((p ∈ Far3 (fullParatopy L σ π τB τC sw)) ↔ (coord sw τB τC p ∈ Far3 L)))))) := by
  classical
  dsimp only
  intro L σ π τB τC sw
  let f : Fin 10 × Fin 10 → Fin 10 × Fin 10 := fun p =>
    if sw then (τB p.2, τC p.1) else (τB p.1, τC p.2)
  have hf : Function.Bijective f := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun p => if sw then (τC.symm p.2, τB.symm p.1) else (τB.symm p.1, τC.symm p.2), ?_, ?_⟩
    · intro p
      cases sw <;> simp [f]
    · intro p
      cases sw <;> simp [f]
  constructor
  · rintro ⟨hB,hC,hA⟩
    have row (a : Fin 3) := (τB.symm.bijective.prodMap (π a).bijective).comp
      ((hB (σ a)).comp hf)
    have col (a : Fin 3) := (τC.symm.bijective.prodMap (π a).bijective).comp
      ((hC (σ a)).comp hf)
    refine ⟨fun a => ?_, fun a => ?_, fun a b h => ?_⟩
    · cases sw
      · simpa [Function.comp_def, Prod.map, f] using row a
      · simpa [Function.comp_def, Prod.map, f] using col a
    · cases sw
      · simpa [Function.comp_def, Prod.map, f] using col a
      · simpa [Function.comp_def, Prod.map, f] using row a
    · exact ((π a).bijective.prodMap (π b).bijective).comp
        ((hA (σ a) (σ b) (σ.injective.ne h)).comp hf)
  intro small
  have perm (P : Fin 3 → Prop) :
      (P (σ 0) ∧ P (σ 1) ∧ P (σ 2)) ↔ (P 0 ∧ P 1 ∧ P 2) := by
    have three (Q : Fin 3 → Prop) : (∀ i, Q i) ↔ (Q 0 ∧ Q 1 ∧ Q 2) := by
      refine ⟨fun h => ⟨h 0,h 1,h 2⟩, fun h i => ?_⟩
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    exact (three (fun i => P (σ i))).symm.trans
      (σ.surjective.forall.symm.trans (three P))
  refine ⟨?_, ?_, ?_⟩
  · intro block p
    have grow (a b : Fin 3) (hab : a ≠ b) (ha : (L a (f p)).val < 3)
        (hb : (L b (f p)).val < 3) : ∀ c, (L c (f p)).val < 3 := by
      have h := block (f p)
      intro c
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first | exact absurd rfl hab | exact ha | exact hb |
          exact h.1 ⟨ha,hb⟩ | exact h.1 ⟨hb,ha⟩ |
          exact h.2.1 ⟨ha,hb⟩ | exact h.2.1 ⟨hb,ha⟩ |
          exact h.2.2 ⟨ha,hb⟩ | exact h.2.2 ⟨hb,ha⟩
    simp only [small]
    exact ⟨fun h => grow (σ 0) (σ 1) (σ.injective.ne (by decide)) h.1 h.2 (σ 2),
      fun h => grow (σ 0) (σ 2) (σ.injective.ne (by decide)) h.1 h.2 (σ 1),
      fun h => grow (σ 1) (σ 2) (σ.injective.ne (by decide)) h.1 h.2 (σ 0)⟩
  · refine Finset.card_bij (fun p _ => f p) ?_ (fun _ _ _ _ h => hf.1 h) ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, small] at hp ⊢
      exact (perm (fun a => (L a (f p)).val < 3)).mp hp
    · intro q hq
      obtain ⟨p,rfl⟩ := hf.2 q
      refine ⟨p, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, small] at hq ⊢
      exact (perm (fun a => (L a (f p)).val < 3)).mpr hq
  · intro p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← not_lt, small]
    exact perm (fun a => ¬ (L a (f p)).val < 3)
