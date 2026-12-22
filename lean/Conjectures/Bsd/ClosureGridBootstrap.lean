import Mathlib

noncomputable section

namespace GridBootstrapLocal

open scoped Classical

variable {J : Type*} {t b : ℝ}

abbrev Grid (J : Type*) := J → Fin 3

private def L : Fin 3 := 0
private def R : Fin 3 := 1
private def M : Fin 3 := 2

private def coord (t : ℝ) (k : Fin 3) : ℝ :=
  if k = 0 then 0 else if k = 1 then 1 else t

private lemma coord_mem {t : ℝ} (ht : t ∈ Set.Icc 0 1) (k : Fin 3) : coord t k ∈ Set.Icc 0 1 := by
  fin_cases k <;> simp [coord, ht]

private def shave (t : ℝ) (f : Grid J → ℝ) (j : J) (c : ℝ) (k : Fin 3) (z : Grid J) : ℝ :=
  min (f z) (f (Function.update z j k) + (coord t (z j) - coord t k) * c)

private def pt (s : Finset J) (k : Fin 3) (j : J) : Fin 3 := if j ∈ s then k else M

private def avg (t : ℝ) (s : Finset J) (f : Grid J → ℝ) :=
  (1-t) * f (pt s L) + t * f (pt s R)

private lemma choose_shave (ht : t ∈ Set.Ioo 0 1) (s : Finset J) (j : J) (hj : j ∉ s)
    (f : Grid J → ℝ) :
    ∃ c, avg t s (shave t f j c L) ≤ (avg t s f + avg t (insert j s) f) / 2 ∧
      avg t s (shave t f j c R) ≤ (avg t s f + avg t (insert j s) f) / 2 := by
  have a := ht.1
  have b := sub_pos.mpr ht.2
  let h := (avg t s f - avg t (insert j s) f) / 2
  let c := ((1-t) * (f (pt s L) - f (pt (insert j s) L)) - h) / ((1-t)*t)
  have eqn : c * ((1-t)*t) = _ := div_mul_cancel₀ _ (mul_pos b a).ne'
  dsimp only [h, avg] at eqn
  have l k : shave t f j c k (pt s k) ≤ f (pt (insert j s) k) + (t-coord t k)*c := by
    have e : Function.update (pt s k) j k = pt (insert j s) k := by
      funext i
      by_cases hi : i = j
      · subst i; simp [pt]
      simp [pt, hi]
    rw [shave, e, show coord t (pt s k j) = t by simp [pt,hj,coord,M]]
    exact min_le_right ..
  have r k z : shave t f j c k z ≤ f z := min_le_left ..
  refine ⟨c, ?_, ?_⟩
  · unfold avg
    have l' := l L
    have r' := r L (pt s R)
    simp [L, R, M, coord] at eqn l' r' ⊢
    linarith only [eqn, mul_le_mul_of_nonneg_left l' b.le,
      mul_le_mul_of_nonneg_left r' a.le]
  · unfold avg
    have l' := l R
    have r' := r R (pt s L)
    simp [L, R, M, coord] at eqn l' r' ⊢
    linarith only [eqn, mul_le_mul_of_nonneg_left l' a.le,
      mul_le_mul_of_nonneg_left r' b.le]

lemma bootstrap [Fintype J] (ht : t ∈ Set.Ioo 0 1)
    (Good : (Grid J → ℝ) → Prop)
    (base : ∀ f, f (fun _ : J => M) < b → Good f)
    (split : ∀ f j c, Good (shave t f j c L) → Good (shave t f j c R) → Good f)
    (f : Grid J → ℝ)
    (hf : (1-t) * f (fun _ : J => L) + t * f (fun _ : J => R) < b) :
    Good f := by
  suffices aux : ∀ s f, ¬Good f → b ≤ avg t s f by
    by_contra hd
    refine hf.not_ge ?_
    have p (k) : pt Finset.univ k = (fun _ : J => k) := by ext; simp [pt]
    simpa only [avg, p] using aux Finset.univ f hd
  clear hf f
  intro s
  induction s using Finset.induction with
  | empty =>
    intro f hf
    have p (k) : pt ∅ k = (fun _ : J => M) := by ext; simp [pt]
    simpa [avg, p, ← add_mul] using le_of_not_gt (mt (base f) hf)
  | @insert j s hj ih =>
    intro f hf
    let A := avg t s '' {g | ¬ Good g ∧ g ≤ f}
    have hn : A.Nonempty := ⟨_,f, ⟨hf,le_rfl⟩, rfl⟩
    have low : ∀ x ∈ A, b ≤ x := by rintro _ ⟨g,hg,rfl⟩; exact ih g hg.1
    suffices 2 * sInf A - avg t (insert j s) f ≤ sInf A by
      linarith [le_csInf hn low]
    apply le_csInf hn
    rintro _ ⟨g,⟨ng,hg⟩,rfl⟩
    obtain ⟨c,hL,hR⟩ := choose_shave ht s j hj g
    have bound (k) (nk : ¬Good (shave t g j c k)) : sInf A ≤ avg t s (shave t g j c k) :=
      csInf_le ⟨b, fun _ => low _⟩ ⟨_, ⟨nk, fun z => le_trans (min_le_left ..) (hg z)⟩, rfl⟩
    have mono : avg t (insert j s) g ≤ avg t (insert j s) f := by
      have hmonoL := mul_le_mul_of_nonneg_left (hg (pt (insert j s) L))
        (sub_nonneg.mpr ht.2.le)
      have hmonoR := mul_le_mul_of_nonneg_left (hg (pt (insert j s) R)) ht.1.le
      unfold avg
      linarith only [hmonoL, hmonoR]
    by_cases h : Good (shave t g j c L)
    · linarith only [hR,mono,bound R (mt (split g j c h) ng)]
    · linarith only [hL,mono,bound L h]

end GridBootstrapLocal

open GridBootstrapLocal

theorem Conjectures.Bsd.ClosureGridBootstrap : (by classical exact ∀ {J : Type*} [Fintype J] {t b : ℝ}, t ∈ Set.Ioo 0 1 → let coord : Fin 3 → ℝ := fun k => if k = 0 then 0 else if k = 1 then 1 else t; let shave : ((J → Fin 3) → ℝ) → J → ℝ → Fin 3 → (J → Fin 3) → ℝ := fun f j c k z => min (f z) (f (fun i : J => if i = j then k else z i) + (coord (z j) - coord k) * c); ∀ (Good : ((J → Fin 3) → ℝ) → Prop), (∀ f : (J → Fin 3) → ℝ, f (fun _ : J => (2 : Fin 3)) < b → Good f) → (∀ (f : (J → Fin 3) → ℝ) (j : J) (c : ℝ), Good (shave f j c 0) → Good (shave f j c 1) → Good f) → ∀ f : (J → Fin 3) → ℝ, (1 - t) * f (fun _ : J => (0 : Fin 3)) + t * f (fun _ : J => (1 : Fin 3)) < b → Good f) := by
  classical
  intro J instF t b ht
  dsimp
  intro Good base split f hf
  simpa [GridBootstrapLocal.coord, GridBootstrapLocal.shave, GridBootstrapLocal.L,
    GridBootstrapLocal.R, GridBootstrapLocal.M] using
    (GridBootstrapLocal.bootstrap (J := J) (t := t) (b := b) ht Good
      (by simpa [GridBootstrapLocal.M] using base)
      (by
        intro g j c h0 h1
        apply split g j c
        · let inline0 : (J → Fin 3) → ℝ := fun z => min (g z)
            (g (fun i : J => if i = j then (0 : Fin 3) else z i) +
              ((if z j = 0 then 0 else if z j = 1 then 1 else t) - 0) * c)
          change Good inline0
          have eq0 : inline0 = GridBootstrapLocal.shave t g j c GridBootstrapLocal.L := by
            funext z
            unfold inline0 GridBootstrapLocal.shave
            have hz : Function.update z j GridBootstrapLocal.L =
                (fun i : J => if i = j then (0 : Fin 3) else z i) := by
              funext i
              by_cases hi : i = j
              · subst i; simp [GridBootstrapLocal.L]
              · simp [hi]
            rw [hz]
            simp [GridBootstrapLocal.L, GridBootstrapLocal.coord]
          rw [eq0]
          exact h0
        · let inline1 : (J → Fin 3) → ℝ := fun z => min (g z)
            (g (fun i : J => if i = j then (1 : Fin 3) else z i) +
              ((if z j = 0 then 0 else if z j = 1 then 1 else t) - 1) * c)
          change Good inline1
          have eq1 : inline1 = GridBootstrapLocal.shave t g j c GridBootstrapLocal.R := by
            funext z
            unfold inline1 GridBootstrapLocal.shave
            have hz : Function.update z j GridBootstrapLocal.R =
                (fun i : J => if i = j then (1 : Fin 3) else z i) := by
              funext i
              by_cases hi : i = j
              · subst i; simp [GridBootstrapLocal.R]
              · simp [hi]
            rw [hz]
            simp [GridBootstrapLocal.R, GridBootstrapLocal.coord]
          rw [eq1]
          exact h1)
      f (by simpa [GridBootstrapLocal.L, GridBootstrapLocal.R] using hf))
