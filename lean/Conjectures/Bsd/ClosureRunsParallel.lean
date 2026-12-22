import Mathlib

theorem Conjectures.Bsd.ClosureRunsParallel : (by classical exact ∀ {P : Type*} (D : P → P → ℝ) (seg : P → P → ℝ → P), (∀ x y : P, 0 ≤ D x y) → (∀ x y : P, D x y = 0 ↔ x = y) → (∀ x y : P, D x y = D y x) → (∀ (x y z : P) (t : ℝ), 0 ≤ t → t ≤ 1 → D (seg x y t) z ≤ (1 - t) * D x z + t * D y z - t * (1 - t) * D x y) → ∀ (f g : ℝ → P) (k k' M : ℝ), (∀ s t : ℝ, D (f s) (f t) = (s - t) ^ 2 * k) → (∀ s t : ℝ, D (g s) (g t) = (s - t) ^ 2 * k') → (∀ t : ℝ, D (f t) (g t) ≤ M) → ∀ a b : ℝ, D (f a) (g a) = D (f b) (g b)) := by
  intro P D seg nonneg eq0 symm hc f g k l M hf hg hub a b
  let mid (x y) := seg x y (1/2)
  have cn (x y z) : 4*D (mid x y) z ≤ 2*D x z + 2*D y z - D x y := by
    unfold mid
    linarith only [hc x y z (1/2) (by norm_num) (by norm_num)]
  have quad (x y z w) :
      D x z + D y w ≤ D x y + D z y + D x w + D z w := by
    have p := cn y w (mid x z)
    rw [symm y (mid x z), symm w (mid x z)] at p
    linarith only [cn x z y,cn x z w,p,nonneg (mid y w) (mid x z)]
  have center (h : ℝ → P) (r : ℝ) (hh : ∀ s t, D (h s) (h t) = (s-t)^2*r)
      (x y : ℝ) : mid (h x) (h y) = h ((x+y)/2) := by
    apply (eq0 ..).mp
    apply le_antisymm _ (nonneg ..)
    have h' := cn (h x) (h y) (h ((x+y)/2))
    rw [hh,hh,hh] at h'
    linarith only [h']
  let A := fun x => D (f x) (g x)
  have convex (x y : ℝ) : 2*A ((x+y)/2) ≤ A x + A y := by
    have p := cn (f x) (f y) (mid (g x) (g y))
    rw [symm (f x) (mid _ _),symm (f y) (mid _ _)] at p
    have q := quad (f x) (f y) (g y) (g x)
    rw [symm (g y) (f y),symm (g y) (g x)] at q
    have r := cn (g x) (g y) (f x)
    have s := cn (g x) (g y) (f y)
    rw [symm (g x) (f x),symm (g y) (f x)] at r
    rw [symm (g x) (f y),symm (g y) (f y)] at s
    unfold A
    rw [← center f k hf,← center g l hg]
    linarith only [p,q,r,s]
  have le (v w : ℝ) : A v ≤ A w := by
    by_contra! h
    have rise (n : ℕ) : ∃ x, A v + n*(A v-A w) ≤ A x := by
      induction n with
      | zero => exact ⟨v,by simp⟩
      | succ n ih =>
        obtain ⟨x,hx⟩ := ih
        refine ⟨2*x-w,?_⟩
        have hm := convex (2*x-w) w
        rw [show (2*x-w+w)/2 = x by ring] at hm
        push_cast
        linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr h.le)]
    obtain ⟨n,hn⟩ := exists_nat_gt ((M-A v)/(A v-A w))
    obtain ⟨x,hx⟩ := rise n
    linarith only [hx,show A x ≤ M from hub x,(div_lt_iff₀ (sub_pos.mpr h)).mp hn]
  exact le_antisymm (le a b) (le b a)
