import Conjectures.Erdos.P1174.StarDefs
import Conjectures.Erdos.P1174.HistBase

/- Real histories chosen along an uncountable well-order. -/
namespace E1174.HistTree

variable {A : Type} [LinearOrder A]

def Good (u : A → ℕ) (a : A) : Prop := ∀ k, {x | x < a ∧ u x = k}.Finite

def initial (u : A → ℕ) (a : A) (ha : Good u a) : H A where
  d := a
  f := trunc u a
  zero _ hx := ite_eq_right hx
  finite k := (ha k).subset (by
    rintro x ⟨hx,he⟩
    exact ⟨hx,(trunc_lt u hx).symm.trans he⟩)

theorem initial_lt (u : A → ℕ) (a : A) (ha : Good u a) (x : A) (hx : x < a) :
    (initial u a ha).f x = u x := trunc_lt u hx

theorem initial_r (u : A → ℕ) {a b : A} (ha : Good u a) (hb : Good u b) (lt : a < b) :
    r (initial u a ha) (initial u b hb) :=
  ⟨lt,fun _ hx => (trunc_lt u hx).trans (trunc_lt u (hx.trans lt)).symm⟩

variable [WellFoundedLT A]

theorem nonemptyH [Nonempty A] : Nonempty (H A) := by
  obtain ⟨d,_,least⟩ := wellFounded_lt.has_min (Set.univ : Set A) Set.univ_nonempty
  refine ⟨initial (fun _ => 0) d (fun k => Set.finite_empty.subset ?_)⟩
  rintro x ⟨hx,_⟩
  exact (least x (Set.mem_univ x) hx).elim

/-- Read the color of the unique history agreeing with the recursion so far.
    Once a fiber becomes infinite the values can be chosen arbitrarily. -/
theorem realize (f : H A → ℕ) :
    ∃ u : A → ℕ, ∀ h : H A, (∀ x, x < h.d → h.f x = u x) → u h.d = f h := by
  classical
  let P (d : A) (prev : ∀ x : A, x < d → ℕ) (h : H A) :=
    h.d = d ∧ ∀ x (hx : x < d), h.f x = prev x hx
  let step (d : A) (prev : ∀ x : A, x < d → ℕ) :=
    if e : ∃ h, P d prev h then f (Classical.choose e) else 0
  let u := wellFounded_lt.fix (C := fun _ : A => ℕ) step
  refine ⟨u,?_⟩
  intro h hh
  let prev := fun (x : A) (_ : x < h.d) => u x
  have e : ∃ t, P h.d prev t := ⟨h,rfl,hh⟩
  have eq : h = Classical.choose e := by
    obtain ⟨hd,he⟩ := Classical.choose_spec e
    exact eq_of_agree hd.symm (fun x hx => (hh x hx).trans (he x hx).symm)
  have unroll : u h.d = step h.d prev := WellFounded.fix_eq wellFounded_lt step h.d
  exact unroll.trans ((dite_eq_left e).trans (congrArg f eq.symm))

/-- At the first initial segment with an infinite fiber, all earlier
    endpoints are legal. If there is no such segment use the whole order. -/
theorem infiniteGood [Uncountable A] (u : A → ℕ) :
    ∃ k, {x | Good u x ∧ u x = k}.Infinite := by
  classical
  by_cases bad : ∃ a, ¬ Good u a
  · obtain ⟨a,ha,least⟩ := wellFounded_lt.has_min {x | ¬ Good u x} bad
    obtain ⟨k,hk⟩ := Classical.not_forall.mp ha
    refine ⟨k,Set.Infinite.mono ?_ hk⟩
    rintro x ⟨hx,he⟩
    exact ⟨Classical.byContradiction fun h => least x h hx,he⟩
  · have all (x : A) : Good u x := Classical.byContradiction fun h => bad ⟨x,h⟩
    by_contra none
    apply Set.not_countable_univ (α := A)
    have ct (k : ℕ) : {x | Good u x ∧ u x = k}.Countable := by
      have fin : {x | Good u x ∧ u x = k}.Finite := Classical.byContradiction fun h => none ⟨k,h⟩
      exact fin.countable
    refine (Set.countable_iUnion ct).mono ?_
    intro x _
    exact Set.mem_iUnion.mpr ⟨u x,all x,rfl⟩

theorem repeatColor [Uncountable A] (f : H A → ℕ) :
    ∃ (s : ℕ → H A) (c : ℕ),
      (∀ n m : ℕ, n < m → r (s n) (s m)) ∧
      (∀ n, f (s n) = c) ∧ (∀ n t, r t (s n) → tag (s n) t = f t) := by
  obtain ⟨u,hu⟩ := realize f
  obtain ⟨k,hk⟩ := infiniteGood u
  let S := {x | Good u x ∧ u x = k}
  have : Infinite S := hk.to_subtype
  obtain ⟨b,inc | dec⟩ := Infinite.exists_strictMono_or_strictAnti S
  · let s (n : ℕ) := initial u (b n).1 (b n).2.1
    have agree (n : ℕ) : ∀ x, x < (s n).d → (s n).f x = u x :=
      initial_lt u _ (b n).2.1
    refine ⟨s,k,fun _ _ lt => initial_r u _ _ (inc lt),?_,?_⟩
    · intro n
      exact (hu (s n) (agree n)).symm.trans (b n).2.2
    · intro n t ht
      exact (agree n _ ht.1).trans (hu t fun x hx =>
        (ht.2 x hx).trans (agree n x (hx.trans ht.1)))
  · exact (not_strictAnti_of_wellFoundedLT b dec).elim

end E1174.HistTree
