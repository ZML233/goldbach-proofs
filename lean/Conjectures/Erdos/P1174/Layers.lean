import Mathlib

/- A forward family of stars suffices for the second assertion of Erdős 1174.
   Inspired by the layered construction in Conjectures.Erdos.P595
   (Toktatop, Apache-2.0, https://github.com/Toktatop/erdos-595).
   Here adjacency also requires agreement of the past queries. -/
namespace E1174

variable {I X : Type} [LinearOrder I]

def Small (hit : I → X → I → Prop) : Prop :=
  ∀ S : Set I, (∀ i ∈ S, ∃ a : X, ∀ j ∈ S, i < j → hit i a j) → S.Countable

def Forcing (hit : I → X → I → Prop) : Prop :=
  ∀ g : I → X → I → ℕ, ∃ (s : ℕ → I) (a : ℕ → X) (k : ℕ),
    StrictMono s ∧ ∀ n m : ℕ, n < m → hit (s n) (a n) (s m) ∧ g (s n) (a n) (s m) = k

abbrev Table (X : Type) (i : I) (D : ∀ j, j < i → Type) :=
  ∀ j (h : j < i), (D j h → X) → ℕ

def Rich (X A B : Type) :=
  ∀ f : (B → X) → A, ∃ d : B, ∃ w : A, ∀ a : X, ∃ F, f F = w ∧ F d = a

theorem diagonal (X A : Type) : Rich X A A := by
  classical
  intro f
  by_contra bad
  have miss (d : A) : ∃ a : X, ¬ ∃ F, f F = d ∧ F d = a :=
    Classical.not_forall.mp (fun h => bad ⟨d,d,h⟩)
  let F : A → X := fun d => Classical.choose (miss d)
  exact Classical.choose_spec (miss (f F)) ⟨F,rfl,rfl⟩

theorem spaces (X : Type) (hw : WellFounded ((· < ·) : I → I → Prop)) :
    ∃ D : I → Type, ∀ i, Rich X (Table X i (fun j _ => D j)) (D i) := by
  let step : ∀ i : I, (∀ j, j < i → Type) → Type := Table X
  let D : I → Type := hw.fix step
  refine ⟨D, ?_⟩
  intro i
  have unroll : D i = Table X i (fun j _ => D j) := WellFounded.fix_eq hw step i
  rw [unroll]
  exact diagonal _ _

structure Vertex (X : Type) (D : I → Type) where
  level : I
  past : ∀ j, j < level → D j
  mask : D level → X

variable {D : I → Type} (hit : I → X → I → Prop)

def Arc (x y : Vertex X D) : Prop :=
  ∃ h : x.level < y.level, hit x.level (x.mask (y.past x.level h)) y.level ∧
    ∀ i (l : i < x.level), y.past i (l.trans h) = x.past i l

def graph (D : I → Type) : SimpleGraph (Vertex X D) where
  Adj x y := Arc hit x y ∨ Arc hit y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro x h
    have hn : ¬ Arc hit x x := fun ⟨lt,_⟩ => (lt_irrefl _ lt)
    exact h.elim hn hn⟩

theorem arc_of_lt {S : Set (Vertex X D)} (hs : (graph hit D).IsClique S)
    {x y : Vertex X D} (hx : x ∈ S) (hy : y ∈ S) (lt : x.level < y.level) :
    Arc hit x y := by
  have ne : x ≠ y := fun h => lt.ne (congrArg Vertex.level h)
  rcases hs hx hy ne with a|⟨l,_⟩
  · exact a
  · exact (lt_asymm lt l).elim

theorem one_level {S : Set (Vertex X D)} (hs : (graph hit D).IsClique S) :
    Set.InjOn Vertex.level S := by
  intro x hx y hy eq
  by_contra ne
  rcases hs hx hy ne with ⟨h,_⟩|⟨h,_⟩
  · exact h.ne eq
  · exact h.ne eq.symm

theorem past_eq {S : Set (Vertex X D)} (hs : (graph hit D).IsClique S)
    {x y : Vertex X D} (hx : x ∈ S) (hy : y ∈ S)
    {i : I} (ix : i < x.level) (iy : i < y.level) :
    x.past i ix = y.past i iy := by
  rcases lt_trichotomy x.level y.level with l|e|l
  · obtain ⟨_,_,hp⟩ := arc_of_lt hit hs hx hy l
    exact (hp i ix).symm
  · have h := one_level hit hs hx hy e
    subst y
    rfl
  · obtain ⟨_,_,hp⟩ := arc_of_lt hit hs hy hx l
    exact hp i iy

theorem small_graph [Nonempty X] (small : Small hit) (S : Set (Vertex X D))
    (hs : (graph hit D).IsClique S) : S.Countable := by
  apply Set.countable_of_injective_of_countable_image (one_level hit hs)
  apply small
  rintro _ ⟨x,hx,rfl⟩
  by_cases ex : ∃ y ∈ S, x.level < y.level
  · obtain ⟨y,hy,l⟩ := ex
    refine ⟨x.mask (y.past x.level l), ?_⟩
    rintro _ ⟨z,hz,rfl⟩ lz
    obtain ⟨_,hh,_⟩ := arc_of_lt hit hs hx hz lz
    rw [past_eq hit hs hy hz l lz]
    exact hh
  · refine ⟨Classical.choice (inferInstance : Nonempty X), ?_⟩
    rintro _ ⟨y,hy,rfl⟩ l
    exact (ex ⟨y,hy,l⟩).elim


abbrev Query (D : I → Type) (i : I) := ∀ j, j < i → D j
abbrev Values (X : Type) (D : I → Type) (i : I) := Table X i (fun j _ => D j)

def report (color : Sym2 (Vertex X D) → ℕ) (i : I)
    (p : Query D i) (F : D i → X) : Values X D i :=
  fun j h M => color s(⟨j,fun k t => p k (t.trans h),M⟩,⟨i,p,F⟩)

theorem stabilize (hw : WellFounded ((· < ·) : I → I → Prop))
    (rich : ∀ i, Rich X (Values X D i) (D i)) (color : Sym2 (Vertex X D) → ℕ) :
    ∃ (d : ∀ i, D i) (v : ∀ i, Values X D i) (M : ∀ i, X → D i → X),
      ∀ i a, report color i (fun k _ => d k) (M i a) = v i ∧ M i a (d i) = a := by
  classical
  let step (i : I) (p : Query D i) := Classical.choose (rich i (report color i p))
  let d : ∀ i, D i := hw.fix step
  have can (i : I) : ∃ t : Values X D i, ∀ a, ∃ F,
      report color i (fun k _ => d k) F = t ∧ F (d i) = a := by
    have e : d i = step i (fun k _ => d k) := WellFounded.fix_eq hw step i
    rw [e]
    exact Classical.choose_spec (rich i (report color i (fun k _ => d k)))
  choose v M h using can
  exact ⟨d,v,M,h⟩

theorem force_graph (hw : WellFounded ((· < ·) : I → I → Prop))
    (rich : ∀ i, Rich X (Values X D i) (D i)) (large : Forcing hit)
    (color : Sym2 (Vertex X D) → ℕ) :
    ∃ S : Set (Vertex X D), (graph hit D).IsClique S ∧ S.Infinite ∧
      ∃ k : ℕ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → color s(x, y) = k := by
  classical
  obtain ⟨d,v,M,ok⟩ := stabilize hw rich color
  let g : I → X → I → ℕ := fun i x j => if h : i < j then v j i h (M i x) else 0
  obtain ⟨p,a,c,inc,good⟩ := large g
  let u (n : ℕ) : Vertex X D := ⟨p n,fun i _ => d i,M (p n) (a n)⟩
  have inj : Function.Injective u := by
    intro n m e
    exact inc.injective (congrArg Vertex.level e)
  have arc (n m : ℕ) (h : n < m) : Arc hit (u n) (u m) := by
    refine ⟨inc h, ?_, fun _ _ => rfl⟩
    change hit (p n) (M (p n) (a n) (d (p n))) (p m)
    rw [(ok _ _).2]
    exact (good n m h).1
  have eq (n m : ℕ) (h : n < m) : color s(u n, u m) = c := by
    have hm := congrFun (congrFun (congrFun (ok (p m) (a m)).1 (p n)) (inc h))
      (M (p n) (a n))
    refine hm.trans ?_
    have hc := (good n m h).2
    simpa only [g, dite_eq_left (inc h)] using hc
  refine ⟨Set.range u,?_,Set.infinite_range_of_injective inj,c,?_⟩
  · rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩ ne
    rcases lt_or_gt_of_ne (fun h : n = m => ne (congrArg u h)) with lt|lt
    · exact .inl (arc n m lt)
    · exact .inr (arc m n lt)
  · rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩ ne
    rcases lt_or_gt_of_ne (fun h : n = m => ne (congrArg u h)) with lt|lt
    · exact eq n m lt
    · rw [Sym2.eq_swap]
      exact eq m n lt

theorem forward [Nonempty X] (hw : WellFounded ((· < ·) : I → I → Prop))
    (small : Small hit) (large : Forcing hit) :
    ∃ (V : Type) (G : SimpleGraph V), (∀ S : Set V, G.IsClique S → S.Countable) ∧
      ∀ c : Sym2 V → ℕ, ∃ S : Set V, G.IsClique S ∧ S.Infinite ∧
        ∃ k : ℕ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x, y) = k := by
  obtain ⟨D,hr⟩ := spaces X hw
  exact ⟨Vertex X D,graph hit D,small_graph hit small,force_graph hit hw hr large⟩

end E1174
