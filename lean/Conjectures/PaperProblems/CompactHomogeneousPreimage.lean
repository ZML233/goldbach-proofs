import Mathlib

/-!
# A homogeneous compact preimage of an arbitrary compact Hausdorff space

The construction first treats nonempty totally separated compacta K. For a
marked p, use all the clopens avoiding p as tests, and binary strings indexed
by these tests as keys. At the first test where two strings differ, forbid
both coordinates from belonging to that test. A well-founded diagonal choice
forces some original coordinate to equal p in every configuration.

The extra coordinates are finite trees. The label at a vertex specifies its
key and unary prohibitions. Its children list the exceptions to its pairwise
constraints. Fixing an original coordinate replaces each incident constraint
by a unary prohibition or does nothing. Schroeder-Bernstein on pairs of lists
absorbs this change, keeping all other exceptions. Apply these permutations
recursively up the tree. The changed coordinate indexing is locally constant
at each vertex. Consequently the coordinate projection is a product projection
up to homeomorphism.

Take a product over the marks, then iterate this construction countably often.
To move one point of the tower to another, split their pointed factors in
alternating order, then exchange the adjacent coordinates. Finally use the
canonical continuous surjection from the ultrafilters on the underlying set.

The question is due to A. V. Arhangel'skii and E. van Douwen. The frozen goal
is adapted from Formal Conjectures, FormalConjectures/Paper/Homogenous.lean.
The idea of a diagonal choice among many coordinates was inspired by the
homogeneous compacta of large cellularity discussed in David R. MacIver's
Topology by Example, revision b4d66956a1fd14652cf3bf6fdfe169134fb5f9fc,
Spaces/HomogeneousCellularity/Extensions.lean (Apache-2.0).
The finite exception trees, product decomposition and proof below are
developed here directly in Mathlib.
-/

open Set Function Topology
namespace HomogLift
noncomputable section
open Classical

variable {I J K : Type}

def Hit (R : I → I → Prop) (U : I → Set K) (z : (I → Bool) → K) :=
  ∀ (a b : I → Bool) (i : I), (∀ j, R j i → a j = b j) → a i ≠ b i →
    z a ∈ U i → z b ∈ U i → False

theorem hit {R : I → I → Prop} (wf : WellFounded R) {U : I → Set K} {p : K}
    (hU : ∀ x, x ≠ p → ∃ i, x ∈ U i) {z : (I → Bool) → K} (hz : Hit R U z) :
    ∃ a, z a = p := by
  let step := fun (i : I) (f : ∀ j, R j i → Bool) =>
    decide (∃ b : I → Bool, (∀ j (hj : R j i), b j = f j hj) ∧ b i = false ∧ z b ∈ U i)
  let a : I → Bool := wf.fix step
  refine ⟨a, ?_⟩
  by_contra hne
  obtain ⟨i,hi⟩ := hU (z a) hne
  have ha : a i = true ↔ ∃ b : I → Bool, (∀ j, R j i → b j = a j) ∧ b i = false ∧ z b ∈ U i := by
    conv_lhs => lhs; unfold a; rw [wf.fix_eq]
    simp only [step, decide_eq_true_eq, a]
  have ht : a i = true := by
    cases he : a i with
    | false => exact (Bool.false_ne_true (he.symm.trans (ha.mpr ⟨a,fun _ _ => rfl,he,hi⟩))).elim
    | true => rfl
  obtain ⟨b,hb,he,hu⟩ := ha.mp ht
  exact hz b a i hb (by rw [ht,he]; decide) hu hi


/-- Vertices remember finitely many unary restrictions and finitely many
    exceptions to the ordinary edge relation, themselves vertices. -/
inductive V (I J : Type) where
  | node (j : J) (mask : List I) (kids : List (V I J))

def V.key : V I J → J | node j _ _ => j
def V.ban : V I J → List I | node _ b _ => b
def V.sub : V I J → List (V I J) | node _ _ l => l

def orig (j : J) : V I J := .node j [] []
abbrev Row (I J : Type) := List I × List (V I J)

def spec (r : V I J) (i : I) (a b : Row I J) : Prop :=
  ((∀ z, z ≠ r → (z ∈ a.2 ↔ z ∈ b.2))) ∧
  (∀ k, k ∈ a.1 ↔ k ∈ b.1 ∨ (r ∉ b.2 ∧ k = i))

theorem switch_exists (r : V I J) (i : I) :
    ∃ h : Row I J → Row I J, Bijective h ∧ ∀ a, spec r i a (h a) := by
  let f : Row I J → Row I J := fun a => (a.1,r :: a.2)
  let g : Row I J → Row I J := fun b => (if r ∈ b.2 then b.1 else i::b.1,b.2)
  have hf : Injective f := by
    rintro ⟨a,l⟩ ⟨b,m⟩ h
    simp [f] at h
    exact Prod.ext h.1 h.2
  have hg : Injective g := by
    rintro ⟨a,l⟩ ⟨b,m⟩ h
    have hl : l = m := congr_arg Prod.snd h
    subst m
    by_cases hh : r ∈ l <;> simpa [g,hh] using h
  apply Embedding.schroeder_bernstein_of_rel hf hg (spec r i)
  · exact fun a => ⟨fun z hz => by simp [f,hz],fun k => by simp [f]⟩
  · intro b
    exact ⟨fun _ _ => Iff.rfl,fun k => by by_cases hh : r ∈ b.2 <;> simp [g,hh,or_comm]⟩

def switch (r : V I J) (i : I) : Row I J → Row I J := (switch_exists r i).choose
def perm (r : V I J) (i : I) (active : Prop) : Row I J → Row I J :=
  if active then switch r i else id

def rotate (r : J) (c : J → J → I) (a : J → Prop) : V I J → V I J
  | .node j b l =>
    let d := perm (orig r) (c r j) (a j) (b,l.map (rotate r c a))
    .node j d.1 d.2

theorem V.ind {P : V I J → Prop}
    (h : ∀ j b l, (∀ w ∈ l, P w) → P (.node j b l)) :
    ∀ v, P v := by
  refine V.rec (motive_2 := fun l => ∀ w ∈ l, P w) h (by simp) ?_
  intro w l hw hl v hv
  rcases List.mem_cons.mp hv with he|he
  · exact he.symm ▸ hw
  · exact hl v he

theorem perm_bij (r : V I J) (i : I) (b : Prop) : Bijective (perm r i b) := by
  unfold perm
  split
  · exact (switch_exists r i).choose_spec.1
  · exact bijective_id

theorem perm_rel (r : V I J) (i : I) (b : Prop) (d : Row I J) :
    (∀ w, w ≠ r → (w ∈ d.2 ↔ w ∈ (perm r i b d).2)) ∧
    (∀ k, k ∈ d.1 ↔ k ∈ (perm r i b d).1 ∨ (b ∧ r ∉ (perm r i b d).2 ∧ k = i)) := by
  by_cases h : b
  · simpa only [spec,perm,h,ite_true,true_and] using (show spec r i d (switch r i d)
      from (switch_exists r i).choose_spec.2 d)
  · simp [perm,h]

variable (r : J) (c : J → J → I) (a : J → Prop)

@[simp] theorem rotate_key (v : V I J) : (rotate r c a v).key = v.key := by
  cases v; rw [rotate]; rfl

theorem rotate_row (j : J) (b : List I) (l : List (V I J)) :
    ((rotate r c a (.node j b l)).ban, (rotate r c a (.node j b l)).sub) =
      perm (orig r) (c r j) (a j) (b,l.map (rotate r c a)) := by
  rw [rotate]; rfl

theorem inj_list {T : Type} (g : T → T) (l : List T)
    (h : ∀ v ∈ l, ∀ w, g v = g w → v = w) :
    ∀ m : List T, l.map g = m.map g → l = m := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rintro (_ | ⟨w,m⟩) e
    · simp at e
    simp only [List.map_cons,List.cons.injEq] at e
    rw [h v (by simp) w e.1, ih (fun u hu => h u (by simp [hu])) m e.2]

theorem rotate_inj : Injective (rotate r c a) := by
  suffices ∀ v w, rotate r c a v = rotate r c a w → v = w from fun _ _ => this _ _
  apply V.ind
  rintro j b l ih ⟨k,d,m⟩ e
  have hk : j = k := by
    have := congrArg V.key e
    rw [rotate_key, rotate_key] at this
    exact this
  subst k
  have h := congrArg (fun v => (V.ban v, V.sub v)) e
  rw [rotate_row,rotate_row] at h
  have h' := (perm_bij _ _ _).injective h
  have hb : b = d := congrArg Prod.fst h'
  have hl := inj_list (rotate r c a) l ih m (congrArg Prod.snd h')
  rw [hb,hl]

theorem sur_list {T : Type} (g : T → T) (l : List T)
    (h : ∀ v ∈ l, ∃ w, g w = v) :
    ∃ m, List.map g m = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons v l ih =>
    obtain ⟨w,hw⟩ := h v (by simp)
    obtain ⟨m,hm⟩ := ih (fun u hu => h u (by simp [hu]))
    exact ⟨w::m,by simp only [List.map_cons,hw,hm]⟩

theorem rotate_orig (hr : ¬a r) : rotate r c a (orig r) = orig r := by
  rw [orig,rotate]
  simp [perm,hr]

theorem rotate_surj (hr : ¬a r) : Surjective (rotate r c a) := by
  unfold Surjective
  apply V.ind
  intro j b l ih
  obtain ⟨⟨d,m⟩,he⟩ := (perm_bij (orig r) (c r j) (a j)).surjective (b,l)
  obtain ⟨s,hs⟩ : ∃ s, List.map (rotate r c a) s = m := by
    refine sur_list _ _ ?_
    intro w hw
    by_cases h : w = orig r
    · exact ⟨orig r,by rw [h,rotate_orig r c a hr]⟩
    have h' := (perm_rel (orig r) (c r j) (a j) (d,m)).1 w h
    rw [he] at h'
    exact ih w (h'.mp hw)
  refine ⟨.node j d s, ?_⟩
  rw [rotate,hs,he]


theorem rotate_links (hr : ¬ a r) (v w : V I J) (hw : w ≠ orig r) :
    rotate r c a w ∈ (rotate r c a v).sub ↔ w ∈ v.sub := by
  cases v with
  | node j b l =>
    have hn : rotate r c a w ≠ orig r := fun he =>
      hw (rotate_inj r c a (he.trans (rotate_orig r c a hr).symm))
    have h := (perm_rel (orig r) (c r j) (a j) (b,l.map (rotate r c a))).1 _ hn
    rw [← rotate_row] at h
    refine h.symm.trans ?_
    simp only [List.mem_map]
    exact ⟨fun ⟨u,hu,he⟩ => (rotate_inj r c a he) ▸ hu, fun h' => ⟨w,h',rfl⟩⟩

theorem rotate_unary (v : V I J) (k : I) :
    k ∈ v.ban ↔ k ∈ (rotate r c a v).ban ∨
      (a v.key ∧ orig r ∉ (rotate r c a v).sub ∧ k = c r v.key) := by
  cases v with
  | node j b l =>
    have h := (perm_rel (orig r) (c r j) (a j) (b,l.map (rotate r c a))).2 k
    rw [← rotate_row] at h
    exact h

theorem locally_rot [TopologicalSpace K] {d : K → J → Prop}
    (hd : ∀ j, IsClopen {x | d x j}) (v : V I J) (x : K) :
    ∀ᶠ y in 𝓝 x, rotate r c (d y) v = rotate r c (d x) v := by
  induction v using V.ind with
  | h j b l ih =>
    have ha : ∀ᶠ y in 𝓝 x, d y j = d x j := by
      by_cases hx : d x j
      · filter_upwards [(hd j).isOpen.mem_nhds hx] with y hy
        exact propext ⟨fun _ => hx, fun _ => hy⟩
      · filter_upwards [(hd j).compl.isOpen.mem_nhds hx] with y hy
        exact propext ⟨fun h => (hy h).elim, fun h => (hx h).elim⟩
    have hb : ∀ᶠ y in 𝓝 x, ∀ w ∈ l, rotate r c (d y) w = rotate r c (d x) w :=
      (Filter.eventually_all_finite (List.finite_toSet l)).mpr ih
    filter_upwards [ha,hb] with y hy h
    conv_lhs => rw [rotate]
    conv_rhs => rw [rotate]
    rw [hy,List.map_inj_left.mpr h]

structure Pattern (K I J : Type) [TopologicalSpace K] where
  p : K
  U : I → Set K
  cl : ∀ i, IsClopen (U i)
  miss : ∀ i, p ∉ U i
  c : J → J → I
  symm : ∀ j k, c j k = c k j
  diag : ∀ j, U (c j j) = ∅
  force : ∀ z : J → K, (∀ j k, z j ∈ U (c j k) → z k ∈ U (c j k) → False) → ∃ j, z j = p

variable [TopologicalSpace K] (d : Pattern K I J)

def Good (z : V I J → K) : Prop :=
  (∀ v i, i ∈ v.ban → z v ∉ d.U i) ∧
  (∀ v w, w ∉ v.sub → v ∉ w.sub →
    z v ∈ d.U (d.c v.key w.key) → z w ∈ d.U (d.c v.key w.key) → False)

theorem good_closed : IsClosed {z | Good d z} := by
  simp only [Good,Set.ofPred_and,Set.ofPred_forall]
  apply IsClosed.inter
  · iterate 3 apply isClosed_iInter; intro
    rename_i v i _
    exact ((d.cl i).preimage (continuous_apply v)).compl.isClosed
  · iterate 4 apply isClosed_iInter; intro
    rename_i v w _ _
    have hc := (d.cl (d.c v.key w.key)).isOpen
    have h := (hc.preimage (continuous_apply (A := fun _ : V I J => K) v)).inter
      (hc.preimage (continuous_apply (A := fun _ : V I J => K) w))
    convert h.isClosed_compl using 1
    ext z
    exact not_and.symm

abbrev Model := {z : V I J → K // Good d z}
abbrev Fibre (r : J) := {z : V I J → K // Good d z ∧ z (orig r) = d.p}

theorem good_const : Good d (fun _ => d.p) :=
  ⟨fun _ i _ => d.miss i,fun _ _ _ _ h => (d.miss _ h).elim⟩


theorem good_hit (z : Model d) : ∃ r, z.val (orig r) = d.p := by
  apply d.force (fun j => z.val (orig j))
  intro j k
  exact z.property.2 (orig j) (orig k) (by simp [orig,V.sub]) (by simp [orig,V.sub])

variable (r : J)

def active (x : K) (j : J) := x ∈ d.U (d.c r j)
theorem not_active (x : K) : ¬active d r x r := by simp [active,d.diag]
abbrev tr (x : K) := rotate r d.c (active d r x)

@[simp] theorem tr_r (x : K) : tr d r x (orig r) = orig r :=
  rotate_orig r d.c _ (not_active d r x)

theorem tr_bij (x : K) : Bijective (tr d r x) :=
  ⟨rotate_inj _ _ _, rotate_surj _ _ _ (not_active d r x)⟩

theorem transfer {x : K} {u z : V I J → K} (hz : z (orig r) = x)
    (hu : u (orig r) = d.p) (he : ∀ v, v ≠ orig r → u v = z (tr d r x v)) :
    Good d u ↔ Good d z := by
  have link (v w : V I J) (hw : w ≠ orig r) :
      tr d r x w ∈ (tr d r x v).sub ↔ w ∈ v.sub := rotate_links _ _ _ (not_active d r x) _ _ hw
  have key (v : V I J) : (tr d r x v).key = v.key := rotate_key _ _ _ _
  have unary (v : V I J) (k : I) : k ∈ v.ban ↔ k ∈ (tr d r x v).ban ∨
      (x ∈ d.U (d.c r v.key) ∧ orig r ∉ (tr d r x v).sub ∧ k = d.c r v.key) :=
    rotate_unary r d.c _ v k
  constructor
  · intro h
    have hr (w : V I J) (hw : w ≠ orig r)
        (hn : orig r ∉ w.sub) (h₁ : x ∈ d.U (d.c r w.key)) (h₂ : z w ∈ d.U (d.c r w.key)) : False := by
      obtain ⟨v,rfl⟩ := (tr_bij d r x).surjective w
      have hv : v ≠ orig r := fun e => hw (e ▸ tr_r d r x)
      rw [key] at h₁ h₂
      rw [← he v hv] at h₂
      exact h.1 v _ ((unary v _).mpr (.inr ⟨h₁,hn,rfl⟩)) h₂
    constructor
    · intro w i hi
      obtain ⟨v,rfl⟩ := (tr_bij d r x).surjective w
      by_cases hv : v = orig r
      · rw [hv,tr_r] at hi; simp [orig,V.ban] at hi
      · rw [← he v hv]
        exact h.1 v i ((unary v i).mpr (.inl hi))
    · intro w t ht hw hw' ht'
      by_cases hw0 : w = orig r
      · subst w
        rw [hz] at hw'
        by_cases ht0 : t = orig r
        · subst t; simp [orig,V.key,d.diag] at hw'
        · exact hr t ht0 hw hw' ht'
      by_cases ht0 : t = orig r
      · subst t
        rw [d.symm] at hw' ht'
        rw [hz] at ht'
        exact hr w hw0 ht ht' hw'
      obtain ⟨v,rfl⟩ := (tr_bij d r x).surjective w
      obtain ⟨s,rfl⟩ := (tr_bij d r x).surjective t
      have hv : v ≠ orig r := fun e => hw0 (e ▸ tr_r d r x)
      have hs : s ≠ orig r := fun e => ht0 (e ▸ tr_r d r x)
      rw [←he v hv,key,key] at hw'
      rw [←he s hs,key,key] at ht'
      exact h.2 v s (mt (link v s hs).mpr ht) (mt (link s v hv).mpr hw) hw' ht'
  · intro h
    constructor
    · intro v k hk
      by_cases hv : v = orig r
      · rw [hv,hu]; exact d.miss k
      rw [he v hv]
      rcases (unary v k).mp hk with hm|⟨ha,hn,rfl⟩
      · exact h.1 _ k hm
      · have hh := h.2 (orig r) (tr d r x v) (by simp [orig,V.sub]) hn
        rw [hz,key] at hh
        exact hh ha
    · intro v w hw hv hv' hw'
      have hv0 : v ≠ orig r := by
        intro e; rw [e,hu] at hv'; exact d.miss _ hv'
      have hw0 : w ≠ orig r := by
        intro e; rw [e,hu] at hw'; exact d.miss _ hw'
      have hh := h.2 (tr d r x v) (tr d r x w)
        (mt (link v w hw0).mp hw) (mt (link w v hv0).mp hv)
      rw [←he v hv0,←he w hw0,key,key] at hh
      exact hh hv' hw'


def sliceAt (z : Model d) : V I J → K :=
  fun v => if v = orig r then d.p else z.val (tr d r (z.val (orig r)) v)

def separate (z : Model d) : K × Fibre d r :=
  (z.val (orig r), ⟨sliceAt d r z,
    (transfer d r rfl (by simp [sliceAt]) (fun v hv => by simp [sliceAt,hv])).mpr z.property,
    by simp [sliceAt]⟩)

theorem separate_bij : Bijective (separate d r) := by
  constructor
  · intro z w h
    have h1 : z.val (orig r) = w.val (orig r) := congrArg Prod.fst h
    have h2 : sliceAt d r z = sliceAt d r w := congrArg (fun e => e.2.val) h
    apply Subtype.ext
    funext v
    obtain ⟨s,rfl⟩ := (tr_bij d r (z.val (orig r))).surjective v
    by_cases hs : s = orig r
    · rw [hs,tr_r,h1]
    · have hh := congrFun h2 s
      simp only [sliceAt,hs,ite_false,h1] at hh
      rw [h1]
      exact hh
  · rintro ⟨x,u⟩
    let e := Equiv.ofBijective _ (tr_bij d r x)
    let z := fun w => if w = orig r then x else u.val (e.symm w)
    have hz : z (orig r) = x := by simp [z]
    have h (v) (hv : v ≠ orig r) : u.val v = z (tr d r x v) := by
      have hn : tr d r x v ≠ orig r := fun he =>
        hv ((tr_bij d r x).injective (he.trans (tr_r d r x).symm))
      simp only [z,hn,ite_false]
      change _ = u.val (e.symm (e v))
      rw [e.symm_apply_apply]
    have hg := (transfer d r hz u.property.2 h).mp u.property.1
    refine ⟨⟨z,hg⟩,Prod.ext hz (Subtype.ext ?_)⟩
    change sliceAt d r ⟨z,hg⟩ = u.val
    funext v
    by_cases hv : v = orig r
    · subst v; simp [sliceAt,u.property.2]
    · simpa only [sliceAt,hv,ite_false,hz] using (h v hv).symm

theorem separate_continuous : Continuous (separate d r) := by
  have h (v : V I J) : Continuous (fun z : Model d => z.val v) :=
    (continuous_apply v).comp continuous_subtype_val
  refine (h (orig r)).prodMk (Continuous.subtype_mk ?_ _)
  apply continuous_pi
  intro v
  by_cases hv : v = orig r
  · simp only [sliceAt,hv,ite_true]; exact continuous_const
  simp only [sliceAt,hv,ite_false]
  rw [continuous_iff_continuousAt]
  intro z
  refine (h (tr d r (z.val (orig r)) v)).continuousAt.congr_of_eventuallyEq ?_
  have ha : ∀ j, IsClopen {x | active d r x j} := fun j => d.cl _
  filter_upwards [((h (orig r)).tendsto z).eventually
    (locally_rot r d.c ha v (z.val (orig r)))] with w hw
  exact congrArg w.val hw

def blockEquiv [CompactSpace K] [T2Space K] : Model d ≃ₜ K × Fibre d r := by
  letI : CompactSpace (Model d) := isCompact_iff_compactSpace.mp (good_closed d).isCompact
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (separate d r) (separate_bij d r)) (separate_continuous d r)


/-- Each test is a clopen set missing the target. -/
abbrev Test (p : K) := {s : Set K // IsClopen s ∧ p ∉ s}

def colour (p : K) (u v : Test p → Bool) : Test p :=
  if h : {i | u i ≠ v i}.Nonempty then
    (WellOrderingRel.isWellOrder.wf : WellFounded (@WellOrderingRel (Test p))).min _ h
  else ⟨∅,isClopen_empty,notMem_empty _⟩

theorem colour_symm (p : K) (u v : Test p → Bool) :
    colour p u v = colour p v u := by
  have he : {i | u i ≠ v i} = {i | v i ≠ u i} :=
    Set.ext fun _ => ne_comm
  unfold colour
  rw [he]

theorem colour_eq (p : K) (u v : Test p → Bool) (i : Test p)
    (h : ∀ j, WellOrderingRel j i → u j = v j) (hne : u i ≠ v i) : colour p u v = i := by
  let s := {j | u j ≠ v j}
  have hi : i ∈ s := hne
  have hn : s.Nonempty := ⟨i,hi⟩
  let W : WellFounded (@WellOrderingRel (Test p)) := WellOrderingRel.isWellOrder.wf
  let m := W.min s hn
  have hm : u m ≠ v m := W.min_mem s hn
  have hmi : m = i := by
    rcases trichotomous_of WellOrderingRel m i with h'|e|h'
    · exact (hm (h _ h')).elim
    · exact e
    · exact (W.not_lt_min s hi h').elim
  unfold colour
  rw [dite_eq_left hn]
  exact hmi

def design [TotallySeparatedSpace K] (p : K) : Pattern K (Test p) (Test p → Bool) where
  p := p
  U := Subtype.val
  cl i := i.property.1
  miss i := i.property.2
  c := colour p
  symm := colour_symm p
  diag := by
    intro u
    have h : ¬{i | u i ≠ u i}.Nonempty := fun ⟨_,hh⟩ => hh rfl
    simp only [colour,dite_eq_right h]
  force := by
    intro z hz
    apply hit (R := WellOrderingRel) WellOrderingRel.isWellOrder.wf (U := fun i : Test p => i.val)
    · intro x h
      obtain ⟨s,hs,hx,hp⟩ := totallySeparatedSpace_iff_exists_isClopen.mp
        (inferInstance : TotallySeparatedSpace K) h
      exact ⟨⟨s,hs,hp⟩,hx⟩
    · intro u v i h hne
      have hu := hz u v
      rw [colour_eq _ _ _ _ h hne] at hu
      exact hu


theorem total_prod {D : Type} {S : D → Type} [∀ j, TopologicalSpace (S j)]
    [∀ j, TotallySeparatedSpace (S j)] : TotallySeparatedSpace (∀ j, S j) := by
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro u v h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  obtain ⟨s,hs,hu,hv⟩ := totallySeparatedSpace_iff_exists_isClopen.mp
    (inferInstance : TotallySeparatedSpace (S j)) hj
  exact ⟨_, hs.preimage (continuous_apply j), hu, hv⟩

theorem total_model [TotallySeparatedSpace K] : TotallySeparatedSpace (Model d) := by
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro u v h
  obtain ⟨s,hs,hu,hv⟩ := totallySeparatedSpace_iff_exists_isClopen.mp
    (total_prod : TotallySeparatedSpace (V I J → K)) (fun he => h (Subtype.ext he))
  exact ⟨_,hs.preimage continuous_subtype_val,hu,hv⟩


structure Box where
  carrier : Type
  [top : TopologicalSpace carrier]
  [stone : TotallySeparatedSpace carrier]
  [compact : CompactSpace carrier]
  [inh : Nonempty carrier]

instance (B : Box) : TopologicalSpace B.carrier := B.top
instance (B : Box) : TotallySeparatedSpace B.carrier := B.stone
instance (B : Box) : CompactSpace B.carrier := B.compact
instance (B : Box) : Nonempty B.carrier := B.inh

instance : CoeSort Box Type := ⟨Box.carrier⟩

def raiseBox (B : Box) : Box where
  carrier := ∀ p : B, Model (design p)
  stone := by
    have : ∀ p : B, TotallySeparatedSpace (Model (design p)) := fun p => total_model _
    exact total_prod
  compact := by
    have : ∀ p : B, CompactSpace (Model (design p)) := fun p =>
      isCompact_iff_compactSpace.mp (good_closed (design p)).isCompact
    infer_instance
  inh := ⟨fun p => ⟨_,good_const (design p)⟩⟩



/-- Spaces with a specified point. -/
structure Piece where
  carrier : Type
  [top : TopologicalSpace carrier]
  pt : carrier

instance (A : Piece) : TopologicalSpace A.carrier := A.top
instance : CoeSort Piece Type := ⟨Piece.carrier⟩

def atPt (B : Box) (x : B) : Piece := {carrier := B, pt := x}
def join (A B : Piece) : Piece := {carrier := A × B, pt := (A.pt,B.pt)}
def nilPt : Piece := {carrier := Unit, pt := ()}
def same (A B : Piece) : Prop := ∃ e : A ≃ₜ B, e A.pt = B.pt

theorem factor (B : Box) (x : B) (z : raiseBox B) :
    ∃ F : Piece, same (atPt (raiseBox B) z) (join (atPt B x) F) := by
  let Y := fun p : B => Model (design p)
  let w : ∀ p, Y p := z
  obtain ⟨j,hj⟩ := good_hit (design x) (w x)
  let e₀ := Homeomorph.piSplitAt x Y
  let e₁ := Homeomorph.prodCongr (blockEquiv (design x) j)
    (Homeomorph.refl ((p : {p : B // p ≠ x}) → Y p.val))
  let e := (e₀.trans e₁).trans (Homeomorph.prodAssoc _ _ _)
  let F : Piece := {carrier := Fibre (design x) j × ((p : {p : B // p ≠ x}) → Y p.val), pt := (e w).2}
  refine ⟨F,e,?_⟩
  change e w = (x,(e w).2)
  exact Prod.ext hj rfl


theorem smaller {C D A L : Piece}
    (h : ∃ F : Piece, same D (join C F))
    (e : same C (join L A)) : ∃ F : Piece, same D (join A F) := by
  obtain ⟨F,u,hu⟩ := h
  obtain ⟨v,hv⟩ := e
  let t : C ≃ₜ (A × L) := v.trans (Homeomorph.prodComm L A)
  let w := (u.trans (t.prodCongr (Homeomorph.refl F))).trans (Homeomorph.prodAssoc A L F)
  refine ⟨join L F, w, ?_⟩
  have ht : t C.pt = (A.pt,L.pt) := by
    change (Homeomorph.prodComm L A) (v C.pt) = _
    rw [hv]
    rfl
  change ((t (u D.pt).1).1, (t (u D.pt).1).2, (u D.pt).2) = (A.pt,L.pt,F.pt)
  rw [hu]
  change ((t C.pt).1, (t C.pt).2, F.pt) = _
  rw [ht]

theorem start_split (A : Piece) : same A (join nilPt A) :=
  ⟨(Homeomorph.uniqueProd Unit A).symm,rfl⟩


structure Stage (A B : Piece) where
  L : Piece
  R : Piece
  Lnext : Piece
  Rnext : Piece
  left : same A (join L Rnext)
  right : same B (join R Lnext)

def init (A B : Piece) : Stage A B :=
  ⟨nilPt,nilPt,B,A,start_split A,start_split B⟩

def advance {A B A' B' : Piece}
    (left : ∃ F, same A' (join B F)) (right : ∃ F, same B' (join A F))
    (s : Stage A B) : Stage A' B' :=
  ⟨s.Lnext,s.Rnext,(smaller right s.left).choose,(smaller left s.right).choose,
    (smaller left s.right).choose_spec,(smaller right s.left).choose_spec⟩

theorem coordinates (A B : ℕ → Piece)
    (left : ∀ n, ∃ F, same (A (n+1)) (join (B n) F))
    (right : ∀ n, ∃ F, same (B (n+1)) (join (A n) F)) :
    ∃ L R : ℕ → Piece, L 0 = nilPt ∧ R 0 = nilPt ∧
      (∀ n, same (A n) (join (L n) (R (n+1)))) ∧
      (∀ n, same (B n) (join (R n) (L (n+1)))) := by
  let s : ∀ n, Stage (A n) (B n) := Nat.rec (motive := fun n => Stage (A n) (B n))
    (init _ _) (fun n => advance (left n) (right n))
  exact ⟨fun n => (s n).L,fun n => (s n).R,rfl,rfl,fun n => (s n).left,fun n => (s n).right⟩

abbrev Seq (A : ℕ → Piece) := ∀ n : ℕ, (A n).carrier
def basept (A : ℕ → Piece) : Seq A := fun n => (A n).pt
abbrev Pairs (L R : ℕ → Piece) := ∀ n : ℕ, (L n).carrier × (R (n+1)).carrier

def flip (L R : ℕ → Piece) (x : Pairs L R) : Pairs R L :=
  fun n => (Nat.casesOn (motive := fun k => (R k).carrier) n (R 0).pt
    (fun k => (x k).2), (x (n+1)).1)

theorem flip_cont (L R : ℕ → Piece) : Continuous (flip L R) := by
  apply continuous_pi
  rintro (_|n)
  · exact continuous_const.prodMk (continuous_apply 1).fst
  · exact (continuous_apply n).snd.prodMk (continuous_apply (n+2)).fst

theorem flip_invol (L R : ℕ → Piece) (h : L 0 = nilPt) :
    LeftInverse (flip R L) (flip L R) := by
  intro x
  funext n
  cases n with
  | zero =>
    have hs : Subsingleton (L 0).carrier := by rw [h]; exact inferInstanceAs (Subsingleton Unit)
    exact Prod.ext (hs.elim _ _) rfl
  | succ n => rfl

def turn (L R : ℕ → Piece) (h : L 0 = nilPt) (g : R 0 = nilPt) : Pairs L R ≃ₜ Pairs R L where
  toFun := flip L R
  invFun := flip R L
  left_inv := flip_invol L R h
  right_inv := flip_invol R L g
  continuous_toFun := flip_cont L R
  continuous_invFun := flip_cont R L


theorem split_seq (A L R : ℕ → Piece)
    (h : ∀ n, same (A n) (join (L n) (R (n+1)))) :
    ∃ e : Seq A ≃ₜ Pairs L R, e (basept A) = fun n => ((L n).pt,(R (n+1)).pt) := by
  unfold same at h
  choose f hf using h
  exact ⟨Homeomorph.piCongrRight f, funext hf⟩

theorem match_seq (A B : ℕ → Piece)
    (left : ∀ n, ∃ F, same (A (n+1)) (join (B n) F))
    (right : ∀ n, ∃ F, same (B (n+1)) (join (A n) F)) :
    ∃ e : Seq A ≃ₜ Seq B, e (basept A) = basept B := by
  obtain ⟨L,R,h,g,ha,hb⟩ := coordinates A B left right
  obtain ⟨u,hu⟩ := split_seq A L R ha
  obtain ⟨v,hv⟩ := split_seq B R L hb
  refine ⟨(u.trans (turn L R h g)).trans v.symm, ?_⟩
  change v.symm ((turn L R h g) (u (basept A))) = _
  rw [Homeomorph.symm_apply_eq,hu,hv]
  funext n
  cases n <;> rfl

def level (B : Box) : ℕ → Box
  | 0 => B
  | n+1 => raiseBox (level B n)

abbrev tower (B : Box) := ∀ n : ℕ, (level B n).carrier

theorem homogeneous (B : Box) (u v : tower B) :
    ∃ g : tower B ≃ₜ tower B, g u = v := by
  let A := fun n => atPt (level B n) (u n)
  let C := fun n => atPt (level B n) (v n)
  exact match_seq A C (fun n => factor (level B n) (v n) (u (n+1)))
    (fun n => factor (level B n) (u n) (v (n+1)))


theorem onto_zero (B : Box) : Surjective (fun z : tower B => z 0) := by
  intro x
  exact ⟨fun n => Nat.casesOn (motive := fun k => (level B k).carrier) n x
    (fun k => Classical.choice (level B (k+1)).inh),rfl⟩

end
end HomogLift

open HomogLift


theorem Conjectures.PaperProblems.CompactHomogeneousPreimage : (by
  classical
  exact
    ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
      ∃ (Y : Type) (_ : TopologicalSpace Y), T2Space Y ∧ CompactSpace Y ∧
        (∀ u v : Y, ∃ g : Y ≃ₜ Y, g u = v) ∧ ∃ f : Y → X, Continuous f ∧ Function.Surjective f) := by
  classical
  intro X τ hX hC
  by_cases h : Nonempty X
  · let B : Box := {carrier := Ultrafilter X, inh := ⟨pure (Classical.choice h)⟩}
    let q : tower B → Ultrafilter X := fun z => z 0
    let f := Ultrafilter.extend (id : X → X)
    have hf : Surjective f := fun x =>
      ⟨pure x,congrFun (ultrafilter_extend_extends (id : X → X)) x⟩
    have hq : Continuous q := continuous_apply 0
    exact ⟨tower B,inferInstance,inferInstance,inferInstance,homogeneous B,
      f ∘ q,(continuous_ultrafilter_extend id).comp hq,hf.comp (onto_zero B)⟩
  · exact ⟨X,τ,hX,hC,fun u _ => (h ⟨u⟩).elim,id,continuous_id,Function.surjective_id⟩
