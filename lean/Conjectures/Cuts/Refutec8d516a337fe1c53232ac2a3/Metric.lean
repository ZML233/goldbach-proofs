import Conjectures.Cuts.Refutec8d516a337fe1c53232ac2a3.Surface

/- SPDX-License-Identifier: Apache-2.0

Countably many labels can witness an ambiguity. The first label inside a
finite jump can be read from a later projection. In the case of infinitely
many changes the shared level has at most one non-interior point.
-/

open Set Filter Function Ordinal Cardinal Topology
open scoped Classical Ordinal Cardinal
noncomputable section
namespace BranchSpace

open K

def depth (n : ℕ) (x : K) : O := ((layers n).tip (piAt n x)).len

theorem depth_le (n : ℕ) (x : K) : depth n x ≤ x.len :=
  ((layers_natural n).through_down x).1

theorem keep_fresh {n m : ℕ} (h : n ≤ m) (u : K) (j : ℕ) (v : K) :
    ∃ w, (layers n).part u (0,j) v = (layers m).part w (0,j) v := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨_,rfl⟩
  | succ m _ ih =>
    obtain ⟨w,e⟩ := ih
    exact ⟨std.tip w,e.trans ((layers m).next_part w 0 j v).symm⟩

theorem jump_after (n k j : ℕ) (u v : K) :
    ∃ w, (layers n).part u (k+1,j) v = (layers (n+k)).part w (1,j) v ∧
      (layers n).tip u = (layers (n+k)).tip w := by
  induction k generalizing n u with
  | zero => exact ⟨_,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨w,e,he⟩ := ih (n+1) (std.tip u)
    rw [show n + (k+1) = (n+1)+k by omega]
    exact ⟨w, ((layers n).next_part u (k+1) j v).symm.trans e,
      ((layers n).next_base u).symm.trans he⟩

theorem jump_label (n k j : ℕ) (u v : K) :
    innerLabel (piAt (n+k+1) ((layers n).part u (k+1,j) v)) = v.first := by
  obtain ⟨w,e,_⟩ := jump_after n k j u v
  rw [e]
  change innerLabel ((layers (n+k)).next.down _) = _
  rw [Form.next_down_now,innerLabel_part,Form.std_natural.down_first]

theorem jump_depth (n k j : ℕ) (u v : K) :
    depth n ((layers n).part u (k+1,j) v) <
      depth (n+k+1) ((layers n).part u (k+1,j) v) := by
  obtain ⟨w,e,he⟩ := jump_after n k j u v
  simp only [depth,piAt,Form.down_part]
  rw [he,e]
  change ((layers (n+k)).tip w).len <
    ((layers (n+k)).next.tip ((layers (n+k)).next.down _)).len
  rw [Form.next_down_now,Form.next_q]
  obtain ⟨i,hi⟩ := (layers_natural (n+k)).part_exact w (1,j)
  have h := (layers (n+k)).part_mem w (1,j) (std.tip (std.down v))
  rw [hi] at h
  exact h.2.1

def innerSet (s : Set X) : Set C :=
  ⋃ n : ℕ, (fun z : X => innerLabel (X.coord n z)) '' s

def exceptional (s : Set X) : Set C :=
  X.b '' s ∪ innerSet s ∪ (fun p : C × C => -p.1-p.2) '' (innerSet s ×ˢ innerSet s)

theorem exc_countable {s : Set X} (h : s.Countable) : (exceptional s).Countable := by
  have hi : (innerSet s).Countable := countable_iUnion fun i => h.image _
  exact ((h.image _).union hi).union ((hi.prod hi).image _)

namespace X

variable {s : Set X} {t : C} {x y u v : K} {j k n : ℕ}

theorem inner_mem {z : X} (h : z ∈ s) (n : ℕ) :
    innerLabel (piAt n z.z) ∈ innerSet s :=
  mem_iUnion.mpr ⟨n,_,h,rfl⟩

theorem exc_base (h : t ∉ exceptional s) : t ∉ X.b '' s :=
  fun g => h (Or.inl (Or.inl g))

theorem exc_one (h : t ∉ exceptional s) : t ∉ innerSet s :=
  fun g => h (Or.inl (Or.inr g))

theorem exc_two (h : t ∉ exceptional s) {p : C} (hp : p ∈ innerSet s) :
    -p-t ∉ innerSet s :=
  fun g => h (Or.inr ⟨(p,-p-t),⟨hp,g⟩,sub_sub_cancel _ _⟩)

theorem no_fresh (h : t ∉ exceptional s) (hx : X.mk t x ∈ closure s)
    (n : ℕ) (u : K) (j : ℕ) : x ∉ (layers n).region u (0,j) := by
  intro e
  obtain ⟨a,ha,m,hm,hw⟩ := closure_visit hx (exc_base h)
    (((layers n).clopen u (0,j)).2.mem_nhds e) n
  obtain ⟨v,hv⟩ := hw
  obtain ⟨w,h'⟩ := keep_fresh hm u j v
  have g := inner_mem ha (m+1)
  rw [sight_fresh t m a.z (hv.symm.trans h')] at g
  exact exc_one h g

theorem depth_or_tip (h : t ∉ exceptional s) (hx : X.mk t x ∈ closure s) (n : ℕ) :
    x = (layers n).tip (piAt n x) ∨ ∃ m, depth n x < depth m x := by
  rcases (layers n).cases_over x with g|⟨⟨_|k,j⟩,v,g⟩
  · exact Or.inl g
  · exact (no_fresh h hx _ _ j ⟨v,g.symm⟩).elim
  exact Or.inr ⟨n+k+1,by
    have a := jump_depth n k j ((layers n).down x) v
    rwa [← g] at a⟩


def fixedLevel (s : Set X) (t : C) (u : K) : Prop :=
  (∃ x, X.mk t x ∈ closure s ∧ Level u ∈ 𝓝 x) ∧
  ∀ n x y, x ∈ Level u → y ∈ Level u → piAt n x = piAt n y



theorem no_fixed (h : t ∉ exceptional s) (hc : fixedLevel s t u)
    (hd : ∀ n x, x ∈ Level u → depth n x < u.len) : False := by
  rcases hc with ⟨⟨z,hz,hv⟩,he⟩
  obtain ⟨a,ha,m,_,hw⟩ := closure_visit hz (exc_base h) hv 0
  rcases (layers m).cases_over (sight t m a.z) with g|⟨⟨_|k,j⟩,v,e⟩
  · have l := hd m _ hw
    have e : depth m (sight t m a.z) = (sight t m a.z).len := congrArg K.len g.symm
    exact (e ▸ l : (sight t m a.z).len < u.len).not_ge hw.1
  · have r := inner_mem ha (m+1)
    rw [sight_fresh t m a.z e] at r
    exact exc_one h r
  have r := inner_mem ha (m+1)
  rw [sight_rise t m a.z e] at r
  apply exc_two h _ r
  obtain ⟨b,hb,l,hl,hb'⟩ := closure_visit hz (exc_base h) hv (m+k+1)
  have a' := he (m+k+1) _ _ hw hb'
  rw [sight_pi hl] at a'
  rw [← jump_label m k j ((layers m).down (sight t m a.z)) v,← e,a']
  exact inner_mem hb _

theorem fixed_by_depth (h : Through u x) (g : depth n x < u.len)
    (hy : y ∈ Level u) : piAt n x = piAt n y := by
  let P := layers n
  rcases P.cases_over x with e|⟨i,v,e⟩
  · exact (g.not_ge (h.1.trans_eq (congrArg K.len e))).elim
  have hx : x ∈ P.region (P.down x) i := ⟨v,e.symm⟩
  suffices y ∈ P.region (P.down x) i from (P.down_mem this).symm
  obtain ⟨j,hj⟩ := (layers_natural n).part_exact (P.down x) i
  change P.region _ _ = _ at hj
  rw [hj] at hx ⊢
  have k : y ∈ x.tracks (P.tip (P.down x)).len :=
    ⟨g.trans_le hy.1,fun _ hl => (hy.2 _ (hl.trans_lt g)).trans (h.2 _ (hl.trans_lt g)).symm⟩
  rw [Wings,← cap_ord] at hx ⊢
  exact (tracks_cap k (g.trans_le h.1) le_rfl _).mpr hx

theorem through_depth {a : O} (ha : a = ⨆ n, depth n x)
    (hp : ∀ n, piAt n x = piAt n y) :
    a ≤ y.len ∧ ∀ j < a, y.w j = x.w j := by
  subst a
  constructor
  · refine Ordinal.iSup_le fun n => ?_
    rw [depth,hp n]
    exact depth_le _ _
  intro j hj
  obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp hj
  have e : (layers n).tip (piAt n x) = (layers n).tip (piAt n y) := congrArg _ (hp n)
  have gx : Through ((layers n).tip (piAt n x)) x := (layers_natural n).through_down x
  have gy : Through ((layers n).tip (piAt n x)) y := by
    rw [e]
    exact (layers_natural n).through_down y
  exact (gy.2 _ hn).trans (gx.2 _ hn).symm

theorem separate (h : t ∉ exceptional s) (hx : X.mk t x ∈ closure s)
    (hy : X.mk t y ∈ closure s) (hp : ∀ n, piAt n x = piAt n y) : x = y := by
  by_contra ne
  let a := ⨆ n, depth n x
  have e (n : ℕ) : depth n y = depth n x := by rw [depth,depth,hp n]
  have hlt (n : ℕ) : depth n x < a := by
    rcases depth_or_tip h hx n with ex|⟨m,hm⟩
    · rcases depth_or_tip h hy n with ey|⟨m,hm⟩
      · exact (ne (ex.trans ((congrArg (layers n).tip (hp n)).trans ey.symm))).elim
      rw [e n,e m] at hm
      exact hm.trans_le (Ordinal.le_iSup _ m)
    exact hm.trans_le (Ordinal.le_iSup _ m)
  have ha : a ≤ x.len := Ordinal.iSup_le fun n => depth_le n x
  let u := K.tip x a ha
  have gu : Through u x := through_tip _ _
  obtain ⟨l,hh⟩ := through_depth (a := a) rfl hp
  have gy : Through u y := ⟨l,fun j hj => (hh j hj).trans (gu.2 _ hj)⟩
  have eq (n : ℕ) (z : K) (hz : z ∈ Level u) : piAt n z = piAt n x :=
    (fixed_by_depth gu (hlt n) hz).symm
  have lim : ∃ z, X.mk t z ∈ closure s ∧ Level u ∈ 𝓝 z := by
    by_cases g : x = u
    · exact ⟨y,hy,level_inner gy (tip_end _ _) (fun f => ne (g.trans f.symm))⟩
    exact ⟨x,hx,level_inner gu (tip_end _ _) g⟩
  apply no_fixed h (u := u)
    ⟨lim, fun n z v hz hv => (eq n z hz).trans (eq n v hv).symm⟩
  intro n z hz
  rw [depth,eq n z hz]
  exact hlt n


theorem separating {a b : X} (ha : a ∈ closure s) (hb : b ∈ closure s)
    (he : a.b = b.b) (hp : ∀ n, coord n a = coord n b)
    (hl : ∀ t ∈ exceptional s, look t a = look t b) : a = b := by
  apply ext he
  by_cases g : a.b ∈ exceptional s
  · have h := hl _ g
    rwa [look_b,he,look_b] at h
  exact separate g ha (by rw [he];exact hb : X.mk a.b b.z ∈ closure s) hp

def restrictK (s : Set X) (f : X → K) (h : Continuous f) (x : closure s) :
    closure (f '' s) := ⟨f x, image_closure_subset_closure_image h ⟨x,x.property,rfl⟩⟩

theorem restrictK_cont (s : Set X) (f : X → K) (h : Continuous f) :
    Continuous (restrictK s f h) :=
  (h.comp continuous_subtype_val).subtype_mk _

abbrev Values (s : Set X) :=
  C × ((n : ℕ) → closure (coord n '' s)) × ((t : exceptional s) → closure (look t '' s))

def values (s : Set X) (x : closure s) : Values s :=
  (x.val.b,fun n => restrictK s (coord n) (coord_cont n) x,
   fun t => restrictK s (look t) (look_cont t) x)

theorem values_cont (s : Set X) : Continuous (values s) :=
  (b_cont.comp continuous_subtype_val).prodMk ((continuous_pi (fun n =>
    restrictK_cont s (coord n) (coord_cont n))).prodMk
      (continuous_pi fun t => restrictK_cont s (look t) (look_cont t)))

theorem values_inj (s : Set X) : Injective (values s) := by
  intro a b h
  refine Subtype.ext (separating a.property b.property (congrArg Prod.fst h)
    (fun n => ?_) (fun t ht => ?_))
  · exact congrArg (fun v : Values s => (v.2.1 n).val) h
  exact congrArg (fun v : Values s => (v.2.2 ⟨t,ht⟩).val) h

theorem metric (s : Set X) (h : s.Countable) : TopologicalSpace.MetrizableSpace (closure s) := by
  let : Countable (exceptional s) := (exc_countable h).to_subtype
  let : ∀ n : ℕ, TopologicalSpace.MetrizableSpace (closure (coord n '' s)) :=
    fun n => K.metric_closure (h.image (coord n))
  let : ∀ t : exceptional s, TopologicalSpace.MetrizableSpace (closure (look t '' s)) :=
    fun t => K.metric_closure (h.image (look t))
  let : CompactSpace (closure s) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let : ∀ n : ℕ, CompactSpace (closure (coord n '' s)) :=
    fun n => isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let : ∀ t : exceptional s, CompactSpace (closure (look t '' s)) :=
    fun t => isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let : ∀ n : ℕ, SecondCountableTopology (closure (coord n '' s)) := fun _ => inferInstance
  let : ∀ t : exceptional s, SecondCountableTopology (closure (look t '' s)) := fun _ => inferInstance
  let : SecondCountableTopology (Values s) := by unfold Values; infer_instance
  let : SecondCountableTopology (closure s) :=
    ((values_cont s).isClosedEmbedding (values_inj s)).isEmbedding.secondCountableTopology
  infer_instance

end X
end BranchSpace

