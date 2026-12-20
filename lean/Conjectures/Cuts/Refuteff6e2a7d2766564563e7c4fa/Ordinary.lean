import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.TranslateGrid

/-!
Finite selection at the ordinary joints of GN06.

A reserved source is consumed when its own incoming label is assigned.
One slot contains two incoming edges (possibly equal for a free row)
and two outgoing edges. The prime lists and their local sieve conditions
are inputs. No estimate for prime tuples is used in this file.
-/

namespace GN06.Ordinary

open GN06.Segments GN06.Obstruction GN06.GridBatch Finset

noncomputable section
open scoped Classical

abbrev Ends := Bool → ℕ
abbrev Index := Bool × Bool

def ports (a : Ends) : Finset ℕ := univ.image a

def src (a : Ends) (C : ℕ) (i : Index) : ℕ :=
  if i.1 then neighbor C i.2 else a i.2

def mark (a b : Ends) (i : Index) : ℕ :=
  if i.1 then b i.2 else a i.2

def label (a b : Ends) (C : ℕ) (i : Index) : ℕ :=
  if i.1 then b i.2 - neighbor C i.2 else C - a i.2

def star (a b : Ends) (C : ℕ) : Layout.Edges :=
  univ.image (fun i : Index => (src a C i, label a b C i))

/-- A center on a list already supplies primes at all four occurrences. -/
structure Candidate (lower : ℕ) (a b : Ends) (C : ℕ) : Prop where
  odd : C % 2 = 1
  before : ∀ i, a i < C
  after : ∀ i, neighbor C i < b i
  high : ∀ i, (label a b C i).Prime ∧ lower ≤ label a b C i

/-- A list of short diameter, with the two fixed targets separated. -/
structure Pool (R lower : ℕ) (a b : Ends) (D : Finset ℕ) : Prop where
  target : ∀ i, b i ≤ R * lower ∧ b i % 2 = 1
  gap : b true ≠ b false + 2
  short : ∀ C ∈ D, ∀ C' ∈ D, C < C' + lower
  good : ∀ C ∈ D, Candidate lower a b C

def EvenPoints (E : Layout.Edges) (U : Finset ℕ) : Prop :=
  ∀ u ∈ points E U, u % 2 = 0

def Single (E : Layout.Edges) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, y.2 = x.2 → y = x

variable {R lower C C' p q u v : ℕ} {E F : Layout.Edges} {U V D : Finset ℕ}
  {a b : Ends} {i : Index}

theorem ports_mem (a : Ends) (j : Bool) : a j ∈ ports a := mem_image_of_mem _ (mem_univ j)

theorem star_mem (a b : Ends) (C : ℕ) (i : Index) :
    (src a C i, label a b C i) ∈ star a b C := mem_image_of_mem _ (mem_univ i)

theorem star_card (a b : Ends) (C : ℕ) : (star a b C).card ≤ 4 := by
  exact card_image_le.trans (by simp [Index, Fintype.card_prod])

theorem Candidate.pos (h : Candidate lower a b C) : 0 < C :=
  Nat.zero_lt_of_lt (h.before true)

/-- The fixed endpoint and the actual source agree modulo the new label. -/
theorem Candidate.source_mark (h : Candidate lower a b C) (i : Index) :
    src a C i ≡ mark a b i [MOD label a b C i] := by
  rcases i with ⟨_|_, j⟩
  · exact Nat.ModEq.rfl
  · exact (Nat.modEq_iff_dvd' (h.after j).le).mpr (dvd_refl _)

theorem neighbor_inj {j : Bool} (hp : 0 < C) (hp' : 0 < C')
    (h : neighbor C j = neighbor C' j) : C = C' := by
  cases j <;> simp [neighbor] at h <;> omega

theorem Candidate.label_inj (h : Candidate lower a b C) (h' : Candidate lower a b C')
    (he : label a b C i = label a b C' i) : C = C' := by
  rcases i with ⟨_|_, j⟩
  · have hx := h.before j
    have hy := h'.before j
    simp [label] at he
    omega
  · have hx := h.after j
    have hy := h'.after j
    simp [label] at he
    apply neighbor_inj (j := j) h.pos h'.pos
    omega

theorem Candidate.cross_inj (h : Candidate lower a b C) (h' : Candidate lower a b C')
    {j k : Bool} (he : label a b C (false, j) = label a b C (true, k))
    (he' : label a b C' (false, j) = label a b C' (true, k)) : C = C' := by
  have hx := h.before j
  have hy := h'.before j
  have hx' := h.after k
  have hy' := h'.after k
  cases k <;> simp [label, neighbor] at he he' hx' hy' <;> omega

/-- Every nonzero difference in the permitted span is divisible by at
most one of the large primes. -/
theorem same_prime (hR : R < lower) (hu : u ≤ R * lower) (hv : v ≤ R * lower)
    (hne : u ≠ v) (hp : p.Prime ∧ lower ≤ p) (hq : q.Prime ∧ lower ≤ q)
    (h1 : u ≡ v [MOD p]) (h2 : u ≡ v [MOD q]) : p = q := by
  by_contra hh
  have hcop := (Nat.coprime_primes hp.1 hq.1).mpr hh
  have hbig := (Nat.mul_lt_mul_of_pos_right hR (by omega : 0 < lower)).trans_le
    (Nat.mul_le_mul hp.2 hq.2)
  rcases le_total u v with h | h
  · have hd := hcop.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' h).mp h1)
      ((Nat.modEq_iff_dvd' h).mp h2)
    have := Nat.le_of_dvd (by omega : 0 < v-u) hd
    omega
  · have hd := hcop.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' h).mp h1.symm)
      ((Nat.modEq_iff_dvd' h).mp h2.symm)
    have := Nat.le_of_dvd (by omega : 0 < u-v) hd
    omega

theorem neighbor_congruent {j : Bool} (hp : 0 < C) (hp' : 0 < C')
    (h1 : C < C' + p) (h2 : C' < C + p)
    (h : neighbor C j ≡ neighbor C' j [MOD p]) : C = C' := by
  apply neighbor_inj (j := j) hp hp'
  apply h.eq_of_abs_lt
  rw [abs_lt]
  cases j <;> simp [neighbor] <;> omega

section Filters

variable {α β : Type*} [DecidableEq β] {T : Finset α} {P : Finset β}

def losses (T : Finset α) (P : Finset β) (test : α → β → Prop) : Finset β :=
  T.biUnion fun i => P.filter (test i)

theorem losses_card {test : α → β → Prop} {n : ℕ}
    (h : ∀ i ∈ T, (P.filter (test i)).card ≤ n) :
    (losses T P test).card ≤ T.card * n := card_biUnion_le_card_mul _ _ _ h

theorem losses_thin {test : α → β → Prop}
    (h : ∀ i ∈ T, ∀ x ∈ P, ∀ y ∈ P, test i x → test i y → x = y) :
    (losses T P test).card ≤ T.card := by
  rw [← Nat.mul_one T.card]
  apply losses_card
  intro i hi
  rw [card_le_one]
  intro x hx y hy
  exact h i hi x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
    (mem_filter.mp hx).2 (mem_filter.mp hy).2

theorem avoids_loss {x : β} {test : α → β → Prop}
    (hx : x ∈ P) (h : x ∉ losses T P test) (i : α) (hi : i ∈ T) : ¬ test i x :=
  fun hb => h (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,hb⟩⟩)

end Filters

/-- All tests on a single candidate. The exceptions in `new` allow a
reserved source to be consumed by its own incoming edge. -/
structure Clear (E : Layout.Edges) (U : Finset ℕ) (a b : Ends) (C : ℕ) : Prop where
  old : ∀ x ∈ E, ∀ j, ¬ neighbor C j ≡ x.1 [MOD x.2]
  labels : ∀ x ∈ E, ∀ i, label a b C i ≠ x.2
  new : ∀ u ∈ points E U, ∀ i, u ≠ mark a b i → ¬ u ≡ mark a b i [MOD label a b C i]
  cross : ∀ j k, label a b C (false,j) ≠ label a b C (true,k)

/-- Two old-prime tests, four equality tests, four new-prime tests per
old point, and four comparisons between incoming and outgoing labels. -/
def cost (L H : ℕ) := 10*L + 4*H + 4

theorem choose_clear (hR : R < lower) (hg : Guard R lower E U)
    (hpool : Pool R lower a b D) (ha : ports a ⊆ U)
    (hn : cost E.card U.card < D.card) :
    ∃ C ∈ D, Clear E U a b C := by
  let old : (ℕ × ℕ) × Bool → ℕ → Prop :=
    fun z c => neighbor c z.2 ≡ z.1.1 [MOD z.1.2]
  let eqLabel : (ℕ × ℕ) × Index → ℕ → Prop :=
    fun z c => label a b c z.2 = z.1.2
  let new : ℕ × Index → ℕ → Prop :=
    fun z c => z.1 ≠ mark a b z.2 ∧ z.1 ≡ mark a b z.2 [MOD label a b c z.2]
  let cross : Index → ℕ → Prop :=
    fun z c => label a b c (false,z.1) = label a b c (true,z.2)
  have h₁ : (losses (E ×ˢ univ) D old).card ≤ (E ×ˢ (univ : Finset Bool)).card := by
    apply losses_thin
    rintro ⟨x,j⟩ hx c hc d hd he hf
    have hp := (hg.high x (mem_product.mp hx).1).2
    exact neighbor_congruent (hpool.good c hc).pos (hpool.good d hd).pos
      ((hpool.short c hc d hd).trans_le (Nat.add_le_add_left hp _))
      ((hpool.short d hd c hc).trans_le (Nat.add_le_add_left hp _)) (he.trans hf.symm)
  have h₂ : (losses (E ×ˢ univ) D eqLabel).card ≤ (E ×ˢ (univ : Finset Index)).card := by
    apply losses_thin
    rintro ⟨x,i⟩ _ c hc d hd he hf
    exact (hpool.good c hc).label_inj (hpool.good d hd) (he.trans hf.symm)
  have h₃ : (losses (points E U ×ˢ univ) D new).card ≤
      (points E U ×ˢ (univ : Finset Index)).card := by
    apply losses_thin
    rintro ⟨u,i⟩ hu c hc d hd he hf
    have hm : mark a b i ≤ R*lower := by
      rcases i with ⟨_|_,j⟩
      · exact hg.ends _ (ha (ports_mem a j))
      · exact (hpool.target j).1
    have hx := hpool.good c hc
    have hy := hpool.good d hd
    exact hx.label_inj hy (same_prime hR (hg.bound (mem_product.mp hu).1) hm he.1
      (hx.high i) (hy.high i) he.2 hf.2)
  have h₄ : (losses univ D cross).card ≤ (univ : Finset Index).card := by
    apply losses_thin
    rintro ⟨j,k⟩ _ c hc d hd he hf
    exact (hpool.good c hc).cross_inj (hpool.good d hd) he hf
  have hpts : (points E U).card ≤ E.card + U.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le le_rfl)
  have htot : ((losses (E ×ˢ univ) D old ∪ losses (E ×ˢ univ) D eqLabel) ∪
      (losses (points E U ×ˢ univ) D new ∪ losses univ D cross)).card < D.card := by
    apply lt_of_le_of_lt _ hn
    refine (card_union_le _ _).trans ((Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add h₁ h₂))
      ((card_union_le _ _).trans (Nat.add_le_add h₃ h₄))).trans ?_)
    simp [cost, Index, Fintype.card_prod]
    omega
  obtain ⟨c,hc,hn⟩ := exists_mem_notMem_of_card_lt_card htot
  simp only [mem_union,not_or] at hn
  refine ⟨c,hc,?_,?_,?_,?_⟩
  · exact fun x hx j => avoids_loss hc hn.1.1 (x,j) (by simp [hx])
  · exact fun x hx i => avoids_loss hc hn.1.2 (x,i) (by simp [hx])
  · exact fun u hu i hne h => avoids_loss hc hn.2.1 (u,i) (by simp [hu]) ⟨hne,h⟩
  · exact fun j k => avoids_loss hc hn.2.2 (j,k) (mem_univ _)

theorem restrict_guard (hg : Guard R lower E U) (h : V ⊆ U) :
    Guard R lower E V :=
  ⟨hg.high, hg.sources, fun u hu => hg.ends u (h hu), hg.source_iff,
    fun u hu => hg.free u (h hu)⟩

theorem Single.union (he : Single E) (hf : Single F)
    (hd : Disjoint (E.image Prod.snd) (F.image Prod.snd)) : Single (E ∪ F) := by
  intro x hx y hy h
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact he x hx y hy h
  · exact False.elim (disjoint_left.mp hd (mem_image_of_mem _ hx) (mem_image.mpr ⟨y,hy,h⟩))
  · exact False.elim (disjoint_left.mp hd (mem_image.mpr ⟨y,hy,h⟩) (mem_image_of_mem _ hx))
  · exact hf x hx y hy h

theorem Clear.single (hc : Clear E U a b C) (h : Candidate lower a b C)
    (hgap : b true ≠ b false + 2) : Single (star a b C) := by
  intro x hx y hy
  obtain ⟨⟨_|_,j⟩,_,rfl⟩ := mem_image.mp hx <;>
    obtain ⟨⟨_|_,k⟩,_,rfl⟩ := mem_image.mp hy <;> intro he
  · have hj := h.before j
    have hk := h.before k
    congr 1
    · simp [src]
      simp [label] at he
      omega
  · exact False.elim (hc.cross j k he.symm)
  · exact False.elim (hc.cross k j he)
  · have hj := h.after j
    have hk := h.after k
    have hp := h.pos
    cases j <;> cases k <;> first | rfl | (simp [label,neighbor] at he hj hk; omega)

theorem Candidate.incoming_center (h : Candidate lower a b C) (j : Bool) :
    a j ≡ C [MOD label a b C (false,j)] :=
  (Nat.modEq_iff_dvd' (h.before j).le).mpr (dvd_refl _)

theorem Clear.self_guard (hc : Clear E U a b C) (hl : 3 ≤ lower)
    (h : Candidate lower a b C) (hpool : Pool R lower a b D)
    (hg : Guard R lower E U) (ha : ports a ⊆ U) (hev : EvenPoints E U) :
    Guard R lower (star a b C) ∅ := by
  constructor
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact h.high i
  · intro x hx
    obtain ⟨⟨_|_,j⟩,_,rfl⟩ := mem_image.mp hx
    · exact hg.ends _ (ha (ports_mem a j))
    · exact (h.after j).le.trans (hpool.target j).1
  · simp
  · intro x hx y hy
    refine ⟨?_, fun he => by rw [hc.single h hpool.gap x hx y hy he]⟩
    obtain ⟨⟨s,j⟩,_,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨t,k⟩,_,rfl⟩ := mem_image.mp hy
    change src a C (t,k) ≡ src a C (s,j) [MOD label a b C (s,j)] →
      label a b C (t,k) = label a b C (s,j)
    have hp := hl.trans (h.high (s,j)).2
    have hu : a k ∈ points E U := mem_union_right _ (ha (ports_mem a k))
    have hC := h.pos
    intro he
    cases t
    · have hm : a k = mark a b (s,j) := by
        by_contra hn
        exact hc.new _ hu (s,j) hn (he.trans (h.source_mark (s,j)))
      cases s
      · simp [mark] at hm
        simp [label,hm]
      · have ht := (hpool.target j).2
        have hk := hev _ hu
        simp [mark] at hm
        omega
    · cases s
      · have hm : neighbor C k ≡ C [MOD label a b C (false,j)] :=
          he.trans (h.incoming_center j)
        have heq := hm.eq_of_abs_lt (by rw [abs_lt]; cases k <;> simp [neighbor] <;> omega)
        cases k <;> simp [neighbor] at heq; omega
      · have heq := he.eq_of_abs_lt (by
          rw [abs_lt]
          cases j <;> cases k <;> simp [src,neighbor] <;> omega)
        have hkj : k = j := by
          cases j <;> cases k <;> simp [src,neighbor] at heq ⊢; omega
        rw [hkj]
  · simp

theorem Clear.apart (hc : Clear E U a b C) (h : Candidate lower a b C)
    (hpool : Pool R lower a b D) (hg : Guard R lower E U)
    (ha : ports a ⊆ U) (hev : EvenPoints E U) :
    Apart E (U \ ports a) (star a b C) ∅ := by
  constructor
  · rw [disjoint_left]
    intro p hp hp'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,he⟩ := mem_image.mp hp'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact hc.labels x hx i he
  · intro x hx u hu
    rw [points,union_empty] at hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    obtain ⟨⟨_|_,j⟩,_,rfl⟩ := mem_image.mp hy
    · exact hg.free _ (ha (ports_mem a j)) x hx
    · exact hc.old x hx j
  · intro y hy u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    have hu' : u ∈ points E U := (union_subset_union (Subset.refl _)
      (sdiff_subset : U \ ports a ⊆ U)) hu
    have hne : u ≠ mark a b i := by
      rcases i with ⟨_|_,j⟩
      · intro he
        have hm : u ∈ ports a := he.symm ▸ ports_mem a j
        rcases mem_union.mp hu with h1 | h2
        · obtain ⟨x,hx,rfl⟩ := mem_image.mp h1
          exact hg.free _ (ha hm) x hx Nat.ModEq.rfl
        · exact (mem_sdiff.mp h2).2 hm
      · have ht := (hpool.target j).2
        have hu0 := hev _ hu'
        simp [mark]
        omega
    exact fun he => hc.new _ hu' i hne (he.trans (h.source_mark i))

theorem choose_slot (hl : 3 ≤ lower) (hR : R < lower) (hg : Guard R lower E U)
    (hev : EvenPoints E U) (hpool : Pool R lower a b D) (ha : ports a ⊆ U)
    (hn : cost E.card U.card < D.card) :
    ∃ C ∈ D, Guard R lower (E ∪ star a b C) (U \ ports a) ∧
      EvenPoints (E ∪ star a b C) (U \ ports a) ∧
      Single (star a b C) ∧ Disjoint (E.image Prod.snd) ((star a b C).image Prod.snd) := by
  obtain ⟨c,hc,hclear⟩ := choose_clear hR hg hpool ha hn
  have hp := hpool.good c hc
  have hap := hclear.apart hp hpool hg ha hev
  have hs := hclear.self_guard hl hp hpool hg ha hev
  have hr := restrict_guard hg (sdiff_subset : U \ ports a ⊆ U)
  refine ⟨c,hc,by simpa using hr.union hs hap,?_,hclear.single hp hpool.gap,hap.labels⟩
  intro u hu
  rcases mem_union.mp hu with hu | hu
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    rcases mem_union.mp hx with h | h
    · exact hev _ (mem_union_left _ (mem_image_of_mem _ h))
    obtain ⟨⟨_|_,j⟩,_,rfl⟩ := mem_image.mp h
    · exact hev _ (mem_union_right _ (ha (ports_mem a j)))
    · change neighbor c j % 2 = 0
      have := hp.odd
      cases j <;> simp [neighbor] <;> omega
  · exact hev _ (mem_union_right _ (mem_sdiff.mp hu).1)

/-! Selection over an arbitrary finite family of slots. -/

section Family

variable {ι : Type*} {I : Finset ι} {A B : ι → Ends} {X : ι → ℕ}
  {P : ι → Finset ℕ}

def stars (I : Finset ι) (A B : ι → Ends) (X : ι → ℕ) : Layout.Edges :=
  I.biUnion fun i => star (A i) (B i) (X i)

def used (I : Finset ι) (A : ι → Ends) : Finset ℕ :=
  I.biUnion fun i => ports (A i)

theorem stars_card (I : Finset ι) (A B : ι → Ends) (X : ι → ℕ) :
    (stars I A B X).card ≤ I.card * 4 :=
  card_biUnion_le_card_mul I _ 4 (fun _ _ => star_card _ _ _)

theorem stars_insert [DecidableEq ι] {i : ι} (hi : i ∉ I) (c : ℕ) :
    stars (insert i I) A B (Function.update X i c) = stars I A B X ∪ star (A i) (B i) c := by
  unfold stars
  rw [biUnion_insert, Function.update_self, union_comm]
  congr 1
  apply biUnion_congr rfl
  intro j hj
  rw [Function.update_of_ne (by rintro rfl; contradiction : j ≠ i)]

theorem unused_insert [DecidableEq ι] (i : ι) :
    U \ used (insert i I) A = (U \ used I A) \ ports (A i) := by
  unfold used
  rw [biUnion_insert]
  ext x
  simp [and_comm, and_left_comm]

/-- All successful slots use their own labels and retain every
unconsumed port. Previously shared grid labels can still be shared. -/
structure Extension (R lower : ℕ) (E : Layout.Edges) (U : Finset ℕ)
    (F : Layout.Edges) (V : Finset ℕ) : Prop where
  guarded : Guard R lower (E ∪ F) V
  even : EvenPoints (E ∪ F) V
  remains : V ⊆ U
  consumes : U ⊆ V ∪ F.image Prod.fst
  single : Single F
  disjoint : Disjoint (E.image Prod.snd) (F.image Prod.snd)

theorem Extension.next {G : Layout.Edges} {W : Finset ℕ}
    (h : Extension R lower E U F V) (hg : Guard R lower ((E ∪ F) ∪ G) W)
    (hev : EvenPoints ((E ∪ F) ∪ G) W) (hs : Single G)
    (hw : W ⊆ V) (hu : V ⊆ W ∪ G.image Prod.fst)
    (hd : Disjoint ((E ∪ F).image Prod.snd) (G.image Prod.snd)) :
    Extension R lower E U (F ∪ G) W := by
  rw [image_union,disjoint_union_left] at hd
  rw [union_assoc] at hg hev
  refine ⟨hg,hev,hw.trans h.remains,?_,h.single.union hs hd.2,?_⟩
  · intro x hx
    rw [image_union, union_comm (F.image _), ← union_assoc]
    exact (union_subset_union hu (Subset.refl _)) (h.consumes hx)
  rw [image_union,disjoint_union_right]
  exact ⟨h.disjoint,hd.1⟩

theorem choose_slots (hl : 3 ≤ lower) (hR : R < lower) (hg : Guard R lower E U)
    (hev : EvenPoints E U) (ha : used I A ⊆ U)
    (hd : (I : Set ι).PairwiseDisjoint (fun i => ports (A i)))
    (hp : ∀ i ∈ I, Pool R lower (A i) (B i) (P i))
    (hn : ∀ i ∈ I, cost (E.card + I.card * 4) U.card < (P i).card) :
    ∃ X : ι → ℕ, (∀ i ∈ I, X i ∈ P i) ∧
      Extension R lower E U (stars I A B X) (U \ used I A) := by
  suffices ∀ J ⊆ I, ∃ X : ι → ℕ, (∀ i ∈ J, X i ∈ P i) ∧
      Extension R lower E U (stars J A B X) (U \ used J A) from this I (Subset.refl _)
  intro J
  induction J using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨fun _ => 0,by simp,?_⟩
    simp only [stars,used,biUnion_empty,sdiff_empty]
    exact ⟨by simpa,by simpa,Subset.refl _,subset_union_left,by simp [Single],by simp⟩
  | @insert i J hi ih =>
    intro hsub
    have hj := (subset_insert i J).trans hsub
    have hi' := hsub (mem_insert_self i J)
    obtain ⟨X,hX,hext⟩ := ih hj
    have hports : ports (A i) ⊆ U \ used J A := by
      intro u hu
      refine mem_sdiff.mpr ⟨ha (mem_biUnion.mpr ⟨i,hi',hu⟩),?_⟩
      intro hmem
      obtain ⟨j,hj',hm⟩ := mem_biUnion.mp hmem
      have hne : i ≠ j := fun h => hi (h ▸ hj')
      exact disjoint_left.mp (hd hi' (hj hj') hne) hu hm
    have hsize : cost (E ∪ stars J A B X).card (U \ used J A).card < (P i).card := by
      have h1 := card_union_le E (stars J A B X)
      have h2 := stars_card J A B X
      have h3 := card_le_card hj
      have h4 := card_le_card (sdiff_subset : U \ used J A ⊆ U)
      have h5 := hn i hi'
      unfold cost at *
      omega
    obtain ⟨c,hc,hg',hev',hs,hd'⟩ :=
      choose_slot hl hR hext.guarded hext.even (hp i hi') hports hsize
    refine ⟨Function.update X i c,?_,?_⟩
    · intro j hj'
      rcases mem_insert.mp hj' with rfl | hm
      · rw [Function.update_self]; exact hc
      · rw [Function.update_of_ne (by rintro rfl; contradiction : j ≠ i)]
        exact hX j hm
    · rw [stars_insert hi,unused_insert]
      refine hext.next hg' hev' hs sdiff_subset ?_ hd'
      intro x hx
      by_cases hm : x ∈ ports (A i)
      · obtain ⟨j,_,rfl⟩ := mem_image.mp hm
        exact mem_union_right _ (mem_image_of_mem Prod.fst (star_mem (A i) (B i) c (false,j)))
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hm⟩)

end Family

/-! Passage from slots to the incidences of the actual rows. -/

abbrev Address := ℕ × Row.Slot

def slots (J : Finset ℕ) : Finset Address := J ×ˢ univ

def incoming (S : Segment) (r : ℕ → Row) (z : Address) : Ends :=
  fun i => Row.source S (r z.1) (i,z.2)

def outgoing (S : Segment) (r : ℕ → Row) (z : Address) : Ends :=
  fun i => Row.target S (r (z.1+1)) (i,z.2)

def starts (S : Segment) (r : ℕ → Row) (J : Finset ℕ) : Finset ℕ :=
  used (slots J) (incoming S r)

theorem occurrences (S : Segment) (r : ℕ → Row) (n : ℕ) (X : Address → ℕ) :
    Row.incidences S (r n) (r (n+1)) (fun t => X (n,t)) =
      univ.biUnion (fun t : Row.Slot =>
        star (incoming S r (n,t)) (outgoing S r (n,t)) (X (n,t))) := by
  ext e
  constructor
  · intro he
    rcases mem_union.mp he with he | he
    · obtain ⟨⟨j,t⟩,_,rfl⟩ := mem_image.mp he
      exact mem_biUnion.mpr ⟨t,mem_univ _,star_mem _ _ _ (false,j)⟩
    · obtain ⟨⟨j,t⟩,_,rfl⟩ := mem_image.mp he
      exact mem_biUnion.mpr ⟨t,mem_univ _,star_mem _ _ _ (true,j)⟩
  · intro he
    obtain ⟨t,_,he⟩ := mem_biUnion.mp he
    obtain ⟨⟨_|_,j⟩,_,rfl⟩ := mem_image.mp he
    · exact mem_union_left _ (mem_image_of_mem _ (mem_univ (j,t)))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ (j,t)))

theorem collected (S : Segment) (r : ℕ → Row) (J : Finset ℕ) (X : Address → ℕ) :
    Row.collected S r (fun n t => X (n,t)) J =
      stars (slots J) (incoming S r) (outgoing S r) X := by
  ext e
  constructor
  · intro he
    obtain ⟨n,hn,he⟩ := mem_biUnion.mp he
    rw [occurrences] at he
    obtain ⟨t,ht,he⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨(n,t),mem_product.mpr ⟨hn,ht⟩,he⟩
  · intro he
    obtain ⟨⟨n,t⟩,h,he⟩ := mem_biUnion.mp he
    obtain ⟨hn,ht⟩ := mem_product.mp h
    refine mem_biUnion.mpr ⟨n,hn,?_⟩
    rw [occurrences]
    exact mem_biUnion.mpr ⟨t,ht,he⟩

variable {S : Segment} {r : ℕ → Row} {J : Finset ℕ}
  {P : Layout} {d k : ℕ} {W : Finset ℕ} {Q : Address → Finset ℕ}

/-- Local checks made on the lists before considering other slots. -/
structure Local (P : Layout) (d k : ℕ) (a b : Ends) (C : ℕ) : Prop where
  upper : ∀ i, label a b C i ≤ 2 * scale k
  pos : ∀ i, 0 < src a C i
  small : ∀ i, ∀ q ≤ cut d k, q.Prime → ¬ q ∣ P.value q + src a C i

/-- The numerical assumptions for the ordinary joints. No high-label
collision test on the selected incidences is an input. -/
structure Lists (P : Layout) (d k R lower : ℕ) (E : Layout.Edges) (U : Finset ℕ)
    (S : Segment) (r : ℕ → Row) (J : Finset ℕ) (Q : Address → Finset ℕ) : Prop where
  three : 3 ≤ lower
  span : R < lower
  cut_lt : cut d k < lower
  large : scale k < 2*lower
  bound : R*lower + 2*scale k + 1 ≤ Layout.bound k
  starts_free : starts S r J ⊆ U
  stop_free : pair P.stop₁ P.stop₂ ⊆ U \ starts S r J
  separate : (slots J : Set Address).PairwiseDisjoint (fun i => ports (incoming S r i))
  pools : ∀ z ∈ slots J, Pool R lower (incoming S r z) (outgoing S r z) (Q z)
  checked : ∀ z ∈ slots J, ∀ c ∈ Q z, Local P d k (incoming S r z) (outgoing S r z) c
  enough : ∀ z ∈ slots J, cost (E.card + 16 * J.card) U.card < (Q z).card

theorem Extension.seams (h : Extension R lower E U F V)
    (hc : cut d k < lower) (hl : scale k < 2*lower)
    (hb : R*lower + 2*scale k + 1 ≤ Layout.bound k)
    (ht : pair P.stop₁ P.stop₂ ⊆ V) (hw : W ⊆ F.image Prod.fst)
    (hd : ∀ e ∈ F, e.2 ≤ 2*scale k ∧ 0 < e.1 ∧
      (∀ q ≤ cut d k, q.Prime → ¬ q ∣ P.value q + e.1)) :
    GridStep.Grid.Seams P d k E F W := by
  have hE {e} (he : e ∈ E) : e ∈ E ∪ F := mem_union_left _ he
  have hF {e} (he : e ∈ F) : e ∈ E ∪ F := mem_union_right _ he
  have hne {e f} (he : e ∈ E) (hf : f ∈ F) : f.2 ≠ e.2 :=
    fun heq => disjoint_left.mp h.disjoint (mem_image_of_mem _ he) (mem_image.mpr ⟨f,hf,heq⟩)
  refine ⟨?_,?_,?_,h.disjoint,?_,?_⟩
  · intro e he
    obtain ⟨hp,hg⟩ := h.guarded.high e (hF he)
    exact ⟨hp,hc.trans_le hg,hl.trans_le (Nat.mul_le_mul_left _ hg),(hd e he).1⟩
  · exact fun _ hx _ hy heq => h.single _ hy _ hx heq
  · intro e he
    obtain ⟨hsize,hpos,hsmall⟩ := hd e he
    refine ⟨hpos,?_,hsmall,?_,?_⟩
    · exact (Nat.add_le_add_right (Nat.add_le_add (h.guarded.sources _ (hF he)) hsize) 1).trans hb
    · exact fun f hf hneq hm => hneq ((h.guarded.source_iff _ (hF he) _ (hF hf)).mp hm)
    · exact fun u hu => h.guarded.free _ (ht hu) _ (hF he)
  · intro e he u hu
    rcases mem_union.mp hu with hu | hu
    · obtain ⟨f,hf,rfl⟩ := mem_image.mp (hw hu)
      exact fun hm => hne he hf ((h.guarded.source_iff _ (hE he) _ (hF hf)).mp hm)
    · exact h.guarded.free _ (ht hu) _ (hE he)
  · exact fun f hf e he hm => hne he hf ((h.guarded.source_iff _ (hF hf) _ (hE he)).mp hm).symm

theorem Lists.choose (h : Lists P d k R lower E U S r J Q)
    (hg : Guard R lower E U) (hev : EvenPoints E U) :
    ∃ C : ℕ → Row.Slot → ℕ, (∀ z ∈ slots J, C z.1 z.2 ∈ Q z) ∧
      Extension R lower E U (Row.collected S r C J) (U \ starts S r J) ∧
      ∀ W ⊆ (Row.collected S r C J).image Prod.fst,
        GridStep.Grid.Seams P d k E (Row.collected S r C J) W := by
  have hn : ∀ z ∈ slots J, cost (E.card + (slots J).card * 4) U.card < (Q z).card := by
    have hc : (slots J).card * 4 = 16 * J.card := by
      simp [slots, Row.Slot, Fintype.card_prod]
      omega
    rw [hc]
    exact h.enough
  obtain ⟨X,hX,hres⟩ := choose_slots h.three h.span hg hev h.starts_free h.separate h.pools hn
  refine ⟨fun n t => X (n,t),hX,?_,?_⟩
  · rw [collected]
    exact hres
  · rw [collected]
    intro W hw
    refine hres.seams h.cut_lt h.large h.bound h.stop_free hw ?_
    intro e he
    obtain ⟨z,hz,he⟩ := mem_biUnion.mp he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    have hloc := h.checked z hz _ (hX _ hz)
    exact ⟨hloc.upper i,hloc.pos i,hloc.small i⟩

theorem even_of_two (hP : P.value 2 % 2 = 1)
    (h : ∀ u ∈ points E U, ¬ 2 ∣ P.value 2 + u) : EvenPoints E U := by
  intro u hu
  have hm := h u hu
  omega

/-- The previously unassigned free positions can be added as reserved
points after selection of the grid batch. -/
def Reserve (R lower : ℕ) (E : Layout.Edges) (V : Finset ℕ) : Prop :=
  ∀ u ∈ V, u ≤ R*lower ∧ u % 2 = 0 ∧ ∀ x ∈ E, ¬ u ≡ x.1 [MOD x.2]

theorem Reserve.extend (h : Reserve R lower E V) (hg : Guard R lower E U)
    (he : EvenPoints E U) : Guard R lower E (U ∪ V) ∧ EvenPoints E (U ∪ V) := by
  constructor
  · refine ⟨hg.high, hg.sources, ?_, hg.source_iff, ?_⟩
    · intro u hu
      exact (mem_union.mp hu).elim (hg.ends u) (fun hv => (h u hv).1)
    · intro u hu
      exact (mem_union.mp hu).elim (hg.free u) (fun hv => (h u hv).2.2)
  · intro u hu
    rw [points, ← union_assoc] at hu
    exact (mem_union.mp hu).elim (he _) (fun hv => (h _ hv).2.1)

section Render

open GN06.ReuseRows GN06.ReuseBridge

variable {ι : Type*} {s j m δ : ℕ} {K : Reuse.Vec} {I : Finset ι} {t : ι → Reuse.Bits → ℕ}
  {X : ι → Fin (dimension s) → ℤ} {Y : ι → ℤ} {u v : ℕ → ℕ}

/-- All left endpoints belong either to an existing column's reserved
exits or to a pair at a free row. -/
theorem starts_subset (hs : S.Fits d j) (hsp : Spaced I t s m)
    (hc : Chosen S s K R lower δ U I X Y) (u v : ℕ → ℕ) :
    starts S (renderRows S K I t X Y u v) (range m \ covered I t s) ⊆
      reserved S s K U I X Y ∪
      (((range m \ covered I t s) \ windows I t s (2^s+1)).biUnion
        fun i => pair (u i) (v i)) := by
  have hr := hsp.rendered hc.allInterior u v (fun _ _ => 0)
  intro x hx
  obtain ⟨⟨i,z⟩,hi,hx⟩ := mem_biUnion.mp hx
  obtain ⟨l,_,rfl⟩ := mem_image.mp hx
  have hi' := (mem_product.mp hi).1
  have hb := (Row.back_iff (S := S) (L := renderRows S K I t X Y u v i) hs).mpr
    ⟨(l,z),rfl⟩
  rcases hr.left (mem_sdiff.mp hi').2 with hfree | ⟨a,ha,ω,hω,_,hcop⟩
  · have hoff : i ∉ windows I t s (2^s+1) := by
      intro hm
      obtain ⟨a,ha,ω,hω,n,hn,he⟩ := mem_windows_iff.mp hm
      have heq := (hr.placed a ha ω hω).2.1 n (Nat.le_of_lt_succ hn)
      rw [he,hfree] at heq
      cases heq
    refine mem_union_right _ (mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hi',hoff⟩,?_⟩)
    change Row.source S (renderRows S K I t X Y u v i) (l,z) ∈ _
    rw [hfree] at hb ⊢
    exact hb
  · refine mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨a,ha,?_⟩))
    change Row.source S (renderRows S K I t X Y u v i) (l,z) ∈ _
    rw [hcop] at hb ⊢
    exact back_mem hs hω (hr.placed a ha ω hω).1 hb

/-- Direct input to `GridStep.Grid.Good.render`. The extra set V may
contain any free-row positions reserved since the grid was chosen. -/
theorem choose_rendered (hs : S.Fits d j) (hsp : Spaced I t s m)
    (hc : Chosen S s K R lower δ U I X Y)
    (hev : EvenPoints ((diagram S s).batch K I X Y) (reserved S s K U I X Y))
    (hv : Reserve R lower ((diagram S s).batch K I X Y) V)
    (h : Lists P d k R lower ((diagram S s).batch K I X Y) (reserved S s K U I X Y ∪ V)
      S (renderRows S K I t X Y u v) (range m \ covered I t s) Q) :
    ∃ C₀ : ℕ → Row.Slot → ℕ,
      (∀ z ∈ slots (range m \ covered I t s), C₀ z.1 z.2 ∈ Q z) ∧
      GridStep.Grid.Seams P d k ((diagram S s).batch K I X Y)
        (Row.collected S (renderRows S K I t X Y u v) C₀ (range m \ covered I t s))
        (fresh I t s m u v C₀) := by
  obtain ⟨hg',hev'⟩ := hv.extend hc.guarded hev
  obtain ⟨C₀,hC,_,hseams⟩ := h.choose hg' hev'
  refine ⟨C₀,hC,hseams _ ?_⟩
  rw [(hsp.rendered hc.allInterior u v C₀).sources hsp hs]
  exact subset_union_left

end Render

/-! Selection of free pairs before choosing any middle centers. -/

abbrev Duo := ℕ × ℕ

def coord (x : Duo) (j : Bool) := Row.pick x.1 x.2 j

def state (x : Duo) (i : Index) := neighbor (coord x i.1) i.2

def states (x : Duo) := pair x.1 x.2

def Wide (x : Duo) : Prop := x.1 + 2 < x.2 ∨ x.2 + 2 < x.1

theorem mem_states {x : Duo} : u ∈ states x ↔ ∃ i, state x i = u := by
  rw [states,Row.mem_pair]
  exact ⟨fun ⟨j,k,h⟩ => ⟨(j,k),h⟩, fun ⟨⟨j,k⟩,h⟩ => ⟨j,k,h⟩⟩

theorem states_card (x : Duo) : (states x).card ≤ 4 := by
  have hm : states x = univ.image (state x) := by ext u; simp [mem_states]
  rw [hm]
  exact card_image_le.trans (by simp [Index,Fintype.card_prod])

/-- It suffices that each coordinate have at most N possible values.
The pair list itself can be a sparse subset of their product. -/
structure PairPool (R lower N : ℕ) (D : Finset Duo) : Prop where
  width : ∀ j, (D.image (fun x => coord x j)).card ≤ N
  short : ∀ j, ∀ x ∈ D, ∀ y ∈ D, coord x j < coord y j + lower
  valid : ∀ x ∈ D, ∀ j, coord x j % 2 = 1 ∧ coord x j + 1 ≤ R*lower

section Pairs

variable {N : ℕ} {Z : Finset Duo} {x y : Duo}

theorem PairPool.pos (h : PairPool R lower N Z) (hx : x ∈ Z) (j : Bool) : 0 < coord x j := by
  have := (h.valid _ hx j).1
  omega

theorem PairPool.fiber (h : PairPool R lower N Z) (j : Bool) {B : Finset Duo} (hs : B ⊆ Z)
    (he : ∀ x ∈ B, ∀ y ∈ B, coord x j = coord y j) : B.card ≤ N := by
  refine (card_le_card_of_injOn (fun x => coord x (!j)) ?_ ?_).trans (h.width (!j))
  · exact fun _ hx => mem_image_of_mem _ (hs hx)
  · intro x hx y hy hm
    have ht := he x hx y hy
    apply Prod.ext <;> cases j <;> simp [coord,Row.pick] at hm ht <;> assumption

theorem PairPool.loss {α : Type*} {T : Finset α} {test : α → Duo → Prop}
    (h : PairPool R lower N Z)
    (hbad : ∀ t ∈ T, ∃ j, ∀ x ∈ Z, ∀ y ∈ Z, test t x → test t y → coord x j = coord y j) :
    (losses T Z test).card ≤ T.card * N := by
  apply losses_card
  intro t ht
  obtain ⟨j,hj⟩ := hbad t ht
  apply h.fiber j (filter_subset _ _)
  intro x hx y hy
  exact hj _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 (mem_filter.mp hx).2 (mem_filter.mp hy).2

theorem PairPool.close (h : PairPool R lower N Z) :
    (Z.filter (fun x => ¬ Wide x)).card ≤ 5 * N := by
  have hw : (Z.image Prod.fst).card ≤ N := h.width true
  have hc : ((Z.image Prod.fst) ×ˢ range 5).card ≤ 5*N := by
    rw [card_product,card_range,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hw
  refine (card_le_card_of_injOn (fun x : Duo => (x.1,x.2+2-x.1)) ?_ ?_).trans hc
  · intro x hx
    obtain ⟨hz,hn⟩ := mem_filter.mp hx
    refine mem_product.mpr ⟨mem_image.mpr ⟨x,hz,rfl⟩,mem_range.mpr ?_⟩
    unfold Wide at hn
    dsimp
    omega
  · intro x hx y hy he
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    unfold Wide at hx' hy'
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp at h1 h2
    exact Prod.ext h1 (by omega)

theorem PairPool.state_inj (h : PairPool R lower N Z) (hx : x ∈ Z) (hw : Wide x) :
    Function.Injective (state x) := by
  have h1 : 0 < x.1 := h.pos hx true
  have h2 : 0 < x.2 := h.pos hx false
  unfold Wide at hw
  rintro ⟨j,k⟩ ⟨l,m⟩ he
  cases j <;> cases k <;> cases l <;> cases m <;>
    simp [state,coord,Row.pick,neighbor] at he ⊢ <;> omega

def pairCost (L H N : ℕ) := (4*L + 4*H + 5)*N

/-- The prefiltered exceptional set may depend on the previous pair.
Old primes forbid four fibers each. Reserved points forbid four more
fibers apiece. At most 5N pairs fail the separation test. -/
theorem choose_pair (hg : Guard R lower E U) (h : PairPool R lower N Z)
    (bad : Finset Duo) (hn : pairCost E.card U.card N + bad.card < Z.card) :
    ∃ x ∈ Z, x ∉ bad ∧ Wide x ∧ Disjoint (states x) U ∧ Reserve R lower E (states x) := by
  let clash : (ℕ × ℕ) × Index → Duo → Prop :=
    fun z x => state x z.2 ≡ z.1.1 [MOD z.1.2]
  let hit : ℕ × Index → Duo → Prop := fun z x => state x z.2 = z.1
  have h₁ : (losses (E ×ˢ univ) Z clash).card ≤ (E ×ˢ (univ : Finset Index)).card * N := by
    apply h.loss
    rintro ⟨e,i⟩ he
    have hp := (hg.high _ (mem_product.mp he).1).2
    refine ⟨i.1,?_⟩
    intro x hx y hy hx' hy'
    exact neighbor_congruent (h.pos hx i.1) (h.pos hy i.1)
      ((h.short _ _ hx _ hy).trans_le (Nat.add_le_add_left hp _))
      ((h.short _ _ hy _ hx).trans_le (Nat.add_le_add_left hp _)) (hx'.trans hy'.symm)
  have h₂ : (losses (U ×ˢ univ) Z hit).card ≤ (U ×ˢ (univ : Finset Index)).card * N := by
    apply h.loss
    rintro ⟨u,i⟩ _
    refine ⟨i.1,?_⟩
    intro x hx y hy hx' hy'
    exact neighbor_inj (h.pos hx i.1) (h.pos hy i.1) (hx'.trans hy'.symm)
  have htot : (((losses (E ×ˢ univ) Z clash ∪ losses (U ×ˢ univ) Z hit) ∪
      Z.filter (fun x => ¬ Wide x)) ∪ bad).card < Z.card := by
    refine lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add ?_ le_rfl)) hn
    refine (card_union_le _ _).trans ((Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add h₁ h₂)) h.close).trans ?_)
    simp [pairCost,Index,Fintype.card_prod]
    exact le_of_eq (by ring)
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card htot
  simp only [mem_union,not_or] at hx'
  refine ⟨x,hx,hx'.2,?_,?_,?_⟩
  · by_contra hw
    exact hx'.1.2 (mem_filter.mpr ⟨hx,hw⟩)
  · rw [disjoint_left]
    intro u hu hU
    obtain ⟨i,rfl⟩ := mem_states.mp hu
    exact avoids_loss hx hx'.1.1.2 (state x i,i) (by simp [hU]) rfl
  · intro u hu
    obtain ⟨i,rfl⟩ := mem_states.mp hu
    obtain ⟨ho,hb⟩ := h.valid _ hx i.1
    refine ⟨?_,?_,fun e he => avoids_loss hx hx'.1.1.1 (e,i) (by simp [he])⟩ <;>
      unfold state neighbor <;> split <;> omega

end Pairs

section Sequence

variable {N H : ℕ} {Z : ℕ → Finset Duo} {bad : ℕ → Duo → Finset Duo}
  {X X₀ : ℕ → Duo}

def reservedPairs (J : Finset ℕ) (X : ℕ → Duo) : Finset ℕ :=
  J.biUnion fun i => states (X i)

theorem pairs_card (J : Finset ℕ) (X : ℕ → Duo) :
    (reservedPairs J X).card ≤ J.card*4 :=
  card_biUnion_le_card_mul J _ _ (fun _ _ => states_card _)

theorem pairs_insert {i : ℕ} (hi : i ∉ J) (x : Duo) :
    reservedPairs (insert i J) (Function.update X i x) = reservedPairs J X ∪ states x := by
  unfold reservedPairs
  rw [biUnion_insert, Function.update_self, union_comm]
  congr 1
  apply biUnion_congr rfl
  intro j hj
  rw [Function.update_of_ne (by rintro rfl; contradiction : j ≠ i)]

/-- Only consecutive indices require a neighbor test. All other
distinct pairs are still required to have disjoint sets of sources. -/
structure Picked (R lower : ℕ) (E : Layout.Edges) (U : Finset ℕ)
    (J : Finset ℕ) (X₀ : ℕ → Duo) (Z : ℕ → Finset Duo) (bad : ℕ → Duo → Finset Duo)
    (X : ℕ → Duo) : Prop where
  listed : ∀ i ∈ J, X i ∈ Z i
  wide : ∀ i ∈ J, Wide (X i)
  off : ∀ i ∉ J, X i = X₀ i
  adjacent : ∀ i ∈ J, i+1 ∈ J → X (i+1) ∉ bad i (X i)
  separate : (J : Set ℕ).PairwiseDisjoint (fun i => states (X i))
  avoids : Disjoint (reservedPairs J X) U
  safe : Reserve R lower E (reservedPairs J X)

theorem Picked.insert {i : ℕ} {x : Duo} (h : Picked R lower E U J X₀ Z bad X)
    (hi : ∀ j ∈ J, j < i) (hx : x ∈ Z i) (hw : Wide x)
    (hh : ∀ j ∈ J, j+1 = i → x ∉ bad j (X j))
    (hd : Disjoint (states x) (U ∪ reservedPairs J X)) (hs : Reserve R lower E (states x)) :
    Picked R lower E U (insert i J) X₀ Z bad (Function.update X i x) := by
  have hn : i ∉ J := fun hm => (lt_irrefl _) (hi _ hm)
  have hup (j : ℕ) (hj : j ∈ J) : Function.update X i x j = X j :=
    Function.update_of_ne (hi _ hj).ne _ _
  obtain ⟨hdU,hdJ⟩ := disjoint_union_right.mp hd
  have hsep (j : ℕ) (hj : j ∈ J) : Disjoint (states x) (states (X j)) :=
    Disjoint.mono_right (fun _ hv => mem_biUnion.mpr ⟨j,hj,hv⟩) hdJ
  constructor
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · rw [Function.update_self]; exact hx
    · rw [hup j hj]; exact h.listed _ hj
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · rw [Function.update_self]; exact hw
    · rw [hup j hj]; exact h.wide _ hj
  · intro j hj
    simp only [mem_insert,not_or] at hj
    rw [Function.update_of_ne hj.1]
    exact h.off _ hj.2
  · intro j hj hk
    rcases mem_insert.mp hj with he | hj
    · rcases mem_insert.mp hk with he' | hk
      · omega
      · have := hi _ hk
        omega
    · rw [hup j hj]
      rcases mem_insert.mp hk with he | hk
      · rw [he,Function.update_self]
        exact hh j hj he
      · rw [hup _ hk]
        exact h.adjacent _ hj hk
  · intro j hj k hk hne
    change Disjoint (states (Function.update X i x j)) (states (Function.update X i x k))
    rcases mem_insert.mp hj with rfl | hjT
    · rcases mem_insert.mp hk with rfl | hk
      · contradiction
      · rw [Function.update_self,hup k hk]; exact hsep k hk
    · rcases mem_insert.mp hk with rfl | hk
      · rw [Function.update_self,hup j hjT]; exact (hsep j hjT).symm
      · rw [hup j hjT,hup k hk]; exact h.separate hjT hk hne
  · rw [pairs_insert hn,disjoint_union_left]
    exact ⟨h.avoids,hdU⟩
  · rw [pairs_insert hn]
    exact fun u hu => (mem_union.mp hu).elim (h.safe u) (hs u)

/-- Greedy choice in increasing order of the indices, with gaps allowed.
The bound H controls the number of incompatible next pairs for each
fixed previous pair on the list. -/
theorem choose_pairs (hg : Guard R lower E U) (hev : EvenPoints E U) (X₀ : ℕ → Duo)
    (hz : ∀ i ∈ J, PairPool R lower N (Z i))
    (hb : ∀ i ∈ J, i+1 ∈ J → ∀ x ∈ Z i, (bad i x).card ≤ H)
    (hn : ∀ i ∈ J, pairCost E.card (U.card + J.card*4) N + H < (Z i).card) :
    ∃ X, Picked R lower E U J X₀ Z bad X := by
  suffices ∀ T ⊆ J, ∃ X, Picked R lower E U T X₀ Z bad X from this J (Subset.refl _)
  intro T
  induction T using Finset.induction_on_max with
  | empty =>
    intro _
    exact ⟨X₀,by simp,by simp,by simp,by simp,
      by simp [Set.PairwiseDisjoint],by simp [reservedPairs],by simp [Reserve,reservedPairs]⟩
  | insert i T hi ih =>
    intro hsub
    have ht := (subset_insert i T).trans hsub
    have hi' := hsub (mem_insert_self i T)
    obtain ⟨X,hX⟩ := ih ht
    let excluded := if i-1 ∈ T then bad (i-1) (X (i-1)) else ∅
    have hex : excluded.card ≤ H := by
      unfold excluded
      split
      next h =>
        have := hi _ h
        exact hb _ (ht h) (by rwa [show i-1+1=i by omega]) _ (hX.listed _ h)
      next => simp
    have hc : (U ∪ reservedPairs T X).card ≤ U.card + J.card*4 :=
      (card_union_le _ _).trans (Nat.add_le_add le_rfl
        ((pairs_card _ _).trans (Nat.mul_le_mul_right _ (card_le_card ht))))
    have hcost : pairCost E.card (U ∪ reservedPairs T X).card N + excluded.card < (Z i).card := by
      apply lt_of_le_of_lt _ (hn i hi')
      apply Nat.add_le_add _ hex
      exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨x,hx,hbad,hw,hd,hs⟩ :=
      choose_pair (hX.safe.extend hg hev).1 (hz _ hi') excluded hcost
    refine ⟨_,hX.insert hi hx hw ?_ hd hs⟩
    intro j hj he
    have hj' : i-1=j := by omega
    simpa [excluded,hj',hj] using hbad

end Sequence

/-! Combining free rows and middle slots. A local list is supplied for
each allowed adjacent pair of endpoint rows, before either selection. -/

section LocalRows

variable {T : Finset ℕ} {Z : ℕ → Finset Duo} {bad : ℕ → Duo → Finset Duo}
  {M : ℕ → Duo → Row} {X X₀ : ℕ → Duo} {N H : ℕ}

def array (M : ℕ → Duo → Row) (X : ℕ → Duo) : ℕ → Row := fun i => M i (X i)

/-- Only the rows outside the variable set T are tested here. -/
structure Fixed (S : Segment) (r : ℕ → Row) (J U : Finset ℕ) : Prop where
  starts_free : starts S r J ⊆ U
  separate : (slots J : Set Address).PairwiseDisjoint (fun i => ports (incoming S r i))

theorem Fixed.insert_pairs (h : Fixed S (array M X₀) (J \ T) U)
    (hM : ∀ i ∈ T, ∀ x : Duo, M i x = Row.free x.1 x.2)
    (hz : ∀ i ∈ T, PairPool R lower N (Z i))
    (hp : Picked R lower E U T X₀ Z bad X) :
    Fixed S (array M X) J (U ∪ reservedPairs T X) ∧
    ∀ m ∈ T, m ∉ J → states (X m) ⊆ (U ∪ reservedPairs T X) \ starts S (array M X) J := by
  have classify (z : Address) (hz' : z ∈ slots J) (w : ℕ)
      (hw : w ∈ ports (incoming S (array M X) z)) :
      (z.1 ∈ T ∧ state (X z.1) z.2 = w) ∨
      (z ∈ slots (J \ T) ∧ w ∈ ports (incoming S (array M X₀) z)) := by
    obtain ⟨l,_,rfl⟩ := mem_image.mp hw
    by_cases ht : z.1 ∈ T
    · left
      refine ⟨ht,?_⟩
      unfold incoming array
      rw [hM _ ht]
      rfl
    · right
      refine ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨(mem_product.mp hz').1,ht⟩,mem_univ _⟩,?_⟩
      have he : incoming S (array M X) z l = incoming S (array M X₀) z l := by
        unfold incoming array
        rw [hp.off _ ht]
      rw [he]
      exact ports_mem _ _
  have hin {z : Address} {w} (hz' : z.1 ∈ T) (he : state (X z.1) z.2 = w) :
      w ∈ reservedPairs T X :=
    mem_biUnion.mpr ⟨_,hz',mem_states.mpr ⟨_,he⟩⟩
  have hout {z : Address} {w} (hz' : z ∈ slots (J \ T))
      (hw : w ∈ ports (incoming S (array M X₀) z)) : w ∈ U :=
    h.starts_free (mem_biUnion.mpr ⟨_,hz',hw⟩)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro w hw
    obtain ⟨z,hz',hw'⟩ := mem_biUnion.mp hw
    rcases classify z hz' w hw' with ⟨ht,he⟩ | ⟨ho,he⟩
    · exact mem_union_right _ (hin ht he)
    · exact mem_union_left _ (hout ho he)
  · intro z h₁ z' h₂ hne
    apply disjoint_left.mpr
    intro w hw hw'
    rcases classify z h₁ w hw with ⟨ht,he⟩ | ⟨ho,he⟩ <;>
      rcases classify z' h₂ w hw' with ⟨ht',he'⟩ | ⟨ho',he'⟩
    · have eq : z.1 = z'.1 := by
        by_contra hneq
        exact disjoint_left.mp (hp.separate ht ht' hneq)
          (mem_states.mpr ⟨_,he⟩) (mem_states.mpr ⟨_,he'⟩)
      rw [← eq] at he'
      have hslot := (hz _ ht).state_inj (hp.listed _ ht) (hp.wide _ ht) (he.trans he'.symm)
      exact hne (Prod.ext eq hslot)
    · exact disjoint_left.mp hp.avoids (hin ht he) (hout ho' he')
    · exact disjoint_left.mp hp.avoids (hin ht' he') (hout ho he)
    · exact disjoint_left.mp (h.separate ho ho' hne) he he'

  · intro m hm hm' w hw
    have hres : w ∈ reservedPairs T X := mem_biUnion.mpr ⟨m,hm,hw⟩
    refine mem_sdiff.mpr ⟨mem_union_right _ hres,?_⟩
    intro hstart
    obtain ⟨z,hz',hw'⟩ := mem_biUnion.mp hstart
    rcases classify z hz' w hw' with ⟨ht,he⟩ | ⟨ho,he⟩
    · have hne : m ≠ z.1 := fun h => hm' (h.symm ▸ (mem_product.mp hz').1)
      exact disjoint_left.mp (hp.separate hm ht hne) hw (mem_states.mpr ⟨_,he⟩)
    · exact disjoint_left.mp hp.avoids hres (hout ho he)

/-- A pair at a variable row comes from the chosen list and is wide.
At other rows it is the fixed original value. -/
def Allowed (T : Finset ℕ) (X₀ : ℕ → Duo) (Z : ℕ → Finset Duo) (i : ℕ) (x : Duo) : Prop :=
  (i ∈ T → x ∈ Z i ∧ Wide x) ∧ (i ∉ T → x = X₀ i)

theorem Picked.allowed (h : Picked R lower E U T X₀ Z bad X) (i : ℕ) :
    Allowed T X₀ Z i (X i) := ⟨fun hi => ⟨h.listed _ hi,h.wide _ hi⟩,h.off _⟩

/-- At each joint only its two endpoint rows enter these hypotheses.
The lists may vary arbitrarily with the endpoints and the slot. -/
def Middle (P : Layout) (d k R lower L H : ℕ) (S : Segment)
    (M : ℕ → Duo → Row) (J T : Finset ℕ) (X₀ : ℕ → Duo) (Z : ℕ → Finset Duo)
    (bad : ℕ → Duo → Finset Duo) : Prop :=
  ∀ i ∈ J, ∀ x y, Allowed T X₀ Z i x → Allowed T X₀ Z (i+1) y →
    (i ∈ T → i+1 ∈ T → y ∉ bad i x) → ∀ t : Row.Slot,
    let a : Ends := fun l => Row.source S (M i x) (l,t)
    let b : Ends := fun l => Row.target S (M (i+1) y) (l,t)
    ∃ D : Finset ℕ, Pool R lower a b D ∧ (∀ c ∈ D, Local P d k a b c) ∧
      cost (L + 16 * J.card) (H + T.card * 4) < D.card

/-- Inputs before any of the free rows or ordinary centers are chosen. -/
structure Supply (P : Layout) (d k R lower : ℕ) (E : Layout.Edges) (U : Finset ℕ)
    (S : Segment) (M : ℕ → Duo → Row) (J T : Finset ℕ) (X₀ : ℕ → Duo)
    (Z : ℕ → Finset Duo) (bad : ℕ → Duo → Finset Duo) (N H : ℕ) : Prop where
  three : 3 ≤ lower
  span : R < lower
  cut_lt : cut d k < lower
  large : scale k < 2*lower
  bound : R*lower + 2*scale k + 1 ≤ Layout.bound k
  fixed : Fixed S (array M X₀) (J \ T) U
  edit : ∀ i ∈ T, ∀ x : Duo, M i x = Row.free x.1 x.2
  pairs : ∀ i ∈ T, PairPool R lower N (Z i)
  neighbors : ∀ i ∈ T, i+1 ∈ T → ∀ x ∈ Z i, (bad i x).card ≤ H
  enough : ∀ i ∈ T, pairCost E.card (U.card + T.card*4) N + H < (Z i).card
  middle : Middle P d k R lower E.card U.card S M J T X₀ Z bad

/-- Only the endpoints change. The low residues are the same for all choices. -/
def withEnds (P : Layout) (x y : Duo) : Layout :=
  { P with start₁ := x.1, start₂ := x.2, stop₁ := y.1, stop₂ := y.2 }

theorem Supply.lists {m : ℕ} (h : Supply P d k R lower E U S M J T X₀ Z bad N H)
    (hp : Picked R lower E U T X₀ Z bad X) (hm : m ∈ T) (hm' : m ∉ J) :
    ∃ Q, Lists (withEnds P (X 0) (X m)) d k R lower E (U ∪ reservedPairs T X)
      S (array M X) J Q := by
  obtain ⟨hfixed,hstop⟩ := h.fixed.insert_pairs h.edit h.pairs hp
  have hslot (z : Address) (hz : z ∈ slots J) :
      ∃ D : Finset ℕ, Pool R lower (incoming S (array M X) z) (outgoing S (array M X) z) D ∧
        (∀ c ∈ D, Local P d k (incoming S (array M X) z) (outgoing S (array M X) z) c) ∧
        cost (E.card + 16 * J.card) (U.card + T.card * 4) < D.card :=
    h.middle z.1 (mem_product.mp hz).1 _ _ (hp.allowed z.1) (hp.allowed (z.1+1))
      (hp.adjacent z.1) z.2
  let Q : Address → Finset ℕ := fun z => if hz : z ∈ slots J then (hslot z hz).choose else ∅
  have hQ (z : Address) (hz : z ∈ slots J) :
      Pool R lower (incoming S (array M X) z) (outgoing S (array M X) z) (Q z) ∧
        (∀ c ∈ Q z, Local P d k (incoming S (array M X) z) (outgoing S (array M X) z) c) ∧
        cost (E.card + 16 * J.card) (U.card + T.card * 4) < (Q z).card := by
    rw [show Q z = (hslot z hz).choose by simp [Q,hz]]
    exact (hslot z hz).choose_spec
  refine ⟨Q,h.three,h.span,h.cut_lt,h.large,h.bound,hfixed.starts_free,
    hstop m hm hm',hfixed.separate,fun z hz => (hQ z hz).1,?_,?_⟩
  · intro z hz c hc
    have hloc := (hQ z hz).2.1 c hc
    exact ⟨hloc.upper,hloc.pos,hloc.small⟩
  intro z hz
  have hc := (card_union_le U (reservedPairs T X)).trans
    (Nat.add_le_add le_rfl (pairs_card _ _))
  apply lt_of_le_of_lt _ (hQ z hz).2.2
  unfold cost
  omega

theorem Supply.choose {m : ℕ} (h : Supply P d k R lower E U S M J T X₀ Z bad N H)
    (hg : Guard R lower E U) (he : EvenPoints E U) (hm : m ∈ T) (hm' : m ∉ J) :
    ∃ (X : ℕ → Duo) (C₀ : ℕ → Row.Slot → ℕ), Picked R lower E U T X₀ Z bad X ∧
      ∀ W ⊆ (Row.collected S (array M X) C₀ J).image Prod.fst,
        GridStep.Grid.Seams (withEnds P (X 0) (X m)) d k E (Row.collected S (array M X) C₀ J) W := by
  obtain ⟨X,hp⟩ := choose_pairs hg he X₀ h.pairs h.neighbors h.enough
  obtain ⟨Q,hq⟩ := h.lists hp hm hm'
  obtain ⟨hg',he'⟩ := hp.safe.extend hg he
  obtain ⟨C₀,_,_,hc⟩ := hq.choose hg' he'
  exact ⟨X,C₀,hp,hc⟩

end LocalRows

/-! Specialization to the selected translate grid. -/

section Join

open GN06.ReuseRows GN06.ReuseBridge

variable {s j δ : ℕ} {G : GridStep.Grid S s}
  {value : ℕ → ℕ} {I : Finset ℕ} {X : ℕ → Translate.Supply.Anchor s} {Y : ℕ → ℤ}

/-- A single selected pair can be evaluated at its own row without
specifying a choice at any other row. -/
def gridRow (G : GridStep.Grid S s) (j : ℕ) (I : Finset ℕ)
    (X : ℕ → Translate.Supply.Anchor s) (Y : ℕ → ℤ) (i : ℕ) (x : Duo) : Row :=
  renderRows S G.C.weights I (G.t (advance j)) X Y (fun _ => x.1) (fun _ => x.2) i

theorem array_eq_render
    (hg : G.Good (advance j)) (hi : I ⊆ G.positions (advance j))
    (hc : Chosen S s G.C.weights R lower δ U I X Y) (A : ℕ → Duo) :
    array (gridRow G j I X Y) A =
      renderRows S G.C.weights I (G.t (advance j)) X Y (fun i => (A i).1) (fun i => (A i).2) := by
  have hsp := hg.spaced hi
  funext i
  have h₁ := hsp.rendered hc.allInterior (fun _ => (A i).1) (fun _ => (A i).2) (fun _ _ => 0)
  have h₂ := hsp.rendered hc.allInterior (fun n => (A n).1) (fun n => (A n).2) (fun _ _ => 0)
  unfold array gridRow
  by_cases hm : i ∈ windows I (G.t (advance j)) s (2^s+1)
  · obtain ⟨a,ha,ω,hω,n,hn,he⟩ := mem_windows_iff.mp hm
    have hr₁ := (h₁.placed a ha ω hω).2.1 n (Nat.le_of_lt_succ hn)
    have hr₂ := (h₂.placed a ha ω hω).2.1 n (Nat.le_of_lt_succ hn)
    rw [he] at hr₁ hr₂
    exact hr₁.trans hr₂.symm
  · exact (h₁.off i hm).trans (h₂.off i hm).symm

/-- Finite data before any new free center or intermediate center has
been selected. T includes both endpoint rows. Both pairs are chosen
after the grid, so its extra reserve U can be empty. -/
def JoinSupply (G : GridStep.Grid S s) (j : ℕ) (value : ℕ → ℕ) (U I : Finset ℕ)
    (X : ℕ → Translate.Supply.Anchor s) (Y : ℕ → ℤ) : Prop :=
  let k := advance j
  let E := (diagram S s).batch G.C.weights I X Y
  let V := reserved S s G.C.weights U I X Y
  ∃ (P : Layout) (T : Finset ℕ) (X₀ : ℕ → Duo) (Z : ℕ → Finset Duo)
    (bad : ℕ → Duo → Finset Duo) (N H : ℕ),
    P.value = value ∧ 0 ∈ T ∧ copies k ∈ T ∧
    (∀ x ∈ Z 0, ∀ y ∈ Z (copies k), Wide x → Wide y → (withEnds P x y).Low (2^s) k) ∧
    EvenPoints E V ∧
    Supply P (2^s) k (4*copies k) (scale k/2+1) E V S
      (gridRow G j I X Y) (G.ordinary k I) T X₀ Z bad N H

/-- The `Join` interface used by `Translate.Grid.CanJoin`. The existing
grid remains fixed throughout both finite choices. -/
theorem JoinSupply.join (h : JoinSupply G j value U I X Y)
    (hs : S.Fits (2^s) j) (hg : G.Good (advance j)) (hi : I ⊆ G.positions (advance j))
    (hc : Chosen S s G.C.weights (4*copies (advance j)) (scale (advance j)/2+1) δ U I X Y) :
    Translate.Grid.Join G j value I X Y := by
  obtain ⟨P,T,X₀,Z,bad,N,H,hv,h0,hm,hl,hev,hsup⟩ := h
  have hm' : copies (advance j) ∉ G.ordinary (advance j) I :=
    fun hmem => (lt_irrefl _) (mem_range.mp (mem_sdiff.mp hmem).1)
  obtain ⟨A,C₀,hA,hseams⟩ := hsup.choose hc.guarded hev hm hm'
  let u := fun i => (A i).1
  let v := fun i => (A i).2
  have hsp := hg.spaced hi
  have hr := hsp.rendered hc.allInterior u v C₀
  have hlow := hl _ (hA.listed _ h0) _ (hA.listed _ hm) (hA.wide _ h0) (hA.wide _ hm)
  refine ⟨withEnds P (A 0) (A (copies (advance j))),hv,hlow,u,v,C₀,
    ⟨rfl,rfl⟩,⟨rfl,rfl⟩,?_⟩
  rw [array_eq_render hg hi hc] at hseams
  apply hseams
  exact (subset_union_left.trans (hr.sources hsp hs).symm.subset)

end Join

end
end GN06.Ordinary

namespace GN06.Ordinary
open GN06.Segments GN06.Obstruction GN06.GridBatch Finset
open GN06.ReuseRows GN06.ReuseBridge

noncomputable section
open scoped Classical

variable {s j k m n d δ R lower : ℕ} {S : Segment}
  {G : GridStep.Grid S s} {P : Layout} {I U J T : Finset ℕ} {r : ℕ → Row}
  {X : ℕ → Translate.Supply.Anchor s} {Y : ℕ → ℤ}
  {A A₀ : ℕ → Duo} {Z : ℕ → Finset Duo} {bad : ℕ → Duo → Finset Duo}
  {N H : ℕ}
/-! Fixed columns at different heights are separated by monotonicity
of all the source positions. For this part any member of each list
witnesses a strict inequality, even before resolving collisions. -/

section Position

def Rising (S : Segment) (r : ℕ → Row) (m : ℕ) : Prop :=
  ∀ n < m, ∀ e f, Row.source S (r n) e < Row.source S (r (n+1)) f

theorem Rising.lt (h : Rising S r m) {l n : ℕ} (hlt : l < n) (hn : n ≤ m) (e f : Row.Edge) :
    Row.source S (r l) e < Row.source S (r n) f := by
  induction n, hlt using Nat.le_induction with
  | base => exact h _ hn e f
  | succ n hn' ih => exact (ih (by omega)).trans (h n hn f f)

theorem target_source (hs : S.Fits d j) (L : Row) (t : Row.Slot) (e : Row.Edge) :
    ∃ l, Row.target S L (l,t) ≤ Row.source S L e + 1 := by
  cases L with
  | free a b =>
    refine ⟨e.2.1,?_⟩
    simp only [Row.target,Row.source,neighbor]
    split <;> omega
  | copied u v =>
    obtain ⟨_,_,h1,h2,h3,_⟩ := hs
    refine ⟨e.1,?_⟩
    have ht : Row.pick S.input₁ S.input₂ t.1 ≤ S.input₂ := by
      unfold Row.pick
      split <;> omega
    have he : S.output₁ ≤ Row.pick S.output₁ S.output₂ e.2.1 := by
      unfold Row.pick
      split <;> omega
    simp only [Row.target,Row.source,neighbor]
    split <;> omega

theorem step_lt (hs : S.Fits d j) (e f : Row.Edge)
    (h : ∃ C, ∀ i, 3 ≤ label (incoming S r (n,e.2)) (outgoing S r (n,e.2)) C i) :
    Row.source S (r n) e < Row.source S (r (n+1)) f := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨l,hl⟩ := target_source hs (r (n+1)) e.2 f
  have h1 : 3 ≤ C - Row.source S (r n) e := hC (false,e.1)
  have h2 : 3 ≤ Row.target S (r (n+1)) (l,e.2) - neighbor C l := hC (true,l)
  unfold neighbor at h2
  split at h2 <;> omega

theorem rising_of_lists {E : Layout.Edges} {V : Finset ℕ} {centers : ℕ → Row.Slot → ℕ}
    {M : ℕ → Duo → Row} {L : ℕ}
    (hs : S.Fits d j) (hl : 3 ≤ lower)
    (hg : Guard R lower (Row.collected S (array M A) centers J) U)
    (h : Middle P d k R lower L H S M (range m \ J) T A₀ Z bad)
    (hp : Picked R lower E V T A₀ Z bad A) :
    Rising S (array M A) m := by
  intro n hn e f
  apply step_lt hs
  by_cases hm : n ∈ J
  · refine ⟨centers n e.2,?_⟩
    rintro ⟨_|_,l⟩
    · have hi := hg.high _ (mem_biUnion.mpr ⟨n,hm,
        mem_union_left _ (mem_image_of_mem _ (mem_univ (l,e.2)))⟩)
      exact hl.trans hi.2
    · have hi := hg.high _ (mem_biUnion.mpr ⟨n,hm,
        mem_union_right _ (mem_image_of_mem _ (mem_univ (l,e.2)))⟩)
      exact hl.trans hi.2
  · obtain ⟨D,hd,_,hn'⟩ := h n (mem_sdiff.mpr ⟨mem_range.mpr hn,hm⟩) _ _
      (hp.allowed n) (hp.allowed (n+1)) (hp.adjacent n) e.2
    obtain ⟨C,hC⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hn')
    exact ⟨C,fun i => hl.trans ((hd.good C hC).high i).2⟩

theorem output_bound (hs : S.Fits d j) (t : Row.Slot) :
    neighbor (Row.pick S.output₁ S.output₂ t.1) t.2 ≤ Layout.bound j := by
  have hback := (Row.back_iff (S := S) (L := Row.free S.output₁ S.output₂) hs).mpr
    ⟨(true,t),rfl⟩
  change neighbor (Row.pick S.output₁ S.output₂ t.1) t.2 ∈ pair S.output₁ S.output₂ at hback
  obtain ⟨_,_,_,_,_,_,_,hlast,_,hlayers,_⟩ := hs
  rw [← hlast] at hback
  simp only [Block.last, Block.layer, le_refl, dite_true] at hback
  exact (hlayers _ _ hback).2.2

theorem output_slot (hs : S.Fits d j) {t u : Row.Slot}
    (he : neighbor (Row.pick S.output₁ S.output₂ t.1) t.2 =
      neighbor (Row.pick S.output₁ S.output₂ u.1) u.2) : t = u := by
  obtain ⟨_,h0,h1,h2,h3,_⟩ := hs
  rcases t with ⟨i,l⟩
  rcases u with ⟨i',l'⟩
  cases i <;> cases i' <;> cases l <;> cases l' <;>
    simp [neighbor,Row.pick] at he ⊢ <;> omega

theorem final_slot {z : Reuse.Vec} (hs : S.Fits d j)
    (hz : Interior (2^s) z)
    (hsep : ∀ i < dimension s, ∀ i' < dimension s, i ≠ i' →
      δ < (z i - z i').natAbs)
    (hδ : Layout.bound j ≤ δ) {e f : Row.Edge}
    (he : Row.source S (copied z (2^s)) e = Row.source S (copied z (2^s)) f) :
    e.2 = f.2 := by
  simp only [Row.source, copied, pick_pos] at he
  apply output_slot hs
  have hb := output_bound hs e.2
  have hb' := output_bound hs f.2
  have he' : 6*2^s+index e.1 < dimension s := by
    unfold dimension
    have := index_lt e.1
    omega
  have hf' : 6*2^s+index f.1 < dimension s := by
    unfold dimension
    have := index_lt f.1
    omega
  by_cases h : 6*2^s+index e.1 = 6*2^s+index f.1
  · rw [h] at he
    exact Nat.add_left_cancel he
  · have := hsep _ he' _ hf' h
    have h1 := hz _ he'
    have h2 := hz _ hf'
    omega

end Position

section GridPositions

/-- All free rows, including the start and the final endpoint pair. -/
def freeRows (G : GridStep.Grid S s) (k : ℕ) (I : Finset ℕ) : Finset ℕ :=
  range (copies k + 1) \ windows I (G.t k) s (2^s+1)

theorem free_ends (hg : G.Good k) (hi : I ⊆ G.positions k) :
    0 ∈ freeRows G k I ∧ copies k ∈ freeRows G k I := by
  have hsp := hg.spaced hi
  exact ⟨mem_sdiff.mpr ⟨mem_range.mpr (by omega),
    fun hw => (lt_irrefl _) (hsp.row_bounds hw).1⟩,
    mem_sdiff.mpr ⟨mem_range.mpr (by omega),fun hw => (lt_irrefl _) (hsp.row_bounds hw).2⟩⟩

theorem free_gridRow (hg : G.Good (advance j)) (hi : I ⊆ G.positions (advance j))
    (hc : Chosen S s G.C.weights R lower δ U I X Y)
    (i : ℕ) (hi' : i ∈ freeRows G (advance j) I) (x : Duo) :
    gridRow G j I X Y i x = Row.free x.1 x.2 :=
  ((hg.spaced hi).rendered hc.allInterior (fun _ => x.1) (fun _ => x.2)
    (fun _ _ => 0)).off i (mem_sdiff.mp hi').2

/-- A nonfree left endpoint of an ordinary joint is the last row of
a retained column. -/
theorem fixed_copy (hg : G.Good (advance j)) (hi : I ⊆ G.positions (advance j))
    (hc : Chosen S s G.C.weights R lower δ U I X Y)
    {i : ℕ} (hi' : i ∈ G.ordinary (advance j) I \ freeRows G (advance j) I) (A : ℕ → Duo) :
    ∃ a ∈ I, ∃ ω ∈ words (bits s), array (gridRow G j I X Y) A i =
      copied (vertices (diagram S s) G.C.weights (Intersections.extendZero (X a)) (Y a) ω)
        (2^s) := by
  obtain ⟨hi',hn⟩ := mem_sdiff.mp hi'
  obtain ⟨hbound,hout⟩ := mem_sdiff.mp hi'
  have hw : i ∈ windows I (G.t (advance j)) s (2^s+1) := by
    by_contra h
    exact hn (mem_sdiff.mpr ⟨mem_range.mpr ((mem_range.mp hbound).trans (by omega)),h⟩)
  obtain ⟨a,ha,ω,hω,n,hnum,hn⟩ := mem_windows_iff.mp hw
  have he : n = 2^s := by
    have : ¬ n < 2^s := fun h =>
      hout (mem_windows_iff.mpr ⟨a,ha,ω,hω,n,h,hn⟩)
    omega
  subst n
  have hr := (hg.spaced hi).rendered hc.allInterior (fun i => (A i).1) (fun i => (A i).2)
    (fun _ _ => 0)
  refine ⟨a,ha,ω,hω,?_⟩
  rw [array_eq_render hg hi hc,← hn]
  exact (hr.placed a ha ω hω).2.1 _ le_rfl

theorem fixed_of_rising (hs : S.Fits (2^s) j)
    (hg : G.Good (advance j)) (hi : I ⊆ G.positions (advance j))
    (hc : Chosen S s G.C.weights R lower δ U I X Y) (hδ : Layout.bound j ≤ δ)
    (ha : ∀ i ∉ freeRows G (advance j) I, A i = A₀ i)
    (hrise : Rising S (array (gridRow G j I X Y) A) (copies (advance j))) :
    Fixed S (array (gridRow G j I X Y) A₀)
      (G.ordinary (advance j) I \ freeRows G (advance j) I)
      (reserved S s G.C.weights U I X Y) := by
  let M := gridRow G j I X Y
  let L := G.ordinary (advance j) I \ freeRows G (advance j) I
  have inrow (z : Address) (hz : z ∈ slots L) : z.1 ∈ L := (mem_product.mp hz).1
  have hb (z : Address) (hz : z ∈ slots L) : z.1 ≤ copies (advance j) :=
    (mem_range.mp (mem_sdiff.mp (mem_sdiff.mp (inrow _ hz)).1).1).le
  have hsame (z : Address) (hz : z ∈ slots L) (l : Bool) :
      incoming S (array M A₀) z l = Row.source S (array M A z.1) (l,z.2) := by
    unfold incoming array
    rw [ha _ (mem_sdiff.mp (inrow _ hz)).2]
  constructor
  · intro w hw
    obtain ⟨z,hz,hw⟩ := mem_biUnion.mp hw
    obtain ⟨l,_,rfl⟩ := mem_image.mp hw
    obtain ⟨a,ha,ω,hω,he⟩ := fixed_copy hg hi hc (inrow _ hz) A₀
    have hmem := (Row.back_iff (S := S) (L := array M A₀ z.1) hs).mpr ⟨(l,z.2),rfl⟩
    change array M A₀ z.1 = _ at he
    change Row.source S (array M A₀ z.1) (l,z.2) ∈ _
    rw [he] at hmem ⊢
    exact mem_union_left _ (mem_biUnion.mpr ⟨a,ha,
      back_mem hs hω ((hc.safe _ ha).interior _ hω) hmem⟩)
  · intro z hz z' hz' hn
    apply disjoint_left.mpr
    intro w hw hw'
    obtain ⟨l,_,rfl⟩ := mem_image.mp hw
    obtain ⟨l',_,he⟩ := mem_image.mp hw'
    rw [hsame _ hz,hsame _ hz'] at he
    rcases lt_trichotomy z.1 z'.1 with h | h | h
    · exact (hrise.lt h (hb _ hz') (l,z.2) (l',z'.2)).ne he.symm
    · obtain ⟨a,ha,ω,hω,hcopy⟩ := fixed_copy hg hi hc (inrow _ hz) A
      change array M A z.1 = _ at hcopy
      rw [← h,hcopy] at he
      have hs' := hc.safe a ha
      have hslot := final_slot hs (hs'.interior _ hω) (hs'.separated _ hω) hδ he
      exact hn (Prod.ext h hslot.symm)
    · exact (hrise.lt h (hb _ hz) (l',z'.2) (l,z.2)).ne he

end GridPositions

section Bounds

theorem scales (k d : ℕ) (hk : 1 ≤ k) :
    2 ≤ copies k ∧ 3 ≤ scale k/2+1 ∧ 4*copies k < scale k/2+1 ∧
      cut d k < scale k/2+1 ∧ scale k < 2*(scale k/2+1) := by
  have h₂ : 2 ≤ copies k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have h₈ : 8 * copies k ≤ scale k := by
    rw [copies,show 8 = (2:ℕ)^3 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega : 3+k ≤ 4*k)
  have hcut : 2 * cut d k ≤ scale k := by
    calc
      _ ≤ 2 * (k * copies k) := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
      _ ≤ 2 * (copies k * copies k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
      _ = 2^(k+k+1) := by rw [copies, ← Nat.pow_add, Nat.pow_succ']
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega : k+k+1 ≤ 4*k)
  omega

theorem count_positions (hg : G.Good k) (hi : I ⊆ G.positions k)
    (hc : Chosen S s G.C.weights R lower δ ∅ I X Y) :
    let m := copies k
    let E := (diagram S s).batch G.C.weights I X Y
    let V := reserved S s G.C.weights ∅ I X Y
    E.card + 16*(G.ordinary k I).card ≤ 16*m ∧ V.card ≤ 8*m ∧ (freeRows G k I).card ≤ m+1 := by
  have hsp := hg.spaced hi
  obtain ⟨hsub,hcount⟩ := covered_count hsp
  have hcard := (card_le_card hsub).trans_eq (card_range _)
  have hsize : I.card * 2^bits s ≤ copies k :=
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))).trans
      (hcount.symm.le.trans hcard)
  refine ⟨?_,?_,?_⟩
  · have hr := hsp.rendered hc.allInterior (fun _ => 0) (fun _ => 0) (fun _ _ => 0)
    have hb := collected_batch S _ _ hr.placed
    have he : ((diagram S s).batch G.C.weights I X Y).card ≤ 16*(covered I (G.t k) s).card := by
      rw [← hb]
      exact Row.collected_card
    simp only [GridStep.Grid.ordinary,GridStep.Grid.interior,card_sdiff_of_subset hsub,card_range]
    omega
  · have ht := reserved_card S s G.C.weights ∅ I X Y
    rw [card_empty,add_zero,mul_left_comm I.card 8] at ht
    exact ht.trans (Nat.mul_le_mul_left _ hsize)
  · exact (card_le_card (sdiff_subset : freeRows G k I ⊆ range (copies k+1))).trans_eq
      (card_range _)

theorem cost_limits {m L D T J : ℕ} (hm : 2 ≤ m)
    (he : L + 16*J ≤ 16*m) (hd : D ≤ 8*m) (ht : T ≤ m+1) :
    pairCost L (D + T*4) N ≤ 128*m*N ∧ cost (L + 16*J) (D + T*4) ≤ 256*m := by
  constructor
  · apply Nat.mul_le_mul_right
    omega
  · unfold cost
    omega

end Bounds

section Data

variable {value : ℕ → ℕ}

/-- A local form of the remaining joint inputs. The variable m is the
number of joints. A pair list needs more than 128*m*N + H elements,
with at most N options per coordinate and H incompatible successors.
Every allowed adjacent pair needs more than 256*m candidates per slot.
Both endpoint pairs are selected after choosing the grid. -/
def Data (G : GridStep.Grid S s) (j : ℕ) (value : ℕ → ℕ) (I : Finset ℕ)
    (X : ℕ → Translate.Supply.Anchor s) (Y : ℕ → ℤ) : Prop :=
  let k := advance j
  let m := copies k
  let R := 4*m
  let lower := scale k/2+1
  let M := gridRow G j I X Y
  let T := freeRows G k I
  ∃ (P : Layout) (Z : ℕ → Finset Duo) (bad : ℕ → Duo → Finset Duo) (N H : ℕ),
    P.value = value ∧
    (∀ x ∈ Z 0, ∀ y ∈ Z m, Wide x → Wide y → (withEnds P x y).Low (2^s) k) ∧
    (∀ i ∈ T, PairPool R lower N (Z i) ∧ 128*m*N + H < (Z i).card) ∧
    (∀ i ∈ T, i+1 ∈ T → ∀ x ∈ Z i, (bad i x).card ≤ H) ∧
    ∀ i ∈ G.ordinary k I, ∀ x y, Allowed T (fun _ => (0,0)) Z i x →
      Allowed T (fun _ => (0,0)) Z (i+1) y →
      (i ∈ T → i+1 ∈ T → y ∉ bad i x) → ∀ t : Row.Slot,
      let a : Ends := fun l => Row.source S (M i x) (l,t)
      let b : Ends := fun l => Row.target S (M (i+1) y) (l,t)
      ∃ D : Finset ℕ, Pool R lower a b D ∧ (∀ c ∈ D, Local P (2^s) k a b c) ∧
        256*m < D.card

theorem JoinSupply.of_data (h : Data G j value I X Y) (hs : S.Fits (2^s) j)
    (hj : 6 ≤ j) (hg : G.Good (advance j)) (hi : I ⊆ G.positions (advance j))
    (hc : Chosen S s G.C.weights (4*copies (advance j)) (scale (advance j)/2+1) δ ∅ I X Y)
    (hδ : Layout.bound j ≤ δ)
    (hev : EvenPoints ((diagram S s).batch G.C.weights I X Y)
      (reserved S s G.C.weights ∅ I X Y)) :
    JoinSupply G j value ∅ I X Y := by
  let k := advance j
  let E := (diagram S s).batch G.C.weights I X Y
  let V := reserved S s G.C.weights ∅ I X Y
  let J := G.ordinary k I
  let T := freeRows G k I
  let M := gridRow G j I X Y
  let A₀ : ℕ → Duo := fun _ => (0,0)
  have hk : 1 ≤ advance j := (show 1 ≤ 5*j by omega).trans (big_advance hj)
  obtain ⟨P,Z,bad,N,H,hv,hl,hz,hbad,hmid⟩ := h
  obtain ⟨hm,h3,hspan,hcut,hlarge⟩ := scales k (2^s) hk
  obtain ⟨hc1,hc2,hc3⟩ := count_positions hg hi hc
  obtain ⟨hc4,hc5⟩ := cost_limits (N := N) hm hc1 hc2 hc3
  obtain ⟨h0,hend⟩ := free_ends hg hi
  have hpair : ∀ i ∈ T, PairPool (4*copies k) (scale k/2+1) N (Z i) :=
    fun i hi => (hz i hi).1
  have hn : ∀ i ∈ T, pairCost E.card (V.card + T.card*4) N + H < (Z i).card :=
    fun i hi => lt_of_le_of_lt (Nat.add_le_add_right hc4 _) (hz i hi).2
  have hlocal : Middle P (2^s) k (4*copies k) (scale k/2+1) E.card V.card S M J T A₀ Z bad := by
    intro i hi x y hx hy hxy t
    obtain ⟨D,hd,hd',hsize⟩ := hmid i hi x y hx hy hxy t
    exact ⟨D,hd,hd',lt_of_le_of_lt hc5 hsize⟩
  obtain ⟨A,hp⟩ := choose_pairs hc.guarded hev A₀ hpair hbad hn
  have hr := (hg.spaced hi).rendered hc.allInterior (fun n => (A n).1)
    (fun n => (A n).2) (fun _ _ => 0)
  have hguard := hc.placed_guard hr.placed
  rw [← array_eq_render hg hi hc A] at hguard
  have hrise := rising_of_lists hs h3 hguard hlocal hp
  have hfixed := fixed_of_rising hs hg hi hc hδ hp.off hrise
  exact ⟨P,T,A₀,Z,bad,N,H,hv,h0,hend,hl,hev,h3,hspan,hcut,hlarge,
    GridStep.Grid.scale_cap _,hfixed,free_gridRow hg hi hc,hpair,hbad,hn,hlocal⟩

variable {B : GridStep.AnchorBox s} {C : B.ChainFor S} {cell : B.Cell C}
  {base : Translate.Supply.Anchor s} {ρ : ℤ} {prior : ℕ → ℕ} {reserve : Finset ℤ}

theorem even_screened (hs : S.Fits (2^s) j) (hk : Translate.Supply.firstIndex (2^s) s ≤ j)
    (hB : B.Ready S (advance j)) (hy : base ∈ cell.points)
    (hr : GridStep.Grid.ColumnResidues S s j B.M prior ρ B.c)
    (hp : Translate.Bounds.Protected (2^s) j B.M prior value reserve)
    (hc : Translate.Grid.Picked cell base j δ ∅ value I X Y) :
    EvenPoints ((diagram S s).batch C.weights I X Y)
      (reserved S s C.weights ∅ I X Y) := by
  let P : Layout := ⟨value,∅,0,0,0,0⟩
  have hg := hB.good (T := cell) hy
  have hb := GridStep.Grid.cutoff_at_start (Translate.Supply.index_parts hk).2.1
  have h2 := (show 2 ≤ 239 by decide).trans hb.1
  have h2' := (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))).trans hb.2
  have h2p : 2 ∣ B.M := hr.small_dvd 2 h2 Nat.prime_two
  have h2u : 2 ∈ S.used (cut (2^s) j) := mem_union_left _
    (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h2),Nat.prime_two⟩)
  have h2v : value 2 % 2 = S.value 2 % 2 := by
    apply Int.natCast_modEq_iff.mp
    rw [hp.1 2 h2p]
    have hz : (0:ℤ) ≡ ρ [ZMOD (2:ℤ)] := Int.modEq_of_dvd (by simpa using hr.even)
    simpa only [add_zero,Nat.cast_ofNat] using (hz.add_left (prior 2:ℤ)).trans (hr.match_old 2 h2u)
  have h2s : S.value 2 % 2 = 1 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := hs
    exact h
  apply even_of_two (P := P) (h2v.trans h2s)
  intro u hu
  rcases mem_union.mp hu with hu | hu
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hu
    exact GridStep.Grid.Screened.batch_low (P := P) hc.screened hg hB.subset hr hp hs
      e he 2 h2' Nat.prime_two
  · exact GridStep.Grid.Screened.terminal_low (P := P) hc.screened hg hB.subset hr hp hs
      u hu 2 h2' Nat.prime_two

theorem Data.join_of_le (h : Data (B.grid C base) j value I X Y) (hs : S.Fits (2^s) j)
    (hk : Translate.Supply.firstIndex (2^s) s ≤ j) (hB : B.Ready S (advance j))
    (hy : base ∈ cell.points) (hr : GridStep.Grid.ColumnResidues S s j B.M prior ρ B.c)
    (hp : Translate.Bounds.Protected (2^s) j B.M prior value reserve)
    (hc : Translate.Grid.Picked cell base j δ ∅ value I X Y) (hδ : Layout.bound j ≤ δ) :
    Translate.Grid.Join (B.grid C base) j value I X Y := by
  have hg := hB.good (T := cell) hy
  have hev := even_screened hs hk hB hy hr hp hc
  have hj := (show 6 ≤ 8 by decide).trans (Translate.Supply.index_parts hk).1
  exact (JoinSupply.of_data h hs hj hg hc.subset hc.chosen hδ hev).join hs hg hc.subset hc.chosen

/-- The separation used in the translation selection is ten times the
old bound. No extra high-label reservations for either endpoint pair
are needed. -/
theorem Data.join (h : Data (B.grid C base) j value I X Y) (hs : S.Fits (2^s) j)
    (hk : Translate.Supply.firstIndex (2^s) s ≤ j) (hB : B.Ready S (advance j))
    (hy : base ∈ cell.points) (hr : GridStep.Grid.ColumnResidues S s j B.M prior ρ B.c)
    (hp : Translate.Bounds.Protected (2^s) j B.M prior value reserve)
    (hc : Translate.Grid.Picked cell base j (1000 * (scale j)^2) ∅ value I X Y) :
    Translate.Grid.Join (B.grid C base) j value I X Y :=
  h.join_of_le hs hk hB hy hr hp hc (Nat.mul_le_mul_right _ (by decide : 100 ≤ 1000))

end Data



end
end GN06.Ordinary
