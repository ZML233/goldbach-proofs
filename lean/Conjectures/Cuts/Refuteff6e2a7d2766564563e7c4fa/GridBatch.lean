import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.GridClash

/-!
Successively select whole grids in a common lattice, protecting every
source in both directions and every terminal port. The candidate pools
may have already undergone arbitrary sieves. All counts below are finite.
-/

namespace GN06.GridBatch

open GN06.Reuse GN06.ReuseBridge GN06.ReuseRows GN06.Intersections
open GN06.Segments GN06.GridClash Finset

noncomputable section
open scoped Classical

/-- An existing list of sources and labels, with a set of points kept
free for later use. The empty list also allows initial reserved points. -/
structure Guard (R lower : ℕ) (E : Layout.Edges) (U : Finset ℕ) : Prop where
  high : ∀ x ∈ E, x.2.Prime ∧ lower ≤ x.2
  sources : ∀ x ∈ E, x.1 ≤ R*lower
  ends : ∀ u ∈ U, u ≤ R*lower
  source_iff : ∀ x ∈ E, ∀ y ∈ E, y.1 ≡ x.1 [MOD x.2] ↔ y.2 = x.2
  free : ∀ u ∈ U, ∀ x ∈ E, ¬ u ≡ x.1 [MOD x.2]

def points (E : Layout.Edges) (U : Finset ℕ) : Finset ℕ :=
  E.image Prod.fst ∪ U

variable {E F : Layout.Edges} {U V : Finset ℕ} {R lower : ℕ}

theorem Guard.empty (h : ∀ u ∈ U, u ≤ R*lower) : Guard R lower ∅ U :=
  ⟨by simp, by simp, h, by simp, by simp⟩

theorem Guard.bound (h : Guard R lower E U) {u : ℕ} (hu : u ∈ points E U) :
    u ≤ R*lower := by
  rcases mem_union.mp hu with hu | hu
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact h.sources x hx
  · exact h.ends u hu

/-- No label is shared, and neither list hits any of the other list's
sources or reserved points. -/
structure Apart (E : Layout.Edges) (U : Finset ℕ) (F : Layout.Edges) (V : Finset ℕ) : Prop where
  labels : Disjoint (E.image Prod.snd) (F.image Prod.snd)
  left : ∀ x ∈ E, ∀ u ∈ points F V, ¬ u ≡ x.1 [MOD x.2]
  right : ∀ y ∈ F, ∀ u ∈ points E U, ¬ u ≡ y.1 [MOD y.2]

theorem Apart.symm (h : Apart E U F V) : Apart F V E U :=
  ⟨h.labels.symm, h.right, h.left⟩

theorem Apart.cross (h : Apart E U F V) {x y : ℕ × ℕ} (hx : x ∈ E) (hy : y ∈ F) :
    y.1 ≡ x.1 [MOD x.2] ↔ y.2 = x.2 := by
  have hn := h.left x hx y.1 (mem_union_left _ (mem_image_of_mem _ hy))
  have hd : y.2 ≠ x.2 := fun heq => disjoint_left.mp h.labels (mem_image_of_mem _ hx)
    (mem_image.mpr ⟨y,hy,heq⟩)
  exact iff_of_false hn hd

theorem Guard.union (h : Guard R lower E U) (h' : Guard R lower F V)
    (ha : Apart E U F V) : Guard R lower (E ∪ F) (U ∪ V) := by
  constructor
  · intro x hx
    exact (mem_union.mp hx).elim (h.high x) (h'.high x)
  · intro x hx
    exact (mem_union.mp hx).elim (h.sources x) (h'.sources x)
  · intro u hu
    exact (mem_union.mp hu).elim (h.ends u) (h'.ends u)
  · intro x hx y hy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact h.source_iff x hx y hy
    · exact ha.cross hx hy
    · exact ha.symm.cross hx hy
    · exact h'.source_iff x hx y hy
  · intro u hu x hx
    rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hx with hx | hx
    · exact h.free u hu x hx
    · exact ha.right x hx u (mem_union_right _ hu)
    · exact ha.left x hx u (mem_union_right _ hu)
    · exact h'.free u hu x hx

/-! Each forbidden equation has at most one solution on a suitable
coordinate line in the fine box. -/

inductive Check where
  | inside (t : GridClash.Test)
  | label (x : ℕ × ℕ) (e : Reuse.Edge) (a : Bits)
  | newPrime (u : ℕ) (e : Reuse.Edge) (a : Bits) (r : ℤ)
  | oldPrime (x : ℕ × ℕ) (p : Mark) (a : Bits)

variable {n d s : ℕ} (D : Diagram n d s) (K : Vec) (A : ℤ)

def checks (T : Finset Mark) (R δ : ℕ) (E : Layout.Edges) (U : Finset ℕ) : Finset Check :=
  (tests D T R δ).image Check.inside ∪
  (E ×ˢ D.edges ×ˢ words d).image (fun z => Check.label z.1 z.2.1 z.2.2) ∪
  (points E U ×ˢ D.edges ×ˢ words d ×ˢ window R).image
    (fun z => Check.newPrime z.1 z.2.1 z.2.2.1 z.2.2.2) ∪
  (E ×ˢ T ×ˢ words d).image (fun z => Check.oldPrime z.1 z.2.1 z.2.2)

def bad : Check → Vec → Prop
  | .inside t => fun θ => expression D K A t θ = 0
  | .label x e a => fun θ => D.primeLabel K θ e a - x.2 = 0
  | .newPrime u e a r => fun θ =>
      D.src K θ A e a - u - r * D.primeLabel K θ e a = 0
  | .oldPrime x p a => fun θ =>
      atMark D K A θ a p % (x.2 : ℤ) = (x.1 : ℤ) % (x.2 : ℤ)

def Clean (T : Finset Mark) (R δ : ℕ) (E : Layout.Edges) (U : Finset ℕ) (θ : Vec) : Prop :=
  ∀ t ∈ checks D T R δ E U, ¬ bad D K A t θ

/-- With at most L previous incidences and H reserved points, this
many coordinate tests suffice for the standard diagram. -/
def budget (s R δ L H : ℕ) : ℕ :=
  let B := 2^bits s
  let W := 16 * 2^s
  standardCost s R δ + L*(W*B) + (L+H)*(W*(B*(2*R+1))) + L*((W+8)*B)

theorem checks_card (S : Segment) (s R δ : ℕ) {L H : ℕ}
    (he : E.card ≤ L) (hu : U.card ≤ H) :
    (checks (diagram S s) (allMarks S s) R δ E U).card ≤ budget s R δ L H := by
  have hw := (diagram S s).width
  have hpt : (points E U).card ≤ L+H :=
    (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans he) hu)
  unfold checks
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · exact card_image_le.trans ((tests_card _ _ _ _).trans (standard_cost_le S s R δ))
      · apply card_image_le.trans
        simp only [card_product, card_words]
        exact Nat.mul_le_mul he (Nat.mul_le_mul_right _ hw)
    · apply card_image_le.trans
      simp only [card_product, card_words, window_card]
      exact Nat.mul_le_mul hpt (Nat.mul_le_mul_right _ hw)
  · apply card_image_le.trans
    simp only [card_product, card_words]
    exact Nat.mul_le_mul he (Nat.mul_le_mul_right _ (allMarks_card S s))

variable {D K A} {M q δ : ℕ} {T : Finset Mark} {θ : Vec}
  {c : Fin n → ℤ}

theorem checks_thin (hn : 0 < n) (hs : Spacious K 2 d) (ht : ∀ p ∈ T, p.1 < n)
    (hM : 1 < M) (hk : ∀ i < d, (M : ℤ) ∣ K i) (hold : Guard R lower E U)
    (hwide : M * (mass K d + 1) < lower) (hq : q ≤ lower)
    (A : ℤ) (t : Check) (hm : t ∈ checks D T R δ E U) :
    OnLines (box M c (fun _ => q)) (fun x => bad D K A t (extendZero x)) := by
  simp only [checks, mem_union] at hm
  rcases hm with ((hm | hm) | hm) | hm
  · obtain ⟨t,h,rfl⟩ := mem_image.mp hm
    exact thin_on_lines _ hn (tests_thin hs ht A t h)
  · obtain ⟨⟨x,e,a⟩,h,rfl⟩ := mem_image.mp hm
    simp only [mem_product] at h
    have h₁ := D.layered _ h.2.1
    have hne : e.u ≠ e.v := fun h₂ => h₁.2.2 (congrArg D.side h₂)
    exact thin_on_lines _ hn (label_old_label_thin (grid D.F K a d)
      (layered_fits h₁) hne x.2)
  · obtain ⟨⟨u,e,a,r⟩,h,rfl⟩ := mem_image.mp hm
    simp only [mem_product] at h
    exact thin_on_lines _ hn (source_old_offset_thin A a K
      (layered_fits (D.layered _ h.2.1)) D.edges_fit r u)
  · obtain ⟨⟨x,p,a⟩,h,rfl⟩ := mem_image.mp hm
    simp only [mem_product] at h
    obtain ⟨hp,hl⟩ := hold.high x h.1
    exact old_prime_on_lines D.H D.F a (A := A) (h := p.2)
      (r := (x.1 : ℤ) % (x.2 : ℤ)) ⟨p.1,ht p h.2.1⟩ hM hk hp
      (hwide.trans_le hl) (hq.trans hl)

/-- Positions corresponding to extra marks, such as the last row. -/
def values (D : Diagram n d s) (K θ : Vec) (A : ℤ) (B : Finset Mark) : Finset ℕ :=
  (words d ×ˢ B).image fun t => (atMark D K A θ t.1 t.2).toNat

variable {x : ℕ × ℕ} {u : ℕ} {e : Reuse.Edge} {a : Bits} {p : Mark} {B : Finset Mark}

theorem Clean.inside (h : Clean D K A T R δ E U θ) : Avoids D K A T R δ θ := by
  intro t ht
  exact h (.inside t) (mem_union_left _ (mem_union_left _
    (mem_union_left _ (mem_image_of_mem _ ht))))

theorem Clean.disjoint (h : Clean D K A T R δ E U θ)
    (hg : Size D K θ A T R lower) :
    Disjoint (E.image Prod.snd) ((D.inner K θ A).image Prod.snd) := by
  rw [disjoint_left]
  intro z hz hz'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨y,hy,heq⟩ := mem_image.mp hz'
  obtain ⟨e,he,hy⟩ := mem_biUnion.mp hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  have ht : Check.label x e a ∈ checks D T R δ E U :=
    mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨(x,e,a),by simp [hx,he,ha],rfl⟩)))
  apply h _ ht
  change D.primeLabel K θ e a - x.2 = 0
  have hl := hg.labels _ he _ ha
  dsimp only [Diagram.incidence] at heq
  omega

/-- A new prime may not hit any old point. Divisibility reduces to
a bounded list of exact integer equalities. -/
theorem Clean.new_free (h : Clean D K A T R δ E U θ)
    (hg : Size D K θ A T R lower) (ht : Ports D T)
    (hold : Guard R lower E U) (he : e ∈ D.edges) (ha : a ∈ words d)
    (hu : u ∈ points E U) :
    ¬ u ≡ (D.incidence K θ A e a).1 [MOD (D.incidence K θ A e a).2] := by
  intro hc
  have hs := hg.marks _ (ht.present _ he) _ ha
  rw [at_source] at hs
  have hl := hg.labels _ he _ ha
  have hu' := hold.bound hu
  have hp := Nat.modEq_iff_dvd.mp hc
  simp only [Diagram.incidence, Int.toNat_of_nonneg hs.1,
    Int.toNat_of_nonneg (by omega : 0 ≤ D.primeLabel K θ e a)] at hp
  obtain ⟨r,hr⟩ := hp
  rw [Int.mul_comm] at hr
  have hle : lower ≤ (D.primeLabel K θ e a).natAbs := by omega
  have hb : (r * D.primeLabel K θ e a).natAbs ≤ R * lower := by omega
  rw [Int.natAbs_mul] at hb
  have hw : r ∈ window R := window_mem.mpr
    (Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ hle).trans hb) hg.pos)
  have hm : Check.newPrime u e a r ∈ checks D T R δ E U :=
    mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨(u,e,a,r),by simp [hu,he,ha,hw],rfl⟩))
  exact h _ hm (Int.sub_eq_zero.mpr hr)

/-- Any old prime must also miss all new marked positions. -/
theorem Clean.old_free (h : Clean D K A T R δ E U θ)
    (hg : Size D K θ A T R lower) (hx : x ∈ E) (hp : p ∈ T) (ha : a ∈ words d) :
    ¬ (atMark D K A θ a p).toNat ≡ x.1 [MOD x.2] := by
  intro hc
  have hm : Check.oldPrime x p a ∈ checks D T R δ E U :=
    mem_union_right _ (mem_image.mpr ⟨(x,p,a),by simp [hx,hp,ha],rfl⟩)
  apply h _ hm
  have hh := Nat.modEq_iff_dvd.mp hc.symm
  rw [Int.toNat_of_nonneg (hg.marks _ hp _ ha).1] at hh
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hh)

theorem Clean.apart (h : Clean D K A T R δ E U θ)
    (hg : Size D K θ A T R lower) (ht : Ports D T)
    (hold : Guard R lower E U) (hb : B ⊆ T) :
    Apart E U (D.inner K θ A) (values D K θ A B) := by
  refine ⟨h.disjoint hg,?_,?_⟩
  · intro x hx u hu
    rcases mem_union.mp hu with hu | hu
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
      obtain ⟨e,he,hy⟩ := mem_biUnion.mp hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      have hv := h.old_free hg hx (ht.present e he) ha
      rw [at_source] at hv
      exact hv
    · obtain ⟨⟨a,p⟩,hap,rfl⟩ := mem_image.mp hu
      obtain ⟨ha,hp⟩ := mem_product.mp hap
      exact h.old_free hg hx (hb hp) ha
  · intro y hy u hu
    obtain ⟨e,he,hy⟩ := mem_biUnion.mp hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact h.new_free hg ht hold he ha hu

theorem Clean.guard (h : Clean D K A T R δ E U θ)
    (hg : Size D K θ A T R lower) (ht : Ports D T)
    (hk : Spacious K 2 d)
    (hp : ∀ e ∈ D.edges, ∀ a ∈ words d, (D.primeLabel K θ e a).toNat.Prime)
    (hb : B ⊆ T) (hex : ∀ p ∈ B, p ∉ D.edges.image source) :
    Guard R lower (D.inner K θ A) (values D K θ A B) := by
  refine ⟨?_,?_,?_,h.inside.source_iff hk hg ht,?_⟩
  · intro y hy
    obtain ⟨e,he,hy⟩ := mem_biUnion.mp hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    refine ⟨hp e he a ha,?_⟩
    have hl := hg.labels _ he _ ha
    dsimp only [Diagram.incidence]
    omega
  · intro y hy
    obtain ⟨e,he,hy⟩ := mem_biUnion.mp hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    have hs := (hg.marks _ (ht.present _ he) _ ha).2
    rw [at_source] at hs
    dsimp only [Diagram.incidence]
    omega
  · intro u hu
    obtain ⟨⟨a,p⟩,hap,rfl⟩ := mem_image.mp hu
    obtain ⟨ha,hp'⟩ := mem_product.mp hap
    have hs := (hg.marks _ (hb hp') _ ha).2
    dsimp only at hs ⊢
    omega
  · intro u hu
    obtain ⟨⟨a,p⟩,hap,rfl⟩ := mem_image.mp hu
    obtain ⟨ha,hp'⟩ := mem_product.mp hap
    exact h.inside.extra hg ht (hb hp') (hex p hp') ha

/-! Specialization to the actual diagram with two copies in each row. -/

variable {S : Segment} {b₀ k : ℕ}

def terminals (S : Segment) (s : ℕ) (K θ : Vec) (A : ℤ) : Finset ℕ :=
  values (diagram S s) K θ A (finalMarks S s)

theorem terminals_card (S : Segment) (s : ℕ) (K θ : Vec) (A : ℤ) :
    (terminals S s K θ A).card ≤ 8 * 2^bits s := by
  unfold terminals values
  apply card_image_le.trans
  rw [card_product, card_words, Nat.mul_comm]
  apply Nat.mul_le_mul_right
  unfold finalMarks
  exact card_image_le.trans_eq (by simp)

theorem back_mem (hs : S.Fits b₀ k) (ha : a ∈ words (bits s))
    (hz : Interior (2^s) (vertices (diagram S s) K θ A a))
    (hu : u ∈ Row.back S (copied (vertices (diagram S s) K θ A a) (2^s))) :
    u ∈ terminals S s K θ A := by
  obtain ⟨i,rfl⟩ := (Row.back_iff hs).mp hu
  have hp : (6 * 2^s + index i.1, exits S (slot i.2)) ∈ finalMarks S s :=
    mem_image.mpr ⟨(index i.1,slot i.2),
      mem_product.mpr ⟨mem_range.mpr (index_lt _),mem_range.mpr (slot_lt _)⟩,rfl⟩
  rw [final_source S hz]
  unfold terminals values
  exact mem_image.mpr ⟨(a,6 * 2^s + index i.1,exits S (slot i.2)),
    mem_product.mpr ⟨ha,hp⟩,rfl⟩

/-- Arithmetic conditions on the common lattice and its grid strides. -/
structure Frame (s : ℕ) (K : Vec) (M q lower : ℕ) : Prop where
  modulus : 1 < M
  multiple : ∀ i < bits s, (M : ℤ) ∣ K i
  spacious : Spacious K 2 (bits s)
  wide : M * (mass K (bits s) + 1) < lower
  short : q ≤ lower

variable {ι κ : Type*} {L H : ℕ}

/-- The candidates left after other sieves, prior to all the high-prime
collision checks. Only a joint lower bound over the shifts is used. -/
structure Supply (S : Segment) (s : ℕ) (K : Vec) (M q R lower δ L H : ℕ)
    (J : Finset κ) (shift : κ → ℤ) (pool : κ → Finset (Fin (dimension s) → ℤ)) : Prop where
  lattice : ∃ c, ∀ j ∈ J, pool j ⊆ box M c (fun _ => q)
  size : ∀ j ∈ J, ∀ x ∈ pool j,
    Size (diagram S s) K (extendZero x) (shift j) (allMarks S s) R lower
  interior : ∀ j ∈ J, ∀ x ∈ pool j, ∀ a ∈ words (bits s),
    Interior (2^s) (vertices (diagram S s) K (extendZero x) (shift j) a)
  prime : ∀ j ∈ J, ∀ x ∈ pool j, ∀ e ∈ (diagram S s).edges, ∀ a ∈ words (bits s),
    ((diagram S s).primeLabel K (extendZero x) e a).toNat.Prime
  count : J.card * (budget s R δ L H * q^(dimension s)) < q * ∑ j ∈ J, (pool j).card

/-- Append one whole grid, preserving both directions of every
congruence condition, with a disjoint set of labels. -/
theorem choose_next {J : Finset κ} {shift : κ → ℤ} {pool : κ → Finset (Fin (dimension s) → ℤ)}
    (hs : S.Fits b₀ k) (hf : Frame s K M q lower)
    (hold : Guard R lower E U) (he : E.card ≤ L) (hu : U.card ≤ H)
    (h : Supply S s K M q R lower δ L H J shift pool) :
    ∃ j ∈ J, ∃ x ∈ pool j,
      Safe S s K (extendZero x) (shift j) δ ∧
      Apart E U ((diagram S s).inner K (extendZero x) (shift j))
        (terminals S s K (extendZero x) (shift j)) ∧
      Guard R lower (((diagram S s).inner K (extendZero x) (shift j)) ∪ E)
        (terminals S s K (extendZero x) (shift j) ∪ U) := by
  obtain ⟨c,hsub⟩ := h.lattice
  have hn : 0 < dimension s := by unfold dimension; omega
  have ht := standard_ports hs s
  have hc := Nat.mul_le_mul_left J.card
    (Nat.mul_le_mul_right (q^(dimension s)) (checks_card S s R δ he hu))
  obtain ⟨j,hj,x,hx,hclean⟩ := choose_avoiding J
    (checks (diagram S s) (allMarks S s) R δ E U) pool
    (fun j t x => bad (diagram S s) K (shift j) t (extendZero x)) (by have := hf.modulus; omega)
    hsub (fun j _ => checks_thin hn hf.spacious ht.bounded
      hf.modulus hf.multiple hold hf.wide hf.short (shift j))
    (Nat.lt_of_le_of_lt hc h.count)
  have hh : Clean (diagram S s) K (shift j) (allMarks S s) R δ E U (extendZero x) := hclean
  have hg := h.size j hj x hx
  have hb : finalMarks S s ⊆ allMarks S s := fun _ hp => mem_union_right _ hp
  have ha := hh.apart hg ht hold hb
  have hg' := hh.guard hg ht hf.spacious (h.prime j hj x hx) hb
    (fun _ hp => final_not_source S hp)
  exact ⟨j,hj,x,hx,hh.inside.safe hs hf.spacious hg (h.interior j hj x hx),
    ha,hg'.union hold ha.symm⟩

/-! Finite iteration. Each individual pool and its center may depend
on the place where the grid is to be installed. -/

def reserved (S : Segment) (s : ℕ) (K : Vec) (U : Finset ℕ) (I : Finset ι)
    (X : ι → Fin (dimension s) → ℤ) (A : ι → ℤ) : Finset ℕ :=
  (I.biUnion fun i => terminals S s K (extendZero (X i)) (A i)) ∪ U

theorem reserved_card (S : Segment) (s : ℕ) (K : Vec) (U : Finset ℕ) (I : Finset ι)
    (X : ι → Fin (dimension s) → ℤ) (A : ι → ℤ) :
    (reserved S s K U I X A).card ≤ I.card * (8*2^bits s) + U.card := by
  refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  apply card_biUnion_le.trans
  simpa using sum_le_card_nsmul I
    (fun i => (terminals S s K (extendZero (X i)) (A i)).card)
    (8*2^bits s) (fun i _ => terminals_card _ _ _ _ _)

structure Chosen (S : Segment) (s : ℕ) (K : Vec) (R lower δ : ℕ)
    (U : Finset ℕ) (I : Finset ι) (X : ι → Fin (dimension s) → ℤ) (A : ι → ℤ) : Prop where
  safe : ∀ i ∈ I, Safe S s K (extendZero (X i)) (A i) δ
  across : DistinctAcross I (fun i => (diagram S s).inner K (extendZero (X i)) (A i))
  guarded : Guard R lower ((diagram S s).batch K I X A) (reserved S s K U I X A)

variable {I : Finset ι} {X : ι → Fin (dimension s) → ℤ} {Y : ι → ℤ} {i : ι}

theorem Chosen.isolated (h : Chosen S s K R lower δ U I X Y) : Isolated S K I X Y :=
  ⟨fun i hi => (h.safe i hi).isolated, h.across⟩

theorem Chosen.empty (h : ∀ u ∈ U, u ≤ R*lower) :
    Chosen S s K R lower δ U ∅ X Y := by
  refine ⟨by simp, by simp [DistinctAcross], ?_⟩
  rw [Diagram.batch, reserved, biUnion_empty, biUnion_empty, empty_union]
  exact Guard.empty h

theorem update_union {α β γ : Type*} [DecidableEq γ]
    (T : α → β → Finset γ) {X : ι → α} {Y : ι → β}
    (x : α) (y : β) (hi : i ∉ I) :
    ((insert i I).biUnion fun j => T (Function.update X i x j) (Function.update Y i y j)) =
      T x y ∪ (I.biUnion fun j => T (X j) (Y j)) := by
  rw [biUnion_insert, Function.update_self, Function.update_self]
  congr 1
  apply biUnion_congr rfl
  intro j hj
  have hne : j ≠ i := fun he => hi (he ▸ hj)
  rw [Function.update_of_ne hne, Function.update_of_ne hne]

theorem update_distinct {α β : Type*} (T : α → β → Layout.Edges)
    {X : ι → α} {Y : ι → β} {x : α} {y : β} (hi : i ∉ I)
    (hd : DistinctAcross I (fun j => T (X j) (Y j)))
    (hn : Disjoint ((I.biUnion fun j => T (X j) (Y j)).image Prod.snd)
      ((T x y).image Prod.snd)) :
    DistinctAcross (insert i I) (fun j => T (Function.update X i x j) (Function.update Y i y j)) := by
  have hv (j) (hj : j ∈ I) : j ≠ i := fun he => hi (he ▸ hj)
  have hsep (j) (hj : j ∈ I) : Disjoint ((T (X j) (Y j)).image Prod.snd)
      ((T x y).image Prod.snd) := by
    apply Disjoint.mono_left _ hn
    exact image_mono _ (fun _ hz => mem_biUnion.mpr ⟨j,hj,hz⟩)
  intro a ha₀ b hb₀ hne
  dsimp only
  rcases mem_insert.mp ha₀ with rfl | ha
  · rcases mem_insert.mp hb₀ with rfl | hb
    · exact False.elim (hne rfl)
    · rw [Function.update_self, Function.update_self,
        Function.update_of_ne (hv b hb), Function.update_of_ne (hv b hb)]
      exact (hsep b hb).symm
  · rcases mem_insert.mp hb₀ with rfl | hb
    · rw [Function.update_self, Function.update_self,
        Function.update_of_ne (hv a ha), Function.update_of_ne (hv a ha)]
      exact hsep a ha
    · rw [Function.update_of_ne (hv a ha), Function.update_of_ne (hv a ha),
        Function.update_of_ne (hv b hb), Function.update_of_ne (hv b hb)]
      exact hd a ha b hb hne

theorem Chosen.insert {x : Fin (dimension s) → ℤ} {y : ℤ}
    (h : Chosen S s K R lower δ U I X Y) (hi : i ∉ I)
    (hs : Safe S s K (extendZero x) y δ)
    (hd : Disjoint (((diagram S s).batch K I X Y).image Prod.snd)
      (((diagram S s).inner K (extendZero x) y).image Prod.snd))
    (hg : Guard R lower (((diagram S s).inner K (extendZero x) y) ∪
        (diagram S s).batch K I X Y)
      (terminals S s K (extendZero x) y ∪ reserved S s K U I X Y)) :
    Chosen S s K R lower δ U (insert i I) (Function.update X i x) (Function.update Y i y) := by
  constructor
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · rw [Function.update_self, Function.update_self]
      exact hs
    · have hn : j ≠ i := fun he => hi (he ▸ hj)
      rw [Function.update_of_ne hn, Function.update_of_ne hn]
      exact h.safe j hj
  · exact update_distinct (fun u v => (diagram S s).inner K (extendZero u) v)
      hi h.across hd
  · unfold Diagram.batch reserved
    rw [update_union (fun u v => (diagram S s).inner K (extendZero u) v) x y hi,
      update_union (fun u v => terminals S s K (extendZero u) v) x y hi, union_assoc]
    exact hg

/-- For every site, one of its shifts and one anchor from the
corresponding candidate pool can be selected simultaneously. The bounds
on earlier incidences and terminal ports are uniform over all subsets. -/
theorem choose_many (I : Finset ι) (J : ι → Finset κ) (shift : ι → κ → ℤ)
    (pool : ι → κ → Finset (Fin (dimension s) → ℤ)) (U : Finset ℕ)
    (hs : S.Fits b₀ k) (hf : Frame s K M q lower) (hu : ∀ u ∈ U, u ≤ R*lower)
    (h : ∀ i ∈ I, Supply S s K M q R lower δ
      (16 * (2^s * (I.card * 2^bits s))) (I.card * (8*2^bits s) + U.card)
      (J i) (shift i) (pool i)) :
    ∃ (X : ι → Fin (dimension s) → ℤ) (Y : ι → ℤ),
      Chosen S s K R lower δ U I X Y ∧
      ∀ i ∈ I, ∃ j ∈ J i, X i ∈ pool i j ∧ Y i = shift i j := by
  suffices ∀ I' ⊆ I, ∃ (X : ι → Fin (dimension s) → ℤ) (Y : ι → ℤ),
      Chosen S s K R lower δ U I' X Y ∧
      ∀ i ∈ I', ∃ j ∈ J i, X i ∈ pool i j ∧ Y i = shift i j from this I (Subset.refl I)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ _ => 0, fun _ => 0, Chosen.empty hu, by simp⟩
  | @insert i T hi ih =>
    intro hsub
    have ht := (subset_insert i T).trans hsub
    have hcard := card_le_card ht
    obtain ⟨X,Y,hchosen,hpool⟩ := ih ht
    have he := ((diagram S s).batch_count K T X Y).trans (Nat.mul_le_mul_left 16
      (Nat.mul_le_mul_left (2^s) (Nat.mul_le_mul_right (2^bits s) hcard)))
    have hv := (reserved_card S s K U T X Y).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcard) _)
    obtain ⟨j,hj,x,hx,hsafe,ha,hg⟩ := choose_next hs hf hchosen.guarded he hv
      (h i (hsub (mem_insert_self i T)))
    refine ⟨_,_,hchosen.insert hi hsafe ha.labels hg,?_⟩
    intro a hmem
    rcases mem_insert.mp hmem with rfl | ha'
    · rw [Function.update_self, Function.update_self]
      exact ⟨j,hj,hx,rfl⟩
    · have hne : a ≠ i := fun heq => hi (heq ▸ ha')
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
      exact hpool a ha'

/-! Transfer to the joint sets used by the charged layout. -/

variable {rows : ℕ → Row} {C : ℕ → Row.Slot → ℕ} {t : ι → Bits → ℕ}

theorem Chosen.placed_guard (h : Chosen S s K R lower δ U I X Y)
    (hp : Placed S rows C K I t X Y) :
    Guard R lower (Row.collected S rows C (covered I t s)) (reserved S s K U I X Y) := by
  rw [collected_batch S rows C hp]
  exact h.guarded

theorem Chosen.back_free (h : Chosen S s K R lower δ U I X Y)
    (hs : S.Fits b₀ k) (hp : Placed S rows C K I t X Y) (hi : i ∈ I)
    (ha : a ∈ words (bits s)) (hu : u ∈ Row.back S (rows (t i a + 2^s))) :
    ∀ z ∈ Row.collected S rows C (covered I t s), ¬ u ≡ z.1 [MOD z.2] := by
  obtain ⟨hz,hr,_⟩ := hp i hi a ha
  rw [hr _ le_rfl] at hu
  have hm := back_mem hs ha hz hu
  exact (h.placed_guard hp).free u (mem_union_left _ (mem_biUnion.mpr ⟨i,hi,hm⟩))

theorem Chosen.initial_free (h : Chosen S s K R lower δ U I X Y)
    (hp : Placed S rows C K I t X Y) (hu : u ∈ U) :
    ∀ z ∈ Row.collected S rows C (covered I t s), ¬ u ≡ z.1 [MOD z.2] :=
  (h.placed_guard hp).free u (mem_union_right _ hu)

/-! Quantitative hypotheses supplied by the existing anchor chain. -/

section Chain

variable {W : Finset (Fin (dimension s) → ℤ)} {vol Q ρ : ℕ}
  (C : (diagram S s).GridChain W vol Q M ρ)

/-- A growing sequence of strides has mass less than twice its last
stride, including the coefficient of one vertex. -/
theorem mass_bound (hQ : 0 < Q) (j : ℕ) (hj : j ≤ bits s) :
    mass C.weights j + 1 ≤ 2 * C.k j := by
  induction j with
  | zero =>
    have := (C.stride 0 hj).2.1
    rw [mass]
    omega
  | succ j ih =>
    have hg : 2 * C.k j ≤ C.k (j+1) :=
      (Nat.mul_le_mul_right (C.k j) (by omega : 2 ≤ 2*Q)).trans (C.grows hj).2
    have := ih (by omega)
    rw [mass, Chain.weights, Int.natAbs_natCast]
    omega

theorem Frame.of_chain (hs : 0 < s) (hQ : 2 ≤ Q) (hM : 1 < M)
    (hwide : M * (2 * strideMax Q M ρ (bits s)) < lower) (hq : q ≤ lower) :
    Frame s C.weights M q lower := by
  have hd := bits_pos hs
  have hmul := (C.weight_data hd (by omega) (B := 2) (by omega)).2.2
  have hm := (mass_bound C (by omega) (bits s) le_rfl).trans
    (Nat.mul_le_mul_left _ (C.stride _ le_rfl).2.2)
  exact ⟨hM,hmul,Diagram.chain_spacious C hd hQ,
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hm) hwide,hq⟩

/-- On the natural scale, the packing allowance for the strides
already implies the old-prime size condition. -/
theorem Frame.of_scale (hs : 0 < s) (hQ : 2 ≤ Q) (hM : 1 < M)
    (hpack : 2 * strideMax Q M ρ (bits s) ≤ copies k) (hq : q ≤ scale k / 2 + 1) :
    Frame s C.weights M q (scale k / 2 + 1) := by
  refine Frame.of_chain C hs hQ hM ?_ hq
  obtain ⟨hd,hp,hu⟩ := C.stride (bits s) le_rfl
  have hm := (Nat.le_of_dvd hp hd).trans hu
  have hle : 2 * M ≤ copies k := (Nat.mul_le_mul_left 2 hm).trans hpack
  have hmul := Nat.mul_le_mul hle hpack
  have hpow : copies k * copies k ≤ scale k := by
    rw [← Nat.pow_two, scale, Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_right (show 0 < copies k from Nat.pow_pos (by decide)) (by decide)
  have h := hmul.trans hpow
  rw [Nat.mul_assoc] at h
  omega

theorem offset_bound (hs : S.Fits b₀ k) (p : Mark) (hp : p ∈ allMarks S s) :
    -1 ≤ p.2 ∧ p.2 ≤ (Layout.bound k : ℤ) := by
  obtain ⟨_,_,_,_,h₁,_,_,hlast,_,hlayers,_⟩ := hs
  have hm : S.output₂+1 ∈ S.block.last := by rw [hlast]; simp [pair]
  simp only [Obstruction.Block.last, Obstruction.Block.layer, le_refl, dite_true] at hm
  have hb : S.output₂ + 1 ≤ Layout.bound k := (hlayers _ _ hm).2.2
  have hex (t : ℕ) : 0 ≤ exits S t ∧ exits S t ≤ (Layout.bound k : ℤ) := by
    unfold exits Obstruction.neighbor
    split <;> split <;> omega
  rcases mem_union.mp hp with hp | hp
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    obtain ⟨a,_,rfl⟩ := mem_image.mp he
    simp only [source, Standard.edge]
    split
    · have := hex (a / 2 % 4)
      dsimp only
      omega
    · dsimp only
      split <;> omega
  · obtain ⟨⟨j,t⟩,_,rfl⟩ := mem_image.mp hp
    have := hex t
    dsimp only
    omega

/-- To assemble the candidate hypotheses it suffices to know prime
bounds on the original anchors, the geometry of the vertices, and
the number of surviving anchors in the common fine box. -/
theorem Supply.of_chain {J : Finset κ} {shift : κ → ℤ}
    {pool : κ → Finset (Fin (dimension s) → ℤ)} {P : Reuse.Edge → ℤ → Prop}
    {T : ℕ → ℕ → ℤ → Prop} (hs : S.Fits b₀ k) (hl : 0 < lower)
    (ha : (diagram S s).Admits W P T)
    (hh : ∀ e ∈ (diagram S s).edges, ∀ p, P e p → p.toNat.Prime ∧ lower ≤ p.toNat)
    (hc : ∃ c, ∀ j ∈ J, pool j ⊆ box M c (fun _ => q))
    (hx : ∀ j ∈ J, pool j ⊆ C.front (bits s))
    (hv : ∀ j ∈ J, ∀ x ∈ pool j, ∀ a ∈ words (bits s), ∀ u < dimension s,
      let z := vertices (diagram S s) C.weights (extendZero x) (shift j) a u
      1 ≤ z ∧ z + (Layout.bound k : ℤ) ≤ (↑(R*lower) : ℤ))
    (hcount : J.card * (budget s R δ L H * q^(dimension s)) < q * ∑ j ∈ J, (pool j).card) :
    Supply S s C.weights M q R lower δ L H J shift pool := by
  have hlabel (j) (hj : j ∈ J) (x) (h : x ∈ pool j) (e) (he : e ∈ (diagram S s).edges)
      (a : Bits) := hh e he _ ((Diagram.chain_transfer C ha (hx j hj h) (shift j) a).1 e he)
  refine ⟨hc,?_,?_,fun j hj x h e he a _ => (hlabel j hj x h e he a).1,hcount⟩
  · intro j hj x h
    refine ⟨hl,?_,?_⟩
    · intro e he a _
      have := (hlabel j hj x h e he a).2
      omega
    · intro p hp a ha'
      have h₁ := offset_bound hs p hp
      have h₂ := hv j hj x h a ha' p.1 (standard_bounded S s _ hp)
      unfold atMark
      dsimp only at h₂
      omega
  · exact fun j hj x h a ha' u hu => (hv j hj x h a ha' u hu).1

end Chain


end

end GN06.GridBatch
