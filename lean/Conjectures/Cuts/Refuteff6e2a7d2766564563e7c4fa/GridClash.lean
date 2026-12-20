import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ReuseRows

/-!
Finite tests for unintended collisions inside one complete grid.
The variable to be chosen is the anchor vector. An optional common
translation is allowed to change its permitted set of anchors.
-/

namespace GN06.GridClash

open GN06.Reuse GN06.ReuseBridge GN06.ReuseRows GN06.Intersections
open GN06.Segments Finset

noncomputable section
open scoped Classical

abbrev Mark := ℕ × ℤ

def source (e : Reuse.Edge) : Mark := (e.u, e.h)

def window (r : ℕ) : Finset ℤ :=
  (range (2*r+1)).image fun i : ℕ => (i : ℤ) - r

theorem window_mem {r : ℕ} {z : ℤ} : z ∈ window r ↔ z.natAbs ≤ r := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have := mem_range.mp hi
    omega
  · intro h
    exact mem_image.mpr ⟨(z+r).toNat, mem_range.mpr (by omega), by omega⟩

theorem window_card (r : ℕ) : (window r).card = 2*r+1 := by
  rw [window, card_image_of_injOn, card_range]
  intro i _ j _ h
  change (i : ℤ) - r = (j : ℤ) - r at h
  omega

inductive Test where
  | labels (e f : Reuse.Edge) (a b : Bits)
  | hit (e : Reuse.Edge) (a b : Bits) (q : Mark) (r : ℤ)
  | gap (i j : ℕ) (a : Bits) (r : ℤ)

variable {n d s : ℕ} (D : Diagram n d s) (K : Vec) (A : ℤ)

/-- Each mark records a vertex and an offset from its position. -/
def atMark (θ : Vec) (a : Bits) (q : Mark) : ℤ :=
  vertices D K θ A a q.1 + q.2

theorem at_source (θ : Vec) (a : Bits) (e : Reuse.Edge) :
    atMark D K A θ a (source e) = D.src K θ A e a := rfl

def labelTests : Finset Test :=
  (D.edges ×ˢ D.edges ×ˢ words d ×ˢ words d).image
    (fun u => Test.labels u.1 u.2.1 u.2.2.1 u.2.2.2)

def hitTests (U : Finset Mark) (R : ℕ) : Finset Test :=
  (D.edges ×ˢ words d ×ˢ words d ×ˢ U ×ˢ window R).image
    (fun u => Test.hit u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2)

def gapTests (n d r : ℕ) : Finset Test :=
  (range n ×ˢ range n ×ˢ words d ×ˢ window r).image
    (fun u => Test.gap u.1 u.2.1 u.2.2.1 u.2.2.2)

def tests (U : Finset Mark) (R δ : ℕ) : Finset Test :=
  labelTests D ∪ hitTests D U R ∪ gapTests n d δ

def cost (U : Finset Mark) (R δ : ℕ) : ℕ :=
  let B := 2^d
  let L := D.edges.card
  L*(L*(B*B)) + L*(B*(B*(U.card*(2*R+1)))) + n*(n*(B*(2*δ+1)))

theorem tests_card (U : Finset Mark) (R δ : ℕ) :
    (tests D U R δ).card ≤ cost D U R δ := by
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · unfold labelTests
      exact card_image_le.trans_eq (by simp only [card_product, card_words])
    · unfold hitTests
      exact card_image_le.trans_eq (by simp only [card_product, card_words, window_card])
  · unfold gapTests
    exact card_image_le.trans_eq (by simp only [card_product, card_range, card_words, window_card])

/-- A trivial, intentional equality is given the constant value one.
Every other equation is tested for a zero. -/
def expression : Test → Vec → ℤ
  | .labels e f a b => fun θ =>
      if f = e then 1 else D.primeLabel K θ f b - D.primeLabel K θ e a
  | .hit e a b q r => fun θ =>
      if Pattern D.F K a b d e q.1 q.2 r then 1
      else err D.H n A (grid D.F K a d) (grid D.F K b d) e q.1 q.2 r θ
  | .gap i j a r => fun θ =>
      if i = j then 1 else vertices D K θ A a i - vertices D K θ A a j - r

def Avoids (U : Finset Mark) (R δ : ℕ) (θ : Vec) : Prop :=
  ∀ t ∈ tests D U R δ, expression D K A t θ ≠ 0

theorem one_thin (n : ℕ) : Thin n (fun _ => 1) :=
  Or.inl fun _ => (by decide : (1 : ℤ) ≠ 0)

variable {D K A} {U : Finset Mark} {R δ : ℕ}

theorem tests_thin (hs : Spacious K 2 d) (hu : ∀ q ∈ U, q.1 < n)
    (A : ℤ) (t : Test) (ht : t ∈ tests D U R δ) :
    Thin n (expression D K A t) := by
  rw [tests, mem_union, mem_union] at ht
  rcases ht with (ht | ht) | ht
  · obtain ⟨⟨e,f,a,b⟩,h,rfl⟩ := mem_image.mp ht
    simp only [mem_product] at h
    by_cases hne : f = e
    · simpa only [expression, hne, ↓reduceIte] using one_thin n
    · simp only [expression, hne, ↓reduceIte]
      exact different_labels_thin _ D.H _ (D.layered f h.2.1)
        (D.separate e h.1 f h.2.1 hne)
  · obtain ⟨⟨e,a,b,q,r⟩,h,rfl⟩ := mem_image.mp ht
    simp only [mem_product] at h
    by_cases hc : Pattern D.F K a b d e q.1 q.2 r
    · simpa only [expression, hc, ↓reduceIte] using one_thin n
    · simp only [expression, hc, ↓reduceIte]
      have he := D.layered e h.1
      have hne : e.u ≠ e.v := fun hz => he.2.2 (congrArg D.side hz)
      exact unintended_thin A (layered_fits he) hne D.layered_bit
        (hu q h.2.2.2.1) hs (D.separated h.1) hc
  · obtain ⟨⟨i,j,a,r⟩,h,rfl⟩ := mem_image.mp ht
    simp only [mem_product, mem_range] at h
    by_cases hne : i = j
    · simpa only [expression, hne, ↓reduceIte] using one_thin n
    · simp only [expression, hne, ↓reduceIte]
      exact same_row_thin A _ D.H h.1 hne r

/-- The scarce candidates can already incorporate any conditions
imposed by earlier, fixed grids. -/
theorem choose {ι : Type*} {M q : ℕ} {c : Fin n → ℤ}
    (J : Finset ι) (shift : ι → ℤ) (S : ι → Finset (Fin n → ℤ))
    (hn : 0 < n) (hM : 0 < M) (hs : Spacious K 2 d)
    (hu : ∀ p ∈ U, p.1 < n)
    (hsub : ∀ j ∈ J, S j ⊆ box M c (fun _ => q))
    (hsize : J.card * (cost D U R δ * q^n) < q * ∑ j ∈ J, (S j).card) :
    ∃ j ∈ J, ∃ x ∈ S j, Avoids D K (shift j) U R δ (extendZero x) := by
  have hcard := Nat.mul_le_mul_left J.card (Nat.mul_le_mul_right (q^n) (tests_card D U R δ))
  exact choose_avoiding J (tests D U R δ) S
    (fun j t x => expression D K (shift j) t (extendZero x) = 0)
    hM hsub (fun j _ t ht => thin_on_lines _ hn (tests_thin hs hu (shift j) t ht))
    (Nat.lt_of_le_of_lt hcard hsize)

variable {θ : Vec} {a b : Bits} {e f : Reuse.Edge} {p : Mark} {r : ℤ}

theorem Avoids.label_ne (h : Avoids D K A U R δ θ) (he : e ∈ D.edges)
    (hf : f ∈ D.edges) (hne : f ≠ e) (ha : a ∈ words d) (hb : b ∈ words d) :
    D.primeLabel K θ f b ≠ D.primeLabel K θ e a := by
  have ht : Test.labels e f a b ∈ tests D U R δ :=
    mem_union_left _ (mem_union_left _
      (mem_image.mpr ⟨(e,f,a,b), by simp [he,hf,ha,hb],rfl⟩))
  have hz := h _ ht
  simpa only [expression, hne, ↓reduceIte, ne_eq, Int.sub_eq_zero] using hz

theorem Avoids.hit_pattern (h : Avoids D K A U R δ θ)
    (he : e ∈ D.edges) (ha : a ∈ words d) (hb : b ∈ words d)
    (hp : p ∈ U) (hr : r.natAbs ≤ R)
    (heq : atMark D K A θ b p - D.src K θ A e a = r * D.primeLabel K θ e a) :
    Pattern D.F K a b d e p.1 p.2 r := by
  have hm := window_mem.mpr hr
  have ht : Test.hit e a b p r ∈ tests D U R δ :=
    mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨(e,a,b,p,r), by simp [he,ha,hb,hp,hm],rfl⟩))
  by_cases hc : Pattern D.F K a b d e p.1 p.2 r
  · exact hc
  have hz := h _ ht
  simp only [expression, hc, ↓reduceIte] at hz
  exact False.elim (hz (Int.sub_eq_zero.mpr heq))

theorem Avoids.gap (h : Avoids D K A U R δ θ)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) (ha : a ∈ words d) :
    δ < (vertices D K θ A a i - vertices D K θ A a j).natAbs := by
  apply Nat.lt_of_not_ge
  intro hh
  let r := vertices D K θ A a i - vertices D K θ A a j
  have hm : r ∈ window δ := window_mem.mpr hh
  have ht : Test.gap i j a r ∈ tests D U R δ :=
    mem_union_right _ (mem_image.mpr ⟨(i,j,a,r), by simp [hi,hj,ha,hm],rfl⟩)
  have hz := h _ ht
  exact hz (by simp [expression, hne, r])

/-- A list of all protected offsets, including the outgoing row of the
column. True sources with the same vertex must have distinct offsets. -/
structure Ports (D : Diagram n d s) (U : Finset Mark) : Prop where
  bounded : ∀ p ∈ U, p.1 < n
  present : ∀ e ∈ D.edges, source e ∈ U
  injective : ∀ e ∈ D.edges, ∀ f ∈ D.edges, source f = source e → f = e
  target : ∀ e ∈ D.edges, ∀ p ∈ U, p.1 = e.v → p.2 ≠ e.c

/-- Source magnitudes and label lower bounds are ordinary inequalities
on integer positions. A span of R times the minimum label is enough. -/
structure Size (D : Diagram n d s) (K θ : Vec) (A : ℤ)
    (U : Finset Mark) (R lower : ℕ) : Prop where
  pos : 0 < lower
  labels : ∀ e ∈ D.edges, ∀ a ∈ words d, (lower : ℤ) ≤ D.primeLabel K θ e a
  marks : ∀ p ∈ U, ∀ a ∈ words d,
    0 ≤ atMark D K A θ a p ∧ atMark D K A θ a p ≤ (↑(R*lower) : ℤ)

variable {lower : ℕ}

theorem Size.positive (hg : Size D K θ A U R lower) (hu : Ports D U) :
    D.Positive K θ A := by
  intro e he a ha
  have hlabel := hg.labels e he a ha
  have hp := hg.pos
  exact ⟨(hg.marks _ (hu.present _ he) _ ha).1, by omega⟩

theorem Size.ratio (hg : Size D K θ A U R lower) (hu : Ports D U)
    (he : e ∈ D.edges) (ha : a ∈ words d) (hb : b ∈ words d)
    (hp : p ∈ U) (heq : atMark D K A θ b p - D.src K θ A e a =
      r * D.primeLabel K θ e a) : r.natAbs ≤ R := by
  have h₁ := hg.marks _ (hu.present e he) _ ha
  rw [at_source] at h₁
  have h₂ := hg.marks _ hp _ hb
  have hl := hg.labels _ he _ ha
  have hle : lower ≤ (D.primeLabel K θ e a).natAbs := by omega
  have hr : (r * D.primeLabel K θ e a).natAbs ≤ R * lower := by omega
  rw [Int.natAbs_mul] at hr
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ hle).trans hr) hg.pos

theorem Avoids.hit (h : Avoids D K A U R δ θ) (hg : Size D K θ A U R lower)
    (hu : Ports D U) (he : e ∈ D.edges) (ha : a ∈ words d)
    (hb : b ∈ words d) (hp : p ∈ U)
    (hh : D.primeLabel K θ e a ∣ atMark D K A θ b p - D.src K θ A e a) :
    p = source e ∧ Only D.F e a b d := by
  obtain ⟨r,hr⟩ := hh
  rw [Int.mul_comm] at hr
  have hbound := hg.ratio hu he ha hb hp hr
  obtain ⟨ho,hc⟩ := h.hit_pattern he ha hb hp hbound hr
  rcases hc with ⟨hj,hv,_⟩ | ⟨hj,hv,_⟩
  · exact ⟨Prod.ext hj hv,ho⟩
  · exact False.elim (hu.target e he p hp hj hv)

theorem Size.nat_hit (hg : Size D K θ A U R lower) (hu : Ports D U)
    (he : e ∈ D.edges) (ha : a ∈ words d) (hb : b ∈ words d)
    (hp : p ∈ U)
    (hc : (atMark D K A θ b p).toNat ≡ (D.incidence K θ A e a).1
            [MOD (D.incidence K θ A e a).2]) :
    D.primeLabel K θ e a ∣ atMark D K A θ b p - D.src K θ A e a := by
  obtain ⟨hs,hl⟩ := hg.positive hu _ he _ ha
  have hv := (hg.marks p hp b hb).1
  have hh := Nat.modEq_iff_dvd.mp hc.symm
  simp only [Diagram.incidence, Int.toNat_of_nonneg hl.le,
    Int.toNat_of_nonneg hs, Int.toNat_of_nonneg hv] at hh
  exact hh

theorem Avoids.isolated (h : Avoids D K A U R δ θ) (hg : Size D K θ A U R lower) :
    DistinctAcross D.edges (D.row K θ A) := by
  intro e he f hf hne
  rw [disjoint_left]
  intro z hz hz'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨y,hy,heq⟩ := mem_image.mp hz'
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  have h₁ := hg.labels e he a ha
  have h₂ := hg.labels f hf b hb
  have hne' := h.label_ne he hf (Ne.symm hne) ha hb
  dsimp only [Diagram.incidence] at heq
  omega

theorem Avoids.same_prime (h : Avoids D K A U R δ θ) (hg : Size D K θ A U R lower)
    (hu : Ports D U) (he : e ∈ D.edges) (hf : f ∈ D.edges)
    (ha : a ∈ words d) (hb : b ∈ words d)
    (hc : (D.incidence K θ A f b).1 ≡ (D.incidence K θ A e a).1
            [MOD (D.incidence K θ A e a).2]) :
    (D.incidence K θ A f b).2 = (D.incidence K θ A e a).2 := by
  have hh := hg.nat_hit hu he ha hb (hu.present f hf) hc
  obtain ⟨heq,ho⟩ := h.hit hg hu he ha hb (hu.present f hf) hh
  have hef := hu.injective e he f hf heq
  subst f
  exact congrArg Int.toNat (grid_reuse θ A K (layered_fits (D.layered e he)) ho).1

/-- Congruence is equivalent to equality of the labels on the full
finite set of natural-number incidences inside the chosen grid. -/
theorem Avoids.source_iff (h : Avoids D K A U R δ θ)
    (hs : Spacious K 2 d) (hg : Size D K θ A U R lower) (hu : Ports D U) :
    ∀ x ∈ D.inner K θ A, ∀ y ∈ D.inner K θ A,
      y.1 ≡ x.1 [MOD x.2] ↔ y.2 = x.2 := by
  have hcoh : Coherent (D.inner K θ A) := by
    apply coherent_union (h.isolated hg)
    intro e he x hx y hy heq
    have hm := Diagram.row_congruent hs (hg.positive hu) he hy hx heq
    rw [heq] at hm
    exact hm
  intro x hx y hy
  refine ⟨?_,hcoh x hx y hy⟩
  obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
  obtain ⟨f,hf,hy⟩ := mem_biUnion.mp hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact h.same_prime hg hu he hf ha hb

theorem Avoids.extra (h : Avoids D K A U R δ θ)
    (hg : Size D K θ A U R lower) (hu : Ports D U)
    (hp : p ∈ U) (hext : p ∉ D.edges.image source) (hb : b ∈ words d) :
    ∀ x ∈ D.inner K θ A, ¬ (atMark D K A θ b p).toNat ≡ x.1 [MOD x.2] := by
  intro x hx
  obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  intro hc
  have hh := hg.nat_hit hu he ha hb hp hc
  have heq := (h.hit hg hu he ha hb hp hh).1
  exact hext (mem_image.mpr ⟨e,he,heq.symm⟩)

/-! The actual standard diagram has all required port properties. -/

variable (S : Segment)

def finalMarks (s : ℕ) : Finset Mark :=
  (range 2 ×ˢ range 4).image (fun p => (6 * 2^s + p.1, exits S p.2))

def allMarks (s : ℕ) : Finset Mark :=
  (diagram S s).edges.image source ∪ finalMarks S s

theorem allMarks_card (s : ℕ) : (allMarks S s).card ≤ 16 * 2^s + 8 := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (card_image_le.trans (diagram S s).width)
  unfold finalMarks
  exact card_image_le.trans_eq (by simp)

theorem final_not_source {q : Mark} (hq : q ∈ finalMarks S s) :
    q ∉ (diagram S s).edges.image source := by
  obtain ⟨⟨j,t⟩,_,rfl⟩ := mem_image.mp hq
  intro h
  obtain ⟨e,he,heq⟩ := mem_image.mp h
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  have ha' := mem_range.mp ha
  have hfst := congrArg Prod.fst heq
  simp only [source, Standard.edge] at hfst
  split at hfst <;> dsimp only at hfst <;> omega

theorem standard_bounded (s : ℕ) (q : Mark) (hq : q ∈ allMarks S s) :
    q.1 < dimension s := by
  rcases mem_union.mp hq with hq | hq
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hq
    exact ((diagram S s).layered _ he).1
  · obtain ⟨⟨j,t⟩,hj,rfl⟩ := mem_image.mp hq
    have := mem_range.mp (mem_product.mp hj).1
    change 6 * 2^s + j < 6 * 2^s + 2
    omega

variable {S} {b₀ k : ℕ}

theorem exit_high (hs : S.Fits b₀ k) (t : ℕ) :
    (S.input₂ : ℤ) < exits S t := by
  obtain ⟨_,_,_,h₁,h₂,_⟩ := hs
  unfold exits Obstruction.neighbor
  split <;> split <;> omega

theorem exit_index (hs : S.Fits b₀ k) {t t' : ℕ} (ht : t < 4)
    (ht' : t' < 4) (heq : exits S t = exits S t') : t = t' := by
  obtain ⟨_,_,_,h₁,h₂,_⟩ := hs
  simp only [exits, Obstruction.neighbor, decide_eq_true_eq] at heq
  split at heq <;> split at heq <;> split at heq <;> split at heq <;> omega

theorem source_inj (hs : S.Fits b₀ k) (u v : ℕ)
    (heq : source (Standard.edge (exits S) (entries S) u) =
       source (Standard.edge (exits S) (entries S) v)) : u = v := by
  have hu := congrArg Prod.fst heq
  have hh := congrArg Prod.snd heq
  by_cases h₁ : u % 16 < 8 <;> by_cases h₂ : v % 16 < 8 <;>
    simp only [source, Standard.edge, h₁, h₂, ↓reduceIte] at hu hh
  · have := exit_index hs (by omega) (by omega) hh
    omega
  · omega
  · omega
  · split at hh <;> split at hh <;> omega

theorem offset_cases (hs : S.Fits b₀ k) (q : Mark) (hq : q ∈ allMarks S s) :
    q.2 = -1 ∨ q.2 = 1 ∨ (S.input₂ : ℤ) < q.2 := by
  rcases mem_union.mp hq with hq | hq
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hq
    obtain ⟨a,_,rfl⟩ := mem_image.mp he
    simp only [source, Standard.edge]
    split
    · exact Or.inr (Or.inr (exit_high hs _))
    · dsimp only
      split <;> simp
  · obtain ⟨⟨j,t⟩,_,rfl⟩ := mem_image.mp hq
    exact Or.inr (Or.inr (exit_high hs t))

theorem center_cases (he : e ∈ (diagram S s).edges) :
    e.c = 0 ∨ e.c = S.input₁ ∨ e.c = S.input₂ := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp he
  simp only [Standard.edge]
  split
  · exact Or.inl rfl
  · dsimp only [entries]
    split <;> simp

theorem standard_ports (hs : S.Fits b₀ k) (s : ℕ) :
    Ports (diagram S s) (allMarks S s) := by
  refine ⟨standard_bounded S s, fun e he => mem_union_left _ (mem_image_of_mem _ he), ?_, ?_⟩
  · intro e he f hf heq
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,_,rfl⟩ := mem_image.mp hf
    exact congrArg _ (source_inj hs j i heq)
  · intro e he p hp _
    have h₁ := center_cases he
    have h₂ := offset_cases hs p hp
    have h₃ := hs.2.1
    have h₄ := hs.2.2.1
    omega

theorem final_source (S : Segment) (hz : Interior (2^s) (vertices (diagram S s) K θ A a))
    (i : Row.Edge) :
    Row.source S (copied (vertices (diagram S s) K θ A a) (2^s)) i =
      (atMark (diagram S s) K A θ a
        (6 * 2^s + index i.1, exits S (slot i.2))).toNat := by
  have hi := index_lt i.1
  have h := hz (6 * 2^s + index i.1) (by omega)
  simp only [Row.source, copied, pick_pos, atMark, exits_slot]
  omega

theorem Avoids.final_free (h : Avoids (diagram S s) K A (allMarks S s) R δ θ)
    (hs : S.Fits b₀ k) (hg : Size (diagram S s) K θ A (allMarks S s) R lower)
    (ha : a ∈ words (bits s))
    (hz : Interior (2^s) (vertices (diagram S s) K θ A a))
    {u : ℕ} (hu : u ∈ Row.back S (copied (vertices (diagram S s) K θ A a) (2^s))) :
    ∀ x ∈ (diagram S s).inner K θ A, ¬ u ≡ x.1 [MOD x.2] := by
  obtain ⟨i,rfl⟩ := (Row.back_iff hs).mp hu
  have hf : (6 * 2^s + index i.1, exits S (slot i.2)) ∈ finalMarks S s :=
    mem_image.mpr ⟨(index i.1,slot i.2),
      mem_product.mpr ⟨mem_range.mpr (index_lt _),mem_range.mpr (slot_lt _)⟩,rfl⟩
  rw [final_source S hz]
  exact h.extra hg (standard_ports hs s) (mem_union_right _ hf) (final_not_source S hf) ha

/-- All restrictions inside a grid. The last condition protects the
actual four exits of each of the two copies in its terminal row. -/
structure Safe (S : Segment) (s : ℕ) (K θ : Vec) (A : ℤ) (δ : ℕ) : Prop where
  interior : ∀ a ∈ words (bits s), Interior (2^s) (vertices (diagram S s) K θ A a)
  positive : (diagram S s).Positive K θ A
  isolated : DistinctAcross (diagram S s).edges ((diagram S s).row K θ A)
  separated : ∀ a ∈ words (bits s), ∀ i < dimension s, ∀ j < dimension s, i ≠ j →
    δ < (vertices (diagram S s) K θ A a i - vertices (diagram S s) K θ A a j).natAbs
  source_iff : ∀ x ∈ (diagram S s).inner K θ A, ∀ y ∈ (diagram S s).inner K θ A,
    y.1 ≡ x.1 [MOD x.2] ↔ y.2 = x.2
  final_free : ∀ a ∈ words (bits s),
    ∀ u ∈ Row.back S (copied (vertices (diagram S s) K θ A a) (2^s)),
    ∀ x ∈ (diagram S s).inner K θ A, ¬ u ≡ x.1 [MOD x.2]

theorem Avoids.safe (h : Avoids (diagram S s) K A (allMarks S s) R δ θ)
    (hs : S.Fits b₀ k) (hk : Spacious K 2 (bits s))
    (hg : Size (diagram S s) K θ A (allMarks S s) R lower)
    (hz : ∀ a ∈ words (bits s), Interior (2^s) (vertices (diagram S s) K θ A a)) :
    Safe S s K θ A δ := by
  have hu := standard_ports hs s
  exact ⟨hz,hg.positive hu,h.isolated hg,
    fun _ ha _ hi _ hj hne => h.gap hi hj hne ha,
    h.source_iff hk hg hu,fun a ha _ hv => h.final_free hs hg ha (hz a ha) hv⟩

/-- This bound depends only on the number of bits, the ratio of span to
minimum label, and the requested separation of positions. -/
def standardCost (s R δ : ℕ) : ℕ :=
  let B := 2^bits s
  let L := 16 * 2^s
  let n := dimension s
  L*(L*(B*B)) + L*(B*(B*((L+8)*(2*R+1)))) + n*(n*(B*(2*δ+1)))

theorem standard_cost_le (S : Segment) (s R δ : ℕ) :
    cost (diagram S s) (allMarks S s) R δ ≤ standardCost s R δ := by
  have he := (diagram S s).width
  have hm := allMarks_card S s
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul he (Nat.mul_le_mul_right _ he))
    (Nat.mul_le_mul he (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ hm))))) (Nat.le_refl _)

/-- Choose an actual grid in the finite box after the translation sieve.
The predicates selecting Sⱼ are arbitrary. Only their joint size enters. -/
theorem choose_safe {ι : Type*} {M q : ℕ} {c : Fin (dimension s) → ℤ}
    (J : Finset ι) (shift : ι → ℤ) (pool : ι → Finset (Fin (dimension s) → ℤ))
    (hs : S.Fits b₀ k) (hM : 0 < M) (hk : Spacious K 2 (bits s))
    (hsub : ∀ j ∈ J, pool j ⊆ box M c (fun _ => q))
    (hg : ∀ j ∈ J, ∀ x ∈ pool j,
      Size (diagram S s) K (extendZero x) (shift j) (allMarks S s) R lower)
    (hz : ∀ j ∈ J, ∀ x ∈ pool j, ∀ a ∈ words (bits s),
      Interior (2^s) (vertices (diagram S s) K (extendZero x) (shift j) a))
    (hsize : J.card * (standardCost s R δ * q^(dimension s)) <
      q * ∑ j ∈ J, (pool j).card) :
    ∃ j ∈ J, ∃ x ∈ pool j, Safe S s K (extendZero x) (shift j) δ := by
  have hdim : 0 < dimension s := by unfold dimension; omega
  have hc := Nat.mul_le_mul_left J.card
    (Nat.mul_le_mul_right (q^(dimension s)) (standard_cost_le S s R δ))
  obtain ⟨j,hj,x,hx,h⟩ := choose J shift pool hdim hM hk (standard_bounded S s) hsub
    (Nat.lt_of_le_of_lt hc hsize)
  exact ⟨j,hj,x,hx,h.safe hs hk (hg j hj x hx) (hz j hj x hx)⟩


end

end GN06.GridClash
