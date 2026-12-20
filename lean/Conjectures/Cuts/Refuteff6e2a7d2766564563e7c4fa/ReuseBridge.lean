import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Reuse
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Intersections
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.LabelCount

/-!
Connect the integer identities in Reuse with the finite anchor
intersections and the incidences counted in Segments.Ledger.
A repeated incidence is an actual pair of natural numbers.
-/

namespace GN06.ReuseBridge

open GN06.Reuse GN06.Intersections GN06.Segments
open Finset

noncomputable section

open scoped Classical

/-- Canonical representatives of the binary words of length d. -/
def words : ℕ → Finset Bits
  | 0 => {fun _ => false}
  | d+1 => ((words d).image (fun ω => write ω d false)) ∪
           ((words d).image (fun ω => write ω d true))

variable {d : ℕ} {ω ω' : Bits}

theorem words_tail (h : ω ∈ words d) (i : ℕ) (hi : d ≤ i) : ω i = false := by
  induction d generalizing ω with
  | zero =>
    simp only [words, mem_singleton] at h
    rw [h]
  | succ d ih =>
    rw [words, mem_union] at h
    rcases h with h | h <;>
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h <;>
      simpa [write, show i ≠ d by omega] using ih ha (by omega)

theorem words_ext (h : ω ∈ words d) (h' : ω' ∈ words d)
    (he : ∀ i < d, ω i = ω' i) : ω = ω' := by
  funext i
  by_cases hi : i < d
  · exact he i hi
  · rw [words_tail h i (by omega), words_tail h' i (by omega)]

theorem write_inj (d : ℕ) (t : Bool) :
    Set.InjOn (fun ω => write ω d t) (↑(words d) : Set Bits) := by
  intro a ha b hb h
  refine words_ext ha hb ?_
  intro i hi
  simpa [write, Nat.ne_of_lt hi] using congrFun h i

theorem filter_words (d : ℕ) (P : Bits → Bool) :
    ((words d).filter (fun a => P a = true)).card = tally d P := by
  induction d generalizing P with
  | zero =>
    cases hp : P (fun _ => false) <;> simp [words, tally, hp, filter_singleton]
  | succ d ih =>
    rw [words, filter_union, filter_image, filter_image, tally]
    rw [card_union_of_disjoint]
    · rw [card_image_of_injOn, card_image_of_injOn]
      · rw [ih (fun a => P (write a d false)), ih (fun a => P (write a d true))]
      · exact (write_inj d true).mono (fun _ h => (mem_filter.mp h).1)
      · exact (write_inj d false).mono (fun _ h => (mem_filter.mp h).1)
    · rw [Finset.disjoint_left]
      intro a hl hr
      obtain ⟨u,_,rfl⟩ := mem_image.mp hl
      obtain ⟨v,_,he⟩ := mem_image.mp hr
      simpa [write] using congrFun he d

theorem card_words (d : ℕ) : (words d).card = 2 ^ d := by
  have h : tally d (fun _ => true) = 2 ^ d := by
    induction d with
    | zero => rfl
    | succ d ih => rw [tally, ih, pow_succ, Nat.mul_two]
  simpa using (filter_words d (fun _ => true)).trans h

/-- The exact condition in the repeated field of the label ledger. -/
def Repeated (b : ℕ) (I : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ I.image Prod.snd, b ≤ (I.filter (fun e => e.2 = p)).card

theorem repeated_union {ι : Type*} {b : ℕ} (I : Finset ι)
    (T : ι → Finset (ℕ × ℕ)) (h : ∀ i ∈ I, Repeated b (T i)) :
    Repeated b (I.biUnion T) := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  have hs : T i ⊆ I.biUnion T := fun _ hy => mem_biUnion.mpr ⟨i,hi,hy⟩
  exact (h i hi x.2 (mem_image.mpr ⟨x,hx,rfl⟩)).trans
    (card_le_card (filter_subset_filter _ hs))

theorem card_union_bounded {ι : Type*} {b : ℕ} (I : Finset ι)
    (T : ι → Finset (ℕ × ℕ)) (h : ∀ i ∈ I, (T i).card ≤ b) :
    (I.biUnion T).card ≤ I.card * b := by
  apply Finset.card_biUnion_le.trans
  simpa using Finset.sum_le_card_nsmul I (fun i => (T i).card) b h

/-- A single column diagram. Each oriented edge has s repetition bits. -/
structure Diagram (n d s : ℕ) where
  side : ℕ → Bool
  edges : Finset Edge
  F : ℕ → Edge
  width : edges.card ≤ 16 * 2^s
  layered : ∀ e ∈ edges, Layered side n e
  separate : ∀ e ∈ edges, ∀ f ∈ edges, f ≠ e → Separate e f
  valid : ∀ i < d, F i ∈ edges
  assigned : ∀ e ∈ edges, slots F e d = s

namespace Diagram

variable {n s : ℕ} (D : Diagram n d s)

abbrev H := bipartite D.side

def dir (i : ℕ) (u : ℕ) : ℤ :=
  D.H.entry u (D.F i).v - D.H.entry u (D.F i).u

def src (K θ : Vec) (A : ℤ) (e : Edge) (ω : Bits) : ℤ :=
  D.H.position n θ A (grid D.F K ω d) e.u + e.h

def primeLabel (K θ : Vec) (e : Edge) (ω : Bits) : ℤ :=
  D.H.label n θ (grid D.F K ω d) e

def incidence (K θ : Vec) (A : ℤ) (e : Edge) (ω : Bits) : ℕ × ℕ :=
  ((D.src K θ A e ω).toNat, (D.primeLabel K θ e ω).toNat)

def row (K θ : Vec) (A : ℤ) (e : Edge) : Finset (ℕ × ℕ) :=
  (words d).image (D.incidence K θ A e)

def inner (K θ : Vec) (A : ℤ) : Finset (ℕ × ℕ) :=
  D.edges.biUnion (D.row K θ A)

def Positive (K θ : Vec) (A : ℤ) : Prop :=
  ∀ e ∈ D.edges, ∀ ω ∈ words d,
    0 ≤ D.src K θ A e ω ∧ 0 < D.primeLabel K θ e ω

theorem layered_bit (i : ℕ) (hi : i < d) : Layered D.side n (D.F i) :=
  D.layered _ (D.valid i hi)

theorem edges_fit (i : ℕ) (hi : i < d) : Fits D.H n (D.F i) :=
  layered_fits (D.layered_bit i hi)

theorem separated {e : Edge} (he : e ∈ D.edges) (i : ℕ) (hi : i < d) :
    D.F i ≠ e → Separate e (D.F i) :=
  D.separate e he _ (D.valid i hi)

variable {D} {K θ : Vec} {A : ℤ} {e : Edge}

theorem incidence_inj (hs : Spacious K 2 d) (hp : D.Positive K θ A)
    (he : e ∈ D.edges) :
    Set.InjOn (D.incidence K θ A e) (↑(words d) : Set Bits) := by
  intro a ha b hb h
  have h₁ := hp e he a ha
  have h₂ := hp e he b hb
  simp only [incidence, Prod.mk.injEq] at h
  have hlabel : D.primeLabel K θ e a = D.primeLabel K θ e b := by omega
  have hsrc : D.src K θ A e a = D.src K θ A e b := by omega
  have hnz : D.primeLabel K θ e a ≠ 0 := by omega
  have ho := (bipartite_label_iff θ (D.layered e he) D.layered_bit hs
    (D.separated he)).mp hlabel
  exact words_ext ha hb
    (sources_distinct θ A (layered_fits (D.layered e he)) hs ho hnz hsrc)

theorem row_repeated (hs : Spacious K 2 d) (hp : D.Positive K θ A)
    (he : e ∈ D.edges) : Repeated (2^s) (D.row K θ A e) := by
  intro p hmem
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hmem
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  let T := (words d).filter
    (fun b => decide (D.primeLabel K θ e a = D.primeLabel K θ e b) = true)
  have ht : T.card = 2 ^ s := by
    unfold T primeLabel
    rw [filter_words, bipartite_count θ (D.layered e he) D.layered_bit hs (D.separated he),
      D.assigned e he]
  have hsub : T.image (D.incidence K θ A e) ⊆
      (D.row K θ A e).filter (fun y => y.2 = (D.incidence K θ A e a).2) := by
    intro y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨hb,hp'⟩ := mem_filter.mp hb
    have hlabel := of_decide_eq_true hp'
    exact mem_filter.mpr ⟨mem_image.mpr ⟨b,hb,rfl⟩, congrArg Int.toNat hlabel.symm⟩
  have hinj := (incidence_inj hs hp he).mono
    (show (↑T : Set Bits) ⊆ ↑(words d) from fun _ h => (mem_filter.mp h).1)
  have hc := card_le_card hsub
  rw [card_image_of_injOn hinj, ht] at hc
  exact hc

theorem inner_repeated (hs : Spacious K 2 d) (hp : D.Positive K θ A) :
    Repeated (2^s) (D.inner K θ A) :=
  repeated_union D.edges (D.row K θ A) (fun _ he => row_repeated hs hp he)

theorem inner_count (D : Diagram n d s) (K θ : Vec) (A : ℤ) :
    (D.inner K θ A).card ≤ 16 * (2^s * 2^d) := by
  have hrow (e : Edge) (_ : e ∈ D.edges) : (D.row K θ A e).card ≤ 2^d :=
    card_image_le.trans_eq (card_words d)
  apply (card_union_bounded D.edges _ hrow).trans
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ D.width

/-! Passing from a finite anchor chain to actual columns. -/

variable {V Q M R : ℕ} {W : Finset (Fin n → ℤ)} {x : Fin n → ℤ}

abbrev GridChain (D : Diagram n d s) (W : Finset (Fin n → ℤ)) (V Q M R : ℕ) :=
  Chain W (fun i u => D.dir i u.val) V Q M R d

theorem chain_spacious (C : D.GridChain W V Q M R)
    (hd : 0 < d) (hQ : 2 ≤ Q) : Spacious C.weights 2 d := by
  obtain ⟨h₀,hg,_⟩ := C.weight_data hd (by omega) (B := 2) (by omega)
  exact spacious_of_growth h₀ hg

def Admits (D : Diagram n d s) (W : Finset (Fin n → ℤ))
    (P : Edge → ℤ → Prop) (T : ℕ → ℕ → ℤ → Prop) : Prop :=
  ∀ y ∈ W, (∀ e ∈ D.edges, P e (D.H.label n (extendZero y) origin e)) ∧
    ∀ i < n, ∀ j < n, T i j (extendZero y i - extendZero y j)

theorem chain_transfer (C : D.GridChain W V Q M R)
    {P : Edge → ℤ → Prop} {T : ℕ → ℕ → ℤ → Prop} (ha : D.Admits W P T)
    (hx : x ∈ C.front d) (A : ℤ) (ω : Bits) :
    (∀ e ∈ D.edges, P e (D.primeLabel C.weights (extendZero x) e ω)) ∧
    ∀ i < n, ∀ j < n, T i j
      (D.H.position n (extendZero x) A (grid D.F C.weights ω d) i -
       D.H.position n (extendZero x) A (grid D.F C.weights ω d) j) := by
  let P₀ : Vec → Prop := fun a =>
    (∀ e ∈ D.edges, P e (D.H.label n a origin e)) ∧
    ∀ i < n, ∀ j < n, T i j (a i - a j)
  have h₀ (a : Vec) (hy : (fun u : Fin n => a u.val) ∈ W) : P₀ a := by
    obtain ⟨hp,ht⟩ := ha _ hy
    constructor
    · intro e he
      obtain ⟨h₁,h₂,_⟩ := D.layered e he
      simpa [Form.label, extendZero, h₁, h₂] using hp e he
    · intro i hi j hj
      simpa [extendZero, hi, hj] using ht i hi j hj
  have h := C.lift_zero (w := D.dir) (anchors D.H D.F C.weights P₀)
    h₀ (fun _ _ _ h₁ h₂ => ⟨h₁,h₂⟩) hx
  exact anchors_transfer (extendZero x) A ω D.edges_fit
    (P := fun labels => ∀ e ∈ D.edges, P e (labels e)) (Q := T) h

theorem chain_residue (C : D.GridChain W V Q M R) (hd : 0 < d) (hQ : 2 ≤ Q)
    (hx : x ∈ C.front d) (hA : (M : ℤ) ∣ A) (ω : Bits) (i : Fin n) :
    x ∈ W ∧ D.H.position n (extendZero x) A (grid D.F C.weights ω d) i.val % M =
      x i % (M : ℤ) := by
  obtain ⟨_,_,hk⟩ := C.weight_data hd (by omega) (B := 2) (by omega)
  refine ⟨C.subset le_rfl hx, ?_⟩
  simpa using grid_mod (extendZero x) A ω hA hk D.edges_fit i.isLt

def PositiveAnchors (D : Diagram n d s) (W : Finset (Fin n → ℤ)) : Prop :=
  ∀ y ∈ W, ∀ e ∈ D.edges, 0 < D.H.label n (extendZero y) origin e

theorem chain_positive (C : D.GridChain W V Q M R) (ha : D.PositiveAnchors W)
    (hx : x ∈ C.front d)
    (hu : ∀ e ∈ D.edges, ∀ ω ∈ words d, 0 ≤ D.src C.weights (extendZero x) A e ω) :
    D.Positive C.weights (extendZero x) A := by
  have h : D.Admits W (fun _ p => 0 < p) (fun _ _ _ => True) :=
    fun y hy => ⟨ha y hy, fun _ _ _ _ => trivial⟩
  exact fun e he ω hω => ⟨hu e he ω hω, (chain_transfer C h hx A ω).1 e he⟩

variable {ι : Type*}

/-- The ledger entries are the union of the sources and labels in every
column of every retained whole grid. -/
def batch (D : Diagram n d s) (K : Vec) (I : Finset ι)
    (X : ι → Fin n → ℤ) (B : ι → ℤ) : Finset (ℕ × ℕ) :=
  I.biUnion (fun i => D.inner K (extendZero (X i)) (B i))

theorem batch_count (D : Diagram n d s) (K : Vec) (I : Finset ι)
    (X : ι → Fin n → ℤ) (B : ι → ℤ) :
    (D.batch K I X B).card ≤ 16 * (2^s * (I.card * 2^d)) := by
  have h := card_union_bounded I _ (fun i _ => D.inner_count K (extendZero (X i)) (B i))
  apply h.trans_eq
  ac_rfl

theorem batch_repeated (C : D.GridChain W V Q M R) (hd : 0 < d) (hQ : 2 ≤ Q)
    (ha : D.PositiveAnchors W) (I : Finset ι) (X : ι → Fin n → ℤ) (B : ι → ℤ)
    (hx : ∀ i ∈ I, X i ∈ C.front d)
    (hu : ∀ i ∈ I, ∀ e ∈ D.edges, ∀ ω ∈ words d,
      0 ≤ D.src C.weights (extendZero (X i)) (B i) e ω) :
    Repeated (2^s) (D.batch C.weights I X B) :=
  repeated_union I _ fun i hi =>
    inner_repeated (chain_spacious C hd hQ) (chain_positive C ha (hx i hi) (hu i hi))

/-- The repeated field and the inner cardinality are consequences of the
column diagrams, the common chain and nonnegative source positions. -/
theorem ledger_of_chain (C : D.GridChain W V Q M R) (hd : 0 < d) (hQ : 2 ≤ Q)
    (ha : D.PositiveAnchors W) (I : Finset ι) (X : ι → Fin n → ℤ) (B : ι → ℤ)
    (hx : ∀ i ∈ I, X i ∈ C.front d)
    (hu : ∀ i ∈ I, ∀ e ∈ D.edges, ∀ ω ∈ words d,
      0 ≤ D.src C.weights (extendZero (X i)) (B i) e ω)
    (P : Layout) (m : ℕ) (ordinary : Finset (ℕ × ℕ))
    (listed : P.primes ⊆ (D.batch C.weights I X B).image Prod.snd ∪
                          ordinary.image Prod.snd)
    (ordinaryCount : ordinary.card ≤ 16 * (m - 2^s * (I.card * 2^d)))
    (enough : m ≤ (2^s+4) * (I.card * 2^d))
    (fits : 2^s * (I.card * 2^d) ≤ m) :
    ∃ L : Ledger P (2^s) (I.card * 2^d) m,
      L.inner = D.batch C.weights I X B ∧ L.ordinary = ordinary ∧
      2^s * P.primes.card ≤ 80*m := by
  let L : Ledger P (2^s) (I.card * 2^d) m := {
    inner := D.batch C.weights I X B
    ordinary := ordinary
    listed := listed
    innerCount := D.batch_count C.weights I X B
    ordinaryCount := ordinaryCount
    repeated := batch_repeated C hd hQ ha I X B hx hu
    enough := enough
    fits := fits
  }
  exact ⟨L,rfl,rfl,L.cost (Nat.pow_pos (by decide))⟩

end Diagram

/-! The four-center diagram has two A vertices followed by four C
vertices per layer pair. Consecutive pairs share the two A vertices. -/

namespace Standard

def side (j : ℕ) : Bool := decide (j % 6 < 2)

def edge (exit entry : ℕ → ℤ) (a : ℕ) : Edge :=
  let i := a / 16
  let j := a % 2
  let t := (a / 2) % 4
  if a % 16 < 8 then
    ⟨6*i+j, 6*i+2+t, exit t, 0⟩
  else
    ⟨6*i+2+t, 6*(i+1)+j, if j=0 then 1 else -1, entry t⟩

variable (exit entry : ℕ → ℤ)

theorem edge_layered {a b : ℕ} (ha : a < 16*b) :
    Layered side (6*b+2) (edge exit entry a) := by
  unfold Layered side edge
  dsimp only
  split <;> simp only [ne_eq, decide_eq_decide] <;> omega

theorem edge_indices {a z : ℕ}
    (hu : (edge exit entry a).u = (edge exit entry z).u)
    (hv : (edge exit entry a).v = (edge exit entry z).v) :
    a = z := by
  by_cases h₁ : a % 16 < 8 <;> by_cases h₂ : z % 16 < 8 <;>
    simp only [edge, h₁, h₂, ↓reduceIte] at hu hv <;> omega

theorem edge_inj : Function.Injective (edge exit entry) := by
  intro a z he
  exact edge_indices exit entry (congrArg Edge.u he) (congrArg Edge.v he)

theorem edge_increasing (a : ℕ) : (edge exit entry a).u < (edge exit entry a).v := by
  unfold edge
  dsimp only
  split <;> dsimp only <;> omega

theorem edge_separate {a z : ℕ} (h : edge exit entry z ≠ edge exit entry a) :
    Separate (edge exit entry a) (edge exit entry z) := by
  constructor
  · intro hu hv
    exact h (congrArg _ (edge_indices exit entry hu hv).symm)
  · intro hu hv
    have ha := edge_increasing exit entry a
    have hz := edge_increasing exit entry z
    omega

theorem slots_filter (F : ℕ → Edge) (e : Edge) (d : ℕ) :
    slots F e d = ((range d).filter (fun i => F i = e)).card := by
  induction d with
  | zero => simp [slots]
  | succ d ih =>
    rw [slots, ih, range_add_one, filter_insert]
    split <;> simp

theorem slots_mod {m a : ℕ} (ha : a < m) (s : ℕ) :
    slots (fun i => edge exit entry (i % m)) (edge exit entry a) (s*m) = s := by
  have hm : 0 < m := by omega
  rw [slots_filter]
  have hh : ((range (s*m)).filter (fun i => edge exit entry (i % m) = edge exit entry a))
      = (range s).image (fun i => i*m+a) := by
    ext i
    simp only [mem_filter, mem_range, mem_image, (edge_inj exit entry).eq_iff]
    constructor
    · rintro ⟨hi,hmod⟩
      refine ⟨i / m, (Nat.div_lt_iff_lt_mul hm).mpr hi, ?_⟩
      rw [Nat.mul_comm, ← hmod, Nat.div_add_mod]
    · rintro ⟨j,hj,rfl⟩
      constructor
      · have hl := Nat.mul_le_mul_right m (show j+1 ≤ s by omega)
        rw [Nat.add_mul, Nat.one_mul] at hl
        omega
      · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  rw [hh, card_image_of_injOn, card_range]
  intro i _ j _ he
  exact Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel he)

/-- Use the index a mod 16b in each of the s rounds of bits. -/
def diagram (s : ℕ) : Diagram (6*2^s+2) (s*(16*2^s)) s where
  side := side
  edges := (range (16*2^s)).image (edge exit entry)
  F i := edge exit entry (i % (16*2^s))
  width := card_image_le.trans_eq (card_range _)
  layered := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact edge_layered exit entry (mem_range.mp ha)
  separate := by
    intro e he f hf
    obtain ⟨a,_,rfl⟩ := mem_image.mp he
    obtain ⟨z,_,rfl⟩ := mem_image.mp hf
    exact edge_separate exit entry
  valid := by
    intro i _
    exact mem_image.mpr ⟨_, mem_range.mpr (Nat.mod_lt i
      (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))),rfl⟩
  assigned := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact slots_mod exit entry (mem_range.mp ha) s

end Standard

/-! Thin subsets of a fine lattice box. -/

variable {n M q p : ℕ} {x y c : Fin n → ℤ}

/-- At most one admissible point on each line in one coordinate
direction, after restricting to the indicated finite set. -/
def OnLines (B : Finset (Fin n → ℤ)) (P : (Fin n → ℤ) → Prop) : Prop :=
  ∃ u : Fin n, ∀ x ∈ B, ∀ y ∈ B, P x → P y → (∀ j, j ≠ u → x j = y j) → x = y

theorem finite_bump (u : Fin n) (hxy : ∀ j, j ≠ u → x j = y j) :
    bump (extendZero x) u.val (y u - x u) = extendZero y := by
  funext i
  by_cases h : i = u.val
  · subst i
    simp [bump]
  · by_cases hi : i < n
    · have he := hxy ⟨i,hi⟩ (fun e => h (congrArg Fin.val e))
      simp [bump, h, extendZero, hi, he]
    · simp [bump, h, extendZero, hi]

theorem finite_ext (u : Fin n) (hxy : ∀ j, j ≠ u → x j = y j) (he : y u - x u = 0) :
    x = y := by
  funext j
  by_cases h : j = u
  · subst j
    omega
  · exact hxy j h

theorem thin_on_lines (B : Finset (Fin n → ℤ)) (hn : 0 < n)
    {g : Vec → ℤ} (hg : Thin n g) :
    OnLines B (fun a => g (extendZero a) = 0) := by
  rcases hg with hg | ⟨i,hi,hg⟩
  · exact ⟨⟨0,hn⟩, fun _ _ _ _ h₁ => False.elim (hg _ h₁)⟩
  · let u : Fin n := ⟨i,hi⟩
    refine ⟨u, ?_⟩
    intro x _ y _ hx hy hxy
    apply finite_ext u hxy
    apply hg (extendZero x) _ hx
    rw [show i = u.val from rfl, finite_bump u hxy]
    exact hy

theorem int_prime_splits (hp : p.Prime) (a b : ℤ) (h : (p : ℤ) ∣ a*b) :
    (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_mul] at h
  rw [← Int.natAbs_dvd_natAbs, ← Int.natAbs_dvd_natAbs (b := b), Int.natAbs_natCast]
  exact hp.dvd_mul.mp h

theorem old_prime_on_lines (H : Form) (F : ℕ → Edge) (ω : Bits)
    {K : Vec} {A h r : ℤ} (u : Fin n) (hM : 1 < M)
    (hk : ∀ i < d, (M : ℤ) ∣ K i) (hp : p.Prime)
    (hwide : M * (mass K d + 1) < p) (hq : q ≤ p) :
    OnLines (box M c (fun _ => q)) (fun a =>
      (H.position n (extendZero a) A (grid F K ω d) u.val + h) % (p : ℤ) = r) := by
  refine ⟨u, ?_⟩
  intro x hx y hy h₁ h₂ hxy
  obtain ⟨i,hi,he⟩ := mem_image.mp (Fintype.mem_piFinset.mp hx u)
  obtain ⟨j,hj,hf⟩ := mem_image.mp (Fintype.mem_piFinset.mp hy u)
  have hi' : i < q := mem_range.mp hi
  have hj' : j < q := mem_range.mp hj
  change c u + (M : ℤ)*i = x u at he
  change c u + (M : ℤ)*j = y u at hf
  have heq : y u - x u = (M : ℤ)*((j : ℤ) - i) := by rw [Int.mul_sub]; omega
  have ht : ((j : ℤ) - i).natAbs < (p : ℤ).natAbs := by omega
  have hz : (j : ℤ) - i = 0 := by
    apply old_prime_single (H := H) (h := h) (extendZero x) A F ω
      (by simpa using hM) hk u.isLt (int_prime_splits hp) (by simpa using hwide) ht
    rw [← heq, finite_bump u hxy]
    exact h₂.trans h₁.symm
  apply finite_ext u hxy
  rw [heq, hz, Int.mul_zero]

/-- A joint selection of the translation and the integer anchor.
The list of equations may vary with the translation. -/
theorem choose_avoiding {ι κ : Type*} (J : Finset ι) (I : Finset κ)
    (S : ι → Finset (Fin n → ℤ)) (E : ι → κ → (Fin n → ℤ) → Prop)
    (hM : 0 < M) (hsub : ∀ j ∈ J, S j ⊆ box M c (fun _ => q))
    (hthin : ∀ j ∈ J, ∀ t ∈ I, OnLines (box M c (fun _ => q)) (E j t))
    (hs : J.card * (I.card * q^n) < q * ∑ j ∈ J, (S j).card) :
    ∃ j ∈ J, ∃ a ∈ S j, ∀ t ∈ I, ¬ E j t a := by
  let B := fun j t => (S j).filter (E j t)
  have hb (j) (hj : j ∈ J) : q * (I.biUnion (B j)).card ≤ I.card * q^n := by
    have hsmall (t) (_ : t ∈ I) : B j t ⊆ box M c (fun _ => q) :=
      (filter_subset _ _).trans (hsub j hj)
    simpa using thin_union c q I (B j) hM hsmall (by
      intro t ht
      obtain ⟨u,hu⟩ := hthin j hj t ht
      exact ⟨u, fun x hx y hy =>
        hu x (hsmall t ht hx) y (hsmall t ht hy) (mem_filter.mp hx).2 (mem_filter.mp hy).2⟩)
  obtain ⟨j,hj,a,ha,hfree⟩ := choose_joint J S (fun j => I.biUnion (B j)) hb hs
  exact ⟨j,hj,a,ha,fun t ht h => hfree (mem_biUnion.mpr
    ⟨t,ht,mem_filter.mpr ⟨ha,h⟩⟩)⟩

namespace Diagram

variable {n s V Q M R q : ℕ} {W : Finset (Fin n → ℤ)} (D : Diagram n d s)

theorem dir_le_one (i u : ℕ) : (D.dir i u).natAbs ≤ 1 := by
  have hb (v : ℕ) : D.H.entry u v = 0 ∨ D.H.entry u v = 1 := by
    simp only [H, bipartite]
    grind only
  have h₁ := hb (D.F i).v
  have h₂ := hb (D.F i).u
  unfold dir
  omega

/-- A dense family in one common fine box. All labels and endpoint
differences are transferred from the original anchor conditions. -/
theorem dense_columns (center : Fin n → ℤ) (length : Fin n → ℕ)
    (hd : 0 < d) (hQ : 2 ≤ Q) (hM : 0 < M) (hq : 0 < q)
    (hV : 0 < ∏ u, length u) (hsub : W ⊆ box M center length)
    (hcount : (∏ u, length u) ≤ R * W.card)
    (hside : ∀ u, 4*n*margin Q R d 1 ≤ length u)
    (hfine : ∀ u, q ≤ length u)
    {P : Edge → ℤ → Prop} {T : ℕ → ℕ → ℤ → Prop} (ha : D.Admits W P T) :
    ∃ C : D.GridChain W (∏ u, length u) Q M R,
      Spacious C.weights 2 d ∧ (∀ i < d, (M : ℤ) ∣ C.weights i) ∧
      ∃ (base : Fin n → ℤ) (S : Finset (Fin n → ℤ)),
        S.Nonempty ∧ S ⊆ box M base (fun _ => q) ∧ S ⊆ C.front d ∧
        4 * q^n ≤ 2^n * (4*R)^(2^d) * S.card ∧
        ∀ a ∈ S, ∀ A : ℤ, ∀ ω : Bits,
          (∀ e ∈ D.edges, P e (D.primeLabel C.weights (extendZero a) e ω)) ∧
          ∀ i < n, ∀ j < n, T i j
            (D.H.position n (extendZero a) A (grid D.F C.weights ω d) i -
             D.H.position n (extendZero a) A (grid D.F C.weights ω d) j) := by
  have hchain : Nonempty (D.GridChain W (∏ u, length u) Q M R) :=
    exists_box_chain (D := 1) center length (by omega) hM hV hsub hcount
      (fun i _ u => D.dir_le_one i u.val) (by simpa using hside)
  obtain ⟨C⟩ := hchain
  obtain ⟨base,S,hne,hbox,hs,hsize⟩ :=
    C.small_box center length q hV le_rfl hsub hq hfine
  obtain ⟨_,_,hk⟩ := C.weight_data hd (by omega) (B := 2) (by omega)
  exact ⟨C,chain_spacious C hd hQ,hk,base,S,hne,hbox,hs,by simpa using hsize,
    fun _ hx A ω => chain_transfer C ha (hs hx) A ω⟩

variable {D} {K θ : Vec} {A : ℤ} {e : Edge}

/-- Both children when the grid source is viewed as a natural number. -/
theorem children (hp : D.Positive K θ A) (he : e ∈ D.edges) (hω : ω ∈ words d) :
    let x := D.incidence K θ A e ω
    let t := (D.H.position n θ A (grid D.F K ω d) e.v + e.c).toNat
    x.1 + (x.2 - 1) = t - 1 ∧ x.1 + (x.2 + 1) = t + 1 := by
  obtain ⟨hu,hl⟩ := hp e he ω hω
  have hgap := label_eq_gap θ A (grid D.F K ω d) (layered_fits (D.layered e he))
  change D.primeLabel K θ e ω =
    (D.H.position n θ A (grid D.F K ω d) e.v + e.c) - D.src K θ A e ω at hgap
  dsimp only [incidence]
  omega

theorem row_congruent (hs : Spacious K 2 d) (hp : D.Positive K θ A)
    (he : e ∈ D.edges) {a b : ℕ × ℕ}
    (ha : a ∈ D.row K θ A e) (hb : b ∈ D.row K θ A e) (heq : a.2 = b.2) :
    a.1 % a.2 = b.1 % b.2 := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  obtain ⟨hsu,hlu⟩ := hp e he u hu
  obtain ⟨hsv,hlv⟩ := hp e he v hv
  dsimp only [incidence] at heq ⊢
  have hlabel : D.primeLabel K θ e u = D.primeLabel K θ e v := by omega
  have ho := (bipartite_label_iff θ (D.layered e he) D.layered_bit hs
    (D.separated he)).mp hlabel
  have hmod := (grid_reuse θ A K (layered_fits (D.layered e he)) ho).2.2
  change D.src K θ A e v % D.primeLabel K θ e u =
    D.src K θ A e u % D.primeLabel K θ e u at hmod
  apply Int.natCast_inj.mp
  rw [Int.natCast_emod, Int.natCast_emod, Int.toNat_of_nonneg hsu,
    Int.toNat_of_nonneg hsv, Int.toNat_of_nonneg hlu.le, Int.toNat_of_nonneg hlv.le,
    ← hlabel]
  exact hmod.symm

theorem row_divides (hs : Spacious K 2 d) (hp : D.Positive K θ A)
    (he : e ∈ D.edges) {a b : ℕ × ℕ}
    (ha : a ∈ D.row K θ A e) (hb : b ∈ D.row K θ A e) (heq : a.2 = b.2)
    (r : ℕ) (hd : a.2 ∣ r + a.1) : b.2 ∣ r + b.1 := by
  have hm := row_congruent hs hp he ha hb heq
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hm, heq] at hd
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  exact hd

end Diagram


end

end GN06.ReuseBridge
