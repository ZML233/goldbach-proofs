import Mathlib
import Conjectures.ListEdgeColouring.GlynnPfaffianPrimeMinusOneComplete
import Conjectures.ListEdgeColouring.KasteleynEllinghamGoddynPlanarRegular

/-!
The six positions are ac, bd, ad, bc, ab, cd. Consecutive pairs are
nonincident. In a diamond, position five is a dummy with a fresh list of
size six. If either of the first two pairs shares a colour, use it twice
and finish in an order chosen by the residual list sizes. Otherwise Hall's
inequalities follow from those sizes and the two disjointness conditions.
This local argument applies even when the two low-degree tips of the
diamond have an edge in the part that has already been coloured.

For a graph of order at most six, inject the active vertices into six
positions and transfer the lists to the complete graph, completing the
family of lists wherever necessary. The prime-seven case of the imported
Pfaffian theorem supplies its colouring.
-/

open Finset Equiv LecCross RotateMatch FaceParity
open scoped Classical
noncomputable section
namespace SixPeel

def need : Fin 3 → Fin 6 → ℕ :=
  ![![3,3,3,3,4,2], ![3,2,3,2,3,6], ![3,2,2,3,4,6]]
abbrev Apart (a b c d : ℕ) := a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d
lemma apart_rev {a b c d} (h : Apart a b c d) : Apart c d a b :=
  ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,h.2.2.2.symm⟩
abbrev Good (f : Fin 6 → ℕ) :=
  Apart (f 0) (f 1) (f 2) (f 3) ∧ Apart (f 0) (f 1) (f 4) (f 5) ∧ Apart (f 2) (f 3) (f 4) (f 5)
lemma one (s : Finset ℕ) (x : ℕ) (h : 2 ≤ s.card) : ∃ z ∈ s, z ≠ x := by
  simpa using (exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset ℕ).card < s.card by simp;omega))
lemma two (s : Finset ℕ) (x y : ℕ) (h : 3 ≤ s.card) : ∃ z ∈ s, z ≠ x ∧ z ≠ y := by
  have ha := card_insert_le x ({y} : Finset ℕ)
  simpa [not_or] using (exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Finset ℕ).card < s.card by rw [card_singleton] at ha;omega))
lemma three (s : Finset ℕ) (x y z : ℕ) (h : 4 ≤ s.card) :
    ∃ w ∈ s, w ≠ x ∧ w ≠ y ∧ w ≠ z := by
  have ha := card_insert_le x ({y,z} : Finset ℕ)
  have hb := card_insert_le y ({z} : Finset ℕ)
  simpa [not_or] using (exists_mem_notMem_of_card_lt_card
    (show ({x,y,z} : Finset ℕ).card < s.card by rw [card_singleton] at hb;omega))
abbrev Leftover (C D E F : Finset ℕ) (x : ℕ) :=
  ∃ c ∈ C, ∃ d ∈ D, ∃ e ∈ E, ∃ f ∈ F,
    Apart x x c d ∧ Apart x x e f ∧ Apart c d e f
lemma diamond_left (C D E F : Finset ℕ) (x : ℕ)
    (hc : 3 ≤ C.card) (hd : 2 ≤ D.card) (he : 3 ≤ E.card) (hf : 4 ≤ F.card) :
    Leftover C D E F x := by
  obtain ⟨d,hd',dx⟩ := one D x hd
  obtain ⟨e,he',ex,ed⟩ := two E x d he
  obtain ⟨c,hc',cx,ce⟩ := two C x e hc
  obtain ⟨f,hf',fx,fc,fd⟩ := three F x c d hf
  exact ⟨c,hc',d,hd',e,he',f,hf',⟨cx.symm,dx.symm,cx.symm,dx.symm⟩,
    ⟨ex.symm,fx.symm,ex.symm,fx.symm⟩,ce,fc.symm,ed.symm,fd.symm⟩
end SixPeel
end

open Finset Equiv LecCross RotateMatch FaceParity
open scoped Classical
noncomputable section
namespace SixPeel

lemma leftover (C D E F : Finset ℕ) (x : ℕ)
    (h : (3 ≤ C.card ∧ 3 ≤ D.card ∧ 4 ≤ E.card ∧ 2 ≤ F.card) ∨
      (3 ≤ C.card ∧ 2 ≤ D.card ∧ 3 ≤ E.card ∧ 4 ≤ F.card) ∨
      (2 ≤ C.card ∧ 3 ≤ D.card ∧ 3 ≤ E.card ∧ 4 ≤ F.card)) :
    Leftover C D E F x := by
  rcases h with ⟨hc,hd,he,hf⟩|⟨hc,hd,he,hf⟩|⟨hc,hd,he,hf⟩
  · obtain ⟨f,hf',fx⟩ := one F x hf
    obtain ⟨c,hc',cx,cf⟩ := two C x f hc
    obtain ⟨d,hd',dx,df⟩ := two D x f hd
    obtain ⟨e,he',ex,ec,ed⟩ := three E x c d he
    exact ⟨c,hc',d,hd',e,he',f,hf',⟨cx.symm,dx.symm,cx.symm,dx.symm⟩,
      ⟨ex.symm,fx.symm,ex.symm,fx.symm⟩,ec.symm,cf,ed.symm,df⟩
  · exact diamond_left C D E F x hc hd he hf
  · obtain ⟨d,hd',c,hc',e,he',f,hf',hx,hy,hz⟩ := diamond_left D C E F x hd hc he hf
    exact ⟨c,hc',d,hd',e,he',f,hf',⟨hx.2.1,hx.1,hx.2.1,hx.1⟩,hy,
      hz.2.2.1,hz.2.2.2,hz.1,hz.2.1⟩
lemma complete_pair (t : Fin 3) (L : Fin 6 → Finset ℕ)
    (h : ∀ i, need t i ≤ (L i).card) (x : ℕ) {i j : Fin 6}
    (hij : (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3)) :
    Leftover (L i) (L j) (L 4) (L 5) x := by
  apply leftover
  have hi := h i
  have hj := h j
  have he := h 4
  have hf := h 5
  rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases t <;>
    simp [need,Matrix.cons_val] at hi hj he hf <;> omega

lemma hall6 : ∀ (t : Fin 3) (s : Finset (Fin 6)),
    s.card = 0 ∨ (∃ i ∈ s, s.card ≤ need t i) ∨
    (0 ∈ s ∧ 1 ∈ s ∧ s.card ≤ need t 0 + need t 1) ∨
    (2 ∈ s ∧ 3 ∈ s ∧ s.card ≤ need t 2 + need t 3) := by
  decide
end SixPeel
end

open Finset Equiv LecCross RotateMatch FaceParity
open scoped Classical
noncomputable section
namespace SixPeel

lemma local_color (t : Fin 3) (L : Fin 6 → Finset ℕ)
    (h : ∀ i, need t i ≤ (L i).card) :
    ∃ f : Fin 6 → ℕ, Good f ∧ ∀ i, f i ∈ L i := by
  by_cases h₁ : Disjoint (L 0) (L 1)
  case neg =>
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h₁
    obtain ⟨c,hc,d,hd,e,he,f,hf,h₁,h₂,h₃⟩ :=
      complete_pair t L h x (i := 2) (j := 3) (.inr ⟨rfl,rfl⟩)
    refine ⟨![x,x,c,d,e,f],⟨h₁,h₂,h₃⟩,?_⟩
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hc
    · exact hd
    · exact he
    · exact hf
  by_cases h₂ : Disjoint (L 2) (L 3)
  case neg =>
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h₂
    obtain ⟨a,ha,b,hb,e,he,f,hf,h₃,h₄,h₅⟩ :=
      complete_pair t L h x (i := 0) (j := 1) (.inl ⟨rfl,rfl⟩)
    refine ⟨![a,b,x,x,e,f],⟨apart_rev h₃,h₅,h₄⟩,?_⟩
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hx
    · exact hy
    · exact he
    · exact hf
  have hh (s : Finset (Fin 6)) : s.card ≤ (s.biUnion L).card := by
    have one_le (i) (hi : i ∈ s) : L i ⊆ s.biUnion L :=
      fun _ hw => mem_biUnion.mpr ⟨i,hi,hw⟩
    have pair (i j) (hi : i ∈ s) (hj : j ∈ s) (he : Disjoint (L i) (L j)) :
        need t i + need t j ≤ (s.biUnion L).card := by
      apply (Nat.add_le_add (h i) (h j)).trans
      rw [← card_union_of_disjoint he]
      exact card_le_card (union_subset (one_le i hi) (one_le j hj))
    rcases hall6 t s with h0|⟨i,hi,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩
    · omega
    · exact (hc.trans (h i)).trans (card_le_card (one_le i hi))
    · exact hc.trans (pair _ _ ha hb h₁)
    · exact hc.trans (pair _ _ ha hb h₂)
  obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hh
  refine ⟨f,?_,hm⟩
  unfold Good Apart
  repeat' first | apply And.intro | exact hf.ne (by decide)
end SixPeel
end

open Finset Equiv LecCross RotateMatch FaceParity
open scoped Classical
noncomputable section
namespace SixPeel

def lo : Fin 6 → Fin 4 := ![0,1,0,1,0,2]
def hi : Fin 6 → Fin 4 := ![2,3,3,2,1,3]
def upper : Fin 3 → Fin 4 → ℕ :=
  ![![4,4,5,5],![4,5,4,4],![4,4,4,5]]
def pieces (t : Fin 3) : Finset (Fin 6) := if t = 0 then univ else univ.erase 5
def localDegree (t : Fin 3) (v : Fin 4) :=
  ((pieces t).filter fun i => v = lo i ∨ v = hi i).card
lemma margin : ∀ t i, i ∈ pieces t →
    upper t (lo i) + upper t (hi i) + need t i ≤
    6 + localDegree t (lo i) + localDegree t (hi i) := by decide
lemma small_need : ∀ t i, need t i ≤ 6 := by decide
lemma pair_index : ∀ i j, (lo i = lo j ∧ hi i = hi j ∨ lo i = hi j ∧ hi i = lo j) →
    i = j := by decide
lemma has_first : ∀ t, 0 ∈ pieces t := by decide
lemma sep {f} (h : Good f) {i j} (hne : i ≠ j)
    (hi' : lo i = lo j ∨ lo i = hi j ∨ hi i = lo j ∨ hi i = hi j) : f i ≠ f j := by
  have hcl : ∀ i j, i ≠ j → (lo i = lo j ∨ lo i = hi j ∨ hi i = lo j ∨ hi i = hi j) →
      ((i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3)) ∨
      ((i = 0 ∨ i = 1) ∧ (j = 4 ∨ j = 5)) ∨
      ((i = 2 ∨ i = 3) ∧ (j = 4 ∨ j = 5)) ∨
      ((j = 0 ∨ j = 1) ∧ (i = 2 ∨ i = 3)) ∨
      ((j = 0 ∨ j = 1) ∧ (i = 4 ∨ i = 5)) ∨
      ((j = 2 ∨ j = 3) ∧ (i = 4 ∨ i = 5)) := by decide
  have pair {a b c d} (ha : Apart (f a) (f b) (f c) (f d)) {i j}
      (hh : (i = a ∨ i = b) ∧ (j = c ∨ j = d)) : f i ≠ f j := by
    rcases hh with ⟨rfl|rfl,rfl|rfl⟩
    · exact ha.1
    · exact ha.2.1
    · exact ha.2.2.1
    · exact ha.2.2.2
  rcases hcl i j hne hi' with hh|hh|hh|hh|hh|hh
  · exact pair h.1 hh
  · exact pair h.2.1 hh
  · exact pair h.2.2 hh
  · exact (pair h.1 hh).symm
  · exact (pair h.2.1 hh).symm
  · exact (pair h.2.2 hh).symm
end SixPeel
end

open Finset Equiv LecCross RotateMatch FaceParity
open scoped Classical
noncomputable section
namespace SixPeel
variable {V E : Type} {g : E → Sym2 V} {S : Finset E} {L : E → Finset ℕ} {t : Fin 3}

abbrev Paint (g : E → Sym2 V) (S : Finset E) (L : E → Finset ℕ) :=
  ∃ c : E → ℕ, (∀ e ∈ S, ∀ f ∈ S, Adj g e f → c e ≠ c f) ∧ ∀ e ∈ S, c e ∈ L e
abbrev Exact (S : Finset E) (L : E → Finset ℕ) (k : ℕ) :=
  ∀ e ∈ S, (L e).card = k
abbrev Simple (g : E → Sym2 V) (S : Finset E) := ∀ e ∈ S, (LecCross.Par g S e).card = 1
abbrev Has (g : E → Sym2 V) (S : Finset E) (x y : V) := ∃ e ∈ S, g e = s(x,y)
structure Patch (g : E → Sym2 V) (S : Finset E) (t : Fin 3) where
  v : Fin 4 ↪ V
  edge : Fin 6 → E
  cap : ∀ x, (LecCross.Star g S (v x)).card ≤ upper t x
  mem : ∀ i ∈ pieces t, edge i ∈ S
  atEdge : ∀ i ∈ pieces t, g (edge i) = s(v (lo i),v (hi i))
variable (P : Patch g S t)
def Patch.cut : Finset E := (pieces t).image P.edge
def Patch.rest : Finset E := S \ P.cut
lemma Patch.inj : Set.InjOn P.edge ↑(pieces t) := by
  intro i hi j hj he
  have hh := (P.atEdge _ hi).symm.trans ((congrArg g he).trans (P.atEdge _ hj))
  rw [Sym2.eq_iff] at hh
  exact pair_index i j (by simpa only [P.v.injective.eq_iff] using hh)
lemma Patch.sub : P.cut ⊆ S := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  exact P.mem i hi
lemma Patch.smaller : P.rest.card < S.card := by
  have h := card_sdiff_add_card_eq_card P.sub
  have hc : 0 < P.cut.card := card_pos.mpr ⟨_,mem_image_of_mem _ (has_first t)⟩
  unfold Patch.rest
  omega
lemma Patch.degree (x) :
    (LecCross.Star g P.rest (P.v x)).card + localDegree t x ≤ upper t x := by
  let U := (pieces t).filter fun i => x = lo i ∨ x = hi i
  let B := U.image P.edge
  have hb : B.card = localDegree t x :=
    card_image_iff.mpr (P.inj.mono (by exact fun _ h => (mem_filter.mp h).1))
  have hs : B ⊆ LecCross.Star g S (P.v x) := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    obtain ⟨hi,hx⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨P.mem _ hi, by
      rw [P.atEdge _ hi,Sym2.mem_iff];simpa only [P.v.injective.eq_iff] using hx⟩
  have ht : LecCross.Star g P.rest (P.v x) ⊆ LecCross.Star g S (P.v x) \ B := by
    intro e he
    obtain ⟨he,hv⟩ := mem_filter.mp he
    obtain ⟨hm,hn⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hm,hv⟩,fun h => hn (image_mono P.edge (filter_subset _ _) h)⟩
  rw [← hb]
  exact (Nat.add_le_add_right (card_le_card ht) _).trans
    ((card_sdiff_add_card_eq_card hs).le.trans (P.cap x))
end SixPeel
end

open Finset Equiv LecCross RotateMatch FaceParity
open scoped Classical
noncomputable section
namespace SixPeel
variable {V E : Type} {g : E → Sym2 V} {S : Finset E} {L : E → Finset ℕ} {t : Fin 3}
variable (P : Patch g S t)

def Patch.used (c : E → ℕ) (x : Fin 4) :=
  (LecCross.Star g P.rest (P.v x)).image c
def Patch.free (c : E → ℕ) (L : E → Finset ℕ) (i : Fin 6) :=
  if i ∈ pieces t then L (P.edge i) \ (P.used c (lo i) ∪ P.used c (hi i))
  else range 6
lemma Patch.budget (c : E → ℕ) (hl : Exact S L 6) (i : Fin 6) :
    need t i ≤ (P.free c L i).card := by
  unfold Patch.free
  split
  case isFalse => rw [card_range];exact small_need t i
  case isTrue hi' =>
    let U := P.used c (lo i) ∪ P.used c (hi i)
    have hh : 6 ≤ (L (P.edge i) \ U).card + U.card := by
      rw [card_sdiff_add_card,← hl (P.edge i) (P.mem i hi')]
      exact card_le_card subset_union_left
    have bound (x) : (P.used c x).card + localDegree t x ≤ upper t x :=
      (Nat.add_le_add_right card_image_le _).trans (P.degree x)
    have hb : U.card ≤ (P.used c (lo i)).card + (P.used c (hi i)).card := card_union_le _ _
    have h₁ := bound (lo i)
    have h₂ := bound (hi i)
    have hm := margin t i hi'
    change need t i ≤ (L (P.edge i) \ U).card
    omega
lemma Patch.separate (f) (hf : Good f) {i j} (hi' : i ∈ pieces t) (hj : j ∈ pieces t)
    (h : Adj g (P.edge i) (P.edge j)) : f i ≠ f j := by
  obtain ⟨hne,x,hx,hy⟩ := h
  apply sep hf (fun e => hne (congrArg P.edge e))
  rw [P.atEdge i hi',Sym2.mem_iff] at hx
  rw [P.atEdge j hj,Sym2.mem_iff] at hy
  rcases hx with h|h <;> rw [h] at hy <;> simp only [P.v.injective.eq_iff] at hy
  · exact hy.imp_right Or.inl
  · exact .inr (.inr hy)
lemma Patch.avoid (f : Fin 6 → ℕ) (c : E → ℕ) (hf : ∀ i, f i ∈ P.free c L i)
    {i} (hi' : i ∈ pieces t) {e} (he : e ∈ P.rest)
    (h : Adj g (P.edge i) e) : f i ≠ c e := by
  have h' := hf i
  rw [Patch.free,if_pos hi'] at h'
  obtain ⟨_,x,hx,hy⟩ := h
  rw [P.atEdge i hi',Sym2.mem_iff] at hx
  intro eq
  apply (mem_sdiff.mp h').2
  rw [eq,mem_union]
  rcases hx with rfl|rfl
  · exact .inl (mem_image_of_mem _ (mem_filter.mpr ⟨he,hy⟩))
  · exact .inr (mem_image_of_mem _ (mem_filter.mpr ⟨he,hy⟩))
end SixPeel
end

open Finset Equiv LecCross RotateMatch FaceParity
open scoped Classical
noncomputable section
namespace SixPeel
variable {V E : Type} {g : E → Sym2 V} {S : Finset E} {L : E → Finset ℕ} {t : Fin 3}
variable (P : Patch g S t)

lemma Patch.repair (hl : Exact S L 6) (hr : Paint g P.rest L) : Paint g S L := by
  obtain ⟨c,hc,cl⟩ := hr
  obtain ⟨f,hf,fh⟩ := local_color _ _ (P.budget c hl)
  have pick (e : E) (he : e ∈ P.cut) : ∃ i ∈ pieces t, P.edge i = e := mem_image.mp he
  let C (e) := if h : e ∈ P.cut then f (pick e h).choose else c e
  have inside (i) (hi : i ∈ pieces t) : C (P.edge i) = f i := by
    have he : P.edge i ∈ P.cut := mem_image_of_mem P.edge hi
    unfold C
    rw [dif_pos he]
    obtain ⟨hj,hj'⟩ := (pick (P.edge i) he).choose_spec
    exact congrArg f (P.inj hj hi hj')
  have outside (e) (he : e ∈ P.rest) : C e = c e := dif_neg (mem_sdiff.mp he).2
  have classify (e : E) (he : e ∈ S) : (∃ i ∈ pieces t, P.edge i = e) ∨ e ∈ P.rest := by
    by_cases h : e ∈ P.cut
    · exact .inl (pick e h)
    · exact .inr (mem_sdiff.mpr ⟨he,h⟩)
  refine ⟨C,?_,?_⟩
  · intro a ha b hb h
    rcases classify a ha with ⟨i,hi,rfl⟩|ha <;> rcases classify b hb with ⟨j,hj,rfl⟩|hb
    · rw [inside i hi,inside j hj]
      exact P.separate _ hf hi hj h
    · rw [inside i hi,outside b hb]
      exact P.avoid f c fh hi hb h
    · rw [outside a ha,inside j hj]
      obtain ⟨hne,x,hx,hy⟩ := h
      exact (P.avoid f c fh hj ha ⟨hne.symm,x,hy,hx⟩).symm
    · rw [outside a ha,outside b hb]
      exact hc _ ha _ hb h
  · intro a ha
    rcases classify a ha with ⟨i,hi,rfl⟩|ha
    · rw [inside i hi]
      have hh := fh i
      rw [Patch.free,if_pos hi] at hh
      exact (mem_sdiff.mp hh).1
    · rw [outside _ ha]
      exact cl _ ha
end SixPeel
end

open Finset Equiv LecCross RotateMatch FaceParity
open scoped Classical
noncomputable section
namespace SixPeel
variable {V E : Type} {g : E → Sym2 V} {S : Finset E} {L : E → Finset ℕ} {t : Fin 3}

lemma peel (hl : Exact S L 6)
    (hr : ∀ T ⊆ S, T.card < S.card → Paint g T L) (t : Fin 3)
    {a b c d : V} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (hab : Has g S a b) (hac : Has g S a c) (had : Has g S a d)
    (hbc : Has g S b c) (hbd : Has g S b d) (hcd : t = 0 → Has g S c d)
    (ha : (LecCross.Star g S a).card ≤ upper t 0)
    (hb : (LecCross.Star g S b).card ≤ upper t 1)
    (hc : (LecCross.Star g S c).card ≤ upper t 2)
    (hd : (LecCross.Star g S d).card ≤ upper t 3) : Paint g S L := by
  have inj : Function.Injective (![a,b,c,d] : Fin 4 → V) := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.cons_val,ab,ac,ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm] at h ⊢
  let v : Fin 4 ↪ V := ⟨_,inj⟩
  have cap : ∀ x, (LecCross.Star g S (v x)).card ≤ upper t x := by
    intro x
    fin_cases x
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have aux (i) (hi' : i ∈ pieces t) : Has g S (v (lo i)) (v (hi i)) := by
    fin_cases i
    · exact hac
    · exact hbd
    · exact had
    · exact hbc
    · exact hab
    · apply hcd
      by_contra h
      simp [pieces,h] at hi'
  have total (i) : ∃ e : E, i ∈ pieces t → e ∈ S ∧ g e = s(v (lo i),v (hi i)) := by
    by_cases h : i ∈ pieces t
    · obtain ⟨e,he,hg⟩ := aux i h
      exact ⟨e,fun _ => ⟨he,hg⟩⟩
    · exact ⟨hab.choose,fun hi => (h hi).elim⟩
  choose edge h using total
  let P : Patch g S t := ⟨v,edge,cap,fun i hi => (h i hi).1,fun i hi => (h i hi).2⟩
  exact P.repair hl (hr P.rest sdiff_subset P.smaller)
end SixPeel
end

open Finset Equiv LecCross RotateMatch FaceParity
open scoped Classical
noncomputable section
namespace SixPeel
variable {V E : Type} {g : E → Sym2 V} {S : Finset E} {L : E → Finset ℕ} {t : Fin 3}

lemma sublists (S : Finset E) (h : Exact S L 6) :
    ∃ D, Exact S D 5 ∧ ∀ e ∈ S, D e ⊆ L e := by
  have per (e) : ∃ D : Finset ℕ, e ∈ S → D.card = 5 ∧ D ⊆ L e := by
    by_cases he : e ∈ S
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (L e).card by rw [h _ he];decide)
      exact ⟨_,fun _ => ⟨(card_erase_of_mem hx).trans (by rw [h e he]),erase_subset _ _⟩⟩
    · exact ⟨∅,fun he' => (he he').elim⟩
  choose D hD using per
  exact ⟨D,fun e he => (hD e he).1,fun e he => (hD e he).2⟩
lemma grow {D : E → Finset ℕ} (h : Paint g S D) (hs : ∀ e ∈ S, D e ⊆ L e) :
    Paint g S L := by
  obtain ⟨c,hc,hD⟩ := h
  exact ⟨c,hc,fun e he => hs e he (hD e he)⟩
abbrev K := {p : Fin 6 × Fin 6 // p.1 < p.2}
def join (p : K) : Sym2 (Fin 6) := s(p.val.1,p.val.2)
lemma join_loop : Loop join := fun p => by
  rw [join,Sym2.mk_isDiag_iff]
  exact p.property.ne
lemma join_inj : Function.Injective join := by
  intro a b he
  rcases Sym2.eq_iff.mp he with h|h
  · exact Subtype.ext (Prod.ext h.1 h.2)
  · have h₁ := a.property
    rw [h.1,h.2] at h₁
    exact (not_lt_of_ge h₁.le b.property).elim
lemma k_degree (x : Fin 6) : (LecCross.Star join univ x).card = 5 := by
  have hs : LecCross.Star join univ x =
      univ.filter (fun p : K => x = p.val.1 ∨ x = p.val.2) := by
    ext
    simp [LecCross.Star,join,Sym2.mem_iff]
  rw [hs]
  fin_cases x <;> decide
lemma k_reg : Reg join univ 5 := by
  intro p _
  refine ⟨card_eq_one.mpr ⟨p,?_⟩,fun x _ => k_degree x⟩
  ext q
  simp [LecCross.Par,join_inj.eq_iff]
lemma k_act : univ.map (Function.Embedding.refl (Fin 6)) = Act join univ := by
  ext x
  have h : 0 < (LecCross.Star join univ x).card := by rw [k_degree];decide
  obtain ⟨e,he⟩ := card_pos.mp h
  have hh : x ∈ join e := by simpa [LecCross.Star] using he
  have hc := active (mem_univ e) hh
  simp [hc]
end SixPeel
end

open Finset Equiv LecCross RotateMatch FaceParity
open scoped Classical
noncomputable section
namespace SixPeel
variable {V E : Type} {g : E → Sym2 V} {S : Finset E} {L : E → Finset ℕ} {t : Fin 3}

lemma unique_edge (hs : Simple g S) {a b : ↥S} (he : g a.val = g b.val) : a = b := by
  obtain ⟨e,h⟩ := card_eq_one.mp (hs b.val b.property)
  have ha : a.val ∈ LecCross.Par g S b.val := mem_filter.mpr ⟨a.property,he⟩
  have hb : b.val ∈ LecCross.Par g S b.val := mem_filter.mpr ⟨b.property,rfl⟩
  rw [h,mem_singleton] at ha hb
  exact Subtype.ext (ha.trans hb.symm)
lemma up (x y : Fin 6) (h : x ≠ y) : ∃ e, join e = s(x,y) := by
  rcases lt_or_gt_of_ne h with he|he
  · exact ⟨⟨(x,y),he⟩,rfl⟩
  · exact ⟨⟨(y,x),he⟩,Sym2.eq_swap⟩

lemma pack (hg : Loop g) (hs : Simple g S) (hn : (Act g S).card ≤ 6) :
    ∃ f : ↥S ↪ K, ∀ a b : ↥S, Adj g a.val b.val → Adj join (f a) (f b) := by
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥(Act g S) ≤ Fintype.card (Fin 6) by simpa)
  obtain ⟨u,hu⟩ := get_ends g S
  have pair (e : ↥S) : ∃ p, join p = s(v (u (e,false)), v (u (e,true))) :=
    up _ _ (v.injective.ne (fun h => diff hg hu (e,false) (congrArg Subtype.val h)))
  choose f hf using pair
  have inj : Function.Injective f := by
    intro a b h
    have hh := (hf a).symm.trans ((congrArg join h).trans (hf b))
    apply unique_edge hs
    rw [hu,hu,Sym2.eq_iff]
    rw [Sym2.eq_iff] at hh
    simpa only [v.injective.eq_iff,Subtype.ext_iff] using hh
  have mem (a : ↥S) (x : ↥(Act g S)) (hx : x.val ∈ g a.val) : v x ∈ join (f a) := by
    rw [hu,Sym2.mem_iff] at hx
    rw [hf,Sym2.mem_iff]
    simpa only [v.injective.eq_iff,Subtype.ext_iff] using hx
  refine ⟨⟨f,inj⟩,?_⟩
  rintro a b ⟨hne,x,hx,hy⟩
  let w : ↥(Act g S) := ⟨x,active a.property hx⟩
  exact ⟨inj.ne (fun h => hne (congrArg Subtype.val h)),v w,mem a w hx,mem b w hy⟩

lemma transfer (hg : Loop g) (hs : Simple g S) (hn : (Act g S).card ≤ 6)
    (hL : Exact S L 6) (solve : ∀ B, Exact univ B 5 → Paint join univ B) :
    Paint g S L := by
  obtain ⟨f,hf⟩ := pack hg hs hn
  obtain ⟨D,hD,hd⟩ := sublists S hL
  have aux (p : K) : ∃ T : Finset ℕ, T.card = 5 ∧ ∀ e, f e = p → T = D e.val := by
    by_cases h : ∃ e, f e = p
    · obtain ⟨e,rfl⟩ := h
      exact ⟨_,hD _ e.property,fun e' he => by rw [f.injective he]⟩
    · exact ⟨range 5,card_range _,fun e he => (h ⟨e,he⟩).elim⟩
  choose B hB hb using aux
  obtain ⟨C,hC,hc⟩ := solve B (fun p _ => hB p)
  let c (e : E) := if h : e ∈ S then C (f ⟨e,h⟩) else 0
  refine ⟨c,?_,?_⟩
  · intro a ha b hb' hab
    simp only [c,dif_pos ha,dif_pos hb']
    exact hC _ (mem_univ _) _ (mem_univ _) (hf ⟨a,ha⟩ ⟨b,hb'⟩ hab)
  · intro e he
    simp only [c,dif_pos he]
    have h := hc (f ⟨e,he⟩) (mem_univ _)
    rw [hb _ _ rfl] at h
    exact hd _ he h
end SixPeel
end

open Finset Equiv LecCross RotateMatch FaceParity
open scoped Classical
noncomputable section
namespace SixPeel
variable {V E : Type} {g : E → Sym2 V} {S : Finset E} {L : E → Finset ℕ} {t : Fin 3}

lemma even_vertices {M} (hg : Loop g) (h : PM g S M) : Even (Act g S).card := by
  have he : Act g S = M.biUnion fun e => (g e).toFinset := by
    ext v
    refine ⟨fun hv => ?_,fun hv => ?_⟩
    · obtain ⟨e,he,hh⟩ := h.2.2 _ hv
      exact mem_biUnion.mpr ⟨_,he,Sym2.mem_toFinset.mpr hh⟩
    · obtain ⟨e,he,hh⟩ := mem_biUnion.mp hv
      exact active (h.1 he) (Sym2.mem_toFinset.mp hh)
  have hdis : (↑M : Set E).PairwiseDisjoint fun e => (g e).toFinset := by
    intro e he f hf hef
    apply disjoint_left.mpr
    exact fun v hv hv' => hef (pm_one h he hf (Sym2.mem_toFinset.mp hv) (Sym2.mem_toFinset.mp hv'))
  rw [he,card_biUnion hdis]
  simp only [fun e => Sym2.card_toFinset_of_not_isDiag (g e) (hg e),sum_const,smul_eq_mul]
  exact Nat.even_mul.mpr (.inr (by decide))
lemma line_up (U : Finset V) : ∃ o : Fin U.card ↪ V, univ.map o = U := by
  let o := U.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  refine ⟨o,?_⟩
  ext v
  rw [mem_map]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact (U.equivFin.symm i).property
  · intro hv
    exact ⟨U.equivFin ⟨v,hv⟩,mem_univ _,congrArg Subtype.val (U.equivFin.symm_apply_apply _)⟩

abbrev Plain5 (g : E → Sym2 V) (S : Finset E) :=
  ∃ c : E → ℕ, (∀ e ∈ S, ∀ f ∈ S, Adj g e f → c e ≠ c f) ∧ (S.image c).card ≤ 5
lemma even_plain [Fintype E] (hg : Loop g) (hs : S.Nonempty) (hr : Reg g S 5)
    (hp : Plain5 g S) : Even (Act g S).card := by
  obtain ⟨c,hc,hk⟩ := hp
  obtain ⟨F,hF⟩ := factors_exist (C := c) hs hr hc hk
  obtain ⟨_,hcF,_,hmF,_⟩ := mem_filter.mp hF
  obtain ⟨M,hM⟩ := card_pos.mp (show 0 < F.card by omega)
  exact even_vertices hg (hmF M hM)

lemma paint_alt [Fintype E] (hg : Loop g) (hs : S.Nonempty) (hr : Reg g S 5)
    (hp : Plain5 g S) (ha : ∃ dir, AltOriginal g S dir) (hl : Exact S L 6) :
    Paint g S L := by
  obtain ⟨o,ho⟩ := line_up (Act g S)
  obtain ⟨dir,hd⟩ := ha
  obtain ⟨c,hc,hk⟩ := hp
  have hw := (criterion (dir := dir) hg hr ho).mpr (equiv_alt.mp hd)
  have hn : PF g o S 5 ≠ 0 := by
    intro hz
    have hn' := card_ne_zero.mpr (factors_exist (C := c) hs hr hc hk)
    rw [← abs_total 5 hw,hz] at hn'
    exact hn' rfl
  obtain ⟨D,hD,hd⟩ := sublists S hl
  exact grow (paint_lists hg ho hr hn D hD) hd
end SixPeel
end

open Finset Equiv LecCross RotateMatch FaceParity
open scoped Classical
noncomputable section
namespace SixPeel
variable {V E : Type} {g : E → Sym2 V} {S : Finset E} {L : E → Finset ℕ} {t : Fin 3}

lemma paint_plane [Fintype E] (hg : Loop g) (hs : Connected g S)
    (hr : Reg g S 5) (hp : Plain5 g S)
    (ρ : V → Fin 5 → E) (ht : Rotation g S ρ)
    (F : Type) [Fintype F] (cr : V → Fin 5 → F) (hc : Glued g S ρ cr)
    (hf : ∀ f : F, ∃ v ∈ Act g S, ∃ i, cr v i = f)
    (he : (Act g S).card + Fintype.card F = S.card + 2)
    (hl : Exact S L 6) : Paint g S L := by
  obtain ⟨A,hu⟩ := build_atlas hg hs hr ht hc hf
  obtain ⟨dir,ha⟩ := alt_atlas (A := A) hg hs hu (even_plain hg hs.1 hr hp) he
  exact paint_alt hg hs.1 hr hp ⟨dir,equiv_alt.mpr ha⟩ hl
end SixPeel
end

open Finset LecCross RotateMatch FaceParity SixPeel
theorem Conjectures.ListEdgeColouring.Deg5Order6PfaffianAndNonbipartiteReduciblePeel : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let DegBound : SetE → ℕ → Prop := fun S k => ∀ v : V, (Star S v).card ≤ k
    let Par : SetE → E → SetE := fun S e => S.filter (fun f => ends f = ends e)
    let Simple : SetE → Prop := fun S => ∀ e ∈ S, (Par S e).card = 1
    let Full : SetE → ℕ → E → Prop := fun S k e => (Par S e).card = 1 ∧ ∀ v ∈ ends e, (Star S v).card = k
    let Reg : SetE → ℕ → Prop := fun S k => ∀ e ∈ S, Full S k e
    let ActV : SetE → Finset V := fun S => S.biUnion (fun e => (ends e).toFinset)
    let Cut : SetE → Finset V → SetE := fun S W => S.filter (fun e => (∃ u ∈ W, u ∈ ends e) ∧ ∃ v, v ∉ W ∧ v ∈ ends e)
    let Conn : SetE → Prop := fun S => S.Nonempty ∧ ∀ W ⊆ ActV S, W.Nonempty → W ≠ ActV S → (Cut S W).Nonempty
    let IsPM : SetE → SetE → Prop := fun S M =>
      M ⊆ S ∧ (∀ e ∈ M, ∀ f ∈ M, ¬ Adj e f) ∧ ∀ v ∈ ActV S, ∃ e ∈ M, v ∈ ends e
    let OneFacts : SetE → ℕ → Finset (Finset SetE) := fun S k =>
      Finset.univ.filter (fun F : Finset SetE =>
        F.card = k ∧ F.biUnion id = S ∧ (∀ M ∈ F, IsPM S M) ∧
        ∀ M ∈ F, ∀ N ∈ F, M ≠ N → Disjoint M N)
    let CrossPair {n : ℕ} (ord : Fin n ↪ V) (P : Finset E) : Prop :=
      ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧
        ∃ e ∈ P, ∃ f ∈ P, ends e = s(ord a, ord c) ∧ ends f = s(ord b, ord d)
    let MatchSgn {n : ℕ} (ord : Fin n ↪ V) (M : SetE) : ℤ :=
      (-1 : ℤ) ^ ((M.powersetCard 2).filter (CrossPair ord)).card
    let PfaffSum {n : ℕ} (ord : Fin n ↪ V) (S : SetE) (k : ℕ) : ℤ :=
      ∑ F ∈ OneFacts S k, ∏ M ∈ F, MatchSgn ord M
    let IsOrient : SetE → (E → V × V) → Prop := fun S dir =>
      ∀ e ∈ S, ends e = s((dir e).1, (dir e).2)
    let AltOdd : SetE → (E → V × V) → Prop := fun S dir =>
      IsOrient S dir ∧
      ∀ (m : ℕ) (hm : 2 ≤ m) (cyc : Fin (2 * m) ↪ V) (ec : Fin (2 * m) → E),
        (∀ i : Fin (2 * m), ec i ∈ S ∧
          ends (ec i) = s(cyc i, cyc ⟨(i.val + 1) % (2 * m),
            Nat.mod_lt _ (Nat.mul_pos Nat.zero_lt_two (Nat.lt_of_lt_of_le Nat.zero_lt_two hm))⟩)) →
        (∃ M : SetE, IsPM S M ∧
          ∀ r : Fin m, ec ⟨2 * r.val, Nat.mul_lt_mul_of_pos_left r.isLt Nat.zero_lt_two⟩ ∈ M) →
        Odd (Finset.univ.filter (fun i : Fin (2 * m) =>
          dir (ec i) = (cyc i, cyc ⟨(i.val + 1) % (2 * m),
            Nat.mod_lt _ (Nat.mul_pos Nat.zero_lt_two (Nat.lt_of_lt_of_le Nat.zero_lt_two hm))⟩))).card
    let RotK : SetE → (k : ℕ) → (V → Fin k → E) → Prop := fun S k ρ =>
      ∀ v ∈ ActV S, Finset.univ.image (ρ v) = Star S v
    let OMapK : SetE → (k : ℕ) → [NeZero k] → (V → Fin k → E) → (F : Type) → (V → Fin k → F) → Prop :=
      fun S k _ ρ F cr =>
        ∀ e ∈ S, ∀ u v, u ≠ v → ends e = s(u, v) → ∀ i j : Fin k, ρ u i = e → ρ v j = e →
          cr u i = cr v (j - 1) ∧ cr u (i - 1) = cr v j
    let PlMapK : SetE → (k : ℕ) → [NeZero k] → (V → Fin k → E) → Prop := fun S k _ ρ =>
      ∃ (F : Type) (_ : Fintype F) (cr : V → Fin k → F), OMapK S k ρ F cr ∧
        (∀ f : F, ∃ v ∈ ActV S, ∃ i : Fin k, cr v i = f) ∧
        (ActV S).card + Fintype.card F = S.card + 2
    let HasEdge : SetE → V → V → Prop := fun S u v => ∃ e ∈ S, ends e = s(u, v)
    let K4Red : SetE → Prop := fun S =>
      ∃ a b c d : V,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        HasEdge S a b ∧ HasEdge S a c ∧ HasEdge S a d ∧
        HasEdge S b c ∧ HasEdge S b d ∧ HasEdge S c d ∧
        (Star S a).card ≤ 4 ∧ (Star S b).card ≤ 4 ∧
        (Star S c).card ≤ 5 ∧ (Star S d).card ≤ 5
    let DiamondRed : SetE → Prop := fun S =>
      ∃ a b c d : V,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        HasEdge S a b ∧ HasEdge S a c ∧ HasEdge S a d ∧
        HasEdge S b c ∧ HasEdge S b d ∧
        (((Star S a).card ≤ 4 ∧ (Star S b).card ≤ 5 ∧
          (Star S c).card ≤ 4 ∧ (Star S d).card ≤ 4) ∨
         ((Star S a).card ≤ 4 ∧ (Star S b).card ≤ 4 ∧
          (Star S c).card ≤ 4 ∧ (Star S d).card ≤ 5))
    (Loop → ∀ (S : SetE) (L : Lists),
      Simple S → DegBound S 5 → Exact S 6 L →
      ((ActV S).card ≤ 6 → Sol S L) ∧
      ((∀ (n : ℕ) (ord : Fin n ↪ V),
          Reg S 5 → Even n → Finset.univ.map ord = ActV S → PfaffSum ord S 5 ≠ 0 → Sol S L) ∧
       (S.Nonempty → Reg S 5 → Plain S 5 → (∃ dir : E → V × V, AltOdd S dir) → Sol S L) ∧
       (Conn S → Reg S 5 → Plain S 5 → (∃ ρ : V → Fin 5 → E, RotK S 5 ρ ∧ PlMapK S 5 ρ) → Sol S L)) ∧
      ((∀ T ⊆ S, T.card < S.card → Sol T L) → (K4Red S ∨ DiamondRed S) → Sol S L))) := by
  classical
  intro V E inst g
  dsimp only
  intro hg S L hs _ hL
  refine ⟨?_,⟨?_,?_,?_⟩,?_⟩
  · intro hn
    apply transfer hg hs hn hL
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    have hk := (Conjectures.ListEdgeColouring.GlynnPfaffianPrimeMinusOneComplete
      7 (by decide)).2 _ _ SixPeel.join join_loop univ (Function.Embedding.refl (Fin 6)) k_reg k_act
    exact hk.2.1
  · intro n o hr _ ho hn
    obtain ⟨D,hD,hd⟩ := sublists S (L := L) hL
    exact grow (paint_lists (g := g) (o := o) hg ho hr hn D hD) hd
  · intro hne hr hp ha
    exact paint_alt (g := g) hg hne hr hp ha hL
  · rintro hc hr hp ⟨ρ,ht,F,hF,cr,hm,hf,he⟩
    exact paint_plane (g := g) hg hc hr hp ρ ht F cr hm hf he hL
  · intro ih h
    rcases h with ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,h₁,h₂,h₃,h₄,h₅,h₆,ha,hb,hc,hd⟩ |
      ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,h₁,h₂,h₃,h₄,h₅,hq⟩
    · exact peel (g := g) hL ih 0 ab ac ad bc bd cd h₁ h₂ h₃ h₄ h₅ (fun _ => h₆) ha hb hc hd
    · rcases hq with ⟨ha,hb,hc,hd⟩|⟨ha,hb,hc,hd⟩
      · exact peel (g := g) hL ih 1 ab ac ad bc bd cd h₁ h₂ h₃ h₄ h₅ (by simp) ha hb hc hd
      · exact peel (g := g) hL ih 2 ab ac ad bc bd cd h₁ h₂ h₃ h₄ h₅ (by simp) ha hb hc hd
