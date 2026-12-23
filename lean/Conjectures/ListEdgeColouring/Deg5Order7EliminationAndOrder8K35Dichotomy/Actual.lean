import Mathlib

open scoped Classical
noncomputable section
namespace D5
variable {V E : Type} (g : E → Sym2 V) (S : Finset E)

def act := S.biUnion (fun e => (g e).toFinset)
def star (x : V) := S.filter (fun e => x ∈ g e)
def has (x y : V) := ∃ e ∈ S, g e = s(x,y)
def simple := ∀ e ∈ S, (S.filter (fun f => g f = g e)).card = 1
def Loop := ∀ e, ¬(g e).IsDiag
def Adj (e f : E) := e≠f ∧ ∃ v, v∈g e ∧ v∈g f
def Sol (L : E → Finset ℕ) := ∃ c : E → ℕ, (∀e∈S, ∀f∈S, Adj g e f → c e≠c f) ∧ ∀e∈S,c e∈L e
def Exact (L : E → Finset ℕ) := ∀ e∈S,(L e).card=6

lemma act_mem {e : E} (he : e∈S) {v : V} (hv : v∈g e) : v∈act g S :=
  Finset.mem_biUnion.mpr ⟨e,he,Sym2.mem_toFinset.mpr hv⟩

lemma unique {e f : E} (hs : simple g S) (he:e∈S) (hf:f∈S) (eq:g e=g f) : e=f :=
  Finset.card_le_one_iff.mp (hs f hf).le (Finset.mem_filter.mpr ⟨he,eq⟩) (Finset.mem_filter.mpr ⟨hf,rfl⟩)

variable {n : ℕ} (o : Fin n ≃ ↥(act g S))

def graph (hl : Loop g) : SimpleGraph (Fin n) where
  Adj i j := has g S (o i).val (o j).val
  symm := ⟨by intro i j; rintro ⟨e,he,h⟩;exact ⟨e,he,h.trans Sym2.eq_swap⟩⟩
  loopless := ⟨by intro i; rintro ⟨e,he,eq⟩;exact hl e (eq ▸ Sym2.mk_isDiag_iff.mpr rfl)⟩

lemma degree (hl : Loop g) (hs : simple g S) (i : Fin n) :
    (graph g S o hl).degree i = (star g S (o i).val).card := by
  classical
  symm
  let opp (e) (h:e∈star g S (o i).val) : V := Sym2.Mem.other (Finset.mem_filter.mp h).2
  have oppmem (e) (h:e∈star g S (o i).val) : opp e h∈act g S :=
    act_mem g S (Finset.mem_filter.mp h).1 (Sym2.other_mem _)
  let nb (e) (h:e∈star g S (o i).val) := o.symm ⟨opp e h,oppmem e h⟩
  have rep (e) (h:e∈star g S (o i).val) : g e = s((o i).val,(o (nb e h)).val) := by
    simp only [nb,Equiv.apply_symm_apply]; exact (Sym2.other_spec _).symm
  apply Finset.card_bij nb
  · intro e he; exact ((graph g S o hl).mem_neighborFinset _ _).mpr ⟨e,(Finset.mem_filter.mp he).1,rep e he⟩
  · intro e he f hf eq
    apply unique g S hs (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1
    rw [rep e he,rep f hf,eq]
  · intro j hj
    obtain ⟨e,he,hp⟩ := ((graph g S o hl).mem_neighborFinset _ _).mp hj
    have mem : e∈star g S (o i).val := Finset.mem_filter.mpr ⟨he,hp ▸ Sym2.mem_mk_left _ _⟩
    refine ⟨e,mem,?_⟩
    have eq := Sym2.eq_iff.mp ((rep e mem).symm.trans hp)
    apply o.injective; apply Subtype.ext
    rcases eq with h|h
    · exact h.2
    · exact h.2.trans h.1

lemma degree_bounds (hl:Loop g) (hs:simple g S)
    (max : ∀x,(star g S x).card≤5)
    (large : ∀e∈S,∀ x y, g e=s(x,y) → 8≤(star g S x).card+(star g S y).card)
    (i : Fin n) : 3≤(graph g S o hl).degree i ∧ (graph g S o hl).degree i≤5 := by
  obtain ⟨e,he,hi⟩ := Finset.mem_biUnion.mp (o i).property
  have hx : (o i).val ∈ g e := Sym2.mem_toFinset.mp hi
  have a := large e he _ _ (Sym2.other_spec hx).symm
  rw [degree g S o hl hs i]
  exact ⟨by have := max (Sym2.Mem.other hx);omega, max _⟩

lemma complement_conditions (hl:Loop g) (hs:simple g S)
    (max : ∀x,(star g S x).card≤5)
    (large : ∀e∈S,∀ x y, g e=s(x,y) → 8≤(star g S x).card+(star g S y).card) :
    (∀ i,(n-1-5)≤(graph g S o hl)ᶜ.degree i) ∧
    (∀ i,(graph g S o hl)ᶜ.degree i ≤ n-1-3) ∧
    ∀i j, i≠j → ¬ (graph g S o hl)ᶜ.Adj i j →
      (graph g S o hl)ᶜ.degree i + (graph g S o hl)ᶜ.degree j ≤ 2*(n-1)-8 := by
  have d := degree_bounds g S o hl hs max large
  simp only [SimpleGraph.degree_compl,Fintype.card_fin]
  refine ⟨fun i => by have := d i; omega, fun i => by have := d i;omega,?_⟩
  intro i j ne no
  obtain ⟨e,he,eq⟩ : has g S (o i).val (o j).val :=
    Classical.byContradiction fun h => no ⟨ne,h⟩
  have h := large e he _ _ eq
  rw [←degree g S o hl hs i,←degree g S o hl hs j] at h
  have di := (graph g S o hl).degree_lt_card_verts i
  have dj := (graph g S o hl).degree_lt_card_verts j
  simp only [Fintype.card_fin] at di dj
  omega

end D5
