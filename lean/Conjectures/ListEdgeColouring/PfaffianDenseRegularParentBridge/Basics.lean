import Conjectures.ListEdgeColouring.PfaffianCrossingBridgeAndTwinObstruction

namespace LECDense
open Finset LecCross
noncomputable section
open Classical

variable {V E : Type} {g : E → Sym2 V} {S T : Finset E} {L : E → Finset ℕ} {k n : ℕ}

def Proper (g : E → Sym2 V) (S : Finset E) (c : E → ℕ) :=
  ∀ e ∈ S, ∀ f ∈ S, Adj g e f → c e ≠ c f
def Sol (g : E → Sym2 V) (S : Finset E) (L : E → Finset ℕ) :=
  ∃ c, Proper g S c ∧ ∀ e ∈ S, c e ∈ L e
def Exact (S : Finset E) (k : ℕ) (L : E → Finset ℕ) := ∀ e ∈ S, (L e).card = k
def Plain (g : E → Sym2 V) (S : Finset E) (k : ℕ) :=
  ∃ c, Proper g S c ∧ (S.image c).card ≤ k
def Cut (g : E → Sym2 V) (S : Finset E) (W : Finset V) :=
  S.filter (fun e => (∃ u ∈ W, u ∈ g e) ∧ ∃ v, v ∉ W ∧ v ∈ g e)
def Conn (g : E → Sym2 V) (S : Finset E) := S.Nonempty ∧
  ∀ W ⊆ Act g S, W.Nonempty → W ≠ Act g S → (Cut g S W).Nonempty
def Bip (g : E → Sym2 V) (S : Finset E) :=
  ∃ b : V → Bool, ∀ e ∈ S, ∀ u ∈ g e, ∀ v ∈ g e, u ≠ v → b u ≠ b v

def AtOrder (n : ℕ) := ∀ (V E : Type) [Fintype E] (g : E → Sym2 V),
  Loop g → ∀ (S : Finset E) (L : E → Finset ℕ),
    Reg g S (n-1) → (Act g S).card = n → Exact S (n-1) L → Sol g S L

def Composite := ∀ (V E : Type) [Fintype E] (g : E → Sym2 V),
  Loop g → ∀ (S : Finset E) (n : ℕ) (L : E → Finset ℕ),
    50 ≤ n → Even n → ¬ Nat.Prime (n-1) → ¬ Nat.Prime (n+1) →
    ¬ (Odd (n/2) ∧ Nat.Prime (n/2)) →
    Reg g S (n-1) → (Act g S).card = n → Exact S (n-1) L → Sol g S L

def ZeroCore := ∀ (V E : Type) [Fintype E] (g : E → Sym2 V),
  Loop g → ∀ (S : Finset E) (k n : ℕ) (o : Fin n ↪ V) (L : E → Finset ℕ),
    8 ≤ n → Even n → 4 ≤ k → k ≤ n-2 → univ.map o = Act g S →
    Conn g S → Reg g S k → Plain g S k → ¬ Bip g S →
    PF g o S k = 0 → Exact S k L → Sol g S L

def EvenOrders := ∀ n, 2 ≤ n → Even n → AtOrder n

theorem order_exists {A : Finset V} (h : A.card = n) : ∃ o : Fin n ↪ V, univ.map o = A := by
  let t := (Fintype.equivFinOfCardEq (show Fintype.card ↥A = n by simp [h])).symm
  refine ⟨t.toEmbedding.trans (Function.Embedding.subtype (· ∈ A)),?_⟩
  ext x
  rw [mem_map]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact (t i).property
  intro hx
  obtain ⟨i,hi⟩ := t.surjective ⟨x,hx⟩
  exact ⟨i,mem_univ _,congrArg Subtype.val hi⟩

@[simp] theorem atStar {e : E} {x : V} : e ∈ Star g S x ↔ e ∈ S ∧ x ∈ g e := mem_filter

theorem sub_act (hs : T ⊆ S) : Act g T ⊆ Act g S := by
  intro x hx
  obtain ⟨e,he,hx⟩ := vertex.mp hx
  exact vertex.mpr ⟨_,hs he,hx⟩

theorem parallel_one (hs : Set.InjOn g ↑S) {e : E} (he : e ∈ S) : (Par g S e).card = 1 := by
  have ht : Par g S e = {e} := by
    ext f
    rw [Par,mem_filter,mem_singleton]
    exact ⟨fun h => hs h.1 he h.2,by rintro rfl;exact ⟨he,rfl⟩⟩
  rw [ht,card_singleton]

end
end LECDense
