import Mathlib
import Conjectures.ListEdgeColouring.PfaffianDenseRegularParentBridge.Assemble
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies

theorem Conjectures.ListEdgeColouring.PfaffianDenseRegularParentBridge : (by
  classical
  let SetE (E : Type) : Type := Finset E
  let Lists (E : Type) : Type := E → Finset ℕ
  let Color (E : Type) : Type := E → ℕ
  let Loop (V E : Type) (ends : E → Sym2 V) : Prop := ∀ e, ¬ (ends e).IsDiag
  let Adj (V E : Type) (ends : E → Sym2 V) (e f : E) : Prop :=
    e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
  let Proper (V E : Type) (ends : E → Sym2 V) (S : SetE E) (c : Color E) : Prop :=
    ∀ e ∈ S, ∀ f ∈ S, Adj V E ends e f → c e ≠ c f
  let Fits (V E : Type) (ends : E → Sym2 V) (S : SetE E) (L : Lists E) (c : Color E) : Prop :=
    Proper V E ends S c ∧ ∀ e ∈ S, c e ∈ L e
  let Sol (V E : Type) (ends : E → Sym2 V) (S : SetE E) (L : Lists E) : Prop :=
    ∃ c, Fits V E ends S L c
  let Plain (V E : Type) (ends : E → Sym2 V) (S : SetE E) (k : ℕ) : Prop :=
    ∃ c, Proper V E ends S c ∧ (S.image c).card ≤ k
  let Exact (E : Type) (S : SetE E) (k : ℕ) (L : Lists E) : Prop :=
    ∀ e ∈ S, (L e).card = k
  let Star (V E : Type) (ends : E → Sym2 V) (S : SetE E) (v : V) : SetE E :=
    S.filter (fun e => v ∈ ends e)
  let Par (V E : Type) (ends : E → Sym2 V) (S : SetE E) (e : E) : SetE E :=
    S.filter (fun f => ends f = ends e)
  let Full (V E : Type) (ends : E → Sym2 V) (S : SetE E) (k : ℕ) (e : E) : Prop :=
    (Par V E ends S e).card = 1 ∧ ∀ v ∈ ends e, (Star V E ends S v).card = k
  let Reg (V E : Type) (ends : E → Sym2 V) (S : SetE E) (k : ℕ) : Prop :=
    ∀ e ∈ S, Full V E ends S k e
  let ActV (V E : Type) (ends : E → Sym2 V) (S : SetE E) : Finset V :=
    S.biUnion (fun e => (ends e).toFinset)
  let Cut (V E : Type) (ends : E → Sym2 V) (S : SetE E) (W : Finset V) : SetE E :=
    S.filter (fun e => (∃ u ∈ W, u ∈ ends e) ∧ ∃ v, v ∉ W ∧ v ∈ ends e)
  let Conn (V E : Type) (ends : E → Sym2 V) (S : SetE E) : Prop :=
    S.Nonempty ∧ ∀ W ⊆ ActV V E ends S, W.Nonempty → W ≠ ActV V E ends S → (Cut V E ends S W).Nonempty
  let Bip (V E : Type) (ends : E → Sym2 V) (S : SetE E) : Prop :=
    ∃ p : V → Bool, ∀ e ∈ S, ∀ u ∈ ends e, ∀ v ∈ ends e, u ≠ v → p u ≠ p v
  let IsPM (V E : Type) (ends : E → Sym2 V) (S M : SetE E) : Prop :=
    M ⊆ S ∧ (∀ e ∈ M, ∀ f ∈ M, ¬ Adj V E ends e f) ∧ ∀ v ∈ ActV V E ends S, ∃ e ∈ M, v ∈ ends e
  let OneFacts (V E : Type) [Fintype E] (ends : E → Sym2 V) (S : SetE E) (k : ℕ) :
      Finset (Finset (SetE E)) :=
    Finset.univ.filter (fun F : Finset (SetE E) =>
      F.card = k ∧ F.biUnion id = S ∧ (∀ M ∈ F, IsPM V E ends S M) ∧
      ∀ M ∈ F, ∀ N ∈ F, M ≠ N → Disjoint M N)
  let CrossPair (V E : Type) (ends : E → Sym2 V) {n : ℕ} (ord : Fin n ↪ V) (P : Finset E) : Prop :=
    ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧
      ∃ e ∈ P, ∃ f ∈ P, ends e = s(ord a, ord c) ∧ ends f = s(ord b, ord d)
  let MatchSgn (V E : Type) (ends : E → Sym2 V) {n : ℕ} (ord : Fin n ↪ V) (M : SetE E) : ℤ :=
    (-1 : ℤ) ^ ((M.powersetCard 2).filter (CrossPair V E ends ord)).card
  let PfaffSum (V E : Type) [Fintype E] (ends : E → Sym2 V) {n : ℕ}
      (ord : Fin n ↪ V) (S : SetE E) (k : ℕ) : ℤ :=
    ∑ F ∈ OneFacts V E ends S k, ∏ M ∈ F, MatchSgn V E ends ord M
  let CompCore : Prop :=
    ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
      Loop V E ends → ∀ (S : SetE E) (n : ℕ) (L : Lists E),
        50 ≤ n → Even n →
        ¬ Nat.Prime (n - 1) → ¬ Nat.Prime (n + 1) → ¬ (Odd (n / 2) ∧ Nat.Prime (n / 2)) →
        Reg V E ends S (n - 1) → (ActV V E ends S).card = n →
        Exact E S (n - 1) L → Sol V E ends S L
  let ZeroCore : Prop :=
    ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
      Loop V E ends → ∀ (S : SetE E) (k n : ℕ) (ord : Fin n ↪ V) (L : Lists E),
        8 ≤ n → Even n → 4 ≤ k → k ≤ n - 2 →
        Finset.univ.map ord = ActV V E ends S →
        Conn V E ends S → Reg V E ends S k → Plain V E ends S k → ¬ Bip V E ends S →
        PfaffSum V E ends ord S k = 0 → Exact E S k L → Sol V E ends S L
  exact
    (CompCore →
      ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
        Loop V E ends → ∀ (S : SetE E) (n : ℕ) (L : Lists E),
          2 ≤ n → Reg V E ends S (n - 1) → (ActV V E ends S).card = n →
          Exact E S (if Even n then n - 1 else n) L → Sol V E ends S L) ∧
    (CompCore → ZeroCore →
      ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
        Loop V E ends → ∀ (S : SetE E) (k : ℕ) (L : Lists E),
          4 ≤ k → Reg V E ends S k → Plain V E ends S k →
          Exact E S k L → Sol V E ends S L)) := by
  classical
  refine LECDense.assemble ?_ ?_
  · intro p ho hp
    let _ : Fact (Nat.Prime p) := ⟨hp⟩
    intro V E _ g hg S L hr hn hL
    obtain ⟨o,hord⟩ := LECDense.order_exists hn
    exact ((Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies p ho).2.1
      V E g hg S o hr hord).2.1 L hL
  · intro p ho hp
    let _ : Fact (Nat.Prime p) := ⟨hp⟩
    intro V E _ g hg S L hr hn hL
    obtain ⟨o,hord⟩ := LECDense.order_exists hn
    exact ((Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies p ho).2.2.1
      V E g hg S o hr hord).2.1 L hL
