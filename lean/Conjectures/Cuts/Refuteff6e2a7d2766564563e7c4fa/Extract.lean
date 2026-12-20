import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.GridStep
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.WindowSupply

/-! Use the finite density and side-length bounds to extract a chain
and a fine box, before selecting the surviving grid translations.
The arithmetic-progression premise matches the upstream θ estimate. -/

namespace GN06.GridStep

open Finset GN06.Segments GN06.Reuse GN06.ReuseRows GN06.ReuseBridge GN06.Intersections

noncomputable section
open scoped Classical

variable {S : Segment} {k j s : ℕ}

/-- The anchor count is for a single column, on a lattice of stride M. -/
structure AnchorBox (s : ℕ) where
  W : Finset (Fin (dimension s) → ℤ)
  c : Fin (dimension s) → ℤ
  side : Fin (dimension s) → ℕ
  Q : ℕ
  M : ℕ
  R : ℕ
  fine : ℕ

namespace AnchorBox

def volume (B : AnchorBox s) := ∏ i, B.side i

abbrev ChainFor (B : AnchorBox s) (S : Segment) :=
  (diagram S s).GridChain B.W B.volume B.Q B.M B.R

structure Ready (B : AnchorBox s) (S : Segment) (k : ℕ) : Prop where
  spos : 0 < s
  q : 2 ≤ B.Q
  m : 0 < B.M
  growth : 200*(2^s)*bits s * (2*(2^s+3)) ≤ B.Q
  enough : 300*(2^s)*(2^s+3) * strideMax B.Q B.M B.R (bits s) ≤ copies k
  primes : (diagram S s).Admits B.W (fun _ p => High (2^s) k p.toNat)
    (fun _ _ _ => True)
  subset : B.W ⊆ box B.M B.c B.side
  density : B.volume ≤ B.R * B.W.card
  wide : ∀ i, 4 * dimension s * margin B.Q B.R (bits s) 1 ≤ B.side i
  thin : 0 < B.fine ∧ ∀ i, B.fine ≤ B.side i

def grid (B : AnchorBox s) (C : B.ChainFor S) (x : Fin (dimension s) → ℤ) :
    Grid S s := ⟨B.W,B.volume,B.Q,B.M,B.R,C,x⟩

structure Cell (B : AnchorBox s) (C : B.ChainFor S) where
  base : Fin (dimension s) → ℤ
  points : Finset (Fin (dimension s) → ℤ)
  nonempty : points.Nonempty
  inside : points ⊆ box B.M base (fun _ => B.fine)
  subset : points ⊆ C.front (bits s)
  dense : 4 * B.fine^(dimension s) ≤
    2^(dimension s) * (4*B.R)^(2^bits s) * points.card

variable {B : AnchorBox s}

theorem Ready.volume_pos (h : B.Ready S k) : 0 < B.volume := by
  apply prod_pos
  exact fun i _ => lt_of_lt_of_le h.thin.1 (h.thin.2 i)

theorem small_dir (i : ℕ) (u : Fin (dimension s)) :
    ((diagram S s).dir i u.val).natAbs ≤ 1 := by
  unfold Diagram.dir Diagram.H bipartite
  dsimp only
  split_ifs <;> decide

theorem Ready.extract (h : B.Ready S k) :
    ∃ C : B.ChainFor S, Nonempty (B.Cell C) := by
  have hn : Nonempty (B.ChainFor S) := by
    apply exists_box_chain B.c B.side (D := 1) (by have := h.q; omega) h.m
      h.volume_pos h.subset h.density
    · exact fun i _ u => small_dir i u
    · simpa only [Fintype.card_fin] using h.wide
  obtain ⟨C⟩ := hn
  obtain ⟨y,Y,h1,h2,h3,h4⟩ := C.small_box B.c B.side B.fine h.volume_pos
    le_rfl h.subset h.thin.1 h.thin.2
  exact ⟨C,⟨⟨y,Y,h1,h2,h3,by simpa only [Fintype.card_fin] using h4⟩⟩⟩

theorem Ready.good (h : B.Ready S k) {C : B.ChainFor S} {T : B.Cell C}
    {x : Fin (dimension s) → ℤ} (hx : x ∈ T.points) : (B.grid C x).Good k :=
  ⟨h.spos,h.q,h.growth,h.enough,(C.subset le_rfl) (T.subset hx),h.primes⟩

/-- After the common fine box has been chosen, complete the array by
choosing translations and filling ordinary joints. -/
def Complete (B : AnchorBox s) (S : Segment) (j k : ℕ) : Prop :=
  ∀ (C : B.ChainFor S) (T : B.Cell C),
    ∃ x ∈ T.points, ∃ (P : Layout) (r : ℕ → Row) (c : ℕ → Row.Slot → ℕ)
      (I : Finset ℕ) (θ : ℕ → Fin (dimension s) → ℤ) (A : ℕ → ℤ),
      (∀ a ∈ I, θ a ∈ T.points) ∧ (B.grid C x).Filled j k P r c I θ A

end AnchorBox

/-- The analytic and finite selection requirements, before extraction. -/
def ColumnInput : Prop :=
  ∀ Z : ℕ, ∃ s j₀, Z ≤ 2^s ∧ ∀ j ≥ j₀, ∀ S : Segment, S.Fits (2^s) j →
    ∃ B : AnchorBox s, B.Ready S (advance j) ∧ B.Complete S j (advance j)

theorem ColumnInput.grids (h : ColumnInput) : LargeGrids := by
  intro Z
  obtain ⟨s,j₀,hz,hb⟩ := h Z
  refine ⟨s,j₀,hz,?_⟩
  intro j hj S hs
  obtain ⟨B,hg,hc⟩ := hb j hj S hs
  obtain ⟨C,⟨T⟩⟩ := hg.extract
  obtain ⟨x,hx,P,r,c,I,θ,A,_,hf⟩ := hc C T
  exact ⟨B.grid C x,P,r,c,I,θ,A,hg.good (T := T) hx,hf⟩

theorem supply_of_window (h : Gate.TreeBuild.Window) : PrimeSupply :=
  ⟨4, Gate.TreeBuild.of_window h⟩

theorem refute_of_column_window (hc : ColumnInput) (hw : Gate.TreeBuild.Window) : ¬ Frozen :=
  refute_of_grids_primes hc.grids (supply_of_window hw)

theorem witness_of_column_window (hc : ColumnInput) (hw : Gate.TreeBuild.Window) :
    ∃ n x : ℕ, 16384 ≤ n ∧ Even n ∧ Valid n x ∧ n ≤ 4*x ∧ 2*x < n ∧
      ∀ inc : Bool, ¬ Path n inc (Nat.log 2 n) x :=
  counterexample_of_rows_primes hc.grids.many (supply_of_window hw)

end
end GN06.GridStep
