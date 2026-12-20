import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Unified
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.TranslateGrid

/-! A single fixed repetition parameter and a single collection of
residues. We can take the exceptional event only on ordinary joints.
The grid itself is selected after those residues have been fixed. -/

namespace GN06.ColumnGraph
open GN06.Segments GN06.ReuseRows GN06.GridStep GN06.Obstruction
open GN06.Translate GN06.Translate.Grid GN06.Translate.Bounds GN06.Translate.Supply
open GN06.Intersections

noncomputable section
open scoped Classical

variable {S : Segment} {s j : ℕ} {H : BoxSpec s}
  {F G : ℤ → ℝ} {D B δ ε : ℝ}

def separation (j : ℕ) := 1000 * (scale j)^2

/-- Only the compatibility of ordinary joints is tested on each
possible residue vector. No good grid is required as an input. -/
def Frequent (A : AnchorBox s) (S : Segment) (j : ℕ) (prior : ℕ → ℕ) : Prop :=
  ∀ (C : A.ChainFor S) (T : A.Cell C), ∃ base ∈ T.points,
    (failures (2^s) j A.M prior (CanJoin T base j (separation j) ∅)).card * 2^(64*j+1) ≤
      (space (tested (2^s) j A.M)).card

structure Compatible (H : BoxSpec s) (S : Segment) (j : ℕ) : Prop where
  fine : H.fine = 2^(3*advance j)
  stride : strideMax H.Q H.M H.R (bits s) ≤ 2^(advance j/16)
  joints : ∃ (prior : ℕ → ℕ) (ρ : ℤ), Grid.ColumnResidues S s j H.M prior ρ H.c ∧
    Frequent (H.anchor S (advance j)) S j prior

theorem Compatible.complete (h : Compatible H S j) (hs : S.Fits (2^s) j)
    (hj : firstIndex (2^s) s ≤ j)
    (ha : Arithmetic H S j F G D B δ ε) :
    (H.anchor S (advance j)).Complete S j (advance j) := by
  obtain ⟨prior,ρ,hr,hjoints⟩ := h.joints
  have hroom := Room.of_stride ha.ready h.fine h.stride
  apply hroom.complete_of_few_bad hs hj ha.ready hr
  intro C T
  obtain ⟨base,hbase,hfreq⟩ := hjoints C T
  exact ⟨base,hbase,separation j,∅,∅,CanJoin T base j (separation j) ∅,le_rfl,
    by simp,by simp,by simp,hfreq,fun _ _ h => h⟩

def Inputs (s j₀ : ℕ) : Prop :=
  ∀ j ≥ j₀, ∀ S : Segment, S.Fits (2^s) j →
    ∃ (H : BoxSpec s) (F G : ℤ → ℝ) (D B δ ε : ℝ),
      Arithmetic H S j F G D B δ ε ∧ Compatible H S j

theorem Inputs.work (h : Inputs s j) : Work s (j + firstIndex (2^s) s) := by
  intro k hk S hs
  obtain ⟨H,F,G,D,B,δ,ε,ha,hc⟩ := h k (by omega) S hs
  exact ⟨H,F,G,D,B,δ,ε,ha,hc.complete hs (by omega) ha⟩

theorem Inputs.checked (h : Inputs s j) (hs : 32 ≤ s) : ∃ d : Data, d.check = true :=
  h.work.checked hs

theorem Inputs.witness (h : Inputs s j) (hs : 32 ≤ s) :
    ∃ n x : ℕ, 16384 ≤ n ∧ Even n ∧ Valid n x ∧ n ≤ 4*x ∧ 2*x < n ∧
      ∀ inc : Bool, ¬ Path n inc (Nat.log 2 n) x :=
  h.work.witness hs

theorem Inputs.refute (h : Inputs s j) (hs : 32 ≤ s) : ¬ Frozen :=
  h.work.refute hs

end
end GN06.ColumnGraph
