import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Concrete
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Ordinary

/-! Two inputs left at a fixed repetition parameter.
The first compares explicit arithmetic weights. The second is a
count of simultaneous local lists, without any selected joining
primes, collision constraints between lists, or supplied path. -/

namespace GN06.ColumnGraph.Concrete

open GN06.Segments GN06.ReuseRows GN06.GridStep GN06.Intersections GN06.Obstruction
open GN06.Translate GN06.Translate.Grid GN06.Translate.Bounds GN06.Translate.Supply
open Finset

noncomputable section
open scoped Classical

variable {S : Segment} {s j j₀ : ℕ} {ρ : ℤ} {C : ℕ → ℤ} {c : coords s} {Y : Bad}
  {B : AnchorBox s} {D : B.ChainFor S}

/-- All ordinary tables are required on the very same residue vector
used by grid screening. They may depend on the selected grid. -/
def Tables (T : B.Cell D) (base : Anchor s) (j : ℕ) (value : ℕ → ℕ) : Prop :=
  ∀ I X Z, Picked T base j (separation j) ∅ value I X Z →
    Ordinary.Data (B.grid D base) j value I X Z

def Abundant (B : AnchorBox s) (S : Segment) (j : ℕ) : Prop :=
  ∀ (D : B.ChainFor S) (T : B.Cell D), ∃ base ∈ T.points,
    Required (2^s) j B.M (charge s) ColumnCRT.prior ∅ (Tables T base j)

def Typical (B : AnchorBox s) (S : Segment) (j : ℕ) : Prop :=
  ∀ (D : B.ChainFor S) (T : B.Cell D), ∃ base ∈ T.points,
    (failures (2^s) j B.M ColumnCRT.prior (Tables T base j)).card * 2^(64*j+1) ≤
      (space (tested (2^s) j B.M)).card

theorem Typical.abundant (ht : Typical B S j) (hj : firstIndex (2^s) s ≤ j)
    (hm : ∀ p ≤ cut (2^s) j, p.Prime → p ∣ B.M) : Abundant B S j := by
  intro D T
  obtain ⟨x,hx,hf⟩ := ht D T
  exact ⟨x,hx,required_of_few_bad (Nat.pow_pos (by decide)) (charge_min s)
    (index_parts hj).2.1 hm ColumnCRT.prior ∅ (by simp) _ hf⟩

theorem Abundant.complete (ht : Abundant B S j) (hs : S.Fits (2^s) j)
    (hj : firstIndex (2^s) s ≤ j) (hB : B.Ready S (advance j))
    (hr : GridStep.Grid.ColumnResidues S s j B.M ColumnCRT.prior ρ B.c)
    (hf : B.fine = 2^(3*advance j))
    (hm : strideMax B.Q B.M B.R (bits s) ≤ 2^(advance j/16)) :
    B.Complete S j (advance j) := by
  apply (Room.of_stride hB hf hm).complete hs hj hB hr
  intro D T
  obtain ⟨x,hx,he⟩ := ht D T
  refine ⟨x,hx,separation j,∅,∅,Tables T x j,le_rfl,by simp,by simp,he,?_⟩
  intro value hp hlocal I X Z hc
  exact (hlocal I X Z hc).join hs hj hB hx hr hp hc

def Candidate (S : Segment) (s j : ℕ) (c : coords s) (Y : Bad) :=
  (spec S s j c Y).anchor S (advance j)

def LocalLists (S : Segment) (s j : ℕ) : Prop :=
  ∀ (ρ : ℤ) (C : ℕ → ℤ) (c : coords s), Located S s j ρ C c →
    ∃ Y : Bad, Rare S s j Y ∧ Abundant (Candidate S s j c Y) S j

theorem Stage.complete (h : Stage S s j) (hj : firstIndex (2^s) s ≤ j)
    (hd : Distribution S s j) (hl : Located S s j ρ C c) (hy : Rare S s j Y)
    (ht : Abundant (Candidate S s j c Y) S j) :
    (Candidate S s j c Y).Complete S j (advance j) := by
  have hz := (show 5 ≤ 239 by decide).trans h.small_primes
  have hr := hl.residues (H := spec S s j c Y) h.fits hz rfl
  exact ht.complete h.fits hj (h.arithmetic hl hy hd).ready hr rfl h.control.limit

def PrimeComparison (s j₀ : ℕ) : Prop :=
  ∀ j ≥ j₀, ∀ S : Segment, Stage S s j → Distribution S s j

def JointCount (s j₀ : ℕ) : Prop :=
  ∀ j ≥ j₀, ∀ S : Segment, Stage S s j → Distribution S s j → LocalLists S s j

theorem work (hs : 32 ≤ s) (hp : PrimeComparison s j₀) (hq : JointCount s j₀) :
    Work s (j₀ + Rates.cutoff s + firstIndex (2^s) s) := by
  intro j hj S hf
  have h : Stage S s j := ⟨hf,hs,by omega⟩
  obtain ⟨ρ,C,c,hl⟩ := locate hf ((show 5 ≤ 239 by decide).trans h.small_primes)
  have hd := hp j (by omega) S h
  obtain ⟨Y,hy,hY⟩ := hq j (by omega) S h hd ρ C c hl
  exact ⟨spec S s j c Y,_,_,_,_,_,_,h.arithmetic hl hy hd,h.complete (by omega) hd hl hy hY⟩

theorem checked (hs : 32 ≤ s) (hp : PrimeComparison s j₀) (hq : JointCount s j₀) :
    ∃ D : Data, D.check = true := (work hs hp hq).checked hs

theorem witness (hs : 32 ≤ s) (hp : PrimeComparison s j₀) (hq : JointCount s j₀) :
    ∃ n x : ℕ, 16384 ≤ n ∧ Even n ∧ Valid n x ∧ n ≤ 4*x ∧ 2*x < n ∧
      ∀ inc : Bool, ¬ Path n inc (Nat.log 2 n) x :=
  (work hs hp hq).witness hs

theorem refute (hs : 32 ≤ s) (hp : PrimeComparison s j₀) (hq : JointCount s j₀) :
    ¬ Frozen := (work hs hp hq).refute hs

end
end GN06.ColumnGraph.Concrete
