import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.HighFamily
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.RawSupply
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Ports

/-! An explicit set of at most eight pairs of progression classes
supplies every low-prime list. The remaining joining obligation is
deterministic and is allowed to use the same Fourier comparison. -/

namespace GN06.ColumnGraph.Concrete

open GN06.Segments GN06.GridStep GN06.Obstruction GN06.ColumnCRT
open GN06.Translate.Bounded GN06.Translate.Supply
noncomputable section

variable {S : Segment} {s j j₀ d : ℕ} {ρ : ℤ} {C : ℕ → ℤ} {c : coords s}

def endBox (S : Segment) (s j : ℕ) (ρ : ℤ) (C : ℕ → ℤ) (c : coords s) :=
  Candidate S s j c (exclusions S s j (ports S ρ C))

/-- For any successful early assignment, provide a family of sufficiently
large subsets of progression windows. Any late assignment retaining the
stated fractions must supply the unsimplified ordinary tables.
No measure or probability is an input to this condition. -/
def Completion (S : Segment) (s j d : ℕ) : Prop :=
  ∀ (ρ : ℤ) (C : ℕ → ℤ) (c : coords s), Located S s j ρ C c →
    ∀ (D : (endBox S s j ρ C c).ChainFor S) (T : (endBox S s j ρ C c).Cell D),
      ∃ base ∈ T.points, After S s j ((d+32)*cost j) (ports S ρ C)
        (RawTables T base j ρ C)

def JointWindows (s j₀ d : ℕ) : Prop :=
  ∀ j ≥ j₀, ∀ S : Segment, Stage S s j → Distribution S s j → Completion S s j d

theorem Stage.typed (st : Stage S s j) (hl : Located S s j ρ C c) :
    Reduced S s j (ports S ρ C) :=
  ⟨(ports_card ..).trans ((by decide : 8 ≤ 10).trans st.large.min),
    hl.classes.ports_unit st.fits ((by decide : 5 ≤ 239).trans st.small_primes)⟩

theorem Stage.end_ready (st : Stage S s j) (hd : Distribution S s j)
    (hl : Located S s j ρ C c) :
    (endBox S s j ρ C c).Ready S (advance j) :=
  (st.arithmetic hl (st.rare hd (st.typed hl)) hd).ready

theorem Stage.lists (st : Stage S s j) (hj : firstIndex (2^s) s ≤ j)
    (ht : Tuning (2^s) j ((d+32)*cost j) (2*influence densityLoss))
    (hd : Distribution S s j) (hc : Completion S s j d) : LocalLists S s j := by
  intro ρ C c hl
  have he := st.typed hl
  have hy := st.rare hd he
  refine ⟨_,hy,st.abundant hd hl hy ?_⟩
  intro D T
  obtain ⟨x,hx,hx'⟩ := hc ρ C c hl D T
  have hu : 32*advance j ≤ (d+32)*cost j :=
    Nat.mul_le_mul (by omega) (Nat.div_le_self _ _)
  exact ⟨x,hx,st.simultaneous hd he hj ht hu hx'⟩

set_option maxRecDepth 16384 in
theorem JointWindows.reduce (hp : PrimeComparison s j₀) (hw : JointWindows s j₀ d) :
    ∃ i, PrimeComparison s i ∧ JointCount s i := by
  obtain ⟨m,hm⟩ := Tuning.eventually (2^s) (d+32) (2*influence Stage.densityLoss)
  refine ⟨j₀ + m + firstIndex (2^s) s,?_,?_⟩
  · exact fun k hk => hp k (by omega)
  · intro k hk S st hd
    exact st.lists (by omega) (hm k (by omega) _ le_rfl) hd (hw k (by omega) S st hd)

theorem JointWindows.checked (hs : 32 ≤ s) (hp : PrimeComparison s j₀)
    (hw : JointWindows s j₀ d) : ∃ D : Data, D.check = true := by
  obtain ⟨_,hp',hq⟩ := hw.reduce hp
  exact Concrete.checked hs hp' hq

theorem JointWindows.witness (hs : 32 ≤ s) (hp : PrimeComparison s j₀)
    (hw : JointWindows s j₀ d) :
    ∃ n x : ℕ, 16384 ≤ n ∧ Even n ∧ Valid n x ∧ n ≤ 4*x ∧ 2*x < n ∧
      ∀ inc : Bool, ¬ Path n inc (Nat.log 2 n) x := by
  obtain ⟨D,hD⟩ := hw.checked hs hp
  exact witness_of_check hD

theorem JointWindows.refute (hs : 32 ≤ s) (hp : PrimeComparison s j₀)
    (hw : JointWindows s j₀ d) : ¬ Frozen := by
  obtain ⟨D,hD⟩ := hw.checked hs hp
  exact D.refute hD

end
end GN06.ColumnGraph.Concrete
