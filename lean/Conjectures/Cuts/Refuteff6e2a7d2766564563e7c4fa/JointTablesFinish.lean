import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointTablesRaw

/-! The only local inputs to Completion are the geometric placement
and prime counts on its neighboring rows. The catalog sees just the
early assignment. It simultaneously covers every possible later grid. -/

namespace GN06.ColumnGraph.Concrete.Joint
open GN06.Segments GN06.GridStep GN06.Intersections GN06.ColumnCRT GN06.JointGeometry
open GN06.Translate GN06.Translate.Bounds GN06.Translate.Bounded GN06.Translate.Supply
open Finset

noncomputable section
open scoped Classical

variable {S : Segment} {s j j₀ : ℕ}

def Placement (S : Segment) (s j : ℕ) : Prop :=
  ∀ (ρ : ℤ) (C : ℕ → ℤ) (c : coords s), Located S s j ρ C c →
    ∀ (D : (endBox S s j ρ C c).ChainFor S) (T : (endBox S s j ρ C c).Cell D)
      (base : Anchor s), base ∈ T.points → ∀ w I X Y,
      Translate.Grid.Picked T base j (separation j) ∅ w I X Y →
      ∃ z p W, Frame ((endBox S s j ρ C c).grid D base) j ρ C I X Y z p W

def Counts (S : Segment) (s j : ℕ) : Prop :=
  ∀ (ρ : ℤ) (C : ℕ → ℤ), Classes S (2^s) j ρ C → ∀ v : ℕ → ℕ,
    (low S s j (ports S ρ C)).Good (early (tested (2^s) j (baseModulus S (2^s) j)) j) v →
    (∀ q ∈ early (tested (2^s) j (baseModulus S (2^s) j)) j, v q < q) →
    ∀ (G : GridStep.Grid S s) I X Y z p W, Frame G j ρ C I X Y z p W →
      LocalCounts G j ρ C v I X Y p

/-- Erase all later coordinates before choosing the family of windows. -/
def restrictTo (P : Finset ℕ) (a : ℕ → ℕ) (q : ℕ) := if q ∈ P then a q else 0

theorem restrict_good {P : Finset ℕ} {a : ℕ → ℕ} {L : Sheets} (h : L.Good P a) :
    L.Good P (restrictTo P a) :=
  L.depends P _ _ (fun _ hq => (ite_eq_left hq).symm) h

theorem restrict_freeze (P : Finset ℕ) (a : ℕ → ℕ) (F : ℕ → Finset ℕ) :
    freeze P F a = freeze P F (restrictTo P a) := by
  funext q
  by_cases hq : q ∈ P <;> simp [freeze,restrictTo,hq]

theorem completion (st : Stage S s j) (hd : Distribution S s j)
    (hgeom : Placement S s j) (hcounts : Counts S s j) : Completion S s j 0 := by
  intro ρ C c hl D T
  obtain ⟨base,hb⟩ := T.nonempty
  have hg := (st.end_ready hd hl).good (T := T) hb
  refine ⟨base,hb,?_⟩
  intro θ hmem hθ
  let v := restrictTo (early (tested (2^s) j (baseModulus S (2^s) j)) j) (extend θ prior)
  have hv : (low S s j (ports S ρ C)).Good (early (tested (2^s) j (baseModulus S (2^s) j)) j) v := restrict_good hθ
  have hbound : ∀ q ∈ early (tested (2^s) j (baseModulus S (2^s) j)) j, v q < q := by
    intro q hq
    have ht := (mem_filter.mp hq).1
    have hm := mem_pi.mp hmem q ht
    unfold v restrictTo
    rw [ite_eq_left hq,extend_mem prior ht]
    exact mem_range.mp (mem_sdiff.mp hm).1
  refine ⟨catalog S s j ρ C v,catalog_card st ρ C v,fun _ ht => catalog_wide ht,?_⟩
  intro ψ hψ hgood I X Y hp
  rw [restrict_freeze] at hψ
  have hw : Retained S s j ρ C v (extend ψ prior) := retained hψ hgood
  obtain ⟨z,p,W,hf⟩ := hgeom ρ C c hl D T base hb _ I X Y hp
  have hc := hcounts ρ C hl.classes v hv hbound _ I X Y z p W hf
  exact hc.raw st hf (Ordinary.free_gridRow hg hp.subset hp.chosen)
    (Ordinary.free_ends hg hp.subset) hw

theorem joint_windows
    (hgeom : ∀ j ≥ j₀, ∀ S : Segment, Stage S s j → Distribution S s j → Placement S s j)
    (hcounts : ∀ j ≥ j₀, ∀ S : Segment, Stage S s j → Distribution S s j → Counts S s j) :
    JointWindows s j₀ 0 :=
  fun j hj S st hd => completion st hd (hgeom j hj S st hd) (hcounts j hj S st hd)

end
end GN06.ColumnGraph.Concrete.Joint
