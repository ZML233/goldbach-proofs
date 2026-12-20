import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Sufficient
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.OrdinaryCRT

/-! For each possible screened grid, it suffices to count prime lists
before thinning. The event can be weakened on protected residue vectors
without losing any of the choices already counted. -/

namespace GN06.ColumnGraph.Concrete

open GN06.Segments GN06.GridStep GN06.Intersections
open GN06.Translate GN06.Translate.Grid GN06.Translate.Bounds GN06.Translate.Supply
open Finset

noncomputable section
open scoped Classical

variable {S : Segment} {s j : ℕ} {ρ : ℤ} {C : ℕ → ℤ} {c : coords s} {Y : Bad}
  {B : AnchorBox s} {D : B.ChainFor S}

/-- The grid may determine the endpoint windows and the bad adjacent
pairs. Every list uses the residue vector selected before this grid. -/
def RawTables (T : B.Cell D) (base : Anchor s) (j : ℕ) (ρ : ℤ) (C : ℕ → ℤ)
    (value : ℕ → ℕ) : Prop :=
  ∀ I X Z, Picked T base j (separation j) ∅ value I X Z →
    OrdinaryCRT.Raw (B.grid D base) j ρ C value I X Z

theorem required_of_imp {b M g : ℕ} {prior : ℕ → ℕ} {R : Finset ℤ}
    {P Q : (ℕ → ℕ) → Prop} (h : Required b j M g prior R P)
    (himp : ∀ value, Protected b j M prior value R → P value → Q value) :
    Required b j M g prior R Q := by
  refine h.trans (Nat.mul_le_mul_right _ (card_le_card ?_))
  intro θ hθ
  obtain ⟨ha,hf⟩ := mem_sdiff.mp hθ
  have ho : θ ∈ space (tested b j M) := allowed_subset _ _ ha
  have hres (p : ℕ) (hp : p ∈ tested b j M) : θ p hp ∉ banned R p :=
    (mem_sdiff.mp (mem_pi.mp ha p hp)).2
  have hp : Protected b j M prior (extend θ prior) R := by
    refine ⟨fun _ hx => extend_outside prior hx, ?_⟩
    intro p hq hpr hM
    have ht := mem_tested.mpr ⟨hpr,hq,hM⟩
    exact ⟨extend_bound prior ho ht, extend_reserves prior ho hres ht hpr⟩
  have he : P (extend θ prior) :=
    by_contra fun hn => hf (mem_filter.mpr ⟨ho,hn⟩)
  exact mem_sdiff.mpr ⟨ha,fun hn => (mem_filter.mp hn).2 (himp _ hp he)⟩

theorem Stage.abundant (h : Stage S s j) (hd : Distribution S s j)
    (hl : Located S s j ρ C c) (hy : Rare S s j Y)
    (hr : ∀ (D : (Candidate S s j c Y).ChainFor S) (T : (Candidate S s j c Y).Cell D),
      ∃ base ∈ T.points, Required (2^s) j (baseModulus S (2^s) j) (charge s)
        ColumnCRT.prior ∅ (RawTables T base j ρ C)) :
    Abundant (Candidate S s j c Y) S j := by
  have hz := (show 5 ≤ 239 by decide).trans h.small_primes
  have hB : (Candidate S s j c Y).Ready S (advance j) := (h.arithmetic hl hy hd).ready
  intro D T
  obtain ⟨base,hbase,he⟩ := hr D T
  refine ⟨base,hbase,required_of_imp he ?_⟩
  intro value hp hraw I X Z hc
  exact (hraw I X Z hc).data h.fits hz rfl hB hbase hl.classes hl.fixed hp hc

end
end GN06.ColumnGraph.Concrete
