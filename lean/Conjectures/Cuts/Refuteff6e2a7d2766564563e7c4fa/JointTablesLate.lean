import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointTablesCatalog

/-! One good late assignment simultaneously supplies all the windows.
This file recovers their integral sizes, the complete small-prime tests
and the actual short diameters. -/

namespace GN06.ColumnGraph.Concrete.Joint
open GN06.Segments GN06.GridStep GN06.ColumnCRT GN06.Ordinary GN06.OrdinaryCRT
open GN06.ReuseRows GN06.Obstruction GN06.Intersections
open GN06.Translate GN06.Translate.Bounds GN06.Translate.Bounded GN06.Translate.Supply
open Finset

noncomputable section
open scoped Classical

variable {S : Segment} {s j : ℕ} {ρ : ℤ} {C : ℕ → ℤ} {v : ℕ → ℕ}
  {L R : Row} {p r x y : Duo}

variable {A B : Option Row} {w : ℕ → ℕ}

private theorem line_bounds {a : ℤ} {u M N : ℕ} (hm : 0 < M) (h : InLine M N a u) :
    a ≤ (u:ℤ) ∧ (u:ℤ) < a + ↑(M*N) := by
  obtain ⟨r,hr,hu⟩ := h
  obtain ⟨hl,hg⟩ := mem_Icc.mp hr
  have hlo := mul_nonneg (Int.natCast_nonneg M) hl
  have hhi := mul_lt_mul_of_pos_left (show r < (N:ℤ) by omega) (Int.natCast_pos.mpr hm)
  rw [Int.natCast_mul]
  omega

theorem Lines.bounds (h : Lines S s j p x) (st : Stage S s j) (i : Bool) :
    coord p i ≤ coord x i ∧ coord x i < coord p i + (baseModulus S (2^s) j)*(SizeBudget.length S s j) := by
  have hb := line_bounds (SizeBudget.base_pos st.fits) (h i)
  exact_mod_cast hb

theorem Lines.ordered (h : Lines S s j p x) (st : Stage S s j)
    (ho : p.1 + (baseModulus S (2^s) j)*(SizeBudget.length S s j) < p.2) : x.1 < x.2 :=
  lt_of_lt_of_le (lt_trans (h.bounds st true).2 ho) (h.bounds st false).1

theorem Lines.key (h : Lines S s j p x) (st : Stage S s j)
    (ho : p.1 + (baseModulus S (2^s) j)*(SizeBudget.length S s j) < p.2) (hu : p.2 + (baseModulus S (2^s) j)*(SizeBudget.length S s j) ≤ cap j) :
    x ∈ duoKeys j := by
  have ht : x.2 ≤ cap j := ((h.bounds st false).2.le).trans hu
  exact mem_duoKeys.mpr ⟨(h.ordered st ho).le.trans ht,ht⟩

private theorem short_line (st : Stage S s j) : (baseModulus S (2^s) j)*(SizeBudget.length S s j) ≤ (scale (advance j))/2+1 := by
  have hl := st.sizes.lower
  rw [Nat.mul_assoc] at hl
  omega

theorem keep_count {α : Type} {T : Bounded.Pool α} {P : Finset ℕ}
    (h : T.target j ≤ ((T.kept P w).card:ℝ)) :
    T.items.card ≤ (T.kept P w).card * (2*2^(48*j)) := by
  unfold Bounded.Pool.target at h
  have hh := (div_le_iff₀ (by positivity : (0:ℝ) < 2*2^(48*j))).mp h
  exact_mod_cast hh

/-- A continuation agrees with the early choices and meets the
retention target at every catalog entry. -/
structure Retained (S : Segment) (s j : ℕ) (ρ : ℤ) (C : ℕ → ℤ) (v w : ℕ → ℕ) : Prop where
  agree : ∀ q ∈ early (tested (2^s) j (baseModulus S (2^s) j)) j, w q = v q
  bounded : ∀ q ∈ late (tested (2^s) j (baseModulus S (2^s) j)) j, w q < q
  good : (Window.pack (catalog S s j ρ C v) j).Good
    (late (tested (2^s) j (baseModulus S (2^s) j)) j) w

theorem retained {ψ : Choice (tested (2^s) j (baseModulus S (2^s) j))} (hψ : ψ ∈ cube (tested (2^s) j (baseModulus S (2^s) j)) (freeze (early (tested (2^s) j (baseModulus S (2^s) j)) j) (permits ∅) v))
    (hg : (Window.pack (catalog S s j ρ C v) j).Good (late (tested (2^s) j (baseModulus S (2^s) j)) j) (extend ψ prior)) :
    Retained S s j ρ C v (extend ψ prior) := by
  refine ⟨?_,?_,hg⟩
  · intro q hq
    have ht := (mem_filter.mp hq).1
    have hh := mem_pi.mp hψ q ht
    rw [freeze,ite_eq_left hq,mem_singleton] at hh
    rw [extend_mem prior ht]
    exact hh
  · intro q hq
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hq
    have hh := mem_pi.mp hψ q ht
    rw [freeze,ite_eq_right hn] at hh
    rw [extend_mem prior ht]
    exact mem_range.mp (mem_sdiff.mp hh).1

def survivors (S : Segment) (s j : ℕ) (ρ : ℤ) (C : ℕ → ℤ) (v w : ℕ → ℕ)
    (p : Duo) (A B : Option Row) :=
  (duos (freeList S s j ρ C v p A B) false).kept
    (late (tested (2^s) j (baseModulus S (2^s) j)) j) w

theorem survivors_subset :
    survivors S s j ρ C v w p A B ⊆ freeList S s j ρ C v p A B :=
  fun _ h => (mem_filter.mp h).1

namespace Retained

variable (hw : Retained S s j ρ C v w)

private theorem prime (q : ℕ) (h : q ∈ late (tested (2^s) j (baseModulus S (2^s) j)) j) : q.Prime :=
  (mem_tested.mp (mem_sdiff.mp h).1).1

include hw

theorem combine {u : ℕ} (he : Sift S s j v u)
    (hl : ∀ q ∈ late (tested (2^s) j (baseModulus S (2^s) j)) j, ¬ q ∣ w q + u) : screened S (2^s) j w u := by
  intro q hq hp hm
  have ht := mem_tested.mpr ⟨hp,hq,hm⟩
  by_cases hh : q ∈ early (tested (2^s) j (baseModulus S (2^s) j)) j
  · rw [hw.agree q hh]
    exact he q hh
  · exact hl q (mem_sdiff.mpr ⟨ht,hh⟩)

theorem pairs (st : Stage S s j)
    (h : Free S s j ρ C v p A B)
    (ho : p.1 + (baseModulus S (2^s) j)*(SizeBudget.length S s j) < p.2) (hu : p.2 + (baseModulus S (2^s) j)*(SizeBudget.length S s j) ≤ cap j)
    (ha : A ∈ sideKeys j) (hb : B ∈ sideKeys j) :
    let Z := survivors S s j ρ C v w p A B
    Pairs S (2^s) j (SizeBudget.length S s j) ρ w Z ∧
    128 * copies (advance j) * (SizeBudget.length S s j) + quota (SizeBudget.length S s j) (advance j) + (quota (SizeBudget.length S s j) (advance j) + 1) < Z.card := by
  have hp : p ∈ duoKeys j := mem_duoKeys.mpr ⟨by omega,by omega⟩
  have hg := hw.good _ (h.listed hp ha hb)
  have hh : (freeList S s j ρ C v p A B).card ≤
      (survivors S s j ρ C v w p A B).card * (2*2^(48*j)) :=
    keep_count (T := duos (freeList S s j ρ C v p A B) false)
      (P := late (tested (2^s) j (baseModulus S (2^s) j)) j) (w := w) (j := j) hg
  obtain ⟨hn,hz⟩ := h.selected
  refine ⟨⟨?_,?_,?_⟩,pairs_left st hn hh⟩
  · intro i
    refine ⟨coord p i,?_⟩
    intro x hx
    obtain ⟨hlo,hhi⟩ := (hz x (survivors_subset hx)).1.bounds st i
    have hm : coord p i + (baseModulus S (2^s) j)*(SizeBudget.length S s j) ≤ cap j := by
      cases i
      · exact hu
      · change p.1 + (baseModulus S (2^s) j)*(SizeBudget.length S s j) ≤ cap j
        omega
    exact ⟨hlo,hhi,lt_of_lt_of_le hhi (Nat.add_le_add le_rfl (short_line st)),
      lt_of_lt_of_le hhi hm⟩
  · exact fun x hx => (hz x (survivors_subset hx)).2.2.2.1
  · intro x hx u hu
    obtain ⟨_,hx₁,hx₂,_,hs,_,_⟩ := hz x (survivors_subset hx)
    have hl := ((duos_kept prime hw.bounded hx₁ hx₂).mp hx).2
    exact hw.combine (hs u hu) (fun q hq => hl q hq u hu)

theorem centers (st : Stage S s j)
    (h : Bridge S s j C v L R) (hl : L ∈ rowKeys j) (hr : R ∈ rowKeys j)
    (t : Row.Slot) :
    ∃ A : Finset ℕ, Centers S (2^s) j C w L R t A ∧ 256*copies (advance j) < A.card := by
  let T := Bounded.centers (midList S s j C v L R t) false
  have hg := hw.good _ (h.listed hl hr t ρ)
  have hh := keep_count (T := T) (P := late (tested (2^s) j (baseModulus S (2^s) j)) j) (w := w) (j := j) hg
  obtain ⟨a,hn,hz⟩ := h.selected t
  have hs : T.kept (late (tested (2^s) j (baseModulus S (2^s) j)) j) w ⊆ midList S s j C v L R t :=
    fun _ hx => (mem_filter.mp hx).1
  refine ⟨T.kept (late (tested (2^s) j (baseModulus S (2^s) j)) j) w,⟨?_,?_,?_,?_⟩,centers_left st hn hh⟩
  · intro x hx y hy
    have h₁ := (line_bounds (SizeBudget.base_pos st.fits) (hz x (hs hx)).1).2
    have h₂ := (line_bounds (SizeBudget.base_pos st.fits) (hz y (hs hy)).1).1
    have h₃ := short_line st
    omega
  · exact fun x hx => (hz x (hs hx)).2.2.1
  · intro x hx l
    obtain ⟨_,hx₀,_,he,_⟩ := hz x (hs hx)
    have hl' := ((centers_kept prime hw.bounded hx₀).mp hx).2
    exact hw.combine (he l) (fun q hq =>
      hl' q hq _ (Row.mem_pair.mpr ⟨true,l,rfl⟩))
  · exact fun x hx => (hz x (hs hx)).2.2.2.2

end Retained

end
end GN06.ColumnGraph.Concrete.Joint
