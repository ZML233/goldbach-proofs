import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointGeometryDrift

-- JointGeometryRows.lean
section
/-! The carried rows retain their classes and end exclusions.
The sign of the second exclusion incorporates both neighbor shifts. -/

namespace GN06.JointGeometry

open Finset GN06.Segments GN06.GridStep GN06.Ordinary GN06.ReuseRows
open GN06.ColumnGraph GN06.ColumnGraph.Concrete GN06.ColumnCRT
open GN06.Intersections GN06.Reuse GN06.ReuseBridge GN06.GridBounds
open GN06.Translate.Supply

noncomputable section
open scoped Classical

variable {S : Segment} {s j i k : ℕ} {ρ : ℤ} {C : ℕ → ℤ} {c : coords s}
  {G : GridStep.Grid S s} {I : Finset ℕ} {X : ℕ → Anchor s} {Y : ℕ → ℤ}
  {z : ℕ → ℕ} {p : ℕ → Duo} {W : ℕ → Row.Slot → ℕ} {value : ℕ → ℕ}
  {B : AnchorBox s} {D : B.ChainFor S} {T : B.Cell D} {base : Anchor s}


theorem fixed_make {u v r : ℕ} (hw : 10000 ≤ (scale (advance j)))
    (hb : ∀ l, 0 < Row.pick u v l ∧ Row.pick u v l + Layout.bound j ≤ ((4*copies (advance j))*(scale (advance j)/2+1)))
    (hc : ∀ l, 10000*((Row.pick u v l:ℤ)-r).natAbs ≤ 3*(scale (advance j)))
    (hr : ∀ l, (Row.pick u v l:ℤ) ≡ ρ [ZMOD ((baseModulus S (2^s) j):ℤ)]) :
    FixedAt S s j ρ r u v := by
  have hu : 10000*((u:ℤ)-r).natAbs ≤ 3*(scale (advance j)) := hc true
  have hv : 10000*((v:ℤ)-r).natAbs ≤ 3*(scale (advance j)) := hc false
  exact ⟨fun l => (hb l).1,fun l => (hb l).2,hc,hr,by omega,by omega⟩

theorem fixed_copy {N δ : ℕ} (hw : 10000 ≤ (scale (advance j)))
    (hB : B.Ready S (advance j)) (hy : base ∈ T.points) (heq : B.M = (baseModulus S (2^s) j))
    (hside : B.side = fun _ => N) (hclose : Close s (scale (advance j)) B.M B.c)
    (hn : 10000*B.M*N ≤ (scale (advance j))) (hm : 10000*B.M ≤ (scale (advance j)))
    (herr : 10000*(B.M*2^(3*(advance j))+GridBounds.error B) ≤ (scale (advance j)))
    (hr : Grid.ColumnResidues S s j B.M prior ρ B.c)
    (hc : Translate.Grid.Picked T base j δ ∅ value I X Y)
    (hz : Schedule (B.grid D base) (advance j) I z)
    (hi : i ≤ (copies (advance j))) (hf : i ∉ freeRows (B.grid D base) (advance j) I) :
    ∃ u v, gridRow (B.grid D base) j I X Y i (0,0) = .copied u v ∧
      FixedAt S s j ρ (z i) u v := by
  have hg := hB.good (T := T) hy
  have ht := (hg.spaced hc.subset).rendered hc.chosen.allInterior
    (fun _ => 0) (fun _ => 0) (fun _ _ => 0)
  have hw' : i ∈ windows I ((B.grid D base).t (advance j)) s (2^s+1) := by
    by_contra h
    exact hf (mem_sdiff.mpr ⟨mem_range.mpr (by omega),h⟩)
  obtain ⟨a,ha,ω,hω,d,hd,he⟩ := mem_windows_iff.mp hw'
  have hd' := Nat.le_of_lt_succ hd
  have bound (l : Bool) :
      let t := vertices (diagram S s) D.weights (extendZero (X a)) (Y a) ω (6*d+index l)
      1 ≤ t ∧ t + (Layout.bound j:ℤ) ≤ (↑((4*copies (advance j))*(scale (advance j)/2+1)):ℤ) :=
    hc.screened.size a ha ω hω (6*d+index l)
      (by have := index_lt l; unfold dimension; omega)
  erw [gridRow, ← he, (ht.placed a ha ω hω).2.1 d hd',hz.fixed a ha ω hω d hd']
  refine ⟨_,_,rfl,fixed_make hw ?_ ?_ ?_⟩
  · intro l
    simp only [pick_pos]
    have h := bound l
    dsimp only at h
    omega
  · intro l
    rw [pick_pos,Int.toNat_of_nonneg (le_trans (by decide : (0:ℤ) ≤ 1) (bound l).1)]
    exact actual hB hy hside hclose hn hm herr hc ha ω hd' (index_lt l)
  · intro l
    have hv := hg.vertex_mod hB.subset (hc.screened.use a ha) (hc.screened.moved a ha)
      ω (6*d+index l) (by have := index_lt l; unfold dimension; omega)
    rw [pick_pos,Int.toNat_of_nonneg (le_trans (by decide : (0:ℤ) ≤ 1) (bound l).1), ← heq]
    exact hv.trans (hr.copies d hd' _ (index_lt _))

theorem endpoints {δ : ℕ} {E : ℕ → Finset ℤ}
    (hB : B.Ready S (advance j)) (hy : base ∈ T.points)
    (hc : Translate.Grid.Picked T base j δ ∅ value I X Y)
    (hb : ∀ a ∈ I, ∀ ω : Bits,
      let t := vertices (diagram S s) D.weights (extendZero (X a)) (Y a) ω
      t 0 - t 1 - 2 ∉ E 0 ∧ t (6*2^s) - t (6*2^s+1) ∉ E 0)
    (hi : i ∈ (B.grid D base).ordinary (advance j) I) :
    (∀ u v, gridRow (B.grid D base) j I X Y i (0,0) = .copied u v →
      (u:ℤ)-v ∉ E 0) ∧
    (∀ u v, gridRow (B.grid D base) j I X Y (i+1) (0,0) = .copied u v →
      (u:ℤ)-v-2 ∉ E 0) := by
  have hg := hB.good (T := T) hy
  have ht := (hg.spaced hc.subset).rendered hc.chosen.allInterior
    (fun _ => 0) (fun _ => 0) (fun _ _ => 0)
  constructor
  · intro u v he
    rcases ht.left (mem_sdiff.mp hi).2 with hf | ⟨a,ha,ω,hω,_,he'⟩
    · exact False.elim (by cases hf.symm.trans he)
    have h := (ht.placed a ha ω hω).1
    have heq := he'.symm.trans he
    cases heq
    rw [Int.toNat_of_nonneg (le_trans (by decide : (0:ℤ) ≤ 1) (h _ (by omega))),
      Int.toNat_of_nonneg (le_trans (by decide : (0:ℤ) ≤ 1) (h _ (by omega)))]
    exact (hb a ha ω).2
  · intro u v he
    rcases ht.right (mem_sdiff.mp hi).2 with hf | ⟨a,ha,ω,hω,_,he'⟩
    · exact False.elim (by cases hf.symm.trans he)
    have h := (ht.placed a ha ω hω).1
    have heq := he'.symm.trans he
    cases heq
    rw [Int.toNat_of_nonneg (le_trans (by decide : (0:ℤ) ≤ 1) (h _ (by omega))),
      Int.toNat_of_nonneg (le_trans (by decide : (0:ℤ) ≤ 1) (h _ (by omega)))]
    exact (hb a ha ω).1

end
end GN06.JointGeometry

end

-- JointGeometryRealize.lean
section
/-! Realize the full row geometry with a pair of disjoint natural
progressions at every free row, including the two terminal rows. -/

namespace GN06.JointGeometry

open Finset GN06.Segments GN06.GridStep GN06.Ordinary GN06.ReuseRows
open GN06.ColumnGraph GN06.ColumnGraph.Concrete GN06.ColumnCRT
open GN06.Intersections GN06.Reuse GN06.ReuseBridge GN06.GridBounds
open GN06.Translate.Supply

noncomputable section
open scoped Classical

variable {S : Segment} {s j i k : ℕ} {ρ : ℤ} {C : ℕ → ℤ} {c : coords s}
  {G : GridStep.Grid S s} {I : Finset ℕ} {X : ℕ → Anchor s} {Y : ℕ → ℤ}
  {z : ℕ → ℕ} {p : ℕ → Duo} {W : ℕ → Row.Slot → ℕ} {value : ℕ → ℕ}
  {B : AnchorBox s} {D : B.ChainFor S} {T : B.Cell D} {base : Anchor s}


theorem capacity : 2*(copies (advance j))*(scale (advance j)) ≤ ((4*copies (advance j))*(scale (advance j)/2+1)) := by
  rw [Nat.mul_comm 2 (copies (advance j)),Nat.mul_assoc]
  exact GridBounds.span le_rfl

theorem progression (st : Stage S s j) (r : ℕ) :
    ∃ x : Duo, (∀ l, 0 < coord x l) ∧ x.1 + (baseModulus S (2^s) j)*(SizeBudget.length S s j) < x.2 ∧
      (r ≤ 2*(copies (advance j))*(scale (advance j)) → x.2 + (baseModulus S (2^s) j)*(SizeBudget.length S s j) ≤ ((4*copies (advance j))*(scale (advance j)/2+1))) ∧ RowClass S (2^s) j ρ (.free x.1 x.2) ∧
      ∀ l, 100*((coord x l:ℤ)-r).natAbs ≤ (scale (advance j)) := by
  have hmod := ColumnCRT.base_pos st.fits ((by decide : 5 ≤ 239).trans st.small_primes)
  obtain ⟨a,ha,hb,hr⟩ := next_point hmod (oddPart S (2^s) j) (max 1 (r-(scale (advance j))/200))
  have h₁ := st.sizes.lower
  rw [Nat.mul_assoc] at h₁
  have h₂ := st.sizes.modulus
  have h₃ := wide st
  have hx : (scale (advance j)) ≤ 2*(copies (advance j))*(scale (advance j)) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  refine ⟨(a,a+(baseModulus S (2^s) j)*((SizeBudget.length S s j)+1)),?_,?_,?_,?_,?_⟩
  · intro l
    cases l <;> simp only [coord,Row.pick,Bool.false_eq_true,↓reduceIte] <;> omega
  · simp only [Nat.mul_add,Nat.mul_one]
    omega
  · intro hcap
    simp only [Nat.mul_add,Nat.mul_one]
    exact le_trans (by omega) capacity
  · intro l
    cases l
    · change (↑(a+(baseModulus S (2^s) j)*((SizeBudget.length S s j)+1)):ℤ) ≡ _ [ZMOD _]
      rw [Int.natCast_add,Int.natCast_mul]
      exact Int.ModEq.trans (Int.add_mul_emod_self_left _ _ _) hr
    · exact hr
  · intro l
    cases l <;> simp only [coord,Row.pick,Bool.false_eq_true,↓reduceIte,Nat.mul_add,
      Nat.mul_one] <;> omega

theorem realize (st : Stage S s j) (hz : Schedule G (advance j) I z)
    (hp : Packed (2*(scale (advance j))) (2^s) (copies (advance j)) (origins G I))
    (hcopy : ∀ i ≤ (copies (advance j)), i ∉ freeRows G (advance j) I →
      ∃ u v, gridRow G j I X Y i (0,0) = .copied u v ∧ FixedAt S s j ρ (z i) u v)
    (he : ∀ i ∈ G.ordinary (advance j) I,
      (∀ u v, gridRow G j I X Y i (0,0) = .copied u v →
        (u:ℤ)-v ∉ exclusions S s j (ports S ρ C) 0) ∧
      (∀ u v, gridRow G j I X Y (i+1) (0,0) = .copied u v →
        (u:ℤ)-v-2 ∉ exclusions S s j (ports S ρ C) 0)) :
    ∃ p W, Frame G j ρ C I X Y z p W := by
  choose p hpos hord htop hclass hnear using fun i => progression (ρ := ρ) st (z i)
  have hmod := ColumnCRT.base_pos st.fits ((by decide : 5 ≤ 239).trans st.small_primes)
  choose W hlo hhi hw using fun i (t : Row.Slot) => next_point hmod (C (slot t)) (z i+(scale (advance j)))
  refine ⟨p,W,hz,hpos,hord,fun i hi => htop i (hz.inside hi),?_,hclass,hnear,?_,hw,
    fun i t => ⟨hlo i t,hhi i t⟩,?_,hcopy,fun i hi => (he i hi).1,fun i hi => (he i hi).2⟩
  · have h₁ := st.sizes.lower
    rw [Nat.mul_assoc] at h₁
    have h₂ : 100*((↑(p 0).2:ℤ)-z 0).natAbs ≤ (scale (advance j)) := hnear 0 false
    have h₃ : 100*((↑(p (copies (advance j))).1:ℤ)-z (copies (advance j))).natAbs ≤ (scale (advance j)) := hnear (copies (advance j)) true
    have h₄ := hz.after (show 0 < (copies (advance j)) from Nat.pow_pos (by decide))
    have := wide st
    rw [hz.first] at h₂
    omega
  · intro i t
    have := wide st
    have := hlo i t
    omega
  · intro i hi
    have hl := mem_range.mp (mem_sdiff.mp hi).1
    by_cases h : i ∈ windows I (G.t (advance j)) s (2^s+1)
    · exact Or.inr (mem_sdiff.mpr ⟨mem_range.mpr (by omega),adjacent hp hi h⟩)
    · exact Or.inl (mem_sdiff.mpr ⟨mem_range.mpr (by omega),h⟩)

end
end GN06.JointGeometry

namespace GN06.ColumnGraph.Concrete

open Finset GN06.Segments GN06.GridStep GN06.JointGeometry GN06.ColumnCRT
open GN06.Translate.Supply

noncomputable section

variable {S : Segment} {s j : ℕ} {ρ : ℤ} {C : ℕ → ℤ} {c : coords s}
  {I : Finset ℕ} {X : ℕ → Anchor s} {Y : ℕ → ℤ} {value : ℕ → ℕ}
  {D : (endBox S s j ρ C c).ChainFor S} {T : (endBox S s j ρ C c).Cell D}
  {base : Anchor s}

set_option maxRecDepth 16384 in
/-- No additional geometric, congruence or endpoint constraints on the
choice of shifts are required. -/
theorem Stage.joint_geometry (st : Stage S s j) (hd : Distribution S s j)
    (hl : Located S s j ρ C c) (hy : base ∈ T.points)
    (hc : Translate.Grid.Picked T base j (separation j) ∅ value I X Y) :
    ∃ z p W, Frame ((endBox S s j ρ C c).grid D base) j ρ C I X Y z p W := by
  have hB := st.end_ready hd hl
  have hg := hB.good (T := T) hy
  have hw := wide st
  have hp := packed_origins hg hc.subset (rows st) (by omega)
  obtain ⟨z,hz⟩ := schedule hp
  have hr := hl.residues (H := spec S s j c (exclusions S s j (ports S ρ C)))
    st.fits ((by decide : 5 ≤ 239).trans st.small_primes) rfl
  refine ⟨z,realize st hz hp ?_ ?_⟩
  · intro i hi hf
    exact JointGeometry.fixed_copy hw hB hy rfl (N := SizeBudget.length S s j)
      rfl hl.close st.sizes.lower st.sizes.modulus (fine st) hr hc hz hi hf
  · intro i hi
    apply endpoints hB hy hc _ hi
    intro a ha ω
    exact BoxSpec.boundary (H := spec S s j c (exclusions S s j (ports S ρ C)))
      (k := advance j) (T := T) (hc.member a ha) (Y a) ω

end
end GN06.ColumnGraph.Concrete

end
