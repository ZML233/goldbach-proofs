import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointGeometryPick

-- JointGeometryEnds.lean
section
/-! Span and orientation of the ordinary centers adjacent to a fixed
row. The label starts at the first representative strictly above X. -/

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


open GN06.EdgeCorrelation GN06.Obstruction GN06.Translate GN06.Translate.Bounds
open GN06.Translate.Bounded


variable {u v a x Δ : ℤ} {rev : Bool} {q : ℕ}

theorem exit_bound (st : Stage S s j) (t : Row.Slot) :
    0 ≤ exits S (slot t) ∧ exits S (slot t) ≤ (Layout.bound j:ℤ) := by
  obtain ⟨_,_,_,_,hh,_,_,hend,_,hl,_⟩ := st.fits
  have hm : S.output₂+1 ∈ S.block.last := by rw [hend]; simp [pair]
  simp only [Obstruction.Block.last, Obstruction.Block.layer, le_refl, dite_true] at hm
  have hb : S.output₂+1 ≤ Layout.bound j := (hl _ _ hm).2.2
  rw [exits_slot]
  simp only [neighbor,Row.pick]
  split_ifs <;> omega

theorem entry_bound (st : Stage S s j) (t : Row.Slot) :
    0 ≤ entries S (slot t) ∧ entries S (slot t) ≤ (Layout.bound j:ℤ) := by
  rw [entries_slot]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast OrdinaryCRT.input_le st.fits t.1⟩

theorem span_room (hk : 1 ≤ k) :
    4*copies k*(scale k/2 + 1) + 3*scale k ≤ 2^(8*k) := by
  have hX : 0 < scale k := Nat.pow_pos (by decide)
  have h₁ := Nat.mul_le_mul_left (4*copies k) (by omega : scale k/2+1 ≤ scale k)
  have h₂ : 3*scale k ≤ 4*copies k*scale k :=
    Nat.mul_le_mul_right _ ((by decide : 3 ≤ 4).trans (Nat.le_mul_of_pos_right _
      (show 0 < copies k from Nat.pow_pos (by decide))))
  apply (Nat.add_le_add h₁ h₂).trans
  rw [←two_mul,←Nat.mul_assoc,←Nat.mul_assoc,show (2:ℕ)*4=2^3 by decide,
    copies,scale,←Nat.pow_add,←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem within (st : Stage S s j) (h : -((2*(scale (advance j)):ℕ):ℤ) ≤ a ∧ a ≤ (↑((4*copies (advance j))*(scale (advance j)/2+1)):ℤ) + 3*((scale (advance j)):ℤ)) :
    a ∈ spanSet (advance j) := by
  have hh : (↑((4*copies (advance j))*(scale (advance j)/2+1)):ℤ)+3*((scale (advance j)):ℤ) ≤ (2:ℤ)^(8*(advance j)) := by
    exact_mod_cast span_room st.large.pos
  rw [spanSet,mem_Icc]
  omega

variable {r A B' : ℕ} {t : Row.Slot}

theorem left_in (st : Stage S s j) (hf : FixedAt S s j ρ r A B') (t : Row.Slot) :
    leftCenter S (slot t) A (Pair.lift (baseModulus S (2^s) j) (scale (advance j)) u) ∈ spanSet (advance j) := by
  have hc : A + Layout.bound j ≤ ((4*copies (advance j))*(scale (advance j)/2+1)) := hf.cap true
  have he := exit_bound st t
  have hp := Pair.lift_bounds (SizeBudget.base_pos st.fits) (scale (advance j)) u
  have := st.sizes.modulus
  apply within st
  unfold leftCenter
  omega

theorem right_in (st : Stage S s j) (hf : FixedAt S s j ρ r A B') (t : Row.Slot) :
    rightCenter S (slot t) B' (Pair.lift (baseModulus S (2^s) j) (scale (advance j)) u) ∈ spanSet (advance j) := by
  have hc : B' + Layout.bound j ≤ ((4*copies (advance j))*(scale (advance j)/2+1)) := hf.cap false
  have he := entry_bound st t
  have hp := Pair.lift_bounds (SizeBudget.base_pos st.fits) (scale (advance j)) u
  have := st.sizes.modulus
  have := wide st
  apply within st
  unfold rightCenter
  omega

theorem left_orient (M X : ℕ) (A : ℤ) (u : ℤ) (S : Segment) (t : Row.Slot) (x : ℤ) :
    centerAt M (leftCenter S (slot t) A (Pair.lift M X u)) false x =
      leftCenter S (slot t) A (Pair.lift M X u + (M:ℤ)*x) := by
  simp only [centerAt,leftCenter,Bool.false_eq_true,↓reduceIte]
  omega

theorem right_orient (M X : ℕ) (B : ℤ) (u : ℤ) (S : Segment) (t : Row.Slot) (x : ℤ) :
    centerAt M (rightCenter S (slot t) B (Pair.lift M X u)) true x =
      rightCenter S (slot t) B (Pair.lift M X u + (M:ℤ)*x) := by
  simp only [centerAt,rightCenter,↓reduceIte]
  omega

theorem left_near (st : Stage S s j) (hf : FixedAt S s j ρ r A B') (t : Row.Slot)
    (hp : Report (baseModulus S (2^s) j) (scale (advance j)) u Δ x) :
    let w := leftCenter S (slot t) A x
    0 < w ∧ 10*(w-r-(scale (advance j))).natAbs ≤ (scale (advance j)) := by
  have ha : 10000*((A:ℤ)-r).natAbs ≤ 3*(scale (advance j)) := hf.close true
  have he := exit_bound st t
  have hx := hp.lower
  have hx' := hp.upper
  have := st.sizes.old
  dsimp only [leftCenter]
  omega

theorem right_near {r' : ℕ} (st : Stage S s j) (hf : FixedAt S s j ρ r' A B')
    (hs : 100*r+198*(scale (advance j)) ≤ 100*r' ∧ 100*r' ≤ 100*r+202*(scale (advance j)))
    (t : Row.Slot) (hp : Report (baseModulus S (2^s) j) (scale (advance j)) u Δ x) :
    let w := rightCenter S (slot t) B' x
    0 < w ∧ 10*(w-r-(scale (advance j))).natAbs ≤ (scale (advance j)) := by
  have ha : 10000*((B':ℤ)-r').natAbs ≤ 3*(scale (advance j)) := hf.close false
  have he := entry_bound st t
  have hx := hp.lower
  have hx' := hp.upper
  have := st.sizes.old
  dsimp only [rightCenter]
  omega

end
end GN06.JointGeometry

end

-- JointGeometryFixed.lean
section
/-! Fixed-to-free and free-to-fixed ordinary joints. No candidate
table depends on a late residue in this construction. -/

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


open GN06.EdgeCorrelation GN06.Obstruction GN06.Translate GN06.Translate.Bounds
open GN06.Translate.Bounded


variable {u v a x Δ : ℤ} {rev : Bool} {q : ℕ}

open GN06.OrdinaryCRT

variable {A B' w : ℕ} {t : Row.Slot}

theorem left_prime (hp : Report (baseModulus S (2^s) j) (scale (advance j)) u ((A:ℤ)-B') x)
    (h₁ : (w:ℤ) - ((A:ℤ) + exits S (slot t)) = x)
    (h₂ : (w:ℤ) - ((B':ℤ) + exits S (slot t)) = x+((A:ℤ)-B')) :
    ∀ l, Joint.PrimeAt (scale (advance j)) (w - left S (.copied A B') t l) := by
  rw [exits_slot] at h₁ h₂
  intro l
  cases l
  · apply hp.prime'
    clear h₁
    change w - (B'+neighbor (Row.pick S.output₁ S.output₂ t.1) t.2) = _
    omega
  · apply hp.prime
    change w - (A+neighbor (Row.pick S.output₁ S.output₂ t.1) t.2) = _
    omega

theorem right_prime (hp : Report (baseModulus S (2^s) j) (scale (advance j)) u ((A:ℤ)-B'-2) x) (hw : 0 < w)
    (h₂ : (B':ℤ) + entries S (slot t) - ((w:ℤ)-1) = x)
    (h₁ : (A:ℤ) + entries S (slot t) - ((w:ℤ)+1) = x+((A:ℤ)-B'-2)) :
    ∀ l, Joint.PrimeAt (scale (advance j)) (right S (.copied A B') t l - neighbor w l) := by
  rw [entries_slot] at h₁ h₂
  intro l
  cases l
  · apply hp.prime
    change B' + Row.pick S.input₁ S.input₂ t.1 - (w-1) = _
    omega
  · apply hp.prime'
    clear h₂
    change A + Row.pick S.input₁ S.input₂ t.1 - (w+1) = _
    omega

namespace Frame

variable (h : Frame G j ρ C I X Y z p W)
include h

theorem rawLeft (st : Stage S s j) (hd : Distribution S s j)
    (hC : Classes S (2^s) j ρ C)
    (hg : (low S s j (ColumnCRT.ports S ρ C)).Good (early (tested (2^s) j (baseModulus S (2^s) j)) j) value) (hv : ∀ q ∈ (early (tested (2^s) j (baseModulus S (2^s) j)) j), value q < q)
    {i : ℕ} (hi : i ∈ G.ordinary (advance j) I) (hn : i ∉ freeRows G (advance j) I) :
    Joint.RawLeft S s j C value (p (i+1)) (gridRow G j I X Y i (0,0)) := by
  obtain ⟨A,B,he,hf⟩ := h.copy i (mem_range.mp (mem_sdiff.mp hi).1).le hn
  rw [he]
  intro t
  have hp := left_mem S ρ C (slot_lt t)
  have ha : (A:ℤ) ≡ ρ [ZMOD ((baseModulus S (2^s) j):ℤ)] := hf.classOf true
  have hb : (B:ℤ) ≡ ρ [ZMOD ((baseModulus S (2^s) j):ℤ)] := hf.classOf false
  have hdvd := left_dvd S C (slot t) ha hb
  apply actual_centers st hd hC hg hv hp hf.left_gap hdvd (h.left_pass _ hi A B he)
    (left_in (u := (leftPort S ρ C (slot t)).1) st hf t) false t
  intro x hq
  rw [left_orient]
  simp only [leftPort]
  obtain ⟨hpos,hnear⟩ := left_near st hf t hq
  obtain ⟨hclass,h₁,h₂⟩ := left_center (B:ℤ) ha hq.residue
  refine ⟨hpos,hclass,left_prime hq ?_ ?_,h.protect_after st hC (t := t) ?_ ?_⟩
  · rwa [Int.toNat_of_nonneg hpos.le]
  · rwa [Int.toNat_of_nonneg hpos.le]
  · rwa [Int.toNat_of_nonneg hpos.le]
  · rwa [Int.toNat_of_nonneg hpos.le]

theorem rawRight (st : Stage S s j) (hd : Distribution S s j)
    (hC : Classes S (2^s) j ρ C)
    (hg : (low S s j (ColumnCRT.ports S ρ C)).Good (early (tested (2^s) j (baseModulus S (2^s) j)) j) value) (hv : ∀ q ∈ (early (tested (2^s) j (baseModulus S (2^s) j)) j), value q < q)
    {i : ℕ} (hi : i ∈ G.ordinary (advance j) I) (hn : i+1 ∉ freeRows G (advance j) I) :
    Joint.RawRight S s j C value (p i) (gridRow G j I X Y (i+1) (0,0)) := by
  obtain ⟨A,B,he,hf⟩ := h.copy (i+1) (mem_range.mp (mem_sdiff.mp hi).1) hn
  rw [he]
  intro t
  have hp := right_mem S ρ C (slot_lt t)
  have ha : (A:ℤ) ≡ ρ [ZMOD ((baseModulus S (2^s) j):ℤ)] := hf.classOf true
  have hb : (B:ℤ) ≡ ρ [ZMOD ((baseModulus S (2^s) j):ℤ)] := hf.classOf false
  have hdvd := right_dvd S C (slot t) ha hb
  apply actual_centers st hd hC hg hv hp hf.right_gap hdvd (h.right_pass _ hi A B he)
    (right_in (u := (rightPort S ρ C (slot t)).1) st hf t) true t
  intro x hq
  rw [right_orient]
  simp only [rightPort]
  obtain ⟨hpos,hnear⟩ := right_near st hf (h.step i) t hq
  obtain ⟨hclass,h₂,h₁⟩ := right_center (A:ℤ) hb hq.residue
  refine ⟨hpos,hclass,right_prime hq (by omega) ?_ ?_,
    h.protect_before st hC (t := t) ?_ ?_⟩
  · rwa [Int.toNat_of_nonneg hpos.le]
  · rwa [Int.toNat_of_nonneg hpos.le]
  · rwa [Int.toNat_of_nonneg hpos.le]
  · rwa [Int.toNat_of_nonneg hpos.le]

end Frame

end
end GN06.JointGeometry

end
