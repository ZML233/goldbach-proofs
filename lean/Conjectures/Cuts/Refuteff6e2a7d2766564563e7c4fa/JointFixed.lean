import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointFixedLines

-- JointFixedRows.lean
section
/-! Four middle lists on either side of the same free pair. A missing
fixed row has no active constraints. On the right, both incoming
occurrences at a slot have the same source. -/

namespace GN06.ColumnGraph.Concrete.Joint.Fixed

open GN06.JointSieve GN06.Segments GN06.Ordinary GN06.OrdinaryCRT GN06.Obstruction
open GN06.ColumnCRT GN06.Translate.Bounded GN06.ReuseRows Finset
noncomputable section
open scoped Classical

variable {S : Segment} {s j : ℕ} {p d : Duo} {ρ : ℤ} {C : ℕ → ℤ} {v : ℕ → ℕ}

variable {A B : Option Row} {L R : Row} {t : Row.Slot} {M X N k : ℕ}

def sufficient (T : Sheet) (M k N : ℕ) (d : Duo) : Prop :=
  6*N ≤ (T.xs.filter (T.genuine M d)).card*k^12

def complete (S : Segment) (s j : ℕ) (C : ℕ → ℤ) (v : ℕ → ℕ)
    (L R : Row) (t : Row.Slot) : Prop :=
  ∃ (a : ℤ) (A : Finset ℕ), SizeBudget.length S s j ≤ A.card*(advance j)^20 ∧
    ∀ w ∈ A, Middle S s j C v t a w ∧
      ∀ i, PrimeAt (scale (advance j)) (label (left S L t) (right S R t) w i)

theorem assemble (h : ∀ t, complete S s j C v L R t) : Bridge S s j C v L R := by
  intro t
  obtain ⟨a,A,hm,hw⟩ := h t
  refine ⟨a,A,hm,?_⟩
  intro w he
  obtain ⟨⟨hl,hp,hv,hs⟩,hf⟩ := hw w he
  exact ⟨hl,hp,hv,hs,hf⟩

def blank (N : ℕ) : Sheet where
  xs := Icc 0 ((N:ℤ)-1)
  rev := false
  active := fun _ => false
  origin := fun _ => 0

theorem blank_ready (M X N : ℕ) (hk : 0 < k) : (blank N).Ready M X k N := by
  have hn : (blank N).xs.card = N := by rw [blank,Int.card_Icc]; omega
  exact ⟨hn.le,by rw [hn]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos hk),
    by simp [blank],by simp [blank]⟩

theorem left_sheet (st : Stage S s j) (hp : ∀ i, 0 < coord p i)
    (hl : ∀ L, A = some L → RawLeft S s j C v p L) (t : Row.Slot) :
    ∃ T : Sheet, T.Ready (baseModulus S (2^s) j) (scale (advance j)) (advance j) (SizeBudget.length S s j) ∧
      ∀ d ∈ range (SizeBudget.length S s j) ×ˢ range (SizeBudget.length S s j), sufficient T (baseModulus S (2^s) j) (advance j) (SizeBudget.length S s j) d → ∀ L, A = some L →
        complete S s j C v L (.free (move (baseModulus S (2^s) j) p d).1 (move (baseModulus S (2^s) j) p d).2) t := by
  cases A with
  | none => exact ⟨blank _,blank_ready _ _ _ st.large.pos,by simp⟩
  | some L =>
    obtain ⟨a,U,hU,hw⟩ := hl L rfl t
    have h : Input (baseModulus S (2^s) j) (scale (advance j)) (advance j) (SizeBudget.length S s j) p true t a U :=
      ⟨hU,fun w he => (hw w he).1.1,fun w he => (hw w he).1.2.1,
        fun w he i _ => (hw w he).2.2 i⟩
    obtain ⟨c,hc⟩ := card_pos.mp (Nat.pos_of_mul_pos_right (st.pair_length.trans_le hU))
    refine ⟨_,h.ready hp st.pair_length hc,?_⟩
    intro d hd hm L' hL
    cases hL
    obtain ⟨V,hv,hcount,hq⟩ := h.restrict hp hc hd hm
    refine ⟨a,V,hcount,fun w he => ⟨(hw w (hv he)).1,?_⟩⟩
    rintro ⟨_|_,i⟩
    · exact (hw w (hv he)).2.1 i
    · exact hq w he i rfl

theorem right_sheet (st : Stage S s j) (hp : ∀ i, 0 < coord p i)
    (hr : ∀ R, B = some R → RawRight S s j C v p R) (t : Row.Slot) :
    ∃ T : Sheet, T.Ready (baseModulus S (2^s) j) (scale (advance j)) (advance j) (SizeBudget.length S s j) ∧ (∀ i, T.active i → i = t.1) ∧
      ∀ d ∈ range (SizeBudget.length S s j) ×ˢ range (SizeBudget.length S s j), sufficient T (baseModulus S (2^s) j) (advance j) (SizeBudget.length S s j) d → ∀ R, B = some R →
        complete S s j C v (.free (move (baseModulus S (2^s) j) p d).1 (move (baseModulus S (2^s) j) p d).2) R t := by
  cases B with
  | none => exact ⟨blank _,blank_ready _ _ _ st.large.pos,by simp [blank],by simp⟩
  | some R =>
    obtain ⟨a,U,hU,hw⟩ := hr R rfl t
    have h : Input (baseModulus S (2^s) j) (scale (advance j)) (advance j) (SizeBudget.length S s j) p false t a U := by
      refine ⟨hU,fun w he => (hw w he).1.1,fun w he => (hw w he).1.2.1,?_⟩
      intro w he i hi
      simp only [runs,Bool.false_or,beq_iff_eq] at hi
      subst i
      exact (hw w he).2.2
    obtain ⟨c,hc⟩ := card_pos.mp (Nat.pos_of_mul_pos_right (st.pair_length.trans_le hU))
    refine ⟨_,h.ready hp st.pair_length hc,by simp [sheet,runs],?_⟩
    intro d hd hm R' hR
    cases hR
    obtain ⟨V,hv,hcount,hq⟩ := h.restrict hp hc hd hm
    refine ⟨a,V,hcount,fun w he => ⟨(hw w (hv he)).1,?_⟩⟩
    rintro ⟨_|_,i⟩
    · exact hq w he t.1 (by simp [runs])
    · exact (hw w (hv he)).2.1 i

abbrev Slot := Bool × Row.Slot

def join (U V : Row.Slot → Sheet) (e : Slot) : Sheet := if e.1 then U e.2 else V e.2

theorem active_six {U V : Row.Slot → Sheet}
    (hv : ∀ t i, (V t).active i → i = t.1) (i : Bool) :
    (active (join U V) i).card ≤ 6 := by
  let Z := (univ : Finset Slot).filter fun e => e.1 = true ∨ i = e.2.1
  have hz : Z.card ≤ 6 := by cases i <;> decide
  apply le_trans _ hz
  apply card_le_card
  rintro ⟨_|_,t⟩ he
  · exact mem_filter.mpr ⟨mem_univ _,Or.inr (hv t i (mem_filter.mp he).2)⟩
  · exact mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩

theorem sheets (st : Stage S s j) (hp : ∀ i, 0 < coord p i)
    (hl : ∀ L, A = some L → RawLeft S s j C v p L)
    (hr : ∀ R, B = some R → RawRight S s j C v p R) :
    ∃ T : Slot → Sheet, (∀ e, (T e).Ready (baseModulus S (2^s) j) (scale (advance j)) (advance j) (SizeBudget.length S s j)) ∧
      (∀ i, (active T i).card ≤ 6) ∧
      ∀ d ∈ range (SizeBudget.length S s j) ×ˢ range (SizeBudget.length S s j), (∀ e, sufficient (T e) (baseModulus S (2^s) j) (advance j) (SizeBudget.length S s j) d) →
        (∀ L, A = some L → Bridge S s j C v L (.free (move (baseModulus S (2^s) j) p d).1 (move (baseModulus S (2^s) j) p d).2)) ∧
        (∀ R, B = some R → Bridge S s j C v (.free (move (baseModulus S (2^s) j) p d).1 (move (baseModulus S (2^s) j) p d).2) R) := by
  choose U hu hL using left_sheet st hp hl
  choose V hv hs hR using right_sheet st hp hr
  refine ⟨join U V,?_,active_six hs,?_⟩
  · rintro ⟨_|_,t⟩
    · exact hv t
    · exact hu t
  · intro d hd hm
    exact ⟨fun L h => assemble fun t => hL t d hd (hm (true,t)) L h,
      fun R h => assemble fun t => hR t d hd (hm (false,t)) R h⟩

end
end GN06.ColumnGraph.Concrete.Joint.Fixed

end

-- JointFixed.lean
section
/-! The natural-number free pair and its optional fixed neighbors.
The low-prime shifts are tested at the two concrete neighbors of each
coordinate. No information about the later choice of residues is used. -/

namespace GN06.ColumnGraph.Concrete.Joint.Fixed

open GN06.JointSieve GN06.Segments GN06.Ordinary GN06.OrdinaryCRT GN06.Obstruction
open GN06.ColumnCRT GN06.Translate.Bounded GN06.ReuseRows Finset
noncomputable section
open scoped Classical

variable {S : Segment} {s j : ℕ} {p d : Duo} {ρ : ℤ} {C : ℕ → ℤ} {v : ℕ → ℕ}

open GN06.Translate GN06.Translate.Bounds

def background (p : Duo) (v : ℕ → ℕ) (i : Bool) (q : ℕ) : Finset ℤ :=
  univ.image (fun b => (v q:ℤ) + coord p i + signed b)

theorem background_two (p : Duo) (v : ℕ → ℕ) (i : Bool) (q : ℕ) :
    (background p v i q).card ≤ 2 :=
  card_image_le.trans (by simp)

theorem subset_primes (st : Stage S s j) : early (tested (2^s) j (baseModulus S (2^s) j)) j ⊆ (primes (baseModulus S (2^s) j) (advance j)) := by
  intro q hq
  obtain ⟨h,hq'⟩ := mem_filter.mp hq
  obtain ⟨hp,_,hn⟩ := mem_tested.mp h
  refine mem_primes.mpr ⟨hq'.le.trans ?_,hp,hn⟩
  rw [Nat.mul_comm 500, Nat.pow_mul]
  exact Nat.pow_le_pow_left st.advance_room 500

theorem sift_move (st : Stage S s j) (hp : ∀ i, 0 < coord p i)
    (h : ∀ i, ∀ q ∈ (primes (baseModulus S (2^s) j) (advance j)), ∀ z ∈ background p v i q, ¬(q:ℤ) ∣ z+((baseModulus S (2^s) j):ℤ)*Plan.coord d i) :
    ∀ u ∈ states (move (baseModulus S (2^s) j) p d), Sift S s j v u := by
  intro u hu q hq hd
  obtain ⟨⟨i,b⟩,rfl⟩ := mem_states.mp hu
  apply h i q (subset_primes st hq) _
    (mem_image_of_mem (fun b => (v q:ℤ) + coord p i + signed b) (mem_univ b))
  have hw : 0 < coord (move (baseModulus S (2^s) j) p d) i := by
    rw [move_coord]
    exact Nat.add_pos_left (hp i) _
  have hh := Int.natCast_dvd_natCast.mpr hd
  change (q:ℤ) ∣ ((v q + neighbor (coord (move (baseModulus S (2^s) j) p d) i) b:ℕ):ℤ) at hh
  rw [Nat.cast_add,neighbor_cast hw,move_coord,Nat.cast_add,Nat.cast_mul] at hh
  rwa [show (v q:ℤ) + (coord p i + ((baseModulus S (2^s) j):ℤ)*Plan.coord d i + signed b) =
    (v q:ℤ) + coord p i + signed b + ((baseModulus S (2^s) j):ℤ)*Plan.coord d i by ring] at hh

theorem move_class (d : Duo) (hp : RowClass S (2^s) j ρ (.free p.1 p.2)) :
    RowClass S (2^s) j ρ (.free (move (baseModulus S (2^s) j) p d).1 (move (baseModulus S (2^s) j) p d).2) := by
  intro i
  apply Int.ModEq.trans _ (hp i)
  change (coord (move (baseModulus S (2^s) j) p d) i : ℤ) ≡ coord p i [ZMOD ((baseModulus S (2^s) j):ℤ)]
  rw [move_coord,Nat.cast_add,Nat.cast_mul]
  apply Int.modEq_of_dvd
  exact ⟨-(Plan.coord d i:ℤ),by ring⟩

theorem move_lines (p : Duo) (hd : d ∈ range (SizeBudget.length S s j) ×ˢ range (SizeBudget.length S s j)) :
    Lines S s j p (move (baseModulus S (2^s) j) p d) := by
  intro i
  rw [move_coord]
  exact line_move _ _ (Sheet.coord_mem hd i)

end
end GN06.ColumnGraph.Concrete.Joint.Fixed

namespace GN06.ColumnGraph.Concrete.Stage
open GN06.Segments GN06.Ordinary GN06.ColumnCRT GN06.JointSieve
open Joint Joint.Fixed Finset

noncomputable section
open scoped Classical

variable {S : Segment} {s j : ℕ} {p : Duo} {ρ : ℤ} {C : ℕ → ℤ} {v : ℕ → ℕ}
    {A B : Option Row}

set_option maxRecDepth 8192 in
theorem joint_fixed (st : Stage S s j) (hd : Distribution S s j)
    (hp : 0 < p.1) (hp' : 0 < p.2) (hc : RowClass S (2^s) j ρ (.free p.1 p.2))
    (hl : ∀ L, A = some L → RawLeft S s j C v p L)
    (hr : ∀ R, B = some R → RawRight S s j C v p R) : Free S s j ρ C v p A B := by
  have hpos (i : Bool) : 0 < coord p i := by cases i <;> assumption
  obtain ⟨T,ht,hs,ha⟩ := sheets st hpos hl hr
  obtain ⟨D,hD,hm,hw⟩ := Fixed.select st hd (by decide : Fintype.card Fixed.Slot ≤ 8)
    ht (background_two p v) hs
  refine ⟨D.image (move (baseModulus S (2^s) j) p),?_,?_⟩
  · rw [card_image_of_injective _ (move_injective (SizeBudget.base_pos st.fits) p)]
    exact hm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right st.large.pos (by decide)))
  · intro x hx
    obtain ⟨d,hd',rfl⟩ := mem_image.mp hx
    obtain ⟨hb,hg⟩ := hw d hd'
    exact ⟨move_lines p (hD hd'),Nat.add_pos_left hp _,Nat.add_pos_left hp' _,
      move_class d hc,sift_move st hpos hb,ha d (hD hd') hg⟩

end
end GN06.ColumnGraph.Concrete.Stage

end
