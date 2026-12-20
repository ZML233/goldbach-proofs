import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointFreeModel

-- JointFreeSlot.lean
section
/-!
Convert the independent indices in the three-label calculation into
physical endpoints. The unused left coordinate is allowed all N values.
-/

namespace GN06.JointFree

open GN06.Segments GN06.Obstruction GN06.Ordinary GN06.OrdinaryCRT GN06.ReuseRows
open GN06.ColumnGraph GN06.ColumnGraph.Concrete GN06.Translate.Bounded Finset

noncomputable section
open scoped Classical

variable {S : Segment} {s j M N A w d : ℕ} {C : ℕ → ℤ} {L R u v : Duo}
  {B : Row.Slot → ℕ} {t : Row.Slot}


def shift (M : ℕ) (L u : Duo) : Duo := (L.1+M*u.1,L.2+M*u.2)

theorem shift_coord (M : ℕ) (L u : Duo) (i : Bool) :
    coord (shift M L u) i = coord L i + M*coord u i := by
  cases i <;> rfl

theorem line_index (h : InLine M N (A:ℤ) w) : ∃ i < N, w = A+M*i := by
  obtain ⟨i,hi,h⟩ := h
  rw [mem_Icc] at hi
  refine ⟨i.toNat,by omega,?_⟩
  apply Int.ofNat_inj.mp
  rw [Int.natCast_add,Int.natCast_mul,Int.toNat_of_nonneg hi.1]
  exact h

theorem on_line (hd : d < N) : InLine M N (A:ℤ) (A+M*d) := by
  refine ⟨d,mem_Icc.mpr (by omega),?_⟩
  rw [Int.natCast_add,Int.natCast_mul]

theorem offsets (h : Joint.Lines S s j L u) :
    ∃ p : Duo, (∀ i, coord p i < (SizeBudget.length S s j)) ∧ u = shift (baseModulus S (2^s) j) L p := by
  obtain ⟨x,hx,h₁⟩ := line_index (h true)
  obtain ⟨y,hy,h₂⟩ := line_index (h false)
  refine ⟨(x,y),?_,Prod.ext h₁ h₂⟩
  intro i
  cases i
  · exact hy
  · exact hx

theorem incoming_shift (hL : 0 < coord L t.1) :
    (step M (incoming L A t) true d (coord u t.1)).toNat =
      A+M*d - neighbor (coord (shift M L u) t.1) t.2 := by
  rw [shift_coord,neighbor_add hL]
  have h : step M (incoming L A t) true d (coord u t.1) =
      ((A+M*d:ℕ):ℤ) - ((neighbor (coord L t.1) t.2 + M*coord u t.1:ℕ):ℤ) := by
    simp [step,orient,incoming]
    ring
  rw [h]
  omega

theorem outgoing_shift (hA : 0 < A) (i : Bool) :
    (step M (outgoing R A i) false d (coord v i)).toNat =
      coord (shift M R v) i - neighbor (A+M*d) i := by
  rw [shift_coord,neighbor_add hA]
  have h : step M (outgoing R A i) false d (coord v i) =
      ((coord R i + M*coord v i:ℕ):ℤ) - ((neighbor A i + M*d:ℕ):ℤ) := by
    simp [step,orient,outgoing]
    ring
  rw [h]
  omega

theorem prime_labels {X : ℕ} (hL : 0 < coord L t.1) (hA : 0 < A)
    (h : genuine M X (incoming L A t) (outgoing R A true) (outgoing R A false)
      (coord u t.1) v.1 v.2 d) :
    ∀ i, let q := label (left S (.free (shift M L u).1 (shift M L u).2) t)
                       (right S (.free (shift M R v).1 (shift M R v).2) t) (A+M*d) i
         q.Prime ∧ X < 2*q ∧ q ≤ 2*X := by
  obtain ⟨hw,hy,hz⟩ := h
  unfold Strong at hw hy hz
  rw [incoming_shift (u := u) hL] at hw
  rw [show v.1 = coord v true from rfl,outgoing_shift (v := v) hA true] at hy
  rw [show v.2 = coord v false from rfl,outgoing_shift (v := v) hA false] at hz
  rintro ⟨i,l⟩
  cases i
  · exact hw
  · cases l
    · exact hz
    · exact hy
/-- A stronger form of one slot of the bridge. The start of the
progression and the stronger exponent 7 are retained explicitly. -/
def Supply (S : Segment) (s j : ℕ) (C : ℕ → ℤ) (v₀ : ℕ → ℕ)
    (t : Row.Slot) (A : ℕ) (L R : Duo) : Prop :=
  ∃ W : Finset ℕ, SizeBudget.length S s j ≤ W.card*(advance j)^7 ∧ ∀ w ∈ W,
    InLine (baseModulus S (2^s) j) (SizeBudget.length S s j) (A:ℤ) w ∧ 0 < w ∧
    (w:ℤ) ≡ C (slot t) [ZMOD (baseModulus S (2^s) j:ℤ)] ∧
    (∀ i, Joint.Sift S s j v₀ (neighbor w i)) ∧
    ∀ i, let q := label (left S (.free L.1 L.2) t) (right S (.free R.1 R.2) t) w i
         q.Prime ∧ scale (advance j) < 2*q ∧ q ≤ 2*scale (advance j)

theorem center_class {r : ℤ} (he : (A:ℤ) ≡ r [ZMOD (M:ℤ)]) :
    ((A+M*d:ℕ):ℤ) ≡ r [ZMOD (M:ℤ)] := by
  rw [Int.natCast_add,Int.natCast_mul]
  apply Int.ModEq.trans _ he
  rw [Int.modEq_iff_dvd]
  exact ⟨-(d:ℤ),by ring⟩

theorem to_supply (st : Stage S s j) (v₀ : ℕ → ℕ)
    (hw : Windows S s j C L R B) {U : Finset ℕ} (hU : U ⊆ range (SizeBudget.length S s j))
    (hn : (SizeBudget.length S s j) ≤ U.card*(advance j)^7)
    (hu : ∀ d ∈ U, (∀ i, Joint.Sift S s j v₀ (neighbor (B t+(baseModulus S (2^s) j)*d) i)) ∧
      genuine (baseModulus S (2^s) j) (scale (advance j)) (incoming L (B t) t) (outgoing R (B t) true) (outgoing R (B t) false)
        (coord u t.1) v.1 v.2 d) :
    Supply S s j C v₀ t (B t) (shift (baseModulus S (2^s) j) L u) (shift (baseModulus S (2^s) j) R v) := by
  let f := fun d => B t+(baseModulus S (2^s) j)*d
  have hf : Function.Injective f := by
    intro x y hxy
    exact Nat.eq_of_mul_eq_mul_left (SizeBudget.base_pos st.fits) (Nat.add_left_cancel hxy)
  refine ⟨U.image f,?_,?_⟩
  · rw [card_image_of_injOn hf.injOn]
    exact hn
  · intro w hh
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hh
    exact ⟨on_line (mem_range.mp (hU hd)),Nat.add_pos_left (hw.center_pos t) _,
      center_class (hw.fixed t),(hu d hd).1,
      prime_labels (u := u) (v := v) (hw.left_pos t.1) (hw.center_pos t) (hu d hd).2⟩
def fill (i : Bool) (x d : ℕ) : Duo := if i then (x,d) else (d,x)

theorem fill_coord (i : Bool) (u : Duo) : fill i (coord u i) (coord u (!i)) = u := by
  cases i <;> rfl

def extend (M N : ℕ) (i : Bool) (L R : Duo) (E : Finset Triple) : Finset (Duo × Duo) :=
  (E ×ˢ range N).image fun p => (shift M L (fill i p.1.1 p.2),shift M R p.1.2)

theorem extend_card (M N : ℕ) (i : Bool) (L R : Duo) (E : Finset Triple) :
    (extend M N i L R E).card ≤ E.card*N := by
  apply card_image_le.trans
  rw [card_product,card_range]

theorem extend_mem {E : Finset Triple} (i : Bool) (hu : ∀ k, coord u k < N)
    (hE : (coord u i,v.1,v.2) ∈ E) : (shift M L u,shift M R v) ∈ extend M N i L R E := by
  refine mem_image.mpr ⟨((coord u i,v.1,v.2),coord u (!i)),
    mem_product.mpr ⟨hE,mem_range.mpr (hu _)⟩,?_⟩
  change (shift M L (fill i (coord u i) (coord u (!i))),shift M R v) = _
  rw [fill_coord]

/-- A fixed slot depends on just one coordinate of the left pair.
The other coordinate accounts for the additional factor N. -/
theorem physical_slot (st : Stage S s j) (hd : Distribution S s j) (v₀ : ℕ → ℕ)
    (hw : Windows S s j C L R B) (t : Row.Slot) :
    ∃ E : Finset (Duo × Duo), E.card*(advance j)^244 ≤ 3*(SizeBudget.length S s j)^4 ∧ ∀ l r,
      Joint.Lines S s j L l → Joint.Lines S s j R r → (l,r) ∉ E →
        Supply S s j C v₀ t (B t) l r := by
  obtain ⟨E,hc,he⟩ := slot_supply st hd v₀ (hw.center_pos t)
    (hw.first t) (hw.last t true) (hw.last t false)
  refine ⟨extend (baseModulus S (2^s) j) (SizeBudget.length S s j) t.1 L R E,?_,?_⟩
  · calc
      _ ≤ (E.card*(SizeBudget.length S s j))*(advance j)^244 := Nat.mul_le_mul_right _ (extend_card ..)
      _ = (E.card*(advance j)^244)*(SizeBudget.length S s j) := by rw [Nat.mul_right_comm]
      _ ≤ (3*(SizeBudget.length S s j)^3)*(SizeBudget.length S s j) := Nat.mul_le_mul_right _ hc
      _ = _ := by rw [Nat.mul_assoc,← pow_succ]
  · intro l r hl hr hn
    obtain ⟨x,hx,rfl⟩ := offsets hl
    obtain ⟨y,hy,rfl⟩ := offsets hr
    have hn' : (coord x t.1,y.1,y.2) ∉ E :=
      fun h => hn (extend_mem (v := y) t.1 hx h)
    obtain ⟨U,hu,hcard,hs⟩ := he (coord x t.1) y.1 y.2 (hx _) (hy true) (hy false) hn'
    exact to_supply (u := x) (v := y) st v₀ hw hu hcard hs
end
end GN06.JointFree

end

-- JointFree.lean
section
/-!
Combine the four middle slots of a joint. The exceptional set lives
on the physical endpoint pairs, so restricting to arbitrary subtables
cannot increase its absolute size.
-/

namespace GN06.JointFree

open GN06.Segments GN06.Ordinary GN06.ColumnGraph GN06.ColumnGraph.Concrete Finset

noncomputable section
open scoped Classical

variable {S : Segment} {s j k e N : ℕ} {C : ℕ → ℤ} {L R : Duo}
  {B : Row.Slot → ℕ} {v : ℕ → ℕ}


theorem absorb (hk : 12 ≤ k) (he : e*k^244 ≤ 12*N^4) : e*k^243 ≤ N^4 := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 12)
  apply le_trans _ he
  rw [Nat.mul_comm 12,pow_succ k 243,← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hk

theorem four_slots (st : Stage S s j) (hd : Distribution S s j) (v : ℕ → ℕ)
    (hw : Windows S s j C L R B) :
    ∃ E : Finset (Duo × Duo), E.card*(advance j)^243 ≤ (SizeBudget.length S s j)^4 ∧ ∀ l r,
      Joint.Lines S s j L l → Joint.Lines S s j R r → (l,r) ∉ E →
        ∀ t, Supply S s j C v t (B t) l r := by
  choose E hc he using physical_slot st hd v hw
  refine ⟨univ.biUnion E,?_,?_⟩
  · apply absorb ((by decide : 12 ≤ 6002).trans st.pair_width)
    calc
      _ ≤ (∑ t, (E t).card)*(advance j)^244 := Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ ∑ _t : Row.Slot, 3*(SizeBudget.length S s j)^4 := by
        rw [sum_mul]
        exact sum_le_sum (fun t _ => hc t)
      _ = 12*(SizeBudget.length S s j)^4 := by
        rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,Fintype.card_prod,
          Fintype.card_bool,← Nat.mul_assoc]
  · intro l r hl hr hn t
    exact he t l r hl hr (fun h => hn (mem_biUnion.mpr ⟨t,mem_univ t,h⟩))

theorem bridge (st : Stage S s j) (hs : ∀ t, Supply S s j C v t (B t) L R) :
    Joint.Bridge S s j C v (.free L.1 L.2) (.free R.1 R.2) := by
  intro t
  obtain ⟨W,hc,hw⟩ := hs t
  exact ⟨B t,W,hc.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right st.large.pos (by decide : 7 ≤ 20))),hw⟩

theorem subtables (h : Joint.Consecutive S s j C v L R)
    {U V : Finset Duo} (hu : ∀ u ∈ U, Joint.Lines S s j L u)
    (hv : ∀ v ∈ V, Joint.Lines S s j R v) :
    ((U ×ˢ V).filter fun p =>
      ¬ Joint.Bridge S s j C v (.free p.1.1 p.1.2) (.free p.2.1 p.2.2)).card * (advance j)^200 ≤ (SizeBudget.length S s j)^4 := by
  obtain ⟨E,hc,he⟩ := h
  apply le_trans _ hc
  apply Nat.mul_le_mul_right
  apply card_le_card
  rintro ⟨u,w⟩ hp
  obtain ⟨hm,hn⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp hm
  by_contra hne
  exact hn (he u w (hu u h₁) (hv w h₂) hne)

end
end GN06.JointFree
namespace GN06.ColumnGraph.Concrete.Stage

open GN06.Segments GN06.Ordinary GN06.JointFree

theorem free_free {S : Segment} {s j : ℕ} {C : ℕ → ℤ} {L R : Duo} {B : Row.Slot → ℕ}
    (st : Stage S s j) (hd : Distribution S s j) (v : ℕ → ℕ)
    (hw : Windows S s j C L R B) : Joint.Consecutive S s j C v L R := by
  obtain ⟨E,hc,he⟩ := four_slots st hd v hw
  exact ⟨E,(Nat.mul_le_mul_left _ (Nat.pow_le_pow_right st.large.pos
    (by decide : 200 ≤ 243))).trans hc,fun l r hl hr hn => JointFree.bridge st (he l r hl hr hn)⟩

end GN06.ColumnGraph.Concrete.Stage

end
