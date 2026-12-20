import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.OrdinaryTrim
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ColumnCRT

/-!
Local input for the ordinary list selection. The fixed classes are those
used on the original column. Only primes outside the modulus need to be
screened on the new pairs and at the two neighbors of each middle center.
-/

namespace GN06.OrdinaryCRT

open GN06.ColumnCRT GN06.Segments GN06.ReuseRows GN06.Ordinary GN06.Obstruction
open GN06.GridStep GN06.ReuseBridge GN06.Intersections GN06.GridBatch Finset

noncomputable section
open scoped Classical

variable {S : Segment} {d j q w lower : ℕ} {ρ : ℤ} {C : ℕ → ℤ} {L R : Row} {t : Row.Slot}

theorem target_dvd (h : Classes S d j ρ C) (hs : S.Fits d j)
    (hz : 5 ≤ cut d j) (hR : RowClass S d j ρ R) (i : Row.Edge)
    (hq : q.Prime) (h5 : q ≤ 5) :
    (q:ℤ) ∣ (prior q:ℤ) + Row.target S R i := by
  rcases hR.target hs (small_mem S hz hq h5) i with he | he
  · exact (he.add_left _).dvd_iff.mpr (h.shift.entry_small hs hq h5 _)
  · exact (he.add_left _).dvd_iff.mpr (by simp)

abbrev left (S : Segment) (L : Row) (t : Row.Slot) : Ends := fun i => Row.source S L (i,t)
abbrev right (S : Segment) (R : Row) (t : Row.Slot) : Ends := fun i => Row.target S R (i,t)

theorem target_data (h : Classes S d j ρ C) (hs : S.Fits d j)
    (hz : 5 ≤ cut d j) (hR : RowClass S d j ρ R) (t : Row.Slot) :
    (∀ l, right S R t l % 2 = 1) ∧ right S R t true ≠ right S R t false + 2 := by
  have one (l : Bool) : 2 ∣ 1 + right S R t l := by
    rw [←Int.natCast_dvd_natCast, Int.natCast_add]
    exact target_dvd h hs hz hR (l,t) Nat.prime_two (by decide)
  have three (l : Bool) : 3 ∣ 0 + right S R t l := by
    rw [←Int.natCast_dvd_natCast, Int.natCast_add]
    exact target_dvd h hs hz hR (l,t) Nat.prime_three (by decide)
  refine ⟨fun l => ?_,?_⟩
  · have := one l
    omega
  · have := three true
    have := three false
    omega

/-- The lower bound on a natural difference forces the required order.
At p = 3 both kinds of sources are nonzero modulo p and hence positive. -/
theorem candidate {P : Layout} {U : Finset ℤ}
    (h : Classes S d j ρ C) (hs : S.Fits d j) (hz : 5 ≤ cut d j)
    (hp : Translate.Bounds.Protected d j (baseModulus S d j) prior P.value U)
    (hL : RowClass S d j ρ L) (hR : RowClass S d j ρ R)
    (hw : (w:ℤ) ≡ C (slot t) [ZMOD (baseModulus S d j:ℤ)])
    (hl : 0 < lower)
    (hhigh : ∀ i, (label (left S L t) (right S R t) w i).Prime ∧
      lower ≤ label (left S L t) (right S R t) w i ∧
      label (left S L t) (right S R t) w i ≤ 2*scale (advance j))
    (hsift : ∀ i, ∀ q ≤ cut d (advance j), q.Prime → ¬ q ∣ baseModulus S d j →
      ¬ q ∣ P.value q + src (left S L t) w i) :
    Candidate lower (left S L t) (right S R t) w ∧
      Ordinary.Local P d (advance j) (left S L t) (right S R t) w := by
  have hb (l : Bool) : left S L t l < w :=
    Nat.lt_of_sub_pos (lt_of_lt_of_le hl (hhigh (false,l)).2.1)
  have ha (l : Bool) : neighbor w l < right S R t l :=
    Nat.lt_of_sub_pos (lt_of_lt_of_le hl (hhigh (true,l)).2.1)
  have fixed (l : Bool) := (h.slot_data hs hz hL hR (l,t) hw (hb l) (ha l)).2.2 3
    (small_mem S hz Nat.prime_three (by decide))
  have screened (l : Bool) := h.sifted_slot hs hz hp hL hR (l,t) hw (hb l) (ha l)
    (fun q hq hpr hn => ⟨hsift (false,l) q hq hpr hn,hsift (true,l) q hq hpr hn⟩)
  refine ⟨⟨choose_odd hz (h.parity _) hw,hb,ha,fun i => ⟨(hhigh i).1,(hhigh i).2.1⟩⟩,
    fun i => (hhigh i).2.2,?_,?_⟩
  · rintro ⟨_|_,l⟩
    · change 0 < Row.source S L (l,t)
      have hh := (fixed l).1
      change ¬ 3 ∣ 0 + Row.source S L (l,t) at hh
      omega
    · change 0 < neighbor w l
      have hh := (fixed l).2
      change ¬ 3 ∣ 0 + neighbor w l at hh
      omega
  · rintro ⟨_|_,l⟩ q hq hpr
    · exact (screened l q hq hpr).1
    · exact (screened l q hq hpr).2

variable {s i N δ : ℕ} {G : Grid S s} {I : Finset ℕ}
  {X : ℕ → Translate.Supply.Anchor s} {Y : ℕ → ℤ}
  {value : ℕ → ℕ} {reserve : Finset ℤ}
  {Z : ℕ → Finset Duo}

def screened (S : Segment) (d j : ℕ) (value : ℕ → ℕ) (u : ℕ) : Prop :=
  ∀ q ≤ cut d (advance j), q.Prime → ¬ q ∣ baseModulus S d j → ¬ q ∣ value q + u

/-- A coordinate window of diameter below both the prime threshold
and M*N. The two coordinates may use different windows. -/
structure Pairs (S : Segment) (d j N : ℕ) (ρ : ℤ) (value : ℕ → ℕ) (Z : Finset Duo) : Prop where
  widths : ∀ l, ∃ a : ℕ, ∀ x ∈ Z, a ≤ coord x l ∧
    coord x l < a + baseModulus S d j * N ∧ coord x l < a + (scale (advance j)/2+1) ∧
    coord x l < (4*copies (advance j))*(scale (advance j)/2+1)
  fixed : ∀ x ∈ Z, RowClass S d j ρ (.free x.1 x.2)
  sift : ∀ x ∈ Z, ∀ u ∈ states x, screened S d j value u

/-- Count the different representatives of one residue class in a
bounded interval, including intervals with a shifted lower end. -/
theorem progression_card {A : Finset ℕ} {M a : ℕ} {r : ℤ}
    (hm : 0 < M) (hA : ∀ x ∈ A, a ≤ x ∧ x < a + M*N ∧ (x:ℤ) ≡ r [ZMOD (M:ℤ)]) :
    A.card ≤ N := by
  rw [←card_range N]
  apply card_le_card_of_injOn (fun x => (x-a)/M)
  · intro x hx
    obtain ⟨h₀,h,_⟩ := hA x hx
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr (by rw [Nat.mul_comm]; omega))
  · intro x hx y hy h
    obtain ⟨hx',_,hr⟩ := hA x hx
    obtain ⟨hy',_,hr'⟩ := hA y hy
    have he := (hr.sub_right (a:ℤ)).trans (hr'.sub_right (a:ℤ)).symm
    rw [←Int.natCast_sub hx',←Int.natCast_sub hy',Int.natCast_modEq_iff] at he
    change (x-a) % M = (y-a) % M at he
    change (x-a)/M = (y-a)/M at h
    have ht := Nat.mod_add_div (x-a) M
    rw [he,h,Nat.mod_add_div] at ht
    omega

theorem Pairs.pool {A : Finset Duo} (h : Pairs S d j N ρ value A)
    (hs : S.Fits d j) (hz : 5 ≤ cut d j) :
    PairPool (4*copies (advance j)) (scale (advance j)/2+1) N A := by
  constructor
  · intro l
    obtain ⟨a,ha⟩ := h.widths l
    apply progression_card (a := a) (r := oddPart S d j)
      (Nat.zero_lt_of_lt (base_pos hs hz))
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact ⟨(ha x hx).1,(ha x hx).2.1,h.fixed x hx l⟩
  · intro l x hx y hy
    obtain ⟨a,ha⟩ := h.widths l
    exact lt_of_lt_of_le (ha x hx).2.2.1 (Nat.add_le_add_right (ha y hy).1 _)
  · intro x hx l
    obtain ⟨_,ha⟩ := h.widths l
    have hm := (free_data hs hz).1
    exact ⟨choose_odd hz (by omega) (h.fixed x hx l),(ha x hx).2.2.2⟩

/-- A list for one slot only has to supply the prescribed class of its
center, the two new sieve tests, and primality and size at the four occurrences.
The input never asks that previous sources be checked again. -/
structure Centers (S : Segment) (d j : ℕ) (C : ℕ → ℤ) (value : ℕ → ℕ)
    (L R : Row) (t : Row.Slot) (A : Finset ℕ) : Prop where
  short : ∀ w ∈ A, ∀ z ∈ A, w < z + (scale (advance j)/2+1)
  fixed : ∀ w ∈ A, (w:ℤ) ≡ C (slot t) [ZMOD (baseModulus S d j:ℤ)]
  sift : ∀ w ∈ A, ∀ l, screened S d j value (neighbor w l)
  prime : ∀ w ∈ A, ∀ i,
    let p := label (left S L t) (right S R t) w i
    p.Prime ∧ scale (advance j) < 2*p ∧ p ≤ 2*scale (advance j)

theorem Centers.pool {P : Layout} {A : Finset ℕ}
    (h : Centers S d j C P.value L R t A) (hc : Classes S d j ρ C)
    (hs : S.Fits d j) (hz : 5 ≤ cut d j)
    (hp : Translate.Bounds.Protected d j (baseModulus S d j) prior P.value reserve)
    (hL : RowClass S d j ρ L) (hR : RowClass S d j ρ R)
    (hsift : ∀ l, screened S d j P.value (left S L t l))
    (hbound : ∀ l, right S R t l ≤ (4*copies (advance j))*(scale (advance j)/2+1)) :
    Pool (4*copies (advance j)) (scale (advance j)/2+1) (left S L t) (right S R t) A ∧
    ∀ w ∈ A, Ordinary.Local P d (advance j) (left S L t) (right S R t) w := by
  have ht := target_data hc hs hz hR t
  have good (w : ℕ) (hw : w ∈ A) :=
    candidate (P := P) (t := t) hc hs hz hp hL hR (h.fixed w hw)
      (Nat.succ_pos (scale (advance j)/2)) (fun i => by
        obtain ⟨hp,hl,hu⟩ := h.prime w hw i
        exact ⟨hp,by omega,hu⟩) (fun i => by
          rcases i with ⟨_|_,l⟩
          · exact hsift l
          · exact h.sift w hw l)
  exact ⟨⟨fun l => ⟨hbound l,ht.1 l⟩,ht.2,h.short,fun w hw => (good w hw).1⟩,
    fun w hw => (good w hw).2⟩

theorem order {x y : Duo}
    (hs : S.Fits d j) (hz : 5 ≤ cut d j)
    (hx : RowClass S d j ρ (.free x.1 x.2)) (hy : RowClass S d j ρ (.free y.1 y.2))
    (ho : x.1 < x.2 ∧ x.2 < y.1 ∧ y.1 < y.2) :
    1 < x.1 ∧ x.1+2 < x.2 ∧ x.2+3 < y.1 ∧ y.1+2 < y.2 := by
  have hx' := ColumnCRT.free_ends hs hz hx
  have hy' := ColumnCRT.free_ends hs hz hy
  omega

theorem input_le (hs : S.Fits d j) (l : Bool) :
    Row.pick S.input₁ S.input₂ l ≤ Layout.bound j := by
  obtain ⟨_,_,h₁,h₂,h₃,_,_,hend,_,hl,_⟩ := hs
  have hm : S.output₂+1 ∈ S.block.last := by rw [hend]; simp [pair]
  simp only [Obstruction.Block.last, Obstruction.Block.layer, le_refl, dite_true] at hm
  have hb : S.output₂+1 ≤ Layout.bound j := (hl _ _ hm).2.2
  cases l <;> simp [Row.pick] <;> omega

section Step
variable {B : AnchorBox s} {K : B.ChainFor S} {T : B.Cell K}
  {base : Translate.Supply.Anchor s} {x : Duo}

theorem position (hs : S.Fits (2^s) j) (hz : 5 ≤ cut (2^s) j)
    (hm : B.M = baseModulus S (2^s) j)
    (hB : B.Ready S (advance j)) (hy : base ∈ T.points)
    (hr : Grid.ColumnResidues S s j B.M prior ρ B.c)
    (hc : Translate.Grid.Picked T base j δ ∅ value I X Y)
    (hpairs : ∀ n ∈ freeRows (B.grid K base) (advance j) I, Pairs S (2^s) j N ρ value (Z n))
    (hi : i ≤ copies (advance j))
    (hx : Allowed (freeRows (B.grid K base) (advance j) I) (fun _ => (0,0)) Z i x) :
    let r := gridRow (B.grid K base) j I X Y i x
    RowClass S (2^s) j ρ r ∧ ∀ e : Row.Edge,
      Row.target S r e ≤ (4*copies (advance j))*(scale (advance j)/2+1) := by
  have hg := hB.good (T := T) hy
  dsimp only
  by_cases hw : i ∈ windows I ((B.grid K base).t (advance j)) s (2^s+1)
  · obtain ⟨a,ha,ω,hω,d,hd,he⟩ := mem_windows_iff.mp hw
    have hd' := Nat.le_of_lt_succ hd
    have ht := (hg.spaced hc.subset).rendered hc.chosen.allInterior
      (fun _ => x.1) (fun _ => x.2) (fun _ _ => 0)
    erw [gridRow, ← he, (ht.placed a ha ω hω).2.1 d hd']
    have bound (l : Bool) :
        let z := vertices (diagram S s) K.weights (extendZero (X a)) (Y a) ω (6*d+index l)
        1 ≤ z ∧ z + (Layout.bound j:ℤ) ≤ (↑((4*copies (advance j))*(scale (advance j)/2+1)):ℤ) :=
      hc.screened.size a ha ω hω (6*d+index l)
        (by have := index_lt l; unfold dimension; omega)
    constructor
    · intro l
      have hv := hg.vertex_mod hB.subset (hc.screened.use a ha) (hc.screened.moved a ha)
        ω (6*d+index l) (by have := index_lt l; unfold dimension; omega)
      have hz' := (bound l).1
      rw [pick_pos, Int.toNat_of_nonneg (le_trans (by decide : (0:ℤ) ≤ 1) hz'), ← hm]
      exact hv.trans (hr.copies d hd' _ (index_lt _))
    · intro e
      simp only [copied,Row.target,pick_pos]
      have hcap := (bound e.1).2
      have hn := (bound e.1).1
      have := input_le hs e.2.1
      omega
  · have hf : i ∈ freeRows (B.grid K base) (advance j) I :=
      mem_sdiff.mpr ⟨mem_range.mpr (by omega),hw⟩
    have hlisted := (hx.1 hf).1
    rw [free_gridRow hg hc.subset hc.chosen _ hf]
    exact ⟨(hpairs i hf).fixed x hlisted,fun e =>
      le_of_lt (((hpairs i hf).pool hs hz).valid x hlisted e.1).2⟩

/-- The left source has already been tested, either in its free
list or as an exit reserved by the chosen batch. -/
theorem left_screened (hs : S.Fits (2^s) j)
    (hB : B.Ready S (advance j)) (hy : base ∈ T.points)
    (hr : Grid.ColumnResidues S s j B.M prior ρ B.c)
    (hp : Translate.Bounds.Protected (2^s) j B.M prior value reserve)
    (hc : Translate.Grid.Picked T base j δ ∅ value I X Y)
    (hpairs : ∀ n ∈ freeRows (B.grid K base) (advance j) I, Pairs S (2^s) j N ρ value (Z n))
    (hi : i ∈ (B.grid K base).ordinary (advance j) I)
    (hx : Allowed (freeRows (B.grid K base) (advance j) I) (fun _ => (0,0)) Z i x)
    (e : Row.Edge) :
    screened S (2^s) j value (Row.source S (gridRow (B.grid K base) j I X Y i x) e) := by
  have hg := hB.good (T := T) hy
  have hb := (Row.back_iff (S := S) (L := gridRow (B.grid K base) j I X Y i x) hs).mpr
    ⟨e,rfl⟩
  by_cases hf : i ∈ freeRows (B.grid K base) (advance j) I
  · rw [free_gridRow hg hc.subset hc.chosen _ hf] at hb ⊢
    exact (hpairs i hf).sift x (hx.1 hf).1 _ hb
  · obtain ⟨a,ha,ω,hω,he⟩ := fixed_copy hg hc.subset hc.chosen
      (mem_sdiff.mpr ⟨hi,hf⟩) (fun _ => x)
    change gridRow (B.grid K base) j I X Y i x = _ at he
    rw [he] at hb ⊢
    let P : Layout := ⟨value,∅,0,0,0,0⟩
    have hterm := Grid.Screened.terminal_low (P := P) hc.screened hg hB.subset hr hp hs
    intro q hq hpr _
    exact hterm _ (mem_union_left _ (mem_biUnion.mpr
      ⟨a,ha,back_mem hs hω ((hc.chosen.safe _ ha).interior _ hω) hb⟩)) q hq hpr

end Step

/-- All table conditions are simultaneous. The variables Z and bad are
local to this grid. Fixed prime divisors, positivity, target separation,
and limits on the number of choices of either coordinate are derived. -/
def Raw (G : Grid S s) (j : ℕ) (ρ : ℤ) (C : ℕ → ℤ) (value : ℕ → ℕ)
    (I : Finset ℕ) (X : ℕ → Translate.Supply.Anchor s) (Y : ℕ → ℤ) : Prop :=
  let k := advance j
  let m := copies k
  let M := gridRow G j I X Y
  let T := freeRows G k I
  ∃ (Z : ℕ → Finset Duo) (bad : ℕ → Duo → Finset Duo) (N H D : ℕ),
    (∀ x ∈ Z 0, ∀ y ∈ Z m, x.1 < x.2 ∧ x.2 < y.1 ∧ y.1 < y.2) ∧
    (∀ i ∈ T, Pairs S (2^s) j N ρ value (Z i) ∧ 128*m*N + H + D < (Z i).card) ∧
    (∀ i ∈ T, i+1 ∈ T → ∑ x ∈ Z i, (bad i x).card ≤ D*(H+1)) ∧
    ∀ i ∈ G.ordinary k I, ∀ x y,
      Allowed T (fun _ => (0,0)) Z i x → Allowed T (fun _ => (0,0)) Z (i+1) y →
      (i ∈ T → i+1 ∈ T → y ∉ bad i x) → ∀ t : Row.Slot,
      ∃ A : Finset ℕ, Centers S (2^s) j C value (M i x) (M (i+1) y) t A ∧
        256*m < A.card

variable {B : AnchorBox s} {K : B.ChainFor S} {T : B.Cell K}
  {base : Translate.Supply.Anchor s}

/-- Reduction to the finite greedy selection, before trimming the
exceptional pairs. The extra set in the simultaneous sieve can be empty. -/
theorem Raw.data (h : Raw (B.grid K base) j ρ C value I X Y)
    (hs : S.Fits (2^s) j) (hz : 5 ≤ cut (2^s) j)
    (hm : B.M = baseModulus S (2^s) j)
    (hB : B.Ready S (advance j)) (hy : base ∈ T.points)
    (hC : Classes S (2^s) j ρ C) (hfixed : InClass B.M B.c (column s ρ C))
    (hp : Translate.Bounds.Protected (2^s) j B.M prior value reserve)
    (hc : Translate.Grid.Picked T base j δ ∅ value I X Y) :
    Ordinary.Data (B.grid K base) j value I X Y := by
  let P : Layout := ⟨value,∅,0,0,0,0⟩
  have hg := hB.good (T := T) hy
  have hr : Grid.ColumnResidues S s j B.M prior ρ B.c := by
    rw [hm] at hfixed ⊢
    exact hC.residues hs hz hfixed
  have hp' : Translate.Bounds.Protected (2^s) j (baseModulus S (2^s) j) prior value reserve :=
    hm ▸ hp
  obtain ⟨Z,bad,N,H,D,ho,hZ,hbad,hmid⟩ := h
  obtain ⟨h₀,hm'⟩ := Ordinary.free_ends hg hc.subset
  have hpair := fun i hi => (hZ i hi).1
  apply Ordinary.Data.of_sparse (P := P) rfl _ _ hbad
    (N := N) (H := H) (D := D)
  · intro i hi x y hx hyy hxy t
    have hi' : i < copies (advance j) := mem_range.mp (mem_sdiff.mp hi).1
    have hL := position hs hz hm hB hy hr hc hpair hi'.le hx
    have hR := position hs hz hm hB hy hr hc hpair hi' hyy
    obtain ⟨A,hA,hsize⟩ := hmid i hi x y hx hyy hxy t
    have hl := fun l => left_screened hs hB hy hr hp hc hpair hi hx (l,t)
    have hu := fun l => hR.2 (l,t)
    have ok := hA.pool (P := P) hC hs hz hp' hL.1 hR.1 hl hu
    exact ⟨A,ok.1,ok.2,hsize⟩
  · intro x hx y hy _ _
    have ha := (hpair _ h₀).fixed x hx
    have hb := (hpair _ hm').fixed y hy
    obtain ⟨h₁,h₂,h₃,h₄⟩ := order hs hz ha hb (ho x hx y hy)
    exact hC.low_of_sift (P := withEnds P x y) hs hz hp' ha hb h₁ h₂ h₃ h₄
      ((hpair _ hm').sift y hy)
  · exact fun i hi => ⟨(hpair i hi).pool hs hz,(hZ i hi).2⟩

end
end GN06.OrdinaryCRT
