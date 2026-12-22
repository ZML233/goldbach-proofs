import Conjectures.TriangleLogSaving.Jz11.Local

namespace Switch29
open Finset
open Puncture (I fits)
open TLS02 (D)

-- The separation set of one pair cannot be covered by that of another
-- pair, even after a deletion. Overlapping pairs give T and disjoint
-- pairs give Q.
lemma separate {x y z : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (ne : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) (w e : ℕ) :
    ∃ i ∈ I, i ≠ e ∧ (x ∈ R i ↔ y ∉ R i) ∧ (z ∈ R i ↔ w ∈ R i) := by
  by_contra bad
  have diff (i) (h : Single x y e i) : z ∈ R i ↔ w ∉ R i := by
    have h1 := h.2.2
    have sx : x ∈ R i ↔ y ∉ R i := by
      by_cases a : x ∈ R i <;> by_cases b : y ∈ R i
      · have q : R i ∩ {x,y} = {x,y} := inter_eq_right.mpr
          (insert_subset a (singleton_subset_iff.mpr b))
        simp [q,ne] at h1
      · exact iff_of_true a b
      · exact iff_of_false a (not_not.mpr b)
      · have q : R i ∩ {x,y} = ∅ := by
          ext t
          simp only [mem_inter,mem_insert,mem_singleton,notMem_empty,iff_false]
          rintro ⟨t',rfl|rfl⟩
          · exact a t'
          · exact b t'
        simp [q] at h1
    have q : ¬(z ∈ R i ↔ w ∈ R i) := fun p => bad ⟨i,h.1,h.2.1,sx,p⟩
    tauto
  have f (i) (a : Single x y e i) (j) (b : Single x y e j) : fits z (R i) (R j) := by
    have u := diff i a
    have v := diff j b
    constructor
    · intro hd
      by_contra hn
      have p := mt mem_union.mpr hn
      exact disjoint_left.mp hd (show w ∈ R i by tauto) (show w ∈ R j by tauto)
    · intro sub
      have s : w ∈ R i → w ∈ R j := @sub w
      tauto
  have q := pair_transfer hx hy hz ne f
  simp [zx,zy] at q

lemma test3 (x) (hx : x ∈ D) (y) (hy : y ∈ D) (z) (hz : z ∈ D)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card := by
  obtain ⟨i,hi,_,a,b⟩ := separate hx hy hz xy xz.symm yz.symm y 175
  obtain ⟨j,hj,ji,c,d⟩ := separate hx hy hz xy xz.symm yz.symm y i
  exact one_lt_card_iff.mpr ⟨R j,R i,mem_filter.mpr ⟨mem_image_of_mem _ hj,c,by tauto⟩,
    mem_filter.mpr ⟨mem_image_of_mem _ hi,a,by tauto⟩,mt (distinct hj hi) ji⟩

def isolated (W E : Finset ℕ) :=
  W.filter fun x => ∃ U ∈ H.erase E, W ∩ U = {x} ∨ W \ U = {x}

lemma isolate_pair {W : Finset ℕ} (hs : W ⊆ D) (hn : W.card = 4)
    {x y} (hx : x ∈ W) (hy : y ∈ W) (ne : x ≠ y) {e : ℕ} (he : e ∈ I) :
    x ∈ isolated W (R e) ∨ y ∈ isolated W (R e) := by
  have s : ({x,y} : Finset ℕ) ⊆ W := insert_subset hx (singleton_subset_iff.mpr hy)
  have n : (W \ {x,y}).card = 2 := by rw [card_sdiff_of_subset s,hn]; simp [ne]
  obtain ⟨z,w,_,r⟩ := card_eq_two.mp n
  have hz := mem_sdiff.mp (show z ∈ W \ {x,y} by rw [r]; simp)
  have zx : z ≠ x := fun a => hz.2 (mem_insert.mpr (.inl a))
  have zy : z ≠ y := fun a => hz.2 (mem_insert.mpr (.inr (mem_singleton.mpr a)))
  obtain ⟨i,hi,ie,a,b⟩ := separate (hs hx) (hs hy) (hs hz.1) ne zx zy w e
  have p : R i ∈ H.erase (R e) := mem_erase.mpr ⟨mt (distinct hi he) ie,mem_image_of_mem _ hi⟩
  have desc (t) : t ∈ W ↔ t = x ∨ t = y ∨ t = z ∨ t = w := by
    have q := congrArg (fun F : Finset ℕ => t ∈ F) r
    simp only [mem_sdiff,mem_insert,mem_singleton] at q
    grind
  by_cases u : x ∈ R i <;> by_cases v : z ∈ R i
  · right
    refine mem_filter.mpr ⟨hy,R i,p,.inr ?_⟩
    ext t
    rw [mem_sdiff,mem_singleton,desc]
    grind
  · left
    refine mem_filter.mpr ⟨hx,R i,p,.inl ?_⟩
    ext t
    rw [mem_inter,mem_singleton,desc]
    grind
  · left
    refine mem_filter.mpr ⟨hx,R i,p,.inr ?_⟩
    ext t
    rw [mem_sdiff,mem_singleton,desc]
    grind
  · right
    refine mem_filter.mpr ⟨hy,R i,p,.inl ?_⟩
    ext t
    rw [mem_inter,mem_singleton,desc]
    grind

lemma test4 (W : Finset ℕ) (hs : W ∈ D.powerset) (hn : W.card = 4)
    (E) (he : E ∈ H) : 3 ≤ (isolated W E).card := by
  obtain ⟨e,ei,rfl⟩ := mem_image.mp he
  have s : isolated W (R e) ⊆ W := filter_subset _ _
  by_contra! h
  have c : 1 < (W \ isolated W (R e)).card := by rw [card_sdiff_of_subset s]; omega
  obtain ⟨x,y,hx,hy,ne⟩ := one_lt_card_iff.mp c
  obtain ⟨u,a⟩ := mem_sdiff.mp hx
  obtain ⟨v,b⟩ := mem_sdiff.mp hy
  have result := isolate_pair (e:=e) (x:=x) (y:=y) (mem_powerset.mp hs) hn u v ne ei
  rcases result with q|q
  · exact a q
  exact b q

end Switch29
