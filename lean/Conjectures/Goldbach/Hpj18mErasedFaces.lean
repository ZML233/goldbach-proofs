import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

open Finset
open scoped BigOperators

namespace Conjectures.Goldbach
namespace ErasedFacesProof

private def bits (k i : ℕ) : ℕ :=
  ((range k).filter (fun j => i.testBit j = true)).card

private def score (k m : ℕ) : ℕ := ∑ i ∈ range m, 2^(bits k i)

private theorem bits_shift (k i : ℕ) :
    bits (k+1) i = bits k (i/2) + (if i % 2 = 1 then 1 else 0) := by
  unfold bits
  rw [range_add_one', filter_insert, filter_map]
  simp only [Function.comp_apply, Nat.testBit_zero, decide_eq_true_eq]
  split
  · rw [card_insert_of_notMem (by simp), card_map]
    change ((range k).filter (fun j => i.testBit (j+1) = true)).card + 1 = _
    simp only [Nat.testBit_add_one]
  · rw [card_map, Nat.add_zero]
    change ((range k).filter (fun j => i.testBit (j+1) = true)).card = _
    simp only [Nat.testBit_add_one]

private theorem weight_even (k i : ℕ) : 2^(bits (k+1) (2*i)) = 2^(bits k i) := by
  rw [bits_shift]
  have h : (2*i)/2 = i := by omega
  simp [h]

private theorem weight_odd (k i : ℕ) : 2^(bits (k+1) (2*i+1)) = 2*(2^(bits k i)) := by
  rw [bits_shift]
  have h : (2*i+1)/2 = i := by omega
  have h' : (2*i+1) % 2 = 1 := by omega
  rw [h,h',ite_eq_left rfl,pow_succ,Nat.mul_comm]

private theorem score_succ (k m : ℕ) : score k (m+1) = score k m + 2^bits k m := by
  simp [score, Finset.sum_range_succ]

private theorem score_even (k m : ℕ) : score (k+1) (2*m) = 3*score k m := by
  induction m with
  | zero => simp [score]
  | succ m ih =>
    have h : 2*(m+1) = 2*m+1+1 := by omega
    rw [h, score_succ, score_succ, ih, weight_odd, weight_even, score_succ]
    omega

private theorem score_odd (k m : ℕ) :
    score (k+1) (2*m+1) = 2*score k m + score k (m+1) := by
  rw [score_succ, score_even, weight_even, score_succ]
  omega

private theorem score_rec (k m : ℕ) :
    score (k+1) m = score k ((m+1)/2) + 2*score k (m/2) := by
  rcases show m = 2*(m/2) ∨ m = 2*(m/2)+1 by omega with h|h
  · have u : (m+1)/2 = m/2 := by omega
    rw [u]
    conv_lhs => rw [h, score_even]
    omega
  · have u : (m+1)/2 = m/2+1 := by omega
    rw [u]
    conv_lhs => rw [h, score_odd]
    omega

private theorem score_stable (k m : ℕ) (hm : m ≤ 2^k) :
    score (k+1) m = score k m := by
  unfold score
  apply Finset.sum_congr rfl
  intro i hi
  have ht := Nat.testBit_lt_two_pow (x := i) (i := k) (lt_of_lt_of_le (mem_range.mp hi) hm)
  unfold bits
  rw [range_add_one, filter_insert]
  simp [ht]

private theorem score_mono (k : ℕ) : Monotone (score k) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

private theorem score_zero (k : ℕ) : score k 0 = 0 := by simp [score]

private theorem score_zero_dim (m : ℕ) : score 0 m = m := by simp [score,bits]; rfl

private theorem score_fuse (k a b : ℕ) (hab : b ≤ a) (hm : a+b ≤ 2^k) :
    score k a + 2*score k b ≤ score k (a+b) := by
  induction k generalizing a b with
  | zero => simp [score_zero_dim]; simp at hm; omega
  | succ k ih =>
    rw [pow_succ] at hm
    obtain ⟨x,hx|hx⟩ : ∃ x, a = 2*x ∨ a = 2*x+1 :=
      ⟨a/2, by omega⟩
    · obtain ⟨y,hy|hy⟩ : ∃ y, b = 2*y ∨ b = 2*y+1 :=
        ⟨b/2, by omega⟩
      · have h := ih x y (by omega) (by omega)
        rw [hx, hy, show 2*x+2*y = 2*(x+y) by omega, score_even, score_even, score_even]
        omega
      · have h := ih x y (by omega) (by omega)
        have h' := ih x (y+1) (by omega) (by omega)
        rw [hx, hy, show 2*x+(2*y+1) = 2*(x+y)+1 by omega, score_even, score_odd, score_odd]
        rw [show x+y+1 = x+(y+1) by omega]
        omega
    · obtain ⟨y,hy|hy⟩ : ∃ y, b = 2*y ∨ b = 2*y+1 :=
        ⟨b/2, by omega⟩
      · have h := ih x y (by omega) (by omega)
        have h' := ih (x+1) y (by omega) (by omega)
        rw [hx, hy, show 2*x+1+2*y = 2*(x+y)+1 by omega, score_odd, score_even, score_odd]
        rw [show x+y+1 = x+1+y by omega]
        omega
      · rw [hx, hy, show (2*x+1)+(2*y+1) = 2*(x+y+1) by omega,
            score_odd, score_odd, score_even]
        by_cases he : x = y
        · subst y
          have h := score_stable k (2*x+1) (by omega)
          rw [score_odd] at h
          rw [show x+x+1 = 2*x+1 by omega, ← h]
          omega
        · have h := ih (x+1) y (by omega) (by omega)
          have h' := ih x (y+1) (by omega) (by omega)
          rw [show x+1+y = x+y+1 by omega] at h
          rw [show x+(y+1) = x+y+1 by omega] at h'
          have h'' := (ih x y (by omega) (by omega)).trans (score_mono k (by omega : x+y ≤ x+y+1))
          omega

private abbrev Vertex := Finset ℕ
private abbrev Pair := Vertex × Vertex

private def cube (k : ℕ) : Finset Vertex := (range k).powerset

private def faces (k : ℕ) : Finset Pair :=
  (cube k ×ˢ cube k).filter (fun z => z.1 ⊆ z.2)

private def face (k : ℕ) (z : Pair) : Finset Vertex :=
  (cube k).filter (fun x => z.1 ⊆ x ∧ x ⊆ z.2)

private def good (k : ℕ) (E : Finset Vertex) : Finset Pair :=
  (faces k).filter (fun z => face k z ⊆ E)

private def count (k : ℕ) (E : Finset Vertex) : ℕ := (good k E).card

private theorem mem_cube {k : ℕ} {x : Vertex} : x ∈ cube k ↔ x ⊆ range k := by
  exact mem_powerset

private theorem cube_card (k : ℕ) : (cube k).card = 2^k := by
  simp [cube,card_powerset]

private theorem mem_good {k : ℕ} {E : Finset Vertex} {z : Pair} :
    z ∈ good k E ↔ z.1 ⊆ z.2 ∧ z.2 ⊆ range k ∧
      ∀ x : Vertex, z.1 ⊆ x → x ⊆ z.2 → x ∈ E := by
  simp only [good, faces, mem_filter, mem_product, mem_cube]
  constructor
  · rintro ⟨⟨⟨_,h2⟩,h12⟩,hE⟩
    exact ⟨h12,h2,fun x hx1 hx2 => hE (mem_filter.mpr ⟨mem_cube.mpr (hx2.trans h2),hx1,hx2⟩)⟩
  · rintro ⟨h12,h2,hE⟩
    exact ⟨⟨⟨h12.trans h2,h2⟩,h12⟩,fun x hx =>
      hE x (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2⟩

private theorem abs_of_subset {k : ℕ} {x : Vertex} (hx : x ⊆ range k) : k ∉ x :=
  fun hi => Finset.notMem_range_self (hx hi)

private def lift (k : ℕ) (b : Bool) (x : Vertex) : Vertex :=
  if b = true then insert k x else x

private theorem mem_lift {k i : ℕ} {b : Bool} {x : Vertex} :
    i ∈ lift k b x ↔ i ∈ x ∨ (i = k ∧ b = true) := by
  cases b <;> simp [lift, or_comm]

private theorem lift_cube {k : ℕ} {x : Vertex} (hx : x ⊆ range k) (b : Bool) :
    lift k b x ⊆ range (k+1) := by
  intro i hi
  rcases mem_lift.mp hi with h | ⟨rfl,_⟩
  · exact Finset.range_mono (Nat.le_succ k) (hx h)
  · exact mem_range.mpr (by omega)

private theorem erase_cube {k : ℕ} {x : Vertex} (hx : x ⊆ range (k+1)) :
    x.erase k ⊆ range k := by
  intro i hi
  have h := mem_erase.mp hi
  have h' := mem_range.mp (hx h.2)
  exact mem_range.mpr (by omega)

private theorem lift_erase (k : ℕ) (x : Vertex) :
    lift k (decide (k ∈ x)) (x.erase k) = x := by
  ext i
  simp only [mem_lift, mem_erase, decide_eq_true_eq]
  by_cases h : i = k
  · subst i
    simp
  · simp [h]

private theorem erase_lift (k : ℕ) (b : Bool) {x : Vertex} (hx : x ⊆ range k) :
    (lift k b x).erase k = x := by
  ext i
  simp only [mem_lift, mem_erase]
  constructor
  · tauto
  · intro hi
    exact ⟨fun h => abs_of_subset hx (h ▸ hi), Or.inl hi⟩

private theorem lift_subset_lift {k : ℕ} {x y : Vertex} {a b : Bool}
    (hx : x ⊆ range k) (hy : y ⊆ range k) :
    lift k a x ⊆ lift k b y ↔ x ⊆ y ∧ (a = true → b = true) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro i hi
      rcases mem_lift.mp (h (mem_lift.mpr (Or.inl hi))) with H | ⟨H,_⟩
      · exact H
      · exact (abs_of_subset hx (H ▸ hi)).elim
    · intro ha
      rcases mem_lift.mp (h (mem_lift.mpr (Or.inr ⟨rfl,ha⟩))) with H | ⟨_,hb⟩
      · exact (abs_of_subset hy H).elim
      · exact hb
  · rintro ⟨hxy,hab⟩ i hi
    rcases mem_lift.mp hi with h | ⟨h,ha⟩
    · exact mem_lift.mpr (Or.inl (hxy h))
    · exact mem_lift.mpr (Or.inr ⟨h,hab ha⟩)

private def layer (k : ℕ) (b : Bool) (E : Finset Vertex) : Finset Vertex :=
  (cube k).filter (fun x => lift k b x ∈ E)

private theorem mem_layer {k : ℕ} {b : Bool} {E : Finset Vertex} {x : Vertex} :
    x ∈ layer k b E ↔ x ⊆ range k ∧ lift k b x ∈ E := by
  simp only [layer,mem_filter,mem_cube]

private def common (k : ℕ) (E : Finset Vertex) (a b : Bool) : Finset Vertex :=
  if a then layer k true E else if b then layer k false E ∩ layer k true E else layer k false E

private theorem mem_common {k : ℕ} {E : Finset Vertex} {a b : Bool} {x : Vertex}
    (hab : a = true → b = true) :
    x ∈ common k E a b ↔ x ⊆ range k ∧
      ∀ c : Bool, (a = true → c = true) → (c = true → b = true) → lift k c x ∈ E := by
  cases a <;> cases b <;> simp [common, mem_layer, Bool.forall_bool, and_assoc] at *
  tauto

private def liftFace (k : ℕ) (a b : Bool) (z : Pair) : Pair := (lift k a z.1,lift k b z.2)

private theorem good_lift {k : ℕ} {E : Finset Vertex} {a b : Bool} {z : Pair}
    (hz1 : z.1 ⊆ range k) (hz2 : z.2 ⊆ range k) (hab : a = true → b = true) :
    liftFace k a b z ∈ good (k+1) E ↔ z ∈ good k (common k E a b) := by
  simp only [mem_good, liftFace]
  constructor
  · rintro ⟨h,_,hE⟩
    have h12 := ((lift_subset_lift hz1 hz2).mp h).1
    refine ⟨h12,hz2,?_⟩
    intro x h1 h2
    have hx := h2.trans hz2
    apply (mem_common hab).mpr
    exact ⟨hx,fun c h3 h4 => hE _ ((lift_subset_lift hz1 hx).mpr ⟨h1,h3⟩)
      ((lift_subset_lift hx hz2).mpr ⟨h2,h4⟩)⟩
  · rintro ⟨h12,_,hE⟩
    have hU := lift_cube hz2 b
    refine ⟨(lift_subset_lift hz1 hz2).mpr ⟨h12,hab⟩,hU,?_⟩
    intro x hx hy
    have hx' := erase_cube (hy.trans hU)
    have he := lift_erase k x
    rw [← he] at hx hy ⊢
    obtain ⟨h1,h2⟩ := (lift_subset_lift hz1 hx').mp hx
    obtain ⟨h3,h4⟩ := (lift_subset_lift hx' hz2).mp hy
    exact ((mem_common hab).mp (hE _ h1 h3)).2 _ h2 h4

private theorem old_good1 {k : ℕ} {E : Finset Vertex} {z : Pair} (hz : z ∈ good k E) :
    z.1 ⊆ range k := (mem_good.mp hz).1.trans (mem_good.mp hz).2.1

private theorem old_good2 {k : ℕ} {E : Finset Vertex} {z : Pair} (hz : z ∈ good k E) :
    z.2 ⊆ range k := (mem_good.mp hz).2.1

private theorem liftFace_injOn (k : ℕ) (a b : Bool) (E : Finset Vertex) :
    Set.InjOn (liftFace k a b) (good k E) := by
  intro z hz w hw h
  apply Prod.ext
  · have H := congrArg (fun p : Pair => p.1.erase k) h
    exact (erase_lift k a (old_good1 hz)).symm.trans
      (H.trans (erase_lift k a (old_good1 hw)))
  · have H := congrArg (fun p : Pair => p.2.erase k) h
    exact (erase_lift k b (old_good2 hz)).symm.trans
      (H.trans (erase_lift k b (old_good2 hw)))

private def tag (k : ℕ) (z : Pair) : Bool × Bool :=
  (decide (k ∈ z.1),decide (k ∈ z.2))

private theorem tag_liftFace (k : ℕ) (a b : Bool) {E : Finset Vertex} {z : Pair}
    (hz : z ∈ good k E) : tag k (liftFace k a b z) = (a,b) := by
  cases a <;> cases b <;> simp [tag, liftFace, lift, abs_of_subset (old_good1 hz),
    abs_of_subset (old_good2 hz)]

private theorem liftFaces_disjoint (k : ℕ) (E F : Finset Vertex) (a b c d : Bool)
    (h : (a,b) ≠ (c,d)) :
    Disjoint ((good k E).image (liftFace k a b)) ((good k F).image (liftFace k c d)) := by
  rw [Finset.disjoint_left]
  intro z hzE hzF
  obtain ⟨x,hx,hxz⟩ := mem_image.mp hzE
  obtain ⟨y,hy,hyz⟩ := mem_image.mp hzF
  exact h ((tag_liftFace k a b hx).symm.trans
    ((congrArg (tag k) (hxz.trans hyz.symm)).trans (tag_liftFace k c d hy)))

private theorem good_split (k : ℕ) (E : Finset Vertex) :
    good (k+1) E =
      ((good k (layer k false E)).image (liftFace k false false) ∪
       (good k (layer k true E)).image (liftFace k true true)) ∪
       (good k (layer k false E ∩ layer k true E)).image (liftFace k false true) := by
  ext z
  simp only [mem_union,mem_image]
  constructor
  · intro hz
    let w : Pair := (z.1.erase k,z.2.erase k)
    have h1 : w.1 ⊆ range k := erase_cube (old_good1 hz)
    have h2 : w.2 ⊆ range k := erase_cube (old_good2 hz)
    let a := decide (k ∈ z.1)
    let b := decide (k ∈ z.2)
    have hab : a = true → b = true := by
      simpa only [a,b,decide_eq_true_eq] using
        (fun h => (mem_good.mp hz).1 h : k ∈ z.1 → k ∈ z.2)
    have he : liftFace k a b w = z := Prod.ext (lift_erase k z.1) (lift_erase k z.2)
    have hw := (good_lift h1 h2 hab).mp (he ▸ (show z ∈ good (k+1) E from hz))
    change (decide (k ∈ z.1) = true → decide (k ∈ z.2) = true) at hab
    change liftFace k (decide (k ∈ z.1)) (decide (k ∈ z.2)) w = z at he
    change w ∈ good k (common k E (decide (k ∈ z.1)) (decide (k ∈ z.2))) at hw
    generalize decide (k ∈ z.1) = aa at hab he hw
    generalize decide (k ∈ z.2) = bb at hab he hw
    cases aa <;> cases bb
    · exact Or.inl (Or.inl ⟨w,hw,he⟩)
    · exact Or.inr ⟨w,hw,he⟩
    · simp at hab
    · exact Or.inl (Or.inr ⟨w,hw,he⟩)
  · rintro ((⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩) | ⟨x,hx,rfl⟩)
    · exact (good_lift (old_good1 hx) (old_good2 hx) (by simp)).mpr hx
    · exact (good_lift (old_good1 hx) (old_good2 hx) (by simp)).mpr hx
    · exact (good_lift (old_good1 hx) (old_good2 hx) (by simp)).mpr hx

private theorem count_split (k : ℕ) (E : Finset Vertex) :
    count (k+1) E = count k (layer k false E) + count k (layer k true E) +
      count k (layer k false E ∩ layer k true E) := by
  unfold count
  rw [good_split k E, card_union_of_disjoint, card_union_of_disjoint]
  · simp only [card_image_of_injOn (liftFace_injOn _ _ _ _)]
  · exact liftFaces_disjoint k _ _ false false true true (by decide)
  · exact Finset.disjoint_union_left.mpr
      ⟨liftFaces_disjoint k _ _ false false false true (by decide),
       liftFaces_disjoint k _ _ true true false true (by decide)⟩

private theorem layer_sub (k : ℕ) (b : Bool) (E : Finset Vertex) :
    layer k b E ⊆ cube k := filter_subset _ _

private def glue (k : ℕ) (E F : Finset Vertex) : Finset Vertex :=
  E ∪ F.image (lift k true)

private theorem glue_sub {k : ℕ} {E F : Finset Vertex}
    (hE : E ⊆ cube k) (hF : F ⊆ cube k) : glue k E F ⊆ cube (k+1) := by
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · exact mem_cube.mpr ((mem_cube.mp (hE hx)).trans (range_mono (Nat.le_succ k)))
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_cube.mpr (lift_cube (mem_cube.mp (hF hy)) true)

private theorem glue_card {k : ℕ} {E F : Finset Vertex}
    (hE : E ⊆ cube k) (hF : F ⊆ cube k) : (glue k E F).card = E.card+F.card := by
  rw [glue, card_union_of_disjoint, card_image_of_injOn]
  · intro x hx y hy h
    have H := congrArg (fun z : Vertex => z.erase k) h
    exact (erase_lift k true (mem_cube.mp (hF hx))).symm.trans
      (H.trans (erase_lift k true (mem_cube.mp (hF hy))))
  · rw [Finset.disjoint_left]
    intro x hxE hxF
    obtain ⟨y,_,rfl⟩ := mem_image.mp hxF
    exact abs_of_subset (mem_cube.mp (hE hxE)) (mem_lift.mpr (Or.inr ⟨rfl,rfl⟩))

private theorem glue_layers {k : ℕ} {E F : Finset Vertex}
    (hE : E ⊆ cube k) (hF : F ⊆ cube k) :
    layer k false (glue k E F) = E ∧ layer k true (glue k E F) = F := by
  constructor
  · ext x
    rw [mem_layer]
    change x ⊆ range k ∧ x ∈ glue k E F ↔ x ∈ E
    constructor
    · rintro ⟨hX,h⟩
      rcases mem_union.mp h with h|h
      · exact h
      · obtain ⟨y,_,rfl⟩ := mem_image.mp h
        exact (abs_of_subset hX (mem_lift.mpr (Or.inr ⟨rfl,rfl⟩))).elim
    · exact fun h => ⟨mem_cube.mp (hE h),mem_union.mpr (Or.inl h)⟩
  · ext x
    rw [mem_layer]
    constructor
    · rintro ⟨hX,h⟩
      rcases mem_union.mp h with h|h
      · exact (abs_of_subset (mem_cube.mp (hE h)) (mem_lift.mpr (Or.inr ⟨rfl,rfl⟩))).elim
      · obtain ⟨y,hy,he⟩ := mem_image.mp h
        have hh := congrArg (fun z : Vertex => z.erase k) he
        rw [erase_lift k true (mem_cube.mp (hF hy)), erase_lift k true hX] at hh
        exact hh ▸ hy
    · exact fun h => ⟨mem_cube.mp (hF h),mem_union.mpr (Or.inr (mem_image.mpr ⟨x,h,rfl⟩))⟩

private theorem glue_of_layers {k : ℕ} {E : Finset Vertex} (hE : E ⊆ cube (k+1)) :
    glue k (layer k false E) (layer k true E) = E := by
  ext x
  simp only [glue,mem_union,mem_image,mem_layer]
  constructor
  · rintro (⟨_,hx⟩|⟨y,⟨_,hy⟩,rfl⟩)
    · exact hx
    · exact hy
  · intro hx
    have h := erase_cube (mem_cube.mp (hE hx))
    have he := lift_erase k x
    by_cases hk : k ∈ x
    · simp only [hk, decide_true] at he
      exact Or.inr ⟨x.erase k,⟨h,he.symm ▸ hx⟩,he⟩
    · have h' : x ⊆ range k := by simpa [erase_eq_of_notMem hk] using h
      exact Or.inl ⟨h',hx⟩

private theorem count_zero (E : Finset Vertex) : count 0 E = (E ∩ cube 0).card := by
  unfold count
  refine Finset.card_nbij' Prod.snd (fun x => (x,x)) ?_ ?_ ?_ ?_
  · intro z hz
    have ⟨h12,h2,hE⟩ := mem_good.mp hz
    exact mem_inter.mpr ⟨hE z.2 h12 (Subset.rfl),mem_cube.mpr h2⟩
  · intro x hx
    have ⟨hE,hX⟩ := mem_inter.mp hx
    refine mem_good.mpr ⟨Subset.rfl,mem_cube.mp hX,?_⟩
    intro y hxy hyx
    exact (Subset.antisymm hxy hyx) ▸ hE
  · rintro ⟨x,y⟩ hz
    have h1 : x = ∅ := by
      have h := old_good1 hz
      simpa using h
    have h2 : y = ∅ := by
      have h := old_good2 hz
      simpa using h
    subst x
    subst y
    rfl
  · intro x _
    rfl

private theorem count_le (k : ℕ) (E : Finset Vertex) (hE : E ⊆ cube k) :
    count k E ≤ score k E.card := by
  induction k generalizing E with
  | zero =>
    rw [count_zero, Finset.inter_eq_left.mpr hE, score_zero_dim]
  | succ k ih =>
    let A := layer k false E
    let B := layer k true E
    have hA := layer_sub k false E
    have hB := layer_sub k true E
    have hC : A ∩ B ⊆ cube k := Finset.inter_subset_left.trans hA
    have hsum : A.card+B.card = E.card := by
      rw [← glue_card hA hB, glue_of_layers hE]
    have hlim : A.card+B.card ≤ 2^(k+1) := by
      rw [hsum, ← cube_card]
      exact card_le_card hE
    have ha := ih A hA
    have hb := ih B hB
    have hc := ih (A ∩ B) hC
    have hcl : score k (A ∩ B).card ≤ score k A.card :=
      score_mono _ (card_le_card inter_subset_left)
    have hcr : score k (A ∩ B).card ≤ score k B.card :=
      score_mono _ (card_le_card inter_subset_right)
    rw [count_split, ← hsum]
    change count k A + count k B + count k (A ∩ B) ≤ score (k+1) (A.card+B.card)
    have hA' : A.card ≤ 2^k := by rw [← cube_card]; exact card_le_card hA
    have hB' : B.card ≤ 2^k := by rw [← cube_card]; exact card_le_card hB
    have hAs := score_stable k A.card hA'
    have hBs := score_stable k B.card hB'
    rcases le_total B.card A.card with h|h
    · have h' := score_fuse (k+1) A.card B.card h hlim
      rw [hAs,hBs] at h'
      omega
    · have h' := score_fuse (k+1) B.card A.card h (by omega)
      rw [hAs,hBs, Nat.add_comm B.card A.card] at h'
      omega

private def initial : ℕ → ℕ → Finset Vertex
  | 0,m => if m = 0 then ∅ else {∅}
  | k+1,m => glue k (initial k ((m+1)/2)) (initial k (m/2))

private theorem prefix_sub (k m : ℕ) : initial k m ⊆ cube k := by
  induction k generalizing m with
  | zero =>
    by_cases hm : m = 0 <;> simp [initial, cube, hm]
  | succ k ih =>
    rw [initial]
    exact glue_sub (ih _) (ih _)

private theorem prefix_mono (k : ℕ) : Monotone (initial k) := by
  induction k with
  | zero =>
    intro m n h
    by_cases hm : m = 0
    · simp [initial,hm]
    · have hn : n ≠ 0 := by omega
      simp [initial,hm,hn]
  | succ k ih =>
    intro m n h
    exact union_subset_union (ih (by omega : (m+1)/2 ≤ (n+1)/2))
      (image_subset_image (ih (by omega : m/2 ≤ n/2)))

private theorem prefix_card (k m : ℕ) (hm : m ≤ 2^k) :
    (initial k m).card = m := by
  induction k generalizing m with
  | zero =>
    have h : m = 0 ∨ m = 1 := by simp at hm; omega
    rcases h with rfl|rfl <;> simp [initial]
  | succ k ih =>
    rw [pow_succ] at hm
    rw [initial, glue_card (prefix_sub _ _) (prefix_sub _ _),
        ih ((m+1)/2) (by omega), ih (m/2) (by omega)]
    omega

private theorem prefix_score (k m : ℕ) (hm : m ≤ 2^k) : count k (initial k m) = score k m := by
  induction k generalizing m with
  | zero =>
    rw [count_zero, Finset.inter_eq_left.mpr (prefix_sub _ _), prefix_card _ _ hm, score_zero_dim]
  | succ k ih =>
    rw [pow_succ] at hm
    rw [initial, count_split]
    have ⟨h0, h1⟩ := glue_layers (prefix_sub k ((m+1)/2)) (prefix_sub k (m/2))
    rw [h0, h1, Finset.inter_eq_right.mpr (prefix_mono k (by omega : m/2 ≤ (m+1)/2)),
      ih ((m+1)/2) (by omega), ih (m/2) (by omega), score_rec]
    omega

private theorem cube_best (k m : ℕ) (hm : m ≤ (cube k).card) :
    (∀ E : Finset Vertex, E ⊆ cube k → E.card = m → count k E ≤ score k m) ∧
    ∃ E : Finset Vertex, E ⊆ cube k ∧ E.card = m ∧ count k E = score k m := by
  rw [cube_card] at hm
  refine ⟨?_, ⟨initial k m,prefix_sub k m,prefix_card k m hm,prefix_score k m hm⟩⟩
  intro E hE h
  rw [← h]
  exact count_le k E hE

end ErasedFacesProof

open ErasedFacesProof in
theorem Hpj18mErasedFaces : (by
  classical
  exact
    ∀ k : ℕ,
    let V := (Finset.range k).powerset
    let Q := (V ×ˢ V).filter (fun z => z.1 ⊆ z.2)
    let face := fun z : Finset ℕ × Finset ℕ => V.filter (fun x => z.1 ⊆ x ∧ x ⊆ z.2)

    let N := fun E : Finset (Finset ℕ) => (Q.filter (fun z => face z ⊆ E)).card
    ∀ m : ℕ, m ≤ V.card →
      let M := ∑ i ∈ Finset.range m, (2 : ℕ)^((Finset.range k).filter (fun j => i.testBit j = true)).card
      (∀ E : Finset (Finset ℕ), E ⊆ V → E.card = m → N E ≤ M) ∧
      ∃ E : Finset (Finset ℕ), E ⊆ V ∧ E.card = m ∧ N E = M) := by
  classical
  intro k
  dsimp only
  intro m hm
  obtain ⟨upper, E, hE, hcard, hm⟩ := cube_best k m hm
  constructor
  · intro F hF hcardF
    have h := upper F hF hcardF
    simp only [count, good, faces, face, cube, score, bits] at h
    convert h using 1; congr
  · refine ⟨E,hE,hcard,?_⟩
    simp only [count, good, faces, face, cube, score, bits] at hm
    convert hm using 1; congr

end Conjectures.Goldbach

