import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ScreenedPair
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.SplitDifferences

-- LowBridge.lean
section
/-! Real low-prime candidate lists. The progression can be traversed
in either direction. One forbidden residue affects at most two
residue slices of the original pair list. -/

namespace GN06.ColumnGraph.Concrete

open GN06.Segments GN06.EdgeCorrelation GN06.Translate GN06.Translate.Bounds
open GN06.Translate.Bounded GN06.ResidueMask Finset
noncomputable section

variable {A : Finset ℤ} {M p y j N : ℕ}
def centerAt (M : ℕ) (c : ℤ) (rev : Bool) (x : ℤ) : ℤ :=
  if rev then c - (M:ℤ)*x else c + (M:ℤ)*x

def bridge (A : Finset ℤ) (M : ℕ) (c : ℤ) (rev : Bool) : Pool ℤ where
  items := A
  marks := fun x => {centerAt M c rev x - 1, centerAt M c rev x + 1}
  few := by
    intro x _
    apply (card_insert_le _ _).trans
    rw [card_singleton]
    decide

theorem one_class (hp : p.Prime) (hm : ¬p ∣ M) (c a : ℤ) (rev : Bool) :
    ∃ r : ℕ, r < p ∧ ∀ x, (p:ℤ) ∣ a + centerAt M c rev x → (p:ℤ) ∣ x-r := by
  cases rev
  · obtain ⟨r,hr,ht⟩ := cover hp hm (a+c)
    refine ⟨r,hr,fun x hx => ht x ?_⟩
    simpa only [centerAt,Bool.false_eq_true,↓reduceIte,add_assoc] using hx
  · obtain ⟨r,hr,ht⟩ := cover hp hm (-(a+c))
    refine ⟨r,hr,fun x hx => ht x ?_⟩
    change (p:ℤ) ∣ a + (c-(M:ℤ)*x) at hx
    rw [show -(a+c) + (M:ℤ)*x = -(a + (c-(M:ℤ)*x)) by ring]
    exact dvd_neg.mpr hx

theorem two_classes (hp : p.Prime) (hm : ¬p ∣ M) (hy : y < p) (c : ℤ) (rev : Bool) :
    ∃ r < p, ∃ r' < p, (bridge A M c rev).reject p y ⊆ slice A p r ∪ slice A p r' := by
  obtain ⟨r,hr,h⟩ := one_class hp hm c ((y:ℤ)-1) rev
  obtain ⟨r',hr',h'⟩ := one_class hp hm c ((y:ℤ)+1) rev
  refine ⟨r,hr,r',hr',?_⟩
  intro x hx
  obtain ⟨hx,hbad⟩ := mem_filter.mp hx
  have he : residue p (y:ℤ) = y := by
    rw [residue,Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hy),Int.toNat_natCast]
  by_contra hn
  rw [← he] at hbad
  refine absurd hbad ?_
  apply (banned_iff hp).mpr
  intro v hv hd
  change v ∈ ({centerAt M c rev x - 1, centerAt M c rev x + 1} : Finset ℤ) at hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact hn (mem_union_left _ (mem_filter.mpr ⟨hx,h x (by
      rw [show (y:ℤ)-1 + centerAt M c rev x = (y:ℤ)+(centerAt M c rev x-1) by ring]
      exact hd)⟩))
  · exact hn (mem_union_right _ (mem_filter.mpr ⟨hx,h' x (by
      rw [show (y:ℤ)+1 + centerAt M c rev x = (y:ℤ)+(centerAt M c rev x+1) by ring]
      exact hd)⟩))

theorem reject_bound {d : ℝ} (hp : p.Prime) (hm : ¬p ∣ M) (hy : y < p)
    (hc : ∀ r < p, ((slice A p r).card:ℝ)*p ≤ d) (c : ℤ) (rev : Bool) :
    (((bridge A M c rev).reject p y).card:ℝ)*p ≤ 2*d := by
  obtain ⟨r,hr,r',hr',hs⟩ := two_classes (A := A) hp hm hy c rev
  have h := (card_le_card hs).trans (card_union_le _ _)
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h) (Nat.cast_nonneg p)).trans
  rw [Nat.cast_add,add_mul,two_mul]
  exact add_le_add (hc _ hr) (hc _ hr')

theorem trivial_reject (hp : p.Prime) (hm : ¬p ∣ M) (hy : y < p)
    (hn : p ≤ N) (hi : A ⊆ Icc 0 ((N:ℤ)-1)) (c : ℤ) (rev : Bool) :
    (((bridge A M c rev).reject p y).card:ℝ)*p ≤ 4*N := by
  apply le_trans _ (le_of_eq (show 2*(2*(N:ℝ)) = 4*N by ring))
  apply reject_bound hp hm hy
  intro r _
  have hs : slice A p r ⊆ slice (Icc 0 ((N:ℤ)-1)) p r :=
    fun _ hx => mem_filter.mpr ⟨hi (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  exact_mod_cast (Nat.mul_le_mul_right p (card_le_card hs)).trans (ResidueMask.size hp.pos hn _)

theorem later_cost (hj : GridScale.start 5 ≤ j) :
    4 * (advance j)^5 * (2*2^(48*9)) ≤ 2^(6*j) := by
  have hx : 1000 ≤ j := (by decide : 1000 ≤ GridScale.start 5).trans hj
  have hk := GridScale.polynomial hj
  have ht : (advance j)^5 ≤ 2^(j/32+j*5) := by
    apply (Nat.pow_le_pow_left (Nat.div_le_self (cost j) 10) 5).trans
    rw [cost,copies,Nat.mul_pow, Nat.pow_add,Nat.pow_mul]
    exact Nat.mul_le_mul_right _ hk
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 ht)).trans
  rw [show 4 = (2:ℕ)^2 by decide,← Nat.pow_succ',← Nat.pow_add,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)


def influence (D : ℝ) := 2 * D * (2*2^(48*9))

set_option maxRecDepth 8192 in
theorem split_bridge {G : Finset ℕ} {D : ℝ}
    (hj : GridScale.start 5 ≤ j)
    (hp : ∀ p ∈ G, p.Prime ∧ ¬p ∣ M ∧ p ≤ N)
    (hna : 0 < N) (hn : N ≤ A.card * (advance j)^5) (hi : A ⊆ Icc 0 ((N:ℤ)-1))
    (hc : ∀ p ∈ G, p ≤ 2^(20*j) → ∀ r < p, ((slice A p r).card:ℝ)*p ≤ A.card * D)
    (c : ℤ) (rev : Bool) :
    let Z := bridge A M c rev
    Z.SplitSize G (permits ∅) j (influence D) (Z.target 9) := by
  let Z := bridge A M c rev
  have hn' : Z.items.Nonempty :=
    card_pos.mp (Nat.pos_of_mul_pos_right (hna.trans_le hn))
  obtain ⟨hd,he⟩ := Pool.target_info hn' 9
  change Z.target 9 * (2*2^(48*9)) = (A.card:ℝ) at he
  refine Pool.SplitSize.of_counts (fun p h => (hp p h).1.pos) hd ?_ ?_ ?_
  · rw [mul_comm (2:ℝ) _,mul_assoc]
    exact he.le
  · intro p h hu y hy
    obtain ⟨hprime,hm,_⟩ := hp p h
    apply (reject_bound hprime hm (mem_range.mp (mem_sdiff.mp hy).1) (hc p h hu) c rev).trans
    change 2*(A.card*D) ≤ Z.target 9 * influence D
    rw [← he,influence]
    exact le_of_eq (by ring)
  · intro p h _ y hy
    obtain ⟨hprime,hm,hN⟩ := hp p h
    apply (trivial_reject hprime hm (mem_range.mp (mem_sdiff.mp hy).1) hN hi c rev).trans
    have hN' : (N:ℝ) ≤ A.card * (advance j:ℝ)^5 := by exact_mod_cast hn
    have ht : 4 * (advance j:ℝ)^5 * (2*2^(48*9)) ≤ (2:ℝ)^(6*j) := by
      exact_mod_cast later_cost hj
    calc
      _ ≤ 4 * (A.card * (advance j:ℝ)^5) :=
        mul_le_mul_of_nonneg_left hN' (by norm_num)
      _ = Z.target 9 * (4 * (advance j:ℝ)^5 * (2*2^(48*9))) := by
        rw [← he]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht hd.le

namespace Stage

variable {S : Segment} {s : ℕ} {u v t : ℤ}

theorem first_lists (st : Stage S s j) (hd : Distribution S s j)
    (hu : u.natAbs.Coprime (baseModulus S (2^s) j)) (hv : v.natAbs.Coprime (baseModulus S (2^s) j))
    (ht : ((Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j) u v)).Regular (baseModulus S (2^s) j) (advance j) (SizeBudget.length S s j) (PrimeWeights.F (baseModulus S (2^s) j)) (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) t) (c : ℤ) (rev : Bool) :
    let Z := bridge (((Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j) u v)).choices (baseModulus S (2^s) j) (PrimeWeights.F (baseModulus S (2^s) j)) t) (baseModulus S (2^s) j) c rev
    Z.SplitSize (early (tested (2^s) j (baseModulus S (2^s) j)) j) (permits ∅) j
      (influence densityLoss) (Z.target 9) := by
  have hb := st.pair_good hd hu hv
  have hm := hb.many st.large.pos ht.1 (ht.adequate st.large.pos hb)
  apply split_bridge st.big_index _ st.pair_length hm _ _ c rev
  · intro p hp
    obtain ⟨hmem,hh⟩ := mem_filter.mp hp
    obtain ⟨hp',_,hnd⟩ := mem_tested.mp hmem
    exact ⟨hp',hnd,st.wide_residues hh.le⟩
  · exact fun _ hx => (mem_filter.mp hx).1
  · intro p hp hh r hr
    exact st.class_count hd hu hv ht (mem_tested.mp (mem_filter.mp hp).1).1.pos hh hr

end Stage

end
end GN06.ColumnGraph.Concrete

end

-- LowFamily.lean
section
/-! The joint low-prime event includes every displacement, base
coordinate and orientation that can occur. No translated grid is
selected before these residue coordinates are sampled. -/

namespace GN06.ColumnGraph.Concrete

open GN06.Segments GN06.EdgeCorrelation GN06.Translate GN06.Translate.Bounds
open GN06.Translate.Bounded Finset
noncomputable section
open scoped Classical

abbrev EndTypes := Finset (ℤ × ℤ)
abbrev Record := (ℤ × ℤ) × ℤ × ℤ × Bool

variable {S : Segment} {s j k : ℕ} {t a u v : ℤ} {E : EndTypes}

def spanSet (k : ℕ) := Icc (-(2:ℤ)^(8*k)) ((2:ℤ)^(8*k))
def records (E : EndTypes) (k : ℕ) : Finset Record :=
  E ×ˢ spanSet k ×ˢ spanSet k ×ˢ univ

theorem span_card (k : ℕ) : (spanSet k).card ≤ 2^(8*k+2) := by
  rw [spanSet,Int.card_Icc,Nat.pow_add]
  have he : (2:ℤ)^(8*k) = ((2^(8*k):ℕ):ℤ) := by push_cast; rfl
  have h := Nat.pow_pos (n := 8*k) (by decide : 0 < 2)
  rw [he]
  omega

theorem records_card (hk : 1 ≤ k) (he : E.card ≤ k) :
    (records E k).card ≤ 2^(32*k) := by
  simp only [records, card_product, card_univ, Fintype.card_bool]
  apply (Nat.mul_le_mul (he.trans (Nat.lt_two_pow_self.le)) (Nat.mul_le_mul
    (span_card k) (Nat.mul_le_mul_right 2 (span_card k)))).trans
  rw [← pow_succ,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)


def exclusions (S : Segment) (s j : ℕ) (E : EndTypes) : Bad :=
  let M := baseModulus S (2^s) j
  let K := advance j
  let N := SizeBudget.length S s j
  fun _ => excluded E (fun i => Pair.standard M (scale K) N i.1 i.2)
    M K N (PrimeWeights.F M) (PrimeWeights.G (primes M K))

def catalog (S : Segment) (s j : ℕ) (i : Record) : Pool ℤ :=
  let M := baseModulus S (2^s) j
  let T := Pair.standard M (scale (advance j)) (SizeBudget.length S s j) i.1.1 i.1.2
  bridge (T.choices M (PrimeWeights.F M) i.2.1) M i.2.2.1 i.2.2.2

def low (S : Segment) (s j : ℕ) (E : EndTypes) : Sheets where
  Index := Record
  Item := fun _ => ℤ
  ids := (records E (advance j)).filter fun i =>
    let M := baseModulus S (2^s) j
    let K := advance j
    let N := SizeBudget.length S s j
    (Pair.standard M (scale K) N i.1.1 i.1.2).Regular M K N
      (PrimeWeights.F M) (PrimeWeights.G (primes M K)) i.2.1
  pool := catalog S s j
  aim := fun i => (catalog S s j i).target 9

structure Reduced (S : Segment) (s j : ℕ) (E : EndTypes) : Prop where
  count : E.card ≤ advance j
  prime : ∀ i ∈ E, i.1.natAbs.Coprime (baseModulus S (2^s) j) ∧ i.2.natAbs.Coprime (baseModulus S (2^s) j)

namespace Stage

variable (st : Stage S s j)
include st

theorem rare (hd : Distribution S s j) (he : Reduced S s j E) :
    Rare S s j (exclusions S s j E) :=
  fun _ _ _ => st.excluded_bound (a := Prod.fst) (b := Prod.snd)
    hd he.count (fun i h => (he.prime i h).1) (fun i h => (he.prime i h).2)

theorem low_size (hd : Distribution S s j) (he : Reduced S s j E) {e : ℕ}
    (hc : 32*advance j ≤ e) :
    (low S s j E).SplitSize (early (tested (2^s) j (baseModulus S (2^s) j)) j)
      (permits ∅) j e (influence densityLoss) := by
  constructor
  · exact (card_filter_le ..).trans ((records_card st.large.pos he.count).trans
      (Nat.pow_le_pow_right (by decide) hc))
  · intro i hi
    obtain ⟨hi,ht⟩ := mem_filter.mp hi
    obtain ⟨hu,hv⟩ := he.prime i.1 (mem_product.mp hi).1
    exact st.first_lists hd hu hv ht i.2.2.1 i.2.2.2

theorem shift_span (ht : t ∈ ((Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j)) u v).H) : t ∈ spanSet (advance j) := by
  have hn : (SizeBudget.length S s j) ≤ 2^(4*(advance j)) := Nat.div_le_self _ _
  have h : 3000 * (SizeBudget.length S s j) ≤ 2^(8*(advance j)) := by
    have hk := st.pair_width
    rw [show 8*(advance j) = 4*(advance j) + 4*(advance j) by omega, pow_add]
    exact Nat.mul_le_mul ((by decide : 3000 ≤ 2^12).trans
      (Nat.pow_le_pow_right (by decide) (by omega))) hn
  have hh : 3000 * ((SizeBudget.length S s j):ℤ) ≤ 2^(8*(advance j)) := by exact_mod_cast h
  simp only [Pair.standard,spanSet,mem_Icc] at ht ⊢
  omega

theorem survives {value : ℕ → ℕ} {Δ : ℤ}
    (hg : (low S s j E).Good (early (tested (2^s) j (baseModulus S (2^s) j)) j) value)
    (he : (u,v) ∈ E) (hΔ : 8*Δ.natAbs ≤ scale (advance j)) (hd : ((baseModulus S (2^s) j):ℤ) ∣ Δ + u - v)
    (hout : Δ ∉ exclusions S s j E 0) (ha : a ∈ spanSet (advance j)) (rev : Bool) :
    let T := (Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j)) u v
    let Z := bridge (T.choices (baseModulus S (2^s) j) (PrimeWeights.F (baseModulus S (2^s) j)) (T.offset (baseModulus S (2^s) j) Δ)) (baseModulus S (2^s) j) a rev
    Z.target 9 ≤ (Z.kept (early (tested (2^s) j (baseModulus S (2^s) j)) j) value).card := by
  have ht := st.regular (a := Prod.fst) (b := Prod.snd) he hΔ hd hout
  exact hg ((u,v),((Pair.standard (baseModulus S (2^s) j) (scale (advance j)) (SizeBudget.length S s j)) u v).offset (baseModulus S (2^s) j) Δ,a,rev)
    (mem_filter.mpr ⟨mem_product.mpr ⟨he,mem_product.mpr
      ⟨st.shift_span (u := u) (v := v) ht.1,mem_product.mpr ⟨ha,mem_univ rev⟩⟩⟩,ht⟩)

end Stage
end
end GN06.ColumnGraph.Concrete

end
