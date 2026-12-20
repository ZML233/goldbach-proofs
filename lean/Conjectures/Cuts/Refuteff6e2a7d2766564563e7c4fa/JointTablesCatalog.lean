import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointTablesBudget

/-! A finite collection of late windows chosen *before* the late
residues. The free lists depend only on two progression origins and
the two optional fixed neighbors. A middle list depends only on the
actual pair of rows and its slot. -/

namespace GN06.ColumnGraph.Concrete.Joint
open GN06.Segments GN06.GridStep GN06.ColumnCRT GN06.Ordinary GN06.OrdinaryCRT
open GN06.ReuseRows GN06.Obstruction GN06.Intersections
open GN06.Translate GN06.Translate.Bounds GN06.Translate.Bounded GN06.Translate.Supply
open Finset

noncomputable section
open scoped Classical

variable {S : Segment} {s j : ℕ} {ρ : ℤ} {C : ℕ → ℤ} {v : ℕ → ℕ}
  {L R : Row} {p r x y : Duo}

variable {A B : Option Row} {t : Row.Slot}

/-- Use one witness for each local record, even when the record
occurs in several different grids. -/
def freeList (S : Segment) (s j : ℕ) (ρ : ℤ) (C : ℕ → ℤ) (v : ℕ → ℕ)
    (p : Duo) (A B : Option Row) : Finset Duo :=
  if h : Free S s j ρ C v p A B then Classical.choose h else ∅

def midList (S : Segment) (s j : ℕ) (C : ℕ → ℤ) (v : ℕ → ℕ)
    (L R : Row) (t : Row.Slot) : Finset ℕ :=
  if h : Bridge S s j C v L R then Classical.choose (Classical.choose_spec (h t)) else ∅

theorem Free.selected (h : Free S s j ρ C v p A B) :
    let Z := freeList S s j ρ C v p A B
    (SizeBudget.length S s j)^2 ≤ Z.card * (advance j)^10 ∧ ∀ x ∈ Z,
      Lines S s j p x ∧ 0 < x.1 ∧ 0 < x.2 ∧ RowClass S (2^s) j ρ (.free x.1 x.2) ∧
      (∀ u ∈ states x, Sift S s j v u) ∧
      (∀ L, A = some L → Bridge S s j C v L (.free x.1 x.2)) ∧
      (∀ R, B = some R → Bridge S s j C v (.free x.1 x.2) R) := by
  rw [freeList,dite_eq_left h]
  exact Classical.choose_spec h

theorem Bridge.selected (h : Bridge S s j C v L R) (t : Row.Slot) :
    let D := midList S s j C v L R t
    ∃ a : ℤ, (SizeBudget.length S s j) ≤ D.card * (advance j)^20 ∧ ∀ w ∈ D,
      InLine (baseModulus S (2^s) j) (SizeBudget.length S s j) a w ∧ 0 < w ∧ (w:ℤ) ≡ C (slot t) [ZMOD ((baseModulus S (2^s) j):ℤ)] ∧
      (∀ l, Sift S s j v (neighbor w l)) ∧
      ∀ i, let q := label (left S L t) (right S R t) w i
           q.Prime ∧ (scale (advance j)) < 2*q ∧ q ≤ 2*(scale (advance j)) := by
  rw [midList,dite_eq_left h]
  exact ⟨_,Classical.choose_spec (Classical.choose_spec (h t))⟩

def cap (j : ℕ) := (4*copies (advance j))*(scale (advance j)/2+1)

def duoKeys (j : ℕ) : Finset Duo := range (cap j+1) ×ˢ range (cap j+1)

def rowKeys (j : ℕ) : Finset Row :=
  (duoKeys j).image (fun d => .free d.1 d.2) ∪
  (duoKeys j).image (fun d => .copied d.1 d.2)

def sideKeys (j : ℕ) : Finset (Option Row) :=
  insert none ((rowKeys j).image some)

def freeKeys (j : ℕ) := duoKeys j ×ˢ (sideKeys j ×ˢ sideKeys j)

def midKeys (j : ℕ) := rowKeys j ×ˢ (rowKeys j ×ˢ (univ : Finset Row.Slot))

/-- Only valid keys contribute a window to the simultaneous sieve. -/
def catalog (S : Segment) (s j : ℕ) (ρ : ℤ) (C : ℕ → ℤ) (v : ℕ → ℕ) : Finset Window :=
  ((freeKeys j).image (fun k => Window.pair (freeList S s j ρ C v k.1 k.2.1 k.2.2)) ∪
   (midKeys j).image (fun k => Window.single (midList S s j C v k.1 k.2.1 k.2.2))).filter
    (Window.Wide (baseModulus S (2^s) j) (SizeBudget.length S s j) j)

theorem catalog_wide {W : Window} (h : W ∈ catalog S s j ρ C v) :
    W.Wide (baseModulus S (2^s) j) (SizeBudget.length S s j) j := (mem_filter.mp h).2

theorem Free.listed (h : Free S s j ρ C v p A B) (hp : p ∈ duoKeys j)
    (ha : A ∈ sideKeys j) (hb : B ∈ sideKeys j) :
    Window.pair (freeList S s j ρ C v p A B) ∈ catalog S s j ρ C v := by
  refine mem_filter.mpr ⟨mem_union_left _ (mem_image.mpr
    ⟨(p,A,B),mem_product.mpr ⟨hp,mem_product.mpr ⟨ha,hb⟩⟩,rfl⟩),?_⟩
  obtain ⟨hn,hz⟩ := h.selected
  rw [sq] at hn
  exact ⟨⟨p.1,p.2,fun x hx => ⟨(hz x hx).1 true,(hz x hx).1 false⟩⟩,
    enough_for_wide (by decide : 10 ≤ 20) hn⟩

theorem Bridge.listed (h : Bridge S s j C v L R) (hl : L ∈ rowKeys j)
    (hr : R ∈ rowKeys j) (t : Row.Slot) (ρ : ℤ) :
    Window.single (midList S s j C v L R t) ∈ catalog S s j ρ C v := by
  refine mem_filter.mpr ⟨mem_union_right _ (mem_image.mpr ⟨(L,R,t),
    mem_product.mpr ⟨hl,mem_product.mpr ⟨hr,mem_univ _⟩⟩,rfl⟩),?_⟩
  obtain ⟨a,hn,hz⟩ := h.selected t
  exact ⟨⟨a,fun w hw => (hz w hw).1⟩, enough_for_wide le_rfl hn⟩

theorem mem_duoKeys : x ∈ duoKeys j ↔ x.1 ≤ cap j ∧ x.2 ≤ cap j := by
  simp only [duoKeys,mem_product,mem_range,Nat.lt_succ_iff]

theorem free_key (hx : x ∈ duoKeys j) : Row.free x.1 x.2 ∈ rowKeys j :=
  mem_union_left _ (mem_image_of_mem _ hx)

theorem copied_key {a b : ℕ} (ha : a ≤ cap j) (hb : b ≤ cap j) :
    Row.copied a b ∈ rowKeys j :=
  mem_union_right _ (mem_image.mpr ⟨(a,b),mem_duoKeys.mpr ⟨ha,hb⟩,rfl⟩)

theorem side_key (h : ∀ L, A = some L → L ∈ rowKeys j) : A ∈ sideKeys j := by
  cases A with
  | none => exact mem_insert_self ..
  | some L => exact mem_insert_of_mem (mem_image_of_mem _ (h L rfl))

private theorem cap_bound (hk : 1 ≤ (advance j)) : cap j + 1 ≤ 2^(8*(advance j)) := by
  have hx : 0 < (scale (advance j)) := Nat.pow_pos (by decide)
  have h₀ := Nat.mul_le_mul_left (4*copies (advance j)) (show (scale (advance j))/2+1 ≤ (scale (advance j)) by omega)
  have h₁ := Nat.mul_pos (copies_pos (advance j)) hx
  calc
    _ ≤ 8*copies (advance j)*(scale (advance j)) := by
      unfold cap
      rw [Nat.mul_assoc 4,Nat.mul_assoc 4] at h₀
      rw [Nat.mul_assoc 4,Nat.mul_assoc 8]
      omega
    _ = 2^(3+(advance j)+4*(advance j)) := by
      rw [copies,scale,show 8 = (2:ℕ)^3 by decide,← Nat.pow_add, ← Nat.pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private theorem simple_count {n : ℕ} (hn : 1 ≤ n) :
    n * (3*n * (3*n)) + 2*n * (2*n * 4) ≤ 25*n^3 := by
  calc
    _ = 9*n^3 + 16*n^2 := by ring
    _ ≤ 9*n^3 + 16*n^3 := Nat.add_le_add le_rfl (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hn (by decide : 2 ≤ 3)))
    _ = _ := by ring

private theorem keys_bound (hk : 1 ≤ (advance j)) :
    (freeKeys j).card + (midKeys j).card ≤ 2^(32*Segments.cost j) := by
  let n := (duoKeys j).card
  have hn : 1 ≤ n := card_pos.mpr ⟨(0,0),mem_duoKeys.mpr ⟨Nat.zero_le _,Nat.zero_le _⟩⟩
  have hrow : (rowKeys j).card ≤ 2*n := by
    rw [two_mul]
    exact (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
  have hopt : (sideKeys j).card ≤ 3*n := by
    exact (card_insert_le ..).trans ((Nat.add_le_add_right card_image_le 1).trans (by omega))
  have hslots : (univ : Finset Row.Slot).card = 4 := by simp [Row.Slot,Fintype.card_prod]
  have hu : n ≤ 2^(16*(advance j)) := by
    simp only [n,duoKeys,card_product,card_range]
    apply (Nat.mul_le_mul (cap_bound hk) (cap_bound hk)).trans
    rw [← Nat.pow_add,show 8*(advance j)+8*(advance j) = 16*(advance j) by omega]
  have hm : 10*(advance j) ≤ Segments.cost j := Nat.mul_div_le _ _
  simp only [freeKeys,midKeys,card_product,hslots]
  calc
    _ ≤ n * (3*n * (3*n)) + 2*n * (2*n * 4) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hopt hopt))
        (Nat.mul_le_mul hrow (Nat.mul_le_mul_right 4 hrow))
    _ ≤ 25*n^3 := simple_count hn
    _ ≤ 2^5*(2^(16*(advance j)))^3 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hu _)
    _ = 2^(5+16*(advance j)*3) := by rw [← Nat.pow_mul, ← Nat.pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- One catalog works for all grids. In particular the optional
exponent d in Completion can be zero. -/
theorem catalog_card (st : Stage S s j) (ρ : ℤ) (C : ℕ → ℤ) (v : ℕ → ℕ) :
    (catalog S s j ρ C v).card ≤ 2^(32*Segments.cost j) :=
  (card_filter_le ..).trans ((card_union_le ..).trans
    ((Nat.add_le_add card_image_le card_image_le).trans (keys_bound st.large.pos)))

end
end GN06.ColumnGraph.Concrete.Joint
