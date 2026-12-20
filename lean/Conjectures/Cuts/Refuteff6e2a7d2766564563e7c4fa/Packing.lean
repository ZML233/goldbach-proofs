import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.PackingCount
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ReuseRows

/-! Integer geometry of the packing. An origin indexes an entire
binary grid. The column at word ω is translated by the sum of the
selected spacings, with no rounding of any physical coordinate. -/

namespace GN06.Packing

open Finset GN06.Reuse GN06.ReuseBridge

noncomputable section

open scoped Classical

def offset (Δ : ℕ → ℕ) (d : ℕ) (ω : Bits) : ℕ :=
  ∑ i ∈ range d, if ω i then Δ i else 0

def expand (B : Finset ℕ) (j W : ℕ) : Finset ℕ :=
  ((range j) ×ˢ B).image (fun x => x.1 * W + x.2)

def bases (w b : ℕ) (Δ : ℕ → ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | d+1 => expand (bases w b Δ d) (fan w b Δ d) (width w b Δ d)

def pool (w b : ℕ) (Δ : ℕ → ℕ) (d m : ℕ) : Finset ℕ :=
  (expand (bases w b Δ d) (outer w b Δ d m) (width w b Δ d)).image
    (fun x => x + (b+3)*w)

def Gap (l x y : ℕ) : Prop := x + l = y ∨ x + 2*l ≤ y

def Apart (l x y : ℕ) : Prop := Gap l x y ∨ Gap l y x

/-- A single column fits exactly. A larger block leaves at least
one empty slot at its right end, including after the last copy. -/
structure Fits (B : Finset ℕ) (Δ : ℕ → ℕ) (d l W : ℕ) : Prop where
  fits : ∀ x ∈ B, ∀ ω ∈ words d, x + offset Δ d ω + l ≤ W
  tail : ∀ x ∈ B, ∀ ω ∈ words d, W = l ∨ x + offset Δ d ω + 2*l ≤ W
  apart : ∀ x ∈ B, ∀ ω ∈ words d, ∀ y ∈ B, ∀ η ∈ words d,
    x ≠ y ∨ ω ≠ η → Apart l (x + offset Δ d ω) (y + offset Δ d η)

variable {Δ : ℕ → ℕ} {w b d k i j l m W x y X Y : ℕ} {B : Finset ℕ} {ω η : Bits}

theorem offset_write (Δ : ℕ → ℕ) (d : ℕ) (ω : Bits) (v : Bool) :
    offset Δ (d+1) (write ω d v) = offset Δ d ω + if v then Δ d else 0 := by
  rw [offset,sum_range_succ,offset]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have hne : i ≠ d := (mem_range.mp hi).ne
    simp only [write,hne,ite_false]
  · simp [write]

theorem split_word (h : ω ∈ words (d+1)) :
    ∃ η ∈ words d, ∃ v, ω = write η d v := by
  rw [words,mem_union] at h
  rcases h with h | h
  · obtain ⟨η,hη,rfl⟩ := mem_image.mp h
    exact ⟨η,hη,false,rfl⟩
  · obtain ⟨η,hη,rfl⟩ := mem_image.mp h
    exact ⟨η,hη,true,rfl⟩

theorem expand_mem : x ∈ expand B j W ↔ ∃ i < j, ∃ y ∈ B, i*W + y = x := by
  simp [expand,Prod.exists]
  exact ⟨fun ⟨i,y,⟨h1,h2⟩,h3⟩ => ⟨i,h1,y,h2,h3⟩,
    fun ⟨i,h1,y,h2,h3⟩ => ⟨i,y,⟨h1,h2⟩,h3⟩⟩

theorem step_le (h : i < j) (W : ℕ) : i*W+W ≤ j*W := by
  simpa only [Nat.succ_mul] using Nat.mul_le_mul_right W h

theorem step_gap (h : i < j) (W : ℕ) : Gap W (i*W) (j*W) := by
  by_cases ht : i + 1 = j
  · exact Or.inl (by rw [← ht,Nat.succ_mul])
  have ht' := step_le (show i+1 < j by omega) W
  rw [Nat.succ_mul] at ht'
  exact Or.inr (by omega)

theorem Gap.across (h : Gap W X Y) (ha : x+l ≤ W)
    (ht : W = l ∨ x + 2*l ≤ W) (hb : y+l ≤ W) :
    Gap l (X+x) (Y+y) := by
  unfold Gap at *
  omega

theorem Fits.lt_width (h : Fits B Δ d l W) (hl : 0 < l) (hx : x ∈ B) : x < W := by
  have hpos : 0 < (words d).card := by rw [card_words]; exact Nat.pow_pos (by decide)
  obtain ⟨ω,hω⟩ := card_pos.mp hpos
  have := h.fits x hx ω hω
  omega

theorem Fits.expand_card (h : Fits B Δ d l W) (hl : 0 < l) (j : ℕ) :
    (expand B j W).card = j * B.card := by
  unfold expand
  rw [card_image_of_injOn, card_product, card_range]
  rintro ⟨i,x⟩ hx ⟨k,y⟩ hy he
  have hx' := h.lt_width hl (mem_product.mp hx).2
  have hy' := h.lt_width hl (mem_product.mp hy).2
  change x < W at hx'
  change y < W at hy'
  change i*W+x = k*W+y at he
  rcases lt_trichotomy i k with hi | hi | hi
  · have := step_le hi W
    omega
  · subst k
    exact Prod.ext rfl (Nat.add_left_cancel he)
  · have := step_le hi W
    omega

theorem Fits.expanded_bound (h : Fits B Δ d l W) (hx : x ∈ expand B j W)
    (hω : ω ∈ words d) : x + offset Δ d ω + l ≤ j*W := by
  obtain ⟨i,hi,x,ha,rfl⟩ := expand_mem.mp hx
  have := h.fits x ha ω hω
  have := step_le hi W
  omega

theorem Fits.expanded_apart (h : Fits B Δ d l W)
    (hx : x ∈ expand B j W) (hω : ω ∈ words d) (hy : y ∈ expand B j W)
    (hη : η ∈ words d) (hne : x ≠ y ∨ ω ≠ η) :
    Apart l (x + offset Δ d ω) (y + offset Δ d η) := by
  obtain ⟨i,_,x,ha,rfl⟩ := expand_mem.mp hx
  obtain ⟨k,_,y,hb,rfl⟩ := expand_mem.mp hy
  rw [Nat.add_assoc, Nat.add_assoc (k*W)]
  rcases lt_trichotomy i k with hi | hi | hi
  · exact Or.inl ((step_gap hi W).across (h.fits _ ha _ hω) (h.tail _ ha _ hω) (h.fits _ hb _ hη))
  · subst k
    have he := h.apart _ ha _ hω _ hb _ hη
      (hne.imp_left (fun h hx => h (by rw [hx])))
    unfold Apart Gap at *
    omega
  · exact Or.inr ((step_gap hi W).across (h.fits _ hb _ hη) (h.tail _ hb _ hη) (h.fits _ ha _ hω))


theorem Fits.double (h : Fits B Δ d l W)
    (hl : l ≤ W) (ht : j * W + W ≤ Δ d) :
    Fits (expand B j W) Δ (d+1) l (2 * Δ d) := by
  have headroom (x) (hx : x ∈ expand B j W) (ω) (hω : ω ∈ words d) :
      x + offset Δ d ω + 2*l ≤ Δ d := by
    have := h.expanded_bound hx hω
    omega
  have room (x) (hx : x ∈ expand B j W) (ω) (hω : ω ∈ words (d+1)) :
      x + offset Δ (d+1) ω + 2*l ≤ 2 * Δ d := by
    obtain ⟨η,hη,v,rfl⟩ := split_word hω
    rw [offset_write]
    have := headroom x hx η hη
    split <;> omega
  refine ⟨fun x hx ω hω => by have := room x hx ω hω; omega,
    fun x hx ω hω => Or.inr (room x hx ω hω),?_⟩
  intro x hx ω hω y hy η hη hne
  obtain ⟨ω',ho,t,rfl⟩ := split_word hω
  obtain ⟨η',he,u,rfl⟩ := split_word hη
  rw [offset_write,offset_write]
  by_cases hu : t = u
  · subst u
    have ha := h.expanded_apart hx ho hy he (hne.imp_right (fun hn h => hn (by rw [h])))
    unfold Apart Gap at ha ⊢
    omega
  have hx' := headroom x hx ω' ho
  have hy' := headroom y hy η' he
  cases t <;> cases u <;> simp [Apart,Gap] at hu ⊢ <;> omega

variable {D : ℕ}

theorem step_room (hb : 0 < b) (hg : LongSteps w b Δ D) (hi : i < D) :
    width w b Δ i ≤ Δ i :=
  (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 200) hb)
    (by omega : 0 < D))).trans (hg i hi)

theorem span_le (hb : 0 < b) (hg : LongSteps w b Δ D) (hi : i ≤ D) :
    (b+3)*w ≤ width w b Δ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [width]
    have := step_room hb hg (show i < D from hi)
    have := ih (by omega)
    omega

theorem fan_room (hw : 0 < w) (hb : 0 < b) (hg : LongSteps w b Δ D) (hi : i < D) :
    fan w b Δ i * width w b Δ i + width w b Δ i ≤ Δ i := by
  have hw' := width_pos hw hb hg hi.le
  have hq : 1 ≤ Δ i / width w b Δ i :=
    (Nat.le_div_iff_mul_le hw').mpr (by simpa using step_room hb hg hi)
  rw [← Nat.succ_mul, Nat.succ_eq_add_one, fan, Nat.sub_add_cancel hq]
  exact Nat.div_mul_le_self ..

theorem bases_fit (hw : 0 < w) (hb : 0 < b) (hg : LongSteps w b Δ D) (hi : i ≤ D) :
    Fits (bases w b Δ i) Δ i ((b+3)*w) (width w b Δ i) := by
  induction i with
  | zero =>
    constructor
    · simp [bases,width,offset]
    · simp [width]
    · simp [bases,words]
  | succ i ih =>
    rw [bases,width]
    exact (ih (by omega)).double (span_le hb hg (by omega)) (fan_room hw hb hg hi)

theorem bases_card (hw : 0 < w) (hb : 0 < b) (hg : LongSteps w b Δ D) (hi : i ≤ D) :
    (bases w b Δ i).card = ∏ j ∈ range i, fan w b Δ j := by
  induction i with
  | zero => simp [bases]
  | succ i ih =>
    have h := bases_fit hw hb hg (show i ≤ D by omega)
    rw [bases,h.expand_card (Nat.mul_pos (by omega) hw),prod_range_succ, ih (by omega),
      Nat.mul_comm]

theorem pool_card (hw : 0 < w) (hb : 0 < b) (hg : LongSteps w b Δ D) (m : ℕ) :
    (pool w b Δ D m).card * 2^D = outer w b Δ D m * perBlock w b Δ D := by
  rw [pool,card_image_of_injOn]
  · rw [(bases_fit hw hb hg le_rfl).expand_card (Nat.mul_pos (by omega) hw),
      bases_card hw hb hg le_rfl,perBlock,Nat.mul_assoc]
  · exact fun _ _ _ _ h => Nat.add_right_cancel h

theorem pool_room (hw : 0 < w) (hb : 0 < b) (hg : LongSteps w b Δ D)
    (ht : 2*((b+3)*w) ≤ m*w) (hx : x ∈ pool w b Δ D m) (hω : ω ∈ words D) :
    (b+3)*w ≤ x + offset Δ D ω ∧ x + offset Δ D ω + 2*((b+3)*w) ≤ m*w := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  have hh := (bases_fit hw hb hg le_rfl).expanded_bound ha hω
  have houter : outer w b Δ D m * width w b Δ D ≤ m*w - 2*((b+3)*w) :=
    Nat.div_mul_le_self ..
  omega

theorem pool_apart (hw : 0 < w) (hb : 0 < b) (hg : LongSteps w b Δ D)
    (hx : x ∈ pool w b Δ D m) (hω : ω ∈ words D)
    (hy : y ∈ pool w b Δ D m) (hη : η ∈ words D) (hne : x ≠ y ∨ ω ≠ η) :
    Apart ((b+3)*w) (x + offset Δ D ω) (y + offset Δ D η) := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
  have hp := (bases_fit hw hb hg le_rfl).expanded_apart ha hω hc hη
    (hne.imp_left (fun hn h => hn (by rw [h])))
  unfold Apart Gap at *
  omega

theorem pool_enough {I : Finset ℕ} (hw : 0 < w) (hb : 0 < b)
    (hg : LongSteps w b Δ D)
    (ht : 100*b*(2*width w b Δ 0 + width w b Δ D) ≤ m*w)
    (hk : (100*b-1)*(pool w b Δ D m).card ≤ 100*b*I.card) :
    m ≤ (b+4)*(I.card * 2^D) := by
  apply enough hw hb hg ht
  rw [←pool_card hw hb hg m,←Nat.mul_assoc,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ hk

end
end GN06.Packing
