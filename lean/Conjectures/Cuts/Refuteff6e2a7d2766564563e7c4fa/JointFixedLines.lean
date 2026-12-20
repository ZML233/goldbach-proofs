import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointFixedSieve
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointFixedInput

/-! Signed progression indices for the same physical center at both
ends. The anchor is a member of the input list, so its two required
coprimality statements are already among the protected labels. -/

namespace GN06.ColumnGraph.Concrete.Joint.Fixed

open GN06.JointSieve GN06.Segments GN06.Ordinary GN06.OrdinaryCRT GN06.Obstruction
open GN06.ColumnCRT GN06.Translate.Bounded GN06.ReuseRows Finset
noncomputable section
open scoped Classical

variable {S : Segment} {s j : ℕ} {p d : Duo} {ρ : ℤ} {C : ℕ → ℤ} {v : ℕ → ℕ}

variable {M X N k w c : ℕ} {a : ℤ} {A : Finset ℕ} {side : Bool} {t : Row.Slot}

def move (M : ℕ) (p d : Duo) : Duo := (p.1+M*d.1,p.2+M*d.2)

theorem move_coord (M : ℕ) (p d : Duo) (i : Bool) :
    coord (move M p d) i = coord p i + M * Plan.coord d i := by
  cases i <;> rfl

theorem move_injective (hM : 0 < M) (p : Duo) : Function.Injective (move M p) := by
  intro a b h
  apply Prod.ext
  · exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel (congrArg Prod.fst h))
  · exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel (congrArg Prod.snd h))

theorem line_move (M a : ℕ) {y : ℕ} (hy : y ∈ range N) :
    InLine M N (a:ℤ) (a+M*y) := by
  refine ⟨y,mem_Icc.mpr ?_,by push_cast; rfl⟩
  have := mem_range.mp hy
  omega

theorem line_zero (M a : ℕ) (hn : 0 < N) : InLine M N (a:ℤ) a :=
  ⟨0,mem_Icc.mpr (by omega),by simp⟩

def signed (b : Bool) : ℤ := if b then 1 else -1

theorem neighbor_cast (hw : 0 < w) (b : Bool) :
    (neighbor w b:ℤ) = w + signed b := by
  cases b <;> simp [neighbor,signed]
  omega

def diff (side : Bool) (t : Row.Slot) (w : ℕ) (i : Bool) (y : ℕ) : ℤ :=
  if side then (y:ℤ) - neighbor w i else (w:ℤ) - neighbor y t.2

def amount (side : Bool) (t : Row.Slot) (w : ℕ) (i : Bool) (y : ℕ) : ℕ :=
  if side then y - neighbor w i else w - neighbor y t.2

theorem diff_prime {i : Bool} {y : ℕ} (hb : inBand X (diff side t w i y))
    (hp : (diff side t w i y).toNat.Prime) : PrimeAt X (amount side t w i y) := by
  have he : amount side t w i y = (diff side t w i y).toNat := by
    cases side <;> simp only [amount,diff,Bool.false_eq_true,↓reduceIte] <;> omega
  rw [he]
  obtain ⟨hl,hu⟩ := hb
  exact ⟨hp,by omega,by omega⟩

def indexOf (M c : ℕ) (side : Bool) (w : ℕ) : ℤ :=
  let z := ((w:ℤ)-c)/(M:ℤ)
  if side then -z else z

theorem linear (hw : InLine M N a w) (hc : InLine M N a c) (side : Bool) :
    (M:ℤ) * indexOf M c side w = if side then (c:ℤ)-w else (w:ℤ)-c := by
  obtain ⟨r,_,hr⟩ := hw
  obtain ⟨s,_,hs⟩ := hc
  have hd : (M:ℤ) ∣ (w:ℤ)-c := ⟨r-s,by rw [mul_sub]; omega⟩
  cases side <;> simp only [indexOf,Bool.false_eq_true,↓reduceIte,mul_neg]
    <;> rw [mul_comm,Int.ediv_mul_cancel hd]
  omega

theorem line_card_eq (hs : ∀ w ∈ A, InLine M N a w) (hc : c ∈ A) (side : Bool) :
    (A.image (indexOf M c side)).card = A.card := by
  apply card_image_of_injOn
  intro u hu v hv he
  have hl := linear (hs u hu) (hs c hc) side
  rw [he,linear (hs v hv) (hs c hc)] at hl
  cases side <;> simp at hl <;> exact hl.symm

def runs (side : Bool) (t : Row.Slot) (i : Bool) : Bool := side || (i == t.1)

def sheet (M : ℕ) (p : Duo) (side : Bool) (t : Row.Slot) (c : ℕ) (A : Finset ℕ) :
    Sheet where
  xs := A.image (indexOf M c side)
  rev := !side
  active := runs side t
  origin := fun i => diff side t c i (coord p i)

theorem evaluate (hw : InLine M N a w) (hc : InLine M N a c)
    (hp : ∀ i, 0 < coord p i) (hw' : 0 < w) (hc' : 0 < c)
    (side : Bool) (t : Row.Slot) (A : Finset ℕ) (i : Bool) (y : ℕ) :
    (sheet M p side t c A).entry M i (indexOf M c side w) y =
      diff side t w i (coord p i + M*y) := by
  have h := linear hw hc side
  have hy : 0 < coord p i + M*y := Nat.add_pos_left (hp i) _
  cases side <;>
    simp only [sheet,Sheet.entry,diff,shift,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ↓reduceIte,neighbor_cast hc',neighbor_cast hw',neighbor_cast hy,neighbor_cast (hp i),
      Nat.cast_add,Nat.cast_mul,mul_add,mul_neg] at h ⊢ <;> omega

/-- An input list and the bounds for the labels which vary. -/
structure Input (M X k N : ℕ) (p : Duo) (side : Bool) (t : Row.Slot) (a : ℤ) (A : Finset ℕ) :
    Prop where
  many : N ≤ A.card*k^6
  lines : ∀ w ∈ A, InLine M N a w
  pos : ∀ w ∈ A, 0 < w
  safe : ∀ w ∈ A, ∀ i, runs side t i → ∀ y,
    InLine M N (coord p i : ℤ) y → Protected M X (diff side t w i y)

theorem Input.ready (h : Input M X k N p side t a A)
    (hp : ∀ i, 0 < coord p i) (hn : 0 < N) (hc : c ∈ A) :
    (sheet M p side t c A).Ready M X k N := by
  have he : (sheet M p side t c A).xs.card = A.card := line_card_eq h.lines hc side
  refine ⟨he.le.trans ?_,by rw [he]; exact h.many,?_,?_⟩
  · apply le_trans _ (line_card M N a)
    exact card_le_card fun w hw => (h.lines w hw).mem
  · intro i hi
    exact (h.safe c hc i hi _ (line_zero M _ hn)).1
  · intro i hi y hy x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    rw [evaluate (h.lines w hw) (h.lines c hc) hp (h.pos w hw) (h.pos c hc)]
    exact (h.safe w hw i hi _ (line_move M _ hy)).2

theorem Input.restrict (h : Input M X k N p side t a A)
    (hp : ∀ i, 0 < coord p i) (hc : c ∈ A) (hd : d ∈ range N ×ˢ range N)
    (hm : let T := sheet M p side t c A
          6*N ≤ (T.xs.filter (T.genuine M d)).card*k^12) :
    ∃ B ⊆ A, N ≤ B.card*k^20 ∧ ∀ w ∈ B, ∀ i, runs side t i →
      PrimeAt X (amount side t w i (coord (move M p d) i)) := by
  let T := sheet M p side t c A
  let B := A.filter fun w => T.genuine M d (indexOf M c side w)
  have hs : T.xs.filter (T.genuine M d) ⊆ B.image (indexOf M c side) := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,he⟩,rfl⟩
  refine ⟨B,filter_subset _ _,?_,?_⟩
  · have hk : 0 < k := by
      have hn := mem_range.mp (mem_product.mp hd).1
      by_contra! hz
      have hk' : k = 0 := by omega
      have h' := h.many
      simp [hk'] at h'
      omega
    apply (Nat.le_mul_of_pos_left _ (by decide : 0 < 6)).trans
    apply le_trans hm
    exact Nat.mul_le_mul ((card_le_card hs).trans card_image_le)
      (Nat.pow_le_pow_right hk (by decide))
  · intro w hw i hi
    obtain ⟨hw,he⟩ := mem_filter.mp hw
    have he' := he i hi
    rw [evaluate (h.lines w hw) (h.lines c hc) hp (h.pos w hw) (h.pos c hc)] at he'
    rw [move_coord]
    exact diff_prime (h.safe w hw i hi _ (line_move M _ (Sheet.coord_mem hd i))).2 he'

end
end GN06.ColumnGraph.Concrete.Joint.Fixed
