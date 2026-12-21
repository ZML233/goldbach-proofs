import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Master

/- On a strip of three columns the middle column uses an entire interval
   of starts. Each outer column uses only half. We may forbid two
   consecutive starts in the middle and one at each outer column. -/
namespace EvenLift
open Finset Equiv
open scoped Fin.CommRing

variable {w : ℕ} [NeZero w]
def active (L : ℕ) (s j : Fin w) := (j-s).val < L
def arm (L : ℕ) (s j : Fin w) (right : Bool) :=
  active L s j ∧ ((j-s).val % 2 = 1 ↔ right = true)

omit [NeZero w] in
lemma arm_active {L} {s j : Fin w} {b} (h : arm L s j b) : active L s j := h.1

omit [NeZero w] in
lemma one_arm {L} {s j : Fin w} (h : active L s j) :
    arm L s j false ∨ arm L s j true := by
  simp [arm,h]; omega

lemma act_shift {L} (hL : L < w) {s j : Fin w} (h : active L s j) :
    (j+1-s).val = (j-s).val+1 := by
  have hl : 1 < w := by unfold active at h; omega
  rw [show j+1-s = j-s+1 by abel,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt hl,
    Nat.mod_eq_of_lt (by unfold active at h; omega : (j-s).val+1 < w)]

lemma arm_sep {L} (hL : L < w) {s j : Fin w} {b : Bool} (h : arm L s j b) :
    ¬ arm L s (j+1) b := by
  intro u
  have he := h.2.trans u.2.symm
  rw [act_shift hL h.1] at he
  omega

lemma arm_live {L} (hl : 2 ≤ L) (hw : L < w) (s : Fin w) (b : Bool) :
    ∃ j, arm L s j b := by
  cases b
  · exact ⟨s,by simp [arm,active,show 0<L by omega]⟩
  · refine ⟨s+1,?_⟩
    simp only [arm,active,add_sub_cancel_left,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<w)]
    simp [show 1<L by omega]

lemma act_cast {L} {j : ℕ} (hl : L ≤ w) (hj : j < L) (s : Fin w) :
    active L s (s+j) := by
  simpa only [active,add_sub_cancel_left,Fin.val_natCast,Nat.mod_eq_of_lt (hj.trans_le hl)] using hj

lemma act_index {L} {s j : Fin w} (h : active L s j) : ∃ t : Fin L, s + t.val = j := by
  refine ⟨⟨(j-s).val,h⟩,?_⟩
  simp

lemma inside_arm {L} (hL : L < w) {s j : Fin w} {b : Bool} (h : arm L s j b)
    (first : 0 < (j-s).val) (last : (j-s).val+1 < L) :
    arm L s (j-1) (!b) ∧ arm L s (j+1) (!b) := by
  have hp : (j-1-s).val + 1 = (j-s).val := by
    rw [show j-1-s = j-s-1 by abel,Fin.sub_val_of_le]
    · rw [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < w)]; omega
    · rw [Fin.le_def,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < w)]; omega
  have hn := act_shift hL h.1
  have hu := h.2
  cases b <;> simp [arm,active] at hu ⊢ <;> omega

lemma tail_arm {L} (even : Even L) {s j i : Fin w} {b : Bool}
    (h : arm L s j b) (g : arm L s i b)
    (hj : ¬ (0 < (j-s).val ∧ (j-s).val+1 < L))
    (hi : ¬ (0 < (i-s).val ∧ (i-s).val+1 < L)) : j=i := by
  have t := h.2.trans g.2.symm
  have a := h.1
  have d := g.1
  unfold active at a d
  rw [Nat.even_iff] at even
  exact sub_left_injective (Fin.ext (show (j-s).val = (i-s).val by omega))

theorem avoid (L : ℕ) (he : Even L) (hn : 2*(L+1) ≤ w)
    (x y z : Fin w) :
    ∃ s : Fin w, ¬arm L s x false ∧ ¬active L s y ∧ ¬active L s (y+1) ∧ ¬arm L s z true := by
  classical
  let A := (range (L/2)).image fun j => x - ((2*j : ℕ) : Fin w)
  let B := (range (L+1)).image fun j : ℕ => (y+1) - (j : Fin w)
  let C := (range (L/2)).image fun j => z - ((2*j+1 : ℕ) : Fin w)
  have a : A.card ≤ L/2 := card_image_le.trans (card_range _).le
  have b : B.card ≤ L+1 := card_image_le.trans (card_range _).le
  have c : C.card ≤ L/2 := card_image_le.trans (card_range _).le
  have room : (A ∪ B ∪ C).card < Fintype.card (Fin w) := by
    rw [Fintype.card_fin]
    have := card_union_le A B
    have := card_union_le (A ∪ B) C
    omega
  obtain ⟨s,hs⟩ := HamOdd.Place.fresh room
  simp only [mem_union,not_or] at hs
  have sub (v : Fin w) : v - ((v-s).val : Fin w) = s := by simp
  refine ⟨s,?_,?_,?_,?_⟩
  · intro h
    apply hs.1.1
    have h1 := h.1
    have h2 := h.2
    unfold active at h1
    rw [Nat.even_iff] at he
    simp only [Bool.false_eq_true,iff_false] at h2
    refine mem_image.mpr ⟨(x-s).val/2,mem_range.mpr (by omega),?_⟩
    rw [show 2*((x-s).val/2)=(x-s).val by omega,sub]
  · intro h
    apply hs.1.2
    unfold active at h
    refine mem_image.mpr ⟨(y-s).val+1,mem_range.mpr (by omega),?_⟩
    simp
  · intro h
    apply hs.1.2
    unfold active at h
    exact mem_image.mpr ⟨(y+1-s).val,mem_range.mpr (by omega),sub _⟩
  · intro h
    apply hs.2
    have h1 := h.1
    have h2 := h.2
    unfold active at h1
    rw [Nat.even_iff] at he
    simp only [iff_true] at h2
    refine mem_image.mpr ⟨(z-s).val/2,mem_range.mpr (by omega),?_⟩
    rw [show 2*((z-s).val/2)+1=(z-s).val by omega,sub]

lemma odd_room {t : ℕ} (ht : Odd t) (h : t ∣ w) (hw : Even w) : 2*t ≤ w := by
  obtain ⟨c,hc⟩ := h
  have nz := NeZero.ne w
  have odd : c ≠ 1 := by
    intro e
    rw [e,mul_one] at hc
    exact Nat.not_even_iff_odd.mpr ht (hc ▸ hw)
  have pos : c ≠ 0 := fun e => nz (by rw [hc,e,mul_zero])
  rw [hc,mul_comm 2 t]
  exact Nat.mul_le_mul_left t (by omega : 2 ≤ c)

end EvenLift
