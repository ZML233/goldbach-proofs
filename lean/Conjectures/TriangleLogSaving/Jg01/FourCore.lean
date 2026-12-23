import Conjectures.TriangleLogSaving.Jg01.Data

namespace Conjectures.TriangleLogSaving.Jg01Four
open Jg01Data

def excZW (z w : ℕ) : Prop := (z=13 ∧ w=160) ∨ (z=160 ∧ w=13)
def excXY (x y : ℕ) : Bool := x==110 && y==145

def early (e : Bool) (s t : ℕ) : Bool :=
  s == 0 || t == 0 || (e &&
    ((s == 2^13 && t == 2^160) || (s == 2^160 && t == 2^13)))

def cover (e : Bool) : List (Fin 179) → ℕ → ℕ → ℕ → Bool
  | _, 0, _, _ => true
  | [], _+1, s, t => early e s t
  | i::is, k+1, s, t =>
    early e s t || (let a := s &&& mask i; let b := t &&& mask i
                    let a' := s ^^^ a; let b' := t ^^^ b
                    cover e is k a b && cover e is k a' b' &&
                    cover e is (k+1) a b' && cover e is (k+1) a' b)

def same (z w : ℕ) (i : Fin 179) : Bool := (mask i).testBit z == (mask i).testBit w
def sep (x y : ℕ) (i : Fin 179) : Bool := (mask i).testBit x != (mask i).testBit y

private theorem not_early {e : Bool} {s t z w : ℕ} (hz : s.testBit z = true)
    (hw : t.testBit w = true) (hne : e = true → ¬excZW z w) : early e s t = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [early,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with (rfl|rfl)|⟨he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · simp at hz
  · simp at hw
  · simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hz hw
    exact hne he (Or.inl ⟨hz.symm,hw.symm⟩)
  · simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hz hw
    exact hne he (Or.inr ⟨hz.symm,hw.symm⟩)

theorem cover_sound {e : Bool} {z w : ℕ} (hne : e = true → ¬excZW z w)
    (is : List (Fin 179)) (k s t : ℕ) (hz : s.testBit z = true)
    (hw : t.testBit w = true) (h : cover e is k s t = true) :
    k ≤ (is.filter (same z w)).length := by
  induction is generalizing k s t with
  | nil =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k => simp [cover, not_early hz hw hne] at h
  | cons i is ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      simp only [cover,not_early hz hw hne,Bool.false_or,Bool.and_eq_true] at h
      cases hi : (mask i).testBit z <;> cases hj : (mask i).testBit w
      · have u := ih k _ _ (by simp [Nat.testBit_xor,hz,hi] : (s ^^^ (s &&& mask i)).testBit z = true)
            (by simp [Nat.testBit_xor,hw,hj] : (t ^^^ (t &&& mask i)).testBit w = true) h.1.1.2
        simpa [same,hi,hj,List.filter_cons] using Nat.succ_le_succ u
      · have u := ih (k+1) _ _ (by simp [Nat.testBit_xor,hz,hi] : (s ^^^ (s &&& mask i)).testBit z = true)
            (by simp [hw,hj] : (t &&& mask i).testBit w = true) h.2
        simpa [same,hi,hj,List.filter_cons] using u
      · have u := ih (k+1) _ _ (by simp [hz,hi] : (s &&& mask i).testBit z = true)
            (by simp [Nat.testBit_xor,hw,hj] : (t ^^^ (t &&& mask i)).testBit w = true) h.1.2
        simpa [same,hi,hj,List.filter_cons] using u
      · have u := ih k _ _ (by simp [hz,hi] : (s &&& mask i).testBit z = true)
            (by simp [hw,hj] : (t &&& mask i).testBit w = true) h.1.1.1
        simpa [same,hi,hj,List.filter_cons] using Nat.succ_le_succ u

def dm : ℕ := (2^175-1) ^^^ (2^105 ||| 2^109 ||| 2^115 ||| 2^129)
def dom (x y : ℕ) : ℕ := dm ^^^ (2^x ||| 2^y)

theorem dom_bit {x y z : ℕ} (h : z ∈ D) (hx : x ≠ z) (hy : y ≠ z) :
    (dom x y).testBit z = true := by
  simp [D] at h
  simp only [dom,dm,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one]
  simp [h.1,Ne.symm h.2.1,Ne.symm h.2.2.1,Ne.symm h.2.2.2.1,Ne.symm h.2.2.2.2,hx,hy]

def ids : ℕ → ℕ → List (Fin 179)
  | 0, _ => []
  | k+1, n => if n=0 then [] else Fin.ofNat 179 (n % 256-1) :: ids k (n/256)

private def collisions (a b c d : ℕ) : ℕ :=
  (a &&& b) ||| (a &&& c) ||| (a &&& d) ||| (b &&& c) ||| (b &&& d) ||| (c &&& d)

def fast (s : ℕ) : List (Fin 179) → Bool
  | [a,b,c,d] => (s &&& collisions (mask a) (mask b) (mask c) (mask d)) == 0
  | _ => false

private def conflict (a b c d : Bool) : Bool :=
  a && b || a && c || a && d || b && c || b && d || c && d

private theorem fourTruth : ∀ a b c d A B C D : Bool,
    conflict a b c d = false → conflict A B C D = false →
    2 ≤ (if d == D then 1 else 0) + (if c == C then 1 else 0) +
         (if b == B then 1 else 0) + (if a == A then 1 else 0) := by decide +kernel

private theorem fast_sound {l : List (Fin 179)} {s z w : ℕ} (hz : s.testBit z = true)
    (hw : s.testBit w = true) (h : fast s l = true) :
    2 ≤ (l.filter (same z w)).length := by
  match l with
  | [a,b,c,d] =>
    simp only [fast,beq_iff_eq] at h
    have hz' := congrArg (fun n : ℕ => n.testBit z) h
    have hw' := congrArg (fun n : ℕ => n.testBit w) h
    simp only [collisions,Nat.testBit_and,Nat.testBit_or,hz,hw,Bool.true_and,Nat.zero_testBit] at hz' hw'
    rw [←List.countP_eq_length_filter]
    simp only [List.countP_cons,List.countP_nil,Nat.zero_add,same]
    exact fourTruth _ _ _ _ _ _ _ _ hz' hw'
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp [fast] at h


def ok (x y code : ℕ) : Bool :=
  let l := ids 24 code
  decide l.Nodup && l.all (sep x y) && (fast (dom x y) l || cover (excXY x y) l 2 (dom x y) (dom x y))

def K (x y z w : ℕ) : Finset (Finset ℕ) :=
  G.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (z ∈ U ↔ w ∈ U)

theorem ok_sound {x y z w code : ℕ} (h : ok x y code = true) (xD : x ∈ D)
    (yD : y∈D) (zD : z∈D) (wD : w∈D) (xz : x ≠ z) (xw : x ≠ w)
    (yz : y ≠ z) (yw : y ≠ w) (hne : excXY x y = true → ¬excZW z w) :
    2 ≤ (K x y z w).card := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  let l := (ids 24 code).filter (same z w)
  have nd : l.Nodup := h.1.1.filter _
  have hl : 2 ≤ l.length := by
    have hh := h.2
    simp only [Bool.or_eq_true] at hh
    rcases hh with hfast|hcover
    · exact fast_sound (dom_bit zD xz yz) (dom_bit wD xw yw) hfast
    · exact cover_sound hne _ _ _ _ (dom_bit zD xz yz) (dom_bit wD xw yw) hcover
  have sub : l.toFinset.image row ⊆ K x y z w := by
    intro U hU
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨hi₀,his⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi : i ∈ l)
    have hip := h.1.2 i hi₀
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,?_⟩
    simp only [mem_row,xD,yD,zD,wD,true_and]
    simp only [sep, same] at hip his
    cases ax : (mask i).testBit x <;> cases ay : (mask i).testBit y <;>
      cases az : (mask i).testBit z <;> cases aw : (mask i).testBit w <;>
      simp_all
  have hh := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ row_inj,List.toFinset_card_of_nodup nd] at hh
  exact hl.trans hh


theorem dm_bit {z : ℕ} (h : z ∈ D) : dm.testBit z=true := by
  simp [D] at h
  simp only [dm,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one]
  simp [h.1,Ne.symm h.2.1,Ne.symm h.2.2.1,Ne.symm h.2.2.2.1,Ne.symm h.2.2.2.2]

def checkAt (x y code : ℕ) : Bool :=
  !(decide (x<y) && dm.testBit x && dm.testBit y) || ok x y code

def GoodBlock (base len : ℕ) : Prop := ∀ x, base ≤ x → x < base+len →
  ∀ y, x ∈ D → y ∈ D → x < y → ∃ code, ok x y code = true

theorem checkedBlock (base len : ℕ) (data : Array ℕ)
    (h : ∀ q : Fin len, ∀ j : Fin 175,
      checkAt (base+q.val) j.val data[q.val*175+j.val]! = true) : GoodBlock base len := by
  intro x hxb hxe y xD yD hxy
  have hy : y<175 := Finset.mem_range.mp (Finset.mem_sdiff.mp yD).1
  let q : Fin len := ⟨x-base,by omega⟩
  specialize h q ⟨y,hy⟩
  have eqx : base+q.val=x := by dsimp [q]; omega
  use data[q.val*175+y]!
  simpa [checkAt,eqx,hxy,dm_bit xD,dm_bit yD] using h

end Conjectures.TriangleLogSaving.Jg01Four
