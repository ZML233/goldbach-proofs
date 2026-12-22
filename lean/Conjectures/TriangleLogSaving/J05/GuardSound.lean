import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

lemma slot_mask : check 1075 (fun i => decide (
    (((2:ℕ)^(1360*9)-1)/(2^1360-1)).testBit (68*i) = true → i % 20 = 0)) = true := by
  decide +kernel

lemma skip_slot {i j : ℕ} (hi : i < 915) (hj : j < 1075)
    (h : (slots i).testBit (68*j) = true) : kind j = i := by
  unfold slots at h
  split at h
  · rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
    unfold kind;split <;> omega
  · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    have e := of_decide_eq_true (checked slot_mask (by omega : j-i < 1075))
    have eq := e (by rw [Nat.mul_sub]; exact h.2)
    unfold kind
    split <;> omega

lemma buddy_lt {k : ℕ} (hk : k < 915) : buddy k < 915 := by
  unfold buddy; split_ifs <;> omega

def accepts (x : Item) (e : ℕ) : Prop :=
  if x.both then e ≠ par x.id ∧ (895 ≤ x.id ∨ e ≠ x.id)
  else e ≠ x.id ∧ e ≠ buddy x.id

lemma valid_skip {x : Item} {j : ℕ} (hi : x.id < 915) (hj : j < 1075)
    (ha : accepts x (kind j)) : x.ignore.testBit (68*j) ≠ true := by
  unfold accepts at ha
  unfold Item.ignore
  split <;> rename_i h <;> simp only [h,ite_true] at ha
  · rw [Nat.testBit_or]
    intro H
    rw [Bool.or_eq_true] at H
    rcases H with e|e
    · exact ha.1 (skip_slot ((par_lt _).trans (by decide)) hj e)
    · split at e
      · simp at e
      · have := skip_slot hi hj e
        unfold Item.tower at *
        simp_all
  · rw [Nat.testBit_or]
    intro H
    rw [Bool.or_eq_true] at H
    rcases H with e|e
    · exact ha.1 (skip_slot hi hj e)
    · exact ha.2 (skip_slot (buddy_lt hi) hj e)

structure Context (t : Three) (e : ℕ) : Prop where
  hx : t.x.id < 915
  hy : t.y.id < 915
  hz : t.z.id < 915
  ex : accepts t.x e
  ey : accepts t.y e
  ez : accepts t.z e

lemma readGuard {t : Three} {f : Form} {m j : ℕ} (hj : j < 1075)
    (ct : Context t (kind j)) (hm : m.testBit (68*j) = true)
    (h : guardF f m t.ignore = true) :
    Good (valF f (slot j) (topMark (kind j))) := by
  unfold guardF at h
  have bit := congrArg (fun y : ℕ => y.testBit (68*j)) (beq_iff_eq.mp h)
  apply unpack hj
  simp only [Nat.testBit_and,hm,Nat.testBit_or,Three.ignore,Bool.and_eq_true,
    Bool.or_eq_true] at bit
  have a := valid_skip ct.hx hj ct.ex
  have b := valid_skip ct.hy hj ct.ey
  have c := valid_skip ct.hz hj ct.ez
  tauto

def normMask (t : Three) := if t.top then marks 915 else marks 179
def wideMask (t : Three) := if t.top then marks 1075 else marks 179
def flatMask : ℕ := marks 1075 ^^^ marks 179

lemma markBits {j} (hj : j < 1075) :
    (marks 1075).testBit (68*j) = true ∧
    (marks 915).testBit (68*j) = decide (j<915) ∧
    (marks 179).testBit (68*j) = decide (j<179) := by
  have e := checked marks_ok hj
  simp only [checkMarks,Bool.and_eq_true,beq_iff_eq] at e
  exact ⟨e.1.1,e.1.2,e.2⟩

lemma normBit {t : Three} {j} (hj : j < 915) (h : t.top = true ∨ j < 179) :
    (normMask t).testBit (68*j) = true := by
  have he := markBits (by omega : j < 1075)
  unfold normMask
  split
  · rw [he.2.1,decide_eq_true hj]
  rw [he.2.2,decide_eq_true_eq]
  tauto

lemma wideBit {t : Three} {j} (hj : j < 1075) (h : t.top = true ∨ j < 179) :
    (wideMask t).testBit (68*j) = true := by
  have he := markBits hj
  unfold wideMask
  split
  · exact he.1
  rw [he.2.2,decide_eq_true_eq]
  tauto

lemma flatBit {j} (hj : j < 1075) (h : 179 ≤ j) :
    flatMask.testBit (68*j) = true := by
  have he := markBits hj
  rw [flatMask,Nat.testBit_xor,he.1,he.2.2,decide_eq_false h.not_gt]
  rfl

lemma kind_self {i} (hi : i < 915) : kind i = i := by
  unfold kind; split <;> omega

lemma slot_early {i} (hi : i < 915) : slot i = base i := by
  simp only [slot,kind_self hi,slotAmp,ite_eq_left hi,zero_smul,add_zero]

def trial (k i : ℕ) := i + 20*(k+1)

lemma trial_ok {i k} (hi : i < 915) (lo : 895 ≤ i) (hk : k < 8) :
    trial k i < 1075 ∧ kind (trial k i) = i ∧
    slot (trial k i) = base i + ((16:ℤ)^k * scale i) • direction := by
  unfold trial
  have eq : kind (i+20*(k+1)) = i := by unfold kind;split <;> omega
  refine ⟨by omega,eq,?_⟩
  simp only [slot,eq,slotAmp,ite_eq_right (show ¬i+20*(k+1) < 915 by omega),
    show (i+20*(k+1)-915)/20=k by omega,mul_comm (scale i)]
end JFive
