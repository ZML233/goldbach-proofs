import Conjectures.TriangleLogSaving.J05.BankVerified
import Conjectures.TriangleLogSaving.J05.Det

namespace JFive
open Finset

structure Form where
  lin : V
  bias : ℤ

def valF (f : Form) (a : V) (b : ℤ) : ℤ := dot f.lin a + f.bias * b

def subF (f g : Form) : Form := ⟨f.lin - g.lin, f.bias - g.bias⟩

lemma val_sub (f g : Form) (a : V) (b : ℤ) :
    valF (subF f g) a b = valF f a b - valF g a b := by
  simp only [valF,subF,dot_sub]
  ring

def spread : ℕ → ℕ → ℕ
  | 0,v => v
  | k+1,v => let r := spread k v; r ||| (r >>> (2^k))

lemma spread_sound {d v k : ℕ} (h : (spread d v).testBit k = true) :
    ∃ j < 2^d, v.testBit (j+k) = true := by
  induction d generalizing k with
  | zero => exact ⟨0,by decide,by simpa [spread] using h⟩
  | succ d ih =>
    rw [spread] at h
    simp only [Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at h
    rw [pow_succ]
    rcases h with h|h
    · obtain ⟨j,hj,e⟩ := ih h
      exact ⟨j,by omega,e⟩
    obtain ⟨j,hj,e⟩ := ih h
    exact ⟨j+2^d,by omega,by rwa [add_assoc]⟩

def blend (f : Form) (u v w x y : ℕ) : ℕ :=
  low32 (f.lin 0)*u + low32 (f.lin 1)*v + low32 (f.lin 2)*w +
    low32 (f.lin 3)*x + low32 f.bias*y
def inspectF (f : Form) := blend f bank0 bank1 bank2 bank3 bank4

lemma lo_lt (z : ℤ) : low32 z < 4294967296 := by unfold low32 modulus; omega
lemma lo_mod (z : ℤ) : (low32 z : ℤ) ≡ z [ZMOD modulus] := by
  unfold Int.ModEq low32
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : modulus ≠ 0)), Int.emod_emod]

lemma blend_lt (f : Form) (x : V) (y : ℤ) :
    blend f (low32 (x 0)) (low32 (x 1)) (low32 (x 2)) (low32 (x 3)) (low32 y) < lane := by
  have le (a b : ℤ) : low32 a * low32 b ≤ 4294967296 * 4294967296 :=
    Nat.mul_le_mul (lo_lt _).le (lo_lt _).le
  have := le (f.lin 0) (x 0)
  have := le (f.lin 1) (x 1)
  have := le (f.lin 2) (x 2)
  have := le (f.lin 3) (x 3)
  have := le f.bias y
  unfold blend lane
  omega

lemma bank_eq {i : ℕ} (hi : i < 1075) :
    band bank0 i = low32 (slot i 0) ∧ band bank1 i = low32 (slot i 1) ∧
    band bank2 i = low32 (slot i 2) ∧ band bank3 i = low32 (slot i 3) ∧
    band bank4 i = low32 (topMark (kind i)) := by
  have h := verified_bank hi
  simp only [checkBank, Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

def localValue (f : Form) (i : ℕ) : ℕ :=
  blend f (low32 (slot i 0)) (low32 (slot i 1)) (low32 (slot i 2))
    (low32 (slot i 3)) (low32 (topMark (kind i)))

def quot (f : Form) (i : ℕ) : ℕ :=
  blend f (bank0/lane^i) (bank1/lane^i) (bank2/lane^i) (bank3/lane^i) (bank4/lane^i)

lemma band_rel (w i : ℕ) : band w i = w/lane^i % lane := by
  rw [band,fetch,Nat.shiftRight_eq_div_pow,lane,pow_mul]

lemma quot_rec (f : Form) {i} (hi : i < 1075) :
    quot f i = localValue f i + lane * quot f (i+1) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := bank_eq hi
  have split (w : ℕ) : band w i + lane * (w/lane^(i+1)) = w/lane^i := by
    rw [pow_succ, ←Nat.div_div_eq_div_mul, band_rel,Nat.mod_add_div]
  unfold localValue
  rw [←h0,←h1,←h2,←h3,←h4]
  unfold quot blend
  conv_lhs =>
    rw [←split bank0,←split bank1,←split bank2,←split bank3,←split bank4]
  ring

lemma read_lane (f : Form) {i} (hi : i < 1075) : band (inspectF f) i = localValue f i := by
  have all (k : ℕ) (hk : k ≤ i) : inspectF f / lane^k = quot f k := by
    induction k with
    | zero => simp [quot,inspectF]
    | succ k ih =>
      rw [pow_succ,←Nat.div_div_eq_div_mul,ih (by omega),quot_rec f (by omega : k < 1075),
        Nat.add_mul_div_left _ _ (by decide : 0 < lane),
        Nat.div_eq_of_lt (show localValue f k < lane from blend_lt f _ _),zero_add]
  rw [band_rel,all i le_rfl, quot_rec f hi, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (show localValue f i < lane from blend_lt f _ _)]

lemma val_congr (f : Form) (i : ℕ) :
    (localValue f i : ℤ) ≡ valF f (slot i) (topMark (kind i)) [ZMOD modulus] := by
  unfold localValue blend valF dot
  push_cast
  repeat' first | apply Int.ModEq.add | apply Int.ModEq.mul | exact lo_mod _

def Good (z : ℤ) : Prop := ¬ z ≡ 0 [ZMOD modulus]

lemma Good.ne {z : ℤ} (h : Good z) : z ≠ 0 := by
  rintro rfl
  exact h (Int.ModEq.refl _)

lemma Good.transfer {x y : ℤ} (h : Good x) (e : x ≡ y [ZMOD modulus]) : Good y :=
  fun u => h (e.trans u)

lemma unpack {f : Form} {i : ℕ} (hi : i < 1075)
    (lit : (spread 5 (inspectF f)).testBit (68*i) = true) :
    Good (valF f (slot i) (topMark (kind i))) := by
  obtain ⟨a,ha,ht⟩ := spread_sound lit
  have bit : (localValue f i % 2^32).testBit a = true := by
    rw [←read_lane f hi,band,fetch,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight, Nat.add_comm (68*i) a,ht]
    have : a < 32 := ha
    simp [show a < 68 by omega,this]
  intro zero
  have e := (val_congr f i).trans zero
  have dv := Int.modEq_zero_iff_dvd.mp e
  have ze : localValue f i % 2^32 = 0 := by
    have d : (2:ℕ)^32 ∣ localValue f i := by exact_mod_cast
      (show ((2:ℕ)^32 : ℤ) ∣ (localValue f i : ℤ) from dv)
    exact Nat.mod_eq_zero_of_dvd d
  rw [ze] at bit
  simp at bit

end JFive
