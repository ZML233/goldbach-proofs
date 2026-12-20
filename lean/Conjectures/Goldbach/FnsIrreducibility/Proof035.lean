import Conjectures.Goldbach.FnsIrreducibility.Row17

/- Sieve17 -/
section
namespace FNSBridge.P17

def slot (q bits n : ℕ) : Bool := bits.testBit (n % q)

theorem slot_of_allowed {q : ℕ} [NeZero q] {rs : List ℕ} (bits : ℕ)
    (table : ∀ t : ZMod q, ((3570 : ZMod q) * (t-200070)).val ∈ rs →
        bits.testBit t.val = true)
    {c : ℤ} {n : ℕ} (hc : c = 3570 * ((n:ℤ) - 200070)) (h : Allowed q rs c) :
    slot q bits n = true := by
  subst c
  unfold Allowed at h
  push_cast at h
  simpa only [slot,ZMod.val_natCast] using table (n : ZMod q) h

def offset (i : Fin 12) : ℕ :=
  [0, 44, 47, 57, 99, 104, 156, 161, 177, 190, 213, 234][i.val]'i.isLt

def inRange (n : ℕ) : Bool :=
  decide (n % 2 = 1 ∨ (111558 ≤ n ∧ n ≤ 288582))

def bits13 : ℕ := 289
def bits19 : ℕ := 593
def bits31 : ℕ := 248384128
def bits37 : ℕ := 6610323
def bits67 : ℕ := 27724827414832386322
def bits11 : ℕ := 237
def bits23 : ℕ := 6228582
def bits29 : ℕ := 370634374
def bits47 : ℕ := 131675552846761
def bits109 : ℕ := 618529976097321652362318904278844
def bits61 : ℕ := 1092821505311341035
def bits73 : ℕ := 8480795642561216318970
def bits79 : ℕ := 273410387383971839970903
def bits97 : ℕ := 156492594725983000595584233869
def bits103 : ℕ := 9940020202591844944509671564991

theorem start (n : ℕ) (a : slot 13 bits13 n = true) (b : slot 19 bits19 n = true) :
    ∃ i : Fin 12, n % 247 = offset i := by
  have checked : ∀ r : Fin 247, slot 13 bits13 r.val = true →
      slot 19 bits19 r.val = true → ∃ i : Fin 12, r.val = offset i := by decide +kernel
  apply checked ⟨n % 247,Nat.mod_lt _ (by decide)⟩
  · simpa only [slot,Nat.mod_mod_of_dvd _ (by decide : 13 ∣ 247)] using a
  · simpa only [slot,Nat.mod_mod_of_dvd _ (by decide : 19 ∣ 247)] using b

def sieve (n : ℕ) : Bool :=
  inRange n &&
  slot 31 bits31 n &&
  slot 37 bits37 n &&
  slot 67 bits67 n &&
  slot 11 bits11 n &&
  slot 23 bits23 n &&
  slot 29 bits29 n &&
  slot 47 bits47 n &&
  slot 109 bits109 n &&
  slot 61 bits61 n &&
  slot 73 bits73 n &&
  slot 79 bits79 n &&
  slot 97 bits97 n &&
  slot 103 bits103 n

def pass (r : ℕ) : Prop :=
  ∀ t : Fin 1620, sieve (247*t.val + r) = true → 247*t.val + r = 200070

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem sweep : ∀ i : Fin 12, pass (offset i) := by
  unfold pass
  decide +kernel

theorem finish {n : ℕ} (hn : n < 400140)
    (ha : slot 13 bits13 n = true) (hb : slot 19 bits19 n = true)
    (h : sieve n = true) : n = 200070 := by
  obtain ⟨i,hi⟩ := start n ha hb
  have he : 247 * (n / 247) + offset i = n := by rw [← hi, Nat.div_add_mod]
  have ht := sweep i ⟨n / 247, by omega⟩
  simpa only [he] using ht (by simpa only [he] using h)

end FNSBridge.P17
end
