import Conjectures.Goldbach.ZwsAll.Batch37
import Conjectures.Goldbach.ZwsAll.Batch02
import Conjectures.Goldbach.ZwsAll.Batch33
import Conjectures.Goldbach.ZwsAll.Batch18
import Mathlib
import Conjectures.Goldbach.ZwsAll.Batch20
import Conjectures.Goldbach.ZwsAll.Batch23
import Conjectures.Goldbach.ZwsAll.Batch28

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- Chen.Estimates.Early.ReciprocalMicroCompare -/
section
namespace SignedReflection.Reciprocal.Micro.Cmp

variable {x y i j k n a b c r : Nat}

def width := 88
def B := 2^width
def lane (x i : Nat) : Nat := x / B^i  %  B
def rows (n : Nat) : Nat := ((1 <<< (width*n))-1)/(B-1)
def fill (n c : Nat) := rows n * c

theorem bp : 0 < B := Nat.two_pow_pos _
theorem bo : 1 < B := by decide
theorem bn (i : Nat) : 0 < B^i := Nat.pow_pos bp

theorem lane_zero (x : Nat) : lane x 0 = x  %  B := by simp [lane]
theorem lane_succ (x i : Nat) : lane x (i+1) = lane (x/B) i := by
  rw [lane,lane,Nat.pow_succ,Nat.mul_comm (B^i),Nat.div_div_eq_div_mul]

theorem add_div_eq (h : ∀ j < i, lane x j + lane y j < B) :
    (x+y) / B^i = x / B^i + y / B^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul,ih fun j hj => h j (Nat.lt_succ_of_lt hj)]
    have hv : (x / B^i  %  B) + (y / B^i  %  B) < B := h i (Nat.lt_succ_self _)
    have aux (p q : Nat) (hs : p  %  B + q  %  B < B) : (p+q)/B = p/B + q/B := by
      have he : p+q = (p % B+q % B)+B*(p/B+q/B) := by
        rw [Nat.mul_add,Nat.add_add_add_comm,Nat.mod_add_div,Nat.mod_add_div]
      rw [he,Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt hs,Nat.zero_add]
    exact aux _ _ hv

theorem lane_add (hi : i < n) (h : ∀ j < n, lane x j + lane y j < B) :
    lane (x+y) i = lane x i + lane y i := by
  rw [lane,add_div_eq (fun j hj => h j (Nat.lt_trans hj hi)),Nat.add_mod]
  exact Nat.mod_eq_of_lt (h i hi)

theorem mul_div_eq (h : ∀ j < i, lane x j * c < B) :
    x*c / B^i = x / B^i * c := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
        ih fun j hj => h j (Nat.lt_succ_of_lt hj)]
    have aux (p : Nat) (hh : p % B*c < B) : p*c/B = p/B*c := by
      have he : p*c = p % B*c + B*(p/B*c) := by
        rw [← Nat.mul_assoc,← Nat.add_mul,Nat.mod_add_div]
      rw [he,Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt hh,Nat.zero_add]
    exact aux _ (h i (Nat.lt_succ_self _))

theorem lane_mul (hi : i < n) (h : ∀ j < n, lane x j * c < B) :
    lane (x*c) i = lane x i * c := by
  rw [lane,mul_div_eq (fun j hj => h j (Nat.lt_trans hj hi))]
  have aux (p : Nat) (hh : p % B*c < B) : p*c % B = p % B*c := by
    have he : p*c = p % B*c + B*(p/B*c) := by
      rw [← Nat.mul_assoc,← Nat.add_mul,Nat.mod_add_div]
    rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hh]
  exact aux _ (h i hi)

theorem sub_div_eq (h : ∀ j < i, lane y j ≤ lane x j) :
    (x-y) / B^i = x / B^i - y / B^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul,ih fun j hj => h j (Nat.lt_succ_of_lt hj)]
    have aux (p q : Nat) (hs : q % B ≤ p % B) : (p-q)/B = p/B-q/B := by
      by_cases hv : p/B < q/B
      · have hp : p ≤ q := by
          apply Nat.le_of_not_gt
          intro hh
          exact (Nat.not_le.mpr hv) (Nat.div_le_div_right (Nat.le_of_lt hh))
        rw [Nat.sub_eq_zero_of_le hp,Nat.zero_div,Nat.sub_eq_zero_of_le (Nat.le_of_lt hv)]
      have he : p-q = p % B-q % B+B*(p/B-q/B) := by
        rw [Nat.mul_sub]
        have hh := Nat.mul_le_mul_left B (Nat.le_of_not_gt hv)
        have h₁ := Nat.mod_add_div p B
        have h₂ := Nat.mod_add_div q B
        omega
      rw [he,Nat.add_mul_div_left _ _ bp,
        Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt p bp)),Nat.zero_add]
    exact aux _ _ (h i (Nat.lt_succ_self _))

theorem lane_sub (hi : i < n) (hxy : y ≤ x) (h : ∀ j < n, lane y j ≤ lane x j) :
    lane (x-y) i = lane x i - lane y i := by
  rw [lane,sub_div_eq (fun j hj => h j (Nat.lt_trans hj hi))]
  have aux (p q : Nat) (hle : q ≤ p) (hs : q % B ≤ p % B) :
      (p-q) % B = p % B-q % B := by
    have he : p-q = p % B-q % B+B*(p/B-q/B) := by
      rw [Nat.mul_sub]
      have hh := Nat.mul_le_mul_left B (Nat.div_le_div_right (c:=B) hle)
      have h₁ := Nat.mod_add_div p B
      have h₂ := Nat.mod_add_div q B
      omega
    rw [he,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt p bp))]
  exact aux _ _ (Nat.div_le_div_right hxy) (h i hi)

theorem rows_eq (n : Nat) : rows n = (B^n-1)/(B-1) := by
  rw [rows,Nat.shiftLeft_eq,Nat.one_mul,Nat.pow_mul]
  rfl

theorem rows_mul (n : Nat) : rows n * (B-1) = B^n-1 := by
  induction n with
  | zero => simp [rows_eq]
  | succ n ih =>
    have hB := bp
    have hn : 0 < B^n := bn n
    have h : B^(n+1)-1 = (1+B*rows n)*(B-1) := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,ih,Nat.mul_sub,Nat.mul_one,Nat.pow_succ,
        Nat.mul_comm (B^n)]
      have hle := Nat.le_mul_of_pos_right B hn
      omega
    rw [rows_eq,h,Nat.mul_div_cancel _ (by have := bo; omega)]

theorem rows_succ (n : Nat) : rows (n+1) = 1+B*rows n := by
  have hB := bp
  have hn : 0 < B^n := bn n
  have h : B^(n+1)-1 = (1+B*rows n)*(B-1) := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,rows_mul,Nat.mul_sub,Nat.mul_one,Nat.pow_succ,
      Nat.mul_comm (B^n)]
    have hle := Nat.le_mul_of_pos_right B hn
    omega
  rw [rows_eq,h,Nat.mul_div_cancel _ (by have := bo; omega)]

theorem lane_rows (hi : i < n) : lane (rows n) i = 1 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [rows_succ]
    cases i with
    | zero => rw [lane_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt bo]
    | succ i =>
      rw [lane_succ,Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt bo,Nat.zero_add]
      exact ih (by omega)

theorem lane_fill (hi : i < n) (hc : c < B) : lane (fill n c) i = c := by
  have hh : ∀ j < n, lane (rows n) j*c < B := by
    intro j hj
    rwa [lane_rows hj,Nat.one_mul]
  rw [fill,lane_mul hi hh,lane_rows hi,Nat.one_mul]

def clip (n x : Nat) := x &&& ((1 <<< (width*n))-1)
def down (n r x : Nat) := (x >>> r) &&& fill n (2^(width-r)-1)
def slide (j c x : Nat) := (x <<< (width*j)) + fill j c

theorem mask_test (x i k : Nat) :
    (lane x i).testBit k = (decide (k < width) && x.testBit (width*i+k)) := by
  rw [lane,B,← Nat.pow_mul,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,
    Nat.add_comm k]

theorem lane_and (x y i : Nat) : lane (x &&& y) i = lane x i &&& lane y i := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [mask_test,Nat.testBit_and,Nat.testBit_and,mask_test,mask_test]
  cases decide (k < width) <;> simp

theorem lane_clip (hi : i < n) (x : Nat) : lane (clip n x) i = lane x i := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [clip,Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,
      mask_test,mask_test,Nat.testBit_mod_two_pow]
  by_cases hk : k < width
  · have h := Nat.mul_le_mul_left width hi
    rw [Nat.mul_succ] at h
    have hh : width*i+k < width*n := by omega
    simp [hh]
  · simp [hk]

theorem clip_lt (n x : Nat) : clip n x < B^n := by
  rw [clip,Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,
      Nat.pow_mul]
  exact Nat.mod_lt _ (bn _)

theorem lane_down (hi : i < n) (hr : r ≤ width) (x : Nat) :
    lane (down n r x) i = lane x i / 2^r := by
  have hw : 2^(width-r)-1 < B := by
    have hp := Nat.two_pow_pos (width-r)
    have hm : 2^(width-r) ≤ B := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    omega
  rw [down,lane_and,lane_fill hi hw,Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow,mask_test,Nat.testBit_shiftRight,
    Nat.testBit_div_two_pow,mask_test]
  by_cases hl : k+r < width
  · have ht : k < width-r := by omega
    have ht' : k < width := by omega
    rw [show r+(width*i+k) = width*i+(k+r) by omega]
    simp [ht,ht',hl]
  · have ht : ¬k < width-r := by omega
    simp [ht,hl]

theorem lane_lt (x i : Nat) : lane x i < B := Nat.mod_lt _ bp

theorem lanes_le (hx : x < B^n) (h : ∀ i < n, lane x i ≤ lane y i) : x ≤ y := by
  induction n generalizing x y with
  | zero => simp at hx; omega
  | succ n ih =>
    have hh : x / B ≤ y / B := by
      apply ih
      · rw [Nat.div_lt_iff_lt_mul bp,← Nat.pow_succ]
        exact hx
      intro i hi
      rw [← lane_succ,←lane_succ]
      exact h (i+1) (Nat.succ_lt_succ hi)
    have h0 := h 0 (Nat.zero_lt_succ _)
    rw [lane_zero,lane_zero] at h0
    have h1 := Nat.add_le_add h0 (Nat.mul_le_mul_left B hh)
    rwa [Nat.mod_add_div,Nat.mod_add_div] at h1

def guard := 2^87
def Small (n x : Nat) := ∀ i < n, lane x i < guard
def flags (n x y : Nat) := down n 87 (fill n guard + x - clip n y)
def below (n x y : Nat) : Bool := flags n y x == rows n

theorem guard_lt : guard < B := by decide
theorem guard_sum : B = guard + guard := by decide

theorem lane_flags (hx : Small n x) (hy : Small n y) (hi : i < n) :
    lane (flags n x y) i = if lane y i ≤ lane x i then 1 else 0 := by
  have hs : ∀ j < n, lane (fill n guard) j + lane x j < B := by
    intro j hj
    rw [lane_fill hj guard_lt,guard_sum]
    exact Nat.add_lt_add_left (hx j hj) _
  have he : ∀ j < n, lane (clip n y) j ≤ lane (fill n guard + x) j := by
    intro j hj
    rw [lane_clip hj,lane_add hj hs,lane_fill hj guard_lt]
    have hl := hy j hj
    omega
  rw [flags,lane_down hi (by decide),lane_sub hi (lanes_le (clip_lt _ _) he) he,
    lane_add hi hs,lane_clip hi,lane_fill hi guard_lt]
  change (guard + lane x i - lane y i)/guard = _
  have h₁ := hx i hi
  have h₂ := hy i hi
  split
  · have hp : 0 < guard := by decide
    have ht : 1 ≤ (guard + lane x i - lane y i)/guard := by
      rw [Nat.le_div_iff_mul_le hp,Nat.one_mul]; omega
    have hh : (guard + lane x i - lane y i)/guard < 2 := by
      rw [Nat.div_lt_iff_lt_mul hp,Nat.two_mul]; omega
    omega
  · exact Nat.div_eq_of_lt (by omega)

theorem below_spec (hx : Small n x) (hy : Small n y) (h : below n x y = true)
    (hi : i < n) : lane x i ≤ lane y i := by
  have he := (beq_iff_eq.mp h : flags n y x = rows n)
  have hh := lane_flags hy hx hi
  rw [he,lane_rows hi] at hh
  split at hh <;> omega

end SignedReflection.Reciprocal.Micro.Cmp
end

/- Chen.Estimates.Early.ReciprocalMicroResidue -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Finset
variable {B x n i j k a b t : ℕ}
open SpectralChen.Intervals.Rows.Ordered
variable {N p q r s : ℕ}
set_option maxHeartbeats 2000000 in
def turn (N a : ℕ) := cls (N * a^11)

set_option maxHeartbeats 2000000 in
private def EquivClass (p : ℕ) : Prop :=
  ∀ x y z : Fin p, y.val ≠ 0 →
    ((x.val * (y.val^11  %  p)) % p = 0 ↔ x.val = 0) ∧
    (x.val ≠ (y.val*z.val) % p → (x.val * (y.val^11  %  p)) % p ≠ z.val)

set_option maxHeartbeats 2000000 in
private lemma equiv_aux (h : p=3 ∨ p=5 ∨ p=7) : EquivClass p := by
  rcases h with rfl|rfl|rfl <;> unfold EquivClass <;> decide +kernel

set_option maxHeartbeats 2000000 in
private lemma equiv_num (h : p=3 ∨ p=5 ∨ p=7) (hq : q.Prime) (hq' : 7 < q)
    (hr : r.Prime) (hr' : 7 < r) :
    (turn N (q*r) % p = 0 ↔ N % p = 0) ∧
    (N % p ≠ (q*r*s) % p → turn N (q*r) % p ≠ cls s % p) := by
  have hp : p.Prime := by rcases h with rfl|rfl|rfl <;> decide
  have hd : p ∣ 105 := by rcases h with rfl|rfl|rfl <;> decide
  have hb : (q*r) % p ≠ 0 := by
    intro hh
    rcases hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hh) with h'|h'
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp h'; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hr).mp h'; omega
  have hux := equiv_aux h ⟨N % p,Nat.mod_lt _ hp.pos⟩ ⟨(q*r) % p,Nat.mod_lt _ hp.pos⟩
    ⟨s % p,Nat.mod_lt _ hp.pos⟩ hb
  rw [turn,cls,cls,Nat.mod_mod_of_dvd _ hd,Nat.mod_mod_of_dvd _ hd,
    Nat.mul_mod N,Nat.pow_mod (q*r),Nat.mul_mod (q*r) s]
  exact hux

set_option maxHeartbeats 2000000 in
lemma turn_spec (N q r : ℕ) (hq : q.Prime) (hq' : 7 < q)
    (hr : r.Prime) (hr' : 7 < r) :
    score (turn N (q*r)) = score N ∧
      ∀ s, pass N (q*r*s) → pass (turn N (q*r)) (cls s) := by
  have h3 := fun s => equiv_num (N:=N) (s:=s) (p:=3) (by decide) hq hq' hr hr'
  have h5 := fun s => equiv_num (N:=N) (s:=s) (p:=5) (by decide) hq hq' hr hr'
  have h7 := fun s => equiv_num (N:=N) (s:=s) (p:=7) (by decide) hq hq' hr hr'
  refine ⟨by simp only [score,(h3 0).1,(h5 0).1,(h7 0).1], ?_⟩
  intro s hs
  simp only [pass,decide_eq_true_eq] at hs ⊢
  exact ⟨(h3 s).2 hs.1,(h5 s).2 hs.2.1,(h7 s).2 hs.2.2⟩

set_option maxHeartbeats 2000000 in
def test (N t : ℕ) : ℝ := if pass N t then 1 else 0
set_option maxHeartbeats 2000000 in
lemma target (c : Cell) (N : ℕ) : c.Target N 7 (test N) := by
  intro t ht hs _
  obtain ⟨hn,hp,_⟩ := SpectralChen.Intervals.Rows.mem_rows.mp ht
  have h7 : 7 < t := by exact_mod_cast hs
  have h : ∀ p, p.Prime → p ≤ 7 → N % p ≠ (N-t) % p := by
    intro p hpr hl he
    have hd := (Nat.modEq_iff_dvd' (Nat.sub_le N t)).mp (show N-t ≡ N [MOD p] from he.symm)
    rw [Nat.sub_sub_self hn.le] at hd
    have := (Nat.prime_dvd_prime_iff_eq hpr hp).mp hd
    omega
  simp [test,pass,h 3 (by decide) (by decide),h 5 (by decide) (by decide),
    h 7 (by decide) (by decide)]
end SignedReflection.Reciprocal.Micro
end
end

/- Chen.Estimates.Early.ReciprocalMicroBand -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Finset
variable {B x n i j k a b t : ℕ}
open Real SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {p y l : ℕ} {s : Finset ℕ}

set_option maxHeartbeats 2000000 in
def bin (p : ℕ) := ⌈64*log p⌉₊-1

set_option maxHeartbeats 2000000 in
lemma bin_log (hp : p.Prime) : (bin p:ℝ) < 64*log p ∧ 64*log p ≤ (bin p:ℝ)+1 := by
  have h : 0 < 64*log p := mul_pos (by norm_num) (log_pos (by exact_mod_cast hp.one_lt))
  have hc : 0 < ⌈64*log p⌉₊ := Nat.ceil_pos.mpr h
  rw [bin,Nat.cast_sub hc,Nat.cast_one]
  constructor
  · linarith [Nat.ceil_lt_add_one h.le]
  · linarith [Nat.le_ceil (64*log p)]

set_option maxHeartbeats 2000000 in
lemma bin_exp (hp : p.Prime) :
    exp (bin p/64) < (p:ℝ) ∧ (p:ℝ) ≤ exp (((bin p:ℝ)+1)/64) := by
  have hh := bin_log hp
  have h : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [← lt_log_iff_exp_lt h,← log_le_iff_le_exp h]
  constructor <;> linarith

set_option maxHeartbeats 2000000 in
def group (s : Finset ℕ) (y j : ℕ) := s.filter fun p => bin p-y = j

set_option maxHeartbeats 2000000 in
def mass (s : Finset ℕ) (y j : ℕ) := (∑ p ∈ group s y j, 1/(p:ℝ)) * E
set_option maxHeartbeats 2000000 in
def price (i : ℕ) := (E+i-1)/i
set_option maxHeartbeats 2000000 in
def feeAt (l i : ℕ) := if i < 834 then 1 else l
set_option maxHeartbeats 2000000 in
def longPrice (l i : ℕ) := if i < 834 then raw i else l * price i

set_option maxHeartbeats 2000000 in
def Above (s : Finset ℕ) (y : ℕ) := ∀ p ∈ s, p.Prime ∧ y ≤ bin p

set_option maxHeartbeats 2000000 in
lemma group_spec (hs : Above s y) (hp : p ∈ group s y i) :
    p.Prime ∧ bin p = y+i := by
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨hp,hy⟩ := hs p hp
  exact ⟨hp,by omega⟩

set_option maxHeartbeats 2000000 in
lemma mass_bound (hlo : 96 ≤ y) (hi : y+i < 834) (hs : Above s y) :
    mass s y i ≤ (raw (y+i):ℝ) := by
  rw [mass,←le_div_iff₀ E_pos]
  apply raw_bound (by omega : 96 ≤ y+i) hi
  intro p hp
  obtain ⟨hp,he⟩ := group_spec hs hp
  rw [←he]
  exact ⟨hp,bin_exp hp⟩

set_option maxHeartbeats 2000000 in
lemma price_bound (hi : 0 < i) : (E:ℝ)/i ≤ price i := by
  have hh := Nat.mod_add_div (E+i-1) i
  have hh' := Nat.mod_lt (E+i-1) hi
  rw [div_le_iff₀ (by positivity)]
  unfold price
  rw [mul_comm]
  exact_mod_cast (show E ≤ i*((E+i-1)/i) by omega)

set_option maxHeartbeats 2000000 in
lemma price_log (hi : 0 < i) :
    (log (((i:ℝ)+1)/64)-log ((i:ℝ)/64))*E ≤ price i := by
  rw [←log_div (by positivity) (by positivity),
    show ((i:ℝ)+1)/64/(i/64) = 1+1/i by field_simp]
  have h := log_le_sub_one_of_pos (show (0:ℝ)<1+1/i by positivity)
  apply le_trans _ (price_bound hi)
  rw [show (E:ℝ)/i = 1/i*E by ring]
  exact mul_le_mul_of_nonneg_right (by linarith) E_pos.le

set_option maxHeartbeats 2000000 in
lemma price_sum (ha : 0 < y+a) (hab : a ≤ b) :
    (log (((y:ℝ)+b)/64)-log (((y:ℝ)+a)/64))*E ≤ ∑ i ∈ Ico a b, (price (y+i):ℝ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Ico_succ_top hb,Nat.cast_succ]
    have hh := price_log (by omega : 0 < y+b)
    rw [Nat.cast_add] at hh
    rw [← add_assoc]
    linarith

set_option maxHeartbeats 2000000 in
lemma mass_range (hs : Above s y) (a b : ℕ) :
    (∑ i ∈ Ico a b, mass s y i) =
      (∑ p ∈ s.filter (fun p => bin p-y ∈ Ico a b), 1/(p:ℝ))*E := by
  simp only [mass,←sum_mul]
  congr 1
  simp only [group,sum_filter]
  rw [sum_comm]
  simp

set_option maxHeartbeats 2000000 in
lemma tail_mass (G : GRH) (hs : Above s y) (ha : 834 ≤ y+a) (h : a ≤ b) :
    (∑ i ∈ Ico a b, mass s y i) ≤ (∑ i ∈ Ico a b, (price (y+i):ℝ)) + 18000000 := by
  have hl : (834:ℝ) ≤ y+(a:ℝ) := by exact_mod_cast ha
  have hb : (a:ℝ) ≤ b := by exact_mod_cast h
  have hu : Grid.stop ≤ ((y:ℝ)+a)/64 := by linarith [Grid.stop_bounds.2]
  have hv : ((y:ℝ)+a)/64 ≤ ((y:ℝ)+b)/64 := by linarith
  rw [mass_range hs]
  have hh := Grid.tail G hu hv (s.filter (fun p => bin p-y ∈ Ico a b)) (by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_Ico.mp he
    obtain ⟨hp,hy⟩ := hs p hp
    have h₁ : (y:ℝ)+a ≤ bin p := by exact_mod_cast (by omega : y+a ≤ bin p)
    have h₂ : (bin p:ℝ)+1 ≤ y+(b:ℝ) := by exact_mod_cast (by omega : bin p+1 ≤ y+b)
    exact ⟨hp,lt_of_le_of_lt (exp_le_exp.mpr (by linarith)) (bin_exp hp).1,
      (bin_exp hp).2.trans (exp_le_exp.mpr (by linarith))⟩)
  apply (mul_le_mul_of_nonneg_right hh E_pos.le).trans
  rw [add_mul]
  exact add_le_add (price_sum (by omega : 0 < y+a) h) (by norm_num [E])
end SignedReflection.Reciprocal.Micro
end
end

/- Chen.Estimates.Early.ReciprocalMicroTail -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Finset
variable {B x n i j k a b t : ℕ}
open Real SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {p y l : ℕ} {s : Finset ℕ}
set_option maxHeartbeats 2000000 in
def variance (s : Finset ℕ) (y l i : ℕ) : ℝ :=
  feeAt l (y+i) * mass s y i - longPrice l (y+i)

set_option maxHeartbeats 2000000 in
lemma discrepancy (G : GRH) (hs : Above s y) (hy : 96 ≤ y) (l a b : ℕ) (hab : a ≤ b) :
    ∑ i ∈ Ico a b, variance s y l i ≤ if b ≤ 834-y then (0:ℝ) else (l:ℝ)*18000000 := by
  have low : ∀ a b, b ≤ 834-y → (∑ i ∈ Ico a b, variance s y l i) ≤ 0 := by
    intro a b hb
    apply sum_nonpos
    intro i hi
    have hi' := (mem_Ico.mp hi).2
    have hh : y+i < 834 := by omega
    simpa only [variance,feeAt,longPrice,ite_eq_left hh,Nat.cast_one,one_mul,sub_nonpos]
      using mass_bound hy hh hs
  have high : ∀ a b, 834-y ≤ a → a ≤ b →
      (∑ i ∈ Ico a b, variance s y l i) ≤ (l:ℝ)*18000000 := by
    intro a b ha hb
    have he : ∀ i ∈ Ico a b, variance s y l i = (l:ℝ)*(mass s y i-price (y+i)) := by
      intro i hi
      have := (mem_Ico.mp hi).1
      simp [variance,feeAt,longPrice,show ¬ y+i < 834 by omega,mul_sub]
    rw [sum_congr rfl he,←mul_sum,sum_sub_distrib]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (tail_mass G hs (by omega) hb))
      (by positivity)
  split
  · exact low _ _ (by assumption)
  by_cases ha : 834-y ≤ a
  · exact high _ _ ha hab
  rw [←sum_Ico_consecutive _ (le_of_not_ge ha) (by omega : 834-y ≤ b)]
  exact add_le_of_nonpos_of_le (low _ _ le_rfl) (high _ _ le_rfl (by omega))

set_option maxHeartbeats 2000000 in
lemma mass_fiber (hs : Above s y) (hn : ∀ p ∈ s, bin p-y < n) (l : ℕ) (g : ℕ → ℝ) :
    (∑ p ∈ s, (E:ℝ)/p * feeAt l (bin p) * g (bin p-y)) =
      ∑ i ∈ range n, feeAt l (y+i) * mass s y i * g i := by
  rw [←sum_fiberwise_of_maps_to (t:=range n) (g:=fun p => bin p-y)
    (fun p hp => mem_range.mpr (hn p hp))]
  refine sum_congr rfl fun i _ => ?_
  rw [mass,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun p hp => ?_
  have he := (mem_filter.mp hp).2
  have hh := (group_spec hs hp).2
  rw [he,hh]
  ring

set_option maxHeartbeats 2000000 in
lemma weighted (G : GRH) (hs : Above s y) (hy : 96 ≤ y)
    (hn : ∀ p ∈ s, bin p-y < n) (l : ℕ) (f : ℕ → ℕ) (fz : f 0 = 0) (hk : k ≤ n) :
    (∑ p ∈ s, (E:ℝ)/p * feeAt l (bin p) * f (k-(bin p-y))) ≤
      ↑(∑ i ∈ range n, longPrice l (y+i) * f (k-i)) +
      (l:ℝ)*18000000*upcost f (k-(834-y)) := by
  have hh := variation_bound (d:=variance s y l) f fz
    (show 0 ≤ (l:ℝ)*18000000 by positivity)
    (fun a b hab _ => discrepancy G hs hy l a b hab) hk
  simp only [variance,sub_mul,sum_sub_distrib] at hh
  rw [mass_fiber hs hn l (fun i => f (k-i)),Nat.cast_sum,add_comm]
  simp only [Nat.cast_mul]
  exact sub_le_iff_le_add.mp hh
end SignedReflection.Reciprocal.Micro
end
end

/- Chen.Estimates.Early.ReciprocalMicroGeometry -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Finset
variable {B x n i j k a b t : ℕ}
open Real SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {c : Cell} {p q r s z y d l D u N w C T : ℕ}

set_option maxHeartbeats 2000000 in
structure GridBox (c : Cell) (z y d l : ℕ) : Prop where
  zlow : 152 ≤ z
  ylow : 256 ≤ y
  Z : 64*c.Z = z
  Y : 64*(c.Y-c.h) = y
  hi : 64*c.b = d
  width : 64*c.h = l
  short : d ≤ z+2*y+2*l+834
  qhi : d ≤ 2*y+2*l+834

set_option maxHeartbeats 2000000 in
structure Window (c : Cell) (N D u w : ℕ) : Prop where
  low : (D:ℝ) + 3 ≤ 64*log N + u
  high : 64*log N ≤ D
  win : ∃ C T : ℕ, c.b ≤ C ∧ Prices C u T w

set_option maxHeartbeats 2000000 in
lemma window_zero (h : Window c N D u w) : lane32 w 0 = 0 := by
  obtain ⟨C,T,-,hp⟩ := h.win
  have h0 := hp.check ⟨0,by decide⟩
  change windowCheck C u T w 0 = true at h0
  simp only [windowCheck,Bool.and_eq_true,decide_eq_true_eq] at h0
  exact h0.1.2.1 trivial

set_option maxHeartbeats 2000000 in
lemma prime_seven (hp : p.Prime) (h : 152 ≤ bin p) : 7 < p := by
  by_contra h'
  have h1 : (152:ℝ) ≤ bin p := by exact_mod_cast h
  have h2 := (bin_log hp).1
  have h3 := log_le_log (by exact_mod_cast hp.pos : 0 < (p:ℝ))
    (show (p:ℝ) ≤ 2^3 by exact_mod_cast (by omega : p ≤ 2^3))
  rw [log_pow] at h3
  push_cast at h3
  linarith [Real.log_two_lt_d9]

set_option maxHeartbeats 2000000 in
lemma GridBox.short_spec (h : GridBox c z y d l) (hq : q ∈ c.short N) :
    q.Prime ∧ z ≤ bin q ∧ bin q < d-2*y-2*l := by
  obtain ⟨hb,hp,hz,-⟩ := mem_filter.mp hq
  have hu := Nat.floor_le (exp_pos (c.b-2*c.Y)).le
  have hx := (log_le_iff_le_exp (show (0:ℝ) < q by exact_mod_cast hp.pos)).mpr
    ((show (q:ℝ) ≤ c.Q by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hb)).trans hu)
  have hw := (lt_log_iff_exp_lt (show (0:ℝ) < q by exact_mod_cast hp.pos)).mpr hz
  obtain ⟨ha,hb'⟩ := bin_log hp
  have hs : z < bin q+1 := by exact_mod_cast (show (z:ℝ) < bin q+1 by linarith [h.Z])
  have ht : bin q + 2*y+2*l < d := by
    exact_mod_cast (show (bin q:ℝ) + 2*y +2*l < d by linarith [h.hi,h.Y,h.width])
  exact ⟨hp,by omega,by omega⟩

set_option maxHeartbeats 2000000 in
lemma GridBox.long_spec (h : GridBox c z y d l) (hr : r ∈ c.long) :
    r.Prime ∧ y ≤ bin r ∧ bin r < d-z-y := by
  obtain ⟨_,hp,ha,hb⟩ := mem_filter.mp hr
  obtain ⟨ha',hb'⟩ := bin_log hp
  unfold Cell.U at hb
  have hs : y < bin r+1 := by exact_mod_cast (show (y:ℝ) < bin r+1 by linarith [h.Y])
  have ht : bin r + z + y < d := by
    exact_mod_cast (show (bin r:ℝ) + z+y < d by linarith [h.hi,h.Y,h.Z])
  exact ⟨hp,by omega,by omega⟩

set_option maxHeartbeats 2000000 in
def arg (N q r s : ℕ) := (↑(q*r*s:ℕ):ℝ)/N

set_option maxHeartbeats 2000000 in
lemma win_point (h : Window c N D u w) (hn : 0 < N)
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hk : D < bin q + bin r + bin s + 1024) :
    arg N q r s * c.W (arg N q r s) ≤ (lane32 w (D-(bin q+bin r+bin s)):ℝ)/E := by
  obtain ⟨C,T,hc,hp⟩ := h.win
  have hq' := hq.pos
  have hr' := hr.pos
  have hs' := hs.pos
  have hx : 0 < arg N q r s := by unfold arg; positivity
  by_cases he : arg N q r s ≤ 1
  · have hlog : log (arg N q r s) = log q + log r + log s - log N := by
      unfold arg
      rw [Nat.cast_mul,Nat.cast_mul,log_div (by positivity) (by positivity),
        log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
    refine hp.win hc hx he hk ?_ ?_ <;> push_cast <;>
      linarith [h.low,h.high,bin_log hq,bin_log hr,bin_log hs]
  · simp [Cell.W,Cell.w,he]; positivity

set_option maxHeartbeats 2000000 in
lemma outside (h : Window c N D u w) (hn : 0 < N)
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hk : D ≤ bin q + bin r + bin s) : c.W (arg N q r s) = 0 := by
  have hq' := hq.pos
  have hr' := hr.pos
  have hs' := hs.pos
  have hlog : log (arg N q r s) = log q + log r + log s - log N := by
    unfold arg
    rw [Nat.cast_mul,Nat.cast_mul,log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  have hk' : (D:ℝ) ≤ bin q + bin r + bin s := by exact_mod_cast hk
  have hx : 1 < arg N q r s := by
    apply (log_pos_iff (by unfold arg; positivity)).mp
    linarith [h.high,bin_log hq,bin_log hr,bin_log hs]
  simp [Cell.W,Cell.w,hx.not_ge]

end SignedReflection.Reciprocal.Micro
end
end

/- Chen.Estimates.Early.ReciprocalMicroOuter -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Finset
variable {B x n i j k a b t : ℕ}
variable {z y l J : ℕ} {s : Finset ℕ}

set_option maxHeartbeats 2000000 in
def line (q r f : ℕ → ℕ) (a b n k : ℕ) :=
  atN radix (vec radix q a * vec radix r b * vec radix f n) k
set_option maxHeartbeats 2000000 in
def safe (q r f : ℕ → ℕ) (a b n : ℕ) :=
  vec 1 q a * vec 1 r b * vec 1 f n < radix

set_option maxHeartbeats 2000000 in
lemma line_eq {q r f : ℕ → ℕ} (hs : safe q r f a b n) (fz : f 0 = 0) (hk : k < n) :
    line q r f a b n k = ∑ i ∈ range a, q i * ∑ j ∈ range b, r j * f (k-i-j) := by
  rw [line,vec_prod3 radix_pos q r f a b n k hs]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single_of_mem (k-i-j) (mem_range.mpr (by omega))]
  · split
    · rw [mul_assoc]
    · rw [show k-i-j = 0 by omega,fz,mul_zero,mul_zero]
  · intro u _ hu
    simp [show i+j+u ≠ k by omega]

set_option maxHeartbeats 2000000 in
def penalty (q f : ℕ → ℕ) (l b J : ℕ) :=
  l * 18000000 * vec 1 q (b-J) * upcost f (b-J)

set_option maxHeartbeats 2000000 in
def total (q r f : ℕ → ℕ) (a b n l J k : ℕ) :=
  line q r f a b n k + penalty q f l b J

set_option maxHeartbeats 2000000 in
lemma pen_le (q f : ℕ → ℕ) (l J : ℕ) (hk : k ≤ b) :
    ∑ i ∈ range a, q i * (l*18000000*upcost f (k-i-J)) ≤ penalty q f l b J := by
  let F := fun i => q i * (l*18000000*upcost f (k-i-J))
  have hx : (∑ i ∈ range a, F i) ≤ ∑ i ∈ range (b-J), F i := by
    apply le_trans (b:=∑ i ∈ range (max a (b-J)), F i)
    · exact sum_le_sum_of_subset (range_mono (le_max_left _ _))
    · exact (sum_subset (range_mono (le_max_right _ _)) (fun i _ hi => by
        have := mt mem_range.mpr hi
        simp [F,show k-i-J = 0 by omega,upcost,vec])).symm.le
  refine hx.trans ?_
  rw [penalty,vec_one,mul_sum,sum_mul]
  refine sum_le_sum fun i hi => ?_
  unfold F
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (l*18000000)
    (upcost_mono f (by omega : k-i-J ≤ b-J)))).trans_eq (by ring)

set_option maxHeartbeats 2000000 in
def quote (r f : ℕ → ℕ) (b l J k : ℕ) :=
  (∑ j ∈ range b, r j * f (k-j)) + l * 18000000 * upcost f (k-J)

set_option maxHeartbeats 2000000 in
lemma total_le {q r f : ℕ → ℕ} (l J : ℕ) (hs : safe q r f a b n)
    (fz : f 0 = 0) (hk : k < n) (hb : k ≤ b) :
    (∑ i ∈ range a, q i * quote r f b l J (k-i)) ≤ total q r f a b n l J k := by
  simp only [total,line_eq hs fz hk,quote,mul_add,sum_add_distrib]
  exact Nat.add_le_add_left (pen_le q f l J hb) _

set_option maxHeartbeats 2000000 in
lemma short_cost {r f : ℕ → ℕ} (l J : ℕ)
    (hs : safe (fun i => raw (z+i)) r f a b n) (fz : f 0 = 0)
    (hk : k < n) (hb : k ≤ b) (hz : 96 ≤ z) (ha : a+z ≤ 834 ∨ a=0)
    (ht : Above s z) (hm : ∀ p ∈ s, bin p-z < a) :
    ∑ q ∈ s, (E:ℝ)/q * quote r f b l J (k-(bin q-z)) ≤
      ↑(total (fun i => raw (z+i)) r f a b n l J k) := by
  have he := mass_fiber ht hm 1 (fun i => quote r f b l J (k-i))
  simp only [feeAt,ite_self,Nat.cast_one,mul_one,one_mul] at he
  rw [he]
  refine le_trans ?_ (Nat.cast_le.mpr (total_le l J hs fz hk hb))
  rw [Nat.cast_sum]
  refine sum_le_sum fun i hi => ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (mass_bound hz (by have := mem_range.mp hi; omega) ht)
    (by positivity)

end SignedReflection.Reciprocal.Micro
end
end

/- Chen.Estimates.Early.ReciprocalMicroRows -/
section
namespace SignedReflection.Reciprocal.Micro
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32768 in
structure Row where
  lo : ℕ
  hi : ℕ
  iz : ℕ
  iy : ℕ
  m : ℕ
  deriving DecidableEq

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32768 in
def rows : List Row := [
  ⟨4800,4825,38,65,483207488⟩,
  ⟨4825,4850,38,65,511595572⟩,
  ⟨4850,4875,38,66,488921069⟩,
  ⟨4875,4900,38,66,518047249⟩,
  ⟨4900,4925,38,66,548399823⟩,
  ⟨4925,4950,38,67,496076602⟩,
  ⟨4950,4975,38,67,526357832⟩,
  ⟨4975,5000,38,67,557257914⟩,
  ⟨5000,5025,38,68,463252417⟩,
  ⟨5025,5050,38,68,492232300⟩,
  ⟨5050,5075,38,68,522536514⟩,
  ⟨5075,5100,38,69,403812770⟩,
  ⟨5100,5125,38,69,431379238⟩,
  ⟨5125,5150,38,69,459723454⟩,
  ⟨5150,5175,38,70,489268372⟩,
  ⟨5175,5200,38,70,520526046⟩,
  ⟨5200,5225,38,70,552853948⟩,
  ⟨5225,5250,38,71,443119256⟩,
  ⟨5250,5275,38,71,472796234⟩,
  ⟨5275,5300,38,71,503607149⟩,
  ⟨5300,5325,38,72,535991027⟩,
  ⟨5325,5350,38,72,568947179⟩,
  ⟨5350,5375,38,72,603521850⟩,
  ⟨5375,5400,38,73,564525854⟩,
  ⟨5400,5425,38,73,598538810⟩,
  ⟨5425,5450,38,73,634301738⟩,
  ⟨5450,5475,38,74,611509883⟩,
  ⟨5475,5500,38,74,647769563⟩,
  ⟨5500,5525,38,74,684765481⟩,
  ⟨5525,5550,38,75,596439424⟩,
  ⟨5550,5575,38,75,631504104⟩,
  ⟨5575,5600,38,75,667904790⟩,
  ⟨5600,5625,38,75,705401858⟩,
  ⟨5625,5650,38,76,524473779⟩,
  ⟨5650,5675,38,76,557376158⟩,
  ⟨5675,5700,38,77,591335751⟩,
  ⟨5700,5725,38,77,626157281⟩,
  ⟨5725,5750,38,77,662153152⟩,
  ⟨5750,5775,38,78,667136116⟩,
  ⟨5775,5800,38,78,704253230⟩,
  ⟨5800,5825,38,78,742200810⟩,
  ⟨5825,5850,38,79,677135652⟩,
  ⟨5850,5875,38,79,714003574⟩,
  ⟨5875,5900,38,79,751810995⟩,
  ⟨5900,5925,38,80,724453547⟩,
  ⟨5925,5950,38,80,762367386⟩,
  ⟨5950,5975,38,80,801360165⟩,
  ⟨5975,6000,38,81,728539298⟩,
  ⟨6000,6025,38,81,766514558⟩,
  ⟨6025,6050,38,81,805189684⟩,
  ⟨6050,6075,38,82,779860123⟩,
  ⟨6075,6100,38,82,818618213⟩,
  ⟨6100,6125,38,82,858300615⟩,
  ⟨6125,6150,38,83,804317595⟩,
  ⟨6150,6175,38,83,843574965⟩,
  ⟨6175,6200,38,83,883439524⟩,
  ⟨6200,6225,38,84,822768442⟩,
  ⟨6225,6250,38,84,862069409⟩,
  ⟨6250,6275,38,84,901884384⟩,
  ⟨6275,6300,38,85,771254514⟩,
  ⟨6300,6325,38,85,808954972⟩,
  ⟨6325,6350,38,85,847312509⟩,
  ⟨6350,6375,38,86,857899843⟩,
  ⟨6375,6400,38,86,897240617⟩,
  ⟨6400,6425,38,86,937194172⟩,
  ⟨6425,6450,38,87,958773169⟩,
  ⟨6450,6475,38,87,999743928⟩,
  ⟨6475,6500,38,87,1041508433⟩,
  ⟨6500,6525,38,88,905537145⟩,
  ⟨6525,6550,38,88,945193849⟩,
  ⟨6550,6575,38,88,985462289⟩,
  ⟨6575,6600,38,89,951867259⟩,
  ⟨6600,6625,38,89,991793812⟩,
  ⟨6625,6650,38,89,1032488791⟩,
  ⟨6650,6675,38,90,946509917⟩,
  ⟨6675,6700,38,90,986013109⟩,
  ⟨6700,6725,38,90,1026134506⟩,
  ⟨6725,6750,38,91,967544590⟩,
  ⟨6750,6775,38,91,1007149452⟩,
  ⟨6775,6800,38,91,1047353728⟩,
  ⟨6800,6825,38,92,1018064940⟩,
  ⟨6825,6850,38,92,1058288915⟩,
  ⟨6850,6875,38,92,1099113452⟩,
  ⟨6875,6900,38,93,1059021243⟩,
  ⟨6900,6925,38,93,1099454233⟩,
  ⟨6925,6950,38,93,1140490359⟩,
  ⟨6950,6975,38,94,1094747519⟩,
  ⟨6975,7000,38,94,1135535956⟩,
  ⟨7000,7025,38,94,1176799371⟩,
  ⟨7025,7050,38,95,1104086655⟩,
  ⟨7050,7075,38,95,1144685193⟩,
  ⟨7075,7100,38,95,1185816906⟩,
  ⟨7100,7125,38,96,1131140069⟩,
  ⟨7125,7150,38,96,1171815008⟩,
  ⟨7150,7175,38,96,1212977919⟩,
  ⟨7175,7200,38,97,1159737162⟩,
  ⟨7200,7225,38,97,1200417738⟩,
  ⟨7225,7250,38,97,1241676409⟩,
  ⟨7250,7275,38,98,1164113920⟩,
  ⟨7275,7300,38,98,1204610182⟩,
  ⟨7300,7325,38,98,1245572226⟩,
  ⟨7325,7350,38,99,1167397267⟩,
  ⟨7350,7375,38,99,1207593008⟩,
  ⟨7375,7400,38,99,1248272971⟩,
  ⟨7400,7425,38,100,1202656011⟩,
  ⟨7425,7450,38,100,1243036701⟩,
  ⟨7450,7475,38,100,1283860860⟩,
  ⟨7475,7500,38,101,1268542284⟩,
  ⟨7500,7525,38,101,1309519461⟩,
  ⟨7525,7550,38,101,1350931141⟩,
  ⟨7550,7575,38,102,1277090347⟩,
  ⟨7575,7600,38,102,1317918962⟩,
  ⟨7600,7625,38,102,1359170001⟩,
  ⟨7625,7650,38,103,1309348299⟩,
  ⟨7650,7675,38,103,1350215410⟩,
  ⟨7675,7700,38,103,1391435550⟩,
  ⟨7700,7725,38,104,1297722023⟩,
  ⟨7725,7750,38,104,1338088943⟩,
  ⟨7750,7775,38,104,1378901222⟩,
  ⟨7775,7800,38,105,1344787456⟩,
  ⟨7800,7825,38,105,1385465477⟩,
  ⟨7825,7850,38,105,1426555835⟩,
  ⟨7850,7875,38,106,1394267677⟩,
  ⟨7875,7900,38,106,1435254795⟩,
  ⟨7900,7925,38,106,1476619576⟩,
  ⟨7925,7950,38,107,1427673459⟩,
  ⟨7950,7975,38,107,1468756488⟩,
  ⟨7975,8000,38,107,1510217762⟩,
  ⟨8000,8025,38,108,1433842227⟩,
  ⟨8025,8050,38,108,1474625669⟩,
  ⟨8050,8075,38,108,1515819197⟩,
  ⟨8075,8100,38,109,1451263078⟩,
  ⟨8100,8125,38,109,1491970833⟩,
  ⟨8125,8150,38,109,1533029120⟩,
  ⟨8150,8175,38,110,1489299999⟩,
  ⟨8175,8200,38,110,1530127157⟩,
  ⟨8200,8225,38,110,1571298058⟩,
  ⟨8225,8250,38,111,1518795540⟩,
  ⟨8250,8275,38,111,1559622583⟩,
  ⟨8275,8300,38,111,1600805009⟩,
  ⟨8300,8325,38,112,1534508403⟩,
  ⟨8325,8350,38,112,1575228195⟩,
  ⟨8350,8375,38,112,1616287833⟩,
  ⟨8375,8400,38,113,1572678947⟩,
  ⟨8400,8425,40,116,1242005787⟩,
  ⟨8425,8450,40,116,1280737934⟩,
  ⟨8450,8475,40,116,1319902940⟩,
  ⟨8475,8500,40,116,1359464303⟩,
  ⟨8500,8525,40,116,1399416423⟩,
  ⟨8525,8550,40,116,1439742664⟩,
  ⟨8550,8575,40,116,1480461970⟩,
  ⟨8575,8600,40,116,1521537866⟩,
  ⟨8600,8625,40,118,1366326252⟩,
  ⟨8625,8650,40,119,1296308764⟩,
  ⟨8650,8675,40,119,1334919648⟩,
  ⟨8675,8700,40,119,1373921880⟩,
  ⟨8700,8725,40,120,1341727474⟩,
  ⟨8725,8750,40,120,1380648089⟩,
  ⟨8750,8775,40,121,1332049309⟩,
  ⟨8775,8800,40,121,1370671192⟩,
  ⟨8800,8825,40,121,1409664615⟩,
  ⟨8825,8850,40,122,1358794207⟩,
  ⟨8850,8875,40,122,1397448957⟩,
  ⟨8875,8900,40,122,1436458510⟩,
  ⟨8900,8925,40,123,1371637817⟩,
  ⟨8925,8950,40,123,1410173780⟩,
  ⟨8950,8975,40,123,1449077141⟩,
  ⟨8975,9000,40,124,1413791104⟩,
  ⟨9000,9025,40,124,1452567787⟩,
  ⟨9025,9050,40,124,1491692364⟩,
  ⟨9050,9075,40,125,1427316632⟩,
  ⟨9075,9100,40,125,1465975213⟩,
  ⟨9100,9125,40,125,1504974141⟩,
  ⟨9125,9150,40,126,1466175195⟩,
  ⟨9150,9175,40,126,1504996821⟩,
  ⟨9175,9200,40,126,1544155765⟩,
  ⟨9200,9225,40,127,1476104665⟩,
  ⟨9225,9250,40,127,1514781362⟩,
  ⟨9250,9275,40,127,1553780666⟩,
  ⟨9275,9300,40,128,1501157752⟩,
  ⟨9300,9325,40,128,1539848494⟩,
  ⟨9325,9350,40,128,1578854691⟩,
  ⟨9350,9375,40,129,1532472846⟩,
  ⟨9375,9400,40,129,1571238488⟩,
  ⟨9400,9425,40,129,1610308570⟩,
  ⟨9425,9450,40,130,1567440783⟩,
  ⟨9450,9475,40,130,1606305724⟩,
  ⟨9475,9500,40,131,1554734448⟩,
  ⟨9500,9525,40,131,1593417231⟩,
  ⟨9525,9550,40,131,1632413145⟩,
  ⟨9550,9575,40,132,1577409621⟩,
  ⟨9575,9600,40,132,1616114417⟩,
  ⟨9600,9650,45,132,1660449050⟩,
  ⟨9650,9700,45,133,1643164952⟩,
  ⟨9700,9750,45,134,1639420299⟩,
  ⟨9750,9800,45,134,1722212699⟩,
  ⟨9800,9850,45,135,1702338242⟩,
  ⟨9850,9900,45,136,1690240757⟩,
  ⟨9900,9950,45,136,1773266451⟩,
  ⟨9950,10000,45,137,1761019717⟩,
  ⟨10000,10050,45,138,1745146640⟩,
  ⟨10050,10100,45,138,1828281310⟩,
  ⟨10100,10150,45,139,1817314370⟩,
  ⟨10150,10200,45,140,1804607552⟩,
  ⟨10200,10250,45,141,1792294864⟩,
  ⟨10250,10300,45,141,1875526397⟩,
  ⟨10300,10350,45,142,1856626794⟩,
  ⟨10350,10400,45,143,1856840112⟩,
  ⟨10400,10450,45,143,1940494942⟩,
  ⟨10450,10500,45,144,1914178835⟩,
  ⟨10500,10550,45,145,1909782758⟩,
  ⟨10550,10600,45,145,1992957819⟩,
  ⟨10600,10650,45,146,1973150169⟩,
  ⟨10650,10700,45,147,1956505257⟩,
  ⟨10700,10750,45,147,2039504516⟩,
  ⟨10750,10800,45,148,2026469190⟩,
  ⟨10800,10850,47,149,1946032733⟩,
  ⟨10850,10900,47,149,2030138010⟩,
  ⟨10900,10950,47,150,2028430979⟩,
  ⟨10950,11000,47,151,2006714279⟩,
  ⟨11000,11050,47,152,1991849420⟩,
  ⟨11050,11100,47,152,2075362879⟩,
  ⟨11100,11150,47,153,2059497927⟩,
  ⟨11150,11200,47,154,2045416248⟩,
  ⟨11200,11250,47,154,2128728332⟩,
  ⟨11250,11300,47,155,2112164617⟩,
  ⟨11300,11350,47,156,2104672891⟩,
  ⟨11350,11400,47,156,2187826881⟩,
  ⟨11400,11450,47,157,2176000961⟩,
  ⟨11450,11500,47,158,2167948454⟩,
  ⟨11500,11550,47,158,2251293984⟩,
  ⟨11550,11600,47,159,2236984270⟩,
  ⟨11600,11650,50,160,2157499006⟩]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32768 in
def chain (a : ℕ) : List Row → Bool
  | [] => decide (11650 ≤ a)
  | r::rs => decide (a = r.lo ∧ a < r.hi) && chain r.hi rs

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32768 in
theorem adjacent : chain 4800 rows = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32768 in
theorem chain_cover {L : ℝ} (h' : L < 29.125) (rs : List Row) (a : ℕ)
    (h : (a:ℝ)/400 ≤ L) (hc : chain a rs = true) :
    ∃ r ∈ rs, r.lo/400 ≤ L ∧ L ≤ r.hi/400 := by
  induction rs generalizing a with
  | nil =>
    have hb : 11650 ≤ a := of_decide_eq_true hc
    have hh : (11650:ℝ) ≤ a := by exact_mod_cast hb
    linarith
  | cons r rs ih =>
    rw [chain,Bool.and_eq_true] at hc
    obtain ⟨ha,hb⟩ := of_decide_eq_true hc.1
    rcases le_total L ((r.hi:ℝ)/400) with hl|hl
    · exact ⟨r,List.mem_cons_self,ha ▸ h,hl⟩
    obtain ⟨s,hs,hl,hu⟩ := ih r.hi hl hc.2
    exact ⟨s,List.mem_cons_of_mem _ hs,hl,hu⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32768 in
theorem cover {L : ℝ} (h : 12 ≤ L) (h' : L ≤ 29.125) :
    ∃ r ∈ rows, r.lo/400 ≤ L ∧ L ≤ r.hi/400 := by
  rcases h'.eq_or_lt with he|hl
  · subst L
    let r : Row := ⟨11600,11650,50,160,2157499006⟩
    have hm : rows[232]? = some r := by decide +kernel
    exact ⟨r,List.mem_of_getElem? hm,by norm_num [r],by norm_num [r]⟩
  · exact chain_cover hl rows 4800 (by push_cast; linarith) adjacent

end SignedReflection.Reciprocal.Micro
end

/- SpectralChen.Samples.GlobalFineBox -/
section
noncomputable section
namespace SpectralChen.Lanes
open SignedReflection.Targets Real Finset
open SpectralChen.Intervals.Rows.Ordered.Grid (tick extra up up_le)
variable {K i j l : ℕ}

theorem marked_far (G : GRH) (hK : 13*K ≤ i) (hk : 0 < K)
    (hL : 4.875 ≤ (i:ℝ)/K) (hij : i < j) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ exp ((i:ℝ)/K) < (p:ℝ) ∧ (p:ℝ) ≤ exp ((j:ℝ)/K))
    (W : ℕ → ℝ) (hW : ∀ l, 0 ≤ W l) (hm : Monotone W) :
    (∑ p ∈ s, W (shift K p)/((p:ℝ)-1)) ≤
      (∑ k ∈ Ioc i j, val (tick K k) * W k) + val (extra K j) * W j := by
  have hshift (p : ℕ) (hp : p ∈ s) : i < shift K p ∧ shift K p ≤ j := by
    obtain ⟨hp,h₁,h₂⟩ := hs p hp
    rw [← not_le,shift_le hk hp.pos,shift_le hk hp.pos]
    exact ⟨h₁.not_ge,h₂⟩
  have hratio (p : ℕ) (hp : p ∈ s) : W (shift K p)/((p:ℝ)-1) ≤
      1/((p:ℝ)-2) * W (shift K p) := by
    have h : 2 < (p:ℝ) := by linarith only [hL,(hs p hp).2.1,add_one_le_exp ((i:ℝ)/K)]
    rw [div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_left (hW _) (by linarith) (by linarith)
  let a := fun k => val (tick K k) + if k = j then val (extra K j) else 0
  have he : (∑ k ∈ Ioc i j, a k * W k) =
      (∑ k ∈ Ioc i j, val (tick K k) * W k) + val (extra K j) * W j := by
    simp only [a,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',
      ite_eq_left (mem_Ioc.mpr ⟨hij,le_rfl⟩)]
  refine (sum_le_sum hratio).trans ?_
  rw [← he,shift_abel _ _ _ _ hshift,shift_abel (Ioc i j) (fun x => x) a W
    (fun _ h => mem_Ioc.mp h)]
  refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_left ?_ ?_
  · obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hr
    change _ ≤ ∑ k ∈ (Ioc i j).filter (fun k => r ≤ k), a k
    unfold a
    rw [tick_tail K h₁ h₂]
    have hf := SpectralChen.Intervals.Rows.Ordered.Grid.far_interval G hk (show 13*K ≤ r-1 by omega)
      (show r-1 ≤ j by omega) (by omega) (s.filter (fun p => r ≤ shift K p)) (by
        intro p hp
        obtain ⟨hp,hp'⟩ := mem_filter.mp hp
        obtain ⟨hp,hl,hu⟩ := hs p hp
        have ht : r-1 < shift K p := by omega
        rw [← not_le,shift_le hk hp.pos,not_le] at ht
        exact ⟨hp,(exp_lt_exp.mpr (by linarith)).trans hl,ht,hu⟩)
    simpa only [val,S,Nat.cast_pow,Nat.cast_ofNat] using hf
  apply sub_nonneg.mpr
  split
  · exact hW _
  exact hm (Nat.sub_le _ _)

namespace Fine
open SignedReflection.Reciprocal.Micro (raw raw_bound)
open SpectralChen.Resolvent.Finite (lower prec lower_le prec_pos)

set_option maxHeartbeats 1300000 in
def bottom (i : ℕ) := max 1 (lower i 64 / prec)
set_option maxHeartbeats 1300000 in
def square (i : ℕ) := SpectralChen.Intervals.Rows.Ordered.Grid.up (S * raw i) (10000000000 * bottom i)
set_option maxHeartbeats 1300000 in
def prime (i : ℕ) := SpectralChen.Intervals.Rows.Ordered.Grid.up (S * raw i * (bottom i+1)) (10000000000 * bottom i)

set_option maxHeartbeats 1300000 in
theorem bottom_pos (i : ℕ) : 0 < (bottom i:ℝ) :=
  Nat.cast_pos.mpr (Nat.succ_le_iff.mp (le_max_left 1 _))

set_option maxHeartbeats 1300000 in
theorem lower_edge (i : ℕ) : (bottom i:ℝ) ≤ exp ((i:ℝ)/64) := by
  rw [bottom,Nat.cast_max,Nat.cast_one]
  refine max_le (one_le_exp (by positivity)) ?_
  apply (Nat.cast_div_le).trans
  have hh := lower_le i (by decide : 0 < 64)
  rw [Nat.cast_ofNat] at hh
  rw [div_le_iff₀ prec_pos,mul_comm]
  exact hh

set_option maxHeartbeats 1300000 in
theorem square_le (i : ℕ) :
    (raw i:ℝ)/10000000000 / bottom i ≤ val (square i) := by
  have hb := bottom_pos i
  have hs := positive
  have h := SpectralChen.Intervals.Rows.Ordered.Grid.up_le (S * raw i) (10000000000 * bottom i)
    (Nat.mul_pos (by decide) (Nat.cast_pos.mp hb))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at h
  rw [val,square,le_div_iff₀ hs]
  exact le_trans (le_of_eq (by ring)) h

set_option maxHeartbeats 1300000 in
theorem prime_le (i : ℕ) :
    (raw i:ℝ)/10000000000 * (1+1/(bottom i:ℝ)) ≤ val (prime i) := by
  have hb := bottom_pos i
  have hs := positive
  have h := SpectralChen.Intervals.Rows.Ordered.Grid.up_le (S * raw i * (bottom i+1)) (10000000000 * bottom i)
    (Nat.mul_pos (by decide) (Nat.cast_pos.mp hb))
  push_cast at h
  rw [val,prime,le_div_iff₀ hs]
  apply le_trans _ h
  field_simp
  exact le_of_eq (by ring)

set_option maxHeartbeats 1300000 in
theorem box (h : 96 ≤ i) (hu : i < 834) (s : Finset ℕ)
    (hp : ∀ q ∈ s, q.Prime ∧ shift 64 q = i+1) :
    (∑ q ∈ s, 1/((q:ℝ)-1)) ≤ val (prime i) ∧
    (∑ q ∈ s, 1/((q:ℝ)*((q:ℝ)-1))) ≤ val (square i) := by
  have hf : ∀ q ∈ s, q.Prime ∧ exp (i/64) < (q:ℝ) ∧ (q:ℝ) ≤ exp (((i:ℝ)+1)/64) := by
    intro q hq
    obtain ⟨hpr,hj⟩ := hp q hq
    have hi := shift_le (r:=i) (by decide : 0 < 64) hpr.pos
    have hj' := shift_le (r:=i+1) (by decide : 0 < 64) hpr.pos
    rw [Nat.cast_ofNat] at hi
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at hj'
    exact ⟨hpr,lt_of_not_ge (mt hi.mpr (by omega)),hj'.mp hj.le⟩
  have hr := raw_bound h hu s hf
  have hb (q : ℕ) (hq : q ∈ s) : (bottom i:ℝ) ≤ (q:ℝ)-1 := by
    have ht : bottom i < q := by exact_mod_cast (lower_edge _).trans_lt (hf q hq).2.1
    have hu : (bottom i:ℝ)+1 ≤ q := by exact_mod_cast ht
    linarith
  have hb' := bottom_pos i
  constructor
  · apply le_trans _ ((mul_le_mul_of_nonneg_right hr
      (show 0 ≤ 1+1/(bottom i:ℝ) by positivity)).trans (prime_le i))
    rw [sum_mul]
    refine sum_le_sum fun q hq => ?_
    have h' := hb q hq
    have hq₁ : 0 < (q:ℝ)-1 := hb'.trans_le h'
    have hq₂ : 0 < (q:ℝ) := by linarith
    field_simp
    linarith
  · apply le_trans _ ((div_le_div_of_nonneg_right hr hb'.le).trans (square_le i))
    rw [sum_div]
    refine sum_le_sum fun q hq => ?_
    have h' := hb q hq
    have hq₁ : 0 < (q:ℝ)-1 := hb'.trans_le h'
    have hq₂ : 0 < (q:ℝ) := by linarith
    field_simp
    linarith

end Fine
end SpectralChen.Lanes
end
end

/- SpectralChen.Samples.GlobalFineSum -/
section
noncomputable section
namespace SpectralChen.Lanes.Fine
open Real Finset
open SignedReflection.Targets (GRH)

set_option maxHeartbeats 1500000 in
def read (X k j : ℕ) := S+fetch X (k-j)
set_option maxHeartbeats 1500000 in
def sqRead (X k R j : ℕ) := if 2*j ≤ k then min (read X k (2*j)) R else R

set_option maxHeartbeats 1500000 in
def sweep (A F : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => sweep A F i l + A (i+l) * F (i+l+1)

set_option maxHeartbeats 1500000 in
def first (X k i j : ℕ) :=
  sweep prime (read X k) i (min 832 j-i) +
    if 832 < j then charge 64 X k 832 j else 0

set_option maxHeartbeats 1500000 in
def second (X k R i j : ℕ) :=
  sweep square (sqRead X k R) i (min 832 j-i)

variable {i j k R X : ℕ} {s : Finset ℕ}

set_option maxHeartbeats 1500000 in
theorem val_read (X k j : ℕ) :
    val (read X k j) = 1 + val (fetch X (k-j)) := by
  have h := positive
  unfold read val
  rw [Nat.cast_add,add_div,div_self h.ne']

set_option maxHeartbeats 1500000 in
theorem sweep_value (A F : ℕ → ℕ) (i l : ℕ) :
    units (sweep A F i l) =
      ∑ j ∈ Ioc i (i+l), val (A (j-1))*val (F j) := by
  induction l with
  | zero => simp [sweep,units]
  | succ l ih =>
    rw [←Nat.add_assoc,sum_Ioc_succ_top (Nat.le_add_right i l),Nat.add_sub_cancel,
      sweep,units_add,ih]
    congr 1
    unfold units val
    rw [Nat.cast_mul]
    ring

set_option maxHeartbeats 1500000 in
theorem charge_on (a : ℕ → ℝ) (A F : ℕ → ℕ)
    (hi : i ≤ j) (_hj : j ≤ 832)
    (hs : ∀ q ∈ s, q.Prime ∧ exp ((i:ℝ)/64) < (q:ℝ) ∧ (q:ℝ) ≤ exp ((j:ℝ)/64))
    (ha : ∀ u ∈ Ioc i j, ∀ t : Finset ℕ, (∀ q ∈ t, q.Prime ∧ shift 64 q = u) →
      (∑ q ∈ t, a q) ≤ val (A (u-1))) :
    (∑ q ∈ s, val (F (shift 64 q))*a q) ≤ units (sweep A F i (j-i)) := by
  have hf : ∀ q ∈ s, shift 64 q ∈ Ioc i j := by
    intro q hq
    obtain ⟨hp,h₁,h₂⟩ := hs q hq
    rw [mem_Ioc,←not_le,shift_le (by decide) hp.pos,shift_le (by decide) hp.pos,Nat.cast_ofNat]
    exact ⟨h₁.not_ge,h₂⟩
  rw [sweep_value, Nat.add_sub_of_le hi, ←sum_fiberwise_of_maps_to (g:=shift 64) hf]
  apply sum_le_sum
  intro u hu
  let t := s.filter fun q => shift 64 q = u
  have ht : ∀ q ∈ t, q.Prime ∧ shift 64 q = u := by
    intro q hq
    exact ⟨(hs q (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (ha u hu t ht) (val_nonneg _))
  rw [sum_mul]
  exact le_of_eq (sum_congr rfl fun q hq => by rw [(ht q hq).2, mul_comm])

set_option maxHeartbeats 1500000 in
theorem early (hi : 96 ≤ i) (hij : i ≤ j) (hj : j ≤ 832)
    (hs : ∀ q ∈ s, q.Prime ∧ exp ((i:ℝ)/64) < (q:ℝ) ∧ (q:ℝ) ≤ exp ((j:ℝ)/64))
    (F : ℕ → ℕ) :
    (∑ q ∈ s, val (F (shift 64 q))/((q:ℝ)-1)) ≤ units (sweep prime F i (j-i)) := by
  simp_rw [div_eq_mul_one_div (val _)]
  apply charge_on _ _ _ hij hj hs
  intro u hu t ht
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hu
  exact (box (i:=u-1) (by omega) (by omega) t
    (by rw [Nat.sub_add_cancel (by omega)]; exact ht)).1

set_option maxHeartbeats 1500000 in
theorem sq_total (hi : 96 ≤ i) (hij : i ≤ min 832 j)
    (hs : ∀ q ∈ s, q.Prime ∧ exp ((i:ℝ)/64) < (q:ℝ) ∧ (q:ℝ) ≤ exp ((min 832 j:ℕ)/64)) :
    (∑ q ∈ s, val (sqRead X k R (shift 64 q))/((q:ℝ)*((q:ℝ)-1))) ≤
      units (second X k R i j) := by
  simp_rw [div_eq_mul_one_div (val _)]
  apply charge_on _ _ _ hij (min_le_left _ _) hs
  intro u hu t ht
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hu
  exact (box (i:=u-1) (by omega) (by omega) t
    (by rw [Nat.sub_add_cancel (by omega)]; exact ht)).2

set_option maxHeartbeats 1500000 in
theorem pr_total (G : GRH) (hi : 96 ≤ i) (hij : i ≤ min 832 j)
    (hs : ∀ q ∈ s, q.Prime ∧ exp ((i:ℝ)/64) < (q:ℝ) ∧ (q:ℝ) ≤ exp ((j:ℝ)/64))
    (hm : Monotone (fun l => val (read X k l))) :
    (∑ q ∈ s, val (read X k (shift 64 q))/((q:ℝ)-1)) ≤ units (first X k i j) := by
  unfold first
  split
  · rename_i hj
    rw [min_eq_left hj.le,units_add,←sum_filter_add_sum_filter_not s
      (fun p => (p:ℝ) ≤ exp ((↑(832:ℕ):ℝ)/64))]
    apply add_le_add
    · exact early hi (hij.trans (min_le_left _ _)) le_rfl (fun q hq => by
        obtain ⟨hp,he⟩ := mem_filter.mp hq
        exact ⟨(hs q hp).1,(hs q hp).2.1,he⟩) _
    · let T := s.filter fun p : ℕ => ¬(p:ℝ) ≤ exp ((↑(832:ℕ):ℝ)/64)
      have hf : ∀ q ∈ T, q.Prime ∧ exp ((↑(832:ℕ):ℝ)/↑(64:ℕ)) < (q:ℝ) ∧
          (q:ℝ) ≤ exp ((j:ℝ)/↑(64:ℕ)) := by
        intro q hq
        obtain ⟨hp,he⟩ := mem_filter.mp hq
        rw [show (↑(64:ℕ):ℝ) = 64 by norm_num]
        exact ⟨(hs q hp).1,lt_of_not_ge he,(hs q hp).2.2⟩
      have hh := marked_far G (by decide : 13*64 ≤ 832) (by decide)
        (by norm_num) hj T hf (fun l => val (read X k l)) (fun _ => val_nonneg _) hm
      apply hh.trans
      simp_rw [val_read,fetch_lane]
      exact (charge_cost _ _ _ _ _ hj.le).le
  · rename_i hj
    rw [min_eq_right (le_of_not_gt hj),add_zero]
    exact early hi (hij.trans (min_le_right _ _)) (by omega) hs _

end SpectralChen.Lanes.Fine
end
end

/- Chen.Intervals.S03.S03Run -/
section
namespace SignedReflection.Reciprocal.Micro.Row
open SpectralChen.Lanes
open SpectralChen.Resolvent.Finite (prec lower vNum vDen)
open SpectralChen.Resolvent.Finite.Micro (ordinary Table)
open SpectralChen.Intervals.Rows.Ordered.Grid (up)
variable (r : Row)

def k := r.lo*2/25
def i := 4*r.iz
def j := 4*r.iy
def cut := min 416 (2*r.iy)
def plain := ordinary r.hi r.iz false
def tagged := ordinary r.hi r.iz true
def X := r.tagged.initial.u
def D := fetch r.plain.initial.d r.k
def R := SpectralChen.Intervals.Rows.Ordered.Grid.up (SpectralChen.Lanes.S*r.hi*vDen r.plain.primes) (1600*vNum r.plain.primes)
def smallExp (x d : ℕ) := SpectralChen.Intervals.Rows.Ordered.Grid.up (SpectralChen.Lanes.S*prec) (lower x d)
def root := smallExp r.lo 800
def tail := smallExp r.cut 32
def full := Fine.first r.X r.k r.i r.j
def twice := Fine.second r.X r.k r.R r.i r.j
def cost := 10*r.D*SpectralChen.Lanes.S + 5*(r.full+r.twice) + r.R*(360*r.root+11*r.tail)

def shape : Bool := decide (
    8400 ≤ r.lo ∧ r.hi ≤ 17200 ∧ 40 ≤ r.iz ∧ r.iz ≤ 69 ∧
    25 ∣ r.hi ∧ 50*(r.iy+r.iz) ≤ r.lo ∧
    r.hi ≤ 25*(r.iz+3*r.iy) ∧ r.j ≤ r.k ∧ 200 ≤ r.cut ∧ r.i ≤ 2*r.cut ∧
    r.k < r.plain.n ∧ r.k < r.tagged.n ∧
    0 < lower r.lo 800 ∧ 0 < lower r.cut 32)

def balance :=
  decide (1000*(r.cost*10000000000 + 10*r.m*SpectralChen.Lanes.S^2) ≤ 999*10*10000000000*SpectralChen.Lanes.S^2)
def paid : Bool := r.shape && r.plain.check && r.tagged.check && r.balance

end SignedReflection.Reciprocal.Micro.Row
end

/- Chen.Finite.BinaryBits -/
section
namespace SignedReflection.FiniteBits

def bound : Nat := 1210000
def stripes (d k : Nat) := ((1 <<< (d*k))-1)/((1 <<< d)-1)
def strike (d : Nat) := stripes d (bound/d+1) <<< (2*d)
def possible (d : Nat) := decide (2 ≤ d) &&
  (List.range 34).all (fun p => decide (2 ≤ p ∧ p < d → ¬ p ∣ d))

def combine (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | a::l => f a ||| combine f l

def moduli := (List.range 1101).filter possible
def bad := 3 ||| combine strike moduli
def candidates := ((1 <<< (bound+1))-1) ^^^ bad

structure Block where
  lo : Nat
  hi : Nat
  terms : List Nat

def blocks : List Block := [
  ⟨2,601,[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601]⟩,
  ⟨602,1489,[607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489]⟩,
  ⟨1490,2251,[1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251]⟩,
  ⟨2252,3169,[2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169]⟩,
  ⟨3170,4001,[3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001]⟩,
  ⟨4002,4759,[4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759]⟩,
  ⟨4760,5527,[4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527]⟩,
  ⟨5528,6379,[5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379]⟩]

def goal (n : Nat) := stripes 2 ((bound-n)/2+1) <<< n

def blockOK (a : Nat) (b : Block) : Bool :=
  b.terms.all (fun p => decide (b.lo ≤ p ∧ p ≤ b.hi) && candidates.testBit p) &&
  let w := combine (fun p => candidates <<< p) b.terms
  (w &&& goal a) == goal a

def test : Nat → Nat → List Block → Bool
  | _,_,[] => true
  | a,u,b::bs => decide (u < b.lo) && blockOK a b && test 100000 b.hi bs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6500000 in
theorem checked : test 4 0 blocks = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 6500000 in
theorem length_ok : blocks.length = 8 := by decide +kernel

end SignedReflection.FiniteBits
end
