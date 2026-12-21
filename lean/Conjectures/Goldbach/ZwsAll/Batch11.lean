import Conjectures.Goldbach.ZwsAll.Batch08

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Clocks.GlobalLanes -/
section
namespace SpectralChen.Lanes

def width := 160
def B := 2^width
def lane (x i : Nat) : Nat := x / B^i  %  B
def rows (n : Nat) : Nat := ((1 <<< (width*n))-1)/(B-1)
def fill (n c : Nat) := rows n * c

theorem bp : 0 < B := Nat.two_pow_pos _
theorem bo : 1 < B := by decide
theorem bn (i : Nat) : 0 < B^i := Nat.pow_pos bp

variable {x y i j k n a b c : Nat}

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

end SpectralChen.Lanes
end

/- SpectralChen.Clocks.GlobalLaneBits -/
section
namespace SpectralChen.Lanes

def clip (n x : Nat) := x &&& ((1 <<< (width*n))-1)
def down (n r x : Nat) := (x >>> r) &&& fill n (2^(width-r)-1)
def slide (j c x : Nat) := (x <<< (width*j)) + fill j c

variable {x y r i j n c : Nat}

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

theorem fill_lt (n : Nat) (hc : c < B) : fill n c < B^n := by
  have hh := Nat.mul_le_mul_left (rows n) (show c ≤ B-1 by omega)
  rw [rows_mul] at hh
  have := bn n
  unfold fill
  omega

theorem lane_slide_low (hl : i < j) (hc : c < B) (x : Nat) :
    lane (slide j c x) i = c := by
  have hu : lane (slide j c x) i = lane (fill j c) i := by
    rw [← lane_clip hl,← lane_clip (x:=fill j c) hl]
    simp only [clip,slide,Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,
      Nat.mul_add_mod_self_right]
  rw [hu,lane_fill hl hc]

theorem lane_slide_high (hl : j ≤ i) (hc : c < B) (x : Nat) :
    lane (slide j c x) i = lane x (i-j) := by
  rw [slide,Nat.shiftLeft_eq,Nat.pow_mul,← show B = 2^width from rfl,
    Nat.add_comm,lane,show B^i = B^j*B^(i-j) by
      rw [← Nat.pow_add,Nat.add_sub_of_le hl],
    ← Nat.div_div_eq_div_mul,Nat.add_mul_div_right _ _ (bn _),
    Nat.div_eq_of_lt (fill_lt j hc),Nat.zero_add]
  rfl

theorem lane_slide (hc : c < B) (j x i : Nat) :
    lane (slide j c x) i = if j ≤ i then lane x (i-j) else c := by
  split
  · exact lane_slide_high (by assumption) hc _
  · exact lane_slide_low (by omega) hc _

end SpectralChen.Lanes
end

/- SpectralChen.Clocks.GlobalLaneChoice -/
section
namespace SpectralChen.Lanes

def guard := 2^159
def Small (n x : Nat) := ∀ i < n, lane x i < guard
def flags (n x y : Nat) := down n 159 (fill n guard + x - clip n y)
def mask (n x y : Nat) := flags n x y * (B-1)
def choose (n m x y : Nat) :=
  (m &&& x) + ((fill n (B-1) - m) &&& y)
def meet (n x y : Nat) := choose n (mask n x y) y x
def below (n x y : Nat) : Bool := flags n y x == rows n

variable {x y i n : Nat}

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

theorem lane_mask (hx : Small n x) (hy : Small n y) (hi : i < n) :
    lane (mask n x y) i = if lane y i ≤ lane x i then B-1 else 0 := by
  have hs : ∀ j < n, lane (flags n x y) j * (B-1) < B := by
    intro j hj
    rw [lane_flags hx hy hj]
    have := bp
    split <;> simp <;> omega
  rw [mask,lane_mul hi hs,lane_flags hx hy hi]
  split <;> simp

theorem flags_lt (n x y : Nat) : flags n x y < B^n := by
  unfold flags down
  exact Nat.lt_of_le_of_lt (Nat.and_le_right ..) (fill_lt _ guard_lt_small)
where
  guard_lt_small : 2 ^ (width - 159) - 1 < B := by decide

theorem mask_lt (n x y : Nat) : mask n x y < B^n := by
  have ht : flags n x y ≤ rows n := by
    unfold flags down
    have h : 2 ^ (width - 159) - 1 = 1 := by decide
    rw [h,show fill n 1 = rows n by simp [fill]]
    exact Nat.and_le_right ..
  have hh := Nat.mul_le_mul_right (B-1) ht
  rw [rows_mul] at hh
  unfold mask
  have := bn n
  omega

theorem lane_top (x i : Nat) : (B-1) &&& lane x i = lane x i := by
  rw [Nat.and_comm,B,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (lane_lt _ _)

theorem lane_choose {m : Nat} (hm : m < B^n)
    (hf : ∀ i < n, lane m i = B-1 ∨ lane m i = 0) (x y : Nat) (hi : i < n) :
    lane (choose n m x y) i = if lane m i = B-1 then lane x i else lane y i := by
  have hp := bo
  have ht : B-1 < B := by omega
  have hh : ∀ j < n, lane m j ≤ lane (fill n (B-1)) j := by
    intro j hj
    rw [lane_fill hj ht]
    have := lane_lt m j
    omega
  have he := lanes_le hm hh
  have h : ∀ j < n, lane (m &&& x) j + lane ((fill n (B-1) - m) &&& y) j < B := by
    intro j hj
    rw [lane_and,lane_and,lane_sub hj he hh,lane_fill hj ht]
    rcases hf j hj with t|t
    · rw [t,Nat.sub_self,lane_top,Nat.zero_and,Nat.add_zero]
      exact lane_lt _ _
    · rw [t,Nat.sub_zero,lane_top,Nat.zero_and,Nat.zero_add]
      exact lane_lt _ _
  rw [choose,lane_add hi h,lane_and,lane_and,lane_sub hi he hh,lane_fill hi ht]
  rcases hf i hi with t|t
  · rw [t,Nat.sub_self,lane_top,Nat.zero_and,Nat.add_zero,ite_eq_left rfl]
  · rw [t,Nat.sub_zero,lane_top,Nat.zero_and,Nat.zero_add,ite_eq_right (by omega : 0 ≠ B-1)]

theorem lane_meet (hx : Small n x) (hy : Small n y) (hi : i < n) :
    lane (meet n x y) i = min (lane x i) (lane y i) := by
  have h : ∀ j < n, lane (mask n x y) j = B-1 ∨ lane (mask n x y) j = 0 := by
    intro j hj
    rw [lane_mask hx hy hj]
    split <;> simp
  rw [meet,lane_choose (mask_lt ..) h _ _ hi,lane_mask hx hy hi]
  have := bo
  split <;> split <;> omega

theorem below_spec (hx : Small n x) (hy : Small n y) (h : below n x y = true)
    (hi : i < n) : lane x i ≤ lane y i := by
  have he := (beq_iff_eq.mp h : flags n y x = rows n)
  have hh := lane_flags hy hx hi
  rw [he,lane_rows hi] at hh
  split at hh <;> omega

end SpectralChen.Lanes
end

/- SpectralChen.Clocks.GlobalLaneRound -/
section
namespace SpectralChen.Lanes

def S := 2^52
def lim := 2^96
def ok (n x : Nat) : Bool := (x &&& fill n (lim-1)) == x
def Fits (n x : Nat) : Prop := ∀ i < n, lane x i < lim
def up (x a : Nat) := (x*a+(S-1))/S
def scale (n x a : Nat) := down n 52 (x*a+fill n (S-1))
def rise (n a x y : Nat) := x + scale n (x+y) a
def inc (a x y : Nat) := x + up (x+y) a

variable {x y i j a b n c M : Nat}
theorem spos : 0 < S := by decide
theorem slim : S < lim := by decide
theorem lguard : lim < guard := by decide
theorem lB : lim < B := by decide

theorem ok_spec (h : ok n x = true) : Fits n x := by
  have he : x &&& fill n (lim-1) = x := beq_iff_eq.mp h
  intro i hi
  have hh := congrArg (fun u => lane u i) he
  change lane (x &&& fill n (lim-1)) i = lane x i at hh
  rw [lane_and,lane_fill hi (by decide : lim-1 < B),lim,
    Nat.and_two_pow_sub_one_eq_mod] at hh
  have hl := Nat.mod_lt (lane x i) (Nat.two_pow_pos 96)
  rw [hh] at hl
  exact hl

theorem Fits.small (hx : Fits n x) : Small n x :=
  fun _ hi => Nat.lt_trans (hx _ hi) lguard

theorem fits_fill (n : Nat) (hc : c < lim) : Fits n (fill n c) := by
  intro i hi
  rwa [lane_fill hi (Nat.lt_trans hc lB)]

theorem Fits.slide (hx : Fits n x) (j : Nat) (hc : c < lim) :
    Fits n (Lanes.slide j c x) := by
  intro i hi
  rw [lane_slide (Nat.lt_trans hc lB)]
  split
  · exact hx _ (by omega)
  · exact hc

theorem lane_scale (hi : i < n) (h : ∀ j < n, lane x j*a+(S-1) < B) :
    lane (scale n x a) i = up (lane x i) a := by
  have hm : ∀ j < n, lane x j*a < B := by intro j hj; have := h j hj; omega
  have hs : ∀ j < n, lane (x*a) j + lane (fill n (S-1)) j < B := by
    intro j hj
    rw [lane_mul hj hm,lane_fill hj (by decide : S-1 < B)]
    exact h j hj
  rw [scale,lane_down hi (by decide),lane_add hi hs,lane_mul hi hm,
    lane_fill hi (by decide : S-1 < B)]
  rfl

theorem up_le (ha : a ≤ S) (x : Nat) : up x a ≤ x := by
  have hh := Nat.mul_le_mul_left x ha
  have := spos
  apply Nat.le_of_lt_succ
  rw [up,Nat.div_lt_iff_lt_mul spos,Nat.succ_mul]
  omega

theorem up_mono (h : x ≤ y) (a : Nat) : up x a ≤ up y a :=
  Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _)

theorem rise_spec (hx : ∀ j < n, lane x j < 8*lim)
    (hy : ∀ j < n, lane y j < 8*lim) (ha : a ≤ S) (hi : i < n) :
    lane (rise n a x y) i = inc a (lane x i) (lane y i) := by
  have h₁ : ∀ j < n, lane x j + lane y j < B := by
    intro j hj
    exact Nat.lt_trans (Nat.add_lt_add (hx j hj) (hy j hj)) (by decide)
  have h₂ : ∀ j < n, lane (x+y) j*a + (S-1) < B := by
    intro j hj
    rw [lane_add hj h₁]
    have hh := Nat.mul_le_mul (Nat.le_of_lt (Nat.add_lt_add (hx j hj) (hy j hj))) ha
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hh _) (by decide)
  have h₃ : ∀ j < n, lane x j + lane (scale n (x+y) a) j < B := by
    intro j hj
    rw [lane_scale hj h₂,lane_add hj h₁]
    have hh := Nat.le_trans (up_le ha _) (Nat.le_of_lt (Nat.add_lt_add (hx j hj) (hy j hj)))
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt (hx j hj)) hh) (by decide)
  rw [rise,lane_add hi h₃,lane_scale hi h₂,lane_add hi h₁]
  rfl

theorem fits_inc (ha : a ≤ S) (hx : x < lim) (hy : y < lim) :
    inc a x y < 3*lim := by
  unfold inc
  have := up_le ha (x+y)
  omega

theorem upper_inc (ha : a ≤ S) (hx : x < lim) (hy : y < 3*lim) :
    inc a x y < 5*lim := by
  unfold inc
  have := up_le ha (x+y)
  omega

theorem fits_wide (hx : Fits n x) (i : Nat) (hi : i < n) : lane x i < 8*lim := by
  have := hx i hi
  omega

end SpectralChen.Lanes
end

/- SpectralChen.Clocks.GlobalLaneRun -/
section
namespace SpectralChen.Lanes

structure Pair where
  u : Nat
  d : Nat
  deriving Inhabited

def Pair.bounded (n : Nat) (X : Pair) := Fits n X.u ∧ Fits n X.d
def Pair.check (n : Nat) (X : Pair) := ok n X.u && ok n X.d
def Pair.wide (n : Nat) (X : Pair) := (∀ i < n, lane X.u i < 3*lim) ∧ Fits n X.d

def start (n c b : Nat) : Pair := ⟨fill n b,fill n c⟩
def top (n c a : Nat) (X : Pair) : Pair :=
  ⟨rise n a X.u (fill n c), fill n c⟩
def step (n c a j : Nat) (X Y : Pair) : Pair :=
  ⟨rise n a X.u (slide j c Y.d),
    meet n (fill n c) (fill j c + rise n a X.d (slide j 0 Y.u))⟩
def cross (n c a j : Nat) (X : Pair) : Nat → Pair
  | 0 => top n c a X
  | m+1 => step n c a j X (cross n c a j X m)
def head (n j R : Nat) (X : Pair) : Pair :=
  let gate := (1 <<< (width*j))-1
  ⟨(X.u &&& gate) + (meet n X.u R - (meet n X.u R &&& gate)),
   (X.d &&& gate) + (meet n X.d R - (meet n X.d R &&& gate))⟩

variable {n c a b j i : Nat} {X Y : Pair}

theorem Pair.check_spec (h : X.check n = true) : X.bounded n :=
  ⟨ok_spec (Bool.and_eq_true _ _ |>.mp h).1,ok_spec (Bool.and_eq_true _ _ |>.mp h).2⟩

theorem Pair.bounded.wide (hx : X.bounded n) : X.wide n := by
  refine ⟨?_,hx.2⟩
  intro i hi
  have := hx.1 i hi
  omega

theorem lane_start (hi : i < n) (hc : c < lim) (hb : b < lim) :
    lane (start n c b).u i = b ∧ lane (start n c b).d i = c :=
  ⟨lane_fill hi (Nat.lt_trans hb lB),lane_fill hi (Nat.lt_trans hc lB)⟩

theorem lane_top_u (hx : X.bounded n) (hc : c < lim) (ha : a ≤ S) (hi : i < n) :
    lane (top n c a X).u i = inc a (lane X.u i) c := by
  simp only [top,rise_spec (fits_wide hx.1) (fits_wide (fits_fill n hc)) ha hi,
    lane_fill hi (Nat.lt_trans hc lB)]

theorem lane_top_d (hc : c < lim) (hi : i < n) (a : Nat) (X : Pair) :
    lane (top n c a X).d i = c := lane_fill hi (Nat.lt_trans hc lB)

theorem top_wide (hx : X.bounded n) (hc : c < lim) (ha : a ≤ S) :
    (top n c a X).wide n := by
  refine ⟨?_,fits_fill _ hc⟩
  intro i hi
  rw [lane_top_u hx hc ha hi]
  exact fits_inc ha (hx.1 i hi) hc

theorem lane_step_u (hx : X.bounded n) (hy : Y.wide n) (hc : c < lim) (ha : a ≤ S)
    (hi : i < n) (j : Nat) :
    lane (step n c a j X Y).u i =
      inc a (lane X.u i) (if j ≤ i then lane Y.d (i-j) else c) := by
  simp only [step,rise_spec (fits_wide hx.1) (fits_wide (hy.2.slide j hc)) ha hi,
    lane_slide (Nat.lt_trans hc lB)]

theorem lane_fill_high (h : j ≤ i) (hc : c < B) : lane (fill j c) i = 0 := by
  have ht : fill j c < B^i :=
    Nat.lt_of_lt_of_le (fill_lt j hc) (Nat.pow_le_pow_right bp h)
  rw [lane,Nat.div_eq_of_lt ht,Nat.zero_mod]

theorem lane_step_d (hx : X.bounded n) (hy : Y.wide n) (hc : c < lim) (ha : a ≤ S)
    (hi : i < n) (j : Nat) :
    lane (step n c a j X Y).d i =
      if j ≤ i then min c (inc a (lane X.d i) (lane Y.u (i-j))) else c := by
  have hz : ∀ k < n, lane (slide j 0 Y.u) k < 3*lim := by
    intro k hk
    rw [lane_slide bp]
    split
    · exact hy.1 _ (by omega)
    · decide
  have hz' : ∀ k < n, lane (slide j 0 Y.u) k < 8*lim := by
    intro k hk
    have := hz k hk
    omega
  have h' {k : Nat} (hk : k < n) := rise_spec (fits_wide hx.2) hz' ha hk
  have hB := Nat.lt_trans hc lB
  have h₂ : ∀ k < n, lane (fill j c) k + lane (rise n a X.d (slide j 0 Y.u)) k < guard := by
    intro k hk
    rw [h' hk]
    have hh := upper_inc ha (hx.2 k hk) (hz k hk)
    have hs : lane (fill j c) k < lim := by
      by_cases h : k < j
      · rwa [lane_fill h hB]
      rw [lane_fill_high (Nat.le_of_not_gt h) hB]
      decide
    exact Nat.lt_trans (Nat.add_lt_add hs hh) (by decide)
  have hh : ∀ k < n, lane (fill j c) k + lane (rise n a X.d (slide j 0 Y.u)) k < B :=
    fun _ hk => Nat.lt_trans (h₂ _ hk) guard_lt
  have hs : Small n (fill j c + rise n a X.d (slide j 0 Y.u)) := by
    intro k hk
    rw [lane_add hk hh]
    exact h₂ k hk
  change lane (meet _ _ _) _ = _
  rw [lane_meet (fits_fill n hc).small hs hi,lane_fill hi hB,lane_add hi hh,h' hi,lane_slide bp]
  split
  · rw [lane_fill_high (by assumption) hB,Nat.zero_add]
  · rw [lane_fill (by omega : i < j) hB]
    omega

theorem step_wide (hx : X.bounded n) (hy : Y.wide n) (hc : c < lim) (ha : a ≤ S)
    (j : Nat) : (step n c a j X Y).wide n := by
  constructor
  · intro i hi
    rw [lane_step_u hx hy hc ha hi]
    apply fits_inc ha (hx.1 i hi)
    split
    · exact hy.2 _ (by omega)
    · exact hc
  · intro i hi
    rw [lane_step_d hx hy hc ha hi]
    split <;> omega

theorem cross_wide (hx : X.bounded n) (hc : c < lim) (ha : a ≤ S) (j m : Nat) :
    (cross n c a j X m).wide n := by
  induction m with
  | zero => exact top_wide hx hc ha
  | succ m ih => exact step_wide hx ih hc ha _

end SpectralChen.Lanes
end

/- SpectralChen.Clocks.GlobalLaneQuote -/
section
namespace SpectralChen.Lanes
variable {n A D fast slow i j r x y : Nat} {X : Pair}

def E := 2^60
def quote (n A D fast slow : Nat) :=
  down n 60 (fast*A+slow*D+fill n (E-1))

theorem lane_quote (hi : i < n) (hA : A < 2^98) (hD : D < 2^98)
    (hf : ∀ k < n, lane fast k ≤ E) (hs : ∀ k < n, lane slow k ≤ E) :
    lane (quote n A D fast slow) i =
      (A*lane fast i+D*lane slow i+(E-1))/E := by
  have h₁ : ∀ j < n, lane fast j*A < B := fun j hj =>
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (hf j hj) (Nat.le_of_lt hA)) (by decide)
  have h₂ : ∀ j < n, lane slow j*D < B := fun j hj =>
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (hs j hj) (Nat.le_of_lt hD)) (by decide)
  have h₃ : ∀ j < n, lane (fast*A) j + lane (slow*D) j ≤ E*2^98 + E*2^98 := by
    intro j hj
    rw [lane_mul hj h₁,lane_mul hj h₂]
    exact Nat.add_le_add (Nat.mul_le_mul (hf j hj) (Nat.le_of_lt hA))
      (Nat.mul_le_mul (hs j hj) (Nat.le_of_lt hD))
  have h₄ : ∀ j < n, lane (fast*A) j + lane (slow*D) j < B :=
    fun j hj => Nat.lt_of_le_of_lt (h₃ j hj) (by decide)
  have h₅ : ∀ j < n, lane (fast*A+slow*D) j + lane (fill n (E-1)) j < B := by
    intro j hj
    rw [lane_add hj h₄,lane_fill hj (by decide : E-1 < B)]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (h₃ j hj) _) (by decide)
  rw [quote,lane_down hi (by decide),lane_add hi h₅,lane_add hi h₄,lane_mul hi h₁,
      lane_mul hi h₂,lane_fill hi (by decide : E-1 < B),Nat.mul_comm A,Nat.mul_comm D]
  rfl

theorem quote_small (n A D fast slow : Nat) : Small n (quote n A D fast slow) := by
  intro i hi
  rw [quote,lane_down hi (by decide),Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  exact Nat.lt_of_lt_of_le (lane_lt _ _) (by decide)

theorem clip_eq (n x : Nat) : clip n x = x  %  B^n := by
  rw [clip,Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.pow_mul]
  rfl

theorem lane_merge (x y i j : Nat) :
    lane (clip j x + (y-clip j y)) i = if j ≤ i then lane y i else lane x i := by
  have h : y-clip j y = B^j * (y/B^j) := by
    rw [clip_eq]
    have := Nat.mod_add_div y (B^j)
    omega
  rw [h]
  split
  · rename_i he
    rw [lane,show B^i = B^j*B^(i-j) by rw [←Nat.pow_add,Nat.add_sub_of_le he],
        ←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (bn _),
        Nat.div_eq_of_lt (clip_lt _ _),Nat.zero_add,Nat.div_div_eq_div_mul,
        ←Nat.pow_add,Nat.add_sub_of_le he]
    rfl
  · have hl : i < j := by omega
    rw [←lane_clip hl,clip_eq j (clip _ _ + _),Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (clip_lt j x),lane_clip hl]

theorem lane_head (hi : i < n) (hx : X.wide n) (hr : Small n r) (j : Nat) :
    lane (head n j r X).u i = (if j ≤ i then min (lane X.u i) (lane r i) else lane X.u i) ∧
    lane (head n j r X).d i = (if j ≤ i then min (lane X.d i) (lane r i) else lane X.d i) := by
  have hu : Small n X.u := fun k hk => Nat.lt_trans (hx.1 k hk) (by decide)
  have h₁ := lane_merge X.u (meet n X.u r) i j
  have h₂ := lane_merge X.d (meet n X.d r) i j
  rw [lane_meet hu hr hi] at h₁
  rw [lane_meet hx.2.small hr hi] at h₂
  exact ⟨h₁,h₂⟩

end SpectralChen.Lanes
end

/- SpectralChen.Clocks.GlobalLaneOrder -/
section
namespace SpectralChen.Lanes
variable {n j c a x y : Nat} {X Y Z : Pair}

def Pair.le (n : Nat) (X Y : Pair) : Prop :=
  ∀ i < n, lane X.u i ≤ lane Y.u i ∧ lane X.d i ≤ lane Y.d i

theorem inc_mono (h : x ≤ y) (a b : Nat) : inc a b x ≤ inc a b y :=
  Nat.add_le_add_left (up_mono (Nat.add_le_add_left h _) _) _

theorem step_mono (hx : X.bounded n) (hy : Y.wide n) (hz : Z.wide n) (hc : c < lim)
    (ha : a ≤ S) (h : Pair.le n Y Z) (j : Nat) :
    Pair.le n (step n c a j X Y) (step n c a j X Z) := by
  intro i hi
  rw [lane_step_u hx hy hc ha hi,lane_step_u hx hz hc ha hi,lane_step_d hx hy hc ha hi,
    lane_step_d hx hz hc ha hi]
  have hh := h (i-j) (by omega)
  split
  · exact ⟨inc_mono hh.2 _ _,by have h := inc_mono hh.1 a (lane X.d i); omega⟩
  · exact ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem step_top (hx : X.bounded n) (hc : c < lim) (ha : a ≤ S) (j : Nat) :
    Pair.le n (step n c a j X (top n c a X)) (top n c a X) := by
  intro i hi
  have hy := top_wide hx hc ha
  rw [lane_step_u hx hy hc ha hi,lane_step_d hx hy hc ha hi,lane_top_u hx hc ha hi,
    lane_top_d hc hi,lane_top_d hc (Nat.lt_of_le_of_lt (Nat.sub_le _ j) hi)]
  split <;> omega

theorem cross_le (hx : X.bounded n) (hc : c < lim) (ha : a ≤ S) (j m : Nat) :
    Pair.le n (step n c a j X (cross n c a j X m)) (cross n c a j X m) := by
  induction m with
  | zero => exact step_top hx hc ha _
  | succ m ih =>
    rw [cross]
    exact step_mono hx (step_wide hx (cross_wide hx hc ha _ _) hc ha _)
      (cross_wide hx hc ha _ _) hc ha ih _

end SpectralChen.Lanes
end

/- SpectralChen.Clocks.GlobalLaneSeries -/
section
namespace SpectralChen.Lanes

def series (r : Nat) : Nat → Nat → Nat × Nat
  | 0,a => (a, (a*r + (E-1)) >>> 60)
  | h+1,a =>
    let p := series r h a
    let q := series r h p.2
    (p.1 + (q.1 <<< (width * 2^h)),q.2)

def power (r n : Nat) := clip n (series r (Nat.log2 n + 1) E).1

def testPower (n r x : Nat) :=
  ok n x && decide (r ≤ E ∧ E ≤ lane x 0) &&
  below n x (fill n E) && below n (slide 1 0 (x*r)) (x*E)

variable {n r x : Nat}

theorem test_power_ok (h : testPower n r x = true) :
    E ≤ lane x 0 ∧ (∀ i < n, lane x i ≤ E) ∧
      ∀ i : Nat, i+1 < n → lane x i * r ≤ lane x (i+1) * E := by
  simp only [testPower,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hx,hr,hl⟩,h₁⟩,h₂⟩ := h
  have hs := ok_spec hx
  have hm : ∀ i < n, lane x i ≤ E := by
    intro i hi
    have hh := below_spec hs.small (fits_fill n (by decide : E < lim)).small h₁ hi
    rwa [lane_fill hi (by decide : E < B)] at hh
  refine ⟨hl,hm,?_⟩
  have hg : ∀ j < n, lane x j * E < B := fun j hj =>
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (hm j hj)) (by decide)
  have hg' : ∀ j < n, lane x j * r < B := fun j hj =>
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (hm j hj) hr) (by decide)
  have hy : Small n (x*E) := by
    intro j hj
    rw [lane_mul hj hg]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (hm j hj)) (by decide)
  have hz : Small n (slide 1 0 (x*r)) := by
    intro j hj
    rw [lane_slide bp]
    split
    · have hlj : j-1 < n := by omega
      rw [lane_mul hlj hg']
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (hm _ hlj) hr) (by decide)
    · decide
  intro i hi
  have hh := below_spec hz hy h₂ hi
  rw [lane_slide_high (by omega : 1 ≤ i+1) bp,Nat.add_sub_cancel,lane_mul hi hg,
      lane_mul (by omega : i < n) hg'] at hh
  exact hh

end SpectralChen.Lanes
end

/- SpectralChen.Transfer.GlobalResolventBins -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite
open SignedStep Real

def block (cap x : ℝ) (j : ℕ) (P Q : Bounds) : Bounds := fun k =>
  if j ≤ k then
    (bump x (P k).1 (Q (k-j)).2, min cap (bump x (P k).2 (Q (k-j)).1))
  else (bump x (P k).1 cap,cap)

variable {cap x y M : ℝ} {P Q S : Bounds} {j : ℕ} {L : List ℝ}

private theorem bump_le {a b c d : ℝ} (hx : 0 ≤ x) (hac : a ≤ c) (hbd : b ≤ d) :
    bump x a b ≤ bump x c d := add_le_add hac (mul_le_mul_of_nonneg_left (add_le_add hac hbd) hx)

private theorem bump_add {a b c : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : 0 ≤ y) (hc : c ≤ bump (exp y-1) a b) :
    bump x c b ≤ bump (exp (x+y)-1) a b := by
  have h := bump_le (b:=b) hx hc le_rfl
  have hmul := mul_le_mul_of_nonneg_right (add_one_le_exp x)
    (mul_nonneg (exp_pos y).le (add_nonneg ha hb))
  rw [exp_add]
  unfold bump at *
  linarith only [h,hmul]

private theorem block_mono (hp : Valid cap P) (hq : Valid cap Q) (hle : x ≤ y) :
    block cap x j P Q ≤ block cap y j P Q := by
  have hc : 0 ≤ cap := (hp 0).2.1.trans (hp 0).2.2
  intro k
  have h₁ := hp k
  have h₂ := hq (k-j)
  unfold block bump
  split
  · exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (add_nonneg h₁.1 h₂.2.1)),
      min_le_min le_rfl (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hle (add_nonneg h₁.2.1 h₂.1)))⟩
  · exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (add_nonneg h₁.1 hc)),le_rfl⟩

theorem step_block (hp : Valid cap P) (hq : Valid cap Q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : S ≤ block cap (exp y-1) j P Q)
    (hs' : S ≤ Q) :
    step cap x j S ≤ block cap (exp (x+y)-1) j P Q := by
  intro k
  have h := hs k
  have hu := hs' (k-j)
  have h₁ := hp k
  have h₂ := hq (k-j)
  unfold step block at *
  split
  · rename_i hle
    rw [ite_eq_left hle] at h
    exact ⟨(bump_le hx le_rfl hu.2).trans (bump_add hx h₁.1 h₂.2.1 hy h.1),
      min_le_min le_rfl ((bump_le hx le_rfl hu.1).trans
        (bump_add hx h₁.2.1 h₂.1 hy (h.2.trans (min_le_right _ _))))⟩
  · rename_i hlt
    rw [ite_eq_right hlt] at h
    exact ⟨bump_add hx h₁.1 (h₁.2.1.trans h₁.2.2) hy h.1,le_rfl⟩

theorem advance_block (hp : Valid cap P) (hq : Valid cap Q)
    (hL : ∀ x ∈ L, 0 ≤ x) (hM : L.sum ≤ M)
    (hb : block cap (exp M-1) j P Q ≤ Q) :
    advanceAll cap j L P ≤ block cap (exp L.sum-1) j P Q := by
  induction L with
  | nil =>
    intro k
    simp only [advanceAll,List.foldr_nil,List.sum_nil,exp_zero,sub_self,block,bump,
      zero_mul,add_zero]
    split
    · exact ⟨le_rfl,le_min (hp k).2.2 le_rfl⟩
    · exact ⟨le_rfl,(hp k).2.2⟩
  | cons x L ih =>
    have hx := hL x List.mem_cons_self
    have hy : ∀ y ∈ L, 0 ≤ y := fun y h => hL y (List.mem_cons_of_mem _ h)
    rw [List.sum_cons] at hM ⊢
    have ht : L.sum ≤ M := by linarith
    have h := ih hy ht
    exact step_block hp hq hx (List.sum_nonneg hy) h
      (h.trans ((block_mono hp hq (sub_le_sub (exp_le_exp.mpr ht) le_rfl)).trans hb))

theorem block_bound (hp : Valid cap P) (hq : Valid cap Q)
    (hL : ∀ x ∈ L, 0 ≤ x) (hM : L.sum ≤ M)
    (hb : block cap (exp M-1) j P Q ≤ Q) :
    advanceAll cap j L P ≤ Q :=
  (advance_block hp hq hL hM hb).trans ((block_mono hp hq
    (sub_le_sub (exp_le_exp.mpr hM) le_rfl)).trans hb)

theorem Covers.bin {D : Sample} {s t h : ℝ} {R J I B : List ℕ}
    (hc : Covers D s t h (J ++ B) I P) (hs : 0 < s)
    (hr : R = J ++ (B ++ I)) (ho : ∀ a ∈ R, 3 ≤ a)
    (hc₀ : Cap D s cap R) (hp : Valid cap P) (hq : Valid cap Q)
    (hj : ∀ p ∈ B, log p ≤ j*h) (hM : (B.map mass).sum ≤ M)
    (hb : block cap (exp M-1) j P Q ≤ Q) :
    Covers D s t h J (B ++ I) Q := by
  apply (hc.many hs hr ho hc₀ hp hj).mono
  apply block_bound hp hq _ hM hb
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact mass_nonneg (ho p (by simp [hr,hp]))

end SpectralChen.Resolvent.Finite

end
end

/- SpectralChen.Transfer.GlobalResolventTransport -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite
open Real SignedStep

abbrev Charges := List (ℕ × ℝ)

def tail (u : ℕ) : Charges → ℝ
  | [] => 0
  | z :: L => (if u ≤ z.1 then z.2 else 0) + tail u L

def run (c : ℝ) (L : Charges) (P : Bounds) :=
  L.foldr (fun z Q => step c z.2 z.1 Q) P

def OrderedMass (L : Charges) :=
  (∀ z ∈ L, 0 < z.2) ∧ L.Pairwise (fun a b => b.1 ≤ a.1)

inductive Paid (cap : ℝ) (P : Bounds) : Charges → Bounds → Prop where
  | nil (hp : Valid cap P) : Paid cap P [] P
  | cons {L : Charges} {R Q : Bounds} {M : ℝ} {j : ℕ}
      (hprev : Paid cap P L R) (hM : 0 ≤ M) (hsorted : ∀ a ∈ L, a.1 ≤ j)
      (hq : Valid cap Q) (hblock : block cap (exp M - 1) j R Q ≤ Q) :
      Paid cap P ((j,M)::L) Q

variable {cap M x : ℝ} {P Q R : Bounds} {i j : ℕ} {L A B : Charges}

theorem tail_nonnegative (h : ∀ a ∈ L, 0 ≤ a.2) (u : ℕ) : 0 ≤ tail u L := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih =>
    rw [tail]
    apply add_nonneg _ (ih fun z hz => h z (List.mem_cons_of_mem _ hz))
    split
    · exact h a List.mem_cons_self
    · exact le_rfl

theorem tail_zero (hu : ∀ a ∈ L, a.1 < i) : tail i L = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [tail,ite_eq_right (hu a List.mem_cons_self).not_ge,zero_add]
    exact ih fun z hz => hu z (List.mem_cons_of_mem _ hz)

theorem tail_member (h : OrderedMass L) (a : ℕ × ℝ) (ha : a ∈ L) : 0 < tail a.1 L := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    have ht : OrderedMass L :=
      ⟨fun z hz => h.1 z (List.mem_cons_of_mem _ hz), (List.pairwise_cons.mp h.2).2⟩
    rw [tail]
    rcases List.mem_cons.mp ha with e|ha
    · subst b
      rw [ite_eq_left le_rfl]
      exact add_pos_of_pos_of_nonneg (h.1 _ List.mem_cons_self)
        (tail_nonnegative (fun z hz => (ht.1 z hz).le) _)
    · apply add_pos_of_nonneg_of_pos _ (ih ht ha)
      split
      · exact (h.1 _ List.mem_cons_self).le
      · exact le_rfl

theorem OrderedMass.valid (h : OrderedMass L) (hp : Valid cap P) (ha : Antitone P) :
    Valid cap (run cap L P) ∧ Antitone (run cap L P) := by
  induction L with
  | nil => exact ⟨hp,ha⟩
  | cons a L ih =>
    obtain ⟨hv,ht⟩ := ih ⟨fun z hz => h.1 z (List.mem_cons_of_mem _ hz),
      (List.pairwise_cons.mp h.2).2⟩
    have hx := (h.1 a List.mem_cons_self).le
    exact ⟨valid_step hv hx,capacity_antitone hv ht hx⟩

theorem lift_mono {xs : List ℝ} (hx : ∀ x ∈ xs, 0 ≤ x) (hle : P ≤ Q) :
    advanceAll cap j xs P ≤ advanceAll cap j xs Q := by
  induction xs with
  | nil => exact hle
  | cons x xs ih =>
    exact step_mono (hx x List.mem_cons_self)
      (ih fun y hy => hx _ (List.mem_cons_of_mem _ hy))

theorem peel (ha : OrderedMass A) (hb : ∀ z ∈ B, 0 ≤ z.2) (hm : 0 ≤ M)
    (hj : ∀ z ∈ A, z.1 ≤ j) (ht : ∀ u, tail u A ≤ M + tail u B)
    (hp : Valid cap P) (hP : Antitone P) :
    ∃ (xs : List ℝ) (T : Charges), (∀ x ∈ xs, 0 ≤ x) ∧ xs.sum ≤ M ∧
      OrderedMass T ∧ (∀ u, tail u T ≤ tail u B) ∧
      run cap A P ≤ advanceAll cap j xs (run cap T P) := by
  induction A generalizing M with
  | nil =>
    exact ⟨[],[],by simp,hm,ha,tail_nonnegative hb,le_rfl⟩
  | cons a A ih =>
    have hx := ha.1 a List.mem_cons_self
    have hA : OrderedMass A := ⟨fun z hz => ha.1 z (List.mem_cons_of_mem _ hz),
      (List.pairwise_cons.mp ha.2).2⟩
    have htop := (List.pairwise_cons.mp ha.2).1
    have hij := hj a List.mem_cons_self
    obtain ⟨hv,hu⟩ := hA.valid hp hP
    by_cases h : a.2 ≤ M
    · have hnext : ∀ u, tail u A ≤ M - a.2 + tail u B := by
        intro u
        by_cases hh : u ≤ a.1
        · have ht' := ht u
          rw [tail,ite_eq_left hh] at ht'
          linarith
        · rw [tail_zero (fun z hz => lt_of_le_of_lt (htop z hz) (not_le.mp hh))]
          exact add_nonneg (sub_nonneg.mpr h) (tail_nonnegative hb u)
      obtain ⟨xs,T,hxs,hM,hT,hb',hle⟩ := ih hA (sub_nonneg.mpr h)
        (fun z hz => hj z (List.mem_cons_of_mem _ hz)) hnext
      refine ⟨a.2::xs,T,?_,by rw [List.sum_cons]; linarith,hT,hb',?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact hx.le
        · exact hxs _ hy
      · exact (shift_mono hv hu hx.le hij).trans (step_mono hx.le hle)
    · have hrem : 0 < a.2 - M := sub_pos.mpr (not_le.mp h)
      let T := (a.1,a.2-M)::A
      have hT : OrderedMass T := by
        refine ⟨?_,List.pairwise_cons.mpr ⟨htop,hA.2⟩⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact hrem
        · exact hA.1 z hz
      refine ⟨[M],T,by simpa using hm,by simp,hT,?_,?_⟩
      · intro u
        by_cases hh : u ≤ a.1
        · have ht' := ht u
          rw [tail,ite_eq_left hh] at ht'
          simp only [T,tail,ite_eq_left hh]
          linarith
        · rw [tail_zero (L:=T) (by
            intro z hz
            rcases List.mem_cons.mp hz with rfl|hz
            · exact not_le.mp hh
            · exact lt_of_le_of_lt (htop z hz) (not_le.mp hh))]
          exact tail_nonnegative hb u
      · have he := split_step (j:=a.1) hv hrem.le hm
        rw [sub_add_cancel] at he
        obtain ⟨hv',hu'⟩ := hT.valid hp hP
        exact he.trans (shift_mono hv' hu' hm hij)

theorem Paid.valid (hp : Paid cap P L Q) : Valid cap Q := by
  cases hp with
  | nil h => exact h
  | cons _ _ _ h _ => exact h

theorem Paid.positive (hp : Paid cap P L Q) : ∀ z ∈ L, 0 ≤ z.2 := by
  induction hp with
  | nil => simp
  | cons _ hM _ _ _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hM
    · exact ih _ hz

theorem Paid.transport (hpay : Paid cap P B Q) (hp : Valid cap P) (hP : Antitone P)
    (ha : OrderedMass A) (ht : ∀ u, tail u A ≤ tail u B) :
    run cap A P ≤ Q := by
  induction hpay generalizing A with
  | nil =>
    cases A with
    | nil => exact le_rfl
    | cons z A => exact False.elim ((tail_member ha z List.mem_cons_self).not_ge (ht z.1))
  | @cons B R Q M j hprev hm hj hq hb ih =>
    have htop : ∀ z ∈ A, z.1 ≤ j := by
      intro z hz
      by_contra! h
      have hk := ht z.1
      rw [tail,ite_eq_right h.not_ge,tail_zero (fun a ha => lt_of_le_of_lt (hj a ha) h),zero_add] at hk
      exact (tail_member ha z hz).not_ge hk
    have ht' : ∀ u, tail u A ≤ M + tail u B := by
      intro u
      apply (ht u).trans
      rw [tail]
      exact add_le_add (by split <;> first | exact le_rfl | exact hm) le_rfl
    obtain ⟨xs,T,hxs,hM,hT,hb',hle⟩ := peel ha hprev.positive hm htop ht' hp hP
    exact hle.trans ((lift_mono hxs (ih hT hb')).trans (block_bound hprev.valid hq hxs hM hb))

def charges (f : ℕ → ℕ) (B : List ℕ) : Charges := B.map (fun p => (f p,mass p))

theorem charges_sorted {f : ℕ → ℕ} {B : List ℕ} (hf : B.Pairwise (fun a b => f b ≤ f a))
    (ho : ∀ p ∈ B, 3 ≤ p) : OrderedMass (charges f B) := by
  refine ⟨?_,List.pairwise_map.mpr hf⟩
  intro z hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
  have hh : (3:ℝ) ≤ p := by exact_mod_cast ho p hp
  exact div_pos (by norm_num) (by linarith)

theorem Covers.run {D : Sample} {s t h : ℝ} {T J I B : List ℕ} {f : ℕ → ℕ}
    (hc : Covers D s t h (J ++ B) I P) (hs : 0 < s)
    (hr : T = J ++ (B ++ I)) (ho : ∀ p ∈ T, 3 ≤ p) (hc₀ : Cap D s cap T)
    (hp : Valid cap P) (ha : Antitone P)
    (hj : ∀ p ∈ B, log p ≤ f p*h) (hf : B.Pairwise (fun a b => f b ≤ f a)) :
    Covers D s t h J (B ++ I) (Finite.run cap (charges f B) P) := by
  induction B generalizing J with
  | nil => simpa [Finite.run,charges] using hc
  | cons p B ih =>
    have he : T = J ++ p :: (B ++ I) := hr
    have hsub : (J ++ [p]) ++ B = J ++ (p::B) := by simp
    have hf' := (List.pairwise_cons.mp hf).2
    have hprev := ih (J:=J++[p]) (by rw [hsub]; exact hc) (by simp [he])
      (fun q h => hj q (List.mem_cons_of_mem _ h)) hf'
    have hvalid := ((charges_sorted hf' (fun q hq => ho q (by simp [he,hq]))).valid hp ha).1
    exact hprev.advance hs he ho hc₀ hvalid (hj p List.mem_cons_self)

theorem Covers.transport {D : Sample} {s t h : ℝ} {T J I B : List ℕ} {f : ℕ → ℕ}
    (hc : Covers D s t h (J ++ B) I P) (hs : 0 < s)
    (hr : T = J ++ (B ++ I)) (ho : ∀ p ∈ T, 3 ≤ p) (hc₀ : Cap D s cap T)
    (hp : Valid cap P) (ha : Antitone P)
    (hj : ∀ p ∈ B, log p ≤ f p*h) (hf : B.Pairwise (fun a b => f b ≤ f a))
    (hpay : Paid cap P L Q) (ht : ∀ u, tail u (charges f B) ≤ tail u L) :
    Covers D s t h J (B ++ I) Q :=
  (hc.run hs hr ho hc₀ hp ha hj hf).mono (hpay.transport hp ha
    (charges_sorted hf (fun p hm => ho p (by simp [hr,hm]))) ht)

end SpectralChen.Resolvent.Finite

end
end

/- SpectralChen.Transfer.GlobalResolventSurvival -/
section
noncomputable section
namespace SpectralChen.Resolvent
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell (prod)
open SpectralChen.Intervals.Rows.Quadratic (prime_divisor_count)
open SpectralChen.Intervals.Rows (V)
open Finset Real

def deleted (P : List ℕ) (N : ℕ) := P.toFinset.filter fun p => p ∣ N

theorem deleted_eq {P : List ℕ} (hd : P.Nodup) (N : ℕ) :
    prob N P * ∏ p ∈ deleted P N, (1-g p) = v P := by
  induction P with
  | nil => simp [prob,independent_mask hd,deleted,v]
  | cons p P ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    have hx : p ∉ deleted P N := by simp [deleted,hn]
    rw [prob_cons hd,v,←ih ht]
    have he : deleted (p::P) N = if p ∣ N then insert p (deleted P N) else deleted P N := by
      simp [deleted,filter_insert]
    rw [he]
    by_cases hp : p ∣ N <;> simp [hp,prod_insert hx] <;> ring

private theorem product_lower {S : Finset ℕ} {r : ℝ} (hr : 1 ≤ r)
    (h : ∀ p ∈ S, r+1 ≤ (p:ℝ)) :
    1 - (S.card:ℝ)/r ≤ ∏ p ∈ S, (1-g p) := by
  have hr0 : 0 < r := by linarith
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hn ih =>
    have hh := h p (mem_insert_self ..)
    have hl : 1/r ≥ g p := one_div_le_one_div_of_le hr0 (by linarith)
    have hu : g p ≤ 1 := hl.trans ((div_le_one hr0).mpr hr)
    have ht := ih fun q hq => h q (mem_insert_of_mem hq)
    have hn' : 0 ≤ (S.card:ℝ)/r := by positivity
    have hp : 0 ≤ g p := div_nonneg (by norm_num) (by linarith)
    rw [prod_insert hn,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,add_div]
    linarith only [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hu),mul_nonneg hp hn',hl]

private theorem cutoff_growth {L : ℝ} (hl : 4600 ≤ L) :
    5000*L+1 ≤ exp (0.089*L) := by
  have h : (2:ℝ)^20 ≤ exp (0.049*L) := by
    have h2 : 2 ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
    refine (pow_le_pow_left₀ (by norm_num) h2 20).trans ?_
    rw [← exp_nat_mul,exp_le_exp]
    norm_num
    linarith only [hl]
  rw [show 0.089*L = 0.049*L+0.04*L by ring,exp_add]
  apply le_trans _ (mul_le_mul h (add_one_le_exp (0.04*L)) (by linarith) (exp_pos _).le)
  norm_num
  linarith only [hl]

theorem omitted_product {N u : ℕ} {S : Finset ℕ} (hl : 4600 ≤ log N)
    (hu : 0 < u) (hn : u < N)
    (hp : ∀ p ∈ S, Nat.Prime p ∧ p ∣ N*u ∧ exp (0.089 * log N) < (p:ℝ)) :
    0.9992 ≤ ∏ p ∈ S, (1-g p) := by
  have hN : 0 < N := by omega
  have hsub : S ⊆ (N*u).primeFactors := fun p h =>
    (hp p h).1.mem_primeFactors (hp p h).2.1 (Nat.mul_pos hN hu).ne'
  have hc := prime_divisor_count (Nat.mul_pos hN hu)
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at hc
  have hc' : (S.card:ℝ) ≤ 4*log N := by
    have he : (S.card:ℝ) ≤ (N*u).primeFactors.card := by exact_mod_cast card_le_card hsub
    linarith only [he,hc,log_le_log (by positivity : (0:ℝ) < u)
      (by exact_mod_cast hn.le : (u:ℝ) ≤ N)]
  apply le_trans _ (product_lower (r:=5000*log N) (by linarith)
    (fun p h => (cutoff_growth hl).trans (hp p h).2.2.le))
  have hx : (S.card:ℝ)/(5000*log N) ≤ 0.0008 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith only [hc'])
  linarith only [hx]

theorem reflected_survival {c : Cell} {N : ℕ} {P Q : List ℕ}
    (hl : 4600 ≤ log N) (hz : c.Z = 0.089 * log N)
    (hcut : 2 ≤ c.z) (hwidth : c.Z ≤ c.Y-c.h)
    (hP : (P ++ seven).Nodup) (hQ : (Q ++ seven).Nodup)
    (hbig : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp (0.19*log N))
    (hsmall : ∀ p, p ∈ Q ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ c.z)
    (a : Cell.Triple) (ha : a ∈ c.sample N) (hu : prod a < N) :
    prob (N*prod a) (P ++ seven) ≤
      (1.001 * V N c.z / v (Q ++ seven)) * v (P ++ seven) := by
  let U := deleted (P ++ seven) (N*prod a)
  let T := deleted (Q ++ seven) N
  have hsub : T ⊆ U := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hpr,h3,hz'⟩ := (hsmall p).mp (List.mem_toFinset.mp hp)
    have hle : c.z ≤ exp (0.19*log N) :=
      exp_le_exp.mpr (by linarith only [hl,hz])
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr
      ((hbig p).mpr ⟨hpr,h3,hz'.trans hle⟩),dvd_mul_of_dvd_left hd _⟩
  have hs := c.sample_unit hcut hwidth ha
  have hm : 0.9992 ≤ ∏ p ∈ U \ T, (1-g p) := by
    apply omitted_product hl hs.1 hu
    intro p hp
    obtain ⟨hu',ht⟩ := mem_sdiff.mp hp
    obtain ⟨hp',hd⟩ := mem_filter.mp hu'
    obtain ⟨hpr,h3,_⟩ := (hbig p).mp (List.mem_toFinset.mp hp')
    refine ⟨hpr,hd,?_⟩
    by_contra! hle
    have hz' : (p:ℝ) ≤ c.z := by rw [Cell.z,hz]; exact hle
    have hpn : ¬ p ∣ N := fun hd' => ht (mem_filter.mpr
      ⟨List.mem_toFinset.mpr ((hsmall p).mpr ⟨hpr,h3,hz'⟩),hd'⟩)
    have hpu := (hpr.dvd_mul.mp hd).resolve_left hpn
    have hpd : p ∣ Cell.P c.z := dvd_prod_of_mem id
      (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hz')),hpr,h3⟩)
    exact hpr.ne_one ((hs.2.of_dvd_left hpu).eq_one_of_dvd (hpd.trans (dvd_mul_left _ _)))
  have hv : prob N (Q ++ seven) = V N c.z := by
    have h := reference_value (N:=N) (q:=1) hQ hsmall
    simpa [primeReference,prob] using h
  have hq := prob_range (N:=N) hQ (fun p hp => ((hsmall p).mp hp).2.1)
  have hp := prob_range (N:=N*prod a) hP (fun p hp => ((hbig p).mp hp).2.1)
  have ht := deleted_eq hQ N
  rw [hv] at ht
  have ht' : 0 ≤ ∏ p ∈ T, (1-g p) :=
    prod_nonneg (fun p h => sub_nonneg.mpr (g_pos ((hsmall p).mp
      (List.mem_toFinset.mp (mem_filter.mp h).1)).2.1).2.le)
  have hmul : 1 ≤ 1.001 * ∏ p ∈ U \ T, (1-g p) := by linarith only [hm]
  have hv' := deleted_eq hP (N*prod a)
  change prob (N*prod a) (P ++ seven) * (∏ p ∈ U, (1-g p)) = _ at hv'
  rw [← prod_sdiff hsub] at hv'
  rw [div_mul_eq_mul_div,le_div_iff₀ hq.2.2,←ht,←hv']
  have hprod : 0 ≤ prob (N*prod a) (P ++ seven) * V N c.z * (∏ p ∈ T, (1-g p)) :=
    mul_nonneg (mul_nonneg (hp.2.2.le.trans hp.1) (hv ▸ (hq.2.2.le.trans hq.1))) ht'
  change prob (N*prod a) (P ++ seven) * (V N c.z * ∏ p ∈ T, (1-g p)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hmul hprod]

end SpectralChen.Resolvent

end
end

/- SpectralChen.Transfer.GlobalResolventFiniteSurvival -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell (prod)
open SpectralChen.Intervals.Rows (V)
open Finset Real

private theorem product_lower {S : Finset ℕ} {r : ℝ} (hr : 1 ≤ r)
    (h : ∀ p ∈ S, r+1 ≤ (p:ℝ)) :
    1 - (S.card:ℝ)/r ≤ ∏ p ∈ S, (1-g p) := by
  have hr0 : 0 < r := by linarith
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hn ih =>
    have hh := h p (mem_insert_self ..)
    have hl : 1/r ≥ g p := one_div_le_one_div_of_le hr0 (by linarith)
    have hu : g p ≤ 1 := hl.trans ((div_le_one hr0).mpr hr)
    have ht := ih fun q hq => h q (mem_insert_of_mem hq)
    have hn' : 0 ≤ (S.card:ℝ)/r := by positivity
    have hp : 0 ≤ g p := div_nonneg (by norm_num) (by linarith)
    rw [prod_insert hn,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,add_div]
    linarith only [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hu),mul_nonneg hp hn',hl]

theorem omitted_product {m : ℕ} {S : Finset ℕ} {Z : ℝ}
    (hz : 9.875 ≤ Z) (hm : 0 < m) (hb : (m:ℝ) ≤ exp (17*Z))
    (hp : ∀ p ∈ S, p.Prime ∧ p ∣ m ∧ exp Z < (p:ℝ)) :
    0.99905 ≤ ∏ p ∈ S, (1-g p) := by
  have hsub : S ⊆ m.primeFactors := fun p h =>
    (hp p h).1.mem_primeFactors (hp p h).2.1 hm.ne'
  have hd : (∏ p ∈ S, p) ∣ m :=
    (prod_dvd_prod_of_subset S m.primeFactors (fun t : ℕ => t) hsub).trans
      (Nat.prod_primeFactors_dvd m)
  have hcnt : exp (S.card * Z) ≤ exp (17 * Z) := by
    rw [exp_nat_mul,←Finset.prod_const]
    apply le_trans (prod_le_prod₀ (fun _ _ => (exp_pos Z).le) (fun p h => (hp p h).2.2.le))
    rw [←Nat.cast_prod]
    exact (Nat.cast_le.mpr (Nat.le_of_dvd hm hd)).trans hb
  have hcard := le_of_mul_le_mul_right (exp_le_exp.mp hcnt) (by linarith : 0 < Z)
  have hex : 18000 + 1 ≤ exp Z := by
    calc
      _ ≤ (2.718:ℝ)^9 * 1.05^17 := by norm_num
      _ ≤ (exp 1)^9 * (exp 0.05)^17 := mul_le_mul
        (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _)
        (pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp (0.05:ℝ)]) _)
        (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
        norm_num
        linarith
  exact le_trans (by linarith only [hcard])
    (product_lower (r:=18000) (by norm_num) (fun p h => hex.trans (hp p h).2.2.le))

theorem reflected_survival {c : Cell} {N : ℕ} {P Q : List ℕ}
    {ξ : ℝ} (hl : log N ≤ c.b) (hz : 9.875 ≤ c.Z)
    (hb : 2*(c.b-c.Y) ≤ 17*c.Z) (hlo : c.Z ≤ ξ) (hhi : ξ ≤ c.Y-c.h)
    (hcut : 2 ≤ c.z) (hwidth : c.Z ≤ c.Y-c.h)
    (hP : (P ++ seven).Nodup) (hQ : (Q ++ seven).Nodup)
    (hbig : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp ξ)
    (hsmall : ∀ p, p ∈ Q ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ c.z)
    (a : Cell.Triple) (ha : a ∈ c.sample N) (hu : prod a < N) :
    prob (N*prod a) (P ++ seven) ≤
      (1.001 * V N c.z / v (Q ++ seven)) * v (P ++ seven) := by
  let U := deleted (P ++ seven) (N*prod a)
  let T := deleted (Q ++ seven) N
  have hsub : T ⊆ U := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hpr,h3,hz'⟩ := (hsmall p).mp (List.mem_toFinset.mp hp)
    have hle : c.z ≤ exp ξ :=
      exp_le_exp.mpr hlo
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr
      ((hbig p).mpr ⟨hpr,h3,hz'.trans hle⟩),dvd_mul_of_dvd_left hd _⟩
  have hs := c.sample_unit hcut hwidth ha
  have hm : 0.99905 ≤ ∏ p ∈ U \ T, (1-g p) := by
    obtain ⟨hq,hm⟩ := mem_product.mp ha
    obtain ⟨hr,hs'⟩ := mem_product.mp hm
    have hq' : a.1 ≤ c.Q := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hq).1)
    have hN : 0 < N := by omega
    have hn : (N:ℝ) ≤ exp c.b := (log_le_iff_le_exp (by positivity)).mp hl
    have hh : (a.1:ℝ) ≤ exp (c.b-2*c.Y) := (Nat.cast_le.mpr hq').trans
      (Nat.floor_le (exp_pos _).le)
    have hx : ((N*a.1:ℕ):ℝ) ≤ exp (17*c.Z) := by
      rw [Nat.cast_mul]
      apply (mul_le_mul hn hh (by positivity) (exp_pos _).le).trans
      rw [←exp_add,exp_le_exp]
      linarith
    apply omitted_product hz (Nat.mul_pos hN (mem_filter.mp hq).2.1.pos) hx
    intro p hp
    obtain ⟨hu',ht⟩ := mem_sdiff.mp hp
    obtain ⟨hp',hd⟩ := mem_filter.mp hu'
    obtain ⟨hpr,h3,hle'⟩ := (hbig p).mp (List.mem_toFinset.mp hp')
    have hlong (r : ℕ) (hr : r ∈ c.long) : ¬p ∣ r := by
      intro hdiv
      have he := (Nat.prime_dvd_prime_iff_eq hpr (mem_filter.mp hr).2.1).mp hdiv
      exact ((hle'.trans (exp_le_exp.mpr hhi)).trans_lt (c.long_gt hr)).ne
        (congrArg Nat.cast he)
    have hdiv : p ∣ N*a.1 := by
      have h' := hd
      rw [Cell.prod,←mul_assoc,←mul_assoc] at h'
      exact (hpr.dvd_mul.mp ((hpr.dvd_mul.mp h').resolve_right (hlong _ hs'))).resolve_right
        (hlong _ hr)
    refine ⟨hpr,hdiv,?_⟩
    by_contra! hle
    have hz' : (p:ℝ) ≤ c.z := hle
    have hpn : ¬ p ∣ N := fun hd' => ht (mem_filter.mpr
      ⟨List.mem_toFinset.mpr ((hsmall p).mpr ⟨hpr,h3,hz'⟩),hd'⟩)
    have hpu := (hpr.dvd_mul.mp hd).resolve_left hpn
    have hpd : p ∣ Cell.P c.z := dvd_prod_of_mem id
      (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hz')),hpr,h3⟩)
    exact hpr.ne_one ((hs.2.of_dvd_left hpu).eq_one_of_dvd (hpd.trans (dvd_mul_left _ _)))
  have hv : prob N (Q ++ seven) = V N c.z := by
    have h := reference_value (N:=N) (q:=1) hQ hsmall
    simpa [primeReference,prob] using h
  have hq := prob_range (N:=N) hQ (fun p hp => ((hsmall p).mp hp).2.1)
  have hp := prob_range (N:=N*prod a) hP (fun p hp => ((hbig p).mp hp).2.1)
  have ht := deleted_eq hQ N
  rw [hv] at ht
  have ht' : 0 ≤ ∏ p ∈ T, (1-g p) :=
    prod_nonneg (fun p h => sub_nonneg.mpr (g_pos ((hsmall p).mp
      (List.mem_toFinset.mp (mem_filter.mp h).1)).2.1).2.le)
  have hmul : 1 ≤ 1.001 * ∏ p ∈ U \ T, (1-g p) := by linarith only [hm]
  have hv' := deleted_eq hP (N*prod a)
  change prob (N*prod a) (P ++ seven) * (∏ p ∈ U, (1-g p)) = _ at hv'
  rw [← prod_sdiff hsub] at hv'
  rw [div_mul_eq_mul_div,le_div_iff₀ hq.2.2,←ht,←hv']
  have hprod : 0 ≤ prob (N*prod a) (P ++ seven) * V N c.z * (∏ p ∈ T, (1-g p)) :=
    mul_nonneg (mul_nonneg (hp.2.2.le.trans hp.1) (hv ▸ (hq.2.2.le.trans hq.1))) ht'
  change prob (N*prod a) (P ++ seven) * (V N c.z * ∏ p ∈ T, (1-g p)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hmul hprod]

end SpectralChen.Resolvent.Finite

end
end
