import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Cones

section
/-!
The least significant ternary digit specifies the location of the
auxiliary coordinate. The others correspond in increasing order to
indices 0 through n−1. For the upper endpoint of the auxiliary interval,
its coefficient is merged with that of the least coordinate.
-/
open Finset
namespace EXBrick.SW613.Cones.Mark
open EXBrick.SW613.Packed

def tag (w i : ℕ) := w / 3^i % 3

def flag (w k i : ℕ) : ℤ := if tag w i = k then 1 else 0

def letter (w k : ℕ) (e : Bool) (i : ℕ) : ℤ :=
  flag w k (i+1) + if i = 0 ∧ e = true then flag w k 0 else 0

def encode : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + B * encode n (fun i => f (i+1))

def coeffs (c : ℤ) (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => c-1
  | i+1 => f i

abbrev Line := ℤ × (ℕ → ℤ)

def render (n : ℕ) (p : Line) : Row :=
  let g := coeffs p.1 p.2
  if (List.range (n+1)).all (fun i => decide ((g i).natAbs < B)) then
    ⟨encode (n+1) (fun i => (g i).toNat),encode (n+1) (fun i => (-g i).toNat)⟩
  else unitRow.flip

noncomputable section
variable {n j : ℕ} {f : ℕ → ℕ} {X : Fin n → ℝ}

def gain (X : Fin n → ℝ) (g : ℕ → ℤ) : ℝ := ∑ i, (g i.val:ℝ) * X i

theorem gain_add (X : Fin n → ℝ) (f g : ℕ → ℤ) :
    gain X (fun i => f i + g i) = gain X f + gain X g := by
  simp only [gain,Int.cast_add,add_mul,sum_add_distrib]

theorem gain_sub (X : Fin n → ℝ) (f g : ℕ → ℤ) :
    gain X (fun i => f i - g i) = gain X f - gain X g := by
  simp only [gain,Int.cast_sub,sub_mul,sum_sub_distrib]

theorem gain_neg (X : Fin n → ℝ) (f : ℕ → ℤ) :
    gain X (fun i => -f i) = -gain X f := by
  simp only [gain,Int.cast_neg,neg_mul,sum_neg_distrib]

theorem gain_mul (X : Fin n → ℝ) (c : ℤ) (f : ℕ → ℤ) :
    gain X (fun i => c * f i) = (c:ℝ) * gain X f := by
  simp only [gain,Int.cast_mul,mul_assoc,← mul_sum]

theorem digit_encode (h : ∀ i < n, f i < B) (hj : j < n) :
    d B (encode n f) j = f j := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    have h₀ := h 0 (Nat.succ_pos _)
    rw [encode]
    cases j with
    | zero =>
      rw [d,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h₀]
    | succ j =>
      rw [d_succ,Nat.add_mul_div_left _ _ (by decide : 0 < B),Nat.div_eq_of_lt h₀,zero_add]
      exact ih (fun i hi => h (i+1) (by omega)) (by omega)

private theorem signed_coeff {g : ℕ → ℤ}
    (h : ∀ i < n, (g i).natAbs < B) (hj : j < n) :
    (Row.mk (encode n (fun i => (g i).toNat))
      (encode n (fun i => (-g i).toNat))).coeff j = (g j : ℝ) := by
  have hp : ∀ i < n, (g i).toNat < B := fun i hi => by have := h i hi; omega
  have hm : ∀ i < n, (-g i).toNat < B := fun i hi => by have := h i hi; omega
  simp only [Row.coeff,digit_encode hp hj,digit_encode hm hj]
  have hh : ((g j).toNat : ℤ) - ((-g j).toNat : ℤ) = g j := by omega
  exact_mod_cast hh

theorem render_sound {p : Line} (h : 0 ≤ (render n p).eval X) :
    1 ≤ (p.1:ℝ) + gain X p.2 := by
  let g := coeffs p.1 p.2
  unfold render at h
  dsimp only at h
  split at h
  · rename_i hsize
    have hs : ∀ i < n+1, (g i).natAbs < B := by
      simpa only [List.all_eq_true,List.mem_range,decide_eq_true_eq,g] using hsize
    rw [Row.eval,signed_coeff hs (Nat.succ_pos n)] at h
    have eq (i : Fin n) :
        (Row.mk (encode (n+1) (fun j => (g j).toNat))
          (encode (n+1) (fun j => (-g j).toNat))).coeff (i.val+1) = (p.2 i.val:ℝ) :=
      signed_coeff hs (Nat.succ_lt_succ i.isLt)
    change 0 ≤ (g 0:ℝ) + ∑ i : Fin n,
      (Row.mk (encode (n+1) (fun j => (g j).toNat))
        (encode (n+1) (fun j => (-g j).toNat))).coeff (i.val+1) * X i at h
    simp only [eq] at h
    change 0 ≤ ((p.1-1:ℤ):ℝ) + gain X p.2 at h
    rw [Int.cast_sub,Int.cast_one] at h
    linarith only [h]
  · rw [flip_eval,unit_eval] at h
    linarith only [h]

end
end EXBrick.SW613.Cones.Mark
end

section
/-! The finite list of required affine half-spaces for each placement. -/
open Finset
namespace EXBrick.SW613.Cones
namespace Mark

def sameLeft (n w v : ℕ) : Bool :=
  (List.range (n+1)).all (fun i => decide (tag w i = 0 ↔ tag v i = 0))

def valid (n kind word alt : ℕ) :=
  decide (kind ≤ 7) && (decide (kind < 5) || sameLeft n word alt)

def lines (lo hi kind word alt : ℕ) : List Line :=
  let l := (lo:ℤ)
  let h := (hi:ℤ)
  let q := letter word 0 true
  let w := letter word 1 true
  let d := letter word 2 true
  let q₀ := letter word 0 false
  let w₀ := letter word 1 false
  let d₂ := letter alt 2 true
  let j := if kind < 5 then kind else kind-3
  [(l,fun i => -q i),(386800-h,fun i => -w i)] ++
  (if kind = 0 then [(607720,fun i => -(3*d i))] else
    [(613000-h,fun i => -w i-d i)] ++
    (if kind = 1 then [(499520-h,fun i => q₀ i-2*d i)] else
      (if kind < 5 then
        [(613000-h+499520-118000,fun i => -w i-3*d i)]
       else
        [(2*(613000-h)-226200,fun i => d₂ i-2*w i-2*d i),
         (499520-h,fun i => q₀ i-2*d₂ i)]) ++
      (if j = 2 then [(3*499520-613000,fun i => q₀ i+w₀ i-5*d i)]
       else if j = 3 then [(499520-613000+l,fun i => w₀ i-d i)]
       else [(2*499520-h,fun i => q₀ i-4*d i),
             (2*499520-613000+l,fun i => w₀ i-3*d i)])))

end Mark

def markRows (n lo hi kind word alt : ℕ) : List Row :=
  if Mark.valid n kind word alt then (Mark.lines lo hi kind word alt).map (Mark.render n)
  else [unitRow.flip]

noncomputable section
namespace Mark
variable {n lo hi kind word alt : ℕ} {X : Fin n → ℝ}

def reads (X : Fin n → ℝ) (s : List Line) : Prop :=
  ∀ p ∈ s, 1 ≤ (p.1:ℝ) + gain X p.2

private theorem reads_cons (X : Fin n → ℝ) (p : Line) (s : List Line) :
    reads X (p::s) ↔ 1 ≤ (p.1:ℝ) + gain X p.2 ∧ reads X s := by
  simp [reads]

private theorem reads_nil (X : Fin n → ℝ) : reads X [] := by simp [reads]

private theorem reads_append (X : Fin n → ℝ) (s r : List Line) :
    reads X (s++r) ↔ reads X s ∧ reads X r := by
  simp only [reads,List.mem_append]
  exact ⟨fun h => ⟨fun p hp => h _ (.inl hp),fun p hp => h _ (.inr hp)⟩,
    fun h p hp => hp.elim (h.1 p) (h.2 p)⟩

private theorem reads_if (X : Fin n → ℝ) (c : Prop) [Decidable c] (s r : List Line) :
    reads X (if c then s else r) ↔ if c then reads X s else reads X r := by
  split <;> simp

def Tests (lo hi kind : ℕ) (Q W D Q₀ W₀ D₂ : ℝ) : Prop :=
  let l := (lo:ℝ)
  let h := (hi:ℝ)
  let j := if kind < 5 then kind else kind-3
  (1 ≤ l + -Q ∧ 1 ≤ 386800-h + -W) ∧
  (if kind = 0 then 1 ≤ 607720 + -(3*D) else
    1 ≤ 613000-h + (-W-D) ∧
    (if kind = 1 then 1 ≤ 499520-h + (Q₀-2*D) else
      (if kind < 5 then 1 ≤ 613000-h+499520-118000 + (-W-3*D)
       else 1 ≤ 2*(613000-h)-226200 + (D₂-2*W-2*D) ∧
            1 ≤ 499520-h + (Q₀-2*D₂)) ∧
      (if j = 2 then 1 ≤ 3*499520-613000 + (Q₀+W₀-5*D)
       else if j = 3 then 1 ≤ 499520-613000+l + (W₀-D)
       else 1 ≤ 2*499520-h + (Q₀-4*D) ∧
            1 ≤ 2*499520-613000+l + (W₀-3*D))))

set_option maxHeartbeats 1500000 in
theorem read_tests (h : reads X (lines lo hi kind word alt)) :
    Tests lo hi kind
      (gain X (letter word 0 true)) (gain X (letter word 1 true))
      (gain X (letter word 2 true)) (gain X (letter word 0 false))
      (gain X (letter word 1 false)) (gain X (letter alt 2 true)) := by
  unfold Tests
  simp only [lines,reads_append,reads_cons,reads_nil,reads_if,and_true,gain_add,
    gain_sub,gain_neg,gain_mul,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
    Int.cast_natCast] at h
  exact h

theorem read_mark (hr : ∀ r ∈ markRows n lo hi kind word alt, 0 ≤ r.eval X) :
    (kind < 5 ∨ sameLeft n word alt = true) ∧
    reads X (lines lo hi kind word alt) := by
  unfold markRows at hr
  split at hr
  · rename_i h
    simp only [valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    refine ⟨h.2,?_⟩
    exact fun p hp => render_sound (hr _ (List.mem_map.mpr ⟨p,hp,rfl⟩))
  · have hh := hr unitRow.flip (by simp)
    rw [flip_eval,unit_eval] at hh
    linarith only [hh]

end Mark
end
end EXBrick.SW613.Cones
end

section
/-! Real labels in each of the three positions, before rounding. -/
open Finset
noncomputable section
namespace EXBrick.SW613.Cones.Mark

variable {n w v i k : ℕ} {u X : Fin n → ℝ} {y t : ℝ}

def bag (w k : ℕ) (u : Fin n → ℝ) (s : Finset (Fin n)) : Multiset ℝ :=
  (s.filter (fun i => tag w (i.val+1) = k)).val.map u

def heap (w k : ℕ) (u : Fin n → ℝ) (y : ℝ) : Multiset ℝ :=
  if tag w 0 = k then y ::ₘ bag w k u univ else bag w k u univ

theorem tag_cases (w i : ℕ) : tag w i = 0 ∨ tag w i = 1 ∨ tag w i = 2 := by
  have : tag w i < 3 := Nat.mod_lt _ (by decide)
  omega

private theorem bag_grow (w k : ℕ) (u : Fin n → ℝ) {s : Finset (Fin n)}
    {i : Fin n} (hi : i ∉ s) :
    bag w k u (insert i s) =
      if tag w (i.val+1) = k then u i ::ₘ bag w k u s else bag w k u s := by
  unfold bag
  rw [filter_insert]
  split
  · rw [insert_val_of_notMem (fun h => hi (mem_filter.mp h).1)]
    rw [Multiset.map_cons]
  · rfl

private theorem bag_join (w : ℕ) (u : Fin n → ℝ) (s : Finset (Fin n)) :
    s.val.map u = bag w 0 u s + bag w 1 u s + bag w 2 u s := by
  induction s using Finset.induction_on with
  | empty => simp [bag]
  | @insert i s hi ih =>
    rw [insert_val_of_notMem hi,Multiset.map_cons,ih,
      bag_grow w 0 u hi,bag_grow w 1 u hi,bag_grow w 2 u hi]
    rcases tag_cases w (i.val+1) with he | he | he <;>
      simp [he,Multiset.cons_add,Multiset.add_cons]

theorem heap_join (w : ℕ) (u : Fin n → ℝ) (y : ℝ) :
    y ::ₘ univ.val.map u = heap w 0 u y + heap w 1 u y + heap w 2 u y := by
  rw [bag_join w u univ]
  rcases tag_cases w 0 with he | he | he <;>
    simp [heap,he,Multiset.cons_add,Multiset.add_cons]

theorem same_iff (hs : sameLeft n w v = true) (hi : i ≤ n) : tag w i = 0 ↔ tag v i = 0 := by
  simp only [sameLeft,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hs
  exact hs i (by omega)

theorem heap_same (hs : sameLeft n w v = true) (u : Fin n → ℝ) (y : ℝ) :
    heap w 0 u y = heap v 0 u y := by
  have he : (univ.filter (fun i : Fin n => tag w (i.val+1) = 0)) =
      univ.filter (fun i : Fin n => tag v (i.val+1) = 0) := by
    ext i
    simp only [mem_filter,same_iff hs i.isLt]
  unfold heap bag
  simp only [he,same_iff hs (Nat.zero_le n)]

def offset (w k : ℕ) (t y : ℝ) : ℝ := if tag w 0 = k then 1000000*(t-y) else 0

theorem offset_nonneg (w k : ℕ) (ht : y ≤ t) : 0 ≤ offset w k t y := by
  unfold offset
  split <;> linarith

theorem offset_alt (hs : sameLeft n w v = true) (ht : y ≤ t) :
    offset v 2 t y ≤ offset w 1 t y + offset w 2 t y := by
  have hh := same_iff hs (Nat.zero_le n)
  rcases tag_cases w 0 with he | he | he
  · have he' := hh.mp he
    simp [offset,he,he']
  · unfold offset
    simp only [he]
    split_ifs <;> first | omega | linarith
  · unfold offset
    simp only [he]
    split_ifs <;> first | omega | linarith

private theorem scalar_sum (w k : ℕ) (u : Fin n → ℝ) :
    (bag w k u univ).sum = ∑ i, (flag w k (i.val+1):ℝ)*u i := by
  change (∑ i ∈ univ with tag w (i.val+1) = k, u i) = _
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  unfold flag
  split <;> simp

theorem gain_short (w k : ℕ) (u : Fin n → ℝ) (hy : 0 ≤ y) :
    gain u (letter w k false) ≤ (heap w k u y).sum := by
  simp only [gain,letter,Bool.false_eq_true,and_false,ite_false,add_zero,← scalar_sum]
  unfold heap
  split
  · rw [Multiset.sum_cons]
    linarith
  · exact le_rfl

theorem gain_full (w k : ℕ) (hn : 0 < n) (ht : ∀ i : Fin n, i.val = 0 → u i = t) (y : ℝ) :
    1000000 * gain u (letter w k true) =
      1000000 * (heap w k u y).sum + offset w k t y := by
  let j : Fin n := ⟨0,hn⟩
  have he : (∑ i : Fin n, ((if i.val = 0 then flag w k 0 else 0 : ℤ):ℝ)*u i) =
      (flag w k 0:ℝ)*t := by
    rw [sum_eq_single j]
    · rw [ht j rfl,ite_eq_left (show j.val = 0 by rfl)]
    · intro i _ hij
      rw [ite_eq_right (show ¬i.val = 0 from fun e => hij (Fin.ext e))]
      simp
    · simp
  simp only [gain,letter,and_true,Int.cast_add,add_mul,sum_add_distrib,he,← scalar_sum]
  unfold heap offset flag
  split <;> simp only [Multiset.sum_cons,Int.cast_one,Int.cast_zero] <;> ring

theorem rounded (w k : ℕ) (e : Bool) (hn : n ≤ 5)
    (hx : ∀ i, X i ≤ 1000000*u i ∧ 1000000*u i ≤ X i+0.0001) :
    gain X (letter w k e) ≤ 1000000*gain u (letter w k e) ∧
      1000000*gain u (letter w k e) ≤ gain X (letter w k e) + 0.001 := by
  have bounds (i : ℕ) : 0 ≤ (letter w k e i:ℝ) ∧ (letter w k e i:ℝ) ≤ 2 := by
    have h : 0 ≤ letter w k e i ∧ letter w k e i ≤ 2 := by
      unfold letter flag
      split_ifs <;> omega
    exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
  unfold gain
  rw [mul_sum]
  constructor
  · refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hx i).1 (bounds i.val).1
  calc
    _ ≤ ∑ i, ((letter w k e i.val:ℝ) * X i + 0.0002) := by
      refine sum_le_sum fun i _ => ?_
      have hh := mul_le_mul_of_nonneg_left (hx i).2 (bounds i.val).1
      linarith only [hh,(bounds i.val).2]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      linarith only [show (n:ℝ) ≤ 5 by exact_mod_cast hn]

theorem interval (w k : ℕ) (hn : 0 < n) (hn' : n ≤ 5)
    (ht : ∀ i : Fin n, i.val = 0 → u i = t) (hy : 0 ≤ y)
    (hx : ∀ i, X i ≤ 1000000*u i ∧ 1000000*u i ≤ X i+0.0001) :
    gain X (letter w k false) ≤ 1000000*(heap w k u y).sum ∧
      gain X (letter w k true) ≤ 1000000*(heap w k u y).sum + offset w k t y ∧
      1000000*(heap w k u y).sum + offset w k t y ≤ gain X (letter w k true)+0.001 := by
  rw [← gain_full w k hn ht]
  exact ⟨(rounded w k false hn' hx).1.trans
    (mul_le_mul_of_nonneg_left (gain_short w k u hy) (by norm_num)),rounded w k true hn' hx⟩

end EXBrick.SW613.Cones.Mark
end
end

section
/-!
The unit margin in every row absorbs the rounding of at most five labels.
When the alternative placement is used, the left coordinates agree. The
decrease in its last position is paid by the decrease on the two original
right positions as the extra coordinate moves from t toward zero.
-/
open Finset
noncomputable section
namespace EXBrick.SW613.Cones
open Mark

private theorem paid_alt {n w v : ℕ} {u : Fin n → ℝ} {ν y : ℝ}
    (hs : sameLeft n w v = true)
    (hQ : 0 ≤ ν-0.00002-(heap w 0 u y).sum)
    (hV : 0 ≤ 0.61302-ν-(heap w 1 u y).sum-(heap w 2 u y).sum)
    (hR : 0.2262 ≤ 2*(0.61302-ν-(heap w 1 u y).sum-(heap w 2 u y).sum) +
      (heap v 2 u y).sum)
    (hD : (heap v 2 u y).sum + (ν-(heap w 0 u y).sum)/2 ≤ 0.24977) :
    Star.Paid ν (y ::ₘ univ.val.map u) (heap w 0 u y).sum := by
  have he := heap_same hs u y
  have hc := congrArg Multiset.sum ((heap_join w u y).symm.trans (heap_join v u y))
  simp only [Multiset.sum_add,← he] at hc
  refine ⟨heap v 0 u y,heap v 1 u y,heap v 2 u y,heap_join v u y,
    congrArg Multiset.sum he.symm,?_⟩
  rw [← he]
  exact ⟨by linarith only [hQ],by linarith only [hV,hc],by linarith only [hR,hc],hD⟩

set_option maxHeartbeats 3000000 in
theorem markRows_fits {n lo hi kind word alt : ℕ} {ν t : ℝ} {u X : Fin n → ℝ}
    (hn : n = 3 ∨ n = 5) (_hν : 0.0699 ≤ ν) (_hν' : ν ≤ 0.33334)
    (hlo : (lo:ℝ) ≤ (ν-0.00002)*1000000) (hhi : (ν-0.00002)*1000000 ≤ (hi:ℝ))
    (ht : ∀ i : Fin n, i.val = 0 → u i = t)
    (hx : ∀ i, X i ≤ 1000000*u i ∧ 1000000*u i ≤ X i+0.0001)
    (hr : ∀ r ∈ markRows n lo hi kind word alt, 0 ≤ r.eval X) :
    Star.Fits ν (univ.val.map u) t := by
  obtain ⟨hs,hl⟩ := read_mark hr
  have h := read_tests hl
  dsimp only [Tests] at h
  obtain ⟨⟨rq,rw₁⟩,h⟩ := h
  intro y hy hyt
  refine ⟨heap word 0 u y,heap word 1 u y,heap word 2 u y,heap_join word u y,?_⟩
  have hb : ∀ w k : ℕ,
      gain X (letter w k false) ≤ 1000000*(heap w k u y).sum ∧
      gain X (letter w k true) ≤ 1000000*(heap w k u y).sum + offset w k t y ∧
      1000000*(heap w k u y).sum + offset w k t y ≤ gain X (letter w k true)+0.001 :=
    fun w k => interval w k (by omega) (by omega) ht hy hx
  have hq := hb word 0
  have hw := hb word 1
  have hd := hb word 2
  have ho : ∀ w k : ℕ, 0 ≤ offset w k t y := fun _ _ => offset_nonneg _ _ hyt
  let a := ν-0.00002-(heap word 0 u y).sum
  let b := 0.61302-ν-(heap word 1 u y).sum-(heap word 2 u y).sum
  let c := (heap word 2 u y).sum
  have hQ : 0 ≤ a := by
    unfold a
    linarith only [rq,hlo,hq.2.2,ho word 0]
  have hW : 0.2262 ≤ c + b := by
    unfold c b
    linarith only [rw₁,hhi,hw.2.2,ho word 1]
  by_cases hk : kind = 0
  · rw [ite_eq_left hk] at h
    have hc : 3*c ≤ 2*0.24976-0.118+0.2262 := by
      unfold c
      linarith only [h,hd.2.2,ho word 2]
    exact Or.inl ⟨hQ,(by linarith only [hc,hW] : 0 ≤ b),hW,Or.inl (Or.inl hc)⟩
  rw [ite_eq_right hk] at h
  obtain ⟨rv,h⟩ := h
  have hV : 0 ≤ b := by
    unfold b
    linarith only [rv,hhi,hw.2.2,hd.2.2,ho word 1,ho word 2]
  by_cases hk' : kind = 1
  · rw [ite_eq_left hk'] at h
    have hc : a ≤ 2*(0.24976-c) := by
      unfold a c
      linarith only [h,hhi,hq.1,hd.2.2,ho word 2]
    exact Or.inl ⟨hQ,hV,hW,Or.inl (Or.inr hc)⟩
  rw [ite_eq_right hk'] at h
  obtain ⟨hp,hr'⟩ := h
  have hR : a+b ≤ 6*(0.24976-c) ∨ b ≤ 2*(0.24976-c) ∨
      (a ≤ 4*(0.24976-c) ∧ b ≤ 4*(0.24976-c)) := by
    generalize (if kind < 5 then kind else kind-3) = j at hr'
    split at hr'
    · left
      unfold a b c
      linarith only [hr',hq.1,hw.1,hd.2.2,ho word 2]
    split at hr'
    · right; left
      unfold b c
      linarith only [hr',hlo,hw.1,hd.2.2,ho word 2]
    right; right
    unfold a b c
    exact ⟨by linarith only [hr'.1,hhi,hq.1,hd.2.2,ho word 2],
      by linarith only [hr'.2,hlo,hw.1,hd.2.2,ho word 2]⟩
  by_cases hk₅ : kind < 5
  · rw [ite_eq_left hk₅] at hp
    have hh : 0.118-b ≤ 2*(0.24976-c) := by
      unfold b c
      linarith only [hp,hhi,hw.2.2,hd.2.2,ho word 1,ho word 2]
    exact Or.inl ⟨hQ,hV,hW,Or.inr ⟨hh,hR⟩⟩
  rw [ite_eq_right hk₅] at hp
  have hsame := hs.resolve_left hk₅
  have hda := hb alt 2
  have hc : c ≤ 0.24976 := by
    rcases hR with hR|hR|⟨hR,_⟩ <;> linarith only [hR,hQ,hV]
  have hrim : 0.2262 ≤ 2*b + (heap alt 2 u y).sum := by
    unfold b
    linarith only [hp.1,hhi,hda.2.1,hw.2.2,hd.2.2,offset_alt hsame hyt,ho word 1,ho word 2]
  have hdual : (heap alt 2 u y).sum + (ν-(heap word 0 u y).sum)/2 ≤ 0.24977 := by
    linarith only [hp.2,hhi,hq.1,hda.2.2,ho alt 2]
  have hsmall : b-b ≤ 2*(0.24976-c) := by linarith only [hc]
  exact Or.inr ⟨⟨hQ,hV,hW,hc,⟨hsmall,hR⟩⟩,paid_alt hsame hQ hV hrim hdual⟩

end EXBrick.SW613.Cones
end
end
