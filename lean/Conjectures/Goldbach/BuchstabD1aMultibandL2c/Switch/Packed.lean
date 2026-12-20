import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Unsigned integer vectors, least significant digit first. The proof of the
linear identity peels off one digit at a time. For a dot product we regard
the second vector as a reversed digit string and read the central digit.
-/
open Finset
namespace EXBrick.SW613.Packed

def d (B x j : ℕ) : ℕ := x / B^j % B

def lin (B : ℕ) (A : List (ℕ × ℕ)) (j : ℕ) : ℕ :=
  (A.map (fun p => d B p.1 j * p.2)).sum

def tot (A : List (ℕ × ℕ)) : ℕ := (A.map (fun p => p.1 * p.2)).sum

def dot (B n x y : ℕ) : ℕ :=
  ∑ j ∈ range n, d B x j * d B y (n-1-j)

variable {B x y n u v j : ℕ} {A C : List (ℕ × ℕ)}

theorem lin_le (hx : ∀ p ∈ A, d B p.1 j ≤ u) :
    lin B A j ≤ u * (A.map Prod.snd).sum := by
  induction A with
  | nil => simp [lin]
  | cons p A ih =>
    have hp : d B p.1 j ≤ u := hx p (by simp)
    have ha := ih (fun q hq => hx q (by simp [hq]))
    unfold lin at ha ⊢
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hp) ha

theorem lin_lt (hx : ∀ p ∈ A, ∀ j < n, d B p.1 j ≤ u)
    (hs : u * (A.map Prod.snd).sum < B) (hj : j < n) :
    lin B A j < B :=
  lt_of_le_of_lt (lin_le fun p hp => hx p hp j hj) hs

def tail (B : ℕ) (A : List (ℕ × ℕ)) :=
  A.map (fun p => (p.1 / B,p.2))

theorem d_succ (B x j : ℕ) : d B x (j+1) = d B (x/B) j := by
  unfold d
  rw [Nat.div_div_eq_div_mul,pow_succ']

theorem lin_tail (B : ℕ) (A : List (ℕ × ℕ)) (j : ℕ) :
    lin B (tail B A) j = lin B A (j+1) := by
  simp only [lin,tail,List.map_map,Function.comp_def,d_succ]

theorem tot_split (B : ℕ) (A : List (ℕ × ℕ)) :
    tot A = lin B A 0 + B * tot (tail B A) := by
  induction A with
  | nil => simp [tot,lin,tail]
  | cons p A ih =>
    have h := congrArg (fun z => z*p.2) (Nat.mod_add_div p.1 B)
    change p.1*p.2 + tot A = d B p.1 0 * p.2 + lin B A 0 +
      B * (p.1/B*p.2 + tot (tail B A))
    rw [ih,show d B p.1 0 = p.1 % B by simp [d]]
    rw [← h,add_mul,mul_add B,mul_assoc B]
    exact add_add_add_comm _ _ _ _

theorem digit_tot (hA : ∀ i < n, lin B A i < B) (hj : j < n) :
    d B (tot A) j = lin B A j := by
  induction j generalizing A n with
  | zero =>
    rw [d,pow_zero,Nat.div_one,tot_split B A,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hA 0 hj)]
  | succ j ih =>
    have h0 := hA 0 (by omega)
    have ht : tot A / B = tot (tail B A) := by
      rw [tot_split B A,Nat.add_mul_div_left _ _ (by omega : 0 < B),
        Nat.div_eq_of_lt h0,zero_add]
    rw [d_succ,ht,← lin_tail]
    exact ih (n := n-1) (fun i hi => by rw [lin_tail]; exact hA _ (by omega)) (by omega)

theorem lin_eq (hA : ∀ j < n, lin B A j < B)
    (hC : ∀ j < n, lin B C j < B)
    (h : tot A = tot C) (hj : j < n) : lin B A j = lin B C j := by
  rw [← digit_tot hA hj,← digit_tot hC hj,h]

theorem digit_of_tot_eq (hx : ∀ p ∈ A, ∀ j < n, d B p.1 j ≤ u)
    (hs : u * (A.map Prod.snd).sum < B) (h : tot A = x) (hj : j < n) :
    d B x j = lin B A j := by
  rw [← h]
  exact digit_tot (fun i hi => lin_lt hx hs hi) hj

theorem digit_expand (B x n : ℕ) :
    (∑ i ∈ range n, B^i * d B x i) + B^n * (x / B^n) = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_assoc,pow_succ,mul_assoc (B^n),
      ← Nat.div_div_eq_div_mul,← mul_add,d,Nat.mod_add_div]
    exact ih

theorem digit_shift (hb : 0 < B) (x i j : ℕ) :
    d B (x * B^i) j = if i ≤ j then d B x (j-i) else 0 := by
  unfold d
  split
  · rename_i h
    conv_lhs => rw [show j = j-i+i by omega,pow_add]
    rw [Nat.mul_div_mul_right _ _ (Nat.pow_pos hb)]
  · rename_i h
    have hi : i = j+(i-j-1+1) := by omega
    conv_lhs => rw [hi,pow_add,mul_comm (B^j),← mul_assoc]
    rw [Nat.mul_div_cancel _ (Nat.pow_pos hb),pow_succ,← mul_assoc,Nat.mul_mod_left]

def rows (B n x y : ℕ) : List (ℕ × ℕ) :=
  (List.range n).map (fun i => (y * B^i,d B x i))

private theorem list_range_sum (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  rw [← List.sum_toFinset f List.nodup_range]
  have hr : (List.range n).toFinset = range n := by ext; simp
  rw [hr]

theorem tot_rows (hx : x < B^n) (y : ℕ) : tot (rows B n x y) = x*y := by
  have h := digit_expand B x n
  rw [Nat.div_eq_of_lt hx,mul_zero,add_zero] at h
  unfold rows tot
  rw [List.map_map,list_range_sum]
  conv_rhs => rw [mul_comm x y,← h,mul_sum]
  exact sum_congr rfl fun i _ => mul_assoc _ _ _

theorem lin_rows (B n x y j : ℕ) :
    lin B (rows B n x y) j = ∑ i ∈ range n, d B (y * B^i) j * d B x i := by
  unfold lin rows
  rw [List.map_map,list_range_sum]
  rfl

theorem dot_eq (hx : x < B^n) (_hy : y < B^n)
    (hu : ∀ j < n, d B x j ≤ u) (hv : ∀ j < n, d B y j ≤ v)
    (hb : n*u*v < B) (hn : 0 < n) :
    d B (x*y) (n-1) = dot B n x y := by
  have hb' : 0 < B := by omega
  have hr : ∀ j < n, lin B (rows B n x y) j < B := by
    intro j hj
    rw [lin_rows]
    calc
      _ ≤ ∑ _i ∈ range n, u*v := by
        refine sum_le_sum fun i hi => ?_
        rw [mul_comm,digit_shift hb']
        apply Nat.mul_le_mul (hu _ (mem_range.mp hi))
        split
        · exact hv _ (by omega)
        · exact Nat.zero_le _
      _ = n*u*v := by rw [sum_const,card_range,nsmul_eq_mul,mul_assoc]; rfl
      _ < B := hb
  rw [← tot_rows hx y,digit_tot hr (by omega : n-1 < n),lin_rows,dot]
  refine sum_congr rfl fun i hi => ?_
  rw [digit_shift hb',ite_eq_left (show i ≤ n-1 by have := mem_range.mp hi; omega),mul_comm]

/-! A word mask proves a uniform digit bound with one bitwise AND. -/

def mask (k ℓ : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (2^ℓ-1) + 2^k * mask k ℓ n

def maskOK (k ℓ n x : ℕ) : Bool := decide ((x &&& mask k ℓ n) = x)

variable {k ℓ m z : ℕ}

private theorem lim_lt (hℓ : ℓ ≤ k) : 2^ℓ-1 < (2:ℕ)^k := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hℓ
  have ht : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
  omega

theorem d_and (k x y j : ℕ) :
    d (2^k) (x &&& y) j = (d (2^k) x j &&& d (2^k) y j) := by
  unfold d
  rw [← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]

theorem d_mask (hℓ : ℓ ≤ k) (hj : j < n) :
    d (2^k) (mask k ℓ n) j = 2^ℓ-1 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      rw [mask,d,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (lim_lt hℓ)]
    | succ j =>
      rw [mask,d_succ,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt (lim_lt hℓ),zero_add]
      exact ih (by omega)

theorem mask_size (hℓ : ℓ ≤ k) (n : ℕ) : mask k ℓ n < (2^k)^n := by
  induction n with
  | zero => simp [mask]
  | succ n ih =>
    rw [mask,pow_succ']
    calc
      _ < 2^k + 2^k * mask k ℓ n := Nat.add_lt_add_right (lim_lt hℓ) _
      _ = 2^k * (mask k ℓ n + 1) := by rw [mul_add,mul_one,add_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ ih

theorem mask_lt (hℓ : ℓ ≤ k) (h : maskOK k ℓ n x = true) : x < (2^k)^n := by
  rw [maskOK,decide_eq_true_eq] at h
  exact lt_of_le_of_lt (h.symm.le.trans Nat.and_le_right) (mask_size hℓ n)

theorem mask_le (hℓ : ℓ ≤ k) (h : maskOK k ℓ n x = true) (hj : j < n) :
    d (2^k) x j ≤ 2^ℓ-1 := by
  rw [maskOK,decide_eq_true_eq] at h
  have hx := congrArg (fun a => d (2^k) a j) h
  rw [d_and,d_mask hℓ hj] at hx
  exact hx.symm.le.trans Nat.and_le_right

theorem mask_sound (hℓ : ℓ ≤ k) (h : maskOK k ℓ n x = true) (hj : j < n) :
    d (2^k) x j < 2^ℓ := by
  have h1 := mask_le hℓ h hj
  have h2 : 0 < (2:ℕ)^ℓ := Nat.pow_pos (by decide)
  omega

def rowsOK (k ℓ n : ℕ) (A : List (ℕ × ℕ)) : Bool :=
  A.all (fun p => maskOK k ℓ n p.1) &&
    decide ((2^ℓ-1) * (A.map Prod.snd).sum < 2^k)

theorem rows_lt (hℓ : ℓ ≤ k) (h : rowsOK k ℓ n A = true) (hj : j < n) :
    lin (2^k) A j < 2^k := by
  simp only [rowsOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact lin_lt (fun p hp i hi => mask_le hℓ (h.1 p hp) hi) h.2 hj

def checkLin (k ℓ n : ℕ) (A C : List (ℕ × ℕ)) : Bool :=
  decide (ℓ ≤ k) && rowsOK k ℓ n A && rowsOK k ℓ n C && decide (tot A = tot C)

theorem checkLin_sound (h : checkLin k ℓ n A C = true) (hj : j < n) :
    lin (2^k) A j = lin (2^k) C j := by
  simp only [checkLin,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl,ha⟩,hc⟩,he⟩ := h
  exact lin_eq (fun _ hi => rows_lt hl ha hi) (fun _ hi => rows_lt hl hc hi) he hj

def checkDot (k ℓ m n x y z : ℕ) : Bool :=
  decide (ℓ ≤ k) && decide (m ≤ k) && decide (0 < n) &&
    decide (n*(2^ℓ-1)*(2^m-1) < 2^k) &&
    maskOK k ℓ n x && maskOK k m n y && decide (d (2^k) (x*y) (n-1) = z)

theorem checkDot_sound (h : checkDot k ℓ m n x y z = true) :
    dot (2^k) n x y = z := by
  simp only [checkDot,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hl,hm⟩,hn⟩,hb⟩,hx⟩,hy⟩,hz⟩ := h
  exact (dot_eq (mask_lt hl hx) (mask_lt hm hy)
    (fun _ hj => mask_le hl hx hj) (fun _ hj => mask_le hm hy hj) hb hn).symm.trans hz

end EXBrick.SW613.Packed
