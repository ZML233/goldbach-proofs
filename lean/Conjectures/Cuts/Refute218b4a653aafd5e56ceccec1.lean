import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
open Finset

namespace HowardBound

-- The counter would contradict the discount-independent bound of
-- Mukherjee and Kalyanakrishnan (arXiv:2505.00795).
-- We prove the weaker bound needed here from scratch, using only rational
-- arithmetic, binomial moments and repeated Chebyshev doubling.
-- A length N integer polynomial cannot have too many vanishing moments:
-- isolate its first nonzero coefficient with a bounded polynomial probe.

def vanish (N k : ℕ) (u : ℕ → ℚ) : Prop :=
  ∀ j < k, ∑ i ∈ range N, u i * (i.choose j : ℚ) = 0

def probe (a b : ℚ) : ℕ → ℚ → ℚ
  | 0, x => a + b*x
  | r+1, x => 2 * (probe a b r x)^2 - 1

theorem binStep (i j : ℕ) :
    (i : ℚ) * (i.choose j : ℚ) =
      (j : ℚ) * (i.choose j : ℚ) + ((j : ℚ)+1) * (i.choose (j+1) : ℚ) := by
  have e : i * i.choose j = j * i.choose j + (j+1) * i.choose (j+1) := by
    by_cases hj : j ≤ i
    · rw [mul_comm (j+1), Nat.choose_succ_right_eq, mul_comm i, mul_comm j,
          ← Nat.mul_add, Nat.add_sub_of_le hj]
    · rw [Nat.choose_eq_zero_of_lt (by omega : i < j),
        Nat.choose_eq_zero_of_lt (by omega : i < j+1)]
      simp
  exact_mod_cast e

theorem probeVanish (N : ℕ) (a b : ℚ) (r k : ℕ) (u : ℕ → ℚ)
    (h : vanish N (k + 2^r) u) :
    vanish N k (fun i => u i * probe a b r (i : ℚ)) := by
  induction r generalizing k u with
  | zero =>
    intro j hj
    have e := h j (by simp; omega)
    have e' := h (j+1) (by simp; omega)
    calc
      _ = ∑ i ∈ range N, ((a + b * j) * (u i * (i.choose j : ℚ)) +
          b * (j + 1 : ℚ) * (u i * (i.choose (j+1) : ℚ))) := by
        apply sum_congr rfl
        intro i _
        simp only [probe]
        linear_combination (b * u i) * binStep i j
      _ = 0 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, e, e']; ring
  | succ r ih =>
    rw [pow_succ, mul_two, ← add_assoc] at h
    have e := ih k _ (ih (k+2^r) u h)
    intro j hj
    calc
      _ = ∑ i ∈ range N, (2 * (u i * probe a b r i * probe a b r i * (i.choose j : ℚ))
          - u i * (i.choose j : ℚ)) := by
        apply sum_congr rfl
        intro i _
        simp only [probe]
        ring
      _ = 0 := by
        rw [sum_sub_distrib, ← mul_sum, e j hj, h j (hj.trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))]
        ring

theorem probeSmall {a b x : ℚ} (h : |a+b*x| ≤ 1) (r : ℕ) : |probe a b r x| ≤ 1 := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [probe, abs_le]
    have hi := abs_le.mp ih
    constructor
    · nlinarith [sq_nonneg (probe a b r x)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hi.2) (show 0 ≤ 1 + probe a b r x by linarith [hi.1])]

theorem probeLarge {a b x D : ℚ} (h : a+b*x = 1+D) (r : ℕ) :
    1+4^r*D ≤ probe a b r x := by
  induction r with
  | zero => simp [probe, h]
  | succ r ih =>
    rw [probe, pow_succ]
    nlinarith [sq_nonneg (probe a b r x - 1)]

theorem probeGrow (a b x : ℚ) (r k : ℕ) (u : ℚ) (hu : 1 ≤ u) (h : u ≤ probe a b r x) :
    u^(2^k) ≤ probe a b (r+k) x := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ, pow_mul, ← Nat.add_assoc, probe]
    have h1 : 1 ≤ u^(2^k) := one_le_pow₀ hu
    nlinarith

theorem intGap {c : ℤ} (h : (c : ℚ) ≠ 0) : 1 ≤ |(c : ℚ)| := by
  have hc : c ≠ 0 := by exact_mod_cast h
  have h' : 1 ≤ |c| := Int.one_le_abs hc
  exact_mod_cast h'

def moment (N : ℕ) (c : ℕ → ℤ) (j : ℕ) := ∑ i ∈ range N, c i * (i.choose j : ℤ)

theorem someMoment (N r : ℕ) (hN : 1 < N)
    (hsize : N^6 < (4^r)^4)
    (c : ℕ → ℤ) (hc : ∀ i < N, |(c i : ℚ)| ≤ N) (hne : ∃ i < N, c i ≠ 0) :
    ∃ j < 1 + 2^(r+2), moment N c j ≠ 0 := by
  classical
  by_contra! ht
  let l := Nat.find hne
  obtain ⟨hl,hcl⟩ := Nat.find_spec hne
  change l < N at hl
  change c l ≠ 0 at hcl
  let a : ℚ := 1 + ((l : ℚ)+1)/N
  let b : ℚ := -(1/(N : ℚ))
  have np : (1:ℚ) < N := by exact_mod_cast hN
  have pn : (0:ℚ) < N := by linarith
  have hv : vanish N (1+2^(r+2)) (fun i => (c i : ℚ)) := by
    intro j hj
    have hh := ht j hj
    unfold moment at hh
    have heq := congrArg (fun z : ℤ => (z : ℚ)) hh
    simpa using heq
  let y (i : ℕ) := (c i : ℚ) * probe a b (r+2) i
  have es : ∑ i ∈ range N, y i = 0 := by
    simpa [y] using probeVanish N a b (r+2) 1 _ hv 0 (by decide)
  have e := add_sum_erase (range N) y (mem_range.mpr hl)
  rw [es] at e
  have upper : |y l| ≤ (N:ℚ)*N := by
    rw [eq_neg_of_add_eq_zero_left e, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ (range N).erase l, (N:ℚ) := by
        apply sum_le_sum
        intro i hi
        obtain ⟨ne,hir⟩ := mem_erase.mp hi
        have hin := mem_range.mp hir
        by_cases hci : c i = 0
        · simp [y, hci]
        have li : l+1 ≤ i := Nat.succ_le_of_lt
          (lt_of_le_of_ne (Nat.find_min' hne ⟨hin,hci⟩) (Ne.symm ne))
        have si : (l:ℚ)+1 ≤ i := by exact_mod_cast li
        have si' : (i:ℚ) < N := by exact_mod_cast hin
        have hinb : |a + b * i| ≤ 1 := by
          dsimp [a,b]
          rw [abs_le]
          constructor <;> field_simp <;> linarith
        dsimp [y]
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (probeSmall hinb _)).trans (hc i hin)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        have := card_le_card (erase_subset l (range N))
        rw [card_range] at this
        gcongr
  have hp := probeLarge (a:=a) (b:=b) (x:=(l:ℚ)) (D:=1/(N:ℚ)) (by dsimp [a,b]; ring) r
  have size : (N:ℚ)^6 < (4^r)^4 := by exact_mod_cast hsize
  have big : (N:ℚ)*N < (1 + 4^r * (1/(N:ℚ)))^(2^2:ℕ) := by
    calc
      _ < (4^r / (N:ℚ))^4 := by
        rw [div_pow, lt_div_iff₀ (by positivity)]
        linarith
      _ ≤ _ := by
        rw [div_eq_mul_one_div]
        exact pow_le_pow_left₀ (by positivity) (by linarith) 4
  have hlower := big.trans_le (probeGrow a b l r 2 _ (by exact le_add_of_nonneg_right (by positivity)) hp)
  have gap := intGap (c:=c l) (by exact_mod_cast hcl)
  dsimp [y] at upper
  rw [abs_mul] at upper
  exact (not_lt_of_ge upper) (hlower.trans_le ((le_abs_self _).trans
    (le_mul_of_one_le_left (abs_nonneg _) gap)))

def value (N : ℕ) (c : ℕ → ℤ) (x : ℚ) := ∑ i ∈ range N, (c i : ℚ) * x^i

theorem expand (N : ℕ) (c : ℕ → ℤ) (z : ℚ) :
    value N c (1+z) = ∑ j ∈ range N, (moment N c j : ℚ) * z^j := by
  unfold value moment
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [add_comm, add_pow, mul_sum]
  have hs : range (i+1) ⊆ range N := range_mono (mem_range.mp hi)
  rw [← sum_subset hs (f:=fun j => (c i : ℚ) * i.choose j * z^j) (by
    intro j _ hj
    simp only [mem_range, not_lt] at hj
    simp [Nat.choose_eq_zero_of_lt (show i < j by omega)])]
  apply sum_congr rfl
  intro j _
  simp only [one_pow]
  ring

theorem momentBound (N j : ℕ) (c : ℕ → ℤ) (hc : ∀ i < N, |(c i : ℚ)| ≤ N) :
    |(moment N c j : ℚ)| ≤ (N:ℚ)^(j+2) := by
  unfold moment
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range N, (N:ℚ)*N^j := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℚ) ≤ i.choose j)]
      have hin := mem_range.mp hi
      have h1 := hc i hin
      have h2 : (i.choose j : ℚ) ≤ (N:ℚ)^j := by
        exact_mod_cast (Nat.choose_le_pow i j).trans (Nat.pow_le_pow_left hin.le j)
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range]; ring

-- At a small displacement from one the first nonzero moment controls the sign.

def size (N r : ℕ) : ℕ := N^(2^(r+2)+6)

theorem signAt (N r l : ℕ) (hN : 1 < N) (hl : l < 1 + 2^(r+2))
    (c : ℕ → ℤ) (hc : ∀ i < N, |(c i : ℚ)| ≤ N)
    (hnz : moment N c l ≠ 0) (hmin : ∀ j < l, moment N c j = 0)
    (z : ℚ) (hz : 0 < z) (hs : (size N r : ℚ)*z ≤ 1) :
    0 < value N c (1-z) ↔ 0 < (moment N c l : ℚ) * (-1)^l := by
  have np : (1:ℚ) < N := by exact_mod_cast hN
  have pn : (0:ℚ) < N := by linarith
  have small : (N:ℚ)^(l+6)*z ≤ 1 := by
    unfold size at hs
    push_cast at hs
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ np.le (by omega)) hz.le) hs
  have sml : (N:ℚ)*z ≤ 1 := by
    have le : (N:ℚ) ≤ (N:ℚ)^(l+6) := le_self_pow₀ np.le (by omega)
    exact le_trans (mul_le_mul_of_nonneg_right le hz.le) small
  have hm : l < N := by
    by_contra! h
    apply hnz
    exact sum_eq_zero fun i hi => by
      rw [Nat.choose_eq_zero_of_lt ((mem_range.mp hi).trans_le h)]
      simp
  let w (j : ℕ) := (moment N c j : ℚ) * (-z)^j
  have tail : |∑ j ∈ (range N).erase l, w j| < z^l := by
    apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _)
    calc
      _ ≤ ∑ _j ∈ (range N).erase l, ((N:ℚ)^(l+3)*z)*z^l := by
        apply sum_le_sum
        intro j hj
        obtain ⟨ne, _⟩ := mem_erase.mp hj
        rcases lt_or_gt_of_ne ne with hj | hj
        · simp only [w, hmin j hj, Int.cast_zero, zero_mul, abs_zero]
          positivity
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show l+1 ≤ j from hj)
        simp only [w, abs_mul, abs_pow, abs_neg, abs_of_pos hz]
        refine (mul_le_mul_of_nonneg_right (momentBound N _ c hc) (by positivity : 0 ≤ z^(l+1+k))).trans ?_
        calc
          _ = ((N:ℚ)^(l+3)*z)*z^l * ((N:ℚ)*z)^k := by ring
          _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) sml)
      _ < _ := by
        rw [sum_const, nsmul_eq_mul]
        have card : (((range N).erase l).card:ℚ) ≤ N := by
          exact_mod_cast (card_le_card (erase_subset l (range N))).trans_eq (card_range N)
        have strict : (N:ℚ)^(l+4)*z < 1 := by
          refine lt_of_lt_of_le ?_ small
          exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ np (by omega)) hz
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right card (by positivity)) ?_
        rw [← mul_assoc, ← mul_assoc, ← pow_succ']
        exact mul_lt_of_lt_one_left (by positivity) strict
  have lead : |w l| ≥ z^l := by
    simp only [w, abs_mul, abs_pow, abs_neg, abs_of_pos hz]
    exact le_mul_of_one_le_left (by positivity) (intGap (by exact_mod_cast hnz))
  have cmp : |∑ j ∈ (range N).erase l, w j| < |w l| := tail.trans_le lead
  rw [sub_eq_add_neg, expand, ← add_sum_erase _ w (mem_range.mpr hm)]
  have ef : w l = (moment N c l : ℚ) * (-1)^l * z^l := by
    dsimp [w]
    rw [mul_assoc, ← mul_pow, neg_one_mul]
  have sg : 0 < w l ↔ 0 < (moment N c l : ℚ) * (-1)^l := by
    rw [ef, mul_pos_iff_of_pos_right (by positivity : 0 < z^l)]
  rw [← sg]
  rcases le_total (w l) 0 with h | h
  · rw [abs_of_nonpos h, abs_lt] at cmp
    constructor <;> intro h' <;> linarith
  · rw [abs_of_nonneg h, abs_lt] at cmp
    constructor <;> intro h' <;> linarith

theorem stable (N r : ℕ) (hN : 1 < N) (hsize : N^6 < (4^r)^4)
    (c : ℕ → ℤ) (hc : ∀ i < N, |(c i : ℚ)| ≤ N)
    (d y : ℚ) (hd : d < 1) (hy : y < 1)
    (sd : (size N r : ℚ)*(1-d) ≤ 1) (sy : (size N r : ℚ)*(1-y) ≤ 1) :
    0 < value N c d ↔ 0 < value N c y := by
  classical
  by_cases h : ∃ i < N, c i ≠ 0
  · have ex := someMoment N r hN hsize c hc h
    let l := Nat.find ex
    have hl : l < 1+2^(r+2) ∧ moment N c l ≠ 0 := Nat.find_spec ex
    have hm (j : ℕ) (hj : j < l) : moment N c j = 0 := by
      by_contra hn
      exact hj.not_ge (Nat.find_min' ex ⟨hj.trans hl.1, hn⟩)
    have main := signAt N r l hN hl.1 c hc hl.2 hm
    simpa using (main (1-d) (by linarith) sd).trans (main (1-y) (by linarith) sy).symm
  · push Not at h
    have ez (x : ℚ) : value N c x = 0 := sum_eq_zero fun i hi => by simp [h i (mem_range.mp hi)]
    rw [ez,ez]

-- Represent all shifts that fit inside the degree budget by bounded coefficients.

def Short (N L B : ℕ) (p : ℚ → ℚ) : Prop :=
  ∀ s : ℕ, s+L ≤ N → ∃ c : ℕ → ℤ, (∀ i < N, |(c i : ℚ)| ≤ B) ∧
    ∀ x, x^s * p x = value N c x

variable {N L B L' B' : ℕ} {p q : ℚ → ℚ}

theorem Short.add (hp : Short N L B p) (hq : Short N L' B' q) :
    Short N (max L L') (B+B') (fun x => p x + q x) := by
  intro s hs
  obtain ⟨c,hc,ec⟩ := hp s (by omega)
  obtain ⟨d,hd,ed⟩ := hq s (by omega)
  refine ⟨fun i => c i+d i, ?_, ?_⟩
  · intro i hi
    push_cast
    exact (abs_add_le _ _).trans (add_le_add (hc i hi) (hd i hi))
  · intro x
    rw [mul_add, ec, ed]
    simp [value,add_mul,sum_add_distrib]

theorem Short.sub (hp : Short N L B p) (hq : Short N L' B' q) :
    Short N (max L L') (B+B') (fun x => p x - q x) := by
  intro s hs
  obtain ⟨c,hc,ec⟩ := hp s (by omega)
  obtain ⟨d,hd,ed⟩ := hq s (by omega)
  refine ⟨fun i => c i-d i, ?_, ?_⟩
  · intro i hi
    push_cast
    exact (abs_sub _ _).trans (add_le_add (hc i hi) (hd i hi))
  · intro x
    rw [mul_sub, ec, ed]
    simp [value,sub_mul,sum_sub_distrib]

theorem Short.shift (hp : Short N L B p) (k : ℕ) :
    Short N (k+L) B (fun x => x^k * p x) := by
  intro s hs
  obtain ⟨c,hc,e⟩ := hp (s+k) (by omega)
  refine ⟨c,hc,fun x => ?_⟩
  rw [← mul_assoc, ← pow_add, e]

theorem Short.den (hp : Short N L B p) (k : ℕ) :
    Short N (max L (k+L)) (B+B) (fun x => p x * (1-x^k)) := by
  have eq : (fun x => p x * (1-x^k)) = fun x => p x - x^k * p x := by
    funext x
    ring
  rw [eq]
  exact hp.sub (hp.shift k)

theorem block (N l : ℕ) (u : ℕ → Fin 89) :
    Short N l 88 (fun x => ∑ i ∈ range l, x^i * ((u i).val:ℚ)) := by
  intro s hs
  let c : ℕ → ℤ := fun k => if s ≤ k ∧ k < s+l then ↑(u (k-s)).val else 0
  refine ⟨c, ?_, ?_⟩
  · intro k _
    dsimp [c]
    split
    · push_cast
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (Nat.le_of_lt_succ (u (k-s)).isLt)
    · simp
  · intro x
    unfold value
    rw [← sum_subset (range_mono hs) (f:=fun i => (c i : ℚ)*x^i) (by
      intro i _ hi
      simp only [mem_range, not_lt] at hi
      simp [c,not_lt.mpr hi]), sum_range_add, sum_eq_zero (s:=range s) (by
        intro i hi
        simp [c,not_le.mpr (mem_range.mp hi)]), zero_add, mul_sum]
    apply sum_congr rfl
    intro i hi
    simp [c,mem_range.mp hi,pow_add]
    ring

theorem singleton (N : ℕ) (a : Fin 89) :
    Short N 1 88 (fun _ => (a.val:ℚ)) := by
  simpa using block N 1 (fun _ => a)

-- Repeated visits yield a geometric denominator.

theorem valueRep {n : ℕ} (N : ℕ) (f : Fin n → Fin n) (u : Fin n → Fin 89)
    (v : Fin n → ℚ) (d : ℚ) (hd : 0 < d) (h1 : d < 1)
    (hv : ∀ i, v i = (u i).val + d*v (f i)) (i : Fin n) :
    ∃ (p : ℚ → ℚ) (k : ℕ), 0 < k ∧ k ≤ n ∧ Short N (2*n) 176 p ∧
      v i = p d / (1-d^k) := by
  let z (j : ℕ) := f^[j] i
  let A (j : ℕ) (x : ℚ) := ∑ b ∈ range j, x^b * ((u (z b)).val:ℚ)
  have path (j : ℕ) : v i = A j d + d^j * v (z j) := by
    induction j with
    | zero => simp [A,z]
    | succ j ih =>
      have step : z (j+1) = f (z j) := Function.iterate_succ_apply' f j i
      unfold A at *
      rw [step, sum_range_succ, pow_succ]
      exact (ih.trans (by rw [hv (z j)]; ring))
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x : Fin (n+1) => z x.val) (by simp)
  have cycle : ∃ a b : ℕ, a < b ∧ b ≤ n ∧ z a = z b := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨a,b,h,by omega,eq⟩
    · exact ⟨b,a,h,by omega,eq.symm⟩
  obtain ⟨l,j,hlt,hj,he⟩ := cycle
  let k := j-l
  have hk : 0 < k := by dsimp [k]; omega
  have hkj : k+l=j := Nat.sub_add_cancel hlt.le
  refine ⟨fun x => A j x - x^k * A l x, k, hk, by omega, ?_, ?_⟩
  · have short (t : ℕ) : Short N t 88 (A t) := block N t (fun b => u (z b))
    intro s hs
    exact ((short j).sub ((short l).shift k)) s (by omega)
  · have hp : 0 < 1 - d^k := sub_pos.mpr (pow_lt_one₀ hd.le h1 hk.ne')
    rw [eq_div_iff hp.ne']
    have hl := path l
    have hj' := path j
    rw [he] at hl
    rw [← hkj, pow_add] at hj'
    rw [hkj] at hj'
    linear_combination hj' - d^k * hl

theorem reprice {n : ℕ} (N r : ℕ) (hn : 4*n+1 ≤ N) (hb : 1200 ≤ N)
    (hsize : N^6 < (4^r)^4)
    (d y : ℚ) (hd : 0 < d) (h1 : d < 1) (hy : 0 < y) (hy1 : y < 1)
    (sd : (size N r : ℚ)*(1-d) ≤ 1) (sy : (size N r : ℚ)*(1-y) ≤ 1)
    (f : Fin n → Fin n) (u : Fin n → Fin 89) (v : Fin n → ℚ)
    (hv : ∀ i, v i = (u i).val + d*v (f i)) :
    ∃ w : Fin n → ℚ, (∀ i, w i = (u i).val + y*w (f i)) ∧
       ∀ i j : Fin n, ∀ b : Fin 89, v i < b.val + d*v j ↔ w i < b.val + y*w j := by
  classical
  choose p k hk hn' hs he using valueRep N f u v d hd h1 hv
  let W (x : ℚ) (i : Fin n) := p i x / (1-x^(k i))
  have rel (i j : Fin n) (b : Fin 89) :
      (v i < b.val + d*v j ↔ W y i < b.val + y*W y j) ∧
      (b.val + d*v j < v i ↔ b.val + y*W y j < W y i) := by
    let R (x : ℚ) := ((b.val : ℚ)*(1-x^(k j)) + x^1*p j x)*(1-x^(k i))
    let L (x : ℚ) := p i x * (1-x^(k j))
    have sr := (((singleton N b).den (k j)).add ((hs j).shift 1)).den (k i)
    have sl := (hs i).den (k j)
    have flip (A B : ℚ → ℚ) {t b : ℕ} (st : Short N t b (fun x => B x - A x))
        (ht : t ≤ N) (hb' : b ≤ N) : A d < B d ↔ A y < B y := by
      obtain ⟨c,hc,ec⟩ := st 0 (by omega)
      simp only [pow_zero,one_mul] at ec
      rw [← sub_pos, ← sub_pos (a:=B y), ec,ec]
      exact stable N r (by omega) hsize c
        (fun i hi => (hc i hi).trans (by exact_mod_cast hb')) d y h1 hy1 sd sy
    have conv (x : ℚ) (hx : 0 < x) (hx1 : x < 1) :
        W x i < b.val + x*W x j ↔ L x < R x := by
      have hi := sub_pos.mpr (pow_lt_one₀ hx.le hx1 (hk i).ne')
      have hj := sub_pos.mpr (pow_lt_one₀ hx.le hx1 (hk j).ne')
      dsimp only [W,L,R]
      rw [pow_one, ← mul_div_assoc, add_div' _ _ _ hj.ne', div_lt_div_iff₀ hi hj]
    have conv' (x : ℚ) (hx : 0 < x) (hx1 : x < 1) :
        b.val + x*W x j < W x i ↔ R x < L x := by
      have hi := sub_pos.mpr (pow_lt_one₀ hx.le hx1 (hk i).ne')
      have hj := sub_pos.mpr (pow_lt_one₀ hx.le hx1 (hk j).ne')
      dsimp only [W,L,R]
      rw [pow_one, ← mul_div_assoc, add_div' _ _ _ hj.ne', div_lt_div_iff₀ hj hi]
    have hki := hn' i
    have hkj := hn' j
    have hvi : v i = W d i := he i
    have hvj : v j = W d j := he j
    rw [hvi,hvj, conv d hd h1, conv y hy hy1, conv' d hd h1, conv' y hy hy1]
    exact ⟨flip L R (sr.sub sl) (by omega) (by omega),
      flip R L (sl.sub sr) (by omega) (by omega)⟩
  refine ⟨W y, ?_, fun i j b => (rel i j b).1⟩
  intro i
  apply le_antisymm
  · exact le_of_not_gt fun h => (ne_of_gt ((rel i (f i) (u i)).2.mpr h)) (hv i)
  · exact le_of_not_gt fun h => (ne_of_lt ((rel i (f i) (u i)).1.mpr h)) (hv i)

-- Each contraction block permanently excludes a state-action pair
-- up to the comparison horizon, of which there are only twice n.

theorem decay (d : ℚ) (hd : 0 < d) (h1 : d < 1) (S : ℕ)
    (hs : 1 ≤ (S:ℚ)*(1-d)) : d^(S^2) < 1-d := by
  have hd' : 0 < 1-d := by linarith
  have le : 1 + (1-d) ≤ 1/d := by
    rw [le_div_iff₀ hd]
    nlinarith [sq_nonneg (1-d)]
  have he : 1 + ((S^2:ℕ):ℚ)*(1-d) ≤ (1/d)^(S^2) :=
    (one_add_mul_le_pow (by linarith : -2 ≤ 1-d) _).trans
      (pow_le_pow_left₀ (by linarith) le _)
  rw [div_pow, one_pow] at he
  have hh : (S:ℚ) < 1/d^(S^2) := by
    apply lt_of_lt_of_le _ he
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℚ) S)]
  have hhh := (lt_div_iff₀ (show 0 < d^(S^2) by positivity)).mp hh
  have hsp : (0:ℚ) < S := by
    by_contra! hn
    nlinarith
  exact (mul_lt_mul_iff_right₀ hsp).mp (hhh.trans_le hs)

theorem noLongRun {n M T : ℕ} (hn : 0 < n)
    (f : Fin n → Bool → Fin n) (u : Fin n → Bool → Fin 89)
    (d : ℚ) (hd : 0 < d) (h1 : d < 1)
    (P : ℕ → Fin n → Bool) (v : ℕ → Fin n → ℚ)
    (hv : ∀ t i, v t i = (u i (P t i)).val + d*v t (f i (P t i)))
    (hp : ∀ t i, P (t+1) i =
      if (u i (!(P t i))).val + d*v t (f i (!(P t i))) > v t i then !(P t i) else P t i)
    (hc : ∀ t < M, P (t+1) ≠ P t)
    (hdT : d^T < 1-d) (hb : 2*n*T < M) : False := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  let q (t : ℕ) (i : Fin n) (a : Bool) := (u i a).val + d*v t (f i a)
  have greed (t : ℕ) (i : Fin n) :
      (∀ a, q t i a ≤ q t i (P (t+1) i)) ∧
      (P (t+1) i ≠ P t i → v t i < q t i (P (t+1) i)) := by
    have he : v t i = q t i (P t i) := hv t i
    have h := hp t i
    change P (t+1) i = if q t i (!(P t i)) > v t i then !(P t i) else P t i at h
    have alt (a : Bool) : a = P t i ∨ a = !(P t i) := by cases a <;> cases P t i <;> simp
    split at h
    · rename_i hlt
      rw [h]
      refine ⟨?_, fun _ => hlt⟩
      intro a
      rcases alt a with e | e
      · rw [e, ← he]
        exact le_of_lt hlt
      · rw [e]
    · rename_i hle
      rw [h]
      refine ⟨?_, fun h => False.elim (h rfl)⟩
      intro a
      rcases alt a with e | e
      · rw [e]
      · rw [e, ← he]
        exact le_of_not_gt hle
  have mono (t : ℕ) (i : Fin n) : v t i ≤ v (t+1) i := by
    obtain ⟨j,_,hj⟩ := exists_max_image univ (fun b => v t b - v (t+1) b) univ_nonempty
    have e := hj (f j (P (t+1) j)) (mem_univ _)
    have l : v t j ≤ q t j (P (t+1) j) := (hv t j).le.trans ((greed t j).1 _)
    dsimp only [q] at l
    have ne : v t j - v (t+1) j ≤ d*(v t j - v (t+1) j) := by
      linarith only [l, hv (t+1) j, mul_le_mul_of_nonneg_left e hd.le]
    have nonpos : v t j - v (t+1) j ≤ 0 := by
      by_contra! h
      exact (mul_lt_of_lt_one_left h h1).not_ge ne
    exact sub_nonpos.mp ((hj i (mem_univ _)).trans nonpos)
  have mon (i : Fin n) : Monotone (fun t => v t i) := monotone_nat_of_le_succ fun t => mono t i
  have step (t : ℕ) (i : Fin n) : q t i (P (t+1) i) ≤ v (t+1) i := by
    refine le_trans ?_ (hv (t+1) i).ge
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mono t _) hd.le)
  have eliminate (t : ℕ) (ht : t < M) :
      ∃ i, ∀ k, t+T ≤ k → k ≤ M → P k i ≠ P t i := by
    obtain ⟨i,_,hi⟩ := exists_max_image univ (fun b => v M b - v t b) univ_nonempty
    let D := v M i - v t i
    have hdpos : 0 < D := by
      obtain ⟨j, hj⟩ : ∃ j, P (t+1) j ≠ P t j := by
        by_contra! e
        exact hc t ht (funext e)
      have hle := ((greed t j).2 hj).trans_le ((step t j).trans (mon j (show t+1 ≤ M from ht)))
      exact (sub_pos.mpr hle).trans_le (hi j (mem_univ _))
    have contract (l : ℕ) (j : Fin n) : v M j - v (t+l) j ≤ d^l * D := by
      induction l generalizing j with
      | zero => rw [pow_zero, one_mul]; exact hi j (mem_univ _)
      | succ l ih =>
        have hl := ((greed (t+l) j).1 (P M j)).trans (step (t+l) j)
        dsimp only [q] at hl
        have eq := hv M j
        have le := mul_le_mul_of_nonneg_left (ih (f j (P M j))) hd.le
        rw [← Nat.add_assoc, pow_succ]
        linarith only [le,eq,hl]
    refine ⟨i, ?_⟩
    intro k htk hk same
    have low := (contract T i).trans_lt (mul_lt_mul_of_pos_right hdT hdpos)
    have eq := hv k i
    rw [same] at eq
    have upper : v k (f i (P t i)) - v t (f i (P t i)) ≤ D :=
      (sub_le_sub (mon (f i (P t i)) hk) le_rfl).trans (hi _ (mem_univ _))
    dsimp [D] at low upper
    linarith only [low,eq,hv t i,mon i htk,mul_le_mul_of_nonneg_left upper hd.le]
  have bound (b : Fin (2*n+1)) : b.val*T < M :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : b.val ≤ 2*n)) hb
  choose idx avoid using fun b : Fin (2*n+1) => eliminate (b.val*T) (bound b)
  let pair (b : Fin (2*n+1)) := (idx b, P (b.val*T) (idx b))
  have different (a b : Fin (2*n+1)) (h : a < b) (he : pair a = pair b) : False := by
    have same : idx a = idx b := congrArg Prod.fst he
    have ee : P (a.val*T) (idx a) = P (b.val*T) (idx b) := congrArg Prod.snd he
    rw [← same] at ee
    have le := Nat.mul_le_mul_right T (show a.val+1 ≤ b.val from h)
    rw [Nat.succ_mul] at le
    exact avoid a _ le (bound b).le ee.symm
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt pair
    (by simp [Fintype.card_prod, Nat.mul_comm n 2])
  rcases lt_or_gt_of_ne ne with h | h
  · exact different a b h eq
  · exact different b a h eq.symm

-- If the discount is too close to one, replay exactly the same policy
-- sequence at the endpoint of the stability interval.

theorem cap {n M : ℕ} (hn : 0 < n) (N r : ℕ) (hN : 4*n+1 ≤ N) (hb : 1200 ≤ N)
    (hs : N^6 < (4^r)^4) (hbnd : 2*n*(size N r)^2 < M)
    (f : Fin n → Bool → Fin n) (u : Fin n → Bool → Fin 89)
    (d : ℚ) (hd : 0 < d) (h1 : d < 1)
    (P : ℕ → Fin n → Bool) (v : ℕ → Fin n → ℚ)
    (hv : ∀ t i, v t i = (u i (P t i)).val + d*v t (f i (P t i)))
    (hp : ∀ t i, P (t+1) i =
      if (u i (!(P t i))).val + d*v t (f i (!(P t i))) > v t i then !(P t i) else P t i)
    (hc : ∀ t < M, P (t+1) ≠ P t) : False := by
  classical
  let S := size N r
  by_cases h : 1 ≤ (S:ℚ)*(1-d)
  · exact noLongRun hn f u d hd h1 P v hv hp hc (decay d hd h1 S h) hbnd
  have sp : (1:ℚ) < S := by
    have hn' : 1 < N := by omega
    have hh : 1 < S := one_lt_pow₀ hn' (show 2^(r+2)+6 ≠ 0 from Nat.succ_ne_zero _)
    exact_mod_cast hh
  let y := 1 - 1/(S:ℚ)
  have sy : (S:ℚ)*(1-y) = 1 := by
    have : (0:ℚ) < S := by linarith
    dsimp [y]
    field_simp
    ring
  have py : 0 < y := sub_pos.mpr ((div_lt_one (by linarith : (0:ℚ) < S)).mpr sp)
  have hy : y < 1 := sub_lt_self _ (one_div_pos.mpr (by linarith))
  have tr (t : ℕ) := reprice N r hN hb hs d y hd h1 py hy (le_of_not_ge h) sy.le
    (fun i => f i (P t i)) (fun i => u i (P t i)) (v t) (hv t)
  choose w hw comp using tr
  refine noLongRun hn f u y py hy P w hw ?_ hc (decay y py hy S sy.ge) hbnd
  intro t i
  rw [hp t i]
  exact if_congr (comp t i (f i (!(P t i))) (u i (!(P t i)))) rfl rfl

theorem grow (t : ℕ) (ht : 20 ≤ t) : 220*t < 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t h ih => rw [pow_succ]; omega

theorem params (C : ℕ) : ∃ m N r : ℕ, 0 < m ∧ 4*(C*m)+1 ≤ N ∧
    1200 ≤ N ∧ N^6 < (4^r)^4 ∧ 2*(C*m)*(size N r)^2 < 2^m := by
  let t := C + 20
  have ht : 20 ≤ t := by dsimp [t]; omega
  have ht' := grow t ht
  have hg : 4*C+1 ≤ 2^t := by dsimp [t] at *; omega
  clear_value t
  let m := 2^(9*t)
  let N := 2^(10*t)
  let r := 8*t
  have hm : 0 < m := by dsimp [m]; positivity
  have hN : 4*(C*m)+1 ≤ N := by
    have he : N = 2^t * m := by
      dsimp [N,m]
      rw [← pow_add]
      congr 1
      omega
    rw [he]
    exact le_trans (by nlinarith : 4*(C*m)+1 ≤ (4*C+1)*m) (Nat.mul_le_mul_right m hg)
  refine ⟨m,N,r,hm,hN,?_,?_,?_⟩
  · have hh : 2^t ≤ N := Nat.pow_le_pow_right (by decide) (by omega : t ≤ 10*t)
    omega
  · dsimp [N,r]
    rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_mul, ← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  · apply lt_of_le_of_lt (Nat.mul_le_mul_right ((size N r)^2) (show 2*(C*m) ≤ N by omega))
    have exp : 10*t + 10*t * (2^(r+2)+6) * 2 < m := by
      have hr : 0 < 2^r := by positivity
      have he : m = 2^t * 2^r := by
        dsimp [m,r]
        rw [← pow_add]
        congr 1
        omega
      rw [he,pow_add]
      apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right ht' hr)
      norm_num
      nlinarith
    unfold size
    dsimp only [N]
    rw [← pow_mul, ← pow_mul, ← pow_add]
    rw [mul_assoc (10*t) (2^(r+2)+6) 2] at exp
    exact Nat.pow_lt_pow_right (by decide) exp

end HowardBound

theorem Conjectures.Cuts.Refute218b4a653aafd5e56ceccec1 : ¬ (by
  classical
  exact
    ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ, 0 < m → ∃ n : ℕ, 0 < n ∧ n ≤ C*m ∧
    ∃ f : Fin n → Bool → Fin n, ∃ r : Fin n → Bool → Fin 89,
    ∃ d : ℚ, 0 < d ∧ d < 1 ∧
    ∃ P : ℕ → Fin n → Bool, ∃ V : ℕ → Fin n → ℚ,
    let B := fun (t : ℕ) i a => ((r i a).val : ℚ) + d * V t (f i a)
    (∀ t i, V t i = B t i (P t i)) ∧
    (∀ t i, P (t+1) i = if B t i (!(P t i)) > V t i then !(P t i) else P t i) ∧
    ∀ t : ℕ, t < 2^m → P (t+1) ≠ P t) := by
  rintro ⟨C, _, build⟩
  obtain ⟨m,N,r,hm,hN,hb,hs,hbnd⟩ := HowardBound.params C
  obtain ⟨n,hn,hsize,f,u,d,hd,h1,P,v,hv,hp,hc⟩ := build m hm
  have upper := (Nat.mul_le_mul_right ((HowardBound.size N r)^2) (Nat.mul_le_mul_left 2 hsize)).trans_lt hbnd
  exact HowardBound.cap hn N r (by omega) hb hs upper f u d hd h1 P v hv hp hc
