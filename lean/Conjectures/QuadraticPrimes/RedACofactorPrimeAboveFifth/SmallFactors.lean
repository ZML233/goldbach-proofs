import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Grid
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.RosserBound

/- Moments of the contribution from primes below a logarithmic cutoff. -/

noncomputable section
open scoped BigOperators Classical
open Finset Filter
open Conjectures.QuadraticPrimes.LpfBaselineAux
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.RedAForcedClass
open Conjectures.QuadraticPrimes.RedAForcedSieve
open Conjectures.QuadraticPrimes.RedASquarefreeMod
open Conjectures.QuadraticPrimes.RedASquarefreeSieve
open Conjectures.QuadraticPrimes.RedASquarefreeChebyshev

namespace Conjectures.QuadraticPrimes.MarkedCofactor

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

def mult (c : ℝ) (R : Program) : Program := R.map fun (v,L) => (c*v,L)

lemma mult_eval (x : ℕ → ℝ) (c : ℝ) (R : Program) (T : Parts) :
    eval x (mult c R) T = c * eval x R T := by
  induction R with
  | nil => simp [mult,eval]
  | cons i R ih =>
    obtain ⟨v,L⟩ := i
    change eval x ((c*v,L) :: mult c R) T = _
    simp only [eval,ih]; ring

def traceFn (f : ℝ → ℕ → ℝ) : Program → ℝ
  | [] => 0
  | (v,L) :: R => v*f (cut L) (degree L) + traceFn f R

lemma trace_append (f : ℝ → ℕ → ℝ) (R S : Program) :
    traceFn f (R ++ S) = traceFn f R + traceFn f S := by
  induction R with
  | nil => simp [traceFn]
  | cons i R ih =>
    obtain ⟨v,L⟩ := i
    simp only [List.cons_append,traceFn,ih,add_assoc]

lemma trace_mult (f : ℝ → ℕ → ℝ) (c : ℝ) (R : Program) :
    traceFn f (mult c R) = c * traceFn f R := by
  induction R with
  | nil => simp [mult,traceFn]
  | cons i R ih =>
    obtain ⟨v,L⟩ := i
    change traceFn f ((c*v,L) :: mult c R) = _
    rw [traceFn,traceFn,ih]; ring

lemma trace_front (f : ℝ → ℕ → ℝ) (k : Knot) (R : Program) :
    traceFn f (front 1 k R) = traceFn (fun t n => f (k.t + t) (n + (k.n+1))) R := by
  induction R with
  | nil => rfl
  | cons i R ih =>
    obtain ⟨v,L⟩ := i
    change traceFn f ((1*v,k :: L) :: front 1 k R) = _
    rw [traceFn,traceFn,ih,one_mul,cut,degree]

lemma volume_trace (u a : ℝ) (n : ℕ) (R : Program) :
    volume u a n R = traceFn (fun t m => cap t (m+n) (u*a) / u^n) R := by
  induction R with
  | nil => rfl
  | cons i R ih =>
    obtain ⟨v,L⟩ := i
    rw [volume,traceFn,ih]

lemma mult_volume (u a : ℝ) (n : ℕ) (c : ℝ) (R : Program) :
    volume u a n (mult c R) = c * volume u a n R := by
  rw [volume_trace,volume_trace,trace_mult]

def rise : Shape → Program
  | [] => []
  | k :: L => ((k.n+1:ℝ),⟨k.t,k.n+1,k.pos⟩ :: L) :: front 1 k (rise L)

lemma rise_trace (f : ℝ → ℕ → ℝ) (L : Shape) :
    traceFn f (rise L) = degree L * f (cut L) (degree L+1) := by
  induction L generalizing f with
  | nil => simp [traceFn,degree,rise]
  | cons k L ih =>
    rw [rise,traceFn,trace_front,ih,cut,degree,cut,degree]
    dsimp
    rw [show degree L+1+(k.n+1) = degree L+(k.n+1)+1 by omega]
    push_cast
    ring

lemma cap_mul (t x : ℝ) (n : ℕ) :
    (n+1:ℝ) * cap t (n+1) x = (x-t)*cap t n x := by
  simp only [cap]
  split
  · rw [Nat.factorial_succ, pow_succ]
    push_cast
    have hn : (0:ℝ) < n+1 := by positivity
    field_simp
  simp

lemma rise_eval (X : ℕ) (L : Shape) (T : Parts) :
    eval (score X) (rise L) T = (size X T - cut L) * basis (score X) L T := by
  induction L generalizing T with
  | nil =>
    simp only [rise,eval,basis,cut]
    split
    · subst T; simp [size]
    simp
  | cons k L ih =>
    simp only [rise,eval,front_eval,basis,cut,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    rw [ih,one_mul]
    have he : size X (T.erase p) + score X p = size X T := sum_erase_add _ _ hp
    rw [← he]
    linear_combination (basis (score X) L (T.erase p)) * cap_mul k.t (score X p) k.n

def timesSize : Program → Program
  | [] => []
  | (v,L) :: R => (v * cut L,L) :: (mult v (rise L) ++ timesSize R)

lemma times_eval (X : ℕ) (R : Program) (T : Parts) :
    eval (score X) (timesSize R) T = size X T * eval (score X) R T := by
  induction R with
  | nil => simp [timesSize,eval]
  | cons i R ih =>
    obtain ⟨v,L⟩ := i
    simp only [timesSize,eval,Boxes.eval_join,mult_eval,rise_eval,ih]
    ring

lemma times_volume (u : UnitLen) (a : ℝ) (n : ℕ) (R : Program) :
    volume u.val a n (timesSize R) =
      u.val * (a * volume u.val a n R - (n+1:ℝ) * volume u.val a (n+1) R) := by
  induction R with
  | nil => simp [volume,timesSize]
  | cons i R ih =>
    obtain ⟨v,L⟩ := i
    rw [timesSize,volume,volume_join,mult_volume,ih,volume,volume,volume_trace _ _ _ (rise L),
      rise_trace]
    rw [show degree L + 1 + n = degree L + n + 1 by omega, ← Nat.add_assoc, pow_succ u.val]
    have huv := u.pos
    have hc := cap_mul (cut L) (u.val*a) (degree L+n)
    push_cast at hc
    field_simp
    linear_combination v * hc

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

def grain (u : UnitLen) (j : ℕ) := u.val*j

def powder (u : UnitLen) (j : ℕ) : ℕ → Program
  | 0 => [(1,[])]
  | r+1 =>
    let A := powder u j r
    mult (1/grain u j) (timesSize A ++
      front 1 (boundary u 0 0) A ++ front (-1) (boundary u j 0) A)

def moment (j : ℕ) : ℕ → ℝ → ℕ → ℝ
  | 0, a, n => cap 0 n a
  | r+1, a, n => (a * moment j r a n - (n:ℝ) * moment j r a (n+1) -
      moment j r (a-j) (n+1))/j

lemma grain_pos (u : UnitLen) {j : ℕ} (hj : 0 < j) : 0 < grain u j :=
  mul_pos u.pos (Nat.cast_pos.mpr hj)

lemma powder_volume (u : UnitLen) {j : ℕ} (hj : 0 < j) (r : ℕ) (a : ℝ) (n : ℕ) :
    volume u.val a n (powder u j r) = moment j r a n := by
  induction r generalizing a n with
  | zero => rw [powder,moment,volume_single,one_mul]
  | succ r ih =>
    have hu := u.pos
    have front' (k : ℕ) (v : ℝ) : volume u.val a n (front v (boundary u k 0) (powder u j r)) =
        (v*u.val)*moment j r (a-k) (n+1) := by
      have he := front_volume u k 0 (powder u j r) a n (v*u.val)
      simpa only [zero_add,pow_one,mul_div_cancel_right₀ _ hu.ne',ih] using he
    simp only [powder,mult_volume,volume_join,times_volume,front',Nat.cast_zero,sub_zero,ih,moment,
      grain]
    field_simp
    ring

def diff (u : UnitLen) (j X r : ℕ) := eval (score X) (powder u j r)

lemma diff_zero (u : UnitLen) (j X : ℕ) (T : Parts) :
    diff u j X 0 T = if T = ∅ then 1 else 0 := by
  simp [diff,powder,eval,basis]

lemma diff_step (u : UnitLen) (j X r : ℕ) (T : Parts) :
    diff u j X (r+1) T = (1/grain u j) * (size X T * diff u j X r T +
      ∑ p ∈ T, if score X p < grain u j then diff u j X r (T.erase p) else 0) := by
  unfold diff
  simp only [powder,mult_eval,Boxes.eval_join,front_eval,times_eval,add_assoc,← sum_add_distrib]
  congr 2
  apply sum_congr rfl
  intro p hp
  simp only [cap,boundary,Nat.cast_zero,mul_zero,ite_eq_left (score_nn X p),pow_zero,
    Nat.factorial_zero,Nat.cast_one,div_one,one_mul,mul_one]
  by_cases hg : grain u j ≤ score X p
  · rw [ite_eq_left (show u.val*j ≤ score X p from hg),ite_eq_right (not_lt.mpr hg)]; ring
  rw [ite_eq_right (show ¬u.val*j ≤ score X p from hg),ite_eq_left (lt_of_not_ge hg)]; ring

lemma diff_nn (u : UnitLen) (j X r : ℕ) (T : Parts) : 0 ≤ diff u j X r T := by
  induction r generalizing T with
  | zero => rw [diff_zero]; exact ite_nonneg zero_le_one le_rfl
  | succ r ih =>
    rw [diff_step]
    exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg u.pos.le (Nat.cast_nonneg _)))
      (add_nonneg (mul_nonneg (size_nn _ _) (ih _))
        (sum_nonneg fun _ _ => ite_nonneg (ih _) le_rfl))

lemma diff_large (u : UnitLen) (j X r : ℕ) (T : Parts) (h : r < T.card) :
    diff u j X r T = 0 := by
  induction r generalizing T with
  | zero =>
    have ht := card_pos.mp h
    rw [diff_zero,ite_eq_right ht.ne_empty]
  | succ r ih =>
    have he (p : ℕ) (hp : p ∈ T) : diff u j X r (T.erase p) = 0 :=
      ih _ (by rw [card_erase_of_mem hp]; omega)
    rw [diff_step,ih _ (by omega),sum_eq_zero (fun p hp => by rw [he p hp,ite_self])]
    ring

lemma diff_outside (u : UnitLen) (j X r : ℕ) {p : ℕ} {T : Parts} (hp : p ∈ T)
    (h : grain u j ≤ score X p) : diff u j X r T = 0 := by
  induction r generalizing T with
  | zero => rw [diff_zero,ite_eq_right (show T.Nonempty from ⟨p,hp⟩).ne_empty]
  | succ r ih =>
    rw [diff_step,ih hp]
    have hz : (∑ q ∈ T, if score X q < grain u j then diff u j X r (T.erase q) else 0) = 0 := by
      apply sum_eq_zero
      intro q hq
      split
      next hq' => exact ih (mem_erase.mpr ⟨fun he => (not_lt.mpr h) (he ▸ hq'),hp⟩)
      rfl
    rw [hz]; ring

lemma powder_sum (u : UnitLen) (j X r : ℕ) (U : Parts)
    (h : ∀ p ∈ U, score X p < grain u j) :
    (∑ T ∈ U.powerset, mon (score X) T * diff u j X r T) =
      (size X U / grain u j)^r := by
  induction r with
  | zero =>
    simp only [diff_zero,pow_zero,mul_ite,mul_zero,mul_one,sum_ite_eq',mem_powerset,empty_subset,
      ite_true,mon,prod_empty]
  | succ r ih =>
    have he : (∑ T ∈ U.powerset, mon (score X) T * diff u j X (r+1) T) =
        -(1/grain u j) * ∑ T ∈ U.powerset, mon (score X) T * row X 0 (diff u j X r) T := by
      rw [mul_sum]
      apply sum_congr rfl
      intro T ht
      have hx : (∑ p ∈ T, if score X p < grain u j then diff u j X r (T.erase p) else 0) =
          ∑ p ∈ T, diff u j X r (T.erase p) :=
        sum_congr rfl fun p hp => ite_eq_left (h p (mem_powerset.mp ht hp))
      rw [diff_step,hx,row]
      ring
    rw [he,complete,ih,pow_succ,div_eq_mul_inv]; ring

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

def tall (X : ℕ) (h : ℝ) (T : Parts) := T.filter fun p => h ≤ score X p
def low (X : ℕ) (h : ℝ) (T : Parts) := T.filter fun p => score X p < h

variable {X : ℕ} {A B T U : Parts} {p : ℕ} {h : ℝ}

lemma tall_iff : p ∈ tall X h T ↔ p ∈ T ∧ h ≤ score X p := mem_filter
lemma low_iff : p ∈ low X h T ↔ p ∈ T ∧ score X p < h := mem_filter

lemma split_eq (X : ℕ) (h : ℝ) (T : Parts) : tall X h T ∪ low X h T = T := by
  ext p
  rw [mem_union,tall_iff,low_iff,← and_or_left]
  simp only [le_or_gt h (score X p),and_true]

lemma split_disjoint (X : ℕ) (h : ℝ) (T : Parts) : Disjoint (tall X h T) (low X h T) :=
  disjoint_left.mpr fun _ ht hl => not_lt.mpr (tall_iff.mp ht).2 (low_iff.mp hl).2

lemma split_size (X : ℕ) (h : ℝ) (T : Parts) :
    size X (tall X h T) + size X (low X h T) = size X T := by
  unfold size
  rw [← sum_union (split_disjoint X h T),split_eq]

lemma split_mon (X : ℕ) (h : ℝ) (T : Parts) (w : ℕ → ℝ) :
    mon w (tall X h T) * mon w (low X h T) = mon w T := by
  unfold mon
  rw [← prod_union (split_disjoint X h T),split_eq]

lemma split_inv (ha : A ⊆ tall X h U) (hb : B ⊆ low X h U) :
    (tall X h (A ∪ B), low X h (A ∪ B)) = (A,B) := by
  apply Prod.ext <;> dsimp only <;> ext p
  · rw [tall_iff,mem_union]
    exact ⟨fun ⟨hp,hs⟩ => hp.elim id (fun h' => False.elim ((not_lt.mpr hs) (low_iff.mp (hb h')).2)),
      fun hp => ⟨.inl hp,(tall_iff.mp (ha hp)).2⟩⟩
  rw [low_iff,mem_union]
  exact ⟨fun ⟨hp,hs⟩ => hp.elim (fun h' => False.elim ((not_lt.mpr (tall_iff.mp (ha h')).2) hs)) id,
    fun hp => ⟨.inr hp,(low_iff.mp (hb hp)).2⟩⟩

lemma split_sum (X : ℕ) (h : ℝ) (U : Parts) (g : Parts → Parts → ℝ) :
    (∑ T ∈ U.powerset, g (tall X h T) (low X h T)) =
      ∑ A ∈ (tall X h U).powerset, ∑ B ∈ (low X h U).powerset, g A B := by
  rw [← sum_product']
  apply sum_nbij' (fun T => (tall X h T, low X h T)) (fun z => z.1 ∪ z.2)
  · intro T ht
    have hs := mem_powerset.mp ht
    exact mem_product.mpr ⟨mem_powerset.mpr (filter_subset_filter _ hs),
      mem_powerset.mpr (filter_subset_filter _ hs)⟩
  · rintro ⟨A,B⟩ hv
    have hs := mem_product.mp hv
    exact mem_powerset.mpr (union_subset ((mem_powerset.mp hs.1).trans (filter_subset _ _))
      ((mem_powerset.mp hs.2).trans (filter_subset _ _)))
  · exact fun T _ => split_eq X h T
  · rintro ⟨A,B⟩ hv
    exact split_inv (mem_powerset.mp (mem_product.mp hv).1) (mem_powerset.mp (mem_product.mp hv).2)
  · exact fun _ _ => rfl

abbrev Menu := ℕ → Parts → ℝ

def bill (u : UnitLen) (j X m : ℕ) (a : Menu) (A B : Parts) :=
  mon (score X) B * ∑ r ∈ range (m+1), a r A * diff u j X r B

def quote (u : UnitLen) (j X m : ℕ) (a : Menu) (U : Parts) :=
  ∑ A ∈ (tall X (grain u j) U).powerset, ∑ r ∈ range (m+1), a r A *
    (size X (low X (grain u j) U) / grain u j)^r

lemma quote_sum (u : UnitLen) (j X m : ℕ) (a : Menu) (U : Parts) :
    (∑ T ∈ U.powerset, bill u j X m a (tall X (grain u j) T) (low X (grain u j) T)) =
      quote u j X m a U := by
  rw [split_sum,quote]
  apply sum_congr rfl
  intro A hA
  simp only [bill,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  rw [← powder_sum u j X r _ (fun p hp => (low_iff.mp hp).2),mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def Controls (u : UnitLen) (j X m : ℕ) (a : Menu) (f : MeasureFn) : Prop :=
  (∀ T, size X T ≤ level → mon (score X) T * f T ≤
    bill u j X m a (tall X (grain u j) T) (low X (grain u j) T)) ∧
  ∀ A, (∀ p ∈ A, grain u j ≤ score X p) → (∀ p ∈ A, score X p ≤ level) →
    ∀ r ≤ m, level < size X A + r * grain u j → 0 ≤ a r A

variable {u : UnitLen} {j m : ℕ} {a : Menu} {f H : MeasureFn} {N K κ ε : ℝ}

lemma Controls.estimate (hc : Controls u j X m a f) (U : Parts)
    (hu : ∀ p ∈ U, score X p ≤ level) :
    evaluate X f U ≤ quote u j X m a U := by
  rw [← quote_sum,evaluate]
  let L := short X level U
  let b (T : Parts) := bill u j X m a (tall X (grain u j) T) (low X (grain u j) T)
  refine le_trans (b := ∑ T ∈ L, b T)
    (sum_le_sum fun T ht => hc.1 T (short_mem.mp ht).2) ?_
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro T ht hn
  have hs := mem_powerset.mp ht
  have ht' : level < size X T := lt_of_not_ge fun hv => hn (short_mem.mpr ⟨hs,hv⟩)
  apply mul_nonneg (mon_nn (score_nn X) _)
  apply sum_nonneg
  intro r hr
  rcases lt_or_ge r (low X (grain u j) T).card with hr' | hr'
  · rw [diff_large _ _ _ _ _ hr',mul_zero]
  apply mul_nonneg _ (diff_nn _ _ _ _ _)
  apply hc.2 _ (fun _ hp => (tall_iff.mp hp).2)
    (fun p hp => hu p (hs (tall_iff.mp hp).1)) r (Nat.le_of_lt_succ (mem_range.mp hr))
  have hd : size X (low X (grain u j) T) ≤ r * grain u j := by
    refine (sum_le_card_nsmul _ _ _ (fun _ hp => (low_iff.mp hp).2.le)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr') (mul_nonneg u.pos.le (Nat.cast_nonneg _))
  rw [← split_size X (grain u j) T] at ht'
  exact ht'.trans_le (add_le_add le_rfl hd)

lemma Controls.test (hc : Controls u j X m a f) (hn : N ≤ 9/5)
    (hvis : ∀ U, N-κ ≤ size X U → size X U ≤ N → (∀ p ∈ U, score X p ≤ level) →
      quote u j X m a U ≤ 0)
    (hgiant : ∀ T, N-K-2*κ ≤ size X T → size X T ≤ N-level →
      quote u j X m a T ≤ reward X ε H T) :
    Test X N K κ ε f H := by
  refine ⟨fun U hl hh hu => (hc.estimate U hu).trans (hvis U hl hh hu),?_⟩
  intro T hl hh
  refine (hc.estimate T ?_).trans (hgiant T hl hh)
  intro p hp
  have he : size X (T.erase p) + score X p = size X T := sum_erase_add _ _ hp
  unfold level at *
  linarith only [size_nn X (T.erase p),he,hh,hn]

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

def Narrow (X : ℕ) (P : Parts) (ε : ℝ) :=
  ∀ a b : ℝ, a ≤ b → b ≤ 1 → ∑ p ∈ Sift.gate X P a b, wt X p ≤ b-a+3*ε

variable {X : ℕ} {P Q : Parts} {a b h l ε τ : ℝ}

lemma Narrow.sub (h : Narrow X P ε) (hs : Q ⊆ P) : Narrow X Q ε := by
  intro a b ha hb
  have hc : Sift.gate X Q a b ⊆ Sift.gate X P a b :=
    fun p hp => gate_mem.mpr ⟨hs (gate_mem.mp hp).1,(gate_mem.mp hp).2⟩
  exact (sum_le_sum_of_subset_of_nonneg hc fun p _ _ => wt_nn X p).trans (h a b ha hb)

theorem narrow_stock (z : ℕ) (τ : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, Narrow X (stock z X τ) ε := by
  filter_upwards [mass_bound z he] with X h
  intro a b ha hb
  let G := Sift.gate X (stock z X τ) a b
  by_cases hb0 : 0 ≤ b
  · have htop := (abs_le.mp (h b hb0 hb)).2
    unfold mass at htop
    have hg : G ⊆ band z X b := fun p hp => mem_filter.mpr
      ⟨stock_sub (gate_mem.mp hp).1,(gate_mem.mp hp).2.2.le⟩
    by_cases ht : ε ≤ a
    · have hs : band z X (a-ε) ∪ G ⊆ band z X b := by
        refine union_subset ?_ hg
        intro p hp
        obtain ⟨hp,hx⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨hp,by linarith only [hx,ha,he]⟩
      have hd : Disjoint (band z X (a-ε)) G := by
        refine disjoint_left.mpr fun p hp hq => ?_
        linarith only [(mem_filter.mp hp).2,(gate_mem.mp hq).2.1,he]
      have hl := (abs_le.mp (h (a-ε) (by linarith) (by linarith))).1
      unfold mass at hl
      have hsum := sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => wt_nn X p)
      rw [sum_union hd] at hsum
      change ∑ p ∈ G, wt X p ≤ _
      linarith only [htop,hl,hsum]
    have hsum := sum_le_sum_of_subset_of_nonneg hg (fun p _ _ => wt_nn X p)
    change ∑ p ∈ G, wt X p ≤ _
    linarith only [hsum,htop,ht,he]
  have hem : Sift.gate X (stock z X τ) a b = ∅ :=
    eq_empty_of_forall_notMem fun p hp => hb0 ((score_nn X p).trans (gate_mem.mp hp).2.2.le)
  rw [hem,sum_empty]
  linarith only [ha,he]

lemma line_first (X : ℕ) (Q : Parts) (l h : ℝ) :
    (∑ T ∈ line X Q l h, size X T * mon dens T) =
    ∑ p ∈ Q, wt X p * totalD (line X (Q.erase p) (l-score X p) (h-score X p)) := by
  have hi (T : Parts) (ht : T ∈ line X Q l h) :
      size X T * mon dens T =
      ∑ p ∈ Q, score X p * (if p ∈ T then mon dens T else 0) := by
    simp only [mul_ite,mul_zero,← sum_filter]
    rw [filter_mem_eq_inter,inter_eq_right.mpr (line_mem.mp ht).1,size,sum_mul]
  rw [sum_congr rfl hi,sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← mul_sum,line_point X _ _ hp,wt,mul_assoc]

lemma line_reinsert (Q : Parts) (p : ℕ) (l h r : ℝ)
    (hp : score X p < r) :
    totalD (line X (Q.erase p) (l-score X p) (h-score X p)) ≤
      ∑ T ∈ line X Q (l-r) h,
        if l-size X T ≤ score X p ∧ score X p < h-size X T then mon dens T else 0 := by
  rw [← sum_filter]
  apply totalD_mono
  intro T ht
  obtain ⟨hs,h₁,h₂⟩ := line_mem.mp ht
  exact mem_filter.mpr ⟨line_mem.mpr ⟨hs.trans (erase_subset _ _),
    by linarith only [hp,h₁],by linarith only [score_nn X p,h₂]⟩,
    by linarith only [h₁],by linarith only [h₂]⟩

theorem narrow_line (hQ : Narrow X Q ε) (hl : l ≤ h) (hh : h ≤ 1)
    {r : ℝ} (hr : ∀ p ∈ Q, score X p < r) :
    l * totalD (line X Q l h) ≤ (h-l+3*ε) * totalD (line X Q (l-r) h) := by
  have hfirst : l * totalD (line X Q l h) ≤
      ∑ T ∈ line X Q l h, size X T * mon dens T := by
    rw [totalD,mul_sum]
    exact sum_le_sum fun T ht => mul_le_mul_of_nonneg_right (line_mem.mp ht).2.1
      (mon_nn dens_nn T)
  rw [line_first] at hfirst
  refine (hfirst.trans (sum_le_sum fun p hp =>
    mul_le_mul_of_nonneg_left (line_reinsert Q p l h r (hr p hp)) (wt_nn X p))).trans ?_
  simp only [mul_sum]
  rw [sum_comm,totalD,mul_sum]
  refine sum_le_sum fun T _ => ?_
  simp only [mul_ite,mul_zero,← sum_filter,← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mon_nn dens_nn T)
  have ht := hQ (l-size X T) (h-size X T) (by linarith only [hl])
    (by linarith only [hh,size_nn X T])
  rw [sub_sub_sub_cancel_right] at ht
  exact ht

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

variable {X : ℕ} {P Q : Parts} {w ε h : ℝ} {m n : ℕ}

def row (X : ℕ) (Q : Parts) (w : ℝ) (i : ℕ) :=
  totalD (line X Q (i*w) ((i+1)*w))

lemma row_nn (X : ℕ) (Q : Parts) (w : ℝ) (i : ℕ) : 0 ≤ row X Q w i :=
  totalD_nn _

lemma line_sum (X : ℕ) (Q : Parts) (hw : 0 ≤ w) (i : ℕ) :
    ∑ a ∈ range i, row X Q w a = totalD (before X Q (i*w)) := by
  induction i with
  | zero =>
    have hz : before X Q 0 = ∅ := eq_empty_of_forall_notMem fun T ht =>
      (size_nn _ _).not_gt (mem_filter.mp ht).2
    simp [hz,totalD]
  | succ i ih =>
    rw [sum_range_succ,ih,row,line_mass X Q (by linarith only [hw]),Nat.cast_succ]
    ring

theorem row_break (X : ℕ) (Q : Parts) (hw : 0 ≤ w) (i : ℕ) (hm : m ≤ i) :
    totalD (line X Q (i*w-m*w) ((i+1)*w)) =
      (∑ a ∈ Ico (i-m) i, row X Q w a) + row X Q w i := by
  have hi : i-m ≤ i := Nat.sub_le ..
  have hh : (i:ℝ)*w - m*w ≤ (i+1)*w := by nlinarith [mul_nonneg (Nat.cast_nonneg m) hw]
  rw [line_mass X Q hh,sum_Ico_eq_sub _ hi,line_sum X Q hw,line_sum X Q hw,
    Nat.cast_sub hm,sub_mul,row,line_mass X Q (by linarith only [hw])]
  ring

def DickmanBound (m n : ℕ) (w ε : ℝ) (v : ℕ → ℝ) :=
  ∀ i < n, w+4*ε ≤ v i ∨ (m ≤ i ∧ w+3*ε < i*w ∧
    (w+3*ε) * ((∑ a ∈ Ico (i-m) i, v a) + v i) ≤ i*w*v i)

lemma delay {a b x y u v : ℝ} (ha : 0 ≤ a) (hb : a < b)
    (hx : b*x ≤ a*(u+x)) (hu : u ≤ v) (hy : a*(v+y) ≤ b*y) : x ≤ y := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hb)
  linarith only [hx,hy,mul_le_mul_of_nonneg_left hu ha]

set_option maxHeartbeats 500000 in
theorem dickman (ha : adequate X P ε) (hn : Narrow X P ε) (he : 0 < ε)
    (hq : Q ⊆ P) (hw : 0 < w) (hr : ∀ p ∈ Q, score X p < m*w)
    (hh : n*w ≤ 1) {v : ℕ → ℝ} (hv : DickmanBound m n w ε v) {i : ℕ} (hi : i < n) :
    row X Q w i ≤ v i * Z X P 1 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hs : ((i:ℝ)+1)*w ≤ 1 := (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hi : (i:ℝ)+1 ≤ n) hw.le).trans hh
    have hi' : (i:ℝ)*w ≤ (i+1)*w := by linarith only [hw]
    have hz := Z_nn X P 1
    rcases hv i hi with h|⟨hm,hlt,hstep⟩
    · have hq' : line X Q (i*w) ((i+1)*w) ⊆ line X P (i*w) ((i+1)*w) := by
        intro T ht
        exact line_mem.mpr ⟨(line_mem.mp ht).1.trans hq,(line_mem.mp ht).2⟩
      exact (totalD_mono hq').trans ((line_base ha he hi' hs).trans
        (mul_le_mul_of_nonneg_right (by linarith only [h]) hz))
    have h₁ := narrow_line (hn.sub hq) hi' hs hr
    rw [row_break X Q hw.le i hm,show ((i:ℝ)+1)*w-i*w=w by ring] at h₁
    have h₂ : (∑ a ∈ Ico (i-m) i, row X Q w a) ≤
        (∑ a ∈ Ico (i-m) i, v a) * Z X P 1 := by
      rw [sum_mul]
      exact sum_le_sum fun a h => ih a (mem_Ico.mp h).2 ((mem_Ico.mp h).2.trans hi)
    apply delay (by positivity) hlt h₁ h₂
    rw [←add_mul,←mul_assoc,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hstep hz

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

abbrev Stroke := ℕ × ℕ × ℝ
abbrev Path := List Stroke
abbrev Volume := ℝ → ℕ → ℝ

def readPath (t : ℝ) : Path → ℝ
  | [] => 0
  | (k,n,w) :: L => w * cap k n t + readPath t L

def shift (F : Volume) (a : ℝ) (n : ℕ) : Path → ℝ
  | [] => 0
  | (k,l,w) :: L => w * F (a-k) (n+(l+1)) + shift F a n L

def transform (u : UnitLen) (R : Program) : Path → Program
  | [] => []
  | (k,l,w) :: L => front (w/u.val^(l+1)) (boundary u k l) R ++ transform u R L

lemma scale_cap (u : UnitLen) (x : ℝ) (k n : ℕ) :
    cap (u.val*k) n x = u.val^n * cap k n (x/u.val) := by
  have hu := u.pos
  have h : (k:ℝ) ≤ x/u.val ↔ u.val*k ≤ x := by rw [le_div_iff₀ hu,mul_comm]
  simp only [cap,h]
  split
  · rw [← mul_div_assoc,← mul_pow, mul_sub,mul_div_cancel₀ _ hu.ne']
  rw [mul_zero]

lemma transform_eval (u : UnitLen) (R : Program) (L : Path) (x : ℕ → ℝ) (T : Parts) :
    eval x (transform u R L) T =
      ∑ p ∈ T, readPath (x p/u.val) L * eval x R (T.erase p) / u.val := by
  induction L with
  | nil => simp [transform,eval,readPath]
  | cons i L ih =>
    obtain ⟨k,l,w⟩ := i
    rw [transform,Boxes.eval_join,front_eval,ih,←sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    have hu := u.pos
    simp only [boundary,readPath,scale_cap,pow_succ]
    field_simp

def vector (u : UnitLen) (R : Program) : Volume := fun a n => volume u.val a n R

lemma transform_volume (u : UnitLen) (R : Program) (L : Path) (a : ℝ) (n : ℕ) :
    volume u.val a n (transform u R L) = shift (vector u R) a n L := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    obtain ⟨k,l,w⟩ := i
    rw [transform,volume_join,front_volume,ih,shift]; rfl

lemma read_join (t : ℝ) (L H : Path) :
    readPath t (L++H) = readPath t L + readPath t H := by
  induction L with
  | nil => simp [readPath]
  | cons i L ih =>
    obtain ⟨k,l,w⟩ := i
    simp only [List.cons_append,readPath,ih,add_assoc]

def affineTimes (b c : ℝ) : Path → Path
  | [] => []
  | (k,l,w) :: L => (k,l,(b+c*k)*w) :: (k,l+1,c*(l+1:ℝ)*w) :: affineTimes b c L

lemma read_affine (t b c : ℝ) (L : Path) :
    readPath t (affineTimes b c L) = (b+c*t)*readPath t L := by
  induction L with
  | nil => simp [readPath,affineTimes]
  | cons i L ih =>
    obtain ⟨k,l,w⟩ := i
    rw [affineTimes,readPath,readPath,ih,readPath]
    linear_combination c * w * cap_mul k t l

def cell (k : ℕ) (w : ℝ) : Path := [(k,0,w),(k+1,0,-w)]

lemma read_cell (t : ℝ) (k : ℕ) (w : ℝ) : readPath t (cell k w) =
    if k ≤ t ∧ t < k+1 then w else 0 := by
  simp only [cell,readPath,cap,Nat.cast_add,Nat.cast_one,pow_zero,Nat.factorial_zero,
    div_one,add_zero]
  by_cases h : k ≤ t
  · simp only [ite_eq_left h, mul_one,and_iff_right h]
    by_cases h' : t < k+1
    · rw [ite_eq_right (not_le.mpr h'),ite_eq_left h',mul_zero,add_zero]
    rw [ite_eq_left (le_of_not_gt h'),ite_eq_right h',mul_one,add_neg_cancel]
  rw [ite_eq_right h,ite_eq_right (by linarith : ¬ (k:ℝ)+1 ≤ t),
    ite_eq_right (fun h' => h h'.1)]
  ring

def step (k : ℕ) : ℝ := 2 / (2*k+1:ℝ)

def reciprocal (k : ℕ) : ℕ → Path
  | 0 => []
  | m+1 => cell k (step k) ++ affineTimes 1 (-step k) (reciprocal k m)

lemma read_reciprocal (t : ℝ) (k m : ℕ) :
    t * readPath t (reciprocal k m) =
      if k ≤ t ∧ t < k+1 then 1 - (1 - step k*t)^m else 0 := by
  induction m with
  | zero => simp [reciprocal,readPath]
  | succ m ih =>
    rw [reciprocal,read_join,read_affine,read_cell,mul_add,mul_left_comm t (1+_),ih]
    split <;> ring

def tiltInverse (k m : ℕ) (b c : ℝ) :=
  affineTimes (b-c*k) c (reciprocal k m)

lemma read_tilt (u : UnitLen) (x : ℝ) (hx : 0 ≤ x) (k m : ℕ) (b c : ℝ) :
    x * (readPath (x/u.val) (tiltInverse k m b c) / u.val) =
    if label u x = k then
      (b + c * (x/u.val-k)) * (1-(1-step k*(x/u.val))^m) else 0 := by
  have he : (k ≤ x/u.val ∧ x/u.val < k+1) ↔ label u x = k :=
    (Nat.floor_eq_iff (div_nonneg hx u.pos.le)).symm
  rw [tiltInverse,read_affine,← mul_div_assoc, mul_div_right_comm, mul_left_comm, read_reciprocal]
  simp only [he]
  split <;> ring

lemma step_error {t : ℝ} {k : ℕ} (hl : k ≤ t) (hh : t ≤ k+1) :
    |1-step k*t| ≤ 1/(2*k+1:ℝ) := by
  have hp : (0:ℝ) < 2*k+1 := by positivity
  rw [step,abs_le]
  constructor <;> field_simp <;> linarith

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

def realized (X : ℕ) (R : Program) (T : Parts) := mon (score X) T * eval (score X) R T
def retained (u : UnitLen) (X m p : ℕ) :=
  1 - (1 - step (label u (score X p)) * (score X p / u.val))^m

lemma realized_join (X : ℕ) (R S : Program) (T : Parts) :
    realized X (R++S) T = realized X R T + realized X S T := by
  rw [realized,Boxes.eval_join,mul_add]; rfl

lemma realized_mult (X : ℕ) (c : ℝ) (R : Program) (T : Parts) :
    realized X (mult c R) T = c * realized X R T := by
  simp only [realized,mult_eval]; ring

variable {u : UnitLen} {j k X m r p : ℕ} {T : Parts}

lemma high_label (u : UnitLen) (X j p : ℕ) :
    grain u j ≤ score X p ↔ j ≤ label u (score X p) := by
  rw [grain,label,Nat.le_floor_iff (div_nonneg (score_nn _ _) u.pos.le),
    le_div_iff₀ u.pos,mul_comm]

lemma realized_step (u : UnitLen) (j k X m : ℕ) (hk : j ≤ k)
    (R : Program) (T : Parts) (b c : ℝ) :
    realized X (transform u R (tiltInverse k m b c)) T =
      ∑ p ∈ slot u (score X) k (tall X (grain u j) T),
        (b + c*(score X p/u.val-k)) * retained u X m p * realized X R (T.erase p) := by
  rw [realized,transform_eval,mul_sum,slot,sum_filter,tall,sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have he : mon (score X) (T.erase p) * score X p = mon (score X) T := prod_erase_mul _ _ hp
  rw [← he,show ∀ x y v z : ℝ, (x * y) * (v * z / u.val) =
    (y * (v / u.val)) * (x * z) by intros; ring,read_tilt _ _ (score_nn X p)]
  by_cases hl : label u (score X p) = k
  · have ht := (high_label u X j p).mpr (hl.symm ▸ hk)
    simp only [ite_eq_left ht,ite_true,retained,hl,realized]
  rw [ite_eq_right hl,ite_eq_right hl,ite_self,zero_mul]

lemma tall_erase (X : ℕ) (h : ℝ) (T : Parts) (p : ℕ) :
    tall X h (T.erase p) = (tall X h T).erase p := by
  ext i
  simp only [tall_iff,mem_erase,and_assoc]

lemma low_erase {h : ℝ} (hh : h ≤ score X p) (T : Parts) :
    low X h (T.erase p) = low X h T := by
  ext i
  rw [low_iff,low_iff,mem_erase]
  exact ⟨fun hi => ⟨hi.1.2,hi.2⟩,fun hi => ⟨⟨fun he => not_lt.mpr hh (he ▸ hi.2),hi.1⟩,hi.2⟩⟩

def paint (u : UnitLen) (j m r : ℕ) : List ℕ → ℝ → (ℕ → ℝ) → Program
  | [], c, _ => mult c (powder u j r)
  | k::L, c, b =>
    transform u (paint u j m r L c b) (tiltInverse k m 1 0) ++
    transform u (paint u j m r L 1 (fun _ => 0)) (tiltInverse k m 0 (b k))

def value (u : UnitLen) (j m r X : ℕ) (T : Parts) :=
  mon (retained u X m) (tall X (grain u j) T) *
  (mon (score X) (low X (grain u j) T) * diff u j X r (low X (grain u j) T))

lemma value_erase (u : UnitLen) (j m r X : ℕ) (T : Parts)
    (hp : p ∈ tall X (grain u j) T) :
    retained u X m p * value u j m r X (T.erase p) = value u j m r X T := by
  rw [value,value,low_erase (tall_iff.mp hp).2,tall_erase,← mul_assoc,mul_comm (retained _ _ _ _)]
  exact congrArg (· * _) (prod_erase_mul _ _ hp)

lemma paint_base (u : UnitLen) (j m r X : ℕ) (T : Parts) (c : ℝ) (b : ℕ → ℝ) :
    realized X (paint u j m r [] c b) T =
      if Fits u (score X) [] (tall X (grain u j) T) then
        Grid.multiplicity [] * affine u (score X) c b (tall X (grain u j) T) * value u j m r X T
      else 0 := by
  rw [paint,realized_mult]
  simp only [realized,fits_nil,Grid.multiplicity,Nat.cast_one,one_mul]
  split
  next ht =>
    have h₀ := split_eq X (grain u j) T
    rw [ht,empty_union] at h₀
    simp only [value,ht,affine,sum_empty,add_zero,mon,prod_empty,one_mul,h₀,diff]
  next ht =>
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr ht
    obtain ⟨hp,hs⟩ := tall_iff.mp hp
    have hd := diff_outside u j X r hp hs
    unfold diff at hd
    rw [hd,mul_zero,mul_zero]

theorem paint_eval (u : UnitLen) (j m r X : ℕ) (L : List ℕ) (T : Parts)
    (hl : ∀ k ∈ L, j ≤ k) (c : ℝ) (b : ℕ → ℝ) :
    realized X (paint u j m r L c b) T =
      if Fits u (score X) L (tall X (grain u j) T) then
        Grid.multiplicity L * affine u (score X) c b (tall X (grain u j) T) * value u j m r X T
      else 0 := by
  induction L generalizing c b T with
  | nil => exact paint_base u j m r X T c b
  | cons k L ih =>
    have hk := hl k (List.mem_cons_self ..)
    have hl' : ∀ i ∈ L, j ≤ i := fun i hi => hl i (List.mem_cons_of_mem _ hi)
    rw [paint,realized_join,realized_step _ _ _ _ _ hk,realized_step _ _ _ _ _ hk,
      ← sum_add_distrib]
    let A := tall X (grain u j) T
    refine Eq.trans (b := ∑ _p ∈ slot u (score X) k A, if Fits u (score X) (k::L) A then
      Grid.multiplicity L * affine u (score X) c b A * value u j m r X T else 0) ?_ ?_
    · apply sum_congr rfl
      intro p hp
      obtain ⟨hp,hk'⟩ := mem_filter.mp hp
      rw [ih _ hl',ih _ hl',tall_erase,affine_one]
      simp only [fits_erase hp hk']
      change _ = if Fits u (score X) (k::L) (tall X (grain u j) T) then
        Grid.multiplicity L * affine u (score X) c b (tall X (grain u j) T) * value u j m r X T else 0
      split
      · rw [← value_erase u j m r X T hp,← affine_step hp hk' c b]
        ring
      ring
    rw [sum_const,nsmul_eq_mul,Grid.multiplicity]
    unfold A
    split
    · rename_i hf
      rw [hf k,List.count_cons_self,Nat.cast_mul]
      ring
    exact mul_zero _

def paintVol (j m r : ℕ) : List ℕ → ℝ → (ℕ → ℝ) → Volume
  | [], c, _ => fun a n => c * moment j r a n
  | k :: L, c, b => fun a n =>
    shift (paintVol j m r L c b) a n (tiltInverse k m 1 0) +
    shift (paintVol j m r L 1 (fun _ => 0)) a n (tiltInverse k m 0 (b k))

theorem paint_vol (u : UnitLen) {j : ℕ} (hj : 0 < j) (m r : ℕ)
    (L : List ℕ) (c : ℝ) (b : ℕ → ℝ) :
    vector u (paint u j m r L c b) = paintVol j m r L c b := by
  induction L generalizing c b with
  | nil =>
    funext a n
    simp only [vector,paint,mult_volume,powder_volume _ hj,paintVol]
  | cons k L ih =>
    funext a n
    rw [paint,paintVol]
    change volume u.val a n (_ ++ _) = _
    rw [volume_join,transform_volume,transform_volume,ih,ih]

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

def profileKey (u : UnitLen) (X : ℕ) (A : Parts) := key (fun p => label u (score X p)) A

def reduction (j m l : ℕ) : ℝ := (l:ℝ) * (1/(2*j+1:ℝ))^m

def debt (p : Plane) (L : List ℕ) : ℝ :=
  max 0 (-p.base : ℝ) + (L.map (fun k => max 0 (-(p.slope k) : ℝ))).sum

def haircut (j m : ℕ) (p : Plane) (L : List ℕ) := 2 * reduction j m L.length * debt p L

lemma retained_bd (u : UnitLen) (j X m p : ℕ) (hm : Even m) (hp : grain u j ≤ score X p) :
    1 - (1/(2*j+1:ℝ))^m ≤ retained u X m p ∧ retained u X m p ≤ 1 := by
  let k := label u (score X p)
  have hj : j ≤ k := (high_label u X j p).mp hp
  have hh : (k:ℝ) ≤ score X p/u.val ∧ score X p/u.val < k+1 :=
    (Nat.floor_eq_iff (div_nonneg (score_nn _ _) u.pos.le)).mp rfl
  have h := step_error hh.1 hh.2.le
  have hl := h.trans (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2*j+1)
    (by gcongr))
  unfold retained
  refine ⟨sub_le_sub_left ?_ _,sub_le_self _ (hm.pow_nonneg _)⟩
  rw [← hm.pow_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hl _

lemma mon_bound {v : ℕ → ℝ} {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (A : Parts) (hv : ∀ p ∈ A, 1-e ≤ v p ∧ v p ≤ 1) :
    1 - A.card * e ≤ mon v A ∧ mon v A ≤ 1 ∧ 0 ≤ mon v A := by
  induction A using Finset.induction_on with
  | empty => simp [mon]
  | @insert p A hp ih =>
    obtain ⟨hl,hu,h0⟩ := ih fun q hq => hv q (mem_insert_of_mem hq)
    obtain ⟨h1,h2⟩ := hv p (mem_insert_self _ _)
    have h3 : 0 ≤ v p := (sub_nonneg.mpr he').trans h1
    have hm : mon v (insert p A) = v p * mon v A := prod_insert hp
    rw [hm,card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one]
    refine ⟨?_,(mul_le_of_le_one_left h0 h2).trans hu,mul_nonneg h3 h0⟩
    linarith only [hl,mul_le_mul_of_nonneg_right h1 h0,mul_le_mul_of_nonneg_left hu he]

lemma debt_nonneg (p : Plane) (L : List ℕ) : 0 ≤ debt p L := by
  refine add_nonneg (le_max_left ..) (List.sum_nonneg ?_)
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact le_max_left ..

lemma debt_bound (u : UnitLen) (X : ℕ) (p : Plane) (A : Parts) :
    -debt p (profileKey u X A) ≤ p.atParts u (score X) A := by
  simp only [debt,profileKey,key_map,Plane.atParts,affine,neg_add,←sum_neg_distrib]
  refine add_le_add (neg_le.mpr (le_max_right ..)) (sum_le_sum ?_)
  intro q _
  let k := label u (score X q)
  have hh : (k:ℝ) ≤ score X q/u.val ∧ score X q/u.val < k+1 :=
    (Nat.floor_eq_iff (div_nonneg (score_nn _ _) u.pos.le)).mp rfl
  have h := sub_nonneg.mpr hh.1
  have h' : score X q/u.val - k ≤ 1 := by linarith only [hh.2]
  change -max 0 (-(p.slope k):ℝ) ≤ (p.slope k:ℝ) * (score X q/u.val-k)
  rcases le_total 0 (p.slope k:ℝ) with hp|hp
  · exact (neg_nonpos.mpr (le_max_left ..)).trans (mul_nonneg hp h)
  exact (neg_le.mpr (le_max_right ..)).trans (le_mul_of_le_one_right hp h')

lemma debit_le {x d e v : ℝ} (hx : -d ≤ x) (hd : 0 ≤ d) (he : 0 ≤ e) (he' : e ≤ 1/2)
    (hl : 1-e ≤ v) (hu : v ≤ 1) : v * (x - 2*e*d) ≤ x := by
  have hv : (1:ℝ)/2 ≤ v := by linarith only [hl,he']
  have h₁ := mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hu)
  have h₂ := mul_le_mul_of_nonneg_right hl hd
  have h₃ := mul_le_mul_of_nonneg_right hv (mul_nonneg he hd)
  linarith only [h₁,h₂,h₃]

lemma bill_lower (u : UnitLen) (j m X : ℕ) (p : Plane) (A : Parts)
    (hm : Even m) (ha : ∀ q ∈ A, grain u j ≤ score X q)
    (hc : reduction j m (profileKey u X A).length ≤ 1/2) :
    mon (retained u X m) A *
      (p.atParts u (score X) A - haircut j m p (profileKey u X A)) ≤
        p.atParts u (score X) A := by
  have he : 0 ≤ (1/(2*j+1:ℝ))^m := by positivity
  have he' : (1/(2*j+1:ℝ))^m ≤ 1 :=
    pow_le_one₀ (by positivity) (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (by linarith only [Nat.cast_nonneg (α := ℝ) j]) |>.trans (by norm_num))
  obtain ⟨hl,hu,_⟩ := mon_bound he he' A (fun q hq => retained_bd u j X m q hm (ha q hq))
  apply debit_le (debt_bound u X p A) (debt_nonneg _ _) (by unfold reduction; positivity) hc _ hu
  simpa only [reduction,profileKey,key_length] using hl

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

abbrev Support := List (List ℕ)

structure Regular (j m : ℕ) (D : Support) : Prop where
  distinct : D.Nodup
  ordered : ∀ L ∈ D, sorted L
  high : ∀ L ∈ D, ∀ k ∈ L, j ≤ k
  small : ∀ L ∈ D, reduction j m L.length ≤ 1/2

variable {j m X r n : ℕ} {D : Support} {u : UnitLen}

lemma Regular.tail {L : List ℕ} (h : Regular j m (L :: D)) : Regular j m D where
  distinct := (List.nodup_cons.mp h.distinct).2
  ordered := fun _ hB => h.ordered _ (List.mem_cons_of_mem _ hB)
  high := fun _ hB => h.high _ (List.mem_cons_of_mem _ hB)
  small := fun _ hB => h.small _ (List.mem_cons_of_mem _ hB)

def menu (u : UnitLen) (X : ℕ) (D : Support) (P : ℕ → Bank) : Menu :=
  fun r A => if profileKey u X A ∈ D then
    (P r (profileKey u X A)).atParts u (score X) A else 0

def entry (u : UnitLen) (j m r : ℕ) (L : List ℕ) (p : Plane) :=
  mult (1/(Grid.multiplicity L:ℝ))
    (paint u j m r L ((p.base:ℝ)-haircut j m p L) (fun k => p.slope k))

def entryVol (d : ℝ) (j m r : ℕ) (L : List ℕ) (p : Plane) :=
  (1/(Grid.multiplicity L:ℝ)) *
    paintVol j m r L ((p.base:ℝ)-haircut j m p L) (fun k => p.slope k) d 0

lemma entry_eval (u : UnitLen) (j m X r : ℕ) (L : List ℕ) (hs : sorted L)
    (hl : ∀ k ∈ L, j ≤ k) (p : Plane) (T : Parts) :
    realized X (entry u j m r L p) T =
      if profileKey u X (tall X (grain u j) T) = L then
        (p.atParts u (score X) (tall X (grain u j) T) - haircut j m p L) * value u j m r X T
      else 0 := by
  rw [entry,realized_mult,paint_eval _ _ _ _ _ _ _ hl]
  have he : Fits u (score X) L (tall X (grain u j) T) ↔
      profileKey u X (tall X (grain u j) T) = L := fits_iff_key _ _ _ hs
  by_cases h : Fits u (score X) L (tall X (grain u j) T)
  · rw [ite_eq_left h,ite_eq_left (he.mp h)]
    have hm : (0:ℝ) < Grid.multiplicity L := by exact_mod_cast multiplicity_pos L
    unfold Plane.atParts affine
    field_simp
    ring
  rw [ite_eq_right h,ite_eq_right (mt he.mpr h),mul_zero]

lemma entry_vol (u : UnitLen) (hj : 0 < j) (m r : ℕ) (L : List ℕ) (p : Plane) (d : ℝ) :
    volume u.val d 0 (entry u j m r L p) = entryVol d j m r L p := by
  rw [entry,mult_volume]
  change _ * vector u _ d 0 = _
  rw [paint_vol _ hj]; rfl

def sectionProgram (u : UnitLen) (j m r : ℕ) (D : Support) (P : Bank) :=
  D.flatMap fun L => entry u j m r L (P L)

def sectionVol (d : ℝ) (j m r : ℕ) (D : Support) (P : Bank) :=
  (D.map fun L => entryVol d j m r L (P L)).sum

lemma section_eval (u : UnitLen) (X r : ℕ) (h : Regular j m D) (P : Bank) (T : Parts) :
    realized X (sectionProgram u j m r D P) T =
      let A := tall X (grain u j) T
      let L := profileKey u X A
      if L ∈ D then
        ((P L).atParts u (score X) A - haircut j m (P L) L) * value u j m r X T else 0 := by
  induction D with
  | nil => simp [sectionProgram,realized,eval]
  | cons L D ih =>
    have hL := (List.nodup_cons.mp h.distinct).1
    have h₁ := h.ordered L (List.mem_cons_self ..)
    have h₂ := h.high L (List.mem_cons_self ..)
    change realized X (entry u j m r L (P L) ++ sectionProgram u j m r D P) T = _
    rw [realized_join,entry_eval _ _ _ _ _ _ h₁ h₂, ih h.tail]
    by_cases he : profileKey u X (tall X (grain u j) T) = L
    · simp [he,hL]
    simp [he]

lemma section_vol (u : UnitLen) (hj : 0 < j) (m r : ℕ) (D : Support) (P : Bank) (d : ℝ) :
    volume u.val d 0 (sectionProgram u j m r D P) = sectionVol d j m r D P := by
  induction D with
  | nil => simp [sectionProgram,sectionVol,volume]
  | cons L D ih =>
    change volume u.val d 0 (entry u j m r L (P L) ++ sectionProgram u j m r D P) = _
    rw [volume_join,entry_vol _ hj, ih]
    simp only [sectionVol,List.map_cons,List.sum_cons]

lemma section_le (u : UnitLen) (X r : ℕ) (h : Regular j m D) (hm : Even m)
    (P : ℕ → Bank) (T : Parts) :
    realized X (sectionProgram u j m r D (P r)) T ≤
      mon (score X) (low X (grain u j) T) *
        (menu u X D P r (tall X (grain u j) T) * diff u j X r (low X (grain u j) T)) := by
  rw [section_eval _ _ _ h]
  simp only [menu,value]
  split
  · rename_i ht
    have h₁ := bill_lower u j m X (P r (profileKey u X (tall X (grain u j) T)))
      (tall X (grain u j) T) hm (fun q hq => (tall_iff.mp hq).2) (h.small _ ht)
    have h₂ := mul_le_mul_of_nonneg_right h₁
      (mul_nonneg (mon_nn (score_nn X) (low X (grain u j) T)) (diff_nn u j X r (low X (grain u j) T)))
    linarith only [h₂]
  rw [zero_mul,mul_zero]

def expansion (u : UnitLen) (j m n : ℕ) (D : Support) (P : ℕ → Bank) :=
  (List.range (n+1)).flatMap fun r => sectionProgram u j m r D (P r)

def income (d : ℝ) (j m n : ℕ) (D : Support) (P : ℕ → Bank) :=
  ∑ r ∈ range (n+1), sectionVol d j m r D (P r)

lemma expansion_vol (u : UnitLen) (hj : 0 < j) (m n : ℕ) (D : Support) (P : ℕ → Bank)
    {d : ℝ} (hu : u.val*d = level) :
    gain (expansion u j m n D P) = income d j m n D P := by
  rw [← volume_gain _ hu]
  suffices ∀ l : ℕ, volume u.val d 0 ((List.range l).flatMap fun r =>
      sectionProgram u j m r D (P r)) = ∑ r ∈ range l, sectionVol d j m r D (P r) from this (n+1)
  intro l
  induction l with
  | zero => simp [volume]
  | succ l ih =>
    rw [List.range_succ,List.flatMap_append,volume_join,ih,sum_range_succ]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,section_vol _ hj]

lemma controls_expansion (u : UnitLen) (X n : ℕ) (h : Regular j m D) (hm : Even m)
    (P : ℕ → Bank)
    (hp : ∀ A, (∀ p ∈ A, grain u j ≤ score X p) → (∀ p ∈ A, score X p ≤ level) →
      ∀ r ≤ n, level < size X A + r * grain u j → 0 ≤ menu u X D P r A) :
    Controls u j X n (menu u X D P) (eval (score X) (expansion u j m n D P)) := by
  refine ⟨?_,hp⟩
  intro T _
  unfold bill
  rw [mul_sum]
  suffices ∀ l : ℕ, realized X ((List.range l).flatMap fun r => sectionProgram u j m r D (P r)) T ≤
      ∑ r ∈ range l, mon (score X) (low X (grain u j) T) *
        (menu u X D P r (tall X (grain u j) T) * diff u j X r (low X (grain u j) T)) from
    this (n+1)
  intro l
  induction l with
  | zero => simp [realized,eval]
  | succ l ih =>
    rw [List.range_succ,List.flatMap_append,realized_join,sum_range_succ]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact add_le_add ih (section_le u X l h hm P T)

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

structure Bounds (u : UnitLen) (j n : ℕ) (D : Support) (P : ℕ → Bank) (N K κ ε : ℝ)
    (H : ℕ → MeasureFn) : Prop where
  long : ∀ X A, (∀ p ∈ A, grain u j ≤ score X p) → (∀ p ∈ A, score X p ≤ level) →
    ∀ r ≤ n, level < size X A + r * grain u j → 0 ≤ menu u X D P r A
  visible : ∀ X U, N-κ ≤ size X U → size X U ≤ N → (∀ p ∈ U, score X p ≤ level) →
    quote u j X n (menu u X D P) U ≤ 0
  giant : ∀ X T, N-K-2*κ ≤ size X T → size X T ≤ N-level →
    quote u j X n (menu u X D P) T ≤ reward X ε (H X) T

variable {u : UnitLen} {j m n : ℕ} {D : Support} {P : ℕ → Bank}
    {N K κ ε v C d : ℝ} {H : ℕ → MeasureFn}

theorem Bounds.density (b : Bounds u j n D P N K κ ε H)
    (p : Majorant ε C v H) (hn : 7/4 < N) (hn' : N < 9/5) (hk : 0 < κ)
    (hk' : κ ≤ N - 7/4) (hj : 0 < j) (hm : Even m)
    (hu : u.val*d = level) (h : Regular j m D)
    (hp : v < income d j m n D P) :
    ∃ A : Strip, A.b < 1/4 ∧ ∃ e : ℝ, 0 < e ∧ ∀ᶠ X : ℕ in atTop, e * X ≤ ((A.candidates K X).card : ℝ) := by
  let R := expansion u j m n D P
  have hR : v < gain R := (expansion_vol u hj m n D P hu).symm ▸ hp
  obtain ⟨I,hI,hI'⟩ := exists_between hR
  apply p.density hI hn hn' hk hk' (weight_pos R)
  intro z
  filter_upwards [(eval_average z R).eventually (lt_mem_nhds hI')] with X hX
  refine ⟨eval (score X) R,
    (controls_expansion u X n h hm P (b.long X)).test hn'.le (b.visible X) (b.giant X),?_,le_of_lt hX⟩
  intro T ht
  apply eval_bound
  intro q hq
  have he := size_le (X := X) (singleton_subset_iff.mpr hq)
  rw [single_size] at he
  exact he.trans ((short_mem.mp ht).2.trans (by norm_num [level]))

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

def support (d j l : ℕ) := cells (d+1) l d j

lemma support_regular {d j l m : ℕ} (hs : reduction j m l ≤ 1/2) :
    Regular j m (support d j l) where
  distinct := cells_nodup _ _ _ _
  ordered := fun _ hl => (mem_cells.mp hl).1
  high := fun _ hl _ hi => ((mem_cells.mp hl).2.2.2 _ hi).1
  small := by
    intro L hl
    have h := (mem_cells.mp hl).2.1
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity :
      0 ≤ (1/(2*j+1:ℝ))^m)).trans hs

def fraction (u : UnitLen) (X p : ℕ) :=
  score X p / u.val - label u (score X p)

lemma fraction_range (u : UnitLen) (X p : ℕ) :
    0 ≤ fraction u X p ∧ fraction u X p ≤ 1 := by
  have hv := div_nonneg (score_nn X p) u.pos.le
  unfold fraction label
  exact ⟨sub_nonneg.mpr (Nat.floor_le hv),by linarith only [Nat.lt_floor_add_one (score X p/u.val)]⟩

lemma fraction_sum (u : UnitLen) (X : ℕ) (A : Parts) :
    (∑ p ∈ A, fraction u X p) = size X A/u.val - (profileKey u X A).sum := by
  simp only [fraction,sum_sub_distrib,← sum_div,size,profileKey,key_sum,Nat.cast_sum]

def span (d k : ℕ) : ℕ := if k = d then 0 else 1

lemma fraction_span {d : ℕ} {u : UnitLen} (hu : u.val*d = level) (X p : ℕ)
    (hp : score X p ≤ level) : fraction u X p ≤ span d (label u (score X p)) := by
  rw [span]
  split
  next he =>
    rw [fraction,he,Nat.cast_zero,sub_nonpos,div_le_iff₀ u.pos,mul_comm,hu]
    exact hp
  rw [Nat.cast_one]
  exact (fraction_range u X p).2

def rhs (d j r : ℕ) (L : List ℕ) : ℤ := (d:ℤ) - L.sum - r*j

def atSlope (d j r : ℕ) (L : List ℕ) (p : Plane) (t : ℤ) : ℤ :=
  p.base + t * rhs d j r L + (L.map fun k => (span d k:ℤ) * min 0 (p.slope k - t)).sum

def pass (d j r : ℕ) (L : List ℕ) (p : Plane) : Bool :=
  decide ((L.map (span d)).sum + L.sum + r*j ≤ d) ||
    (0 :: L.map p.slope).any (fun t => decide (0 ≤ t ∧ 0 ≤ atSlope d j r L p t))

lemma int_map (L : List ℕ) (f : ℕ → ℤ) :
    (((L.map f).sum:ℤ):ℝ) = (L.map (fun k => (f k : ℝ))).sum := by
  induction L with
  | nil => simp
  | cons k L ih => simp only [List.map_cons,List.sum_cons,Int.cast_add,ih]

lemma nat_map (L : List ℕ) (f : ℕ → ℕ) :
    (((L.map f).sum:ℕ):ℝ) = (L.map (fun k => (f k : ℝ))).sum := by
  induction L with
  | nil => simp
  | cons k L ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]

lemma slope_lower {x m b t : ℝ} (hl : 0 ≤ x) (hu : x ≤ m) :
    m * min 0 (b-t) ≤ b*x - t*x := by
  rw [← sub_mul, mul_comm m]
  exact (mul_le_mul_of_nonpos_left hu (min_le_left ..)).trans
    (mul_le_mul_of_nonneg_right (min_le_right ..) hl)

theorem pass_sound {u : UnitLen} {d j r X : ℕ} {A : Parts} (hu : u.val*d = level)
    (p : Plane) (h : pass d j r (profileKey u X A) p)
    (ha : ∀ q ∈ A, score X q ≤ level) (hc : level < size X A + r * grain u j) :
    0 ≤ p.atParts u (score X) A := by
  let L := profileKey u X A
  have hcalc : (size X A + r * grain u j)/u.val = size X A/u.val + r*j := by
    have h := u.pos
    unfold grain
    field_simp
  have hsum : (rhs d j r L:ℝ) ≤ ∑ q ∈ A, fraction u X q := by
    rw [fraction_sum,rhs]
    simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul]
    unfold L
    have hs : level / u.val < size X A / u.val + r*j := by
      rw [← hcalc]
      exact div_lt_div_of_pos_right hc u.pos
    rw [← hu,mul_div_cancel_left₀ _ u.pos.ne'] at hs
    linarith only [hs]
  have hv (q : ℕ) (hq : q ∈ A) := fraction_span hu X q (ha q hq)
  rw [pass,Bool.or_eq_true] at h
  rcases h with h|h
  · have h₁ := of_decide_eq_true h
    have h₂ : (((L.map (span d)).sum:ℕ):ℝ) + L.sum + r*j ≤ d := by exact_mod_cast h₁
    unfold L at h₂
    rw [nat_map,profileKey,key_map] at h₂
    have h₃ := sum_le_sum hv
    rw [fraction_sum] at h₃
    have ht : size X A/u.val + r*j ≤ d := by unfold profileKey at h₃; linarith only [h₂,h₃]
    rw [← hcalc,div_le_iff₀ u.pos] at ht
    linarith only [hc,ht,hu]
  obtain ⟨t,_,ht⟩ := List.any_eq_true.mp h
  obtain ⟨ht,hs⟩ := of_decide_eq_true ht
  have hb : 0 ≤ (atSlope d j r L p t:ℝ) := by exact_mod_cast hs
  rw [atSlope,Int.cast_add,Int.cast_add,Int.cast_mul,int_map] at hb
  change (0:ℝ) ≤ (p.base:ℝ) + t * (rhs d j r L:ℝ) +
    ((profileKey u X A).map _).sum at hb
  rw [profileKey,key_map] at hb
  have h₁ := mul_le_mul_of_nonneg_left hsum (by exact_mod_cast ht : (0:ℝ) ≤ t)
  have h₂ := sum_le_sum (s := A) (fun q hq =>
    slope_lower (b := (p.slope (label u (score X q)):ℝ)) (t := t)
      (fraction_range u X q).1 (hv q hq))
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_min,Int.cast_zero,Int.cast_sub] at hb
  rw [sum_sub_distrib,← mul_sum] at h₂
  change 0 ≤ (p.base:ℝ) + ∑ q ∈ A, (p.slope (label u (score X q)):ℝ) * fraction u X q
  linarith only [hb,h₁,h₂]

def guards (d j n : ℕ) (D : Support) (P : ℕ → Bank) :=
  D.all fun L => (List.range (n+1)).all fun r => pass d j r L (P r L)

theorem guards_long {u : UnitLen} {d j n : ℕ} {D : Support} {P : ℕ → Bank}
    (hu : u.val*d = level) (h : guards d j n D P) (X : ℕ) (A : Parts)
    (ha : ∀ q ∈ A, score X q ≤ level) (r : ℕ) (hr : r ≤ n)
    (hc : level < size X A + r * grain u j) : 0 ≤ menu u X D P r A := by
  rw [menu]
  split
  next hm =>
    exact pass_sound hu _ (List.all_eq_true.mp (List.all_eq_true.mp h _ hm) _
      (List.mem_range.mpr (Nat.lt_succ_of_le hr))) ha hc
  exact le_rfl

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

def bump (k : ℕ) (L : List ℕ) := (k::L).insertionSort (· ≤ ·)

lemma bump_def (k : ℕ) (L : List ℕ) :
    bump k L = (↑(k::L) : Multiset ℕ).sort (· ≤ ·) :=
  (List.mergeSort_eq_insertionSort (· ≤ ·) (k::L)).symm

lemma key_bump {p : ℕ} {A : Parts} (f : ℕ → ℕ) (hp : p ∉ A) :
    key f (insert p A) = bump (f p) (key f A) := by
  have he : (↑(key f A) : Multiset ℕ) = A.val.map f := Multiset.sort_eq _ _
  rw [bump_def]
  change key f (insert p A) = (f p ::ₘ (↑(key f A) : Multiset ℕ)).sort (· ≤ ·)
  rw [he,key,← cons_eq_insert p A hp]
  change (Multiset.map f (p ::ₘ A.val)).sort (· ≤ ·) = _
  rw [Multiset.map_cons]

lemma key_min {p : ℕ} {A : Parts} (f : ℕ → ℕ) (hp : p ∉ A) (h : ∀ q ∈ A, f p ≤ f q) :
    key f (insert p A) = f p :: key f A := by
  rw [key_bump f hp]
  have he : (bump (f p) (key f A)).Perm (f p :: key f A) :=
    List.perm_insertionSort _ _
  refine he.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
    (List.pairwise_insertionSort _ _) (List.pairwise_cons.mpr ⟨?_,key_sorted f A⟩)
  intro i hi
  obtain ⟨q,hq,rfl⟩ := (key_mem _ _ _).mp hi
  exact h _ hq

def foldSubs : List ℕ → (List ℕ → ℤ) → ℤ
  | [], g => g []
  | k::L, g => foldSubs L g + foldSubs L (fun T => g (k::T))

lemma fold_identity (f : ℕ → ℕ) (g : List ℕ → ℤ) (A : Parts) :
    (foldSubs (key f A) g:ℝ) = ∑ T ∈ A.powerset, (g (key f T):ℝ) := by
  generalize he : key f A = L
  induction L generalizing g A with
  | nil =>
    have hc := key_length f A
    rw [he,List.length_nil,eq_comm,card_eq_zero] at hc
    subst A
    simp [foldSubs,key]
  | cons k L ih =>
    obtain ⟨p,hp,hk⟩ := (key_mem f A k).mp (by rw [he]; exact List.mem_cons_self ..)
    have ht : key f (A.erase p) = L := by rw [key_erase f hp,he,hk,List.erase_cons_head]
    have hmin (q : ℕ) (hq : q ∈ A.erase p) : f p ≤ f q := by
      have hs := key_sorted f A
      rw [he] at hs
      rw [hk]
      exact (List.pairwise_cons.mp hs).1 _
        (by rw [←ht]; exact (key_mem _ _ _).mpr ⟨q,hq,rfl⟩)
    have hx := sum_powerset_insert (notMem_erase p A)
      (f := fun T => (g (key f T):ℝ))
    rw [insert_erase hp] at hx
    rw [foldSubs,Int.cast_add,ih g _ ht,ih _ _ ht,hx]
    congr 1
    refine sum_congr rfl fun T hT => ?_
    have hu := mem_powerset.mp hT
    rw [key_min f (fun h => notMem_erase p A (hu h)) (fun q hq => hmin _ (hu hq)),hk]

def combine (P : Bank) (L : List ℕ) : Plane where
  base := foldSubs L (fun T => (P T).base)
  slope i := foldSubs (L.erase i) (fun T => (P (bump i T)).slope i)

lemma sum_subsets_point (A : Parts) (v : Parts → ℕ → ℝ) :
    (∑ T ∈ A.powerset, ∑ p ∈ T, v T p) =
      ∑ p ∈ A, ∑ T ∈ (A.erase p).powerset, v (insert p T) p := by
  rw [sum_sigma',sum_sigma']
  apply sum_nbij' (fun x => ⟨x.2,x.1.erase x.2⟩) (fun x => ⟨insert x.1 x.2,x.1⟩)
  · rintro ⟨T,p⟩ h
    obtain ⟨ht,hp⟩ := mem_sigma.mp h
    have hu := mem_powerset.mp ht
    exact mem_sigma.mpr ⟨hu hp,mem_powerset.mpr (erase_subset_erase p hu)⟩
  · rintro ⟨p,T⟩ h
    obtain ⟨hp,ht⟩ := mem_sigma.mp h
    exact mem_sigma.mpr ⟨mem_powerset.mpr
      (insert_subset hp ((mem_powerset.mp ht).trans (erase_subset _ _))),mem_insert_self _ _⟩
  · rintro ⟨T,p⟩ h
    have hp : p ∈ T := (mem_sigma.mp h).2
    simp only [insert_erase hp]
  · rintro ⟨p,T⟩ h
    have ht : p ∉ T := fun hh => notMem_erase p A (mem_powerset.mp (mem_sigma.mp h).2 hh)
    simp only [erase_insert ht]
  · rintro ⟨T,p⟩ h
    have hp : p ∈ T := (mem_sigma.mp h).2
    simp only [insert_erase hp]

lemma combine_slope (P : Bank) (f : ℕ → ℕ) (A : Parts) {p : ℕ} (hp : p ∈ A) :
    ((combine P (key f A)).slope (f p):ℝ) =
      ∑ T ∈ (A.erase p).powerset, ((P (key f (insert p T))).slope (f p):ℝ) := by
  simp only [combine,← key_erase f hp,fold_identity]
  refine sum_congr rfl fun T hT => ?_
  rw [key_bump f (fun h => notMem_erase p A (mem_powerset.mp hT h))]

theorem combine_eval (u : UnitLen) (X : ℕ) (A : Parts) (P : Bank) :
    (combine P (profileKey u X A)).atParts u (score X) A =
      ∑ T ∈ A.powerset, (P (profileKey u X T)).atParts u (score X) T := by
  unfold Plane.atParts affine profileKey
  rw [sum_add_distrib]
  congr 1
  · exact fold_identity _ (fun T => (P T).base) A
  rw [sum_subsets_point]
  apply sum_congr rfl
  intro p hp
  simp only [delta,combine_slope P (fun p => label u (score X p)) A hp,sum_mul]

end Lift
end Profile

end Conjectures.QuadraticPrimes.MarkedCofactor

end
