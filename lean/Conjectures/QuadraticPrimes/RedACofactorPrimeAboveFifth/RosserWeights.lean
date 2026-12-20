import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Sieve

/- Alternating sieve weights on ordered prime sets. Grouping by size preserves the main term. -/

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
namespace Rosser
/-- An even stage majorizes the empty profile. An odd stage is a negated minorant. -/
def Ready (m k e : ℕ) := k < m ∧ (¬Even e → 2*k < m)

def bound (m k e : ℕ) :=
  if Even (e + (m/k - 1)) then m/k-1 else m/k-2

def tie (m k e : ℕ) := m = (bound m k e + 1)*k

instance (m k e : ℕ) : Decidable (tie m k e) := by unfold tie; infer_instance

variable {m k e u : ℕ}

lemma bracket (h : Ready m k e) (hk : 0 < k) :
    Even (e + bound m k e) ∧
    (bound m k e + 1)*k ≤ m ∧ m < (bound m k e + 3)*k := by
  have h1 : 1 ≤ m/k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using h.1.le)
  have h2 : ¬Even e → 2 ≤ m/k := fun he => (Nat.le_div_iff_mul_le hk).mpr (h.2 he).le
  rw [← Nat.le_div_iff_mul_le hk,← Nat.div_lt_iff_lt_mul hk]
  simp only [bound,Nat.even_iff] at *
  split <;> omega

lemma tie_min (h : Ready m k e) (hk : 0 < k) (ht : tie m k e) :
    2 ≤ bound m k e := by
  have hb := (bracket h hk).1
  by_contra bad
  unfold tie at ht
  rcases (show bound m k e = 0 ∨ bound m k e = 1 by omega) with he|he
  · rw [he,zero_add,one_mul] at ht
    exact h.1.ne ht.symm
  rw [he] at ht hb
  have hn : ¬Even e := by simp only [Nat.even_iff] at *; omega
  exact (h.2 hn).ne ht.symm

lemma ready_next (h : Ready m (k+1) e) (hu : u ≤ bound m (k+1) e) :
    Ready (m-u*(k+1)) k (e+u) := by
  obtain ⟨hev,hb,_⟩ := bracket h (by omega)
  have ha := Nat.mul_le_mul_right (k+1) hu
  rw [Nat.add_mul,one_mul] at hb
  refine ⟨by omega, fun hn => ?_⟩
  have hlt : u < bound m (k+1) e := lt_of_le_of_ne hu (fun hh => hn (hh.symm ▸ hev))
  have hf := Nat.mul_le_mul_right (k+1) (Nat.succ_le_of_lt hlt)
  rw [Nat.succ_mul] at hf
  omega

lemma bound_small (h : Ready m k e) (hk : 0 < k) (hu : u ≤ bound m k e) :
    u*k+k ≤ m := by
  have hb := (bracket h hk).2.1
  rw [Nat.add_mul,one_mul] at hb
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right k hu) k) hb

def blend (R u : ℕ) : ℝ :=
  1 - (if u = R then 2/((R:ℝ)+1) else 0) -
    (if u = R-1 then 2/((R:ℝ)*((R:ℝ)+1)) else 0)

def factor (m k e u : ℕ) : ℝ :=
  if tie m k e then blend (bound m k e) u else 1

lemma blend_unit {R : ℕ} (h : 2 ≤ R) (u : ℕ) : blend R u ∈ Set.Icc (0:ℝ) 1 := by
  have hr : (2:ℝ) ≤ R := by exact_mod_cast h
  have h₁ : 2/((R:ℝ)+1) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h₂ : 2/((R:ℝ)*((R:ℝ)+1)) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [blend,Set.mem_Icc]
  split_ifs <;> first | omega | constructor <;> linarith [show 0 ≤ 2/((R:ℝ)+1) by positivity,
    show 0 ≤ 2/((R:ℝ)*((R:ℝ)+1)) by positivity]

lemma factor_unit (h : Ready m k e) (hk : 0 < k) (u : ℕ) : factor m k e u ∈ Set.Icc (0:ℝ) 1 := by
  rw [factor]
  split
  · exact blend_unit (tie_min h hk ‹_›) u
  exact ⟨zero_le_one,le_rfl⟩

lemma factor_zero (h : Ready m k e) (hk : 0 < k) : factor m k e 0 = 1 := by
  rw [factor]
  split
  · have ht := tie_min h hk ‹_›
    simp [blend,show 0 ≠ bound m k e by omega,show 0 ≠ bound m k e - 1 by omega]
  rfl

end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
variable {m k e c L R : ℕ}

lemma alt (a R : ℕ) :
    (∑ i ∈ range (R+1), (-1:ℝ)^i * (Nat.choose (a+1) i:ℝ)) =
    (-1:ℝ)^R * (Nat.choose a R:ℝ) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ,ih,pow_succ,Nat.choose_succ_succ,Nat.cast_add]
    ring

lemma choose_step (a r : ℕ) :
    (Nat.choose a (r+1):ℝ)*((r:ℝ)+1) = (Nat.choose a r:ℝ)*((a:ℝ)-r) := by
  rcases le_or_gt r a with h|h
  · have hv := congrArg (fun u : ℕ => (u:ℝ)) (Nat.choose_succ_right_eq a r)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub h] using hv
  simp [Nat.choose_eq_zero_of_lt h,Nat.choose_eq_zero_of_lt (show a < r+1 by omega)]

def adjust (a R : ℕ) : ℝ :=
  (Nat.choose a R:ℝ) - 2/((R:ℝ)+1)*Nat.choose (a+1) R +
  2/((R:ℝ)*((R:ℝ)+1))*Nat.choose (a+1) (R-1)

lemma adjust_eq (a : ℕ) (h : 2 ≤ R) :
    adjust a R = (Nat.choose a (R-2):ℝ)*((a:ℝ)+1-R)*((a:ℝ)-R) /
      ((R:ℝ)*((R:ℝ)+1)) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' h
  have h₁ := choose_step a (r+1)
  have h₂ := choose_step a r
  rw [adjust,Nat.add_sub_cancel,Nat.add_sub_assoc (by norm_num : 1 ≤ 2)]
  simp only [show (2:ℕ)-1=1 by decide,Nat.choose_succ_succ]
  push_cast at *
  field_simp
  linear_combination ((r:ℝ)+1)*h₁ + ((a:ℝ)-r-3)*h₂

def oneMask (m k e c : ℕ) : ℝ :=
  ∑ i ∈ range (bound m k e + 1), factor m k e i * c.choose i * (-1:ℝ)^(e+i)

lemma oneMask_eq (h : Ready m k e) (hk : 0 < k) (a : ℕ) :
    oneMask m k e (a+1) =
      if tie m k e then adjust a (bound m k e) else (Nat.choose a (bound m k e):ℝ) := by
  let R := bound m k e
  have hsig : (-1:ℝ)^(e+R)=1 := (bracket h hk).1.neg_one_pow
  have hh : (∑ i ∈ range (R+1), ((a+1).choose i:ℝ)*(-1:ℝ)^(e+i)) = (a.choose R:ℝ) := by
    trans (-1:ℝ)^e * ∑ i ∈ range (R+1), (-1:ℝ)^i * (Nat.choose (a+1) i:ℝ)
    · rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      rw [pow_add]
      ring
    rw [alt,←mul_assoc,←pow_add,hsig,one_mul]
  rw [oneMask]
  split
  next ht =>
    have hr : 2 ≤ R := tie_min h hk ht
    have hm : (-1:ℝ)^(e+(R-1)) = -1 := by
      rw [show e+R=e+(R-1)+1 by omega,pow_succ] at hsig
      linarith
    dsimp [R] at hh hsig hm
    simp only [factor,ite_eq_left ht,blend,sub_mul,ite_mul,zero_mul,one_mul,sum_sub_distrib,
      sum_ite_eq',mem_range,show bound m k e < bound m k e+1 by omega,
      show bound m k e-1 < bound m k e+1 by omega,ite_true,hh,hm,hsig]
    unfold adjust
    ring
  next ht => simpa only [factor,ite_eq_right ht,one_mul] using hh

lemma oneMask_nn (h : Ready m k e) (hk : 0 < k) (hc : c ≠ 0) : 0 ≤ oneMask m k e c := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
  rw [oneMask_eq h hk]
  split
  next ht =>
    rw [adjust_eq a (tie_min h hk ht),mul_assoc _ ((a:ℝ)+1-_) _]
    apply div_nonneg _ (by positivity)
    apply mul_nonneg (by positivity)
    rcases lt_or_ge a (bound m k e) with ha|ha
    · have hx : (a:ℝ)+1 ≤ bound m k e := by exact_mod_cast ha
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have hx : (bound m k e:ℝ) ≤ a := by exact_mod_cast ha
    exact mul_nonneg (by linarith) (by linarith)
  positivity

end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
variable {m k e c L : ℕ}

theorem oneMask_zero (h : Ready m k e) (hk : 0 < k) (hc : c ≠ 0)
    (hsize : c*k + L*(k+1) ≤ m) (hem : L = 0 → c*k = m)
    (hp : ¬Even (e+c+L)) : oneMask m k e c = 0 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
  obtain ⟨he,hlo,hhi⟩ := bracket h hk
  have hd : (a+1+L)*k + L ≤ m := by
    simpa only [Nat.succ_eq_add_one,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.add_assoc] using hsize
  have hu : a+1+L < bound m k e + 3 :=
    (Nat.mul_lt_mul_right hk).mp (by omega)
  rw [Nat.even_iff] at he hp
  rw [oneMask_eq h hk]
  by_cases hl : L = 0
  · have hm := hem hl
    have heq : bound m k e + 1 ≤ a+1 :=
      (Nat.mul_le_mul_right_iff hk).mp (hlo.trans_eq hm.symm)
    have ha : a = bound m k e := by omega
    have ht : tie m k e := by unfold tie; rw [←ha,hm]
    rw [ite_eq_left ht,adjust_eq _ (tie_min h hk ht),ha]
    simp
  split
  next ht =>
    have hb : a+1+L < bound m k e+1 :=
      (Nat.mul_lt_mul_right hk).mp (by unfold tie at ht; omega)
    rw [adjust_eq _ (tie_min h hk ht), Nat.choose_eq_zero_of_lt
      (show a < bound m k e-2 by omega)]
    simp
  rw [Nat.choose_eq_zero_of_lt (show a < bound m k e by omega),Nat.cast_zero]

abbrev Row := ℕ → ℕ

def loadRow (a : ℕ → ℕ) (n : Row) (k : ℕ) := ∑ i ∈ range k, n (i+1)*a (i+1)
def count (n : Row) (k : ℕ) := loadRow (fun _ => 1) n k
def sizeRow (n : Row) (k : ℕ) := loadRow id n k

@[simp] lemma count_zero (n : Row) : count n 0 = 0 := by simp [count,loadRow]
@[simp] lemma count_next (n : Row) (k : ℕ) : count n (k+1) = count n k + n (k+1) := by
  simp [count,loadRow,sum_range_succ]
@[simp] lemma size_zero (n : Row) : sizeRow n 0 = 0 := by simp [sizeRow,loadRow]
@[simp] lemma size_next (n : Row) (k : ℕ) :
    sizeRow n (k+1) = sizeRow n k + n (k+1)*(k+1) := by simp [sizeRow,loadRow,sum_range_succ]

lemma size_iff (n : Row) (k : ℕ) : sizeRow n k = 0 ↔ count n k = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

def weigh (n : Row) : ℕ → ℕ → ℕ → ℝ
  | _,0,e => (-1:ℝ)^e
  | m,k+1,e =>
    ∑ i ∈ range (bound m (k+1) e + 1), factor m (k+1) e i * (n (k+1)).choose i *
      weigh n (m-i*(k+1)) k (e+i)

lemma weigh_last (n : Row) (hc : count n k = 0) (h : Ready m (k+1) e) :
    weigh n m (k+1) e = oneMask m (k+1) e (n (k+1)) := by
  suffices ∀ m e, Ready m k e → weigh n m k e = (-1:ℝ)^e by
    rw [weigh,oneMask]
    exact sum_congr rfl fun i hi => congrArg (_*·) (this _ _
      (ready_next h (Nat.lt_succ_iff.mp (mem_range.mp hi))))
  clear h
  induction k with
  | zero => exact fun _ _ _ => rfl
  | succ k ih =>
    intro m e h
    rw [count_next,Nat.add_eq_zero_iff] at hc
    rw [weigh,sum_eq_single_of_mem 0 (by simp)]
    · have hi := ready_next h (Nat.zero_le _)
      simp only [Nat.zero_mul,Nat.sub_zero,Nat.add_zero] at hi
      simp [hc.2, factor_zero h (by omega),ih hc.1 m e hi]
    intro i _ hi
    rw [hc.2,Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]
    simp

theorem weigh_nn (n : Row) (hc : count n k ≠ 0) (h : Ready m k e) :
    0 ≤ weigh n m k e := by
  induction k generalizing m e with
  | zero => simp at hc
  | succ k ih =>
    by_cases hl : count n k = 0
    · rw [weigh_last n hl h]
      apply oneMask_nn h (by omega)
      simpa [hl] using hc
    rw [weigh]
    apply sum_nonneg
    intro i hi
    exact mul_nonneg (mul_nonneg (factor_unit h (by omega) i).1 (by positivity))
      (ih hl (ready_next h (Nat.lt_succ_iff.mp (mem_range.mp hi))))

theorem weigh_empty (n : Row) (hc : count n k = 0) (h : Ready m k e) :
    weigh n m k e = (-1:ℝ)^e := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [count_next,Nat.add_eq_zero_iff] at hc
    rw [weigh_last n hc.1 h,oneMask,hc.2,sum_eq_single_of_mem 0 (by simp)]
    · simp [factor_zero h (by omega)]
    intro i _ hi
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]


theorem weigh_zero (n : Row) (h : Ready m k e)
    (hc : count n k ≠ 0)
    (hsize : sizeRow n k + L*(k+1) ≤ m)
    (hem : L = 0 → sizeRow n k = m)
    (hp : ¬Even (e+count n k+L)) : weigh n m k e = 0 := by
  induction k generalizing m e L with
  | zero => simp at hc
  | succ k ih =>
    rw [count_next] at hc hp
    rw [size_next] at hsize hem
    by_cases hh : count n k = 0
    · have hz := (size_iff n k).mpr hh
      rw [hh,zero_add] at hc hp
      rw [hz,zero_add] at hsize hem
      rw [weigh_last n hh h]
      exact oneMask_zero h (by omega) hc (by nlinarith) hem hp
    rw [weigh]
    apply sum_eq_zero
    intro i hi
    by_cases hs : n (k+1) < i
    · rw [Nat.choose_eq_zero_of_lt hs]
      simp
    let R := n (k+1)-i
    have hR : R+i=n (k+1) := Nat.sub_add_cancel (le_of_not_gt hs)
    have hs' := ready_next h (Nat.lt_succ_iff.mp (mem_range.mp hi))
    have ha : sizeRow n k + (L+R)*(k+1) ≤ m-i*(k+1) := by
      rw [←hR,Nat.add_mul] at hsize
      rw [Nat.add_mul, Nat.le_sub_iff_add_le (by omega)]
      nlinarith
    have hb : L+R=0 → sizeRow n k = m-i*(k+1) := by
      intro hz
      have hv := hem (by omega)
      rw [show n (k+1)=i by omega] at hv
      omega
    have hp' : ¬Even (e+i+count n k+(L+R)) := by
      rw [show e+i+count n k+(L+R) = e + (count n k + n (k+1)) + L by omega]
      exact hp
    rw [ih hs' hh ha hb hp',mul_zero]

end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
variable {n t : Row} {m k i : ℕ}

def Bounded (k : ℕ) (n : Row) := ∀ i, n i ≠ 0 → 1 ≤ i ∧ i ≤ k

lemma Bounded.out (h : Bounded k n) (hi : ¬(1 ≤ i ∧ i ≤ k)) : n i = 0 :=
  by_contra fun hn => hi (h i hn)

lemma Bounded.add (hn : Bounded k n) (ht : Bounded k t) : Bounded k (n+t) := by
  intro i hi
  by_contra h
  exact hi (by rw [Pi.add_apply,hn.out h,ht.out h,zero_add])

lemma Bounded.sub (hn : Bounded k n) (t : Row) : Bounded k (n-t) := by
  intro i hi
  by_contra h
  exact hi (by simp [hn.out h])

lemma size_le (n : Row) (hi : i ≤ k) : n i * i ≤ sizeRow n k := by
  cases i with
  | zero => simp
  | succ i =>
    exact single_le_sum (f := fun t => n (t+1)*(t+1)) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr hi)

lemma Bounded.le_size (h : Bounded k n) (i : ℕ) : n i ≤ sizeRow n k := by
  by_cases hi : n i = 0
  · simp [hi]
  obtain ⟨h₁,h₂⟩ := h i hi
  exact le_trans (Nat.le_mul_of_pos_right _ h₁) (size_le n h₂)

@[simp] lemma sizeRow_add (n t : Row) (k : ℕ) :
    sizeRow (n+t) k = sizeRow n k + sizeRow t k := by
  simp [sizeRow,loadRow,add_mul,sum_add_distrib]

@[simp] lemma count_add (n t : Row) (k : ℕ) :
    count (n+t) k = count n k + count t k := by simp [count,loadRow,sum_add_distrib]

@[simp] lemma sizeRow_zero (k : ℕ) : sizeRow 0 k = 0 := by simp [sizeRow,loadRow]
@[simp] lemma count_row_zero (k : ℕ) : count 0 k = 0 := by simp [count,loadRow]
@[simp] lemma bounded_zero (k : ℕ) : Bounded k 0 := by simp [Bounded]

lemma row_finite (k m : ℕ) : Set.Finite {n : Row | Bounded k n ∧ sizeRow n k = m} := by
  let f : Row → Fin k → Fin (m+1) :=
    fun n i => ⟨min (n (i.val+1)) m, by omega⟩
  refine Set.Finite.of_injOn (f := f) (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
  intro a ha b hb h
  obtain ⟨ha,ha'⟩ := ha
  obtain ⟨hb,hb'⟩ := hb
  funext i
  by_cases hi : 1 ≤ i ∧ i ≤ k
  · have hv := congrArg Fin.val (congrFun h ⟨i-1,by omega⟩)
    have hx : a i ≤ m := (ha.le_size i).trans_eq ha'
    have hy : b i ≤ m := (hb.le_size i).trans_eq hb'
    simpa [f,Nat.sub_add_cancel hi.1,min_eq_left hx,min_eq_left hy] using hv
  rw [ha.out hi,hb.out hi]

def shell (k m : ℕ) : Finset Row := (row_finite k m).toFinset

lemma mem_shell : n ∈ shell k m ↔ Bounded k n ∧ sizeRow n k = m :=
  Set.Finite.mem_toFinset _

@[simp] lemma shell_zero (k : ℕ) : shell k 0 = {0} := by
  ext n
  rw [mem_shell,mem_singleton]
  constructor
  · rintro ⟨h,hz⟩
    funext i
    exact Nat.eq_zero_of_le_zero ((h.le_size i).trans_eq hz)
  rintro rfl
  simp

def chooseRow (k : ℕ) (n t : Row) : ℝ :=
  ∏ i ∈ range k, ((n (i+1)).choose (t (i+1)):ℝ)

def atomVal (k r : ℕ) : ℝ := 1 / ((k:ℝ)^r * (r.factorial:ℝ))

def measure (k : ℕ) (n : Row) : ℝ := ∏ i ∈ range k, atomVal (i+1) (n (i+1))

@[simp] lemma measure_zero (k : ℕ) : measure k 0 = 1 := by simp [measure,atomVal]

lemma measure_pos (k : ℕ) (n : Row) : 0 < measure k n := by
  apply prod_pos
  intro i _
  unfold atomVal
  positivity

lemma atomVal_choose (hk : 0 < k) (r s : ℕ) :
    atomVal k (r+s) * ((r+s).choose s:ℝ) = atomVal k s * atomVal k r := by
  have hc := Nat.choose_mul_factorial_mul_factorial (show s ≤ r+s by omega)
  rw [Nat.add_sub_cancel] at hc
  have he : ((r+s).choose s:ℝ)*s.factorial*r.factorial = (↑(r+s).factorial:ℝ) := by
    exact_mod_cast hc
  unfold atomVal
  rw [pow_add]
  field_simp
  linear_combination he

lemma measure_choose (n t : Row) (k : ℕ) :
    measure k (n+t) * chooseRow k (n+t) t = measure k t * measure k n := by
  unfold measure chooseRow
  rw [←prod_mul_distrib,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  exact atomVal_choose (by omega : 0 < i+1) (n (i+1)) (t (i+1))

lemma chooseRow_zero (ht : Bounded k t) (hn : ¬t ≤ n) : chooseRow k n t = 0 := by
  change ¬(∀ i, t i ≤ n i) at hn
  obtain ⟨i,hee⟩ := not_forall.mp hn
  have hi := ht i (by omega)
  cases i with
  | zero => omega
  | succ i =>
    unfold chooseRow
    exact prod_eq_zero (mem_range.mpr hi.2) (by rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hee),Nat.cast_zero])

theorem shift (ht : Bounded k t) (hm : sizeRow t k ≤ m) (f : Row → ℝ) :
    (∑ n ∈ shell k m, measure k n * chooseRow k n t * f n) =
    measure k t * ∑ v ∈ shell k (m - sizeRow t k), measure k v * f (v+t) := by
  rw [← sum_filter_of_ne (p := fun n => t ≤ n) (by
    intro n _ hn
    by_contra h
    simp [chooseRow_zero ht h] at hn),Finset.mul_sum]
  symm
  apply sum_bij (fun v _ => v+t)
  · intro v hv
    obtain ⟨hv,hv'⟩ := mem_shell.mp hv
    rw [mem_filter,mem_shell,sizeRow_add,hv',Nat.sub_add_cancel hm]
    exact ⟨⟨hv.add ht,rfl⟩,le_add_self⟩
  · intro a _ b _ h
    exact add_right_cancel h
  · intro b hb
    obtain ⟨hb,hh⟩ := mem_filter.mp hb
    obtain ⟨hb,hb'⟩ := mem_shell.mp hb
    have he : b-t+t = b := tsub_add_cancel_of_le hh
    have hu := congrArg (fun a => sizeRow a k) he
    rw [sizeRow_add,hb'] at hu
    exact ⟨b-t,mem_shell.mpr ⟨hb.sub t,by omega⟩,he⟩
  intro v hv
  rw [measure_choose,mul_assoc]

end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
variable {n t : Row} {m k i : ℕ}

def atomRow (i : ℕ) : Row := fun j => if j = i then 1 else 0

lemma atom_bounded (hi : i < k) : Bounded k (atomRow (i+1)) := by
  intro j h
  unfold atomRow at h
  split at h <;> omega

lemma atom_size (hi : i < k) : sizeRow (atomRow (i+1)) k = i+1 := by
  simp [sizeRow,loadRow,atomRow,ite_mul,hi]

lemma atom_count (hi : i < k) : count (atomRow (i+1)) k = 1 := by
  simp [count,loadRow,atomRow,hi]

lemma atom_measure (hi : i < k) : measure k (atomRow (i+1)) = 1 / ((i:ℝ)+1) := by
  unfold measure
  rw [prod_eq_single_of_mem i (mem_range.mpr hi)]
  · simp [atomVal,atomRow]
  intro j _ hj
  simp [atomVal,atomRow,hj]

lemma atom_select (hi : i < k) (n : Row) :
    chooseRow k n (atomRow (i+1)) = (n (i+1):ℝ) := by
  unfold chooseRow
  rw [prod_eq_single_of_mem i (mem_range.mpr hi)]
  · simp [atomRow]
  intro j _ hj
  simp [atomRow,hj]

def gen (k m : ℕ) (z : ℝ) := ∑ n ∈ shell k m, measure k n * z^count n k

@[simp] lemma gen_zero (k : ℕ) (z : ℝ) : gen k 0 z = 1 := by simp [gen]

lemma moment (ht : Bounded k t) (hmt : sizeRow t k ≤ m) (z : ℝ) :
    (∑ n ∈ shell k m, measure k n * chooseRow k n t * z^count n k) =
      measure k t * z^count t k * gen k (m-sizeRow t k) z := by
  rw [shift ht hmt (fun n => z^count n k),gen,mul_assoc]
  simp_rw [count_add,pow_add]
  congr 1
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro n _
  ring

lemma gen_atom (hi : i < k) (him : i < m) (z : ℝ) :
    (∑ n ∈ shell k m, measure k n * z^count n k * ((n (i+1):ℝ)*((i:ℝ)+1))) =
      z * gen k (m-(i+1)) z := by
  have he := moment (m := m) (atom_bounded hi) (by rw [atom_size hi]; omega) z
  rw [atom_measure hi,atom_count hi,atom_size hi,pow_one] at he
  simp_rw [atom_select hi] at he
  trans (∑ n ∈ shell k m, measure k n * (n (i+1):ℝ) * z^count n k) *((i:ℝ)+1)
  · rw [sum_mul]
    apply sum_congr rfl
    intro n _
    ring
  rw [he]
  field_simp

lemma gen_rec (hm : m ≤ k) (z : ℝ) :
    (m:ℝ) * gen k m z = z * ∑ i ∈ range m, gen k i z := by
  have he : ∀ n ∈ shell k m, (m:ℝ) =
      ∑ i ∈ range m, ((n (i+1):ℝ)*((i:ℝ)+1)) := by
    intro n hn
    have hs := (mem_shell.mp hn).2
    have h0 : (m:ℝ) = ∑ i ∈ range k, ((n (i+1):ℝ)*((i:ℝ)+1)) := by
      simpa [sizeRow,loadRow] using (congrArg (fun u : ℕ => (u:ℝ)) hs).symm
    rw [h0]
    symm
    apply sum_subset (range_mono hm)
    intro i hi hi'
    rw [mem_range] at hi hi'
    have huv := size_le n (show i+1 ≤ k by omega)
    have ha : n (i+1) = 0 := by
      by_contra hh
      have hz := Nat.le_mul_of_pos_left (i+1) (by omega : 0 < n (i+1))
      omega
    simp [ha]
  calc
    _ = ∑ n ∈ shell k m, ∑ i ∈ range m,
        measure k n * z^count n k * ((n (i+1):ℝ)*((i:ℝ)+1)) := by
      rw [gen,mul_comm,sum_mul]
      apply sum_congr rfl
      intro n hn
      rw [he n hn,Finset.mul_sum]
    _ = ∑ i ∈ range m, z * gen k (m-(i+1)) z := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      have hin := mem_range.mp hi
      exact gen_atom (by omega) hin z
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      simpa only [Nat.sub_sub,add_comm] using sum_range_reflect (fun i => gen k i z) m

lemma gen_one (hm : m ≤ k) : gen k m 1 = 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m = 0
    · simp [h]
    have he := gen_rec hm 1
    have hs : ∑ i ∈ range m, gen k i 1 = m := by
      trans ∑ _i ∈ range m, (1:ℝ)
      · exact sum_congr rfl fun i hi => ih i (mem_range.mp hi) (le_trans (mem_range.mp hi).le hm)
      simp
    apply mul_left_cancel₀ (show (m:ℝ) ≠ 0 by exact_mod_cast h)
    rw [he,hs,one_mul,mul_one]

lemma gen_neg_one (hm : m ≤ k) :
    gen k m (-1) = if m = 0 then 1 else if m = 1 then -1 else 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m = 0
    · simp [h]
    have he := gen_rec hm (-1)
    have hs : ∑ i ∈ range m, gen k i (-1) =
        (1:ℝ) + (if 1 < m then -1 else 0) := by
      trans ∑ i ∈ range m, ((if i = 0 then (1:ℝ) else 0) + (if i=1 then -1 else 0))
      · apply sum_congr rfl
        intro i hi
        rw [ih i (mem_range.mp hi) (le_trans (mem_range.mp hi).le hm)]
        split_ifs <;> first | omega | norm_num
      rw [sum_add_distrib,sum_ite_eq',sum_ite_eq']
      simp [Nat.pos_of_ne_zero h]
    rw [hs] at he
    apply mul_left_cancel₀ (show (m:ℝ) ≠ 0 by exact_mod_cast h)
    rw [he]
    split_ifs <;> first | omega | subst m; norm_num | ring

end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
variable {m k e n a b i : ℕ} {t : Row}

def pile (k i : ℕ) : Row := fun j => if j = k then i else 0

lemma size_pile (k i : ℕ) : sizeRow (pile (k+1) i) (k+1) = i*(k+1) := by
  simp [sizeRow,loadRow,pile,ite_mul]

lemma count_pile (k i : ℕ) : count (pile (k+1) i) (k+1) = i := by
  simp [count,loadRow,pile]

lemma pile_add (k i j : ℕ) : pile k i + pile k j = pile k (i+j) := by
  funext u
  by_cases h : u=k <;> simp [h,pile]

lemma Bounded.plus (h : Bounded k t) (i : ℕ) : Bounded (k+1) (t + pile (k+1) i) := by
  apply Bounded.add
  · intro j hj
    have := h j hj
    omega
  intro j hj
  unfold pile at hj
  split at hj <;> omega

lemma Bounded.last (h : Bounded k t) : t (k+1) = 0 := h.out (by omega)

lemma size_plus (h : Bounded k t) (i : ℕ) :
    sizeRow (t + pile (k+1) i) (k+1) = sizeRow t k + i*(k+1) := by
  rw [sizeRow_add,size_next,size_pile,h.last,zero_mul,add_zero]

lemma count_plus (h : Bounded k t) (i : ℕ) :
    count (t + pile (k+1) i) (k+1) = count t k + i := by
  rw [count_add,count_next,count_pile,h.last,add_zero]

def Fits (k m : ℕ) (t : Row) :=
  ∀ a b : ℕ, m ≤ a+b → ∃ u v : Row, t = u+v ∧ sizeRow u k ≤ a ∧ sizeRow v k ≤ b

lemma divide (h : (i+1)*k ≤ a+b) (hk : 0 < k) :
    ∃ r s : ℕ, i = r+s ∧ r*k ≤ a ∧ s*k ≤ b := by
  by_cases ha : i*k ≤ a
  · exact ⟨i,0,by omega,ha,by simp⟩
  have hlt := (Nat.div_lt_iff_lt_mul hk).mpr (lt_of_not_ge ha)
  refine ⟨a/k,i-a/k,by omega,Nat.div_mul_le_self _ _,?_⟩
  have hv := Nat.lt_mul_div_succ a hk
  rw [mul_comm k (a/k+1),Nat.succ_mul] at hv
  rw [Nat.succ_mul] at h
  rw [Nat.sub_mul]
  omega

lemma Fits.plus (ht : Bounded k t) (hf : Fits k (m-i*(k+1)) t)
    (hm : (i+1)*(k+1) ≤ m) : Fits (k+1) m (t+pile (k+1) i) := by
  intro a b hab
  obtain ⟨r,s,he,hr,hs⟩ := divide (hm.trans hab) (by omega)
  have hq : m-i*(k+1) ≤ a-r*(k+1) + (b-s*(k+1)) := by
    rw [he,Nat.add_mul]
    omega
  obtain ⟨u,v,hv,hu',hv'⟩ := hf _ _ hq
  have hz := ht.last
  rw [hv,Pi.add_apply,Nat.add_eq_zero_iff] at hz
  refine ⟨u+pile (k+1) r,v+pile (k+1) s,?_,?_,?_⟩
  · rw [hv,he,←pile_add]
    abel
  · rw [sizeRow_add,size_next,size_pile,hz.1,zero_mul,add_zero]
    omega
  rw [sizeRow_add,size_next,size_pile,hz.2,zero_mul,add_zero]
  omega

structure Good (m k e : ℕ) (t : Row) : Prop where
  bounded : Bounded k t
  small : sizeRow t k < m
  parity : ¬Even (e+count t k) → sizeRow t k+1 < m
  fits : Fits k m t

lemma good_zero (h : Ready m 0 e) (ha : m=1 → Even e) : Good m 0 e 0 := by
  refine ⟨bounded_zero _,by simpa using h.1,?_,?_⟩
  · intro hn
    simp only [count_row_zero,add_zero,sizeRow_zero,zero_add] at hn ⊢
    have h0 := h.1
    by_contra! hbad
    exact hn (ha (by omega))
  intro a b _
  exact ⟨0,0,by simp⟩

lemma Good.plus (h : Good (m-i*(k+1)) k (e+i) t) (hr : Ready m (k+1) e)
    (hi : i ≤ bound m (k+1) e) :
    Good m (k+1) e (t+pile (k+1) i) := by
  refine ⟨h.bounded.plus i,?_,?_,h.fits.plus h.bounded ?_⟩
  · rw [size_plus h.bounded]
    have := h.small
    omega
  · rw [size_plus h.bounded,count_plus h.bounded]
    intro hp
    have := h.parity (by rwa [show e+i+count t k = e+(count t k+i) by omega])
    omega
  rw [Nat.succ_mul]
  exact bound_small hr (by omega) hi

lemma odd_reserve (hr : Ready m (k+1) e)
    (hi : i ≤ bound m (k+1) e) (hm : m-i*(k+1)=1) : Even (e+i) := by
  obtain ⟨h,hb,_⟩ := bracket hr (by omega)
  have he : i = bound m (k+1) e := by
    by_contra hn
    have hw := Nat.mul_le_mul_right (k+1) (show i+1 ≤ bound m (k+1) e by omega)
    rw [Nat.succ_mul] at hw hb
    omega
  rwa [he]

end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
variable {m k e : ℕ} {t : Row}

def stencil : ℕ → ℕ → ℕ → (Row → ℝ) → ℝ
  | _,0,e,g => (-1:ℝ)^e * g 0
  | m,k+1,e,g =>
      ∑ i ∈ range (bound m (k+1) e + 1), factor m (k+1) e i *
        stencil (m-i*(k+1)) k (e+i) (fun t => g (t+pile (k+1) i))

lemma stencil_mul (m k e : ℕ) (g : Row → ℝ) (a : ℝ) :
    stencil m k e (fun t => a*g t) = a*stencil m k e g := by
  induction k generalizing m e g with
  | zero => rw [stencil,stencil]; ring
  | succ k ih =>
    rw [stencil,stencil,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [ih _ _ (fun t => g (t+pile (k+1) i))]
    ring

lemma stencil_sub (m k e : ℕ) (f g : Row → ℝ) :
    stencil m k e (fun t => f t - g t) = stencil m k e f - stencil m k e g := by
  induction k generalizing m e f g with
  | zero => rw [stencil,stencil,stencil]; ring
  | succ k ih =>
    rw [stencil,stencil,stencil,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [ih _ _ (fun t => f (t+pile (k+1) i)) (fun t => g (t+pile (k+1) i)),mul_sub]

lemma stencil_sum {ι : Type} (m k e : ℕ) (A : Finset ι) (f : ι → Row → ℝ) :
    stencil m k e (fun t => ∑ i ∈ A, f i t) = ∑ i ∈ A, stencil m k e (f i) := by
  induction k generalizing m e f with
  | zero => simp only [stencil,Finset.mul_sum]
  | succ k ih =>
    rw [stencil]
    simp_rw [show ∀ q, stencil m (k+1) e (f q) =
      ∑ i ∈ range (bound m (k+1) e + 1), factor m (k+1) e i *
        stencil (m-i*(k+1)) k (e+i) (fun t => f q (t+pile (k+1) i)) from fun q => by rw [stencil]]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [ih _ _ (fun q t => f q (t+pile (k+1) i)),Finset.mul_sum]

lemma stencil_le (hr : Ready m k e) (ha : m=1 → Even e) (f g : Row → ℝ)
    (h : ∀ t, Good m k e t →
      (-1:ℝ)^(e+count t k) * f t ≤ (-1:ℝ)^(e+count t k) * g t) :
    stencil m k e f ≤ stencil m k e g := by
  induction k generalizing m e f g with
  | zero => simpa only [count_zero,add_zero,stencil] using h 0 (good_zero hr ha)
  | succ k ih =>
    rw [stencil,stencil]
    apply sum_le_sum
    intro i hi
    have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
    apply mul_le_mul_of_nonneg_left _ (factor_unit hr (by omega) i).1
    apply ih (ready_next hr hi') (odd_reserve hr hi')
    intro t ht
    have he := h _ (ht.plus hr hi')
    rwa [count_plus ht.bounded,show e+(count t k+i)=e+i+count t k by omega] at he

lemma stencil_congr (hr : Ready m k e) (ha : m=1 → Even e) {f g : Row → ℝ}
    (h : ∀ t, Good m k e t → f t = g t) :
    stencil m k e f = stencil m k e g :=
  le_antisymm (stencil_le hr ha f g fun t ht => le_of_eq (by rw [h t ht]))
    (stencil_le hr ha g f fun t ht => le_of_eq (by rw [h t ht]))

lemma choose_plus (ht : Bounded k t) (n : Row) (j : ℕ) :
    chooseRow (k+1) n (t+pile (k+1) j) =
    ((n (k+1)).choose j:ℝ) * chooseRow k n t := by
  unfold chooseRow
  rw [prod_range_succ,mul_comm]
  simp only [Pi.add_apply,pile,ite_true,ht.last,zero_add]
  congr 1
  apply prod_congr rfl
  intro i hi
  have hh := mem_range.mp hi
  simp [show i ≠ k by omega]

lemma stencil_eval (hr : Ready m k e) (ha : m=1 → Even e) (n : Row) :
    stencil m k e (chooseRow k n) = weigh n m k e := by
  induction k generalizing m e with
  | zero => simp [stencil,weigh,chooseRow]
  | succ k ih =>
    rw [stencil,weigh]
    apply sum_congr rfl
    intro i hi
    have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hh := ready_next hr hi'
    have ho := odd_reserve hr hi'
    rw [stencil_congr hh ho (g := fun t => ((n (k+1)).choose i:ℝ)*chooseRow k n t)
      (fun t ht => choose_plus ht.bounded n i)]
    rw [stencil_mul,ih hh ho,mul_assoc]

end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
variable {k m : ℕ} {n t : Row}

def oddPart (k : ℕ) (n : Row) :=
  measure (k+1) n * (1-(-1:ℝ)^count n (k+1))

def parityMean (k : ℕ) (t : Row) :=
  ∑ n ∈ shell (k+1) (k+1), oddPart k n * chooseRow k n t

theorem parity_formula (ht : Good (k+1) k 0 t) :
    parityMean k t = measure k t -
      measure k t * (-1:ℝ)^count t k * (if sizeRow t k = k then -1 else 0) := by
  have hb : Bounded (k+1) t := by
    intro i hi
    have hh := ht.bounded i hi
    omega
  have hq : sizeRow t (k+1) ≤ k+1 := by
    rw [size_next,ht.bounded.last,zero_mul,add_zero]
    exact ht.small.le
  have hc : ∀ n, chooseRow (k+1) n t = chooseRow k n t := fun n => by
    simp [chooseRow,prod_range_succ,ht.bounded.last]
  have hm : measure (k+1) t = measure k t := by
    simp [measure,prod_range_succ,ht.bounded.last,atomVal]
  have he (n : Row) : oddPart k n * chooseRow k n t =
      measure (k+1) n * chooseRow (k+1) n t * (1:ℝ)^count n (k+1) -
      measure (k+1) n * chooseRow (k+1) n t * (-1:ℝ)^count n (k+1) := by
    rw [oddPart,hc]
    ring
  have hlt := ht.small
  rw [parityMean]
  simp_rw [he]
  rw [sum_sub_distrib,moment hb hq,moment hb hq,gen_one (by omega),gen_neg_one (by omega),hm,
      size_next,count_next,ht.bounded.last,zero_mul,add_zero,add_zero,one_pow,mul_one,mul_one,
      ite_eq_right (show k+1-sizeRow t k ≠ 0 by omega)]
  simp only [show (k+1-sizeRow t k=1) = (sizeRow t k = k) by exact propext (by omega)]

lemma parity_bound (ht : Good (k+1) k 0 t) :
    (-1:ℝ)^(0+count t k) * measure k t ≤ (-1:ℝ)^(0+count t k) * parityMean k t := by
  rw [parity_formula ht,zero_add]
  split
  next hs =>
    have he : Even (0+count t k) := by
      by_contra h
      have hh := ht.parity h
      omega
    rw [zero_add] at he
    rw [he.neg_one_pow]
    linarith [measure_pos k t]
  simp

lemma shell_cases (hn : n ∈ shell (k+1) (k+1)) :
    n = atomRow (k+1) ∨ (n (k+1)=0 ∧ sizeRow n k = k+1) := by
  obtain ⟨hn,hs⟩ := mem_shell.mp hn
  rw [size_next] at hs
  by_cases h : n (k+1)=0
  · right; refine ⟨h,?_⟩; simpa [h] using hs
  left
  have hu : n (k+1)=1 := by
    have hp : 1 ≤ n (k+1) := by omega
    nlinarith
  rw [hu,one_mul] at hs
  have hz : sizeRow n k=0 := by omega
  funext i
  by_cases hi : i=k+1
  · simp [atomRow,hi,hu]
  simp only [atomRow,ite_eq_right hi]
  by_contra hh
  have hr := hn i hh
  have hf := size_le n (show i ≤ k by omega)
  have := Nat.mul_pos (Nat.pos_of_ne_zero hh) hr.1
  omega

lemma ready_top (k : ℕ) : Ready (k+1) k 0 := ⟨by omega,by simp⟩

theorem odd_vanish (hn : n ∈ shell (k+1) (k+1)) (hne : n ≠ atomRow (k+1)) :
    oddPart k n * weigh n (k+1) k 0 = 0 := by
  obtain ⟨hz,hs⟩ := (shell_cases hn).resolve_left hne
  by_cases he : Even (count n (k+1))
  · rw [oddPart,he.neg_one_pow,sub_self,mul_zero,zero_mul]
  rw [count_next,hz,add_zero] at he
  have hc : count n k ≠ 0 := by
    intro hv
    have hz' := (size_iff _ _).mpr hv
    omega
  rw [weigh_zero (L := 0) n (ready_top k) hc (by simp [hs]) (fun _ => hs) (by simpa using he),mul_zero]

theorem parity_total (k : ℕ) : stencil (k+1) k 0 (parityMean k) = 2/((k:ℝ)+1) := by
  have ha : atomRow (k+1) ∈ shell (k+1) (k+1) :=
    mem_shell.mpr ⟨atom_bounded (by omega),atom_size (by omega)⟩
  have hb : count (atomRow (k+1)) k = 0 := by
    have hh := atom_count (show k < k+1 by omega)
    rw [count_next] at hh
    simpa [atomRow] using hh
  unfold parityMean
  rw [stencil_sum (f := fun n t => oddPart k n * chooseRow k n t)]
  simp_rw [stencil_mul,stencil_eval (ready_top k) (by simp)]
  rw [sum_eq_single_of_mem _ ha (fun n hn hne => odd_vanish hn hne),
    weigh_empty _ hb (ready_top k),oddPart,atom_measure (by omega),atom_count (by omega)]
  ring

/-- Upper sieve with support admitting every split of its degree budget. -/
theorem sharp (k : ℕ) : stencil (k+1) k 0 (measure k) ≤ 2/((k:ℝ)+1) := by
  rw [←parity_total]
  exact stencil_le (ready_top k) (by simp) _ _ fun _ ht => parity_bound ht

end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
variable {m k e i : ℕ}

lemma atom_sum (_hi : 0 < i) : HasSum (atomVal i) (Real.exp (1/(i:ℝ))) := by
  have hh := NormedSpace.expSeries_div_hasSum_exp (1/(i:ℝ))
  rw [Real.exp_eq_exp_ℝ]
  convert hh using 1
  funext r
  rw [atomVal,div_pow,one_pow,div_div]

lemma atom_moment (hi : 0 < i) (u : ℕ) :
    HasSum (fun c => atomVal i c * (Nat.choose c u:ℝ)) (atomVal i u * Real.exp (1/(i:ℝ))) := by
  have ht := (atom_sum hi).mul_left (atomVal i u)
  let f (c : ℕ) := atomVal i c * (Nat.choose c u:ℝ)
  have hu : HasSum (fun c => f (c+u)) (atomVal i u * Real.exp (1/(i:ℝ))) := by
    simpa only [f,atomVal_choose hi] using ht
  have hz : ∑ c ∈ range u, f c = 0 := by
    apply sum_eq_zero
    intro c hc
    simp [f,Nat.choose_eq_zero_of_lt (mem_range.mp hc)]
  have ha := (hasSum_nat_add_iff (f := f) u).mp hu
  rwa [hz,add_zero] at ha

lemma stencil_sum_inf (f : ℕ → Row → ℝ) (g : Row → ℝ)
    (h : ∀ t, HasSum (fun c => f c t) (g t)) (m k e : ℕ) :
    HasSum (fun c => stencil m k e (f c)) (stencil m k e g) := by
  induction k generalizing m e f g with
  | zero =>
    simp_rw [stencil]
    exact (h 0).mul_left _
  | succ k ih =>
    simp_rw [stencil]
    apply hasSum_sum (f := fun i c => factor m (k+1) e i *
      stencil (m-i*(k+1)) k (e+i) (fun t => f c (t+pile (k+1) i)))
    intro i _
    exact (ih (fun c t => f c (t+pile (k+1) i)) (fun t => g (t+pile (k+1) i))
      (fun t => h _) (m-i*(k+1)) (e+i)).mul_left _

def term (A : Finset ℕ) (n t : Row) (i : ℕ) : ℝ :=
  if i ∈ A then atomVal (i+1) (t (i+1)) * Real.exp (1/((i:ℝ)+1))
  else ((n (i+1)).choose (t (i+1)):ℝ)

def profile (A : Finset ℕ) (k : ℕ) (n t : Row) : ℝ :=
  ∏ i ∈ range k, term A n t i

@[simp] lemma prof_nil (k : ℕ) (n : Row) :
    profile ∅ k n = chooseRow k n := by funext t; simp [profile,term,chooseRow]

lemma prof_step (A : Finset ℕ) (hi : i < k) (hA : i ∉ A) (n t : Row) :
    HasSum (fun c => atomVal (i+1) c * profile A k (Function.update n (i+1) c) t)
      (profile (insert i A) k n t) := by
  let R := (range k).erase i
  let y := ∏ j ∈ R, term A n t j
  have hq (c : ℕ) : profile A k (Function.update n (i+1) c) t =
      (c.choose (t (i+1)):ℝ) * y := by
    rw [profile,← mul_prod_erase _ _ (mem_range.mpr hi)]
    congr 1
    · simp [term,hA]
    apply prod_congr rfl
    intro j hj
    have hj' : j ≠ i := (mem_erase.mp hj).1
    simp [term,Function.update_of_ne (show j+1 ≠ i+1 by omega)]
  have hp : profile (insert i A) k n t =
      (atomVal (i+1) (t (i+1))*Real.exp (1/((i:ℝ)+1))) * y := by
    rw [profile,←mul_prod_erase _ _ (mem_range.mpr hi)]
    congr 1
    · simp [term]
    apply prod_congr rfl
    intro j hj
    have hj' := (mem_erase.mp hj).1
    simp [term,hj']
  rw [hp]
  simp_rw [hq]
  have hu := (atom_moment (i := i+1) (by omega) (t (i+1))).mul_right y
  rw [Nat.cast_add,Nat.cast_one] at hu
  simp only [mul_assoc] at hu ⊢
  exact hu

end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
variable {k i : ℕ} {A : Finset ℕ}

def averaged (k : ℕ) (A : Finset ℕ) (n : Row) :=
  stencil (k+1) k 0 (profile A k n)

lemma avg_step (A : Finset ℕ) (hi : i < k) (hA : i ∉ A) (n : Row) :
    HasSum (fun c => atomVal (i+1) c * averaged k A (Function.update n (i+1) c))
      (averaged k (insert i A) n) := by
  have hh := stencil_sum_inf
    (fun c t => atomVal (i+1) c * profile A k (Function.update n (i+1) c) t)
    (profile (insert i A) k n) (prof_step A hi hA n) (k+1) k 0
  simp_rw [stencil_mul] at hh
  exact hh

lemma avg_nn (hA : A ⊆ range k) (n : Row) : 0 ≤ averaged k A n := by
  induction A using Finset.induction_on generalizing n with
  | empty =>
    rw [averaged,prof_nil,stencil_eval (ready_top k) (by simp)]
    by_cases h : count n k = 0
    · rw [weigh_empty n h (ready_top k),pow_zero]
      exact zero_le_one
    exact weigh_nn n h (ready_top k)
  | @insert i A hi ih =>
    rw [insert_subset_iff] at hA
    apply HasSum.nonneg _ (avg_step A (mem_range.mp hA.1) hi n)
    intro c
    exact mul_nonneg (by unfold atomVal; positivity) (ih hA.2 _)

lemma avg_owns (hA : A ⊆ range k) : 1 ≤ averaged k A 0 := by
  induction A using Finset.induction_on with
  | empty =>
    rw [averaged,prof_nil,stencil_eval (ready_top k) (by simp),
      weigh_empty _ (count_row_zero _) (ready_top k),pow_zero]
  | @insert i A hi ih =>
    rw [insert_subset_iff] at hA
    have h := avg_step A (mem_range.mp hA.1) hi 0
    let f (c : ℕ) := atomVal (i+1) c * averaged k A (Function.update (0:Row) (i+1) c)
    have hq : f 0 = averaged k A 0 := by
      have hz : Function.update (0:Row) (i+1) 0 = 0 := by
        funext j
        by_cases hj : j=i+1 <;> simp [hj]
      simp [f,hz,atomVal]
    have ht : HasSum (fun c => f (c+1)) (averaged k (insert i A) 0 - f 0) := by
      rw [hasSum_nat_add_iff (f := f),sum_range_one,sub_add_cancel]
      exact h
    have he : 0 ≤ averaged k (insert i A) 0 - f 0 := by
      apply HasSum.nonneg _ ht
      intro c
      exact mul_nonneg (by unfold atomVal; positivity) (avg_nn hA.2 _)
    exact le_trans (by rw [hq]; exact ih hA.2) (sub_nonneg.mp he)

def har (u : ℕ) := ∑ i ∈ range u, 1/((i:ℝ)+1)

def plug (u k : ℕ) (t : Row) : ℝ :=
  ∏ i ∈ range k, atomVal (i+1) (t (i+1)) *
    (if i < u then Real.exp (1/((i:ℝ)+1)) else 1)

lemma plug_eq {u : ℕ} (hu : u ≤ k) (t : Row) :
    plug u k t = Real.exp (har u) * measure k t := by
  rw [plug,prod_mul_distrib,mul_comm,measure]
  congr 1
  rw [har,Real.exp_sum,←prod_filter]
  have he : (range k).filter (fun i => i < u) = range u := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [he]

lemma plug_sharp {u : ℕ} (hu : u ≤ k) :
    stencil (k+1) k 0 (plug u k) ≤ Real.exp (har u) * (2/((k:ℝ)+1)) := by
  have hp : plug u k = fun t => Real.exp (har u) * measure k t := funext (plug_eq hu)
  rw [hp,stencil_mul]
  exact mul_le_mul_of_nonneg_left (sharp k) (Real.exp_pos _).le

end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
variable {k i j b d : ℕ} {t : Row}

def rows (k b : ℕ) := (range (b+1)).biUnion (shell k)

lemma mem_rows : t ∈ rows k b ↔ Bounded k t ∧ sizeRow t k ≤ b := by
  simp only [rows,mem_biUnion,mem_range,mem_shell]
  constructor
  · rintro ⟨_,h,h₁,h₂⟩
    exact ⟨h₁,by omega⟩
  rintro ⟨h₁,h₂⟩
  exact ⟨_,Nat.lt_succ_of_le h₂,h₁,rfl⟩

lemma rows_top (k : ℕ) : ∑ t ∈ rows k k, measure k t = (k:ℝ)+1 := by
  unfold rows
  have hd : (↑(range (k+1)) : Set ℕ).PairwiseDisjoint (shell k) := by
    intro x _ y _ h
    rw [Function.onFun,disjoint_left]
    intro t hx hy
    exact h ((mem_shell.mp hx).2.symm.trans (mem_shell.mp hy).2)
  rw [sum_biUnion hd]
  trans ∑ _i ∈ range (k+1), (1:ℝ)
  · apply sum_congr rfl
    intro i hi
    simpa only [gen,one_pow,mul_one] using gen_one (Nat.lt_succ_iff.mp (mem_range.mp hi) : i ≤ k)
  simp

lemma rows_empty (b : ℕ) : rows 0 b = {0} := by
  ext n
  rw [mem_rows,mem_singleton]
  constructor
  · rintro ⟨h,_⟩
    funext i
    exact h.out (by omega)
  rintro rfl
  simp

/-- Truncate the product of one-variable series by total degree, with cost i+1 in slot i. -/
def series (k b : ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ t ∈ rows k b, ∏ i ∈ range k, f i (t (i+1))

lemma series_limit (k : ℕ) : series k k (fun i => atomVal (i+1)) = (k:ℝ)+1 :=
  rows_top k

lemma series_add (f : ℕ → ℕ → ℝ) (ht : Bounded k t) (j : ℕ) :
    (∏ i ∈ range (k+1), f i ((t + pile (k+1) j) (i+1))) =
      f k j * ∏ i ∈ range k, f i (t (i+1)) := by
  rw [prod_range_succ,mul_comm]
  congr 1
  · simp [ht.last,pile]
  apply prod_congr rfl
  intro i hi
  have := mem_range.mp hi
  simp [pile,show i ≠ k by omega]

lemma series_rec (k b : ℕ) (f : ℕ → ℕ → ℝ) :
    series (k+1) b f =
      ∑ j ∈ range (b/(k+1)+1), f k j * series k (b-j*(k+1)) f := by
  have hk : 0 < k+1 := by omega
  have hm : ∀ t ∈ rows (k+1) b, t (k+1) ∈ range (b/(k+1)+1) := by
    intro t ht
    rw [mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hk]
    exact (size_le t le_rfl).trans (mem_rows.mp ht).2
  rw [series,←sum_fiberwise_of_maps_to (g := fun t : Row => t (k+1)) hm]
  apply sum_congr rfl
  intro j hj
  have hj' : j*(k+1) ≤ b := (Nat.le_div_iff_mul_le hk).mp (Nat.lt_succ_iff.mp (mem_range.mp hj))
  rw [series,Finset.mul_sum]
  symm
  apply sum_bij (fun t _ => t+pile (k+1) j)
  · intro t ht
    obtain ⟨ht,hq⟩ := mem_rows.mp ht
    rw [mem_filter,mem_rows,size_plus ht]
    exact ⟨⟨ht.plus j,by omega⟩,by simp [ht.last,pile]⟩
  · intro a _ c _ h
    exact add_right_cancel h
  · intro t ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    obtain ⟨ht,hs⟩ := mem_rows.mp ht
    let w := Function.update t (k+1) 0
    have hw : Bounded k w := by
      intro i hi
      by_cases hc : i=k+1
      · simp [hc,w] at hi
      have hx := ht i (by simpa [w,hc] using hi)
      omega
    have heq : w+pile (k+1) j=t := by
      funext i
      by_cases hx : i=k+1 <;> simp [w,pile,hx,he]
    rw [←heq,size_plus hw] at hs
    exact ⟨w,mem_rows.mpr ⟨hw,by omega⟩,heq⟩
  intro t ht
  exact (series_add f (mem_rows.mp ht).1 j).symm

lemma series_nn (k b : ℕ) {f : ℕ → ℕ → ℝ} (hf : ∀ i j, 0 ≤ f i j) :
    0 ≤ series k b f := sum_nonneg fun _ _ => prod_nonneg fun _ _ => hf _ _

lemma series_mono (k : ℕ) (h : b ≤ d) {f : ℕ → ℕ → ℝ} (hf : ∀ i j, 0 ≤ f i j) :
    series k b f ≤ series k d f := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    exact mem_rows.mpr ⟨(mem_rows.mp hn).1,(mem_rows.mp hn).2.trans h⟩
  exact fun _ _ _ => prod_nonneg fun _ _ => hf _ _

lemma series_product (k j b : ℕ) (h : j*k*k ≤ b) {f : ℕ → ℕ → ℝ} (hf : ∀ i n, 0 ≤ f i n) :
    ∏ i ∈ range k, (∑ n ∈ range (j+1), f i n) ≤ series k b f := by
  induction k generalizing b with
  | zero => simp [series,rows_empty]
  | succ k ih =>
    have h0 : j*(k+1) ≤ b := by nlinarith
    rw [prod_range_succ,series_rec,mul_comm,sum_mul]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.succ_le_succ ((Nat.le_div_iff_mul_le (by omega : 0 < k+1)).mpr h0)))
      (fun n _ _ => mul_nonneg (hf _ n) (series_nn _ _ hf)))
    apply sum_le_sum
    intro n hn
    have hh := Nat.mul_le_mul_right (k+1) (Nat.lt_succ_iff.mp (mem_range.mp hn) : n ≤ j)
    apply mul_le_mul_of_nonneg_left _ (hf _ _)
    apply ih
    rw [Nat.le_sub_iff_add_le (by omega)]
    nlinarith

end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
def layer (P : Parts) (j : ℕ) := ∑ S ∈ powersetCard j P, mon dens S

lemma layer_nn (P : Parts) (j : ℕ) : 0 ≤ layer P j :=
  sum_nonneg fun _ _ => mon_nn dens_nn _

lemma layer_next (P : Parts) (j : ℕ) :
    ((j:ℝ)+1) * layer P (j+1) =
    ∑ S ∈ powersetCard j P, (∑ p ∈ P \ S, dens p) * mon dens S := by
  have hh : ((j:ℝ)+1) * layer P (j+1) =
      ∑ S ∈ powersetCard (j+1) P, ∑ _p ∈ S, mon dens S := by
    rw [layer,mul_sum]
    refine sum_congr rfl fun S hS => ?_
    rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp hS).2,Nat.cast_add,Nat.cast_one]
  rw [hh]
  simp_rw [sum_mul]
  rw [sum_sigma',sum_sigma']
  apply sum_nbij' (fun x => ⟨x.1.erase x.2,x.2⟩) (fun x => ⟨insert x.2 x.1,x.2⟩)
  · rintro ⟨T,p⟩ h
    obtain ⟨ht,hp⟩ := mem_sigma.mp h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset p T).trans hs,
      by rw [card_erase_of_mem hp,hc,Nat.add_sub_cancel]⟩,
      mem_sdiff.mpr ⟨hs hp,notMem_erase p T⟩⟩
  · rintro ⟨S,p⟩ h
    obtain ⟨ht,hp⟩ := mem_sigma.mp h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset ha hs,
      by rw [card_insert_of_notMem hb,hc]⟩,mem_insert_self _ _⟩
  · rintro ⟨T,p⟩ h
    have hp : p ∈ T := (mem_sigma.mp h).2
    simp only [insert_erase hp]
  · rintro ⟨S,p⟩ h
    have hp : p ∉ S := (mem_sdiff.mp (mem_sigma.mp h).2).2
    simp only [erase_insert hp]
  · rintro ⟨T,p⟩ h
    have hp : p ∈ T := (mem_sigma.mp h).2
    exact (mul_prod_erase T dens hp).symm

lemma layer_lower {P : Parts} {δ : ℝ} (ha : ∀ p ∈ P, dens p ≤ δ) (j : ℕ) :
    ((∑ p ∈ P, dens p) - j*δ)*layer P j ≤ ((j:ℝ)+1)*layer P (j+1) := by
  rw [layer_next,layer,mul_sum]
  refine sum_le_sum fun S hS => mul_le_mul_of_nonneg_right ?_ (mon_nn dens_nn _)
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
  have hv := sum_le_sum (s:=S) (fun p hp => ha p (hs hp))
  rw [sum_const,nsmul_eq_mul,hc] at hv
  linarith only [hv,sum_sdiff (f:=dens) hs]

lemma layer_upper (P : Parts) (j : ℕ) :
    ((j:ℝ)+1)*layer P (j+1) ≤ (∑ p ∈ P, dens p)*layer P j := by
  rw [layer_next,layer,mul_sum]
  exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p _ _ => dens_nn p)) (mon_nn dens_nn _)

lemma layer_tendsto {α : Type} {l : Filter α} {V : α → Parts} {δ : α → ℝ} {c : ℝ}
    (hv : Tendsto (fun a => ∑ p ∈ V a, dens p) l (nhds c)) (hd : Tendsto δ l (nhds 0))
    (ha : ∀ᶠ a in l, ∀ p ∈ V a, dens p ≤ δ a) (j : ℕ) :
    Tendsto (fun a => layer (V a) j) l (nhds (c^j / (j.factorial:ℝ))) := by
  induction j with
  | zero => simpa [layer,mon] using (tendsto_const_nhds (x:=(1:ℝ)) (f:=l))
  | succ j ih =>
    have hl := ((hv.sub (hd.const_mul (j:ℝ))).mul ih).div_const ((j:ℝ)+1)
    have hu := (hv.mul ih).div_const ((j:ℝ)+1)
    have he : c * (c ^ j / j.factorial) / ((j:ℝ) + 1) =
        c^(j+1) / (↑(Nat.factorial (j+1)):ℝ) := by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    rw [mul_zero,sub_zero,he] at hl
    rw [he] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
    · filter_upwards [ha] with a ha'
      apply (div_le_iff₀ (by positivity)).mpr
      rw [mul_comm (layer (V a) (j+1))]
      exact layer_lower ha' j
    filter_upwards with a
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm (layer (V a) (j+1))]
    exact layer_upper _ _
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
abbrev Bins := ℕ → Parts
def Apart (V : Bins) := ∀ i j, i < j → Disjoint (V i) (V j)
def heap (V : Bins) (k : ℕ) : Parts := (range k).biUnion V
def shapes (V : Bins) (k : ℕ) (t : Row) :=
  (heap V k).powerset.filter fun S => ∀ i < k, (S ∩ V i).card = t (i+1)

variable {V : Bins} {k i : ℕ} {S T L : Parts} {t : Row}

lemma mem_heap {p : ℕ} : p ∈ heap V k ↔ ∃ i < k, p ∈ V i := by
  simp [heap]

lemma sub_heap (h : i < k) : V i ⊆ heap V k :=
  fun _ hx => mem_heap.mpr ⟨i,h,hx⟩

lemma heap_succ (V : Bins) (k : ℕ) : heap V (k+1) = heap V k ∪ V k := by
  unfold heap
  rw [range_add_one,biUnion_insert,union_comm]

lemma heap_disjoint (h : Apart V) (k : ℕ) : Disjoint (heap V k) (V k) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,ha⟩ := mem_heap.mp hx
  exact disjoint_left.mp (h i k hi) ha hy

lemma mem_shapes : S ∈ shapes V k t ↔ S ⊆ heap V k ∧
    ∀ i < k, (S ∩ V i).card = t (i+1) := by
  simp only [shapes, mem_filter, mem_powerset]

lemma shapes_union (h : Apart V) (hs : S ∈ shapes V k t)
    (hl : L ∈ powersetCard (t (k+1)) (V k)) : S ∪ L ∈ shapes V (k+1) t := by
  obtain ⟨hs,ha⟩ := mem_shapes.mp hs
  obtain ⟨hl,hb⟩ := mem_powersetCard.mp hl
  have hd := heap_disjoint h k
  rw [mem_shapes,heap_succ]
  refine ⟨union_subset_union hs hl,fun i hi => ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with e | rfl
  · have hh : Disjoint L (V i) := hd.symm.mono hl (sub_heap e)
    rw [inter_comm,inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp hh.symm,
      union_empty,inter_comm,ha i e]
  · rw [inter_comm,inter_union_distrib_left,
      disjoint_iff_inter_eq_empty.mp (hd.symm.mono_right hs),
      empty_union,inter_eq_right.mpr hl,hb]

lemma shapes_cut (hs : S ∈ shapes V (k+1) t) :
    S ∩ heap V k ∈ shapes V k t ∧ S ∩ V k ∈ powersetCard (t (k+1)) (V k) := by
  obtain ⟨_,ha⟩ := mem_shapes.mp hs
  rw [mem_shapes,mem_powersetCard]
  refine ⟨⟨inter_subset_right,fun i hi => ?_⟩,inter_subset_right,ha k (by omega)⟩
  rw [inter_assoc,inter_eq_right.mpr (sub_heap hi),ha i (by omega)]

lemma union_inter_left_eq {A B : Parts} (h : Disjoint A B) (hs : S ⊆ A) (hl : L ⊆ B) :
    (S ∪ L) ∩ A = S := by
  rw [inter_comm,inter_union_distrib_left,inter_eq_right.mpr hs,
    disjoint_iff_inter_eq_empty.mp (h.mono_right hl),union_empty]

lemma sum_shapes (h : Apart V) (w : ℕ → ℝ) (k : ℕ) (t : Row) :
    (∑ S ∈ shapes V k t, mon w S) =
    ∏ i ∈ range k, ∑ A ∈ powersetCard (t (i+1)) (V i), mon w A := by
  induction k with
  | zero => simp [shapes, heap, mon]
  | succ k ih =>
    have hd := heap_disjoint h k
    rw [prod_range_succ,←ih,sum_mul]
    simp_rw [mul_sum]
    rw [←sum_product']
    symm
    apply sum_nbij' (fun p => p.1 ∪ p.2) (fun S => (S ∩ heap V k,S ∩ V k))
    · intro p hp
      exact shapes_union h (mem_product.mp hp).1 (mem_product.mp hp).2
    · intro S hs
      exact mem_product.mpr (shapes_cut hs)
    · rintro ⟨S,L⟩ hp
      obtain ⟨hs,hl⟩ := mem_product.mp hp
      have ha := (mem_shapes.mp hs).1
      have hb := (mem_powersetCard.mp hl).1
      exact Prod.ext (union_inter_left_eq hd ha hb)
        (by rw [union_comm]; exact union_inter_left_eq hd.symm hb ha)
    · intro S hs
      have ha := (mem_shapes.mp hs).1
      rw [heap_succ] at ha
      rw [←inter_union_distrib_left,inter_eq_left.mpr ha]
    · rintro ⟨S,L⟩ hp
      obtain ⟨hs,hl⟩ := mem_product.mp hp
      exact (prod_union (hd.mono (mem_shapes.mp hs).1 (mem_powersetCard.mp hl).1)).symm

lemma card_shapes (h : Apart V) (k : ℕ) (t : Row) :
    ((shapes V k t).card : ℝ) =
    ∏ i ∈ range k, (((V i).card.choose (t (i+1))) : ℝ) := by
  simpa [mon] using sum_shapes h (fun _ => 1) k t

lemma dens_shapes (h : Apart V) (k : ℕ) (t : Row) :
    (∑ S ∈ shapes V k t, mon dens S) = ∏ i ∈ range k, layer (V i) (t (i+1)) :=
  sum_shapes h dens k t
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
variable {V : Bins} {k b u : ℕ} {S : Parts} {t : Row}

def hist (V : Bins) (k : ℕ) (S : Parts) : Row
  | 0 => 0
  | i+1 => if i < k then (S ∩ V i).card else 0

lemma hist_at (V : Bins) (S : Parts) {i : ℕ} (h : i < k) :
    hist V k S (i+1) = (S ∩ V i).card := ite_eq_left h

lemma hist_bounded (V : Bins) (k : ℕ) (S : Parts) : Bounded k (hist V k S) := by
  rintro (_|i) e
  · exact (e rfl).elim
  · simp only [hist] at e
    split at e <;> omega

lemma hist_eq (h : Bounded k t) :
    hist V k S = t ↔ ∀ i < k, (S ∩ V i).card = t (i+1) := by
  constructor
  · rintro rfl i hi; exact (hist_at V S hi).symm
  · intro ha
    funext i
    by_cases hc : 1 ≤ i ∧ i ≤ k
    · obtain _|i := i
      · omega
      rw [hist_at V S (by omega),ha i (by omega)]
    · rw [show t i = 0 from by_contra fun e => hc (h i e)]
      exact by_contra fun e => hc (hist_bounded V k S i e)

lemma shapes_iff (h : Bounded k t) : S ∈ shapes V k t ↔ S ⊆ heap V k ∧ hist V k S = t := by
  rw [mem_shapes,hist_eq h]

def grade (V : Bins) (k : ℕ) (S : Parts) := sizeRow (hist V k S) k

lemma grade_sum (V : Bins) (k : ℕ) (S : Parts) :
    grade V k S = ∑ i ∈ range k, (S ∩ V i).card * (i+1) := by
  unfold grade sizeRow loadRow
  exact sum_congr rfl fun i hi => by rw [hist_at V S (mem_range.mp hi),id]

lemma series_shapes (h : Apart V) (k b : ℕ) :
    series k b (fun i => layer (V i)) =
    ∑ S ∈ (heap V k).powerset with grade V k S ≤ b, mon dens S := by
  have hm : ∀ S ∈ (heap V k).powerset.filter (fun S => grade V k S ≤ b),
      hist V k S ∈ rows k b :=
    fun S hs => mem_rows.mpr ⟨hist_bounded V k S,(mem_filter.mp hs).2⟩
  rw [series,←sum_fiberwise_of_maps_to (g := hist V k) hm]
  apply sum_congr rfl
  intro t ht
  obtain ⟨ha,hb⟩ := mem_rows.mp ht
  rw [←dens_shapes h]
  apply sum_congr _ (fun _ _ => rfl)
  ext S
  rw [shapes_iff ha,mem_filter,mem_filter,mem_powerset]
  refine ⟨fun ⟨hs,e⟩ => ⟨⟨hs,?_⟩,e⟩,fun ⟨⟨hs,_⟩,e⟩ => ⟨hs,e⟩⟩
  rwa [grade,e]

def bulk (V : Bins) (u i j : ℕ) := if i < u then atomVal (i+1) j else layer (V i) j

def fuel (u d : ℕ) := ∏ i ∈ range u, ∑ j ∈ range (d+1), atomVal (i+1) j

lemma bulk_nn (V : Bins) (u i j : ℕ) : 0 ≤ bulk V u i j := by
  unfold bulk
  split
  · unfold atomVal; positivity
  exact layer_nn _ _

lemma fuel_nn (u d : ℕ) : 0 ≤ fuel u d := by
  apply prod_nonneg
  intro i _
  exact sum_nonneg fun j _ => by unfold atomVal; positivity

lemma series_bulk (h : Apart V) (he : ∀ i < u, V i = ∅) (hk : u ≤ k) (b d : ℕ) :
    series k b (fun i => layer (V i)) * fuel u d ≤
      series k (b+d*u*u) (bulk V u) := by
  induction k, hk using Nat.le_induction generalizing b with
  | base =>
    have h0 : heap V u = ∅ := by
      ext p
      simp only [mem_heap,notMem_empty,iff_false]
      rintro ⟨i,hi,hp⟩
      rw [he i hi] at hp
      contradiction
    rw [series_shapes h,h0]
    have hz : grade V u ∅ = 0 := by simp [grade_sum]
    simp only [powerset_empty,filter_singleton,hz,Nat.zero_le,ite_true,sum_singleton,mon,prod_empty,one_mul]
    apply le_trans _ (series_product u d (b+d*u*u) (by omega) (bulk_nn V u))
    apply le_of_eq
    exact prod_congr rfl fun i hi => by simp only [bulk,ite_eq_left (mem_range.mp hi)]
  | succ k hk ih =>
    rw [series_rec,series_rec,sum_mul]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.succ_le_succ (Nat.div_le_div_right (Nat.le_add_right b (d*u*u)))))
      (fun j _ _ => mul_nonneg (bulk_nn _ _ _ _) (series_nn _ _ (bulk_nn V u))))
    apply sum_le_sum
    intro j hj
    have ht := (Nat.le_div_iff_mul_le (by omega : 0 < k+1)).mp (Nat.lt_succ_iff.mp (mem_range.mp hj))
    rw [bulk,ite_eq_right (not_lt.mpr hk),mul_assoc,
      show b+d*u*u-j*(k+1) = b-j*(k+1)+d*u*u by omega]
    exact mul_le_mul_of_nonneg_left (ih _) (layer_nn _ _)
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
structure Mesh where
  u : ℕ
  M : ℕ
  hu : 0 < u
  hm : 0 < M

namespace Mesh
variable (G : Mesh) {i j k X p : ℕ}

def tau := (G.u:ℝ) / G.M
def rim (i : ℕ) := G.tau * Real.exp (har i-har G.u)
def bins (X i : ℕ) : Parts := if i < G.u then ∅ else primes (G.rim i) (G.rim (i+1)) X

lemma upos : 0 < (G.u:ℝ) := by exact_mod_cast G.hu
lemma mpos : 0 < (G.M:ℝ) := by exact_mod_cast G.hm
lemma tpos : 0 < G.tau := div_pos G.upos G.mpos
lemma rpos (i : ℕ) : 0 < G.rim i := mul_pos G.tpos (Real.exp_pos _)

lemma rim_begin : G.rim G.u = G.tau := by simp [rim]

lemma rim_rec (i : ℕ) : G.rim (i+1) = G.rim i * Real.exp (1/((i:ℝ)+1)) := by
  have hx : har (i+1) = har i + 1/((i:ℝ)+1) := by rw [har,har,sum_range_succ]
  rw [rim,rim,hx,add_sub_right_comm,Real.exp_add,mul_assoc]

lemma rim_inc : StrictMono G.rim := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [rim_rec]
  exact lt_mul_of_one_lt_right (G.rpos _) (Real.one_lt_exp_iff.mpr (by positivity))

lemma rim_upper (hi : G.u ≤ i) : G.rim i * G.M ≤ i := by
  induction i, hi using Nat.le_induction with
  | base => rw [rim_begin,tau,div_mul_cancel₀ _ G.mpos.ne']
  | succ i hi ih =>
    have hp : 0 < (i:ℝ) := G.upos.trans_le (by exact_mod_cast hi)
    have ht := Real.add_one_le_exp (-(1/((i:ℝ)+1)))
    rw [Real.exp_neg] at ht
    rw [rim_rec,mul_right_comm,Nat.cast_add,Nat.cast_one]
    refine (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le).trans ?_
    rw [←le_div_iff₀ (Real.exp_pos _),div_eq_mul_inv]
    exact le_trans (by field_simp; linarith : (i:ℝ) ≤ ((i:ℝ)+1)*(-(1/((i:ℝ)+1))+1))
      (mul_le_mul_of_nonneg_left ht (by positivity))

lemma rim_lower (hi : G.u ≤ i) :
    ((i:ℝ)+1) * G.u ≤ G.rim i * G.M * ((G.u:ℝ)+1) := by
  induction i, hi using Nat.le_induction with
  | base => rw [rim_begin,tau,div_mul_cancel₀ _ G.mpos.ne',mul_comm]
  | succ i hi ih =>
    rw [rim_rec,mul_right_comm (G.rim i) _ (G.M:ℝ),mul_right_comm _ _ ((G.u:ℝ)+1),
      Nat.cast_add,Nat.cast_one]
    refine le_trans ?_ (mul_le_mul ih (Real.add_one_le_exp (1/((i:ℝ)+1)))
      (by positivity) (by have := G.rpos i; positivity))
    field_simp
    linarith

lemma bins_empty (X : ℕ) (hi : i < G.u) : G.bins X i = ∅ := ite_eq_left hi

lemma bins_at (X : ℕ) (hi : G.u ≤ i) :
    G.bins X i = primes (G.rim i) (G.rim (i+1)) X := ite_eq_right (not_lt.mpr hi)

lemma bins_mem (hx : 1 < X) :
    p ∈ G.bins X i ↔ G.u ≤ i ∧ p.Prime ∧ G.rim i < score X p ∧ score X p ≤ G.rim (i+1) := by
  by_cases hi : G.u ≤ i
  · rw [bins_at G X hi, primes,mem_filter,mem_Ioc]
    by_cases hp : p.Prime
    · rw [←score_le hp.pos hx,←not_le,←score_le hp.pos hx,not_le]
      tauto
    tauto
  rw [bins_empty G X (lt_of_not_ge hi)]
  simp only [notMem_empty,hi,false_and]

lemma apart (hx : 1 < X) : Apart (G.bins X) := by
  intro i j hij
  rw [disjoint_left]
  intro p ha hb
  have hx₁ := ((G.bins_mem hx).mp ha).2.2.2
  have hx₂ := ((G.bins_mem hx).mp hb).2.2.1
  exact hx₂.not_ge (hx₁.trans (G.rim_inc.monotone hij))

lemma heap_mem (hx : 1 < X) :
    p ∈ heap (G.bins X) k ↔ p.Prime ∧ G.tau < score X p ∧ score X p ≤ G.rim k := by
  induction k with
  | zero =>
    have ht : G.rim 0 ≤ G.tau := G.rim_begin ▸ G.rim_inc.monotone (Nat.zero_le G.u)
    have hz : heap (G.bins X) 0 = ∅ := by simp [heap]
    rw [hz]
    simp only [notMem_empty,false_iff]
    rintro ⟨_,hl,hu⟩
    exact hl.not_ge (hu.trans ht)
  | succ k ih =>
    rw [heap_succ,mem_union,ih,G.bins_mem hx]
    have he := G.rim_inc (Nat.lt_succ_self k)
    have hr := G.rim_begin
    by_cases hk : G.u ≤ k
    · have ha := G.rim_inc.monotone hk
      grind
    have ha := G.rim_inc.monotone (Nat.lt_of_not_ge hk : k+1 ≤ G.u)
    grind

end Mesh
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
variable {V : Bins} {S : Parts} {k i : ℕ}

lemma bins_sum (h : Apart V) (hs : S ⊆ heap V k) (f : ℕ → ℝ) :
    (∑ p ∈ S, f p) = ∑ i ∈ range k, ∑ p ∈ S ∩ V i, f p := by
  have he : (range k).biUnion (fun i => S ∩ V i) = S := by
    ext p
    simp only [mem_biUnion,mem_range,mem_inter]
    exact ⟨fun ⟨_,_,hp,_⟩ => hp, fun hp => by
      obtain ⟨i,hi,ha⟩ := mem_heap.mp (hs hp)
      exact ⟨i,hi,hp,ha⟩⟩
  conv_lhs => rw [←he]
  apply sum_biUnion
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with h'|h'
  · exact (h i j h').mono inter_subset_right inter_subset_right
  exact (h j i h').symm.mono inter_subset_right inter_subset_right

lemma grade_cast (V : Bins) (k : ℕ) (S : Parts) :
    (grade V k S:ℝ) = ∑ i ∈ range k, ∑ _p ∈ S ∩ V i, ((i:ℝ)+1) := by
  rw [grade_sum]
  simp [mul_add]

namespace Mesh
variable (G : Mesh) {X z b : ℕ}

lemma size_grade (hx : 1 < X) (hs : S ⊆ heap (G.bins X) k) :
    size X S * G.M ≤ (grade (G.bins X) k S:ℝ) := by
  rw [size,bins_sum (G.apart hx) hs,grade_cast,sum_mul]
  apply sum_le_sum
  intro i _
  rw [sum_mul]
  apply sum_le_sum
  intro p hp
  obtain ⟨hi,_,_,ha⟩ := (G.bins_mem hx).mp (mem_inter.mp hp).2
  simpa using (mul_le_mul_of_nonneg_right ha G.mpos.le).trans (G.rim_upper (Nat.le_succ_of_le hi))

lemma grade_size (hx : 1 < X) (hs : S ⊆ heap (G.bins X) k) :
    (grade (G.bins X) k S:ℝ) * G.u ≤ size X S * G.M * ((G.u:ℝ)+1) := by
  rw [size,bins_sum (G.apart hx) hs,grade_cast,sum_mul,sum_mul,sum_mul]
  apply sum_le_sum
  intro i _
  rw [sum_mul,sum_mul,sum_mul]
  apply sum_le_sum
  intro p hp
  obtain ⟨hi,_,ha,_⟩ := (G.bins_mem hx).mp (mem_inter.mp hp).2
  exact (G.rim_lower hi).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha.le G.mpos.le) (by positivity))

lemma heap_stock (hx : 1 < X) (h1 : 1 ≤ G.rim k)
    (hs : S ∈ short X 1 (stock z X G.tau)) : S ⊆ heap (G.bins X) k := by
  obtain ⟨hp,hb⟩ := short_mem.mp hs
  intro p ha
  obtain ⟨hp,ht⟩ := stock_mem.mp (hp ha)
  rw [G.heap_mem hx]
  refine ⟨(pool_mem.mp hp).1,ht,?_⟩
  have hd : ({p} : Parts) ⊆ S := singleton_subset_iff.mpr ha
  simpa only [size,sum_singleton] using (Profile.size_le (X := X) hd).trans (hb.trans h1)

lemma rim_one (hk : G.u ≤ k) (hb : (G.M:ℝ)*((G.u:ℝ)+1) ≤ (k:ℝ)*G.u) :
    1 ≤ G.rim k := by
  have hh : 0 < (G.M:ℝ)*((G.u:ℝ)+1) := mul_pos G.mpos (by positivity)
  apply (mul_le_mul_iff_left₀ hh).mp
  rw [one_mul,←mul_assoc]
  exact hb.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    G.upos.le).trans (G.rim_lower hk))

lemma z_series (hx : 1 < X) (z : ℕ) (hk : G.u ≤ k) (hbk : b ≤ k)
    (hb : (G.M:ℝ)*((G.u:ℝ)+1) ≤ (b:ℝ)*G.u) (d : ℕ) :
    Z X (stock z X G.tau) 1 * fuel G.u d ≤ series k (b+d*G.u*G.u) (bulk (G.bins X) G.u) := by
  have h1 := G.rim_one hk (hb.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hbk : (b:ℝ) ≤ k) G.upos.le))
  apply le_trans _ (series_bulk (G.apart hx) (fun _ hi => G.bins_empty X hi) hk b d)
  apply mul_le_mul_of_nonneg_right _ (fuel_nn _ _)
  rw [series_shapes (G.apart hx),Z]
  apply sum_le_sum_of_subset_of_nonneg _ (fun S _ _ => mon_nn dens_nn S)
  intro S hs
  have hh := G.heap_stock hx h1 hs
  have he := (short_mem.mp hs).2
  rw [mem_filter,mem_powerset]
  refine ⟨hh,?_⟩
  have hb' := (G.grade_size hx hh).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he G.mpos.le)
      (by positivity : (0:ℝ) ≤ (G.u:ℝ)+1))
  rw [one_mul] at hb'
  exact_mod_cast (mul_le_mul_iff_left₀ G.upos).mp (hb'.trans hb)

end Mesh
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
lemma fuel_tendsto (u : ℕ) : Tendsto (fuel u) atTop (nhds (Real.exp (har u))) := by
  rw [har,Real.exp_sum]
  unfold fuel
  apply tendsto_finsetProd
  intro i _
  have hs := (atom_sum (i := i+1) (by omega)).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  simpa [Function.comp_def] using hs

namespace Mesh
variable (G : Mesh) {i X p : ℕ}

def tiny (X : ℕ) := (2:ℝ)/(X:ℝ)^G.tau

lemma tiny_nn (X : ℕ) : 0 ≤ G.tiny X := by unfold tiny; positivity

lemma tiny_tendsto : Tendsto G.tiny atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_rpow_atTop G.tpos).comp (tendsto_natCast_atTop_atTop (R := ℝ)))

lemma tiny_bound (hx : 1 < X) (hp : p.Prime) (ht : G.tau < score X p) :
    dens p ≤ G.tiny X := by
  have h : (X:ℝ)^G.tau < p := by
    rw [←Nat.floor_lt (by positivity),←not_le,←score_le hp.pos hx,not_le]
    exact ht
  have hx' : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  exact div_le_div₀ (by norm_num) (by exact_mod_cast rho_prime_le_two hp) (by positivity) h.le

lemma bins_tiny (hx : 1 < X) (hp : p ∈ G.bins X i) : dens p ≤ G.tiny X := by
  obtain ⟨hi,hp,h,_⟩ := (G.bins_mem hx).mp hp
  apply G.tiny_bound hx hp
  exact lt_of_le_of_lt (G.rim_begin ▸ G.rim_inc.monotone hi) h

lemma bins_mass (hi : G.u ≤ i) :
    Tendsto (fun X => ∑ p ∈ G.bins X i, dens p) atTop (nhds (1/((i:ℝ)+1))) := by
  have ht : Tendsto (fun X : ℕ => ∑ p ∈ primes (G.rim i) (G.rim (i+1)) X, dens p)
      atTop (nhds (Real.log (G.rim (i+1)/G.rim i))) :=
    (tendsto_root_prime_reciprocal_on_powers (G.rpos i) (G.rim_inc.monotone (Nat.le_succ _))).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have he : Real.log (G.rim (i+1)/G.rim i) = 1/((i:ℝ)+1) := by
    rw [G.rim_rec,mul_comm,mul_div_cancel_right₀ _ (G.rpos _).ne',Real.log_exp]
  rw [he] at ht
  simpa only [G.bins_at _ hi] using ht

variable {α : Type} {l : Filter α} {x : α → ℕ} {T : α → Parts} {L : ℕ}

lemma bins_omit (hi : G.u ≤ i) (hx : Tendsto x l atTop) (hh : ∀ᶠ a in l, (T a).card ≤ L) :
    Tendsto (fun a => ∑ p ∈ G.bins (x a) i \ T a, dens p) l (nhds (1/((i:ℝ)+1))) := by
  have hg : Tendsto (fun a => ∑ p ∈ G.bins (x a) i ∩ T a, dens p) l (nhds 0) := by
    apply squeeze_zero_norm' (a := fun a => (L:ℝ)*G.tiny (x a))
    · filter_upwards [hx.eventually_gt_atTop (1:ℕ),hh] with a ha hc
      rw [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun p _ => dens_nn p)]
      apply le_trans (sum_le_sum (fun p hp => G.bins_tiny ha (mem_inter.mp hp).1))
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((card_le_card inter_subset_right).trans hc)) (G.tiny_nn _)
    simpa using (G.tiny_tendsto.comp hx).const_mul (L:ℝ)
  have he := ((G.bins_mass hi).comp hx).sub hg
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards with a
  simp only [Function.comp_apply,eq_comm (a := _ - _),eq_sub_iff_add_eq]
  have hf := sum_sdiff (f := dens) (inter_subset_left (s₁ := G.bins (x a) i) (s₂ := T a))
  simpa using hf

lemma layer_limit (hi : G.u ≤ i) (hx : Tendsto x l atTop) (hh : ∀ᶠ a in l, (T a).card ≤ L)
    (j : ℕ) : Tendsto (fun a => layer (G.bins (x a) i \ T a) j) l (nhds (atomVal (i+1) j)) := by
  have ha : ∀ᶠ a in l, ∀ p ∈ G.bins (x a) i \ T a, dens p ≤ G.tiny (x a) := by
    filter_upwards [hx.eventually_gt_atTop (1:ℕ)] with a ha
    exact fun _ hp => G.bins_tiny ha (mem_sdiff.mp hp).1
  simpa [atomVal,div_pow,div_eq_mul_inv,mul_comm] using
    layer_tendsto (G.bins_omit hi hx hh) (G.tiny_tendsto.comp hx) ha j

lemma bulk_limit (i j : ℕ) :
    Tendsto (fun X => bulk (G.bins X) G.u i j) atTop (nhds (atomVal (i+1) j)) := by
  by_cases hi : i < G.u
  · simp only [bulk,ite_eq_left hi]
    exact tendsto_const_nhds
  have he : ∀ᶠ _X : ℕ in atTop, (∅ : Parts).card ≤ 0 := Eventually.of_forall fun _ => le_rfl
  simpa [bulk,hi] using G.layer_limit (le_of_not_gt hi) (x := id) tendsto_id
    (T := fun _ => ∅) he j

lemma series_tendsto (k : ℕ) :
    Tendsto (fun X => series k k (bulk (G.bins X) G.u)) atTop (nhds ((k:ℝ)+1)) := by
  rw [←series_limit]
  unfold series
  apply tendsto_finsetSum
  intro t _
  exact tendsto_finsetProd _ fun i _ => G.bulk_limit i (t (i+1))

end Mesh
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
namespace Mesh

def Frugal (G : Mesh) := ∀ z : ℕ, ∀ᶠ X : ℕ in atTop,
  Z X (stock z X G.tau) 1 * Real.exp (har G.u) ≤ (100001/100000:ℝ) * G.M

lemma frugal_aux (G : Mesh) (b d : ℕ)
    (hu : G.u ≤ b) (hb : (G.M:ℝ)*((G.u:ℝ)+1) ≤ (b:ℝ)*G.u)
    (hf : Real.exp (har G.u) < (1000001/1000000:ℝ) * fuel G.u d)
    (hk : (↑(b+d*G.u*G.u):ℝ)+2 ≤ (1000002/1000000:ℝ)*G.M) : G.Frugal := by
  intro z
  let k := b+d*G.u*G.u
  have hbk : b ≤ k := Nat.le_add_right _ _
  filter_upwards [eventually_gt_atTop (1:ℕ),
    (G.series_tendsto k).eventually_le_const (show (k:ℝ)+1 < k+2 by linarith)] with X hx h
  have hz : 0 ≤ Z X (stock z X G.tau) 1 := sum_nonneg fun S _ => mon_nn dens_nn S
  calc
    _ ≤ Z X (stock z X G.tau) 1 * (1000001/1000000 * fuel G.u d) :=
      mul_le_mul_of_nonneg_left hf.le hz
    _ = 1000001/1000000 * (Z X (stock z X G.tau) 1 * fuel G.u d) := by ring
    _ ≤ 1000001/1000000 * ((1000002/1000000:ℝ)*G.M) :=
      mul_le_mul_of_nonneg_left ((G.z_series hx z (hu.trans hbk) hbk hb d).trans
        (h.trans hk)) (by norm_num)
    _ ≤ _ := by linarith [G.mpos]

lemma choose_mesh {ε : ℝ} (he : 0 < ε) :
    ∃ G : Mesh, G.Frugal ∧ G.tau ≤ ε ∧ 1/(G.M:ℝ) ≤ ε := by
  obtain ⟨u,hu⟩ := exists_nat_gt (1000000:ℝ)
  have hp : 0 < (u:ℝ) := by linarith
  have hu' : 0 < u := by exact_mod_cast hp
  have ht := (fuel_tendsto u).const_mul (1000001/1000000:ℝ)
  obtain ⟨d,hd⟩ := (ht.eventually_const_lt (show Real.exp (har u) <
    1000001/1000000 * Real.exp (har u) by linarith [Real.exp_pos (har u)])).exists
  have hh : 0 < ε*u := mul_pos he hp
  obtain ⟨n,hn⟩ := exists_nat_gt (max (max (u:ℝ) (((u:ℝ)+1)/(ε*u)))
    ((d:ℝ)*u*u+2))
  rw [max_lt_iff,max_lt_iff] at hn
  obtain ⟨⟨hn₁,hn₂⟩,hn₃⟩ := hn
  have hnp := hp.trans hn₁
  have hn' : u < n := by exact_mod_cast hn₁
  have hn₀ : 0 < n := by omega
  let G : Mesh := ⟨u,n*u,hu',Nat.mul_pos hn₀ hu'⟩
  have hm : (G.M:ℝ) = (n:ℝ)*u := by simp [G]
  refine ⟨G,frugal_aux G (n*(u+1)) d ?_ ?_ hd ?_,?_,?_⟩
  · exact hn'.le.trans (Nat.le_mul_of_pos_right _ (by omega))
  · change (G.M:ℝ)*((u:ℝ)+1) ≤ ↑(n*(u+1)) * (u:ℝ)
    rw [hm]
    push_cast
    exact le_of_eq (by ring)
  · change (↑(n*(u+1)+d*u*u):ℝ)+2 ≤ (1000002/1000000:ℝ)*G.M
    rw [hm]
    push_cast
    nlinarith [mul_lt_mul_of_pos_left hu hnp]
  · rw [tau,div_le_iff₀ G.mpos,hm]
    change (u:ℝ) ≤ ε*(n*u)
    linarith [(div_lt_iff₀ hh).mp hn₂]
  · rw [div_le_iff₀ G.mpos,hm]
    linarith [(div_lt_iff₀ hh).mp hn₂]

end Mesh
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
variable {α : Type} {l : Filter α}

lemma stencil_tendsto (m k e : ℕ) (f : α → Row → ℝ) (g : Row → ℝ)
    (h : ∀ t, Tendsto (fun a => f a t) l (nhds (g t))) :
    Tendsto (fun a => stencil m k e (f a)) l (nhds (stencil m k e g)) := by
  induction k generalizing m e f g with
  | zero => simp only [stencil]; exact (h 0).const_mul _
  | succ k ih =>
    simp only [stencil]
    apply tendsto_finsetSum
    intro i _
    exact (ih _ _ (fun a t => f a (t+pile (k+1) i))
      (fun t => g (t+pile (k+1) i)) (fun t => h _)).const_mul _

lemma eventually_omit {L : ℕ} (P : ℕ → Parts → Prop)
    (h : ∀ T : ℕ → Parts, (∀ X, (T X).card ≤ L) → ∀ᶠ X : ℕ in atTop, P X (T X)) :
    ∀ᶠ X : ℕ in atTop, ∀ T : Parts, T.card ≤ L → P X T := by
  classical
  have hh : ∀ X, ∃ T : Parts, T.card ≤ L ∧ (P X T → ∀ U : Parts, U.card ≤ L → P X U) := by
    intro X
    by_cases ha : ∀ U : Parts, U.card ≤ L → P X U
    · exact ⟨∅,by simp,fun _ => ha⟩
    push Not at ha
    obtain ⟨U,hu,hp⟩ := ha
    exact ⟨U,hu,fun hz => (hp hz).elim⟩
  choose T ht hs using hh
  filter_upwards [h T ht] with X hx
  exact hs X hx

namespace Mesh
variable (G : Mesh) {k : ℕ}

def modelTerm (X : ℕ) (T : Parts) (t : Row) (i : ℕ) :=
  if i < G.u then atomVal (i+1) (t (i+1)) * Real.exp (1/((i:ℝ)+1))
  else layer (G.bins X i \ T) (t (i+1))

def modelRow (k X : ℕ) (T : Parts) (t : Row) :=
  ∏ i ∈ range k, G.modelTerm X T t i

def fee (k X : ℕ) (T : Parts) := stencil (k+1) k 0 (G.modelRow k X T)

lemma fee_tendsto {T : ℕ → Parts} {L : ℕ} (h : ∀ X, (T X).card ≤ L) (k : ℕ) :
    Tendsto (fun X => G.fee k X (T X)) atTop (nhds (stencil (k+1) k 0 (plug G.u k))) := by
  apply stencil_tendsto _ _ _ (fun X => G.modelRow k X (T X))
  intro t
  unfold modelRow plug
  apply tendsto_finsetProd
  intro i _
  by_cases hi : i < G.u
  · simp only [modelTerm,ite_eq_left hi]
    exact tendsto_const_nhds
  simp only [modelTerm,ite_eq_right hi,mul_one]
  exact G.layer_limit (le_of_not_gt hi) (x := id) tendsto_id (Eventually.of_forall h) _

lemma fee_upper (hk : G.u ≤ k) (L : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ T : Parts, T.card ≤ L →
      G.fee k X T ≤ Real.exp (har G.u) * (200001/100000/((k:ℝ)+1)) := by
  apply eventually_omit
  intro T ht
  apply (G.fee_tendsto ht k).eventually_le_const
  apply lt_of_le_of_lt (plug_sharp hk)
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by norm_num) (by positivity))
    (Real.exp_pos _)

lemma fee_paid (hf : G.Frugal) (z L K : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ k, G.u ≤ k → k ≤ K → ∀ T : Parts, T.card ≤ L →
      Z X (stock z X G.tau) 1 * G.fee k X T ≤
        (200004/100000:ℝ) * G.M / ((k:ℝ)+1) := by
  have ha := (Filter.eventually_all_finset (Icc G.u K)).mpr
    (fun k hk => G.fee_upper (mem_Icc.mp hk).1 L)
  filter_upwards [ha,hf z] with X hx hz
  intro k hk hk' T ht
  have hz' : 0 ≤ Z X (stock z X G.tau) 1 := sum_nonneg fun S _ => mon_nn dens_nn S
  refine le_trans (mul_le_mul_of_nonneg_left (hx k (mem_Icc.mpr ⟨hk,hk'⟩) T ht) hz') ?_
  rw [←mul_assoc,←mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)]
  linarith [G.mpos]

end Mesh
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
def ceiling : ℝ := 10499/10000
def ask (s : ℝ) := (ceiling-s)/2
def area (X : ℕ) (P : Parts) := (short X level P).filter fun T => 1/4 ≤ size X T
lemma area_mem {X : ℕ} {P T : Parts} :
    T ∈ area X P ↔ T ⊆ P ∧ 1/4 ≤ size X T ∧ size X T ≤ level := by
  rw [area,mem_filter,short_mem]
  tauto

lemma ask_nn {s : ℝ} (h : s ≤ level) : 0 ≤ ask s := by
  unfold ask ceiling level at *
  linarith

lemma ask_le {s : ℝ} (h : 1/4 ≤ s) : ask s ≤ 1 := by
  unfold ask ceiling
  linarith

namespace Mesh
variable (G : Mesh) {s : ℝ} {k : ℕ}

def Fine := G.tau ≤ 1/1000000
def long (s : ℝ) := ⌊(G.M:ℝ)*(level-s)⌋₊
def narrow := ⌊(G.M:ℝ)*(4998/100000)⌋₊
def index (s : ℝ) := G.long s + G.narrow - 1

lemma mlarge (h : G.Fine) : (1000000:ℝ) * G.u ≤ G.M := by
  have he := (div_le_iff₀ G.mpos).mp h
  linarith

lemma ularge (h : G.Fine) : G.u + 1 ≤ G.narrow := by
  have ht := G.mlarge h
  rw [narrow,Nat.le_floor_iff (by positivity)]
  have h1 : 1 ≤ (G.u:ℝ) := by exact_mod_cast G.hu
  push_cast
  linarith

lemma index_ge (h : G.Fine) (s : ℝ) : G.u ≤ G.index s := by
  unfold index
  have := G.ularge h
  omega

lemma budget (h : G.Fine) (s : ℝ) : G.index s + 1 = G.long s + G.narrow := by
  unfold index
  have := G.ularge h
  omega

lemma narrow_le : (G.narrow:ℝ) ≤ (G.M:ℝ)*(4998/100000) := Nat.floor_le (by positivity)
lemma long_le (hs : s ≤ level) : (G.long s:ℝ) ≤ (G.M:ℝ)*(level-s) :=
  Nat.floor_le (mul_nonneg G.mpos.le (sub_nonneg.mpr hs))

lemma index_cap (h : G.Fine) (hl : 1/4 ≤ s) (hs : s ≤ level) :
    (G.index s:ℝ)+1 ≤ (G.M:ℝ)*(4/5) := by
  rw [←Nat.cast_one (R := ℝ),←Nat.cast_add,G.budget h,Nat.cast_add]
  have he := G.long_le hs
  unfold level at he
  nlinarith [G.narrow_le,G.mpos]

lemma index_bound (h : G.Fine) (hl : 1/4 ≤ s) (hs : s ≤ level) :
    G.index s ≤ G.M := by
  have hb : (G.index s:ℝ) ≤ G.M := by linarith [G.index_cap h hl hs,G.mpos]
  exact_mod_cast hb

lemma index_far (h : G.Fine) (hl : 1/4 ≤ s) (hs : s ≤ level) :
    G.rim (G.index s) < level := by
  apply (mul_lt_mul_iff_left₀ G.mpos).mp
  apply lt_of_le_of_lt (G.rim_upper (G.index_ge h s))
  have he := G.index_cap h hl hs
  unfold level
  linarith [G.mpos]

lemma index_floor (h : G.Fine) (s : ℝ) :
    (G.M:ℝ)*(104997/100000-s) ≤ (G.index s:ℝ)+1 := by
  have ht := G.mlarge h
  have h1 : 1 ≤ (G.u:ℝ) := by exact_mod_cast G.hu
  have hL : (G.M:ℝ)*(level-s) < (G.long s:ℝ)+1 := Nat.lt_floor_add_one _
  have hr : (G.M:ℝ)*(4998/100000) < (G.narrow:ℝ)+1 := Nat.lt_floor_add_one _
  rw [←Nat.cast_one (R := ℝ),←Nat.cast_add,G.budget h,Nat.cast_add]
  unfold level at hL
  linarith

lemma index_charge (h : G.Fine) (hl : 1/4 ≤ s) (_hs : s ≤ level) :
    ask s * (200004/100000 * (G.M:ℝ) / ((G.index s:ℝ)+1)) ≤ 1 := by
  rw [←mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  apply le_trans _ (G.index_floor h s)
  unfold ask ceiling
  nlinarith [G.mpos]

lemma pays (h : G.Fine) (hf : G.Frugal) (z L : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ s, 1/4 ≤ s → s ≤ level → ∀ T : Parts, T.card ≤ L →
      ask s * (Z X (stock z X G.tau) 1 * G.fee (G.index s) X T) ≤ 1 := by
  filter_upwards [G.fee_paid hf z L G.M] with X hx
  intro s hl hs T ht
  exact (mul_le_mul_of_nonneg_left (hx _ (G.index_ge h s) (G.index_bound h hl hs) T ht)
    (ask_nn hs)).trans (G.index_charge h hl hs)

end Mesh
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
def remove (V : Bins) (E : Parts) : Bins := fun i => V i \ E

lemma Apart.remove {V : Bins} (h : Apart V) (E : Parts) : Apart (Rosser.remove V E) :=
  fun i j hij => (h i j hij).mono sdiff_subset sdiff_subset

namespace Mesh
variable (G : Mesh) {X z p q : ℕ} {T U P : Parts} {H : MeasureFn}

def shield (X q : ℕ) (T U : Parts) :=
  let k := G.index (size X T)
  hit T U * averaged k (range G.u) (hist (remove (G.bins X) (insert q T)) k U)

def umbrella (X q : ℕ) (P : Parts) (H : MeasureFn) (U : Parts) :=
  ∑ T ∈ area X (P.erase q), ask (size X T) * H T * G.shield X q T U

def bill (X q : ℕ) (P : Parts) (H : MeasureFn) :=
  ∑ T ∈ area X (P.erase q), ask (size X T) * H T *
    (mon dens T * G.fee (G.index (size X T)) X (insert q T))

lemma shield_nn (h : G.Fine) (X q : ℕ) (T U : Parts) : 0 ≤ G.shield X q T U :=
  mul_nonneg (by unfold hit; split <;> norm_num) (avg_nn (range_mono (G.index_ge h _)) _)

lemma umbrella_nn (h : G.Fine) (hh : ∀ T, 0 ≤ H T) (X q : ℕ) (P U : Parts) :
    0 ≤ G.umbrella X q P H U := by
  apply sum_nonneg
  intro T ht
  exact mul_nonneg (mul_nonneg (ask_nn (area_mem.mp ht).2.2) (hh T)) (G.shield_nn h _ _ _ _)

lemma shield_owns (h : G.Fine) (hx : 1 < X) (hu : U ⊆ pool z X)
    (hp : level < score X p) (ht : T = U.erase p ∩ stock z X G.tau)
    (ha : T ∈ area X ((stock z X G.tau).erase q)) : 1 ≤ G.shield X q T U := by
  have hb := area_mem.mp ha
  let k := G.index (size X T)
  have hc : G.rim k < level := G.index_far h hb.2.1 hb.2.2
  have he : hist (remove (G.bins X) (insert q T)) k U = 0 := by
    rw [hist_eq (bounded_zero _)]
    intro i hi
    rw [Pi.zero_apply,card_eq_zero,←disjoint_iff_inter_eq_empty,disjoint_left]
    intro r hr he
    obtain ⟨hr',hne⟩ := mem_sdiff.mp he
    obtain ⟨_,hl,hs⟩ := (G.heap_mem hx).mp (sub_heap hi hr')
    have hne' : r ≠ p := by
      rintro rfl
      exact hp.not_ge (hs.trans hc.le)
    apply hne
    apply mem_insert_of_mem
    rw [ht]
    exact mem_inter.mpr ⟨mem_erase.mpr ⟨hne',hr⟩,stock_mem.mpr ⟨hu hr,hl⟩⟩
  have hh : T ⊆ U := by rw [ht]; exact inter_subset_left.trans (erase_subset _ _)
  unfold shield
  dsimp only
  rw [hit,ite_eq_left hh,one_mul,he]
  exact avg_owns (range_mono (G.index_ge h _))

lemma umbrella_owns (h : G.Fine) (hx : 1 < X) (hu : U ⊆ pool z X)
    (hh : ∀ T, 0 ≤ H T) (hp : level < score X p) (hq : q ∉ U)
    (ht : T = U.erase p ∩ stock z X G.tau)
    (hl : 1/4 ≤ size X T) (hs : size X T ≤ level) :
    ask (size X T) * H T ≤ G.umbrella X q (stock z X G.tau) H U := by
  have ha : T ∈ area X ((stock z X G.tau).erase q) := by
    rw [area_mem]
    refine ⟨?_,hl,hs⟩
    rw [ht]
    intro r hr
    obtain ⟨hu,hv⟩ := mem_inter.mp hr
    exact mem_erase.mpr ⟨fun e => hq (e ▸ (mem_erase.mp hu).2),hv⟩
  refine le_trans (le_mul_of_one_le_right (mul_nonneg (ask_nn hs) (hh _))
    (G.shield_owns h hx hu hp ht ha)) ?_
  apply single_le_sum _ ha
  intro A hA
  exact mul_nonneg (mul_nonneg (ask_nn (area_mem.mp hA).2.2) (hh _))
    (G.shield_nn h _ _ _ _)

lemma bill_paid (h : G.Fine) (hf : G.Frugal) (z : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ q (H : MeasureFn), (∀ T, 0 ≤ H T) →
      G.bill X q (stock z X G.tau) H * Z X (stock z X G.tau) 1 ≤
        expense X (stock z X G.tau) H := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/G.tau)
  filter_upwards [G.pays h hf z (m+1)] with X hx
  intro q H hh
  rw [bill,sum_mul,expense]
  have hi : area X ((stock z X G.tau).erase q) ⊆ short X level (stock z X G.tau) := by
    intro T ht
    obtain ⟨ha,_,hc⟩ := area_mem.mp ht
    exact short_mem.mpr ⟨ha.trans (erase_subset _ _),hc⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hi
    (fun T _ _ => mul_nonneg (hh T) (mon_nn dens_nn T)))
  apply sum_le_sum
  intro T ht
  obtain ⟨ha,hb,hc⟩ := area_mem.mp ht
  have ht' : (insert q T).card ≤ m+1 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ (stock_card (ha.trans (erase_subset _ _))
      (hc.trans (by norm_num [level])) G.tpos hm.le))
  apply le_trans _ (mul_le_of_le_one_right (mul_nonneg (hh T) (mon_nn dens_nn T))
    (hx _ hb hc _ ht'))
  exact le_of_eq (by ring)

end Mesh
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
def restrictBins (V : Bins) (S : Parts) : Bins := fun i => S ∩ V i

variable {V : Bins} {S A B : Parts} {k : ℕ} {a b t : Row}

lemma Apart.restrictBins (h : Apart V) (S : Parts) : Apart (Rosser.restrictBins V S) :=
  fun i j hij => (h i j hij).mono inter_subset_right inter_subset_right

lemma restrict_heap (V : Bins) (k : ℕ) (S : Parts) :
    heap (restrictBins V S) k = S ∩ heap V k := by
  ext p
  simp only [mem_heap,restrictBins,mem_inter]
  tauto

lemma restrict_shapes (V : Bins) (k : ℕ) (a : Row) (S : Parts) :
    shapes (restrictBins V S) k a = (shapes V k a).filter fun A => A ⊆ S := by
  ext A
  rw [mem_filter,mem_shapes,mem_shapes,restrict_heap,subset_inter_iff]
  by_cases h : A ⊆ S
  · simp only [restrictBins,←inter_assoc,inter_eq_left.mpr h]
    tauto
  tauto

lemma count_shapes (h : Apart V) (hs : S ∈ shapes V k t) (a : Row) :
    (((shapes V k a).filter fun A => A ⊆ S).card : ℝ) = chooseRow k t a := by
  rw [←restrict_shapes,card_shapes (h.restrictBins _)]
  exact prod_congr rfl fun i hi => by
    rw [restrictBins,(mem_shapes.mp hs).2 i (mem_range.mp hi)]

lemma union_shape (ha : A ∈ shapes V k a) (hb : B ∈ shapes V k b)
    (hd : Disjoint A B) : A ∪ B ∈ shapes V k (a+b) := by
  obtain ⟨ha,ea⟩ := mem_shapes.mp ha
  obtain ⟨hb,eb⟩ := mem_shapes.mp hb
  rw [mem_shapes]
  refine ⟨union_subset ha hb,?_⟩
  intro i hi
  rw [inter_comm,inter_union_distrib_left,
    card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right),
    inter_comm (V i) A,inter_comm (V i) B,ea i hi,eb i hi,Pi.add_apply]

lemma diff_shape (hs : S ∈ shapes V k (a+b)) (ha : A ∈ shapes V k a)
    (hh : A ⊆ S) : S \ A ∈ shapes V k b := by
  obtain ⟨hs,es⟩ := mem_shapes.mp hs
  obtain ⟨_,ea⟩ := mem_shapes.mp ha
  rw [mem_shapes]
  refine ⟨sdiff_subset.trans hs,?_⟩
  intro i hi
  have he : (S \ A) ∩ V i = (S ∩ V i) \ (A ∩ V i) := by
    ext p; simp only [Finset.mem_sdiff,mem_inter]; tauto
  rw [he,card_sdiff_of_subset (inter_subset_inter hh (Finset.Subset.refl _)),
    es i hi,ea i hi,Pi.add_apply,Nat.add_sub_cancel_left]

lemma choose_add_pos (k : ℕ) (a b : Row) : 0 < chooseRow k (a+b) a := by
  apply prod_pos
  intro i _
  exact Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right _ _))

lemma double_sum {α β : Type} (A : Finset α) (B : Finset β) (P : α → β → Prop) [∀ a b, Decidable (P a b)]
    (f : α → β → ℝ) :
    (∑ a ∈ A, ∑ b ∈ B with P a b, f a b) =
      ∑ x ∈ A ×ˢ B with P x.1 x.2, f x.1 x.2 := by
  rw [sum_filter,sum_product]
  simp_rw [sum_filter]

lemma split_shapes (h : Apart V) (w : ℕ → ℝ) (k : ℕ) (a b : Row) :
    chooseRow k (a+b) a * (∑ S ∈ shapes V k (a+b), mon w S) =
      ∑ A ∈ shapes V k a, ∑ B ∈ shapes V k b with Disjoint A B, mon w A * mon w B := by
  have he : chooseRow k (a+b) a * (∑ S ∈ shapes V k (a+b), mon w S) =
      ∑ S ∈ shapes V k (a+b), ∑ A ∈ shapes V k a with A ⊆ S, mon w S := by
    rw [mul_sum]
    apply sum_congr rfl
    intro S hs
    rw [sum_const,nsmul_eq_mul,count_shapes h hs]
  rw [he,double_sum _ _ (fun S A => A ⊆ S) (fun S _ => mon w S),
    double_sum _ _ (fun A B => Disjoint A B) (fun A B => mon w A * mon w B)]
  apply sum_nbij' (fun p => (p.2,p.1 \ p.2)) (fun p => (p.1 ∪ p.2,p.1))
  · rintro ⟨S,A⟩ hp
    simp only [mem_filter,mem_product] at hp ⊢
    exact ⟨⟨hp.1.2,diff_shape hp.1.1 hp.1.2 hp.2⟩,disjoint_sdiff⟩
  · rintro ⟨A,B⟩ hp
    simp only [mem_filter,mem_product] at hp ⊢
    exact ⟨⟨union_shape hp.1.1 hp.1.2 hp.2,hp.1.1⟩,subset_union_left⟩
  · rintro ⟨S,A⟩ hp
    exact Prod.ext (union_sdiff_of_subset (mem_filter.mp hp).2) rfl
  · rintro ⟨A,B⟩ hp
    have hd : Disjoint A B := (mem_filter.mp hp).2
    exact Prod.ext rfl (by ext p; simp only [Finset.mem_sdiff,mem_union]; have hh : p ∈ A → p ∉ B := fun e => disjoint_left.mp hd e; tauto)
  · rintro ⟨S,A⟩ hp
    have he : A ⊆ S := (mem_filter.mp hp).2
    change mon w S = mon w A * mon w (S \ A)
    unfold mon
    rw [←prod_union disjoint_sdiff,union_sdiff_of_subset he]
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
def realRow (u : ℕ) (t : Row) : Row := fun i => if u < i then t i else 0
def virtualWeight (u k : ℕ) (t : Row) :=
  ∏ i ∈ range k, if i < u then atomVal (i+1) (t (i+1)) * Real.exp (1/((i:ℝ)+1)) else 1

def amount (u k : ℕ) (V : Bins) (w : ℕ → ℝ) (t : Row) :=
  virtualWeight u k t * ∑ S ∈ shapes V k (realRow u t), mon w S

def onSet (U : Parts) (p : ℕ) : ℝ := if p ∈ U then 1 else 0

variable {V : Bins} {T S U : Parts} {k u : ℕ} {a b t : Row}

lemma onSet_hit (U S : Parts) : mon (onSet U) S = hit S U := by
  unfold hit
  split
  next h => exact prod_eq_one (fun p hp => ite_eq_left (h hp))
  next h =>
    obtain ⟨p,hp,he⟩ := not_subset.mp h
    exact prod_eq_zero hp (ite_eq_right he)

lemma realRow_add (u : ℕ) (a b : Row) :
    realRow u (a+b) = realRow u a + realRow u b := by
  funext i
  simp only [realRow,Pi.add_apply]
  split <;> simp

lemma size_realRow (u k : ℕ) (t : Row) : sizeRow (realRow u t) k ≤ sizeRow t k := by
  unfold sizeRow loadRow
  apply sum_le_sum
  intro i _
  exact Nat.mul_le_mul_right _ (by unfold realRow; split <;> omega)

lemma real_bounded (ht : Bounded k t) (u : ℕ) : Bounded k (realRow u t) := by
  intro i hi
  apply ht
  unfold realRow at hi
  split at hi <;> simp_all

lemma amount_eq (h : Apart V) (w : ℕ → ℝ) (u k : ℕ) (t : Row) :
    amount u k V w t = ∏ i ∈ range k, if i < u then
      atomVal (i+1) (t (i+1)) * Real.exp (1/((i:ℝ)+1))
    else ∑ S ∈ powersetCard (t (i+1)) (V i), mon w S := by
  rw [amount,sum_shapes h,virtualWeight,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i < u
  · simp [hi,realRow,show ¬u < i+1 by omega,mon]
  simp [hi,realRow,show u < i+1 by omega]

lemma sum_layer_on (U P : Parts) (j : ℕ) :
    (∑ S ∈ powersetCard j P, mon (onSet U) S) = ((U ∩ P).card.choose j:ℝ) := by
  simp_rw [onSet_hit,hit,←sum_filter]
  have he : (powersetCard j P).filter (fun S => S ⊆ U) = powersetCard j (U ∩ P) := by
    ext S
    simp only [mem_filter,mem_powersetCard,subset_inter_iff]
    tauto
  simp [he]

lemma amount_on (h : Apart V) (U : Parts) (u k : ℕ) (t : Row) :
    amount u k V (onSet U) t = profile (range u) k (hist V k U) t := by
  rw [amount_eq h,profile]
  apply prod_congr rfl
  intro i hi
  simp only [term,mem_range,hist_at V U (mem_range.mp hi),sum_layer_on]

lemma amount_dens (G : Mesh) {X : ℕ} (hx : 1 < X) (k : ℕ) (E : Parts) (t : Row) :
    amount G.u k (remove (G.bins X) E) dens t = G.modelRow k X E t :=
  amount_eq ((G.apart hx).remove _) dens _ _ _

lemma amount_split (h : Apart V) (w : ℕ → ℝ) (u k : ℕ) (a b : Row) :
    amount u k V w (a+b) =
      (virtualWeight u k (a+b) / chooseRow k (realRow u (a+b)) (realRow u a)) *
      ∑ A ∈ shapes V k (realRow u a), ∑ B ∈ shapes V k (realRow u b) with Disjoint A B,
        mon w A * mon w B := by
  rw [amount,realRow_add,←split_shapes h,←mul_assoc,div_mul_cancel₀ _ (choose_add_pos _ _ _).ne']
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
variable {P W Y A B T C : Parts} {q : ℕ}

def paint (P W Y : Parts) :=
  P.powerset.filter fun C => W ⊆ C ∧ Y ⊆ P \ C

lemma paint_mem : C ∈ paint P W Y ↔ C ⊆ P ∧ W ⊆ C ∧ Y ⊆ P \ C := by
  simp [paint]

lemma paint_disjoint (h : C ∈ paint P W Y) : Disjoint W Y := by
  obtain ⟨_,hw,hy⟩ := paint_mem.mp h
  exact disjoint_sdiff.mono hw hy

lemma paint_add (hw : W ⊆ P) (hy : Y ⊆ P) (hd : Disjoint W Y)
    (hc : C ∈ (P \ (W ∪ Y)).powerset) : W ∪ C ∈ paint P W Y := by
  have ha := mem_powerset.mp hc
  rw [paint_mem]
  refine ⟨union_subset hw (ha.trans sdiff_subset),subset_union_left,?_⟩
  intro p hp
  refine mem_sdiff.mpr ⟨hy hp,?_⟩
  intro h
  rcases mem_union.mp h with h|h
  · exact disjoint_left.mp hd h hp
  exact (mem_sdiff.mp (ha h)).2 (mem_union.mpr (Or.inr hp))

lemma paint_drop (h : C ∈ paint P W Y) : C \ W ∈ (P \ (W ∪ Y)).powerset := by
  obtain ⟨hc,_,hy⟩ := paint_mem.mp h
  rw [mem_powerset]
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨hc hx,?_⟩
  intro h
  exact (mem_sdiff.mp (hy ((mem_union.mp h).resolve_left hn))).2 hx

lemma paint_size (hw : W ⊆ P) (hy : Y ⊆ P) (hd : Disjoint W Y) :
    (paint P W Y).card = 2^(P.card - (W.card + Y.card)) := by
  have h := card_powerset (P \ (W ∪ Y))
  rw [card_sdiff_of_subset (union_subset hw hy),card_union_of_disjoint hd] at h
  rw [←h]
  apply card_nbij' (fun C => C \ W) (fun R => W ∪ R)
  · intro C hc; exact paint_drop hc
  · intro R hr; exact paint_add hw hy hd hr
  · intro C hc; exact union_sdiff_of_subset (paint_mem.mp hc).2.1
  · intro R hr
    ext x
    have h' : x ∈ R → x ∉ W :=
      fun hx h => (mem_sdiff.mp (mem_powerset.mp hr hx)).2 (mem_union.mpr (Or.inl h))
    simp only [Finset.mem_sdiff,mem_union]
    tauto

def tint (C W : Parts) : ℝ := if W ⊆ C then 2^W.card else 0

lemma paint_count (hw : W ⊆ P) (hy : Y ⊆ P) :
    (∑ C ∈ P.powerset, tint C W * tint (P \ C) Y) =
      if Disjoint W Y then (P.powerset.card:ℝ) else 0 := by
  have he : (∑ C ∈ P.powerset, tint C W * tint (P \ C) Y) =
      ∑ _C ∈ paint P W Y, (2:ℝ)^W.card * 2^Y.card := by
    rw [paint,sum_filter]
    apply sum_congr rfl
    intro C _
    by_cases h : W ⊆ C <;> by_cases h' : Y ⊆ P \ C <;> simp [tint,h,h']
  rw [he,sum_const,nsmul_eq_mul]
  split
  next hd =>
    have hk := card_le_card (union_subset hw hy)
    rw [card_union_of_disjoint hd] at hk
    rw [paint_size hw hy hd,card_powerset,Nat.cast_pow,Nat.cast_pow,
      Nat.cast_ofNat,←pow_add,←pow_add,Nat.sub_add_cancel hk]
  next hd =>
    have hz : paint P W Y = ∅ := eq_empty_of_forall_notMem fun _ hc => hd (paint_disjoint hc)
    simp [hz]

lemma paint_product (hw : W ⊆ P) (hy : Y ⊆ P) (x y : ℝ) :
    (∑ C ∈ P.powerset, (tint C W * x) * (tint (P \ C) Y * y)) =
      (P.powerset.card:ℝ) * (if Disjoint W Y then x*y else 0) := by
  simp_rw [mul_mul_mul_comm (tint _ W) x _ y]
  rw [←sum_mul,paint_count hw hy]
  split <;> ring
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
variable {P W Y A B S T E : Parts} {V : Bins} {k q : ℕ} {a b : Row}

lemma remove_heap (V : Bins) (k : ℕ) (E : Parts) :
    heap (remove V E) k = heap V k \ E := by
  ext p
  simp only [mem_heap,remove,Finset.mem_sdiff]
  tauto

lemma remove_shapes (V : Bins) (k : ℕ) (a : Row) (E : Parts) :
    shapes (remove V E) k a = (shapes V k a).filter fun S => Disjoint S E := by
  ext S
  rw [mem_filter,mem_shapes,mem_shapes,remove_heap]
  have he : S ⊆ heap V k \ E ↔ S ⊆ heap V k ∧ Disjoint S E := by
    rw [disjoint_left]
    exact ⟨fun hs => ⟨fun _ h => (mem_sdiff.mp (hs h)).1,fun _ h => (mem_sdiff.mp (hs h)).2⟩,
      fun ⟨h,g⟩ _ hp => mem_sdiff.mpr ⟨h hp,g hp⟩⟩
  rw [he]
  by_cases h : Disjoint S E
  · have he' : ∀ i, S ∩ remove V E i = S ∩ V i := by
      intro i
      ext p
      have hl : p ∈ S → p ∉ E := fun hp => disjoint_left.mp h hp
      simp only [mem_inter,remove,Finset.mem_sdiff]
      tauto
    simp_rw [he']
    tauto
  tauto

lemma proper_pair :
    (Disjoint A T ∧ q ∉ B ∧ Disjoint (T ∪ A) (insert q B)) ↔
      (q ∉ T ∧ Disjoint A (insert q T) ∧ Disjoint B (insert q T) ∧ Disjoint A B) := by
  simp only [disjoint_union_left,disjoint_insert_right,mem_union]
  rw [disjoint_comm (a := B) (b := T)]
  tauto

lemma tint_factor (ha : Disjoint A T) (hb : q ∉ B) (w : ℕ → ℝ) :
    (if Disjoint (T ∪ A) (insert q B) then mon w (T ∪ A)*mon w (insert q B) else 0) =
    if q ∉ T ∧ Disjoint A (insert q T) ∧ Disjoint B (insert q T) ∧ Disjoint A B then
      mon w T * w q * (mon w A * mon w B) else 0 := by
  simp only [←proper_pair]
  simp only [ha,hb,not_false_eq_true,true_and,mon,prod_union ha.symm,prod_insert hb]
  split <;> ring

def west (V : Bins) (k : ℕ) (a : Row) (T : Parts) :=
  (shapes V k a).filter fun A => Disjoint A T
def east (V : Bins) (k : ℕ) (b : Row) (q : ℕ) :=
  (shapes V k b).filter fun B => q ∉ B

lemma dye_pair (w : ℕ → ℝ) (V : Bins) (k : ℕ) (a b : Row) (T : Parts) (q : ℕ) :
    (∑ A ∈ west V k a T, ∑ B ∈ east V k b q,
      if Disjoint (T ∪ A) (insert q B) then mon w (T ∪ A)*mon w (insert q B) else 0) =
    if q ∉ T then mon w T * w q *
      (∑ A ∈ shapes (remove V (insert q T)) k a,
        ∑ B ∈ shapes (remove V (insert q T)) k b with Disjoint A B, mon w A * mon w B) else 0 := by
  by_cases hq : q ∉ T
  · rw [ite_eq_left hq,mul_sum,remove_shapes,remove_shapes,west,sum_filter,sum_filter]
    apply sum_congr rfl
    intro A _
    by_cases ha : Disjoint A T
    · rw [ite_eq_left ha,mul_sum,east,sum_filter,filter_filter,sum_filter]
      by_cases hA : Disjoint A (insert q T)
      · rw [ite_eq_left hA]
        apply sum_congr rfl
        intro B _
        by_cases hb : q ∉ B
        · rw [ite_eq_left hb,tint_factor ha hb]
          simp only [hq,hA,true_and,not_false_eq_true]
        have hn : ¬Disjoint B (insert q T) :=
          fun hh => hb (fun he => disjoint_left.mp hh he (mem_insert_self _ _))
        simp only [ite_eq_right hb,hn,false_and,ite_false]
      · rw [ite_eq_right hA]
        apply sum_eq_zero
        intro B _
        split
        next hb => simp only [tint_factor ha hb,hA,false_and,and_false,ite_false]
        rfl
    have hn : ¬ Disjoint A (insert q T) :=
      fun hA => ha (hA.mono_right (subset_insert _ _))
    simp only [ite_eq_right ha,ite_eq_right hn]
  rw [ite_eq_right hq]
  apply sum_eq_zero
  intro A ha
  apply sum_eq_zero
  intro B hb
  rw [tint_factor (mem_filter.mp ha).2 (mem_filter.mp hb).2,ite_eq_right (fun e => hq e.1)]
end Rosser

end Lift
end Profile

end Conjectures.QuadraticPrimes.MarkedCofactor

end
