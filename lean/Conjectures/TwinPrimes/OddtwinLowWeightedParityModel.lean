import Mathlib
import Conjectures.TwinPrimes.OddtwinLowSquareModel
open Finset TPLowSq
namespace RoughDecay
noncomputable section
def sign (y : ℕ) (m : Multiset ℕ) : ℝ := by
  classical
  exact if ∀ i ∈ m, y < i then (-1:ℝ)^m.card else 0
def S (y n : ℕ) : ℝ := ∑ p : Nat.Partition n, weight p.parts * sign y p.parts
def H (y n : ℕ) : ℝ := ∑ j ∈ range (n+1), S y j
lemma cons (y j : ℕ) (m : Multiset ℕ) :
    sign y (j ::ₘ m) = if y < j then -(sign y m) else 0 := by
  classical
  by_cases hj : y < j <;> by_cases hm : ∀ i ∈ m, y < i <;>
    simp [sign,Multiset.mem_cons,hj,hm,pow_succ,or_imp,forall_and] <;> split_ifs <;> simp_all
lemma recS (y n : ℕ) :
    (n:ℝ)* S y n = -(∑ j ∈ range (n-y), S y j) := by
  classical
  have e : (n:ℝ) * S y n = ∑ j ∈ Icc 1 n, ∑ q : Nat.Partition (n-j),
      weight q.parts * sign y (j ::ₘ q.parts) := by
    rw [← remove_one n (fun j m => sign y (j ::ₘ m))]
    unfold S
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    have hw : ∑ j ∈ p.parts.toFinset, (p.parts.count j:ℝ) * j = n := by
      have he := sum_multiset_map_count p.parts id
      simp only [Multiset.map_id',id_eq,p.parts_sum,smul_eq_mul] at he
      exact_mod_cast he.symm
    conv => lhs; rw [← hw, sum_mul]
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [Multiset.cons_erase (Multiset.mem_toFinset.mp hj)]
    ring
  rw [e]
  have e' (j : ℕ) : (∑ q : Nat.Partition (n-j),
      weight q.parts * sign y (j ::ₘ q.parts)) = if y < j then -(S y (n-j)) else 0 := by
    by_cases h : y < j <;> simp [cons,h,S]
  simp_rw [e']
  rw [← sum_filter,sum_neg_distrib]
  congr 1
  apply sum_bij (fun j _ => n-j)
  · intro i hi
    simp only [mem_filter,mem_Icc,mem_range] at *
    omega
  · intro i hi j hj he
    simp only [mem_filter,mem_Icc] at *
    omega
  · intro i hi
    refine ⟨n-i,?_,by simp only [mem_range] at hi;omega⟩
    simp only [mem_range,mem_filter,mem_Icc] at *
    omega
  · intro i _
    rfl

lemma H0 (y : ℕ) : H y 0 = 1 := by
  classical
  simp [H,S,weight,sign]

lemma recH (y n : ℕ) : (n:ℝ) * H y n = ∑ j ∈ Ico (n-y) n, H y j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : H y (n+1) = H y n + S y (n+1) := by unfold H;rw [sum_range_succ _ (n+1)]
    rw [e,mul_add,Nat.cast_succ,add_mul,one_mul,ih,← Nat.cast_succ,recS]
    by_cases hy : y ≤ n
    · rw [show n+1-y=n-y+1 by omega]
      change _ + _ + - H y (n-y) = _
      rw [← sum_Ico_succ_top (by omega : n-y ≤ n),sum_eq_sum_Ico_succ_bot (by omega : n-y < n+1)]
      ring
    · simp [show n+1-y=0 by omega,show n-y=0 by omega,sum_range_succ]

lemma bounds (y n : ℕ) : 0 ≤ H y n ∧ H y n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn,H0]
    have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    constructor
    · apply nonneg_of_mul_nonneg_right _ hn'
      rw [recH]
      exact sum_nonneg fun i hi => (ih i (mem_Ico.mp hi).2).1
    · apply le_of_mul_le_mul_left _ hn'
      rw [recH,mul_one]
      calc
        _ ≤ ∑ _i ∈ Ico (n-y) n, (1:ℝ) :=
          sum_le_sum fun i hi => (ih i (mem_Ico.mp hi).2).2
        _ ≤ n := by
          rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico]
          exact_mod_cast Nat.sub_le n (n-y)

lemma facbound {y : ℕ} (hy : 0 < y) (k n : ℕ) (hn : k*y ≤ n) :
    H y n * (k.factorial : ℝ) ≤ 1 := by
  induction k generalizing n with
  | zero => simpa using (bounds y n).2
  | succ k ih =>
    rw [Nat.succ_mul] at hn
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    have hh : (n:ℝ) * H y n * k.factorial ≤ y := by
      rw [recH,sum_mul]
      calc
        _ ≤ ∑ _i ∈ Ico (n-y) n, (1:ℝ) := by
          apply sum_le_sum
          intro i hi
          have ht := (mem_Ico.mp hi).1
          exact ih i (by omega)
        _ = y := by
          rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,show n-(n-y) = y by omega]
    apply le_of_mul_le_mul_left _ hn'
    rw [Nat.factorial_succ,Nat.cast_mul,mul_one]
    calc
      _ = (↑(k+1) : ℝ) * (n*H y n * (k.factorial:ℝ)) := by push_cast; ring
      _ ≤ ↑(k+1)*(y:ℝ) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ n := by exact_mod_cast (show (k+1)*y ≤ n by rw [Nat.succ_mul];exact hn)

theorem signed_decay {y n k : ℕ} (hy : 0 < y) (hn : (k+1)*y < n) :
    |(n:ℝ)*S y n| * k.factorial ≤ 1 := by
  have f : n-y=n-y-1+1 := by rw [Nat.succ_mul] at hn;omega
  rw [recS,abs_neg,f]
  change |H y (n-y-1)| * _ ≤ _
  rw [abs_of_nonneg (bounds _ _).1]
  apply facbound hy
  rw [Nat.succ_mul] at hn
  omega
end
end RoughDecay

open Finset TPLowSq PowerSeries
namespace RoughDecay
noncomputable section
abbrev P := PowerSeries ℝ
def eu (f : P) : P := mk (fun n => n * coeff n f)
def accum (y : ℕ) (F : ℕ → P) : P := mk fun n => ∑ j ∈ Ioc y n, coeff (n-j) (F j)

lemma product (f g : P) (n : ℕ) :
    coeff n (f*g) = ∑ i ∈ range (n+1), coeff i f * coeff (n-i) g := by
  rw [coeff_mul]
  exact Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g) n

lemma eu_mul (f g : P) : eu (f*g) = eu f * g + f * eu g := by
  ext n
  simp only [eu,map_add,product,coeff_mk,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hi))]
  ring

lemma accum_mul (y : ℕ) (F : ℕ → P) (g : P) :
    accum y F * g = accum y (fun j => F j * g) := by
  ext n
  rw [mul_comm,product]
  simp only [accum,coeff_mk]
  have ex (i : ℕ) : (∑ j ∈ Ioc y (n-i), coeff (n-i-j) (F j)) =
      ∑ j ∈ Ioc y n, if i+j ≤ n then coeff (n-i-j) (F j) else 0 := by
    rw [← sum_filter]
    congr 1
    ext j
    simp only [mem_filter,mem_Ioc]
    omega
  simp_rw [ex,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [← sum_filter,mul_comm,product]
  have t : {i ∈ range (n+1) | i+j ≤ n} = range (n-j+1) := by
    have hx := (mem_Ioc.mp hj).2
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [t]
  apply sum_congr rfl
  intro i _
  rw [show n-i-j=n-j-i by omega]

def B (y : ℕ) : P := mk (S y)
lemma B0 (y : ℕ) : constantCoeff (B y) = 1 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [B,S,weight,sign]

lemma euB (y : ℕ) : eu (B y) = -accum y (fun _ => B y) := by
  ext n
  simp only [eu,B,accum,map_neg,coeff_mk,recS]
  congr 1
  symm
  apply sum_bij (fun j _ => n-j)
  · intro i hi; simp at hi ⊢; omega
  · intro i hi j hj he; simp at hi hj; omega
  · intro i hi; simp at hi; exact ⟨n-i,mem_Ioc.mpr (by omega),by omega⟩
  · intro i _; rfl

def shift (f : ℕ → ℝ) (j : ℕ) := fun i => f (i+j)
def Z (y : ℕ) (f g : ℕ → ℝ) : P := mk fun n =>
  ∑ p : Nat.Partition n, weight p.parts * sign y p.parts * A p.parts f * A p.parts g
def M (y : ℕ) (f g : ℕ → ℝ) : P := Z y f g * (B y)⁻¹
lemma M_mul (y : ℕ) (f g : ℕ → ℝ) : M y f g * B y = Z y f g := by
  rw [M,mul_assoc,mul_comm ((B y)⁻¹),PowerSeries.mul_inv_cancel _ (by rw [B0];norm_num),mul_one]

lemma A_shift (m : Multiset ℕ) (f : ℕ → ℝ) (j : ℕ) :
    A (j ::ₘ m) f = A m f - A m (shift f j) := by
  rw [A_cons]
  simp only [A,shift,mul_sub,Multiset.sum_map_sub]

lemma euZ (y : ℕ) (f g : ℕ → ℝ) :
    eu (Z y f g) = accum y (fun j => Z y (shift f j) g + Z y f (shift g j) -
        Z y (shift f j) (shift g j) - Z y f g) := by
  ext n
  let F := fun (j : ℕ) (m : Multiset ℕ) =>
    sign y (j ::ₘ m) * A (j ::ₘ m) f * A (j ::ₘ m) g
  have e : coeff n (eu (Z y f g)) = ∑ j ∈ Icc 1 n, ∑ q : Nat.Partition (n-j),
      weight q.parts * F j q.parts := by
    rw [← remove_one n F, eu,coeff_mk,Z,coeff_mk,mul_sum]
    apply sum_congr rfl
    intro p _
    have hw : ∑ j ∈ p.parts.toFinset, (p.parts.count j:ℝ) * j = n := by
      have he := sum_multiset_map_count p.parts id
      simp only [Multiset.map_id',id_eq,p.parts_sum,smul_eq_mul] at he
      exact_mod_cast he.symm
    conv => lhs; rw [← hw, sum_mul]
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    unfold F
    rw [Multiset.cons_erase (Multiset.mem_toFinset.mp hj)]
    ring
  rw [e,accum,coeff_mk]
  have sub : Ioc y n ⊆ Icc 1 n := by
    intro i hi
    simp at hi ⊢
    omega
  rw [← sum_subset sub (f := fun j => ∑ q : Nat.Partition (n-j), weight q.parts * F j q.parts) (by
    intro i hi he
    have h : ¬ y < i := fun ht => he (mem_Ioc.mpr ⟨ht,(mem_Icc.mp hi).2⟩)
    simp [F,cons,h])]
  apply sum_congr rfl
  intro j hj
  simp only [map_add,map_sub,Z,coeff_mk,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  simp only [F,cons,ite_eq_left (mem_Ioc.mp hj).1,A_shift]
  ring

lemma euM (y : ℕ) (f g : ℕ → ℝ) :
    eu (M y f g) = accum y (fun j => M y (shift f j) g + M y f (shift g j) -
        M y (shift f j) (shift g j)) := by
  have hb : B y ≠ 0 := by
    intro h
    have e := B0 y
    rw [h,map_zero] at e
    exact zero_ne_one e
  apply mul_right_cancel₀ hb
  have e := eu_mul (M y f g) (B y)
  rw [M_mul,euZ,euB,mul_neg,mul_comm (M y f g),accum_mul] at e
  simp only [mul_comm (B y),M_mul] at e
  rw [accum_mul]
  simp only [sub_mul,add_mul,M_mul]
  rw [eq_sub_iff_add_eq.mpr e.symm]
  ext n
  simp only [accum,map_sub,map_neg,coeff_mk,sum_sub_distrib]
  ring

lemma M0 (y : ℕ) (f g : ℕ → ℝ) : coeff 0 (M y f g) = f 0 * g 0 := by
  have e := congrArg (coeff 0) (M_mul y f g)
  rw [product,sum_range_one,Nat.sub_zero] at e
  have h : coeff 0 (B y) = 1 := by rw [coeff_zero_eq_constantCoeff,B0]
  rw [h,mul_one] at e
  rw [e]
  simp [Z,A,weight,sign]

lemma recM (y n : ℕ) (f g : ℕ → ℝ) :
    n * coeff n (M y f g) = ∑ j ∈ Ioc y n, (coeff (n-j) (M y (shift f j) g) +
        coeff (n-j) (M y f (shift g j)) - coeff (n-j) (M y (shift f j) (shift g j))) := by
  have e := congrArg (coeff n) (euM y f g)
  simpa only [eu,accum,coeff_mk,map_add,map_sub] using e
end
end RoughDecay

open Finset TPLowSq PowerSeries
namespace RoughDecay
noncomputable section

lemma M_cut (y n : ℕ) (f g : ℕ → ℝ)
    (h : ∀ i j, n ≤ i+j → f i = 0 ∨ g j = 0) : coeff n (M y f g) = 0 := by
  induction n using Nat.strong_induction_on generalizing f g with
  | ind n ih =>
    by_cases hn : n = 0
    · rw [hn,M0]
      exact mul_eq_zero.mpr (h 0 0 (by omega))
    apply (mul_eq_zero.mp (show (n:ℝ)*coeff n (M y f g) = 0 from ?_)).resolve_left (by exact_mod_cast hn)
    rw [recM]
    apply sum_eq_zero
    intro j hj
    obtain ⟨_,_⟩ := mem_Ioc.mp hj
    have r := ih (n-j) (by omega)
    rw [r (shift f j) g (fun u v huv => h (u+j) v (by omega)),
        r f (shift g j) (fun u v huv => h u (v+j) (by omega)),
        r (shift f j) (shift g j) (fun u v huv => h (u+j) (v+j) (by omega))]
    ring

def a (y n : ℕ) : ℝ := if n = 0 then 1 else 3 / (y:ℝ) * (1+3/(y:ℝ))^(n-1)
lemma a_nn (y n : ℕ) : 0 ≤ a y n := by unfold a;split <;> positivity
lemma a_sum (y n : ℕ) : ∑ i ∈ range (n+1), a y i = (1+3/(y:ℝ))^n := by
  induction n with
  | zero => simp [a]
  | succ k ih =>
    rw [sum_range_succ _ (k+1),ih,pow_succ]
    simp [a];ring

def bounded (f : ℕ → ℝ) := ∀ i, |f i| ≤ 1
lemma sh_b {f : ℕ → ℝ} (h : bounded f) (j : ℕ) : bounded (shift f j) := fun i => h (i+j)

lemma M_bound {y : ℕ} (hy : 0<y) (n : ℕ) (f g : ℕ → ℝ) (hf : bounded f) (hg : bounded g) :
    |coeff n (M y f g)| ≤ a y n := by
  induction n using Nat.strong_induction_on generalizing f g with
  | ind n ih =>
    by_cases hn : n = 0
    · rw [hn,M0,abs_mul]
      simpa [a] using mul_le_mul (hf 0) (hg 0) (abs_nonneg _) zero_le_one
    have hnp : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
    apply le_of_mul_le_mul_left _ hnp
    conv => lhs; rw [← abs_of_pos hnp]
    rw [← abs_mul,recM]
    by_cases hny : n ≤ y
    · rw [Ioc_eq_empty_of_le hny,sum_empty,abs_zero]
      exact mul_nonneg hnp.le (a_nn y n)
    calc
      _ ≤ ∑ j ∈ Ioc y n, 3*a y (n-j) := by
        refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
        intro j hj
        have ht := (mem_Ioc.mp hj).1
        have r := ih (n-j) (by omega)
        refine le_trans (abs_sub _ _) (le_trans (add_le_add_left (abs_add_le _ _) _) ?_)
        linarith only [r (shift f j) g (sh_b hf j) hg,r f (shift g j) hf (sh_b hg j),
          r (shift f j) (shift g j) (sh_b hf j) (sh_b hg j)]
      _ = 3 * ∑ i ∈ range (n-y), a y i := by
        rw [mul_sum]
        apply sum_bij (fun j _ => n-j)
        · intro i hi; simp at hi ⊢; omega
        · intro i hi j hj he; simp at hi hj; omega
        · intro i hi; simp at hi; exact ⟨n-i,mem_Ioc.mpr (by omega),by omega⟩
        · intro i _; rfl
      _ ≤ 3 * ∑ i ∈ range (n-1+1), a y i := by
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
          (range_mono (by omega)) (fun i _ _ => a_nn y i)) (by norm_num)
      _ = y * a y n := by
        rw [a_sum,a,ite_eq_right hn]
        have hyp : (0:ℝ)<y := by exact_mod_cast hy
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_not_ge hny) (a_nn y n)

theorem Z_bound {y n k r : ℕ} (hy : 0 < y) (hr : 2*r ≤ n) (hn : (k+1)*y+r ≤ n)
    {f g : ℕ → ℝ} (hf : bounded f) (hg : bounded g)
    (h : ∀ i j, r ≤ i+j → f i = 0 ∨ g j = 0) :
    |(n:ℝ) * coeff n (Z y f g)| * k.factorial ≤ 2*(1+3/(y:ℝ))^n := by
  rw [← M_mul,product,mul_sum,← a_sum,mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)) ?_
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  by_cases hi' : r ≤ i
  · rw [M_cut y i f g (fun u v huv => h u v (by omega)),zero_mul,mul_zero,abs_zero,zero_mul]
    exact mul_nonneg (by norm_num) (a_nn y i)
  have e := signed_decay (y:=y) (n:=n-i) (k:=k) hy (by omega)
  have ee : (n:ℝ) ≤ 2 * (↑(n-i):ℝ) := by exact_mod_cast (show n ≤ 2*(n-i) by omega)
  rw [B,coeff_mk,abs_mul,abs_mul,Nat.abs_cast]
  calc
    _ ≤ 2 * (↑(n-i):ℝ) * (|coeff i (M y f g)| * |S y (n-i)|) * k.factorial := by
      gcongr
    _ = 2 * |coeff i (M y f g)| * (|(↑(n-i):ℝ)*S y (n-i)| * k.factorial) := by
      rw [abs_mul,Nat.abs_cast];ring
    _ ≤ 2 * a y i * 1 := by
      have ha := M_bound hy i f g hf hg
      have ht := a_nn y i
      gcongr
    _ = _ := mul_one _
end
end RoughDecay

open Finset TPLowSq PowerSeries
namespace RoughDecay
noncomputable section
def alt (n : ℕ) (m : Multiset ℕ) (V : Finset ↥(marks m)) :=
  ∑ S ∈ V.powerset, (-1:ℝ)^S.card * bump (∑ x ∈ S, (len m x:ℝ) / n)
def W (c : ℝ) (n : ℕ) (m : Multiset ℕ) :=
  c * (alt n m univ)^2 + ∑ x : ↥(marks m), if (len m x:ℝ)/n ≤ 24/1000
    then (len m x:ℝ)/n * (alt n m (univ.erase x))^2 else 0
def raw (c : ℝ) (y n : ℕ) :=
  ∑ p : Nat.Partition n, n * weight p.parts * (sign y p.parts * W c n p.parts)
def mark (y n j : ℕ) (m : Multiset ℕ) : ℝ :=
  if (j:ℝ)/n ≤ 24/1000 then sign y (j ::ₘ m) * (A m (probe n))^2 else 0
lemma alt_A (n : ℕ) (m : Multiset ℕ) (V : Finset ↥(marks m)) :
    alt n m V = A (V.val.map (len m)) (probe n) := by
  rw [← as_labels]
  unfold alt
  apply sum_congr rfl
  intro S _
  simp only [← sum_div, ← Nat.cast_sum, probe]

lemma erase_eq (y n : ℕ) (hn : 0<n) (m : Multiset ℕ) :
    n * weight m * (sign y m * (∑ x : ↥(marks m), if (len m x:ℝ)/n ≤ 24/1000
      then (len m x:ℝ)/n * (alt n m (univ.erase x))^2 else 0)) =
    weight m * ∑ j ∈ m.toFinset, (m.count j:ℝ) * j * mark y n j (m.erase j) := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  simp only [mul_assoc]
  rw [← by_len m (fun j => (j:ℝ) * mark y n j (m.erase j))]
  simp only [mul_sum]
  apply sum_congr rfl
  intro x _
  have hx := alt_A n m (Finset.univ.erase x)
  rw [show (Finset.univ.erase x).val = (Finset.univ.val.erase x) from rfl,
      Multiset.map_erase_of_mem (len m) _ (mem_univ x),stored] at hx
  have hm : len m x ∈ m := by
    have t := Multiset.mem_map_of_mem (len m) (show x ∈ univ.val from mem_univ x)
    rwa [stored] at t
  rw [hx,mark,Multiset.cons_erase hm]
  split
  · field_simp
  · ring

def T (y n m : ℕ) := coeff m (Z y (probe n) (probe n))

lemma raw_eq (c : ℝ) (y n : ℕ) (hn : 0 < n) :
    raw c y n = c*(n*T y n n) - ∑ j ∈ Icc 1 n,
      if y < j ∧ (j:ℝ)/n ≤ 24/1000 then T y n (n-j) else 0 := by
  have e : raw c y n = c*(n*T y n n) +
      ∑ j ∈ Icc 1 n, ∑ p : Nat.Partition (n-j), weight p.parts * mark y n j p.parts := by
    rw [← remove_one n (mark y n)]
    unfold raw T
    rw [Z,coeff_mk,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    rw [W,mul_add,mul_add,erase_eq y n hn,alt_A,stored]
    ring
  rw [e,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases h : y<j <;> by_cases h' : (j:ℝ)/n ≤ 24/1000 <;>
    simp [mark,h',cons,h,T,Z,← sum_neg_distrib,pow_two,mul_assoc]

lemma probe_bound (n : ℕ) : bounded (probe n) := by
  intro i
  unfold probe bump
  rw [abs_of_nonneg (by positivity)]
  exact min_le_left _ _
lemma probe_zero (n i : ℕ) (hn : 0<n) (hi : n ≤ 10*i) : probe n i = 0 := by
  have h : (0:ℝ)<n := by exact_mod_cast hn
  have e : (n:ℝ) ≤ 10*i := by exact_mod_cast hi
  have z : 8/100 ≤ (i:ℝ)/n := by rw [le_div_iff₀ h];linarith
  unfold probe bump
  rw [max_eq_right (by linarith)]
  norm_num
lemma T_bound {y n k m : ℕ} (hy : 0 < y) (hn : 20 ≤ n) (hk : 4*((k+1)*y) ≤ n)
    (hm : n ≤ 2*m) (hm' : m ≤ n) :
    (n:ℝ) * |T y n m| * k.factorial ≤ 4*(1+3/(y:ℝ))^n := by
  have z := Z_bound (n:=m) (r:=n/4) (k:=k) hy (by omega) (by omega) (probe_bound n) (probe_bound n)
    (by
      intro i j hij
      by_cases hi : n ≤ 10*i
      · exact Or.inl (probe_zero _ _ (by omega) hi)
      · exact Or.inr (probe_zero _ _ (by omega) (by omega)))
  rw [abs_mul,Nat.abs_cast] at z
  have hnm : (n:ℝ) ≤ 2*m := by exact_mod_cast hm
  calc
    _ ≤ (2*(m:ℝ)) * |T y n m| * k.factorial := by gcongr
    _ = 2 * ((m:ℝ) * |T y n m| * k.factorial) := by ring
    _ ≤ 2 * (2*(1+3/(y:ℝ))^m) := mul_le_mul_of_nonneg_left z (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc,show (2:ℝ)*2=4 by norm_num]
      gcongr
      exact le_add_of_nonneg_right (by positivity)

lemma raw_bound {c : ℝ} (hc : 0 < c) {y n k : ℕ} (hy : 0 < y) (hn : 20 ≤ n)
    (hk : 4*((k+1)*y) ≤ n) :
    |raw c y n| * k.factorial ≤ (c+1)*(4*(1+3/(y:ℝ))^n) := by
  have hh : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  rw [raw_eq c y n (by omega)]
  refine le_trans (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)) ?_
  rw [add_mul,add_mul c,one_mul]
  apply add_le_add
  · rw [abs_mul,abs_mul,abs_of_pos hc,Nat.abs_cast,mul_assoc]
    exact mul_le_mul_of_nonneg_left (T_bound hy hn hk (by omega) le_rfl) hc.le
  refine le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)) ?_
  apply le_of_mul_le_mul_left _ hh
  rw [sum_mul,mul_sum]
  calc
    _ ≤ ∑ _j ∈ Icc 1 n, (4*(1+3/(y:ℝ))^n) := by
      apply sum_le_sum
      intro j hj
      split
      · rename_i hj'
        rw [← mul_assoc]
        have h := (div_le_iff₀ hh).mp hj'.2
        have t : 2*j ≤ n := by exact_mod_cast (show (2:ℝ)*j ≤ n by linarith)
        exact T_bound hy hn hk (by omega) (Nat.sub_le _ _)
      · rw [abs_zero,zero_mul,mul_zero]; positivity
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Icc];simp
end
end RoughDecay

open Finset TPLowSq PowerSeries Filter
namespace RoughDecay
noncomputable section

lemma raw_exp {c : ℝ} (hc : 0<c) {n y k : ℕ} (hy : 0<y) (hn : 20 ≤ n)
    (hk : 4*((k+1)*y) ≤ n) (hu : n < (4*y)*(k+2)) :
    |raw c y n| ≤ ((c+1)*4*Real.exp 24)*(Real.exp 12 ^ k / k.factorial) := by
  have l : (n:ℝ) < 4*y*(k+2:ℝ) := by exact_mod_cast hu
  have h : (1+3/(y:ℝ))^n ≤ Real.exp 24 * Real.exp 12 ^ k := by
    have yp : (0:ℝ)<y := by exact_mod_cast hy
    calc
      _ ≤ Real.exp (3/(y:ℝ)) ^ n := by
        gcongr
        rw [add_comm]
        exact Real.add_one_le_exp _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add, Real.exp_le_exp, ← mul_div_assoc,
          div_le_iff₀ yp]
        linarith
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ) < k.factorial)]
  apply (raw_bound hc hy hn hk).trans
  calc
    _ ≤ (c+1)*(4*(Real.exp 24 * Real.exp 12 ^ k)) := by gcongr
    _ = _ := by ring

lemma raw_limit {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ δ →
    ∀ᶠ n : ℕ in atTop, |raw c (min ⌊κ*n⌋₊ (n-1)) n| ≤ ε := by
  have t := ((Real.summable_pow_div_factorial (Real.exp 12)).tendsto_atTop_zero).const_mul
    ((c+1)*4*Real.exp 24)
  rw [mul_zero] at t
  obtain ⟨N,hN⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds he))
  refine ⟨1/(((N:ℝ)+1)*4),by positivity,?_⟩
  intro κ hκ hk
  obtain ⟨A,hA⟩ := exists_nat_gt (1/κ)
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop 20] with n hn hn'
  let y := min ⌊κ*n⌋₊ (n-1)
  have hy : 0 < y := by
    have e : 1 ≤ ⌊κ*n⌋₊ := by
      apply Nat.le_floor
      have u : 1/κ < (n:ℝ) := hA.trans_le (by exact_mod_cast hn)
      rw [div_lt_iff₀ hκ] at u
      rw [Nat.cast_one,mul_comm]
      exact u.le
    exact lt_min (by omega) (by omega)
  have e : (y:ℝ) ≤ κ*n := by
    exact le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le (by positivity))
  have k0 : (N+1) ≤ n/(4*y) := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have u := (le_div_iff₀ (by positivity : (0:ℝ)<((N:ℝ)+1)*4)).mp hk
    have v := mul_le_mul_of_nonneg_right u (by positivity : (0:ℝ) ≤ n)
    have w := mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ (N+1:ℝ)*4)
    exact_mod_cast (show ((N:ℝ)+1)*(4*y) ≤ n by linarith)
  let k := n/(4*y)-1
  have kp : k+1 = n/(4*y) := by unfold k; omega
  have kl : 4*((k+1)*y) ≤ n := by
    rw [kp,show 4*(n/(4*y)*y) = n/(4*y)*(4*y) by ring]
    exact Nat.div_mul_le_self _ _
  have ku : n < 4*y*(k+2) := by
    rw [show k+2 = n/(4*y)+1 by omega]
    exact Nat.lt_mul_div_succ _ (by positivity)
  exact (raw_exp hc hy hn' kl ku).trans (hN k (by omega)).le

end
end RoughDecay



theorem Conjectures.TwinPrimes.OddtwinLowWeightedParityModel : (by
  classical
  exact ∀ c : ℝ, 0 < c →
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let g := fun t : ℝ => min 1 (max (8/100-t) 0 / (56/1000))
    let alt := fun (n : ℕ) (m : Multiset ℕ) (V : Finset ↥(labels m)) =>
      ∑ S ∈ V.powerset, (-1:ℝ)^S.card * g (∑ x ∈ S, wt n m x)
    let W := fun (n : ℕ) (m : Multiset ℕ) (V : Finset ↥(labels m)) =>
      c * (alt n m V)^2 + ∑ x ∈ V, if wt n m x ≤ 24/1000
        then wt n m x * (alt n m (V.erase x))^2 else 0
    let pos := fun (n : ℕ) (m : Multiset ℕ) => W n m Finset.univ
    let signed := fun (n : ℕ) (m : Multiset ℕ) => (-1:ℝ)^m.card * pos n m
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, |model κ n (signed n)| ≤ ε) := by
  classical
  intro c hc labels wt y model g alt W pos signed ε he
  obtain ⟨δ,hδ,hd⟩ := RoughDecay.raw_limit hc he
  refine ⟨δ,hδ,?_⟩
  intro κ hκ hκ'
  filter_upwards [hd κ hκ hκ'] with n hn
  have mm : model κ n (signed n) = RoughDecay.raw c (y κ n) n := by
    unfold model RoughDecay.raw
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases hp : ∀ j ∈ p.parts, y κ n < j
    · rw [ite_eq_left hp,RoughDecay.sign,ite_eq_left hp]
      rfl
    · rw [ite_eq_right hp,RoughDecay.sign,ite_eq_right hp,zero_mul,mul_zero]
  rw [mm]
  exact hn
