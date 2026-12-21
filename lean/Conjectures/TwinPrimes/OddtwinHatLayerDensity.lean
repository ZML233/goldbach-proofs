import Mathlib
import Conjectures.TwinPrimes.OddtwinLowSquareModel
import Conjectures.TwinPrimes.OddtwinHatModelLayers

/- An explicit finite estimate. The Buchstab recursion below follows from
   marking one cycle, and the split uses the verified marked-cycle formula.
   The tangent at 400/227 leaves room for the endpoint and mesh errors. -/
open Finset TPLowSq HatLayers
namespace HatDensity
noncomputable section
open scoped Classical

def rgh (l : ℕ) (x : M) : ℝ := if ∀ j ∈ x, l < j then 1 else 0
def R (l n : ℕ) := P n (rgh l)
lemma nonneg (l n : ℕ) : 0 ≤ R l n := by
  unfold R P
  refine sum_nonneg fun p _ => mul_nonneg (weight_nonneg _) ?_
  unfold rgh
  split <;> norm_num

lemma first (l : ℕ) : R l 0 = 1 := by simp [R, Pzero, rgh]

lemma rec_sum (l n : ℕ) : (n:ℝ) * R l n = ∑ k ∈ range (n-l), R l k := by
  unfold R
  rw [prec]
  have h (j : ℕ) : P (n-j) (fun x => rgh l (j ::ₘ x)) =
      if l < j then P (n-j) (rgh l) else 0 := by
    by_cases e : l < j
    · simp [rgh,e]; rfl
    · simp [P,rgh,e]
  simp_rw [h]
  rw [← sum_filter, show (Icc 1 n).filter (fun j => l < j) = Ico (l+1) (n+1) by
    ext j; simp; omega, sum_Ico_eq_sum_range, show n+1-(l+1)=n-l by omega]
  rw [← sum_range_reflect (fun k => P k (rgh l)) (n-l)]
  refine sum_congr rfl fun k _ => ?_
  rw [show n-(l+1+k)=n-l-1-k by omega]

lemma low {l n : ℕ} (hn : 0 < n) (h : n ≤ l) : R l n = 0 := by
  have t := rec_sum l n
  rw [Nat.sub_eq_zero_of_le h,range_zero,sum_empty] at t
  exact (mul_eq_zero.mp t).resolve_left (by positivity)

lemma unit {l n : ℕ} (h : l < n) (e : n ≤ 2*l+1) : (n:ℝ)*R l n = 1 := by
  rw [rec_sum, sum_eq_single_of_mem 0 (by simp; omega), first]
  exact fun k hk h0 => low (by omega) (by have := mem_range.mp hk; omega)

lemma step {l n : ℕ} (h : l ≤ n) :
    ((n+1:ℕ):ℝ)*R l (n+1) = (n:ℝ)*R l n + R l (n-l) := by
  rw [rec_sum,rec_sum,show n+1-l=n-l+1 by omega,sum_range_succ]

lemma log_step {x y : ℝ} (hy : 0 < y) (hx : y ≤ x) :
    (x-y)/x ≤ Real.log x - Real.log y := by
  have hp := hy.trans_le hx
  have h := Real.log_le_sub_one_of_pos (div_pos hy hp)
  rw [Real.log_div hy.ne' hp.ne'] at h
  rw [sub_div,div_self hp.ne']
  linarith

lemma log_range {l n : ℕ} (hl : 0 < l) (lo : 2*l+1 ≤ n) (hi : n ≤ 3*l+2) :
    (n:ℝ)*R l n ≤ 1 + Real.log (((n:ℝ)-l-1)/l) := by
  induction n,lo using Nat.le_induction with
  | base =>
    rw [unit (by omega) le_rfl]
    push_cast
    rw [show 2*(l:ℝ)+1-l-1=l by ring, div_self (by positivity),Real.log_one,add_zero]
  | succ n h ih =>
    rw [step (by omega)]
    have ih' := ih (by omega)
    have hs := unit (l:=l) (n:=n-l) (by omega) (by omega)
    rw [Nat.cast_sub (by omega)] at hs
    have hy : 0 < (n:ℝ)-l-1 := by
      have : (l:ℝ)+1<n := by exact_mod_cast (show l+1<n by omega)
      linarith
    have hx : 0 < (n:ℝ)-l := by linarith
    have hR : R l (n-l) = 1/((n:ℝ)-l) := (eq_div_iff hx.ne').mpr (by rwa [mul_comm])
    have hh := log_step hy (show (n:ℝ)-l-1 ≤ n-l by linarith)
    rw [show (n:ℝ)-l-(n-l-1)=1 by ring] at hh
    rw [Real.log_div hy.ne' (by positivity)] at ih'
    rw [hR,Nat.cast_add,Nat.cast_one,show (n:ℝ)+1-l-1=n-l by ring, Real.log_div hx.ne' (by positivity)]
    linarith

end
end HatDensity

open Finset TPLowSq HatLayers
namespace HatDensity
noncomputable section
open scoped Classical

def C : ℝ := 227/400
lemma Cpos : 0 < C := by norm_num [C]
lemma slope {x : ℝ} (hx : 0 < x) : 1 + Real.log x ≤ C * (1+x) := by
  have hc : Real.log (1/C) ≤ C := by
    have := Real.sum_le_exp_of_nonneg Cpos.le 6
    apply (Real.log_le_iff_le_exp (div_pos one_pos Cpos)).mpr
    exact le_trans (by norm_num [C,sum_range_succ,Nat.factorial]) this
  have h := Real.log_le_sub_one_of_pos (mul_pos Cpos hx)
  rw [Real.log_mul Cpos.ne' hx.ne'] at h
  rw [one_div,Real.log_inv] at hc
  linarith

lemma cap {l n : ℕ} (hl : 0 < l) (lo : 2*l ≤ n) : R l n ≤ C / l := by
  have hp : (0:ℝ) < l := by exact_mod_cast hl
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    apply le_of_mul_le_mul_left _ hn
    by_cases he : n ≤ 2*l+1
    · rw [unit (by omega) he]
      rw [← mul_div_assoc,le_div_iff₀ hp]
      have h : (2:ℝ)*l ≤ n := by exact_mod_cast lo
      unfold C
      linarith
    by_cases hm : n ≤ 3*l+2
    · refine (log_range hl (by omega) hm).trans ?_
      have h1 : (2:ℝ)*l+1 < n := by exact_mod_cast (show 2*l+1<n by omega)
      apply (slope (div_pos (by linarith) hp)).trans
      field_simp
      linarith [Cpos]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have h1 := ih k (by omega) (by omega) (by exact_mod_cast (show 0<k by omega))
    have h2 := ih (k-l) (by omega) (by omega) (by exact_mod_cast (show 0<k-l by omega))
    rw [step (by omega), Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) h2

lemma refined {l n : ℕ} (hl : 0 < l) (lo : 2*l+1 ≤ n) :
    (n:ℝ) * R l n ≤ 1 + Real.log (((n:ℝ)-l)/l) +
      max ((n:ℝ)-3*l) 0 / l := by
  have hp : (0:ℝ) < l := by exact_mod_cast hl
  induction n,lo using Nat.le_induction with
  | base =>
    rw [unit (by omega) le_rfl]
    have he : (1:ℝ) ≤ ((((2*l+1:ℕ):ℝ))-l)/l := by
      rw [le_div_iff₀ hp]
      push_cast
      linarith
    exact (le_add_of_nonneg_right (Real.log_nonneg he)).trans (le_add_of_nonneg_right (by positivity))
  | succ n h ih =>
    have h₀ : 2*(l:ℝ)+1 ≤ n := by exact_mod_cast h
    by_cases ht : n+1 ≤ 3*l+2
    · apply (log_range hl (by omega) ht).trans
      apply le_add_of_le_of_nonneg _ (by positivity)
      apply add_le_add_right
      apply Real.log_le_log (div_pos (by push_cast;linarith) hp)
      exact div_le_div_of_nonneg_right (by linarith) hp.le
    have ha : 3*(l:ℝ)+2 ≤ n := by exact_mod_cast (show 3*l+2 ≤ n by omega)
    have hb : Real.log (((n:ℝ)-l)/l) ≤ Real.log ((((n+1:ℕ):ℝ)-l)/l) := by
      apply Real.log_le_log (div_pos (by linarith) hp)
      exact div_le_div_of_nonneg_right (by push_cast; linarith) hp.le
    rw [step (by omega)]
    have hg : R l (n-l) ≤ 1/(l:ℝ) :=
      (cap hl (by omega)).trans (div_le_div_of_nonneg_right (by norm_num [C]) hp.le)
    apply (add_le_add ih hg).trans
    rw [max_eq_left (by linarith),max_eq_left (by push_cast;linarith),add_assoc,← add_div,
        show (n:ℝ) - 3*l + 1 = ((n+1:ℕ):ℝ) - 3*l by push_cast; ring]
    linarith
end
end HatDensity

open Finset TPLowSq HatLayers
namespace HatDensity
noncomputable section
open scoped Classical

def K : ℝ := 10001/10000
lemma Kpos : 0 < K := by norm_num [K]
lemma margin {l v : ℕ} (hl : 0 < l) (hv : 0 < v) {x : ℝ}
    (hx : 1 ≤ x) (h3 : (v:ℝ)/l ≤ 3 + 1/100000)
    (hxv : (v:ℝ)/l ≤ x + 1 + 1/100000) :
    (v:ℝ) * R l v ≤ K * (1 + Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hp : (0:ℝ) < l := by positivity
  have hy := Real.log_nonneg hx
  by_cases he : v ≤ 2*l+1
  · by_cases he' : l < v
    · rw [unit he' he]; unfold K; linarith
    · rw [low hv (not_lt.mp he'), mul_zero]; unfold K; linarith
  refine (refined hl (by omega)).trans ?_
  have ht : max ((v:ℝ)-3*l) 0 / l ≤ 1/100000 := by
    rw [div_le_iff₀ hp]
    rw [div_le_iff₀ hp] at h3
    exact max_le (by linarith) (by positivity)
  let y := ((v:ℝ)-l)/l
  have hv' : 2*(l:ℝ)+1 < v := by exact_mod_cast (show 2*l+1<v by omega)
  have hy0 : 0 < y := div_pos (by linarith) hp
  have hxy : y ≤ x + 1/100000 := by
    unfold y
    rw [sub_div,div_self hp.ne']
    linarith
  have hxy' : y / x ≤ 1 + 1/100000 := (div_le_iff₀ hx0).mpr (by linarith)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [Real.log_div hy0.ne' hx0.ne'] at hlog
  change 1 + Real.log y + _ ≤ _
  unfold K
  linarith

def slack : ℝ := 1/1000000000000
def idx (L : ℝ) (n : ℕ) := ⌊L*n-1⌋₊
lemma idx_lo (L : ℝ) (n : ℕ) : L*n-2 ≤ (idx L n : ℝ) := by
  unfold idx
  linarith [Nat.lt_floor_add_one (L*n-1)]

lemma scale_cut {w : ℝ} {l d : ℕ} (hw : 1000000000 ≤ w)
    (hd : 360 ≤ d) (hl : (d:ℝ)*w - w/10000000 ≤ l) :
    0 < l ∧ (d:ℝ)*w ≤ (1+1/1000000)*(l:ℝ) := by
  have hdd : (360:ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 360*w ≤ (d:ℝ)*w := mul_le_mul_of_nonneg_right hdd (by linarith)
  constructor
  · exact_mod_cast (show (0:ℝ) < l by linarith)
  · linarith

lemma scaled_hi {w : ℝ} {l d v i : ℕ} (hw : 1000000000 ≤ w)
    (hd : 360 ≤ d) (hi : i < 3420) (hl : (d:ℝ)*w - w/10000000 ≤ l)
    (h : (v:ℝ) ≤ (i+1:ℝ)*w) :
    (v:ℝ)/l ≤ ((i:ℝ)+1)/d + 1/100000 := by
  obtain ⟨hp,hb⟩ := scale_cut hw hd hl
  have hd' : (360:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  have hi' : (i:ℝ) < 3420 := by exact_mod_cast hi
  let x := ((i:ℝ)+1)/d
  have xa : x ≤ 10 := (div_le_iff₀ hd0).mpr (by linarith)
  rw [div_le_iff₀ (by positivity : (0:ℝ) < l)]
  calc
    _ ≤ x * ((d:ℝ)*w) := by unfold x; rwa [← mul_assoc,div_mul_cancel₀ _ hd0.ne']
    _ ≤ x * ((1+1/1000000)*(l:ℝ)) := mul_le_mul_of_nonneg_left hb (by unfold x; positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by change x * (1+1/1000000) ≤ x + 1/100000; linarith)
        (by positivity)

end
end HatDensity

open Finset TPLowSq HatLayers
namespace HatDensity
noncomputable section
open scoped Classical

def profile (fine : Bool) : ℕ → ℕ → ℝ := if fine then (fun i d : ℕ =>
      let top : ℝ := 71/(125*(d:ℝ))
      if i+1 ≤ 2*d then 1/(i:ℝ)
      else if 2*d ≤ i ∧ i+1 ≤ 3*d then min top ((1 + Real.log (((i:ℝ)+1-d)/d)) / i)
      else max (1/(i:ℝ)) top) else (fun i d : ℕ =>
      let top : ℝ := 71/(125*(d:ℝ))
      if i+1 ≤ 2*d then 1/(i:ℝ)
      else max (1/(i:ℝ)) top)

lemma profile_nn (f : Bool) {i d : ℕ} (hi : 0 < i) (hd : 0 < d) :
    0 ≤ profile f i d := by
  have h₁ : 0 < (d:ℝ) := by positivity
  have h₂ : 0 ≤ 1/(i:ℝ) := by positivity
  have h (hl : 2*d ≤ i) : 0 ≤ (1 + Real.log (((i:ℝ)+1-d)/d))/i := by
    have hl' : 2*(d:ℝ) ≤ i := by exact_mod_cast hl
    have := Real.log_nonneg (show 1 ≤ ((i:ℝ)+1-d)/d from (le_div_iff₀ h₁).mpr (by linarith))
    positivity
  cases f <;> simp only [profile,Bool.false_eq_true,ite_false,ite_true] <;> split_ifs
  all_goals first | exact h₂ | exact le_max_of_le_left h₂ | exact le_min (by positivity) (h (by omega))

lemma profile_bound {w : ℝ} {l d v i : ℕ} (hw : 1000000000 ≤ w)
    (hd : 360 ≤ d) (hi0 : 0 < i) (hi : i < 3420)
    (hl : (d:ℝ)*w - w/10000000 ≤ l) (hl' : (l:ℝ) ≤ d*w)
    (h0 : (i:ℝ)*w ≤ v) (h : (v:ℝ) ≤ (i+1:ℝ)*w) (f : Bool) :
    w * R l v ≤ K * profile f i d := by
  have hw' : 0 < w := by linarith
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0<d by omega)
  have hi' : (0:ℝ) < i := by positivity
  have hv : 0 < v := by exact_mod_cast (show (0:ℝ) < v from (mul_pos hi' hw').trans_le h0)
  obtain ⟨hp,hb⟩ := scale_cut hw hd hl
  have hh := scaled_hi hw hd hi hl h
  have mrg (x : ℝ) (hx : 1 ≤ x) (hx' : x ≤ 2) (he : ((i:ℝ)+1)/d ≤ x+1) :
      w * R l v ≤ K * ((1 + Real.log x)/i) := by
    rw [← mul_div_assoc, le_div_iff₀ hi', mul_comm _ (i:ℝ), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h0 (nonneg l v)).trans
      (margin hp hv hx (by linarith) (by linarith))
  by_cases he : i+1 ≤ 2*d
  · have he' : (i:ℝ) + 1 ≤ 2*(d:ℝ) := by exact_mod_cast he
    have h1 := mrg 1 le_rfl (by norm_num) ((div_le_iff₀ hd').mpr (by linarith))
    cases f <;> simpa [profile,he] using h1
  have he' : 2*(d:ℝ) ≤ i := by exact_mod_cast (show 2*d ≤ i by omega)
  have hv' : 2*l ≤ v := by
    have hx := mul_le_mul_of_nonneg_right he' hw'.le
    exact_mod_cast (show (2:ℝ)*l ≤ v by linarith)
  have ht : w * R l v ≤ K * (71/(125*(d:ℝ))) := by
    apply (mul_le_mul_of_nonneg_left (cap hp hv') hw'.le).trans
    unfold C K
    have hlp : 0 < (l:ℝ) := by positivity
    field_simp
    linarith
  have mx : w * R l v ≤ K * max (1/(i:ℝ)) (71/(125*(d:ℝ))) :=
    ht.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) Kpos.le)
  cases f with
  | false => simpa [profile,he] using mx
  | true =>
    simp only [profile,ite_true,ite_eq_right he]
    split
    · rename_i hc
      have hc' : (i:ℝ)+1 ≤ 3*(d:ℝ) := by exact_mod_cast hc.2
      rw [mul_min_of_nonneg _ _ Kpos.le]
      refine le_min ht (mrg _ ((le_div_iff₀ hd').mpr (by linarith))
        ((div_le_iff₀ hd').mpr (by linarith)) ?_)
      rw [sub_div,div_self hd'.ne']
      linarith
    · exact mx

end
end HatDensity

open Finset TPLowSq HatLayers
namespace HatDensity
noncomputable section
open scoped Classical

def w (n : ℕ) : ℝ := (n:ℝ)/7200
def win (n i : ℕ) := Finset.Ico ⌈(i:ℝ)*w n⌉₊ ⌈((i:ℝ)+1)*w n⌉₊

lemma win_mem {n i v : ℕ} :
    v ∈ win n i ↔ (i:ℝ)*w n ≤ v ∧ (v:ℝ) < (i+1:ℝ)*w n := by
  simp [win,Nat.ceil_le,Nat.lt_ceil]

lemma win_iff {n i v : ℕ} (hn : 0 < (n:ℝ)) :
    v ∈ win n i ↔ (v:ℝ)/n ∈ box i := by
  rw [win_mem]
  unfold HatLayers.box w
  simp only [Set.mem_Ico,le_div_iff₀ hn, div_lt_iff₀ hn]
  constructor <;> intro ⟨u,v⟩ <;> constructor <;> linarith

lemma win_sum {n : ℕ} (hw : 1000000000 ≤ w n) (i a : ℕ) :
    (∑ v ∈ win n i, hat i a ((v:ℝ)/n)) ≤ K * w n / 2 := by
  have hw' : 0 < w n := by linarith
  have hn : 0 < (n:ℝ) := by unfold w at hw'; linarith
  let l := ⌈(i:ℝ)*w n⌉₊
  let u := ⌈((i:ℝ)+1)*w n⌉₊
  let N := u-l
  have hle : l ≤ u := Nat.ceil_mono (by linarith)
  have hl : (i:ℝ)*w n ≤ l := Nat.le_ceil _
  have hu : ((i:ℝ)+1)*w n ≤ u := Nat.le_ceil _
  have hl' : (l:ℝ) < (i:ℝ)*w n+1 := Nat.ceil_lt_add_one (by positivity)
  have hu' : (u:ℝ) < ((i:ℝ)+1)*w n+1 := Nat.ceil_lt_add_one (by positivity)
  have hsize : (N:ℝ) = (u:ℝ) - l := Nat.cast_sub hle
  have hcnt : (N:ℝ) ≤ w n + 1 := by linarith
  let f := fun j : ℕ => hat i a (((l+j:ℕ):ℝ)/n)
  have hval (t : ℕ) : w n * (7200*((t:ℝ)/n)) = t := by unfold w; field_simp
  have hpair (j : ℕ) (hj : j ∈ range N) :
      w n * (f j + f (N-1-j)) ≤ w n + 1 := by
    have he : (((l+j:ℕ):ℝ)+((l+(N-1-j):ℕ):ℝ)) = (l:ℝ) + u - 1 := by
      have e := mem_range.mp hj
      rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
      push_cast
      linarith
    unfold f hat
    split <;> rw [mul_add, mul_sub, mul_sub, hval, hval] <;> linarith
  have hs : w n * ((∑ j ∈ range N, f j) + ∑ j ∈ range N, f j) ≤ (N:ℝ)*(w n+1) := by
    conv_lhs => rhs; rhs; rw [← sum_range_reflect f]
    rw [← sum_add_distrib,mul_sum]
    exact (sum_le_sum hpair).trans (by simp [mul_add])
  have hh : (w n+1)*(w n+1) ≤ w n * (K*w n) := by
    unfold K
    nlinarith [mul_le_mul_of_nonneg_right hw hw'.le]
  have hf := hs.trans ((mul_le_mul_of_nonneg_right hcnt (by positivity)).trans hh)
  have hz := le_of_mul_le_mul_left hf hw'
  unfold win
  rw [sum_Ico_eq_sum_range]
  change (∑ j ∈ range N, f j) ≤ _
  linarith

end
end HatDensity

open Finset TPLowSq HatLayers
namespace HatDensity
noncomputable section
open scoped Classical

def cut (d : ℕ) := (d:ℝ)/7200 - slack
def density (f : Bool) (i d : ℕ) := K^2 * profile f i d / 2

lemma dens_nn (f : Bool) {i d : ℕ} (hi : 0 < i) (hd : 0 < d) :
    0 ≤ density f i d := div_nonneg (mul_nonneg (sq_nonneg _) (profile_nn f hi hd)) (by norm_num)

lemma score_nn (n i a : ℕ) (L : ℝ) (v : ℕ) : 0 ≤ score n i a L v := by
  rw [← get_score]
  unfold P
  exact sum_nonneg fun _ _ => mul_nonneg (weight_nonneg _) (mark_nn _ _ _ _ _)

lemma idx_ok {L : ℝ} {n v : ℕ} (hn : 0 < (n:ℝ)) (hv : 0 < v)
    (he : L ≤ (v:ℝ)/n) : idx L n < v := by
  rw [le_div_iff₀ hn] at he
  unfold idx
  exact (Nat.floor_lt' hv.ne').mpr (by linarith)

lemma mark_prob {n i a v : ℕ} {L : ℝ} (hn : 0 < (n:ℝ)) (hw : v ∈ win n i) :
    score n i a L v ≤ hat i a ((v:ℝ)/n) * R (idx L n) v := by
  have h := (win_iff hn).mp hw
  rw [score, ite_eq_left h]
  refine mul_le_mul_of_nonneg_left ?_ (hat_nn h _)
  unfold R P rgh
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => weight_nonneg _)
  intro p hp
  obtain ⟨hu,e⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hu,fun v hv => idx_ok hn (p.parts_pos hv) (e v hv)⟩

lemma scale_ready {n d : ℕ} (hw : 1000000000 ≤ w n) (hd : 360 ≤ d) :
    (d:ℝ)*w n - w n/10000000 ≤ idx (cut d) n ∧ (idx (cut d) n:ℝ) ≤ d * w n := by
  have han : (360:ℝ) ≤ d := by exact_mod_cast hd
  have hb := mul_le_mul_of_nonneg_right han (show 0 ≤ w n by linarith)
  have hv : 0 ≤ cut d*n-1 := by unfold cut slack; unfold w at hw hb; linarith
  have hl := idx_lo (cut d) n
  have hu : (idx (cut d) n:ℝ) ≤ cut d*n-1 := Nat.floor_le hv
  unfold w at hw ⊢
  unfold cut slack at hu hl ⊢
  constructor <;> linarith

lemma box_bound {n i d : ℕ} (hw : 1000000000 ≤ w n) (hd : 360 ≤ d)
    (hi₀ : 0 < i) (hi : i < 3420) (a : ℕ) (f : Bool) :
    (∑ v ∈ range (n+1), score n i a (cut d) v) ≤ density f i d := by
  have hw' : 0 < w n := by linarith
  have hn : 0 < (n:ℝ) := by unfold w at hw'; linarith
  have hp := profile_nn f hi₀ (show 0<d by omega)
  have hx : 0 ≤ K * profile f i d := mul_nonneg Kpos.le hp
  obtain ⟨hl,hl'⟩ := scale_ready hw hd
  apply le_of_mul_le_mul_left _ hw'
  rw [mul_sum]
  calc
    _ ≤ ∑ v ∈ win n i, (K * profile f i d) * hat i a ((v:ℝ)/n) := by
      rw [← sum_filter_of_ne (p := fun v => v ∈ win n i) (by
        intro v _ hv
        by_contra e
        exact hv (by rw [score,ite_eq_right (mt (win_iff hn).mpr e),mul_zero]))]
      refine le_trans (sum_le_sum (fun v hv => ?_)) (sum_le_sum_of_subset_of_nonneg
        (show (range (n+1)).filter (fun v => v ∈ win n i) ⊆ win n i from
          fun v hv => (mem_filter.mp hv).2) (fun v hv _ =>
            mul_nonneg hx (hat_nn ((win_iff hn).mp hv) _)))
      have h := (mem_filter.mp hv).2
      obtain ⟨ha,hb⟩ := win_mem.mp h
      have h0 := profile_bound hw hd hi₀ hi hl hl' ha hb.le f
      refine (mul_le_mul_of_nonneg_left (mark_prob hn h) hw'.le).trans ?_
      rw [mul_comm (hat _ _ _),← mul_assoc]
      exact mul_le_mul_of_nonneg_right h0 (hat_nn ((win_iff hn).mp h) _)
    _ = K * profile f i d * (∑ v ∈ win n i, hat i a ((v:ℝ)/n)) := by rw [mul_sum]
    _ ≤ K * profile f i d * (K * w n / 2) := mul_le_mul_of_nonneg_left (win_sum hw _ _) hx
    _ = _ := by unfold density; ring

end
end HatDensity

open Finset TPLowSq HatLayers
namespace HatDensity
noncomputable section
open scoped Classical

lemma complement_bound {n i v : ℕ} {D : ℝ} (hw : 1000000000 ≤ w n)
    (hd : 1/100 ≤ D) (hi : (i+1:ℝ)/7200 + 2*D ≤ 1)
    (hv : (v:ℝ)/n ∈ HatLayers.box i) :
    (n:ℝ)*R (idx D n) (n-v) ≤ C*K / D := by
  have hn : (7200000000000:ℝ) ≤ n := by unfold w at hw; linarith
  have hn0 : (0:ℝ) < n := by linarith
  have hD : 0 < D := by linarith
  have hnD := mul_le_mul_of_nonneg_right hd hn0.le
  have hlow := idx_lo D n
  have hl : 0 < idx D n := by exact_mod_cast (show (0:ℝ) < idx D n by linarith)
  have hu : (idx D n:ℝ) ≤ D*n-1 := Nat.floor_le (by linarith)
  have he : ((v:ℝ)/n) + 2*D ≤ 1 := by linarith [hv.2]
  have hh := mul_le_mul_of_nonneg_right he hn0.le
  rw [add_mul, div_mul_cancel₀ _ hn0.ne'] at hh
  have hz : 2*idx D n + v ≤ n := by
    exact_mod_cast (show 2*(idx D n:ℝ) + v ≤ n by linarith)
  apply (mul_le_mul_of_nonneg_left (cap hl (show 2*idx D n ≤ n-v by omega)) hn0.le).trans
  have hl' : (0:ℝ) < idx D n := by positivity
  unfold C K
  field_simp
  linarith

def sel (n i a : ℕ) (L : ℝ) (s : M) := mark s (fun x _ => takeMark n i a L x)
lemma sel_nn (n i a : ℕ) (L : ℝ) (s : M) : 0 ≤ sel n i a L s := by
  apply Multiset.sum_nonneg
  intro x hx
  obtain ⟨t,_,rfl⟩ := Multiset.mem_map.mp hx
  exact mark_nn _ _ _ _ _

lemma sel_eq (n i a : ℕ) (L : ℝ) (s : M) :
    sel n i a L s =
    ∑ U : Finset ↥(marks s),
      if (∀ x ∈ U, L ≤ (len s x:ℝ)/n) ∧ mass n (len s) U ∈ HatLayers.box i then
        hat i a (mass n (len s) U) else 0 := by
  have h := as_fin (len s) univ (fun x _ => takeMark n i a L x)
  rw [stored,show (univ : Finset ↥(marks s)).powerset = univ by
    ext; simp only [mem_powerset,subset_univ,mem_univ]] at h
  unfold sel
  rw [← h]
  refine sum_congr rfl fun U _ => ?_
  have he : (∀ j ∈ U.val.map (len s), L ≤ (j:ℝ)/n) ↔
      (∀ x ∈ U, L ≤ (len s x:ℝ)/n) := by
    constructor
    · exact fun H x hx => H _ (Multiset.mem_map.mpr ⟨x,hx,rfl⟩)
    · intro H j hj
      obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hj
      exact H x hx
  rw [mass_map,takeMark]
  simp only [he]

def gated (n : ℕ) (D c : ℝ) (s : M) := if ∀ j ∈ s, D ≤ (j:ℝ)/n then c else 0

lemma single_le (n i a : ℕ) (L D δ c : ℝ) (s : M) (hs : ∀ k ∈ s, 0 < k)
    (hn : 0 < (n:ℝ)) (hδ : 0 < δ) :
    sel n i a L s * (gated n D c s ^ 2 / δ) ≤
      mark s (fun x y => takeMark n i a L x * rgh (idx D n) y) * (c^2/δ) := by
  have hc : 0 ≤ c^2/δ := by positivity
  unfold gated
  split
  · rename_i h
    refine mul_le_mul_of_nonneg_right ?_ hc
    unfold sel mark
    refine Multiset.sum_map_le_sum_map _ _ fun t _ => ?_
    have e : ∀ k ∈ s-t, idx D n < k := by
      intro k hk
      have e := Multiset.mem_of_le (Multiset.sub_le_self s t) hk
      exact idx_ok hn (hs k e) (h k e)
    have eq : rgh (idx D n) (s-t) = 1 := ite_eq_left e
    dsimp only
    rw [eq,mul_one]
  · rw [zero_pow (by decide : 2≠0), zero_div, mul_zero]
    refine mul_nonneg ?_ hc
    apply Multiset.sum_nonneg
    intro x hx
    obtain ⟨t,_,rfl⟩ := Multiset.mem_map.mp hx
    exact mul_nonneg (mark_nn _ _ _ _ _) (by unfold rgh; split <;> norm_num)

end
end HatDensity

open Finset TPLowSq HatLayers
namespace HatDensity
noncomputable section
open scoped Classical

lemma split_mean (n i a : ℕ) (L D : ℝ) :
    P n (fun s => mark s (fun x y => takeMark n i a L x * rgh (idx D n) y)) =
    ∑ v ∈ range (n+1), score n i a L v * R (idx D n) (n-v) := by
  rw [factor,conv]
  refine sum_congr rfl fun v _ => ?_
  rw [← get_score]
  unfold pair R P
  rw [sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_assoc]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma row {n i d : ℕ} (a y : ℕ) (f : Bool) (hw : 1000000000 ≤ w n)
    (hd : 360 ≤ d) (hi₀ : 0 < i) (hi : i < 3420) {D δ : ℝ}
    (hD : 1/100 ≤ D) (he : (i+1:ℝ)/7200 + 2*D ≤ 1) (hδ : 0 < δ) (c : ℝ) :
    trunc n y (fun s => sel n i a (cut d) s * (gated n D c s ^ 2 / δ)) ≤
      density f i d * (C*K / D) * (c^2 / δ) := by
  have hn : 0 < (n:ℝ) := by unfold w at hw; linarith
  let Z := fun s => mark s (fun x z => takeMark n i a (cut d) x * rgh (idx D n) z)
  have h0 : 0 ≤ D := by linarith
  have h1 : 0 ≤ C*K/D := div_nonneg (mul_nonneg Cpos.le Kpos.le) h0
  have h2 : 0 ≤ c^2/δ := by positivity
  let F := fun s => sel n i a (cut d) s * (gated n D c s ^ 2 / δ)
  calc
    _ ≤ ∑ p : Nat.Partition n, ((n:ℝ)*weight p.parts) * F p.parts :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ =>
        mul_nonneg (mul_nonneg hn.le (weight_nonneg _))
          (mul_nonneg (sel_nn _ _ _ _ _) (by positivity))
    _ ≤ (n:ℝ) * P n Z * (c^2/δ) := by
      unfold P
      rw [mul_sum, sum_mul]
      refine sum_le_sum fun p _ => ?_
      rw [← mul_assoc (n:ℝ) (weight p.parts) (Z p.parts), mul_assoc ((n:ℝ)*weight p.parts) (Z p.parts)]
      exact mul_le_mul_of_nonneg_left (single_le n i a (cut d) D δ c p.parts
        (fun _ hk => p.parts_pos hk) hn hδ) (mul_nonneg hn.le (weight_nonneg _))
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ h2
      unfold Z
      rw [split_mean, mul_sum]
      apply le_trans _ (mul_le_mul_of_nonneg_right (box_bound hw hd hi₀ hi a f) h1)
      rw [sum_mul]
      refine sum_le_sum fun v _ => ?_
      by_cases hh : (v:ℝ)/n ∈ HatLayers.box i
      · rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (complement_bound hw hD he hh) (score_nn _ _ _ _ _)
      · rw [score,ite_eq_right hh,zero_mul,mul_zero,zero_mul]

lemma multi {m n i d : ℕ} (a y : ℕ) (f : Bool) (hw : 1000000000 ≤ w n)
    (hd : 360 ≤ d) (hi₀ : 0 < i) (hi : i < 3420) {D : Fin m → ℝ} {δ : ℝ}
    (hD : ∀ r, 1/100 ≤ D r) (he : ∀ r, (i+1:ℝ)/7200 + 2*D r ≤ 1)
    (hδ : 0 < δ) (c : Fin m → ℝ) :
    trunc n y (fun s => sel n i a (cut d) s * ∑ r, gated n (D r) (c r) s ^ 2 / δ) ≤
      density f i d * (C*K) * ∑ r, (c r)^2 / (D r * δ) := by
  calc
    _ = ∑ r, trunc n y (fun s => sel n i a (cut d) s * (gated n (D r) (c r) s ^ 2 / δ)) := by
      simp only [trunc,mul_sum]
      rw [sum_comm]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun r _ => ?_
      exact (row a y f hw hd hi₀ hi (hD r) (he r) hδ (c r)).trans (le_of_eq (by ring))

end
end HatDensity

open Finset TPLowSq HatLayers
namespace HatDensity
noncomputable section
open scoped Classical

def H (m d : ℕ) := cut d / (2*(3+1/(m:ℝ)))
def gap (m d : ℕ) := H m d / (m:ℝ)
def D (m d : ℕ) (r : Fin m) := cut d - 2*H m d - 2*(((r.val:ℝ)+1)*gap m d)
def α (m d : ℕ) (r : Fin m) := D m d r / ∑ t, D m d t

lemma cut_pos {d : ℕ} (hd : 360 ≤ d) : 3/100 < cut d := by
  have : (360:ℝ) ≤ d := by exact_mod_cast hd
  unfold cut slack
  linarith

lemma H_spec {m d : ℕ} (hm : 0 < m) (hd : 360 ≤ d) :
    0 < H m d ∧ 2*(3+1/(m:ℝ))*H m d = cut d := by
  have hc := cut_pos hd
  have h : 0 < cut d := by linarith
  unfold H
  exact ⟨by positivity,mul_div_cancel₀ _ (by positivity)⟩

lemma gap_pos {m d : ℕ} (hm : 0 < m) (hd : 360 ≤ d) : 0 < gap m d :=
  div_pos (H_spec hm hd).1 (by positivity)

lemma layer_bounds {m d : ℕ} (hm : 0 < m) (hd : 360 ≤ d) (r : Fin m) :
    1/100 ≤ D m d r ∧ 3 * D m d r ≤ 2*cut d := by
  have h := gap_pos hm hd
  have e : (m:ℝ)*gap m d = H m d := mul_div_cancel₀ _ (by positivity)
  obtain ⟨hh,he⟩ := H_spec hm hd
  have eg : 6*H m d + 2*gap m d = cut d := by
    unfold gap
    calc
      _ = 2*(3+1/(m:ℝ))*H m d := by ring
      _ = _ := he
  have hb : (r.val:ℝ) + 1 ≤ m := by exact_mod_cast r.isLt
  have hl : (1:ℝ) ≤ r.val+1 := by simp
  have e₁ := mul_le_mul_of_nonneg_right hb h.le
  have e₂ := mul_le_mul_of_nonneg_right hl h.le
  unfold D
  constructor <;> linarith [cut_pos hd]

lemma sum_index {m : ℕ} (hm : 0 < m) :
    2 * (∑ r : Fin m, ((r.val:ℝ)+1)) = (m:ℝ)*(m+1) := by
  have he := sum_range_id_mul_two m
  have h : (∑ j ∈ range m, (j:ℝ))*2 = (m:ℝ)*((m-1:ℕ):ℝ) := by rw [← Nat.cast_sum]; exact_mod_cast he
  rw [Nat.cast_sub hm,Nat.cast_one] at h
  rw [Fin.sum_univ_eq_sum_range (fun r => (r:ℝ)+1),sum_add_distrib,sum_const,card_range,
    nsmul_eq_mul,mul_one]
  linarith

lemma sum_D {m d : ℕ} (hm : 0 < m) (hd : 360 ≤ d) :
    (∑ r, D m d r) = (m:ℝ)*cut d/2 := by
  have e : (m:ℝ)*gap m d = H m d := mul_div_cancel₀ _ (by positivity)
  have he := (H_spec hm hd).2
  have eg : 6*H m d + 2*gap m d = cut d := by
    unfold gap
    calc
      _ = 2*(3+1/(m:ℝ))*H m d := by ring
      _ = _ := he
  unfold D
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum, ← sum_mul,← mul_assoc,sum_index hm]
  linarith [congrArg (fun v : ℝ => (m:ℝ)*v) eg,congrArg (fun v : ℝ => (m:ℝ)*v) e]

lemma total_layers {m d : ℕ} (hm : 0 < m) (hd : 360 ≤ d) :
    ∑ r, (α m d r)^2 / (D m d r * gap m d) =
      4*(3+1/(m:ℝ))/(cut d)^2 := by
  let S := ∑ r, D m d r
  have hc : 0 < cut d := by linarith [cut_pos hd]
  have hg := gap_pos hm hd
  have hS : S = (m:ℝ)*cut d/2 := sum_D hm hd
  have hp : 0 < S := by rw [hS]; positivity
  calc
    _ = ∑ r, D m d r / (S^2 * gap m d) := by
      refine sum_congr rfl fun r _ => ?_
      have hD : 0 < D m d r := by linarith [(layer_bounds hm hd r).1]
      change (D m d r / S)^2 / _ = _
      field_simp
    _ = S / (S^2 * gap m d) := (sum_div _ _ _).symm
    _ = _ := by
      rw [hS]
      unfold gap H
      field_simp
      ring

end
end HatDensity

open Finset TPLowSq HatLayers
namespace HatDensity
noncomputable section
open scoped Classical

lemma constants {m d : ℕ} (hm : 10000 ≤ m) (hd : 360 ≤ d) :
    C*K^5 * (3+1/(m:ℝ)) / (cut d)^2 ≤ 3*(71/125)*7200^2 / (d:ℝ)^2 := by
  have hm' : (10000:ℝ) ≤ m := by exact_mod_cast hm
  have hd' : (360:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  have hq : (0:ℝ) < m := by linarith
  have hc : 0 < cut d := by linarith [cut_pos hd]
  have h : (d:ℝ) ≤ 7200*(1+1/100000)*cut d := by unfold cut slack; linarith
  have e : 1/(m:ℝ) ≤ 1/10000 := by rw [div_le_div_iff₀ hq (by norm_num)]; linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ C*K^5 * (3+1/10000) * (7200*(1+1/100000)*cut d)^2 := by
      have := Cpos
      have := Kpos
      gcongr
    _ ≤ _ := by
      rw [mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num [C,K]) (sq_nonneg _)

def val (n i d a m : ℕ) (s : M) :=
  sel n i a (cut d) s * ∑ r, gated n (D m d r) (α m d r) s ^ 2 / gap m d

lemma conclusion {n i j d e m : ℕ} (hw : 1000000000 ≤ w n)
    (hd : 360 ≤ d) (he : 360 ≤ e) (hm : 10000 ≤ m) (hi₀ : 0 < i) (hi : i < 3420)
    (hj₀ : 0 < j) (hj : j < 3420) (hgeom : 4*d < 3*(7200-i-1))
    (a b y : ℕ) (f : Bool) :
    (∑ v ∈ range (n+1), score n j b (cut e) v) * trunc n y (val n i d a m) ≤
      3*(71/125)*7200^2 * profile f i d * profile f j e / (d:ℝ)^2 := by
  have hm' : 0 < m := by omega
  have hD := fun r => (layer_bounds hm' hd r).1
  have hx (r : Fin m) : (i+1:ℝ)/7200 + 2*D m d r ≤ 1 := by
    have hh : 4*(d:ℝ) + 3*((i:ℝ)+1) < 3*7200 := by
      exact_mod_cast (show 4*d+3*(i+1)<3*7200 by omega)
    have hr := (layer_bounds hm' hd r).2
    unfold cut slack at hr
    linarith
  have hv := multi a y f hw hd hi₀ hi hD hx (gap_pos hm' hd) (α m d)
  have h₁ := box_bound hw he hj₀ hj b f
  have h₂ := dens_nn f hj₀ (show 0 < e by omega)
  rw [total_layers hm' hd] at hv
  calc
    _ ≤ density f j e * (density f i d * (C*K) * (4*(3+1/(m:ℝ))/(cut d)^2)) :=
      (mul_le_mul_of_nonneg_left hv (sum_nonneg fun _ _ => score_nn _ _ _ _ _)).trans
        (mul_le_mul_of_nonneg_right h₁ (by
          have := dens_nn f hi₀ (show 0 < d by omega)
          have := Cpos
          have := Kpos
          positivity))
    _ = C*K^5 * (3+1/(m:ℝ)) / (cut d)^2 * (profile f i d * profile f j e) := by
      unfold density
      ring
    _ ≤ _ := by
      have hn := mul_nonneg (profile_nn f hi₀ (show 0<d by omega)) (profile_nn f hj₀ (show 0<e by omega))
      exact (mul_le_mul_of_nonneg_right (constants hm hd) hn).trans (le_of_eq (by ring))

end
end HatDensity

open Finset
open HatDensity
set_option maxHeartbeats 800000 in
theorem Conjectures.TwinPrimes.OddtwinHatLayerDensity : (by
  classical
  exact
    ∀ i j : ℕ, 2400 ≤ j → j ≤ i → i < 3420 →
    7200 - 2*(j+1) < 6*(7200 - 2*(i+1)) →
    2*(7200 - 2*(j+1)) < 3*j → 4*(7200 - 2*(j+1)) < 3*(7200-i-1) →
    ∀ a b : ℕ, a < 2 → b < 2 →
    let A := (7200 - 2*(j+1) : ℕ)
    let B := (7200 - 2*(i+1) : ℕ)
    ∀ fine : Bool,
    let rho := if fine then (fun i d : ℕ =>
      let top : ℝ := 71/(125*(d:ℝ))
      if i+1 ≤ 2*d then 1/(i:ℝ)
      else if 2*d ≤ i ∧ i+1 ≤ 3*d then min top ((1 + Real.log (((i:ℝ)+1-d)/d)) / i)
      else max (1/(i:ℝ)) top) else (fun i d : ℕ =>
      let top : ℝ := 71/(125*(d:ℝ))
      if i+1 ≤ 2*d then 1/(i:ℝ)
      else max (1/(i:ℝ)) top)
    ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 0 < m ∧ ∃ ξ : ℝ, 0 < ξ ∧ ξ < (A:ℝ)/7200 ∧
    5*ξ < (6*(B:ℝ)-(A:ℝ))/7200 ∧
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let box := fun i : ℕ => Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
    let hat := fun (i a : ℕ) (t : ℝ) =>
      if a = 0 then (i:ℝ)+1-7200*t else 7200*t-i
    let cutX := (A:ℝ)/7200 - ξ
    let cutY := (B:ℝ)/7200 - ξ
    let H := cutX / (2*(3+1/(m:ℝ)))
    let gap := H / (m:ℝ)
    let height := fun r : Fin m => ((r.val:ℝ)+1)*gap
    let d := fun r : Fin m => cutX - 2*H - 2*height r
    let alpha := fun r : Fin m => d r / ∑ t : Fin m, d t
    let mass := fun (n : ℕ) (X : Multiset ℕ) (S : Finset ↥(labels X)) => ∑ x ∈ S, wt n X x
    let gate := fun (n : ℕ) (X : Multiset ℕ) (r : Fin m) =>
      if ∀ x ∈ X, d r ≤ (x:ℝ)/n then alpha r else 0
    let PX := fun (n : ℕ) (X : Multiset ℕ) =>
      ∑ S : Finset ↥(labels X), if (∀ x ∈ S, cutX ≤ wt n X x) ∧ mass n X S ∈ box i
        then hat i a (mass n X S) else 0
    let marked := fun (n : ℕ) =>
      ∑ v ∈ Finset.range (n+1), if (v:ℝ)/n ∈ box j then
        hat j b ((v:ℝ)/n) * ∑ u ∈ (Finset.univ : Finset (Nat.Partition v)).filter
          (fun u => ∀ x : ℕ, x ∈ u.parts → cutY ≤ (x:ℝ)/n),
          ∏ x ∈ u.parts.toFinset, ((x:ℝ)^(u.parts.count x) * ((u.parts.count x).factorial:ℝ))⁻¹
        else 0
    let cost := fun (κ : ℝ) (n : ℕ) =>
      marked n * model κ n (fun X => PX n X * ∑ r : Fin m, (gate n X r)^2 / gap)
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, cost κ n ≤ 3*(71/125)*7200^2 * rho i A * rho j B / ((A:ℝ)^2) + ε) := by
  classical
  intro i j hj hji hi hAB _ hgeom a b _ _ A B fine rho ε hε
  have ha : 360 ≤ A := by unfold A; omega
  have hb : 360 ≤ B := by unfold B; omega
  have hc : (0:ℝ) < slack := by norm_num [slack]
  have hd : slack < (A:ℝ)/7200 := sub_pos.mp (by
    change 0 < cut A
    linarith [cut_pos ha])
  have hdiff : 5*slack < (6*(B:ℝ)-A)/7200 := by
    have hh : (A:ℝ)+1 ≤ 6*(B:ℝ) := by exact_mod_cast (show A+1 ≤ 6*B from hAB)
    unfold slack
    linarith
  obtain ⟨m,hm⟩ : ∃ m : ℕ, 10000 ≤ m := ⟨10000,le_rfl⟩
  refine ⟨m,by omega,slack,hc,hd,hdiff,?_⟩
  intro labels wt y model box hat cutX cutY H gap height d alpha mass gate PX marked cost
  refine ⟨1,one_pos,fun κ _ _ => ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (7200000000000:ℕ)] with n hn
  have hw : 1000000000 ≤ w n := by
    have : (7200000000000:ℝ) ≤ n := by exact_mod_cast hn
    unfold w
    linarith
  have em : model κ n = HatLayers.trunc n (y κ n) := by rfl
  have emk : marked n = ∑ v ∈ range (n+1), HatLayers.score n j b (cut B) v := by
    unfold marked HatLayers.score
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : (v:ℝ)/n ∈ box j
    · rw [ite_eq_left hv, ite_eq_left (show (v:ℝ)/n ∈ HatLayers.box j from hv)]
      rfl
    · rw [ite_eq_right hv, ite_eq_right (show (v:ℝ)/n ∉ HatLayers.box j from hv)]
  have ep (X : Multiset ℕ) : PX n X = sel n i a (cut A) X := by
    rw [sel_eq]
    unfold PX
    refine sum_congr rfl fun U _ => ?_
    by_cases hu : (∀ x ∈ U, cutX ≤ wt n X x) ∧ mass n X U ∈ box i
    · rw [ite_eq_left hu]
      split
      · rfl
      · rename_i hh; exact (hh hu).elim
    · rw [ite_eq_right hu]
      split
      · rename_i hh; exact (hu hh).elim
      · rfl
  have eF : (fun X => PX n X * ∑ r : Fin m, (gate n X r)^2 / gap) = val n i A a m := by
    funext X
    rw [ep]
    rfl
  refine le_add_of_le_of_nonneg ?_ hε.le
  unfold cost
  rw [emk,em,eF]
  exact conclusion hw ha hb hm (by omega) hi (by omega) (hji.trans_lt hi) hgeom a b (y κ n) fine
