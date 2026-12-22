import Conjectures.TriangleLogSaving.J05.CoordVerified
import Conjectures.TriangleLogSaving.J05.BaseVerified

namespace JFive
open Finset

lemma colSum_def (x : ℕ) (g : ℕ → ℤ) :
    colSum x g = ∑ i ∈ (col x).toFinset, g i := (List.sum_toFinset g (col_nd x)).symm

lemma colSum_lin (x : ℕ) (f g : ℕ → ℤ) (z : ℤ) :
    colSum x (fun i => f i + g i * z) = colSum x f + colSum x g * z := by
  simp only [colSum_def, sum_add_distrib,sum_mul]

lemma mu_early {x : ℕ} (h : x < 896) (j : Fin 4) :
    colSum x (fun i => mu i j) = 0 := by
  have he := coord_checked (by omega : x < 916)
  rw [coordB,ite_eq_left h,List.all_eq_true] at he
  have eq : Fin.ofNat 4 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have u := of_decide_eq_true (he j.val (List.mem_range.mpr j.isLt))
  rwa [eq] at u

lemma mu_window {x : ℕ} (h : 896 ≤ x) (g : x < 916) (j : Fin 4) :
    colSum x amp = 0 ∧ colSum x (fun i => raw i j) = 0 := by
  have he := coord_checked g
  rw [coordB,ite_eq_right h.not_gt,Bool.and_eq_true,List.all_eq_true] at he
  have eq : Fin.ofNat 4 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have u := of_decide_eq_true (he.2 j.val (List.mem_range.mpr j.isLt))
  rw [eq] at u
  exact ⟨of_decide_eq_true he.1,u⟩

lemma amp_adv (i d : ℕ) : amp (advance (20*d) i) = amp i * (16:ℤ)^d := by
  rw [amp,kind_adv,amp]
  by_cases h : i < 895
  · simp only [kind,ite_eq_left h,scale,zero_mul]
  · have eq : epoch (advance (20*d) i) = epoch i + d := by
      unfold epoch advance
      rw [ite_eq_right h]
      omega
    rw [eq,pow_add,mul_assoc]

lemma mu_all (x : ℕ) (j : Fin 4) : colSum x (fun i => mu i j) = 0 := by
  by_cases h : x < 896
  · exact mu_early h j
  obtain ⟨u,d,hu,gu,rfl⟩ := reduce_at (by omega : 896 ≤ x)
  obtain ⟨q,r⟩ := mu_window hu gu j
  have val (i) : mu (advance (20*d) i) j = raw i j + amp i * (16^d * direction j) := by
    simp only [mu,raw,kind_adv,Pi.add_apply,Pi.smul_apply,smul_eq_mul,amp_adv,mul_assoc]
  unfold colSum
  rw [col_shift _ _ hu, List.map_map]
  simp only [Function.comp_def,val]
  exact (colSum_lin u (fun i => raw i j) amp _).trans (by rw [q,r,zero_mul,zero_add])

def topMark (i : ℕ) : ℤ := if i < 179 then 1 else 0

lemma top_weight (x : ℕ) : colSum x topMark = 3 := by
  have k : ((kids x).map topMark).sum = 0 := by
    have e := List.sum_toFinset topMark (knodup x)
    rw [←e]
    exact sum_eq_zero fun i hi => ite_eq_right ((kid_bound (List.mem_toFinset.mp hi)).1.not_gt)
  have et (i : ℕ) : topMark (par i) = 1 := ite_eq_left (par_lt i)
  simp only [colSum,col,List.map_append,List.sum_append,k,tops,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,et]
  norm_num

lemma unsigned {n : ℕ} (hn : 891 ≤ n) (f : ℕ → ℤ) (d : ℕ → ℝ) :
    ∑ i ∈ range (n+4), (f i : ℝ) * (∑ x ∈ row n i, d x) =
      ∑ x ∈ range n, (colSum x f : ℝ) * d x := by
  simp only [row, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro x hx
  have ext : ((range (n+4)).filter fun i => i ∈ col x) = (col x).toFinset := by
    apply Finset.ext
    intro i
    simp only [mem_filter,mem_range,List.mem_toFinset]
    exact and_iff_right_of_imp fun h => bounded hn (mem_range.mp hx) h
  rw [←sum_filter,ext,colSum_def,Int.cast_sum,sum_mul]

lemma signed_sum {n : ℕ} (hn : 891 ≤ n) (f : ℕ → ℤ) (d : ℕ → ℝ) :
    ∑ i ∈ range (n+4), (f i : ℝ) * read n i d =
      ((∑ i ∈ range (n+4), f i : ℤ) : ℝ) * mass n d -
      2 * ∑ x ∈ range n, (colSum x f : ℝ) * d x := by
  simp only [read, mul_sub, sum_sub_distrib, Int.cast_sum]
  rw [←sum_mul,←unsigned hn, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

lemma mark_sum {n : ℕ} (hn : 891 ≤ n) : ∑ i ∈ range (n+4), topMark i = 179 := by
  have eq : ((range (n+4)).filter fun i => i < 179) = range 179 := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  unfold topMark
  rw [←sum_filter,eq]
  norm_num

lemma total_id {n : ℕ} (hn : 891 ≤ n) (d : ℕ → ℝ) :
    ∑ i ∈ range (n+4), (topMark i : ℝ) * read n i d = 173 * mass n d := by
  rw [signed_sum hn,mark_sum hn]
  simp only [top_weight,Int.cast_ofNat,←mul_sum,mass]
  ring

def allMu (n : ℕ) : V := fun j => ∑ i ∈ range (n+4), mu i j

def control (n i : ℕ) : V := (519:ℤ) • mu i - (3 * topMark i) • allMu n

lemma check_equation {n : ℕ} (hn : 891 ≤ n) (d : ℕ → ℝ) (j : Fin 4) :
    ∑ i ∈ range (n+4), (control n i j : ℝ) * read n i d = 0 := by
  have a := signed_sum hn (fun i => mu i j) d
  simp only [mu_all,Int.cast_zero,zero_mul,sum_const_zero,mul_zero,sub_zero] at a
  have t := total_id hn d
  simp only [control,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  have u (i) : ((519:ℝ) * (mu i j : ℝ) - 3 * (topMark i : ℝ) * (allMu n j : ℝ)) * read n i d =
      519 * ((mu i j : ℝ) * read n i d) - 3 * (allMu n j : ℝ) * ((topMark i : ℝ) * read n i d) := by ring
  simp only [u,sum_sub_distrib,←mul_sum,a,t]
  unfold allMu
  ring

lemma sum_period (j : Fin 4) : (∑ i ∈ range 20, base (895+i) j) = drift j := by
  have h := checked period_checked j.isLt
  unfold periodB at h
  have h' := of_decide_eq_true h
  have eq : Fin.ofNat 4 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rw [eq] at h'
  simpa only [←List.sum_toFinset _ List.nodup_range,List.toFinset_range] using h'

lemma scale_period : (∑ i ∈ range 20, scale (895+i)) = 50 := by
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  decide +kernel

def remSum (s : ℕ) := 10 + 3 * ∑ i ∈ range s, scale (895+i)
def constantVec (s : ℕ) : V := (3:ℤ) • allMu (891+s) - remSum s • direction

lemma rem_ne (s : ℕ) : remSum s ≠ 0 := by unfold remSum; omega

lemma expand_mu {i : ℕ} (hi : i < 20) (t : ℕ) (j : Fin 4) :
    mu (895+20*t+i) j = base (895+i) j + (16:ℤ)^t * (scale (895+i) * direction j) := by
  have e : kind (895+20*t+i) = 895+i := by
    unfold kind
    split <;> omega
  have r : epoch (895+20*t+i) = t := by unfold epoch; omega
  simp only [mu,amp,e,r,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma block_sum {s : ℕ} (hs : s ≤ 20) (t : ℕ) (j : Fin 4) :
    allMu (891+20*t+s) j = allMu (891+20*t) j +
      (∑ i ∈ range s, base (895+i) j) + (16:ℤ)^t * (∑ i ∈ range s, scale (895+i)) * direction j := by
  unfold allMu
  rw [show 891+20*t+s+4 = (891+20*t+4)+s by omega,sum_range_add]
  rw [show 891+20*t+4 = 895+20*t by omega]
  have e (i) (hi : i ∈ range s) := expand_mu ((mem_range.mp hi).trans_le hs) t j
  rw [sum_congr rfl e,sum_add_distrib,←mul_sum,←sum_mul]
  ring

lemma whole_sum (t : ℕ) (j : Fin 4) :
    3 * allMu (891+20*t) j = 3 * allMu 891 j + (3*(t:ℤ)) * drift j +
      ((16:ℤ)^t-1) * 10 * direction j := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    have h := block_sum (s:=20) le_rfl t j
    rw [sum_period,scale_period] at h
    rw [show 891+20*(t+1) = 891+20*t+20 by omega,h,pow_succ,Nat.cast_succ]
    linear_combination ih

lemma total_formula {s : ℕ} (hs : s < 20) (t : ℕ) :
    (3:ℤ) • allMu (891+20*t+s) =
      constantVec s + (3*(t:ℤ)) • drift + (remSum s * (16:ℤ)^t) • direction := by
  funext j
  have h0 := block_sum hs.le 0 j
  rw [show 891+20*0+s = 891+s by omega,show 891+20*0 = 891 by decide,pow_zero] at h0
  simp only [constantVec,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    block_sum hs.le t j,remSum]
  rw [h0]
  linear_combination whole_sum t j
end JFive
