import Conjectures.Erdos.P114.M0040
import Mathlib.Data.Nat.Choose.Cast
noncomputable section
open Polynomial Finset
namespace EHP
theorem elementaryCoeff_erase_difference {α : Type*} [DecidableEq α]
    (s : Finset α) (a : α→ℝ) (i j : α) (hi : i∈s) (hj : j∈s) (hij : i≠j) (k : ℕ) :
    elementaryCoeff (s.erase i) a (k+1)-elementaryCoeff (s.erase j) a (k+1)=
      (a j-a i)*elementaryCoeff ((s.erase i).erase j) a k := by
  have hji : j∈s.erase i := mem_erase.mpr ⟨hij.symm,hj⟩
  have hij' : i∈s.erase j := mem_erase.mpr ⟨hij,hi⟩
  have h1 := elementaryCoeff_insert_succ ((s.erase i).erase j) a j (notMem_erase _ _) k
  have h2 := elementaryCoeff_insert_succ ((s.erase j).erase i) a i (notMem_erase _ _) k
  rw [insert_erase hji] at h1
  rw [insert_erase hij',erase_right_comm (a := j) (b := i)] at h2
  linear_combination h1-h2
theorem elementaryCoeff_erase_covariance {α : Type*} [DecidableEq α]
    (s : Finset α) (a : α→ℝ) (ha : ∀ i∈s,0≤a i) (k : ℕ) :
    (s.card:ℝ)*(∑ i∈s,a i*elementaryCoeff (s.erase i) a k)≤
      (∑ i∈s,a i)*(∑ i∈s,elementaryCoeff (s.erase i) a k) := by
  let e (i:α) := elementaryCoeff (s.erase i) a k
  have hp (i:α) (hi:i∈s) (j:α) (hj:j∈s) : (a i-a j)*(e i-e j)≤0 := by
    by_cases hij : i=j
    · subst j; simp
    cases k with
    | zero => simp [e,elementaryCoeff_zero]
    | succ k =>
      dsimp only [e]
      rw [elementaryCoeff_erase_difference s a i j hi hj hij k]
      have hn := elementaryCoeff_nonneg ((s.erase i).erase j) a
        (fun l hl => ha l (mem_of_mem_erase (mem_of_mem_erase hl))) k
      nlinarith [mul_nonneg (sq_nonneg (a i-a j)) hn]
  have h := Finset.sum_nonpos (s := s) (fun i hi =>
    Finset.sum_nonpos (s := s) (fun j hj => hp i hi j hj))
  have he : (∑ i∈s,∑ j∈s,(a i-a j)*(e i-e j))=
      2*((s.card:ℝ)*(∑ i∈s,a i*e i)-(∑ i∈s,a i)*(∑ i∈s,e i)) := by
    simp_rw [sub_mul,mul_sub,sum_sub_distrib]
    simp only [sum_const,nsmul_eq_mul]
    simp_rw [← mul_sum,← sum_mul]
    ring_nf
    rw [← mul_sum]
    ring
  rw [he] at h
  change (s.card:ℝ)*(∑ i∈s,a i*e i)≤(∑ i∈s,a i)*(∑ i∈s,e i)
  linarith
theorem elementaryCoeff_step_bound {α : Type*} [DecidableEq α]
    (s : Finset α) (a : α→ℝ) (ha : ∀ i∈s,0≤a i) (k : ℕ) :
    (s.card:ℝ)*((k:ℝ)+1)*elementaryCoeff s a (k+1)≤
      ((s.card:ℝ)-k)*(∑ i∈s,a i)*elementaryCoeff s a k := by
  have h := elementaryCoeff_erase_covariance s a ha k
  rw [elementaryCoeff_weighted_erase_sum,elementaryCoeff_erase_sum] at h
  push_cast at h
  nlinarith [h]
theorem elementaryCoeff_mean_bound {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) (a : α→ℝ) (ha : ∀ i∈s,0≤a i)
    (k : ℕ) (hk : k≤s.card) :
    elementaryCoeff s a k≤(s.card.choose k:ℝ)*((∑ i∈s,a i)/(s.card:ℝ))^k := by
  have hmpos : (0:ℝ)<s.card := by exact_mod_cast hs.card_pos
  have hS : 0≤∑ i∈s,a i := Finset.sum_nonneg ha
  induction k with
  | zero => simp [elementaryCoeff_zero]
  | succ k ih =>
    have hk' : k≤s.card := by omega
    have hkR : (k:ℝ)≤s.card := by exact_mod_cast hk'
    have hi := ih hk'
    have hstep := elementaryCoeff_step_bound s a ha k
    have hchoose : ((k:ℝ)+1)*(s.card.choose (k+1):ℝ)=
        ((s.card:ℝ)-k)*(s.card.choose k:ℝ) := by
      have hc := congrArg (fun n:ℕ => (n:ℝ)) (Nat.choose_succ_right_eq s.card k)
      push_cast [Nat.cast_sub hk'] at hc
      nlinarith [hc]
    have hmul := mul_le_mul_of_nonneg_left hi (mul_nonneg (sub_nonneg.mpr hkR) hS)
    have he : (s.card:ℝ)*((k:ℝ)+1)*
        ((s.card.choose (k+1):ℝ)*((∑ i∈s,a i)/(s.card:ℝ))^(k+1))=
        ((s.card:ℝ)-k)*(∑ i∈s,a i)*
          ((s.card.choose k:ℝ)*((∑ i∈s,a i)/(s.card:ℝ))^k) := by
      rw [pow_succ]
      calc
        _=(((k:ℝ)+1)*(s.card.choose (k+1):ℝ))*(∑ i∈s,a i)*
            ((∑ i∈s,a i)/(s.card:ℝ))^k := by field_simp
        _=_ := by rw [hchoose]; ring
    have hpos : 0<(s.card:ℝ)*((k:ℝ)+1) := by positivity
    apply (mul_le_mul_iff_right₀ hpos).mp
    rw [he]
    exact hstep.trans hmul
theorem elementaryCoeff_norm_mean_bound {m:ℕ} (hm:0<m) (w:Fin m→ℂ) (k:ℕ) (hk:k≤m)
    (W:ℝ) (hW:∑ i,‖w i‖≤W) :
    ‖elementaryCoeff univ w k‖≤(m.choose k:ℝ)*(W/(m:ℝ))^k := by
  have hs : (univ:Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  have hmean := elementaryCoeff_mean_bound univ hs (fun i:Fin m => ‖w i‖)
    (fun i _ => norm_nonneg _) k (by simpa using hk)
  simp only [card_univ,Fintype.card_fin] at hmean
  refine (elementaryCoeff_norm_le univ w k).trans (hmean.trans ?_)
  gcongr
end EHP
