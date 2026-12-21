import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.Factorization

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
For each prime keep the contribution of a single maximal power.
A prime whose largest exponent is one contributes nothing. The
selection argument follows Xiru An's proof for long blocks.
-/
noncomputable section
namespace Neighbours.Sieve
open OrderTriple Finset
variable {a m p i j : ℕ}

lemma pickPeak (a m p : ℕ) : ∃ j ∈ range (m+1),
    ∀ i ∈ range (m+1), (a+i).factorization p ≤ (a+j).factorization p :=
  exists_max_image _ (fun i => (a+i).factorization p) ⟨0,mem_range.mpr (by omega)⟩

def peak (a m p : ℕ) := Classical.choose (pickPeak a m p)

lemma peak_mem (a m p : ℕ) : peak a m p ∈ range (m+1) :=
  (Classical.choose_spec (pickPeak a m p)).1

lemma peak_le (a m p : ℕ) : peak a m p ≤ m :=
  Nat.le_of_lt_succ (mem_range.mp (peak_mem a m p))

lemma peak_max (a p : ℕ) (hi : i ≤ m) :
    (a+i).factorization p ≤ (a+peak a m p).factorization p :=
  (Classical.choose_spec (pickPeak a m p)).2 i (mem_range.mpr (by omega))

def piece (a m i : ℕ) :=
  part (a+i) (fun p e => if i=peak a m p ∧ 2 ≤ e then e else 0)

lemma piece_pos (a m i : ℕ) : 0 < piece a m i := part_pos _ _

lemma piece_val (a m i p : ℕ) : (piece a m i).factorization p =
    if i=peak a m p ∧ 2 ≤ (a+i).factorization p then (a+i).factorization p else 0 :=
  part_val _ _ _ (by simp)

lemma piece_zero (h : i ≠ peak a m p) : (piece a m i).factorization p = 0 := by
  rw [piece_val,ite_eq_right (by simp [h])]

lemma piece_dvd (ha : 0 < a) (m i : ℕ) : piece a m i ∣ a+i := by
  apply (Nat.factorization_le_iff_dvd (piece_pos a m i).ne' (by omega)).mp
  intro p
  rw [piece_val]
  split <;> omega

lemma leftLoss (ha : 0 < a) (hp : p.Prime) (hj : j=peak a m p) :
    ∑ i ∈ range j, (a+i).factorization p ≤ (Nat.factorial j).factorization p := by
  have hjm : j ≤ m := hj ▸ peak_le a m p
  rw [← Nat.descFactorial_self,Nat.descFactorial_eq_prod_range,
    Nat.factorization_prod_apply (by intro i hi; rw [mem_range] at hi; omega)]
  apply sum_le_sum
  intro i hi
  rw [mem_range] at hi
  have hmax : (a+i).factorization p ≤ (a+j).factorization p := by
    rw [hj]
    exact peak_max a p (by omega)
  have h₁ := (hp.pow_dvd_iff_le_factorization (by omega : a+j ≠ 0)).mpr hmax
  have h₂ := (hp.pow_dvd_iff_le_factorization (by omega : a+i ≠ 0)).mpr
    (le_refl ((a+i).factorization p))
  apply (hp.pow_dvd_iff_le_factorization (by omega : j-i ≠ 0)).mp
  simpa only [show a+j-(a+i)=j-i by omega] using Nat.dvd_sub h₁ h₂

lemma rightLoss (ha : 0 < a) (hp : p.Prime) (hj : j=peak a m p) :
    ∑ i ∈ range (m-j), (a+(j+1+i)).factorization p ≤
      (Nat.factorial (m-j)).factorization p := by
  rw [Nat.factorial_eq_prod_range_add_one,Nat.factorization_prod_apply (fun i _ => by omega)]
  apply sum_le_sum
  intro i hi
  rw [mem_range] at hi
  have hmax : (a+(j+1+i)).factorization p ≤ (a+j).factorization p := by
    have hv := peak_max (i:=j+1+i) (m:=m) a p (by omega)
    rwa [← hj] at hv
  have h₁ := (hp.pow_dvd_iff_le_factorization (by omega : a+j ≠ 0)).mpr hmax
  have h₂ := (hp.pow_dvd_iff_le_factorization (by omega : a+(j+1+i) ≠ 0)).mpr
    (le_refl ((a+(j+1+i)).factorization p))
  apply (hp.pow_dvd_iff_le_factorization (by omega : i+1 ≠ 0)).mp
  rw [show i+1=a+(j+1+i)-(a+j) by omega]
  exact Nat.dvd_sub h₂ h₁

lemma peakLoss (ha : 0 < a) (m : ℕ) (hp : p.Prime) :
    (blockProduct a (m+1)).factorization p ≤ (Nat.factorial m).factorization p+
      (a+peak a m p).factorization p := by
  let j := peak a m p
  have hj : j ≤ m := peak_le a m p
  have hl := leftLoss (j:=j) (m:=m) ha hp rfl
  have hr := rightLoss (j:=j) (m:=m) ha hp rfl
  have hv := (Nat.factorization_le_iff_dvd
    (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne' (Nat.factorial_pos m).ne').mpr
    (Nat.factorial_mul_factorial_dvd_factorial hj) p
  rw [val_mul (Nat.factorial_pos _) (Nat.factorial_pos _)] at hv
  unfold blockProduct
  rw [Nat.factorization_prod_apply (fun i _ => by omega),
    show m+1=j+1+(m-j) by omega,sum_range_add,sum_range_succ]
  exact le_trans (le_of_eq (add_right_comm _ _ _)) (Nat.add_le_add_right
    ((Nat.add_le_add hl hr).trans hv) _)

end Neighbours.Sieve
end

/-
Bounding the lost factors by a factorial times a primorial.
-/
noncomputable section
namespace Neighbours.Sieve
open OrderTriple Finset Real
variable {a m p i : ℕ}

def overhead (m : ℕ) := Nat.factorial m * primorial m

lemma overhead_pos (m : ℕ) : 0 < overhead m :=
  mul_pos (Nat.factorial_pos _) (primorial_pos _)

def allocation (a m : ℕ) := ∏ i ∈ range (m+1), piece a m i

lemma allocation_pos (a m : ℕ) : 0 < allocation a m :=
  prod_pos fun _ _ => piece_pos ..

lemma alloc_val (a m p : ℕ) :
    (allocation a m).factorization p = (piece a m (peak a m p)).factorization p := by
  rw [allocation,Nat.factorization_prod_apply (fun i _ => (piece_pos a m i).ne'),sum_eq_single
    (peak a m p) (fun i _ => piece_zero) (fun hh => (hh (peak_mem _ _ _)).elim)]

lemma Run.alloc_dvd (h : Run a (m+1)) :
    blockProduct a (m+1) ∣ overhead m*allocation a m := by
  have ha := h.pos
  apply (Nat.factorization_le_iff_dvd (blockPos ha _).ne'
    (mul_pos (overhead_pos m) (allocation_pos a m)).ne').mp
  intro p
  by_cases hp : p.Prime
  · apply (peakLoss ha m hp).trans
    rw [val_mul (overhead_pos m) (allocation_pos a m),overhead,
      val_mul (Nat.factorial_pos _) (primorial_pos _),alloc_val,piece_val]
    let j := peak a m p
    have hj : j ≤ m := peak_le ..
    have hs : (a+j).factorization p = 1 → p ≤ m := by
      intro hs
      by_contra! hl
      have hd := Nat.dvd_of_factorization_pos (show (a+j).factorization p ≠ 0 by omega)
      have hf := h.force (i:=j) (by omega) hp (by omega) (by omega) hd
      have := (hp.pow_dvd_iff_le_factorization (by omega : a+j ≠ 0)).mp hf
      omega
    have hv : (a+j).factorization p = 1 → 1 ≤ (primorial m).factorization p :=
      fun he => (hp.dvd_iff_one_le_factorization (primorial_pos m).ne').mp
        (hp.dvd_primorial_iff.mpr (hs he))
    have hh : (a+peak a m p).factorization p = 0 ∨ (a+peak a m p).factorization p = 1 ∨
        2 ≤ (a+peak a m p).factorization p := by omega
    rcases hh with hr|hr|hr
    · rw [hr]; omega
    · have ht := hv hr
      rw [hr]; omega
    rw [ite_eq_left ⟨rfl,hr⟩]
    omega
  rw [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Nat.zero_le _

def topLog (a m : ℕ) := log ((a+m:ℕ):ℝ)
def mass (a m i : ℕ) := log (piece a m i)
def totalMass (a m : ℕ) := ∑ i ∈ range (m+1), mass a m i
def losses (m : ℕ) := 1+log (overhead m)

lemma mass_nonneg (a m i : ℕ) : 0 ≤ mass a m i :=
  log_nonneg (by exact_mod_cast (show 1 ≤ piece a m i from piece_pos ..))

lemma mass_le (ha : 0 < a) (hi : i ≤ m) : mass a m i ≤ topLog a m :=
  log_le_log (by exact_mod_cast piece_pos a m i) (by
    exact_mod_cast (Nat.le_of_dvd (by omega : 0 < a+i) (piece_dvd ha m i)).trans
      (Nat.add_le_add_left hi a))

lemma totalMass_eq (a m : ℕ) : totalMass a m = log (allocation a m) := by
  rw [allocation,Nat.cast_prod,log_prod (fun i _ => by exact_mod_cast (piece_pos a m i).ne')]
  rfl

lemma Run.upper (h : Run a (m+1)) :
    log (blockProduct a (m+1)) ≤ log (overhead m)+totalMass a m := by
  rw [totalMass_eq,← log_mul (by exact_mod_cast (overhead_pos m).ne')
    (by exact_mod_cast (allocation_pos a m).ne'),← Nat.cast_mul]
  apply log_le_log (by exact_mod_cast blockPos h.pos _)
  exact_mod_cast Nat.le_of_dvd (mul_pos (overhead_pos m) (allocation_pos a m)) h.alloc_dvd

lemma Run.gap (h : Run a (m+1)) : ((m:ℝ)+1)*m ≤ a := by
  have hx := h.above
  rw [Nat.add_sub_cancel] at hx
  exact_mod_cast (show (m+1)*m ≤ a by nlinarith)

lemma logDiff (ha : 0 < a) (i m : ℕ) :
    topLog a m - (m:ℝ)/a ≤ log ((a+i:ℕ):ℝ) := by
  have hr : (0:ℝ) < a := by exact_mod_cast ha
  have he : (0:ℝ) < ((a+m:ℕ):ℝ) := by positivity
  have hu := log_le_sub_one_of_pos (div_pos he hr)
  rw [log_div he.ne' hr.ne',Nat.cast_add,add_div,div_self hr.ne'] at hu
  have hv : log (a:ℝ) ≤ log ((a+i:ℕ):ℝ) := log_le_log hr (by norm_cast; omega)
  unfold topLog
  rw [Nat.cast_add]
  linarith

lemma Run.lower (h : Run a (m+1)) :
    ((m:ℝ)+1)*topLog a m-losses m ≤ totalMass a m := by
  have ha := h.pos
  have hr : (0:ℝ) < a := by exact_mod_cast ha
  have hl : ∑ _i ∈ range (m+1), (topLog a m-(m:ℝ)/a) ≤ log (blockProduct a (m+1)) := by
    rw [blockProduct,Nat.cast_prod,log_prod (by intro i _; positivity)]
    exact sum_le_sum (fun i _ => logDiff ha i m)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_sub,← mul_div_assoc] at hl
  have hh : ((m:ℝ)+1)*m/a ≤ 1 := (div_le_one hr).mpr h.gap
  unfold losses
  linarith only [hl,hh,h.upper]

end Neighbours.Sieve
end
