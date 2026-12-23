import Conjectures.Goldbach.DswFive.Marks.Calc
import Conjectures.Goldbach.DswFive.Marks.Price
-- SPDX-License-Identifier: Apache-2.0

/-! ## Triangle -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinFiveGridCertificate in goldbach-proofs. -/
open scoped Classical
open Finset TwinCert62
noncomputable section
namespace LatticeBound


def leftRate (i d : ℕ) := (leftUp i d:ℝ)/leftDn i d
def rightRate (i j : ℕ) := (rightUp i j:ℝ)/rightDn i j

def charge (c k : ℕ) (S : ℕ → ℝ) (i j : ℕ) : ℝ :=
  let A := 7198-2*j
  let corners := ∑ a ∈ range 2, ∑ b ∈ range 2, ink c k S i j a b
  6*(71/125)*7200^2 * corners * leftRate i A * rightRate i j /
    ((A:ℝ)^2 * (if i=j then 2 else 1))

lemma cost_le (b c k i j : ℕ) (S : ℕ → ℝ) (hi : 2400 ≤ i) (hi' : i < 3420)
    (hj : 2400 ≤ j) (hj' : j < 3420)
    (hs : S i = ((stair b c k i:ℝ)-scale)/scale)
    (ht : S j = ((stair b c k j:ℝ)-scale)/scale) :
    charge c k S i j ≤ (cost b c k i j:ℝ) / prec := by
  let A := 7198-2*j
  have ha : 0 < A := by unfold A; omega
  have hb : 0 < 7198-2*i := by omega
  have di : 0 < leftDn i A := by unfold leftDn; split <;> omega
  have dj : 0 < rightDn i j := by
    unfold rightDn
    split
    · omega
    · exact (rho_eq (i:=j) (by omega) hb).2
  have hd : 0 < denom i j := by
    change 0 < 125*scale*leftDn i A*rightDn i j*A^2*(if i=j then 2 else 1)
    unfold scale
    split <;> positivity
  have cc : (∑ a ∈ range 2, ∑ r ∈ range 2, ink c k S i j a r) =
      (total b c k i j:ℝ)/(scale*51840000) := by
    simp only [sum_range_succ,sum_range_zero,zero_add,corner_eq c k _ _ i j _ _ S hi hj hs ht]
    simp only [total,Nat.cast_add,add_zero,← add_div]
  refine le_trans (b := (numer b c k i j:ℝ)/denom i j/prec) ?_
    (div_le_div_of_nonneg_right (rounded _ _ hd) (Nat.cast_nonneg _))
  unfold charge
  dsimp only
  rw [cc,leftRate,rightRate]
  apply le_of_eq
  unfold numer denom
  have pr : (prec:ℝ) ≠ 0 := by norm_num [prec]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ite,Nat.cast_one,Nat.cast_ofNat]
  rw [mul_div_assoc,div_right_comm _ _ (prec:ℝ),mul_div_cancel_right₀ _ pr]
  ring

end LatticeBound
end
end

/-! ## RowsSum -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinFiveGridCertificate in goldbach-proofs. -/
open scoped Classical
open Finset TwinCert62
noncomputable section
namespace LatticeBound


def keepRow (b i j : ℕ) : Prop :=
  i+7200 ≤ 4*(j+1) ∧ 5*i+2*j ≤ 3*7200 ∧ 7200+(b-2)*j ≤ b*(i+1)

def cells (b : ℕ) := ((band ×ˢ band).filter (fun p => p.2 ≤ p.1)).filter fun p => keepRow b p.1 p.2

lemma rect_eq (b i j : ℕ) (hb : b=5 ∨ b=7) (hi : i ∈ band) :
    j ∈ Ico (bot i) (countHi b i) ↔ j ∈ band ∧ j ≤ i ∧ keepRow b i j := by
  rw [band,mem_Ico] at hi
  rw [mem_Ico,band,mem_Ico]
  unfold bot countHi keepRow
  rcases hb with rfl|rfl <;> norm_num <;> omega

lemma rows_eq (b : ℕ) (hb : b=5 ∨ b=7) (f : ℕ → ℕ → ℝ) :
    (∑ p ∈ cells b, f p.1 p.2) = ∑ i ∈ band, ∑ j ∈ Ico (bot i) (countHi b i), f i j := by
  unfold cells
  rw [filter_filter,sum_filter,sum_product]
  refine sum_congr rfl fun i h => ?_
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext j
  rw [mem_filter,rect_eq b i j hb h]

lemma tally (b c k L : ℕ) (S : ℕ → ℝ) (hb : b=5 ∨ b=7)
    (hs : ∀ i ∈ band, S i = ((stair b c k i:ℝ)-scale)/scale)
    (hv : acc (lineSum b c k) 2400 1020 = L) :
    (∑ p ∈ cells b, charge c k S p.1 p.2) ≤ (L:ℝ)/prec := by
  rw [rows_eq _ hb]
  have sum : (∑ i ∈ band, ∑ j ∈ Ico (bot i) (countHi b i), cost b c k i j) = L := by
    simp only [acc_Ico]
    change (∑ i ∈ Ico 2400 3420, lineSum b c k i) = L
    rw [acc_Ico]
    exact hv
  rw [← sum]
  simp only [Nat.cast_sum,sum_div]
  refine sum_le_sum fun i hi' => sum_le_sum fun j hj' => ?_
  have h := ((rect_eq b i j hb hi').mp hj').1
  exact cost_le b c k i j S (mem_Ico.mp hi').1 (mem_Ico.mp hi').2
    (mem_Ico.mp h).1 (mem_Ico.mp h).2 (hs i hi') (hs j h)

def tab (b : ℕ) := ∑ p ∈ cells b, charge 3800000 1440000 (step b 3800000 1440000) p.1 p.2

theorem tab_le {b L : ℕ} (hb : b=5 ∨ b=7) (h : acc (lineSum b 3800000 1440000) 2400 1020 = L) :
    tab b ≤ (L:ℝ)/prec :=
  tally b 3800000 1440000 L _ hb (fun i hi =>
    stair_eq _ _ _ _ (by omega) (by decide) (by decide) (mem_Ico.mp hi).1) h

end LatticeBound
end
end

/-! ## Rates -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinFiveGridCertificate in goldbach-proofs. -/
open scoped Classical
open Finset TwinCert62
noncomputable section
namespace LatticeBound


lemma log_rate {i d : ℕ} (hi : 0 < i) (hd : 0 < d)
    (ha : 2*d ≤ i) (hc : 58*i+125 ≤ 125*d) :
    (1 + Real.log (((i:ℝ)+1-d)/d)) / i ≤ 67/(125*(d:ℝ)) := by
  have h1 : (d:ℝ) ≤ i := by exact_mod_cast (show d ≤ i by omega)
  have hp : 0 < ((i:ℝ)+1-d)/d := div_pos (by linarith only [h1]) (by positivity)
  have he : 58*(i:ℝ)+125 ≤ 125*d := by exact_mod_cast hc
  refine (div_le_div_of_nonneg_right
    (show 1 + Real.log (((i:ℝ)+1-d)/d) ≤ ((i:ℝ)+1-d)/d from
      by linarith only [Real.log_le_sub_one_of_pos hp]) (Nat.cast_nonneg i)).trans ?_
  field_simp
  linarith only [he]

lemma left_bound {i d : ℕ} (hi : 0 < i) (hd : 0 < d) :
    HatDensity.profile true i d ≤ leftRate i d := by
  unfold HatDensity.profile leftRate leftUp leftDn
  rw [ite_eq_left rfl]
  dsimp only
  by_cases h : i+1 ≤ 2*d
  · simp only [ite_eq_left h,Nat.cast_one,le_refl]
  simp only [ite_eq_right h,Nat.cast_mul,Nat.cast_ofNat]
  have ha : 2*d ≤ i := by omega
  by_cases hc : 58*i+125 ≤ 125*d
  · rw [ite_eq_left hc,ite_eq_left ⟨ha,by omega⟩,Nat.cast_ofNat]
    exact min_le_of_right_le (log_rate hi hd ha hc)
  rw [ite_eq_right hc,Nat.cast_ofNat]
  split
  · exact min_le_left _ _
  · refine max_le ?_ le_rfl
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast (show 125*d ≤ 71*i by omega)

lemma right_bound (i j : ℕ) :
    HatDensity.profile true j (7198-2*i) ≤ TwinCert62.rho j (7198-2*i) := by
  unfold HatDensity.profile TwinCert62.rho
  rw [ite_eq_left rfl]
  dsimp only
  split
  · exact le_rfl
  · split
    · exact (min_le_left _ _).trans (le_max_right _ _)
    · exact le_rfl

end LatticeBound
end
end

/-! ## Single -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinFiveGridCertificate in goldbach-proofs. -/
open scoped Classical
open Finset TwinCert62
noncomputable section
namespace LatticeBound


open Buch

def unitRate (i j : ℕ) :=
  3*(71/125)*7200^2 * leftRate i (7198-2*j) * rightRate i j / ((7198-2*j:ℕ):ℝ)^2

variable {i j p : ℕ}

lemma in_cells (hp : p=5 ∨ p=7) (hx : 2400 ≤ j ∧ j ≤ i ∧ i < 3420 ∧ keepRow p i j) :
    Buch.Valid i j ∧ (7*j+9 ≤ 14400+2*i → DswMarks.Territory i j) := by
  unfold keepRow at hx
  have hh : 7200+5*j ≤ 7*(i+1) := by rcases hp with rfl|rfl <;> omega
  constructor
  · unfold Buch.Valid; omega
  · intro hw
    have hi2 : i ≤ 3272 := by by_cases hj : j ≤ 2617 <;> omega
    constructor <;> omega

lemma unit_le {a b : ℝ}
    (ha : a ≤ leftRate i (7198-2*j)) (hn : 0 ≤ a) (hb : b ≤ rightRate i j) (hn' : 0 ≤ b) :
    3*(71/125)*7200^2 * a * b / ((7198-2*j:ℕ):ℝ)^2 ≤ unitRate i j := by
  unfold unitRate
  have ha' := hn.trans ha
  exact div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left ha (by norm_num)) hb hn' (by positivity)) (by positivity)

lemma right_cheap (h : 7*j+9 ≤ 14400+2*i) : rightRate i j = 1/(j:ℝ) := by
  rw [rightRate,rightUp,rightDn,ite_eq_left h,ite_eq_left h,Nat.cast_one]

lemma right_full (hj : 0 < j) (hi : i < 3420) (h : ¬7*j+9 ≤ 14400+2*i) :
    rightRate i j = TwinCert62.rho j (7198-2*i) := by
  rw [rightRate,rightUp,rightDn,ite_eq_right h,ite_eq_right h]
  exact (rho_eq hj (by omega : 0 < 7198-2*i)).1.symm

lemma up_mono {F : Type} [Field F] {f : ℝ → ℕ → Fˣ → Polynomial F → ℝ}
    {a b : ℝ} (hf : Up f a) (hab : a ≤ b) : Up f b := by
  intro ε hε
  obtain ⟨k,hk,h⟩ := hf ε hε
  refine ⟨k,hk,fun κ hκ hle => ?_⟩
  filter_upwards [h κ hκ hle] with n hn s H hh
  exact (hn s H hh).trans (add_le_add_left hab _)

lemma single (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (hp : p=5 ∨ p=7) (hx : 2400 ≤ j ∧ j ≤ i ∧ i < 3420 ∧ keepRow p i j) (a b : ℕ) (ha : a<2) (hb : b<2) :
    Up (F:=F) (pair i j (hat i a) (hat j b)) (unitRate i j) := by
  obtain ⟨hv,ht⟩ := in_cells hp hx
  obtain ⟨hj,hji,hi,_⟩ := id hv
  have hdi : 0 < i := by omega
  have hdj : 0 < j := by omega
  have hd : 0 < 7198-2*j := by omega
  have hnn := HatDensity.profile_nn true hdi hd
  have hl := left_bound hdi hd
  by_cases h : 7*j+9 ≤ 14400+2*i
  · refine up_mono (DswPrime.hat_up F h2 true i j (ht h) a b) ?_
    exact unit_le hl hnn (right_cheap h).symm.le (by positivity)
  · have hv' := Buch.hat_up Conjectures.TwinPrimes.OddtwinHatLayerDensity
      Conjectures.TwinPrimes.OddtwinHatModelLayers Conjectures.TwinPrimes.OddtwinHatSquareTransfer
      Conjectures.TwinPrimes.OddtwinHatUnsignedAverage F h2 true i j hv a b ha hb
    refine up_mono hv' ?_
    rw [Buch.bound,← DswMarks.mesh_eq,← DswMarks.mesh_eq]
    exact unit_le hl hnn ((right_bound i j).trans (right_full hdj hi h).symm.le)
      (HatDensity.profile_nn true hdj (by omega : 0 < 7198-2*i))

end LatticeBound
end
end

/-! ## Cell -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinFiveGridCertificate in goldbach-proofs. -/
open scoped Classical
open Finset TwinCert62
noncomputable section
namespace LatticeBound


open Buch
open scoped Polynomial

def s (p : ℕ) := TwinCert62.step p 3800000 1440000
def center : ℝ := (3800000:ℝ)/10000000
def shift := center^2 - (1440000:ℝ)/10000000

def entry {F : Type} [Field F] [Fintype F] (p i j : ℕ) :=
  Buch.cell (F:=F) i j center shift (s p i) (s p j)

lemma one (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (p i j : ℕ) (hp : p=5 ∨ p=7) (hx : 2400 ≤ j ∧ j ≤ i ∧ i < 3420 ∧ keepRow p i j) :
    Up (F:=F) (entry p i j) (charge 3800000 1440000 (s p) i j) := by
  let c := center
  let k := shift
  let u := s p i
  let v := s p j
  let w (a b : ℕ) :=
    let p := ((j:ℝ)+a)/7200
    let q := ((i:ℝ)+b)/7200
    (p-c)*(q-c)-v*(q-1/3)-u*(p-1/3)-k
  let f (a b : ℕ) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : F[X]) :=
    w a b * pair i j (hat i b) (hat j a) κ n s h
  let g (a b : ℕ) := |w a b| * unitRate i j
  have hf (a : ℕ) (ha : a ∈ range 2) (b : ℕ) (hb : b ∈ range 2) : Up (f a b) (g a b) :=
    up_mul (w a b) (single F h2 hp hx b a (mem_range.mp hb) (mem_range.mp ha))
  have hsum := up_sum (range 2)
    (fun a κ n s h => ∑ b ∈ range 2, f a b κ n s h)
    (fun a => ∑ b ∈ range 2, g a b)
    (fun a ha => up_sum (range 2) (f a) (g a) (hf a ha))
  refine up_eq (up_mul (if i=j then (1:ℝ) else 2) hsum) ?_ ?_
  · intro κ n s h
    unfold entry Buch.cell
    apply congrArg (fun z : ℝ => (if i=j then (1:ℝ) else 2)*z)
    exact Conjectures.TwinPrimes.OddtwinHatCornerExpansion F h2 i j hx.1 hx.2.1 hx.2.2.1 κ n s h c k u v
  · dsimp only [g]
    simp_rw [← Finset.sum_mul]
    unfold charge unitRate
    dsimp only [w]
    have he (a b : ℕ) : ink 3800000 1440000 (s p) i j a b =
        |(((j:ℝ)+a)/7200-c)*(((i:ℝ)+b)/7200-c)-v*(((i:ℝ)+b)/7200-1/3)-
          u*(((j:ℝ)+a)/7200-1/3)-k| := by norm_num [ink,c,k,u,v,shift,center]
    simp_rw [he]
    by_cases e : i=j
    · simp only [ite_eq_left e, abs_one]
      ring
    · simp only [ite_eq_right e, abs_of_pos (by norm_num : (0:ℝ)<2)]
      ring

theorem whole (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (p : ℕ) (hp : p=5 ∨ p=7) :
    Up (F:=F) (fun κ n s h => ∑ x ∈ cells p, entry p x.1 x.2 κ n s h) (tab p) := by
  refine up_sum (cells p) (fun x => entry p x.1 x.2)
    (fun x => charge 3800000 1440000 (s p) x.1 x.2) ?_
  intro x
  rw [cells,mem_filter,mem_filter,mem_product,band,mem_Ico,mem_Ico]
  intro hx
  exact one F h2 p x.1 x.2 hp ⟨hx.1.1.2.1,hx.1.2,hx.1.1.1.2,hx.2⟩

end LatticeBound
end
end
