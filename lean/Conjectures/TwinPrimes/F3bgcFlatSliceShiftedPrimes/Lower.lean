import Conjectures.TwinPrimes.F3bgcFlatSliceShiftedPrimes.Setup

/-
SPDX-License-Identifier: Apache-2.0
The lower divisor range. Group by the common divisor of the
squarefree modulus and the square written in the squarefree test.
-/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace SliceShift
open FlatThree

variable {n t w H r k a l D j : ℕ} {P F c d Z h J B y x : R}

def combined (J d : R) := J^2*rest d J

theorem combine_dvd (hd : d ∈ sfM D) (hm : J.Monic) :
    combined J d ∣ P ↔ d ∣ P ∧ J^2 ∣ P := by
  constructor
  · rintro ⟨F,rfl⟩
    rw [combined,mul_assoc,rest_equiv hd hm (by decide : (2:ℕ) ≠ 0)]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
  rintro ⟨hp,F,rfl⟩
  exact mul_dvd_mul_left _ ((rest_equiv hd hm (by decide : (2:ℕ) ≠ 0) F).mp hp)

theorem combine_mem (hd : d ∈ sfM D) (hj : J ∈ M j) :
    combined J d ∈ M (j+j+(D-(overlap d J).natDegree)) := by
  refine mMul (mMem.mpr ⟨(mMem.mp hj).1.pow _,?_⟩) (sfMem.mp (rest_props hd J).1).1
  rw [natDegree_pow,(mMem.mp hj).2,two_mul]

theorem combine_inj {d' : R} (hm : J.Monic) (hd : d ∈ sfM D) (hd' : d' ∈ sfM D)
    (ho : overlap d J = overlap d' J) (he : combined J d = combined J d') : d = d' := by
  have hh := mul_left_cancel₀ (pow_ne_zero _ hm.ne_zero) he
  exact (rest_props hd J).2.symm.trans (by rw [ho,hh,(rest_props hd' J).2])

theorem rev_div (ht : Twist n Z h) : B ∣ revertP Z h c x ↔ B ∣ c^3*x-h := by
  have hi := scalar_unit ht.zn ht.zd
  exact ⟨((isCoprime_zero_left.mpr hi).of_isCoprime_of_dvd_left (dvd_zero B)).dvd_of_dvd_mul_left,
    fun h => dvd_mul_of_dvd_right h _⟩

theorem rev_class (ht : Twist n Z h) (hcop : IsCoprime c h) (hc : c.Monic)
    (hy : B ∣ revertP Z h c y) : B ∣ revertP Z h c x ↔ B ∣ x-y := by
  rw [rev_div ht] at hy ⊢
  have hbc : IsCoprime B c := by
    refine isCoprime_of_prime_dvd (fun he => hc.ne_zero he.2) ?_
    intro p hp hpB hpc
    have hh := dvd_sub (dvd_mul_of_dvd_left (hpc.trans (dvd_pow_self _ (by decide : (3:ℕ) ≠ 0)))
      y) (hpB.trans hy)
    rw [sub_sub_cancel] at hh
    exact hp.not_isUnit (hcop.isUnit_of_dvd' hpc hh)
  rw [← dvd_sub_left hy,sub_sub_sub_cancel_right,← mul_sub]
  exact ⟨hbc.pow_right.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩

def rep (Z h c B : R) := if he : ∃ x, B ∣ revertP Z h c x then Classical.choose he else 0

def oneResidue (n l : ℕ) (Z h c B : R) :=
  |∑ F ∈ residue (flat (n-3*l)) B (rep Z h c B), wt false F|

def both (n l : ℕ) (Z h c J d : R) : Finset R :=
  (flat (n-3*l)).filter fun F => d ∣ revertP Z h c F ∧ J^2 ∣ revertP Z h c F

theorem both_bound (ht : Twist n Z h) (hcop : IsCoprime c h) (hc : c ∈ M l)
    (hm : J.Monic) (hd : d ∈ sfM D) :
    |∑ F ∈ both n l Z h c J d, mu F| ≤ oneResidue n l Z h c (combined J d) := by
  by_cases hv : ∃ x, combined J d ∣ revertP Z h c x
  · have hrep : combined J d ∣ revertP Z h c (rep Z h c (combined J d)) := by
      rw [rep,dite_eq_left hv]; exact Classical.choose_spec hv
    have he : both n l Z h c J d =
        residue (flat (n-3*l)) (combined J d) (rep Z h c (combined J d)) := by
      ext F
      rw [both,residue,mem_filter,mem_filter,← combine_dvd hd hm,
        rev_class ht hcop (mMem.mp hc).1 hrep]
    rw [he]
    exact le_rfl
  have he : both n l Z h c J d = ∅ :=
    filter_eq_empty_iff.mpr fun F _ h => hv ⟨F,(combine_dvd hd hm).mpr h⟩
  rw [he,sum_empty,abs_zero]
  exact abs_nonneg _

def batch (n l D : ℕ) (Z h c J : R) :=
  ∑ d ∈ sfM D, |∑ F ∈ both n l Z h c J d, mu F|

theorem batch_small (s : Setup n t w H r k a) (ht : Twist n Z h) (hcop : IsCoprime c h)
    (hc : c ∈ M l) (hl : l ≤ 10*a) (hj : J ∈ M j) (hj' : j ≤ k)
    (hd : D+w ≤ 2*(n/3)+2) :
    batch n l D Z h c J ≤ (3:ℝ)^(size n-7*k) := by
  obtain ⟨hm,he⟩ := mMem.mp hj
  have hs := s.tiny.div J hm.ne_zero (by have := s.rates.more; omega)
  have := s.size
  have := s.cut
  refine sum_cover (j := size n-8*k) (fun d y => overlap d J = y) hs ?_ ?_ (by omega)
  · exact fun d h => ⟨_,(div_mem hm.ne_zero).mpr
      ⟨overlap_monic (mMem.mp (sfMem.mp h).1).1 _,gcd_dvd_right _ _⟩,rfl⟩
  intro y _ T hT
  have hlev := s.single hl hj' hd (t' := j+j+(D-y.natDegree)) (by omega)
  have hsg := signed (ok_sub ht.okn (s.long hl).le) hlev (rep Z h c) false
  refine le_trans ?_ (hsg.trans (rPow (by have := size_sub (s.long hl).le; omega)))
  refine sum_inject (combined J) ?_ ?_ ?_ (fun _ _ => abs_nonneg _)
  · intro d hd
    rw [← (hT _ hd).2]
    exact combine_mem (hT _ hd).1 hj
  · exact fun d h d' h' => combine_inj hm (hT _ h).1 (hT _ h').1
      ((hT _ h).2.trans (hT _ h').2.symm)
  · exact fun d h => both_bound ht hcop hc hm (hT _ h).1

theorem batch_flip (n l D : ℕ) (Z h c J : R) : batch n l D Z h c J ≤
    ∑ F ∈ flat (n-3*l) with J^2 ∣ revertP Z h c F,
      (((sfM D).filter fun d => d ∣ revertP Z h c F).card:ℝ) := by
  refine (sum_le_sum (fun d _ => abs_sum_card (both n l Z h c J d) mu (fun _ _ => mu_le _))).trans ?_
  rw [← Nat.cast_sum,← Nat.cast_sum]
  apply Nat.cast_le.mpr
  simp only [both,count_eq]
  rw [sum_comm,sum_filter]
  exact sum_le_sum fun F _ => by
    by_cases hF : J^2 ∣ revertP Z h c F <;> simp [hF]

theorem batch_card (s : Setup n t w H r k a) (ht : Twist n Z h) (hc : c ∈ M l)
    (hl : l ≤ 10*a) (D : ℕ) (J : R) :
    batch n l D Z h c J ≤ ((sqMult (flat n) J).card:ℝ)*3^a := by
  refine (batch_flip ..).trans ?_
  have hh : ((flat (n-3*l)).filter fun F => J^2 ∣ revertP Z h c F).card ≤
      (sqMult (flat n) J).card :=
    card_le_card_of_injOn (revertP Z h c)
      (fun _ h => mem_filter.mpr ⟨ht.rev_mem hc (s.long hl).le (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
      (ht.rev_inj (mMem.mp hc).1).injOn
  refine (sum_le_card_nsmul _ _ ((3:ℝ)^a) ?_).trans ?_
  · intro F hF
    obtain ⟨hm,hd⟩ := mMem.mp (fMem.mp (ht.rev_mem hc (s.long hl).le (mem_filter.mp hF).1)).1
    refine real_pow ((card_le_card ?_).trans (s.tiny.div _ hm.ne_zero (by omega)))
    intro d h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact (div_mem hm.ne_zero).mpr ⟨(mMem.mp (sfMem.mp h₁).1).1,h₂⟩
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity)

theorem batch_level (s : Setup n t w H r k a) (ht : Twist n Z h) (hcop : IsCoprime c h)
    (hc : c ∈ M l) (hl : l ≤ 10*a) (j : ℕ) (hd : D+w ≤ 2*(n/3)+2) :
    ∑ J ∈ sfM j, batch n l D Z h c J ≤ (3:ℝ)^(size n-90*a) := by
  have hm : (sfM j).card ≤ 3^j := (card_filter_le ..).trans (mCard j).le
  have := s.cut
  have := s.size
  by_cases hj : j ≤ k
  · exact sum_pow hm (fun _ h => batch_small s ht hcop hc hl (sfMem.mp h).1 hj hd) (by omega)
  by_cases h₃ : 3*j ≤ n
  · refine sum_pow (j := size (n-3*j)+a) hm ?_ (by have := size_sub h₃; omega)
    intro J hJ
    refine (batch_card s ht hc hl D J).trans ?_
    have hn := (mMem.mp (sfMem.mp hJ).1).1.ne_zero
    rw [sq_flat hJ h₃,card_image_of_injective _ (mul_right_injective₀ (pow_ne_zero _ hn)),
      flat_card (ok_sub ht.okn h₃),Nat.cast_pow,Nat.cast_ofNat,pow_add]
  refine le_trans (sum_le_sum (fun J _ => batch_card s ht hc hl D J)) ?_
  have he (J : R) (hJ : J ∈ sfM j) : ((sqMult (flat n) J).card:ℝ)*3^a = 0 := by
    have hz : sqMult (flat n) J = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h => h₃ (sq_fibre hJ h).1
    rw [hz,card_empty,Nat.cast_zero,zero_mul]
  rw [sum_eq_zero he]
  positivity

theorem sf_block (ht : Twist n Z h) (hc : c ∈ M l) (hl : 3*l ≤ n) (d : R) :
    (∑ F ∈ flat (n-3*l) with d ∣ revertP Z h c F, mu F * sfFlag (revertP Z h c F)) =
      ∑ j ∈ range (n/2+1), ∑ J ∈ sfM j, mu J * ∑ F ∈ both n l Z h c J d, mu F := by
  have he (F : R) (hF : F ∈ flat (n-3*l)) :
      (if d ∣ revertP Z h c F then mu F*sfFlag (revertP Z h c F) else 0) =
      ∑ j ∈ range (n/2+1), ∑ J ∈ sfM j,
        if d ∣ revertP Z h c F ∧ J^2 ∣ revertP Z h c F then mu J*mu F else 0 := by
    by_cases h : d ∣ revertP Z h c F
    · rw [ite_eq_left h,sf_expand (fMem.mp (ht.rev_mem hc hl hF)).1]
      simp only [mul_sum,h,true_and]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun J _ => by split <;> ring
    simp [h]
  rw [sum_filter,sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  rw [both,sum_filter,mul_sum]
  exact sum_congr rfl fun F _ => by split <;> simp

theorem lower_block (s : Setup n t w H r k a) (ht : Twist n Z h) (hcop : IsCoprime c h)
    (hc : c ∈ M l) (hl : l ≤ 10*a) (hd : D+w ≤ 2*(n/3)+2) :
    |localPiece n l D Z h c sfFlag| ≤ (3:ℝ)^(size n-89*a) := by
  rw [local_expand]
  have he (d : R) (_ : d ∈ sfM D) :
      |mu d * ∑ F ∈ flat (n-3*l) with d ∣ revertP Z h c F, mu F * sfFlag (revertP Z h c F)| ≤
      ∑ j ∈ range (n/2+1), ∑ J ∈ sfM j, |∑ F ∈ both n l Z h c J d, mu F| := by
    rw [sf_block ht hc (s.long hl).le,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (mu_le _)).trans
      ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => (abs_sum_le_sum_abs ..).trans ?_))
    exact sum_le_sum fun J _ => by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (mu_le _)
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum he).trans ?_)
  rw [sum_comm]
  refine sum_pow (j := size n-90*a) ((card_range _).le.trans
    ((show n/2+1 ≤ n+1 by omega).trans s.tiny.poly)) ?_ (by have := s.size; have := s.cut; omega)
  intro j _
  rw [sum_comm]
  exact batch_level s ht hcop hc hl j hd

theorem lower_piece (s : Setup n t w H r k a) (ht : Twist n Z h)
    (hc : c ∈ M l) (hl : l ≤ 10*a) (hcop : IsCoprime c h) (D : ℕ) :
    |lowerW n w D * localPiece n l D Z h c sfFlag| ≤ (3:ℝ)^(size n-87*a) := by
  rw [lowerW]
  split
  · rw [abs_mul]
    refine (mul_le_mul (slope_le s (Nat.sub_le ..)) (lower_block s ht hcop hc hl (by omega))
      (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]
    exact rPow (by have := s.size; have := s.cut; omega)
  rw [zero_mul,abs_zero]
  positivity

def primeLine (n l : ℕ) (Z h c : R) :=
  ∑ F ∈ flat (n-3*l) with Irreducible (revertP Z h c F), mu F

def chargeLine (n l : ℕ) (Z h c : R) (W : ℕ → ℝ) :=
  ∑ F ∈ flat (n-3*l) with Squarefree F,
    if Squarefree (revertP Z h c F) then seam W (revertP Z h c F) else 0

theorem chargeLine_nn (n l : ℕ) (Z h c : R) (W : ℕ → ℝ) : 0 ≤ chargeLine n l Z h c W :=
  sum_nonneg fun _ _ => ite_nonneg (abs_nonneg _) le_rfl

theorem line_total (s : Setup n t w H r k a) (ht : Twist n Z h)
    (hc : c ∈ M l) (hl : l ≤ 10*a) :
    (n:ℝ)*primeLine n l Z h c =
      linePiece n l Z h c (lowerW n w) sfFlag + linePiece n l Z h c (upperW n w) mu +
        linePiece n l Z h c (cutoff n w) mu := by
  unfold primeLine linePiece
  rw [sum_filter,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun F hF => ?_
  have he := prime_test s.tiny.pos s.scale.wp (fMem.mp (ht.rev_mem hc (s.long hl).le hF)).1
  split_ifs at he ⊢ <;> linear_combination mu F * he

theorem line_seam (n l : ℕ) (Z h c : R) (W : ℕ → ℝ) :
    |linePiece n l Z h c W mu| ≤ chargeLine n l Z h c W := by
  rw [chargeLine,sum_filter]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun F _ => ?_)
  split_ifs with hF hp
  · rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_left (by positivity) (mu_le F)).trans
      (mul_le_of_le_one_left (abs_nonneg _) (mu_le _))
  · rw [mu_sf (revertP ..),ite_eq_right hp,zero_mul,mul_zero,abs_zero]
  · rw [mu_sf F,ite_eq_right hF,zero_mul,abs_zero]

theorem primeLine_bound (s : Setup n t w H r k a) (ht : Twist n Z h)
    (hc : c ∈ M l) (hl : l ≤ 10*a) (hcop : IsCoprime c h) :
    |(n:ℝ)*primeLine n l Z h c| ≤
      (3:ℝ)^(size n-85*a) + chargeLine n l Z h c (cutoff n w) := by
  rw [line_total s ht hc hl]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans ?_) (line_seam ..))
  rw [line_expand ht hc (s.long hl).le,line_expand ht hc (s.long hl).le]
  have hn := (card_range (n+1)).le.trans s.tiny.poly
  refine (add_le_add ((abs_sum_le_sum_abs ..).trans (sum_pow hn
    (fun D _ => lower_piece s ht hc hl hcop D) le_rfl))
    ((abs_sum_le_sum_abs ..).trans (sum_pow hn
      (fun D _ => upper_piece s ht hc hl hcop D) le_rfl))).trans ?_
  have := s.size
  have := s.cut
  have := s.big
  exact add_pow (by omega) (by omega)

end SliceShift
