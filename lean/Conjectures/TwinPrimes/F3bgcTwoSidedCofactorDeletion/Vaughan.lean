import Conjectures.TwinPrimes.F3bgcTwoSidedCofactorDeletion.Reciprocity

/-
SPDX-License-Identifier: Apache-2.0
A degree-truncated convolution identity and the mean error of the prime rows.
-/
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace Cofactor
open FlatThree
open FqtBezoutUnitsAndProgressionAvgAux (Λ lambda_pow lambda_eq_zero_of_not_prime_pow irreducible_natDegree_pos sum_mon_lambda sum_lambda_monic_divisors mem_sel mem_mon_iff)


variable {n s k a b j u v H : ℕ} {P A B D E F G S J Q h : R}
variable {α β γ : R → ℂ}

def vn (P : R) : ℂ := Λ P
def dg (P : R) : ℂ := (P.natDegree:ℂ)
def first (k : ℕ) (α : R → ℂ) (P : R) := if P.natDegree ≤ k then α P else 0
def last (k : ℕ) (α : R → ℂ) (P : R) := if k < P.natDegree then α P else 0

theorem vn_le (P : R) : ‖vn P‖ ≤ (P.natDegree:ℝ) := by
  rw [vn,Complex.norm_real,Real.norm_eq_abs]
  by_cases h : ∃ A : R, A.Monic ∧ Irreducible A ∧ ∃ j : ℕ, 1 ≤ j ∧ P = A^j
  · obtain ⟨A,hm,hi,j,hj,rfl⟩ := h
    rw [lambda_pow hm hi hj,Nat.abs_cast,natDegree_pow]
    exact_mod_cast Nat.le_mul_of_pos_left A.natDegree hj
  rw [lambda_eq_zero_of_not_prime_pow h,abs_zero]
  positivity

theorem vn_sum (hP : P.Monic) : ∑ A ∈ divs P, vn A = dg P := by
  let T := (divs P).filter fun A => 1 ≤ A.natDegree
  have hz : ∑ A ∈ T, vn A = ∑ A ∈ divs P, vn A := by
    refine sum_subset (filter_subset _ _) ?_
    intro A ha h
    have he : A.natDegree = 0 := by
      by_contra he
      exact h (mem_filter.mpr ⟨ha,by omega⟩)
    have hh := vn_le A
    rw [he,Nat.cast_zero] at hh
    exact norm_le_zero_iff.mp hh
  have hdeg (A : R) (ha : A ∈ T) : A.natDegree ∈ Icc 1 P.natDegree := by
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    exact mem_Icc.mpr ⟨he,natDegree_le_of_dvd ((div_mem hP.ne_zero).mp ha).2 hP.ne_zero⟩
  rw [← hz,← sum_fiberwise_of_maps_to hdeg,dg,← Complex.ofReal_natCast,
    ← sum_lambda_monic_divisors hP,Complex.ofReal_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [Complex.ofReal_sum]
  apply sum_congr _ (fun _ _ => rfl)
  ext A
  simp only [T,mem_filter,div_mem hP.ne_zero,mem_sel,mem_mon_iff]
  have := (mem_Icc.mp hj).1
  exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.1.2⟩,fun h =>
    ⟨⟨⟨h.1.1,h.2⟩,h.1.2.symm ▸ this⟩,h.1.2⟩⟩

theorem con_deg (hP : P.Monic) : con vn 1 P = dg P := by
  simpa only [con,Pi.one_apply,mul_one] using vn_sum hP

theorem split_length (k : ℕ) (α : R → ℂ) : α = first k α + last k α := by
  funext P
  simp only [first,last,Pi.add_apply]
  split <;> rename_i h
  · rw [ite_eq_right (not_lt_of_ge h),add_zero]
  rw [ite_eq_left (lt_of_not_ge h),zero_add]

theorem con_ladd (α β γ : R → ℂ) (P : R) :
    con (α+β) γ P = con α γ P + con β γ P := by
  simp only [con,Pi.add_apply,add_mul,sum_add_distrib]

theorem con_radd (α β γ : R → ℂ) (P : R) :
    con α (β+γ) P = con α β P + con α γ P := by
  simp only [con,Pi.add_apply,mul_add,sum_add_distrib]

def shortPair (k : ℕ) := con (first k mob) (first k vn)
def longSide (k : ℕ) := con 1 (last k vn)

theorem short_pair_eq (hP : P.Monic) (k : ℕ) :
    con (first k mob) dg P =
    con (shortPair k) 1 P + con (first k mob) (longSide k) P := by
  calc
    _ = con (first k mob) (con vn 1) P :=
      con_eq hP (fun _ _ => rfl) (fun _ h => (con_deg h).symm)
    _ = con (con (first k mob) (first k vn + last k vn)) 1 P := by
      rw [← split_length,con_assoc hP]
    _ = con (con (first k mob) (first k vn) + con (first k mob) (last k vn)) 1 P :=
      con_eq hP (fun _ _ => con_radd _ _ _ _) (fun _ _ => rfl)
    _ = _ := by
      rw [con_ladd,con_assoc hP (first k mob) (last k vn) 1]
      exact congrArg (con (shortPair k) 1 P + ·)
        (con_eq hP (fun _ _ => rfl) (fun _ h => con_comm h (last k vn) 1))

theorem vaughan (hP : P.Monic) (hk : k < P.natDegree) :
    vn P = con (first k mob) dg P - con (shortPair k) 1 P +
      con (last k mob) (longSide k) P := by
  rw [short_pair_eq hP,add_sub_cancel_left,← con_ladd,← split_length,longSide,con_inverse hP,
    last,ite_eq_left hk]

theorem first_zero (ha : A ∈ M a) (hk : k < a) (α : R → ℂ) : first k α A = 0 :=
  ite_eq_right (by rw [(mMem.mp ha).2];omega)
theorem last_zero (ha : A ∈ M a) (hk : a ≤ k) (α : R → ℂ) : last k α A = 0 :=
  ite_eq_right (by rw [(mMem.mp ha).2];omega)

theorem long_zero (ha : A ∈ M a) (hk : a ≤ k) : longSide k A = 0 := by
  refine sum_eq_zero fun P hp => ?_
  obtain ⟨hm,hd⟩ := mMem.mp ha
  have he := natDegree_le_of_dvd ((div_mem hm.ne_zero).mp (div_comp hm hp).1).2 hm.ne_zero
  rw [last,ite_eq_right (by omega : ¬k < (A/P).natDegree),mul_zero]

theorem short_zero (ha : A ∈ M a) (hk : 2*k < a) : shortPair k A = 0 := by
  refine sum_eq_zero fun P hp => ?_
  have he := (div_comp (mMem.mp ha).1 hp).2.2.1
  rw [(mMem.mp ha).2] at he
  unfold first
  split
  · rw [ite_eq_right (by omega : ¬(A/P).natDegree ≤ k),mul_zero]
  exact zero_mul _

theorem first_norm (α : R → ℂ) (k : ℕ) (P : R) : ‖first k α P‖ ≤ ‖α P‖ := by
  unfold first
  split <;> simp
theorem last_norm (α : R → ℂ) (k : ℕ) (P : R) : ‖last k α P‖ ≤ ‖α P‖ := by
  unfold last
  split <;> simp

theorem short_bound (hs : Budget n s) (ha : A ∈ M a) (h : a ≤ n) (k : ℕ) :
    ‖shortPair k A‖ ≤ q (10*(s:ℤ)) := by
  obtain ⟨hm,hd⟩ := mMem.mp ha
  refine norm_q' (hs.dv hm.ne_zero (by omega)) (y := 0+(s:ℤ)) ?_ (by omega)
  intro P hp
  have he := (div_comp hm hp).2.2.1
  exact norm_qmul ((first_norm _ _ _).trans (mob_bound P))
    ((first_norm _ _ _).trans ((vn_le _).trans (hs.num (by omega))))

theorem long_bound (hs : Budget n s) (ha : A ∈ M a) (h : a ≤ n) (k : ℕ) :
    ‖longSide k A‖ ≤ q (10*(s:ℤ)) := by
  obtain ⟨hm,hd⟩ := mMem.mp ha
  refine norm_q' (hs.dv hm.ne_zero (by omega)) (y := s) ?_ (by omega)
  intro P hp
  have he := (div_comp hm hp).2.2.1
  rw [Pi.one_apply,one_mul]
  exact (last_norm _ _ _).trans ((vn_le _).trans (hs.num (by omega)))

theorem con_bilinear (n : ℕ) (α β W : R → ℂ) :
    (∑ F ∈ M n, con α β F * W F) =
    ∑ a ∈ range (n+1), ∑ A ∈ M a, ∑ B ∈ M (n-a), α A*β B*W (A*B) := by
  rw [← deg_pairs n (fun A B => α A*β B*W (A*B))]
  refine sum_congr rfl fun F hF => ?_
  rw [con,sum_mul]
  exact sum_congr rfl fun A hA => by rw [(div_comp (mMem.mp hF).1 hA).2.1]

namespace Row
variable (r : Row n s)

def twisted (α : R → ℂ) (P : R) := ∑ F ∈ M r.u, α F * r.block P F
def rowNorm (α : R → ℂ) := ∑ P ∈ r.Ps, ‖r.twisted α P‖

theorem over_con (hh : ∀ a b, a+b = r.u →
    (∑ P ∈ r.Ps, ‖r.bil a b α β P‖) ≤ q ((r.v:ℤ)+r.u-1900*s)) :
    r.rowNorm (con α β) ≤ q ((r.v:ℤ)+r.u-1899*s) := by
  have he (P : R) : r.twisted (con α β) P =
      ∑ a ∈ range (r.u+1), r.bil a (r.u-a) α β P := con_bilinear _ _ _ _
  simp_rw [rowNorm,he]
  have hu := r.hu
  refine (slide r.Ps (range (r.u+1)) (fun P a => r.bil a (r.u-a) α β P)).trans ?_
  refine sum_q' (r.hs.rg (by omega)) (y := (r.v:ℤ)+r.u-1900*s) ?_ (by omega)
  exact fun a ha => hh _ _ (by have := mem_range.mp ha;omega)

theorem van_left (ha : ∀ A ∈ M a, α A = 0) (β : R → ℂ) (b : ℕ) (z : ℤ) :
    (∑ P ∈ r.Ps, ‖r.bil a b α β P‖) ≤ q z := by
  have he (P : R) : r.bil a b α β P = 0 :=
    sum_eq_zero fun A hA => sum_eq_zero fun _ _ => by rw [ha A hA,zero_mul,zero_mul]
  simp only [he,norm_zero,sum_const_zero]
  exact qn _

theorem over_one (cut : Cut n s r.u r.v r.H r.E.natDegree k)
    (hα : ∀ a ≤ r.u, ∀ A ∈ M a, ‖α A‖ ≤ q (10*(s:ℤ)))
    (hv : ∀ a, 2*k < a → ∀ A ∈ M a, α A = 0) :
    r.rowNorm (con α 1) ≤ q ((r.v:ℤ)+r.u-1899*s) := by
  refine r.over_con fun a b hab => ?_
  have h₁ := cut.smooth
  have h₂ := cut.hi
  rcases le_or_gt a k with hk|hk
  · exact (r.typeI hab (by omega) cut.V (hα a (by omega))).trans (qle (by omega))
  rcases le_or_gt a (2*k) with h|h
  · refine r.typeII (centered r.hs) cut hab hk (by omega) (hα a (by omega)) ?_
    exact fun _ _ => by rw [Pi.one_apply,norm_one];exact qlarge (by omega)
  exact r.van_left (hv _ h) _ _ _

theorem smooth_bil (hab : a+b = r.u) (ha : a ≤ k)
    (cut : Cut n s r.u r.v r.H r.E.natDegree k) :
    (∑ P ∈ r.Ps, ‖r.bil a b (first k mob) dg P‖) ≤ q ((r.v:ℤ)+r.u-1900*s) := by
  let W := fun A => first k mob A * (b:ℂ)
  have he (P : R) : r.bil a b (first k mob) dg P = r.bil a b W (fun _ => 1) P := by
    refine sum_congr rfl fun A _ => sum_congr rfl fun B hB => ?_
    rw [dg,(mMem.mp hB).2,mul_one]
  simp_rw [he]
  have h₁ := cut.smooth
  have h₂ := r.hu
  refine (r.typeI hab (by omega) cut.V ?_).trans (qle (by omega))
  intro A _
  have hb : ‖(b:ℂ)‖ ≤ q s := by rw [Complex.norm_natCast];exact r.hs.num (by omega)
  exact (norm_qmul ((first_norm _ _ _).trans (mob_bound A)) hb).trans (qle (by omega))

theorem over_log (cut : Cut n s r.u r.v r.H r.E.natDegree k) :
    r.rowNorm (con (first k mob) dg) ≤ q ((r.v:ℤ)+r.u-1899*s) := by
  refine r.over_con fun a b hab => ?_
  rcases le_or_gt a k with h|h
  · exact r.smooth_bil hab h cut
  exact r.van_left (fun _ ha => first_zero ha h mob) _ _ _

theorem over_short (cut : Cut n s r.u r.v r.H r.E.natDegree k) :
    r.rowNorm (con (shortPair k) 1) ≤ q ((r.v:ℤ)+r.u-1899*s) :=
  r.over_one cut (fun _ hj _ ha => short_bound r.hs ha (hj.trans r.hu) _)
    (fun _ hj _ ha => short_zero ha hj)

theorem over_long (cut : Cut n s r.u r.v r.H r.E.natDegree k) :
    r.rowNorm (con (last k mob) (longSide k)) ≤ q ((r.v:ℤ)+r.u-1899*s) := by
  refine r.over_con fun a b hab => ?_
  by_cases ha : a ≤ k
  · exact r.van_left (fun _ hA => last_zero hA ha mob) _ _ _
  by_cases hb : b ≤ k
  · simp_rw [r.bil_swap a b]
    exact r.van_left (fun _ hB => long_zero hB hb) _ _ _
  refine r.typeII (centered r.hs) cut hab (by omega) (by omega) ?_ ?_
  · exact fun A _ => ((last_norm _ _ _).trans (mob_bound A)).trans (qle (by omega))
  exact fun B hB => long_bound r.hs hB (by have := r.hu;omega) _

theorem over_vn (hr : Bands s r.u r.v r.H) :
    r.rowNorm vn ≤ q ((r.v:ℤ)+r.u-1897*s) := by
  obtain ⟨k,cut⟩ := cut_exists r.hs hr r.hu r.hv (by have := r.hsize;omega : r.E.natDegree ≤ s)
  have h (P : R) : r.twisted vn P =
      r.twisted (con (first k mob) dg) P - r.twisted (con (shortPair k) 1) P +
      r.twisted (con (last k mob) (longSide k)) P := by
    simp only [twisted,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun A hA => ?_
    have he := cut.hi
    have hm := (mMem.mp hA).2
    rw [vaughan (mMem.mp hA).1 (by omega : k < A.natDegree),add_mul,sub_mul]
  have h₁ (P : R) : ‖r.twisted vn P‖ ≤
      ‖r.twisted (con (first k mob) dg) P‖ + ‖r.twisted (con (shortPair k) 1) P‖ +
      ‖r.twisted (con (last k mob) (longSide k)) P‖ := by
    rw [h]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  refine (sum_le_sum (fun P _ => h₁ P)).trans ?_
  rw [sum_add_distrib,sum_add_distrib]
  have hs := r.hs.big
  exact qsum (qsum (z := (r.v:ℤ)+r.u-1898*s) (r.over_log cut) (r.over_short cut)
    (by omega) (by omega)) (r.over_long cut) (by omega) (by omega)

end Row

def picks (u : ℕ) (K : R) := (primeSet (M u)).filter (fun A => ¬ A ∣ K)

theorem prime_mem : F ∈ primeSet (M u) ↔ F ∈ M u ∧ Irreducible F := mem_filter
theorem pick_mem : F ∈ picks u h ↔ F ∈ M u ∧ Irreducible F ∧ ¬F ∣ h := by
  rw [picks,mem_filter,prime_mem,and_assoc]

theorem pick_cop (hF : F ∈ picks u h) : IsCoprime F h :=
  (pick_mem.mp hF).2.1.coprime_iff_not_dvd.mpr (pick_mem.mp hF).2.2

theorem picks_card (u : ℕ) (K : R) : ((picks u K).card:ℝ) ≤ q u := by
  refine le_trans ?_ (qM u).le
  exact_mod_cast card_le_card (show picks u K ⊆ M u from fun _ h => (pick_mem.mp h).1)

theorem power_size (hs : Budget n s) (hu : u ≤ n) :
    ((powers u).card:ℝ) ≤ q (u/2+1+(s:ℤ)) := by
  refine (Nat.cast_le (α := ℝ) |>.mpr (card_image_le (s := V (u/2+1) ×ˢ range (u+1)))).trans ?_
  refine (card_prod (qv _).le (hs.rg (by omega))).trans (qle ?_)
  omega

theorem norm_vn (hs : Budget n s) (hu : u ≤ n) {j : ℤ} (W : R → ℂ)
    (hw : ∀ A ∈ M u, ‖W A‖ ≤ q j) :
    ‖(u:ℂ)*(∑ A ∈ primeSet (M u), W A) - ∑ A ∈ M u, vn A*W A‖ ≤
      q ((u/2:ℕ)+j+3*s) := by
  let T := (M u).filter fun A => gapPrime u A ≠ 0
  have he : (u:ℂ)*(∑ A ∈ primeSet (M u), W A) - ∑ A ∈ M u, vn A*W A =
      ∑ A ∈ T, (gapPrime u A:ℂ) * W A := by
    rw [primeSet,sum_filter,mul_sum,← sum_sub_distrib]
    unfold T
    rw [sum_filter]
    refine sum_congr rfl fun A _ => ?_
    have hh : (u:ℂ)*(if Irreducible A then W A else 0) - vn A*W A =
        (gapPrime u A:ℂ) * W A := by
      unfold gapPrime vn
      split <;> push_cast <;> ring
    rw [hh]
    split
    · rfl
    next h => simp [not_not.mp h]
  have ht : T ⊆ powers u := fun _ h => (power_support (mem_filter.mp h).1
    (mem_filter.mp h).2).1
  rw [he]
  refine norm_q' ((Nat.cast_le (α := ℝ) |>.mpr (card_le_card ht)).trans (power_size hs hu))
    (y := (s:ℤ)+j) ?_ (by have := hs.big;omega)
  intro A hA
  obtain ⟨hA,hne⟩ := mem_filter.mp hA
  refine norm_qmul ?_ (hw A hA)
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact (power_support hA hne).2.trans (hs.num (by omega))

theorem norm_excluded (hs : Budget n s) (hu : u ≤ n) (hh : h ≠ 0)
    (hd : h.natDegree ≤ 100*n) {j : ℤ} (W : R → ℂ) (hw : ∀ A ∈ M u, ‖W A‖ ≤ q j) :
    ‖(u:ℂ)*(∑ A ∈ primeSet (M u), W A) - (u:ℂ)*∑ A ∈ picks u h, W A‖ ≤
      q (2*(s:ℤ)+j) := by
  have ht : (primeSet (M u)).filter (fun A => A ∣ h) ⊆ divs h := by
    intro A ha
    obtain ⟨ha,hd⟩ := mem_filter.mp ha
    exact (div_mem hh).mpr ⟨(mMem.mp (prime_mem.mp ha).1).1,hd⟩
  rw [← sum_filter_add_sum_filter_not (primeSet (M u)) (fun A => A ∣ h),picks,
    mul_add,add_sub_cancel_right]
  have hb : ‖(u:ℂ)‖ ≤ q s := by rw [Complex.norm_natCast];exact hs.num (by omega)
  refine (norm_qmul hb (norm_q
    ((Nat.cast_le (α := ℝ) |>.mpr (card_le_card ht)).trans (hs.dv hh hd))
    (fun A ha => hw A (prime_mem.mp (mem_filter.mp ha).1).1))).trans (qle ?_)
  omega

theorem weighted_pnt (hs : Budget n s) (hu : u ≤ n) (hh : h ≠ 0)
    (hd : h.natDegree ≤ 100*n) {j : ℤ} (W : R → ℂ) (hw : ∀ A ∈ M u, ‖W A‖ ≤ q j) :
    ‖(u:ℂ)*(∑ A ∈ picks u h, W A) - ∑ A ∈ M u, vn A*W A‖ ≤
      q ((u/2:ℕ)+j+4*s) := by
  have h₁ := norm_excluded hs hu hh hd W hw
  rw [norm_sub_rev] at h₁
  have := hs.big
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (qsum h₁
    (norm_vn hs hu W hw) (by omega) (by omega))

theorem prime_values (hu : 0 < u) : (∑ A ∈ M u, vn A) = (q u:ℂ) := by
  rw [M_eq]
  simp only [vn,← Complex.ofReal_sum,sum_mon_lambda hu,ZMod.card,qnat,Nat.cast_ofNat]

theorem pnt (hs : Budget n s) (hu : u ≤ n) (hu' : 0 < u) (hh : h ≠ 0)
    (hd : h.natDegree ≤ 100*n) :
    |(u:ℝ)*(picks u h).card - q u| ≤ q ((u/2:ℕ)+(4:ℤ)*s) := by
  have ht := weighted_pnt hs hu hh hd (j := 0) (fun _ => 1) (by simp)
  simp only [mul_one,sum_const,nsmul_eq_mul,prime_values hu',add_zero] at ht
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_natCast]
  exact ht

namespace Row
variable (r : Row n s)

theorem over_primes (hr : Bands s r.u r.v r.H) (hK : Q ≠ 0) (hd : Q.natDegree ≤ n) :
    (∑ P ∈ r.Ps, ‖(r.u:ℂ)*∑ A ∈ picks r.u (Q*(P*r.D)), r.block P A‖) ≤
      q ((r.v:ℤ)+r.u-1800*s) := by
  have ht := r.over_vn hr
  let X := fun P => (r.u:ℂ)*∑ A ∈ picks r.u (Q*(P*r.D)), r.block P A
  have he (P : R) (hp : P ∈ r.Ps) :
      ‖X P-r.twisted vn P‖ ≤ q ((r.u/2:ℕ)+(r.H:ℤ)+4*s) := by
    have h := r.degP hp
    have := r.hsize
    have := r.hv
    have := r.hVs
    have hdeg : (Q*(P*r.D)).natDegree ≤ 100*n := by
      rw [natDegree_mul hK ((r.monP hp).mul r.hD).ne_zero,(r.monP hp).natDegree_mul r.hD]
      omega
    exact weighted_pnt r.hs r.hu (mul_ne_zero hK ((r.monP hp).mul r.hD).ne_zero)
      hdeg _ (fun A _ => r.block_norm P A)
  have hle (P : R) (hp : P ∈ r.Ps) :
      ‖X P‖ ≤ ‖X P-r.twisted vn P‖ + ‖r.twisted vn P‖ :=
    norm_le_norm_sub_add _ _
  refine (sum_le_sum hle).trans ?_
  rw [sum_add_distrib]
  obtain ⟨h₁,h₂,_⟩ := hr.outer
  have := r.hs.big
  exact qsum (sum_q r.cardP he) ht (by omega) (by omega)

end Row

end Cofactor
