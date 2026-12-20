import Conjectures.Goldbach.AlgwPosconeQuatOneFifteenIsotropicOrthantConjecture.Elementary
import Conjectures.Goldbach.AlgwPosconeQuatThreeThirteenIsotropicOrthantConjecture.Counting

-- SPDX-License-Identifier: Apache-2.0
-- Adapted for coefficients (1,3,13,39) from the Goldbach community proof
-- AlgwPosconeQuatOneFifteenIsotropicOrthantConjecture by lishuchen0625-cyber
-- (goldbach-proofs, ee91412df). The original attribution also applies below.

namespace Pos39Factor

def intForm (a b c d : ℤ) : ℤ := a^2+3*b^2+13*c^2+39*d^2
open Finset Pos39Ram Pos15CRT Pos39Block Pos15Model
open Pos15Block (block exp_add rational inverse residual phase0 expand_term residual_term completion Four tensor tensor_sum mass tensor_norm bil bil_expansion)
open Pos39Count hiding V
noncomputable section

def form {p : ℕ} (v : Space p) := Pos39Gauss.form v.1 v.2.1 v.2.2.1 v.2.2.2
def modWeight {p : ℕ} (r : ZMod p) : ℝ :=
  if r = 0 then -1 else 1/((p:ℝ)-1)
def fwd (p : ℕ) (v : V) := modWeight (form (red p v))
def back (u : V) (p : ℕ) (v : V) := modWeight (form (red p u-red p v))
def dual (u : V) (S T : Finset ℕ) (p : ℕ) (v : V) :=
  (if p ∈ S then fwd p v else 1) * (if p ∈ T then back u p v else 1)
def packet (u : V) (S T : Finset ℕ) (v : V) := ∏ p ∈ S ∪ T, dual u S T p v
def pairMain (u : V) (S T : Finset ℕ) := ∏ p ∈ S ∪ T, mean p (dual u S T p)

variable {p w x y z : ℕ} {S T : Finset ℕ}

lemma modWeight_nat (p n : ℕ) : modWeight (n:ZMod p) = localWeight p n := by
  simp only [modWeight,localWeight,ZMod.natCast_eq_zero_iff]

lemma form_nat (p : ℕ) (v : V) : form (red p v) = (value v:ZMod p) := by
  simp [form,red,map4,value,Pos39Gauss.form,Q]

lemma fwd_eq (p : ℕ) (v : V) : fwd p v = localWeight p (value v) := by
  rw [fwd,form_nat,modWeight_nat]

lemma back_eq (p : ℕ) (v : V) (hv : v ∈ cells w x y z) :
    back (w,x,y,z) p v = localWeight p (value (rest w x y z v)) := by
  simp only [cells,mem_product,mem_Icc] at hv
  have he : red p (w,x,y,z)-red p v = red p (rest w x y z v) := by
    simp only [red,map4,rest,Nat.cast_sub (show v.1 ≤ w by omega),
      Nat.cast_sub (show v.2.1 ≤ x by omega),Nat.cast_sub (show v.2.2.1 ≤ y by omega),
      Nat.cast_sub (show v.2.2.2 ≤ z by omega)]
    rfl
  rw [back,he,form_nat,modWeight_nat]

lemma packet_eval (S T : Finset ℕ) (v : V) (hv : v ∈ cells w x y z) :
    packet (w,x,y,z) S T v = term S (value v) * term T (value (rest w x y z v)) := by
  unfold packet dual term
  rw [prod_mul_distrib]
  simp_rw [fwd_eq,back_eq _ v hv]
  rw [← prod_filter,← prod_filter]
  have e1 : (S ∪ T).filter (fun p => p ∈ S) = S := by ext; simp
  have e2 : (S ∪ T).filter (fun p => p ∈ T) = T := by ext; simp
  rw [e1,e2]

lemma mod_abs (hp : Nat.Prime p) (a : ZMod p) : |modWeight a| ≤ 1 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have h := local_abs hp a.val
  rwa [← modWeight_nat, ZMod.natCast_zmod_val] at h

lemma dual_abs (u v : V) (S T : Finset ℕ) (hp : Nat.Prime p) :
    |dual u S T p v| ≤ 1 := by
  rw [dual,abs_mul]
  refine (mul_le_mul ?_ ?_ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).trans_eq (one_mul 1)
  · split
    · exact mod_abs hp _
    · simp
  · split
    · exact mod_abs hp _
    · simp

lemma dual_period (u : V) (S T : Finset ℕ) (p : ℕ) :
    periodic p (dual u S T p) := by
  intro v w he
  simp only [dual,fwd,back,he]

lemma period (u : V) (S T : Finset ℕ) : periodic (modulus (S ∪ T)) (packet u S T) :=
  periodic_prod (fun p _ => dual_period u S T p)

lemma packet_mean (u : V) (hs : ∀ p ∈ S ∪ T, Nat.Prime p) :
    mean (modulus (S ∪ T)) (packet u S T) = pairMain u S T :=
  mean_prod (S ∪ T) (dual u S T) hs (fun p _ => dual_period u S T p)

theorem expand_count (w x y z R : ℕ) :
    count w x y z (weight R) (weight R) =
    ↑(∑ S ∈ sets R, ∑ T ∈ sets R, ∑ v ∈ cells w x y z, packet (w,x,y,z) S T v) := by
  have he (v : V) (hv : v ∈ cells w x y z) :
      weight R (value v) * weight R (value (rest w x y z v)) =
      ↑(∑ S ∈ sets R, ∑ T ∈ sets R, packet (w,x,y,z) S T v) := by
    rw [weight_eq,weight_eq,← Complex.ofReal_mul,sum_mul_sum]
    simp_rw [packet_eval _ _ v hv]
  unfold count
  rw [sum_congr rfl he,← Complex.ofReal_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  exact sum_comm

def truncated (u : V) (R : ℕ) :=
  ∑ S ∈ sets R, ∑ T ∈ sets R, pairMain u S T

lemma union_primes {R : ℕ} (hs : S ∈ sets R) (ht : T ∈ sets R) :
    ∀ p ∈ S ∪ T, Nat.Prime p := by
  intro p hp
  exact (mem_union.mp hp).elim (primes_of_set hs p) (primes_of_set ht p)

lemma modulus_le {R : ℕ} (hs : S ∈ sets R) (ht : T ∈ sets R) : modulus (S ∪ T) ≤ R^2 := by
  have hp : 1 ≤ modulus (S ∩ T) :=
    modulus_pos (fun p h => primes_of_set hs p (mem_inter.mp h).1)
  have he : modulus (S ∪ T) * modulus (S ∩ T) = modulus S * modulus T := prod_union_inter
  rw [sq]
  exact (Nat.le_mul_of_pos_right _ hp).trans
    (he.le.trans (Nat.mul_le_mul (mem_filter.mp hs).2 (mem_filter.mp ht).2))

lemma one_error {L : ℝ} {R : ℕ} (hl : 0 ≤ L) (hw : (w:ℝ) ≤ L) (hx : (x:ℝ) ≤ L)
    (hy : (y:ℝ) ≤ L) (hz : (z:ℝ) ≤ L) (hs : S ∈ sets R) (ht : T ∈ sets R) :
    |(∑ v ∈ cells w x y z, packet (w,x,y,z) S T v) -
      ((cells w x y z).card:ℝ) * pairMain (w,x,y,z) S T| ≤ 8*(R:ℝ)^2*L^3 := by
  have hp := union_primes hs ht
  let _ : NeZero (modulus (S ∪ T)) := ⟨(modulus_pos hp).ne'⟩
  have hf (v : V) : |packet (w,x,y,z) S T v| ≤ 1 := by
    rw [packet,Finset.abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun p h => dual_abs _ _ _ _ (hp p h))
  rw [← packet_mean _ hp]
  refine (box_mean hw hx hy hz _ hf (period _ S T)).trans ?_
  have hh : (modulus (S ∪ T):ℝ) ≤ (R:ℝ)^2 := by exact_mod_cast modulus_le hs ht
  gcongr

theorem count_approx {L : ℝ} (hl : 0 ≤ L) (hw : (w:ℝ) ≤ L) (hx : (x:ℝ) ≤ L)
    (hy : (y:ℝ) ≤ L) (hz : (z:ℝ) ≤ L) (R : ℕ) :
    |(count w x y z (weight R) (weight R)).re -
      ((cells w x y z).card:ℝ) * truncated (w,x,y,z) R| ≤ 8*(R:ℝ)^4*L^3 := by
  rw [expand_count,Complex.ofReal_re,truncated]
  simp only [mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _S ∈ sets R, ∑ _T ∈ sets R, 8*(R:ℝ)^2*L^3 := by
      apply sum_le_sum
      intro S hs
      exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun T ht =>
        one_error hl hw hx hy hz hs ht)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      have h : ((sets R).card:ℝ) ≤ R := by exact_mod_cast card_sets R
      refine le_trans (b:= (R:ℝ)*(R*(8*(R:ℝ)^2*L^3))) ?_ (le_of_eq (by ring))
      gcongr

end
end Pos39Factor




namespace Pos39Factor
open Finset Pos15CRT Pos39Block
open Pos15Block (block exp_add rational inverse residual phase0 expand_term residual_term completion Four tensor tensor_sum mass tensor_norm bil bil_expansion)
open Pos39Gauss hiding form
open Pos15Gauss hiding amp amp_bound form four four_eval complete_bound
noncomputable section
variable {p : ℕ} [NeZero p]

def wave (u : V) (i j : ZMod p) :=
  ∑ v : Space p, E (i*form v) * E (j*form (red p u-v))

lemma as_full (u : V) (i j : ZMod p) :
    wave u i j = full u.1 u.2.1 u.2.2.1 u.2.2.2 (0,0,0,0) i j := by
  unfold full four H wave
  rw [tensor_sum]
  apply sum_congr rfl
  intro v _
  simp only [tensor,form,Pos39Gauss.form,red,map4,Prod.fst_sub,Prod.snd_sub,E,
    ← AddChar.map_add_eq_mul]
  congr 1
  ring

lemma wave_bound (hp : p.Prime) (u : V) (i j : ZMod p) (h : i+j ≠ 0) :
    ‖wave u i j‖ ≤ 156*(p:ℝ)^2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [as_full]
  exact full_bound _ _ _ _ _ _ _ (isUnit_iff_ne_zero.mpr h)

lemma wave_triv (u : V) (i j : ZMod p) : ‖wave u i j‖ ≤ (p:ℝ)^4 := by
  refine (norm_sum_le ..).trans ?_
  simp only [norm_mul,unitE,mul_one,sum_const,card_univ,Space,Quad,Fintype.card_prod,
    ZMod.card,nsmul_eq_mul,Nat.cast_mul]
  exact le_of_eq (by ring)

lemma wave_zero (hp : p.Prime) (u : V) (i j : ZMod p) (h : i+j = 0)
    (hj : j ≠ 0) (hd : ¬ p ∣ 2*u.1) : wave u i j = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : (2:ZMod p)*u.1 ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff (2*u.1) p).mp hd
  have hn' := neg_ne_zero.mpr (mul_ne_zero hn hj)
  have he (r : ZMod p) :
      E (1*(0*r^2-2*j*(u.1:ZMod p)*r+j*(u.1:ZMod p)^2)-0*r) =
      E (r*(-(2*(u.1:ZMod p)*j))) * E (j*(u.1:ZMod p)^2) := by
    simp only [E,← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hh : H 1 (u.1:ZMod p) 0 j 0 = 0 := by
    unfold H
    simp_rw [he,← sum_mul,E,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
    simp [hn']
  rw [as_full,full,four,h,hh]
  simp

def nz (p : ℕ) [NeZero p] := (univ : Finset (ZMod p)).erase 0

lemma nz_card (p : ℕ) [NeZero p] : ((nz p).card:ℝ) = p-1 := by
  rw [nz,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,
    Nat.cast_sub (NeZero.pos p),Nat.cast_one]

lemma mod_transform (hp : p.Prime) (r : ZMod p) :
    (modWeight r:ℂ) * ((p:ℂ)-1) = -(∑ i ∈ nz p, E (i*r)) := by
  have h : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  have ht := sum_erase_add _ (fun i : ZMod p => E (i*r)) (mem_univ 0)
  simp only [E,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),ZMod.card,
    zero_mul,AddChar.map_zero_eq_one] at ht
  unfold modWeight nz E
  split
  · next he =>
    rw [ite_eq_left he] at ht
    push_cast
    linear_combination ht
  · next he =>
    rw [ite_eq_right he] at ht
    push_cast
    rw [div_mul_cancel₀ _ h]
    linear_combination ht

end
end Pos39Factor

namespace Pos39Factor
open Finset Pos15CRT
noncomputable section

def A (p : ℕ) := mean p (fwd p)
def B (u : V) (p : ℕ) := mean p (back u p)
def C (u : V) (p : ℕ) := mean p (fun v => fwd p v * back u p v)
def sigma (u : V) (p : ℕ) := 1 + A p + B u p + C u p

variable {p : ℕ}

lemma card_space (p : ℕ) [NeZero p] : ((univ : Finset (Space p)).card:ℝ) = (p:ℝ)^4 := by
  simp only [card_univ,Space,Quad,Fintype.card_prod,ZMod.card,Nat.cast_mul]
  ring

lemma mean_one (p : ℕ) [NeZero p] : mean p (fun _ => 1) = 1 := by
  have h := NeZero.pos p
  rw [mean_formula,sum_const,nsmul_eq_mul,card_space,mul_one,div_self (by positivity)]

lemma sigma_eq (p : ℕ) [NeZero p] (u : V) :
    sigma u p = mean p (fun v => (1+fwd p v)*(1+back u p v)) := by
  unfold sigma A B C
  conv => lhs; rw [← mean_one p]
  simp only [mean_formula,← add_div,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

def balancedParity (u : V) := Even ((u.1:ℤ)+u.2.1+u.2.2.1+u.2.2.2)

lemma exists_good (u : V) (he : balancedParity u) (hp : p.Prime) :
    ∃ v : Space p, form v ≠ 0 ∧ form (red p u-v) ≠ 0 := by
  rcases u with ⟨w,x,y,z⟩
  let c := intForm ((w:ℤ)-1) x y z
  have hc : ¬ Even c := by
    intro h
    have h1 := ZMod.intCast_eq_zero_iff_even.mpr h
    have h2 := ZMod.intCast_eq_zero_iff_even.mpr he
    simp only [c,intForm] at h1
    push_cast at h1 h2
    have hs (t : ZMod 2) : t^2 = t := by revert t; decide
    simp only [hs, show (3 : ZMod 2) = 1 by decide, show (13 : ZMod 2) = 1 by decide, show (39 : ZMod 2) = 1 by decide, one_mul] at h1
    have : (1 : ZMod 2) = 0 := by linear_combination h2 - h1
    exact one_ne_zero this
  by_cases hz : (c : ZMod p) = 0
  · have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
      have eq : p = 2 := le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le
      subst p
      exact hc (ZMod.intCast_eq_zero_iff_even.mp hz)
    by_contra hn
    have H (v : Space p) (hv : form v ≠ 0) : form (red p (w,x,y,z)-v) = 0 := by
      by_contra h
      exact hn ⟨v,hv,h⟩
    by_cases h3 : p = 3
    · subst p
      have hu := H (1,0,1,0) (by unfold form Pos39Gauss.form; decide)
      have hv := H (1,0,-1,0) (by unfold form Pos39Gauss.form; decide)
      have ht : (26 : ZMod 3) ≠ 0 := by decide
      apply ht
      simp only [c,intForm,form,Pos39Gauss.form,red,map4,Prod.fst_sub,Prod.snd_sub] at hu hv hz
      push_cast at hz
      linear_combination hu + hv - 2*hz
    · let _ : Fact p.Prime := ⟨hp⟩
      have ht : (3 : ZMod p) ≠ 0 := by
        intro h
        have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
        exact h3 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd)
      have h4 : (4 : ZMod p) ≠ 0 := by
        rw [show (4 : ZMod p) = 2*2 by norm_num]
        exact mul_ne_zero h2 h2
      have hu := H (1,1,0,0) (by simpa [form,Pos39Gauss.form,show (1:ZMod p)+3=4 by norm_num] using h4)
      have hv := H (1,-1,0,0) (by simpa [form,Pos39Gauss.form,show (1:ZMod p)+3=4 by norm_num] using h4)
      apply mul_ne_zero h2 ht
      simp only [c,intForm,form,Pos39Gauss.form,red,map4,Prod.fst_sub,Prod.snd_sub] at hu hv hz
      push_cast at hz
      linear_combination hu + hv - 2*hz
  · let _ : Fact p.Prime := ⟨hp⟩
    refine ⟨(1,0,0,0),by simp [form,Pos39Gauss.form],?_⟩
    intro h
    apply hz
    simp only [c,intForm,form,Pos39Gauss.form,red,map4,Prod.fst_sub,Prod.snd_sub] at h ⊢
    push_cast
    linear_combination h

lemma sigma_pos (u : V) (he : balancedParity u) (hp : p.Prime) :
    1/(p:ℝ)^4 ≤ sigma u p := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  obtain ⟨v,hv,hv'⟩ := exists_good u he hp
  rw [sigma_eq,mean_formula]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (single_le_sum (f:=fun a : Space p =>
    (1+fwd p (rep p a))*(1+back u p (rep p a))) ?_ (mem_univ v))
  · simp only [fwd,back,red_rep,modWeight,ite_eq_right hv,ite_eq_right hv']
    have ht : 1 ≤ 1+1/((p:ℝ)-1) := by
      have := sub_pos.mpr h
      exact le_add_of_nonneg_right (by positivity)
    exact one_le_mul_of_one_le_of_one_le ht ht
  · intro a _
    apply mul_nonneg
    · linarith [(abs_le.mp (mod_abs hp (form (red p (rep p a))))).1,
        show fwd p (rep p a) = modWeight (form (red p (rep p a))) from rfl]
    · unfold back
      linarith [(abs_le.mp (mod_abs hp (form (red p u - red p (rep p a))))).1]

end
end Pos39Factor


namespace Pos39Factor
open Finset Pos15CRT
open Pos39Gauss hiding form
open Pos15Gauss hiding amp amp_bound form four four_eval complete_bound
noncomputable section

variable {p : ℕ} [NeZero p]

lemma one_bound (hp : p.Prime) (f : V → ℝ) (g : ZMod p → ℂ)
    (he : (mean p f:ℂ) * p^4 * ((p:ℂ)-1) = -(∑ i ∈ nz p, g i))
    (hb : ∀ i : ZMod p, i ≠ 0 → ‖g i‖ ≤ 156*(p:ℝ)^2) :
    |mean p f| ≤ 156/(p:ℝ)^2 := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hh := sub_pos.mpr h
  have hn := congrArg Norm.norm he
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    show (p:ℂ)-1 = ↑((p:ℝ)-1) by simp,Complex.norm_real,Real.norm_of_nonneg hh.le,norm_neg] at hn
  have ht := hn.le.trans ((norm_sum_le ..).trans (sum_le_sum (s:=nz p)
    fun i hi => hb i (mem_erase.mp hi).1))
  rw [sum_const,nsmul_eq_mul,nz_card] at ht
  apply le_of_mul_le_mul_right _ (show 0 < (p:ℝ)^4*((p:ℝ)-1) by positivity)
  rw [← mul_assoc]
  exact ht.trans_eq (by field_simp)

theorem a_bound (hp : p.Prime) : |A p| ≤ 156/(p:ℝ)^2 := by
  refine one_bound hp (fwd p) (fun i => wave (0,0,0,0) i 0) ?_
    (fun i hi => wave_bound hp _ _ _ (by simpa using hi))
  rw [mean_formula,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
    div_mul_cancel₀ _ (pow_ne_zero 4 (Nat.cast_ne_zero.mpr hp.ne_zero : (p:ℂ) ≠ 0)),Complex.ofReal_sum,sum_mul]
  simp only [fwd,red_rep,mod_transform hp,wave,zero_mul,E,AddChar.map_zero_eq_one,mul_one,
    sum_neg_distrib]
  rw [sum_comm]

theorem b_bound (hp : p.Prime) (u : V) : |B u p| ≤ 156/(p:ℝ)^2 := by
  refine one_bound hp (back u p) (fun j => wave u 0 j) ?_
    (fun j hj => wave_bound hp _ _ _ (by simpa using hj))
  rw [mean_formula,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
    div_mul_cancel₀ _ (pow_ne_zero 4 (Nat.cast_ne_zero.mpr hp.ne_zero : (p:ℂ) ≠ 0)),Complex.ofReal_sum,sum_mul]
  simp only [back,red_rep,mod_transform hp,wave,zero_mul,E,AddChar.map_zero_eq_one,one_mul,
    sum_neg_distrib]
  rw [sum_comm]

lemma c_transform (hp : p.Prime) (u : V) :
    (C u p:ℂ) * p^4 * ((p:ℂ)-1)^2 =
      ∑ i ∈ nz p, ∑ j ∈ nz p, wave u i j := by
  rw [C,mean_formula,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
    div_mul_cancel₀ _ (pow_ne_zero 4 (Nat.cast_ne_zero.mpr hp.ne_zero : (p:ℂ) ≠ 0)),Complex.ofReal_sum,sum_mul]
  have he (a b c : ℂ) : a*b*c^2 = a*c*(b*c) := by ring
  simp only [Complex.ofReal_mul,fwd,back,red_rep,he,mod_transform hp,neg_mul_neg,sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

def exceptional (u : V) (p : ℕ) : ℝ := if p ∣ 2*u.1 then 1 else 0

lemma row_bound (hp : p.Prime) (u : V) (i : ZMod p) :
    (∑ j ∈ nz p, ‖wave u i j‖) ≤
      (p-1:ℝ)*(156*(p:ℝ)^2) + exceptional u p * (p:ℝ)^4 := by
  have he : 0 ≤ exceptional u p := by unfold exceptional; split <;> norm_num
  calc
    _ ≤ ∑ j ∈ nz p, (156*(p:ℝ)^2 +
        if -i = j then exceptional u p * (p:ℝ)^4 else 0) := by
      apply sum_le_sum
      intro j hj
      split
      · next h =>
        by_cases hd : p ∣ 2*u.1
        · rw [exceptional,ite_eq_left hd,one_mul]
          exact (wave_triv _ _ _).trans (le_add_of_nonneg_left (by positivity))
        · rw [wave_zero hp _ _ _ (by rw [← h,add_neg_cancel]) (mem_erase.mp hj).1 hd,norm_zero]
          positivity
      · next h =>
        rw [add_zero]
        exact wave_bound hp _ _ _ (fun eq => h (neg_eq_of_add_eq_zero_right eq))
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,nz_card,sum_ite_eq]
      split
      · exact le_rfl
      · rw [add_zero]
        apply le_add_of_nonneg_right
        exact mul_nonneg he (by positivity)

theorem c_bound (hp : p.Prime) (u : V) :
    |C u p| ≤ 156/(p:ℝ)^2 + exceptional u p / ((p:ℝ)-1) := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hh := sub_pos.mpr h
  have hn := congrArg Norm.norm (c_transform hp u)
  rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    show (p:ℂ)-1 = ↑((p:ℝ)-1) by simp,Complex.norm_real,Real.norm_of_nonneg hh.le] at hn
  have ht := hn.le.trans ((norm_sum_le ..).trans (sum_le_sum (s:=nz p)
    fun i _ => (norm_sum_le ..).trans (row_bound hp u i)))
  rw [sum_const,nsmul_eq_mul,nz_card] at ht
  apply le_of_mul_le_mul_right _ (show 0 < (p:ℝ)^4*((p:ℝ)-1)^2 by positivity)
  rw [← mul_assoc]
  exact ht.trans_eq (by field_simp)

end
end Pos39Factor

namespace Pos39Factor
open Finset Pos15CRT Pos39Ram
noncomputable section

def pick (S T : Finset ℕ) (a b c : ℕ → ℝ) (p : ℕ) :=
  if p ∈ S then (if p ∈ T then c p else a p) else (if p ∈ T then b p else 1)

lemma choose_factor (P : Finset ℕ) (f g : ℕ → ℝ) :
    (∏ p ∈ P, (f p + g p)) =
      ∑ S ∈ P.powerset, ∏ p ∈ P, if p ∈ S then f p else g p := by
  rw [prod_add]
  apply sum_congr rfl
  intro S hs
  rw [← prod_sdiff (mem_powerset.mp hs),mul_comm]
  congr 1
  · exact prod_congr rfl fun i hi => (ite_eq_right (mem_sdiff.mp hi).2).symm
  · exact prod_congr rfl fun i hi => (ite_eq_left hi).symm

lemma expand_products (P : Finset ℕ) (a b c : ℕ → ℝ) :
    (∏ p ∈ P, (1+a p+b p+c p)) =
    ∑ S ∈ P.powerset, ∑ T ∈ P.powerset, ∏ p ∈ P, pick S T a b c p := by
  have he (p : ℕ) : 1+a p+b p+c p = (c p + a p)+(b p + 1) := by ring
  simp_rw [he]
  rw [choose_factor P (fun p => c p+a p) (fun p => b p+1)]
  apply sum_congr rfl
  intro S _
  let f := fun p => if p ∈ S then c p else b p
  let g := fun p => if p ∈ S then a p else 1
  refine Eq.trans (b:=∏ p ∈ P, (f p+g p)) ?_ ?_
  · exact prod_congr rfl fun p _ => by by_cases h : p ∈ S <;> simp [h,f,g]
  rw [choose_factor]
  apply sum_congr rfl
  intro T _
  exact prod_congr rfl fun p _ => by by_cases h : p ∈ S <;> simp [h,f,g,pick]

lemma pair_prod (u : V) {P S T : Finset ℕ} (h : ∀ p ∈ P, Nat.Prime p)
    (hs : S ∈ P.powerset) (ht : T ∈ P.powerset) :
    pairMain u S T = ∏ p ∈ P, pick S T A (B u) (C u) p := by
  unfold pairMain
  have he : S ∪ T ⊆ P := union_subset (mem_powerset.mp hs) (mem_powerset.mp ht)
  rw [prod_subset he]
  · apply prod_congr rfl
    intro p hp
    let _ : NeZero p := ⟨(h p hp).ne_zero⟩
    unfold dual
    by_cases s : p ∈ S <;> by_cases t : p ∈ T <;>
      simp [pick,s,t,A,B,C,mean_one]
  · intro p hp hn
    let _ : NeZero p := ⟨(h p hp).ne_zero⟩
    simp only [mem_union,not_or] at hn
    unfold dual
    simp [hn.1,hn.2,mean_one]

theorem euler (u : V) {P : Finset ℕ} (h : ∀ p ∈ P, Nat.Prime p) :
    (∏ p ∈ P, sigma u p) =
    ∑ S ∈ P.powerset, ∑ T ∈ P.powerset, pairMain u S T := by
  rw [show (∏ p ∈ P, sigma u p) = _ from expand_products P A (B u) (C u)]
  exact sum_congr rfl fun S hs => sum_congr rfl fun T ht => (pair_prod u h hs ht).symm

end
end Pos39Factor

namespace Pos39Factor
open Finset Pos15CRT
noncomputable section

variable {p : ℕ}

lemma c_lower (u : V) (hp : p.Prime) (t : ℝ) (h : 1/((p:ℝ)-1) = t) :
    t*(A p+B u p)-t^2 ≤ C u p := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have h1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have ht (a : ZMod p) : 0 ≤ t - modWeight a := by
    have := sub_pos.mpr h1
    rw [← h,modWeight]
    split
    · exact sub_nonneg.mpr (le_trans (by norm_num : (-1:ℝ) ≤ 0) (by positivity))
    · simp
  rw [show t^2 = t^2 * mean p (fun _ => 1) by rw [mean_one,mul_one]]
  unfold A B C
  simp only [mean_formula,← add_div,← mul_div_assoc,← sub_div,mul_sum,← sum_add_distrib,
    ← sum_sub_distrib,mul_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro v _
  unfold fwd back
  linarith only [mul_nonneg (ht (form (red p (rep p v)))) (ht (form (red p u-red p (rep p v))))]

theorem sigma_lower (u : V) (hp : p.Prime) : 1-628/(p:ℝ)^2 ≤ sigma u p := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have h : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hp' : 0 < (p:ℝ) := by linarith
  have hh : 0 < (p:ℝ)-1 := by linarith
  let t := 1/((p:ℝ)-1)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := by unfold t; rw [div_le_iff₀ hh]; linarith
  have h2 : t ≤ 2/(p:ℝ) := by unfold t; rw [div_le_div_iff₀ hh hp']; linarith
  have h3 : t^2 ≤ 4/(p:ℝ)^2 :=
    (pow_le_pow_left₀ ht h2 2).trans_eq (by rw [div_pow]; norm_num)
  have ha := (abs_le.mp (a_bound hp)).1
  have hb := (abs_le.mp (b_bound hp u)).1
  have hl : -(312/(p:ℝ)^2) ≤ A p+B u p := by
    simp only [div_eq_mul_inv] at ha hb ⊢
    linarith
  have hl' : -(312/(p:ℝ)^2) ≤ t*(A p+B u p) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hl ht)
    have ht0 : 0 ≤ 312/(p:ℝ)^2 := by positivity
    nlinarith
  unfold sigma
  simp only [div_eq_mul_inv] at hl hl' h3 ⊢
  linarith only [c_lower u hp t rfl,hl,hl',h3]

def penalty (p : ℕ) := 10000000000 * (1 / (p:ℝ)^2)

lemma local_floor (u : V) (he : balancedParity u) (hp : p.Prime) :
    Real.exp (-(penalty p)) ≤ sigma u p := by
  have ht : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hpos := (show 0 < 1/(p:ℝ)^4 by positivity).trans_le (sigma_pos u he hp)
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _),mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hpos.le)
  unfold penalty
  by_cases h : (p:ℝ) < 36
  · have h6 : (p:ℝ)^6 ≤ 10000000000 :=
      (pow_le_pow_left₀ ht.le h.le 6).trans (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sigma_pos u he hp) (by positivity))
    field_simp
    nlinarith [sq_nonneg (p:ℝ)]
  · have h2 : 1256 ≤ (p:ℝ)^2 := by nlinarith [le_of_not_gt h]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sigma_lower u hp) (by positivity))
    field_simp
    linarith

def densityFloor := Real.exp (-(∑' p : ℕ, penalty p))

theorem prod_floor (u : V) (he : balancedParity u) {P : Finset ℕ}
    (h : ∀ p ∈ P, Nat.Prime p) :
    densityFloor ≤ ∏ p ∈ P, sigma u p := by
  have hs : Summable penalty :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 10000000000
  refine le_trans ?_ (prod_le_prod₀ (fun p _ => (Real.exp_pos (-penalty p)).le)
    (fun p hp => local_floor u he (h p hp)))
  rw [← Real.exp_sum,sum_neg_distrib,densityFloor,Real.exp_le_exp,neg_le_neg_iff]
  exact hs.sum_le_tsum P fun p _ => by unfold penalty; positivity

end
end Pos39Factor


namespace Pos39Factor
open Finset Pos15CRT Pos39Ram
noncomputable section

def rt (n : ℕ) := (n:ℝ) ^ (1/4:ℝ)
def absLocal (u : V) (p : ℕ) :=
  1+rt p*|A p|+rt p*|B u p|+(rt p)^2*|C u p|
def weighted (u : V) (S T : Finset ℕ) := rt (modulus S)*rt (modulus T)*|pairMain u S T|

lemma rt_prod {P S : Finset ℕ} (hs : S ∈ P.powerset) :
    rt (modulus S) = ∏ p ∈ P, if p ∈ S then rt p else 1 := by
  rw [prod_ite_mem,inter_eq_right.mpr (mem_powerset.mp hs),rt,modulus,Nat.cast_prod,
    ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
  rfl

theorem weighted_euler (u : V) {P : Finset ℕ} (h : ∀ p ∈ P, Nat.Prime p) :
    (∏ p ∈ P, absLocal u p) =
    ∑ S ∈ P.powerset, ∑ T ∈ P.powerset, weighted u S T := by
  unfold absLocal
  rw [expand_products P (fun p => rt p*|A p|) (fun p => rt p*|B u p|)
    (fun p => (rt p)^2*|C u p|)]
  apply sum_congr rfl
  intro S hs
  apply sum_congr rfl
  intro T ht
  rw [weighted,rt_prod hs,rt_prod ht,pair_prod u h hs ht,Finset.abs_prod,
    ← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  by_cases s : p ∈ S <;> by_cases t : p ∈ T <;> simp [pick,s,t,sq]

lemma rt_mono {m n : ℕ} (h : m ≤ n) : rt m ≤ rt n :=
  Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)

lemma rankin (u : V) {R : ℕ} {S T : Finset ℕ}
    (hs : S ∈ (primes R).powerset) (ht : T ∈ (primes R).powerset) :
    rt R * |pairMain u S T -
      (if modulus S ≤ R then (if modulus T ≤ R then pairMain u S T else 0) else 0)| ≤
    weighted u S T := by
  have h1 (U : Finset ℕ) (hu : U ∈ (primes R).powerset) : 1 ≤ rt (modulus U) := by
    have h : 1 ≤ modulus U :=
      modulus_pos (fun _ hp => (mem_filter.mp (mem_powerset.mp hu hp)).2)
    simpa [rt] using rt_mono h
  have h2 := h1 S hs
  have h3 := h1 T ht
  unfold weighted
  split
  · split
    · simp only [sub_self,abs_zero,mul_zero]
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (abs_nonneg _)
    · next hh =>
      rw [sub_zero]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact (rt_mono (le_of_not_ge hh)).trans (le_mul_of_one_le_left (by linarith) h2)
  · next hh =>
    rw [sub_zero]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (rt_mono (le_of_not_ge hh)).trans (le_mul_of_one_le_right (by linarith) h3)

theorem truncation (u : V) (R : ℕ) :
    rt R * |(∏ p ∈ primes R, sigma u p)-truncated u R| ≤ ∏ p ∈ primes R, absLocal u p := by
  have h : ∀ p ∈ primes R, Nat.Prime p := fun p hp => (mem_filter.mp hp).2
  rw [euler u h,weighted_euler u h,truncated,sets]
  simp only [sum_filter,ite_sum_zero,← sum_sub_distrib]
  have ht : 0 ≤ rt R := by unfold rt; positivity
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) ht) ?_
  rw [mul_sum]
  apply sum_le_sum
  intro S hs
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) ht) ?_
  rw [mul_sum]
  exact sum_le_sum fun T hT => rankin u hs hT

end
end Pos39Factor


namespace Pos39Factor
open Finset Pos15CRT Pos39Ram
noncomputable section

def cost (p : ℕ) := 468 * (1/(p:ℝ)^(3/2:ℝ))
def charge (u : V) (p : ℕ) : ℝ := if p ∣ 2*u.1 then 4 else 1

lemma local_charge (u : V) {p : ℕ} (hp : p.Prime) :
    absLocal u p ≤ Real.exp (cost p) * charge u p := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have h : 1 ≤ (p:ℝ) := by linarith
  have h0 : 0 < (p:ℝ) := by linarith
  have h1 : 1 ≤ rt p := Real.one_le_rpow h (by norm_num)
  have h4 : rt p ^ 2 = (p:ℝ)^(1/2:ℝ) := by
    unfold rt
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have h5 : rt p ^ 2 ≤ (p:ℝ) := by
    rw [h4]
    exact Real.rpow_le_self_of_one_le h (by norm_num)
  have h6 : rt p ^ 2 * (156/(p:ℝ)^2) = 156 / (p:ℝ)^(3/2:ℝ) := by
    have h7 : (p:ℝ)^(1/2:ℝ) * (p:ℝ)^(3/2:ℝ) = (p:ℝ)^2 := by
      rw [← Real.rpow_add h0]
      norm_num
    rw [h4,← h7]
    field_simp
  have h8 : rt p * (156/(p:ℝ)^2) ≤ 156 / (p:ℝ)^(3/2:ℝ) := by
    rw [← h6]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have ha := (mul_le_mul_of_nonneg_left (a_bound hp) (show 0 ≤ rt p by linarith)).trans h8
  have hb := (mul_le_mul_of_nonneg_left (b_bound hp u) (show 0 ≤ rt p by linarith)).trans h8
  have hc := mul_le_mul_of_nonneg_left (c_bound hp u) (sq_nonneg (rt p))
  rw [mul_add,h6] at hc
  have hexp := Real.add_one_le_exp (cost p)
  have hsum : 3*(156/(p:ℝ)^(3/2:ℝ)) = cost p := by unfold cost; ring
  unfold absLocal charge
  by_cases hd : p ∣ 2*u.1
  · rw [ite_eq_left hd]
    rw [exceptional,ite_eq_left hd] at hc
    have h9 : rt p ^ 2 * (1/((p:ℝ)-1)) ≤ 2 := by
      rw [← mul_div_assoc,mul_one,div_le_iff₀ (by linarith : 0 < (p:ℝ)-1)]
      linarith
    have hc0 : 0 ≤ cost p := by unfold cost; positivity
    linarith only [ha,hb,hc,h9,hexp,hsum,hc0]
  · rw [ite_eq_right hd,mul_one]
    rw [exceptional,ite_eq_right hd,zero_div,mul_zero,add_zero] at hc
    linarith only [ha,hb,hc,hexp,hsum]

lemma charge_bound (u : V) (hw : 0 < u.1) {P : Finset ℕ}
    (h : ∀ p ∈ P, Nat.Prime p) :
    (∏ p ∈ P, charge u p) ≤ ((2*u.1).divisors.card:ℝ)^2 := by
  have hn : 2*u.1 ≠ 0 := by positivity
  have hs : P.filter (fun p => p ∣ 2*u.1) ⊆ (2*u.1).primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨h p (mem_filter.mp hp).1,(mem_filter.mp hp).2,hn⟩
  unfold charge
  rw [← prod_filter,prod_const]
  have hd : (2:ℝ)^(2*u.1).primeFactors.card ≤ (2*u.1).divisors.card := by
    exact_mod_cast Pos15Div.pow_card_primeFactors_le_card_divisors hn
  refine le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (card_le_card hs)) ?_
  rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by positivity) hd _

def costLimit := Real.exp (∑' p : ℕ, cost p)

theorem weighted_bound (u : V) (hw : 0 < u.1) {P : Finset ℕ}
    (h : ∀ p ∈ P, Nat.Prime p) :
    (∏ p ∈ P, absLocal u p) ≤ costLimit * ((2*u.1).divisors.card:ℝ)^2 := by
  have hs : Summable cost :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)).mul_left 468
  refine le_trans (prod_le_prod₀ (fun p _ => by unfold absLocal rt; positivity)
    (fun p hp => local_charge u (h p hp))) ?_
  rw [prod_mul_distrib,← Real.exp_sum]
  apply mul_le_mul _ (charge_bound u hw h) (prod_nonneg fun p _ => ?_) (Real.exp_pos _).le
  · exact Real.exp_le_exp.mpr (hs.sum_le_tsum P fun p _ => by unfold cost; positivity)
  · unfold charge
    split <;> norm_num

theorem main_lower (u : V) (he : balancedParity u) (hw : 0 < u.1) {R : ℕ}
    (hr : 0 < R) :
    densityFloor - costLimit * ((2*u.1).divisors.card:ℝ)^2 / rt R ≤ truncated u R := by
  have h : ∀ p ∈ primes R, Nat.Prime p := fun _ hp => (mem_filter.mp hp).2
  have hm := (truncation u R).trans (weighted_bound u hw h)
  rw [mul_comm,← le_div_iff₀ (show 0 < rt R by unfold rt; positivity)] at hm
  linarith only [(abs_le.mp hm).2,prod_floor u he h]

end
end Pos39Factor
