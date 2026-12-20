import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib

/- The small local choices and CRT argument adapt the method in Q111Lift
   by the Goldbach community, Apache-2.0, with a positive representative
   in each coordinate and a uniform box bound. See sources.md. -/

namespace Pos15

def Q (a b c d : ℤ) : ℤ := a^2+b^2+15*c^2+15*d^2

lemma local_pair (C x : ℤ) (hC : ¬ Even C) (p : ℕ) (hp : p.Prime) :
    ∃ t : ZMod p, 1+t^2 ≠ 0 ∧ (C : ZMod p)+t^2-2*x*t ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hz : (C : ZMod p) = 0
  · have h2 : (2 : ZMod p) ≠ 0 := by
      intro e
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using e)
      have he : p = 2 := le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le
      subst p
      exact hC (ZMod.intCast_eq_zero_iff_even.mp hz)
    by_cases hv : (1 : ZMod p) - 2 * x = 0
    · refine ⟨-1, by simpa [one_add_one_eq_two] using h2, ?_⟩
      intro h
      apply h2
      linear_combination hv + h - hz
    · exact ⟨1, by simpa [one_add_one_eq_two] using h2, by simpa [hz] using hv⟩
  · exact ⟨0, by simp, by simpa using hz⟩

theorem positive_crt (M : ℕ) (hM : 0 < M) (w x y z : ℤ)
    (hw : M < w) (hx : M < x) (hy : M < y) (hz : M < z)
    (he : Even (w+x+y+z)) :
    ∃ a b c d : ℤ, 0 < a ∧ a < w ∧ 0 < b ∧ b < x ∧
      0 < c ∧ c < y ∧ 0 < d ∧ d < z ∧
      M.Coprime ((Q a b c d).natAbs * (Q (w-a) (x-b) (y-c) (z-d)).natAbs) := by
  classical
  let C := Q (w-1) x y z
  have hC : ¬ Even C := by
    intro hc
    have h := ZMod.intCast_eq_zero_iff_even.mpr hc
    have h' := ZMod.intCast_eq_zero_iff_even.mpr he
    simp only [C, Q] at h
    push_cast at h h'
    have hs (t : ZMod 2) : t^2 = t := by revert t; decide
    simp only [hs, show (15 : ZMod 2) = 1 by decide, one_mul] at h
    have : (1 : ZMod 2) = 0 := by linear_combination h' - h
    exact one_ne_zero this
  have hl (p : ℕ) : ∃ t : ZMod p, p.Prime →
      1+t^2 ≠ 0 ∧ (C : ZMod p)+t^2-2*x*t ≠ 0 := by
    by_cases hp : p.Prime
    · obtain ⟨t, ht⟩ := local_pair C x hC p hp
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose t ht using hl
  let res : {k // ∀ i ∈ M.primeFactors, k ≡ (t i).val [MOD i]} := Nat.chineseRemainderOfFinset (fun p => (t p).val) id M.primeFactors
    (fun _ h => (Nat.prime_of_mem_primeFactors h).ne_zero)
    (fun _ ha _ hb h => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
      (Nat.prime_of_mem_primeFactors hb)).mpr h)
  let r := res.val
  have hr := res.property
  let b := if r = 0 then M else r
  have hrlt : r < M := by
    have hprod := Nat.prod_primeFactors_dvd M
    apply lt_of_lt_of_le _ (Nat.le_of_dvd hM hprod)
    exact Nat.chineseRemainderOfFinset_lt_prod (fun p => (t p).val) id _ _
  have hb : 0 < b ∧ b ≤ M := by unfold b; split <;> omega
  refine ⟨1,b,M,M,by omega,by omega,by omega,by omega,by omega,hy,by omega,hz,?_⟩
  apply Nat.coprime_of_dvd
  intro p hp hd
  have : Fact p.Prime := ⟨hp⟩
  have hm : (M : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M p).mpr hd
  have hrp : (r : ZMod p) = t p :=
    ((ZMod.natCast_eq_natCast_iff _ _ p).mpr
      (hr p (Nat.mem_primeFactors.mpr ⟨hp,hd,hM.ne'⟩))).trans (ZMod.natCast_zmod_val _)
  have hbp : (b : ZMod p) = t p := by
    unfold b
    split
    · next h => rw [hm, ← hrp, h, Nat.cast_zero]
    · exact hrp
  intro hdiv
  rcases hp.dvd_mul.mp hdiv with h | h
  · apply (ht p hp).1
    have H := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))
    simpa [Q, hm, hbp] using H
  · apply (ht p hp).2
    have H := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))
    simp only [C,Q] at H ⊢
    push_cast at H ⊢
    rw [hm,hbp] at H
    linear_combination H

end Pos15


namespace Pos15CRT
open Finset
noncomputable section

abbrev Quad (α : Type) := α × α × α × α
abbrev V := Quad ℕ
abbrev Space (m : ℕ) := Quad (ZMod m)
def map4 {α β : Type} (f : α → β) (x : Quad α) : Quad β :=
  (f x.1,f x.2.1,f x.2.2.1,f x.2.2.2)
def red (m : ℕ) := map4 (fun n : ℕ => (n:ZMod m))
def rep (m : ℕ) := map4 (ZMod.val (n:=m))
def periodic (m : ℕ) (F : V → ℝ) : Prop :=
  ∀ v w, red m v = red m w → F v = F w

def mean (m : ℕ) (F : V → ℝ) : ℝ :=
  if h : 0 < m then
    let _ : NeZero m := ⟨h.ne'⟩
    (∑ v : Space m, F (rep m v)) / (m:ℝ)^4
  else 0

variable {m n : ℕ}

lemma mean_formula [NeZero m] (F : V → ℝ) :
    mean m F = (∑ v : Space m, F (rep m v)) / (m:ℝ)^4 := by
  rw [mean,dite_eq_left (NeZero.pos m)]

lemma red_rep [NeZero m] (v : Space m) : red m (rep m v) = v := by
  simp [red,rep,map4]

lemma periodic_up {F : V → ℝ} (hd : m ∣ n) (hf : periodic m F) :
    periodic n F := by
  intro v w h
  have he (v : V) : map4 (ZMod.castHom hd (ZMod m)) (red n v) = red m v := by
    simp [red,map4]
  apply hf
  rw [← he,← he w,h]

def split4 (h : m.Coprime n) : Space (m*n) ≃ Space m × Space n :=
  let e := (ZMod.chineseRemainder h).toEquiv
  { toFun := fun v =>
      (map4 (fun a => (e a).1) v,map4 (fun a => (e a).2) v)
    invFun := fun p =>
      (e.symm (p.1.1,p.2.1), e.symm (p.1.2.1,p.2.2.1),
       e.symm (p.1.2.2.1,p.2.2.2.1), e.symm (p.1.2.2.2,p.2.2.2.2))
    left_inv := by intro v; simp [map4]
    right_inv := by intro v; simp [map4] }

lemma split_red (h : m.Coprime n) (v : V) :
    split4 h (red (m*n) v) = (red m v,red n v) := by
  simp [split4,red,map4]

theorem mean_mul (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n)
    {F G : V → ℝ} (hf : periodic m F) (hg : periodic n G) :
    mean (m*n) (fun v => F v*G v) = mean m F * mean n G := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero (m*n) := ⟨by positivity⟩
  rw [mean_formula,mean_formula,mean_formula,← mul_div_mul_comm,Nat.cast_mul,mul_pow]
  congr 1
  let L := fun p : Space m × Space n => F (rep m p.1) * G (rep n p.2)
  have hl (v : Space (m*n)) :
      F (rep (m*n) v)*G (rep (m*n) v) = L (split4 h v) := by
    have he := split_red h (rep (m*n) v)
    rw [red_rep] at he
    unfold L
    rw [he]
    exact congrArg₂ (· * ·) (hf _ _ (red_rep _).symm) (hg _ _ (red_rep _).symm)
  simp_rw [hl]
  rw [Equiv.sum_comp (split4 h) L,Fintype.sum_prod_type]
  simp only [L,← mul_sum,← sum_mul]

lemma periodic_prod {S : Finset ℕ} {f : ℕ → V → ℝ}
    (hp : ∀ p ∈ S, periodic p (f p)) :
    periodic (∏ p ∈ S, p) (fun v => ∏ p ∈ S, f p v) := by
  intro v w hv
  exact prod_congr rfl fun p h =>
    periodic_up (dvd_prod_of_mem (fun i => i) h) (hp p h) v w hv

theorem mean_prod (S : Finset ℕ) (f : ℕ → V → ℝ)
    (hs : ∀ p ∈ S, Nat.Prime p) (hp : ∀ p ∈ S, periodic p (f p)) :
    mean (∏ p ∈ S, p) (fun v => ∏ p ∈ S, f p v) =
      ∏ p ∈ S, mean p (f p) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty,mean_formula]
    simp [Space,Quad,Fintype.card_prod]
  | @insert p S h ih =>
    have hsp := hs p (mem_insert_self ..)
    have hs' (r : ℕ) (hr : r ∈ S) := hs r (mem_insert_of_mem hr)
    have hp' (r : ℕ) (hr : r ∈ S) := hp r (mem_insert_of_mem hr)
    have hc : p.Coprime (∏ r ∈ S, r) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      exact (Nat.coprime_primes hsp (hs' r hr)).mpr (fun e => h (e ▸ hr))
    simp only [prod_insert h]
    rw [mean_mul hsp.pos (prod_pos (fun r hr => (hs' r hr).pos)) hc
      (hp p (mem_insert_self ..)) (periodic_prod hp'), ih hs' hp']

end
end Pos15CRT


namespace Pos15Boundary
open Finset
noncomputable section

def row (n : ℕ) (f : ℕ → ℝ) := ∑ i ∈ Icc 1 (n-1), f i

lemma row_range (n : ℕ) (f : ℕ → ℝ) :
    row n f = ∑ i ∈ range (n-1), f (i+1) := by
  refine sum_bij' (fun i _ => i-1) (fun i _ => i+1) ?_ ?_ ?_ ?_ ?_
  all_goals intro i hi; simp only [mem_Icc,mem_range] at *; first | omega | congr 1; omega

lemma row_one (n : ℕ) (f : ℕ → ℝ) {B : ℝ} (h : ∀ i, |f i| ≤ B) :
    |row n (fun i => f (i+1)) - row n f| ≤ 2*B := by
  have he := (sum_range_succ' (fun i => f (i+1)) (n-1)).symm.trans
    (sum_range_succ (fun i => f (i+1)) (n-1))
  rw [row_range,row_range,show (∑ i ∈ range (n-1), f (i+1+1)) -
    (∑ i ∈ range (n-1), f (i+1)) = f (n-1+1)-f 1 by simp only [Nat.zero_add] at he; linarith]
  exact (abs_sub _ _).trans ((add_le_add (h _) (h _)).trans_eq (two_mul _).symm)

lemma translate (n s : ℕ) (f : ℕ → ℝ) {B : ℝ} (h : ∀ i, |f i| ≤ B) :
    |row n (fun i => f (i+s)) - row n f| ≤ 2*s*B := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hh := row_one n (fun i => f (i+s)) (fun i => h _)
    simp only [show ∀ i : ℕ, i+1+s = i+(s+1) by intro i; omega] at hh
    refine (abs_sub_le _ (row n (fun i => f (i+s))) _).trans ?_
    push_cast
    linarith

lemma row_abs {B L : ℝ} {n : ℕ} (hn : (n:ℝ) ≤ L) (f : ℕ → ℝ) (h : ∀ i, |f i| ≤ B) :
    |row n f| ≤ L*B := by
  rw [row_range]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => h (i+1)).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.sub_le n 1)).trans hn)
    ((abs_nonneg _).trans (h 0))

lemma transfer {B D L m : ℝ} {n s : ℕ} (hn : (n:ℝ) ≤ L) (hs : (s:ℝ) ≤ m)
    (f g : ℕ → ℝ) (hf : ∀ i, |f i| ≤ B) (hg : ∀ i, |g i - f i| ≤ D) :
    |row n (fun i => g (i+s)) - row n f| ≤ L*D + 2*m*B := by
  refine (abs_sub_le _ (row n (fun i => f (i+s))) _).trans (add_le_add ?_ ?_)
  · unfold row
    rw [← sum_sub_distrib]
    exact row_abs hn (fun i => g (i+s)-f (i+s)) (fun i => hg _)
  · refine (translate n s f hf).trans ?_
    have hb := (abs_nonneg _).trans (hf 0)
    gcongr

abbrev V := ℕ × ℕ × ℕ × ℕ

def cells (w x y z : ℕ) : Finset V :=
  Icc 1 (w-1) ×ˢ Icc 1 (x-1) ×ˢ Icc 1 (y-1) ×ˢ Icc 1 (z-1)

def shifted (F : V → ℝ) (s v : V) := F (v.1+s.1,v.2.1+s.2.1,v.2.2.1+s.2.2.1,v.2.2.2+s.2.2.2)

theorem boundary {L m : ℝ} {w x y z : ℕ} (hw : (w:ℝ) ≤ L) (hx : (x:ℝ) ≤ L)
    (hy : (y:ℝ) ≤ L) (hz : (z:ℝ) ≤ L)
    (F : V → ℝ) (hf : ∀ v, |F v| ≤ 1) (s : V) (h1 : (s.1:ℝ) ≤ m)
    (h2 : (s.2.1:ℝ) ≤ m) (h3 : (s.2.2.1:ℝ) ≤ m) (h4 : (s.2.2.2:ℝ) ≤ m) :
    |(∑ v ∈ cells w x y z, shifted F s v) - ∑ v ∈ cells w x y z, F v| ≤ 8*m*L^3 := by
  let f := fun a b c d : ℕ => F (a,b,c,d)
  let f1 := fun a b c => row z (f a b c)
  let g1 := fun a b c => row z (fun d => f a b c (d+s.2.2.2))
  let f2 := fun a b => row y (f1 a b)
  let g2 := fun a b => row y (fun c => g1 a b (c+s.2.2.1))
  let f3 := fun a => row x (f2 a)
  let g3 := fun a => row x (fun b => g2 a (b+s.2.1))
  have a1 (a b c : ℕ) : |f1 a b c| ≤ L*1 := row_abs hz _ (fun _ => hf _)
  have a2 (a b : ℕ) : |f2 a b| ≤ L*(L*1) := row_abs hy _ (a1 a b)
  have a3 (a : ℕ) : |f3 a| ≤ L*(L*(L*1)) := row_abs hx _ (a2 a)
  have e1 (a b c : ℕ) : |g1 a b c - f1 a b c| ≤ 2*m*1 := by
    refine (translate z s.2.2.2 (f a b c) (fun _ => hf _)).trans ?_
    gcongr
  have e2 (a b : ℕ) := transfer hy h3 (f1 a b) (g1 a b) (a1 a b) (e1 a b)
  have e3 (a : ℕ) := transfer hx h2 (f2 a) (g2 a) (a2 a) (e2 a)
  have e4 := transfer hw h1 f3 g3 a3 e3
  simp only [cells,sum_product,shifted]
  exact e4.trans_eq (by ring)

end
end Pos15Boundary


namespace Pos15CRT
open Finset Pos15Boundary
noncomputable section
variable {m : ℕ} [NeZero m]

lemma shift_mean (F : Pos15CRT.V → ℝ) (hf : periodic m F) (v : Pos15CRT.V) :
    ∑ r : Space m, shifted F (rep m r) v = (m:ℝ)^4 * mean m F := by
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [mean_formula,mul_div_cancel₀ _ (pow_ne_zero _ hm)]
  let g := fun r : Space m => F (rep m r)
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft (red m v)) g)
  apply sum_congr rfl
  intro r _
  unfold shifted g
  apply hf
  rw [red_rep]
  simp [red,map4,rep]
  rfl

lemma card_space (m : ℕ) [NeZero m] : (Fintype.card (Space m):ℝ) = (m:ℝ)^4 := by
  simp only [Space,Quad,Fintype.card_prod,ZMod.card,Nat.cast_mul]
  ring

theorem box_mean {L : ℝ} {w x y z : ℕ} (hw : (w:ℝ) ≤ L) (hx : (x:ℝ) ≤ L)
    (hy : (y:ℝ) ≤ L) (hz : (z:ℝ) ≤ L)
    (F : Pos15CRT.V → ℝ) (hf : ∀ v, |F v| ≤ 1) (hp : periodic m F) :
    |(∑ v ∈ cells w x y z, F v) - ((cells w x y z).card:ℝ) * mean m F| ≤ 8*m*L^3 := by
  let S := cells w x y z
  let R := ∑ v ∈ S, F v
  let B := fun r : Space m => ∑ v ∈ S, shifted F (rep m r) v
  have he : ∑ r, B r = (m:ℝ)^4*((S.card:ℝ)*mean m F) := by
    unfold B
    rw [sum_comm]
    simp_rw [shift_mean F hp]
    rw [sum_const,nsmul_eq_mul]
    ring
  have hh (r : Space m) : |R-B r| ≤ 8*m*L^3 := by
    rw [abs_sub_comm]
    apply boundary hw hx hy hz F hf
    all_goals
      simp only [rep,map4]
      exact_mod_cast (ZMod.val_lt _).le
  have hm : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  have h : |∑ r, (R-B r)| ≤ ∑ _r : Space m, 8*(m:ℝ)*L^3 :=
    (abs_sum_le_sum_abs ..).trans (sum_le_sum fun r _ => hh r)
  rw [sum_sub_distrib,he,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,card_space,
    ← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (m:ℝ)^4)] at h
  exact le_of_mul_le_mul_left h (by positivity)

end
end Pos15CRT


/- SPDX-License-Identifier: Apache-2.0
   Extracted and namespaced from goldbach-proofs, FixedModulusZeroClassSquare.lean
   (commit 8616b19bd0ce14d83c8f1ee949a41290eba47eff, lines 20971–21077).
   Goldbach community attribution follows. -/
/-!
The divisor estimates are adapted from Eric Naslund, `GradedNear/BurgessReduction.lean`
(https://github.com/enaslund/linniks-constant-3.99/blob/ecdbe3e3e08ad499d2c749ff417cc461f57334c5/GradedNear/BurgessReduction.lean).
-/

namespace Pos15Div
open Finset

noncomputable section

/-- One prime-power factor of the divisor bound: `a + 1 ≤ M_p (p^ε)^a`, where `M_p = 1` for
`p ≥ K ≥ 2^{1/ε}` and `M_p = max 1 (1/(2^ε - 1))` for `p < K`. -/
private lemma divisor_factor_le {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : (2 : ℝ) ^ (1 / ε) ≤ K)
    {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a : ℝ) + 1 ≤
      (if p < K then max 1 (1 / ((2 : ℝ) ^ ε - 1)) else 1) * ((p : ℝ) ^ ε) ^ a := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  split_ifs with hpK
  · set b : ℝ := (2 : ℝ) ^ ε with hb
    have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) hε
    have hbp : b ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
    set M := max 1 (1 / (b - 1)) with hM
    have hM1 : 1 ≤ M := le_max_left _ _
    have hb' : 0 < b - 1 := by linarith
    have hMb : 1 ≤ M * (b - 1) := by
      have h1 : 1 / (b - 1) ≤ M := le_max_right _ _
      calc (1 : ℝ) = 1 / (b - 1) * (b - 1) := by field_simp
        _ ≤ M * (b - 1) := by gcongr
    have hbern : 1 + (a : ℝ) * (b - 1) ≤ b ^ a := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ b - 1 by linarith) a
      simpa using h
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    calc (a : ℝ) + 1 ≤ M * (1 + a * (b - 1)) := by
          nlinarith [mul_nonneg ha (sub_nonneg.mpr hMb)]
      _ ≤ M * b ^ a := by gcongr
      _ ≤ M * ((p : ℝ) ^ ε) ^ a := by gcongr
  · have hpK' : K ≤ p := not_lt.mp hpK
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := by
            apply Real.rpow_le_rpow (by positivity) _ hε.le
            exact hK.trans (by exact_mod_cast hpK')
    calc (a : ℝ) + 1 ≤ 2 ^ a := by
          have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) a
          norm_num at h
          linarith
      _ ≤ ((p : ℝ) ^ ε) ^ a := by gcongr
      _ = 1 * ((p : ℝ) ^ ε) ^ a := (one_mul _).symm

/-- The divisor bound `τ(n) ≪_ε n^ε`. -/
theorem card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set K : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  have hK : (2 : ℝ) ^ (1 / ε) ≤ K := Nat.le_ceil _
  set M : ℝ := max 1 (1 / ((2 : ℝ) ^ ε - 1)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨M ^ K, by positivity, fun n hn => ?_⟩
  set g : ℕ → ℝ := fun p => if p < K then M else 1 with hg
  have hτ : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn]
    push_cast
    rfl
  have hn' : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    rw [← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Real.rpow_pow_comm (by positivity)]
  have hgK : ∏ p ∈ n.primeFactors, g p ≤ M ^ K := by
    have h1 : ∏ p ∈ n.primeFactors, g p = M ^ (n.primeFactors.filter (· < K)).card := by
      simp only [hg]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [h1]
    apply pow_le_pow_right₀ hM1
    calc (n.primeFactors.filter (· < K)).card ≤ (Finset.range K).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter] at hp
          simpa using hp.2
      _ = K := Finset.card_range K
  calc (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := hτ
    _ ≤ ∏ p ∈ n.primeFactors, (g p * ((p : ℝ) ^ ε) ^ (n.factorization p)) := by
        apply Finset.prod_le_prod₀ (fun p _ => by positivity)
        intro p hp
        exact divisor_factor_le hε hK (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ n.primeFactors, g p) * (n : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hn']
    _ ≤ M ^ K * (n : ℝ) ^ ε := by gcongr

end

theorem pow_card_primeFactors_le_card_divisors {q : ℕ} (hq : q≠0) :
    2^q.primeFactors.card≤q.divisors.card := by
  rw [Nat.card_divisors hq,←Finset.prod_const]
  apply prod_le_prod
  intro p hp
  have hn := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hq (Nat.dvd_of_mem_primeFactors hp)
  omega


end Pos15Div

namespace Pos15Scale
noncomputable section

lemma near_power (d : ℕ) (hd : 0 < d) (a : ℕ) (ha : 2^d ≤ a) (X : ℕ) (hx : a^d ≤ X) :
    ∃ B : ℕ, a ≤ B ∧ B^d ≤ X ∧ X ≤ B^(d+1) := by
  have he : ∃ n : ℕ, X < (n+1)^d := ⟨X,lt_of_lt_of_le (Nat.lt_succ_self _)
    (by simpa using Nat.pow_le_pow_right (Nat.succ_pos X) hd)⟩
  let B := Nat.find he
  have hB : X < (B+1)^d := Nat.find_spec he
  have hba : a ≤ B := by
    by_contra! h
    exact (not_le.mpr hB) ((Nat.pow_le_pow_left h d).trans hx)
  have h1 : 0 < B := lt_of_lt_of_le (by positivity : 0 < 2^d) (ha.trans hba)
  refine ⟨B,hba,?_,?_⟩
  · have h : ¬ X < (B-1+1)^d := Nat.find_min he (show B-1 < B by omega)
    rwa [Nat.sub_add_cancel h1,not_lt] at h
  · calc
      X ≤ (B+1)^d := hB.le
      _ ≤ (2*B)^d := Nat.pow_le_pow_left (by omega) _
      _ = B^d * 2^d := by rw [mul_pow,mul_comm]
      _ ≤ B^d * B := Nat.mul_le_mul_left _ (ha.trans hba)
      _ = B^(d+1) := (pow_succ _ _).symm

def slow (b : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → (n:ℝ) ≤ b^300000 →
    Real.log n ≤ b ∧ (n.divisors.card:ℝ) ≤ b

lemma slow_eventually : ∃ H : ℝ, ∀ b : ℝ, H ≤ b → slow b := by
  let e := (1:ℝ)/600000
  have he : 0 < e := by unfold e; norm_num
  obtain ⟨D,hD,ht⟩ := Pos15Div.card_divisors_le_rpow he
  let k := max D e⁻¹
  refine ⟨k^2,?_⟩
  intro b hb n hn hu
  have h0 : 0 ≤ b := (sq_nonneg k).trans hb
  have hk : k ≤ Real.sqrt b := Real.le_sqrt_of_sq_le hb
  have hr : (n:ℝ)^e ≤ Real.sqrt b := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg n) hu he.le).trans_eq ?_
    rw [← Real.rpow_natCast_mul h0,Real.sqrt_eq_rpow]
    congr 1
    unfold e
    norm_num
  have hh := mul_le_mul hk hr (by positivity) (Real.sqrt_nonneg b)
  rw [Real.mul_self_sqrt h0] at hh
  constructor
  · refine (Real.log_le_rpow_div (Nat.cast_nonneg n) he).trans ?_
    rw [div_eq_mul_inv,mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right (le_max_right D e⁻¹) (by positivity)) hh
  · exact (ht n hn.ne').trans
      ((mul_le_mul_of_nonneg_right (le_max_left D e⁻¹) (by positivity)).trans hh)

end
end Pos15Scale


namespace Pos15Scale
noncomputable section

structure Base (b m : ℝ) : Prop where
  big : 2 ≤ b
  hm : 1 ≤ m

structure Bound (b m x : ℝ) (i j : ℕ) : Prop where
  lo : 0 ≤ x
  hi : x ≤ b^i*m^j

variable {b m x y : ℝ} {i j k l : ℕ}

lemma Base.hb (h : Base b m) : 1 ≤ b := le_trans (by norm_num) h.big
lemma Base.pb (h : Base b m) : 0 < b := lt_of_lt_of_le zero_lt_one h.hb
lemma Base.pm (h : Base b m) : 0 < m := lt_of_lt_of_le zero_lt_one h.hm

lemma Base.const (_h : Base b m) (hx : 0 ≤ x) (hx' : x ≤ b) : Bound b m x 1 0 :=
  ⟨hx,by simpa using hx'⟩

lemma Base.one (_h : Base b m) : Bound b m 1 0 0 := ⟨zero_le_one,by simp⟩
lemma Base.two (h : Base b m) : Bound b m 2 1 0 := h.const (by norm_num) h.big
lemma Base.bp (h : Base b m) (n : ℕ) : Bound b m (b^n) n 0 :=
  ⟨pow_nonneg h.pb.le _,by simp⟩
lemma Base.scale (h : Base b m) : Bound b m m 0 1 := ⟨h.pm.le,by simp⟩

lemma Bound.raise (a : Bound b m x i j) (h : Base b m) (hi : i ≤ k) (hj : j ≤ l) :
    Bound b m x k l := by
  have hb := h.hb
  have hm := h.hm
  exact ⟨a.lo,a.hi.trans (by gcongr)⟩

lemma Bound.mul (a : Bound b m x i j) (d : Bound b m y k l) :
    Bound b m (x*y) (i+k) (j+l) := by
  refine ⟨mul_nonneg a.lo d.lo,(mul_le_mul a.hi d.hi d.lo (a.lo.trans a.hi)).trans_eq ?_⟩
  rw [pow_add,pow_add,mul_mul_mul_comm]

lemma Bound.add (a : Bound b m x i j) (d : Bound b m y k l) (h : Base b m) :
    Bound b m (x+y) (max i k+1) (max j l) := by
  have ha := a.raise h (le_max_left i k) (le_max_left j l)
  have hd := d.raise h (le_max_right i k) (le_max_right j l)
  refine ⟨add_nonneg a.lo d.lo,(add_le_add ha.hi hd.hi).trans ?_⟩
  rw [← two_mul,pow_succ',mul_assoc b]
  exact mul_le_mul_of_nonneg_right h.big (ha.lo.trans ha.hi)

lemma Bound.pow (a : Bound b m x i j) (n : ℕ) :
    Bound b m (x^n) (i*n) (j*n) := by
  refine ⟨pow_nonneg a.lo _,(pow_le_pow_left₀ a.lo a.hi n).trans_eq ?_⟩
  rw [mul_pow,pow_mul,pow_mul]

lemma Bound.denom (a : Bound b m x i j) (h : Base b m) (d : ℕ) (hd : d ≤ i) :
    Bound b m (x/b^d) (i-d) j := by
  have hb := h.pb
  refine ⟨div_nonneg a.lo (by positivity),(div_le_iff₀ (by positivity : 0 < b^d)).mpr ?_⟩
  rw [mul_right_comm,← pow_add,Nat.sub_add_cancel hd]
  exact a.hi

lemma Bound.root (a : Bound b m x i 0) (h : Base b m) (n : ℕ) (hn : i ≤ n*2) :
    Bound b m (Real.sqrt x) n 0 := by
  have hb := h.pb
  refine ⟨Real.sqrt_nonneg _,?_⟩
  rw [pow_zero,mul_one,Real.sqrt_le_iff]
  have hh := (a.raise h hn (le_refl 0)).hi
  rw [pow_zero,mul_one,pow_mul] at hh
  exact ⟨by positivity,hh⟩

end
end Pos15Scale
