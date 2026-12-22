import Mathlib
import Conjectures.Goldbach.Huxley1972ZeroDensity12over5AndPrimeGaps7over12
import Conjectures.Goldbach.FerrNextFejerRadialWindowInversion
open Finset Chebyshev ArithmeticFunction Filter
namespace HX
noncomputable section
def R (n : ℕ) := (n:ℝ) ^ (2/3:ℝ)
def j (n : ℕ) := ⌊R n⌋₊
lemma rm : Monotone R := fun a b h => Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)
lemma block {n X : ℕ} {δ : ℝ} (hd : 0 < δ) (hX : 4 ≤ X)
    (hw : ∀ x : ℕ, X ≤ x → |(∑ i ∈ Ioc x (x+j x), Λ i) - (j x:ℝ)| ≤ δ*j x)
    (a b : ℕ) (ha : X ≤ a) (hab : a ≤ b) (hb : b ≤ n) :
    |psi b - psi a - ((b:ℝ)-a)| ≤ δ*((b:ℝ)-a) + (1+δ)*R n := by
  induction d : b-a using Nat.strong_induction_on generalizing a with
  | ind d ih =>
    have hj : 1 ≤ j a := Nat.le_floor (by
      change ((1:ℕ):ℝ) ≤ R a
      rw [Nat.cast_one]
      exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ a)) (by norm_num))
    have hr : (j a:ℝ) ≤ R n :=
      (Nat.floor_le (show 0 ≤ R a by unfold R; positivity)).trans (rm (hab.trans hb))
    have u : Icc 0 a ∪ Ioc a (a+j a) = Icc 0 (a+j a) := by ext; simp; omega
    have dj : Disjoint (Icc 0 a) (Ioc a (a+j a)) := disjoint_left.mpr (by
      intro k hk hk'; exact (mem_Ioc.mp hk').1.not_ge (mem_Icc.mp hk).2)
    have e : psi (↑(a+j a : ℕ)) = psi a + ∑ i ∈ Ioc a (a+j a), Λ i := by
      rw [psi_eq_sum_Icc,psi_eq_sum_Icc,Nat.floor_natCast,Nat.floor_natCast,← u,sum_union dj]
    obtain ⟨hl,hu⟩ := abs_le.mp (hw a ha)
    by_cases h : a+j a ≤ b
    · have hh := ih (b-(a+j a)) (by omega) (a+j a) (by omega) h rfl
      rw [e,Nat.cast_add] at hh
      obtain ⟨l,r⟩ := abs_le.mp hh
      apply abs_le.mpr
      constructor <;> linarith
    · have p := psi_mono (Nat.cast_le.mpr hab)
      have q := psi_mono (Nat.cast_le.mpr (by omega : b ≤ a+j a))
      rw [e] at q
      have r : (b:ℝ) ≤ a+(j a:ℝ) := by exact_mod_cast (by omega : b ≤ a+j a)
      have s : (a:ℝ) ≤ b := by exact_mod_cast hab
      apply abs_le.mpr
      constructor <;> nlinarith
lemma small {n a : ℕ} (ha : a ≤ n) : |psi a - theta a| ≤ 12*R n := by
  by_cases h : a = 0
  · simp [h,R]; positivity
  have h1 : 1 ≤ (a:ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
  apply (abs_psi_sub_theta_le_sqrt_mul_log h1).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (rm ha) (by norm_num : (0:ℝ) ≤ 12))
  have hl := Real.log_le_rpow_div (by positivity : 0 ≤ (a:ℝ)) (by norm_num : (0:ℝ) < 1/6)
  calc
    _ ≤ 2*Real.sqrt a*((a:ℝ)^(1/6:ℝ)/(1/6)) := by gcongr
    _ = 12*R a := by
      unfold R
      rw [Real.sqrt_eq_rpow,show (2/3:ℝ) = 1/2+1/6 by norm_num,Real.rpow_add (by positivity)]
      ring
lemma close {n X a : ℕ} (ha : a ≤ n) (hX : 4 ≤ X) :
    |theta (↑(a-1 : ℕ)) - a - (psi (↑(max X (a-1))) - (max X (a-1):ℕ))| ≤
      12*R n + psi X + X + 1 := by
  have hl := abs_le.mp (small (n := n) (show a-1 ≤ n by omega))
  have e : (a:ℝ) - 1 ≤ ((a-1 : ℕ):ℝ) := by
    rw [sub_le_iff_le_add]; exact_mod_cast (by omega : a ≤ a-1+1)
  have e' : ((a-1 : ℕ):ℝ) ≤ a := by exact_mod_cast Nat.sub_le a 1
  have k := psi_nonneg X
  by_cases hb : X ≤ a-1
  · rw [max_eq_right hb]
    apply abs_le.mpr;constructor <;> linarith
  · rw [max_eq_left (by omega : a-1 ≤ X)]
    have p := psi_mono (Nat.cast_le.mpr (by omega : a-1 ≤ X))
    have q := psi_nonneg (↑(a-1 : ℕ))
    have r : (a:ℝ) ≤ X := by exact_mod_cast (by omega : a ≤ X)
    apply abs_le.mpr;constructor <;> linarith
lemma thetaI (a b : ℕ) (hab : a ≤ b) :
    (∑ p ∈ (Ico a b).filter Nat.Prime, Real.log p) =
      theta (↑(b-1 : ℕ)) - theta (↑(a-1 : ℕ)) := by
  rw [theta_eq_sum_Icc,theta_eq_sum_Icc,Nat.floor_natCast,Nat.floor_natCast,eq_sub_iff_add_eq]
  have u : (Ico a b).filter Nat.Prime ∪ (Icc 0 (a-1)).filter Nat.Prime =
      (Icc 0 (b-1)).filter Nat.Prime := by
    ext p
    by_cases hp : p.Prime
    · have := hp.two_le
      simp [hp]; omega
    · simp [hp]
  have d : Disjoint ((Ico a b).filter Nat.Prime) ((Icc 0 (a-1)).filter Nat.Prime) := by
    apply disjoint_left.mpr
    intro p h k
    have := (mem_filter.mp h).2.two_le
    simp at h k
    omega
  rw [← sum_union d,u]
lemma error {n X : ℕ} {δ : ℝ} (hd : 0 < δ) (hX : 4 ≤ X) (hn : X ≤ n)
    (hw : ∀ x : ℕ, X ≤ x → |(∑ i ∈ Ioc x (x+j x), Λ i) - (j x:ℝ)| ≤ δ*j x)
    (a b h : ℕ) (hab : a ≤ b) (hb : b ≤ n) (ht : b ≤ a + 2*h) :
    |(∑ p ∈ (Ico a b).filter Nat.Prime, Real.log p) - ((b:ℝ)-a)| ≤
      δ*(2*h) + (27+δ+2*psi X+2*X)*R n := by
  rw [thetaI a b hab]
  have hp := abs_le.mp (block (n := n) hd hX hw (max X (a-1)) (max X (b-1)) (by omega) (by omega) (by omega))
  have ha := abs_le.mp (close (a := a) (hab.trans hb) hX)
  have hb' := abs_le.mp (close hb hX)
  have hm : ((max X (b-1):ℕ):ℝ) - (max X (a-1):ℕ) ≤ 2*h := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (by omega : max X (b-1) ≤ 2*h + max X (a-1))
  have hr : 1 ≤ R n := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hc := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*psi X+2*X+2 by have := psi_nonneg X; positivity)
  have ht' := mul_le_mul_of_nonneg_left hm hd.le
  apply abs_le.mpr;constructor <;> linarith
lemma large (C ε : ℝ) (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ h : ℕ,
    n^4 ≤ h^5 → C*R n ≤ ε*h := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/15)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (C/ε)),eventually_ge_atTop 1] with n hn hn1
  intro h hh
  have hpn : (0:ℝ) < n := by exact_mod_cast hn1
  have hb : (n:ℝ) ^ (4/5:ℝ) ≤ h := by
    have hh' : (n:ℝ)^4 ≤ (h:ℝ)^5 := by exact_mod_cast hh
    apply le_of_pow_le_pow_left₀ (n := 5) (by positivity) (by norm_num)
    rw [← Real.rpow_mul_natCast (by positivity),show (4/5:ℝ)*(↑(5:ℕ)) = 4 by norm_num]
    norm_cast
  calc
    _ ≤ ((n:ℝ)^(2/15:ℝ)*ε)*R n :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hn) (by unfold R; positivity)
    _ = ε*((n:ℝ)^(4/5:ℝ)) := by
      unfold R
      rw [show (4/5:ℝ) = 2/15 + 2/3 by norm_num, Real.rpow_add hpn]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb he.le
end
end HX
theorem hux (ε : ℝ) (he : 0 < ε) : ∃ N : ℕ, ∀ n h a b : ℕ, N ≤ n → n^4 ≤ h^5 →
    a ≤ b → b ≤ n → b ≤ a + 2*h →
    |(∑ p ∈ (Ico a b).filter Nat.Prime, Real.log p) - ((b:ℝ)-a)| ≤ ε*h := by
  obtain ⟨X,hX,w⟩ := Conjectures.Goldbach.Huxley1972ZeroDensity12over5AndPrimeGaps7over12.2
    (1/12) (ε/4) (by norm_num) (by norm_num) (by positivity)
  rw [show (7:ℝ)/12+1/12 = 2/3 by norm_num] at w
  obtain ⟨A,hA⟩ := eventually_atTop.1 (HX.large (27+ε/4+2*psi X+2*X) (ε/2) (by positivity))
  refine ⟨max A X,?_⟩
  intro n h a b hn hh ha hb ht
  have e := HX.error (δ := ε/4) (by positivity) hX (show X ≤ n by omega) w a b h ha hb ht
  exact e.trans (by linarith [hA n (by omega) h hh])

namespace HT
open Finset
noncomputable section
def P (n : ℕ) := (range n).filter Nat.Prime
def W (p : ℕ) := Real.log p
def B (n h p : ℕ) := ∑ d ∈ range h, ((h:ℝ)-d) *
  ∑ q ∈ P n, if |(p:ℝ)+q-n| = (d:ℝ) then W q else 0

lemma outer (δ : ℝ) (hd : 0 < δ) : ∀ᶠ n : ℕ in Filter.atTop,
    ∀ h : ℕ, h ≤ n / Nat.log 2 n →
    (∑ p ∈ P n, W p) ≤ (1+δ)*n ∧
    (1-δ)*n ≤ ∑ p ∈ (P n).filter (fun p => h ≤ p ∧ p+h ≤ n), W p := by
  obtain ⟨N,hN⟩ := hux (δ/2) (by positivity)
  obtain ⟨k,hk⟩ := exists_nat_gt (4/δ)
  refine Filter.eventually_atTop.2 ⟨max N (2^(k+2)),?_⟩
  intro n hn h hh
  have logk : k+2 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide) (le_trans (le_max_right _ _) hn)
  have prod := (Nat.le_div_iff_mul_le (by omega : 0 < Nat.log 2 n)).mp hh
  have hn2 : h*2 ≤ n := (Nat.mul_le_mul_left h (by omega : 2 ≤ Nat.log 2 n)).trans prod
  have kn : (h:ℝ)*k ≤ n := by
    exact_mod_cast (Nat.mul_le_mul_left h (by omega : k ≤ Nat.log 2 n)).trans prod
  have small : 4*(h:ℝ) ≤ δ*n := by
    have e := (div_lt_iff₀ hd).mp hk
    nlinarith [mul_le_mul_of_nonneg_left e.le (Nat.cast_nonneg (α:=ℝ) h),
      mul_le_mul_of_nonneg_left kn hd.le]
  have np : 1 ≤ n := by
    have : 0 < (2:ℕ)^(k+2) := by positivity
    omega
  have hp : n^4 ≤ n^5 := Nat.pow_le_pow_right np (by decide)
  constructor
  · have u := (abs_le.mp (hN n n 0 n (by omega) hp (by omega) le_rfl (by omega))).2
    rw [Nat.cast_zero,sub_zero,Nat.Ico_zero_eq_range] at u
    unfold P W
    linarith [mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) n)]
  · have u := (abs_le.mp (hN n n h (n-h) (by omega) hp (by omega) (by omega) (by omega))).1
    rw [Nat.cast_sub (by omega : h ≤ n)] at u
    apply le_trans (b := ∑ p ∈ (Ico h (n-h)).filter Nat.Prime, W p)
    · unfold W
      linarith
    · apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [P,mem_filter,mem_range,mem_Ico] at hp ⊢
        exact ⟨⟨by omega,hp.2⟩,hp.1.1,by omega⟩
      · intro p hp _
        have hq := (mem_filter.mp (mem_filter.mp hp).1).2
        exact Real.log_nonneg (by exact_mod_cast hq.one_le)

def U (n p k : ℕ) := (Ico (n-p-k) (min n (n-p+k+1))).filter Nat.Prime
lemma layers (n h p : ℕ) (hp : p ∈ P n) :
    B n h p = ∑ k ∈ range h, ∑ q ∈ U n p k, W q := by
  have hpn := mem_range.mp (mem_filter.mp hp).1
  have hq (k : ℕ) : U n p k = (P n).filter (fun q : ℕ => |(p:ℝ)+q-n| ≤ (k:ℝ)) := by
    ext q
    simp only [U,P,mem_filter,mem_Ico,mem_range,lt_min_iff,abs_le,neg_le_sub_iff_le_add,sub_le_iff_le_add]
    rw [← Nat.cast_add, ← Nat.cast_add, Nat.cast_le, ← Nat.cast_add, Nat.cast_le]
    by_cases hpr : q.Prime
    · simp only [hpr, and_true]; omega
    · simp [hpr]
  have eq (p q : ℕ) : |(p:ℝ)+q-n| = (↑(((p+q)-n+(n-(p+q)))):ℝ) := by
    rcases le_total (p+q) n with H | H
    · rw [Nat.sub_eq_zero_of_le H, zero_add, Nat.cast_sub H, Nat.cast_add, abs_of_nonpos]
      · ring
      · exact sub_nonpos.mpr (by exact_mod_cast H)
    · rw [Nat.sub_eq_zero_of_le H, add_zero, Nat.cast_sub H, Nat.cast_add, abs_of_nonneg]
      exact sub_nonneg.mpr (by exact_mod_cast H)
  simp_rw [hq,sum_filter,eq]
  unfold B
  simp_rw [eq,mul_sum]
  rw [sum_comm,sum_comm (s := range h)]
  apply sum_congr rfl
  intro q _
  let t := ((p+q)-n+(n-(p+q)))
  change (∑ d ∈ range h, ((h:ℝ)-d) * (if (t:ℝ) = d then W q else 0)) =
    ∑ k ∈ range h, if (t:ℝ) ≤ k then W q else 0
  simp only [Nat.cast_inj,Nat.cast_le,mul_ite,mul_zero,sum_ite_eq,mem_range]
  rw [← sum_filter,show (range h).filter (fun k => t ≤ k) = Ico t h by ext; simp [and_comm],
    sum_const,Nat.card_Ico,nsmul_eq_mul]
  split_ifs with a
  · rw [Nat.cast_sub a.le]
  · rw [Nat.sub_eq_zero_of_le (by omega)];simp
lemma oddSum (h : ℕ) : (∑ k ∈ range h, (2*(k:ℝ)+1)) = (h:ℝ)^2 := by
  induction h with
  | zero => simp
  | succ h ih => rw [sum_range_succ,ih,Nat.cast_succ];ring

lemma row (ε : ℝ) (he : 0 < ε) : ∃ N : ℕ, ∀ n h p : ℕ, N ≤ n → n^4 ≤ h^5 → p ∈ P n →
    (0 ≤ B n h p ∧ B n h p ≤ (1+ε)*(h:ℝ)^2 ∧
      (h ≤ p → p+h ≤ n → (1-ε)*(h:ℝ)^2 ≤ B n h p)) := by
  obtain ⟨N,H⟩ := hux ε he
  refine ⟨N,?_⟩
  intro n h p hn hh hp
  rw [layers n h p hp]
  have hpn := mem_range.mp (mem_filter.mp hp).1
  have E (k : ℕ) (hk : k ∈ range h) :
      |(∑ q ∈ U n p k, W q) - (((min n (n-p+k+1) : ℕ):ℝ) - ((n-p-k : ℕ):ℝ))| ≤ ε*h := by
    have := mem_range.mp hk
    exact H n h (n-p-k) (min n (n-p+k+1)) hn hh (by omega) (by omega) (by omega)
  refine ⟨sum_nonneg fun k _ => sum_nonneg fun q hq => Real.log_nonneg (by
    exact_mod_cast (mem_filter.mp hq).2.one_lt.le),?_,?_⟩
  · calc
      _ ≤ ∑ k ∈ range h, (2*(k:ℝ)+1 + ε*h) := by
        apply sum_le_sum
        intro k hk
        have eq : ((min n (n-p+k+1):ℕ):ℝ) ≤ (2*(k:ℝ)+1) + ((n-p-k:ℕ):ℝ) := by
          exact_mod_cast (by omega : min n (n-p+k+1) ≤ 2*k+1+(n-p-k))
        linarith [(abs_le.mp (E k hk)).2]
      _ = _ := by rw [sum_add_distrib,oddSum,sum_const,card_range,nsmul_eq_mul];ring
  · intro a b
    calc
      _ = ∑ k ∈ range h, (2*(k:ℝ)+1 - ε*h) := by
        rw [sum_sub_distrib,oddSum,sum_const,card_range,nsmul_eq_mul];ring
      _ ≤ _ := by
        apply sum_le_sum
        intro k hk
        have := mem_range.mp hk
        have eq : ((min n (n-p+k+1):ℕ):ℝ) = (2*(k:ℝ)+1) + ((n-p-k:ℕ):ℝ) := by
          exact_mod_cast (by omega : min n (n-p+k+1) = 2*k+1+(n-p-k))
        linarith [(abs_le.mp (E k hk)).1]
end
end HT

lemma total (P : Finset ℕ) (n h : ℕ) (δ : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1) (g : ℕ → ℝ)
    (hu : (∑ p ∈ P, Real.log p) ≤ (1+δ)*n)
    (hl : (1-δ)*n ≤ ∑ p ∈ P.filter (fun p => h ≤ p ∧ p+h ≤ n), Real.log p)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ (1+δ)*(h:ℝ)^2 ∧
      (h ≤ p → p+h ≤ n → (1-δ)*(h:ℝ)^2 ≤ g p)) :
    |(∑ p ∈ P, Real.log p * g p) - n*(h:ℝ)^2| ≤ 3*δ*n*(h:ℝ)^2 := by
  have lp (p : ℕ) : 0 ≤ Real.log p := by
    by_cases e : p = 0
    · simp [e]
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  have up := mul_le_mul_of_nonneg_right hu (show 0 ≤ (1+δ)*(h:ℝ)^2 by positivity)
  have lo := mul_le_mul_of_nonneg_right hl (mul_nonneg (sub_nonneg.mpr hd') (sq_nonneg (h:ℝ)))
  rw [Finset.sum_mul] at up lo
  have u : (∑ p ∈ P, Real.log p * g p) ≤ (1+δ)*n*((1+δ)*(h:ℝ)^2) :=
    le_trans (Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hg p hp).2.1 (lp p)) up
  have l : (1-δ)*n*((1-δ)*(h:ℝ)^2) ≤ ∑ p ∈ P, Real.log p * g p := by
    refine lo.trans (le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun p => h ≤ p ∧ p+h ≤ n) P)
      (fun p hp _ => mul_nonneg (lp p) (hg p hp).1)))
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨a,b,c⟩ := Finset.mem_filter.mp hp
    exact mul_le_mul_of_nonneg_left ((hg p a).2.2 b c) (lp p)
  rw [abs_le]
  constructor
  · linarith only [l,show 0 ≤ (δ+δ^2)*n*(h:ℝ)^2 by positivity]
  · linarith only [u,mul_nonneg (sub_nonneg.mpr hd') (show 0 ≤ δ*n*(h:ℝ)^2 by positivity)]

open Finset Filter
set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.FerrNextFejerMesoscopicAsymptotic : (by
  classical
  exact ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 4 ≤ n → Even n →
    let m := 4*n+1
    let J := Finset.range m
    let P := (Finset.range n).filter Nat.Prime
    let w := fun p : ℕ => Real.log (p:ℝ)
    let e := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let Z := fun k : ℕ => ∑ p ∈ P, (w p : ℂ) * e ((2*(p:ℝ)-(n:ℝ))*(k:ℝ)/(m:ℝ))
    let D := fun k : ℕ => ((Z k)^2).re
    let K := fun (h k : ℕ) => ‖∑ j ∈ Finset.range (2*h), e ((j:ℝ)*(k:ℝ)/(m:ℝ))‖^2
    let A := fun h : ℕ => (∑ k ∈ J, K h k * D k) / (2*(m:ℝ))
    let R := fun d : ℕ => ∑ p ∈ P, ∑ q ∈ P, if |(p:ℝ)+(q:ℝ)-(n:ℝ)| = (d:ℝ) then w p * w q else 0
    ∀ h : ℕ, n^4 ≤ h^5 → h^5 ≤ n^5 → 2*h ≤ n → h ≤ n / Nat.log 2 n →
    |A h - (n:ℝ)*(h:ℝ)^2| ≤ ε*(n:ℝ)*(h:ℝ)^2) := by
  classical
  intro ε he
  let δ := min (ε/3) 1
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨M,hm⟩ := HT.row δ hd
  obtain ⟨K,hk⟩ := eventually_atTop.1 (HT.outer δ hd)
  refine ⟨max M K,?_⟩
  intro n hn hn4 hev m J P w e Z D L A R h hh _ h2 hlog
  obtain ⟨hu,hl⟩ := hk n (by omega) h hlog
  have row := fun p => hm n h p (by omega) hh
  have bound := total P n h δ hd (min_le_right _ _) (HT.B n h) hu hl row
  have eq : A h = ∑ p ∈ P, Real.log p * HT.B n h p := by
    trans ∑ d ∈ range h, ((h:ℝ)-d)*R d
    · exact FerrNextFejerRadialWindowInversionProof.fejer_average_eq_triangle_sum n hn4 h h2
    unfold R HT.B
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun q _ => ?_
    change _ * (if _ then Real.log p * Real.log q else 0) = _ * (_ * (if _ then Real.log q else 0))
    split <;> ring
  rw [eq]
  refine bound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity))
  linarith [show δ ≤ ε/3 from min_le_left _ _]

