import Mathlib
import Conjectures.Goldbach.FixedEvenBlockBonferroniBracketsAndLevel

/- Uses the archived FixedEvenBlockBonferroniBracketsAndLevel proof for its
   factorization, one-block sign, telescoping and support-cost lemmas. -/
namespace Masked
open Finset
open scoped Classical
noncomputable section
def P (N : ℕ) (η : ℝ) := (Finset.range N).filter (fun p =>
        p.Prime ∧ 2 < p ∧ ¬ p ∣ N ∧ (p : ℝ) < (N : ℝ) ^ η)
def G (N : ℕ) (η : ℝ) (j : ℕ) := (P N η).filter (fun p : ℕ =>
          (N : ℝ) ^ (η / (2 : ℝ) ^ (j + 1)) ≤ (p : ℝ) ∧
          (p : ℝ) < (N : ℝ) ^ (η / (2 : ℝ) ^ j))
def J (N : ℕ) (η : ℝ) := (Finset.range N).filter (fun j => (G N η j).Nonempty)
def K (η : ℝ) (j : ℕ) := 2 * (⌈1 / (16 * Real.sqrt η)⌉₊ + j)
end
end Masked

namespace Masked
open Finset
theorem cover (N : ℕ) (η : ℝ) (hN : 2 ≤ N) (hη : 0 < η) (hη' : η ≤ 1/10000) :
    (∀ p ∈ P N η, ∃! j : ℕ, j ∈ J N η ∧ p ∈ G N η j) ∧
    (∀ S ∈ (P N η).powerset, (∀ j ∈ J N η, (S ∩ G N η j).card ≤ K η j) →
      (∏ p ∈ S, (p:ℝ)) ≤ (N:ℝ) ^ Real.sqrt η) := by
  classical
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0 < (N:ℝ) := by linarith
  have hn1 : 1 ≤ (N:ℝ) := by linarith
  let T (j : ℕ) := (N:ℝ) ^ (η / (2:ℝ)^j)
  have ht : Antitone T := by
    intro i j hij
    apply Real.rpow_le_rpow_of_exponent_le hn1
    exact div_le_div_of_nonneg_left hη.le (by positivity) (pow_le_pow_right₀ (by norm_num) hij)
  have hlast : T N ≤ 2 := by
    have hx : (N:ℝ) ≤ (2:ℝ)^N := by exact_mod_cast N.lt_two_pow_self.le
    calc
      T N ≤ ((2:ℝ)^N) ^ (η / (2:ℝ)^N) := Real.rpow_le_rpow hn0.le hx (by positivity)
      _ = (2:ℝ) ^ ((N:ℝ)*(η / (2:ℝ)^N)) := (Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2) _ _).symm
      _ ≤ (2:ℝ) ^ (1:ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (2:ℝ)^N)]
        nlinarith
      _ = 2 := Real.rpow_one _
  have uniq (p : ℕ) (hp : p ∈ P N η) : ∃! j : ℕ, j ∈ J N η ∧ p ∈ G N η j := by
    obtain ⟨_,_,h2,_,hlt⟩ := mem_filter.mp hp
    have h0 : (p:ℝ) < T 0 := by simpa [T] using hlt
    have ex : ∃ j : ℕ, T (j+1) ≤ (p:ℝ) := by
      refine ⟨N-1, ?_⟩
      rw [Nat.sub_add_cancel (by omega : 1 ≤ N)]
      exact hlast.trans (by exact_mod_cast h2.le)
    let j := Nat.find ex
    have hj : T (j+1) ≤ (p:ℝ) := Nat.find_spec ex
    have hjN : j < N := by
      have he : T (N-1+1) ≤ (p:ℝ) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ N)]
        exact hlast.trans (by exact_mod_cast h2.le)
      have hh : j ≤ N-1 := Nat.find_min' ex he
      omega
    have hup : (p:ℝ) < T j := by
      by_cases hz : j = 0
      · rwa [hz]
      have hh : ¬ T (j-1+1) ≤ (p:ℝ) := Nat.find_min ex (show j-1 < j by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hh
      exact lt_of_not_ge hh
    have hg : p ∈ G N η j := mem_filter.mpr ⟨hp,hj,hup⟩
    refine ⟨j, ⟨mem_filter.mpr ⟨mem_range.mpr hjN, p, hg⟩,hg⟩, ?_⟩
    rintro i ⟨_,hi⟩
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hi
    rcases lt_trichotomy i j with hh|hh|hh
    · exact False.elim (hup.not_ge ((ht hh).trans ha))
    · exact hh
    · exact False.elim (hb.not_ge ((ht hh).trans hj))
  refine ⟨uniq, ?_⟩
  intro S hS hcard
  have hs := mem_powerset.mp hS
  have pick (p : ℕ) : ∃ j : Fin N, p ∈ P N η → j.val ∈ J N η ∧ p ∈ G N η j.val := by
    by_cases hp : p ∈ P N η
    · obtain ⟨j,⟨hj,hg⟩,_⟩ := uniq p hp
      exact ⟨⟨j,mem_range.mp (mem_filter.mp hj).1⟩,fun _ => ⟨hj,hg⟩⟩
    · exact ⟨⟨0,by omega⟩, fun h => (hp h).elim⟩
  choose b hb using pick
  let t := fun p => η / (2:ℝ)^(b p).val
  let m := ⌈1 / (16 * Real.sqrt η)⌉₊
  have hc : ∑ p ∈ S, t p ≤ η * (4*(m:ℝ)+6) := by
    apply CyanBonferroni738.cost m b (P N η) S hs η hη.le t (fun _ _ => le_rfl)
    intro j
    by_cases hj : j.val ∈ J N η
    · have sub : S ∩ (P N η).filter (fun i => b i = j) ⊆ S ∩ G N η j.val := by
        intro i hi
        obtain ⟨hiS,hiP⟩ := mem_inter.mp hi
        obtain ⟨hp,he⟩ := mem_filter.mp hiP
        exact mem_inter.mpr ⟨hiS, he ▸ (hb i hp).2⟩
      exact (card_le_card sub).trans ((hcard _ hj).trans (Nat.le_succ _))
    · have e : (P N η).filter (fun i => b i = j) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hp,he⟩ := mem_filter.mp hi
        exact hj (he ▸ (hb i hp).1)
      simp [e]
  have he : η * (4*(m:ℝ)+6) ≤ Real.sqrt η := by
    have hr := Real.sqrt_pos.mpr hη
    have hsq := Real.sq_sqrt hη.le
    have hr' : Real.sqrt η ≤ 1/100 := by nlinarith
    have hm : (m:ℝ) < 1 / (16*Real.sqrt η) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hh : η * (1 / (16 * Real.sqrt η)) = Real.sqrt η / 16 := by
      field_simp
      nlinarith
    nlinarith [mul_lt_mul_of_pos_left hm hη, mul_le_mul_of_nonneg_left hr' hr.le]
  calc
    _ ≤ ∏ p ∈ S, (N:ℝ) ^ t p := Finset.prod_le_prod₀ (fun p _ => by positivity)
      (fun p hp => (mem_filter.mp (hb p (hs hp)).2).2.2.le)
    _ = (N:ℝ) ^ (∑ p ∈ S, t p) := by
      clear hc hcard hS hs
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [prod_insert ha, sum_insert ha, Real.rpow_add hn0, ih]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (hc.trans he)
end Masked

namespace Masked

theorem prime_bound : ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (T : Finset ℕ), 1 < X →
    (∀ p ∈ T, p.Prime ∧ 2 < p ∧ X ≤ p ∧ (p:ℝ) < X^2) →
    ∑ p ∈ T, 1/((p:ℝ)-1) ≤ C := by
  refine ⟨8, by norm_num, ?_⟩
  intro X T hX hT
  let n := ⌊X^2⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by push_cast; nlinarith)
  have hnX : (n : ℝ) ≤ X^2 := Nat.floor_le (sq_nonneg X)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl := Real.log_pos hX
  have hpN : ∀ p ∈ T, p ≤ n := fun p h => Nat.le_floor (hT p h).2.2.2.le
  have sub : T ⊆ n.factorial.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(hT p hp).1,
      Nat.dvd_factorial (hT p hp).1.pos (hpN p hp), Nat.factorial_ne_zero _⟩
  have hsum : (∑ p ∈ n.factorial.primeFactors,
      (n.factorial.factorization p : ℝ) * Real.log p) ≤ (n:ℝ) * (2 * Real.log X) := by
    have hprod : ∏ p ∈ n.factorial.primeFactors, (p:ℝ)^n.factorial.factorization p =
        (n.factorial:ℝ) := by
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero n)).symm
    have hlog := congrArg Real.log hprod
    rw [Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast
      (Nat.prime_of_mem_primeFactors hp).ne_zero))] at hlog
    simp only [Real.log_pow] at hlog
    rw [hlog]
    have hh : (n.factorial : ℝ) ≤ (X^2)^n :=
      le_trans (by exact_mod_cast Nat.factorial_le_pow n : (n.factorial:ℝ) ≤ (n:ℝ)^n)
        (pow_le_pow_left₀ hn'.le hnX _)
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      (Real.log_le_log (by exact_mod_cast Nat.factorial_pos n) hh)
  apply le_of_mul_le_mul_right _ (mul_pos hn' hl)
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ p ∈ T, 4 * ((n.factorial.factorization p : ℝ) * Real.log p) := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hp', hp2, hpX, _⟩ := hT p hp
      have hp2' : (2:ℝ) < p := by exact_mod_cast hp2
      have hdiv : n / p ≤ n.factorial.factorization p := by
        rw [Nat.factorization_factorial hp' (show Nat.log p n < Nat.log p n + 2 by omega)]
        simpa only [pow_one] using Finset.single_le_sum
          (f := fun i => n / p ^ i) (fun i _ => Nat.zero_le _)
          (show 1 ∈ Finset.Ico 1 (Nat.log p n + 2) from Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      have hd : n ≤ 2 * p * n.factorial.factorization p := by
        have he := Nat.mod_add_div n p
        have hm := Nat.mod_lt n hp'.pos
        have hb := Nat.mul_le_mul_left p hdiv
        have hc := Nat.mul_le_mul_left p (Nat.div_pos (hpN p hp) hp'.pos)
        rw [mul_assoc]
        omega
      have hdr : (n:ℝ) ≤ 2 * p * (n.factorial.factorization p : ℝ) := by exact_mod_cast hd
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < (p:ℝ)-1)]
      have hlog := Real.log_le_log (show 0 < X by linarith) hpX
      have hz : (n:ℝ) ≤ 4 * (n.factorial.factorization p:ℝ) * ((p:ℝ)-1) := by
        nlinarith [mul_nonneg (show (0:ℝ) ≤ n.factorial.factorization p by positivity)
          (show (0:ℝ) ≤ p - (2:ℝ) by linarith)]
      nlinarith only [mul_le_mul_of_nonneg_left hlog hn'.le,
        mul_le_mul_of_nonneg_right hz (hl.le.trans hlog)]
    _ ≤ ∑ p ∈ n.factorial.primeFactors, 4 * ((n.factorial.factorization p : ℝ) * Real.log p) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg sub fun p hp _ => ?_
      have h := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast
        (Nat.prime_of_mem_primeFactors hp).pos)
      positivity
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith
end Masked

namespace Masked

theorem block_bound : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (η : ℝ), 2 ≤ N → 0 < η →
    ∀ α : ℕ → ℝ, (∀ p ∈ P N η, 0 ≤ α p ∧ α p ≤ 1 / ((p : ℝ) - 1)) →
    ∀ j : ℕ, (∀ p ∈ G N η j, 0 ≤ α p ∧ α p ≤ 1/2) ∧ (∑ p ∈ G N η j, α p) ≤ C := by
  obtain ⟨C, hc, h⟩ := prime_bound
  refine ⟨C, hc, ?_⟩
  intro N η hn he α ha j
  have hn1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hp : ∀ p ∈ G N η j, p ∈ P N η := fun _ h => (Finset.mem_filter.mp h).1
  constructor
  · intro p hm
    obtain ⟨h0, h1⟩ := ha p (hp p hm)
    have h2 := (Finset.mem_filter.mp (hp p hm)).2.2.1
    have h3 : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    exact ⟨h0, h1.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))⟩
  · refine (Finset.sum_le_sum (fun p hm => (ha p (hp p hm)).2)).trans ?_
    let X := (N:ℝ) ^ (η / (2:ℝ) ^ (j+1))
    have hx : 1 < X := Real.one_lt_rpow hn1 (by positivity)
    have hx2 : X^2 = (N:ℝ) ^ (η / (2:ℝ)^j) := by
      unfold X
      rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ N)]
      push_cast
      rw [pow_succ, ← div_div, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    apply h X _ hx
    intro p hm
    obtain ⟨h1, h2, _⟩ := (Finset.mem_filter.mp (hp p hm)).2
    rw [hx2]
    exact ⟨h1, h2, (Finset.mem_filter.mp hm).2⟩
end Masked

namespace Masked
open Finset Real CyanBonferroni738
open scoped Classical
noncomputable section
def layer (a : ℕ → ℝ) (T : Finset ℕ) (k : ℕ) :=
  ∑ D ∈ T.powersetCard k, ∏ i ∈ D, a i

lemma exact_step (a : ℕ → ℝ) (T : Finset ℕ) (ha : ∀ i ∈ T, 0 ≤ a i ∧ a i ≤ 1)
    (m : ℕ) (hm : 0 < m) :
    0 ≤ trunc a T (2*m) - val a T ∧
    trunc a T (2*m) - val a T ≤ layer a T (2*m) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hl := trunc_sign a T ha (2*m+1)
  have hu := (step a T ha (m+1)).1
  have hv : (-1 : ℝ)^(2*m+1) = -1 := by rw [pow_succ,pow_mul]; norm_num
  rw [hv,neg_one_mul] at hl
  have hd : trunc a T (2*(m+1)) - trunc a T (2*m+1) = layer a T (2*(m+1)) := by
    simp only [trunc,layer,powersetCard_eq_filter,sum_filter,← sum_sub_distrib]
    refine sum_congr rfl fun D _ => ?_
    by_cases h : D.card = 2*(m+1)
    · have h' : ¬ D.card ≤ 2*m+1 := by omega
      rw [if_pos h.le, if_neg h', if_pos h, sub_zero, f, h, pow_mul]
      norm_num
    have he : D.card ≤ 2*(m+1) ↔ D.card ≤ 2*m+1 := by omega
    simp [h,he]
  exact ⟨hu,by linarith⟩

lemma rel_layer (a : ℕ → ℝ) (T : Finset ℕ) (k : ℕ) (C : ℝ)
    (ha : ∀ i ∈ T, 0 ≤ a i ∧ a i ≤ 1/2) (hc : ∑ i ∈ T, a i ≤ C) :
    layer a T k ≤ exp (exp 1 * C + 2*C - k) * val a T := by
  have hval : 0 ≤ val a T :=
    prod_nonneg fun i hi => by linarith [(ha i hi).2]
  have hlow : 1 ≤ exp (2*C) * val a T := by
    calc
      1 = ∏ _i ∈ T, (1:ℝ) := by simp
      _ ≤ ∏ i ∈ T, exp (2*a i) * (1-a i) := by
        apply prod_le_prod₀ (fun _ _ => zero_le_one)
        intro i hi
        obtain ⟨hp,hh⟩ := ha i hi
        have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*a i))
          (by linarith : 0 ≤ 1-a i)
        nlinarith
      _ ≤ _ := by
        rw [prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hval
  have hhi : exp (k:ℝ) * layer a T k ≤ exp (exp 1*C) := by
    let q := fun i => exp 1 * a i
    have hq (i) (hi : i ∈ T) : 0 ≤ q i := mul_nonneg (exp_pos _).le (ha i hi).1
    calc
      _ = ∑ D ∈ T.powersetCard k, ∏ i ∈ D, q i := by
        rw [layer,mul_sum]
        refine sum_congr rfl fun D hd => ?_
        unfold q
        rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp hd).2,← Real.exp_nat_mul,mul_one]
      _ ≤ ∑ D ∈ T.powerset, ∏ i ∈ D, q i := by
        refine sum_le_sum_of_subset_of_nonneg (fun D h => mem_powerset.mpr (mem_powersetCard.mp h).1) ?_
        exact fun D h _ => prod_nonneg (fun i hi => hq i (mem_powerset.mp h hi))
      _ = ∏ i ∈ T, (1 + q i) := (prod_one_add T).symm
      _ ≤ ∏ i ∈ T, exp (q i) := by
        apply prod_le_prod₀ (fun i hi => add_nonneg zero_le_one (hq i hi))
        exact fun i _ => (add_comm 1 (q i)).le.trans (Real.add_one_le_exp _)
      _ ≤ _ := by
        unfold q
        rw [← Real.exp_sum,← Finset.mul_sum]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc (exp_pos _).le)
  apply le_of_mul_le_mul_left _ (exp_pos (k:ℝ))
  refine hhi.trans ?_
  rw [← mul_assoc,← exp_add,add_sub_cancel,exp_add,mul_assoc]
  exact le_mul_of_one_le_right (exp_pos _).le hlow

lemma combine {ι : Type} [DecidableEq ι] (T : Finset ι)
    (u v e d : ι → ℝ) (hv : ∀ j, 0 ≤ v j)
    (hs : ∀ j, 0 ≤ u j - v j ∧ u j - v j ≤ e j)
    (hd : ∀ j, 0 ≤ d j) (he : ∀ j, e j ≤ d j * v j) :
    (∑ j ∈ T, e j * ∏ l ∈ T.erase j, u l) ≤
    (∑ j ∈ T, d j) * exp (∑ j ∈ T, d j) * ∏ l ∈ T, v l := by
  have hju j := sub_nonneg.mp (hs j).1
  have hu j := (hv j).trans (hju j)
  have hprod : ∏ j ∈ T, u j ≤ exp (∑ j ∈ T, d j) * ∏ j ∈ T, v j := by
    rw [exp_sum,← prod_mul_distrib]
    refine prod_le_prod₀ (fun j _ => hu j) ?_
    intro j _
    have ht := (hs j).2.trans (he j)
    exact le_trans (show u j ≤ (d j+1)*v j by linarith)
      (mul_le_mul_of_nonneg_right (add_one_le_exp _) (hv j))
  calc
    _ ≤ ∑ j ∈ T, d j * ∏ l ∈ T, u l := by
      refine sum_le_sum fun j hj => ?_
      rw [← mul_prod_erase T u hj,← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((he j).trans (mul_le_mul_of_nonneg_left
        (hju j) (hd j))) (prod_nonneg fun l _ => hu l)
    _ ≤ _ := by
      rw [← sum_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod (sum_nonneg fun j _ => hd j)

lemma decay {N : ℕ} (m : ℕ) (C : ℝ) {x : ℝ} (hx : x ≤ m) :
    (∑ j : Fin N, exp (exp 1*C+2*C - (↑(2*(m+j.val) : ℕ) : ℝ))) ≤
      2 * exp (exp 1*C+2*C) * exp (-x) := by
  let F (j : ℕ) := 2 * exp (exp 1*C+2*C) * exp (-x-j)
  calc
    _ ≤ ∑ j : Fin N, (F j.val - F (j.val+1)) := by
      refine sum_le_sum fun j _ => ?_
      have he : 2 * exp (-x-↑j.val-1) ≤ exp (-x-↑j.val) := by
        calc
          _ ≤ exp 1 * exp (-x-↑j.val-1) := mul_le_mul_of_nonneg_right
            (by linarith [Real.add_one_le_exp 1]) (exp_pos _).le
          _ = _ := by rw [← exp_add]; congr 1; ring
      calc
        _ ≤ exp (exp 1*C+2*C) * exp (-x-j.val) := by
          rw [← exp_add,exp_le_exp]
          push_cast
          linarith [Nat.cast_nonneg (α:=ℝ) j.val,Nat.cast_nonneg (α:=ℝ) m]
        _ ≤ _ := by
          unfold F
          rw [Nat.cast_add_one, ← sub_sub]
          linarith only [mul_le_mul_of_nonneg_left he (exp_pos (exp 1*C+2*C)).le]
    _ = F 0 - F N := by
      rw [Fin.sum_univ_eq_sum_range (fun i => F i - F (i+1)),sum_range_sub']
    _ ≤ _ := by
      have hF : 0 ≤ F N := by unfold F; positivity
      simpa [F] using sub_le_self (F 0) hF
end
end Masked


namespace Masked
open Finset CyanBonferroni738
open scoped Classical
noncomputable section
def ok (N : ℕ) (η : ℝ) (S : Finset ℕ) :=
  ∀ j ∈ J N η, (S ∩ G N η j).card ≤ K η j
def upper (N : ℕ) (η : ℝ) (S : Finset ℕ) :=
  if ok N η S then (-1:ℝ)^S.card else 0
def err (N : ℕ) (η : ℝ) (S : Finset ℕ) :=
  upper N η S * (((J N η).filter fun j => (S ∩ G N η j).card = K η j).card : ℝ)
def evaluate (T : Finset ℕ) (w : Finset ℕ → ℝ) (a : ℕ → ℝ) :=
  ∑ S ∈ T.powerset, w S * ∏ i ∈ S, a i
def U (N : ℕ) (η : ℝ) (a : ℕ → ℝ) (j : Fin N) :=
  trunc a (G N η j.val) (K η j.val)
def E (N : ℕ) (η : ℝ) (a : ℕ → ℝ) (j : Fin N) :=
  layer a (G N η j.val) (K η j.val)
def V (N : ℕ) (η : ℝ) (a : ℕ → ℝ) (j : Fin N) :=
  val a (G N η j.val)

set_option maxHeartbeats 2500000 in
theorem pack (N : ℕ) (η : ℝ) (hN : 2 ≤ N) (hη : 0 < η)
    (hcov : ∀ p ∈ P N η, ∃! j : ℕ, j ∈ J N η ∧ p ∈ G N η j)
    (a : ℕ → ℝ) :
    evaluate (P N η) (upper N η) a = ∏ j, U N η a j ∧
    val a (P N η) = ∏ j, V N η a j ∧
    evaluate (P N η) (err N η) a =
      ∑ j, E N η a j * ∏ l ∈ univ.erase j, U N η a l := by
  have pick (p : ℕ) : ∃ j : Fin N, p ∈ P N η → j.val ∈ J N η ∧ p ∈ G N η j.val := by
    by_cases hp : p ∈ P N η
    · obtain ⟨j,⟨hj,hg⟩,_⟩ := hcov p hp
      exact ⟨⟨j,mem_range.mp (mem_filter.mp hj).1⟩,fun _ => ⟨hj,hg⟩⟩
    exact ⟨⟨0,by omega⟩,fun h => (hp h).elim⟩
  choose b hb using pick
  let B := fun j : Fin N => (P N η).filter (fun i => b i = j)
  have eqB (j : Fin N) : B j = G N η j.val := by
    ext p
    constructor
    · intro hp
      obtain ⟨h1,h2⟩ := mem_filter.mp hp
      exact h2 ▸ (hb p h1).2
    intro hp
    have hp' := (mem_filter.mp hp).1
    have hj : j.val ∈ J N η := mem_filter.mpr ⟨mem_range.mpr j.isLt,⟨p,hp⟩⟩
    exact mem_filter.mpr ⟨hp',Fin.ext ((hcov p hp').unique (hb p hp') ⟨hj,hp⟩)⟩
  let d := fun j : Fin N => K η j.val
  let n := fun (S : Finset ℕ) (j : Fin N) => (S ∩ B j).card
  have iffok (S) : ok N η S ↔ ∀ j : Fin N, n S j ≤ d j := by
    constructor
    · intro hs j
      unfold n d
      rw [eqB]
      by_cases he : (G N η j.val).Nonempty
      · exact hs j.val (mem_filter.mpr ⟨mem_range.mpr j.isLt,he⟩)
      simp [not_nonempty_iff_eq_empty.mp he]
    intro hs j hj
    let i : Fin N := ⟨j,mem_range.mp (mem_filter.mp hj).1⟩
    have hi := hs i
    unfold n d at hi
    rw [eqB] at hi
    exact hi
  have fac (A : Fin N → ℕ → Prop) [∀ j, DecidablePred (A j)] :
      (∑ S ∈ (P N η).powerset, if ∀ j, A j (n S j) then f a S else 0) =
      ∏ j : Fin N, ∑ D ∈ (G N η j.val).powerset.filter (fun D => A j D.card), f a D := by
    rw [←sum_filter]
    refine (factor (P N η) b a A).trans ?_
    refine prod_congr rfl fun j _ => ?_
    change (∑ D ∈ (B j).powerset.filter (fun D => A j D.card), f a D) = _
    rw [eqB]
  constructor
  · refine Eq.trans ?_ (fac (fun j k => k ≤ d j))
    refine sum_congr rfl fun S _ => ?_
    by_cases hs : ok N η S
    · rw [if_pos ((iffok S).mp hs)]
      simp [upper,hs,f]
    rw [if_neg (mt (iffok S).mpr hs)]
    simp [upper,hs]
  constructor
  · refine (prod_fiberwise (P N η) b (fun p => 1 - a p)).symm.trans ?_
    refine prod_congr rfl fun j _ => ?_
    change (∏ i ∈ B j, (1-a i)) = _
    rw [eqB]
    rfl
  let spec := fun (j l : Fin N) (k : ℕ) => if l = j then k = d j else k ≤ d l
  let hit := fun (j : Fin N) (S : Finset ℕ) => ∀ l, spec j l (n S l)
  have hitiff (j : Fin N) (S) : hit j S ↔ ok N η S ∧ n S j = d j := by
    rw [iffok]
    constructor
    · intro H
      have he : n S j = d j := by simpa [spec] using H j
      refine ⟨fun l => ?_,he⟩
      by_cases e : l = j
      · subst l; exact he.le
      simpa [spec,e] using H l
    rintro ⟨H,e⟩ l
    by_cases q : l = j
    · subst l; simpa [spec] using e
    simpa [spec,q] using H l
  have summand (j : Fin N) :
      (∑ S ∈ (P N η).powerset, if hit j S then f a S else 0) =
      E N η a j * ∏ l ∈ univ.erase j, U N η a l := by
    let w := fun l : Fin N =>
      ∑ D ∈ (G N η l.val).powerset.filter (fun D => spec j l D.card), f a D
    have hm : (∑ S ∈ (P N η).powerset, if hit j S then f a S else 0) = ∏ l, w l := by
      exact fac (spec j)
    have hj : w j = E N η a j := by
      simp only [w, spec, if_true, E, layer, powersetCard_eq_filter]
      refine sum_congr rfl fun D hd => ?_
      unfold f
      rw [(mem_filter.mp hd).2]
      unfold K
      rw [pow_mul]
      norm_num
    rw [hm,←mul_prod_erase univ w (mem_univ j),hj]
    congr 1
    exact prod_congr rfl fun l hl => by
      have hne := (mem_erase.mp hl).1
      simp only [w,spec,if_neg hne,U,trunc,d]
  simp_rw [← summand]
  rw [sum_comm (s := (univ : Finset (Fin N)))]
  refine sum_congr rfl fun S _ => ?_
  have hcard : ((J N η).filter fun j => (S ∩ G N η j).card = K η j).card =
      (univ.filter fun j : Fin N => n S j = d j).card := by
    symm
    refine card_bij (fun j _ => j.val) ?_ (fun _ _ _ _ he => Fin.ext he) ?_
    · intro j hj
      have he := (mem_filter.mp hj).2
      unfold n d at he
      rw [eqB] at he
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr j.isLt,?_⟩,he⟩
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn,inter_empty,card_empty] at he
      have hpos : 0 < K η j.val := by unfold K; positivity
      exact hpos.ne he
    intro j hj
    obtain ⟨h1,h2⟩ := mem_filter.mp hj
    let l : Fin N := ⟨j,mem_range.mp (mem_filter.mp h1).1⟩
    refine ⟨l,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    unfold n
    rw [eqB]
    exact h2
  unfold err upper
  rw [hcard]
  by_cases hs : ok N η S
  · have ht (j) : hit j S ↔ n S j = d j := (hitiff j S).trans (and_iff_right hs)
    simp_rw [ht]
    rw [if_pos hs,←sum_filter,sum_const,nsmul_eq_mul,f]
    ring
  have ht (j) : ¬ hit j S := fun hh => hs ((hitiff j S).mp hh).1
  simp [hs,ht]
end
end Masked

open Masked CyanBonferroni738 Finset Real
set_option maxHeartbeats 2500000 in
theorem Conjectures.Goldbach.RoughMaskedRelativeBrunSieve : (by
  classical
  exact
    let primes := fun (N : ℕ) (η : ℝ) =>
      (Finset.range N).filter (fun p =>
        p.Prime ∧ 2 < p ∧ ¬ p ∣ N ∧ (p : ℝ) < (N : ℝ) ^ η)
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (η : ℝ), 2 ≤ N → 0 < η → η ≤ 1 / 10000 →
        let P := primes N η
        let G := fun j : ℕ => P.filter (fun p : ℕ =>
          (N : ℝ) ^ (η / (2 : ℝ) ^ (j + 1)) ≤ (p : ℝ) ∧
          (p : ℝ) < (N : ℝ) ^ (η / (2 : ℝ) ^ j))
        let J := (Finset.range N).filter (fun j => (G j).Nonempty)
        let K := fun j : ℕ => 2 * (⌈1 / (16 * Real.sqrt η)⌉₊ + j)
        let count := fun (S : Finset ℕ) (j : ℕ) => (S ∩ G j).card
        let b := fun S : Finset ℕ =>
          if ∀ j ∈ J, count S j ≤ K j then (-1 : ℝ) ^ S.card else 0
        let e := fun S : Finset ℕ =>
          b S * ((J.filter (fun j => count S j = K j)).card : ℝ)
        let eval := fun (a : Finset ℕ → ℝ) (x : ℕ → ℝ) =>
          ∑ S ∈ P.powerset, a S * ∏ p ∈ S, x p
        let V := fun x : ℕ → ℝ => ∏ p ∈ P, (1 - x p)
        (∀ p ∈ P, ∃! j : ℕ, j ∈ J ∧ p ∈ G j) ∧
        (∀ S ∈ P.powerset, |b S| ≤ 1 ∧ |e S| ≤ (J.card : ℝ) ∧
          ((b S ≠ 0 ∨ e S ≠ 0) →
            (∏ p ∈ S, (p : ℝ)) ≤ (N : ℝ) ^ (Real.sqrt η))) ∧
        (∀ x : ℕ → ℝ, (∀ p ∈ P, 0 ≤ x p ∧ x p ≤ 1) →
          0 ≤ eval b x - V x ∧ eval b x - V x ≤ eval e x) ∧
        (∀ α : ℕ → ℝ, (∀ p ∈ P, 0 ≤ α p ∧ α p ≤ 1 / ((p : ℝ) - 1)) →
          eval e α ≤ C * Real.exp (-(1 / (16 * Real.sqrt η))) * V α)) := by
  classical
  intro primes
  obtain ⟨C,_,hc⟩ := Masked.block_bound
  let A : ℝ := 2 * exp (exp 1*C+2*C)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A * exp A,by positivity,?_⟩
  intro N η hN hη hη' P' G' J' K' count b e eval V'
  obtain ⟨hcov,hsupp⟩ := Masked.cover N η hN hη hη'
  have hb : b = upper N η := by
    funext S
    unfold b upper
    apply if_congr <;> first | rfl | exact Iff.rfl
  have he : e = err N η := by
    funext S
    unfold e err
    rw [hb] <;> rfl
  have hr : 0 < 1 / (16 * Real.sqrt η) := by positivity
  let m := ⌈1 / (16 * Real.sqrt η)⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr hr
  have bracket (a : ℕ → ℝ) (ha : ∀ p ∈ P N η, 0 ≤ a p ∧ a p ≤ 1) (j : Fin N) :
      0 ≤ U N η a j - V N η a j ∧ U N η a j - V N η a j ≤ E N η a j :=
    exact_step a (G N η j.val) (fun i hi => ha i (mem_filter.mp hi).1) (m+j.val) (by omega)
  have nn (a : ℕ → ℝ) (ha : ∀ p ∈ P N η, 0 ≤ a p ∧ a p ≤ 1) (j : Fin N) : 0 ≤ V N η a j :=
    prod_nonneg fun i hi => sub_nonneg.mpr (ha i (mem_filter.mp hi).1).2
  refine ⟨hcov,?_,?_,?_⟩
  · intro S hS
    have hu : |upper N η S| ≤ 1 := by
      unfold upper
      split <;> simp [abs_pow]
    rw [he,hb]
    refine ⟨hu,?_,?_⟩
    · let R := ((J N η).filter fun j => (S ∩ G N η j).card = K η j).card
      change |upper N η S * (R:ℝ)| ≤ ((J N η).card : ℝ)
      have hR : 0 ≤ (R:ℝ) := Nat.cast_nonneg R
      have hs : R ≤ (J N η).card := card_filter_le _ _
      rw [abs_mul,abs_of_nonneg hR]
      exact (mul_le_of_le_one_left hR hu).trans (Nat.cast_le.mpr hs)
    intro h
    apply hsupp S hS
    by_contra hn
    have hz : upper N η S = 0 := if_neg hn
    exact h.elim (fun hh => hh hz) (fun hh => hh (by unfold err; rw [hz,zero_mul]))
  · intro x hx
    rw [he,hb]
    change 0 ≤ evaluate (P N η) (upper N η) x - val x (P N η) ∧
      evaluate (P N η) (upper N η) x - val x (P N η) ≤ evaluate (P N η) (err N η) x
    obtain ⟨hp,hv,heq⟩ := pack N η hN hη hcov x
    rw [hp,hv,heq]
    have hu (j) := sub_nonneg.mp (bracket x hx j).1
    exact ⟨sub_nonneg.mpr (prod_le_prod₀ (fun j _ => nn x hx j) (fun j _ => hu j)),
      telescope _ _ _ (nn x hx) hu (fun j => (bracket x hx j).2) univ⟩
  intro α hα
  rw [he]
  change evaluate (P N η) (err N η) α ≤
    A * exp A * exp (-(1 / (16 * Real.sqrt η))) * val α (P N η)
  obtain ⟨_,hv,heq⟩ := pack N η hN hη hcov α
  rw [heq,hv]
  let d := fun j : Fin N => exp (exp 1*C+2*C - (K η j.val : ℝ))
  have ha (p) (hp : p ∈ P N η) : 0 ≤ α p ∧ α p ≤ 1 := by
    obtain ⟨j,⟨_,hj⟩,_⟩ := hcov p hp
    obtain ⟨h1,h2⟩ := (hc N η hN hη α hα j).1 p hj
    exact ⟨h1,by linarith⟩
  have hrel (j : Fin N) : E N η α j ≤ d j * V N η α j :=
    rel_layer α (G N η j.val) (K η j.val) C (hc N η hN hη α hα j.val).1
      (hc N η hN hη α hα j.val).2
  have hdec : (∑ j, d j) ≤ A * exp (-(1 / (16 * Real.sqrt η))) :=
    decay m C (Nat.le_ceil _)
  have hdec' : (∑ j, d j) ≤ A :=
    hdec.trans (mul_le_of_le_one_right hA.le (exp_le_one_iff.mpr (by linarith)))
  refine (combine univ _ _ _ d (nn α ha) (bracket α ha) (fun j => (exp_pos _).le) hrel).trans ?_
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun j _ => nn α ha j)
  rw [mul_right_comm A]
  exact mul_le_mul hdec (exp_le_exp.mpr hdec') (exp_pos _).le (by positivity)
