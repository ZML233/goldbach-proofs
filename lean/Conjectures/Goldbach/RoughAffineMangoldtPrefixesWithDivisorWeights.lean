import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
namespace AfM
open Finset ArithmeticFunction
noncomputable def pref (q a X : ℕ) : ℝ :=
  ∑ k ∈ (range (X+1)).filter (fun k => k % q = a % q), vonMangoldt k
noncomputable def trend (q a X : ℕ) : ℝ :=
  if a.Coprime q then (X:ℝ) / (q.totient:ℝ) else 0
noncomputable def R (N X : ℕ) : ℝ := Real.sqrt X * (Real.log (2*(N:ℝ)))^2
lemma forward (N d m x : ℕ) (hd : 1 ≤ d) (hdx : d*x < N) :
    (∑ q ∈ (Icc 1 x).filter (fun q => m ∣ q), vonMangoldt (N-d*q)) =
      pref (d*m) N (N-1) - pref (d*m) N (N-d*x-1) := by
  have sub : ((range (N-d*x-1+1)).filter fun i => i % (d*m) = N % (d*m)) ⊆
      ((range (N-1+1)).filter fun i => i % (d*m) = N % (d*m)) :=
    filter_subset_filter _ (range_mono (by omega))
  unfold pref
  rw [← sum_sdiff sub,add_sub_cancel_right]
  apply sum_bij (fun q _ => N-d*q)
  · intro q hq
    obtain ⟨h,hdiv⟩ := mem_filter.mp hq
    obtain ⟨a,b⟩ := mem_Icc.mp h
    have l := Nat.mul_le_mul_left d b
    have p : 0 < d*q := Nat.mul_pos hd a
    apply mem_sdiff.mpr
    refine ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,fun t => ?_⟩
    · apply (Nat.modEq_iff_dvd' (by omega : N-d*q ≤ N)).mpr
      rw [Nat.sub_sub_self (by omega)]
      exact Nat.mul_dvd_mul_left d hdiv
    have := mem_range.mp (mem_filter.mp t).1
    omega
  · intro p hp q hq e
    have a := Nat.mul_le_mul_left d (mem_Icc.mp (mem_filter.mp hp).1).2
    have b := Nat.mul_le_mul_left d (mem_Icc.mp (mem_filter.mp hq).1).2
    exact Nat.eq_of_mul_eq_mul_left hd (by omega)
  · intro i hi
    obtain ⟨h,hn⟩ := mem_sdiff.mp hi
    obtain ⟨a,b⟩ := mem_filter.mp h
    have ui := mem_range.mp a
    have li : N-d*x-1+1 ≤ i := le_of_not_gt fun e => hn (mem_filter.mpr ⟨mem_range.mpr e,b⟩)
    obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' (by omega : i ≤ N)).mp b
    rw [Nat.mul_assoc] at ht
    have ex : 1 ≤ m*t := by
      by_contra! f
      rw [show m*t = 0 by omega,mul_zero] at ht
      omega
    have ux : m*t ≤ x := Nat.le_of_mul_le_mul_left (by omega : d*(m*t) ≤ d*x) hd
    exact ⟨m*t,mem_filter.mpr ⟨mem_Icc.mpr ⟨ex,ux⟩,dvd_mul_right _ _⟩,by omega⟩
  · intros; rfl
lemma back (N d m x : ℕ) (hdx : d*x < N) (h : d.Coprime m) :
    ∃ a : ℕ, (a.Coprime m ↔ m.Coprime N) ∧
    (∑ q ∈ (Icc 1 x).filter (fun q => m ∣ N-d*q), vonMangoldt q) = pref m a x := by
  obtain ⟨r,hr,he⟩ := Nat.chineseRemainder h 0 N
  obtain ⟨a,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hr
  refine ⟨a,?_,?_⟩
  · have k : (d*a).Coprime m ↔ N.Coprime m := by rw [Nat.coprime_iff_gcd_eq_one,he.gcd_eq]
    rwa [Nat.coprime_mul_iff_left,and_iff_right h,Nat.coprime_comm (n:=N)] at k
  · have eq : ((Icc 1 x).filter (fun q => m ∣ N-d*q)) =
        ((range (x+1)).filter fun q => q % m = a % m).erase 0 := by
      ext i
      simp only [mem_filter,mem_Icc,mem_erase,mem_range]
      constructor
      · rintro ⟨⟨il,iu⟩,iv⟩
        refine ⟨by omega,by omega,Nat.ModEq.cancel_left_of_coprime h.symm ?_⟩
        exact ((Nat.modEq_iff_dvd' ((Nat.mul_le_mul_left d iu).trans hdx.le)).mpr iv).trans he.symm
      · rintro ⟨ne,iu,iv⟩
        have u : i ≤ x := by omega
        refine ⟨⟨by omega,u⟩,?_⟩
        exact (Nat.modEq_iff_dvd' ((Nat.mul_le_mul_left d u).trans hdx.le)).mp
          (((show i ≡ a [MOD m] from iv).mul_left d).trans he)
    rw [eq]
    unfold pref
    apply sum_subset (erase_subset _ _)
    intro i hi ne
    by_cases ei : i = 0
    · simp [ei]
    · exact (ne (mem_erase.mpr ⟨ei,hi⟩)).elim
lemma nonunit (N X q a : ℕ) (hn : 3 ≤ N) (hx : 1 ≤ X) (hu : X ≤ N) (h : ¬ a.Coprime q) :
    |pref q a X| ≤ 3 * Real.sqrt X * Real.log (2*(N:ℝ)) := by
  let A := (range (X+1)).filter (fun k => k % q = a % q)
  have one : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have on : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have sq : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr one
  have nl : 0 ≤ Real.log (2*(N:ℝ)) := Real.log_nonneg (by linarith)
  have lm : Real.log (X:ℝ) ≤ Real.log (2*(N:ℝ)) :=
    Real.log_le_log (by linarith) (by linarith [Nat.cast_le (α:=ℝ) |>.mpr hu])
  have ua (i) (hi : i ∈ A) : i ≤ X := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
  have pc : (A.filter Nat.Prime).card ≤ 1 := by
    have p (i) (hi : i ∈ A.filter Nat.Prime) : i = a.gcd q := by
      obtain ⟨u,hp⟩ := mem_filter.mp hi
      have he : i ≡ a [MOD q] := (mem_filter.mp u).2
      rw [← he.gcd_eq]
      exact (Nat.gcd_eq_left (by
        by_contra nd
        exact h (show a.gcd q = 1 by rw [← he.gcd_eq];exact hp.coprime_iff_not_dvd.mpr nd))).symm
    exact card_le_one.mpr fun i hi j hj => (p i hi).trans (p j hj).symm
  unfold pref
  rw [abs_of_nonneg (sum_nonneg (fun _ _ => vonMangoldt_nonneg)),← sum_filter_add_sum_filter_not A Nat.Prime]
  have u : (∑ i ∈ A.filter Nat.Prime, vonMangoldt i) ≤ Real.log (2*(N:ℝ)) := by
    calc
      _ ≤ ∑ _i ∈ A.filter Nat.Prime, Real.log (2*(N:ℝ)) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨a,hp⟩ := mem_filter.mp hi
        rw [vonMangoldt_apply_prime hp]
        exact (Real.log_le_log (by exact_mod_cast hp.pos) (Nat.cast_le.mpr (ua i a))).trans lm
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul];exact mul_le_of_le_one_left nl (by exact_mod_cast pc)
  have hb := (abs_le.mp (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log one)).2
  rw [Chebyshev.psi_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast,
    ← sum_filter_add_sum_filter_not (Icc 0 X) Nat.Prime] at hb
  have he : (∑ n ∈ (Icc 0 X).filter Nat.Prime, vonMangoldt n) =
      ∑ n ∈ (Icc 0 X).filter Nat.Prime, Real.log n :=
    sum_congr rfl fun n hn => vonMangoldt_apply_prime (mem_filter.mp hn).2
  rw [he,add_sub_cancel_left] at hb
  refine le_trans (add_le_add u (le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)) hb)) ?_
  · intro i hi
    obtain ⟨a,hp⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,ua i a⟩,hp⟩
  · nlinarith [mul_le_mul_of_nonneg_left lm (Real.sqrt_nonneg (X:ℝ)),mul_le_mul_of_nonneg_right sq nl]
theorem afPrefix : ∃ C : ℝ, 0 < C ∧ ∀ (N X q a : ℕ), 3 ≤ N → X ≤ N → 1 ≤ q → q ≤ N*N →
    |pref q a X - trend q a X| ≤ C * R N X := by
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨9*C+3,by positivity,?_⟩
  intro N X q a hn hu hq hqn
  have on : 3 ≤ (N:ℝ) := by exact_mod_cast hn
  have l : 1 ≤ Real.log (2*(N:ℝ)) := by
    have e := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at e
    have f := Real.log_le_log (show (0:ℝ) < 2^2 by norm_num)
      (show (2:ℝ)^2 ≤ 2*N by linarith)
    rw [Real.log_pow] at f
    norm_num at e f
    linarith
  have z (u : X ≤ 1) : pref q a X = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp (mem_filter.mp hi).1
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp
  by_cases hx : X = 0
  · rw [z (by omega),hx]
    simp [R,trend]
  have ox : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have sq : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr ox
  have b : 3 * Real.sqrt X * Real.log (2*(N:ℝ)) ≤ (9*C+3) * R N X := by
    unfold R
    rw [mul_assoc]
    apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  unfold trend
  split_ifs with hc
  · by_cases h2 : 2 ≤ X
    · refine (h q a X hq hc h2).trans ?_
      have oq : 1 ≤ (q:ℝ) := by exact_mod_cast hq
      have uq : (q:ℝ) ≤ (N:ℝ)*N := by exact_mod_cast hqn
      have ux : (X:ℝ) ≤ N := by exact_mod_cast hu
      have l0 : 0 ≤ Real.log (2*(q:ℝ)*X) :=
        Real.log_nonneg (by nlinarith [mul_le_mul oq ox (by norm_num) (by positivity)])
      have l1 : Real.log (2*(q:ℝ)*X) ≤ 3 * Real.log (2*(N:ℝ)) := by
        have e := Real.log_le_log (show 0 < 2*(q:ℝ)*X by positivity)
          (show 2*(q:ℝ)*X ≤ (2*(N:ℝ))^3 by
            calc
              _ ≤ 2*((N:ℝ)*N)*N := by gcongr
              _ ≤ _ := by nlinarith [show (0:ℝ) ≤ N^3 by positivity])
        rw [Real.log_pow] at e
        norm_num at e
        exact e
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l0 l1 2) (by positivity : 0 ≤ C * Real.sqrt X)).trans ?_
      unfold R
      nlinarith only [show 0 ≤ Real.sqrt X * (Real.log (2*(N:ℝ)))^2 by positivity]
    · rw [z (by omega),zero_sub,abs_neg,abs_of_nonneg (by positivity)]
      refine le_trans (b := (1:ℝ)) ?_ (le_trans ?_ b)
      · have oq : 1 ≤ (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
        exact div_le_one_of_le₀ (by rw [show X = 1 by omega]; simpa using oq) (by positivity)
      · nlinarith [mul_le_mul sq l (by norm_num) (by positivity)]
  · rw [sub_zero]
    exact (nonunit N X q a hn (by omega) hu hc).trans b
theorem core : ∃ C : ℝ, 0 < C ∧ ∀ (N d m x : ℕ),
    3 ≤ N → 1 ≤ d → 1 ≤ m → m ≤ N → 1 ≤ x → d*x < N → d.Coprime N →
    |(∑ q ∈ (Icc 1 x).filter (fun q => m ∣ q), vonMangoldt (N-d*q)) -
      (d:ℝ)*x * (if m.Coprime N then 1 / ((d*m).totient:ℝ) else 0)| ≤ C * R N N ∧
    |(∑ q ∈ (Icc 1 x).filter (fun q => m ∣ N-d*q), vonMangoldt q) -
      (x:ℝ) * (if m.Coprime (d*N) then 1 / (m.totient:ℝ) else 0)| ≤ C * R N x := by
  obtain ⟨C,hC,hp⟩ := afPrefix
  refine ⟨C+C,by positivity,?_⟩
  intro N d m x hN hd hm hmN hx hdx hdn
  have dx := Nat.mul_le_mul_left d hx
  have dN : d ≤ N := by omega
  have xN : x ≤ N := by have := Nat.mul_le_mul_right x hd;omega
  have pos (X) : 0 ≤ R N X := by unfold R; positivity
  constructor
  · rw [forward N d m x hd hdx]
    have bound (X : ℕ) (hu : X ≤ N) :
        |pref (d*m) N X - trend (d*m) N X| ≤ C * R N N := by
      apply (hp N X (d*m) N hN hu (Nat.mul_pos hd hm) (Nat.mul_le_mul dN hmN)).trans
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (Nat.cast_le.mpr hu)) (sq_nonneg _)) hC.le
    have e : (d:ℝ)*x * (if m.Coprime N then 1 / ((d*m).totient:ℝ) else 0) =
        trend (d*m) N (N-1) - trend (d*m) N (N-d*x-1) := by
      unfold trend
      have hc : N.Coprime (d*m) ↔ m.Coprime N := by rw [Nat.coprime_mul_iff_right,and_iff_right hdn.symm,Nat.coprime_comm (n:=N)]
      by_cases h : m.Coprime N
      · simp only [if_pos h,if_pos (hc.mpr h),Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_sub (by omega : 1 ≤ N-d*x),
          Nat.cast_sub hdx.le,Nat.cast_mul,Nat.cast_one]
        ring
      · simp [h,mt hc.mp h]
    rw [e,sub_sub_sub_comm,add_mul]
    exact (abs_sub _ _).trans (add_le_add (bound _ (by omega)) (bound _ (by omega)))
  · by_cases h : d.Coprime m
    · obtain ⟨a,ha,e⟩ := back N d m x hdx h
      have em : (x:ℝ) * (if m.Coprime (d*N) then 1 / (m.totient:ℝ) else 0) = trend m a x := by
        unfold trend
        have he : m.Coprime (d*N) ↔ a.Coprime m := by rw [Nat.coprime_mul_iff_right,and_iff_right h.symm,ha]
        by_cases hh : m.Coprime (d*N)
        · rw [if_pos hh,if_pos (he.mp hh)]; ring
        · simp [hh,mt he.mpr hh]
      rw [e,em,add_mul]
      exact (hp N x m a hN xN hm (hmN.trans (Nat.le_mul_of_pos_right _ (by omega)))).trans
        (le_add_of_nonneg_right (mul_nonneg hC.le (pos _)))
    · have no : ¬m.Coprime (d*N) := fun a => h (Nat.coprime_mul_iff_right.mp a).1.symm
      have z : ((Icc 1 x).filter fun q => m ∣ N-d*q) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro q hq
        obtain ⟨u,v⟩ := mem_filter.mp hq
        have eq := (Nat.modEq_iff_dvd' ((Nat.mul_le_mul_left d (mem_Icc.mp u).2).trans hdx.le)).mpr v
        have dv := (eq.dvd_iff (Nat.gcd_dvd_right d m)).mp
          (dvd_mul_of_dvd_left (Nat.gcd_dvd_left d m) q)
        exact h ((hdn.of_dvd_left (Nat.gcd_dvd_left d m)).eq_one_of_dvd dv)
      simpa [no,z] using mul_nonneg (add_pos hC hC).le (pos x)
end AfM
open AfM
open Finset in
private lemma afmWeigh (I Q : Finset ℕ) (v L : ℕ → ℝ) (f g : ℕ → ℕ)
    (n : ℕ) (u E : ℝ)
    (h : ∀ m ∈ I, |(∑ q ∈ Q.filter (fun q => m ∣ f q), L q) -
      u * (if m.Coprime n then 1 / (g m:ℝ) else 0)| ≤ E) :
    |(∑ q ∈ Q, (∑ m ∈ I.filter (fun m => m ∣ f q), v m) * L q) -
      u * (∑ m ∈ I.filter (fun m => m.Coprime n), v m / (g m:ℝ))| ≤ E * ∑ m ∈ I, |v m| := by
  have a : (∑ q ∈ Q, (∑ m ∈ I.filter (fun m => m ∣ f q), v m) * L q) =
      ∑ m ∈ I, v m * ∑ q ∈ Q.filter (fun q => m ∣ f q), L q := by
    simp only [sum_filter, sum_mul, mul_sum, ite_mul, mul_ite, zero_mul, mul_zero]
    exact sum_comm
  rw [a, sum_filter, mul_sum, ← sum_sub_distrib, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro m hm
  have e := mul_le_mul_of_nonneg_left (h m hm) (abs_nonneg (v m))
  rw [← abs_mul, mul_sub, mul_comm |v m|] at e
  convert e using 2
  split_ifs <;> ring


theorem Conjectures.Goldbach.RoughAffineMangoldtPrefixesWithDivisorWeights : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∀ (N d H x : ℕ) (v : ℕ → ℝ),
    3 ≤ N → 1 ≤ d → 1 ≤ H → H ≤ N → 1 ≤ x → d*x < N → d.Coprime N →
    let I := Finset.Icc 1 H
    let A := fun n : ℕ => ∑ m ∈ I.filter (fun m => m ∣ n), v m
    let B := (Real.log (2*(N:ℝ)))^2 * ∑ m ∈ I, |v m|
    let L := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ)
    |(∑ q ∈ Finset.Icc 1 x, A q * L (N-d*q)) -
      (d:ℝ)*x * (∑ m ∈ I.filter (fun m => m.Coprime N),
        v m / ((d*m).totient:ℝ))| ≤ C * Real.sqrt N * B ∧
    |(∑ q ∈ Finset.Icc 1 x, L q * A (N-d*q)) -
      (x:ℝ) * (∑ m ∈ I.filter (fun m => m.Coprime (d*N)),
        v m / (m.totient:ℝ))| ≤ C * Real.sqrt x * B) := by
  obtain ⟨C,hC,h⟩ := AfM.core
  refine ⟨C,hC,?_⟩
  intro N d H x v hN hd hH hHN hx hn hc
  let I := Finset.Icc 1 H
  have t (m : ℕ) (hm : m ∈ I) := h N d m x hN hd (Finset.mem_Icc.mp hm).1
    ((Finset.mem_Icc.mp hm).2.trans hHN) hx hn hc
  constructor
  · refine (afmWeigh I (Finset.Icc 1 x) v
      (fun q => ArithmeticFunction.vonMangoldt (N-d*q)) id
      (fun m => (d*m).totient) N ((d:ℝ)*x) (C * R N N) (fun m hm => (t m hm).1)).trans ?_
    unfold R
    exact le_of_eq (by ring)
  · have e := afmWeigh I (Finset.Icc 1 x) v
      (fun q => ArithmeticFunction.vonMangoldt q) (fun q => N-d*q)
      Nat.totient (d*N) (x:ℝ) (C * R N x) (fun m hm => (t m hm).2)
    simp only [mul_comm (ArithmeticFunction.vonMangoldt _ : ℝ)]
    refine e.trans ?_
    unfold R
    exact le_of_eq (by ring)
