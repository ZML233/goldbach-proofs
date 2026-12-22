import Mathlib
import Conjectures.Goldbach.RoughUniformMangoldtHingesOnSiftedDivisors
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.PntMediumSecond
open Finset ArithmeticFunction RHinge in
private theorem predRankStep {z u : ℝ} (hz : 2 ≤ z) (S K : Finset ℕ)
    (hs : ∀ d ∈ S, Squarefree d ∧ t z d ≤ u ∧ ∀ p ∈ d.primeFactors, z ≤ (p:ℝ) ∧ d/p ∈ K) :
    (∑ d ∈ S, t z d / (d:ℝ)) ≤
      (∑ k ∈ K, max 0 (u-1-t z k)/(k:ℝ)) + B/Real.log z * (∑ k ∈ K, 1/(k:ℝ)) := by
  classical
  have hl := Real.log_pos (show 1 < z by linarith)
  let P := S.sigma fun d => d.primeFactors
  let R := (K.filter (fun k => t z k ≤ u-1)).sigma (fun k => W z (u-t z k))
  let g (x : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨x.1/x.2,x.2⟩
  let F (x : Σ _ : ℕ, ℕ) := Λ x.2 / x.2 / Real.log z / x.1
  have fac {d p : ℕ} (hp : p ∈ d.primeFactors) : p*(d/p) = d :=
    Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hp).2.1
  have sub : P.image g ⊆ R := by
    intro x hx
    obtain ⟨⟨d,m⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨hd,hm⟩ := mem_sigma.mp h
    obtain ⟨hsq,ht,hf⟩ := hs d hd
    obtain ⟨hmz,hk⟩ := hf m hm
    have hmp : 0 < (m:ℝ) := by linarith
    have hkp : 0 < ((d/m:ℕ):ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (right_ne_zero_of_mul (show m*(d/m) ≠ 0 by rw [fac hm]; exact hsq.ne_zero))
    have ht' : t z m + t z (d/m) ≤ u := by
      unfold t at *
      rw [← add_div,← Real.log_mul hmp.ne' hkp.ne',← Nat.cast_mul,fac hm]
      exact ht
    have hv := tpos hz hmz
    simp only [R,g,mem_sigma,mem_filter,W,mem_sdiff,mem_Icc]
    refine ⟨⟨hk,by linarith⟩,⟨(Nat.mem_primeFactors.mp hm).1.pos,Nat.le_floor ((Real.log_le_iff_le_exp hmp).mp
      ((div_le_iff₀ hl).mp (show t z m ≤ u-t z (d/m) by linarith)))⟩,?_⟩
    intro a
    have := (Nat.le_floor_iff (show 0 ≤ z/2 by linarith)).mp a.2
    linarith
  have inj : Set.InjOn g ↑P := by
    rintro ⟨d,m⟩ ha ⟨e,n⟩ hb he
    simp only [g,Sigma.mk.injEq,heq_eq_eq] at he
    simp only [P,mem_coe,mem_sigma] at ha hb
    obtain ⟨h,rfl⟩ := he
    have : d = e := (fac ha.2).symm.trans ((congrArg (m * ·) h).trans (fac hb.2))
    rw [this]
  have eq : (∑ d ∈ S, t z d / (d:ℝ)) = ∑ x ∈ P.image g, F x := by
    unfold P at inj ⊢
    rw [sum_image inj, sum_sigma]
    refine sum_congr rfl fun d hd => ?_
    have logd : Real.log d = ∑ p ∈ d.primeFactors, Real.log p := by
      have hv : (∏ p ∈ d.primeFactors, (p:ℝ)) = d := by
        rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree (hs d hd).1]
      rw [← hv,Real.log_prod (fun p hp => by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero)]
    rw [t,logd,sumD,sumD]
    refine sum_congr rfl fun p hp => ?_
    simp only [F,g,vonMangoldt_apply_prime (Nat.mem_primeFactors.mp hp).1]
    have hc : (p:ℝ) * ((d/p:ℕ):ℝ) = d := by rw [← Nat.cast_mul,fac hp]
    rw [← hc]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  have hB : 0 ≤ B := by unfold B; positivity
  have hE := div_nonneg hB hl.le
  rw [eq]
  apply (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ =>
    div_nonneg (div_nonneg (div_nonneg vonMangoldt_nonneg (by positivity)) hl.le) (by positivity))).trans
  unfold R
  rw [sum_sigma,mul_sum,← sum_add_distrib]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun k => t z k ≤ u-1) K)
    (fun k _ _ => add_nonneg (div_nonneg (le_max_left _ _) (by positivity)) (mul_nonneg hE (by positivity))))
  refine sum_le_sum fun k hk => ?_
  have hv : 1 ≤ u-t z k := by linarith [(mem_filter.mp hk).2]
  simp only [← sumD]
  rw [← mul_div_assoc,mul_one,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (div_le_iff₀ hl).mpr
  apply (mass hz hv).trans
  rw [add_mul,div_mul_cancel₀ _ hl.ne']
  linarith [mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (u-1-t z k)) hl.le]
open Finset RHinge in
set_option maxHeartbeats 1200000 in
theorem predFirst : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 4 ≤ M ∧ ∀ N ≥ M,
    let L := Real.log (N:ℝ)
    let z := (N:ℝ) ^ (50/309:ℝ)
    let V : ℝ := 259/50
    let r := fun n : ℕ => n.primeFactors.card
    let t := fun n : ℕ => Real.log n / Real.log z
    let R : Finset ℕ := (Finset.Ico 2 N).filter (fun n : ℕ =>
      Squarefree n ∧ ∀ p : ℕ, p ∈ n.primeFactors → z ≤ (p:ℝ))
    let D : Finset ℕ := R.filter (fun d : ℕ => (d:ℝ)*z ≤ (N:ℝ))
    let A := fun j : ℕ => if j = 0 then ({1} : Finset ℕ) else
      D.filter (fun d => r d = j)
    (∀ d ∈ D, 1 ≤ r d ∧ r d ≤ 5 ∧ (r d:ℝ) ≤ t d ∧ t d ≤ V) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ 5 → ∀ u : ℝ, (j:ℝ) ≤ u → u ≤ V →
      (∑ d ∈ (A j).filter (fun d => t d ≤ u), t d/(d:ℝ)) ≤
      ε + ∑ e ∈ A (j-1), max 0 (u-1-t e)/(e:ℝ)) ∧
    (∑ d ∈ D, 1/(d:ℝ)) ≤ 8^6) := by
  classical
  intro ε hε
  let Z := max 2 (Real.exp (max B (B*8^6/ε)))
  have hZ : 2 ≤ Z := le_max_left _ _
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp (309/50 * Real.log Z))
  refine ⟨max 4 n,le_max_left _ _,?_⟩
  intro N hN L z V r T R D A
  obtain ⟨hN4,hnN⟩ := max_le_iff.mp hN
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hzr : Real.log z = (50/309:ℝ)*Real.log N := Real.log_rpow hNp _
  have hZz : Z ≤ z := by
    apply (Real.log_le_log_iff (by linarith : 0 < Z) (show 0 < z by unfold z; positivity)).mp
    rw [hzr]
    linarith [(Real.le_log_iff_exp_le hNp).mpr (hn.le.trans (Nat.cast_le.mpr hnN))]
  have hz : 2 ≤ z := hZ.trans hZz
  have hz0 : 0 < z := by linarith
  have hl := Real.log_pos (show 1 < z by linarith)
  obtain ⟨h1,h2⟩ := max_le_iff.mp ((Real.le_log_iff_exp_le hz0).mpr (max_le_iff.mp hZz).2)
  have hd : ∀ d ∈ D, z ≤ (d:ℝ) := by
    intro d h
    simp only [D,R,mem_filter,mem_Ico] at h
    have hd2 := h.1.1.1
    exact (h.1.2.2 d.minFac (Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩)).trans
      (by exact_mod_cast Nat.minFac_le (show 0 < d by omega))
  have hc : ∀ d ∈ D, ∀ k : ℕ, k ∣ d → k ≠ 1 → k ∈ D := by
    intro d h k hk hk1
    simp only [D,R,mem_filter,mem_Ico] at h ⊢
    have hd2 := h.1.1.1
    have kp := Nat.pos_of_dvd_of_pos hk (by omega)
    have kd := Nat.le_of_dvd (by omega) hk
    refine ⟨⟨⟨by omega, by omega⟩,h.1.2.1.squarefree_of_dvd hk,fun p hp => h.1.2.2 p ?_⟩,
      le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr kd) hz0.le) h.2⟩
    obtain ⟨a,b,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨a,b.trans hk,by omega⟩
  have hr : ∀ d ∈ D, 1 ≤ r d ∧ r d ≤ 5 ∧ (r d:ℝ) ≤ T d ∧ T d ≤ V := by
    intro d h
    have hdp := hz0.trans_le (hd d h)
    simp only [D,R,mem_filter,mem_Ico] at h
    have hu : T d ≤ V := by
      have hh := Real.log_le_log (mul_pos hdp hz0) h.2
      rw [Real.log_mul hdp.ne' hz0.ne'] at hh
      unfold V
      exact (div_le_iff₀ hl).mpr (by linarith)
    have ht : (r d:ℝ) ≤ T d := by
      apply (le_div_iff₀ hl).mpr
      have hv : (∏ p ∈ d.primeFactors, (p:ℝ)) = d := by
        rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree h.1.2.1]
      have logd : Real.log d = ∑ p ∈ d.primeFactors, Real.log p := by
        rw [← hv,Real.log_prod (fun p hp => by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero)]
      rw [logd]
      simpa [r] using (sum_le_sum (s:=d.primeFactors)
        (f:=fun _ : ℕ => Real.log z) (g:=fun p : ℕ => Real.log p) (fun p hp => Real.log_le_log hz0 (h.1.2.2 p hp)))
    refine ⟨card_pos.mpr (Nat.nonempty_primeFactors.mpr h.1.1.1),?_,ht,hu⟩
    have : (r d:ℝ) < 6 := lt_of_le_of_lt (ht.trans hu) (by unfold V;norm_num)
    exact Nat.le_of_lt_succ (by exact_mod_cast this)
  have hsum : (∑ d ∈ D, 1/(d:ℝ)) ≤ 8^6 := by
    have hb := bounded hz ((div_le_one hl).mpr h1) D hd hc 6 6 (by norm_num) le_rfl
    apply le_trans _ ((le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans hb)
    refine sum_le_sum fun d h => div_le_div_of_nonneg_right ?_ (by positivity)
    rw [if_pos (show t z d ≤ 6 from (hr d h).2.2.2.trans (by unfold V;norm_num))]
    exact tpos hz (hd d h)
  refine ⟨hr,?_,hsum⟩
  intro j hj _ u _ _
  have hA : (∑ k ∈ A (j-1), 1/(k:ℝ)) ≤ 8^6 := by
    unfold A
    split
    · norm_num
    · apply le_trans _ hsum
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have he : B/Real.log z*(∑ k ∈ A (j-1), 1/(k:ℝ)) ≤ ε := by
    apply (mul_le_mul_of_nonneg_left hA (div_nonneg (by unfold B;positivity) hl.le)).trans
    rw [div_mul_eq_mul_div,div_le_iff₀ hl,mul_comm ε]
    exact (div_le_iff₀ hε).mp h2
  rw [add_comm ε]
  apply le_trans _ (add_le_add le_rfl he)
  apply predRankStep hz
  intro d h
  have hj0 : j ≠ 0 := by omega
  simp only [A,if_neg hj0, mem_filter] at h
  obtain ⟨⟨hdD,hj'⟩,ht⟩ := h
  have hs := (mem_filter.mp (mem_filter.mp hdD).1).2
  refine ⟨hs.1,ht,fun p hp => ⟨hs.2 p hp,?_⟩⟩
  obtain ⟨hprime,hdiv,h0⟩ := Nat.mem_primeFactors.mp hp
  have fac : p * (d/p) = d := Nat.mul_div_cancel' hdiv
  have hq : d/p ≠ 0 := right_ne_zero_of_mul (show p*(d/p) ≠ 0 by rw [fac]; exact h0)
  have hrk : r (d/p) = j-1 := by
    have hh : (p*(d/p)).primeFactors.card = j := by rw [fac]; exact hj'
    rw [Nat.primeFactors_mul hprime.ne_zero hq,
      card_union_of_disjoint (Nat.coprime_of_squarefree_mul (show Squarefree (p*(d/p)) by rw [fac];exact hs.1)).disjoint_primeFactors,
      hprime.primeFactors,card_singleton] at hh
    unfold r
    omega
  unfold A
  split
  · rename_i hj1
    rw [mem_singleton]
    by_contra hn1
    have := (hr _ (hc d hdD _ (Nat.div_dvd_of_dvd hdiv) hn1)).1
    omega
  · rename_i hj1
    refine mem_filter.mpr ⟨hc d hdD _ (Nat.div_dvd_of_dvd hdiv) ?_,hrk⟩
    intro hn1
    rw [hn1] at hrk
    simp [r] at hrk
    omega

namespace RCoeff
open Asymptotics Filter Real
-- The decay step uses the MediumPNT bound from SynthWu2008ChenDoubleSieveConstant0836.
theorem psi_upper (hP : ∃ c > 0, (Chebyshev.psi - id) =O[atTop]
      fun (x : ℝ) ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)))
    (ε : ℝ) (he : 0 < ε) : ∃ Z : ℝ, 2 ≤ Z ∧ ∀ x : ℝ, Z ≤ x →
       Chebyshev.psi x ≤ (1+ε)*x := by
  obtain ⟨c,hc,hmedium⟩ := hP
  have hdecay :
      (fun x : ℝ => exp (-c * log x ^ ((1 : ℝ) / 10))) =o[atTop]
        (fun _ => (1 : ℝ)) := by
    simpa only [Real.rpow_zero, Function.comp_def] using
      (isLittleO_exp_neg_mul_rpow_atTop hc (0 : ℝ)).comp_tendsto
        ((tendsto_rpow_atTop (by norm_num : 0 < (1 : ℝ) / 10)).comp
          Real.tendsto_log_atTop)
  have hscale :
      (fun x : ℝ => x * exp (-c * log x ^ ((1 : ℝ) / 10))) =o[atTop]
        (id : ℝ → ℝ) := by
    convert! (isBigO_refl (id : ℝ → ℝ) atTop).mul_isLittleO hdecay using 1
    simp only [id_eq, mul_one]
    rfl
  have ht := (hmedium.trans_isLittleO hscale).bound he
  obtain ⟨b,hb⟩ := eventually_atTop.1 ht
  refine ⟨max b 2,le_max_right _ _,?_⟩
  intro x hx
  have xp : 0 ≤ x := by linarith [(le_max_right b 2).trans hx]
  have u := hb x ((le_max_left _ _).trans hx)
  simp only [Pi.sub_apply,id_eq,Real.norm_eq_abs,abs_of_nonneg xp] at u
  linarith [(abs_le.mp u).2]
end RCoeff
open Finset ArithmeticFunction
namespace PrecCount
set_option maxHeartbeats 1000000 in
theorem weighted {δ Z z : ℝ} (hpp : ∀ x : ℝ, Z ≤ x → Chebyshev.psi x ≤ (1+δ)*x)
    (N : ℕ) (hz : Z ≤ z) (J : Finset ℕ) (hj : ∀ j ∈ J, 2 ≤ j ∧ j ≤ 6) :
    let r := fun n : ℕ => n.primeFactors.card
    let R : Finset ℕ := (Finset.Ico 2 N).filter (fun n : ℕ =>
      Squarefree n ∧ ∀ p : ℕ, p ∈ n.primeFactors → z ≤ (p:ℝ))
    let D : Finset ℕ := R.filter (fun d : ℕ => (d:ℝ)*z ≤ (N:ℝ))
    (∑ n ∈ R.filter (fun n => r n ∈ J), Real.log n) ≤
    (1+δ)*(N:ℝ)*(∑ d ∈ D.filter (fun d => r d + 1 ∈ J), 1/(d:ℝ)) := by
  classical
  intro r R D
  let A := R.filter (fun n => r n ∈ J)
  let B := D.filter (fun d => r d + 1 ∈ J)
  let P := A.sigma (fun n => n.primeFactors)
  let Q := B.sigma (fun d => Icc 0 ⌊(N:ℝ)/d⌋₊)
  let g (x : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨x.1/x.2,x.2⟩
  let F (x : Σ _ : ℕ, ℕ) := vonMangoldt x.2
  have rev (x : Σ _ : ℕ, ℕ) (hx : x ∈ P) : (g x).1 * (g x).2 = x.1 :=
    Nat.div_mul_cancel (Nat.mem_primeFactors.mp (mem_sigma.mp hx).2).2.1
  have inj : Set.InjOn g ↑P := by
    intro x hx y hy h
    have e := rev x hx
    rw [h,rev y hy] at e
    have he := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) h
    change x.2 = y.2 at he
    exact Sigma.ext e.symm (heq_of_eq he)
  have sub : P.image g ⊆ Q := by
    intro x hx
    obtain ⟨⟨n,p⟩,a,rfl⟩ := mem_image.mp hx
    obtain ⟨b,c⟩ := mem_sigma.mp a
    change n ∈ A at b
    change p ∈ n.primeFactors at c
    obtain ⟨q,w⟩ := mem_filter.mp b
    obtain ⟨h,hs,hp⟩ := mem_filter.mp q
    obtain ⟨lo,hi⟩ := mem_Ico.mp h
    obtain ⟨pr,pd,nz⟩ := Nat.mem_primeFactors.mp c
    let d := n/p
    have eq : d*p = n := Nat.div_mul_cancel pd
    have dn : d ≠ 0 := left_ne_zero_of_mul (show d*p ≠ 0 by rw [eq]; exact nz)
    obtain ⟨cop,sq,_⟩ := Nat.squarefree_mul_iff.mp (show Squarefree (d*p) by rw [eq];exact hs)
    have pc : p ∉ d.primeFactors := fun m => (pr.coprime_iff_not_dvd.mp cop.symm) (Nat.mem_primeFactors.mp m).2.1
    have rank : r n = r d + 1 := by
      unfold r
      rw [←eq,cop.primeFactors_mul,pr.primeFactors,union_comm,singleton_union,card_insert_of_notMem pc]
    have d2 : 2 ≤ d := by
      have h1 : d ≠ 1 := by
        intro h1
        have small := (hj _ w).1
        have rr : r d = 0 := by simp [r,h1]
        rw [rank,rr] at small
        norm_num at small
      exact Nat.succ_le_of_lt ((Nat.one_le_iff_ne_zero.mpr dn).lt_of_ne (Ne.symm h1))
    have dv : d ∣ n := ⟨p,eq.symm⟩
    have dr : d ∈ R := mem_filter.mpr ⟨mem_Ico.mpr ⟨d2,lt_of_le_of_lt (Nat.le_of_dvd (by omega) dv) hi⟩,
      sq,fun l hl => hp l (Nat.primeFactors_mono dv nz hl)⟩
    have cost : (d:ℝ)*p ≤ N := by exact_mod_cast eq.le.trans hi.le
    have db : d ∈ B := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨dr,(mul_le_mul_of_nonneg_left (hp p c) (Nat.cast_nonneg d)).trans cost⟩,?_⟩
      rw [←rank];exact w
    change (Sigma.mk d p : Σ _ : ℕ, ℕ) ∈ Q
    exact mem_sigma.mpr ⟨db,mem_Icc.mpr ⟨Nat.zero_le _,Nat.le_floor
      ((le_div_iff₀ (by positivity : 0 < (d:ℝ))).mpr (by rw [mul_comm];exact cost))⟩⟩
  have eq : (∑ n ∈ A, Real.log n) = ∑ x ∈ P.image g, F x := by
    rw [sum_image inj]
    unfold P
    rw [sum_sigma]
    refine sum_congr rfl fun n hn => ?_
    have sq := (mem_filter.mp (mem_filter.mp hn).1).2.1
    have hprod : ∏ p ∈ n.primeFactors, (p:ℝ) = (n:ℝ) := by rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree sq]
    rw [←hprod, Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero)]
    exact sum_congr rfl fun p hp => (vonMangoldt_apply_prime (Nat.mem_primeFactors.mp hp).1).symm
  refine eq.le.trans ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg)).trans ?_)
  unfold Q
  rw [sum_sigma,mul_sum]
  apply sum_le_sum
  intro d hd
  have c := (mem_filter.mp (mem_filter.mp hd).1).2
  have h := (mem_Ico.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hd).1).1).1).1
  have pos : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hp := hpp ((N:ℝ)/d) (hz.trans ((le_div_iff₀ pos).mpr (by rw [mul_comm];exact c)))
  rw [Chebyshev.psi_eq_sum_Icc] at hp
  rw [show (1+δ)*(N:ℝ)*(1/d:ℝ) = (1+δ)*((N:ℝ)/d) by ring]
  exact hp
end PrecCount
namespace PrecCount
open Filter
theorem small (δ : ℝ) (hd : 0 < δ) : ∀ᶠ n : ℕ in atTop,
    Real.log n * (n:ℝ)^(1-δ) ≤ δ * n := by
  have v := (isLittleO_log_rpow_rpow_atTop 1 hd).bound hd
  filter_upwards [tendsto_natCast_atTop_atTop.eventually v, eventually_ge_atTop 2] with n h hn
  have nx : 1 < (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have lp := Real.log_pos nx
  simp only [Real.norm_eq_abs,Real.rpow_one,abs_of_pos lp,abs_of_pos (Real.rpow_pos_of_pos np δ)] at h
  have u := mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos np (1-δ)).le
  rw [mul_assoc,← Real.rpow_add np,show δ + (1-δ) = 1 by ring,Real.rpow_one] at u
  exact u
set_option maxHeartbeats 600000 in
theorem count {δ ε W : ℝ} (hd : 0 < δ) (hm : δ ≤ 1/4) (he : 1000000*δ ≤ ε)
    {N : ℕ} (hN : 4 ≤ N) (hs : Real.log N * (N:ℝ)^(1-δ) ≤ δ * N)
    (A : Finset ℕ) (hw : W ≤ 8^6)
    (h : (∑ n ∈ A, Real.log n) ≤ (1+δ)*(N:ℝ)*W) :
    Real.log N/(N:ℝ) * (A.card:ℝ) ≤ ε + W := by
  have nx : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have np : 0 < (N:ℝ) := by linarith
  have lp := Real.log_pos nx
  let T := (N:ℝ)^(1-δ)
  let S := A.filter (fun n : ℕ => T ≤ (n:ℝ))
  have card : (A.card:ℝ) ≤ S.card + 2*T := by
    have sub : A ⊆ S ∪ range (⌊T⌋₊+1) := by
      intro n hn
      by_cases m : T ≤ (n:ℝ)
      · exact mem_union_left _ (mem_filter.mpr ⟨hn,m⟩)
      exact mem_union_right _ (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (le_of_not_ge m))))
    have b := (card_le_card sub).trans (card_union_le _ _)
    rw [card_range] at b
    have t1 : 1 ≤ T := Real.one_le_rpow nx.le (by linarith)
    have u : (A.card:ℝ) ≤ S.card + ((⌊T⌋₊:ℝ)+1) := by exact_mod_cast b
    linarith [Nat.floor_le (show 0 ≤ T by linarith)]
  have wt : S.card * ((1-δ)*Real.log N) ≤ (1+δ)*(N:ℝ)*W := by
    rw [← Real.log_rpow np,← nsmul_eq_mul,← Finset.sum_const]
    refine (sum_le_sum (s:=S) (g:=fun n : ℕ => Real.log n) ?_).trans ?_
    · exact fun _ hn => Real.log_le_log (Real.rpow_pos_of_pos np _) (mem_filter.mp hn).2
    · refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ A) ?_) h
      intro n _ _
      rcases Nat.eq_zero_or_pos n with rfl|hn
      · simp
      · exact Real.log_nonneg (by exact_mod_cast hn)
  have w := mul_le_mul_of_nonneg_right card (show 0 ≤ (1-δ)*Real.log N from mul_nonneg (by linarith) lp.le)
  change Real.log N * T ≤ δ * N at hs
  have key : (1-δ) * (Real.log N * A.card) ≤ (1-δ) * ((ε + W)*N) := by
    have e : 0 ≤ ε := by linarith
    have a : 0 ≤ δ * Real.log N * T := mul_nonneg (mul_nonneg hd.le lp.le) (Real.rpow_pos_of_pos np _).le
    have b : 2*δ*W + 2*δ ≤ (1-δ)*ε := by
      linarith only [mul_le_mul_of_nonneg_left hw hd.le,he,mul_le_mul_of_nonneg_right hm e,hd]
    linarith only [wt,w,hs,a,mul_le_mul_of_nonneg_right b np.le]
  rw [div_mul_eq_mul_div, div_le_iff₀ np]
  exact le_of_mul_le_mul_left key (by linarith)
end PrecCount
open Filter

theorem Conjectures.Goldbach.RoughPredecessorMomentsByRankAndSquarefreeCounts : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 4 ≤ M ∧ ∀ N ≥ M,
    let L := Real.log (N:ℝ)
    let z := (N:ℝ) ^ (50/309:ℝ)
    let V : ℝ := 259/50
    let r := fun n : ℕ => n.primeFactors.card
    let t := fun n : ℕ => Real.log n / Real.log z
    let R : Finset ℕ := (Finset.Ico 2 N).filter (fun n : ℕ =>
      Squarefree n ∧ ∀ p : ℕ, p ∈ n.primeFactors → z ≤ (p:ℝ))
    let D : Finset ℕ := R.filter (fun d : ℕ => (d:ℝ)*z ≤ (N:ℝ))
    let A := fun j : ℕ => if j = 0 then ({1} : Finset ℕ) else
      D.filter (fun d => r d = j)
    (∀ d ∈ D, 1 ≤ r d ∧ r d ≤ 5 ∧ (r d:ℝ) ≤ t d ∧ t d ≤ V) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ 5 → ∀ u : ℝ, (j:ℝ) ≤ u → u ≤ V →
      (∑ d ∈ (A j).filter (fun d => t d ≤ u), t d/(d:ℝ)) ≤
      ε + ∑ e ∈ A (j-1), max 0 (u-1-t e)/(e:ℝ)) ∧
    ∀ J : Finset ℕ, (∀ j ∈ J, 2 ≤ j ∧ j ≤ 6) →
      L/(N:ℝ) * ((R.filter (fun n => r n ∈ J)).card:ℝ) ≤
      ε + ∑ d ∈ D.filter (fun d => r d + 1 ∈ J), 1/(d:ℝ)) := by
  classical
  intro ε he
  let δ : ℝ := min (ε/1000000) (1/4)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hm : δ ≤ 1/4 := min_le_right _ _
  have hε : 1000000*δ ≤ ε := by linarith [show δ ≤ ε/1000000 from min_le_left _ _]
  obtain ⟨M,hM,hfirst⟩ := predFirst ε he
  obtain ⟨Z,hZ,hpp⟩ := RCoeff.psi_upper MediumPNT δ hd
  have zlim := (tendsto_rpow_atTop (show (0:ℝ) < 50/309 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K,hk⟩ := Filter.eventually_atTop.1 ((PrecCount.small δ hd).and (zlim.eventually (Filter.eventually_ge_atTop Z)))
  refine ⟨max M K,hM.trans (le_max_left _ _),?_⟩
  intro N hn L z V r t R D A
  have nM := (le_max_left M K).trans hn
  obtain ⟨a,b,c⟩ := hfirst N nM
  obtain ⟨hs,hz⟩ := hk N ((le_max_right M K).trans hn)
  change Z ≤ z at hz
  refine ⟨a,b,?_⟩
  intro J hj
  refine PrecCount.count hd hm hε (hM.trans nM) hs _ ?_ (PrecCount.weighted hpp N hz J hj)
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ D)
    (fun d _ _ => by positivity)) c
