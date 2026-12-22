import Mathlib
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.PntMediumSecond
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
theorem estimate (ε Z : ℝ) (hpp : ∀ x : ℝ, Z ≤ x → Chebyshev.psi x ≤ (1+ε)*x)
    (N : ℕ) (z : ℝ) (hz : Z ≤ z) :
    let R : Finset ℕ := (Finset.Ico 2 N).filter (fun n : ℕ => ∀ p : ℕ, p ∈ n.primeFactors → z ≤ (p:ℝ))
    let D : Finset ℕ := R.filter (fun d : ℕ => (d:ℝ) * z ≤ (N:ℝ))
    (∑ n ∈ R, (Real.log n - ArithmeticFunction.vonMangoldt n)) ≤
    (1+ε)*(N:ℝ)*(∑ d ∈ D, 1/(d:ℝ)) := by
  classical
  intro R D

  let P := (D ×ˢ R).filter (fun x => x.1*x.2 < N)
  let w (x : ℕ × ℕ) := ArithmeticFunction.vonMangoldt x.2
  have rough {n : ℕ} (hn : n ∈ R) := (Finset.mem_filter.mp hn).2
  have bounds {n : ℕ} (hn : n ∈ R) := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
  have down {n d : ℕ} (hn : n ∈ R) (hd : d ∣ n) (h : 2 ≤ d) : d ∈ R := by
    have b := bounds hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h,lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd) b.2⟩,?_⟩
    intro p hp
    obtain ⟨u,v,_⟩ := Nat.mem_primeFactors.mp hp
    exact rough hn p (u.mem_primeFactors (v.trans hd) (by omega))
  have maps (x : ℕ × ℕ) (hx : x ∈ P) : x.1*x.2 ∈ R := by
    obtain ⟨m,l⟩ := Finset.mem_filter.mp hx
    obtain ⟨u,v⟩ := Finset.mem_product.mp m
    have t := (Finset.mem_filter.mp u).1
    have i := (bounds t).1
    have j := (bounds v).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨i.trans (Nat.le_mul_of_pos_right _ (by omega)),l⟩,?_⟩
    intro p hp
    obtain ⟨q,e,_⟩ := Nat.mem_primeFactors.mp hp
    rcases q.dvd_mul.mp e with g|g
    · exact rough t p (q.mem_primeFactors g (by omega))
    · exact rough v p (q.mem_primeFactors g (by omega))
  have first : (∑ n ∈ R, (Real.log n - ArithmeticFunction.vonMangoldt n)) = ∑ x ∈ P, w x := by
    rw [← Finset.sum_fiberwise_of_maps_to (g:=fun x : ℕ × ℕ => x.1*x.2) maps w]
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨b,l⟩ := bounds hn
    have nn : n ≠ 0 := by omega
    have eq : (∑ x ∈ P.filter (fun x => x.1*x.2=n), w x) =
        ∑ x ∈ n.divisorsAntidiagonal.erase (1,n), w x := by
      apply Finset.sum_subset
      · intro x hx
        obtain ⟨m,e⟩ := Finset.mem_filter.mp hx
        have h := (bounds (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp m).1).1).1).1
        exact Finset.mem_erase.mpr ⟨fun g => by rw [g] at h; exact (by decide : ¬ 2 ≤ (1 : ℕ)) h,Nat.mem_divisorsAntidiagonal.mpr ⟨e,nn⟩⟩
      intro x hx notin
      obtain ⟨ne,hm⟩ := Finset.mem_erase.mp hx
      have h := (Nat.mem_divisorsAntidiagonal.mp hm).1
      have nz : x.1 ≠ 0 ∧ x.2 ≠ 0 := mul_ne_zero_iff.mp (show x.1*x.2 ≠ 0 by rw [h]; exact nn)
      by_cases v : x.2 = 1
      · simp [w,v]
      have u : x.1 ≠ 1 := by
        intro g
        apply ne
        exact Prod.ext g (by simpa [g] using h)
      have hd := down hn (show x.1 ∣ n from ⟨x.2,h.symm⟩) (by omega)
      have hk := down hn (show x.2 ∣ n from ⟨x.1,by rw [mul_comm,h]⟩) (by omega)
      obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd v
      have zp := rough hk p (hp.mem_primeFactors pd nz.2)
      have zk : z ≤ (x.2 : ℝ) := zp.trans (by exact_mod_cast Nat.le_of_dvd (by omega) pd)
      have cost : (x.1 : ℝ)*z ≤ N := by
        refine (mul_le_mul_of_nonneg_left zk (Nat.cast_nonneg _)).trans ?_
        exact_mod_cast h.le.trans l.le
      exact (notin (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hd,cost⟩,hk⟩,h.trans_lt l⟩,h⟩)).elim
    have tot : (∑ x ∈ n.divisorsAntidiagonal, w x) = Real.log n := by
      rw [← ArithmeticFunction.log_apply,← ArithmeticFunction.zeta_mul_vonMangoldt, ArithmeticFunction.mul_apply]
      apply Finset.sum_congr rfl
      intro x hx
      have h := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have nz : x.1 ≠ 0 := (mul_ne_zero_iff.mp (show x.1*x.2 ≠ 0 by rw [h]; exact nn)).1
      simp [w,nz,ArithmeticFunction.zeta_apply]
    rw [eq,Finset.sum_erase_eq_sub (Nat.mem_divisorsAntidiagonal.mpr (show (1,n).1*(1,n).2=n ∧ n≠0 from ⟨one_mul _,nn⟩)),tot]
  rw [first,Finset.mul_sum]
  unfold P
  rw [Finset.sum_filter (fun x : ℕ × ℕ => x.1*x.2 < N) w,Finset.sum_product]
  apply Finset.sum_le_sum
  intro d hd
  have b := (bounds (Finset.mem_filter.mp hd).1).1
  have pos : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hzd : z ≤ (N:ℝ)/d := (le_div_iff₀ pos).mpr (by rw [mul_comm];exact (Finset.mem_filter.mp hd).2)
  have hp := hpp _ (hz.trans hzd)
  rw [Chebyshev.psi_eq_sum_Icc] at hp
  rw [show (1+ε)*(N:ℝ)*(1/d:ℝ) = (1+ε)*((N:ℝ)/d) by ring]
  refine le_trans ?_ hp
  change (∑ k ∈ R, if d*k<N then ArithmeticFunction.vonMangoldt k else 0) ≤ _
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    refine Finset.mem_Icc.mpr ⟨Nat.zero_le _,Nat.le_floor ?_⟩
    rw [le_div_iff₀ pos,mul_comm]
    exact_mod_cast (Finset.mem_filter.mp hk).2.le
  · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
end RCoeff

theorem RCoeff.lift (R D : Finset ℕ) (N : ℕ) (B ε : ℝ)
    (co : (∑ n ∈ R, (Real.log n - ArithmeticFunction.vonMangoldt n)) ≤
        (1+ε)*(N:ℝ)*(∑ d ∈ D, 1/(d:ℝ)))
    (base : B ≤ ∑ n ∈ R, (Real.log n - ArithmeticFunction.vonMangoldt n) *
        (if (N-n).Prime then (1:ℝ) else 0))
    (c : ℝ) (hc : 0 ≤ c) :
    B ≤ (∑ n ∈ R, (Real.log n - ArithmeticFunction.vonMangoldt n) *
            ((if (N-n).Prime then (1:ℝ) else 0)-c)) +
        (1+ε)*c*(N:ℝ)*(∑ d ∈ D, 1/(d:ℝ)) := by
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  rw [Finset.sum_sub_distrib] at co
  linarith only [base,mul_le_mul_of_nonneg_right co hc]

open Finset ArithmeticFunction in
theorem RCoeff.nonprime (N : ℕ) (A : Finset ℕ) (hN : 4 ≤ N)
    (hA : ∀ n ∈ A, n < N ∧ (N-n).Prime) :
    (∑ n ∈ A, ArithmeticFunction.vonMangoldt n) ≤
      ((((Finset.range N).filter (fun p => p.Prime ∧ (N-p).Prime)).card:ℝ))*Real.log N +
        2*Real.sqrt N*Real.log N := by
  rw [← sum_filter_add_sum_filter_not A Nat.Prime]
  apply add_le_add
  · let S := (range N).filter (fun p => p.Prime ∧ (N-p).Prime)
    have hs : A.filter Nat.Prime ⊆ S := by
      intro n hn
      obtain ⟨hn,hp⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_range.mpr (hA n hn).1,hp,(hA n hn).2⟩
    calc
      _ ≤ ∑ n ∈ S, Λ n := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => vonMangoldt_nonneg)
      _ ≤ ∑ _ ∈ S, Real.log N := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨h,hp,_⟩ := mem_filter.mp hn
        rw [vonMangoldt_apply_prime hp]
        exact Real.log_le_log (by exact_mod_cast hp.pos) (Nat.cast_le.mpr (mem_range.mp h).le)
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  · have hb := (abs_le.mp (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log
        (show 1 ≤ (N:ℝ) by exact_mod_cast (show 1 ≤ N by omega)))).2
    rw [Chebyshev.psi_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast,
      ← sum_filter_add_sum_filter_not (Icc 0 N) Nat.Prime] at hb
    have he : (∑ n ∈ (Icc 0 N).filter Nat.Prime, Λ n) =
        ∑ n ∈ (Icc 0 N).filter Nat.Prime, Real.log n :=
      sum_congr rfl fun n hn => vonMangoldt_apply_prime (mem_filter.mp hn).2
    rw [he,add_sub_cancel_left] at hb
    apply le_trans _ hb
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
    intro n hn
    obtain ⟨h,hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,(hA n h).1.le⟩,hp⟩

open scoped Classical in
theorem RCoeff.transfer (N : ℕ) (z T : ℝ) (hN : 4 ≤ N) (hT : 2 ≤ T) (hz : z ≤ T) (hev : Even N) :
    let S : Finset ℕ :=
      (((Finset.range (N+1)).filter Nat.Prime).image (fun p => N - p)).filter
        (fun a : ℕ => ∀ q ∈ (Finset.range ⌈z⌉₊).filter
          (fun q : ℕ => q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N), ¬ q ∣ a)
    let R : Finset ℕ := (Finset.Ico 2 N).filter (fun n : ℕ => ∀ p : ℕ, p ∈ n.primeFactors → z ≤ (p:ℝ))
    let G := (((Finset.range N).filter (fun p => p.Prime ∧ (N-p).Prime)).card:ℝ)
    ((S.card:ℝ) - 2*(T+1))*Real.log T - G*Real.log N - 2*Real.sqrt N*Real.log N ≤
      ∑ n ∈ R, (Real.log n - ArithmeticFunction.vonMangoldt n) * (if (N-n).Prime then (1:ℝ) else 0) := by
  classical
  intro S R G
  let A := S.filter (fun n : ℕ => T ≤ (n:ℝ) ∧ T ≤ ((N-n:ℕ):ℝ))
  let B := Finset.range (⌊T⌋₊+1)
  have sp (n : ℕ) (h : n ∈ S) : n < N ∧ (N-n).Prime := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
    obtain ⟨i,j⟩ := Finset.mem_filter.mp hp
    have l := Finset.mem_range.mp i
    have m := j.two_le
    rw [Nat.sub_sub_self (by omega : p ≤ N)]
    exact ⟨by omega,j⟩
  have ap (n : ℕ) (h : n ∈ A) : n < N ∧ (N-n).Prime := sp n (Finset.mem_filter.mp h).1
  have card : (S.card:ℝ) - 2*(T+1) ≤ A.card := by
    have sub : S ⊆ A ∪ (B ∪ B.image (fun p : ℕ => N-p)) := by
      intro n hn
      by_cases m : T ≤ (n:ℝ)
      · by_cases k : T ≤ ((N-n:ℕ):ℝ)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn,m,k⟩)
        refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨N-n,?_,Nat.sub_sub_self (sp n hn).1.le⟩))
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (le_of_not_ge k)))
      exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (le_of_not_ge m)))))
    have h := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (add_le_add le_rfl ((Finset.card_union_le _ _).trans (add_le_add le_rfl Finset.card_image_le))))
    have b : (B.card:ℝ) ≤ T + 1 := by
      unfold B
      rw [Finset.card_range,Nat.cast_add,Nat.cast_one]
      exact add_le_add (Nat.floor_le (by linarith : 0 ≤ T)) le_rfl
    have u : (S.card:ℝ) ≤ (A.card:ℝ) + (B.card+B.card:ℝ) := by exact_mod_cast h
    linarith
  have sub : A ⊆ R := by
    intro n hn
    obtain ⟨s,a,b⟩ := Finset.mem_filter.mp hn
    have d := sp n s
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by exact_mod_cast hT.trans a,d.1⟩,?_⟩
    intro q hq
    by_contra! h
    obtain ⟨u,v,_⟩ := Nat.mem_primeFactors.mp hq
    have nd : ¬q ∣ N := by
      intro e
      have t : q = N-n := (Nat.dvd_prime d.2).mp (Nat.dvd_sub e v) |>.resolve_left u.ne_one
      rw [t] at h
      exact (not_lt_of_ge (hz.trans b)) h
    have nq : q ≠ 2 := by
      intro e
      exact nd (e.symm ▸ even_iff_two_dvd.mp hev)
    refine (Finset.mem_filter.mp s).2 q ?_ v
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr h),u,nq,u.coprime_iff_not_dvd.mpr nd⟩
  have np := RCoeff.nonprime N A hN ap
  have wt : ((S.card:ℝ) - 2*(T+1))*Real.log T ≤ ∑ n ∈ A, Real.log n := by
    refine (mul_le_mul_of_nonneg_right card (Real.log_nonneg (by linarith))).trans ?_
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun n hn => Real.log_le_log (by linarith) (Finset.mem_filter.mp hn).2.1
  let F := fun n : ℕ => (Real.log n - ArithmeticFunction.vonMangoldt n) * (if (N-n).Prime then (1:ℝ) else 0)
  have lower : ∑ n ∈ A, F n ≤ ∑ n ∈ R, F n := by
    apply Finset.sum_le_sum_of_subset_of_nonneg sub
    intro n _ _
    exact mul_nonneg (sub_nonneg.mpr ArithmeticFunction.vonMangoldt_le_log) (by split <;> norm_num)
  have ee : ∑ n ∈ A, F n = (∑ n ∈ A, Real.log n) - ∑ n ∈ A, ArithmeticFunction.vonMangoldt n := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    simp [F,(ap n hn).2]
  rw [ee] at lower
  refine le_trans ?_ lower
  change (∑ n ∈ A, ArithmeticFunction.vonMangoldt n) ≤ G*Real.log N + 2*Real.sqrt N*Real.log N at np
  linarith only [wt,np]

private theorem ybound : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 4 ≤ N →
    C * (N:ℝ) / Real.log (N:ℝ)^2 ≤
    2 * (∏' p : Nat.Primes, if 2 < p.1 then
      1-1/((p.1:ℝ)-1)^2 else 1) *
      (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)) *
      (N:ℝ)/Real.log (N:ℝ)^2 := by
  let f : Nat.Primes → ℝ := fun p => if 2 < p.1 then 1/((p.1:ℝ)-1)^2 else 0
  have hi : Function.Injective (fun p : Nat.Primes => p.val - 1) := by
    intro p q h
    have hp := p.property.two_le
    have hq := q.property.two_le
    apply Subtype.ext
    change p.val - 1 = q.val - 1 at h
    omega
  have hs : Summable f := by
    have h := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).comp_injective hi
    refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) h
    · unfold f
      split <;> positivity
    · change f p ≤ 1 / (((p.val - 1 : ℕ) : ℝ)^2)
      rw [Nat.cast_sub p.property.one_le, Nat.cast_one]
      unfold f
      split <;> first | exact le_rfl | positivity
  have hp (p : Nat.Primes) : 0 < 1 + (-f p) := by
    unfold f
    split
    · rename_i h
      have h' : (2:ℝ) < p.val := by exact_mod_cast h
      have hd : 1 < ((p.val:ℝ)-1)^2 := by nlinarith
      have hv : 1/((p.val:ℝ)-1)^2 < 1 := (div_lt_one (by linarith)).mpr hd
      linarith
    · norm_num
  have ht : 0 < (∏' p : Nat.Primes, if 2 < p.1 then 1-1/((p.1:ℝ)-1)^2 else 1) := by
    have ht' : 0 < ∏' p : Nat.Primes, (1 + (-f p)) := by
      rw [← Real.rexp_tsum_eq_tprod hp (Real.summable_log_one_add_of_summable hs.neg)]
      exact Real.exp_pos _
    convert ht' using 1
    apply tprod_congr
    intro p
    unfold f
    split <;> simp [sub_eq_add_neg]
  refine ⟨2 * _, mul_pos (by norm_num) ht, ?_⟩
  intro N _
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply le_mul_of_one_le_right (mul_pos (by norm_num) ht).le
  apply Finset.one_le_prod₀
  intro p h
  have h' : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp h).2
  exact (one_le_div (by linarith)).mpr (by linarith)


open Filter
private theorem loss (C δ : ℝ) (hc : 0 < C) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 6 * (n:ℝ)^(1-δ) ≤ δ * (C*n/(Real.log n)^2) := by
  have v := (isLittleO_log_rpow_rpow_atTop 2 hd).bound (show 0 < δ*C/6 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually v, eventually_ge_atTop 2] with n h hn
  have nx : 1 < (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have lp := Real.log_pos nx
  simp only [Real.norm_eq_abs,Real.rpow_two,abs_of_pos (sq_pos_of_pos lp),
    abs_of_pos (Real.rpow_pos_of_pos np δ)] at h
  have u := mul_le_mul_of_nonneg_left h (Real.rpow_pos_of_pos np (1-δ)).le
  have e : (n:ℝ)^(1-δ)*(n:ℝ)^δ = n := by
    rw [← Real.rpow_add np,sub_add_cancel,Real.rpow_one]
  rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos lp)]
  linarith only [u,congrArg (fun x : ℝ => δ*C*x) e]
private theorem reflect (x δ ε Y S G : ℝ) (nx : 1 < x)
    (hd : 0 < δ) (hd' : δ ≤ 1/4) (he : 8*δ ≤ ε) (hy : 0 < Y)
    (hl : 6*x^(1-δ) ≤ δ*Y)
    (hs : (6533916/1000000 - δ)*(Y/2) ≤ S) :
    ((3266958/1000000-ε)*Y-G)*Real.log x ≤
    (S-2*(x^(1-δ)+1))*Real.log (x^(1-δ)) - G*Real.log x - 2*Real.sqrt x*Real.log x := by
  have hT := Real.one_le_rpow nx.le (show 0 ≤ 1-δ by linarith)
  have hr : Real.sqrt x ≤ x^(1-δ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le nx.le (by linarith)
  rw [Real.log_rpow (by linarith : 0 < x)]
  have t : (3266958/1000000-ε)*Y-G ≤ (S-2*(x^(1-δ)+1))*(1-δ)-G-2*Real.sqrt x := by
    linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ 1-δ by linarith),
      mul_le_mul_of_nonneg_right he hy.le, mul_nonneg hd.le hy.le,
      mul_nonneg (sq_nonneg δ) hy.le, mul_nonneg hd.le (show 0 ≤ x^(1-δ)+1 by linarith),
      hl,hT,hr]
  linarith only [mul_le_mul_of_nonneg_right t (Real.log_pos nx).le]

theorem Conjectures.Goldbach.RoughSiftedPrimeReflectionWithUniformSubtraction : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    let L := Real.log (N:ℝ)
    let Y := 2 * (∏' p : Nat.Primes, if 2 < p.1 then
      1-1/((p.1:ℝ)-1)^2 else 1) *
      (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)) *
      (N:ℝ)/L^2
    let z := (N:ℝ) ^ (50/309:ℝ)
    let R : Finset ℕ := (Finset.Ico 2 N).filter (fun n : ℕ => ∀ p : ℕ, p ∈ n.primeFactors → z ≤ (p:ℝ))
    let D : Finset ℕ := R.filter (fun d : ℕ => (d:ℝ) * z ≤ (N:ℝ))
    let G := (((Finset.range N).filter (fun p => p.Prime ∧ (N-p).Prime)).card:ℝ)
    0 < Y ∧ ∀ c : ℝ, 0 ≤ c →
      ((3266958/1000000 - ε)*Y - G)*L ≤
        (∑ n ∈ R, (Real.log n - ArithmeticFunction.vonMangoldt n) *
            ((if (N-n).Prime then (1:ℝ) else 0)-c)) +
        (1+ε)*c*(N:ℝ)*(∑ d ∈ D, 1/(d:ℝ))) := by
  classical
  intro ε he
  let δ : ℝ := min (ε/8) (1/4)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd' : δ ≤ 1/4 := min_le_right _ _
  have hed : 8*δ ≤ ε := by linarith [show δ ≤ ε/8 from min_le_left _ _]
  obtain ⟨C,hc,hY⟩ := ybound
  obtain ⟨Z,hZ,hpp⟩ := RCoeff.psi_upper MediumPNT ε he
  obtain ⟨M,hm,hs⟩ := Conjectures.Goldbach.WeakChenLi2026S2SieveLower δ hd
  have zlim := (tendsto_rpow_atTop (show (0:ℝ) < 50/309 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K,hk⟩ := eventually_atTop.1 ((loss C δ hc hd).and (zlim.eventually (eventually_ge_atTop Z)))
  refine ⟨max M K,hm.trans (le_max_left _ _),?_⟩
  intro N hn hev L Y z R D G
  have hN := hm.trans ((le_max_left M K).trans hn)
  have nx : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hy : C*N/L^2 ≤ Y := hY N hN
  have yp : 0 < Y := lt_of_lt_of_le (by unfold L;have := Real.log_pos nx;positivity) hy
  obtain ⟨hsmall,hz⟩ := hk N ((le_max_right M K).trans hn)
  change Z ≤ z at hz
  have ht : z ≤ (N:ℝ)^(1-δ) := Real.rpow_le_rpow_of_exponent_le nx.le (by linarith : (50:ℝ)/309 ≤ 1-δ)
  refine ⟨yp,fun c hcc => RCoeff.lift R D N _ ε (RCoeff.estimate ε Z hpp N z hz) ?_ c hcc⟩
  apply le_trans _ (RCoeff.transfer N z _ hN (hZ.trans (hz.trans ht)) ht hev)
  apply reflect _ δ _ _ _ _ nx hd hd' hed yp (hsmall.trans (mul_le_mul_of_nonneg_left hy hd.le))
  apply le_trans _ (hs N ((le_max_left M K).trans hn) hev)
  apply le_of_eq
  unfold Y L
  ring
