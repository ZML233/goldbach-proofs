import Mathlib
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower
open Finset
set_option maxHeartbeats 1600000 in
theorem rankBound {N n : ℕ} (hn : n ∈ Finset.Ico 2 N) (hs : Squarefree n)
    (hu : ∀ p ∈ n.primeFactors, (N:ℝ)^(50/309:ℝ) ≤ (p:ℝ)) :
    n.Prime ∨ (2 ≤ n.primeFactors.card ∧ n.primeFactors.card ≤ 6) := by
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hn
  have eq := Nat.prod_primeFactors_of_squarefree hs
  by_cases pr : n.Prime
  · exact .inl pr
  right
  constructor
  · by_contra! lt
    have pos : 0 < n.primeFactors.card := by
      apply Finset.card_pos.mpr
      exact ⟨n.minFac,Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by omega⟩⟩
    obtain ⟨p,ep⟩ := Finset.card_eq_one.mp (show n.primeFactors.card = 1 by omega)
    have pp := (Nat.mem_primeFactors.mp (show p ∈ n.primeFactors by simp [ep])).1
    rw [ep,Finset.prod_singleton] at eq
    exact pr (eq ▸ pp)
  · by_contra! lt
    have lb : ((N:ℝ)^(50/309:ℝ))^n.primeFactors.card ≤ (n:ℝ) := by
      have w := Finset.prod_le_prod₀ (s := n.primeFactors)
        (f := fun _ => (N:ℝ)^(50/309:ℝ)) (g := fun p : ℕ => (p:ℝ)) (fun _ _ => by positivity) hu
      rw [Finset.prod_const,← Nat.cast_prod,eq] at w
      exact w
    rw [← Real.rpow_mul_natCast (by positivity)] at lb
    have hN : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hd : (7:ℝ) ≤ n.primeFactors.card := by exact_mod_cast (show 7 ≤ n.primeFactors.card by omega)
    have low := Real.rpow_le_rpow_of_exponent_le hN
      (show (1:ℝ) ≤ 50/309 * n.primeFactors.card by linarith)
    rw [Real.rpow_one] at low
    exact (not_le_of_gt (show (n:ℝ)<N by exact_mod_cast hi)) (low.trans lb)
set_option maxHeartbeats 1600000 in
open Finset in
theorem sqBound (N : ℕ) (z : ℝ) (hz : 2 ≤ z) :
    (((Finset.Ico 2 N).filter (fun n : ℕ =>
      ¬ Squarefree n ∧ ∀ p ∈ n.primeFactors, z ≤ (p:ℝ))).card : ℝ) ≤ 2 * (N:ℝ) / z := by
  classical
  let a := ⌈z⌉₊
  let b := max a N
  let P := Ico a b
  let R := fun p : ℕ => (Icc 1 (N/(p*p))).image (fun k => p*p*k)
  have sub : ((Ico 2 N).filter (fun n : ℕ =>
      ¬ Squarefree n ∧ ∀ p ∈ n.primeFactors, z ≤ (p:ℝ))) ⊆ P.biUnion R := by
    intro n hn
    obtain ⟨hi,hns,hr⟩ := mem_filter.mp hn
    obtain ⟨hn2,hnN⟩ := mem_Ico.mp hi
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨p,hp,hpp⟩ := hns
    have hd : p ∣ n := dvd_trans (dvd_mul_right p p) hpp
    have hpn := Nat.le_of_dvd (by omega : 0 < n) hd
    have hpa : a ≤ p := Nat.ceil_le.mpr (hr p (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))
    refine mem_biUnion.mpr ⟨p,mem_Ico.mpr ⟨hpa,lt_of_lt_of_le (by omega : p < N) (le_max_right _ _)⟩,?_⟩
    obtain ⟨k,hk⟩ := hpp
    refine mem_image.mpr ⟨k,mem_Icc.mpr ⟨?_,?_⟩,hk.symm⟩
    · by_contra! h
      rw [show k=0 by omega,mul_zero] at hk
      omega
    · rw [Nat.le_div_iff_mul_le (Nat.mul_pos hp.pos hp.pos),mul_comm]
      omega
  have ha : z ≤ (a : ℝ) := Nat.le_ceil _
  let F := fun p : ℕ => -(N:ℝ) / ((p:ℝ)-1)
  refine le_trans (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)) ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ p ∈ P, (F (p+1) - F p) := by
      refine sum_le_sum fun p hp => ?_
      have hp2 : (2:ℝ) ≤ p := hz.trans (ha.trans (Nat.cast_le.mpr (mem_Ico.mp hp).1))
      have hpp : 0 < (p:ℝ) := by linarith
      have hpn : 0 < p := by exact_mod_cast hpp
      have hdiv : ((N/(p*p):ℕ):ℝ) * ((p:ℝ)*p) ≤ N := by
        exact_mod_cast Nat.div_mul_le_self N (p*p)
      have hcard : ((R p).card:ℝ) ≤ ((N/(p*p):ℕ):ℝ) := by
        exact_mod_cast (card_image_le.trans (by simp [Nat.card_Icc] : (Icc 1 (N/(p*p))).card ≤ N/(p*p)) :
          (R p).card ≤ N/(p*p))
      refine hcard.trans (((le_div_iff₀ (mul_pos hpp hpp)).mpr hdiv).trans ?_)
      unfold F
      rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      have hpm : 0 < (p:ℝ)-1 := by linarith
      field_simp
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) hpp.le]
    _ ≤ _ := by
      rw [show P = Ico a b by rfl, sum_Ico_sub F (le_max_left _ _)]
      have hb : (a:ℝ) ≤ b := Nat.cast_le.mpr (le_max_left _ _)
      have hF : F b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by simp) (by linarith)
      refine (sub_le_sub_right hF _).trans ?_
      unfold F
      rw [zero_sub,neg_div,neg_neg]
      rw [div_le_div_iff₀ (by linarith : 0 < (a:ℝ)-1) (by linarith : 0 < z)]
      nlinarith [mul_le_mul_of_nonneg_left (show z ≤ 2*((a:ℝ)-1) by linarith) (Nat.cast_nonneg (α:=ℝ) N)]
set_option maxHeartbeats 1600000 in
open scoped Classical in
theorem shortTransfer (N : ℕ) (z T : ℝ) (hN : 4 ≤ N) (hT : 2 ≤ T) (hz : z ≤ T) (hev : Even N) :
    let S : Finset ℕ :=
      (((Finset.range (N+1)).filter Nat.Prime).image (fun p => N - p)).filter
        (fun a : ℕ => ∀ q ∈ (Finset.range ⌈z⌉₊).filter
          (fun q : ℕ => q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N), ¬ q ∣ a)
    let R : Finset ℕ := (Finset.Ico 2 N).filter (fun n : ℕ => ∀ p : ℕ, p ∈ n.primeFactors → z ≤ (p:ℝ))
    (S.card:ℝ) - 2*(T+1) ≤ ((R.filter (fun n => (N-n).Prime)).card:ℝ) := by
  classical
  intro S R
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
  refine card.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  exact fun n hn => Finset.mem_filter.mpr ⟨sub hn,(ap n hn).2⟩
set_option maxHeartbeats 1600000 in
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
set_option maxHeartbeats 1600000 in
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

set_option maxHeartbeats 1600000 in
theorem mainBound : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 4 ≤ M ∧ ∀ N ≥ M, Even N →
    let L := Real.log (N:ℝ)
    let S := 2 * (∏' p : Nat.Primes, if 2 < p.1 then
      1-1/((p.1:ℝ)-1)^2 else 1) *
      (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))
    let Y := S * (N:ℝ)/L^2
    let z := (N:ℝ) ^ (50/309:ℝ)
    let G := (((Finset.range N).filter (fun p => p.Prime ∧ (N-p).Prime)).card:ℝ)
    let R := (Finset.Ico 2 N).filter (fun n : ℕ =>
      Squarefree n ∧ ∀ p ∈ n.primeFactors, z ≤ (p:ℝ))
    let r := fun n : ℕ => n.primeFactors.card
    let E := R.filter (fun n => r n = 2 ∨ r n = 3)
    let Z := R.filter (fun n => 4 ≤ r n ∧ r n ≤ 6)
    let X := fun B : Finset ℕ => ((B.filter (fun n => (N-n).Prime)).card:ℝ)
    0 < Y ∧ (3266958/1000000 - ε)*Y ≤ G + X Z + X E) := by
  classical
  intro ε he
  let δ : ℝ := min (ε/4) (1/8)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd' : δ ≤ 1/8 := min_le_right _ _
  obtain ⟨C,hc,hY⟩ := ybound
  obtain ⟨M,hm,hs⟩ := Conjectures.Goldbach.WeakChenLi2026S2SieveLower δ hd
  have zlim := (tendsto_rpow_atTop (show (0:ℝ) < 50/309 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K,hk⟩ := eventually_atTop.1 ((loss C δ hc hd).and (zlim.eventually (eventually_ge_atTop 2)))
  refine ⟨max M K,hm.trans (le_max_left _ _),?_⟩
  intro N hn hev L S Y z G R r E Z X
  have hN := hm.trans ((le_max_left M K).trans hn)
  have nx : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hy : C*N/L^2 ≤ Y := hY N hN
  have yp : 0 < Y := lt_of_lt_of_le (by unfold L;have := Real.log_pos nx;positivity) hy
  refine ⟨yp,?_⟩
  obtain ⟨hsmall,hz⟩ := hk N ((le_max_right M K).trans hn)
  change 2 ≤ z at hz
  let U := (Finset.Ico 2 N).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, z ≤ (p:ℝ))
  let B := (Finset.Ico 2 N).filter (fun n : ℕ => ¬ Squarefree n ∧ ∀ p ∈ n.primeFactors, z ≤ (p:ℝ))
  let P := (Finset.range N).filter (fun p => p.Prime ∧ (N-p).Prime)
  let F := fun A : Finset ℕ => A.filter (fun n => (N-n).Prime)
  have sub : F U ⊆ ((P ∪ F Z) ∪ F E) ∪ B := by
    intro n h
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp h
    obtain ⟨h3,h4⟩ := Finset.mem_filter.mp h1
    by_cases sq : Squarefree n
    · have nr : n ∈ R := Finset.mem_filter.mpr ⟨h3,sq,h4⟩
      apply Finset.mem_union_left
      rcases rankBound h3 sq h4 with pr|⟨a,b⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp h3).2,pr,h2⟩))
      by_cases e : 4 ≤ n.primeFactors.card
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨nr,e,b⟩,h2⟩))
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨nr,by unfold r;omega⟩,h2⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h3,sq,h4⟩)
  have cnt : X U ≤ G + X Z + X E + B.card := by
    have t := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (add_le_add_left ((Finset.card_union_le _ _).trans
        (add_le_add_left (Finset.card_union_le _ _) _)) _))
    change ((F U).card:ℝ) ≤ P.card + ((F Z).card:ℝ) + (F E).card + B.card
    exact_mod_cast t
  have low : (6533916/1000000-δ)*(Y/2) - 2*(z+1) ≤ X U := by
    apply le_trans _ (shortTransfer N z z hN hz le_rfl hev)
    refine sub_le_sub ?_ le_rfl
    apply le_trans _ (hs N ((le_max_left M K).trans hn) hev)
    apply le_of_eq
    unfold Y S L
    ring
  have nz : 0 < (N:ℝ) := by linarith
  have ht : z ≤ (N:ℝ)^(1-δ) := Real.rpow_le_rpow_of_exponent_le nx.le (by linarith : (50:ℝ)/309 ≤ 1-δ)
  have ht' : (N:ℝ)/z ≤ (N:ℝ)^(1-δ) := by
    unfold z
    rw [show (N:ℝ) / (N:ℝ)^(50/309:ℝ) = (N:ℝ)^(1-(50/309:ℝ)) by rw [Real.rpow_sub nz,Real.rpow_one]]
    exact Real.rpow_le_rpow_of_exponent_le nx.le (by linarith)
  have hB : (B.card:ℝ) ≤ 2*((N:ℝ)/z) := by rw [← mul_div_assoc];exact sqBound N z hz
  have hl := hsmall.trans (mul_le_mul_of_nonneg_left hy hd.le)
  linarith only [low,cnt,hl,hB,ht,ht',hz,mul_le_mul_of_nonneg_right
    (show 2*δ ≤ ε by linarith [show δ ≤ ε/4 from min_le_left _ _]) yp.le,mul_pos hd yp]

set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.RoughShortRowsAndTrueReflectionCosts : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 4 ≤ M ∧ ∀ N ≥ M, Even N →
    let L := Real.log (N:ℝ)
    let S := 2 * (∏' p : Nat.Primes, if 2 < p.1 then
      1-1/((p.1:ℝ)-1)^2 else 1) *
      (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))
    let Y := S * (N:ℝ)/L^2
    let z := (N:ℝ) ^ (50/309:ℝ)
    let G := (((Finset.range N).filter (fun p => p.Prime ∧ (N-p).Prime)).card:ℝ)
    let R := (Finset.Ico 2 N).filter (fun n : ℕ =>
      Squarefree n ∧ ∀ p ∈ n.primeFactors, z ≤ (p:ℝ))
    let r := fun n : ℕ => n.primeFactors.card
    let E := R.filter (fun n => r n = 2 ∨ r n = 3)
    let Z := R.filter (fun n => 4 ≤ r n ∧ r n ≤ 6)
    let X := fun B : Finset ℕ => ((B.filter (fun n => (N-n).Prime)).card:ℝ)
    0 < Y ∧ ∀ T c : ℝ, 1/2 ≤ T → T ≤ 2/3 → 0 ≤ c → c ≤ 3 →
    let v := (N:ℝ)^(1-T)
    let A := E.filter (fun n : ℕ => ∀ p : ℕ, p ∈ n.primeFactors → (p:ℝ) ≤ v)
    let D := R.filter (fun d => (r d = 1 ∨ r d = 2) ∧ (d:ℝ) ≤ (N:ℝ)^T)
    let Q := fun d : ℕ => (Finset.range N).filter (fun q : ℕ =>
      q.Prime ∧ d*q < N ∧ v < (q:ℝ) ∧ ∀ p ∈ d.primeFactors, p < q)
    E.card = A.card + (∑ d ∈ D, (Q d).card) ∧
    (3266958/1000000 - ε)*Y ≤ G + X Z + X A +
      (1+c)*S*((E.card:ℝ)-(A.card:ℝ))/L +
      ∑ d ∈ D, max 0 ((((Q d).filter (fun q => (N-d*q).Prime)).card:ℝ) -
        (1+c)*(S*((Q d).card:ℝ)/L))) := by
  classical
  intro ε hε
  obtain ⟨M,hM,hmain⟩ := mainBound ε hε
  refine ⟨M,hM,?_⟩
  intro N hN hev L S Y z G R r E Z X
  obtain ⟨hY,hb⟩ := hmain N hN hev
  refine ⟨hY,?_⟩
  intro T c ht ht' hc hc' v A D Q
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hz : z ≤ v := Real.rpow_le_rpow_of_exponent_le hn (by linarith : (50/309:ℝ) ≤ 1-T)
  have largest (d q : ℕ) (hd : d ∈ D) (hq : q ∈ Q d) :
      d*q ∈ E \ A ∧ ((d*q).primeFactors.max' (by
        have h := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
        have p := (mem_filter.mp hq).2.1
        exact ⟨q,p.mem_primeFactors (dvd_mul_left q d) (by have := p.pos; positivity)⟩)) = q := by
    obtain ⟨hr,⟨rk,_⟩⟩ := mem_filter.mp hd
    obtain ⟨hI,sq,rough⟩ := mem_filter.mp hr
    obtain ⟨_,pr,lt,vq,big⟩ := mem_filter.mp hq
    have lo := (mem_Ico.mp hI).1
    have qp := pr.pos
    have cop := (pr.coprime_iff_not_dvd.mpr (fun dv => lt_irrefl q (big _ (pr.mem_primeFactors dv (by omega))))).symm
    have fac := cop.primeFactors_mul
    have hq' := pr.mem_primeFactors (dvd_mul_left q d) (by positivity)
    refine ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨lo.trans (Nat.le_mul_of_pos_right d qp),lt⟩,
      Nat.squarefree_mul_iff.mpr ⟨cop,sq,pr.squarefree⟩,?_⟩,?_⟩,?_⟩,?_⟩
    · intro p hp
      rw [fac,pr.primeFactors,mem_union,mem_singleton] at hp
      rcases hp with hp|rfl
      · exact rough p hp
      · exact hz.trans vq.le
    · unfold r at *
      rw [fac,card_union_of_disjoint cop.disjoint_primeFactors,pr.primeFactors,card_singleton]
      omega
    · intro h
      exact vq.not_ge ((mem_filter.mp h).2 _ hq')
    · apply le_antisymm _ (le_max' _ q hq')
      apply max'_le
      intro p hp
      rw [fac,pr.primeFactors,mem_union,mem_singleton] at hp
      exact hp.elim (fun h => (big p h).le) Eq.le
  have rows (f : ℕ → ℝ) : (∑ d ∈ D, ∑ q ∈ Q d, f (d*q)) = ∑ n ∈ E \ A, f n := by
    rw [sum_sigma' D Q (fun d q => f (d*q))]
    refine sum_bij (fun x _ => x.1*x.2) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨a,b⟩ := mem_sigma.mp hx
      exact (largest _ _ a b).1
    · rintro ⟨d,q⟩ hx ⟨e,p⟩ hy h
      obtain ⟨a,b⟩ := mem_sigma.mp hx
      obtain ⟨a',b'⟩ := mem_sigma.mp hy
      change d*q=e*p at h
      have eq : q=p := by
        rw [← (largest d q a b).2,← (largest e p a' b').2]
        simp only [h]
      subst p
      have eq := Nat.eq_of_mul_eq_mul_right (mem_filter.mp (show q ∈ Q d from b)).2.1.pos h
      subst e
      rfl
    · intro n hn'
      obtain ⟨he,na⟩ := mem_sdiff.mp hn'
      obtain ⟨hr,rk⟩ := mem_filter.mp he
      obtain ⟨hi,sq,rough⟩ := mem_filter.mp hr
      obtain ⟨n2,nN⟩ := mem_Ico.mp hi
      have bad : ¬ ∀ p ∈ n.primeFactors, (p:ℝ) ≤ v := fun h => na (mem_filter.mpr ⟨he,h⟩)
      push Not at bad
      obtain ⟨p,hp,vp⟩ := bad
      let q := n.primeFactors.max' ⟨p,hp⟩
      have hq : q ∈ n.primeFactors := max'_mem _ _
      have vq : v < (q:ℝ) := vp.trans_le (by exact_mod_cast (show p ≤ q from le_max' _ _ hp))
      obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp hq
      let d := n/q
      have eq : d*q=n := Nat.div_mul_cancel dv
      have dp : 0 < d := Nat.div_pos (Nat.le_of_dvd (by omega) dv) pr.pos
      have dd : d ∣ n := ⟨q,eq.symm⟩
      obtain ⟨cop,sd,_⟩ := Nat.squarefree_mul_iff.mp (show Squarefree (d*q) by rwa [eq])
      have rf : r n = r d+1 := by
        change n.primeFactors.card = d.primeFactors.card+1
        rw [← eq,cop.primeFactors_mul,card_union_of_disjoint cop.disjoint_primeFactors,pr.primeFactors,card_singleton]
      have d2 : 2 ≤ d := by
        by_contra! h
        have de : d=1 := by omega
        have rd : r d = 0 := by simp [r,de]
        omega
      have dt : (d:ℝ) ≤ (N:ℝ)^T := by
        refine le_of_mul_le_mul_right ?_ (by unfold v;positivity : 0 < v)
        calc
          _ ≤ (d:ℝ)*q := by gcongr
          _ ≤ (N:ℝ) := by exact_mod_cast eq.le.trans nN.le
          _ = (N:ℝ)^T * v := by
            unfold v
            rw [← Real.rpow_add (by linarith : (0:ℝ)<N),show T+(1-T)=1 by ring,Real.rpow_one]
      refine ⟨⟨d,q⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨d2,(Nat.le_of_dvd (by omega) dd).trans_lt nN⟩,sd,
        fun i h => rough _ (Nat.primeFactors_mono dd nz h)⟩,show r d = 1 ∨ r d = 2 from by omega,dt⟩,
        mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd (by omega) dv).trans_lt nN),pr,eq.trans_lt nN,vq,?_⟩⟩,eq⟩
      intro i hi
      refine lt_of_le_of_ne (le_max' _ i (Nat.primeFactors_mono dd nz hi)) ?_
      rintro rfl
      exact pr.coprime_iff_not_dvd.mp cop.symm (Nat.dvd_of_mem_primeFactors hi)
    · intros; rfl
  have hA : A ⊆ E := filter_subset _ _
  have hcount : E.card = A.card + ∑ d ∈ D, (Q d).card := by
    have a := rows (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one] at a
    have b : (∑ d ∈ D, (Q d).card) = (E \ A).card := by exact_mod_cast a
    rw [b,add_comm,card_sdiff_add_card_eq_card hA]
  refine ⟨hcount,?_⟩
  let B := fun d => (((Q d).filter (fun q => (N-d*q).Prime)).card:ℝ)
  have eq : X E = X A + ∑ d ∈ D, B d := by
    have a := rows (fun n => if (N-n).Prime then 1 else 0)
    have b := sum_sdiff hA (f := fun n => if (N-n).Prime then (1:ℝ) else 0)
    rw [← a,add_comm] at b
    simpa only [X,B,← sum_filter,sum_const,nsmul_eq_mul,mul_one] using b.symm
  have e : (E.card:ℝ)-(A.card:ℝ) = ∑ d ∈ D, ((Q d).card:ℝ) := by
    rw [hcount,Nat.cast_add,Nat.cast_sum,add_sub_cancel_left]
  apply hb.trans
  change G + X Z + X E ≤ _
  rw [eq,e,mul_sum,sum_div]
  rw [add_assoc (G+X Z+X A),← sum_add_distrib,← add_assoc]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro d _
  change B d ≤ _ + max 0 (B d - _)
  rw [← sub_le_iff_le_add']
  convert le_max_right (0:ℝ) (B d - (1+c)*(S*((Q d).card:ℝ)/L)) using 1 <;> ring
