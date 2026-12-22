import Conjectures.Goldbach.ZwsAllSpectral.High102P17

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Central-window estimates adapted from Zhe Wei, Higgsinos/goldbach,
c8c2428650c432de7b09617d66e92834a3c541fa and 703156dfeb188208565562c46b77f446c3f0462a,
Apache-2.0. Grouped proofs and compact interval witnesses. -/
noncomputable section
namespace SignedReflection.Packets.HalfLine.EarlyPrime
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent
open SignedReflection.Reciprocal.Clock
open SignedReflection.Targets
open Real Finset High
open scoped Classical
variable {N q d R : ℕ}
section
set_option maxHeartbeats 5000000 in
lemma tMask {n : ℕ} (hL : 1000 ≤ log N) (he : Even N) (hn : n < N) (hc : n.Coprime N) :
    (∀ p ∈ P (rad N) ++ seven, p ∣ N ∨ ¬ p ∣ N-n) ↔ rough (halfZ N) (N-n) := by
  have hr : 15 ≤ rad N := by linarith only [rad_ok hL]
  constructor
  · intro h p hm
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hm
    have hno := tNoCommon hn hc hp hd
    have hne : p ≠ 2 := by rintro rfl; exact hno (even_iff_two_dvd.mp he)
    have h3 : 3 ≤ p := by have := hp.two_le; omega
    exact lt_of_not_ge fun hz =>
      ((h p ((mem_P_seven hr).mpr ⟨hp,h3,hz⟩)).resolve_left hno) hd
  · intro h p hm
    obtain ⟨hp,_,hz⟩ := (mem_P_seven hr).mp hm
    exact Or.inr fun hd => (h p (hp.mem_primeFactors hd (by omega))).not_ge hz
set_option maxHeartbeats 5000000 in
theorem tPrime_root (hR : Shift N R) (hL : 1000 ≤ log N) (he : Even N) :
    primeAvg N R q (prefixMask N (P (rad N) ++ seven)) =
      tS N q / ((R.totient:ℝ)*((N:ℝ)/6)) := by
  have hn : 100000 ≤ N := (Early.above (by linarith only [hL] : 21 < log N)).le
  have hΦ := hR.pos
  unfold primeAvg tS
  rw [rows,sum_div,sum_filter]
  change (∑ n ∈ range N, (if q ∣ N-n then ChenTent.clean N (N/4) n / ((R.totient:ℝ)/2 * N)
    else 0) * prefixMask N (P (rad N) ++ seven) (residue N n)) = _
  refine sum_congr rfl fun n hm => ?_
  have hn' := mem_range.mp hm
  rw [mask_value _ hn',ChenTent.clean]
  by_cases hp : n.Prime
  · by_cases hc : n.Coprime N
    · by_cases ht : ChenTent.tent (N/4) n = 0
      · simp [ht,ChenTent.raw,Cell.tWeight]
      obtain ⟨hl,hu⟩ := ChenTent.tent_support (by omega : 0 < N/4) ht
      have ha : 53 < n := by omega
      have hb : 1 < N-n := by omega
      have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      rw [ite_eq_left (show n.Prime ∧ n.Coprime N from ⟨hp,hc⟩)]
      by_cases hr : rough (halfZ N) (N-n)
      · have hh := (tMask hL he hn' hc).mpr hr
        have hs : n.Prime ∧ n.Coprime N ∧ (Window.first = Window.first → 53 < n) ∧
            (Window.first ≠ Window.tail → 1 < N-n) ∧ (∀ p ∈ (N-n).primeFactors, halfZ N < (p:ℝ)) :=
          ⟨hp,hc,fun _ => ha,fun _ => hb,hr⟩
        rw [ite_eq_left hh,mul_one,ite_eq_left hs]
        by_cases hd : q ∣ N-n
        · simp only [ite_eq_left hd,ChenTent.raw,Cell.tWeight,
            ArithmeticFunction.vonMangoldt_apply_prime hp]
          field_simp
          ring
        · simp only [ite_eq_right hd,zero_div]
      · have hh := mt (tMask hL he hn' hc).mp hr
        rw [ite_eq_right hh,mul_zero,ite_eq_right (fun h => hr h.2.2.2.2)]
    · simp [hc]
  · simp [hp]
set_option maxHeartbeats 5000000 in
theorem tPrime_identity (hn : 4 ≤ N) (hL : 1000 ≤ log N) (he : Even N) (hR : Shift N R) (hq : Mark N q) :
    tS N q * (q.totient:ℝ) = B .first N (halfZ N) *
      (1 + 1.005 * ((data N R q).node (P (rad N)) []).2) := by
  have hr : 15 ≤ rad N := by linarith only [rad_ok hL]
  have hv := v_pos (p_odd (r:=rad N))
  have hV := V_pos N (exp (rad N))
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq.pos
  have href := reference_value (N:=N) (q:=R*q) (P_seven_nodup _)
    (fun _ => mem_P_seven hr)
  have hfac : (data N R q).factor [] =
      (R*q).totient / ((V N (exp (rad N)) / v (P (rad N) ++ seven)) * (1:ℝ)) * 1 := rfl
  simp only [Sample.node,state,Sample.E,SpectralChen.SignedStep.measure,hfac]
  simp only [data,mul_one,LinearMap.sub_apply,SpectralChen.SignedStep.packet,B]
  have hΦ := hR.pos
  rw [tPrime_root hR hL he,href,tTotient hL hR hq]
  rw [show halfZ N = exp (rad N) from rfl]
  push_cast
  field_simp
  ring
end
section
set_option maxHeartbeats 5000000 in
theorem t_masked_rows {N q : ℕ} {J : List ℕ} (I : List ℕ) (hn : 4 ≤ N)
    (hL : 1000 ≤ log N) (hR : Shift N R) (hq : Mark N q)
    (hc : q.Coprime J.prod) (hJ : J.Nodup) (hp : ∀ p ∈ J, Nat.Prime p)
    (ha : ∀ p ∈ J, ¬p ∣ N) (ho : ∀ p ∈ J, 3 ≤ p) :
    0 ≤ primeAvg N R q (Sample.mixed N I J) ∧
    primeAvg N R q (Sample.mixed N I J) ≤
       9*log N * (1 / (R*q).totient) * (J.map g).prod := by
  have ht : 0 ≤ primeAvg N R q (Sample.mixed N I J) ∧
      primeAvg N R q (Sample.mixed N I J) ≤ primeAvg N R q (bits N J) := by
    have hu : ∀ n ∈ range N,
        let a := if q ∣ N-n then ChenTent.clean N (N/4) n / ((R.totient:ℝ)/2 * N) else 0
        0 ≤ a * Sample.mixed N I J (residue N n) ∧
          a * Sample.mixed N I J (residue N n) ≤ a * bits N J (residue N n) := by
      intro n hm
      have hn' := mem_range.mp hm
      have hw := div_nonneg (ChenTent.clean_nonneg (by omega : 0 < N/4) N n)
        (by positivity : (0:ℝ) ≤ (R.totient:ℝ)/2 * N)
      simp only [Sample.mixed,mask_value _ hn',bits,hit_prod hn' hJ hp ha]
      split_ifs <;> simp [hw]
    exact ⟨sum_nonneg (fun n h => (hu n h).1),sum_le_sum (fun n h => (hu n h).2)⟩
  refine ⟨ht.1,ht.2.trans ?_⟩
  have he : primeAvg N R q (bits N J) = ChenTent.mass N (q*J.prod) / ((R.totient:ℝ)/2 * N) :=
    avg_hits hc hJ hp ha
  rw [he,tTotient hL hR hq]
  have hj := list_primes_pos hp
  have hq₀ := hq.pos
  have hq' := Nat.totient_pos.mpr hq₀
  have hφ : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hg := prod_nat_g ho
  have hℓ : 0 < log N := by linarith only [hL]
  have hN : 0 < N := by omega
  refine (div_le_div_of_nonneg_right (t_prime_mass_cap hn (Nat.mul_pos hq₀ hj))
    (by positivity : (0:ℝ) ≤ (R.totient:ℝ)/2 * N)).trans ?_
  rw [Nat.cast_mul q J.prod, Nat.cast_mul R.totient q.totient]
  have hΦ := hR.pos
  field_simp
  linarith only [hφ,mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) q),
    Nat.cast_nonneg (α:=ℝ) q]
set_option maxHeartbeats 5000000 in
theorem t_prime_lattice {N q : ℕ} {J I A : List ℕ} (hn : 4 ≤ N)
    (hL : 1000 ≤ log N) (hR : Shift N R) (hq : Mark N q) (hIJ : P (rad N) = J ++ I)
    (ha : A.Sublist J) (hact : ∀ p ∈ A, ¬p ∣ N) :
    -(data N R q).E I A ≤ 1.005 * v (I ++ seven) := by
  have G := ChenTent.lines
  have hr := rad_ok hL
  have hr' : 15 ≤ rad N := by linarith only [hr]
  have hmin : 3 ≤ log N * v (P (rad N) ++ seven) := by
    have hv := v_lower G hr'
    rw [div_le_iff₀ (by linarith only [hr] : 0 < rad N)] at hv
    unfold rad at hv ⊢
    linarith only [hv]
  have hpr : ∀ p ∈ P (rad N), 9 ≤ p ∧ q.Coprime p := by
    intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := mem_P.mp hp
    refine ⟨by omega,?_⟩
    rcases hq.1 with rfl | h
    · exact Nat.coprime_one_left _
    exact (Nat.coprime_primes h.1 h₁).mpr (by rintro rfl; exact h.2.not_ge h₃)
  have hfull : P (rad N) ++ seven = J ++ (I ++ seven) := by simp [hIJ]
  have hP := P_seven_nodup (rad N)
  have hcover : ∀ p, p ∈ P (rad N) ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp (rad N) :=
    fun _ => mem_P_seven hr'
  have hℓ : 1 ≤ log N := by linarith only [hL]
  have hq' : 0 < R*q := Nat.mul_pos hR.prime.pos hq.pos
  have hv : prob N ((P (rad N)) ++ seven) = V N (exp (rad N)) := by
    have h := reference_value (N:=N) (q:=1) hP hcover
    simpa [primeReference,prob] using h
  have ho : ∀ p ∈ (P (rad N)) ++ seven, 3 ≤ p := fun p hp => ((hcover p).mp hp).2.1
  have hu := prob_range (N:=N) hP ho
  rw [hv] at hu
  have hpv := hu.2.2
  have hnd : (J ++ (I ++ seven)).Nodup := hfull ▸ hP
  have hodd : ∀ p ∈ J ++ (I ++ seven), 3 ≤ p := by rw [← hfull]; exact ho
  have hmass := prob_prefix (N:=N) hnd hodd
  rw [← hfull,hv] at hmass
  have hhalf := prob_range (N:=N)
    (hnd.sublist (List.sublist_append_right J (I ++ seven)))
    (fun p hp => hodd p (by simp [hp]))
  have hmin' : 3 ≤ log N * v (I ++ seven) := by
    rw [hfull] at hmin
    exact hmin.trans (mul_le_mul_of_nonneg_left (v_mono hodd) (log_natCast_nonneg N))
  have hmem (p : ℕ) (hp : p ∈ A) : p ∈ (P (rad N)) := by simp [hIJ,ha.subset hp]
  have hA (p : ℕ) (hp : p ∈ A) := hpr p (hmem p hp)
  have href (K : List ℕ) (hk : K.Sublist A) :
      primeReference (P (rad N)) (R*q) (Sample.mixed N I K) =
        (1/((R*q).totient:ℝ)) * (prob N (I ++ seven) * (K.map g).prod) := by
    rw [primeReference,LinearMap.smul_apply,smul_eq_mul,hfull]
    exact congrArg (fun x : ℝ => 1/((R*q).totient:ℝ)*x)
      (mixed_hits hnd (hk.trans ha) (fun p hp => hact p (hk.subset hp)))
  apply Sample.LatticeBounds.lattice (k:=9*log N)
  refine ⟨hℓ,(one_le_div hpv).mpr hu.1,hq',fun p hp => (hA p hp).1,
    by linarith only [hL],cap_small hℓ hmin',?_,?_,?_⟩
  · intro K hk
    have hnd' := hP.sublist ((hk.trans ha).trans (show J.Sublist ((P (rad N)) ++ seven) by
      rw [hfull]; exact List.sublist_append_left _ _))
    exact t_masked_rows I hn hL hR hq (list_coprime fun p hp => (hA p (hk.subset hp)).2)
      hnd' (fun p hp => ((hcover p).mp (by simp [hmem p (hk.subset hp)])).1)
      (fun p hp => hact p (hk.subset hp)) (fun p hp => by
        have := (hA p (hk.subset hp)).1; omega)
  · intro K hk
    change 0 ≤ primeReference (P (rad N)) (R*q) (Sample.mixed N I K) ∧
      primeReference (P (rad N)) (R*q) (Sample.mixed N I K) ≤ 1/((R*q).totient:ℝ) * (K.map g).prod
    rw [href K hk]
    have hg := g_product_pos (A:=K) (fun p hp => by
      have := (hA p (hk.subset hp)).1; omega)
    have hpos := hhalf.2.2.trans_le hhalf.1
    exact ⟨by positivity,mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hg.le hhalf.2.1) (by positivity)⟩
  · change primeReference (P (rad N)) (R*q) (Sample.mixed N I A) ≤
      V N (exp (rad N)) / v ((P (rad N)) ++ seven) * v (I ++ seven) * (1 / (R*q).totient) * (A.map g).prod
    rw [href A (List.Sublist.refl _),←mul_assoc,mul_comm (1/((R*q).totient:ℝ))]
    have hg := g_product_pos (A:=A) (fun p hp => by have := (hA p hp).1; omega)
    apply mul_le_mul_of_nonneg_right _ hg.le
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_mul_eq_mul_div,le_div_iff₀ hpv]
    exact hmass
end
section
variable {c z : ℝ}
theorem tPrime_estimates (G : GRH) (hn : 4 ≤ N) (hL : 1000 ≤ log N) (hR : Shift N R) (hq : Mark N q) :
    (data N R q).Estimates := by
  have hr := rad_ok hL
  constructor
  · exact lt_trans (by norm_num) (short_P_base G hr)
  · exact p_odd
  · exact short_P_scale G hr
  · intro J I A hIJ ha hact _
    exact t_prime_lattice hn hL hR hq hIJ ha hact
  · intro A ha _ hs
    exact tPrime_spectrum G hn hL hR hq ha hs
theorem tPrime_scale {i : ℕ} (hL : 1000 ≤ log N)
    (hi : Fine128.x i ≤ (0.496 - log (R*q:ℕ) / log N) / (1.005*0.089)) :
    Fine128.x i ≤ ((data N R q).node (P (rad N)) []).1 := by
  change Fine128.x i ≤ (0.496 * log N - (log (R*q:ℕ) + 0)) /
    (key (rad N) (P (rad N)) / v (P (rad N) ++ seven))
  have hN : 0 < log N := by linarith only [hL]
  rw [short_key_root (rad_ok hL) p_odd, rad]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [le_div_iff₀ (by norm_num)] at hi
  have hu := mul_le_mul_of_nonneg_right hi hN.le
  rw [sub_mul,div_mul_cancel₀ _ hN.ne'] at hu
  linarith only [hu]
lemma actual_clock {i : ℕ} (hL : 1000 ≤ log N) (hR : Shift N R)
    (hcut : log R ≤ (0.496-c)*log N) (hq : 0 < q)
    (hi : Fine128.x i ≤ (c - log q / log N) / (1.005*0.089)) :
    Fine128.x i ≤ (0.496 - log (R*q:ℕ) / log N) / (1.005*0.089) := by
  have hRp := hR.prime.pos
  apply hi.trans
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity),add_div]
  have hl := (div_le_iff₀ (by linarith only [hL] : 0 < log N)).mpr hcut
  linarith only [hl]
set_option maxHeartbeats 5000000 in
theorem tPrime_marked (G : GRH) (hn : 4 ≤ N) (hL : 1000 ≤ log N) (he : Even N)
    (hR : Shift N R) (hcut : log R ≤ (0.496-c)*log N) :
    ∀ q ∈ marks N, ∀ i : ℕ, 128 ≤ i → i ≤ 720 →
      Fine128.x i ≤ (c - log q / log N) / (1.005*0.089) →
      tS N q ≤ B .first N (halfZ N) * (1+1.005*((Fine128.points false i:ℝ)/1000000000)) *
        (1/((q:ℝ)-1)) := by
  intro q hq i hi hi' hs
  obtain ⟨hp,hz,_,hd⟩ := mark_mem hq
  have h : Mark N q := ⟨Or.inr ⟨hp,hz⟩,(hp.coprime_iff_not_dvd.mpr hd).symm⟩
  have h1 : (1:ℝ) < q := by exact_mod_cast hp.one_lt
  have hu := (tPrime_estimates G hn hL hR h).root128 (b:=false) (i:=i) hi hi'
    (tPrime_scale hL (actual_clock hL hR hcut hp.pos hs))
  have ht := tPrime_identity hn hL he hR h
  rw [Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one] at ht
  rw [←div_eq_mul_one_div,le_div_iff₀ (by linarith : (0:ℝ) < q-1),ht]
  apply mul_le_mul_of_nonneg_left _ (B_pos hn .first _).le
  change ((data N R q).node (P (rad N)) []).2 ≤ (Fine128.points false i:ℝ)/1000000000 at hu
  linarith only [hu]
theorem tPrime_charge (G : GRH) (hn : 4 ≤ N) (hL : 1000 ≤ log N) (he : Even N)
    (hR : Shift N R) (hcut : log R ≤ (0.496-c)*log N) (hcost : FineCharge N c z) :
    (∑ q ∈ marks N, tS N q) / 2 ≤ z * B .first N (halfZ N) :=
  hcost (tS N) (tPrime_marked G hn hL he hR hcut)
set_option maxHeartbeats 5000000 in
theorem tPrime_unmarked (G : GRH) (hn : 4 ≤ N) (hL : 1000 ≤ log N) (he : Even N)
    (hR : Shift N R) (hcut : log R ≤ (0.496-c)*log N)
    {i : ℕ} (hi : Fine128.start true ≤ i) (hi' : i ≤ 720)
    (hclock : Fine128.x i ≤ c / (1.005 * 0.089)) :
    (1-1.005*((Fine128.points true i:ℝ)/1000000000))*B .first N (halfZ N) ≤ tS N 1 := by
  have h : Mark N 1 := ⟨Or.inl rfl,Nat.coprime_one_right _⟩
  have hs := actual_clock hL hR hcut (by decide : 0 < 1) (i:=i) (by simpa using hclock)
  have hp := (tPrime_estimates G hn hL hR h).root128 (b := true) hi hi' (tPrime_scale hL hs)
  have ht := tPrime_identity hn hL he hR h
  rw [Nat.totient_one,Nat.cast_one,mul_one] at ht
  rw [ht,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (B_pos hn .first _).le
  change -((data N R 1).node (P (rad N)) []).2 ≤
    (Fine128.points true i:ℝ)/1000000000 at hp
  linarith only [hp]
end
section
lemma low_exp (j k : ℕ) (x : ℝ) (hx : (j:ℝ)+(k:ℝ)*0.01 ≤ x) :
    (2.718:ℝ)^j * 1.01^k ≤ exp x := by
  calc
    _ ≤ (exp 1)^j * (exp 0.01)^k :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _)
        (pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp 0.01]) _)
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [←exp_nat_mul,←exp_nat_mul,←exp_add,mul_one]
      exact exp_le_exp.mpr hx
set_option maxHeartbeats 5000000 in
lemma of_floor {a c : ℝ} (ha : 1000 ≤ a) (hL : a ≤ log N) (hc : c ≤ 0.496)
    (hp : R.Prime) (hl : 100000 ≤ R) (hu : R ≤ 2000000)
    (hcost : 210000*a ≤ ((R-1:ℕ):ℝ)*exp (0.004*a+1.24))
    (hdelay : (R:ℝ) ≤ exp ((0.496-c)*a)) :
    Shift N R ∧ log R ≤ (0.496-c)*log N := by
  constructor
  · refine ⟨hp,hl,hu,?_⟩
    rw [Nat.totient_prime hp]
    let z := 0.004*(log N-a)
    have hz : 0 ≤ z := mul_nonneg (by norm_num) (sub_nonneg.mpr hL)
    have hw : (0:ℝ) ≤ 210000*a := by linarith only [ha]
    calc
      _ ≤ 210000*a*(z+1) := by linarith only [hz,mul_le_mul_of_nonneg_right ha hz,
        show z = 0.004*(log N-a) from rfl]
      _ ≤ ((R-1:ℕ):ℝ)*exp (0.004*a+1.24)*exp z :=
        mul_le_mul hcost (add_one_le_exp _) (by positivity) (hw.trans hcost)
      _ = _ := by rw [mul_assoc,←exp_add]; unfold z; congr 2; ring
  · have hRp := hp.pos
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    exact hdelay.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hc)))
theorem anchor1200 (hL : 1200 ≤ log N) :
    Shift N 642769 ∧ log (642769:ℕ) ≤ (0.496-0.4848)*log N := by
  refine of_floor (by norm_num) hL (by norm_num) (by norm_num) (by decide) (by decide) ?_ ?_
  · apply le_trans _ (mul_le_mul_of_nonneg_left (low_exp 6 4 _ (by norm_num)) (by positivity))
    norm_num
  · apply le_trans _ (low_exp 13 44 _ (by norm_num))
    norm_num
end
end SignedReflection.Packets.HalfLine.EarlyPrime
namespace ChenTent.Late.Flex
open Real
variable {N d : ℕ}
theorem lattice_cut (hn : 0 < N) (hd : 0 < d) (hL : 1000 ≤ log N)
    (hc : log d ≤ 0.675*log N) : 64 ≤ (N:ℝ)/d := by
  have hN : (0:ℝ) < N := by positivity
  have hd' : (0:ℝ) < d := by positivity
  have he := add_one_le_exp (log ((N:ℝ)/d))
  rw [exp_log (by positivity), log_div hN.ne' hd'.ne'] at he
  linarith only [he,hc,hL]
end ChenTent.Late.Flex
namespace SpectralChen.Resolvent
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell (prod)
open Real Finset
open ChenTent.Late
variable {c : Cell} {N u : ℕ} {P I J A : List ℕ}
set_option maxHeartbeats 5000000 in
theorem flex_tReflection_mixed (hN : 0 < N) (hz : 2 ≤ c.z) (ha : c.Z ≤ c.Y-c.h)
    (hb : c.b = log N) (hd : J.Nodup)
    (hp : ∀ p ∈ J, Nat.Prime p) (hact : ∀ p ∈ J, ¬p ∣ N) (ho : ∀ p ∈ J, 3 ≤ p)
    (I : List ℕ) (hL : 1000 ≤ log N) (hcut : log J.prod ≤ 0.675*log N) :
    0 ≤ tReflection c N (Sample.mixed N I J) ∧
    tReflection c N (Sample.mixed N I J) ≤ 9*log N * 0.2814 * (J.map g).prod := by
  rw [tReflection_eq]
  constructor
  · exact div_nonneg (sum_nonneg (fun a _ => mul_nonneg (c.tDensity_nonneg N a)
      (residue_nonnegative N (prod a) I J))) (by positivity)
  let F := fun u => Sample.mixed N I J (residue N u)
  have hk := c.tLattice_bound hN hz ha (c.fiber_six N) (F:=F)
    (fun u => residue_nonnegative N u I J)
  have hj := list_primes_pos hp
  have h4 : 4 ≤ N := by have := Flex.large_nat hL; omega
  have hw : Cell.tLatticeSum N c.z F ≤ 0.2814 * ((N:ℝ)/J.prod) := by
    unfold Cell.tLatticeSum
    calc
      _ ≤ ∑ u ∈ Cell.lattice N c.z,
          if J.prod ∣ N-u then H (alpha N) ((u:ℝ)/N) else 0 := by
        apply sum_le_sum
        intro u hu
        have hn := mem_range.mp (mem_filter.mp hu).1
        dsimp only [F,Sample.mixed,bits]
        rw [hit_prod hn hd hp hact,mask_value _ hn]
        split_ifs <;> simp only [mul_zero,mul_one] <;>
          first | exact le_rfl | exact (H_bounds _ _).1
      _ ≤ ∑ u ∈ range N, if J.prod ∣ N-u then H (alpha N) ((u:ℝ)/N) else 0 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
          by split <;> first | exact le_rfl | exact (H_bounds _ _).1
      _ ≤ _ := lattice_mass h4 hj (Flex.lattice_cut hN hj hL hcut)
  have hd' := hk.trans (mul_le_mul_of_nonneg_left hw
    (by have := c.bpos; positivity))
  refine (div_le_div_of_nonneg_right hd' (by positivity : (0:ℝ) ≤ (N:ℝ)/6)).trans ?_
  rw [hb]
  have hG := prod_nat_g ho
  have hℓ := log_natCast_nonneg N
  norm_num only [Nat.cast_ofNat]
  field_simp
  linarith only [hG]
structure FlexInput (c : Cell) (N : ℕ) (P : List ℕ) (C : ℝ) : Prop where
  positive : 0 < N
  large : 1 ≤ log N
  height : c.b = log N
  cutoff : 2 ≤ c.z
  support : c.Z ≤ c.Y - c.h
  nodup : (P ++ seven).Nodup
  primes : ∀ p ∈ P ++ seven, Nat.Prime p ∧ 3 ≤ p
  late : ∀ p ∈ P, 9 ≤ p
  min : 3 ≤ log N * v (P ++ seven)
  scale : 1 ≤ C
  tMass : c.tL N (fun _ => 1) ≤ 0.2814 * ((N:ℝ)/6)
  survival : ∀ a ∈ c.sample N, prod a < N →
    prob (N * prod a) (P ++ seven) ≤ C * v (P ++ seven)
  high : 1000 ≤ log N
namespace FlexInput
variable {c : Cell} {N : ℕ} {P I J A : List ℕ} {C key : ℝ}
    (h : FlexInput c N P C)
include h
set_option maxHeartbeats 5000000 in
theorem reference_bound {B : ℝ} (hB : 0 ≤ B)
    (he : P = J ++ I) (ha : A.Sublist J)
    (hu : ∀ a ∈ c.sample N, prod a < N → prob (N * prod a) (I ++ seven) ≤ B) :
    0 ≤ tReflectedRef c N P (Sample.mixed N I A) ∧
    tReflectedRef c N P (Sample.mixed N I A) ≤ B * 0.2814 * (A.map g).prod := by
  have hf : P ++ seven = J ++ (I ++ seven) := by simp [he]
  have hd := h.nodup
  have hp := h.primes
  rw [hf] at hd hp
  have hg := g_product_pos (A:=A) fun p hm => (hp p (by simp [ha.subset hm])).2
  have hn := h.positive
  have hw (a : Cell.Triple) := div_nonneg (c.tDensity_nonneg N a)
    (by positivity : (0:ℝ) ≤ (N:ℝ)/6)
  have hsum : ∑ a ∈ c.sample N, c.tDensity N a / ((N:ℝ)/6) ≤ 0.2814 := by
    rw [←sum_div,div_le_iff₀ (by positivity)]
    simpa [Cell.tL] using h.tMass
  simp only [tReflectedRef,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,hf]
  constructor
  · apply sum_nonneg
    intro a _
    exact mul_nonneg (hw a) (conditional_bound hd hp ha).1
  calc
    _ ≤ ∑ a ∈ c.sample N, c.tDensity N a / ((N:ℝ)/6) * (B*(A.map g).prod) := by
      apply sum_le_sum
      intro a hm
      by_cases hl : prod a < N
      · apply mul_le_mul_of_nonneg_left _ (hw a)
        exact (conditional_bound hd hp ha).2.trans (mul_le_mul_of_nonneg_right
          (hu a hm hl) hg.le)
      · rw [c.tDensity_zero hn (not_lt.mp hl),zero_div,zero_mul,zero_mul]
    _ ≤ _ := by
      rw [←sum_mul]
      linarith only [mul_le_mul_of_nonneg_right hsum (mul_nonneg hB hg.le)]
set_option maxHeartbeats 5000000 in
theorem reference_main (he : P = J ++ I) (ha : A.Sublist J) :
    tReflectedRef c N P (Sample.mixed N I A) ≤ C * v (I ++ seven) * 0.2814 * (A.map g).prod := by
  have hf : P ++ seven = J ++ (I ++ seven) := by simp [he]
  have hd := h.nodup
  have hp := h.primes
  have hv : 0 < v (P ++ seven) := (prob_range (N:=N) hd (fun p hm => (hp p hm).2)).2.2
  rw [hf] at hd hp
  have ht : 0 < v (I ++ seven) := v_pos fun p hm => (hp p (by simp [hm])).2
  have hc := h.scale
  apply (h.reference_bound (B:=C * v (I++seven)) (by
    exact mul_nonneg (zero_le_one.trans hc) ht.le) he ha ?_).2
  intro a hm hl
  have hu := prob_prefix (N:=N * prod a) hd (fun p h => (hp p h).2)
  rw [←hf] at hu
  apply le_of_mul_le_mul_right _ hv
  exact hu.trans ((mul_le_mul_of_nonneg_right (h.survival a hm hl) ht.le).trans_eq (by ring))
set_option maxHeartbeats 5000000 in
theorem lattice (he : P = J ++ I) (ha : A.Sublist J) (hact : ∀ p ∈ A, ¬p ∣ N)
    (hcut : log A.prod ≤ 0.675*log N) :
    -(tReflectedSample c N P key C).E I A ≤ 1.005 * v (I ++ seven) := by
  have hf : P ++ seven = J ++ (I ++ seven) := by simp [he]
  have hd := h.nodup
  have hp := h.primes
  have hmin := h.min
  rw [hf] at hd hp hmin
  have hm : 3 ≤ log N * v (I ++ seven) :=
    hmin.trans (mul_le_mul_of_nonneg_left (v_mono fun p h => (hp p h).2)
      (log_natCast_nonneg _))
  have hu : (tReflectedSample c N P key C).unitMass = 0.2814 := by
    simp [Sample.unitMass,tReflectedSample,Sample.M]
  apply Sample.LatticeBounds.lattice (k:=9*log N)
  refine ⟨h.large,h.scale,by exact Nat.one_pos,fun p h' => h.late p
    (by simp [he,ha.subset h']),by linarith only [h.large],cap_small h.large hm,?_,?_,?_⟩
  · intro K hk
    rw [hu]
    have hs := (hk.trans ha).trans (List.sublist_append_left J (I ++ seven))
    have hA : ∀ p ∈ A, Nat.Prime p := fun p hp' =>
      (hp p (List.mem_append_left _ (ha.subset hp'))).1
    have hK : ∀ p ∈ K, Nat.Prime p := fun p hm => hA p (hk.subset hm)
    have hm : (K.prod:ℝ) ≤ A.prod := by
      exact_mod_cast Nat.le_of_dvd (list_primes_pos hA)
        hk.prod_dvd_prod
    have hlog := (log_le_log (by exact_mod_cast list_primes_pos hK : (0:ℝ)<K.prod)
      hm).trans hcut
    exact flex_tReflection_mixed h.positive h.cutoff h.support h.height (hd.sublist hs)
      (fun p h => (hp p (hs.subset h)).1) (fun p h => hact p (hk.subset h))
      (fun p h => (hp p (hs.subset h)).2) I h.high hlog
  · intro K hk
    rw [hu]
    have h' := h.reference_bound (B:=1) zero_le_one he (hk.trans ha)
      (fun a _ _ => (prob_range (hd.sublist (List.sublist_append_right J (I ++ seven)))
        (fun p h => (hp p (by simp [h])).2)).2.1)
    rw [one_mul] at h'
    exact h'
  · rw [hu]
    exact h.reference_main he ha
end FlexInput
end SpectralChen.Resolvent
namespace ChenTent.Late.Flex
open Real SpectralChen.Resolvent
def price (N d : ℕ) : ℝ := 1.7 * spacingPrice N d
theorem price_cost (N : ℕ) : ModulusCost (price N) := by
  have h := spacing_cost N
  refine ⟨fun d => mul_nonneg (by norm_num) (h.pos d),
    fun p d hp => mul_le_mul_of_nonneg_left (h.down p d hp) (by norm_num), ?_⟩
  intro p d hp
  unfold price
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.up p d hp) (by norm_num)
end ChenTent.Late.Flex
namespace SpectralChen
namespace Intervals.Rows.Ordered
namespace Cell
open Real SignedReflection.Targets ChenTent.Late.Flex
variable {N d : ℕ} {L r : ℝ}
theorem flex_price (hl : 1000 ≤ L) (hd : log d ≤ L/2) :
    Moment.price (0.60+0.5*log d) 0.5 ≤ 0.017*L^2 := by
  have h0 := log_natCast_nonneg d
  have h : 0.60 + 0.5*log d ≤ 0.2506*L := by linarith
  have hs := pow_le_pow_left₀ (by linarith : 0 ≤ 0.60+0.5*log d) h 2
  unfold Moment.price
  nlinarith only [h,hs,hl,show 1000*L ≤ L^2 by nlinarith]
set_option maxHeartbeats 5000000 in
theorem flex_cost (g : GRH) (N d : ℕ) (hl : 1000 ≤ L) :
    (cell L hl).cost N d ≤ 1.16 + 2*√(exp (L/3)/d) := by
  have h := (cell L hl).finite_cost g (by simp only [cell]; linarith)
    (by simp only [cell]; linarith) N d
  simp only [cell,show L-2*(L/3)=L/3 by ring] at h
  have ht : log (L/3/(0.089*L)) ≤ 1.34 := by
    have hp : 0 < L := by linarith
    apply (log_le_iff_le_exp (by positivity)).mpr
    rw [show L/3/(0.089*L)=1000/267 by field_simp; ring]
    calc
      _ ≤ (2.718:ℝ) * (1.085:ℝ)^4 := by norm_num
      _ ≤ exp 1 * (exp 0.085)^4 := by
        apply mul_le_mul (by linarith only [exp_one_gt_d9]) _ (by norm_num) (exp_pos _).le
        exact pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp (0.085:ℝ)]) _
      _ = exp 1.34 := by rw [← exp_nat_mul,←exp_add]; norm_num
  refine h.trans (sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  rw [mul_div_assoc 2 (exp (L/3))]
  have hu := Real.sq_sqrt (show 0 ≤ exp (L/3)/d by positivity)
  nlinarith only [hu,ht,sqrt_nonneg (exp (L/3)/d),sq_nonneg (√(exp (L/3)/d))]
set_option maxHeartbeats 5000000 in
theorem tFlex_error (g : GRH) (hl : 1000 ≤ log N) (hr : 80 ≤ r) (hr' : r ≤ 0.19 * log N)
    (hd : d ∣ P (exp r)) (hc : N.Coprime d) (hs : (d:ℝ) ≤ √(N:ℝ)) :
    let c := cell (log N) hl
    |c.tL N (residue N d) - c.tL N (reference d)| / ((N:ℝ)/6) ≤
      ChenTent.Late.Flex.price N d := by
  intro c
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hl
    norm_num at hl
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have hL : 0 < log N := by linarith
  have hD : 2 ≤ exp r := by linarith [add_one_le_exp r]
  have hY : exp r ≤ exp (c.Y-c.h) := exp_le_exp.mpr (by
    change r ≤ log N / 3 - 1/64
    linarith)
  have hd' : log d ≤ log N / 2 := by
    have ho := modulus_odd hd
    have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by obtain ⟨k,hk⟩ := ho; omega)
    simpa [Real.log_sqrt hN.le] using log_le_log hd0 hs
  have ht := c.finite_T5 g.complete rfl
    (by simp only [lo,c,cell]; linarith)
    (by simp only [U,c,cell]; linarith)
    (by simp only [lo,hi,U,c,cell]; linarith) d
  have he := c.tT8_T9 (ChenTent.Late.band (large_nat hl)) hn (cell_z _ hl) hD hY hd hc
    (by norm_num) (by norm_num) ht
  refine (div_le_div_of_nonneg_right he (by positivity : 0 ≤ (N:ℝ)/6)).trans ?_
  trans 100 * ((3*log N/(2*√(N:ℝ))) * (c.cost N d * Moment.price (0.60+0.5*log d) 0.5))
  · apply le_of_eq
    rw [show c.b = log N from rfl]
    have hs' := sqrt_pos.mpr hN
    field_simp
    rw [Real.sq_sqrt hN.le]
    ring
  unfold ChenTent.Late.Flex.price SpectralChen.Resolvent.spacingPrice
  have hh := mul_le_mul_of_nonneg_left (flex_price hl hd')
    (show 0 ≤ c.cost N d from sqrt_nonneg _)
  have hh' := hh.trans (mul_le_mul_of_nonneg_right (flex_cost g N d hl) (by positivity))
  linarith only [mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ 3*log N/(2*√(N:ℝ)))]
end Cell
namespace Shift
open Real SmoothingLimit
set_option maxHeartbeats 5000000 in
private lemma span_mid {r : ℝ} (hr : 4.4 ≤ r) (ht : r ≤ 192) :
    0.0572*r ≤ 0.271 + r^2*(0.068*(20/(20^2+r^2))) +
      r^2*(0.110*(128/(128^2+r^2))) := by
  have h₀ : 0 < 20^2+r^2 := by positivity
  have h₁ : 0 < 128^2+r^2 := by positivity
  let P : ℝ := (2710-572*r)*(20^2+r^2)*(128^2+r^2) +
    680*20*r^2*(128^2+r^2)+1100*128*r^2*(20^2+r^2)
  have hp : 0 ≤ P := by
    rcases le_total r 16 with h|h
    · have hl : 0 ≤ r-4 := by linarith only [hr]
      have hu : 0 ≤ 16-r := by linarith only [h]
      have hi : P*(16-4)^5 =
          7384857600*(r-4)^0*(16-r)^5 +
          18048571392*(r-4)^1*(16-r)^4 +
          30621602304*(r-4)^2*(16-r)^3 +
          45018011136*(r-4)^3*(16-r)^2 +
          36461826048*(r-4)^4*(16-r)^1 +
          11259371520*(r-4)^5*(16-r)^0 := by unfold P; ring
      apply nonneg_of_mul_nonneg_left _ (by norm_num : (0:ℝ) < (16-4)^5)
      rw [hi]
      positivity
    · have hl : 0 ≤ r-16 := by linarith only [h]
      have hu : 0 ≤ 192-r := by linarith only [ht]
      have hi : P*(192-16)^5 =
          11259371520*(r-16)^0*(192-r)^5 +
          347210653696*(r-16)^1*(192-r)^4 +
          3806906818560*(r-16)^2*(192-r)^3 +
          3945239371776*(r-16)^3*(192-r)^2 +
          104644029382656*(r-16)^4*(192-r)^1 +
          7573695496192*(r-16)^5*(192-r)^0 := by unfold P; ring
      apply nonneg_of_mul_nonneg_left _ (by norm_num : (0:ℝ) < (192-16)^5)
      rw [hi]
      positivity
  unfold P at hp
  field_simp
  linarith only [hp]
set_option maxHeartbeats 5000000 in
theorem tent35_bound {r w : ℝ} (hr : 0 ≤ r) (h₀ : w ≤ 0.554)
    (h₁ : r*w ≤ 0.0572) (h₂ : r^2*w ≤ 11) :
    w ≤ 0.398*(0.7/(0.7^2+r^2)) + 0.068*(20/(20^2+r^2)) + 0.110*(128/(128^2+r^2)) := by
  rw [← mul_div_assoc]
  have hs : 0 < 0.7^2+r^2 := by positivity
  have hl : 0 < 20^2+r^2 := by positivity
  have hu : 0 < 128^2+r^2 := by positivity
  by_cases h : r ≤ 4.4
  · refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ((le_div_iff₀ hs).mpr ?_) (by positivity)) (by positivity)
    rcases le_total r 0.11 with he|he
    · nlinarith only [mul_le_mul_of_nonneg_right h₀ hs.le,pow_le_pow_left₀ hr he 2]
    apply le_of_mul_le_mul_left _ (by linarith : 0 < r)
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hs.le,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr he),he]
  have h₃ : 0.271 ≤ r^2*(0.398*0.7/(0.7^2+r^2)) := by
    rw [← mul_div_assoc,le_div_iff₀ hs]
    nlinarith
  have hr0 : 0 < r := by linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < r^2)
  rw [mul_add,mul_add]
  rcases le_total r 192 with he|he
  · exact (show r^2*w ≤ 0.0572*r by nlinarith only [mul_le_mul_of_nonneg_right h₁ hr]).trans
      ((span_mid (by linarith only [h]) he).trans (add_le_add (add_le_add h₃ le_rfl) le_rfl))
  have hv : 1.34 ≤ r^2*(0.068*(20/(20^2+r^2))) := by
    field_simp
    nlinarith
  have hz : 9.74 ≤ r^2*(0.110*(128/(128^2+r^2))) := by
    field_simp
    nlinarith
  linarith only [h₂,h₃,hv,hz]
set_option maxHeartbeats 5000000 in
theorem tent35_domination {u A B v : ℝ} (hu : 35 ≤ u) (hA : A-u = 1/96)
    (hAB : A ≤ B) (hB : v-B = 1/96) (hv : v ≤ 1.74*u) (τ : ℝ)
    {ρ : ℂ} (hρ : ρ.re = 1/2) :
    ‖smoothlimit_laplace (smoothlimit_window u A B v τ) ρ‖ ≤
      0.398*K 0.7 τ ρ + 0.068*K 20 τ ρ + 0.110*K 128 τ ρ := by
  have hu0 : 0 < u := by linarith
  obtain ⟨h₀,h₁,h₂⟩ := smoothlimit_window_envelopes (τ:=τ) hu0
    (by linarith : u < A) hAB (by linarith : B < v) hρ
  rw [hA,hB] at h₂
  have ha : log (v/u) ≤ 0.554 := by
    have hv0 : 0 < v := by linarith
    refine (log_le_log (by positivity) ((div_le_iff₀ hu0).mpr hv)).trans ?_
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.74^5/2^4)
    rw [log_div (by positivity) (by positivity),log_pow,log_pow] at h
    push_cast at h
    linarith [log_two_lt_d9]
  have hb : 2/u ≤ 0.0572 := (div_le_iff₀ hu0).mpr (by linarith)
  have hc : (2/(1/96)+2/(1/96))/u+5/u^2 ≤ 11 := by
    field_simp
    nlinarith
  simpa only [K,sq_abs] using tent35_bound (abs_nonneg _) (h₀.trans ha) (h₁.trans hb) (h₂.trans hc)
variable {q : ℕ} {s : ℝ}
set_option maxHeartbeats 5000000 in
theorem euler_atleast_20 (χ : DirichletCharacter ℂ q) (t : ℝ) (hs : 20 ≤ s) :
    ‖euler χ s t‖ ≤ 0.08 := by
  have he (n : ℕ) : ‖term χ s t n‖ ≤ 0.08 * ‖term χ 2 t n‖ := by
    rcases n with _ | _ | n
    · simp [term,weighted,SmoothingLimit.smoothlimit_gm_coefficient]
    · simp [term,weighted,SmoothingLimit.smoothlimit_gm_coefficient]
    let x := (↑(n+2:ℕ):ℝ)
    have h := log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ x by unfold x; push_cast; linarith)
    have h' : exp (-((s-2))*log x) ≤ 0.08 := by
      rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      nlinarith [add_one_le_exp ((s-2)*log x),log_two_gt_d9]
    rw [term,term,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg
      (exp_pos _).le,Real.norm_of_nonneg (exp_pos _).le]
    change ‖_‖ * exp (-s*log x) ≤ 0.08 * (‖_‖ * exp (-2*log x))
    rw [show -s*log x = -(s-2)*log x + -2*log x by ring,exp_add,mul_left_comm (0.08:ℝ)]
    gcongr
  have h := term_sum χ (by linarith : (1:ℝ)<s) t
  refine (norm_tsum_le_tsum_norm h).trans ((h.tsum_le_tsum he ((term_sum χ
    (by norm_num : (1:ℝ)<2) t).mul_left _)).trans ?_)
  rw [tsum_mul_left]
  linarith [sum_two χ t]
variable [NeZero q] {χ : DirichletCharacter ℂ q}
set_option maxHeartbeats 5000000 in
theorem mass_at_20 (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh) (t : ℝ) :
    mass χ 20 t ≤ 0.5*log ((q:ℝ)*(4+|t|)) + 0.30 := by
  have h₂ := mass_bound hq hp grh (by norm_num : (2:ℝ) ≤ 20.5) t
  rw [show (20.5:ℝ)-1/2 = 20 by norm_num] at h₂
  have he := log_le_log (by positivity : (0:ℝ)<20.5+2+|t|)
    (show 20.5+2+|t| ≤ (2:ℝ)^3*(4+|t|) by linarith [abs_nonneg t])
  rw [log_mul (by positivity) (by positivity),log_pow] at he
  push_cast at he
  have hq0 : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [log_mul hq0.ne' (by positivity)]
  linarith only [h₂,he,log_pi,log_two_lt_d9,euler_atleast_20 χ t (by norm_num : (20:ℝ)≤20.5)]
set_option maxHeartbeats 5000000 in
theorem mass_at_128 (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh) (t : ℝ) :
    mass χ 128 t ≤ 0.5*log ((q:ℝ)*(4+|t|)) + 1.22 := by
  have h₂ := mass_bound hq hp grh (by norm_num : (2:ℝ) ≤ 128.5) t
  rw [show (128.5:ℝ)-1/2 = 128 by norm_num] at h₂
  have he := log_le_log (by positivity : (0:ℝ)<128.5+2+|t|)
    (show 128.5+2+|t| ≤ (2:ℝ)^6*(4+|t|) by linarith [abs_nonneg t])
  rw [log_mul (by positivity) (by positivity),log_pow] at he
  push_cast at he
  have hq0 : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [log_mul hq0.ne' (by positivity)]
  linarith only [h₂,he,log_pi,log_two_lt_d9,euler_atleast_50 χ t (by norm_num : (50:ℝ)≤128.5)]
theorem tent35_mass_pair (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh) (τ : ℝ) :
    0.398*mass χ 0.7 τ + 0.068*mass χ 20 τ + 0.110*mass χ 128 τ ≤
      0.288*log ((q:ℝ)*(4+|τ|)) + 1.68 := by
  linarith only [mass_fifth hq hp grh τ,mass_at_20 hq hp grh τ,mass_at_128 hq hp grh τ]
end Shift
section
open Finset Real SmoothingLimit SpectralChen.Intervals.Fourier
namespace Shift
set_option maxHeartbeats 5000000 in
theorem tent35_critical {u A B v : ℝ} (hu : 35 ≤ u) (hA : A-u = 1/96)
    (hAB : A ≤ B) (hB : v-B = 1/96) (hv : v ≤ 1.74*u) (τ : ℝ)
    {q : ℕ} [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ‖∑' ρ, GoldbachR581.dirichletCriticalZeroTerm χ
      (smoothlimit_laplace (smoothlimit_window u A B v τ)) ρ‖ ≤
      0.288*log ((q:ℝ)*(4+|τ|)) + 1.68 := by
  classical
  let W := smoothlimit_laplace (smoothlimit_window u A B v τ)
  have h₁ := (density_sum hp (by norm_num : (0:ℝ)<0.7) τ).mul_left 0.398
  have h₂ := (density_sum hp (by norm_num : (0:ℝ)<20) τ).mul_left 0.068
  have h₃ := (density_sum hp (by norm_num : (0:ℝ)<128) τ).mul_left 0.110
  have hm (z : ℂ) : ‖GoldbachR581.dirichletCriticalZeroTerm χ W z‖ ≤
      0.398*density χ (0.7) τ z + 0.068*density χ 20 τ z + 0.110*density χ 128 τ z := by
    rw [← smoothlimit_gm_term_eq,norm_mul,density,density,density,mul_left_comm (0.398:ℝ),
      mul_left_comm (0.068:ℝ),mul_left_comm (0.110:ℝ),← mul_add,← mul_add]
    by_cases hz : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0
    · exact mul_le_mul_of_nonneg_left
        (tent35_domination hu hA hAB hB hv τ (smoothlimit_gm_line grh hp hz)) (norm_nonneg _)
    simp [smoothlimit_gm_multiplicity,hz]
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm ((h₁.add h₂).add h₃)
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hm ((h₁.add h₂).add h₃)).trans ?_)
  rw [(h₁.add h₂).tsum_add h₃,h₁.tsum_add h₂,tsum_mul_left,tsum_mul_left,tsum_mul_left]
  exact tent35_mass_pair hq hp grh τ
set_option maxHeartbeats 5000000 in
theorem tent35_window {u A B v : ℝ} (hu : 35 ≤ u) (hA : A-u = 1/96)
    (hAB : A ≤ B) (hB : v-B = 1/96) (hv : v ≤ 1.74*u) (τ : ℝ)
    {q : ℕ} [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ) (smoothlimit_window u A B v τ)‖ ≤
      0.288*log ((q:ℝ)*(4+|τ|)) + 1.682 := by
  have hu0 : 0 < u := by linarith
  have huA : u < A := by linarith
  have hBv : B < v := by linarith
  rw [smoothlimit_gm_window_formula grh hp hu0 huA hAB hBv τ,ite_eq_right hq,zero_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  exact (add_le_add (Middle.trivial_bound (by linarith) huA hAB hBv (by linarith) τ χ)
    (tent35_critical hu hA hAB hB hv τ hq grh hp)).trans_eq (by ring)
end Shift
namespace Cell
variable (c : Cell)
set_option maxHeartbeats 5000000 in
theorem tent35_T5_strong (grh : smoothlimit_grh) (hh : c.h = 1/96) (hu : 35 ≤ c.lo)
    (h : c.Y ≤ c.U) (hv : c.hi ≤ 1.74*c.lo) (d : ℕ) :
    c.T5 d 0.288 2.17 := by
  classical
  intro τ f hf χ hχ
  obtain ⟨hf',hf⟩ := mem_erase.mp hf
  have : NeZero f := ⟨(Nat.pos_of_mem_divisors hf).ne'⟩
  have hb := Shift.tent35_window hu (show c.Y-c.lo = 1/96 by unfold lo; linarith) h
    (show c.hi-c.U = 1/96 by unfold hi; linarith) hv τ hf' (χ := χ) grh
    (mem_filter.mp hχ).2
  have he := c.tent33_power (by linarith only [hu]) h hv χ τ
  rw [norm_sub_rev] at he
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he hb).trans (by linarith))
theorem tent35_T5 (grh : smoothlimit_grh) (hh : c.h = 1/96) (hu : 35 ≤ c.lo)
    (h : c.Y ≤ c.U) (hv : c.hi ≤ 1.74*c.lo) (d : ℕ) :
    c.T5 d 0.288 2.17 :=
  c.tent35_T5_strong grh hh hu h hv d
end Cell
end
end Intervals.Rows.Ordered
namespace Resolvent.Finite.Central3
open Lanes Real SignedReflection.Targets
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals SmoothingLimit
variable {z : OpeningGroup} {P J : List ℕ} {N : ℕ} {t key ξ C M : ℝ} {c : Cell}
set_option maxHeartbeats 5000000 in
theorem Plan.narrow {H S G m : ℝ} (g : GRH) (grh : smoothlimit_grh)
    (hL : 42 ≤ log N) (hH : c.b ≤ H) (hw : log N ≤ c.b) (ht : t ≤ log N/2)
    (hD : 2 ≤ exp ξ) (hY : ξ ≤ c.Y-c.h)
    (hr : ∀ p ∈ P ++ seven, (p:ℝ) ≤ exp ξ)
    (hs : Fourier.mass (c.short N) ≤ S)
    (hh : c.h = 1/96) (hu : 35 ≤ c.lo) (hy : c.Y ≤ c.U) (hv : c.hi ≤ 1.74*c.lo)
    (hwide : 28.75 ≤ c.b-2*c.Y) (hZ : 6.25 ≤ c.Z)
    (hg : G ≤ t-c.b+2*c.Y+3.21875) (hm : 0 < m) (hM : m ≤ M) :
    Plan c N P ξ t H S G m M := by
  refine ⟨hL,hH,hw,ht,hD,hY,hr,hs,c.tent35_T5 grh hh hu hy hv,?_,hm,hM,?_,
    spaced_spacing g hwide hZ N⟩
  · simp only [spacedCell]
    linarith only [hg]
  · unfold Cell.z
    linarith only [hZ,add_one_le_exp c.Z]
end Resolvent.Finite.Central3
end SpectralChen
namespace ChenTent.Late.Flex
open Real SpectralChen.Resolvent
variable {N m : ℕ} {L s : ℝ}
def shiftQ : ℕ := 67000000
theorem shiftQ_pos : 0 < shiftQ := by decide
set_option maxHeartbeats 5000000 in
theorem shiftQ_log : 18 ≤ log shiftQ ∧ log shiftQ ≤ 18.1 := by
  have hp : 0 < (shiftQ:ℝ) := Nat.cast_pos.mpr shiftQ_pos
  rw [le_log_iff_exp_le hp,log_le_iff_le_exp hp]
  constructor
  · calc
      _ = (exp 1)^18 := by rw [← exp_nat_mul]; norm_num
      _ ≤ (2.719:ℝ)^18 := pow_le_pow_left₀ (exp_pos _).le
        (by linarith only [exp_one_lt_d9]) _
      _ ≤ _ := by norm_num [shiftQ]
  · calc
      _ ≤ (2.718:ℝ)^18 * 1.1 := by norm_num [shiftQ]
      _ ≤ (exp 1)^18 * exp 0.1 :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _)
          (by linarith only [add_one_le_exp 0.1]) (by norm_num) (by positivity)
      _ = _ := by rw [← exp_nat_mul,← exp_add]; norm_num
set_option maxHeartbeats 5000000 in
theorem exp_budget (hL : 1000 ≤ L) : 658503 * L^3 ≤ exp (0.015*L+19.2) := by
  have he : (87000:ℝ) ≤ exp 11.4 := by
    calc
      _ ≤ (2.718:ℝ)^11 * (1.1:ℝ)^4 := by norm_num
      _ ≤ (exp 1)^11 * (exp 0.1)^4 :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _)
          (pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp 0.1]) _)
          (by norm_num) (by positivity)
      _ = _ := by rw [← exp_nat_mul,← exp_nat_mul,← exp_add]; norm_num
  have h : 87*L ≤ exp (0.005*L+6.4) := by
    have hp := mul_le_mul_of_nonneg_left (add_one_le_exp (0.005*L+6.4-11.4))
      (by norm_num : (0:ℝ) ≤ 87000)
    have hh := mul_le_mul_of_nonneg_right he (exp_pos (0.005*L+6.4-11.4)).le
    rw [← exp_add,add_sub_cancel] at hh
    linarith only [hp,hh,hL]
  have hc := pow_le_pow_left₀ (by linarith only [hL]) h 3
  rw [← exp_nat_mul,show ((3:ℕ):ℝ) * (0.005*L+6.4) = 0.015*L+19.2 by push_cast; ring] at hc
  exact (show 658503 * L^3 = (87*L)^3 by ring).le.trans hc
set_option maxHeartbeats 5000000 in
theorem spacing_saving (hn : 0 < N) (hm : 0 < m) (hL : 1000 ≤ log N)
    (hs : 1 ≤ s) (h : 3.24*s ≤ 0.485*log N - 18 - log m) :
    (m:ℝ) / √N ≤ exp (-0.015*log N-19.2-2*s) ∧
      (m:ℝ) / √N * √(exp (log N/3)/m) ≤ exp (-0.015*log N-19.2-2*s) / 50 := by
  have hN : 0 < (N:ℝ) := by positivity
  have hx : 0 < (m:ℝ) := by positivity
  have hr : 0 < √N := by positivity
  constructor
  · rw [← log_le_log_iff (by positivity) (exp_pos _),log_div hx.ne' hr.ne',
      log_sqrt hN.le,log_exp]
    linarith only [hs,hL,h]
  · have he : (50:ℝ) ≤ exp 4 := calc
      _ ≤ (2.7:ℝ)^4 := by norm_num
      _ ≤ (exp 1)^4 := pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _
      _ = exp 4 := by rw [← exp_nat_mul]; norm_num
    refine le_trans ?_ (div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) he)
    rw [← exp_sub]
    rw [← log_le_log_iff (by positivity) (exp_pos _),
      log_mul (by positivity) (by positivity),log_div hx.ne' hr.ne',
      log_sqrt hN.le,log_sqrt (by positivity),log_div (exp_pos _).ne' hx.ne',log_exp,log_exp]
    linarith only [hL,h,log_natCast_nonneg m]
set_option maxHeartbeats 5000000 in
theorem seven_scale (hn : 0 < N) (hm : 0 < m) (hl : 1000 ≤ log N)
    (hs : 1 ≤ s) (h : 3.24*s ≤ 0.485*log N - 18 - log m) :
    ((m:ℝ) / 0.2814) * (128 * 1.001 * price N m) / (1.005 * v seven) ≤ base s ∧
    (m:ℝ) * seven.prod ≤ √N := by
  have hN : 0 < log N := by linarith only [hl]
  refine ⟨?_,?_⟩
  · obtain ⟨ha,hb⟩ := spacing_saving hn hm hl hs h
    have h₁ := mul_le_mul_of_nonneg_right ha (pow_nonneg hN.le 3)
    have h₂ := mul_le_mul_of_nonneg_right hb (pow_nonneg hN.le 3)
    have h₃ := mul_le_mul_of_nonneg_left (exp_budget hl) (exp_pos (-0.015*log N-19.2-2*s)).le
    rw [← exp_add,show -0.015*log N -19.2- 2*s + (0.015*log N+19.2) = -2*s by ring] at h₃
    rw [v_seven]
    unfold price spacingPrice base
    simp only [div_eq_mul_inv,mul_inv_rev] at h₁ h₂ ⊢
    linarith only [h₁,h₂,h₃,exp_pos (-2*s)]
  · have hn' : (0:ℝ) < N := by positivity
    have hm' : (0:ℝ) < m := by positivity
    have hx : (m:ℝ) * exp 19.4 ≤ √N := by
      rw [← log_le_log_iff (by positivity) (by positivity),log_mul hm'.ne' (exp_pos _).ne',
        log_exp,log_sqrt hn'.le]
      linarith only [h,hl,hs]
    exact (mul_le_mul_of_nonneg_left ((show (seven.prod:ℝ) ≤ 260000000 by
      norm_num [seven]).trans exp194) hm'.le).trans hx
theorem seven_time (D : Sample) (A : List ℕ) (hk : 3.24 * v seven ≤ D.key)
    (hs : 1 ≤ (D.node [] A).1) : 3.24 * (D.node [] A).1 ≤ D.time A := by
  have hv : 0 < v seven := by rw [v_seven]; norm_num
  have hp : 0 < D.key := by linarith only [hk,hv]
  have ha : 3.24 ≤ D.key / v seven := (le_div_iff₀ hv).mpr hk
  have he : (D.node [] A).1 = D.time A / (D.key / v seven) := rfl
  exact (mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ (D.node [] A).1)).trans_eq
    (by rw [he,mul_div_cancel₀ _ (div_pos hp hv).ne'])
end ChenTent.Late.Flex
namespace SpectralChen.Resolvent
section
open ChenTent.Late.Flex
def Sample.delayed (D : Sample) : Sample :=
  { D with
    Q := shiftQ
    μ := (1 / (shiftQ.totient:ℝ)) • D.μ
    μ₀ := (1 / (shiftQ.totient:ℝ)) • D.μ₀ }
theorem Sample.delayed_E (D : Sample) (hQ : D.Q = 1) (I A : List ℕ) :
    D.delayed.E I A = D.E I A := by
  have ht : 0 < (shiftQ.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr shiftQ_pos)
  rw [Sample.E,show D.delayed.lam = D.lam from rfl]
  simp only [Sample.E,SignedStep.measure,Sample.factor,Sample.delayed,Sample.M,
    hQ,Nat.totient_one,Nat.cast_one,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul]
  field_simp
  ring
end
section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos tripleWeight)
open Real
namespace FlexInput
variable {c : Cell} {N : ℕ} {P : List ℕ} {C key : ℝ}
    (h : FlexInput c N P C)
include h
open ChenTent.Late.Flex
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem main_bound (hest : (tReflectedSample c N P key C).delayed.Estimates)
    (hclock : key / v (P ++ seven) ≤ 1.005 * (0.154 * log N))
    (hratio : 0.2814 * C * v (P ++ seven) ≤ 0.162795 * V N c.z) :
    tReflection c N (prefixMask N (P ++ seven)) ≤ 0.19324 * V N c.z := by
  have hv : 0 < v (P ++ seven) := (prob_range (N:=N) h.nodup
    (fun p hm => (h.primes p hm).2)).2.2
  have hk : 0 < key := hest.positive
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one h.scale
  have hL := h.high
  have hs : Fine128.x 386 ≤ ((tReflectedSample c N P key C).delayed.node P []).1 := by
    change Fine128.x 386 ≤ (0.485*log N - (log shiftQ + 0)) / (key/v (P++seven))
    rw [le_div_iff₀ (by positivity)]
    norm_num [Fine128.x]
    linarith only [hL,hclock,shiftQ_log.2]
  have hp := hest.root128 (b:=false) (i:=386) (by decide) (by decide) hs
  have hpt : Fine128.points false 386 = 186067261 := by decide +kernel
  rw [hpt] at hp
  have ha := h.reference_main (I:=P) (J:=[]) (A:=[]) (by simp) (by simp)
  have he : Sample.mixed N P [] = prefixMask N (P++seven) := by
    funext ω; simp [Sample.mixed,bits]
  rw [he,List.map_nil,List.prod_nil,mul_one] at ha
  let D := tReflectedSample c N P key C
  have hf : D.factor [] = 1 / (C * 0.2814) := by
    change (↑(Nat.totient 1):ℝ) / (C * 0.2814) * 1 = _
    simp
  change D.delayed.E P [] / (1.005*v (P++seven)) ≤ (186067261:ℕ)/ (1000000000:ℝ) at hp
  rw [Sample.delayed_E D rfl] at hp
  simp only [Sample.E,SignedStep.measure,hf,SignedStep.packet,mul_one,LinearMap.sub_apply] at hp
  change 1 / (C*0.2814) * (tReflection c N (prefixMask N (P ++ seven)) -
    tReflectedRef c N P (prefixMask N (P ++ seven))) / (1.005*v (P++seven)) ≤ _ at hp
  norm_num at hp
  field_simp at hp
  linarith only [hp,ha,hratio,V_pos N c.z]
set_option maxHeartbeats 5000000 in
theorem triple_bound (hl : 1000 ≤ log N)
    (hcover : ∀ p ∈ P ++ seven, (p:ℝ) ≤ exp (0.19*log N))
    (hest : (tReflectedSample c N P key C).delayed.Estimates)
    (hclock : key / v (P ++ seven) ≤ 1.005 * (0.154 * log N))
    (hratio : 0.2814 * C * v (P ++ seven) ≤ 0.162795 * V N c.z) :
    Cell.tTripleWeight N c.z c.y ≤ 0.19324 * B .first N c.z := by
  let F := fun u => prefixMask N (P ++ seven) (residue N u)
  have hpos : ∀ u, 0 ≤ F u := by
    intro u
    simpa only [Sample.mixed,bits,List.map_nil,List.prod_nil,mul_one,F]
      using residue_nonnegative N u P []
  have ht : c.Target N (exp (0.19*log N)) F := by
    intro t hm ht _
    have hrow := SpectralChen.Intervals.Rows.mem_rows.mp hm
    have hn := hrow.1
    have hp := hrow.2.1
    have hlt : N-t < N := by have := hp.pos; omega
    unfold F
    rw [mask_value _ hlt]
    apply ite_eq_left
    intro p hpr
    refine Or.inr ?_
    rw [Nat.sub_sub_self hn.le]
    intro hd
    have hpt := (Nat.prime_dvd_prime_iff_eq (h.primes p hpr).1 hp).mp hd
    exact ht.not_ge (hpt ▸ hcover p hpr)
  have hmain := h.main_bound hest hclock hratio
  rw [tReflection_eq,div_le_iff₀ (by have := h.positive; positivity)] at hmain
  have hn : 100000 ≤ N := ChenTent.Late.Flex.large_nat hl
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hD : exp (0.19*log N) ≤ ((N/4:ℕ):ℝ) := by
    have h₁ : 5 ≤ exp (0.81*log N) := by
      linarith only [hl,add_one_le_exp (0.81*log N)]
    have h₂ := mul_le_mul_of_nonneg_left h₁ (exp_pos (0.19 * log N)).le
    rw [←exp_add,show 0.19*log N + 0.81*log N = log N by ring,exp_log hN] at h₂
    have h₃ : (N:ℝ) ≤ 5*((N/4:ℕ):ℝ) := by exact_mod_cast (show N ≤ 5*(N/4) by omega)
    linarith only [h₂,h₃]
  apply (c.tTest (by omega) h.height.symm.le hD hpos ht).trans
  change c.tL N F ≤ _ at hmain
  unfold B
  linarith only [hmain]
end FlexInput
end
end SpectralChen.Resolvent
namespace SignedReflection
namespace Packets.HalfLine
section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent
open SignedReflection.Reciprocal.Clock
open SignedReflection.Targets
open Real Finset
variable {N : ℕ} {A J : List ℕ} {C : ℝ}
open ChenTent.Late.Flex
variable {r : ℝ}
def flexData (N : ℕ) (hL : 1000 ≤ log N) (r C : ℝ) : Sample :=
  tReflectedSample (cell (log N) hL) N (P r)
    (key r (P r)) C
set_option maxHeartbeats 5000000 in
theorem flex_monomials (G : GRH) (hL : 1000 ≤ log N) (hr : 80 ≤ r) (hu : r ≤ 0.19 * log N)
    (ha : A.Sublist (P r)) (hm : (A.prod:ℝ) * seven.prod ≤ √N) (C : ℝ) :
    ProductBound N ((flexData N hL r C).μ - (flexData N hL r C).μ₀)
      (A ++ seven) (ChenTent.Late.Flex.price N) := by
  have hr' : 15 ≤ r := by linarith
  have hsub := (ha.append_right seven).subset
  have hpr : ∀ p ∈ A ++ seven, Nat.Prime p :=
    fun _ hp => ((mem_P_seven hr').mp (hsub hp)).1
  intro J hJ hjs hactive
  have hp : ∀ p ∈ J, Nat.Prime p := fun p h => hpr p (hjs h)
  have hjp := List.Subset.trans hjs hsub
  have hdiv := product_divisor hr' hJ hjp
  have hcap : (J.prod:ℝ) ≤ √N := by
    have hd := Nat.le_of_dvd (list_primes_pos hpr) (dvd_prod_subset hJ hjs)
    have hj := (Nat.cast_le (α:=ℝ)).mpr hd
    rw [List.prod_append,Nat.cast_mul] at hj
    exact hj.trans hm
  have hc : N.Coprime J.prod := list_coprime fun p h =>
    ((hp p h).coprime_iff_not_dvd.mpr (hactive p h)).symm
  have h := Cell.tFlex_error G hL hr hu hdiv hc hcap
  change |(tReflection (cell (log N) hL) N -
    tReflectedRef (cell (log N) hL) N (P r)) (bits N J)| ≤ _
  rw [tReflected_trace (P_seven_nodup _) hJ hjp hp hactive,abs_div,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (N:ℝ)/6)]
  exact h
set_option maxHeartbeats 5000000 in
theorem flex_spectrum (G : GRH) (hn : 4 ≤ N) (hL : 1000 ≤ log N) (hr : 80 ≤ r)
    (hu : r ≤ 0.19 * log N) (hC : 1 ≤ C) (ha : A.Sublist (P r))
    (hs : 1 ≤ ((flexData N hL r C).delayed.node [] A).1) :
    |((flexData N hL r C).delayed.node [] A).2| ≤
      base ((flexData N hL r C).delayed.node [] A).1 := by
  let D := flexData N hL r C
  have hp : ∀ p ∈ A, Nat.Prime p := fun p h => (mem_P.mp (ha.subset h)).1
  have hk : 3.24*v seven ≤ D.delayed.key := by rw [v_seven]; exact (short_P_base G hr).le
  have hm := list_primes_pos hp
  have htime := ChenTent.Late.Flex.seven_time D.delayed A hk hs
  have ht : 3.24*(D.delayed.node [] A).1 ≤ 0.485*log N - 18 - log A.prod := by
    change 3.24*(D.delayed.node [] A).1 ≤
      0.485*log N - (log shiftQ + (A.map (fun p => log p)).sum) at htime
    rw [sum_log_prod hp] at htime
    linarith only [htime,shiftQ_log.1]
  obtain ⟨hprice,hmod⟩ := ChenTent.Late.Flex.seven_scale (by omega : 0 < N) hm hL hs ht
  have hmono := flex_monomials G hL hr hu ha hmod C
  have hnd := (P_seven_nodup _).sublist (ha.append_right seven)
  have hrow := hmono.flex_seven_bound (ChenTent.Late.Flex.price_cost N) D hL
    (fun p h => p_odd p (ha.subset h)) hnd (List.Subset.refl _)
  have hCM : 0.2814 ≤ D.C * D.M := by
    change (0.2814:ℝ) ≤ C * 0.2814
    linarith only [hC]
  obtain ⟨hfn,hfc⟩ := factor_le D (by linarith only [hCM]) hp
  have hf : D.factor A ≤ (A.prod:ℝ)/0.2814 := by
    rw [show D.Q = 1 from rfl,one_mul] at hfc
    exact hfc.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hCM)
  change |D.delayed.E [] A / (1.005 * v seven)| ≤ base (D.delayed.node [] A).1
  rw [Sample.delayed_E D rfl]
  have hv7 : 0 < v seven := by rw [v_seven]; norm_num
  rw [abs_div,abs_of_pos (by positivity : 0 < 1.005 * v seven),
    Sample.E,SpectralChen.SignedStep.measure,abs_mul,abs_of_nonneg hfn]
  exact (div_le_div_of_nonneg_right (mul_le_mul hf hrow (abs_nonneg _) (by positivity))
    (by positivity)).trans hprice
end
section
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent
open SignedReflection.Reciprocal.Clock
open SignedReflection.Targets
open High Real
variable {N : ℕ}
section
open ChenTent.Late.Flex
variable {r : ℝ}
set_option maxHeartbeats 5000000 in
theorem flex_inputs (G : GRH) (hn : 4 ≤ N) (hL : 1000 ≤ log N)
    (hr₀ : 0.089 * log N ≤ r) (hr₁ : r ≤ 0.19 * log N) :
    FlexInput (cell (log N) hL) N (P r) (referenceScale N) := by
  let c := cell (log N) hL
  have hy : c.Z ≤ c.Y - c.h := by
    change 0.089 * log N ≤ log N / 3 - 1/64
    linarith only [hL]
  have hr : 15 ≤ r := by linarith
  have hs : 15 ≤ rad N := by change 15 ≤ 0.089 * log N; linarith
  have hbig (p : ℕ) := (mem_P_seven (p:=p) hr)
  have hsmall (p : ℕ) := (mem_P_seven (p:=p) hs)
  have h₁ : 3 ≤ log N * v (P r ++ seven) := by
    have hv := v_lower G hr
    rw [div_le_iff₀ (by linarith only [hr] : 0 < r)] at hv
    have hh := mul_le_mul_of_nonneg_right hr₁ (v_pos (p_odd (r:=r))).le
    linarith only [hv,hh]
  have h₂ : 1 ≤ referenceScale N := by
    have hv := v_pos (p_odd (r:=rad N))
    have hu : v (P (rad N) ++ seven) ≤ V N (halfZ N) := v_le_V hs N
    exact (one_le_div hv).mpr (by linarith only [hu,hv])
  refine ⟨by omega, by linarith only [hL],rfl,cell_z _ hL,hy,P_seven_nodup _,
    ?_,?_,h₁,h₂,?_,?_,hL⟩
  · intro p hp
    obtain ⟨hp',h₀,_⟩ := (hbig p).mp hp
    exact ⟨hp',h₀⟩
  · exact fun p hp => le_trans (by decide) (mem_P.mp hp).2.1
  · rw [mul_comm]
    exact cell_main G hL
  · apply SpectralChen.Resolvent.Finite.reflected_survival (c:=c) (Q:=P (rad N)) (ξ:=r)
      (le_refl _) _ _ hr₀ _ (cell_z _ hL) hy
      (P_seven_nodup _) (P_seven_nodup _) hbig hsmall
    all_goals simp only [c,cell]; linarith
set_option maxHeartbeats 5000000 in
theorem flex_estimates (G : GRH) (hn : 4 ≤ N) (hL : 1000 ≤ log N)
    (hr₀ : 0.089 * log N ≤ r) (hr₁ : r ≤ 0.19 * log N) :
    (flexData N hL r (referenceScale N)).delayed.Estimates := by
  have hr : 80 ≤ r := by linarith
  have h := flex_inputs G hn hL hr₀ hr₁
  constructor
  · exact lt_trans (by norm_num) (short_P_base G hr)
  · exact p_odd
  · intro J p I he
    have hu := short_P_scale G hr J p I he
    exact ⟨hu.1,hu.2.trans hr₁⟩
  · intro J I A hIJ ha hact hcut
    rw [Sample.delayed_E _ rfl]
    apply h.lattice hIJ ha hact
    have hp : ∀ p ∈ A, Nat.Prime p := by
      intro p hm
      refine (mem_P.mp (show p ∈ P r from ?_)).1
      change P r = J ++ I at hIJ
      rw [hIJ]
      exact List.mem_append_left _ (ha.subset hm)
    change log shiftQ + (A.map (fun p => log p)).sum ≤
      0.485 * log N + 0.19 * log N at hcut
    rw [sum_log_prod hp] at hcut
    linarith only [hcut,shiftQ_log.1]
  · intro A ha _ hs
    exact flex_spectrum G hn hL hr hr₁ h.scale ha hs
end
section
set_option maxHeartbeats 5000000 in
theorem flex_tReflected_rows_sharp (G : GRH) (hn : 4 ≤ N) (hL : 1000 ≤ log N) :
    Cell.tTripleWeight N (halfZ N) (halfY N) ≤ 0.19324 * B .first N (halfZ N) := by
  let r := 0.154 * log N
  have hr : 80 ≤ r := by unfold r; linarith
  have hr₀ : 0.089 * log N ≤ r := by unfold r; linarith
  have hr₁ : r ≤ 0.19 * log N := by unfold r; linarith
  have h := flex_inputs G hn hL hr₀ hr₁
  have hs := flex_estimates G hn hL hr₀ hr₁
  refine h.triple_bound hL ?_ hs (short_key_root hr p_odd).le ?_
  · exact fun p hp => ((mem_P_seven (by linarith only [hr] : 15 ≤ r)).mp hp).2.2.trans
      (exp_le_exp.mpr hr₁)
  · have hv := v_pos (p_odd (r:=rad N))
    have hV := V_pos N (halfZ N)
    have hq : 1.001 * 0.2814 * v (P r ++ seven) ≤
        0.162795 * v (P (rad N) ++ seven) := by
      have ht : 80 ≤ rad N := by change 80 ≤ 0.089 * log N; linarith
      have hm : r ≤ 3 * rad N := by change r ≤ 3 * (0.089 * log N); linarith
      have hb := v_ratio_short G ht hr₀ hm
      have he : 1.00001 * rad N / r = 1.00001 * 0.089 / 0.154 := by
        change 1.00001 * (0.089 * log N) / (0.154 * log N) = _
        have hpos : 0 < log N := by linarith
        field_simp
      rw [he] at hb
      linarith only [hb,hv]
    change 0.2814 * (1.001 * V N (halfZ N) / v (P (rad N) ++ seven)) *
      v (P r ++ seven) ≤ 0.162795 * V N (halfZ N)
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hv]
    linarith only [mul_le_mul_of_nonneg_right hq hV.le]
end
end
namespace EarlyPrime
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent
open SignedReflection.Reciprocal.Clock
open SignedReflection.Targets
open Real Finset High
open scoped Classical
variable {N q d R : ℕ}
section
theorem z_large (hL : 1000 ≤ log N) : 53 ≤ halfZ N := by
  unfold halfZ
  linarith only [hL,add_one_le_exp (0.089*log N)]
set_option maxHeartbeats 5000000 in
theorem safe_scale (hL : 1000 ≤ log N) :
    1000000000000 * (log N)^2 ≤ halfZ N := by
  have hp : (2500000000000000:ℝ) ≤ exp (0.049 * log N) := calc
    _ ≤ (2.7:ℝ)^45 := by norm_num
    _ ≤ (exp 1)^45 := pow_le_pow_left₀ (by norm_num)
      (by linarith only [exp_one_gt_d9]) _
    _ = exp ((45:ℕ)* (1:ℝ)) := (exp_nat_mul 1 45).symm
    _ ≤ _ := exp_le_exp.mpr (by norm_num; linarith only [hL])
  have hl : 0.02 * log N ≤ exp (0.02*log N) := by
    linarith only [add_one_le_exp (0.02*log N)]
  have h := mul_le_mul hp (pow_le_pow_left₀ (by linarith only [hL]) hl 2)
    (sq_nonneg _) (exp_pos _).le
  rw [pow_two, pow_two,← exp_add,← exp_add,
    show 0.049 * log N + (0.02 * log N + 0.02 * log N) = 0.089 * log N by ring] at h
  unfold halfZ
  linarith only [h]
set_option maxHeartbeats 5000000 in
theorem unit_small (hL : 1000 ≤ log N) (_he : Even N) :
    (N:ℝ)/halfZ N * log N ≤ 0.000000001 * B .first N (halfZ N) := by
  have hz : 0 < halfZ N := exp_pos _
  have hh : 0 < log N := by linarith only [hL]
  have hd : 0.738 / (0.089 * log N) ≤ V N (halfZ N) :=
    Reciprocal.Product.V_lower ChenTent.lines (by linarith only [hL]) N
  rw [div_le_iff₀ (by positivity)] at hd
  have hm : log N ≤ 0.000000001 * V N (halfZ N) * halfZ N / 6 := by
    apply le_of_mul_le_mul_right _ hh
    linarith only [mul_le_mul_of_nonneg_right hd hz.le,safe_scale hL,sq_nonneg (log N)]
  simp only [B]
  rw [div_mul_eq_mul_div,div_le_iff₀ hz]
  linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) N)]
set_option maxHeartbeats 5000000 in
theorem square_upper (hN : 4 ≤ N) (hL : 1000 ≤ log N) :
    (∑ q ∈ outer N (halfZ N), (1/((q:ℝ)-1) - 1/(q:ℝ))) ≤ 2 / halfZ N := by
  have hz : 0 < halfZ N := exp_pos _
  have hlt : halfZ N ≤ N := by
    have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    exact (exp_le_exp.mpr (show 0.089*log N ≤ log N by linarith)).trans_eq (exp_log hn)
  have hu := Reciprocal.reciprocal_tail (by positivity : 0 < halfZ N / 2)
    (by linarith : halfZ N/2 ≤ N) (outer N (halfZ N)) (by
      intro p hp
      obtain ⟨hi,_,hh⟩ := mem_filter.mp hp
      exact ⟨by linarith only [hh,z_large hL],by exact_mod_cast (mem_range.mp hi).le⟩)
  rw [show 1/(halfZ N / 2) = 2 / halfZ N by ring] at hu
  exact hu.trans (sub_le_self _ (by positivity))
set_option maxHeartbeats 5000000 in
theorem tSquare_total (hn : 4 ≤ N) (hL : 1000 ≤ log N) :
    (∑ q ∈ band N (halfZ N) (halfY N), tS N (sq q)) / 2 +
      ∑ q ∈ outer N (halfY N), tS N (sq q) ≤
        4/3 * ((N:ℝ)/halfZ N * log N) := by
  have hy := (cut_tail hn).2.1
  have he : (outer N (halfZ N)).filter (fun p : ℕ => ¬ (p:ℝ) ≤ halfY N) =
      outer N (halfY N) := by
    ext p
    simp only [outer,mem_filter,not_le]
    exact ⟨fun ⟨⟨hp,hq,_⟩,h⟩ => ⟨hp,hq,h⟩,fun ⟨hp,hq,h⟩ => ⟨⟨hp,hq,hy.trans_lt h⟩,h⟩⟩
  have hsum : ∑ q ∈ band N (halfZ N) (halfY N), tS N (sq q) +
      ∑ q ∈ outer N (halfY N), tS N (sq q) = ∑ q ∈ outer N (halfZ N), tS N (sq q) := by
    unfold band
    rw [← he]
    exact sum_filter_add_sum_filter_not _ _ _
  apply le_trans (b := ∑ q ∈ outer N (halfZ N), tS N (sq q))
  · have hne : 0 ≤ ∑ q ∈ band N (halfZ N) (halfY N), tS N (sq q) :=
      sum_nonneg fun _ _ => tS_nonneg hn _
    linarith only [hne,hsum]
  have h := mul_le_mul_of_nonneg_left (square_upper hn hL)
    (by positivity : 0 ≤ (N:ℝ)*(2*log N/3))
  rw [mul_sum,show (N:ℝ)*(2*log N/3)*(2/halfZ N) =
    4/3 * ((N:ℝ)/halfZ N * log N) by ring] at h
  exact le_trans (sum_le_sum fun q hq => tSquare_piece hn (mem_filter.mp hq).2.1) h
theorem tPrime_ordinary {c z : ℝ} (G : GRH) (hn : 4 ≤ N) (hL : 1000 ≤ log N) (he : Even N)
    (hR : Shift N R) (hcut : log R ≤ (0.496-c)*log N) (hcost : FineCharge N c z) :
    tDebit N ≤ (z+0.000000002)*B .first N (halfZ N) := by
  have hm := tPrime_charge G hn hL he hR hcut hcost
  rw [tDebit,t_active]
  linarith only [hm,tSquare_total hn hL,unit_small hL he,B_pos hn .first (halfZ N)]
set_option maxHeartbeats 5000000 in
theorem net_ordinary {c z : ℝ} {i : ℕ} (hL : 1000 ≤ log N) (he : Even N)
    (hR : Shift N R) (hcut : log R ≤ (0.496-c)*log N) (hcost : FineCharge N c z)
    (hi : Fine128.start true ≤ i) (hi' : i ≤ 720)
    (hclock : Fine128.x i ≤ c / (1.005 * 0.089)) :
    (1-1.005*((Fine128.points true i:ℝ)/1000000000)-z-0.000000002)*
       B .first N (halfZ N) ≤ tS N 1 - tDebit N := by
  have hn : 4 ≤ N := by
    have ha := Early.above (by linarith only [hL] : 21 < log N)
    omega
  linarith only [tPrime_unmarked ChenTent.lines hn hL he hR hcut hi hi' hclock,
    tPrime_ordinary ChenTent.lines hn hL he hR hcut hcost]
end
section
theorem four (hL : 1000 ≤ log N) : 4 ≤ N := by
  have ha := Early.above (by linarith only [hL] : 21 < log N)
  omega
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem net1200 (hL : 1200 ≤ log N) (he : Even N) :
    0.20038457168*B .first N (halfZ N) ≤ tS N 1 - tDebit N := by
  have hl : 1000 ≤ log N := by linarith only [hL]
  obtain ⟨hR,hcut⟩ := anchor1200 hL
  have hnet := net_ordinary hl he hR hcut (priced_4848 ChenTent.lines
    (four hl) hl) (i:=693) (by decide) (by decide) (by norm_num [Fine128.x])
  rw [show Fine128.points true 693 = 604464 by decide +kernel] at hnet
  push_cast at hnet
  linarith only [hnet]
set_option maxHeartbeats 5000000 in
theorem lower_of_net {z r t : ℝ} (hL : 1000 ≤ log N)
    (hnet : z*B .first N (halfZ N) ≤ tS N 1 - tDebit N)
    (htri : Cell.tTripleWeight N (halfZ N) (halfY N) ≤ r*B .first N (halfZ N))
    (hz : r ≤ z) (ht : 0.356*t < (z-r)*0.738) :
    t*(N:ℝ)/(log N)^2 < (ChenMiddle.count N:ℝ) := by
  have hn := four hL
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log N := by linarith only [hL]
  have hv : 0.738 / (0.089 * log N) ≤ V N (halfZ N) :=
    Reciprocal.Product.V_lower ChenTent.lines (by linarith only [hL]) N
  rw [div_le_iff₀ (by positivity)] at hv
  have hw : (z-r)*B .first N (halfZ N) ≤ (ChenMiddle.count N:ℝ)*(2*log N/3) := by
    apply le_trans _ (tNet_to_count hn)
    linarith only [hnet,htri]
  rw [B] at hw
  apply (div_lt_iff₀ (by positivity : 0 < (log N)^2)).mpr
  linarith only [mul_le_mul_of_nonneg_left hv (mul_nonneg (sub_nonneg.mpr hz) hn'.le),
    mul_le_mul_of_nonneg_right hw hl.le,mul_lt_mul_of_pos_right ht hn']
end
end EarlyPrime
section
open Real
open EarlyPrime
theorem central_short_1200 (N : ℕ) (he : Even N) (hL : 1200 ≤ log N) :
    0.014810*(N:ℝ)/(log N)^2 < (ChenMiddle.count N:ℝ) := by
  have hl : 1000 ≤ log N := by linarith only [hL]
  exact lower_of_net hl (net1200 hL he) (flex_tReflected_rows_sharp ChenTent.lines (four hl) hl)
    (by norm_num) (by norm_num)
theorem central_short_74 (N : ℕ) (he : Even N) (hL : 1200 ≤ log N) :
    (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ) := by
  apply lt_of_le_of_lt _ (central_short_1200 N he hL)
  rw [show (N:ℝ)/(74*(log N)^2) = ((N:ℝ)/74)/(log N)^2 by ring]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [Nat.cast_nonneg (α:=ℝ) N]
end
end Packets.HalfLine
namespace Reciprocal.S09.Middle
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
open SignedReflection.Packets.HalfLine.TFinite
section
variable {L R : ℕ} {b : Bool}
set_option maxHeartbeats 5000000 in
lemma scene_of_shape (e : Entry r z) (hs : shape z r t L R = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    ∃ c, Scene N c ((t:ℝ)/z.K) ∧ c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 := by
  unfold shape at hs
  obtain ⟨_,_,_,_,_,ha,hz,hy,hY,hx,hX⟩ := of_decide_eq_true hs
  have ha' : (250:ℝ)*128 ≤ r.lo := by exact_mod_cast ha
  have hz' : (89:ℝ)*r.hi ≤ 1000*r.iz := by exact_mod_cast hz
  have hy' : (r.hi:ℝ)+6 ≤ 3*r.iy := by exact_mod_cast hy
  have hY' : (20:ℝ)*r.iy ≤ 7*r.lo := by exact_mod_cast hY
  have hx' : (3:ℝ)*r.hi*z.K ≤ 25*128*t := by exact_mod_cast hx
  have hX' : (5:ℝ)*128*t ≤ (r.lo:ℝ)*z.K := by exact_mod_cast hX
  unfold Row.left at hl
  have hL : 250 ≤ log N := by linarith only [ha',hl]
  have hk : (0:ℝ) < z.K := Nat.cast_pos.mpr e.hk
  let c : Cell := ⟨(r.iz:ℝ)/128,(r.iy:ℝ)/128,log N,1/64,by norm_num,by linarith only [hL],
    by linarith only [hl,hu,e.zmax,hy',hL]⟩
  refine ⟨c,⟨hL,rfl,rfl,?_,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · change 0.089 * log N ≤ (r.iz:ℝ)/128; linarith only [hz',hu]
  · change (r.iz:ℝ)/128 ≤ 0.1 * log N; linarith only [hl,e.zmax]
  · change log N / 3 ≤ (r.iy:ℝ)/128 - 1/64; linarith only [hy',hu]
  · change (r.iy:ℝ)/128 ≤ 0.35 * log N; linarith only [hY',hl]
  · rw [le_div_iff₀ hk]; linarith only [hx',mul_le_mul_of_nonneg_right hu hk.le]
  · rw [div_le_iff₀ hk]; linarith only [hX',mul_le_mul_of_nonneg_right hl hk.le]
lemma scene_win (d : Scene N c ξ) : 1 ≤ c.z ∧ c.z ≤ c.y ∧ (N:ℝ) ≤ c.z*c.y^3 := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr (by have := ChenTent.Late.Mid.large_nat d.large; omega)
  unfold Cell.z Cell.y
  have hZ : 0 ≤ c.Z := by linarith only [d.large,d.start]
  refine ⟨one_le_exp_iff.mpr hZ,exp_le_exp.mpr c.zy,?_⟩
  rw [← Real.exp_nat_mul,← exp_add,← log_le_iff_le_exp hp]
  norm_num
  linarith only [hZ,d.floor,d.width]
lemma factors (h : accepts z L R = true) :
    z.K ∣ 32 ∧ 1.4 ≤ val z.W ∧ 4*val z.m ≤ 0.2832 := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hk,hw,hm⟩ := h.1.1.1.1.1
  have hw' : (14:ℝ)*S ≤ 10*z.W := by exact_mod_cast hw
  have hm' : (40000:ℝ)*z.m ≤ 2832*S := by exact_mod_cast hm
  have hS := SpectralChen.Lanes.positive
  refine ⟨hk,?_,?_⟩
  · rw [val,le_div_iff₀ hS]; linarith only [hw']
  · rw [val,←mul_div_assoc,div_le_iff₀ hS]; linarith only [hm']
set_option maxHeartbeats 5000000 in
lemma verified_inputs (G : GRH) (h : accepts z L R = true)
    (hc : rowCheck z L R b (r,t) = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    Entry r z ∧ Fact3 N r z ∧ ∃ c, Scene N c ((t:ℝ)/z.K) ∧
      c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 ∧
      val (r.minus (zP3 z)) + units (r.debit (zP3 z))/2 +
        Cell.tTripleWeight N c.z c.y / B .first N c.z ≤ (limitCost b:ℝ)/10000000 := by
  obtain ⟨hk,hs,hm⟩ := factors h
  simp only [rowCheck,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨he,hf⟩,hp⟩,hq⟩,hi⟩,hb⟩ := hc
  have e := entry_of he
  obtain ⟨c,d,hZ,hY⟩ := scene_of_shape e hf hl hu
  have hn : 4 ≤ N := by have := ChenTent.Late.Mid.large_nat d.large; omega
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := of_decide_eq_true hf
  simp only [accepts,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_,hv⟩,hcert⟩,hval⟩,ha⟩,ha'⟩ := h
  have htab := (Bool.and_eq_true _ _ |>.mp hcert).1
  refine ⟨e,verified_fact3 G hv htab hval ha h₁ hp hk e h₃ h₄ hi,c,d,hZ,hY,?_⟩
  have hx := reflected G e hv hcert hk ha' h₂ hq h₄ hn hl hu d hY hs hm
  rw [hZ] at hx
  apply (add_le_add le_rfl hx).trans
  exact cost e.hk h₅ hb
end
section
def Supports (N : ℕ) (z : OpeningGroup) : Prop :=
  ∀ r : Row, z.K ∣ 32 → Entry r z → r.left ≤ log N → log N ≤ (r.hi:ℝ)/128 →
    250 ≤ log N → 0.089*log N ≤ (r.iz:ℝ)/128 → Fact3 N r z →
    let D := B .first N (exp (r.iz/128))
    D*(1 - val (r.minus (zP3 z))) ≤ tS N (exp (r.iz/128)) 1 ∧
    tDebit N (exp (r.iz/128)) (exp (r.iy/128))
      ≤ D*(units (r.debit (zP3 z))/2 + 0.00004)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
theorem claim_book {L R : ℕ} {b : Bool} {xs : List Item}
    (h : validBook z L R b xs = true) (hs : Supports N z)
    (hl : (z.lo:ℝ) ≤ log N) (hu : log N < (z.H:ℝ)) :
    claim b N := by
  simp only [validBook,Bool.and_eq_true] at h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
  obtain ⟨⟨r,t⟩,hi,ha,hb⟩ := reaches_spec (x:=log N) h₂
    (by push_cast; linarith only [hl]) (by push_cast; linarith only [hu])
  obtain ⟨e,hf,c,d,hz,hy,hcost⟩ :=
    verified_inputs ChenTent.lines h₁ (List.all_eq_true.mp h₃ (r,t) hi) ha hb
  have hn : 4 ≤ N := by have := ChenTent.Late.Mid.large_nat d.large; omega
  have hZ : 0.089*log N ≤ (r.iz:ℝ)/128 := d.start.trans_eq hz
  obtain ⟨hp,hd⟩ := hs r (factors h₁).1 e ha hb d.large hZ hf
  have hz' : c.z = exp (r.iz/128) := congrArg exp hz
  have hy' : c.y = exp (r.iy/128) := congrArg exp hy
  rw [←hz'] at hp hd
  rw [←hy'] at hd
  have hB := B_pos hn Rows.Window.first c.z
  have hh := mul_le_mul_of_nonneg_right hcost hB.le
  rw [add_mul,div_mul_cancel₀ _ hB.ne'] at hh
  apply lower hn d
  apply le_trans _ (tNet_to_count hn (scene_win d))
  linarith only [hh,hp,hd]
end
section
set_option maxRecDepth 65536 in
theorem verified_block {L R : ℕ} {xs : List Item} {b : Bool}
    (h : validBook z L R b xs = true) (he : Even N)
    (hl : (z.lo:ℝ) ≤ log N) (hu : log N < (z.H:ℝ)) :
    claim b N := by
  apply claim_book h _ hl hu
  intro r hk e ha hb hL hz hf
  have hn : 4 ≤ N := by have := ChenTent.Late.Mid.large_nat hL; omega
  exact ordinary_book3_strong ChenTent.lines he hn hk e ha hb
    (by linarith only [hL]) hz hf
theorem effective_block {L R : ℕ} {xs : List Item}
    (h : validBook z L R true xs = true) (he : Even N)
    (hl : (z.lo:ℝ) ≤ log N) (hu : log N < (z.H:ℝ)) :
    (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ) :=
  verified_block h he hl hu
end
end Reciprocal.S09.Middle
namespace Packets.HalfLine
namespace TFinite
open SpectralChen.Intervals.Rows hiding Bounds Fits
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.SignedStep
open SpectralChen.Lanes (outerList view shift_time val antiCheck)
open SignedReflection.Packets.FinitePrime (Base)
open SignedReflection.Reciprocal.S09 (Row ordinaryReading)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N : ℕ} {Z Y : ℝ}
set_option maxHeartbeats 5000000 in
private lemma exactScaled {p q a c L : ℝ} (b : ℕ) (j : ℕ)
    (h₁ : 0 < a) (h₂ : a ≤ L) (hq : c*L ≤ q)
    (hb : (b:ℝ) ≤ c*a) (hj : j/a ≤ c)
    (h : p*a^j ≤ 2.718^b) : p*L^j ≤ exp q := by
  have hp' : 0 ≤ L := h₁.le.trans h₂
  have hx : L/a ≤ exp ((L-a)/a) := by
    apply le_trans _ (add_one_le_exp _)
    rw [sub_div,div_self h₁.ne']
    linarith
  have he := mul_le_mul
    (h.trans (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9] : (2.718:ℝ) ≤ exp 1) b))
    (pow_le_pow_left₀ (by positivity) hx j)
    (by positivity) (by positivity)
  rw [show p*a^j*(L/a)^j = p*L^j by rw [mul_assoc,←mul_pow,mul_div_cancel₀ _ h₁.ne'],
    ←exp_nat_mul,←exp_nat_mul,←exp_add] at he
  apply he.trans
  apply exp_le_exp.mpr
  have ht := mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr h₂)
  rw [div_mul_eq_mul_div] at ht
  rw [mul_div_assoc] at ht
  linarith only [ht,hb,hq]
set_option maxHeartbeats 5000000 in
theorem exactCost {L a b : ℝ} {i j : ℕ} (geo : Corrections.Geometry N Z Y)
    (h₁ : 0 < L) (h₂ : L ≤ log N) (hz : 0.089*log N ≤ Z)
    (hi : (i:ℝ) ≤ 0.089*L) (hj : (j:ℝ) ≤ 0.16*L)
    (hai : 1/L ≤ 0.089) (hbj : 2/L ≤ 0.16)
    (ha : 0 < a) (hb : 0 < b)
    (hz' : (4/(a*7.38))*L^1 ≤ 2.718^i) (hu' : (8/(b*7.38))*L^2 ≤ 2.718^j) :
    (∑ q ∈ band N (exp Z) (exp Y), tS N (exp Z) (sq q)) / 2 +
      ∑ q ∈ outer N (exp Y), tS N (exp Z) (sq q) ≤ (a+b)*B .first N (exp Z) := by
  have hL : 0 < log N := h₁.trans_le h₂
  have hA := exactScaled (p:=4/(a*7.38)) i 1 h₁ h₂
    hz hi
    (by simpa only [Nat.cast_one] using hai) hz'
  have hB := exactScaled (p:=8/(b*7.38)) j 2 h₁ h₂
    (le_refl (0.16*log N)) hj
    (by simpa only [Nat.cast_ofNat] using hbj) hu'
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hA
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hB
  have hAZ : 4 ≤ a*V N (exp Z)*exp Z := by
    apply le_of_mul_le_mul_right _ hL
    linarith only [hA,mul_le_mul_of_nonneg_right geo.unit (by positivity : 0 ≤ a*exp Z)]
  have hBU : 8*log N ≤ b*V N (exp Z)*exp (0.16*log N) := by
    apply le_of_mul_le_mul_right _ hL
    linarith only [hB,mul_le_mul_of_nonneg_right geo.unit
      (by positivity : 0 ≤ b*exp (0.16*log N))]
  apply (square_layers geo).trans
  rw [add_mul]
  apply add_le_add
  · rw [B,←mul_div_assoc,div_le_iff₀ (exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_left hAZ (Nat.cast_nonneg (α:=ℝ) N)]
  · rw [B,←mul_div_assoc _ 2,div_le_iff₀ (exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_left hBU (Nat.cast_nonneg (α:=ℝ) N)]
end TFinite
namespace TSharp
open SpectralChen.Intervals.Rows hiding Bounds Fits
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.SignedStep
open SpectralChen.Lanes (outerList view shift_time val antiCheck)
open SignedReflection.Packets.FinitePrime (Base)
open SignedReflection.Reciprocal.S09 (Row ordinaryReading)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open SignedReflection.Targets
open Real Finset
open scoped Classical
open SpectralChen.Intervals.Rows.Quadratic.Local
open TFinite (weight average data observe support lattice prime_reading tS tDebit t_active cost)
open SpectralChen.Lanes
variable {r : Row} {z : OpeningGroup} {N H' : ℕ}
set_option maxHeartbeats 5000000 in
theorem ordinary_book_precise {L c d : ℝ} {i j : ℕ} (G : GRH) (he : Even N) (hn : 4 ≤ N) (hk : z.K ∣ 32)
    (hr : Entry r z) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (hl : L ≤ log N) (hz : 0.089*log N ≤ (r.iz:ℝ)/128)
    (hprice : 2.4125*(z.H:ℝ)+2.3 ≤ H') (h : Fact N r z H')
    (h₁ : 0 < L) (hi : (i:ℝ) ≤ 0.089*L) (hj : (j:ℝ) ≤ 0.16*L)
    (hai : 1/L ≤ 0.089) (hbj : 2/L ≤ 0.16)
    (hc : 0 < c) (hd : 0 < d)
    (hz' : (4/(c*7.38))*L^1 ≤ 2.718^i) (hu' : (8/(d*7.38))*L^2 ≤ 2.718^j) :
    let b := B .first N (exp (r.iz/128))
    b*(1 - val (r.minus (zP z H'))) ≤ TFinite.tS N (exp (r.iz/128)) 1 ∧
    TFinite.tDebit N (exp (r.iz/128)) (exp (r.iy/128))
      ≤ b*(units (r.debit (zP z H'))/2 + (c+d)) := by
  intro b
  have hh := ordinary_result hr hn he G ha hb hprice h
  have hsum := amount G hn hk hr h hh
  have h₀ : 0 ≤ b := (B_pos hn _ _).le
  have heq : (ordinaryReading r (zP z H') (r.k z)).2 ≤ val (r.minus (zP z H')) := by
    change (ordinaryReading r (zP z H') (r.k (zP z H'))).2 ≤ val (r.minus (zP z H'))
    rw [Row.minus,fetch_lane,ordinaryReading,result,view_at _ _ (show r.k (zP z H') < (zP z H').n from h.fits)]
    exact min_le_right _ _
  constructor
  · apply le_trans _ hh.unmarked
    exact mul_le_mul_of_nonneg_left (by linarith only [heq]) h₀
  · rw [TFinite.tDebit,TFinite.t_active]
    unfold b
    linarith only [hsum,TFinite.exactCost hh.geo h₁ hl hz hi hj hai hbj hc hd hz' hu']
set_option maxHeartbeats 5000000 in
theorem ordinary_book_light (G : GRH) (he : Even N) (hn : 4 ≤ N) (hk : z.K ∣ 32)
    (hr : Entry r z) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (hl : 150 ≤ log N) (hz : 0.089*log N ≤ (r.iz:ℝ)/128)
    (hprice : 2.4125*(z.H:ℝ)+2.3 ≤ H') (h : Fact N r z H') :
    let b := B .first N (exp (r.iz/128))
    b*(1 - val (r.minus (zP z H'))) ≤ TFinite.tS N (exp (r.iz/128)) 1 ∧
    TFinite.tDebit N (exp (r.iz/128)) (exp (r.iy/128))
      ≤ b*(units (r.debit (zP z H'))/2 + 0.00019) := by
  rw [show (0.00019:ℝ) = 0.000188+0.000002 by norm_num]
  apply ordinary_book_precise (i:=13) (j:=24) G he hn hk hr ha hb hl hz hprice h <;> norm_num
end TSharp
end Packets.HalfLine
namespace Reciprocal.S09
namespace Triad
namespace TriadExtend132
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨132,136,32,2177,1212233911699314,5859183115209017,6399,256,5136868199044128,23794874692⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hn : (normal setup).valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : certificate3 setup = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : SignedReflection.Packets.HalfLine.TFlex.verified setup (height setup) = true := by decide +kernel
def p := prJob setup
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p0:CPX p:=⟨0,p.x,p.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p64:CPX p:=by
 have h:=prep p0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p128:CPX p:=by
 have h:=prep p64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p192:CPX p:=by
 have h:=prep p128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p224:CPX p:=by
 have h:=prep p192 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p244:CPX p:=by
 have h:=prep p224 20
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def q := refJob setup
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q0:CPX q:=⟨0,q.x,q.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q64:CPX q:=by
 have h:=prep q0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q128:CPX q:=by
 have h:=prep q64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q192:CPX q:=by
 have h:=prep q128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q256:CPX q:=by
 have h:=prep q192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q320:CPX q:=by
 have h:=prep q256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q384:CPX q:=by
 have h:=prep q320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q448:CPX q:=by
 have h:=prep q384 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q476:CPX q:=by
 have h:=prep q448 28
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 12 16896 0x224a7503242730324271032426f032426d032026b032026902a026702a0a6602a0264022426302a4261
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 397 629 true block0 :=
  restart p224.ok q448.ok (by decide +kernel)
def table := block0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 397 629 true table = true :=
  b0.entire p244.ok q476.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end TriadExtend132
namespace TriadExtend129
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨129,132,32,2113,1212233911699314,5859183115209017,6305,256,5136868199044128,28590198760⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hn : (normal setup).valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : certificate3 setup = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : SignedReflection.Packets.HalfLine.TFlex.verified setup (height setup) = true := by decide +kernel
def p := prJob setup
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p0:CPX p:=⟨0,p.x,p.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p64:CPX p:=by
 have h:=prep p0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p128:CPX p:=by
 have h:=prep p64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p192:CPX p:=by
 have h:=prep p128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p224:CPX p:=by
 have h:=prep p192 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p232:CPX p:=by
 have h:=prep p224 8
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def q := refJob setup
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q0:CPX q:=⟨0,q.x,q.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q64:CPX q:=by
 have h:=prep q0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q128:CPX q:=by
 have h:=prep q64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q192:CPX q:=by
 have h:=prep q128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q256:CPX q:=by
 have h:=prep q192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q320:CPX q:=by
 have h:=prep q256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q384:CPX q:=by
 have h:=prep q320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q416:CPX q:=by
 have h:=prep q384 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q448:CPX q:=by
 have h:=prep q416 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q455:CPX q:=by
 have h:=prep q448 7
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 6 16512 0x2a025801a0257022025502202540220a5301a4252
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 385 608 true block0 :=
  restart p224.ok q416.ok (by decide +kernel)
def block1:=openRows 5 16696 0x224260032025e032025c02a025b0220259
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b1 : RowsOK setup 385 608 true block1 :=
  restart p224.ok q448.ok (by decide +kernel)
def table := (block0 ++ block1)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 385 608 true table = true :=
  (b0.join b1).entire p232.ok q455.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end TriadExtend129
end Triad
namespace RootCell.RootCellExtend117
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨117,118,32,1889,1208585996001144,5859183115209017,5766,256,5136868199044128,81924519816⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hn : (normal setup).valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : certificate4 setup = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : SignedReflection.Packets.HalfLine.TFlex.verified setup (height setup) = true := by decide +kernel
def p := prJob setup
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p0:CPX p:=⟨0,p.x,p.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p64:CPX p:=by
 have h:=prep p0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p128:CPX p:=by
 have h:=prep p64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p160:CPX p:=by
 have h:=prep p128 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p191:CPX p:=by
 have h:=prep p160 31
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def q := refJob setup
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q0:CPX q:=⟨0,q.x,q.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q64:CPX q:=by
 have h:=prep q0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q128:CPX q:=by
 have h:=prep q64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q192:CPX q:=by
 have h:=prep q128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q256:CPX q:=by
 have h:=prep q192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q320:CPX q:=by
 have h:=prep q256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q384:CPX q:=by
 have h:=prep q320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q391:CPX q:=by
 have h:=prep q384 7
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 11 14976 0x11ca200120220009c220011c22000a02200120220009c220011c22000a022000a0220009ca20
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 344 544 true block0 :=
  restart p160.ok q384.ok (by decide +kernel)
def table := block0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 344 544 true table = true :=
  b0.entire p191.ok q391.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end RootCell.RootCellExtend117
end Reciprocal.S09
end SignedReflection
end
