import Conjectures.Goldbach.ZwsAll.Batch06
import Conjectures.Goldbach.ZwsAll.Batch04

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Samples.GlobalSevenScale -/
section
noncomputable section
namespace SpectralChen.Resolvent
open Real

variable {N q m : ℕ} {L s : ℝ} {A : List ℕ}

theorem sum_log_prod (h : ∀ p ∈ A, Nat.Prime p) :
    (A.map (fun p => log p)).sum = log A.prod := by
  induction A with
  | nil => simp
  | cons p A ih =>
    have hp := (h p List.mem_cons_self).pos
    have hr := fun r hr => h r (List.mem_cons_of_mem p hr)
    have hA := list_primes_pos hr
    have hh := ih hr
    rw [List.prod_cons,Nat.cast_mul,log_mul (by positivity) (by positivity)]
    simp at hh ⊢
    rw [hh]

theorem logProduct_eq (D : Sample) (hq : 0 < D.Q) (h : ∀ p ∈ A, Nat.Prime p) :
    D.logProduct A = log ((D.Q*A.prod:ℕ):ℝ) := by
  have := list_primes_pos h
  rw [Sample.logProduct,sum_log_prod h,Nat.cast_mul,log_mul (by positivity) (by positivity)]

theorem prod_phi_le (h : ∀ p ∈ A, Nat.Prime p) :
    0 ≤ (A.map (fun p => (p:ℝ)-1)).prod ∧
      (A.map (fun p => (p:ℝ)-1)).prod ≤ (A.prod:ℝ) := by
  induction A with
  | nil => simp
  | cons p A ih =>
    have hp : (1:ℝ) ≤ p := by exact_mod_cast (h p List.mem_cons_self).one_lt.le
    obtain ⟨ha,hb⟩ := ih fun r hr => h r (List.mem_cons_of_mem p hr)
    simp at ha hb ⊢
    exact ⟨mul_nonneg (sub_nonneg.mpr hp) ha,
      mul_le_mul (by linarith only [hp]) hb ha (by positivity)⟩

theorem factor_le (D : Sample) (hC : 0 < D.C * D.M) (h : ∀ p ∈ A, Nat.Prime p) :
    0 ≤ D.factor A ∧ D.factor A ≤ ((D.Q*A.prod:ℕ):ℝ) / (D.C * D.M) := by
  obtain ⟨ha,hb⟩ := prod_phi_le h
  have ht := Nat.totient_le D.Q
  rw [Sample.factor,Nat.cast_mul,div_mul_eq_mul_div]
  exact ⟨by positivity,div_le_div_of_nonneg_right
    (mul_le_mul (Nat.cast_le.mpr ht) hb ha (by positivity)) hC.le⟩

theorem exp194 : (260000000:ℝ) ≤ exp 19.4 := by
  calc
    _ ≤ (2.718:ℝ)^19 * (1.1:ℝ)^4 := by norm_num
    _ ≤ (exp 1)^19 * (exp 0.1)^4 :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _)
        (pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp 0.1]) _)
        (by norm_num) (by positivity)
    _ = _ := by rw [← exp_nat_mul,← exp_nat_mul,← exp_add]; norm_num

theorem prime_seven_margin (hl : 4600 ≤ L) (hs : 1 ≤ s) :
    128 * 1.001 * L ≤ 0.01 * (1.005 * v seven) * exp (0.004 * L + s) := by
  have hc := mul_le_mul_of_nonneg_left (add_one_le_exp (0.004*L+s-19.4))
    (by norm_num : (0:ℝ) ≤ 260000000)
  have hh := mul_le_mul_of_nonneg_right exp194 (exp_pos (0.004*L+s-19.4)).le
  rw [← exp_add,add_sub_cancel] at hh
  rw [v_seven]
  linarith only [hl,hs,hc,hh]

theorem prime_seven_scale (hn : 0 < N) (hm : 0 < m) (hl : 4600 ≤ log N)
    (hs : 1 ≤ s) (h : 3*s ≤ 0.496*log N - log m) :
    (m:ℝ) * (128 * 1.001 * (log N / √N)) / (1.005 * v seven) ≤ base s ∧
    (m:ℝ) * seven.prod ≤ √N := by
  have hn' : (0:ℝ) < N := by positivity
  have hm' : (0:ℝ) < m := by positivity
  have hpos : 0 < √N := by positivity
  have hv : 0 < v seven := by rw [v_seven]; norm_num
  have hx : (m:ℝ) * exp (0.004*log N+3*s) ≤ √N := by
    rw [← log_le_log_iff (by positivity) hpos,log_mul hm'.ne' (exp_pos _).ne',
      log_exp,log_sqrt hn'.le]
    linarith only [h]
  constructor
  · have hb := mul_le_mul_of_nonneg_left (prime_seven_margin hl hs) hm'.le
    have hc := mul_le_mul_of_nonneg_right hx
      (by positivity : 0 ≤ (1.005 * v seven) * 0.01 * exp (-2*s))
    have hd : exp (0.004*log N + 3*s) * exp (-2*s) = exp (0.004*log N + s) := by
      rw [← exp_add]; congr 1; ring
    rw [← hd] at hb
    unfold base
    rw [div_le_iff₀ (by positivity),← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hpos]
    linarith only [hb,hc]
  · have hu : (seven.prod:ℝ) ≤ exp (0.004*log N+3*s) :=
      le_trans (by norm_num [seven] : (seven.prod:ℝ) ≤ 260000000)
        (exp194.trans (exp_le_exp.mpr (by linarith only [hl,hs])))
    exact (mul_le_mul_of_nonneg_left hu hm'.le).trans hx

theorem seven_time (D : Sample) (A : List ℕ) (hk : 3 * v seven ≤ D.key)
    (hs : 1 ≤ (D.node [] A).1) : 3 * (D.node [] A).1 ≤ D.time A := by
  have hv : 0 < v seven := by rw [v_seven]; norm_num
  have hp : 0 < D.key := by linarith only [hk,hv]
  have ha : 3 ≤ D.key / v seven := (le_div_iff₀ hv).mpr hk
  have he : (D.node [] A).1 = D.time A / (D.key / v seven) := rfl
  exact (mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ (D.node [] A).1)).trans_eq
    (by rw [he,mul_div_cancel₀ _ (div_pos hp hv).ne'])

end SpectralChen.Resolvent
end
end

/- SpectralChen.Samples.GlobalSpacingPrice -/
section
noncomputable section
namespace SpectralChen.Resolvent
open Real

def spacingPrice (N d : ℕ) : ℝ :=
  (3*log N / (2*√(N:ℝ))) * (log N)^2 * (1.16 + 2*√(exp (log N/3)/d))

variable {N m p : ℕ} {s L : ℝ}

theorem pay_root (hp : 3 ≤ p) : g p ≤ 1 / √p := by
  have hh : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hs : √p ≤ (p:ℝ)-1 := by
    apply sqrt_le_iff.mpr
    constructor
    · linarith
    · nlinarith only [hh]
  exact one_div_le_one_div_of_le (sqrt_pos.mpr (by linarith : (0:ℝ) < p)) hs

theorem spacing_cost (N : ℕ) : ModulusCost (spacingPrice N) := by
  have hL := log_natCast_nonneg N
  have hb : 0 ≤ 3*log N / (2*√(N:ℝ)) * (log N)^2 := by positivity
  have hr (p d : ℕ) : √(exp (log N/3)/(↑(p*d:ℕ):ℝ)) = √(exp (log N/3)/d) / √p := by
    have he : exp (log N/3)/(↑(p*d:ℕ):ℝ) = (exp (log N/3)/d)/p := by
      simp [Nat.cast_mul,div_eq_mul_inv,mul_assoc]
    rw [he,Real.sqrt_div (by positivity)]
  constructor
  · intro d
    unfold spacingPrice
    positivity
  · intro p d hp
    have hp' : 1 ≤ √p := one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ p by omega))
    unfold spacingPrice
    rw [hr]
    apply mul_le_mul_of_nonneg_left _ hb
    linarith only [div_le_self (sqrt_nonneg (exp (log N/3)/d)) hp']
  · intro p d hp
    unfold spacingPrice
    rw [hr,mul_left_comm (g p)]
    apply mul_le_mul_of_nonneg_left _ hb
    have hg := mul_le_mul_of_nonneg_right (pay_root hp) (sqrt_nonneg (exp (log N/3)/d))
    rw [one_div,inv_mul_eq_div] at hg
    linarith only [hg,(g_pos hp).2]

theorem exp_price (hL : 4600 ≤ L) : 1000000 * L^3 ≤ exp (0.01*L) := by
  have he : (1000000:ℝ) ≤ exp 15 := calc
    _ ≤ (2.7:ℝ)^15 := by norm_num
    _ ≤ (exp 1)^15 := pow_le_pow_left₀ (by norm_num)
      (by linarith only [exp_one_gt_d9]) _
    _ = exp 15 := by rw [← exp_nat_mul]; norm_num
  have h : 100*L ≤ exp (L/300) := by
    have hp := mul_le_mul_of_nonneg_left (add_one_le_exp (L/300-15))
      (by norm_num : (0:ℝ) ≤ 1000000)
    have hh := mul_le_mul_of_nonneg_right he (exp_pos (L/300-15)).le
    rw [← exp_add,add_sub_cancel] at hh
    linarith only [hp,hh,hL]
  have hc := pow_le_pow_left₀ (by linarith only [hL]) h 3
  rw [← exp_nat_mul,show ((3:ℕ):ℝ) * (L/300) = 0.01*L by push_cast; ring] at hc
  exact (show 1000000 * L^3 = (100*L)^3 by ring).le.trans hc

theorem spacing_saving (hn : 0 < N) (hm : 0 < m) (hL : 4600 ≤ log N)
    (hs : 1 ≤ s) (h : 3*s ≤ 0.485*log N - log m) :
    (m:ℝ) / √N ≤ exp (-0.01*log N-2*s) ∧
      (m:ℝ) / √N * √(exp (log N/3)/m) ≤ exp (-0.01*log N-2*s) := by
  have hN : 0 < (N:ℝ) := by positivity
  have hx : 0 < (m:ℝ) := by positivity
  have hr : 0 < √N := by positivity
  constructor
  · rw [← log_le_log_iff (by positivity) (exp_pos _),log_div hx.ne' hr.ne',
      log_sqrt hN.le,log_exp]
    linarith only [hs,hL,h]
  · rw [← log_le_log_iff (by positivity) (exp_pos _),
      log_mul (by positivity) (by positivity),log_div hx.ne' hr.ne',
      log_sqrt hN.le,log_sqrt (by positivity),log_div (exp_pos _).ne' hx.ne',log_exp,log_exp]
    linarith only [hL,h,log_natCast_nonneg m]

theorem product_seven_scale (hn : 0 < N) (hm : 0 < m) (hl : 4600 ≤ log N)
    (hs : 1 ≤ s) (h : 3*s ≤ 0.485*log N - log m) :
    ((m:ℝ) / 0.2814) * (128 * 1.001 * spacingPrice N m) / (1.005 * v seven) ≤ base s ∧
    (m:ℝ) * seven.prod ≤ √N := by
  have hN : 0 < log N := by linarith only [hl]
  refine ⟨?_,(prime_seven_scale hn hm hl hs (by linarith only [hl,h])).2⟩
  obtain ⟨ha,hb⟩ := spacing_saving hn hm hl hs h
  have h₁ := mul_le_mul_of_nonneg_right ha (pow_nonneg hN.le 3)
  have h₂ := mul_le_mul_of_nonneg_right hb (pow_nonneg hN.le 3)
  have h₃ := mul_le_mul_of_nonneg_left (exp_price hl) (exp_pos (-0.01*log N-2*s)).le
  rw [← exp_add,show -0.01*log N - 2*s + 0.01*log N = -2*s by ring] at h₃
  rw [v_seven]
  unfold spacingPrice base
  simp only [div_eq_mul_inv,mul_inv_rev] at h₁ h₂ ⊢
  linarith only [h₁,h₂,h₃,exp_pos (-2*s)]

end SpectralChen.Resolvent
end
end

/- SpectralChen.Samples.GlobalLocalMask -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Local
open Finset DirichletCharacter SpectralChen.Resolvent
open scoped Classical

variable {N d p : ℕ} {I : List ℕ} {w : ℕ → ℝ} {M ε : ℝ}

def masked (N : ℕ) (I : List ℕ) (w : ℕ → ℝ) (n : ℕ) :=
  w n * prefixMask N I (SpectralChen.Resolvent.residue N n)

theorem mask_empty (N : ℕ) (w : ℕ → ℝ) : masked N [] w = w := by
  ext n
  simp [masked,prefixMask]

theorem mask_rec (N p : ℕ) (I : List ℕ) (w : ℕ → ℝ) {n : ℕ} (hn : n < N) :
    masked N (p::I) w n = masked N I (if p ∣ N then w else off N p w) n := by
  have he : n  %  p = N  %  p ↔ p ∣ N-n := Nat.modEq_iff_dvd' hn.le
  unfold masked
  by_cases hd : p ∣ N
  · simp [hd,prefixMask,SignedStep.extend,hit]
  · by_cases hu : p ∣ N-n <;> simp [prefixMask,SignedStep.extend,hit,hd,SpectralChen.Resolvent.residue,he,hu,off]

theorem Band.congr {w' : ℕ → ℝ} (h : Band N d w M ε) (he : ∀ n < N, w' n = w n) :
    Band N d w' M ε := by
  intro χ
  have eq : transform N w' χ = transform N w χ :=
    sum_congr rfl fun n hn => by rw [he n (mem_range.mp hn)]
  rw [eq]
  exact h χ

theorem Band.factor [NeZero d] (h : Band N (p*d) w M ε) (hw : Support N (p*d) w)
    (hc : p.Coprime d) (hp : Nat.Prime p) (ho : 3 ≤ p) (he : 0 ≤ ε) :
    Band N d (if p ∣ N then w else off N p w)
      ((if p ∣ N then 1 else 1-g p)*M) (2*(1-g p)*ε) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases ha : p ∣ N
  · rw [ite_eq_left ha,ite_eq_left ha,one_mul]
    have hp' : (3:ℝ) ≤ p := by exact_mod_cast ho
    have hg : g p ≤ 1/2 := by
      unfold g
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact (h.restrict hw).widen (by linarith only [mul_le_mul_of_nonneg_right hg he])
  · rw [ite_eq_right ha,ite_eq_right ha]
    exact h.exclude hw hc (hp.coprime_iff_not_dvd.mpr ha).symm hp

theorem Band.mask [NeZero d] (hd : I.Nodup)
    (hp : ∀ p ∈ I, p.Prime ∧ 3 ≤ p ∧ p.Coprime d)
    (he : 0 ≤ ε) (h : Band N (I.prod*d) w M ε) (hw : Support N (I.prod*d) w) :
    Band N d (masked N I w) (prob N I * M) (2^I.length * v I * ε) := by
  induction I generalizing w M ε with
  | nil =>
    simp only [List.prod_nil,one_mul] at h
    simpa [mask_empty,prob,independent,prefixMask,v] using h
  | cons p I ih =>
    obtain ⟨hpn,hi⟩ := List.nodup_cons.mp hd
    obtain ⟨hprime,ho,hp1⟩ := hp p List.mem_cons_self
    have hp' := fun q hq => hp q (List.mem_cons_of_mem p hq)
    have hp2 := head_coprime hprime hpn (fun q hq => (hp' q hq).1)
    have hI := list_primes_pos (J:=I) fun q hq => (hp' q hq).1
    have : NeZero (I.prod*d) := ⟨(Nat.mul_pos hI (NeZero.pos _)).ne'⟩
    rw [List.prod_cons,mul_assoc] at h hw
    have hb := h.factor hw (Nat.coprime_mul_iff_right.mpr ⟨hp2,hp1⟩) hprime ho he
    have hv : 0 ≤ 2*(1-g p)*ε :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (g_pos ho).2.le)) he
    have hs : Support N (I.prod*d) (if p ∣ N then w else off N p w) := by
      split
      · exact hw.drop
      · exact hw.exclude
    have hu := ih hi hp' hv hb hs
    rw [prob_cons hd,List.length_cons,pow_succ,v]
    rw [show (if p ∣ N then 1 else 1-g p)*prob N I*M =
        prob N I * ((if p ∣ N then 1 else 1-g p)*M) by ring,
      show 2^I.length*2*((1-g p)*v I)*ε = 2^I.length*v I*(2*(1-g p)*ε) by ring]
    exact hu.congr fun _ hn => mask_rec N p I w hn

theorem Band.masked_ap [NeZero d] (hd : I.Nodup)
    (hp : ∀ p ∈ I, p.Prime ∧ 3 ≤ p ∧ p.Coprime d)
    (he : 0 ≤ ε) (h : Band N (I.prod*d) w M ε) (hw : Support N (I.prod*d) w)
    (hc : N.Coprime d) :
    |ap N d (masked N I w) - prob N I * M / d.totient| ≤ 2^I.length * v I * ε :=
  (Band.mask hd hp he h hw).ap_bound hc

end SpectralChen.Intervals.Rows.Quadratic.Local
end
end

/- SpectralChen.Transfer.GlobalResolventPrimeCap -/
section
noncomputable section
namespace SpectralChen.Resolvent
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows (V)
open Real Finset

theorem prod_nat_g {A : List ℕ} (ha : ∀ p ∈ A, 3 ≤ p) :
    1 ≤ (A.prod:ℝ) * (A.map g).prod := by
  induction A with
  | nil => simp
  | cons p A ih =>
    have h : (3:ℝ) ≤ p := by exact_mod_cast ha p List.mem_cons_self
    rw [List.map_cons,List.prod_cons,List.prod_cons,Nat.cast_mul,mul_mul_mul_comm]
    have h1 : 1 ≤ (p:ℝ)*g p := by
      unfold g
      rw [← mul_div_assoc,mul_one]
      exact (one_le_div (by linarith)).mpr (by linarith)
    exact one_le_mul_of_one_le_of_one_le h1 (ih fun a h => ha a (List.mem_cons_of_mem _ h))

theorem cap_small {D : Sample} {I : List ℕ} (hL : 1 ≤ D.L)
    (hmin : 3 ≤ D.L * v (I ++ seven)) :
    2.5 * D.lam 1 * (9*D.L) ≤ 0.005 * v (I ++ seven) := by
  have h : 0 < D.L := by linarith
  unfold Sample.lam
  field_simp
  linarith only [hmin]

theorem v_mono {J I : List ℕ} (ho : ∀ p ∈ J ++ I, 3 ≤ p) :
    v (J ++ I) ≤ v I := by
  have hv (A : List ℕ) (h : ∀ p ∈ A, 3 ≤ p) : 0 ≤ v A := by
    induction A with
    | nil => simp [v]
    | cons p A ih =>
      rw [v]
      exact mul_nonneg (sub_nonneg.mpr (g_pos (h p List.mem_cons_self)).2.le)
        (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
  induction J with
  | nil => simp
  | cons p J ih =>
    rw [List.cons_append] at ho ⊢
    have ht : ∀ q ∈ J ++ I, 3 ≤ q := fun q hq => ho q (List.mem_cons_of_mem _ hq)
    rw [v]
    exact le_trans (mul_le_of_le_one_left (hv _ ht)
      (sub_le_self _ (g_pos (ho p List.mem_cons_self)).1.le)) (ih ht)

theorem masked_rows {N q : ℕ} {z : ℝ} {J : List ℕ} (I : List ℕ) (hN : 0 < N) (hq : 0 < q)
    (hc : q.Coprime J.prod) (hJ : J.Nodup) (hp : ∀ p ∈ J, Nat.Prime p)
    (ha : ∀ p ∈ J, ¬p ∣ N) (ho : ∀ p ∈ J, 3 ≤ p) :
    0 ≤ primeRows N z q (Sample.mixed N I J) ∧
    primeRows N z q (Sample.mixed N I J) ≤ 9*log N * (1 / q.totient) * (J.map g).prod := by
  have ht : 0 ≤ primeRows N z q (Sample.mixed N I J) ∧
      primeRows N z q (Sample.mixed N I J) ≤ primeRows N z q (bits N J) := by
    have hu : ∀ n ∈ range N,
        let a := if q ∣ N-n then starWeight N (starPrimes N z q) n / ((N:ℝ)/6) else 0
        0 ≤ a * Sample.mixed N I J (residue N n) ∧
          a * Sample.mixed N I J (residue N n) ≤ a * bits N J (residue N n) := by
      intro n hn
      have hn' := mem_range.mp hn
      have hw := div_nonneg (star_nonneg (starPrimes N z q) hn')
        (by positivity : (0:ℝ) ≤ (N:ℝ)/6)
      simp only [Sample.mixed,mask_value _ hn',bits,hit_prod hn' hJ hp ha]
      split_ifs <;> simp [hw]
    exact ⟨sum_nonneg (fun n hn => (hu n hn).1),sum_le_sum (fun n hn => (hu n hn).2)⟩
  refine ⟨ht.1,ht.2.trans ((primeRows_hits_cap hN hq hc hJ hp ha).trans ?_)⟩
  have hj := list_primes_pos hp
  have hq' := Nat.totient_pos.mpr hq
  have hφ : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hg := prod_nat_g ho
  have hℓ := log_natCast_nonneg N
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hφ hℓ,
    mul_le_mul_of_nonneg_left hg (mul_nonneg (Nat.cast_nonneg q) hℓ),
    mul_nonneg (Nat.cast_nonneg q) hℓ]

theorem prime_lattice {N q : ℕ} {z key : ℝ} {P J I A : List ℕ}
    (hN : 0 < N) (hq : 0 < q) (hL : 1 ≤ log N)
    (hP : (P ++ seven).Nodup)
    (hcover : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hpr : ∀ p ∈ P, 9 ≤ p ∧ q.Coprime p)
    (hmin : 3 ≤ log N * v (P ++ seven))
    (hIJ : P = J ++ I) (ha : A.Sublist J) (hact : ∀ p ∈ A, ¬p ∣ N) :
    -(primeSample N z q P key (primeReference P q)).E I A ≤ 1.005 * v (I ++ seven) := by
  have hfull : P ++ seven = J ++ (I ++ seven) := by simp [hIJ]
  have hv : prob N (P ++ seven) = V N z := by
    have h := reference_value (N:=N) (q:=1) hP hcover
    simpa [primeReference,prob] using h
  have ho : ∀ p ∈ P ++ seven, 3 ≤ p := fun p hp => ((hcover p).mp hp).2.1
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
  have hmem (p : ℕ) (hp : p ∈ A) : p ∈ P := by simp [hIJ,ha.subset hp]
  have hA (p : ℕ) (hp : p ∈ A) := hpr p (hmem p hp)
  have href (K : List ℕ) (hk : K.Sublist A) :
      primeReference P q (Sample.mixed N I K) =
        (1/(q.totient:ℝ)) * (prob N (I ++ seven) * (K.map g).prod) := by
    rw [primeReference,LinearMap.smul_apply,smul_eq_mul,hfull]
    exact congrArg (fun x : ℝ => 1/(q.totient:ℝ)*x)
      (mixed_hits hnd (hk.trans ha) (fun p hp => hact p (hk.subset hp)))
  apply Sample.LatticeBounds.lattice (k:=9*log N)
  refine ⟨hL,(one_le_div hpv).mpr hu.1,hq,fun p hp => (hA p hp).1,
    by linarith only [hL],cap_small hL hmin',?_,?_,?_⟩
  · intro K hk
    have hn := hP.sublist ((hk.trans ha).trans (show J.Sublist (P ++ seven) by
      rw [hfull]; exact List.sublist_append_left _ _))
    exact masked_rows I hN hq (list_coprime fun p hp => (hA p (hk.subset hp)).2)
      hn (fun p hp => ((hcover p).mp (by simp [hmem p (hk.subset hp)])).1)
      (fun p hp => hact p (hk.subset hp)) (fun p hp => by
        have := (hA p (hk.subset hp)).1; omega)
  · intro K hk
    change 0 ≤ primeReference P q (Sample.mixed N I K) ∧
      primeReference P q (Sample.mixed N I K) ≤ 1/(q.totient:ℝ) * (K.map g).prod
    rw [href K hk]
    have hg := g_product_pos (A:=K) (fun p hp => by
      have := (hA p (hk.subset hp)).1; omega)
    have hpos := hhalf.2.2.trans_le hhalf.1
    exact ⟨by positivity,mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hg.le hhalf.2.1) (by positivity)⟩
  · change primeReference P q (Sample.mixed N I A) ≤
      V N z / v (P ++ seven) * v (I ++ seven) * (1 / q.totient) * (A.map g).prod
    rw [href A (List.Sublist.refl _),←mul_assoc,mul_comm (1/(q.totient:ℝ))]
    have hg := g_product_pos (A:=A) (fun p hp => by have := (hA p hp).1; omega)
    apply mul_le_mul_of_nonneg_right _ hg.le
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_mul_eq_mul_div,le_div_iff₀ hpv]
    exact hmass

end SpectralChen.Resolvent

end
end

/- SpectralChen.Transfer.GlobalResolventFinite -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite
open SignedStep Real

def E (D : Sample) (I A : List ℕ) :=
  SignedStep.measure (hit D.N) g D.lam (D.μ - D.μ₀) (D.factor A)
    (prefixMask D.N I) A

def value (D : Sample) (s : ℝ) (I A : List ℕ) := E D I A / (v I * s)

def Fits (D : Sample) (t h : ℝ) (A : List ℕ) (k : ℕ) :=
  (k:ℝ)*h ≤ t - D.logProduct A

def Covers (D : Sample) (s t h : ℝ) (J I : List ℕ) (P : Bounds) :=
  ∀ (A : List ℕ), A.Sublist J → (∀ p ∈ A, ¬p ∣ D.N) → ∀ k, Fits D t h A k →
    Encloses (P k) (value D s I A)

def Cap (D : Sample) (s cap : ℝ) (R : List ℕ) :=
  ∀ (J I A : List ℕ), R = J ++ I → A.Sublist J → (∀ p ∈ A, ¬p ∣ D.N) →
    -value D s I A ≤ cap

def mass (p : ℕ) := 1 / ((p:ℝ)-2)

variable {D : Sample} {s t h cap : ℝ} {J I A R : List ℕ}
    {P Q : Bounds} {p j k : ℕ}

theorem Fits.shift (hfit : Fits D t h A k) (hj : log p ≤ j*h) (hjk : j ≤ k) :
    Fits D t h (A ++ [p]) (k-j) := by
  have htime := D.time_append A p
  unfold Sample.time at htime
  unfold Fits at *
  rw [Nat.cast_sub hjk]
  linarith only [hfit,htime,hj]

theorem Covers.mono (hc : Covers D s t h J I P) (hle : P ≤ Q) :
    Covers D s t h J I Q := by
  intro A hA ha k hk
  obtain ⟨u,d⟩ := hc A hA ha k hk
  exact ⟨u.trans (hle k).1,d.trans (hle k).2⟩

theorem Covers.inf (hc : Covers D s t h J I P) (hc' : Covers D s t h J I Q) :
    Covers D s t h J I (P ⊓ Q) := by
  intro A hA ha k hk
  obtain ⟨u,d⟩ := hc A hA ha k hk
  obtain ⟨u',d'⟩ := hc' A hA ha k hk
  exact ⟨le_min u u', le_min d d'⟩

theorem normalized (D : Sample) (hs : 0 < s) (hp : 3 ≤ p) (hI : ∀ a ∈ I, 3 ≤ a)
    (A : List ℕ) :
    (1+g p * D.lam (1+A.length)) * value D s (p::I) A =
      value D s I A + mass p * (value D s I A - value D s I (A ++ [p])) := by
  have hv : 0 < v I := by
    induction I with
    | nil => simp [v]
    | cons a I ih =>
      rw [v]
      exact mul_pos (sub_pos.mpr (g_pos (hI a List.mem_cons_self)).2)
        (ih fun q hq => hI q (List.mem_cons_of_mem _ hq))
  have hg := g_pos hp
  have ht : (1+g p*D.lam (1+A.length))*E D (p::I) A =
      E D I A - g p * E D I (A++[p]) := by
    simp only [E,prefixMask,D.factor_append]
    exact recurrence _ _ _ _ _ _ _ _ hg.1.ne'
  have hmass : g p / (1-g p) = mass p :=
    prime_mass _ (by exact_mod_cast (show 2 < p by omega))
  unfold value
  rw [v,mul_assoc,←hmass]
  exact normalize hg.2 (mul_pos hv hs) ht

theorem Covers.advance (hc : Covers D s t h (J ++ [p]) I P)
    (hs : 0 < s) (hr : R = J ++ p::I) (ho : ∀ a ∈ R, 3 ≤ a)
    (hc₀ : Cap D s cap R) (hp : Valid cap P) (hj : log p ≤ j*h) :
    Covers D s t h J (p::I) (step cap (mass p) j P) := by
  have h3 := ho p (by simp [hr])
  have hI : ∀ a ∈ I, 3 ≤ a := fun a h => ho a (by simp [hr,h])
  have h3' : (3:ℝ) ≤ p := by exact_mod_cast h3
  have hx : 0 ≤ mass p := div_nonneg (by norm_num) (by linarith)
  intro A hA ha k hk
  have hold := hc A (hA.trans (List.sublist_append_left _ _)) ha k hk
  have hcap := hc₀ _ _ A hr hA ha
  have hrec := normalized D hs h3 hI A
  by_cases hd : p ∣ D.N
  · have hin : E D (p::I) A = E D I A := by
      simp only [E,prefixMask]
      exact inactive _ _ _ _ _ _ _ _ (fun _ => ite_eq_left hd)
    apply propagate_inactive hp hx hold _ hcap
    have hg := g_pos h3
    have hmass : g p/(1-g p) = mass p := prime_mass _ (by linarith)
    have hne := (sub_pos.mpr hg.2).ne'
    unfold value
    rw [hin,v,mul_assoc,←hmass,←div_div]
    have he : 1 + g p/(1-g p) = 1/(1-g p) := by field_simp; ring
    rw [he]
    ring
  · have hρ : 0 ≤ g p * D.lam (1+A.length) := by
      have := (g_pos h3).1
      unfold Sample.lam
      positivity
    have hnew : ∀ a ∈ A ++ [p], ¬a ∣ D.N := by
      intro a hm
      rcases List.mem_append.mp hm with h | h
      · exact ha a h
      · simpa only [List.mem_singleton.mp h] using hd
    apply propagate hp hx hρ hrec hold _ hcap
    split
    · rename_i hle
      exact hc _ (hA.append_right [p]) hnew _ (hk.shift hj hle)
    · exact hc₀ _ _ _ (by simpa [List.append_assoc] using hr) (hA.append_right [p]) hnew

def advanceAll (cap : ℝ) (j : ℕ) (L : List ℝ) (P : Bounds) :=
  L.foldr (fun x Q => step cap x j Q) P

theorem mass_nonneg (hp : 3 ≤ p) : 0 ≤ mass p := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (by norm_num) (by linarith)

theorem valid_all {L : List ℝ} (hL : ∀ x ∈ L, 0 ≤ x) (hp : Valid cap P) :
    Valid cap (advanceAll cap j L P) := by
  induction L with
  | nil => exact hp
  | cons x L ih =>
    exact valid_step (ih (fun _ h => hL _ (List.mem_cons_of_mem _ h)))
      (hL x List.mem_cons_self)

theorem Covers.many {B : List ℕ}
    (hc : Covers D s t h (J ++ B) I P) (hs : 0 < s)
    (hr : R = J ++ (B ++ I)) (ho : ∀ a ∈ R, 3 ≤ a)
    (hc₀ : Cap D s cap R) (hp : Valid cap P) (hj : ∀ p ∈ B, log p ≤ j*h) :
    Covers D s t h J (B ++ I) (advanceAll cap j (B.map mass) P) := by
  induction B generalizing J with
  | nil => simpa [advanceAll] using hc
  | cons p B ih =>
    have he : R = J ++ p :: (B ++ I) := hr
    have hsub : (J ++ [p]) ++ B = J ++ (p::B) := by simp
    have hprev := ih (J:=J++[p]) (by rw [hsub]; exact hc) (by simp [he])
      (fun q h => hj q (List.mem_cons_of_mem _ h))
    have hvalid : Valid cap (advanceAll cap j (B.map mass) P) := by
      apply valid_all _ hp
      intro x hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
      exact mass_nonneg (ho q (by simp [he,hq]))
    exact hprev.advance hs he ho hc₀ hvalid (hj p List.mem_cons_self)

end SpectralChen.Resolvent.Finite

end
end

/- SpectralChen.Transfer.GlobalResolventReflect -/
section
noncomputable section
namespace SpectralChen.Resolvent
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell (prod)
open Real Finset

def killed (u : ℕ) (ω : Outcome) (p : ℕ) : ℝ := if p ∣ u then 0 else ω p

def conditional (P : List ℕ) (u : ℕ) : Average where
  toFun f := independent P (fun ω => f (killed u ω))
  map_add' := by
    intro f h
    exact (independent P).map_add (fun ω => f (killed u ω)) (fun ω => h (killed u ω))
  map_smul' := by
    intro c f
    exact (independent P).map_smul c (fun ω => f (killed u ω))

def reflection (c : Cell) (N : ℕ) : Average :=
  weightedRows N (c.sample N) prod (fun a => c.density N a / ((N:ℝ)/6))

def reflectedRef (c : Cell) (N : ℕ) (P : List ℕ) : Average :=
  ∑ a ∈ c.sample N, (c.density N a / ((N:ℝ)/6)) • conditional (P ++ seven) (prod a)

def reflectedSample (c : Cell) (N : ℕ) (P : List ℕ) (key C : ℝ) : Sample :=
  ⟨N,1,true,key,C,reflection c N,reflectedRef c N P,P⟩

variable {c : Cell} {N u : ℕ} {P I J A : List ℕ}

theorem killed_hit {p : ℕ} (hp : p.Prime) (N u : ℕ) (ω : Outcome) :
    hit N p (killed u ω) = hit (N*u) p ω := by
  simp [hit,killed,hp.dvd_mul]
  split_ifs <;> simp_all

theorem killed_mask (hp : ∀ p ∈ I, Nat.Prime p) (N u : ℕ) (ω : Outcome) :
    prefixMask N I (killed u ω) = prefixMask (N*u) I ω := by
  induction I with
  | nil => rfl
  | cons p I ih =>
    rw [prefixMask,prefixMask,SignedStep.extend,SignedStep.extend,
      killed_hit (hp p List.mem_cons_self),ih fun a h => hp a (List.mem_cons_of_mem p h)]

theorem conditional_bound (hnd : (J ++ I).Nodup)
    (hpr : ∀ p ∈ J ++ I, Nat.Prime p ∧ 3 ≤ p) (hA : A.Sublist J) :
    0 ≤ conditional (J ++ I) u (fun ω => prefixMask N I ω * bits N A ω) ∧
    conditional (J ++ I) u (fun ω => prefixMask N I ω * bits N A ω) ≤
      prob (N*u) I * (A.map g).prod := by
  have hp (p : ℕ) (h : p ∈ I) := hpr p (by simp [h])
  have ha (p : ℕ) (h : p ∈ A) := hpr p (by simp [hA.subset h])
  have hbits (ω : Outcome) : bits N A (killed u ω) = bits (N*u) A ω := by
    unfold bits
    congr 1
    exact List.map_congr_left fun p h => killed_hit (ha p h).1 N u ω
  have he : conditional (J ++ I) u (fun ω => prefixMask N I ω * bits N A ω) =
      independent (J ++ I) (fun ω => prefixMask (N*u) I ω * bits (N*u) A ω) := by
    simp only [conditional,LinearMap.coe_mk,AddHom.coe_mk,
      killed_mask (fun p h => (hp p h).1),hbits]
  have hg := (g_product_pos (A:=A) (fun p h => (ha p h).2)).le
  have hm := prob_range (N:=N*u) (hnd.sublist (List.sublist_append_right J I))
    (fun p h => (hp p h).2)
  have hnn := mul_nonneg (hm.2.2.le.trans hm.1) hg
  rw [he]
  by_cases hd : ∀ p ∈ A, ¬ p ∣ N*u
  · rw [mixed_hits hnd hA hd]
    exact ⟨hnn,le_rfl⟩
  push Not at hd
  obtain ⟨p,hp',hd⟩ := hd
  have hz : (fun ω => prefixMask (N*u) I ω * bits (N*u) A ω) = 0 := by
    funext ω
    have hz : bits (N*u) A ω = 0 := by
      apply List.prod_eq_zero
      exact List.mem_map.mpr ⟨p,hp',ite_eq_left hd⟩
    simp [hz]
  rw [hz,map_zero]
  exact ⟨le_rfl,hnn⟩

theorem reflection_eq (f : Outcome → ℝ) :
    reflection c N f = c.L N (fun u => f (residue N u)) / ((N:ℝ)/6) := by
  unfold reflection
  rw [Cell.L,Finset.sum_div]
  simp only [weightedRows,LinearMap.coe_mk,AddHom.coe_mk,div_mul_eq_mul_div]

theorem residue_nonnegative (N u : ℕ) (I J : List ℕ) :
    0 ≤ Sample.mixed N I J (residue N u) := by
  unfold Sample.mixed
  refine mul_nonneg ?_ ?_
  · generalize I ++ seven = R
    induction R with
    | nil => exact zero_le_one
    | cons p R ih =>
      rw [prefixMask,SignedStep.extend]
      apply mul_nonneg ih
      unfold hit residue
      split_ifs <;> norm_num
  · unfold bits
    apply List.prod_nonneg
    intro x hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    unfold hit residue
    split_ifs <;> norm_num

theorem lattice_count (hJ : 0 < J.prod) (N : ℕ) :
    (((range N).filter (fun u => J.prod ∣ N-u)).card:ℝ) ≤ (N:ℝ)/J.prod := by
  let s := (range N).filter (fun u => J.prod ∣ N-u)
  have hs : s.card ≤ (Icc 1 (N/J.prod)).card := by
    refine card_le_card_of_injOn (fun u => (N-u)/J.prod) ?_ ?_
    · intro t ht
      have ht' := mem_range.mp (mem_filter.mp ht).1
      exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hJ).mpr (by
        simpa using Nat.le_of_dvd (by omega : 0 < N-t) (mem_filter.mp ht).2),
        Nat.div_le_div_right (Nat.sub_le _ _)⟩
    · intro t ht u hu h
      have ht' := mem_range.mp (mem_filter.mp ht).1
      have hu' := mem_range.mp (mem_filter.mp hu).1
      have h' := congrArg (fun x => J.prod*x) h
      change J.prod*((N-t)/J.prod) = J.prod*((N-u)/J.prod) at h'
      rw [Nat.mul_div_cancel' (mem_filter.mp ht).2,Nat.mul_div_cancel' (mem_filter.mp hu).2] at h'
      omega
  have hd : s.card ≤ N / J.prod := by simpa using hs
  exact (Nat.cast_le.mpr hd).trans Nat.cast_div_le

theorem reflection_mixed (hN : 0 < N) (hz : 2 ≤ c.z) (ha : c.Z ≤ c.Y-c.h)
    (hb : c.b = log N) (hd : J.Nodup)
    (hp : ∀ p ∈ J, Nat.Prime p) (hact : ∀ p ∈ J, ¬p ∣ N) (ho : ∀ p ∈ J, 3 ≤ p)
    (I : List ℕ) :
    0 ≤ reflection c N (Sample.mixed N I J) ∧
    reflection c N (Sample.mixed N I J) ≤ 9*log N * 0.2814 * (J.map g).prod := by
  rw [reflection_eq]
  constructor
  · exact div_nonneg (sum_nonneg (fun a _ => mul_nonneg (c.density_nonneg N a)
      (residue_nonnegative N (prod a) I J))) (by positivity)
  let F := fun u => Sample.mixed N I J (residue N u)
  have hk := c.lattice_bound hN hz ha (c.fiber_six N) (F:=F)
    (fun u => residue_nonnegative N u I J)
  have hj := list_primes_pos hp
  have hw : Cell.latticeSum N c.z F ≤ (N:ℝ)/J.prod * (1/4) := by
    unfold Cell.latticeSum
    calc
      _ ≤ ∑ u ∈ Cell.lattice N c.z, if J.prod ∣ N-u then (1:ℝ)/4 else 0 := by
        apply sum_le_sum
        intro u hu
        have hn := mem_range.mp (mem_filter.mp hu).1
        have hb' : Cell.w ((u:ℝ)/N) ≤ 1/4 := by
          unfold Cell.w
          split <;> nlinarith [sq_nonneg ((u:ℝ)/N-1/2)]
        dsimp only [F,Sample.mixed,bits]
        rw [hit_prod hn hd hp hact,mask_value _ hn]
        split_ifs <;> norm_num <;> exact hb'
      _ ≤ ∑ u ∈ range N, if J.prod ∣ N-u then (1:ℝ)/4 else 0 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by split <;> norm_num
      _ ≤ _ := by
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (lattice_count hj N) (by norm_num)
  have hd' := hk.trans (mul_le_mul_of_nonneg_left hw
    (by have := c.bpos; positivity))
  refine (div_le_div_of_nonneg_right hd' (by positivity : (0:ℝ) ≤ (N:ℝ)/6)).trans ?_
  rw [hb]
  have hG := prod_nat_g ho
  have hℓ := log_natCast_nonneg N
  norm_num only [Nat.cast_ofNat]
  field_simp
  nlinarith only [hℓ,mul_le_mul_of_nonneg_left hG hℓ]
end SpectralChen.Resolvent
end
end

/- SpectralChen.Transfer.GlobalResolventFiniteCap -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite
open SignedStep

private theorem error_advance {g l a b a₀ b₀ C : ℝ}
    (hg : 0 ≤ g) (hg' : g ≤ 1/2) (hl : 0 ≤ l) (hl' : l ≤ 1/100)
    (hc : 0 ≤ C)
    (ha : |a-a₀| ≤ 2*l*(g*C)) (hb : |b-b₀| ≤ 2*l*C)
    (ha₀ : |a₀| ≤ g*C) (hb₀ : |b₀| ≤ C) :
    |(1+g*l)*a - g*l*b - a₀| ≤ 4*l*(g*C) := by
  have he : (1+g*l)*a - g*l*b - a₀ =
      (a-a₀) + (g*l*a - g*l*b) := by ring
  have ha' : |a| ≤ 2*l*(g*C)+g*C := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp ha,abs_le.mp ha₀]
  have hb' : |b| ≤ 2*l*C+C := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hb,abs_le.mp hb₀]
  have hsmall : 2*l*g + g + 2*l + 1 ≤ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hg') (sub_nonneg.mpr hl')]
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add ha (abs_sub _ _)).trans
  rw [abs_mul (g*l) a,abs_mul (g*l) b,abs_of_nonneg (mul_nonneg hg hl)]
  have hgl := mul_nonneg hg hl
  apply (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left ha' hgl)
    (mul_le_mul_of_nonneg_left hb' hgl))).trans
  linarith only [mul_le_mul_of_nonneg_left hsmall (mul_nonneg hgl hc)]

variable {N : ℕ} {A : List ℕ} {F : Average} {C : ℝ}

theorem all_error (h : HitsBound N F A C) (hc : 0 ≤ C)
    (hA : ∀ p ∈ A, 3 ≤ p) {l : ℕ → ℝ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ 1/100 ∧ l (i+1) = l i / 2) (i : ℕ) :
    |F (packet (hit N) g l i A) - F (bits N A)| ≤
      4*l i*(C*(A.map g).prod) := by
  induction A generalizing F C i with
  | nil =>
    have he : packet (hit N) g l i [] = bits N [] := by
      funext ω; simp [packet,bits]
    rw [he,sub_self,abs_zero]
    simp only [List.map_nil,List.prod_nil,mul_one]
    have := (hl i).1
    positivity
  | cons p A ih =>
    have ha : ∀ q ∈ A, 3 ≤ q := fun q hq => hA q (List.mem_cons_of_mem _ hq)
    have hp : (3:ℝ) ≤ p := by exact_mod_cast hA p (List.mem_cons_self ..)
    have hg : 0 ≤ g p := div_nonneg (by norm_num) (by linarith)
    have hg' : g p ≤ 1/2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h₀ : HitsBound N F A C := fun J hJ => h J (List.Sublist.cons p hJ)
    let G := restrictBy F (hit N p)
    have h₁ : HitsBound N G A (g p*C) := by
      intro J hJ
      have hj := h (p::J) (List.Sublist.cons_cons p hJ)
      have he : G (bits N J) = F (bits N (p::J)) := by
        unfold G
        rw [restrictBy_apply]
        congr 1
      rw [he]
      simpa only [List.map_cons,List.prod_cons,mul_assoc,mul_left_comm,mul_comm] using hj
    have hp₀ := ih h₀ hc ha (i+1)
    have hp₁ := ih h₁ (mul_nonneg hg hc) ha (i+1)
    have hprod : 0 ≤ (A.map g).prod := by
      apply List.prod_nonneg
      intro a ha'
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha'
      exact (g_pos (show 3 ≤ q by have := ha q hq; omega)).1.le
    have hEq : packet (hit N) g l i (p::A) =
        (1+g p*l i) • (fun ω => hit N p ω * packet (hit N) g l (i+1) A ω) -
        (g p*l i) • packet (hit N) g l (i+1) A := by
      funext ω
      simp only [packet,reading,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    have hb : F (bits N (p::A)) = G (bits N A) := by
      unfold G
      rw [restrictBy_apply]
      congr 1
    have hr : C * ((p::A).map g).prod = g p * (C * (A.map g).prod) := by
      simp [mul_left_comm]
    rw [hr,hEq,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hb]
    apply error_advance hg hg' (hl i).1 (hl i).2.1 (mul_nonneg hc hprod)
      (b₀ := F (bits N A)) (a := G (packet (hit N) g l (i+1) A))
    · rw [(hl i).2.2,mul_assoc (g p)] at hp₁
      linarith only [hp₁]
    · rw [(hl i).2.2] at hp₀
      linarith only [hp₀]
    · rw [←mul_assoc]
      exact h₁ A (List.Sublist.refl A)
    · exact h₀ A (List.Sublist.refl A)

def joint (N : ℕ) (I J : List ℕ) (ω : Outcome) :=
  prefixMask N I ω * bits N J ω

def unitPrice (D : Sample) (s : ℝ) := s * D.M / D.Q.totient

structure Lattice (D : Sample) (s cap k : ℝ) (R : List ℕ) : Prop where
  large : 1 ≤ D.L
  scale : 1 ≤ D.C
  coeff : 0 < s
  conductor : 0 < D.Q
  odd : ∀ p ∈ R, 3 ≤ p
  budget : 1 ≤ k
  small : 4*D.lam 1*k ≤ (cap-1)*v R
  actual : ∀ J I A, R = J ++ I → A.Sublist J → (∀ p ∈ A, ¬p ∣ D.N) →
    0 ≤ D.μ (joint D.N I A) ∧
    D.μ (joint D.N I A) ≤ k * unitPrice D s * (A.map g).prod
  reference : ∀ J I A, R = J ++ I → A.Sublist J → (∀ p ∈ A, ¬p ∣ D.N) →
    0 ≤ D.μ₀ (joint D.N I A) ∧
    D.μ₀ (joint D.N I A) ≤ unitPrice D s * (A.map g).prod ∧
    D.μ₀ (joint D.N I A) ≤ D.C * v I * unitPrice D s * (A.map g).prod

namespace Lattice
variable {D : Sample} {s cap k : ℝ} {R J I : List ℕ} (h : Lattice D s cap k R)
include h

theorem pair (he : R = J ++ I) (ha : A.Sublist J) (hact : ∀ p ∈ A, ¬p ∣ D.N) :
    -value D s I A ≤ cap ∧ value D s I A * v I ≤ k + 4*D.lam 1*k := by
  have hc : 0 < D.C := lt_of_lt_of_le zero_lt_one h.scale
  have hs := h.coeff
  have hq := Nat.totient_pos.mpr h.conductor
  have hm : 0 < D.M := by unfold Sample.M; split <;> norm_num
  have hu : 0 < unitPrice D s := by unfold unitPrice; positivity
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one h.budget
  have ho : ∀ p ∈ A, 3 ≤ p := fun p hp => h.odd p (by simp [he,ha.subset hp])
  have hG := g_product_pos ho
  have hcancel : D.factor A * (unitPrice D s * (A.map g).prod) = s / D.C := by
    unfold Sample.factor unitPrice
    rw [mul_mul_mul_comm,factor_cancel ho]
    field_simp
  have hf : 0 ≤ D.factor A :=
    nonneg_of_mul_nonneg_left (le_trans (by positivity) hcancel.ge) (mul_pos hu hG)
  have hbound : HitsBound D.N (restrictBy (D.μ - D.μ₀) (prefixMask D.N I)) A
      (k * unitPrice D s) := by
    intro K hj
    have hJ := g_product_pos (A:=K) fun p hp => ho p (hj.subset hp)
    have hact' := fun p hp => hact p (hj.subset hp)
    obtain ⟨a,b⟩ := h.actual J I K he (hj.trans ha) hact'
    obtain ⟨c,d,_⟩ := h.reference J I K he (hj.trans ha) hact'
    have hd := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hu.le h.budget) hJ.le
    change |D.μ (joint D.N I K) - D.μ₀ (joint D.N I K)| ≤ _
    exact abs_le.mpr ⟨by linarith only [a,d,hd],by linarith only [b,c]⟩
  obtain ⟨a,b⟩ := h.actual J I A he ha hact
  obtain ⟨c,_,d⟩ := h.reference J I A he ha hact
  have hE := all_error hbound (mul_pos hk hu).le ho (lam_small h.large) 1
  let W := D.μ (joint D.N I A) - D.μ₀ (joint D.N I A)
  have hF : |E D I A - D.factor A * W| ≤ 4*D.lam 1*k*s := by
    unfold E SignedStep.measure
    rw [←mul_sub,abs_mul,abs_of_nonneg hf]
    apply (mul_le_mul_of_nonneg_left hE hf).trans
    have hl := (lam_small h.large 1).1
    calc
      _ = (4*D.lam 1*k) * (D.factor A * (unitPrice D s * (A.map g).prod)) := by ring
      _ ≤ _ := by
        rw [hcancel]
        exact mul_le_mul_of_nonneg_left (div_le_self hs.le h.scale) (by positivity)
  have hI : ∀ p ∈ J ++ I, 3 ≤ p := he ▸ h.odd
  have hv : 0 < v I := by
    have ho' : ∀ p ∈ I, 3 ≤ p := fun p hp => hI p (by simp [hp])
    clear * - ho'
    induction I with
    | nil => simp [v]
    | cons a I ih =>
      rw [v]
      exact mul_pos (sub_pos.mpr (g_pos (ho' a List.mem_cons_self)).2)
        (ih fun q hq => ho' q (List.mem_cons_of_mem _ hq))
  have hl := (lam_small h.large 1).1
  have hV : v R ≤ v I := by rw [he]; exact v_mono hI
  have hcap : 0 ≤ cap-1 := by
    have hpos : 0 < v R := by
      have hd := h.odd
      clear * - hd
      induction R with
      | nil => simp [v]
      | cons a R ih =>
        rw [v]
        exact mul_pos (sub_pos.mpr (g_pos (hd a List.mem_cons_self)).2)
          (ih fun q hq => hd q (List.mem_cons_of_mem _ hq))
    exact nonneg_of_mul_nonneg_left (le_trans (by positivity) h.small) hpos
  have hsmall := h.small.trans (mul_le_mul_of_nonneg_left hV hcap)
  obtain ⟨hlo,hhi⟩ := abs_le.mp hF
  unfold W at hlo hhi
  constructor
  · have hM : D.factor A * D.μ₀ (joint D.N I A) ≤ v I * s := calc
      _ ≤ _ := mul_le_mul_of_nonneg_left d hf
      _ = (D.C * v I) * (D.factor A * (unitPrice D s * (A.map g).prod)) := by ring
      _ = _ := by rw [hcancel]; field_simp
    unfold value
    rw [←neg_div,div_le_iff₀ (by positivity)]
    linarith only [hlo,hM,mul_nonneg hf a,mul_le_mul_of_nonneg_right hsmall hs.le]
  · have hM : D.factor A * D.μ (joint D.N I A) ≤ k * s := calc
      _ ≤ _ := mul_le_mul_of_nonneg_left b hf
      _ = k * (D.factor A * (unitPrice D s * (A.map g).prod)) := by ring
      _ ≤ _ := by rw [hcancel]; exact mul_le_mul_of_nonneg_left (div_le_self hs.le h.scale) hk.le
    unfold value
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    apply le_trans _ (show (k + 4*D.lam 1*k)*s*v I ≤ _ by exact le_of_eq (by ring))
    apply mul_le_mul_of_nonneg_right _ hv.le
    linarith only [hhi,hM,mul_nonneg hf c]

theorem cap_bound : Cap D s cap R :=
  fun _ _ _ he ha hact => (h.pair he ha hact).1

theorem seed {t h' U : ℝ} (hu : k + 4*D.lam 1*k ≤ U) :
    Covers D s t h' R [] (fun _ => (U,cap)) := by
  intro A ha hact _ _
  have hr := h.pair (I:=[]) (J:=R) (by simp) ha hact
  exact ⟨le_trans (by simpa [v] using hr.2) hu,hr.1⟩

end Lattice
end SpectralChen.Resolvent.Finite

end
end

/- SpectralChen.Transfer.GlobalResolventReflectCap -/
section
noncomputable section
namespace SpectralChen.Resolvent
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell (prod)
open Finset Real

structure ReflectInput (c : Cell) (N : ℕ) (P : List ℕ) (C : ℝ) : Prop where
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
  mass : c.L N (fun _ => 1) ≤ 0.2814 * ((N:ℝ)/6)
  survival : ∀ a ∈ c.sample N, prod a < N →
    prob (N * prod a) (P ++ seven) ≤ C * v (P ++ seven)

namespace ReflectInput
variable {c : Cell} {N : ℕ} {P I J A : List ℕ} {C key : ℝ}
    (h : ReflectInput c N P C)
include h

theorem reference_bound {B : ℝ} (hB : 0 ≤ B)
    (he : P = J ++ I) (ha : A.Sublist J)
    (hu : ∀ a ∈ c.sample N, prod a < N → prob (N * prod a) (I ++ seven) ≤ B) :
    0 ≤ reflectedRef c N P (Sample.mixed N I A) ∧
    reflectedRef c N P (Sample.mixed N I A) ≤ B * 0.2814 * (A.map g).prod := by
  have hf : P ++ seven = J ++ (I ++ seven) := by simp [he]
  have hd := h.nodup
  have hp := h.primes
  rw [hf] at hd hp
  have hg := g_product_pos (A:=A) fun p hm => (hp p (by simp [ha.subset hm])).2
  have hn := h.positive
  have hw (a : Cell.Triple) := div_nonneg (c.density_nonneg N a)
    (by positivity : (0:ℝ) ≤ (N:ℝ)/6)
  have hsum : ∑ a ∈ c.sample N, c.density N a / ((N:ℝ)/6) ≤ 0.2814 := by
    rw [←sum_div,div_le_iff₀ (by positivity)]
    simpa [Cell.L] using h.mass
  simp only [reflectedRef,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,hf]
  constructor
  · apply sum_nonneg
    intro a _
    exact mul_nonneg (hw a) (conditional_bound hd hp ha).1
  calc
    _ ≤ ∑ a ∈ c.sample N, c.density N a / ((N:ℝ)/6) * (B*(A.map g).prod) := by
      apply sum_le_sum
      intro a hm
      by_cases hl : prod a < N
      · apply mul_le_mul_of_nonneg_left _ (hw a)
        exact (conditional_bound hd hp ha).2.trans (mul_le_mul_of_nonneg_right
          (hu a hm hl) hg.le)
      · rw [c.density_zero hn (not_lt.mp hl),zero_div,zero_mul,zero_mul]
    _ ≤ _ := by
      rw [←sum_mul]
      linarith only [mul_le_mul_of_nonneg_right hsum (mul_nonneg hB hg.le)]

theorem reference_main (he : P = J ++ I) (ha : A.Sublist J) :
    reflectedRef c N P (Sample.mixed N I A) ≤ C * v (I ++ seven) * 0.2814 * (A.map g).prod := by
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

theorem lattice (he : P = J ++ I) (ha : A.Sublist J) (hact : ∀ p ∈ A, ¬p ∣ N) :
    -(reflectedSample c N P key C).E I A ≤ 1.005 * v (I ++ seven) := by
  have hf : P ++ seven = J ++ (I ++ seven) := by simp [he]
  have hd := h.nodup
  have hp := h.primes
  have hmin := h.min
  rw [hf] at hd hp hmin
  have hm : 3 ≤ log N * v (I ++ seven) :=
    hmin.trans (mul_le_mul_of_nonneg_left (v_mono fun p h => (hp p h).2)
      (log_natCast_nonneg _))
  have hu : (reflectedSample c N P key C).unitMass = 0.2814 := by
    simp [Sample.unitMass,reflectedSample,Sample.M]
  apply Sample.LatticeBounds.lattice (k:=9*log N)
  refine ⟨h.large,h.scale,by exact Nat.one_pos,fun p h' => h.late p
    (by simp [he,ha.subset h']),by linarith only [h.large],cap_small h.large hm,?_,?_,?_⟩
  · intro K hk
    rw [hu]
    have hs := (hk.trans ha).trans (List.sublist_append_left J (I ++ seven))
    exact reflection_mixed h.positive h.cutoff h.support h.height (hd.sublist hs)
      (fun p h => (hp p (hs.subset h)).1) (fun p h => hact p (hk.subset h))
      (fun p h => (hp p (hs.subset h)).2) I
  · intro K hk
    rw [hu]
    have h' := h.reference_bound (B:=1) zero_le_one he (hk.trans ha)
      (fun a _ _ => (prob_range (hd.sublist (List.sublist_append_right J (I ++ seven)))
        (fun p h => (hp p (by simp [h])).2)).2.1)
    rw [one_mul] at h'
    exact h'
  · rw [hu]
    exact h.reference_main he ha

end ReflectInput
end SpectralChen.Resolvent

end
end

/- SpectralChen.Transfer.GlobalResolventFiniteReflect -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell (prod)
open Real Finset

variable {c : Cell} {N : ℕ} {I J : List ℕ}
theorem residue_nonnegative (N u : ℕ) (I J : List ℕ) :
    0 ≤ joint N I J (residue N u) := by
  unfold joint
  refine mul_nonneg ?_ ?_
  · induction I with
    | nil => exact zero_le_one
    | cons p R ih =>
      rw [prefixMask,SignedStep.extend]
      apply mul_nonneg ih
      unfold hit residue
      split_ifs <;> norm_num
  · unfold bits
    apply List.prod_nonneg
    intro x hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    unfold hit residue
    split_ifs <;> norm_num

theorem reflection_mixed {M : ℝ} (hN : 0 < N) (hz : 2 ≤ c.z) (ha : c.Z ≤ c.Y-c.h)
    (hb : 0.20 ≤ M) (hd : J.Nodup)
    (hp : ∀ p ∈ J, Nat.Prime p) (hact : ∀ p ∈ J, ¬p ∣ N) (ho : ∀ p ∈ J, 3 ≤ p)
    (I : List ℕ) :
    0 ≤ reflection c N (joint N I J) ∧
    reflection c N (joint N I J) ≤ 12*c.b * M * (J.map g).prod := by
  rw [reflection_eq]
  constructor
  · exact div_nonneg (sum_nonneg (fun a _ => mul_nonneg (c.density_nonneg N a)
      (residue_nonnegative N (prod a) I J))) (by positivity)
  let F := fun u => joint N I J (residue N u)
  have hk := c.lattice_bound hN hz ha (c.fiber_six N) (F:=F)
    (fun u => residue_nonnegative N u I J)
  have hj := list_primes_pos hp
  have hw : Cell.latticeSum N c.z F ≤ (N:ℝ)/J.prod * (1/4) := by
    unfold Cell.latticeSum
    calc
      _ ≤ ∑ u ∈ Cell.lattice N c.z, if J.prod ∣ N-u then (1:ℝ)/4 else 0 := by
        apply sum_le_sum
        intro u hu
        have hn := mem_range.mp (mem_filter.mp hu).1
        have hb' : Cell.w ((u:ℝ)/N) ≤ 1/4 := by
          unfold Cell.w
          split <;> nlinarith [sq_nonneg ((u:ℝ)/N-1/2)]
        dsimp only [F,joint,bits]
        rw [hit_prod hn hd hp hact,mask_value _ hn]
        split_ifs <;> norm_num; exact hb'
      _ ≤ ∑ u ∈ range N, if J.prod ∣ N-u then (1:ℝ)/4 else 0 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by split <;> norm_num
      _ ≤ _ := by
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (lattice_count hj N) (by norm_num)
  have hd' := hk.trans (mul_le_mul_of_nonneg_left hw
    (by have := c.bpos; positivity))
  refine (div_le_div_of_nonneg_right hd' (by positivity : (0:ℝ) ≤ (N:ℝ)/6)).trans ?_
  have hG := prod_nat_g ho
  have hℓ := c.bpos
  norm_num only [Nat.cast_ofNat]
  field_simp
  linarith only [mul_le_mul hb hG (by norm_num) (by linarith)]

structure ReflectInput (c : Cell) (N : ℕ) (P : List ℕ) (C M : ℝ) : Prop where
  positive : 0 < N
  large : 1 ≤ log N
  height : c.b ≤ 1.05 * log N
  lower : 0.20 ≤ M
  cutoff : 2 ≤ c.z
  support : c.Z ≤ c.Y - c.h
  nodup : (P ++ seven).Nodup
  primes : ∀ p ∈ P ++ seven, Nat.Prime p ∧ 3 ≤ p
  min : 3.6 ≤ log N * v (P ++ seven)
  scale : 1 ≤ C
  mass : c.L N (fun _ => 1) ≤ M * ((N:ℝ)/6)
  survival : ∀ a ∈ c.sample N, prod a < N →
    prob (N * prod a) (P ++ seven) ≤ C * v (P ++ seven)

namespace ReflectInput
variable {c : Cell} {N : ℕ} {P I J A : List ℕ} {C M key : ℝ}
    (h : ReflectInput c N P C M)
include h

theorem reference_bound {B : ℝ} (hB : 0 ≤ B)
    (he : P ++ seven = J ++ I) (ha : A.Sublist J)
    (hu : ∀ a ∈ c.sample N, prod a < N → prob (N * prod a) I ≤ B) :
    0 ≤ reflectedRef c N P (joint N I A) ∧
    reflectedRef c N P (joint N I A) ≤ B * M * (A.map g).prod := by
  have hf := he
  have hd := h.nodup
  have hp := h.primes
  rw [hf] at hd hp
  have hg := g_product_pos (A:=A) fun p hm => (hp p (by simp [ha.subset hm])).2
  have hn := h.positive
  have hw (a : Cell.Triple) := div_nonneg (c.density_nonneg N a)
    (by positivity : (0:ℝ) ≤ (N:ℝ)/6)
  have hsum : ∑ a ∈ c.sample N, c.density N a / ((N:ℝ)/6) ≤ M := by
    rw [←sum_div,div_le_iff₀ (by positivity)]
    simpa [Cell.L] using h.mass
  simp only [reflectedRef,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,hf]
  constructor
  · apply sum_nonneg
    intro a _
    exact mul_nonneg (hw a) (conditional_bound hd hp ha).1
  calc
    _ ≤ ∑ a ∈ c.sample N, c.density N a / ((N:ℝ)/6) * (B*(A.map g).prod) := by
      apply sum_le_sum
      intro a hm
      by_cases hl : prod a < N
      · apply mul_le_mul_of_nonneg_left _ (hw a)
        exact (conditional_bound hd hp ha).2.trans (mul_le_mul_of_nonneg_right
          (hu a hm hl) hg.le)
      · rw [c.density_zero hn (not_lt.mp hl),zero_div,zero_mul,zero_mul]
    _ ≤ _ := by
      rw [←sum_mul]
      linarith only [mul_le_mul_of_nonneg_right hsum (mul_nonneg hB hg.le)]

theorem reference_main (he : P ++ seven = J ++ I) (ha : A.Sublist J) :
    reflectedRef c N P (joint N I A) ≤ C * v I * M * (A.map g).prod := by
  have hf := he
  have hd := h.nodup
  have hp := h.primes
  have hv : 0 < v (P ++ seven) := (prob_range (N:=N) hd (fun p hm => (hp p hm).2)).2.2
  rw [hf] at hd hp
  have ht : 0 < v I := (prob_range (N:=N) (hd.sublist (List.sublist_append_right _ _)) (fun p hm => (hp p (by simp [hm])).2)).2.2
  have hc := h.scale
  apply (h.reference_bound (B:=C * v I) (by
    exact mul_nonneg (zero_le_one.trans hc) ht.le) he ha ?_).2
  intro a hm hl
  have hu := prob_prefix (N:=N * prod a) hd (fun p h => (hp p h).2)
  rw [←hf] at hu
  apply le_of_mul_le_mul_right _ hv
  exact hu.trans ((mul_le_mul_of_nonneg_right (h.survival a hm hl) ht.le).trans_eq (by ring))

theorem finite_product_cap :
    Lattice (reflectedSample c N P key C) (M/0.2814) 1.007 (12*c.b) (P++seven) := by
  have hm := h.lower
  have hs : 0 < M / 0.2814 := div_pos (by linarith only [hm]) (by norm_num)
  have hu : unitPrice (reflectedSample c N P key C) (M/0.2814) = M := by
    simp [unitPrice,reflectedSample,Sample.M]
    <;> ring
  have hp := h.primes
  refine ⟨h.large,h.scale,hs,Nat.one_pos,fun p hm => (hp p hm).2,
    by linarith only [c.bmin],?_,?_,?_⟩
  · have hl := h.large
    have hl' : 0 < log N := by linarith
    simp only [Sample.lam,Sample.L,reflectedSample]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h.min hl'.le,h.height]
  · intro J I A he ha hact
    rw [hu]
    have hs' := ha.trans (show J.Sublist (P ++ seven) by rw [he]; exact List.sublist_append_left _ _)
    exact reflection_mixed h.positive h.cutoff h.support h.lower (h.nodup.sublist hs')
      (fun p hm => (hp p (hs'.subset hm)).1) hact (fun p hm => (hp p (hs'.subset hm)).2) I
  · intro J I A he ha _
    rw [hu]
    have hi : I.Sublist (P ++ seven) := by rw [he]; exact List.sublist_append_right _ _
    have hr := h.reference_bound zero_le_one he ha
      (fun _ _ _ => (prob_range (h.nodup.sublist hi)
        (fun p hm => (hp p (hi.subset hm)).2)).2.1)
    rw [one_mul] at hr
    exact ⟨hr.1,hr.2,h.reference_main he ha⟩

theorem product_seed {r t h' : ℝ} (hr : c.b ≤ r) :
    Covers (reflectedSample c N P key C) (M/0.2814) t h' (P++seven) []
      (fun _ => (13*r,1.007)) := by
  have hc := h.finite_product_cap (key:=key)
  apply hc.seed
  have hu := (lam_small hc.large 1).2.1
  linarith only [hr,c.bpos,mul_le_mul_of_nonneg_right hu c.bpos.le]

end ReflectInput
end SpectralChen.Resolvent.Finite

end
end

/- SpectralChen.Transfer.GlobalResolventTrace -/
section
noncomputable section
namespace SpectralChen.Resolvent
open SpectralChen.Intervals.Rows.Ordered
open Finset

variable {N u : ℕ} {P J : List ℕ}

theorem trace_residue (hnd : J.Nodup) (hp : ∀ p ∈ J, Nat.Prime p)
    (ha : ∀ p ∈ J, ¬p ∣ N) :
    bits N J (residue N u) = Cell.residue N J.prod u := by
  induction J with
  | nil =>
    rw [Cell.residue,List.prod_nil,ite_eq_left (Subsingleton.elim _ _)]
    rfl
  | cons p J ih =>
    obtain ⟨hn,hJ⟩ := List.nodup_cons.mp hnd
    have hp' : ∀ r ∈ J, Nat.Prime r := fun r h => hp r (List.mem_cons_of_mem p h)
    have ha' : ∀ r ∈ J, ¬r ∣ N := fun r h => ha r (List.mem_cons_of_mem p h)
    have hc := head_coprime (hp p List.mem_cons_self) hn hp'
    change hit N p (residue N u) * bits N J (residue N u) = _
    rw [ih hJ hp' ha', List.prod_cons]
    have hh : u  %  p = N  %  p ↔ N ≡ u [MOD p] := eq_comm
    simp only [Cell.residue,hit,residue,ite_eq_right (ha p List.mem_cons_self),
      ZMod.natCast_eq_natCast_iff,← Nat.modEq_and_modEq_iff_modEq_mul hc,hh]
    by_cases h : N ≡ u [MOD p] <;> by_cases h' : N ≡ u [MOD J.prod] <;> simp [h,h']

theorem g_totient (hnd : J.Nodup) (hp : ∀ p ∈ J, Nat.Prime p) :
    (J.map g).prod = 1/(J.prod.totient:ℝ) := by
  induction J with
  | nil => simp
  | cons p J ih =>
    obtain ⟨hn,hJ⟩ := List.nodup_cons.mp hnd
    have hp' : ∀ r ∈ J, Nat.Prime r := fun r h => hp r (List.mem_cons_of_mem p h)
    have hp₀ := hp p List.mem_cons_self
    have hc := head_coprime hp₀ hn hp'
    rw [List.map_cons,List.prod_cons,List.prod_cons,Nat.totient_mul hc,
      Nat.totient_prime hp₀,Nat.cast_mul,Nat.cast_sub hp₀.one_lt.le,Nat.cast_one,ih hJ hp']
    simp [g,mul_comm]

theorem conditional_hits (hP : P.Nodup) (hnd : J.Nodup) (hJ : J ⊆ P)
    (hp : ∀ p ∈ J, Nat.Prime p) (ha : ∀ p ∈ J, ¬p ∣ N) :
    conditional P u (bits N J) = Cell.reference J.prod u := by
  have he : conditional P u (bits N J) = independent P (bits (N*u) J) := by
    change independent P (fun ω => bits N J (killed u ω)) = _
    apply congrArg (independent P)
    funext ω
    unfold bits
    congr 1
    exact List.map_congr_left fun p h => killed_hit (hp p h) N u ω
  rw [he,Cell.reference]
  by_cases h : ∀ p ∈ J, ¬p ∣ u
  · have hnu : ∀ p ∈ J, ¬p ∣ N*u := fun p h' hd =>
      h p h' (((hp p h').dvd_mul.mp hd).resolve_left (ha p h'))
    have hc : u.Coprime J.prod :=
      list_coprime fun p h' => ((hp p h').coprime_iff_not_dvd.mpr (h p h')).symm
    rw [ite_eq_left hc,independent_hits hP hnd hJ hnu,g_totient hnd hp]
  push Not at h
  obtain ⟨p,hp',hd⟩ := h
  have hpd : p ∣ J.prod := List.dvd_prod hp'
  have hnc : ¬ u.Coprime J.prod := fun hc =>
    (hp p hp').ne_one ((hc.of_dvd_left hd).eq_one_of_dvd hpd)
  have hz : bits (N*u) J = 0 := by
    funext ω
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨p,hp',ite_eq_left (dvd_mul_of_dvd_right hd N)⟩
  rw [hz,map_zero,ite_eq_right hnc]

theorem reflected_trace {c : Cell} {N : ℕ} {P J : List ℕ}
    (hP : (P ++ seven).Nodup) (hnd : J.Nodup) (hJ : J ⊆ P ++ seven)
    (hp : ∀ p ∈ J, Nat.Prime p) (ha : ∀ p ∈ J, ¬p ∣ N) :
    (reflection c N - reflectedRef c N P) (bits N J) =
      (c.L N (Cell.residue N J.prod) - c.L N (Cell.reference J.prod)) / ((N:ℝ)/6) := by
  rw [LinearMap.sub_apply,reflection_eq,sub_div]
  simp only [reflectedRef,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Cell.L,trace_residue hnd hp ha,conditional_hits hP hnd hJ hp ha,
    div_mul_eq_mul_div,Finset.sum_div]

end SpectralChen.Resolvent

end
end
