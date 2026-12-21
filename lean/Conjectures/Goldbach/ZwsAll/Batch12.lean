import Conjectures.Goldbach.ZwsAll.Batch08
import Mathlib.Data.List.Perm.Subperm
import Conjectures.Goldbach.ZwsAll.Batch10
import Conjectures.Goldbach.ZwsAll.Batch04
import Conjectures.Goldbach.ZwsAll.Batch09
import Conjectures.Goldbach.ZwsAll.Batch11

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Transfer.GlobalResolventFinitePrime -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Quadratic (star_nonneg starPrimes starWeight)
open SpectralChen.Intervals.Rows (V)
open Finset Real

variable {N q : ℕ} {z key : ℝ} {P I J A : List ℕ}

theorem prime_mask {N q : ℕ} {z : ℝ} {J : List ℕ} (I : List ℕ) (hN : 0 < N) (hq : 0 < q)
    (hc : q.Coprime J.prod) (hJ : J.Nodup) (hp : ∀ p ∈ J, Nat.Prime p)
    (ha : ∀ p ∈ J, ¬p ∣ N) (ho : ∀ p ∈ J, 3 ≤ p) :
    0 ≤ primeRows N z q (joint N I J) ∧
    primeRows N z q (joint N I J) ≤ 1.5*log N * (1 / q.totient) * (J.map g).prod := by
  have ht : 0 ≤ primeRows N z q (joint N I J) ∧
      primeRows N z q (joint N I J) ≤ primeRows N z q (bits N J) := by
    have hu : ∀ n ∈ range N,
        let a := if q ∣ N-n then starWeight N (starPrimes N z q) n / ((N:ℝ)/6) else 0
        0 ≤ a * joint N I J (residue N n) ∧ a * joint N I J (residue N n) ≤
          a * bits N J (residue N n) := by
      intro n hn
      have hn' := mem_range.mp hn
      have hw := div_nonneg (star_nonneg (starPrimes N z q) hn')
        (by positivity : (0:ℝ) ≤ (N:ℝ)/6)
      simp only [joint,mask_value _ hn',bits,hit_prod hn' hJ hp ha]
      split_ifs <;> simp [hw]
    exact ⟨sum_nonneg (fun n hn => (hu n hn).1),sum_le_sum (fun n hn => (hu n hn).2)⟩
  refine ⟨ht.1,ht.2.trans ((primeRows_hits_cap hN hq hc hJ hp ha).trans ?_)⟩
  have hj := list_primes_pos hp
  have hq' := Nat.totient_pos.mpr hq
  have hφ : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hg := prod_nat_g ho
  have hℓ := log_natCast_nonneg N
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hφ hℓ,
    mul_le_mul_of_nonneg_left hg (mul_nonneg (Nat.cast_nonneg q) hℓ)]

theorem finite_prime_cap
    (hN : 0 < N) (hq : 0 < q) (hL : 1 ≤ log N)
    (hP : (P ++ seven).Nodup)
    (hcover : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hpr : ∀ p ∈ P ++ seven, q.Coprime p)
    (hmin : 6 ≤ log N * v (P ++ seven)) :
    Lattice (primeSample N z q P key (primeReference P q)) 1
      1.0005 (1.5 * log N) (P ++ seven) := by
  have hv : prob N (P ++ seven) = V N z := by
    have h := reference_value (N:=N) (q:=1) hP hcover
    simpa [primeReference,prob] using h
  have ho : ∀ p ∈ P ++ seven, 3 ≤ p := fun p hp => ((hcover p).mp hp).2.1
  have hu := prob_range (N:=N) hP ho
  rw [hv] at hu
  have hpv := hu.2.2
  have hp : ∀ p ∈ P ++ seven, Nat.Prime p := fun p hm => ((hcover p).mp hm).1
  have hu' : unitPrice (primeSample N z q P key (primeReference P q)) 1 =
      1/(q.totient:ℝ) := by simp [unitPrice,primeSample,Sample.M]
  refine ⟨hL,(one_le_div hpv).mpr hu.1,by norm_num,hq,ho,
    by linarith only [hL],?_,?_,?_⟩
  · simp only [Sample.lam,Sample.L,primeSample]
    have h : 0 < log N := by linarith
    field_simp
    linarith only [hmin]
  · intro J I A he ha hact
    rw [hu']
    have hs := ha.trans (show J.Sublist (P ++ seven) by rw [he]; exact List.sublist_append_left _ _)
    exact prime_mask I hN hq (list_coprime fun p hm => hpr p (hs.subset hm))
      (hP.sublist hs) (fun p hm => hp p (hs.subset hm)) hact (fun p hm => ho p (hs.subset hm))
  · intro J I A he ha hact
    rw [hu']
    have hd : (J ++ I).Nodup := he ▸ hP
    have hodd : ∀ p ∈ J ++ I, 3 ≤ p := by rw [← he]; exact ho
    have hmass := prob_prefix (N:=N) hd hodd
    rw [←he,hv] at hmass
    have hhalf := prob_range (N:=N) (hd.sublist (List.sublist_append_right J I))
      (fun p hm => hodd p (by simp [hm]))
    have href : primeReference P q (joint N I A) =
        (1/(q.totient:ℝ)) * (prob N I * (A.map g).prod) := by
      rw [primeReference,LinearMap.smul_apply,smul_eq_mul,he]
      exact congrArg (fun x : ℝ => 1/(q.totient:ℝ)*x) (mixed_hits hd ha hact)
    have hg := g_product_pos (A:=A) (fun p hm => hodd p (by simp [ha.subset hm]))
    have hpos := hhalf.2.2.trans_le hhalf.1
    change 0 ≤ primeReference P q (joint N I A) ∧
      primeReference P q (joint N I A) ≤ _ ∧ primeReference P q (joint N I A) ≤ _
    rw [href]
    refine ⟨by positivity,mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hg.le hhalf.2.1) (by positivity),?_⟩
    rw [←mul_assoc,mul_comm (1/(q.totient:ℝ))]
    apply mul_le_mul_of_nonneg_right _ hg.le
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    change prob N I ≤ V N z / v (P ++ seven) * v I
    rw [div_mul_eq_mul_div,le_div_iff₀ hpv]
    exact hmass

theorem prime_seed {r t h : ℝ}
    (hc : Lattice (primeSample N z q P key (primeReference P q)) 1
      1.0005 (1.5 * log N) (P ++ seven)) (hr : log N ≤ r) :
    Covers (primeSample N z q P key (primeReference P q)) 1 t h (P ++ seven) []
      (fun _ => (2*r,1.0005)) := by
  apply hc.seed
  have hL : 1 ≤ log N := hc.large
  have hu := (lam_small hc.large 1).2.1
  linarith only [hr,hL,mul_le_mul_of_nonneg_right hu (log_natCast_nonneg N)]

end SpectralChen.Resolvent.Finite

end
end

/- SpectralChen.Transfer.GlobalResolventFiniteRoot -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (B B_pos V V_pos tripleWeight)
open SpectralChen.Intervals.Rows.Quadratic (starred)
open Real SignedStep

variable {N q k : ℕ} {P : List ℕ} {z key t w : ℝ} {U : Bounds}

theorem prime_identity (hn : 4 ≤ N) (he : Even N) (hq : 0 < q)
    (hP : (P++seven).Nodup)
    (hcover : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z) :
    starred N z q * (q.totient : ℝ) = B .first N z *
      (1 + value (primeSample N z q P key (primeReference P q)) 1 (P++seven) []) := by
  have hv := v_pos (I:=P) fun p hp => ((hcover p).mp (by simp [hp])).2.1
  have hV := V_pos N z
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hfac : (primeSample N z q P key (primeReference P q)).factor [] =
      q.totient / ((V N z / v (P ++ seven)) * (1:ℝ)) * 1 := rfl
  simp only [value,E,SignedStep.measure,hfac]
  simp only [primeSample,mul_one,LinearMap.sub_apply,packet,B]
  rw [primeRows_root he hcover,reference_value hP hcover]
  field_simp
  ring

theorem prime_reading (hn : 4 ≤ N) (he : Even N) (hq : 0 < q)
    (hP : (P++seven).Nodup)
    (hcover : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hc : Covers (primeSample N z q P key (primeReference P q)) 1 t w [] (P++seven) U)
    (hk : k*w ≤ t - log q) :
    B .first N z * (1 - (U k).2) / q.totient ≤ starred N z q ∧
    starred N z q ≤ B .first N z * (1 + (U k).1) / q.totient := by
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [div_le_iff₀ hφ,le_div_iff₀ hφ,prime_identity (key:=key) hn he hq hP hcover]
  obtain ⟨hu,hd⟩ := hc [] (by simp) (by simp) k (by
    simpa [Fits,Sample.logProduct,primeSample] using hk)
  have h := (B_pos hn .first z).le
  exact ⟨mul_le_mul_of_nonneg_left (by linarith only [hd]) h,
    mul_le_mul_of_nonneg_left (by linarith only [hu]) h⟩

namespace ReflectInput
variable {c : Cell} {C M a ξ : ℝ} (h : ReflectInput c N P C M)
include h

theorem reflected_reading
    (hc : Covers (reflectedSample c N P key C) (M/0.2814) t w [] (P++seven) U)
    (hk : k*w ≤ t) :
    reflection c N (prefixMask N (P ++ seven)) ≤ C*v (P ++ seven)*M*(1+(U k).1) := by
  have hv : 0 < v (P ++ seven) := (prob_range (N:=N) h.nodup
    (fun p hm => (h.primes p hm).2)).2.2
  have hm : 0 < M := by linarith only [h.lower]
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one h.scale
  have hp := (hc [] (by simp) (by simp) k (by
    simpa [Fits,Sample.logProduct,reflectedSample] using hk)).1
  have ha := h.reference_main (I:=P++seven) (J:=[]) (A:=[]) (by simp) (by simp)
  have he : joint N (P++seven) [] = prefixMask N (P++seven) := by
    funext ω; simp [joint,bits]
  rw [he,List.map_nil,List.prod_nil,mul_one] at ha
  have hf : (reflectedSample c N P key C).factor [] = 1 / (C * 0.2814) := by
    change (↑(Nat.totient 1):ℝ) / (C * 0.2814) * 1 = _
    simp
  simp only [value,E,SignedStep.measure,hf,packet,mul_one,LinearMap.sub_apply] at hp
  change 1 / (C*0.2814) * (reflection c N (prefixMask N (P ++ seven)) -
    reflectedRef c N P (prefixMask N (P ++ seven))) / (v (P++seven)*(M/0.2814)) ≤ _ at hp
  field_simp at hp
  linarith only [ha,hp]

theorem triple_bound (hn : 4 ≤ N) (ha : 106 ≤ a) (ha' : a ≤ log N)
    (hl : log N ≤ c.b) (hb : c.b ≤ 4600) (hZ : c.Z ≤ a/10) (hx : ξ ≤ a/5)
    (hcover : ∀ p ∈ P ++ seven, (p:ℝ) ≤ exp ξ)
    (hc : Covers (reflectedSample c N P key C) (M/0.2814) t w [] (P++seven) U)
    (hk : k*w ≤ t) :
    tripleWeight .first N c.z c.y / B .first N c.z ≤
      1/10^9 + C*v (P ++ seven)*M*(1+(U k).1)/V N c.z := by
  let F := fun u => prefixMask N (P ++ seven) (residue N u)
  have hpos : ∀ u, 0 ≤ F u := by
    intro u
    simpa only [joint,bits,List.map_nil,List.prod_nil,mul_one,F]
      using residue_nonnegative N u (P++seven) []
  have ht : c.Target N (exp ξ) F := by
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
  have hN : 0 < (N:ℝ) := by exact_mod_cast h.positive
  have hv := V_pos N c.z
  have hmain := h.reflected_reading hc hk
  rw [reflection_eq] at hmain
  have hh := c.nonnegative_test hl (exp_pos ξ).le hpos ht
  apply (div_le_div_of_nonneg_right hh (B_pos hn _ _).le).trans
  rw [add_div]
  apply add_le_add
  · apply le_trans _ (c.discarded ha hb h.cutoff hZ hx N)
    have he : exp a ≤ N := (le_log_iff_exp_le hN).mp ha'
    rw [B,exp_sub]
    have := c.bpos
    field_simp
    exact he
  · apply le_trans _ (div_le_div_of_nonneg_right hmain hv.le)
    change c.L N F / B .first N c.z ≤ c.L N F / ((N:ℝ)/6) / V N c.z
    rw [B]
    exact le_of_eq (by ring)
end ReflectInput
end SpectralChen.Resolvent.Finite

end
end

/- SpectralChen.Samples.GlobalLocalSample -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Local
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open Finset Real
open scoped Classical

variable {N p q d n : ℕ} {z : ℝ} {I J K A : List ℕ}

theorem star_support {E : Finset ℕ} (he : ∀ p, Nat.Prime p → p ∣ d → p ∈ E) :
    Support N d (starWeight N E) := by
  intro n _ hw
  have hp : IsPrimePow n := by
    by_contra h
    simp [starWeight,vonWeight,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h] at hw
  obtain ⟨p,k,hpr,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hp
  by_contra h
  have hd : p ∣ d := by
    by_contra hq
    exact h ((hpr.coprime_iff_not_dvd.mpr hq).pow_left k)
  rw [starWeight_pow N E hpr hk.ne',ite_eq_left (he p hpr hd)] at hw
  exact hw rfl

theorem star_delete {b : ℕ} (ht : n < N) (hc : N.Coprime q)
    (hb : b ∣ q) (hd : q ∣ N-n) :
    starWeight N (starPrimes N z q) n = starWeight N (starPrimes N z b) n := by
  have hq : n.minFac ∣ q → ¬n.minFac.Prime := by
    intro hh hp
    have hm := Nat.minFac_dvd n
    have hdn := (Nat.dvd_sub_iff_left ht.le hm).mp (hh.trans hd)
    exact hp.not_dvd_one (by rw [← hc.gcd_eq_one]; exact Nat.dvd_gcd hdn hh)
  have h₁ : n.minFac ∉ ({q}:Finset ℕ).filter Nat.Prime := by
    intro h
    exact hq (dvd_of_eq (mem_singleton.mp (mem_filter.mp h).1)) (mem_filter.mp h).2
  have h₂ : n.minFac ∉ ({b}:Finset ℕ).filter Nat.Prime := by
    intro h
    have e : n.minFac = b := mem_singleton.mp (mem_filter.mp h).1
    exact hq (e.symm ▸ hb) (mem_filter.mp h).2
  simp only [starWeight,starPrimes,mem_union,h₁,h₂,or_false]

theorem joint_observation {b : ℕ} (hN : N.Coprime q) (hb : b ∣ q)
    (hc : q.Coprime J.prod) (hJ : J.Nodup)
    (hp : ∀ p ∈ J, Nat.Prime p) (ha : ∀ p ∈ J, ¬p ∣ N) :
    SpectralChen.Resolvent.primeRows N z q (joint N I J) =
      ap N (q*J.prod) (masked N I (starWeight N (starPrimes N z b))) / ((N:ℝ)/6) := by
  unfold SpectralChen.Resolvent.primeRows ap
  rw [sum_div]
  change (∑ n ∈ range N, (if q ∣ N-n then starWeight N (starPrimes N z q) n /
    ((N:ℝ)/6) else 0) * joint N I J (SpectralChen.Resolvent.residue N n)) = _
  refine sum_congr rfl fun n hn => ?_
  rw [joint,bits,hit_prod (mem_range.mp hn) hJ hp ha]
  have hm : q * J.prod ∣ N-n ↔ q ∣ N-n ∧ J.prod ∣ N-n :=
    ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases hq : q ∣ N-n
  · rw [star_delete (b:=b) (mem_range.mp hn) hN hb hq]
    by_cases hj : J.prod ∣ N-n <;> simp [hm,hq,hj,masked,div_mul_eq_mul_div]
  · simp [hm,hq]

theorem joint_reference {P : List ℕ} (hR : P ++ seven = K ++ I)
    (hd : (P ++ seven).Nodup) (hJ : J.Nodup) (hs : J ⊆ K)
    (ha : ∀ p ∈ J, ¬p ∣ N) (q : ℕ) :
    primeReference P q (joint N I J) =
      1/(q.totient:ℝ) * (prob N I * (J.map g).prod) := by
  obtain ⟨J',hj,hk⟩ := List.subperm_of_subset hJ hs
  have hact : ∀ p ∈ J', ¬p ∣ N := fun p hp => ha p (hj.mem_iff.mp hp)
  have hh : joint N I J = joint N I J' := by
    funext ω
    unfold joint bits
    rw [(hj.map (fun p => hit N p ω)).prod_eq]
  rw [hh,primeReference,LinearMap.smul_apply,smul_eq_mul,hR]
  unfold joint
  rw [hR] at hd
  rw [mixed_hits hd hk hact,(hj.map g).prod_eq]

end SpectralChen.Intervals.Rows.Quadratic.Local
end
end

/- SpectralChen.Samples.GlobalLocalPrice -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite
open SpectralChen.SignedStep Real
variable {N q : ℕ} {D : Sample} {A I : List ℕ} {ε : ℝ}

theorem packet_price (hL : 42 ≤ D.L) (hd : A.Nodup) (ho : ∀ p ∈ A, 3 ≤ p)
    (hp : ∀ J, J.Nodup → J ⊆ A → (∀ p ∈ J, ¬p ∣ D.N) →
        |(D.μ - D.μ₀) (joint D.N I J)| ≤ ε) (he : 0 ≤ ε) :
    |(D.μ-D.μ₀) (fun ω => prefixMask D.N I ω * packet (hit D.N) g D.lam 1 A ω)| ≤
      1.00001 * ε := by
  have hf : ModulusCost (fun _ => ε) :=
    ⟨fun _ => he,fun _ _ _ => le_rfl,fun _ _ h =>
      mul_le_of_le_one_left he (g_pos h).2.le⟩
  have h : ProductBound D.N (restrictBy (D.μ-D.μ₀) (prefixMask D.N I)) A
      (fun _ => ε) := hp
  have h' := h.packet_bound (I:=[]) (J:=[]) hf D (by linarith) (by simp) ho
    (by simpa using hd) (by simp) 1
  simp only [prefixMask,bits,List.map_nil,List.prod_nil,mul_one,List.length_nil,
    pow_zero,one_mul,restrictBy_apply] at h'
  have hlam : D.lam 1 ≤ 0.0000025 := by
    have h1 : 0 < D.L := by linarith only [hL]
    unfold Sample.lam
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hL]
  exact h'.trans (mul_le_mul_of_nonneg_right (by linarith only [hlam]) he)

theorem shift_scale {t x : ℝ} {m : ℕ} (hn : 0 < N) (hm : 0 < m)
    (ht : t ≤ log N / 2) (hs : x ≤ t - log m) :
    (m:ℝ) / √N ≤ exp (-x) := by
  have h : 0 < (N:ℝ) := by exact_mod_cast hn
  have hh : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp,
    log_div hh.ne' (by positivity),log_sqrt h.le]
  linarith only [hs,ht]

theorem lift_price {x B : ℝ} (hN : 0 < D.N) (hC : 1 ≤ D.C * D.M)
    (hp : ∀ p ∈ A, Nat.Prime p) (hv : 0 < v I)
    (hs : ((D.Q*A.prod:ℕ):ℝ) / √D.N ≤ exp (-x)) (hb : 0 ≤ B)
    (h : |(D.μ-D.μ₀) (fun ω => prefixMask D.N I ω * packet (hit D.N) g D.lam 1 A ω)| ≤
      1.00001 * (2^I.length * v I * (6/√D.N * B))) :
    |value D 1 I A| ≤ 6 * 1.00001 * 2^I.length * B * exp (-x) := by
  obtain ⟨hfn,hfc⟩ := factor_le D (by linarith only [hC]) hp
  have hf : D.factor A ≤ ((D.Q*A.prod:ℕ):ℝ) :=
    hfc.trans (div_le_self (by positivity) hC)
  rw [value,mul_one,abs_div,abs_of_pos hv,E,SignedStep.measure,abs_mul,abs_of_nonneg hfn]
  apply (div_le_div_of_nonneg_right (mul_le_mul hf h (abs_nonneg _) (by positivity)) hv.le).trans
  rw [show ((D.Q*A.prod:ℕ):ℝ) * (1.00001 * (2^I.length * v I * (6/√D.N * B))) / v I =
      6 * 1.00001 * 2^I.length * B * (((D.Q*A.prod:ℕ):ℝ) / √D.N) by
        have ht : 0 < √D.N := by positivity
        field_simp]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

end SpectralChen.Resolvent.Finite
end
end

/- Chen.Estimates.Common.FinitePrimeSlice -/
section
noncomputable section
namespace SignedReflection.Packets.FinitePrime
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SignedReflection.Targets
open Finset Real
open scoped Classical

variable {N q b d : ℕ} {z : ℝ} {P J I K : List ℕ}

theorem band (G : GRH) [NeZero d]
    (hL : 42 ≤ log N) (hz : z ≤ exp (log N/10)) (h : (d:ℝ) ≤ √N)
    (he : ∀ p, Nat.Prime p → p ∣ d → p ∈ starPrimes N z b) :
    Band N d (starWeight N (starPrimes N z b)) ((N:ℝ)/6)
      (√N * (eta * log d + 0.601)) := by
  intro χ
  have hc := Nat.le_of_dvd (NeZero.pos d) χ.conductor_dvd_level
  have hf := (Nat.cast_le.mpr hc).trans h
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hlog := log_le_log (Nat.cast_pos.mpr (NeZero.pos χ.conductor) :
    (0:ℝ) < χ.conductor) (Nat.cast_le.mpr hc)
  rw [induced_star he]
  have hstar := G.quadratic_star hL hz b hf χ.primitiveCharacter_isPrimitive
  have hstar' : ‖starQ N (starPrimes N z b) χ.primitiveCharacter -
      centerTerm N χ.conductor‖ ≤ √N * (eta * log d + 0.601) := by
    apply hstar.trans
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    unfold C eta delta
    split <;> linarith only [hlog]
  by_cases hh : χ = 1 <;>
    simpa [hh, centerTerm,delta,← DirichletCharacter.eq_one_iff_conductor_eq_one] using hstar'

structure Base (N q b : ℕ) (z : ℝ) (P : List ℕ) : Prop where
  hn : 0 < N
  low : 42 ≤ log N
  top : z ≤ exp (log N/10)
  nodup : (P ++ seven).Nodup
  cover : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z
  positive : 0 < q
  unit : N.Coprime q
  rad : b ∣ q
  single : ∀ p, p.Prime → p ∣ q → p = b
  clear : ∀ p ∈ P ++ seven, q.Coprime p

theorem Base.arith (B : Base N q b z P) (hj : J ⊆ P ++ seven) :
    (∀ p ∈ J, Nat.Prime p) ∧ q.Coprime J.prod ∧
    (∀ p, Nat.Prime p → p ∣ J.prod → p ∈ starPrimes N z b) := by
  have hh : ∀ p ∈ J, Nat.Prime p := fun p h => ((B.cover p).mp (hj h)).1
  refine ⟨hh,list_coprime (fun p h => B.clear p (hj h)),?_⟩
  intro p hp hd
  have hv := ((B.cover p).mp (hj (prime_of_list_dvd hp hh hd))).2.2
  exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hv)),hp⟩))

theorem Base.slice (B : Base N q b z P) (G : GRH)
    (hR : P ++ seven = K ++ I) (hJ : J.Nodup) (hs : J ⊆ K) (ha : ∀ p ∈ J, ¬ p ∣ N)
    (h : ((I.prod*(q*J.prod):ℕ):ℝ) ≤ √N) :
    |(SpectralChen.Resolvent.primeRows N z q - primeReference P q) (joint N I J)| ≤
       2^I.length * v I * (6/√N * (eta * log ((I.prod*(q*J.prod):ℕ):ℝ) + 0.601)) := by
  have hk : J ⊆ P ++ seven := by rw [hR]; exact List.Subset.trans hs (List.subset_append_left _ _)
  have hi : I ⊆ P ++ seven := by rw [hR]; exact List.subset_append_right _ _
  obtain ⟨hj,hqj,hej⟩ := B.arith hk
  obtain ⟨hip,hqi,hei⟩ := B.arith hi
  have hd := B.nodup
  rw [hR] at hd
  obtain ⟨_,hid,hdis⟩ := List.nodup_append.mp hd
  have hh : ∀ p ∈ I, Nat.Prime p ∧ 3 ≤ p ∧ p.Coprime (q * J.prod) := by
    intro p hp
    refine ⟨hip p hp,((B.cover p).mp (hi hp)).2.1, Nat.coprime_mul_iff_right.mpr
        ⟨(B.clear p (hi hp)).symm,head_coprime (hip p hp) ?_ hj⟩⟩
    exact fun h' => hdis p (hs h') p hp rfl
  have hne := Nat.mul_pos B.positive (list_primes_pos hj)
  have hne' := Nat.mul_pos (list_primes_pos hip) hne
  have : NeZero (q * J.prod) := ⟨hne.ne'⟩
  have : NeZero (I.prod*(q*J.prod)) := ⟨hne'.ne'⟩
  have he : ∀ p, Nat.Prime p → p ∣ I.prod*(q*J.prod) → p ∈ starPrimes N z b := by
    intro p hp hv
    rcases hp.dvd_mul.mp hv with hd | hd
    · exact hei p hp hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_singleton.mpr (B.single p hp hd),hp⟩)
    · exact hej p hp hd
  have hc := Nat.coprime_mul_iff_right.mpr ⟨B.unit,list_coprime (J:=J)
    (fun p hv => ((hj p hv).coprime_iff_not_dvd.mpr (ha p hv)).symm)⟩
  have het : 0 ≤ eta := by unfold eta; norm_num
  have hll := log_natCast_nonneg (I.prod*(q*J.prod))
  have hw := (band G B.low B.top h he).masked_ap hid hh (by positivity)
    (star_support he) hc
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr B.hn
  have hφ : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr B.positive)
  have hφ' : 0 < (J.prod.totient:ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (list_primes_pos hj))
  have heq : 1/(q.totient:ℝ) * (prob N I * (J.map g).prod) =
      (prob N I * ((N:ℝ)/6) / (q*J.prod).totient) / ((N:ℝ)/6) := by
    rw [Nat.totient_mul hqj,Nat.cast_mul,← totient_list hJ hj]
    field_simp
  rw [LinearMap.sub_apply,joint_observation B.unit B.rad hqj hJ hj ha,
    joint_reference hR B.nodup hJ hs ha,heq,← sub_div,abs_div,
    abs_of_pos (by positivity : 0 < (N:ℝ)/6)]
  apply (div_le_div_of_nonneg_right hw (by positivity : 0 ≤ (N:ℝ)/6)).trans
  have hsqrt : 0 < √N := by positivity
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt hn.le]

end SignedReflection.Packets.FinitePrime
end
end

/- Chen.Estimates.Common.FinitePrimeCover -/
section
noncomputable section
namespace SignedReflection.Packets.FinitePrime
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite SpectralChen.SignedStep
open SignedReflection.Targets
open Real

variable {N q b k : ℕ} {z key t h l r : ℝ} {P J I K A : List ℕ}

abbrev data (N q : ℕ) (z key : ℝ) (P : List ℕ) :=
  primeSample N z q P key (primeReference P q)

theorem Base.density (B : Base N q b z P) : 1 ≤ (data N q z key P).C * (data N q z key P).M := by
  have hv : prob N (P ++ seven) = V N z := by
    have h := reference_value (N:=N) (q:=1) B.nodup B.cover
    simpa [primeReference,prob] using h
  have hu := prob_range (N:=N) B.nodup (fun p hp => ((B.cover p).mp hp).2.1)
  rw [hv] at hu
  change 1 ≤ V N z / v (P ++ seven) * 1
  rw [mul_one]
  exact (one_le_div hu.2.2).mpr hu.1

theorem cutoff {m : ℕ} (hn : 0 < N) (hm : 0 < m) (hi : 0 < I.prod)
    (ht : t ≤ log N / 2) (hf : log m ≤ t-k*h)
    (hl : log I.prod ≤ l) (hk : l ≤ k*h) :
    ((I.prod*m:ℕ):ℝ) ≤ √N ∧ log ((I.prod*m:ℕ):ℝ) ≤ t - k*h + l := by
  have hh : log ((I.prod*m:ℕ):ℝ) ≤ t - k*h + l := by
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    linarith only [hf,hl]
  refine ⟨?_,hh⟩
  rw [← log_le_log_iff (by positivity) (by positivity),log_sqrt (by positivity)]
  linarith only [hh,hk,ht]

def raw (j : ℕ) (r l x : ℝ) :=
  6 * 1.00001 * 2^j * (eta * (r/2 - x + l) + 0.601) * exp (-x)

theorem Base.price (B : Base N q b z P) (G : GRH)
    (hR : P ++ seven = K ++ I) (ha : A.Sublist K)
    (ht : t ≤ log N / 2) (hr : log N ≤ r) (hl : log I.prod ≤ l) (hk : l ≤ k*h)
    (hfit : Fits (data N q z key P) t h A k) :
    |value (data N q z key P) 1 I A| ≤ raw I.length r l (k*h) := by
  let D := data N q z key P
  have hsub : A ⊆ P ++ seven := by
    rw [hR]; exact List.Subset.trans ha.subset (List.subset_append_left _ _)
  have hsi : I ⊆ P ++ seven := by rw [hR]; exact List.subset_append_right _ _
  have hpa := (B.arith hsub).1
  have hpi := (B.arith hsi).1
  have hamp := list_primes_pos hpa
  have hi := list_primes_pos hpi
  have hm := Nat.mul_pos B.positive hamp
  have hd := B.nodup
  rw [hR] at hd
  have hv := (prob_range (N:=N) (List.nodup_append.mp hd).2.1
    (fun p h' => ((B.cover p).mp (hsi h')).2.1)).2.2
  have hf : (k:ℝ)*h ≤ t - log ((q*A.prod:ℕ):ℝ) := by
    change k*h ≤ t - D.logProduct A at hfit
    rw [logProduct_eq D B.positive hpa] at hfit
    exact hfit
  have hfe : log ((q*A.prod:ℕ):ℝ) ≤ t-k*h := by linarith only [hf]
  have hshift := shift_scale B.hn hm ht hf
  have het : 0 ≤ eta := by unfold eta; norm_num
  have hlr : 0 ≤ r/2-k*h+l := by
    linarith only [log_natCast_nonneg (q*A.prod),hfe,ht,hr,hl,log_natCast_nonneg I.prod]
  have hb : 0 ≤ eta * (r/2-k*h+l) + 0.601 := by positivity
  apply lift_price (D:=D) B.hn B.density hpa hv hshift hb
  have had := (List.nodup_append.mp hd).1.sublist ha
  have hL : 42 ≤ D.L := B.low
  apply packet_price hL had (fun p h' => ((B.cover p).mp (hsub h')).2.1) _ (by positivity)
  intro J hJ hs hact
  have hjs : J ⊆ K := List.Subset.trans hs ha.subset
  have hjp := (B.arith (List.Subset.trans hs hsub)).1
  have hj := Nat.mul_pos B.positive (list_primes_pos hjp)
  obtain ⟨L,hperm,hsub'⟩ := List.subperm_iff.mp (List.subperm_of_subset hJ hs)
  have hdv : J.prod ∣ A.prod := by rw [← hperm.prod_eq]; exact hsub'.prod_dvd_prod
  have hmn := Nat.mul_le_mul_left q (Nat.le_of_dvd hamp hdv)
  have hlog := log_le_log (Nat.cast_pos.mpr hj : (0:ℝ) < ↑(q*J.prod)) (Nat.cast_le.mpr hmn)
  obtain ⟨hcap,hcut⟩ := cutoff B.hn hj hi ht (hlog.trans hfe) hl hk
  apply (B.slice G hR hJ hjs hact hcap).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add _ le_rfl
  exact mul_le_mul_of_nonneg_left (by linarith only [hcut,ht,hr]) het

theorem Base.improve (B : Base N q b z P) (G : GRH)
    (hR : P ++ seven = K ++ I) (ht : t ≤ log N / 2) (hr : log N ≤ r)
    (hl : log I.prod ≤ l) {X Y : SpectralChen.SignedStep.Bounds}
    (hX : Covers (data N q z key P) 1 t h K I X)
    (hp : ∀ k : ℕ, l ≤ k*h → raw I.length r l (k*h) ≤ (Y k).1 ∧
      raw I.length r l (k*h) ≤ (Y k).2)
    (he : ∀ k : ℕ, k*h < l → X k ≤ Y k) :
    Covers (data N q z key P) 1 t h K I (X ⊓ Y) := by
  apply hX.inf
  intro A ha hact k hk
  rcases le_or_gt l (k*h) with h | h
  · have hh := B.price G hR ha ht hr hl h hk
    exact ⟨(le_abs_self _).trans (hh.trans (hp k h).1),
      (neg_le_abs _).trans (hh.trans (hp k h).2)⟩
  · obtain ⟨hu,hd⟩ := hX A ha hact k hk
    exact ⟨hu.trans (he k h).1,hd.trans (he k h).2⟩

end SignedReflection.Packets.FinitePrime
end
end

/- SpectralChen.Transfer.GlobalResolventFiniteSpectrum -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open Real SignedStep

namespace ReflectInput
variable {c : Cell} {N : ℕ} {P I J A : List ℕ} {C M key t w : ℝ}
    {F : ℕ → ℝ} (h : ReflectInput c N P C M)
include h

theorem amplitude (hL : 42 ≤ log N)
    (hb : ProductBound N (reflection c N - reflectedRef c N P) (A ++ I) F)
    (hf : ModulusCost F) (he : P ++ seven = J ++ I) (ha : A.Sublist J) :
    |value (reflectedSample c N P key C) (M / 0.2814) I A| ≤
      1.00001 * 2 ^ I.length / v I * (A.prod * F A.prod / M) := by
  let D := reflectedSample c N P key C
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one h.scale
  have hM : 0 < M := by linarith only [h.lower]
  have hs : (A ++ I).Sublist (P ++ seven) := by rw [he]; exact ha.append (List.Sublist.refl I)
  have hi : I.Sublist (P ++ seven) := by rw [he]; exact List.sublist_append_right _ _
  have hA : A.Sublist (P ++ seven) := (List.sublist_append_left _ _).trans hs
  have hp := fun p hm => h.primes p (hA.subset hm)
  have ho := fun p hm => (h.primes p (hi.subset hm)).2
  have hv : 0 < v I := (prob_range (N:=N) (h.nodup.sublist hi) ho).2.2
  have hu := hb.packet_bound (A:=A) (I:=I) (J:=[]) hf D h.large ho
    (fun p hm => (hp p hm).2) (by simpa using h.nodup.sublist hs) (by simp) 1
  simp only [bits,List.map_nil,List.prod_nil,mul_one] at hu
  have hx : D.lam 1 ≤ 0.0000025 := by
    have hL' : 42 ≤ D.L := hL
    have hh : 0 < D.L := by linarith
    unfold Sample.lam
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hL']
  have hF := hf.pos A.prod
  have hz := factor_le D (show 0 < C*0.2814 by positivity) (fun p hm => (hp p hm).1)
  have hfac : D.factor A ≤ (A.prod:ℝ) / 0.2814 := by
    have hle : D.factor A ≤ ((1*A.prod:ℕ):ℝ)/(C*0.2814) := hz.2
    rw [one_mul] at hle
    exact hle.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by linarith only [h.scale]))
  change |value D _ _ _| ≤ _
  rw [value,E,SignedStep.measure,abs_div,abs_mul,abs_of_pos (show 0 < v I * (M/0.2814)
    by positivity),abs_of_nonneg hz.1]
  simp_rw [mul_comm (prefixMask _ _ _)]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul hfac hu (abs_nonneg _) (by positivity))
    (by positivity))
  have hh := mul_le_mul_of_nonneg_right (show 1+4*D.lam 1 ≤ 1.00001 by linarith only [hx])
    (show 0 ≤ 2 ^ I.length * F A.prod by positivity)
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
    (by positivity))
  exact le_of_eq (by ring)

theorem price {B : Bounds}
    (hL : 42 ≤ log N)
    (hb : ∀ A : List ℕ, A.Sublist J → log A.prod + log I.prod ≤ t →
      ProductBound N (reflection c N - reflectedRef c N P) (A ++ I) F)
    (hf : ModulusCost F) (he : P ++ seven = J ++ I)
    (hp : ∀ (d : ℕ), 0 < d → ∀ k : ℕ, log I.prod ≤ k*w → k*w ≤ t - log d →
      1.00001 * 2 ^ I.length / v I * (d * F d / M) ≤ Min.min (B k).1 (B k).2) :
    ∀ A : List ℕ, A.Sublist J → ∀ k, log I.prod ≤ (k:ℕ)*w →
      Fits (reflectedSample c N P key C) t w A k →
      Encloses (B k) (value (reflectedSample c N P key C) (M/0.2814) I A) := by
  intro A ha k hi hk
  have hA : A.Sublist (P ++ seven) := by
    rw [he]
    exact ha.trans (List.sublist_append_left _ _)
  have hprime := fun p hm => (h.primes p (hA.subset hm)).1
  have hpos := list_primes_pos hprime
  rw [Fits,logProduct_eq _ Nat.one_pos hprime] at hk
  change k*w ≤ t - log ((1*A.prod:ℕ):ℝ) at hk
  rw [one_mul] at hk
  have hbd := (h.amplitude (key:=key) hL (hb A ha (by linarith)) hf he ha).trans
    (hp A.prod hpos k hi hk)
  exact ⟨(le_abs_self _).trans ((le_min_iff.mp hbd).1),
    (neg_le_abs _).trans ((le_min_iff.mp hbd).2)⟩

end ReflectInput
end SpectralChen.Resolvent.Finite

end
end

/- SpectralChen.Transfer.GlobalResolventFiniteCost -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Fourier (spacing)
open Real Finset

def moment (H : ℝ) := Moment.price (0.60 + 0.5*(H/2)) 0.5

def kernel (c : Cell) (N : ℕ) (H S : ℝ) (d : ℕ) :=
  (3*H/(2*√(N:ℝ))) * moment H * (√S + √(2*exp (c.b-2*c.Y)/d))

def debit (H S G m y : ℝ) :=
  1.00001 * (1.5 * H / m * moment H) * (√S*exp (-y) + √2 * exp (-(G+y)/2))

variable {c : Cell} {N d : ℕ} {H G S M m t : ℝ}

theorem moment_nonneg (hH : 0 ≤ H) : 0 ≤ moment H := by
  unfold moment Moment.price
  positivity

theorem kernel_cost (c : Cell) (N : ℕ) (S : ℝ) (hH : 0 ≤ H) :
    ModulusCost (kernel c N H S) := by
  have h := moment_nonneg hH
  have hb : 0 ≤ 3*H / (2*√(N:ℝ)) * moment H := by positivity
  have hr (p d : ℕ) : √(2*exp (c.b-2*c.Y)/(↑(p*d:ℕ):ℝ)) =
      √(2*exp (c.b-2*c.Y)/d) / √p := by
    have he : 2*exp (c.b-2*c.Y)/(↑(p*d:ℕ):ℝ) = (2*exp (c.b-2*c.Y)/d)/p := by
      simp [Nat.cast_mul,div_eq_mul_inv,mul_assoc]
    rw [he,Real.sqrt_div (by positivity)]
  constructor
  · intro d
    unfold kernel
    positivity
  · intro p d hp
    have hp' : 1 ≤ √p := one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ p by omega))
    unfold kernel
    rw [hr]
    apply mul_le_mul_of_nonneg_left _ hb
    exact add_le_add le_rfl (div_le_self (sqrt_nonneg _) hp')
  · intro p d hp
    unfold kernel
    rw [hr,mul_left_comm (g p)]
    apply mul_le_mul_of_nonneg_left _ hb
    have hg := mul_le_mul_of_nonneg_right (pay_root hp) (sqrt_nonneg (2*exp (c.b-2*c.Y)/d))
    rw [one_div,inv_mul_eq_div] at hg
    linarith only [hg,mul_le_mul_of_nonneg_right (g_pos hp).2.le (sqrt_nonneg S)]

theorem root_saving {y : ℝ} (hn : 0 < N) (hd : 0 < d) (ht : t ≤ log N/2)
    (hg : G ≤ t-c.b+2*c.Y) (hk : y ≤ t-log d) :
    d / √(N:ℝ) ≤ exp (-y) ∧
    d / √(N:ℝ) * √(exp (c.b-2*c.Y)/d) ≤ exp (-(G+y)/2) := by
  have hN : 0 < (N:ℝ) := by positivity
  have hx : 0 < (d:ℝ) := by positivity
  have hr : 0 < √N := by positivity
  constructor
  · rw [← log_le_log_iff (by positivity) (exp_pos _),log_div hx.ne' hr.ne',
      log_sqrt hN.le,log_exp]
    linarith only [ht,hk]
  · rw [← log_le_log_iff (by positivity) (exp_pos _),
      log_mul (by positivity) (by positivity),log_div hx.ne' hr.ne',
      log_sqrt hN.le,log_sqrt (by positivity),log_div (exp_pos _).ne' hx.ne',log_exp,log_exp]
    linarith only [ht,hg,hk]

theorem kernel_payment {y : ℝ} (hn : 0 < N) (hd : 0 < d) (hH : 0 ≤ H)
    (ht : t ≤ log N/2) (hm : 0 < m) (hM : m ≤ M)
    (hg : G ≤ t-c.b+2*c.Y) (hk : y ≤ t-log d) :
    1.00001 * (d * kernel c N H S d / M) ≤ debit H S G m y := by
  obtain ⟨ha,hb⟩ := root_saving hn hd ht hg hk
  have hV := moment_nonneg hH
  have hmul := add_le_add (mul_le_mul_of_nonneg_left ha (sqrt_nonneg S))
    (mul_le_mul_of_nonneg_left hb (sqrt_nonneg (2:ℝ)))
  have hc := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (show 0 ≤ 1.5*H by positivity) hm hM) hV
  unfold debit kernel
  rw [mul_div_assoc 2 (exp _),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) hmul
    (by positivity) (by positivity))
  exact le_of_eq (by ring)

open SpectralChen.Intervals SmoothingLimit

theorem kernel_T9 (hn : 0 < N) (hz : 2 ≤ c.z) {D : ℝ}
    (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h)) (hd : d ∣ Cell.P D) (hc : N.Coprime d)
    (ht : c.T5 d 0.5 0.60) (hS : Fourier.mass (c.short N) ≤ S)
    (hH : c.b ≤ H) (hd' : log d ≤ H/2) :
    |c.L N (Cell.residue N d) - c.L N (Cell.reference d)| / ((N:ℝ)/6) ≤
      kernel c N H S d := by
  have hN : 0 < (N:ℝ) := by positivity
  have hS' : 0 ≤ S := le_trans (by unfold Fourier.mass; positivity) hS
  have hb := c.bpos
  have hH' := hb.trans_le hH
  have hm := c.T8_T9 hn hz hD hY hd hc (by norm_num) (by norm_num) ht
  have hmo : Moment.price (0.60+0.5*log d) 0.5 ≤ moment H := by
    have he : 0.60+0.5*log d ≤ 0.60+0.5*(H/2) := by linarith
    have hh := pow_le_pow_left₀ (by linarith only [log_natCast_nonneg d]) he 2
    unfold moment Moment.price
    linarith
  have hcost : c.cost N d ≤ √S + √(2*exp (c.b-2*c.Y)/d) := by
    have ha := add_le_add hS (div_le_div_of_nonneg_right (c.spacing_finite N)
      (by positivity : (0:ℝ) ≤ d))
    refine Real.sqrt_le_iff.mpr ⟨by positivity,ha.trans ?_⟩
    rw [add_sq,Real.sq_sqrt hS',Real.sq_sqrt (by positivity)]
    linarith only [show 0 ≤ 2 * √S * √(2*exp (c.b-2*c.Y)/d) by positivity]
  apply (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ (N:ℝ)/6)).trans
  trans (3*c.b/(2*√(N:ℝ))) * Moment.price (0.60+0.5*log d) 0.5 * c.cost N d
  · apply le_of_eq
    have hs' := sqrt_pos.mpr hN
    field_simp
    rw [Real.sq_sqrt hN.le]
    ring
  have h₁ : 0 ≤ c.cost N d := Real.sqrt_nonneg _
  have h₂ : 0 ≤ Moment.price (0.60+0.5*log d) 0.5 := by
    have := log_natCast_nonneg d
    unfold Moment.price
    positivity
  have h₃ := moment_nonneg hH'.le
  exact mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hH (by norm_num)) (by positivity)) hmo h₂ (by positivity))
    hcost h₁ (by positivity)

end SpectralChen.Resolvent.Finite

end
end

/- SpectralChen.Transfer.GlobalResolventFiniteRows -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals SmoothingLimit
open Real Finset SignedStep

structure PriceInput (c : Cell) (N : ℕ) (P : List ℕ) (ξ t H S G m M : ℝ) : Prop where
  length : 42 ≤ log N
  height : c.b ≤ H
  within : log N ≤ c.b
  time : t ≤ log N / 2
  upper : 2 ≤ exp ξ
  width : ξ ≤ c.Y-c.h
  range : ∀ p ∈ P ++ seven, (p:ℝ) ≤ exp ξ
  short : Fourier.mass (c.short N) ≤ S
  long : ∀ d : ℕ, c.T5 d 0.5 0.60
  gap : G ≤ t-c.b+2*c.Y
  positive : 0 < m
  lower : m ≤ M

def reprice (w H S G m : ℝ) (I : List ℕ) (U : Bounds) : Bounds := fun k =>
  if log I.prod ≤ k*w then
    let r := 2^I.length / v I * debit H S G m (k*w)
    (min (U k).1 r,min (U k).2 r)
  else U k

variable {c : Cell} {N : ℕ} {P I J A : List ℕ} {ξ t H S G m M w C key : ℝ}

theorem PriceInput.of_grh (grh : smoothlimit_grh)
    (hL : 42 ≤ log N) (hH : c.b ≤ H) (hw : log N ≤ c.b) (ht : t ≤ log N/2)
    (hD : 2 ≤ exp ξ) (hY : ξ ≤ c.Y-c.h)
    (hr : ∀ p ∈ P ++ seven, (p:ℝ) ≤ exp ξ)
    (hs : Fourier.mass (c.short N) ≤ S)
    (hh : c.h = 1/64) (hu : 35.8 ≤ c.lo) (hy : c.Y ≤ c.U) (hv : c.hi ≤ 1.81*c.lo)
    (hg : G ≤ t-c.b+2*c.Y) (hm : 0 < m) (hM : m ≤ M) :
    PriceInput c N P ξ t H S G m M :=
  ⟨hL,hH,hw,ht,hD,hY,hr,hs,c.finite_T5 grh hh hu hy hv,hg,hm,hM⟩

namespace ReflectInput

variable (h : ReflectInput c N P C M) (r : PriceInput c N P ξ t H S G m M)
include h r

theorem product_cost (he : P ++ seven = J ++ I) (ha : A.Sublist J)
    (ht : log A.prod + log I.prod ≤ t) :
    ProductBound N (reflection c N - reflectedRef c N P) (A ++ I) (kernel c N H S) := by
  have hs : (A ++ I).Sublist (P ++ seven) := by rw [he]; exact ha.append (List.Sublist.refl I)
  have hp : ∀ p ∈ A ++ I, Nat.Prime p := fun p hm => (h.primes p (hs.subset hm)).1
  intro L hd hl ha'
  have hsub := List.Subset.trans hl hs.subset
  have hpr := fun p hm => hp p (hl hm)
  have hprod : L.prod ∣ (A ++ I).prod := by
    obtain ⟨K,hk,hj⟩ := List.subperm_iff.mp (List.subperm_of_subset hd hl)
    rw [← hk.prod_eq]
    exact hj.prod_dvd_prod
  have hb : log L.prod ≤ H/2 := by
    have hle := Nat.le_of_dvd (list_primes_pos hp) hprod
    have hlp := list_primes_pos hpr
    have h₁ := list_primes_pos (J:=A) fun p hm => hp p (by simp [hm])
    have h₂ := list_primes_pos (J:=I) fun p hm => hp p (by simp [hm])
    have hl' := log_le_log (Nat.cast_pos.mpr hlp) (Nat.cast_le.mpr hle)
    rw [List.prod_append,Nat.cast_mul,log_mul (by positivity) (by positivity)] at hl'
    linarith only [hl',ht,r.time,r.height,r.within]
  have hdiv : L.prod ∣ Cell.P (exp ξ) := by
    have e : L.prod = ∏ p ∈ L.toFinset, p := by
      clear * - hd
      induction L with
      | nil => simp
      | cons p L ih =>
        obtain ⟨h,hn⟩ := List.nodup_cons.mp hd
        rw [List.prod_cons,List.toFinset_cons,prod_insert (by simpa using h),ih hn]
    rw [e]
    apply prod_dvd_prod_of_subset _ _ (fun t : ℕ => t)
    intro p hp'
    have hm := hsub (List.mem_toFinset.mp hp')
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (r.range p hm))),
      h.primes p hm⟩
  have hc : N.Coprime L.prod := list_coprime fun p hm =>
    ((hpr p hm).coprime_iff_not_dvd.mpr (ha' p hm)).symm
  rw [reflected_trace h.nodup hd hsub hpr ha',abs_div,
    abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/6)]
  exact kernel_T9 h.positive h.cutoff r.upper (exp_le_exp.mpr r.width)
    hdiv hc (r.long _) r.short r.height hb

theorem update {U : Bounds} (he : P ++ seven = J ++ I)
    (hc : Covers (reflectedSample c N P key C) (M/0.2814) t w J I U) :
    Covers (reflectedSample c N P key C) (M/0.2814) t w J I (reprice w H S G m I U) := by
  let V : Bounds := fun k =>
    let x := 2^I.length / v I * debit H S G m (k*w)
    (x,x)
  have hH := c.bpos.le.trans r.height
  have hi : I.Sublist (P ++ seven) := by rw [he]; exact List.sublist_append_right _ _
  have hv := (prob_range (N:=N) (h.nodup.sublist hi)
    (fun p hm => (h.primes p (hi.subset hm)).2)).2.2
  have hp : ∀ (d : ℕ), 0 < d → ∀ k : ℕ, log I.prod ≤ k*w → k*w ≤ t - log d →
      1.00001 * 2 ^ I.length / v I * (d * kernel c N H S d / M) ≤
        Min.min (V k).1 (V k).2 := by
    intro d hd k _ hk
    simp only [V,min_self]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (kernel_payment (S:=S) h.positive hd hH r.time r.positive r.lower r.gap hk)
      (by positivity : 0 ≤ 2^I.length / v I))
    exact le_of_eq (by ring)
  have hh := h.price (B:=V) (key:=key) r.length (fun _ => h.product_cost r he)
    (kernel_cost _ _ _ hH) he hp
  intro A ha ha' k hk
  have hu := hc A ha ha' k hk
  unfold reprice
  split
  · rename_i hle
    have hx := hh A ha k hle hk
    exact ⟨le_min hu.1 hx.1,le_min hu.2 hx.2⟩
  · exact hu

end ReflectInput
end SpectralChen.Resolvent.Finite

end
end

/- SpectralChen.Transfer.GlobalResolventHead -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite
open Real SignedStep

abbrev Price := List ℕ → ℕ → ℝ

def cut (w : ℝ) (price : Price) (I : List ℕ) (X : Bounds) : Bounds := fun k =>
  if log I.prod ≤ k*w then
    (min (X k).1 (price I k),min (X k).2 (price I k))
  else X k

def Guards (w H : ℝ) (X Y : Bounds) := ∀ k : ℕ, k*w ≤ H/2 → X k ≤ Y k

inductive Head (cap w H seed : ℝ) (price : Price) : List ℕ → Bounds → Prop where
  | nil {U : Bounds}
      (hu : Valid cap U)
      (hpay : Guards w H (cut w price [] (fun _ => (seed,cap))) U) : Head cap w H seed price [] U
  | cons {p j : ℕ} {I : List ℕ} {x : ℝ} {U V : Bounds}
      (hprev : Head cap w H seed price I U)
      (hx : mass p ≤ x) (hj : log p ≤ j*w) (hv : Valid cap V)
      (hpay : Guards w H (cut w price (p::I) (step cap x j U)) V) :
      Head cap w H seed price (p::I) V
  | plain {p j : ℕ} {I : List ℕ} {x : ℝ} {U V : Bounds}
      (hprev : Head cap w H seed price I U)
      (hx : mass p ≤ x) (hj : log p ≤ j*w) (hv : Valid cap V)
      (hpay : Guards w H (step cap x j U) V) : Head cap w H seed price (p::I) V

variable {D : Sample} {s cap t w H seed : ℝ} {price : Price} {I J L : List ℕ}
  {X Y U : Bounds} {k : ℕ}

theorem cut_le (w : ℝ) (price : Price) (I : List ℕ) (X : Bounds) : cut w price I X ≤ X := by
  intro k
  unfold cut
  split
  · exact ⟨min_le_left _ _,min_le_left _ _⟩
  · exact le_rfl

theorem cut_outer {l y : ℝ} {Z : ℝ × ℝ}
    (hl : log I.prod ≤ l) (hk : l ≤ k*w) (hp : price I k ≤ y)
    (hx : X k ≤ Z) : cut w price I X k ≤ (min Z.1 y,min Z.2 y) := by
  rw [cut,ite_eq_left (hl.trans hk)]
  exact ⟨min_le_min hx.1 hp,min_le_min hx.2 hp⟩

theorem guards_cut {l : ℝ} {r : ℕ → ℝ} {Z : Bounds}
    (hl : log I.prod ≤ l) (hz : Guards w H X Z)
    (hp : ∀ k : ℕ, k*w ≤ H/2 → l ≤ k*w → price I k ≤ r k)
    (hy : ∀ k : ℕ, k*w ≤ H/2 →
      (if l ≤ k*w then (min (Z k).1 (r k),min (Z k).2 (r k)) else Z k) ≤ Y k) :
    Guards w H (cut w price I X) Y := by
  intro k hk
  apply le_trans _ (hy k hk)
  split
  · rename_i h
    exact cut_outer hl h (hp k hk h) (hz k hk)
  · exact (cut_le _ _ _ _ k).trans (hz k hk)

theorem Covers.guards (hc : Covers D s t w J I X) (ht : t ≤ H/2) (hg : Guards w H X Y) :
    Covers D s t w J I Y := by
  intro A ha hact k hk
  have hn : 0 ≤ D.logProduct A := by
    unfold Sample.logProduct
    apply add_nonneg (log_natCast_nonneg _)
    clear * - A
    induction A with
    | nil => simp
    | cons p A ih => simpa using add_nonneg (log_natCast_nonneg p) ih
  have h := hg k (hk.trans ((sub_le_self _ hn).trans ht))
  obtain ⟨hu,hd⟩ := hc _ ha hact k hk
  exact ⟨hu.trans h.1,hd.trans h.2⟩

theorem Head.valid (hh : Head cap w H seed price I U) : Valid cap U := by
  cases hh with
  | nil hu _ => exact hu
  | cons _ _ _ hu _ => exact hu
  | plain _ _ _ hu _ => exact hu

theorem Head.covers (hh : Head cap w H seed price I U)
    (hs : 0 < s) (ht : t ≤ H/2) (he : L = J ++ I) (ho : ∀ p ∈ L, 3 ≤ p)
    (hc : Cap D s cap L)
    (hb : Covers D s t w L [] (fun _ => (seed,cap)))
    (hp : ∀ {J I X}, L = J ++ I → Covers D s t w J I X →
      Covers D s t w J I (cut w price I X)) :
    Covers D s t w J I U := by
  induction hh generalizing J with
  | nil _ hpay =>
    rw [List.append_nil] at he
    subst J
    exact (hp (by simp) hb).guards ht hpay
  | @cons p j I x U V hprev hx hj hv hpay ih =>
    have hJ : L = (J++[p])++I := by simp [he]
    have h₁ := (ih hJ).advance hs he ho hc hprev.valid hj
    have h₂ := h₁.mono (mass_mono hprev.valid hx)
    exact (hp he h₂).guards ht hpay
  | @plain p j I x U V hprev hx hj hv hpay ih =>
    have hJ : L = (J++[p])++I := by simp [he]
    have h₁ := (ih hJ).advance hs he ho hc hprev.valid hj
    exact (h₁.mono (mass_mono hprev.valid hx)).guards ht hpay

def productPrice (w H S G m : ℝ) : Price := fun I k =>
  2^I.length / v I * debit H S G m (k*w)

open SpectralChen.Intervals.Rows.Ordered

theorem reflected_head {c : Cell} {N : ℕ} {P : List ℕ} {ξ S G m M C key : ℝ}
    (h : ReflectInput c N P C M) (r : PriceInput c N P ξ t H S G m M)
    (he : P ++ seven = J ++ I)
    (hh : Head 1.007 w H (13*H) (productPrice w H S G m) I U) :
    Covers (reflectedSample c N P key C) (M/0.2814) t w J I U := by
  have hcap := h.finite_product_cap (key:=key)
  exact hh.covers hcap.coeff (r.time.trans (by linarith only [r.within,r.height]))
    he hcap.odd hcap.cap_bound (h.product_seed r.height) (fun he hc => h.update r he hc)

end SpectralChen.Resolvent.Finite

end
end

/- SpectralChen.Transfer.GlobalResolventMiddleCost -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Middle
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Fourier (spacing)
open Real Finset

def moment (u : ℝ) := Moment.price (0.962 + 0.446*(u/2)) 0.446

def kernel (c : Cell) (N : ℕ) (H S u : ℝ) (d : ℕ) :=
  (3*H/(2*√(N:ℝ))) * moment u * (√S + √(0.12*exp (c.b-2*c.Y)/d))

def debit (H S G m u y : ℝ) :=
  1.00001 * (1.5 * H / m * moment u) * (√S*exp (-y) + √0.12 * exp (-(G+y)/2))

variable {c : Cell} {N d : ℕ} {H G S M m t u : ℝ}

theorem moment_nonneg (hu : 0 ≤ u) : 0 ≤ moment u := by
  unfold moment Moment.price
  positivity

theorem kernel_cost (c : Cell) (N : ℕ) (S : ℝ) (hH : 0 ≤ H) (hu : 0 ≤ u) :
    ModulusCost (kernel c N H S u) := by
  have h := moment_nonneg hu
  have hb : 0 ≤ 3*H / (2*√(N:ℝ)) * moment u := by positivity
  have hr (p d : ℕ) : √(0.12*exp (c.b-2*c.Y)/(↑(p*d:ℕ):ℝ)) =
      √(0.12*exp (c.b-2*c.Y)/d) / √p := by
    have he : 0.12*exp (c.b-2*c.Y)/(↑(p*d:ℕ):ℝ) = (0.12*exp (c.b-2*c.Y)/d)/p := by
      simp [Nat.cast_mul,div_eq_mul_inv,mul_assoc]
    rw [he,Real.sqrt_div (by positivity)]
  constructor
  · intro d
    unfold kernel
    positivity
  · intro p d hp
    have hp' : 1 ≤ √p := one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ p by omega))
    unfold kernel
    rw [hr]
    apply mul_le_mul_of_nonneg_left _ hb
    exact add_le_add le_rfl (div_le_self (sqrt_nonneg _) hp')
  · intro p d hp
    unfold kernel
    rw [hr,mul_left_comm (g p)]
    apply mul_le_mul_of_nonneg_left _ hb
    have hg := mul_le_mul_of_nonneg_right (pay_root hp) (sqrt_nonneg (0.12*exp (c.b-2*c.Y)/d))
    rw [one_div,inv_mul_eq_div] at hg
    linarith only [hg,mul_le_mul_of_nonneg_right (g_pos hp).2.le (sqrt_nonneg S)]

theorem kernel_payment {y : ℝ} (hn : 0 < N) (hd : 0 < d) (hH : 0 ≤ H) (hu : 0 ≤ u)
    (ht : t ≤ log N/2) (hm : 0 < m) (hM : m ≤ M)
    (hg : G ≤ t-c.b+2*c.Y) (hk : y ≤ t-log d) :
    1.00001 * (d * kernel c N H S u d / M) ≤ debit H S G m u y := by
  obtain ⟨ha,hb⟩ := root_saving hn hd ht hg hk
  have hV := moment_nonneg hu
  have hmul := add_le_add (mul_le_mul_of_nonneg_left ha (sqrt_nonneg S))
    (mul_le_mul_of_nonneg_left hb (sqrt_nonneg (0.12:ℝ)))
  have hc := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (show 0 ≤ 1.5*H by positivity) hm hM) hV
  unfold debit kernel
  rw [mul_div_assoc 0.12 (exp _),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 0.12)]
  apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) hmul
    (by positivity) (by positivity))
  exact le_of_eq (by ring)

open SpectralChen.Intervals SmoothingLimit

theorem kernel_T9 {R : ℕ} (hn : 0 < N) (hz : 2 ≤ c.z) {D : ℝ}
    (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h)) (hd : d ∣ Cell.P D) (hc : R.Coprime d)
    (ht : c.T5 d 0.446 0.962) (hS : Fourier.mass (c.short N) ≤ S)
    (hH : c.b ≤ H) (hd' : log d ≤ u/2)
    (hsp : spacing (c.short N) c.Q ≤ 0.12*exp (c.b-2*c.Y)) :
    |c.L N (Cell.residue R d) - c.L N (Cell.reference d)| / ((N:ℝ)/6) ≤
      kernel c N H S u d := by
  have hN : 0 < (N:ℝ) := by positivity
  have hS' : 0 ≤ S := le_trans (by unfold Fourier.mass; positivity) hS
  have hb := c.bpos
  have hH' := hb.trans_le hH
  have hu : 0 ≤ u := by linarith only [hd',log_natCast_nonneg d]
  have hm := c.T8_T9_target hn hz hD hY hd hc (by norm_num) (by norm_num) ht
  have hmo : Moment.price (0.962+0.446*log d) 0.446 ≤ moment u := by
    have he : 0.962+0.446*log d ≤ 0.962+0.446*(u/2) := by linarith
    have hh := pow_le_pow_left₀ (by linarith only [log_natCast_nonneg d]) he 2
    unfold moment Moment.price
    linarith
  have hcost : c.cost N d ≤ √S + √(0.12*exp (c.b-2*c.Y)/d) := by
    have ha := add_le_add hS (div_le_div_of_nonneg_right hsp
      (by positivity : (0:ℝ) ≤ d))
    refine Real.sqrt_le_iff.mpr ⟨by positivity,ha.trans ?_⟩
    rw [add_sq,Real.sq_sqrt hS',Real.sq_sqrt (by positivity)]
    linarith only [show 0 ≤ 2 * √S * √(0.12*exp (c.b-2*c.Y)/d) by positivity]
  apply (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ (N:ℝ)/6)).trans
  trans (3*c.b/(2*√(N:ℝ))) * Moment.price (0.962+0.446*log d) 0.446 * c.cost N d
  · apply le_of_eq
    have hs' := sqrt_pos.mpr hN
    field_simp
    rw [Real.sq_sqrt hN.le]
    ring
  have h₁ : 0 ≤ c.cost N d := Real.sqrt_nonneg _
  have h₂ : 0 ≤ Moment.price (0.962+0.446*log d) 0.446 := by
    have := log_natCast_nonneg d
    unfold Moment.price
    positivity
  have h₃ := moment_nonneg hu
  exact mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hH (by norm_num)) (by positivity)) hmo h₂ (by positivity))
    hcost h₁ (by positivity)

end SpectralChen.Resolvent.Finite.Middle

end
end

/- SpectralChen.Transfer.GlobalResolventLowerCost -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Lower
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Fourier (spacing)
open Real Finset

def moment (u : ℝ) := Moment.price (0.961 + 0.492*(u/2)) 0.492

def kernel (c : Cell) (N : ℕ) (H S u : ℝ) (d : ℕ) :=
  (3*H/(2*√(N:ℝ))) * moment u * (√S + √(0.22*exp (c.b-2*c.Y)/d))

def debit (H S G m u y : ℝ) :=
  1.00001 * (1.5 * H / m * moment u) * (√S*exp (-y) + √0.22 * exp (-(G+y)/2))

variable {c : Cell} {N d : ℕ} {H G S M m t u : ℝ}

theorem moment_nonneg (hu : 0 ≤ u) : 0 ≤ moment u := by
  unfold moment Moment.price
  positivity

theorem kernel_cost (c : Cell) (N : ℕ) (S : ℝ) (hH : 0 ≤ H) (hu : 0 ≤ u) :
    ModulusCost (kernel c N H S u) := by
  have h := moment_nonneg hu
  have hb : 0 ≤ 3*H / (2*√(N:ℝ)) * moment u := by positivity
  have hr (p d : ℕ) : √(0.22*exp (c.b-2*c.Y)/(↑(p*d:ℕ):ℝ)) =
      √(0.22*exp (c.b-2*c.Y)/d) / √p := by
    have he : 0.22*exp (c.b-2*c.Y)/(↑(p*d:ℕ):ℝ) = (0.22*exp (c.b-2*c.Y)/d)/p := by
      simp [Nat.cast_mul,div_eq_mul_inv,mul_assoc]
    rw [he,Real.sqrt_div (by positivity)]
  constructor
  · intro d
    unfold kernel
    positivity
  · intro p d hp
    have hp' : 1 ≤ √p := one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ p by omega))
    unfold kernel
    rw [hr]
    apply mul_le_mul_of_nonneg_left _ hb
    exact add_le_add le_rfl (div_le_self (sqrt_nonneg _) hp')
  · intro p d hp
    unfold kernel
    rw [hr,mul_left_comm (g p)]
    apply mul_le_mul_of_nonneg_left _ hb
    have hg := mul_le_mul_of_nonneg_right (pay_root hp) (sqrt_nonneg (0.22*exp (c.b-2*c.Y)/d))
    rw [one_div,inv_mul_eq_div] at hg
    linarith only [hg,mul_le_mul_of_nonneg_right (g_pos hp).2.le (sqrt_nonneg S)]

theorem kernel_payment {y : ℝ} (hn : 0 < N) (hd : 0 < d) (hH : 0 ≤ H) (hu : 0 ≤ u)
    (ht : t ≤ log N/2) (hm : 0 < m) (hM : m ≤ M)
    (hg : G ≤ t-c.b+2*c.Y) (hk : y ≤ t-log d) :
    1.00001 * (d * kernel c N H S u d / M) ≤ debit H S G m u y := by
  obtain ⟨ha,hb⟩ := root_saving hn hd ht hg hk
  have hV := moment_nonneg hu
  have hmul := add_le_add (mul_le_mul_of_nonneg_left ha (sqrt_nonneg S))
    (mul_le_mul_of_nonneg_left hb (sqrt_nonneg (0.22:ℝ)))
  have hc := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (show 0 ≤ 1.5*H by positivity) hm hM) hV
  unfold debit kernel
  rw [mul_div_assoc 0.22 (exp _),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 0.22)]
  apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) hmul
    (by positivity) (by positivity))
  exact le_of_eq (by ring)

open SpectralChen.Intervals SmoothingLimit

theorem kernel_T9 {R : ℕ} (hn : 0 < N) (hz : 2 ≤ c.z) {D : ℝ}
    (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h)) (hd : d ∣ Cell.P D) (hc : R.Coprime d)
    {J : ℝ} (hj : 0 ≤ J) (hJ : J ≤ 0.492) (ht : c.T5 d J 0.961) (hS : Fourier.mass (c.short N) ≤ S)
    (hH : c.b ≤ H) (hd' : log d ≤ u/2)
    (hsp : spacing (c.short N) c.Q ≤ 0.22*exp (c.b-2*c.Y)) :
    |c.L N (Cell.residue R d) - c.L N (Cell.reference d)| / ((N:ℝ)/6) ≤
      kernel c N H S u d := by
  have hN : 0 < (N:ℝ) := by positivity
  have hS' : 0 ≤ S := le_trans (by unfold Fourier.mass; positivity) hS
  have hb := c.bpos
  have hH' := hb.trans_le hH
  have hu : 0 ≤ u := by linarith only [hd',log_natCast_nonneg d]
  have hm := c.T8_T9_target hn hz hD hY hd hc hj (by norm_num) ht
  have hmo : Moment.price (0.961+J*log d) J ≤ moment u := by
    have he := add_le_add (le_refl (0.961:ℝ)) (mul_le_mul hJ hd' (log_natCast_nonneg d) (by norm_num))
    have := log_natCast_nonneg d
    have hh := pow_le_pow_left₀ (by positivity) he 2
    have hc' := mul_le_mul he hJ hj (by positivity)
    have hJ' := pow_le_pow_left₀ hj hJ 2
    unfold moment Moment.price
    linarith only [hh,hc',hJ']
  have hcost : c.cost N d ≤ √S + √(0.22*exp (c.b-2*c.Y)/d) := by
    have ha := add_le_add hS (div_le_div_of_nonneg_right hsp
      (by positivity : (0:ℝ) ≤ d))
    refine Real.sqrt_le_iff.mpr ⟨by positivity,ha.trans ?_⟩
    rw [add_sq,Real.sq_sqrt hS',Real.sq_sqrt (by positivity)]
    linarith only [show 0 ≤ 2 * √S * √(0.22*exp (c.b-2*c.Y)/d) by positivity]
  apply (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ (N:ℝ)/6)).trans
  trans (3*c.b/(2*√(N:ℝ))) * Moment.price (0.961+J*log d) J * c.cost N d
  · apply le_of_eq
    have hs' := sqrt_pos.mpr hN
    field_simp
    rw [Real.sq_sqrt hN.le]
    ring
  have h₁ : 0 ≤ c.cost N d := Real.sqrt_nonneg _
  have h₂ : 0 ≤ Moment.price (0.961+J*log d) J := by
    have := log_natCast_nonneg d
    unfold Moment.price
    positivity
  have h₃ := moment_nonneg hu
  exact mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hH (by norm_num)) (by positivity)) hmo h₂ (by positivity))
    hcost h₁ (by positivity)

end SpectralChen.Resolvent.Finite.Lower

end
end

/- SpectralChen.Transfer.GlobalResolventHeadPrime -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite
open Real SignedStep
open SpectralChen.Intervals.Rows.Quadratic (eta)
open SignedReflection.Packets.FinitePrime
open SignedReflection.Targets

def primePrice (w H : ℝ) : Price := fun I k =>
  6 * 1.00001 * 2^I.length * (eta * (H/2) + 0.601) * exp (-(k*w))

variable {N q b : ℕ} {z key w H t : ℝ} {P J I : List ℕ} {U : Bounds}

theorem prime_improve (B : Base N q b z P) (G : GRH)
    (ht : t ≤ log N / 2) (hr : log N ≤ H) (he : P ++ seven = J ++ I)
    (hc : Covers (data N q z key P) 1 t w J I U) :
    Covers (data N q z key P) 1 t w J I (cut w (primePrice w H) I U) := by
  intro A ha hact k hk
  have hu := hc A ha hact k hk
  unfold cut
  split
  · rename_i hl
    have hh := B.price G he ha ht hr le_rfl hl hk
    have hm : raw I.length H (log I.prod) (k*w) ≤ primePrice w H I k := by
      unfold raw primePrice
      have hη : 0 ≤ eta := by unfold eta; norm_num
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (by linarith only [hl]) hη) le_rfl) (by positivity))
        (exp_pos _).le
    exact ⟨le_min hu.1 ((le_abs_self _).trans (hh.trans hm)),
      le_min hu.2 ((neg_le_abs _).trans (hh.trans hm))⟩
  · exact hu

theorem prime_head (B : Base N q b z P) (G : GRH)
    (ht : t ≤ log N / 2) (hr : log N ≤ H) (he : P ++ seven = J ++ I)
    (hmin : 6 ≤ log N * v (P ++ seven))
    (hh : Head 1.0005 w H (2*H) (primePrice w H) I U) :
    Covers (data N q z key P) 1 t w J I U := by
  have hcap := finite_prime_cap (key:=key) B.hn B.positive (by linarith only [B.low])
    B.nodup B.cover B.clear hmin
  exact hh.covers hcap.coeff (by linarith only [hr,ht]) he hcap.odd hcap.cap_bound
    (prime_seed hcap hr) (fun he hc => prime_improve B G ht hr he hc)

end SpectralChen.Resolvent.Finite

end
end
