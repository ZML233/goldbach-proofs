import Conjectures.Goldbach.ZwsAll.Batch12
import Conjectures.Goldbach.ZwsAll.Batch19
import Conjectures.Goldbach.ZwsAll.Batch13
import Conjectures.Goldbach.ZwsAll.Batch24
import Conjectures.Goldbach.ZwsAll.Batch23
import Conjectures.Goldbach.ZwsAll.Batch16
import Conjectures.Goldbach.ZwsAll.Batch04
import Conjectures.Goldbach.ZwsAll.Batch25
import Conjectures.Goldbach.ZwsAll.Batch20

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Transfer.GlobalResolventMicroPrime -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open SpectralChen.Intervals.Rows (V B B_pos V_pos)
open SpectralChen.Intervals.Rows.Quadratic (starred)
open Finset SignedStep Real
variable {P I J A : List ℕ} {N q k : ℕ} {z t w : ℝ} {U : Bounds}

def primeReference (P : List ℕ) (q : ℕ) : Average :=
  (1 / (q.totient:ℝ)) • independent P

theorem reference_value {P : List ℕ} {N q : ℕ} {z : ℝ} (hP : P.Nodup)
    (hc : ∀ p, p ∈ P ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z) :
    primeReference P q (prefixMask N P) = V N z / q.totient := by
  have hfin : P.toFinset.filter (fun p => ¬ p ∣ N) =
      (range (⌊z⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N) := by
    ext p
    simp only [mem_filter,List.mem_toFinset,hc,mem_range,Nat.lt_succ_iff]
    constructor
    · rintro ⟨⟨hpr,h3,hz⟩,hd⟩
      exact ⟨Nat.le_floor hz,hpr,h3,hd⟩
    · rintro ⟨hp,hpr,h3,hd⟩
      have hz : 0 ≤ z := by
        by_contra! h
        rw [Nat.floor_of_nonpos h.le] at hp
        omega
      exact ⟨⟨hpr,h3,(Nat.cast_le.mpr hp).trans (Nat.floor_le hz)⟩,hd⟩
  rw [primeReference,LinearMap.smul_apply,smul_eq_mul,independent_mask hP,hfin,
      mul_comm,←div_eq_mul_one_div]
  rfl

def data (N : ℕ) (z : ℝ) (q : ℕ) (P : List ℕ) : Sample :=
  ⟨N,q,false,0,V N z / v P,primeRows N z q,primeReference P q,P⟩

theorem finite_prime_cap
    (hN : 0 < N) (hq : 0 < q) (hL : 1 ≤ log N)
    (hP : P.Nodup)
    (hcover : ∀ p, p ∈ P ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hpr : ∀ p ∈ P, q.Coprime p)
    (hmin : 3 ≤ log N * v P) :
    Lattice (data N z q P) 1
      1.001 (1.5 * log N) P := by
  have hv : prob N P = V N z := by
    have h := reference_value (N:=N) (q:=1) hP hcover
    simpa [primeReference,prob] using h
  have ho : ∀ p ∈ P, 3 ≤ p := fun p hp => ((hcover p).mp hp).2.1
  have hu := prob_range (N:=N) hP ho
  rw [hv] at hu
  have hpv := hu.2.2
  have hp : ∀ p ∈ P, Nat.Prime p := fun p hm => ((hcover p).mp hm).1
  have hu' : unitPrice (data N z q P) 1 =
      1/(q.totient:ℝ) := by simp [unitPrice,data,Sample.M]
  refine ⟨hL,(one_le_div hpv).mpr hu.1,by norm_num,hq,ho,
    by linarith only [hL],?_,?_,?_⟩
  · simp only [Sample.lam,Sample.L,data]
    have h : 0 < log N := by linarith
    field_simp
    linarith only [hmin]
  · intro J I A he ha hact
    rw [hu']
    have hs := ha.trans (show J.Sublist P by rw [he]; exact List.sublist_append_left _ _)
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
    change prob N I ≤ V N z / v P * v I
    rw [div_mul_eq_mul_div,le_div_iff₀ hpv]
    exact hmass

theorem prime_seed {r t h : ℝ}
    (hc : Lattice (data N z q P) 1
      1.001 (1.5 * log N) P) (hr : log N ≤ r) :
    Covers (data N z q P) 1 t h P []
      (fun _ => (2*r,1.001)) := by
  apply hc.seed
  have hL : 1 ≤ log N := hc.large
  have hu := (lam_small hc.large 1).2.1
  linarith only [hr,hL,mul_le_mul_of_nonneg_right hu (log_natCast_nonneg N)]

theorem prime_identity (hn : 4 ≤ N) (he : Even N) (hq : 0 < q)
    (hP : P.Nodup)
    (hcover : ∀ p, p ∈ P ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z) :
    starred N z q * (q.totient : ℝ) = B .first N z *
      (1 + value (data N z q P) 1 P []) := by
  have hv := (prob_range (N:=N) hP (fun p hp => ((hcover p).mp hp).2.1)).2.2
  have hV := V_pos N z
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hfac : (data N z q P).factor [] =
      q.totient / ((V N z / v P) * (1:ℝ)) * 1 := rfl
  simp only [value,E,SignedStep.measure,hfac]
  simp only [data,mul_one,LinearMap.sub_apply,packet,B]
  rw [primeRows_root he hcover,reference_value hP hcover]
  field_simp
  ring

theorem prime_reading (hn : 4 ≤ N) (he : Even N) (hq : 0 < q)
    (hP : P.Nodup)
    (hcover : ∀ p, p ∈ P ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hc : Covers (data N z q P) 1 t w [] P U)
    (hk : k*w ≤ t - log q) :
    B .first N z * (1 - (U k).2) / q.totient ≤ starred N z q ∧
    starred N z q ≤ B .first N z * (1 + (U k).1) / q.totient := by
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [div_le_iff₀ hφ,le_div_iff₀ hφ,prime_identity hn he hq hP hcover]
  obtain ⟨hu,hd⟩ := hc [] (by simp) (by simp) k (by
    simpa [Fits,Sample.logProduct,data] using hk)
  have h := (B_pos hn .first z).le
  exact ⟨mul_le_mul_of_nonneg_left (by linarith only [hd]) h,
    mul_le_mul_of_nonneg_left (by linarith only [hu]) h⟩

variable {D : Sample} {ε : ℝ}

theorem packet_price (hL : 21 ≤ D.L) (hd : A.Nodup) (ho : ∀ p ∈ A, 3 ≤ p)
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

end SpectralChen.Resolvent.Finite.Micro

end
end

/- SpectralChen.Transfer.GlobalResolventMicroSlice -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {P I J K A : List ℕ} {N q b k : ℕ} {z t h r l c : ℝ}

def weights (N q b : ℕ) (z : ℝ) (n : ℕ) :=
  if q ∣ N - n then starWeight N (starPrimes N z b) n else 0

structure Base (N q b : ℕ) (z : ℝ) (P : List ℕ) : Prop where
  hn : 0 < N
  low : 21 ≤ log N
  top : z ≤ 240
  nodup : P.Nodup
  cover : ∀ p, p ∈ P ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z
  positive : 0 < q
  unit : N.Coprime q
  rad : b ∣ q
  single : ∀ p, p.Prime → p ∣ q → p = b
  clear : ∀ p ∈ P, q.Coprime p

theorem Base.arith (B : Base N q b z P) (hj : J ⊆ P) :
    (∀ p ∈ J, Nat.Prime p) ∧ q.Coprime J.prod ∧
    (∀ p, Nat.Prime p → p ∣ J.prod → p ∈ starPrimes N z b) := by
  have hh : ∀ p ∈ J, Nat.Prime p := fun p h => ((B.cover p).mp (hj h)).1
  refine ⟨hh,list_coprime (fun p h => B.clear p (hj h)),?_⟩
  intro p hp hd
  have hv := ((B.cover p).mp (hj (prime_of_list_dvd hp hh hd))).2.2
  exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hv)),hp⟩))

theorem Base.density (B : Base N q b z P) : 1 ≤ (data N z q P).C * (data N z q P).M := by
  have hv : prob N P = V N z := by
    have h := reference_value (N:=N) (q:=1) B.nodup B.cover
    simpa [primeReference,prob] using h
  have hu := prob_range (N:=N) B.nodup (fun p hp => ((B.cover p).mp hp).2.1)
  rw [hv] at hu
  change 1 ≤ V N z / v P * 1
  rw [mul_one]
  exact (one_le_div hu.2.2).mpr hu.1

theorem joint_reference {P : List ℕ} (hR : P = K ++ I)
    (hd : P.Nodup) (hJ : J.Nodup) (hs : J ⊆ K)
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

def Uniform (N q b : ℕ) (z c : ℝ) :=
  0 ≤ eta * log q + c ∧
  ∀ d : ℕ, ∀ [NeZero d], q.Coprime d → ((q*d:ℕ):ℝ) ≤ √N →
    (∀ p, Nat.Prime p → p ∣ d → p ∈ starPrimes N z b) →
    Band N d (weights N q b z) ((N:ℝ)/6/q.totient) (√N*(eta*log ((q*d:ℕ):ℝ)+c))

theorem Base.slice (B : Base N q b z P) (G : Uniform N q b z c)
    (hR : P = K ++ I) (hJ : J.Nodup) (hs : J ⊆ K) (ha : ∀ p ∈ J, ¬ p ∣ N)
    (h : ((I.prod*(q*J.prod):ℕ):ℝ) ≤ √N) :
    |(primeRows N z q - primeReference P q) (joint N I J)| ≤
       2^I.length * v I * (6/√N * (eta * (log ((q*J.prod:ℕ):ℝ) + log I.prod/2) + c)) := by
  have hk : J ⊆ P := by rw [hR]; exact List.Subset.trans hs (List.subset_append_left _ _)
  have hi : I ⊆ P := by rw [hR]; exact List.subset_append_right _ _
  obtain ⟨hj,hqj,hej⟩ := B.arith hk
  obtain ⟨hip,hqi,hei⟩ := B.arith hi
  have hd := B.nodup
  rw [hR] at hd
  obtain ⟨_,hid,hdis⟩ := List.nodup_append.mp hd
  have hh : ∀ p ∈ I, Nat.Prime p ∧ 3 ≤ p ∧ p.Coprime J.prod := by
    intro p hp
    refine ⟨hip p hp,((B.cover p).mp (hi hp)).2.1,head_coprime (hip p hp) ?_ hj⟩
    exact fun h' => hdis p (hs h') p hp rfl
  have hne := list_primes_pos hj
  have hne' := Nat.mul_pos (list_primes_pos hip) hne
  have : NeZero J.prod := ⟨hne.ne'⟩
  have hq := B.positive
  have he : ∀ p, Nat.Prime p → p ∣ I.prod*J.prod → p ∈ starPrimes N z b := by
    intro p hp hv
    exact (hp.dvd_mul.mp hv).elim (hei p hp) (hej p hp)
  have hc := list_coprime (J:=J) (fun p hv => ((hj p hv).coprime_iff_not_dvd.mpr (ha p hv)).symm)
  have het : 0 ≤ eta := by unfold eta; norm_num
  let e := √N * (eta * log ((q*J.prod:ℕ):ℝ) + c)
  let f := √N * eta
  have hp : 0 ≤ e := by
    unfold e
    apply mul_nonneg (sqrt_nonneg _)
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    linarith only [G.1,mul_nonneg het (log_natCast_nonneg J.prod)]
  have hsup : Support N (I.prod*J.prod) (weights N q b z) := by
    intro n hn hw
    exact star_support he n hn (fun e => hw (by simp [weights,e]))
  have hladd : ∀ m, m ∣ I.prod →
      Band N (m*J.prod) (weights N q b z) ((N:ℝ)/6/q.totient) (e+f*log m) := by
    intro m hmd
    have hmp := Nat.pos_of_dvd_of_pos hmd (list_primes_pos hip)
    have hm' : m*J.prod ∣ I.prod*J.prod := Nat.mul_dvd_mul hmd (dvd_refl _)
    have : NeZero (m*J.prod) := ⟨(Nat.mul_pos hmp hne).ne'⟩
    have hlog : log ((q*(m*J.prod):ℕ):ℝ) = log m + log ((q*J.prod:ℕ):ℝ) := by
      rw [mul_left_comm q m,Nat.cast_mul,log_mul (by positivity) (by positivity)]
    have hq' : q.Coprime (m*J.prod) :=
      Nat.coprime_mul_iff_right.mpr ⟨hqi.of_dvd_right hmd,hqj⟩
    rw [mul_left_comm I.prod q] at h
    apply (G.2 _ hq' ((Nat.cast_le.mpr (Nat.mul_le_mul_left q
      (Nat.le_of_dvd hne' hm'))).trans h) (fun p hp hd => he p hp (hd.trans hm'))).widen
    rw [hlog]
    exact le_of_eq (by unfold e f; ring)
  have hw := (Band.ladder hid hh hp (show 0 ≤ f by unfold f; positivity) hladd hsup).ap_bound hc
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr B.hn
  have hφ : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr B.positive)
  have hφ' : 0 < (J.prod.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hne)
  have heq : 1/(q.totient:ℝ) * (prob N I * (J.map g).prod) =
      (prob N I * ((N:ℝ)/6/q.totient) / J.prod.totient) / ((N:ℝ)/6) := by
    rw [← totient_list hJ hj]
    field_simp
  have hap : ap N (q*J.prod) (masked N I (starWeight N (starPrimes N z b))) =
      ap N J.prod (masked N I (weights N q b z)) := by
    unfold ap
    refine sum_congr rfl fun n _ => ?_
    have hm : q * J.prod ∣ N-n ↔ q ∣ N-n ∧ J.prod ∣ N-n :=
      ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
        fun h => hqj.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    by_cases h₁ : q ∣ N-n <;> by_cases h₂ : J.prod ∣ N-n <;> simp [hm,h₁,h₂,masked,weights]
  rw [LinearMap.sub_apply,joint_observation B.unit B.rad hqj hJ hj ha,hap,
    joint_reference hR B.nodup hJ hs ha,heq,← sub_div,abs_div,
    abs_of_pos (by positivity : 0 < (N:ℝ)/6)]
  apply (div_le_div_of_nonneg_right hw (by positivity : 0 ≤ (N:ℝ)/6)).trans
  have hsqrt : 0 < √N := by positivity
  apply le_of_eq
  unfold e f
  field_simp
  rw [Real.sq_sqrt hn.le]
  <;> ring

end SpectralChen.Resolvent.Finite.Micro

end
end

/- SpectralChen.Transfer.GlobalResolventMicroPrice -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite SpectralChen.SignedStep
open SignedReflection.Targets
open SpectralChen.Intervals.Rows.Quadratic.Local
open Real

variable {N q b k : ℕ} {z c t h l r : ℝ} {P J I K A : List ℕ}

def raw (j : ℕ) (c r l x : ℝ) :=
  6 * 1.00001 * 2^j * (eta * (r/2 - x + l/2) + c) * exp (-x)

theorem Base.price (B : Base N q b z P) (G : Uniform N q b z c)
    (hR : P = K ++ I) (ha : A.Sublist K)
    (ht : t ≤ log N / 2) (hr : log N ≤ r) (hl : log I.prod ≤ l) (hk : l ≤ k*h)
    (hfit : Fits (data N z q P) t h A k) :
    |value (data N z q P) 1 I A| ≤ raw I.length c r l (k*h) := by
  let D := data N z q P
  have hsub : A ⊆ P := by
    rw [hR]; exact List.Subset.trans ha.subset (List.subset_append_left _ _)
  have hsi : I ⊆ P := by rw [hR]; exact List.subset_append_right _ _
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
  have hlq : log q ≤ log ((q*A.prod:ℕ):ℝ) := by
    rw [Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr B.positive.ne') (by positivity)]
    linarith only [log_natCast_nonneg A.prod]
  have hb : 0 ≤ eta * (r/2-k*h+l/2) + c := by
    unfold eta
    have h₀ := G.1
    unfold eta at h₀
    linarith only [hlq,h₀,hfe,ht,hr,hl,log_natCast_nonneg I.prod]
  apply lift_price (D:=D) B.hn B.density hpa hv hshift hb
  have had := (List.nodup_append.mp hd).1.sublist ha
  have hL : 21 ≤ D.L := B.low
  apply packet_price hL had (fun p h' => ((B.cover p).mp (hsub h')).2.1) _ (by positivity)
  intro J hJ hs hact
  have hjs : J ⊆ K := List.Subset.trans hs ha.subset
  have hjp := (B.arith (List.Subset.trans hs hsub)).1
  have hj := Nat.mul_pos B.positive (list_primes_pos hjp)
  obtain ⟨L,hperm,hsub'⟩ := List.subperm_iff.mp (List.subperm_of_subset hJ hs)
  have hdv : J.prod ∣ A.prod := by rw [← hperm.prod_eq]; exact hsub'.prod_dvd_prod
  have hmn := Nat.mul_le_mul_left q (Nat.le_of_dvd hamp hdv)
  have hlog := log_le_log (Nat.cast_pos.mpr hj : (0:ℝ) < ↑(q*J.prod)) (Nat.cast_le.mpr hmn)
  obtain ⟨hcap,hcut⟩ := SignedReflection.Packets.FinitePrime.cutoff B.hn hj hi ht (hlog.trans hfe) hl hk
  apply (B.slice G hR hJ hjs hact hcap).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add _ le_rfl
  exact mul_le_mul_of_nonneg_left (by linarith only [hlog,hfe,ht,hr,hl]) het

theorem plain (G : GRH)
    (hL : 21 ≤ log N) (hu : log N ≤ 43) (hz : z ≤ 240) (hn : 0 < N) :
    Uniform N 1 1 z 0.542 := by
  refine ⟨by norm_num,?_⟩
  intro d inst _ h he
  rw [one_mul] at h
  suffices hx :
    Band N d (starWeight N (starPrimes N z 1)) ((N:ℝ)/6)
      (√N * (eta * log d + 0.542)) by
    rw [show weights N 1 1 z = starWeight N (starPrimes N z 1) by ext n; simp [weights]]
    simpa using hx
  intro χ
  have hc := Nat.le_of_dvd (NeZero.pos d) χ.conductor_dvd_level
  have hf := (Nat.cast_le.mpr hc).trans h
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hlog := log_le_log (Nat.cast_pos.mpr (NeZero.pos χ.conductor) :
    (0:ℝ) < χ.conductor) (Nat.cast_le.mpr hc)
  rw [induced_star he]
  have hstar := G.quadratic_star_micro hL hu hz 1 (by simpa using Real.one_le_sqrt.mpr (show (1:ℝ) ≤ N by exact_mod_cast hn)) hf χ.primitiveCharacter_isPrimitive
  have hstar' : ‖starQ N (starPrimes N z 1) χ.primitiveCharacter -
      centerTerm N χ.conductor‖ ≤ √N * (eta * log d + 0.542) := by
    apply hstar.trans
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    unfold C eta delta
    split <;> linarith only [hlog]
  by_cases hh : χ = 1 <;>
    simpa [hh, centerTerm,delta,← DirichletCharacter.eq_one_iff_conductor_eq_one] using hstar'

end SpectralChen.Resolvent.Finite.Micro

end
end

/- SpectralChen.Transfer.GlobalResolventMicroMark -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets Real
variable {N b q : ℕ} {z : ℝ} {P : List ℕ}

theorem marked (g : GRH) (hl : 21 ≤ log N) (hu : log N ≤ 43) (hz : z ≤ 240)
    (hp : b.Prime) (hb : 13 ≤ b) (he : q=b ∨ q=b^2)
    (hN : N.Coprime q) : Uniform N q b z (-0.207) := by
  have hq : b ≤ q := by
    rcases he with h|h <;> rw [h]
    rw [sq]
    exact Nat.le_mul_of_pos_right _ hp.pos
  have : NeZero q := ⟨by omega⟩
  have hlq : 1 ≤ log q := by
    apply le_trans _ (log_le_log (by norm_num : (0:ℝ) < 13)
      (show 13 ≤ (q:ℝ) by exact_mod_cast hb.trans hq))
    rw [← exp_le_exp,exp_log (by norm_num)]
    linarith only [exp_one_lt_d9]
  refine ⟨by unfold eta; linarith only [hlq],?_⟩
  intro d hd hc hx hdel
  exact Mark.band_micro g hl hu hz hp hb he hc hN hx hdel

theorem marked_base (hn : 0 < N) (hl : 21 ≤ log N) (hz : z ≤ 240)
    (hd : P.Nodup) (hv : ∀ p, p ∈ P ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hp : b.Prime) (hb : z < (b:ℝ)) (he : q=b ∨ q=b^2)
    (hN : N.Coprime q) : Base N q b z P := by
  have hq : 0 < q := by rcases he with rfl|rfl <;> have := hp.pos <;> positivity
  refine ⟨hn,hl,hz,hd,hv,hq,hN,?_,?_,?_⟩
  · rcases he with rfl|rfl
    · exact dvd_refl _
    rw [sq]; exact dvd_mul_right _ _
  · intro p hpr hdiv
    apply (Nat.prime_dvd_prime_iff_eq hpr hp).mp
    rcases he with rfl|rfl
    · exact hdiv
    exact hpr.dvd_of_dvd_pow hdiv
  · intro p h
    obtain ⟨hpr,_,hu⟩ := (hv p).mp h
    have ht : p < b := by exact_mod_cast hu.trans_lt hb
    have hc := hp.coprime_iff_not_dvd.mpr
      (show ¬b ∣ p from fun hh => ht.not_ge (Nat.le_of_dvd hpr.pos hh))
    rcases he with rfl|rfl
    · exact hc
    exact hc.pow_left 2

theorem plain_base (hn : 0 < N) (hl : 21 ≤ log N) (hz : z ≤ 240)
    (hd : P.Nodup) (hv : ∀ p, p ∈ P ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z) :
    Base N 1 1 z P :=
  ⟨hn,hl,hz,hd,hv,Nat.one_pos,by simp,dvd_refl _,fun p hp h => (hp.not_dvd_one h).elim,
    fun p _ => by simp⟩

end SpectralChen.Resolvent.Finite.Micro

end
end

/- SpectralChen.Transfer.GlobalResolventMicroRates -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open Real Lanes
open SpectralChen.Intervals.Rows.Quadratic (eta)
variable {N q b k hi iz : ℕ} {I : List ℕ} {z t : ℝ} {mark : Bool}

theorem rounded (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a:ℝ)/b ≤ (ceilQuot a b:ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  have he : a ≤ ceilQuot a b*b := by
    unfold ceilQuot
    have := Nat.mod_add_div (a+(b-1)) b
    have := Nat.mod_lt (a+(b-1)) hb
    rw [mul_comm _ b]
    omega
  exact_mod_cast he

def shiftC (mark : Bool) : ℝ := if mark then -0.207 else 0.542

theorem fee_coeff (I : List ℕ) (mark : Bool) :
    6*1.00001*2^I.length*(eta*((if mark then 1 else 0) + (gate I:ℝ)/128) + shiftC mark) ≤
      ((primeFee mark I).a:ℝ)/S ∧
    6*1.00001*2^I.length*(eta*32) ≤ ((primeFee mark I).c:ℝ)/S := by
  have hs := scale_pos
  constructor
  · unfold primeFee
    simp only
    apply le_trans _ (div_le_div_of_nonneg_right (rounded _ (by decide)) hs.le)
    cases mark <;> norm_num [shiftC,eta] <;> field_simp <;> linarith
  · unfold primeFee
    simp only
    apply le_trans _ (div_le_div_of_nonneg_right (rounded _ (by decide)) hs.le)
    unfold eta
    push_cast
    exact le_of_eq (by field_simp; ring)

theorem fee_price (T : Table) (I : List ℕ) (k : ℕ) :
    raw I.length (shiftC T.mark) (T.H/32) (gate I/64) (k*(1/64)) ≤
      (primeFee T.mark I).amount T.m k := by
  have ht : T.H/(32:ℝ)/2 - k*(1/64) ≤ (if T.mark then (1:ℝ) else 0)+32*rem T.m k := by
    have h₁ : (T.m:ℝ) ≤ ((T.m-k:ℕ):ℝ) + k := by exact_mod_cast (show T.m ≤ T.m-k+k by omega)
    unfold rem
    unfold Table.m at *
    split <;> simp_all only [ite_true,ite_false,Bool.false_eq_true,not_true_eq_false]
    · have hh : (T.H:ℝ) ≤ ((T.H-64:ℕ):ℝ)+64 := by
        exact_mod_cast (show T.H ≤ T.H-64+64 by omega)
      linarith only [h₁,hh]
    · linarith only [h₁]
  have he : 0 ≤ eta := by unfold eta; norm_num
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht he)
      (show 0 ≤ (6:ℝ)*1.00001*2^I.length by positivity)
  obtain ⟨ha,hc⟩ := fee_coeff I T.mark
  have hm := mul_le_mul_of_nonneg_right hc (show 0 ≤ rem T.m k by unfold rem; positivity)
  have hb : (6:ℝ)*1.00001*2^I.length*
        (eta*(T.H/32/2-k*(1/64)+(gate I:ℝ)/64/2)+shiftC T.mark) ≤
      ((primeFee T.mark I).a:ℝ)/S + (primeFee T.mark I).c/(S:ℝ)*rem T.m k := by
    linarith only [ha,hm,hh]
  unfold raw Fee.amount
  rw [show -(k*(1/(64:ℝ))) = -(k:ℝ)/64 by ring]
  apply (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans
  have h0 : (primeFee T.mark I).b = 0 := rfl
  have h1 : (primeFee T.mark I).d = 0 := rfl
  have h2 : (primeFee T.mark I).e = 0 := rfl
  have h3 : (primeFee T.mark I).f = 0 := rfl
  simp only [h0,h1,h2,h3,Nat.cast_zero]
  exact le_of_eq (by ring)

end SpectralChen.Resolvent.Finite.Micro

end
end

/- SpectralChen.Transfer.GlobalResolventMicroReading -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open Real Lanes SignedReflection.Targets
open SpectralChen.Intervals.Rows (B)
open SpectralChen.Intervals.Rows.Quadratic (starred)
variable {N q b k hi iz : ℕ} {I J : List ℕ} {z t : ℝ} {mark : Bool} {T : Table}

theorem Table.gate_le (h : T.check = true) (he : T.primes = J ++ I)
    (hl : I.length ≤ 8) (hp : 0 < I.prod) : log I.prod ≤ (gate I:ℝ)/64 := by
  have hh := (Table.checked h).2.2.1
  rw [he] at hh
  have hI : T.valid I = true := by
    clear * - hh
    induction J with
    | nil => exact hh
    | cons p J ih =>
      simp only [List.cons_append,Table.valid,Bool.and_eq_true] at hh
      exact ih hh.1.1.1
  have hg : T.checkOffer I = true := by
    cases I with
    | nil => exact hI
    | cons p I =>
      simp only [Table.valid,Bool.and_eq_true] at hI
      exact hI.2
  rw [Table.checkOffer,ite_eq_left hl,Bool.and_eq_true] at hg
  simpa using log_bound (a:=gate I) hp (by decide : 0 < 64) (of_decide_eq_true hg.2)

theorem height (hm : 25 ∣ hi) :
    ((ordinary hi iz mark).H:ℝ)/32 = (hi:ℝ)/400 := by
  have h₁ : ((ordinary hi iz mark).H:ℝ) * 25 = (hi:ℝ)*2 := by
    exact_mod_cast Nat.div_mul_cancel (dvd_mul_of_dvd_left hm 2)
  linarith

theorem seed_ordinary :
    val (ordinary hi iz mark).seed = 2*(((ordinary hi iz mark).H:ℝ)/32) := by
  norm_num [Table.seed,ordinary,val,S]
  <;> ring

theorem ordinary_ready (h : (ordinary hi iz mark).check = true)
    (hm : 25 ∣ hi) (ht : t ≤ log N/2) (hr : log N ≤ (hi:ℝ)/400)
    (U : Base N q b z (ordinary hi iz mark).primes)
    (G : Uniform N q b z (shiftC mark))
    (hv : 3 ≤ 21*v (ordinary hi iz mark).primes) :
    Ready (ordinary hi iz mark) (data N z q (ordinary hi iz mark).primes) 1 1.001 t := by
  let T := ordinary hi iz mark
  have ho : ∀ p ∈ T.primes, 3 ≤ p := fun p hp => ((U.cover p).mp hp).2.1
  have hV := (prob_range (N:=N) U.nodup ho).2.2
  have hmin := hv.trans (mul_le_mul_of_nonneg_right U.low hV.le)
  have hz : log N ≤ (T.H:ℝ)/32 := by rw [height hm]; exact hr
  have hlat := finite_prime_cap U.hn U.positive (by linarith only [U.low]) U.nodup U.cover U.clear hmin
  refine ⟨h,by norm_num,ht.trans (by linarith only [hz]),ho,hlat.cap_bound,by norm_num,
    ?_,?_,?_⟩
  · norm_num [Table.capInt,ordinary,val,ceilQuot,S]
  · rw [seed_ordinary]
    exact prime_seed hlat hz
  · intro J I A k he ha hfit hl hk
    have hs : I ⊆ T.primes := by rw [he]; exact List.subset_append_right _ _
    have hg := Table.gate_le h he hl (list_primes_pos (U.arith hs).1)
    have hki : (gate I:ℝ)/64 ≤ k*(1/(64:ℝ)) := by
      rw [←div_eq_mul_one_div]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (by norm_num)
    exact (U.price G he ha ht hz hg hki hfit).trans (fee_price T I k)

theorem marked_reading (g : GRH) (hn : 4 ≤ N) (he : Even N)
    (hl : 21 ≤ log N) (hu : log N ≤ 43)
    (hz : 40 ≤ iz) (hz' : iz ≤ 69) (hm : 25 ∣ hi) (hr : log N ≤ (hi:ℝ)/400)
    (hp : b.Prime) (hb : exp (iz/16) < (b:ℝ)) (hq : q=b ∨ q=b^2)
    (hN : N.Coprime q) (h : (ordinary hi iz true).check = true)
    (hk : k*(1/(64:ℝ)) ≤ log N/2 - log q) :
    let T := ordinary hi iz true
    starred N (exp (iz/16)) q ≤ B .first N (exp (iz/16)) *
      (1+(view T.n 1.001 T.initial k).1)/q.totient := by
  obtain ⟨h₀,h₁,hd,hv,hV⟩ := segment_ok hz hz'
  have h₃ : 13 ≤ b := by
    have : 12 < b := by exact_mod_cast h₀.trans_lt hb
    omega
  have hb' := marked_base (by omega : 0 < N) hl h₁ hd hv hp hb hq hN
  have hm' := marked g hl hu h₁ hp h₃ hq hN
  have hc := (ordinary_ready h hm le_rfl hr hb' hm' hV).covers
  exact (prime_reading hn he hb'.positive hd hv hc hk).2

theorem plain_reading (g : GRH) (hn : 4 ≤ N) (he : Even N)
    (hl : 21 ≤ log N) (hu : log N ≤ 43)
    (hz : 40 ≤ iz) (hz' : iz ≤ 69) (hm : 25 ∣ hi) (hr : log N ≤ (hi:ℝ)/400)
    (h : (ordinary hi iz false).check = true)
    (hk : k*(1/(64:ℝ)) ≤ log N/2) :
    let T := ordinary hi iz false
    B .first N (exp (iz/16)) * (1-(view T.n 1.001 T.initial k).2) ≤
      starred N (exp (iz/16)) 1 := by
  obtain ⟨h₀,h₁,hd,hv,hV⟩ := segment_ok hz hz'
  have hb' := plain_base (by omega : 0 < N) hl h₁ hd hv
  have hm' := plain g hl hu h₁ (by omega)
  have hc := (ordinary_ready h hm le_rfl hr hb' hm' hV).covers
  simpa using (prime_reading (k:=k) hn he hb'.positive hd hv hc (by simpa using hk)).1

end SpectralChen.Resolvent.Finite.Micro

end
end

/- SpectralChen.Transfer.GlobalResolventMicroInput -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell (prod)
open Real Finset SignedStep
open Middle (other other_coprime sample_three three_residue three_reference)

def reflectedRef (c : Cell) (N : ℕ) (P : List ℕ) : Average :=
  ∑ a ∈ c.sample N, (c.density N a / ((N:ℝ)/6)) • conditional P (prod a)

def reflectedSample (c : Cell) (N : ℕ) (P : List ℕ) (key C : ℝ) : Sample :=
  ⟨N,1,true,key,C,reflection c N,reflectedRef c N P,P⟩

theorem reflected_trace {c : Cell} {N : ℕ} {P J : List ℕ}
    (hP : P.Nodup) (hnd : J.Nodup) (hJ : J ⊆ P)
    (hp : ∀ p ∈ J, Nat.Prime p) (ha : ∀ p ∈ J, ¬p ∣ N) :
    (reflection c N - reflectedRef c N P) (bits N J) =
      (c.L N (Cell.residue N J.prod) - c.L N (Cell.reference J.prod)) / ((N:ℝ)/6) := by
  rw [LinearMap.sub_apply,reflection_eq,sub_div]
  simp only [reflectedRef,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Cell.L,trace_residue hnd hp ha,conditional_hits hP hnd hJ hp ha,
    div_mul_eq_mul_div,Finset.sum_div]

variable {c : Cell} {N : ℕ} {P I J : List ℕ}
theorem three_trace (hz : 3 ≤ c.z) (hy : c.Z ≤ c.Y-c.h)
    (hP : P.Nodup) (hnd : (3::J).Nodup) (hJ : 3::J ⊆ P)
    (hp : ∀ p ∈ 3::J, Nat.Prime p) (ha : ∀ p ∈ 3::J, ¬p ∣ N) :
    restrictBy (reflection c N - reflectedRef c N P) (prefixMask N [3]) (bits N J) =
      (c.L N (Cell.residue (other N J.prod) (3*J.prod)) -
        c.L N (Cell.reference (3*J.prod))) / ((N:ℝ)/6) := by
  have hd := head_coprime Nat.prime_three (List.nodup_cons.mp hnd).1
    (fun p hm => hp p (List.mem_cons_of_mem 3 hm))
  have hsub : J ⊆ 3::J := fun _ h => List.mem_cons_of_mem _ h
  have he : (fun ω => prefixMask N [3] ω * bits N J ω) = bits N J - bits N (3::J) := by
    funext ω
    simp only [prefixMask,extend,bits,List.map_cons,List.prod_cons,Pi.sub_apply]
    ring
  rw [restrictBy_apply,he,map_sub,reflected_trace hP (List.nodup_cons.mp hnd).2
    (List.Subset.trans hsub hJ) (fun p hm => hp p (hsub hm)) (fun p hm => ha p (hsub hm)),
    reflected_trace hP hnd hJ hp ha, List.prod_cons,← sub_div]
  congr 1
  simp only [Cell.L,← sum_sub_distrib]
  refine sum_congr rfl fun a h => ?_
  have hu := sample_three hz hy h
  rw [← three_residue (ha 3 List.mem_cons_self) hd hu]
  linarith only [congrArg (fun x : ℝ => c.density N a * x) (three_reference hd hu)]

theorem reflection_mixed {M : ℝ} (hN : 0 < N) (hz : 2 ≤ c.z) (ha : c.Z ≤ c.Y-c.h)
    (hb : 0.125 ≤ M) (hd : J.Nodup)
    (hp : ∀ p ∈ J, Nat.Prime p) (hact : ∀ p ∈ J, ¬p ∣ N) (ho : ∀ p ∈ J, 3 ≤ p)
    (I : List ℕ) :
    0 ≤ reflection c N (joint N I J) ∧
    reflection c N (joint N I J) ≤ 18*c.b * M * (J.map g).prod := by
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

structure Input (c : Cell) (N : ℕ) (P : List ℕ) (C M : ℝ) : Prop where
  positive : 0 < N
  large : 1 ≤ log N
  height : c.b ≤ 1.05 * log N
  lower : 0.125 ≤ M
  cutoff : 2 ≤ c.z
  support : c.Z ≤ c.Y - c.h
  nodup : P.Nodup
  primes : ∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p
  min : 3.6 ≤ log N * v P
  scale : 1 ≤ C
  mass : c.L N (fun _ => 1) ≤ M * ((N:ℝ)/6)
  survival : ∀ a ∈ c.sample N, prod a < N →
    prob (N * prod a) P ≤ C * v P

namespace Input
variable {c : Cell} {N : ℕ} {P I J A : List ℕ} {C M key : ℝ}
    (h : Input c N P C M)
include h

theorem reference_bound {B : ℝ} (hB : 0 ≤ B)
    (he : P = J ++ I) (ha : A.Sublist J)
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

theorem reference_main (he : P = J ++ I) (ha : A.Sublist J) :
    reflectedRef c N P (joint N I A) ≤ C * v I * M * (A.map g).prod := by
  have hf := he
  have hd := h.nodup
  have hp := h.primes
  have hv : 0 < v P := (prob_range (N:=N) hd (fun p hm => (hp p hm).2)).2.2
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
    Lattice (reflectedSample c N P key C) (M/0.2814) 1.015 (18*c.b) P := by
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
    linarith only [mul_le_mul_of_nonneg_right h.min hl'.le,h.height,hl']
  · intro J I A he ha hact
    rw [hu]
    have hs' := ha.trans (show J.Sublist P by rw [he]; exact List.sublist_append_left _ _)
    exact reflection_mixed h.positive h.cutoff h.support h.lower (h.nodup.sublist hs')
      (fun p hm => (hp p (hs'.subset hm)).1) hact (fun p hm => (hp p (hs'.subset hm)).2) I
  · intro J I A he ha _
    rw [hu]
    have hi : I.Sublist P := by rw [he]; exact List.sublist_append_right _ _
    have hr := h.reference_bound zero_le_one he ha
      (fun _ _ _ => (prob_range (h.nodup.sublist hi)
        (fun p hm => (hp p (hi.subset hm)).2)).2.1)
    rw [one_mul] at hr
    exact ⟨hr.1,hr.2,h.reference_main he ha⟩

theorem product_seed {r t h' : ℝ} (hr : c.b ≤ r) :
    Covers (reflectedSample c N P key C) (M/0.2814) t h' P []
      (fun _ => (20*r,1.015)) := by
  have hc := h.finite_product_cap (key:=key)
  apply hc.seed
  have hu := (lam_small hc.large 1).2.1
  linarith only [hr,c.bpos,mul_le_mul_of_nonneg_right hu c.bpos.le]

variable {t w : ℝ} {U : Bounds} {k : ℕ}
theorem reflected_reading
    (hc : Covers (reflectedSample c N P key C) (M/0.2814) t w [] P U)
    (hk : k*w ≤ t) :
    reflection c N (prefixMask N P) ≤ C*v P*M*(1+(U k).1) := by
  have hv : 0 < v P := (prob_range (N:=N) h.nodup
    (fun p hm => (h.primes p hm).2)).2.2
  have hm : 0 < M := by linarith only [h.lower]
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one h.scale
  have hp := (hc [] (by simp) (by simp) k (by
    simpa [Fits,Sample.logProduct,reflectedSample] using hk)).1
  have ha := h.reference_main (I:=P) (J:=[]) (A:=[]) (by simp) (by simp)
  have he : joint N P [] = prefixMask N P := by
    funext ω; simp [joint,bits]
  rw [he,List.map_nil,List.prod_nil,mul_one] at ha
  have hf : (reflectedSample c N P key C).factor [] = 1 / (C * 0.2814) := by
    change (↑(Nat.totient 1):ℝ) / (C * 0.2814) * 1 = _
    simp
  simp only [value,E,SignedStep.measure,hf,packet,mul_one,LinearMap.sub_apply] at hp
  change 1 / (C*0.2814) * (reflection c N (prefixMask N P) -
    reflectedRef c N P (prefixMask N P)) / (v P*(M/0.2814)) ≤ _ at hp
  field_simp at hp
  linarith only [ha,hp]

end Input
end SpectralChen.Resolvent.Finite.Micro

end
end

/- SpectralChen.Transfer.GlobalResolventMicroExpand -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open SignedStep Real
open SpectralChen.Intervals.Rows.Ordered

def expand (F : ℕ → ℝ) : List ℕ → ℕ → ℝ
  | [],d => F d
  | p::I,d => expand F I d + expand F I (p*d)

def bundle (F : ℕ → ℕ → ℝ) (I : List ℕ) (d a : ℕ) := expand (fun j => F j a) I d

variable {I J P A K : List ℕ} {N d : ℕ} {Δ : Average} {F : ℕ → ℕ → ℝ}

theorem bundle_cost (h : ∀ i, ModulusCost (F i)) (I : List ℕ) (d : ℕ) :
    ModulusCost (bundle F I d) := by
  induction I generalizing d with
  | nil => exact h d
  | cons p I ih =>
    exact ⟨fun a => add_nonneg ((ih d).pos a) ((ih (p*d)).pos a),
      fun q a hq => add_le_add ((ih d).down q a hq) ((ih (p*d)).down q a hq),
      fun q a hq => by
        change g q * (_+_) ≤ _+_
        rw [mul_add]
        exact add_le_add ((ih d).up q a hq) ((ih (p*d)).up q a hq)⟩

theorem expand_mask {f : ℕ → ℝ} (I : List ℕ) (d : ℕ) (J : List ℕ)
    (h : ∀ L, L.Nodup → L ⊆ I → |Δ (bits N (L ++ J))| ≤ f (L.prod*d))
    (hd : I.Nodup) :
    |Δ (fun ω => prefixMask N I ω * bits N J ω)| ≤ expand f I d := by
  induction I generalizing d J with
  | nil => simpa [expand,prefixMask] using h [] (by simp) (by simp)
  | cons p I ih =>
    obtain ⟨hn,hi⟩ := List.nodup_cons.mp hd
    have h₀ := ih d J (fun L hl hs => h L hl (fun _ hm => List.mem_cons_of_mem _ (hs hm))) hi
    have h₁ := ih (p*d) (p::J) (by
      intro L hl hs
      have hh := h (L++[p]) (by
        apply List.nodup_append.mpr
        exact ⟨hl,by simp,fun x hx y hy he => hn (by
          have : x = p := he.trans (List.mem_singleton.mp hy)
          exact this ▸ hs hx)⟩) (by
        intro x hx
        rcases List.mem_append.mp hx with hm|hm
        · exact List.mem_cons_of_mem _ (hs hm)
        · simp [List.mem_singleton.mp hm])
      simpa [List.prod_append,mul_assoc] using hh) hi
    have he : (fun ω => prefixMask N (p::I) ω * bits N J ω) =
        (fun ω => prefixMask N I ω * bits N J ω) -
        (fun ω => prefixMask N I ω * bits N (p::J) ω) := by
      funext ω
      simp only [Pi.sub_apply,prefixMask,extend,bits,List.map_cons,List.prod_cons]
      ring
    rw [he,map_sub,expand]
    exact (abs_sub _ _).trans (add_le_add h₀ h₁)

theorem expand_product (hd : I.Nodup) (hf : ∀ i, ModulusCost (F i))
    (h : ∀ L J, L.Nodup → L ⊆ I → J.Nodup → J ⊆ A →
      (∀ p ∈ L ++ J, ¬ p ∣ N) → |Δ (bits N (L++J))| ≤ F (L.prod*d) J.prod) :
    ProductBound N (restrictBy Δ (prefixMask N I)) A (bundle F I d) := by
  intro J hj hs hact
  rw [restrictBy_apply,bundle]
  apply expand_mask _ _ _ _ hd
  intro L hl hs'
  by_cases ha : ∀ p ∈ L ++ J, ¬ p ∣ N
  · exact h L J hl hs' hj hs ha
  push Not at ha
  obtain ⟨p,hp,hv⟩ := ha
  have he : bits N (L++J) = 0 := by
    funext ω
    exact List.prod_eq_zero (List.mem_map.mpr ⟨p,hp,ite_eq_left hv⟩)
  rw [he,map_zero,abs_zero]
  exact (hf _).pos _

theorem expand_le {f g : ℕ → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ j, 0 < j → a*f j ≤ b*g j) (hd : 0 < d) (ho : ∀ p ∈ I, 0 < p) :
    a*expand f I d ≤ b*expand g I d := by
  induction I generalizing d with
  | nil => exact h d hd
  | cons p I ih =>
    have ho' : ∀ q ∈ I, 0 < q := fun q hm => ho q (List.mem_cons_of_mem _ hm)
    rw [expand,expand,mul_add,mul_add]
    exact add_le_add (ih hd ho') (ih (Nat.mul_pos (ho _ List.mem_cons_self) hd) ho')

end SpectralChen.Resolvent.Finite.Micro

end
end

/- SpectralChen.Transfer.GlobalResolventMicroCost -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals SmoothingLimit
open Real Finset

structure Tariff where
  H : ℝ
  B : ℝ
  J : ℝ
  S : ℝ
  W : ℝ

structure Tariff.Nonneg (R : Tariff) : Prop where
  height : 0 ≤ R.H
  base : 0 ≤ R.B
  slope : 0 ≤ R.J
  short : 0 ≤ R.S
  spacing : 0 ≤ R.W

namespace Tariff
variable {R : Tariff} {c : Cell} {N i d : ℕ} {u C : ℝ}

def moment (R : Tariff) (u : ℝ) := Moment.price (R.B+R.J*u) R.J

def kernel (R : Tariff) (c : Cell) (N : ℕ) (u : ℝ) (i d : ℕ) :=
  (3*R.H/(2*√(N:ℝ))) * R.moment (u+log i) * (√R.S + √(R.W*exp (c.b-2*c.Y)/i/d))

theorem Nonneg.positive (h : R.Nonneg) (hu : 0 ≤ u) : 0 ≤ R.moment u := by
  have := h.slope
  have := h.base
  unfold moment Moment.price
  positivity

theorem Nonneg.mono {x y : ℝ} (h : R.Nonneg) (hx : 0 ≤ x) (hy : x ≤ y) :
    R.moment x ≤ R.moment y := by
  have h₁ := add_nonneg h.base (mul_nonneg h.slope hx)
  have h₂ := add_le_add_right (mul_le_mul_of_nonneg_left hy h.slope) R.B
  have he := pow_le_pow_left₀ h₁ h₂ 2
  unfold moment Moment.price
  linarith only [he,mul_le_mul_of_nonneg_right h₂ h.slope]

theorem Nonneg.cost (h : R.Nonneg) (c : Cell) (N i : ℕ) (hu : 0 ≤ u) :
    ModulusCost (R.kernel c N u i) := by
  have hp := h.positive (add_nonneg hu (log_natCast_nonneg i))
  have hH := h.height
  have hb : 0 ≤ 3*R.H / (2*√(N:ℝ)) * R.moment (u+log i) := by positivity
  let V := R.W*exp (c.b-2*c.Y)/i
  have hW := h.spacing
  have hV : 0 ≤ V := div_nonneg (mul_nonneg h.spacing (exp_pos _).le) (Nat.cast_nonneg i)
  have hr (p d : ℕ) : √(R.W*exp (c.b-2*c.Y)/i/(↑(p*d:ℕ):ℝ)) =
      √(R.W*exp (c.b-2*c.Y)/i/d) / √p := by
    have he : R.W*exp (c.b-2*c.Y)/i/(↑(p*d:ℕ):ℝ) = (R.W*exp (c.b-2*c.Y)/i/d)/p := by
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
    have hg := mul_le_mul_of_nonneg_right (pay_root hp) (sqrt_nonneg (R.W*exp (c.b-2*c.Y)/i/d))
    rw [one_div,inv_mul_eq_div] at hg
    linarith only [hg,mul_le_mul_of_nonneg_right (g_pos hp).2.le (sqrt_nonneg R.S)]

theorem Nonneg.triple (h : R.Nonneg) (c : Cell) (N d : ℕ) (hu : 0 ≤ u)
    (hi : 0 < i) : R.kernel c N u i d ≤ 2*R.kernel c N u (i*3) d := by
  have hlog : log i ≤ log ((i*3:ℕ):ℝ) :=
    log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (by decide)))
  have hx := add_nonneg hu (log_natCast_nonneg i)
  have hm := h.mono hx (add_le_add_right hlog u)
  have hj := h.positive hx
  have hH := h.height
  have hW := h.spacing
  have hs : √(R.W*exp (c.b-2*c.Y)/i/d) ≤ 2*√(R.W*exp (c.b-2*c.Y)/↑(i*3:ℕ)/d) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
    refine ⟨by positivity,?_⟩
    have hpos : 0 ≤ R.W*exp (c.b-2*c.Y)/i/d := by positivity
    rw [show R.W*exp (c.b-2*c.Y)/(i*3)/d = R.W*exp (c.b-2*c.Y)/i/d/3 by ring]
    linarith
  unfold kernel
  rw [mul_left_comm (2:ℝ) (_ * _) (_ + _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hm (by positivity))
    (by linarith only [hs,sqrt_nonneg R.S]) (by positivity)
    (mul_nonneg (by positivity) (hj.trans hm))

theorem Nonneg.T9 {r : ℕ} (h : R.Nonneg) (hn : 0 < N) (hz : 2 ≤ c.z)
    (hY : c.Z ≤ c.Y-c.h) (hd : i*d ∣ Cell.P c.z) (hc : r.Coprime (i*d))
    (ht : c.T5 (i*d) R.J R.B) (hS : Fourier.mass (c.short N) ≤ R.S)
    (hH : c.b ≤ R.H) (hi : 0 < i) (hd' : 0 < d) (hu : log d ≤ u)
    (hsp : Fourier.spacing (c.short N) c.Q ≤ R.W*exp (c.b-2*c.Y)) :
    |c.L N (Cell.residue r (i*d)) - c.L N (Cell.reference (i*d))| / ((N:ℝ)/6) ≤
      R.kernel c N u i d := by
  have hN : 0 < (N:ℝ) := by positivity
  have hS' := h.short
  have hb := c.bpos
  have hH' := h.height
  have hW := h.spacing
  have hm := c.T8_T9_target hn hz hz (exp_le_exp.mpr hY) hd hc h.slope h.base ht
  have he : log ((i*d:ℕ):ℝ) ≤ u + log i := by
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    linarith only [hu]
  have hmo := h.mono (log_natCast_nonneg (i*d)) he
  have hcost : c.cost N (i*d) ≤ √R.S + √(R.W*exp (c.b-2*c.Y)/i/d) := by
    have ha := add_le_add hS (div_le_div_of_nonneg_right hsp
      (by positivity : (0:ℝ) ≤ ↑(i*d:ℕ)))
    refine Real.sqrt_le_iff.mpr ⟨by positivity,ha.trans ?_⟩
    rw [add_sq,Real.sq_sqrt hS',Real.sq_sqrt (by positivity),Nat.cast_mul,← div_div]
    linarith only [show 0 ≤ 2 * √R.S * √(R.W*exp (c.b-2*c.Y)/i/d) by positivity]
  apply (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ (N:ℝ)/6)).trans
  trans (3*c.b/(2*√(N:ℝ))) * R.moment (log ((i*d:ℕ):ℝ)) * c.cost N (i*d)
  · apply le_of_eq
    have hs' := sqrt_pos.mpr hN
    unfold moment
    field_simp
    rw [Real.sq_sqrt hN.le]
    ring
  have h₁ : 0 ≤ c.cost N (i*d) := Real.sqrt_nonneg _
  have h₂ := h.positive (log_natCast_nonneg (i*d))
  have h₃ := h₂.trans hmo
  exact mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hH (by norm_num)) (by positivity)) hmo h₂ (by positivity))
    hcost h₁ (by positivity)

end Tariff
end SpectralChen.Resolvent.Finite.Micro

end
end

/- SpectralChen.Transfer.GlobalResolventMicroMeasured -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open Real Finset SignedStep
open SpectralChen.Intervals SmoothingLimit Rows.Ordered
open Middle (other other_coprime mask_split)

structure Prices (R : Tariff) (c : Cell) (N : ℕ) (P : List ℕ) (C : ℝ) : Prop where
  nonneg : R.Nonneg
  large : 21 ≤ log N
  height : c.b ≤ R.H
  range : ∀ p ∈ P, (p:ℝ) ≤ c.z
  short : Fourier.mass (c.short N) ≤ R.S
  long : ∀ d : ℕ, c.T5 d R.J R.B
  spacing : Fourier.spacing (c.short N) c.Q ≤ R.W*exp (c.b-2*c.Y)
  three : 3 ≤ c.z
  even : 3 ∣ N → 2 ≤ C

def scaled (R : Tariff) (c : Cell) (N : ℕ) (u C : ℝ) (i d : ℕ) :=
  C * R.kernel c N u i d

theorem scale_cost {F : ℕ → ℝ} {C : ℝ} (hf : ModulusCost F) (hc : 0 ≤ C) :
    ModulusCost (fun d => C*F d) := by
  refine ⟨fun d => mul_nonneg hc (hf.pos d),
    fun p d hp => mul_le_mul_of_nonneg_left (hf.down p d hp) hc,?_⟩
  intro p d hp
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf.up p d hp) hc

namespace Input
variable {R : Tariff} {c : Cell} {N : ℕ} {P I J A K L X : List ℕ} {u C M : ℝ}
    (h : Input c N P C M) (r : Prices R c N P C)
include h r

theorem direct (hl : (L++X).Nodup) (hs : L++X ⊆ P)
    {a : ℕ} (hc : a.Coprime (L.prod*X.prod)) (hx : log X.prod ≤ u) :
    |c.L N (Cell.residue a (L.prod*X.prod)) - c.L N (Cell.reference (L.prod*X.prod))| /
      ((N:ℝ)/6) ≤ R.kernel c N u L.prod X.prod := by
  have hp := fun p hm => (h.primes p (hs hm)).1
  have hdiv : L.prod*X.prod ∣ Cell.P c.z := by
    have e : (L ++ X).prod = ∏ p ∈ (L++X).toFinset, p := by
      generalize L ++ X = Y at *
      clear * - hl
      induction Y with
      | nil => simp
      | cons p Y ih =>
        obtain ⟨hn,hd⟩ := List.nodup_cons.mp hl
        rw [List.prod_cons,List.toFinset_cons,prod_insert (by simpa using hn),ih hd]
    rw [← List.prod_append,e]
    apply prod_dvd_prod_of_subset _ _ (fun t : ℕ => t)
    intro p hp'
    have hm := hs (List.mem_toFinset.mp hp')
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (r.range p hm))),
      h.primes p hm⟩
  exact r.nonneg.T9 h.positive h.cutoff h.support hdiv hc (r.long _) r.short r.height
    (list_primes_pos fun p hm => hp p (List.mem_append_left _ hm))
    (list_primes_pos fun p hm => hp p (List.mem_append_right _ hm)) hx r.spacing

theorem measured (he : P = J ++ (I ++ K)) (ha : A.Sublist J)
    (hu : log A.prod ≤ u) (hk : K = [] ∨ K = [3])
    (hl : L.Nodup) (hL : L ⊆ I) (hx : X.Nodup) (hX : X ⊆ A)
    (hact : ∀ p ∈ L ++ X, ¬p ∣ N) :
    |restrictBy (reflection c N - reflectedRef c N P) (prefixMask N K) (bits N (L++X))| ≤
      scaled R c N u C (L.prod*K.prod) X.prod := by
  have hs : (A ++ I ++ K).Sublist P := by
    rw [he,List.append_assoc]
    exact ha.append (List.Sublist.refl _)
  have hsub : L++X ⊆ A++I := by
    intro p hm
    rcases List.mem_append.mp hm with hm|hm
    · exact List.mem_append_right _ (hL hm)
    exact List.mem_append_left _ (hX hm)
  have hsub' : L++X ⊆ P := fun _ hm => hs.subset (List.mem_append_left _ (hsub hm))
  have hp := fun p hm => (h.primes p (hsub' hm)).1
  have hpos := list_primes_pos (J:=L) fun p hm => hp p (List.mem_append_left _ hm)
  have hnd := h.nodup.sublist hs
  have hd : (L++X).Nodup := by
    refine List.nodup_append.mpr ⟨hl,hx,?_⟩
    intro p hm q hq heq
    exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2 q (hX hq) p (hL hm) heq.symm
  have hc : N.Coprime (L++X).prod := list_coprime fun p hm =>
    ((hp p hm).coprime_iff_not_dvd.mpr (hact p hm)).symm
  have hxu : log X.prod ≤ u := by
    obtain ⟨Y,hy,hs'⟩ := List.subperm_iff.mp (List.subperm_of_subset hx hX)
    have hdiv : X.prod ∣ A.prod := by rw [←hy.prod_eq]; exact hs'.prod_dvd_prod
    have ha' := list_primes_pos (J:=A) fun p hm =>
      (h.primes p (hs.subset (List.mem_append_left _ (List.mem_append_left _ hm)))).1
    have hx' := list_primes_pos (J:=X) fun p hm => hp p (List.mem_append_right _ hm)
    exact (log_le_log (Nat.cast_pos.mpr hx') (Nat.cast_le.mpr (Nat.le_of_dvd ha' hdiv))).trans hu
  have h₀ : |(reflection c N - reflectedRef c N P) (bits N (L++X))| ≤
      R.kernel c N u L.prod X.prod := by
    rw [reflected_trace h.nodup hd hsub' hp hact,abs_div,
      abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/6),List.prod_append]
    exact h.direct r hd hsub' (by rwa [List.prod_append] at hc) hxu
  have hu' := (log_natCast_nonneg _).trans hu
  have hnn := r.nonneg.cost c N (L.prod*K.prod) hu'
  rw [scaled]
  rcases hk with rfl|rfl
  · simp only [List.prod_nil,mul_one,restrictBy_apply,prefixMask,one_mul]
    exact h₀.trans (le_mul_of_one_le_left ((abs_nonneg _).trans h₀) h.scale)
  by_cases h3 : 3 ∣ N
  · simp only [restrictBy_apply,prefixMask,extend,hit,ite_eq_left h3,sub_zero,one_mul,
      List.prod_cons,List.prod_nil,mul_one]
    exact h₀.trans ((r.nonneg.triple c N X.prod hu' hpos).trans (mul_le_mul_of_nonneg_right
      (r.even h3) ((r.nonneg.cost c N _ hu').pos _)))
  have h3' : 3 ∉ L++X :=
    fun hm => (List.nodup_append.mp hnd).2.2 3 (hsub hm) 3 (by simp) rfl
  have hc3 := head_coprime Nat.prime_three h3' hp
  have hs' : 3::(L++X) ⊆ P := by
    intro p hm
    rcases List.mem_cons.mp hm with rfl|hL
    · exact hs.subset (by simp)
    exact hsub' hL
  have hd' := List.nodup_cons.mpr ⟨h3',hd⟩
  have hot : ∀ p ∈ 3::(L++X), ¬p ∣ N := by
    intro p hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact h3
    exact hact p hm
  rw [three_trace r.three h.support h.nodup hd' hs' (fun p hm => (h.primes p (hs' hm)).1) hot,
    abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/6)]
  apply le_trans _ (le_mul_of_one_le_left (hnn.pos X.prod) h.scale)
  have ht := h.direct r (L:=3::L) (X:=X) hd' hs' (a:=other N (L++X).prod)
    (by rw [List.prod_cons,mul_assoc,←List.prod_append]; exact other_coprime h3 hc3 hc) hxu
  rw [List.prod_cons,mul_assoc,←List.prod_append] at ht
  simpa only [List.prod_cons,List.prod_nil,mul_one,mul_comm L.prod 3] using ht

end Input
end SpectralChen.Resolvent.Finite.Micro

end
end

/- SpectralChen.Transfer.GlobalResolventEntry -/
section
namespace SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09
open Lanes (val positive val_mono)

def groupIndex (r : Row) : ℕ :=
  if r.lo < 112*128 then 0 else if r.lo < 122*128 then 1 else
  if r.lo < 132*128 then 2 else if r.lo < 160*128 then 3 else
  if r.lo < 228*128 then 4 else if r.lo < 350*128 then 5 else
  if r.lo < 502*128 then 6 else if r.lo < 900*128 then 7 else
  if r.lo < 1600*128 then 8 else 9

def chkAux (r : Row) (z : OpeningGroup) :=
  decide (r.hi ≤ 128*z.H ∧ z.d = 256 ∧
    z.G + 2*r.hi ≤ r.lo+4*r.iy ∧ z.m ≤ r.m ∧ r.s ≤ z.W ∧
    106*128 ≤ r.lo ∧ r.hi ≤ 4600*128 ∧ 1264 ≤ r.iz ∧ 10*r.iz ≤ r.lo ∧
    32*r.hi ≤ 100*r.iy ∧ 2*(r.iy+r.iz) ≤ r.lo ∧ 0 < z.m ∧ 0 < z.K ∧
    (r.lo*z.K/256)*256 = r.lo*z.K ∧
    (r.iy*z.K/128)*128 = r.iy*z.K ∧
    (r.iz*z.K/128)*128 = r.iz*z.K)

def chk (r : Row) := (decide (groupIndex r < 10)) && chkAux r (s09Group (groupIndex r))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 65536 in
theorem checked_rows : rows.all chk = true := by decide +kernel

structure Entry (r : Row) (z : OpeningGroup) : Prop where
  hi : (r.hi:ℝ)/128 ≤ z.H
  gap : (z.G:ℝ)/z.d ≤ (r.lo:ℝ)/256 - (r.hi:ℝ)/128 + 2*((r.iy:ℝ)/128)
  lower : val z.m ≤ val r.m
  upper : val r.s ≤ val z.W
  low : 106 ≤ (r.lo:ℝ)/128
  max : (r.hi:ℝ)/128 ≤ 4600
  zmin : 9.875 ≤ (r.iz:ℝ)/128
  zmax : (r.iz:ℝ)/128 ≤ ((r.lo:ℝ)/128)/10
  ymin : 0.32*((r.hi:ℝ)/128) ≤ (r.iy:ℝ)/128
  sum : (r.iy:ℝ)/128+(r.iz:ℝ)/128 ≤ (r.lo:ℝ)/256
  hm : 0 < val z.m
  hk : 0 < z.K
  i_eq : (↑(r.lo*z.K/256:ℕ):ℝ)/z.K = (r.lo:ℝ)/256
  j_eq : (↑(r.iy*z.K/128:ℕ):ℝ)/z.K = (r.iy:ℝ)/128
  z_eq : (↑(r.iz*z.K/128:ℕ):ℝ)/z.K = (r.iz:ℝ)/128

theorem entry_of {r : Row} {z : OpeningGroup} (h : chkAux r z = true) : Entry r z := by
  unfold chkAux at h
  obtain ⟨hH,hd,hg,hm,hs,hl,hu,hz,hZ,hy,hY,h₀,hk,h₁,h₂,h₃⟩ := of_decide_eq_true h
  refine ⟨?_,?_,val_mono hm,val_mono hs,?_,?_,?_,?_,?_,?_,?_,hk,?_,?_,?_⟩
  · rw [div_le_iff₀ (by norm_num),mul_comm]
    exact_mod_cast hH
  · rw [hd,Nat.cast_ofNat]
    have ht : (z.G:ℝ) + 2*r.hi ≤ r.lo + 4*(r.iy:ℝ) := by exact_mod_cast hg
    change (z.G:ℝ)/256 ≤ _
    linarith only [ht]
  · rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast hl
  · rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast hu
  · have ht : (1264:ℝ) ≤ r.iz := by exact_mod_cast hz
    linarith only [ht]
  · have ht : 10*(r.iz:ℝ) ≤ r.lo := by exact_mod_cast hZ
    linarith only [ht]
  · have ht : 32*(r.hi:ℝ) ≤ 100*r.iy := by exact_mod_cast hy
    linarith only [ht]
  · have ht : 2*((r.iy:ℝ)+r.iz) ≤ r.lo := by exact_mod_cast hY
    linarith only [ht]
  · exact div_pos (Nat.cast_pos.mpr h₀) positive
  · rw [div_eq_div_iff (Nat.cast_pos.mpr hk).ne' (by norm_num)]
    exact_mod_cast h₁
  · rw [div_eq_div_iff (Nat.cast_pos.mpr hk).ne' (by norm_num)]
    exact_mod_cast h₂
  · rw [div_eq_div_iff (Nat.cast_pos.mpr hk).ne' (by norm_num)]
    exact_mod_cast h₃

theorem row_entry {r : Row} (hr : r ∈ rows) :
    groupIndex r < 10 ∧ Entry r (s09Group (groupIndex r)) := by
  have h := List.all_eq_true.mp checked_rows r hr
  unfold chk at h
  obtain ⟨hi,he⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨of_decide_eq_true hi,entry_of he⟩

end SpectralChen.Resolvent.Finite
end

/- Chen.Intervals.S09.S09Run -/
section
noncomputable section
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered.Grid (extra)

def depth (z : OpeningGroup) : ℕ :=
  if z.K = 32 then 4 else if z.K = 16 then 5 else 6
def lastPrime (z : OpeningGroup) := z.H*z.K/10
def lastProduct (z : OpeningGroup) := z.H*z.K*19/100
def applies (z : OpeningGroup) (r : Row) := decide (128*z.lo ≤ r.lo ∧ r.lo < 128*z.H)

namespace Row
variable (r : Row) (z : OpeningGroup)
def k := r.lo*z.K/256
def lower := r.iz*z.K/128
def upper := r.iy*z.K/128
def refl := r.lo*z.K*19/12800
def one := terminal z false (depth z) (r.lower z)
def three := terminal z true (depth z) (r.refl z)
def minus := fetch (r.one z).d (r.k z)
def plus := fetch (r.one z).u (r.k z-r.upper z)
def debit := charge z.K (r.one z).u (r.k z) (r.lower z) (r.upper z)
def tr := fetch (r.three z).u (r.k z)

def indices := decide (r.lower z ≤ lastPrime z ∧ r.refl z ≤ lastProduct z ∧
  r.lower z < r.upper z ∧ r.upper z ≤ r.k z ∧ r.k z < z.n ∧
  19*z.K ≤ r.refl z ∧ 0 < r.refl z ∧ r.hi ≤ r.iz+3*r.iy)

def check := r.indices z && pays (extra z.K (r.lower z)) &&
  pays (extra z.K (r.refl z)) && antiCheck z.n (r.one z) &&
  decide (r.plus z ≤ 3*S) &&
  fitsBudget (r.minus z) (r.debit z) (r.tr z) r.m r.iz z.K (r.refl z)

end Row

def verify (z : OpeningGroup) :=
  decide (z.K ∣ 32) && accept z false (depth z) (lastPrime z) &&
  accept z true (depth z) (lastProduct z) &&
  rows.all (fun r => !applies z r || r.check z)

def Verify (i : ℕ) := verify (s09Group i)

end SignedReflection.Reciprocal.S09
end
end
