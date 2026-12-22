import Conjectures.Goldbach.ZwsAllSpectral.High102P22

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Central-window estimates adapted from Zhe Wei, Higgsinos/goldbach,
c8c2428650c432de7b09617d66e92834a3c541fa and 703156dfeb188208565562c46b77f446c3f0462a,
Apache-2.0. Grouped proofs and compact interval witnesses. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite
open SignedStep
set_option maxHeartbeats 5000000 in
private theorem error_advance85 {g l a b a₀ b₀ C : ℝ}
    (hg : 0 ≤ g) (hg' : g ≤ 1/2) (hl : 0 ≤ l) (hl' : l ≤ 1/100)
    (hc : 0 ≤ C)
    (ha : |a-a₀| ≤ 1.675*l*(g*C)) (hb : |b-b₀| ≤ 1.675*l*C)
    (ha₀ : |a₀| ≤ g*C) (hb₀ : |b₀| ≤ C) :
    |(1+g*l)*a - g*l*b - a₀| ≤ 3.21*l*(g*C) := by
  have he : (1+g*l)*a - g*l*b - a₀ =
      (a-a₀) + (g*l*a - g*l*b) := by ring
  have ha' : |a| ≤ 1.675*l*(g*C)+g*C := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp ha,abs_le.mp ha₀]
  have hb' : |b| ≤ 1.675*l*C+C := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hb,abs_le.mp hb₀]
  have hsmall : 1.675*l*g + g + 1.675*l + 1 ≤ 1.535 := by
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
set_option maxHeartbeats 5000000 in
theorem all_error85 (h : HitsBound N F A C) (hc : 0 ≤ C)
    (hA : ∀ p ∈ A, 3 ≤ p) {l : ℕ → ℝ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ 1/100 ∧ l (i+1) = l i / 2) (i : ℕ) :
    |F (packet (hit N) g l i A) - F (bits N A)| ≤
      3.21*l i*(C*(A.map g).prod) := by
  cases A with
  | nil =>
    have he : packet (hit N) g l i [] = bits N [] := by
      funext ω; simp [packet,bits]
    rw [he,sub_self,abs_zero]
    simp only [List.map_nil,List.prod_nil,mul_one]
    have := (hl i).1
    positivity
  | cons p A =>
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
    have hp₀ := all_error90 h₀ hc ha hl (i+1)
    have hp₁ := all_error90 h₁ (mul_nonneg hg hc) ha hl (i+1)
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
    apply error_advance85 hg hg' (hl i).1 (hl i).2.1 (mul_nonneg hc hprod)
      (b₀ := F (bits N A)) (a := G (packet (hit N) g l (i+1) A))
    · rw [(hl i).2.2,mul_assoc (g p)] at hp₁
      linarith only [hp₁]
    · rw [(hl i).2.2] at hp₀
      linarith only [hp₀]
    · rw [←mul_assoc]
      exact h₁ A (List.Sublist.refl A)
    · exact h₀ A (List.Sublist.refl A)
end SpectralChen.Resolvent.Finite
namespace SignedReflection
namespace Packets.HalfLine
namespace TFlex
open SpectralChen.Intervals.Rows hiding Bounds Fits
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.SignedStep
open SpectralChen.Lanes (outerList view shift_time val antiCheck)
section
open SignedReflection.Packets.FinitePrime (Base)
open SignedReflection.Reciprocal.S09 (Row ordinaryReading)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open SignedReflection.Targets
open Real Finset
open scoped Classical
open SpectralChen.Intervals.Rows.Quadratic.Local
open TFinite (weight average data observe support lattice prime_reading tS tDebit t_active cost)
variable {t : ℝ} {J I A : List ℕ}
open ChenLoghat.Wide
open ChenLoghat.Wide.Mixed (trim poly W Source pass main alpha beta)
variable {rev : Bool}
namespace Perturbation
variable {D : Sample} {s cap k : ℝ} {R J I : List ℕ} (h : Lattice D s cap k R)
include h
set_option maxHeartbeats 5000000 in
theorem project85 (he : R = J ++ I) (ha : A.Sublist J) (hact : ∀ p ∈ A, ¬p ∣ D.N) :
    |E D I A - D.factor A * (D.μ (joint D.N I A) - D.μ₀ (joint D.N I A))| ≤
      3.21*D.lam 1*k*s ∧ D.factor A * D.μ₀ (joint D.N I A) ≤ v I * s := by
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
  obtain ⟨_,_,d⟩ := h.reference J I A he ha hact
  have hE := all_error85 hbound (mul_pos hk hu).le ho (lam_small h.large) 1
  let W := D.μ (joint D.N I A) - D.μ₀ (joint D.N I A)
  have hF : |E D I A - D.factor A * W| ≤ 3.21*D.lam 1*k*s := by
    unfold E SpectralChen.SignedStep.measure
    rw [←mul_sub,abs_mul,abs_of_nonneg hf]
    apply (mul_le_mul_of_nonneg_left hE hf).trans
    have hl := (lam_small h.large 1).1
    calc
      _ = (3.21*D.lam 1*k) * (D.factor A * (unitPrice D s * (A.map g).prod)) := by ring
      _ ≤ _ := by
        rw [hcancel]
        exact mul_le_mul_of_nonneg_left (div_le_self hs.le h.scale) (by positivity)
  refine ⟨hF,?_⟩
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left d hf
    _ = (D.C * v I) * (D.factor A * (unitPrice D s * (A.map g).prod)) := by ring
    _ = _ := by rw [hcancel]; field_simp
end Perturbation
set_option maxHeartbeats 5000000 in
theorem transfer_packet85 {D : Sample} {x fee cap κ : ℝ} {R : List ℕ}
    (h : Lattice D 1 cap κ R) (hs : 3.21*D.lam 1*κ ≤ 0.0003*v I)
    (hC : 1 ≤ D.C * D.M)
    (he : R = J ++ I) (ha : A.Sublist J) (hact : ∀ p ∈ A, ¬p ∣ D.N)
    (hp : ∀ p ∈ A, Nat.Prime p) (hv : 0 < v I) (hx : 0 ≤ x) (hf : 0 ≤ fee)
    (ht : ((D.Q*A.prod:ℕ):ℝ) / √D.N ≤ exp (-t))
    (hh : sg rev * ((D.μ - D.μ₀) (joint D.N I A)) ≤
      D.μ₀ (joint D.N I A) * x + D.C * D.M * v I * (6 / √D.N) * fee) :
    sg rev * value D 1 I A ≤ 0.0003 + x + 6 * fee * exp (-t) := by
  obtain ⟨h₁,h₂⟩ := Perturbation.project85 h he ha hact
  rw [mul_one] at h₁ h₂
  obtain ⟨hfn,hfc⟩ := factor_le D (by linarith only [hC]) hp
  have hu : D.factor A * (D.C * D.M) ≤ ((D.Q*A.prod:ℕ):ℝ) :=
    (le_div_iff₀ (by linarith only [hC])).mp hfc
  have hpkt : sg rev * (E D I A - D.factor A * (D.μ (joint D.N I A) - D.μ₀ (joint D.N I A))) ≤
      0.0003 * v I := by
    apply le_trans _ (h₁.trans hs)
    cases rev
    · simp only [sg,Bool.false_eq_true,ite_false,one_mul]; exact le_abs_self _
    · simp only [sg,ite_true,neg_one_mul]; exact neg_le_abs _
  have hz := ((div_le_div_of_nonneg_right hu (sqrt_nonneg (D.N:ℝ))).trans ht)
  have hf' := mul_le_mul_of_nonneg_left hz (show 0 ≤ 6 * v I * fee by positivity)
  have hx' := mul_le_mul_of_nonneg_right h₂ hx
  rw [LinearMap.sub_apply] at hh
  have h₃ := mul_le_mul_of_nonneg_left hh hfn
  rw [value,mul_one,←mul_div_assoc,div_le_iff₀ hv]
  simp only [div_eq_mul_inv] at hf' h₃
  linarith only [hpkt,hf',hx',h₃]
end
section
open SignedReflection.Packets.FinitePrime (Base98)
open SignedReflection.Reciprocal.S09 (Row ordinaryReading)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open SignedReflection.Targets
open Real Finset
open scoped Classical
open SpectralChen.Intervals.Rows.Quadratic.Local
open TFinite (weight average data observe support lattice prime_reading tS tDebit t_active cost)
section
variable {N d q b k : ℕ} {H R z t h l r w : ℝ} {P J I K A : List ℕ} {U : Bounds}
open ChenLoghat.Wide
open ChenLoghat.Wide.Mixed (trim poly W Source pass main alpha beta)
variable {j : ℕ} {rev : Bool}
set_option maxHeartbeats 5000000 in
lemma subdensity85 (B : Base98 N q b z P) (hR : P ++ seven = K ++ (J ++ I)) :
    prob N J ≤ (data N q z P).C * v J := by
  have hd := B.nodup
  have ho : ∀ p ∈ P ++ seven, 3 ≤ p := fun p h => ((B.cover p).mp h).2.1
  have hv := (prob_range (N:=N) hd ho).2.2
  have hf : prob N (P ++ seven) = V N z := by
    have hu := reference_value (N:=N) (q:=1) hd B.cover
    simpa [primeReference,prob] using hu
  have hi := init_segment N hd ho hR
  rw [hf] at hi
  rw [hR] at hd ho
  have hj := (List.nodup_append.mp hd).2.1
  have hI := prob_range (N:=N) (List.nodup_append.mp hj).2.1
    (fun p h => ho p (List.mem_append_right _ (List.mem_append_right _ h)))
  have hJ := prob_range (N:=N) (List.nodup_append.mp hj).1
    (fun p h => ho p (List.mem_append_right _ (List.mem_append_left _ h)))
  rw [Mixed.prob_mul N hj,Mixed.v_mul J I] at hi
  change prob N J ≤ V N z / v (P ++ seven) * v J
  rw [div_mul_eq_mul_div,le_div_iff₀ hv]
  apply le_of_mul_le_mul_right _ hI.2.2
  have hh := mul_le_mul_of_nonneg_right hI.1
    (mul_nonneg (hJ.2.2.le.trans hJ.1) hv.le)
  linarith only [hh,hi]
set_option maxHeartbeats 5000000 in
theorem direct_joint85 (B : Base98 N q b z P) (hL : 85 ≤ log N)
    (hl : 10 ≤ l) (S : Slice N q P K I A l) :
    |(average N q - primeReference P q) (joint N I A)| ≤
      2^I.length * v I * (6/√N * baseFee l I) := by
  have hd : ([] ++ I).Nodup := S.nodup
  have hw := mix85 hL hl S.modBound S.live hd S.good S.limit S.cop (by simp) 0
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr B.hn
  rw [LinearMap.sub_apply,S.obs,S.mean,←sub_div,abs_div,abs_of_pos (by positivity : 0 < (N:ℝ)/6)]
  have he : W N (masked N I (TFinite.weight N)) 0 [] [] = masked N I (TFinite.weight N) := by
    funext n
    simp [W,Mixed.smooth]
  rw [he] at hw
  simp only [Mixed.main,Mixed.poly_zero,mul_one,fees,Mixed.alpha,Mixed.beta,
    Mixed.disc_zero,mul_zero,add_zero,one_mul] at hw
  apply (div_le_div_of_nonneg_right hw (by positivity : 0 ≤ (N:ℝ)/6)).trans
  apply le_of_eq
  have hsqrt : 0 < √N := by positivity
  field_simp
  rw [Real.sq_sqrt hn.le]
  ring
set_option maxHeartbeats 5000000 in
theorem mixed_joint85 (B : Base98 N q b z P) (hL : 85 ≤ log N)
    (hl : 10 ≤ l) (S : Slice N q P K (J ++ I) A l)
    (hs : (J.map g).sum ≤ 1) (hr : parity rev j) :
    sg rev * ((average N q - primeReference P q) (joint N (J ++ I) A)) ≤
      primeReference P q (joint N (J ++ I) A) * bias rev j J +
      (data N q z P).C * (data N q z P).M * v (J ++ I) * (6/√N) * (fees l I J j / v J) := by
  have hm := focal85 (subdensity85 B S.mask) hL hl S.modBound S.live
    S.nodup S.good S.limit S.cop hs hr
  have hv := (prob_range (N:=N) (List.nodup_append.mp S.nodup).1
      (fun p h => (S.good p (List.mem_append_left _ h)).2.1)).2.2
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr B.hn
  have hsqrt : 0 < √N := by positivity
  have hd : (data N q z P).M = 1 := rfl
  rw [LinearMap.sub_apply,S.obs,S.mean,←sub_div,←mul_div_assoc,hd,mul_one,Mixed.v_mul]
  apply (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ (N:ℝ)/6)).trans
  rw [add_div, mul_div_right_comm]
  apply add_le_add le_rfl
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt hn.le]
  ring
set_option maxHeartbeats 5000000 in
theorem direct85 (B : Base98 N q b z P) (hL : 85 ≤ log N)
    (hR : P ++ seven = K ++ I) (ha : A.Sublist K)
    (ht : t ≤ log N / 2) (hx : 0 ≤ k*h) (hf : Fits (data N q z P) t h A k)
    (hl : 10 ≤ l) (hl' : t-k*h ≤ l) (hsize : log I.prod ≤ 40) :
    |value (data N q z P) 1 I A| ≤
      6 * 1.00001 * 2^I.length * baseFee l I * exp (-(k*h)) := by
  let D := data N q z P
  have hsub : A ⊆ P ++ seven := by
    rw [hR]; exact List.Subset.trans ha.subset (List.subset_append_left _ _)
  have hsi : I ⊆ P ++ seven := by rw [hR]; exact List.subset_append_right _ _
  have hpa := (B.arith hsub).1
  have hamp := list_primes_pos hpa
  have hm := Nat.mul_pos B.positive hamp
  have hd := B.nodup
  rw [hR] at hd
  have hv := (prob_range (N:=N) (List.nodup_append.mp hd).2.1
    (fun p h' => ((B.cover p).mp (hsi h')).2.1)).2.2
  have hfi : (k:ℝ)*h ≤ t - log ((q*A.prod:ℕ):ℝ) := by
    change k*h ≤ t - D.logProduct A at hf
    rw [logProduct_eq D B.positive hpa] at hf
    exact hf
  have hfe : log ((q*A.prod:ℕ):ℝ) ≤ t-k*h := by linarith only [hfi]
  have hshift := shift_scale B.hn hm ht hfi
  have hb : 0 ≤ baseFee l I := by unfold baseFee; linarith only [hl,log_natCast_nonneg I.prod]
  have hdens : 1 ≤ D.C * D.M := B.density
  apply lift_price (D:=D) B.hn hdens hpa hv hshift hb
  have had := (List.nodup_append.mp hd).1.sublist ha
  have hL' : 42 ≤ D.L := B.low
  apply packet_price hL' had (fun p h' => ((B.cover p).mp (hsub h')).2.1) _ (by positivity)
  intro J hJ hs hact
  have hjs : J ⊆ K := List.Subset.trans hs ha.subset
  have hjp := (B.arith (List.Subset.trans hs hsub)).1
  have hj := Nat.mul_pos B.positive (list_primes_pos hjp)
  obtain ⟨L,hperm,hsub'⟩ := List.subperm_iff.mp (List.subperm_of_subset hJ hs)
  have hdv : J.prod ∣ A.prod := by rw [← hperm.prod_eq]; exact hsub'.prod_dvd_prod
  have hmn := Nat.mul_le_mul_left q (Nat.le_of_dvd hamp hdv)
  have hlog := log_le_log (Nat.cast_pos.mpr hj : (0:ℝ) < ↑(q*J.prod)) (Nat.cast_le.mpr hmn)
  have hcap : log ((q*J.prod:ℕ):ℝ) ≤ log N/2 := by linarith only [hlog,hfe,ht,hx]
  exact direct_joint85 B hL hl (slice85 B hL hR hJ hjs hact hcap (hlog.trans (hfe.trans hl')) hsize)
set_option maxHeartbeats 5000000 in
theorem optional85 (B : Base98 N q b z P) (hL : 85 ≤ log N)
    (hc : Lattice (data N q z P) 1 1.002 (3*log N) (P ++ seven))
    (hR : P ++ seven = K ++ (J ++ I)) (ha : A.Sublist K) (hact : ∀ p ∈ A, ¬p ∣ N)
    (ht : t ≤ log N / 2) (hx : 0 ≤ k*h) (hf : Fits (data N q z P) t h A k)
    (hl : 10 ≤ l) (hl' : t-k*h ≤ l) (hsize : log (J ++ I).prod ≤ 40)
    (hv : 0.19 ≤ v (J ++ I)) (hs : (J.map g).sum ≤ 1) (hr : parity rev j) :
    sg rev * value (data N q z P) 1 (J ++ I) A ≤
      0.0003 + bias rev j J + 6 * (fees l I J j / v J) * exp (-(k*h)) := by
  let D := data N q z P
  have hsub : A ⊆ P ++ seven := by
    rw [hR]; exact List.Subset.trans ha.subset (List.subset_append_left _ _)
  have hpa := (B.arith hsub).1
  have hm := Nat.mul_pos B.positive (list_primes_pos hpa)
  have hd := B.nodup
  rw [hR] at hd
  have hfi : (k:ℝ)*h ≤ t - log ((q*A.prod:ℕ):ℝ) := by
    change k*h ≤ t - D.logProduct A at hf
    rw [logProduct_eq D B.positive hpa] at hf
    exact hf
  have hfe : log ((q*A.prod:ℕ):ℝ) ≤ t-k*h := by linarith only [hfi]
  have hshift := shift_scale B.hn hm ht hfi
  have hcap : log ((q*A.prod:ℕ):ℝ) ≤ log N/2 := by linarith only [hfe,ht,hx]
  have hA := (List.nodup_append.mp hd).1.sublist ha
  have Hs := slice85 B hL hR hA ha.subset hact hcap (hfe.trans hl') hsize
  have ho : ∀ p ∈ J, 3 ≤ p := fun p h => (Hs.good p (List.mem_append_left _ h)).2.1
  have hvj := (prob_range (N:=N) (List.nodup_append.mp Hs.nodup).1 ho).2.2
  have hpkt : 3.21*D.lam 1*(3*log N) ≤ 0.0003*v (J ++ I) := by
    change 3.21*(1/(2^1*1000*(log N)^2))*(3*log N) ≤ _
    have hp : 0 < log N := by linarith
    apply le_trans _ (mul_le_mul_of_nonneg_left hv (by norm_num))
    field_simp
    linarith only [hL]
  exact transfer_packet85 hc hpkt (B.density) hR ha hact hpa
    (by linarith only [hv]) (bias_pos hr ho hvj) (div_nonneg (fees_pos ho hl I j) hvj.le)
    hshift (mixed_joint85 B hL hl Hs hs hr)
end
section
open SpectralChen.Lanes
open SignedReflection.Reciprocal.S09 (depth)
structure Geometry85 (N : ℕ) (Z Y : ℝ) : Prop where
  hn : 4 ≤ N
  low : 85 ≤ log N
  zmin : 7.75 ≤ Z
  zmax : Z ≤ 0.105*log N
  ymin : 0.32 * log N ≤ Y
  sum : Y+Z ≤ log N/2
  site : SignedReflection.Reciprocal.S09.SiteX Z
  primeLower : 0.738 / Z ≤ v (P Z ++ seven)
  density : 0.738 ≤ Z*V N (exp Z)
namespace Geometry85
variable {N : ℕ} {Z Y : ℝ} (h : Geometry85 N Z Y)
include h
theorem unit : 7 ≤ log N * V N (exp Z) := by
  have hh := mul_le_mul_of_nonneg_right h.zmax (V_pos N (exp Z)).le
  linarith only [h.density,hh]
end Geometry85
def Transfer85 (N : ℕ) (Z t : ℝ) (z : OpeningGroup) (H' : ℕ) (W : Bounds) : Prop :=
  ∀ {q b : ℕ}, Base98 N q b (exp Z) (P Z) →
    Covers (data N q (exp Z) (P Z)) 1 t (1/z.K)
      (outerList Z) opening (view z.n 1.0005 (initial z H')) →
    Cap (data N q (exp Z) (P Z)) 1 1.0005 (P Z ++ seven) →
    Covers (data N q (exp Z) (P Z)) 1 t (1/z.K) [] (P Z ++ seven) W
structure Fact85 (N : ℕ) (r : Row) (z : OpeningGroup) (H' : ℕ) : Prop where
  head : Header z H'
  transfer : Transfer85 N (r.iz/128) (r.lo/256) z H' (reading r z H')
  band : r.lower z < r.upper z
  fits : r.k z < z.n
  anti : antiCheck z.n (one r z H') = true
open SpectralChen.Lanes
open SpectralChen.Intervals.Rows.Ordered.Grid (extra)
open SignedReflection.Reciprocal.S09 (depth)
variable {z : OpeningGroup} {r : Row} {R N H' : ℕ}
set_option maxHeartbeats 5000000 in
theorem verified_transfer85 (G : GRH) (hv : verified z H' = true)
    (ha : accept z H' (depth z) R = true)
    (hl : r.lower z ≤ R) (hp : pays (extra z.K (r.lower z)) = true)
    (hk : z.K ∣ 32) (hr : Central85.Entry r z) (hf : r.k z < z.n) :
    Transfer85 N (r.iz/128) (r.lo/256) z H' (reading r z H') := by
  intro q b _ h₀ hc
  have hK := hr.hk
  have he : (r.iz:ℝ)/128 = (r.lower z:ℝ)/z.K := hr.z_eq.symm
  have hZ : 4.875 ≤ (r.iz:ℝ)/128 := by linarith only [hr.zmin]
  have hR : firstBin z.K ≤ r.lower z := by
    have hz : (153:ℝ)/32 ≤ (r.lower z:ℝ)/z.K := by linarith only [he,hZ]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)] at hz
    have hh : z.K*153 ≤ r.lower z*32 := by rw [Nat.mul_comm z.K]; exact_mod_cast hz
    unfold firstBin
    exact (Nat.div_le_div_right (c:=32) hh).trans (by rw [Nat.mul_div_cancel _ (by decide : 0<32)])
  have hmax : ∀ k : ℕ, k*(1/(z.K:ℝ)) ≤ (r.lo:ℝ)/128/2 → k < z.n := by
    intro k h
    have hk' : (k:ℝ)/z.K ≤ (r.k z:ℝ)/z.K := by
      change (k:ℝ)/z.K ≤ (↑(r.lo*z.K/256:ℕ):ℝ)/z.K
      rw [hr.i_eq]
      rw [←div_eq_mul_one_div] at h
      linarith only [h]
    have hle : k ≤ r.k z := by
      exact_mod_cast (div_le_div_iff_of_pos_right (by positivity)).mp hk'
    exact hle.trans_lt hf
  have hce : OpeningGroup.capInt false < lim := by decide
  have hL : (0:ℝ) ≤ 1.0005 := by norm_num
  have hlen : lengthTo z.K (r.lower z) ≤ lengthTo z.K R := by unfold lengthTo; omega
  have hguard := finish_guard hce hL (OpeningGroup.cap_le false) hmax hR ha hlen hp
  have hodd : ∀ p ∈ P (r.iz/128) ++ seven, 3 ≤ p := fun _ h =>
    ((Grid.mem_P_base hZ).mp h).2.1
  have hanti := anti_spec hL (Bool.and_eq_true _ _ |>.mp hv).2
  have h' := Covers.guarded (J:=[]) (B:=outerList (r.iz/128)) h₀ (by norm_num)
    (SpectralChen.Lanes.split_base hZ) hodd hc (view_valid _ hL _) hanti
    (fun p _ => shift_time hK p) (shift_sorted_base hZ _) hguard
    (transport_mass_base G hk hK hZ he hR) (by positivity) (by linarith)
  rw [← SpectralChen.Lanes.split_base hZ] at h'
  exact h'
theorem verified_fact85 (G : GRH) (hbound : H' ≤ 6*z.H) (hvalid : z.valid = true) (ht : checkTables z.K z.n = true)
    (hv : verified z H' = true) (ha : accept z H' (depth z) R = true)
    (hl : r.lower z ≤ R) (hp : pays (extra z.K (r.lower z)) = true)
    (hk : z.K ∣ 32) (hr : Central85.Entry r z) (hb : r.lower z < r.upper z)
    (hf : r.k z < z.n) (hi : antiCheck z.n (one r z H') = true) : Fact85 N r z H' :=
  ⟨verified_header hbound hvalid ht hv,verified_transfer85 G hv ha hl hp hk hr hf,hb,hf,hi⟩
end
end
end TFlex
namespace TFinite
open SpectralChen.Intervals.Rows hiding Bounds Fits
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.SignedStep
open SpectralChen.Lanes (outerList view shift_time val antiCheck)
open SignedReflection.Packets.FinitePrime (Base98)
open SignedReflection.Reciprocal.S09 (Row ordinaryReading)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q d : ℕ} {z u Z Y : ℝ}
private lemma v85_exp_bound {x : ℝ} {a b m : ℕ}
    (hb : 0 < b) (hm : 0 < m) (ha : x = (a:ℝ)/b)
    (h : m*prec ≤ lower a b) : (m:ℝ) ≤ exp x := by
  rw [ha]
  exact (log_le_iff_le_exp (by positivity : 0 < (m:ℝ))).mp (log_bound hm hb h)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
private lemma v85_shallow (hn : 4 ≤ N) (hL : 85 ≤ log N)
    (hp : q.Prime) (hu : (q:ℝ) ≤ exp (0.18*log N)) :
    tS N z (sq q) ≤ (N:ℝ)/6*1.002 * (1/((q:ℝ)-1)-1/(q:ℝ)) := by
  rw [←Corrections.inverse_totient hp]
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  by_cases hv : q ∣ N
  · have hzero : tS N z (sq q) = 0 := by
      apply sum_eq_zero
      intro n h
      obtain ⟨hl,_,hc,_⟩ := mem_rows.mp h
      exact ite_eq_right (fun hd => tNoCommon hl hc hp
        ((dvd_pow_self q (by decide : 2 ≠ 0)).trans hd) hv)
    rw [hzero]
    positivity
  have hd : 0 < q^2 := pow_pos hp.pos 2
  have : NeZero (q^2) := ⟨hd.ne'⟩
  have hdl : ((q^2:ℕ):ℝ) ≤ exp (0.36*log N) := by
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (by positivity) hu 2).trans_eq
    rw [pow_two,←exp_add]; congr 1; ring
  have hlog : 1200*log N ≤ exp (0.14*log N) := by
    have ha : (130000:ℝ) ≤ exp 11.9 := by
      have h := v85_exp_bound (x:=11.9) (a:=1190) (b:=100) (m:=130000)
        (by decide) (by decide) (by norm_num) (by decide +kernel)
      exact_mod_cast h
    have ht := mul_le_mul ha (add_one_le_exp (0.14*log N-11.9))
      (by linarith only [hL]) (exp_pos _).le
    rw [←exp_add,add_sub_cancel] at ht
    linarith only [ht,hL]
  have hfoo : ((q^2:ℕ):ℝ)*(1200*log N) ≤ √N := by
    apply (mul_le_mul hdl hlog (by linarith only [hL]) (exp_pos _).le).trans_eq
    rw [←exp_add,show 0.36*log N + 0.14*log N = log (√N) by rw [log_sqrt hN.le]; ring,
      exp_log (by positivity)]
  have hfit : ((q^2:ℕ):ℝ) ≤ √N :=
    (le_mul_of_one_le_right (by positivity) (by linarith only [hL])).trans hfoo
  have hφ : 0 < ((q^2).totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
  have ht : ((q^2).totient:ℝ) ≤ ((q^2:ℕ):ℝ) := Nat.cast_le.mpr (Nat.totient_le _)
  have hnx : 16 ≤ (N:ℝ) := by
    exact_mod_cast (show 16 ≤ N by have := ChenTent.Middle.size85 hL; omega)
  have hdx : q^2 ≤ N/4 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 4)]
    have ht' : (4:ℝ) ≤ √N := (Real.le_sqrt (by norm_num) hN.le).mpr (by linarith)
    have hm := mul_le_mul hfit ht' (by norm_num) (sqrt_nonneg _)
    rw [Real.mul_self_sqrt hN.le] at hm
    exact_mod_cast hm
  have hlog' : log ((q^2:ℕ):ℝ) ≤ log N/2 := by
    rw [← log_sqrt hN.le]
    exact log_le_log (by positivity) hfit
  have hp' := (TFlex.band_price85 hL hdx (by linarith only [hL]) hlog').ap_bound
    ((hp.coprime_iff_not_dvd.mpr hv).symm.pow_right _)
  have hh : √N * (0.625 * (log N/2) + 0.90) ≤ 0.002 * ((N:ℝ)/6) / (q^2).totient := by
    have hg : 0.625 * (log N/2) + 0.90 ≤ 0.4*log N := by linarith only [hL]
    apply (mul_le_mul_of_nonneg_left hg (sqrt_nonneg (N:ℝ))).trans
    rw [le_div_iff₀ hφ]
    have hl := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right ht (by linarith only [hL] : 0 ≤ 1200*log N)).trans hfoo)
      (sqrt_nonneg (N:ℝ))
    rw [mul_self_sqrt hN.le] at hl
    linarith only [hl]
  apply (drop_sieve N (q^2) hn).trans
  rw [←div_eq_mul_one_div]
  rw [mul_div_assoc (0.002:ℝ)] at hh
  rw [show (N:ℝ)/6*1.002/(q^2).totient = (N:ℝ)/6/(q^2).totient*1.002 by ring]
  linarith only [(abs_le.mp hp').2,hh]
private lemma v85_tail (G : GRH) (hu : 9.875 ≤ u) (hv : u ≤ log N)
    (hN : 4 ≤ N) (s : Finset ℕ) (hs : s ⊆ outer N (exp u)) :
    (∑ q ∈ s, (1/((q:ℝ)-1)-1/(q:ℝ))) ≤ (1/u+0.003)*exp (-u) := by
  apply (Middle.initial_high G hu).square (by linarith only [hu]) hv
  intro q hq
  obtain ⟨hqN,hp,hl⟩ := mem_filter.mp (hs hq)
  rw [exp_log (by exact_mod_cast (show 0 < N by omega) : 0 < (N:ℝ))]
  exact ⟨hp,hl,Nat.cast_le.mpr (mem_range.mp hqN).le⟩
private lemma v85_head (G : GRH) (hu : SignedReflection.Reciprocal.S09.SiteX u) (hv : u ≤ log N)
    (hN : 4 ≤ N) (s : Finset ℕ) (hs : s ⊆ outer N (exp u)) :
    (∑ q ∈ s, (1/((q:ℝ)-1)-1/(q:ℝ))) ≤ (1/u+0.011)*exp (-u) := by
  apply (SignedReflection.Reciprocal.S09.SiteX.initial G hu).square (by linarith only [hu.low]) hv
  intro q hq
  obtain ⟨hqN,hp,hl⟩ := mem_filter.mp (hs hq)
  rw [exp_log (by exact_mod_cast (show 0 < N by omega) : 0 < (N:ℝ))]
  exact ⟨hp,hl,Nat.cast_le.mpr (mem_range.mp hqN).le⟩
set_option maxHeartbeats 5000000 in
lemma square_layers_v85 (G : GRH) (geo : TFlex.Geometry85 N Z Y) :
    (∑ q ∈ band N (exp Z) (exp Y), tS N (exp Z) (sq q)) / 2 +
      ∑ q ∈ outer N (exp Y), tS N (exp Z) (sq q) ≤
    (N:ℝ)/6 * (0.501*(1/Z+0.011)*exp (-Z) +
      0.276*log N*exp (-(0.18*log N))) := by
  let t := 0.18*log N
  let w := fun q => tS N (exp Z) (sq q)
  have hZ : Z ≤ t := by unfold t; linarith only [geo.zmax,geo.low]
  have hY : t ≤ Y := by unfold t; linarith only [geo.ymin,geo.low]
  have ht : t ≤ log N := by unfold t; linarith only [geo.low]
  have ht' : 15.3 ≤ t := by unfold t; linarith only [geo.low]
  have hL : 0 < log N := by linarith only [geo.low]
  have hs : band N (exp Z) (exp t) ⊆ outer N (exp Z) := filter_subset _ _
  have h₁ : ∑ q ∈ band N (exp Z) (exp t), w q ≤
      (N:ℝ)/6*1.002*((1/Z+0.011)*exp (-Z)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (v85_head G geo.site (hZ.trans ht) geo.hn _ hs) (by positivity))
    rw [mul_sum]
    exact sum_le_sum fun q h => v85_shallow geo.hn geo.low
      (mem_filter.mp (hs h)).2.1 (mem_filter.mp h).2
  have h₂ : ∑ q ∈ outer N (exp t), w q ≤
      (N:ℝ)*(2*log N/3)*(0.069*exp (-t)) := by
    have hm := v85_tail G (by linarith only [ht']: 9.875 ≤ t) ht geo.hn _ (Subset.refl _)
    have hfrac : 1/t+0.003 ≤ 0.069 := by
      linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<15.3) ht']
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (hm.trans (mul_le_mul_of_nonneg_right hfrac (exp_pos _).le)) (by positivity))
    rw [mul_sum]
    exact sum_le_sum fun q h => tSquare_piece geo.hn (mem_filter.mp h).2.1
  have h₃ : 0 ≤ ∑ q ∈ band N (exp t) (exp Y), w q :=
    sum_nonneg fun _ _ => tS_nonneg geo.hn _
  change (∑ q ∈ band N (exp Z) (exp Y), w q) / 2 + ∑ q ∈ outer N (exp Y), w q ≤
    (N:ℝ)/6 * (0.501*(1/Z+0.011)*exp (-Z)+0.276*log N*exp (-t))
  have hzt := Corrections.split_outer N (exp_le_exp.mpr hZ) w
  have hty := Corrections.split_outer N (exp_le_exp.mpr hY) w
  have hzy := Corrections.split_outer N (exp_le_exp.mpr (hZ.trans hY)) w
  linarith only [h₁,h₂,h₃,hzt,hty,hzy]
set_option maxHeartbeats 5000000 in
private lemma v85_inner {Z₀ a : ℝ} (geo : TFlex.Geometry85 N Z Y) (hz : Z₀ ≤ Z)
    (hz₀ : 0 ≤ Z₀) (ha : 0 ≤ a)
    (h : 0.501*(1+0.011*Z₀) ≤ a*0.738*exp Z₀) :
    0.501*(1/Z+0.011)*exp (-Z) ≤ a*V N (exp Z) := by
  have hh := mul_le_mul h (add_one_le_exp (Z-Z₀))
    (by linarith only [hz]) (by positivity)
  rw [mul_assoc (a*0.738),←exp_add,add_sub_cancel] at hh
  have hm := mul_le_mul_of_nonneg_left geo.density (by positivity : 0 ≤ a*exp Z)
  have hZ : 0 < Z := by linarith only [geo.zmin]
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  apply le_of_mul_le_mul_left _ hZ
  rw [show Z*(0.501*(1/Z+0.011))=0.501*(1+0.011*Z) by field_simp]
  linarith only [hm,hh,hz,mul_nonneg hz₀ (sub_nonneg.mpr hz)]
set_option maxHeartbeats 5000000 in
private lemma v85_outer {L b : ℝ} (geo : TFlex.Geometry85 N Z Y)
    (hl : L ≤ log N) (hl₀ : 12 ≤ L) (hb : 0 ≤ b)
    (h : 0.276*L^2 ≤ b*7*exp (0.18*L)) :
    0.276*log N*exp (-(0.18*log N)) ≤ b*V N (exp Z) := by
  have hL : 0 < L := by linarith only [hl₀]
  have hN : 0 < log N := hL.trans_le hl
  have hx : log N / L ≤ exp (0.09*(log N-L)) := by
    apply le_trans _ (add_one_le_exp _)
    rw [div_le_iff₀ hL]
    linarith only [mul_le_mul_of_nonneg_right hl₀ (sub_nonneg.mpr hl),hl]
  have hh := mul_le_mul h (pow_le_pow_left₀ (by positivity) hx 2)
    (by positivity) (by positivity)
  rw [show 0.276*L^2*(log N/L)^2 = 0.276*(log N)^2 by field_simp,
    mul_assoc (b*7),pow_two (exp _),←exp_add,←exp_add,
    show 0.18*L+(0.09*(log N-L)+0.09*(log N-L)) = 0.18*log N by ring] at hh
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  apply le_of_mul_le_mul_left _ hN
  linarith only [hh,mul_le_mul_of_nonneg_left geo.unit
    (by positivity : 0 ≤ b*exp (0.18*log N))]
theorem v85Cost (G : GRH) (geo : TFlex.Geometry85 N Z Y)
    {L Z₀ a b : ℝ} (hl : L ≤ log N) (hz : Z₀ ≤ Z) (hl₀ : 12 ≤ L)
    (hz₀ : 0 ≤ Z₀) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0.501*(1+0.011*Z₀) ≤ a*0.738*exp Z₀)
    (hq : 0.276*L^2 ≤ b*7*exp (0.18*L)) :
    (∑ q ∈ band N (exp Z) (exp Y), tS N (exp Z) (sq q)) / 2 +
      ∑ q ∈ outer N (exp Y), tS N (exp Z) (sq q) ≤ (a+b)*B .first N (exp Z) := by
  apply (square_layers_v85 G geo).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (v85_inner geo hz hz₀ ha hp) (v85_outer geo hl hl₀ hb hq)) (by positivity)).trans_eq
  unfold B
  ring
end TFinite
namespace TFlex
open SpectralChen.Intervals.Rows hiding Bounds Fits
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.SignedStep
open SpectralChen.Lanes (outerList view shift_time val antiCheck)
open SignedReflection.Packets.FinitePrime (Base98)
open SignedReflection.Reciprocal.S09 (Row ordinaryReading)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open SignedReflection.Targets
open Real Finset
open scoped Classical
open SpectralChen.Intervals.Rows.Quadratic.Local
open TFinite (weight average data observe support lattice prime_reading tS tDebit t_active cost)
section
variable {N d q b k : ℕ} {H R z t h l r w : ℝ} {P J I K A : List ℕ} {U : Bounds}
open ChenLoghat.Wide
open ChenLoghat.Wide.Mixed (trim poly W Source pass main alpha beta)
section
namespace Tile
set_option maxHeartbeats 5000000 in
theorem apply_priceFold {m : Tile} {L : List ℕ} (hm : Verified80 L m)
    (B : Base98 N q b z P) (hL : 85 ≤ log N) (hH : log N ≤ H) (hH' : 80 ≤ H)
    (hc : Lattice (data N q z P) 1 1.002 (3*log N) (P ++ seven))
    (hR : P ++ seven = K ++ L) (ha : A.Sublist K) (hact : ∀ p ∈ A, ¬p ∣ N)
    (ht : t ≤ log N / 2) (hx : 0 ≤ k*h) (hf : Fits (data N q z P) t h A k)
    (hg : m.start ≤ k*h) :
    m.Enforces (value (data N q z P) 1 L A) (m.fee H * exp (-(k*h)) + m.adj) := by
  obtain ⟨hgate,hsize,hit⟩ := hm
  have ht₀ : m.start ≤ 32 := by
    unfold start
    have hh : (m.gate:ℝ) ≤ 8192 := by exact_mod_cast hgate
    linarith only [hh]
  have hl : 10 ≤ H/2 - m.start := by linarith only [ht₀,hL,hH]
  have hl' : t-k*h ≤ H/2 - m.start := by linarith only [ht,hH,hg]
  rcases hit with ⟨_,hi⟩ | ⟨J,I,rev,j,rfl,hw,hr,hv,hs,hb,hi⟩
  · have h₁ := direct85 B hL hR ha ht hx hf hl hl' hsize
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (hi H hH') (exp_pos _).le)
    have h₃ := h₂.trans (le_add_of_nonneg_right (show 0 ≤ m.adj by unfold adj; positivity))
    exact ⟨fun _ => (le_abs_self _).trans h₃,fun _ => (neg_le_abs _).trans h₃⟩
  · have h₁ := optional85 B hL hc hR ha hact ht hx hf hl hl' hsize hv hs hr
    have h₂ := h₁.trans (add_le_add hb (mul_le_mul_of_nonneg_right (hi H hH') (exp_pos _).le))
    rw [add_comm m.adj] at h₂
    cases rev <;> simp [sg] at h₂ hw <;> simp [Enforces,hw,h₂]
end Tile
end
section
open SpectralChen.Lanes
section
variable {cfg : OpeningGroup} {X : Pair} {H' : ℕ} {Z : ℝ}
structure ReadyFold (cfg : OpeningGroup) (N q : ℕ) (z t : ℝ) (P : List ℕ) : Prop where
  low : 85 ≤ log N
  group : 80 ≤ (cfg.H:ℝ)
  high : log N ≤ cfg.H
  half : t ≤ log N/2
  lattice : Lattice (data N q z P) 1 1.002 (3*log N) (P ++ seven)
  cap : Cap (data N q z P) 1 1.0005 (P ++ seven)
  prices : Tables cfg.K cfg.n (fast cfg.K cfg.n) (slow cfg.K cfg.n)
  fit : ∀ k : ℕ, k*(1/(cfg.K:ℝ)) ≤ cfg.H/2 → k < cfg.n
lemma ReadyFold.endtime (h : ReadyFold cfg N q z t P) : t ≤ (cfg.H:ℝ)/2 :=
  h.half.trans (by linarith only [h.high])
set_option maxHeartbeats 5000000 in
theorem apply_tilesFold (B : Base98 N q b z P) (ready : ReadyFold cfg N q z t P)
    (hR : P ++ seven = K ++ I) {M : List Tile}
    (hv : ∀ m ∈ M, Tile.Verified80 I m)
    (hm : M.all (fun m => m.applies cfg) = true) (hx : X.wide cfg.n)
    (hc : Covers (data N q z P) 1 t (1/cfg.K) K I (view cfg.n 1.0005 X)) :
    Covers (data N q z P) 1 t (1/cfg.K) K I (view cfg.n 1.0005 (spend cfg M X)) := by
  induction M generalizing X with
  | nil => exact hc
  | cons m M ih =>
    rw [List.all_cons,Bool.and_eq_true] at hm
    apply ih (fun x h => hv _ (List.mem_cons_of_mem _ h)) hm.2 (m.wide hx)
    intro A ha hact k hf
    have hk : k*(1/(cfg.K:ℝ)) ≤ (cfg.H:ℝ)/2 := by
      have hn : 0 ≤ (data N q z P).logProduct A := by
        unfold Sample.logProduct
        apply add_nonneg (log_natCast_nonneg _)
        clear * - A
        induction A with
        | nil => simp
        | cons p A ih => simpa using add_nonneg (log_natCast_nonneg p) ih
      exact hf.trans ((sub_le_self _ hn).trans ready.endtime)
    have hi := ready.fit k hk
    apply Tile.enclose hx hi (hc A ha hact k hf)
    intro hg
    have hᵥ := Tile.apply_priceFold (hv _ List.mem_cons_self) B ready.low ready.high ready.group ready.lattice
      hR ha hact ready.half (by positivity) hf (Tile.gate_le ready.prices.pos hg)
    exact hᵥ.mono (Tile.prices_eighty ready.prices ready.group hm.1 hi)
set_option maxHeartbeats 5000000 in
theorem executeFold (B : Base98 N q b z P) (ready : ReadyFold cfg N q z t P)
    (hb : (zP cfg H').seed false < lim)
    (h₀ : Covers (data N q z P) 1 t (1/cfg.K) (P ++ seven) []
      (fun _ => (2*(H':ℝ),1.0005)))
    (hR : P ++ seven = K ++ I) (hs : I <:+ opening) (hr : (replay cfg H' I).2 = true) :
    Covers (data N q z P) 1 t (1/cfg.K) K I (view cfg.n 1.0005 (replay cfg H' I).1) := by
  have hlim : OpeningGroup.capInt false < lim := by decide
  have hcap := OpeningGroup.cap_le false
  induction I generalizing K with
  | nil =>
    have hx : (SpectralChen.Lanes.start cfg.n (OpeningGroup.capInt false)
      ((zP cfg H').seed false)).bounded cfg.n := ⟨fits_fill _ hb,fits_fill _ hlim⟩
    have hseed : 2*(H':ℝ) ≤ val ((zP cfg H').seed false) := by
      rw [OpeningGroup.seed_val]
      simp [zP]
    apply apply_tilesFold B ready hR (menu_valid_eighty [] hs) hr hx.wide
    rw [List.append_nil] at hR
    subst K
    exact h₀.guards ready.endtime (guards_start hlim hb hcap hseed ready.fit)
  | cons p I ih =>
    have hprev : P ++ seven = (K ++ [p]) ++ I := by simp [hR]
    have hleft : I <:+ opening := by
      obtain ⟨J,hj⟩ := hs
      exact ⟨J ++ [p],by simpa using hj⟩
    simp only [replay,Bool.and_eq_true] at hr
    have hx := Pair.check_spec hr.1.1.2
    have hrp := cfg.rate_ok hr.1.2
    obtain ⟨ha,hj⟩ := hrp.bounds ready.prices.pos
    apply apply_tilesFold B ready hR (menu_valid_eighty (p::I) hs) hr.2
      (step_wide hx hx.wide hlim hrp.upper (cfg.shift p))
    have hval := view_valid cfg.n (by norm_num : (0:ℝ) ≤ 1.0005) (replay cfg H' I).1
    have hstep := (ih hprev hleft hr.1.1.1).advance ready.lattice.coeff hR
      ready.lattice.odd ready.cap hval hj
    exact (hstep.mono (mass_mono hval ha)).guards ready.endtime
      (view_step hx hlim hrp.upper hcap ready.fit _)
end
section
variable {cfg : OpeningGroup} {H' : ℕ}
set_option maxHeartbeats 5000000 in
theorem headFold (B : Base98 N q b z P) (hL : 85 ≤ log N) (hgrp : 80 ≤ (cfg.H:ℝ)) (hn : 4 ≤ N)
    (ht : t ≤ log N / 2) (hr : log N ≤ cfg.H) (hr' : 2.4125*(cfg.H:ℝ)+2.3 ≤ H')
    (he : P ++ seven = J ++ opening) (hmin : 7 ≤ log N * v (P ++ seven))
    (hh : Header cfg H') :
    Covers (data N q z P) 1 t (1/cfg.K) J opening (view cfg.n 1.0005 (initial cfg H')) ∧
      Cap (data N q z P) 1 1.0005 (P ++ seven) := by
  have hcap := lattice hn B.positive (by linarith only [B.low])
    B.nodup B.cover B.clear hmin
  have hc : Cap (data N q z P) 1 1.0005 (P ++ seven) := by
    apply TFinite.tight hcap (by linarith only [hL])
    simp only [Sample.lam,Sample.L,data]
    have h : 0 < log N := by linarith
    field_simp
    linarith only [hmin]
  obtain ⟨hbound,hvalid,htb,hv⟩ := hh
  have hT := tables_spec htb
  have hsmall : (zP cfg H').seed false < lim := by
    have h := (cfg.valid_spec hvalid).2.2.2.2.2.1
    change 13*cfg.H*SpectralChen.Lanes.S < lim at h
    change 2*H'*SpectralChen.Lanes.S < lim
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) h
  have hready : ReadyFold cfg N q z t P :=
    ⟨hL,hgrp,hr,ht,hcap,hc,hT,cfg.covers_range hvalid hT⟩
  have h₀ : Covers (data N q z P) 1 t (1/cfg.K) (P ++ seven) []
      (fun _ => (2*(H':ℝ),1.0005)) := by
    apply TFinite.initial hcap hc
    have hu := (lam_small hcap.large 1).2.1
    linarith only [hr,hr',hL,mul_le_mul_of_nonneg_right hu (log_natCast_nonneg N)]
  exact ⟨executeFold B hready hsmall h₀ he (by simp)
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hv).1).1,hc⟩
end
end
end
section
open SpectralChen.Lanes
open SignedReflection.Reciprocal.S09 (depth)
structure OrdinaryFold (N : ℕ) (Z Y t : ℝ) (i j : ℕ) (z : OpeningGroup) (H' : ℕ) (W : Bounds) : Prop where
  geo : Geometry85 N Z Y
  group : 80 ≤ (z.H:ℝ)
  price : 2.4125*(z.H:ℝ)+2.3 ≤ H'
  even : Even N
  grh : GRH
  positive : 0 < z.K
  head : Header z H'
  upper : log N ≤ z.H
  half : t ≤ log N / 2
  width : Y ≤ t
  budget : i/(z.K:ℝ) = t
  cutoff : j/(z.K:ℝ) = Y
  transfer : Transfer85 N Z t z H' W
end
section
open SpectralChen.Intervals.Rows.Ordered.Grid (mem_P_base)
namespace OrdinaryFold
variable {N q b i j k H' : ℕ} {Z Y t X : ℝ} {z : OpeningGroup} {W : Bounds}
    (h : OrdinaryFold N Z Y t i j z H' W)
include h
theorem grid_pos : 0 < z.K := h.positive
theorem base (hq : 0 < q) (hu : N.Coprime q) (hb : b ∣ q)
    (hv : ∀ p, Nat.Prime p → p ∣ q → p = b)
    (hc : ∀ p ∈ P Z ++ seven, q.Coprime p) : Base98 N q b (exp Z) (P Z) :=
  ⟨by have := h.geo.hn; omega, by linarith only [h.geo.low],
    P_seven_nodup _,fun _ => mem_P_base (by linarith only [h.geo.zmin]),
    hq,hu,hb,hv,hc⟩
theorem base_one : Base98 N 1 1 (exp Z) (P Z) := by
  apply h.base (by decide) (by simp) (by decide)
  · exact fun p hp hd => False.elim (hp.not_dvd_one hd)
  · simp
set_option maxHeartbeats 5000000 in
theorem base_power {u : ℝ} (hq : q ∈ activeBand N (exp Z) u)
    {e : ℕ} (he : 0 < e) : Base98 N (q^e) q (exp Z) (P Z) := by
  obtain ⟨hq',hu⟩ := mem_filter.mp hq
  obtain ⟨_,hp,hs⟩ := mem_filter.mp (mem_filter.mp hq').1
  apply h.base (pow_pos hp.pos e) ((hp.coprime_iff_not_dvd.mpr hu).symm.pow_right _)
    (dvd_pow_self _ he.ne')
  · exact fun p hpr hd => (Nat.prime_dvd_prime_iff_eq hpr hp).mp (hpr.dvd_of_dvd_pow hd)
  · intro p hm
    obtain ⟨hpr,_,hle⟩ := (mem_P_base (by linarith only [h.geo.zmin])).mp hm
    apply Nat.Coprime.pow_left
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hqp := (Nat.prime_dvd_prime_iff_eq hp hpr).mp hd
    exact (hle.trans_lt hs).ne (congrArg Nat.cast hqp.symm)
set_option maxHeartbeats 5000000 in
theorem read (hb : Base98 N q b (exp Z) (P Z)) (hk : k*(1/(z.K:ℝ)) ≤ t - log q) :
    B .first N (exp Z) * (1-(W k).2) / q.totient ≤ TFinite.tS N (exp Z) q ∧
    TFinite.tS N (exp Z) q ≤ B .first N (exp Z) * (1+(W k).1) / q.totient := by
  have hz := h.geo.zmin
  have hmin : 7 ≤ log N * v (P Z ++ seven) := by
    have hd := h.geo.primeLower
    have hL := h.geo.low
    apply le_trans _ (mul_le_mul_of_nonneg_left hd (log_natCast_nonneg N))
    rw [←mul_div_assoc,le_div_iff₀ (by linarith)]
    linarith only [h.geo.zmax,hL]
  obtain ⟨hi,hc⟩ := TFlex.headFold hb h.geo.low h.group h.geo.hn h.half h.upper h.price
    (SpectralChen.Lanes.split_base (by linarith only [hz])) hmin h.head
  exact TFinite.prime_reading85 h.geo.hn h.geo.low h.even hb.positive hb.nodup hb.cover
    (h.transfer hb hi hc) hk
theorem index {l : ℕ} (hq : log q ≤ l*(1/(z.K:ℝ))) (hl : l ≤ j) :
    ((i-l:ℕ):ℝ)*(1/(z.K:ℝ)) ≤ t - log q := by
  have hp := h.grid_pos
  have hji : j ≤ i := by
    have hle : j/(z.K:ℝ) ≤ i/(z.K:ℝ) := by rw [h.cutoff,h.budget]; exact h.width
    exact_mod_cast (div_le_div_iff_of_pos_right (by positivity)).mp hle
  rw [Nat.cast_sub (hl.trans hji),sub_mul,←div_eq_mul_one_div,h.budget]
  linarith only [hq]
set_option maxHeartbeats 5000000 in
theorem marked : ∀ q ∈ activeBand N (exp Z) (exp Y),
    TFinite.tS N (exp Z) q ≤ B .first N (exp Z) * (1+(W (i-SpectralChen.Lanes.shift z.K q)).1) / ((q:ℝ)-1) := by
  intro q hq
  obtain ⟨hq',_⟩ := mem_filter.mp hq
  obtain ⟨he,hle⟩ := mem_filter.mp hq'
  have hp := (mem_filter.mp he).2.1
  have hb : Base98 N q q (exp Z) (P Z) := by
    simpa only [pow_one] using h.base_power hq (by decide : 0 < 1)
  have hl : SpectralChen.Lanes.shift z.K q ≤ j := (SpectralChen.Lanes.shift_le h.grid_pos hp.pos).mpr (by rwa [h.cutoff])
  have hh := (h.read hb (h.index (shift_time h.grid_pos q) hl)).2
  rwa [Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one] at hh
theorem unmarked : B .first N (exp Z) * (1-(W i).2) ≤ TFinite.tS N (exp Z) 1 := by
  have hh := (h.read h.base_one (k:=i) (by
    rw [←div_eq_mul_one_div,h.budget]; simp)).1
  simpa using hh
end OrdinaryFold
variable {r : Row} {z : OpeningGroup} {N H' : ℕ}
set_option maxHeartbeats 5000000 in
theorem ordinary_result_fold (h : Central85.Entry r z) (hsit : SignedReflection.Reciprocal.S09.SiteX (r.iz/128))
    (hprod : 0.738 / ((r.iz:ℝ)/128) ≤ v (P (r.iz/128) ++ seven))
    (hgrp : 80 ≤ (z.H:ℝ)) (hn : 4 ≤ N) (he : Even N)
    (G : GRH) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) (hprice : 2.4125*(z.H:ℝ)+2.3 ≤ H') (hf : Fact85 N r z H') :
    OrdinaryFold N (r.iz/128) (r.iy/128) (r.lo/256) (r.k z)
      (r.upper z) z H' (reading r z H') := by
  have hz := h.zmin
  have hu := hprod.trans (Grid.v_le_V_base (by linarith only [hz]) N)
  rw [div_le_iff₀ (by linarith : 0 < (r.iz:ℝ)/128),mul_comm] at hu
  have hgeo : Geometry85 N (r.iz/128) (r.iy/128) :=
    ⟨hn,h.low.trans ha,hz,by linarith only [h.zmax,ha],by linarith only [h.ymin,hb],
      by linarith only [h.sum,ha],hsit,hprod,hu⟩
  exact ⟨hgeo,hgrp,hprice,he,G,h.hk,hf.head,hb.trans h.hi,by linarith only [ha],
    by linarith only [h.sum,hz],h.i_eq,h.j_eq,hf.transfer⟩
end
section
open SpectralChen.Lanes
variable {r : Row} {z : OpeningGroup} {N H' : ℕ}
section
theorem level_fold (h : Fact85 N r z H') (i : ℕ) :
    (reading r z H' (r.k z-i)).1 = val (lane (one r z H').u (r.k z-i)) :=
  congrArg Prod.fst (view_at _ _ ((Nat.sub_le _ i).trans_lt h.fits))
set_option maxHeartbeats 5000000 in
theorem amount_fold (G : GRH) (hn : 4 ≤ N) (hk : z.K ∣ 32)
    (hr : Central85.Entry r z) (h : Fact85 N r z H')
    (ho : OrdinaryFold N (r.iz/128) (r.iy/128) (r.lo/256) (r.k z) (r.upper z) z H' (reading r z H')) :
    (∑ q ∈ activeBand N (exp (r.iz/128)) (exp (r.iy/128)), TFinite.tS N (exp (r.iz/128)) q)
      ≤ B .first N (exp (r.iz/128))*units (debit r z H') := by
  let s := activeBand N (exp (r.iz/128)) (exp (r.iy/128))
  let W := fun i => 1 + (reading r z H' (r.k z-i)).1
  have hB : 0 ≤ B .first N (exp (r.iz/128)) := (B_pos hn _ _).le
  have hs : ∀ p ∈ s, Nat.Prime p ∧ exp ((r.lower z:ℝ)/z.K) < (p:ℝ) ∧
      (p:ℝ) ≤ exp ((r.upper z:ℝ)/z.K) := by
    intro p hp
    obtain ⟨hp,-⟩ := mem_filter.mp hp
    obtain ⟨hp,hu⟩ := mem_filter.mp hp
    obtain ⟨-,hpr,hl⟩ := mem_filter.mp hp
    rw [Row.lower,Row.upper,hr.z_eq,hr.j_eq]
    exact ⟨hpr,hl,hu⟩
  have hW : ∀ i, 0 ≤ W i := by
    intro i
    exact add_nonneg zero_le_one (view_valid _ (limit_nonneg false) (one r z H') _).1
  have hm : Monotone W := by
    intro i j hij
    have ht := anti_spec (limit_nonneg false) h.anti (Nat.sub_le_sub_left hij (r.k z))
    exact add_le_add le_rfl ht.1
  have hL : 7.75 ≤ (r.lower z:ℝ)/z.K := by rw [Row.lower,hr.z_eq]; exact hr.zmin
  have hpay := marked_bound_base G hk hr.hk (by linarith only [hL]) h.band s hs W hW hm
  have hsum : (∑ q ∈ s, TFinite.tS N (exp (r.iz/128)) q) ≤
      B .first N (exp (r.iz/128)) * (∑ p ∈ s, W (SpectralChen.Lanes.shift z.K p) / ((p:ℝ)-1)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    rw [←mul_div_assoc]
    exact ho.marked q hq
  apply hsum.trans
  apply mul_le_mul_of_nonneg_left _ hB
  apply hpay.trans
  unfold W
  simp_rw [level_fold h]
  exact (charge_cost _ _ _ _ _ h.band.le).le
end
section
set_option maxHeartbeats 5000000 in
theorem ordinary_book_precise_fold {L Z₀ c d : ℝ} (G : GRH) (he : Even N) (hn : 4 ≤ N) (hk : z.K ∣ 32)
    (hsit : SignedReflection.Reciprocal.S09.SiteX (r.iz/128))
    (hprod : 0.738 / ((r.iz:ℝ)/128) ≤ v (P (r.iz/128) ++ seven))
    (hgrp : 80 ≤ (z.H:ℝ)) (hr : Central85.Entry r z) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (hl : L ≤ log N) (hz : Z₀ ≤ (r.iz:ℝ)/128)
    (hprice : 2.4125*(z.H:ℝ)+2.3 ≤ H') (h : Fact85 N r z H')
    (hl₀ : 12 ≤ L) (hz₀ : 0 ≤ Z₀) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hp : 0.501*(1+0.011*Z₀) ≤ c*0.738*exp Z₀)
    (hq : 0.276*L^2 ≤ d*7*exp (0.18*L)) :
    let b := B .first N (exp (r.iz/128))
    b*(1 - val (minus r z H')) ≤ TFinite.tS N (exp (r.iz/128)) 1 ∧
    TFinite.tDebit N (exp (r.iz/128)) (exp (r.iy/128))
      ≤ b*(units (debit r z H')/2 + (c+d)) := by
  intro b
  have hh := ordinary_result_fold hr hsit hprod hgrp hn he G ha hb hprice h
  have hsum := amount_fold G hn hk hr h hh
  have h₀ : 0 ≤ b := (B_pos hn _ _).le
  have heq : (reading r z H' (r.k z)).2 ≤ val (minus r z H') := by
    rw [minus,fetch_lane,reading,view_at _ _ (show r.k z < z.n from h.fits)]
    exact min_le_right _ _
  constructor
  · apply le_trans _ hh.unmarked
    exact mul_le_mul_of_nonneg_left (by linarith only [heq]) h₀
  · rw [TFinite.tDebit,TFinite.t_active]
    unfold b
    linarith only [hsum,TFinite.v85Cost G hh.geo hl hz hl₀ hz₀ hc hd hp hq]
end
end
end TFlex
end Packets.HalfLine
namespace Reciprocal.S09
namespace RiseCell
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
section
def ratioFee (_b : ℕ) : ℝ := 0.99990
def scaler (_b : ℕ) (N : ℕ) (c : Cell) := scale300 N c
def normal (z : OpeningGroup) : OpeningGroup := { z with G := z.G-824, b := 6*z.b }
def priceCode (b : ℕ) (_H : ℕ) := ChenTent.Late.Edge102.priceCode b
def feeAt (b : ℕ) (H : ℕ) : ℝ := priceCode b H / 100000
def allowance (_b : ℕ) : ℝ := 1.312
lemma feeAt_pos (b H : ℕ) : 0.20 ≤ feeAt b H := ChenTent.Late.Edge102.feeAt_pos b
lemma fee_pos (b : ℕ) (H : ℕ) : 0 < feeAt b H := lt_of_lt_of_le (by norm_num) (feeAt_pos b H)
variable {b : ℕ}
structure Scene (b : ℕ) (N : ℕ) (c : Cell) (ξ : ℝ) : Prop where
  large : 102 ≤ log N
  limited : log N ≤ 104
  top : c.b = log N
  width : c.h = 1/96
  start : 270/3000 * log N ≤ c.Z
  stop : c.Z ≤ 0.0920 * log N
  zmin : 9.375 ≤ c.Z
  floor : log N/3 ≤ c.Y-c.h
  ceil : c.Y ≤ 0.35 * log N
  early : 0.126 * log N ≤ ξ
  late : ξ ≤ 0.20 * log N
  above : 17 ≤ ξ
  level : c.Z = 9.375
  exactCut : ChenTent.Late.Edge102.credit b*c.Z ≤ c.Z-ChenTent.Medium.edge (log N) 3
namespace Scene
variable (d : Scene b N c ξ)
include d
set_option maxHeartbeats 5000000 in
lemma short_mass (G : GRH) : Fourier.mass (c.short N) ≤ allowance b := by
  have hu : log N / 3 ≤ c.Y := by linarith only [d.floor,d.width]
  have hu' : 9.875 ≤ log N / 3 := by linarith only [d.large]
  have hsit : Gate.Site c.Z := by rw [d.level]; exact Gate.site300
  have hh := Gate.mid G hsit hu' (c.short N) (by
    intro q hq
    obtain ⟨hp,hz,h⟩ := ChenTent.Late.Edge102.exact_interval c d.top le_rfl hu hq
    have hq₀ : (0:ℝ) < q := by exact_mod_cast hp.pos
    exact ⟨hp,(lt_log_iff_exp_lt hq₀).mp hz,(log_le_iff_le_exp hq₀).mp h⟩)
  apply hh.trans
  unfold allowance
  rw [←le_sub_iff_add_le,log_le_iff_le_exp (div_pos (by linarith only [hu']) (by linarith only [d.zmin]))]
  rw [d.level]
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num :
    (0:ℝ) ≤ 1.312 - 0.002) 11)
  norm_num [Finset.sum_range_succ,Nat.factorial]
  linarith only [d.limited]
set_option maxHeartbeats 5000000 in
lemma input (G : GRH) {H : ℕ} (_hh : log N ≤ H) : MidInput c N (P ξ) (scaler b N c) (feeAt b H) := by
  have hL : 102 ≤ log N := by linarith only [d.large]
  have hn : 0 < N := by have := ChenTent.Late.Core.Chord.large_nat_edge (N:=N) (by linarith only [hL]); omega
  have hz : 9.375 ≤ c.Z := d.zmin
  have hcut : 2 ≤ c.z := by unfold Cell.z; linarith only [Real.add_one_le_exp c.Z,hz]
  have hξ : 9.875 ≤ ξ := by linarith [d.early]
  have hm : c.Z ≤ ξ := by linarith [d.early,d.stop]
  have hw : ξ ≤ c.Y-c.h := by linarith [d.floor,d.late]
  have hpr : ∀ p, p ∈ P ξ ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp ξ :=
    fun _ => Grid.mem_P_seven hξ
  refine ⟨hn,by linarith,by linarith [d.top],feeAt_pos b H,hcut,hm.trans hw,
    by linarith [d.top,d.floor,d.width],P_seven_nodup ξ,
    fun p hp => ⟨((hpr p).mp hp).1,((hpr p).mp hp).2.1⟩,?_,?_,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left (Grid.v_lower G hξ) (log_natCast_nonneg N))
    rw [←mul_div_assoc,le_div_iff₀ (by linarith)]
    linarith only [d.late,hL]
  · exact S09.scale300_pos G c (by linarith only [hz]) N
  · rw [mul_comm]
    exact ChenTent.Late.Edge102.edge_price G d.large d.limited c d.top d.level b d.exactCut d.floor
  · exact reflected_survival300 d.top.ge hz (by linarith [d.top,d.width,d.floor,d.start])
        hm hw hcut (hm.trans hw) (P_seven_nodup ξ) (P_seven_nodup c.Z) hpr
        (fun _ => Grid.mem_P_base (by linarith only [hz] : 4.875 ≤ c.Z))
end Scene
end
section
variable {b : ℕ}
section
def ratioCode (_b : ℕ) : ℕ := 99990
lemma m_repr (b : ℕ) (H : ℕ) : (priceCode b H:ℝ) = feeAt b H * 100000 := by
  unfold feeAt; ring
lemma ratio_repr (b : ℕ) : (ratioCode b:ℝ) = ratioFee b * 100000 := by
  norm_num [ratioFee,ratioCode]
def discount (_b : ℕ) : ℝ := 0.997234
lemma discount_nonneg (b : ℕ) : 0 ≤ discount b := by norm_num [discount]
lemma gain (d : Scene b N c ξ) : log N - 0.28768 ≤ discount b * c.b := by
  norm_num [discount]
  linarith only [d.top,d.limited]
lemma fee_weight {M A : ℝ} (d : Scene b N c ξ) (G : GRH) (hm : 0 ≤ M) (ha : 0 ≤ A) :
    discount b * (scaler b N c * v (P ξ ++ seven) * M * (1+A) / V N c.z) ≤
      ratioFee b*M*c.Z/ξ*(1+A) := by
  have hz : 9.375 ≤ c.Z := d.zmin
  have hξ := d.above
  have hp : 0 ≤ M*c.Z/ξ*(1+A) := by
    have hx : 0 ≤ ξ := by linarith
    have hy : 0 ≤ c.Z := by linarith
    positivity
  apply (mul_le_mul_of_nonneg_left (S09.scale300_ratio G c d.level hξ hm ha N)
    (discount_nonneg b)).trans
  norm_num [discount,ratioFee]
  simp only [div_eq_mul_inv] at hp ⊢
  linarith only [hp]
def Adequate (b : ℕ) (_N : ℕ) (z : OpeningGroup) : Prop :=
  val z.m ≤ feeAt b z.H ∧ allowance b ≤ val z.W ∧ 99 ≤ z.H
theorem adequate_low (hn : 100000*z.m ≤ 26281*S ∧ 1312*S ≤ 1000*z.W ∧ 99 ≤ z.H)
    (b : ℕ) : Adequate b N z := by
  have hh := hn.1.trans (Nat.mul_le_mul_right S (ChenTent.Late.Edge102.floor_code b))
  have he : (100000:ℝ)*z.m ≤ priceCode b z.H*S := by unfold priceCode; exact_mod_cast hh
  have hw : (1312:ℝ)*S ≤ 1000*z.W := by exact_mod_cast hn.2.1
  rw [m_repr] at he
  refine ⟨?_,?_,hn.2.2⟩
  · rw [val,div_le_iff₀ SpectralChen.Lanes.positive]
    linarith only [he]
  · rw [allowance,val,le_div_iff₀ SpectralChen.Lanes.positive]
    linarith only [hw]
namespace Scene
variable (d : Scene b N c ξ)
include d
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
lemma foundation (G : GRH) (e : Central85.Entry r (normal z)) (hl : r.left ≤ log N)
    (hu : log N ≤ (r.hi:ℝ)/128) (hy : c.Y = (r.iy:ℝ)/128) (hS : allowance b ≤ val z.W)
    (hg : (z.G:ℝ)/z.d ≤ (↑(normal z).G:ℝ)/z.d + 3.21875)
    (hm : 0 < val z.m) (hM : Adequate b N z) :
    Central3.Plan c N (P ξ) ξ r.time z.H (val z.W) (z.G/z.d) (val z.m) (feeAt b z.H) := by
  have hL := d.large
  have hξ : 9.875 ≤ ξ := by linarith [d.early]
  have ht : r.time ≤ log N / 2 := by rw [r.time_eq]; gcongr
  refine Central3.Plan.narrow340 G G.complete (by linarith only [hL]) (d.top.le.trans (hu.trans e.hi))
    d.top.ge ht (cut_big hξ) (by linarith [d.late,d.floor])
    (fun p hp => ((Grid.mem_P_seven hξ).mp hp).2.2)
    ((d.short_mass G).trans hS) d.width ?_ ?_ ?_ ?_ ?_ ?_ hm hM.1
  · unfold Cell.lo; linarith [d.floor,d.large]
  · unfold Cell.U; linarith [d.top,d.ceil,d.stop]
  · unfold Cell.hi Cell.U Cell.lo; linarith [d.top,d.width,d.floor,d.start]
  · linarith [d.top,d.ceil]
  · linarith [d.start]
  · change (z.G:ℝ)/z.d ≤ (r.lo:ℝ)/256-c.b+2*c.Y+3.21875
    have hh := e.gap
    change ((normal z).G:ℝ)/z.d ≤ _ at hh
    linarith only [hg,hh,d.top,hu,hy]
end Scene
end
section
def tr (z : OpeningGroup) (k t : ℕ) := fetch (Central5.terminal z true (depth z) t).u k
def certificate5 (z : OpeningGroup) := checkTables z.K z.n && Central5.verified z true
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
theorem adjusted {R : ℕ} (G : GRH) (e : Central85.Entry r (normal z))
    (hv : z.valid = true) (hi : (certificate5 z) = true) (hd : z.K ∣ 32) (hz : z.d = 256)
    (ha : Central5.accept z true (depth z) R = true)
    (hle : t ≤ R) (hp : pays (Grid.extra z.K t) = true) (hk : r.k z < z.n)
    (hn : 4 ≤ N) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128)
    (d : Scene b N c ((t:ℝ)/z.K))
    (hy : c.Y = (r.iy:ℝ)/128) (hS : allowance b ≤ val z.W) (hpay : Adequate b N z) :
    Cell.tTripleWeight N c.z c.y / B .first N c.z ≤
      ratioFee b*(feeAt b z.H)*c.Z/((t:ℝ)/z.K)*(1+val (tr z (r.k z) t)) := by
  have hξ : 17 ≤ (t:ℝ)/z.K := d.above
  have hx : 9.875 ≤ (t:ℝ)/z.K := by linarith only [hξ]
  have hN : log N ≤ (z.H:ℝ) := hu.trans (show (r.hi:ℝ)/128 ≤ z.H from e.hi)
  have h := d.input G hN
  have hz5 : 5 ≤ c.z := by
    unfold Cell.z
    linarith only [Real.add_one_le_exp c.Z,d.zmin]
  have hg : (z.G:ℝ)/z.d ≤ (↑(normal z).G:ℝ)/z.d + 3.21875 := by
    have hs : (z.G:ℝ) ≤ (↑(normal z).G:ℝ)+824 := by
      exact_mod_cast (show z.G ≤ (normal z).G+824 by unfold normal; simp; omega)
    rw [hz,Nat.cast_ofNat]
    linarith only [hs]
  have p := d.foundation G e hl hu hy hS hg e.hm hpay
  obtain ⟨htab,hcert⟩ := Bool.and_eq_true _ _ |>.mp hi
  have h₀ : Covers (tReflectedSample c N (P ((t:ℝ)/z.K)) 1 (scaler b N c)) ((feeAt b z.H)/0.2814)
      r.time (1/z.K) (outerList ((t:ℝ)/z.K)) opening (view z.n 1.007 (Central5.initial z true)) :=
    Central5.reflected_plan hv htab hcert h hz5 p (SpectralChen.Lanes.split hx)
  have ht : r.time ≤ z.H/2 := by rw [r.time_eq]; linarith only [hN,hl]
  have htrans := Central5.transfer (ref := true) G hv htab hcert hd
    (by linarith only [hx] : 4.875 ≤ (t:ℝ)/z.K) (r:=t) rfl ht
    ha hle hp (div_pos (fee_pos b z.H) (by norm_num) : (0:ℝ) < (feeAt b z.H)/0.2814) h₀ h.finite_product_cap.cap_bound
  have h₁ := h.cut_triple98 hn (by linarith only [d.large]) (discount_nonneg b) (gain d) d.top.ge (by linarith only [d.late] : (t:ℝ)/z.K ≤ 0.2 * log N)
    (fun p hp => ((Grid.mem_P_seven hx).mp hp).2.2) htrans (r.k_fit e.hk)
  rw [Central5.result,view_at _ _ hk] at h₁
  rw [tr,fetch_lane]
  exact h₁.trans (fee_weight d G (fee_pos b z.H).le (val_nonneg _))
end
end
section
def limitCost (_strong : ℕ) : ℕ := 9931000
def paid (D X A Z K T H : ℕ) (strong : ℕ) : Bool :=
  decide (10000000*(2*D*S+X)*(1000*128*T) + 2*ratioCode strong*priceCode strong H*S*Z*K*(S+A)
      ≤ 2*limitCost strong*S^2*(1000*128*T))
theorem cost {D X A Z K T H : ℕ} {b : ℕ} (_hk : 0 < K) (ht : 0 < T)
    (hb : paid D X A Z K T H b = true) :
    val D + units X / 2 +
      ratioFee b*feeAt b H*((Z:ℝ)/128)/((T:ℝ)/K)*(1+val A) ≤
      (limitCost b:ℝ)/10000000 := by
  rw [paid, decide_eq_true_eq] at hb
  have hc : (10000000:ℝ)*(2*D*S+X)*(1000*128*T) + 2*(ratioCode b:ℝ)*priceCode b H*S*Z*K*((S:ℝ)+A)
      ≤ 2*(limitCost b:ℝ)*(S:ℝ)^2*(1000*128*T) := by exact_mod_cast hb
  rw [m_repr,ratio_repr] at hc
  have hs := SpectralChen.Lanes.positive
  unfold units val
  field_simp
  linarith only [hc]
open SignedReflection.Packets.HalfLine.TFinite
def claim (N : ℕ) : Prop := (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ)
set_option maxHeartbeats 5000000 in
theorem lower {b : ℕ} (hn : 4 ≤ N) (d : Scene b N c ξ)
    (h : (1-(limitCost b:ℝ)/10000000 - 0.00008)*B .first N c.z ≤
      (ChenMiddle.count N:ℝ)*(2*(log N-0.6931)/3)) : claim N := by
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log N := by linarith only [d.large]
  have hz : 9.375 ≤ c.Z := d.zmin
  have hv : 0.74096 ≤ V N c.z * c.Z := by
    rw [mul_comm]
    exact (show 0.74096 ≤ Ratio.value c.Z by rw [d.level]; exact Gate.prod300).trans
      (mul_le_mul_of_nonneg_left (Grid.v_le_V_base (by linarith only [hz] : 4.875 ≤ c.Z) N) (by linarith only [hz]))
  have hv' : 0.74096 ≤ V N c.z * (0.0920*log N) :=
    hv.trans (mul_le_mul_of_nonneg_left d.stop (V_pos _ _).le)
  have h₀ := mul_le_mul_of_nonneg_left
    (show log N-0.6931 ≤ 0.9934 * log N by linarith only [d.limited])
    (Nat.cast_nonneg (α:=ℝ) (ChenMiddle.count N))
  have h₁ : (1-(limitCost b:ℝ)/10000000 - 0.00008)*B .first N c.z ≤
      (ChenMiddle.count N:ℝ)*(2*0.9934*log N/3) := by linarith only [h,h₀]
  rw [Rows.B] at h₁
  norm_num [limitCost] at h₁
  apply (div_lt_iff₀ (by positivity : 0 < 74*(log N)^2)).mpr
  linarith only [mul_le_mul_of_nonneg_left hv' hn'.le,
    mul_le_mul_of_nonneg_right h₁ hl.le,hn']
end
section
open SignedReflection.Packets.HalfLine
open TFinite (tS tDebit tNet_to_count)
open Near (Item reaches reaches_spec)
section
def height (z : OpeningGroup) : ℕ := (193*z.H+263)/80
lemma height_upper (h : 0 < z.H) : height z ≤ 6*z.H := by
  unfold height; omega
lemma height_lower (z : OpeningGroup) : 2.4125 * (z.H:ℝ) + 2.3 ≤ height z := by
  have he : 193*z.H+184 ≤ 80*height z := by unfold height;omega
  have hh : 193*(z.H:ℝ)+184 ≤ 80*height z := by exact_mod_cast he
  linarith only [hh]
def accepts (z : OpeningGroup) (L R : ℕ) :=
  decide (z.K ∣ 32 ∧ 1312*S ≤ 1000*z.W ∧ z.d = 256 ∧ 0 < z.H) &&
  (normal z).valid && z.valid && (certificate5 z) && TFlex.verified z (height z) &&
  TFlex.accept z (height z) (depth z) L && Central5.accept z true (depth z) R
def shape (b : ℕ) (z : OpeningGroup) (r : Row) (t L R : ℕ) :=
  decide (r.lower z ≤ L ∧ t ≤ R ∧ r.lower z < r.upper z ∧ r.k z < z.n ∧
      0 < t ∧ 102*128 ≤ r.lo ∧ r.hi ≤ 104*128 ∧ 270*r.hi ≤ 3000*r.iz ∧ 100000*r.iz ≤ 9200*r.lo ∧
      r.hi+4 ≤ 3*r.iy ∧ 20*r.iy ≤ 7*r.lo ∧ 63*r.hi*z.K ≤ 500*128*t ∧ 5*128*t ≤ r.lo*z.K ∧
      17*z.K ≤ t ∧ r.iz = 1200 ∧ 3000*(min b 19800)*r.iz+270*1000000*r.hi ≤ 3000*1000000*r.iz)
def receipt (z : OpeningGroup) (r : Row) (t : ℕ) (b : ℕ) :=
  paid (TFlex.minus r z (height z)) (TFlex.debit r z (height z)) (tr z (r.k z) t) r.iz z.K t z.H b
def pick (r : Row) (_b : ℕ) := 1000000*(3000*r.iz-270*r.hi)/(3000*r.iz)
def rowCheck (z : OpeningGroup) (L R : ℕ) (b : ℕ) (it : Item) :=
  Central85.chkAux it.1 (normal z) && RiseCell.shape (pick it.1 b) z it.1 it.2 L R &&
  pays (Grid.extra z.K (it.1.lower z)) && pays (Grid.extra z.K it.2) &&
  antiCheck z.n (TFlex.one it.1 z (height z)) && receipt z it.1 it.2 (pick it.1 b)
def validBook (z : OpeningGroup) (L R : ℕ) (b : ℕ) (xs : List Item) :=
  accepts z L R && reaches (128*z.H) (128*z.lo) xs && xs.all (rowCheck z L R b)
end
section
variable {L R i j : ℕ} {x y : Pair} {b : ℕ} {xs ys : List Item}
def prJob (z : OpeningGroup) : Job :=
  ⟨z.n,OpeningGroup.capInt false,depth z,z.K,TFlex.initial z (height z)⟩
def refJob (z : OpeningGroup) : Job :=
  ⟨z.n,OpeningGroup.capInt true,depth z,z.K,Central5.initial z true⟩
def localRead (z : OpeningGroup) (L R : ℕ) (b : ℕ) (r : Row) (t : ℕ) (a d : Pair) :=
  Central85.chkAux r (normal z) && RiseCell.shape (pick r b) z r t L R &&
  pays (Grid.extra z.K (r.lower z)) && pays (Grid.extra z.K t) &&
  antiCheck z.n a && paid (fetch a.d (r.k z))
    (charge z.K a.u (r.k z) (r.lower z) (r.upper z)) (fetch d.u (r.k z)) r.iz z.K t z.H (pick r b)
def resumeCheck (z : OpeningGroup) (L R : ℕ) (b : ℕ) (i : ℕ) (x : Pair)
    (j : ℕ) (y : Pair) (xs : List Item) :=
  xs.all fun p =>
    let r := p.1
    let t := p.2
    decide (i ≤ (prJob z).len (r.lower z) ∧ j ≤ (refJob z).len t) &&
      localRead z L R b r t ((prJob z).resume i x (r.lower z))
        ((refJob z).resume j y t)
def RowsOK (z : OpeningGroup) (L R : ℕ) (b : ℕ) (xs : List Item) :=
  xs.all (rowCheck z L R b) = true
theorem restart (hp : (prJob z).Point i x) (hq : (refJob z).Point j y)
    (hv : resumeCheck z L R b i x j y xs = true) :
    RowsOK z L R b xs := by
  apply List.all_eq_true.mpr
  rintro ⟨r,t⟩ h
  have ha := List.all_eq_true.mp hv (r,t) h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨hi,hj⟩,hr⟩ := ha
  rw [hp.finish hi,hq.finish hj] at hr
  exact hr
set_option maxRecDepth 65536 in
theorem RowsOK.entire (f : RowsOK z L R b xs)
    (hp : (prJob z).Point ((prJob z).len L) x)
    (hq : (refJob z).Point ((refJob z).len R) y)
    (hs : decide (z.K ∣ 32 ∧ 1312*S ≤ 1000*z.W ∧ z.d = 256 ∧ 0 < z.H) = true)
    (hn : (normal z).valid = true) (hv : z.valid = true) (hc : (certificate5 z) = true) (hc' : TFlex.verified z (height z) = true)
    (hr : reaches (128*z.H) (128*z.lo) xs = true) : validBook z L R b xs = true := by
  simp only [validBook,accepts,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hs,hn⟩,hv⟩,hc⟩,hc'⟩,hp.guard⟩,hq.guard⟩,hr⟩,f⟩
end
section
variable {L R : ℕ} {b : ℕ}
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
lemma scene_of_shape (e : Central85.Entry r (normal z)) (hs : RiseCell.shape b z r t L R = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    ∃ c, Scene b N c ((t:ℝ)/z.K) ∧ c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 := by
  unfold RiseCell.shape at hs
  obtain ⟨_,_,_,_,_,ha,hlim,hz,hz₂,hy,hY,hx,hX,htop,hlev,hcredit⟩ := of_decide_eq_true hs
  have ha' : (102:ℝ)*128 ≤ r.lo := by exact_mod_cast ha
  have hlim' : (r.hi:ℝ) ≤ 104*128 := by exact_mod_cast hlim
  have hz' : (270:ℝ)*r.hi ≤ 3000*r.iz := by exact_mod_cast hz
  have hz₂' : (100000:ℝ)*r.iz ≤ 9200*r.lo := by exact_mod_cast hz₂
  have hy' : (r.hi:ℝ)+4 ≤ 3*r.iy := by exact_mod_cast hy
  have hY' : (20:ℝ)*r.iy ≤ 7*r.lo := by exact_mod_cast hY
  have hx' : (63:ℝ)*r.hi*z.K ≤ 500*128*t := by exact_mod_cast hx
  have hX' : (5:ℝ)*128*t ≤ (r.lo:ℝ)*z.K := by exact_mod_cast hX
  unfold Row.left at hl
  have hL : 102 ≤ log N := by linarith only [ha',hl]
  have hk : (0:ℝ) < z.K := Nat.cast_pos.mpr e.hk
  let c : Cell := ⟨(r.iz:ℝ)/128,(r.iy:ℝ)/128,log N,1/96,by norm_num,by linarith only [hL],
    by linarith only [hl,hu,e.zmax,hy',hL]⟩
  refine ⟨c,⟨hL,by linarith only [hlim',hu],rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · change 270/3000 * log N ≤ (r.iz:ℝ)/128; linarith only [hz',hu]
  · change (r.iz:ℝ)/128 ≤ 0.0920 * log N; linarith only [hl,hz₂']
  · change 9.375 ≤ (r.iz:ℝ)/128;rw [hlev];norm_num
  · change log N / 3 ≤ (r.iy:ℝ)/128 - 1/96; linarith only [hy',hu]
  · change (r.iy:ℝ)/128 ≤ 0.35 * log N; linarith only [hY',hl]
  · rw [le_div_iff₀ hk]; linarith only [hx',mul_le_mul_of_nonneg_right hu hk.le]
  · rw [div_le_iff₀ hk]; linarith only [hX',mul_le_mul_of_nonneg_right hl hk.le]
  · rw [le_div_iff₀ hk]
    exact_mod_cast htop
  · change ((r.iz:ℝ)/128) = 9.375
    rw [hlev]
    norm_num
  · have he : (3000:ℝ)*(↑(min b 19800):ℝ)*r.iz+270*1000000*r.hi ≤
        3000*1000000*r.iz := by exact_mod_cast hcredit
    change ((↑(min b 19800):ℝ)/1000000)*((r.iz:ℝ)/128) ≤
      (r.iz:ℝ)/128-ChenTent.Medium.edge (log N) 3
    norm_num [ChenTent.Medium.edge,ChenTent.Medium.num] at he ⊢
    linarith only [he,hu]
lemma scene_win (d : Scene b N c ξ) : 1 ≤ c.z ∧ c.z ≤ c.y ∧ (N:ℝ) ≤ c.z*c.y^3 := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr (by have := ChenTent.Late.Core.Chord.large_nat_edge (N:=N) (by linarith only [d.large]); omega)
  unfold Cell.z Cell.y
  have hZ : 0 ≤ c.Z := by linarith only [d.large,d.start]
  refine ⟨one_le_exp_iff.mpr hZ,exp_le_exp.mpr c.zy,?_⟩
  rw [← Real.exp_nat_mul,← exp_add,← log_le_iff_le_exp hp]
  norm_num
  linarith only [hZ,d.floor,d.width]
lemma factors (h : accepts z L R = true) :
    z.K ∣ 32 ∧ 1.312 ≤ val z.W ∧ z.d = 256 ∧ 0 < z.H := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hk,hw,hd,hm⟩ := h.1.1.1.1.1.1
  have hw' : (1312:ℝ)*S ≤ 1000*z.W := by exact_mod_cast hw
  have hS := SpectralChen.Lanes.positive
  refine ⟨hk,?_,hd,hm⟩
  · rw [val,le_div_iff₀ hS]; linarith only [hw']
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
lemma verified_inputs (G : GRH) (hreg : Adequate (pick r b) N z) (h : accepts z L R = true)
    (hc : rowCheck z L R b (r,t) = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    Central85.Entry r (normal z) ∧ TFlex.Fact85 N r (normal z) (height z) ∧ ∃ c, Scene (pick r b) N c ((t:ℝ)/z.K) ∧
      c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 ∧
      val (TFlex.minus r z (height z)) + units (TFlex.debit r z (height z))/2 +
        Cell.tTripleWeight N c.z c.y / B .first N c.z ≤ (limitCost (pick r b):ℝ)/10000000 := by
  obtain ⟨hk,_,hd,hm⟩ := factors h
  simp only [rowCheck,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨he,hf⟩,hp⟩,hq⟩,hi⟩,hb⟩ := hc
  have e := Central85.entry_of he
  obtain ⟨c,d,hZ,hY⟩ := scene_of_shape e hf hl hu
  have hn : 4 ≤ N := by have := ChenTent.Late.Core.Chord.large_nat_edge (N:=N) (by linarith only [d.large]); omega
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := of_decide_eq_true hf
  simp only [accepts,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨_,hnorm⟩,hv⟩,hcert⟩,hval⟩,ha⟩,ha'⟩ := h
  have htab := (Bool.and_eq_true _ _ |>.mp hcert).1
  refine ⟨e,TFlex.verified_fact85 (z:=normal z) G (height_upper hm) hnorm htab hval ha h₁ hp hk e h₃ h₄ hi,c,d,hZ,hY,?_⟩
  have hx := adjusted G e hv hcert hk hd ha' h₂ hq h₄ hn hl hu d hY hreg.2.1 hreg
  rw [hZ] at hx
  apply (add_le_add le_rfl hx).trans
  exact cost (H:=z.H) (K:=z.K) e.hk h₅ hb
end
section
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem claim_book {L R : ℕ} {b : ℕ} {xs : List Item}
    (h : validBook z L R b xs = true) (he : Even N) (hreg : ∀ b, Adequate b N z)
    (hl : (z.lo:ℝ) ≤ log N) (hu : log N < (z.H:ℝ)) :
    claim N := by
  simp only [validBook,Bool.and_eq_true] at h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
  obtain ⟨⟨r,t⟩,hi,ha,hb⟩ := reaches_spec (x:=log N) h₂
    (by push_cast; linarith only [hl]) (by push_cast; linarith only [hu])
  obtain ⟨e,hf,c,d,hz,hy,hcost⟩ :=
    verified_inputs ChenTent.lines (hreg (pick r b)) h₁ (List.all_eq_true.mp h₃ (r,t) hi) ha hb
  have hn : 4 ≤ N := by have := ChenTent.Late.Core.Chord.large_nat_edge (N:=N) (by linarith only [d.large]); omega
  have hsit : Gate.Site (r.iz/128) := by rw [←hz,d.level]; exact Gate.site300
  have hprod : 0.738 / ((r.iz:ℝ)/128) ≤ v (P (r.iz/128) ++ seven) := by
    rw [←hz,d.level,div_le_iff₀ (by norm_num)]
    have hh := Gate.prod300
    rw [Ratio.value] at hh
    linarith only [hh]
  have hExp {x : ℝ} {u v m : ℕ} (hv : 0 < v) (hm : 0 < m) (hx : x = (u:ℝ)/v)
      (hp : m*SpectralChen.Resolvent.Finite.prec ≤ SpectralChen.Resolvent.Finite.lower u v) : (m:ℝ) ≤ exp x := by
    rw [hx]
    exact (log_le_iff_le_exp (by positivity : 0 < (m:ℝ))).mp (log_bound hm hv hp)
  have hc : 0.501*(1+0.011*9.375) ≤ 0.00007*0.738*exp 9.375 := by
    have h₁ := hExp (x:=9.375) (u:=9375) (v:=1000) (m:=11781)
      (by decide) (by decide) (by norm_num) (by decide +kernel)
    linarith only [h₁]
  have hq : 0.276*(102:ℝ)^2 ≤ 0.00001*7*exp (0.18*102) := by
    have h₂ := hExp (x:=0.18*102) (u:=1836) (v:=100) (m:=80000000)
      (by decide) (by decide) (by norm_num) (by decide +kernel)
    linarith only [h₂]
  obtain ⟨hp,hd⟩ := TFlex.ordinary_book_precise_fold (z:=normal z)
    (L:=102) (Z₀:=9.375) (c:=0.00007) (d:=0.00001) ChenTent.lines he hn
    (factors h₁).1 (Or.inr (Or.inl hsit)) hprod (by
      change 80 ≤ (z.H:ℝ)
      exact_mod_cast (le_trans (by decide : 80 ≤ 99) (hreg b).2.2)) e ha hb
    d.large (by rw [←hz,d.level]) (height_lower z) hf
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc hq
  change B .first N (exp (r.iz/128)) * (1 - val (TFlex.minus r z (height z))) ≤ _ at hp
  have hz' : c.z = exp (r.iz/128) := congrArg exp hz
  have hy' : c.y = exp (r.iy/128) := congrArg exp hy
  change tDebit N (exp (r.iz/128)) (exp (r.iy/128)) ≤ B .first N (exp (r.iz/128)) * (units (TFlex.debit r z (height z))/2 + _) at hd
  rw [←hz'] at hp hd
  rw [←hy'] at hd
  have hB := B_pos hn Rows.Window.first c.z
  have hh := mul_le_mul_of_nonneg_right hcost hB.le
  rw [add_mul,div_mul_cancel₀ _ hB.ne'] at hh
  apply lower hn d
  apply le_trans _ (TFinite.tNet_to_count_cut6931 hn (scene_win d))
  linarith only [hh,hp,hd]
end
end
end RiseCell
namespace Tilt
namespace CutKernelTiltExtend104
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨104,105,32,1681,1139095453750817,5710564327505791,5261,256,5071301152310949,219670008360⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hn : (normal setup).valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : certificate5 setup = true := by decide +kernel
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
def p163:CPX p:=by
 have h:=prep p160 3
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
def block0:=openRows 16 13312 0xc022000c422000c422000c422000c422000c422000c822000c822000c822000c822000c822000c822000cc22000cc22000cc22000cc220
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 316 544 0 block0 :=
  restart p160.ok q384.ok (by decide +kernel)
def table := block0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 316 544 0 table = true :=
  b0.entire p163.ok q391.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end CutKernelTiltExtend104
section
open Real
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem effective_104 (N : ℕ) (he : Even N) (hl : 104 ≤ log N) :
    (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ) := by
  rcases lt_or_ge (log N) 105 with h105|h105
  · exact claim_book (N:=N) CutKernelTiltExtend104.verified he
      (adequate_low (by decide +kernel))
      (by change ((104:ℕ):ℝ) ≤ log N;norm_num;exact hl)
      (by change log N < ((105:ℕ):ℝ);norm_num;exact h105)
  exact Cent.effective_105 N he h105
end
end Tilt
namespace RiseCell
namespace CutKernelRiseCellExtend103
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨103,104,32,1665,1183591018069238,5908722711110093,5218,256,5158538688426310,238915715108⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hn : (normal setup).valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : certificate5 setup = true := by decide +kernel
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
def p147:CPX p:=by
 have h:=prep p128 19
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
def block0:=openRows 16 13184 0x8c220008c22000902200090220009022000902200090220009422000942200094220009422000942200094220009822000982200098220
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 300 544 0 block0 :=
  restart p128.ok q384.ok (by decide +kernel)
def table := block0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 300 544 0 table = true :=
  b0.entire p147.ok q391.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end CutKernelRiseCellExtend103
section
open Real
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem effective_103 (N : ℕ) (he : Even N) (hl : 103 ≤ log N) :
    (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ) := by
  rcases lt_or_ge (log N) 104 with h104|h104
  · exact claim_book (N:=N) CutKernelRiseCellExtend103.verified he
      (adequate_low (by decide +kernel))
      (by change ((103:ℕ):ℝ) ≤ log N;norm_num;exact hl)
      (by change log N < ((104:ℕ):ℝ);norm_num;exact h104)
  exact Tilt.effective_104 N he h104
end
namespace CutKernelRiseCellExtend102
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨102,103,32,1649,1183591018069238,5908722711110093,5175,256,5158538688426310,259847574786⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hn : (normal setup).valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : certificate5 setup = true := by decide +kernel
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
def p147:CPX p:=by
 have h:=prep p128 19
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
def block0:=openRows 16 13056 0x982200098220009c220009c220009c220009c220009c220009c22000a022000a022000a022000a022000a022000a022000a422000a4220
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 300 544 0 block0 :=
  restart p128.ok q384.ok (by decide +kernel)
def table := block0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 300 544 0 table = true :=
  b0.entire p147.ok q391.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end CutKernelRiseCellExtend102
section
open Real
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem effective_102 (N : ℕ) (he : Even N) (hl : 102 ≤ log N) :
    (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ) := by
  rcases lt_or_ge (log N) 103 with h103|h103
  · exact claim_book (N:=N) CutKernelRiseCellExtend102.verified he
      (adequate_low (by decide +kernel))
      (by change ((102:ℕ):ℝ) ≤ log N;norm_num;exact hl)
      (by change log N < ((103:ℕ):ℝ);norm_num;exact h103)
  exact effective_103 N he h103
end
end RiseCell
end Reciprocal.S09
end SignedReflection
section
namespace SignedReflection.Reciprocal.S09.RiseCell
open Real
theorem count_102 (N : ℕ) (he : Even N) (hl : 102 ≤ log N) : 0 < ChenMiddle.count N := by
  have h : 0 < (ChenMiddle.count N : ℝ) := lt_of_le_of_lt (by positivity) (effective_102 N he hl)
  exact_mod_cast h
end SignedReflection.Reciprocal.S09.RiseCell
end
end
