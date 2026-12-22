import Conjectures.Goldbach.ZwsAllSpectral.High102P04

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Central-window estimates adapted from Zhe Wei, Higgsinos/goldbach,
c8c2428650c432de7b09617d66e92834a3c541fa and 703156dfeb188208565562c46b77f446c3f0462a,
Apache-2.0. Grouped proofs and compact interval witnesses. -/
noncomputable section
namespace SignedReflection
namespace Packets.HalfLine.TFinite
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
section
set_option maxHeartbeats 5000000 in
private lemma lower_step {g l a b a₀ b₀ C : ℝ}
    (hg : 0 ≤ g) (hg' : g ≤ 1/2) (hl : 0 ≤ l) (hl' : l ≤ 1/100)
    (hc : 0 ≤ C)
    (ha : -1.1*l*(g*C) ≤ a-a₀) (hb : |b-b₀| ≤ 2*l*C)
    (ha₀ : -(g*C)/100 ≤ a₀) (hb₀ : |b₀| ≤ C) :
    -2.2*l*(g*C) ≤ (1+g*l)*a - g*l*b - a₀ := by
  have hgc := mul_nonneg hg hc
  have hu : -0.021*C ≤ a := by
    linarith only [ha,ha₀,mul_le_mul_of_nonneg_right hl' hgc,
      mul_le_mul_of_nonneg_right hg' hc,hc]
  have hv : b ≤ 1.02*C := by
    linarith only [(abs_le.mp hb).2,(abs_le.mp hb₀).2,mul_le_mul_of_nonneg_right hl' hc]
  have hgl := mul_nonneg hg hl
  linarith only [ha,mul_le_mul_of_nonneg_left hu hgl,mul_le_mul_of_nonneg_left hv hgl,
    mul_nonneg hgl hc]
variable {N : ℕ} {A : List ℕ} {F : Average} {C : ℝ}
def Mild (N : ℕ) (F : Average) (A : List ℕ) (C : ℝ) : Prop :=
  ∀ J : List ℕ, J.Sublist A → -(C*(J.map g).prod)/100 ≤ F (bits N J)
set_option maxHeartbeats 5000000 in
theorem all_lower (h : HitsBound N F A C) (hm : Mild N F A C) (hc : 0 ≤ C)
    (hA : ∀ p ∈ A, 3 ≤ p) {l : ℕ → ℝ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ 1/100 ∧ l (i+1) = l i / 2) (i : ℕ) :
    -2.2*l i*(C*(A.map g).prod) ≤ F (packet (hit N) g l i A) - F (bits N A) := by
  induction A generalizing F C i with
  | nil =>
    have he : packet (hit N) g l i [] = bits N [] := by
      funext ω; simp [packet,bits]
    rw [he,sub_self]
    simp only [List.map_nil,List.prod_nil,mul_one]
    have := (hl i).1
    linarith only [mul_nonneg this hc]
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
    have hm₁ : Mild N G A (g p*C) := by
      intro J hJ
      have hj := hm (p::J) (List.Sublist.cons_cons p hJ)
      have he : G (bits N J) = F (bits N (p::J)) := by
        unfold G
        rw [restrictBy_apply]
        congr 1
      rw [he]
      simpa only [List.map_cons,List.prod_cons,mul_assoc,mul_left_comm,mul_comm] using hj
    have hp₀ := all_error h₀ hc ha hl (i+1)
    have hp₁ := ih h₁ hm₁ (mul_nonneg hg hc) ha (i+1)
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
    apply lower_step hg hg' (hl i).1 (hl i).2.1 (mul_nonneg hc hprod)
      (b₀ := F (bits N A)) (a := G (packet (hit N) g l (i+1) A))
    · rw [(hl i).2.2,mul_assoc (g p)] at hp₁
      linarith only [hp₁]
    · rw [(hl i).2.2] at hp₀
      linarith only [hp₀]
    · rw [←mul_assoc]
      exact hm₁ A (List.Sublist.refl A)
    · exact h₀ A (List.Sublist.refl A)
end
section
variable {A : List ℕ}
variable {D : Sample} {s cap k : ℝ} {R J I : List ℕ} (h : Lattice D s cap k R)
include h
set_option maxHeartbeats 5000000 in
theorem lower_cap (hbig : 100 ≤ k) (hpay : 2.2*D.lam 1*k ≤ 0.0005*v R)
    (he : R = J ++ I) (ha : A.Sublist J) (hact : ∀ p ∈ A, ¬p ∣ D.N) :
    -value D s I A ≤ 1.0005 := by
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
  have hmild : Mild D.N (restrictBy (D.μ - D.μ₀) (prefixMask D.N I)) A
      (k * unitPrice D s) := by
    intro K hj
    have hJ := g_product_pos (A:=K) fun p hp => ho p (hj.subset hp)
    have hact' := fun p hp => hact p (hj.subset hp)
    obtain ⟨a,_⟩ := h.actual J I K he (hj.trans ha) hact'
    obtain ⟨_,d,_⟩ := h.reference J I K he (hj.trans ha) hact'
    change _ ≤ D.μ (joint D.N I K) - D.μ₀ (joint D.N I K)
    linarith only [a,d,mul_le_mul_of_nonneg_right hbig (mul_pos hu hJ).le]
  obtain ⟨a,_⟩ := h.actual J I A he ha hact
  obtain ⟨_,_,d⟩ := h.reference J I A he ha hact
  have hE := all_lower hbound hmild (mul_pos hk hu).le ho (lam_small h.large) 1
  let W := D.μ (joint D.N I A) - D.μ₀ (joint D.N I A)
  have hF : -2.2*D.lam 1*k*s ≤ E D I A - D.factor A * W := by
    unfold E SpectralChen.SignedStep.measure
    rw [←mul_sub]
    apply le_trans _ (mul_le_mul_of_nonneg_left hE hf)
    have hl := (lam_small h.large 1).1
    calc
      _ ≤ (-2.2*D.lam 1*k) * (D.factor A * (unitPrice D s * (A.map g).prod)) := by
        rw [hcancel]
        exact mul_le_mul_of_nonpos_left (div_le_self hs.le h.scale)
          (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hl) hk.le)
      _ = _ := by ring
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
  have hsmall := hpay.trans (mul_le_mul_of_nonneg_left hV (by norm_num))
  unfold W at hF
  have hM : D.factor A * D.μ₀ (joint D.N I A) ≤ v I * s := calc
    _ ≤ _ := mul_le_mul_of_nonneg_left d hf
    _ = (D.C * v I) * (D.factor A * (unitPrice D s * (A.map g).prod)) := by ring
    _ = _ := by rw [hcancel]; field_simp
  unfold value
  rw [←neg_div,div_le_iff₀ (by positivity)]
  linarith only [hF,hM,mul_nonneg hf a,mul_le_mul_of_nonneg_right hsmall hs.le]
theorem tight (hbig : 100 ≤ k) (hpay : 2.2*D.lam 1*k ≤ 0.0005*v R) :
    Cap D s 1.0005 R :=
  fun _ _ _ he ha hact => lower_cap h hbig hpay he ha hact
theorem initial {t h' U : ℝ} (hcap : Cap D s 1.0005 R)
    (hu : k + 4*D.lam 1*k ≤ U) :
    Covers D s t h' R [] (fun _ => (U,1.0005)) := by
  intro A ha hact _ _
  have hr := h.pair (I:=[]) (J:=R) (by simp) ha hact
  exact ⟨le_trans (by simpa [v] using hr.2) hu,hcap R [] A (by simp) ha hact⟩
end
section
open SpectralChen.Intervals.Rows.Quadratic.Local
variable {N q d : ℕ} {I J : List ℕ}
set_option maxHeartbeats 5000000 in
lemma masked_cap (hn : 4 ≤ N) (hd : 0 < d) :
    0 ≤ ap N d (masked N I (weight N)) ∧
    ap N d (masked N I (weight N)) ≤ ((N:ℝ)/d) * (log N/2) := by
  let w := masked N I (weight N)
  have hw (t : ℕ) (ht : t < N) : 0 ≤ w t ∧ w t ≤ 2 * log N / 3 ∧
      (w t ≠ 0 → N ≤ 4*t) := by
    have hp := ChenTent.clean_nonneg (by omega : 0 < N/4) N t
    have hu := t_prime_clean_bound hn ht
    have hL := log_natCast_nonneg N
    unfold w masked weight
    rw [mask_value _ ht]
    split
    · rw [mul_one]
      refine ⟨by positivity,div_le_div_of_nonneg_right hu (by norm_num),?_⟩
      intro h
      exact (ChenTent.clean_support hn (fun he => h (by simp [he]))).2.2.2.1
    · simp only [mul_zero,le_refl,ne_eq,not_true_eq_false,false_implies,and_true,true_and]
      positivity
  let s := ((range N).filter (fun t => d ∣ N-t)).filter (fun t => w t ≠ 0)
  have ht (t : ℕ) (h : t ∈ s) : t < N ∧ d ∣ N-t ∧ N ≤ 4*t := by
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    obtain ⟨hc,hd'⟩ := mem_filter.mp ha
    exact ⟨mem_range.mp hc,hd',(hw _ (mem_range.mp hc)).2.2 hb⟩
  have hc : s.card ≤ 3*N / (4*d) := by
    have hi : s.card ≤ (Icc 1 (3*N/(4*d))).card := by
      refine card_le_card_of_injOn (fun t => (N-t)/d) ?_ ?_
      · intro t h
        obtain ⟨hl,he,hn'⟩ := ht t h
        refine mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr
          (by simpa using Nat.le_of_dvd (by omega : 0 < N-t) he),?_⟩
        rw [Nat.le_div_iff_mul_le (by omega),mul_comm,mul_assoc,Nat.mul_div_cancel' he]
        omega
      · intro t h u h' e
        obtain ⟨hl,he,_⟩ := ht t h
        obtain ⟨hl',he',_⟩ := ht u h'
        have hmul := congrArg (fun n : ℕ => d*n) e
        change d*((N-t)/d) = d*((N-u)/d) at hmul
        rw [Nat.mul_div_cancel' he,Nat.mul_div_cancel' he'] at hmul
        omega
    simpa using hi
  have hc' : (s.card:ℝ) ≤ ((3*N:ℕ):ℝ)/((4*d:ℕ):ℝ) :=
    (Nat.cast_le.mpr hc).trans Nat.cast_div_le
  have he : ap N d w = ∑ t ∈ s, w t := by
    unfold ap s
    rw [←sum_filter]
    symm
    apply sum_subset (filter_subset _ _)
    intro t h h'
    exact by_contra fun hw' => h' (mem_filter.mpr ⟨h,hw'⟩)
  change 0 ≤ ap N d w ∧ ap N d w ≤ _
  rw [he]
  refine ⟨sum_nonneg fun t h => (hw _ (ht t h).1).1,?_⟩
  have hL := log_natCast_nonneg N
  calc
    _ ≤ ∑ _t ∈ s, 2 * log N/3 := sum_le_sum fun t h => (hw _ (ht t h).1).2.1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right hc' (by positivity)).trans_eq
      push_cast
      ring
set_option maxHeartbeats 5000000 in
theorem prime_mask (I : List ℕ) (hn : 4 ≤ N) (hq : 0 < q)
    (hc : q.Coprime J.prod) (hJ : J.Nodup) (hp : ∀ p ∈ J, Nat.Prime p)
    (ha : ∀ p ∈ J, ¬p ∣ N) (ho : ∀ p ∈ J, 3 ≤ p) :
    0 ≤ average N q (joint N I J) ∧
    average N q (joint N I J) ≤ 3*log N * (1 / q.totient) * (J.map g).prod := by
  rw [observe hc hJ hp ha]
  have hj := list_primes_pos hp
  have hq' := Nat.totient_pos.mpr hq
  have hφ : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hg := prod_nat_g ho
  have hℓ := log_natCast_nonneg N
  have hN : 0 < N := by omega
  obtain ⟨hl,hu⟩ := masked_cap (I:=I) hn (Nat.mul_pos hq hj)
  refine ⟨by positivity,(div_le_div_of_nonneg_right hu (by positivity)).trans ?_⟩
  rw [Nat.cast_mul q J.prod]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hφ hℓ,
    mul_le_mul_of_nonneg_left hg (mul_nonneg (Nat.cast_nonneg q) hℓ)]
end
section
variable {N q b : ℕ} {z w r t : ℝ} {P J I : List ℕ} {U : Bounds}
set_option maxHeartbeats 5000000 in
theorem lattice (hn : 4 ≤ N)
    (hq : 0 < q) (hL : 1 ≤ log N)
    (hP : (P ++ seven).Nodup)
    (hcover : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hpr : ∀ p ∈ P ++ seven, q.Coprime p)
    (hmin : 7 ≤ log N * v (P ++ seven)) :
    Lattice (data N q z P) 1
      1.002 (3 * log N) (P ++ seven) := by
  have hv : prob N (P ++ seven) = V N z := by
    have h := reference_value (N:=N) (q:=1) hP hcover
    simpa [primeReference,prob] using h
  have ho : ∀ p ∈ P ++ seven, 3 ≤ p := fun p hp => ((hcover p).mp hp).2.1
  have hu := prob_range (N:=N) hP ho
  rw [hv] at hu
  have hpv := hu.2.2
  have hp : ∀ p ∈ P ++ seven, Nat.Prime p := fun p hm => ((hcover p).mp hm).1
  have hu' : unitPrice (data N q z P) 1 =
      1/(q.totient:ℝ) := by simp [unitPrice,data,Sample.M]
  refine ⟨hL,(one_le_div hpv).mpr hu.1,by norm_num,hq,ho,
    by linarith only [hL],?_,?_,?_⟩
  · simp only [Sample.lam,Sample.L,data]
    have h : 0 < log N := by linarith
    field_simp
    linarith only [hmin]
  · intro J I A he ha hact
    rw [hu']
    have hs := ha.trans (show J.Sublist (P ++ seven) by rw [he]; exact List.sublist_append_left _ _)
    exact prime_mask I hn hq (list_coprime fun p hm => hpr p (hs.subset hm))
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
end
section
open SpectralChen.Intervals.Rows.Quadratic.Local
variable {N d q b k : ℕ} {H z t h l r w : ℝ} {P J I K A : List ℕ} {U : Bounds}
set_option maxHeartbeats 5000000 in
lemma band_price3 [NeZero d] (hL : 106 ≤ log N) (hu : log N ≤ H) (hd : (d:ℝ) ≤ √N) :
    Band N d (weight N) ((N:ℝ)/6) (√N * (eta * (3*H/2) + 0.601)) := by
  have hn := ChenTent.Middle.size hL
  intro χ
  have hχ := ChenTent.Spectral.clean_bound hL hd χ
  have he : transform N (weight N) χ =
      transform N (ChenTent.clean N (N/4)) χ / 3 := by
    unfold transform weight
    rw [sum_div]
    apply sum_congr rfl
    intro n _
    push_cast
    ring
  have hc : ‖ChenTent.center (N/4) χ.conductor / 3 -
      (if χ = 1 then (((N:ℝ)/6:ℝ):ℂ) else 0)‖ ≤ 1 := by
    unfold ChenTent.center
    simp only [← DirichletCharacter.eq_one_iff_conductor_eq_one]
    split
    · rw [show (2*(↑(N/4:ℕ):ℂ)/3 - (((N:ℝ)/6:ℝ):ℂ)) =
          ((2*(↑(N/4:ℕ):ℝ)/3 - (N:ℝ)/6:ℝ):ℂ) by push_cast; ring,
          Complex.norm_real,Real.norm_eq_abs,abs_le]
      have hu' : (N:ℝ) ≤ 4*((N/4:ℕ):ℝ)+3 := by exact_mod_cast (show N ≤ 4*(N/4)+3 by omega)
      have hl : 4*((N/4:ℕ):ℝ) ≤ N := by exact_mod_cast (show 4*(N/4) ≤ N by omega)
      constructor <;> linarith only [hu',hl]
    · norm_num
  rw [he]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (ChenTent.center (N/4) χ.conductor/3) _).trans
  rw [←sub_div,norm_div]
  norm_num at hc ⊢
  unfold eta
  have hs := ChenTent.Middle.root_size (by omega : 10^8 ≤ N)
  linarith only [hχ,hc,hs,mul_le_mul_of_nonneg_left hu (sqrt_nonneg N),
    mul_le_mul_of_nonneg_left hL (sqrt_nonneg N)]
set_option maxHeartbeats 5000000 in
theorem slice3 (B : Base N q b z P) (hL : 106 ≤ log N) (hu : log N ≤ H)
    (hR : P ++ seven = K ++ I) (hJ : J.Nodup) (hs : J ⊆ K) (ha : ∀ p ∈ J, ¬ p ∣ N)
    (h : ((I.prod*(q*J.prod):ℕ):ℝ) ≤ √N) :
    |(average N q - primeReference P q) (joint N I J)| ≤
       2^I.length * v I * (6/√N * (eta * (3*H/2) + 0.601)) := by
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
  have hc := Nat.coprime_mul_iff_right.mpr ⟨B.unit,list_coprime (J:=J)
    (fun p hv => ((hj p hv).coprime_iff_not_dvd.mpr (ha p hv)).symm)⟩
  have het : 0 ≤ eta := by unfold eta; norm_num
  have hll : 0 ≤ H := by linarith
  have hw := (band_price3 hL hu h).masked_ap hid hh (by positivity)
    (support hL h) hc
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr B.hn
  have hφ : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr B.positive)
  have hφ' : 0 < (J.prod.totient:ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (list_primes_pos hj))
  have heq : 1/(q.totient:ℝ) * (prob N I * (J.map g).prod) =
      (prob N I * ((N:ℝ)/6) / (q*J.prod).totient) / ((N:ℝ)/6) := by
    rw [Nat.totient_mul hqj,Nat.cast_mul,← totient_list hJ hj]
    field_simp
  rw [LinearMap.sub_apply,observe hqj hJ hj ha,
    joint_reference hR B.nodup hJ hs ha,heq,← sub_div,abs_div,
    abs_of_pos (by positivity : 0 < (N:ℝ)/6)]
  apply (div_le_div_of_nonneg_right hw (by positivity : 0 ≤ (N:ℝ)/6)).trans
  have hsqrt : 0 < √N := by positivity
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt hn.le]
set_option maxHeartbeats 5000000 in
theorem price3 (B : Base N q b z P) (hL : 106 ≤ log N)
    (hR : P ++ seven = K ++ I) (ha : A.Sublist K)
    (ht : t ≤ log N / 2) (hr : log N ≤ r) (hl : log I.prod ≤ l) (hk : l ≤ k*h)
    (hfit : Fits (data N q z P) t h A k) :
    |value (data N q z P) 1 I A| ≤ primePrice h (3*r) I k := by
  let D := data N q z P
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
  have hr' : 0 ≤ r := by linarith only [hr,hL]
  have hb : 0 ≤ eta * (3*r/2) + 0.601 := by positivity
  have hdens : 1 ≤ D.C * D.M := B.density (key:=0)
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
  obtain ⟨hcap,hcut⟩ := SignedReflection.Packets.FinitePrime.cutoff B.hn hj hi ht (hlog.trans hfe) hl hk
  exact slice3 B hL hr hR hJ hjs hact hcap
theorem improve3 (B : Base N q b z P) (hL : 106 ≤ log N)
    (ht : t ≤ log N / 2) (hr : log N ≤ r) (he : P ++ seven = J ++ I)
    (hc : Covers (data N q z P) 1 t h J I U) :
    Covers (data N q z P) 1 t h J I (SpectralChen.Resolvent.Finite.cut h (primePrice h (3*r)) I U) := by
  intro A ha hact k hk
  have hu := hc A ha hact k hk
  unfold SpectralChen.Resolvent.Finite.cut
  split
  · rename_i hl
    have hh := price3 B hL he ha ht hr le_rfl hl hk
    exact ⟨le_min hu.1 ((le_abs_self _).trans hh),
      le_min hu.2 ((neg_le_abs _).trans hh)⟩
  · exact hu
set_option maxHeartbeats 5000000 in
theorem head3 (B : Base N q b z P) (hL : 106 ≤ log N) (hn : 4 ≤ N)
    (ht : t ≤ log N / 2) (hr : log N ≤ r) (he : P ++ seven = J ++ I)
    (hmin : 7 ≤ log N * v (P ++ seven))
    (hh : Head 1.0005 w r (6*r) (primePrice w (3*r)) I U) :
    Covers (data N q z P) 1 t w J I U ∧ Cap (data N q z P) 1 1.0005 (P ++ seven) := by
  have hcap := lattice hn B.positive (by linarith only [B.low])
    B.nodup B.cover B.clear hmin
  have hc : Cap (data N q z P) 1 1.0005 (P ++ seven) := by
    apply tight hcap (by linarith only [hL])
    simp only [Sample.lam,Sample.L,data]
    have h : 0 < log N := by linarith
    field_simp
    linarith only [hmin]
  refine ⟨hh.covers hcap.coeff (by linarith only [hr,ht]) he hcap.odd hc ?_
    (fun he hu => improve3 B hL ht hr he hu),hc⟩
  apply initial hcap hc
  have hu := (lam_small hcap.large 1).2.1
  linarith only [hr,hL,mul_le_mul_of_nonneg_right hu (log_natCast_nonneg N)]
end
section
open SpectralChen.Intervals.Rows.Ordered.Grid (mem_P_seven)
namespace Ordinary3
variable {N q b i j k : ℕ} {Z Y t X : ℝ} {z : OpeningGroup} {W : Bounds}
    (h : Ordinary3 N Z Y t i j z W)
include h
theorem grid_pos : 0 < z.K := h.positive
theorem base (hq : 0 < q) (hu : N.Coprime q) (hb : b ∣ q)
    (hv : ∀ p, Nat.Prime p → p ∣ q → p = b)
    (hc : ∀ p ∈ P Z ++ seven, q.Coprime p) : Base N q b (exp Z) (P Z) :=
  ⟨by have := h.geo.hn; omega, by linarith only [h.geo.low],
    exp_le_exp.mpr h.geo.zmax,P_seven_nodup _,fun _ => mem_P_seven h.geo.zmin,
    hq,hu,hb,hv,hc⟩
theorem base_one : Base N 1 1 (exp Z) (P Z) := by
  apply h.base (by decide) (by simp) (by decide)
  · exact fun p hp hd => False.elim (hp.not_dvd_one hd)
  · simp
set_option maxHeartbeats 5000000 in
theorem base_power {u : ℝ} (hq : q ∈ activeBand N (exp Z) u)
    {e : ℕ} (he : 0 < e) : Base N (q^e) q (exp Z) (P Z) := by
  obtain ⟨hq',hu⟩ := mem_filter.mp hq
  obtain ⟨_,hp,hs⟩ := mem_filter.mp (mem_filter.mp hq').1
  apply h.base (pow_pos hp.pos e) ((hp.coprime_iff_not_dvd.mpr hu).symm.pow_right _)
    (dvd_pow_self _ he.ne')
  · exact fun p hpr hd => (Nat.prime_dvd_prime_iff_eq hpr hp).mp (hpr.dvd_of_dvd_pow hd)
  · intro p hm
    obtain ⟨hpr,_,hle⟩ := (mem_P_seven h.geo.zmin).mp hm
    apply Nat.Coprime.pow_left
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hqp := (Nat.prime_dvd_prime_iff_eq hp hpr).mp hd
    exact (hle.trans_lt hs).ne (congrArg Nat.cast hqp.symm)
set_option maxHeartbeats 5000000 in
theorem read (hb : Base N q b (exp Z) (P Z)) (hk : k*(1/(z.K:ℝ)) ≤ t - log q) :
    B .first N (exp Z) * (1-(W k).2) / q.totient ≤ tS N (exp Z) q ∧
    tS N (exp Z) q ≤ B .first N (exp Z) * (1+(W k).1) / q.totient := by
  have hz := h.geo.zmin
  have hmin : 7 ≤ log N * v (P Z ++ seven) := by
    have hd := SpectralChen.Intervals.Rows.Ordered.Grid.v_lower h.grh hz
    have hL := h.geo.low
    apply le_trans _ (mul_le_mul_of_nonneg_left hd (log_natCast_nonneg N))
    rw [←mul_div_assoc,le_div_iff₀ (by linarith)]
    linarith only [h.geo.zmax,hL]
  obtain ⟨hi,hc⟩ := TFinite.head3 hb h.geo.low h.geo.hn h.half h.upper
    (SpectralChen.Lanes.split hz) hmin h.head
  exact prime_reading h.geo.hn h.geo.low h.even hb.positive hb.nodup hb.cover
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
    tS N (exp Z) q ≤ B .first N (exp Z) * (1+(W (i-SpectralChen.Lanes.shift z.K q)).1) / ((q:ℝ)-1) := by
  intro q hq
  obtain ⟨hq',_⟩ := mem_filter.mp hq
  obtain ⟨he,hle⟩ := mem_filter.mp hq'
  have hp := (mem_filter.mp he).2.1
  have hb : Base N q q (exp Z) (P Z) := by
    simpa only [pow_one] using h.base_power hq (by decide : 0 < 1)
  have hl : SpectralChen.Lanes.shift z.K q ≤ j := (SpectralChen.Lanes.shift_le h.grid_pos hp.pos).mpr (by rwa [h.cutoff])
  have hh := (h.read hb (h.index (shift_time h.grid_pos q) hl)).2
  rwa [Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one] at hh
theorem unmarked : B .first N (exp Z) * (1-(W i).2) ≤ tS N (exp Z) 1 := by
  have hh := (h.read h.base_one (k:=i) (by
    rw [←div_eq_mul_one_div,h.budget]; simp)).1
  simpa using hh
end Ordinary3
variable {r : Row} {z : OpeningGroup} {N : ℕ}
set_option maxHeartbeats 5000000 in
theorem ordinary_result3 (h : Entry r z) (hn : 4 ≤ N) (he : Even N)
    (G : GRH) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) (hf : Fact3 N r z) :
    Ordinary3 N (r.iz/128) (r.iy/128) (r.lo/256) (r.k z)
      (r.upper z) z (ordinaryReading r (zP3 z)) := by
  have hz := h.zmin
  have hu := (Grid.v_lower G hz).trans (Grid.v_le_V hz N)
  rw [div_le_iff₀ (by linarith : 0 < (r.iz:ℝ)/128),mul_comm] at hu
  have hgeo : Corrections.Geometry N (r.iz/128) (r.iy/128) :=
    ⟨hn,h.low.trans ha,hz,by linarith only [h.zmax,ha],by linarith only [h.ymin,hb],
      by linarith only [h.sum,ha],hu⟩
  exact ⟨hgeo,he,G,h.hk,hf.head,hb.trans h.hi,by linarith only [ha],
    by linarith only [h.sum,hz],h.i_eq,h.j_eq,hf.transfer⟩
end
section
variable {N q d : ℕ} {z u Z Y : ℝ}
set_option maxHeartbeats 5000000 in
lemma drop_sieve (N d : ℕ) (hn : 4 ≤ N) : tS N z d ≤ ap N d (weight N) := by
  unfold tS ap
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show rows .first N z ⊆ range N from filter_subset _ _) ?_)
  · apply sum_le_sum
    intro n h
    have hp := (mem_rows.mp h).2.1
    have hc := (mem_rows.mp h).2.2.1
    simp only [weight,ChenTent.clean,ite_eq_left (show n.Prime ∧ n.Coprime N from ⟨hp,hc⟩),
      ChenTent.raw,ArithmeticFunction.vonMangoldt_apply_prime hp,Cell.tWeight,mul_div_assoc,le_refl]
  · intro n _ _
    exact ite_nonneg (div_nonneg (ChenTent.clean_nonneg (by omega : 0 < N/4) N n)
      (by norm_num)) le_rfl
set_option maxHeartbeats 5000000 in
lemma shallow_piece (hn : 4 ≤ N) (hL : 106 ≤ log N)
    (hp : q.Prime) (hu : (q:ℝ) ≤ exp (0.16*log N)) :
    tS N z (sq q) ≤ (N:ℝ)/3 * (1/((q:ℝ)-1)-1/(q:ℝ)) := by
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
  have hdl : ((q^2:ℕ):ℝ) ≤ exp (0.32*log N) := by
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (by positivity) hu 2).trans_eq
    rw [pow_two,←exp_add]; congr 1; ring
  have hlog : 6*log N ≤ exp (0.18*log N) := by
    have ha : (100:ℝ) ≤ exp 7 := by
      apply (show (100:ℝ) ≤ (2:ℝ)^7 by norm_num).trans
      apply (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9] : (2:ℝ) ≤ exp 1) _).trans_eq
      rw [←exp_nat_mul]; norm_num
    have ht := mul_le_mul ha (add_one_le_exp (0.18*log N-7))
      (by linarith only [hL]) (exp_pos _).le
    rw [←exp_add,add_sub_cancel] at ht
    linarith only [ht,hL]
  have hfoo : ((q^2:ℕ):ℝ)*(6*log N) ≤ √N := by
    apply (mul_le_mul hdl hlog (by linarith only [hL]) (exp_pos _).le).trans_eq
    rw [←exp_add,show 0.32*log N + 0.18*log N = log (√N) by rw [log_sqrt hN.le]; ring,
      exp_log (by positivity)]
  have hfit : ((q^2:ℕ):ℝ) ≤ √N :=
    (le_mul_of_one_le_right (by positivity) (by linarith only [hL])).trans hfoo
  have hφ : 0 < ((q^2).totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
  have ht : ((q^2).totient:ℝ) ≤ ((q^2:ℕ):ℝ) := Nat.cast_le.mpr (Nat.totient_le _)
  have hp' := (band_price3 hL le_rfl hfit).ap_bound
    ((hp.coprime_iff_not_dvd.mpr hv).symm.pow_right _)
  have hh : √N * (eta * (3*log N/2) + 0.601) ≤ (N:ℝ)/6 / (q^2).totient := by
    have hg : eta * (3*log N/2) + 0.601 ≤ log N := by unfold eta; linarith only [hL]
    apply (mul_le_mul_of_nonneg_left hg (sqrt_nonneg (N:ℝ))).trans
    rw [le_div_iff₀ hφ]
    have hl := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right ht (by linarith only [hL] : 0 ≤ 6*log N)).trans hfoo)
      (sqrt_nonneg (N:ℝ))
    rw [mul_self_sqrt hN.le] at hl
    linarith only [hl]
  apply (drop_sieve N (q^2) hn).trans
  rw [←div_eq_mul_one_div]
  have he : (N:ℝ)/3 / (q^2).totient = 2*((N:ℝ)/6 / (q^2).totient) := by ring
  rw [he]
  linarith only [(abs_le.mp hp').2,hh]
set_option maxHeartbeats 5000000 in
lemma square_layers (geo : Corrections.Geometry N Z Y) :
    (∑ q ∈ band N (exp Z) (exp Y), tS N (exp Z) (sq q)) / 2 +
      ∑ q ∈ outer N (exp Y), tS N (exp Z) (sq q) ≤
    (N:ℝ)/3 * (2/exp Z) + (N:ℝ)*(2*log N/3)*(2/exp (0.16*log N)) := by
  let u := exp (0.16*log N)
  obtain ⟨hz,h₁,h₂,h₃,_⟩ := geo.sizes
  have hL := geo.low
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := geo.hn; omega)
  have hu : exp Z ≤ u := exp_le_exp.mpr (by linarith only [hL,geo.zmax])
  have hv : u ≤ N := (exp_le_exp.mpr (show 0.16*log N ≤ log N
    by linarith only [hL])).trans_eq (exp_log hN)
  have hy := h₁.trans h₂
  let w := fun q => tS N (exp Z) (sq q)
  apply le_trans (b:=∑ q ∈ outer N (exp Z), w q)
  · have hh := Corrections.split_outer N hy w
    have hpos : 0 ≤ ∑ q ∈ band N (exp Z) (exp Y), w q :=
      sum_nonneg fun _ _ => tS_nonneg geo.hn _
    change (∑ q ∈ band N (exp Z) (exp Y), w q) / 2 + ∑ q ∈ outer N (exp Y), w q ≤ _
    linarith only [hh,hpos]
  rw [←Corrections.split_outer N hu w]
  apply add_le_add
  · have hs : band N (exp Z) u ⊆ outer N (exp Z) := filter_subset _ _
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (Corrections.reciprocal_bound (by linarith only [hz] : 2 ≤ exp Z) (hy.trans h₃) hs)
      (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun q h => ?_
    exact shallow_piece geo.hn geo.low (mem_filter.mp (hs h)).2.1 (mem_filter.mp h).2
  · apply le_trans _ (mul_le_mul_of_nonneg_left
      (Corrections.reciprocal_bound (by linarith only [hz,hu] : 2 ≤ u) hv (Subset.refl _))
      (by positivity))
    rw [mul_sum]
    exact sum_le_sum fun q h => tSquare_piece geo.hn (mem_filter.mp h).2.1
end
section
variable {N : ℕ} {Z Y : ℝ}
set_option maxHeartbeats 5000000 in
private lemma scaled {p q a c L : ℝ} (b : ℕ) (j : ℕ)
    (h₁ : 0 < a) (h₂ : a ≤ L) (hq : c*L ≤ q)
    (hb : (b:ℝ) ≤ c*a) (hj : j/a ≤ c)
    (h : p*a^j ≤ 2.7^b) : p*L^j ≤ exp q := by
  have hp' : 0 ≤ L := h₁.le.trans h₂
  have hx : L/a ≤ exp ((L-a)/a) := by
    apply le_trans _ (add_one_le_exp _)
    rw [sub_div,div_self h₁.ne']
    linarith
  have he := mul_le_mul
    (h.trans (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) b))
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
theorem cost {L a b : ℝ} {i j : ℕ} (geo : Corrections.Geometry N Z Y)
    (h₁ : 0 < L) (h₂ : L ≤ log N) (hz : 0.089*log N ≤ Z)
    (hi : (i:ℝ) ≤ 0.089*L) (hj : (j:ℝ) ≤ 0.16*L)
    (hai : 1/L ≤ 0.089) (hbj : 2/L ≤ 0.16)
    (ha : 0 < a) (hb : 0 < b)
    (hz' : (4/(a*7.38))*L^1 ≤ 2.7^i) (hu' : (8/(b*7.38))*L^2 ≤ 2.7^j) :
    (∑ q ∈ band N (exp Z) (exp Y), tS N (exp Z) (sq q)) / 2 +
      ∑ q ∈ outer N (exp Y), tS N (exp Z) (sq q) ≤ (a+b)*B .first N (exp Z) := by
  have hL : 0 < log N := h₁.trans_le h₂
  have hA := scaled (p:=4/(a*7.38)) i 1 h₁ h₂
    hz hi
    (by simpa only [Nat.cast_one] using hai) hz'
  have hB := scaled (p:=8/(b*7.38)) j 2 h₁ h₂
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
end
section
open SpectralChen.Lanes
variable {r : Row} {z : OpeningGroup} {N : ℕ}
theorem level3 (h : Fact3 N r z) (i : ℕ) :
    (ordinaryReading r (zP3 z) (r.k z-i)).1 = val (lane (r.one (zP3 z)).u (r.k z-i)) :=
  congrArg Prod.fst (view_at _ _ ((Nat.sub_le _ i).trans_lt h.fits))
set_option maxHeartbeats 5000000 in
theorem amount3 (G : GRH) (hn : 4 ≤ N) (hk : z.K ∣ 32)
    (hr : Entry r z) (h : Fact3 N r z)
    (ho : Ordinary3 N (r.iz/128) (r.iy/128) (r.lo/256) (r.k z) (r.upper z) z (ordinaryReading r (zP3 z))) :
    (∑ q ∈ activeBand N (exp (r.iz/128)) (exp (r.iy/128)), tS N (exp (r.iz/128)) q)
      ≤ B .first N (exp (r.iz/128))*units (r.debit (zP3 z)) := by
  let s := activeBand N (exp (r.iz/128)) (exp (r.iy/128))
  let W := fun i => 1 + (ordinaryReading r (zP3 z) (r.k z-i)).1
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
    exact add_nonneg zero_le_one (view_valid _ (limit_nonneg false) (r.one (zP3 z)) _).1
  have hm : Monotone W := by
    intro i j hij
    have ht := anti_spec (limit_nonneg false) h.anti (Nat.sub_le_sub_left hij (r.k z))
    exact add_le_add le_rfl ht.1
  have hL : 9.875 ≤ (r.lower z:ℝ)/z.K := by rw [Row.lower,hr.z_eq]; exact hr.zmin
  have hpay := marked_bound G hk hr.hk hL h.band s hs W hW hm
  have hsum : (∑ q ∈ s, tS N (exp (r.iz/128)) q) ≤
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
  simp_rw [level3 h]
  exact (charge_cost _ _ _ _ _ h.band.le).le
set_option maxHeartbeats 5000000 in
theorem ordinary_book3_core {L c d : ℝ} {i j : ℕ} (G : GRH) (he : Even N) (hn : 4 ≤ N) (hk : z.K ∣ 32)
    (hr : Entry r z) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (hl : L ≤ log N) (hz : 0.089*log N ≤ (r.iz:ℝ)/128) (h : Fact3 N r z)
    (h₁ : 0 < L) (hi : (i:ℝ) ≤ 0.089*L) (hj : (j:ℝ) ≤ 0.16*L)
    (hai : 1/L ≤ 0.089) (hbj : 2/L ≤ 0.16)
    (hc : 0 < c) (hd : 0 < d)
    (hz' : (4/(c*7.38))*L^1 ≤ 2.7^i) (hu' : (8/(d*7.38))*L^2 ≤ 2.7^j) :
    let b := B .first N (exp (r.iz/128))
    b*(1 - val (r.minus (zP3 z))) ≤ tS N (exp (r.iz/128)) 1 ∧
    tDebit N (exp (r.iz/128)) (exp (r.iy/128))
      ≤ b*(units (r.debit (zP3 z))/2 + (c+d)) := by
  intro b
  have hh := ordinary_result3 hr hn he G ha hb h
  have hsum := amount3 G hn hk hr h hh
  have h₀ : 0 ≤ b := (B_pos hn _ _).le
  have heq : (ordinaryReading r (zP3 z) (r.k z)).2 ≤ val (r.minus (zP3 z)) := by
    change (ordinaryReading r (zP3 z) (r.k (zP3 z))).2 ≤ val (r.minus (zP3 z))
    rw [Row.minus,fetch_lane,ordinaryReading,result,view_at _ _ (show r.k (zP3 z) < (zP3 z).n from h.fits)]
    exact min_le_right _ _
  constructor
  · apply le_trans _ hh.unmarked
    exact mul_le_mul_of_nonneg_left (by linarith only [heq]) h₀
  · rw [tDebit,t_active]
    unfold b
    linarith only [hsum,cost hh.geo h₁ hl hz hi hj hai hbj hc hd hz' hu']
theorem ordinary_book3_strong (G : GRH) (he : Even N) (hn : 4 ≤ N) (hk : z.K ∣ 32)
    (hr : Entry r z) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (hl : 170 ≤ log N) (hz : 0.089*log N ≤ (r.iz:ℝ)/128) (h : Fact3 N r z) :
    let b := B .first N (exp (r.iz/128))
    b*(1 - val (r.minus (zP3 z))) ≤ tS N (exp (r.iz/128)) 1 ∧
    tDebit N (exp (r.iz/128)) (exp (r.iy/128))
      ≤ b*(units (r.debit (zP3 z))/2 + 0.00004) := by
  rw [show (0.00004:ℝ) = 0.000038+0.000002 by norm_num]
  apply ordinary_book3_core (i:=15) (j:=27) G he hn hk hr ha hb hl hz h <;> norm_num
end
end Packets.HalfLine.TFinite
namespace Reciprocal.S09.Near
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
section
open SignedReflection.Packets.HalfLine.TFinite
section
variable {L R : ℕ} {b : Bool}
set_option maxHeartbeats 5000000 in
lemma scene_of_shape (e : Entry r z) (hs : shape z r t L R = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    ∃ c, Scene N c ((t:ℝ)/z.K) ∧ c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 := by
  unfold shape at hs
  obtain ⟨_,_,_,_,_,ha,hz,hz₂,hy,hY,hx,hX⟩ := of_decide_eq_true hs
  have ha' : (180:ℝ)*128 ≤ r.lo := by exact_mod_cast ha
  have hz' : (89:ℝ)*r.hi ≤ 1000*r.iz := by exact_mod_cast hz
  have hz₂' : (100:ℝ)*r.iz ≤ 9*r.lo := by exact_mod_cast hz₂
  have hy' : (r.hi:ℝ)+6 ≤ 3*r.iy := by exact_mod_cast hy
  have hY' : (20:ℝ)*r.iy ≤ 7*r.lo := by exact_mod_cast hY
  have hx' : (3:ℝ)*r.hi*z.K ≤ 25*128*t := by exact_mod_cast hx
  have hX' : (5:ℝ)*128*t ≤ (r.lo:ℝ)*z.K := by exact_mod_cast hX
  unfold Row.left at hl
  have hL : 180 ≤ log N := by linarith only [ha',hl]
  have hk : (0:ℝ) < z.K := Nat.cast_pos.mpr e.hk
  let c : Cell := ⟨(r.iz:ℝ)/128,(r.iy:ℝ)/128,log N,1/64,by norm_num,by linarith only [hL],
    by linarith only [hl,hu,e.zmax,hy',hL]⟩
  refine ⟨c,⟨hL,rfl,rfl,?_,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · change 0.089 * log N ≤ (r.iz:ℝ)/128; linarith only [hz',hu]
  · change (r.iz:ℝ)/128 ≤ 0.09 * log N; linarith only [hl,hz₂']
  · change log N / 3 ≤ (r.iy:ℝ)/128 - 1/64; linarith only [hy',hu]
  · change (r.iy:ℝ)/128 ≤ 0.35 * log N; linarith only [hY',hl]
  · rw [le_div_iff₀ hk]; linarith only [hx',mul_le_mul_of_nonneg_right hu hk.le]
  · rw [div_le_iff₀ hk]; linarith only [hX',mul_le_mul_of_nonneg_right hl hk.le]
lemma scene_win (d : Scene N c ξ) : 1 ≤ c.z ∧ c.z ≤ c.y ∧ (N:ℝ) ≤ c.z*c.y^3 := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr (by have := ChenTent.Late.Near.large_nat d.large; omega)
  unfold Cell.z Cell.y
  have hZ : 0 ≤ c.Z := by linarith only [d.large,d.start]
  refine ⟨one_le_exp_iff.mpr hZ,exp_le_exp.mpr c.zy,?_⟩
  rw [← Real.exp_nat_mul,← exp_add,← log_le_iff_le_exp hp]
  norm_num
  linarith only [hZ,d.floor,d.width]
lemma factors (h : accepts z L R = true) :
    z.K ∣ 32 ∧ 1.4 ≤ val z.W ∧ 4*val z.m ≤ 0.2845 := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hk,hw,hm⟩ := h.1.1.1.1.1
  have hw' : (14:ℝ)*S ≤ 10*z.W := by exact_mod_cast hw
  have hm' : (40000:ℝ)*z.m ≤ 2845*S := by exact_mod_cast hm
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
  have hn : 4 ≤ N := by have := ChenTent.Late.Near.large_nat d.large; omega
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
    180 ≤ log N → 0.089*log N ≤ (r.iz:ℝ)/128 → Fact3 N r z →
    let D := B .first N (exp (r.iz/128))
    D*(1 - val (r.minus (zP3 z))) ≤ tS N (exp (r.iz/128)) 1 ∧
    tDebit N (exp (r.iz/128)) (exp (r.iy/128))
      ≤ D*(units (r.debit (zP3 z))/2 + 0.00004)
set_option maxHeartbeats 5000000 in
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
  have hn : 4 ≤ N := by have := ChenTent.Late.Near.large_nat d.large; omega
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
theorem verified_block {L R : ℕ} {xs : List Item} {b : Bool}
    (h : validBook z L R b xs = true) (he : Even N)
    (hl : (z.lo:ℝ) ≤ log N) (hu : log N < (z.H:ℝ)) :
    claim b N := by
  apply claim_book h _ hl hu
  intro r hk e ha hb hL hz hf
  have hn : 4 ≤ N := by have := ChenTent.Late.Near.large_nat hL; omega
  exact ordinary_book3_strong ChenTent.lines he hn hk e ha hb
    (by linarith only [hL]) hz hf
theorem effective_block {L R : ℕ} {xs : List Item}
    (h : validBook z L R true xs = true) (he : Even N)
    (hl : (z.lo:ℝ) ≤ log N) (hu : log N < (z.H:ℝ)) :
    (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ) :=
  verified_block h he hl hu
end
end
section
def Adequate (N : ℕ) (z : OpeningGroup) : Prop :=
  ∀ {c : Cell} {ξ : ℝ}, Scene N c ξ → c.b ≤ z.H →
    ∃ u : ℝ, Rate c z.H u ∧ u*val z.m ≤ 0.2845
namespace Scene
variable (d : Scene N c ξ)
include d
set_option maxHeartbeats 5000000 in
lemma foundation (G : GRH) (e : Entry r z) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128)
    (hy : c.Y = (r.iy:ℝ)/128) (hS : 1.4 ≤ val z.W) :
    PriceInput c N (P ξ) ξ r.time z.H (val z.W) (z.G/z.d) 0.1 0.2845 := by
  have hL := d.large
  have hξ : 9.875 ≤ ξ := by linarith [d.early]
  have ht : r.time ≤ log N / 2 := by rw [r.time_eq]; gcongr
  apply PriceInput.of_grh G.complete (by linarith) (d.top.le.trans (hu.trans e.hi))
    d.top.ge ht (cut_big hξ) (by linarith [d.late,d.floor])
    (fun p hp => ((Grid.mem_P_seven hξ).mp hp).2.2)
    ((d.short_mass G).trans hS) d.width _ _ _ _ (by norm_num) (by norm_num)
  · unfold Cell.lo; linarith [d.floor]
  · unfold Cell.U; linarith [d.top,d.ceil,d.stop]
  · unfold Cell.hi Cell.U Cell.lo; linarith [d.top,d.width,d.floor,d.start]
  · change (z.G:ℝ)/z.d ≤ (r.lo:ℝ)/256-c.b+2*c.Y
    linarith only [e.gap,d.top,hu,hy]
end Scene
set_option maxHeartbeats 5000000 in
theorem adjusted {R : ℕ} (G : GRH) (e : Entry r z)
    (hv : z.valid = true) (hi : z.certificate = true) (hd : z.K ∣ 32)
    (ha : accept z true (depth z) R = true)
    (hle : t ≤ R) (hp : pays (Grid.extra z.K t) = true) (hk : r.k z < z.n)
    (hn : 4 ≤ N) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128)
    (d : Scene N c ((t:ℝ)/z.K))
    (hy : c.Y = (r.iy:ℝ)/128) (hS : 1.4 ≤ val z.W) (hpay : Adequate N z) :
    Cell.tTripleWeight N c.z c.y / B .first N c.z ≤
      1.001*0.743/0.738*0.2845*c.Z/((t:ℝ)/z.K)*(1+val (tr z (r.k z) t)) := by
  have hξ : 19 ≤ (t:ℝ)/z.K := by linarith only [d.large,d.early]
  have hx : 9.875 ≤ (t:ℝ)/z.K := by linarith only [hξ]
  have hz : 9.875 ≤ c.Z := by linarith only [d.large,d.start]
  have h := d.input G
  have p := d.foundation G e hl hu hy hS
  obtain ⟨u,hr,hM⟩ := hpay d p.height
  have h₀ : Covers (tReflectedSample c N (P ((t:ℝ)/z.K)) 1 (S09.scale N c)) (0.2845/0.2814)
      r.time (1/z.K) (outerList ((t:ℝ)/z.K)) opening (view z.n 1.007 (z.initial true)) :=
    adjust_reflected_head h p d.large hr e.hm hM (SpectralChen.Lanes.split hx)
      (z.reflected_receipt hv (OpeningGroup.tables hi) (OpeningGroup.head_ok hi true).1)
  have ht : r.time ≤ z.H/2 := by rw [r.time_eq]; linarith only [e.hi,hu,hl]
  have htrans := SpectralChen.Lanes.transfer (ref := true) G hv hi hd hx (r:=t) rfl ht
    ha hle hp (by norm_num : (0:ℝ) < 0.2845/0.2814) h₀ h.finite_product_cap.cap_bound
  have h₁ := h.near_triple_bound hn d.large d.top.ge (by linarith only [d.late] : (t:ℝ)/z.K ≤ 0.2 * log N)
    (fun p hp => ((Grid.mem_P_seven hx).mp hp).2.2) htrans (r.k_fit e.hk)
  rw [result,view_at _ _ hk] at h₁
  rw [tr,fetch_lane]
  exact h₁.trans (S09.scale_ratio G c hz hξ (by norm_num) (val_nonneg _) N)
end
end Reciprocal.S09.Near
end SignedReflection
namespace ChenTent.TAux
open Real
open SignedReflection.Targets SpectralChen.Intervals.Rows.Quadratic
open scoped Classical
variable {N X n d f : ℕ}
open Spectral (principal)
set_option maxHeartbeats 5000000 in
lemma raw_bound [NeZero f] (hL : 106 ≤ Real.log N) (hx : 10^8 ≤ X)
    (hn : 4*X ≤ N) (hf : (f:ℝ) ≤ √N)
    {χ : DirichletCharacter ℂ f} (hp : χ.IsPrimitive) :
    ‖transform N (raw X) χ - center X f‖ ≤ 36 + 1.2575 * √N + 0.9375 * √N * Real.log N := by
  have hx' : 4*(X:ℝ) ≤ N := by exact_mod_cast hn
  have hs₁ : √X ≤ 0.5 * √N := by
    rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [hx']
  have hnx : 3*X ≤ N := by omega
  have hn' : 10^8 ≤ N := by omega
  rw [raw_transform hnx]
  by_cases hq : f = 1
  · subst f
    have h1 := principal hp (by omega : 0 < X) (by omega) hn'
    have h2 := principal hp (by omega : 0 < 2*X) (by omega) hn'
    have h3 := principal hp (by omega : 0 < 3*X) (by omega) hn'
    rw [center_eq,show Q X χ - 8 * Q (2*X) χ + 9 * Q (3*X) χ -
        (centerTerm X 1 - 8 * centerTerm (2*X) 1 + 9 * centerTerm (3*X) 1) =
        (Q X χ - centerTerm X 1) - 8 * (Q (2*X) χ - centerTerm (2*X) 1) +
          9 * (Q (3*X) χ - centerTerm (3*X) 1) by ring]
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_sub_le _ _) le_rfl).trans
    rw [norm_mul,norm_mul]
    norm_num
    linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left hL (sqrt_nonneg (N:ℝ)),sqrt_nonneg (N:ℝ)]
  rw [Q_eq_closed (by omega) χ,Q_eq_closed (by omega) χ,Q_eq_closed (by omega) χ,
    center,ite_eq_right hq,sub_zero]
  push_cast
  have hx'' : (2:ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
  apply (tent_psi lines.complete hq hp hx'').trans
  have hf' := log_le_log (Nat.cast_pos.mpr (NeZero.pos f) : (0:ℝ) < f) hf
  rw [log_sqrt (by positivity)] at hf'
  linarith only [Middle.root_size hn',hs₁,
    mul_le_mul_of_nonneg_right hs₁ (log_natCast_nonneg f),
    mul_le_mul_of_nonneg_left hf' (sqrt_nonneg (N:ℝ)),
    mul_le_mul_of_nonneg_left hL (sqrt_nonneg (N:ℝ))]
set_option maxHeartbeats 5000000 in
lemma clean_bound [NeZero d] (hL : 106 ≤ Real.log N) (hd : (d:ℝ) ≤ √N)
    (χ : DirichletCharacter ℂ d) :
    ‖transform N (clean N (N/4)) χ - center (N/4) χ.conductor‖ ≤
      2.69 * √N + 0.9375 * √N * Real.log N := by
  have hn := Middle.size hL
  have hx : 10^8 ≤ N/4 := by omega
  have hxn : (1:ℝ) ≤ (↑(N/4 : ℕ):ℝ) := by exact_mod_cast (show 1 ≤ N/4 by omega)
  have hdx : d ≤ N/4 := by
    have hs : √N ≤ ((N/4:ℕ):ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      have hu : (N:ℝ) ≤ 4*((N/4:ℕ):ℝ)+3 := by exact_mod_cast (show N ≤ 4*(N/4)+3 by omega)
      have hl : (10:ℝ) ≤ ((N/4:ℕ):ℝ) := by exact_mod_cast (show 10 ≤ N/4 by omega)
      nlinarith only [hu,hl]
    exact_mod_cast hd.trans hs
  have hf : (χ.conductor : ℝ) ≤ √N :=
    (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos _) χ.conductor_dvd_level)).trans hd
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h1 := clean_cost (N:=N) (X:=N/4) hL (by omega) (by omega) (NeZero.pos _) hdx χ rfl
  have h2 := raw_bound hL hx (by omega : 4*(N/4) ≤ N) hf χ.primitiveCharacter_isPrimitive
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (transform N (raw (N/4)) χ.primitiveCharacter) _).trans
  have hs := ChenLoghat.Correction.large_root (by linarith only [hL] : 21 ≤ Real.log N)
  linarith only [h1,h2,hs.1,hs.2]
end ChenTent.TAux
namespace SignedReflection
namespace Packets.HalfLine.TSharp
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
section
variable {N d q b k : ℕ} {H R z t h l r w : ℝ} {P J I K A : List ℕ} {U : Bounds}
set_option maxHeartbeats 5000000 in
lemma band_price [NeZero d] (hL : 106 ≤ log N) (hu : log N ≤ H) (hprice : 2.4125*H+2.3 ≤ R)
    (hd : (d:ℝ) ≤ √N) :
    Band N d (TFinite.weight N) ((N:ℝ)/6) (√N * (eta * (R/2) + 0.601)) := by
  have hn := ChenTent.Middle.size hL
  intro χ
  have hχ := ChenTent.TAux.clean_bound hL hd χ
  have he : transform N (TFinite.weight N) χ =
      transform N (ChenTent.clean N (N/4)) χ / 3 := by
    unfold transform TFinite.weight
    rw [sum_div]
    apply sum_congr rfl
    intro n _
    push_cast
    ring
  have hc : ‖ChenTent.center (N/4) χ.conductor / 3 -
      (if χ = 1 then (((N:ℝ)/6:ℝ):ℂ) else 0)‖ ≤ 1 := by
    unfold ChenTent.center
    simp only [← DirichletCharacter.eq_one_iff_conductor_eq_one]
    split
    · rw [show (2*(↑(N/4:ℕ):ℂ)/3 - (((N:ℝ)/6:ℝ):ℂ)) =
          ((2*(↑(N/4:ℕ):ℝ)/3 - (N:ℝ)/6:ℝ):ℂ) by push_cast; ring,
          Complex.norm_real,Real.norm_eq_abs,abs_le]
      have hu' : (N:ℝ) ≤ 4*((N/4:ℕ):ℝ)+3 := by exact_mod_cast (show N ≤ 4*(N/4)+3 by omega)
      have hl : 4*((N/4:ℕ):ℝ) ≤ N := by exact_mod_cast (show 4*(N/4) ≤ N by omega)
      constructor <;> linarith only [hu',hl]
    · norm_num
  rw [he]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (ChenTent.center (N/4) χ.conductor/3) _).trans
  rw [←sub_div,norm_div]
  norm_num at hc ⊢
  unfold eta
  have hs := ChenTent.Middle.root_size (by omega : 10^8 ≤ N)
  linarith only [hχ,hc,hs,mul_le_mul_of_nonneg_left hprice (sqrt_nonneg N),mul_le_mul_of_nonneg_left hu (sqrt_nonneg N),
    mul_le_mul_of_nonneg_left hL (sqrt_nonneg N)]
end
section
def zP (z : OpeningGroup) (H' : ℕ) : OpeningGroup := {z with H := H'}
def Header (z : OpeningGroup) (H' : ℕ) : Prop :=
  Head 1.0005 (1/z.K) z.H (2*(H':ℝ)) (primePrice (1/z.K) H')
    opening (view z.n 1.0005 ((zP z H').initial false))
def Transfer (N : ℕ) (Z t : ℝ) (z : OpeningGroup) (H' : ℕ) (W : Bounds) : Prop :=
  ∀ {q b : ℕ}, Base N q b (exp Z) (P Z) →
    Covers (data N q (exp Z) (P Z)) 1 t (1/z.K)
      (outerList Z) opening (view z.n 1.0005 ((zP z H').initial false)) →
    Cap (data N q (exp Z) (P Z)) 1 1.0005 (P Z ++ seven) →
    Covers (data N q (exp Z) (P Z)) 1 t (1/z.K) [] (P Z ++ seven) W
structure Fact (N : ℕ) (r : Row) (z : OpeningGroup) (H' : ℕ) : Prop where
  head : Header z H'
  transfer : Transfer N (r.iz/128) (r.lo/256) z H' (ordinaryReading r (zP z H'))
  band : r.lower z < r.upper z
  fits : r.k z < z.n
  anti : antiCheck z.n (r.one (zP z H')) = true
structure Ordinary (N : ℕ) (Z Y t : ℝ) (i j : ℕ) (z : OpeningGroup) (H' : ℕ) (W : Bounds) : Prop where
  geo : Corrections.Geometry N Z Y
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
  transfer : Transfer N Z t z H' W
open SpectralChen.Lanes
open SpectralChen.Intervals.Rows.Ordered.Grid (extra)
open SignedReflection.Reciprocal.S09 (depth)
variable {z : OpeningGroup} {r : Row} {R N H' : ℕ}
set_option maxHeartbeats 5000000 in
theorem verified_header (hbound : H' ≤ 6*z.H) (hvalid : z.valid = true) (ht : checkTables z.K z.n = true)
    (hv : (zP z H').verified false = true) : Header z H' := by
  have hT := tables_spec ht
  have hcheck := (Bool.and_eq_true _ _ |>.mp hv).1
  have hsmall : (zP z H').seed false < lim := by
    have h := (z.valid_spec hvalid).2.2.2.2.2.1
    change 13*z.H*SpectralChen.Lanes.S < lim at h
    change 2*H'*SpectralChen.Lanes.S < lim
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) h
  have hseed : 2*(H':ℝ) ≤ val ((zP z H').seed false) := by
    rw [OpeningGroup.seed_val]
    simp [zP]
  unfold Header
  exact ((zP z H').check_ok false _ _ hcheck).1.head (major_prime _ _) hT (by decide)
    hsmall (by norm_num) (OpeningGroup.cap_le false) hseed (z.covers_range hvalid hT)
set_option maxHeartbeats 5000000 in
theorem verified_transfer (G : GRH) (hv : (zP z H').verified false = true)
    (ha : accept (zP z H') false (depth z) R = true)
    (hl : r.lower z ≤ R) (hp : pays (extra z.K (r.lower z)) = true)
    (hk : z.K ∣ 32) (hr : Entry r z) (hf : r.k z < z.n) :
    Transfer N (r.iz/128) (r.lo/256) z H' (ordinaryReading r (zP z H')) := by
  intro q b _ h₀ hc
  have hK := hr.hk
  have he : (r.iz:ℝ)/128 = (r.lower z:ℝ)/z.K := hr.z_eq.symm
  have hZ := hr.zmin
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
    ((Grid.mem_P_seven hZ).mp h).2.1
  have hanti := anti_spec hL (Bool.and_eq_true _ _ |>.mp hv).2
  have h' := Covers.guarded (J:=[]) (B:=outerList (r.iz/128)) h₀ (by norm_num)
    (SpectralChen.Lanes.split hZ) hodd hc (view_valid _ hL _) hanti
    (fun p _ => shift_time hK p) (shift_sorted hZ _) hguard
    (transport_mass G hk hK hZ he hR) (by positivity) (by linarith)
  rw [← SpectralChen.Lanes.split hZ] at h'
  exact h'
theorem verified_fact (G : GRH) (hbound : H' ≤ 6*z.H) (hvalid : z.valid = true) (ht : checkTables z.K z.n = true)
    (hv : (zP z H').verified false = true) (ha : accept (zP z H') false (depth z) R = true)
    (hl : r.lower z ≤ R) (hp : pays (extra z.K (r.lower z)) = true)
    (hk : z.K ∣ 32) (hr : Entry r z) (hb : r.lower z < r.upper z)
    (hf : r.k z < z.n) (hi : antiCheck z.n (r.one (zP z H')) = true) : Fact N r z H' :=
  ⟨verified_header hbound hvalid ht hv,verified_transfer G hv ha hl hp hk hr hf,hb,hf,hi⟩
end
section
variable {N d q b k : ℕ} {H R z t h l r w : ℝ} {P J I K A : List ℕ} {U : Bounds}
set_option maxHeartbeats 5000000 in
theorem slice (B : Base N q b z P) (hL : 106 ≤ log N) (hu : log N ≤ H) (hprice : 2.4125*H+2.3 ≤ R)
    (hR : P ++ seven = K ++ I) (hJ : J.Nodup) (hs : J ⊆ K) (ha : ∀ p ∈ J, ¬ p ∣ N)
    (h : ((I.prod*(q*J.prod):ℕ):ℝ) ≤ √N) :
    |(average N q - primeReference P q) (joint N I J)| ≤
       2^I.length * v I * (6/√N * (eta * (R/2) + 0.601)) := by
  have hk : J ⊆ P ++ seven := by rw [hR]; exact List.Subset.trans hs (List.subset_append_left _ _)
  have hi : I ⊆ P ++ seven := by rw [hR]; exact List.subset_append_right _ _
  obtain ⟨hj,hqj,_⟩ := B.arith hk
  obtain ⟨hip,hqi,_⟩ := B.arith hi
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
  have hc := Nat.coprime_mul_iff_right.mpr ⟨B.unit,list_coprime (J:=J)
    (fun p hv => ((hj p hv).coprime_iff_not_dvd.mpr (ha p hv)).symm)⟩
  have het : 0 ≤ eta := by unfold eta; norm_num
  have hll : 0 ≤ R := by linarith only [hprice,hL,hu]
  have hw := (band_price hL hu hprice h).masked_ap hid hh (by positivity)
    (support hL h) hc
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr B.hn
  have hφ : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr B.positive)
  have hφ' : 0 < (J.prod.totient:ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (list_primes_pos hj))
  have heq : 1/(q.totient:ℝ) * (prob N I * (J.map g).prod) =
      (prob N I * ((N:ℝ)/6) / (q*J.prod).totient) / ((N:ℝ)/6) := by
    rw [Nat.totient_mul hqj,Nat.cast_mul,← totient_list hJ hj]
    field_simp
  rw [LinearMap.sub_apply,observe hqj hJ hj ha,
    joint_reference hR B.nodup hJ hs ha,heq,← sub_div,abs_div,
    abs_of_pos (by positivity : 0 < (N:ℝ)/6)]
  apply (div_le_div_of_nonneg_right hw (by positivity : 0 ≤ (N:ℝ)/6)).trans
  have hsqrt : 0 < √N := by positivity
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt hn.le]
set_option maxHeartbeats 5000000 in
theorem price (B : Base N q b z P) (hL : 106 ≤ log N)
    (hR : P ++ seven = K ++ I) (ha : A.Sublist K)
    (ht : t ≤ log N / 2) (hr : log N ≤ r) (hprice : 2.4125*r+2.3 ≤ R) (hl : log I.prod ≤ l) (hk : l ≤ k*h)
    (hfit : Fits (data N q z P) t h A k) :
    |value (data N q z P) 1 I A| ≤ primePrice h R I k := by
  let D := data N q z P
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
  have hr' : 0 ≤ R := by linarith only [hr,hL,hprice]
  have hb : 0 ≤ eta * (R/2) + 0.601 := by positivity
  have hdens : 1 ≤ D.C * D.M := B.density (key:=0)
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
  obtain ⟨hcap,hcut⟩ := SignedReflection.Packets.FinitePrime.cutoff B.hn hj hi ht (hlog.trans hfe) hl hk
  exact slice B hL hr hprice hR hJ hjs hact hcap
theorem improve (B : Base N q b z P) (hL : 106 ≤ log N)
    (ht : t ≤ log N / 2) (hr : log N ≤ r) (hprice : 2.4125*r+2.3 ≤ R) (he : P ++ seven = J ++ I)
    (hc : Covers (data N q z P) 1 t h J I U) :
    Covers (data N q z P) 1 t h J I (SpectralChen.Resolvent.Finite.cut h (primePrice h R) I U) := by
  intro A ha hact k hk
  have hu := hc A ha hact k hk
  unfold SpectralChen.Resolvent.Finite.cut
  split
  · rename_i hl
    have hh := price B hL he ha ht hr hprice le_rfl hl hk
    exact ⟨le_min hu.1 ((le_abs_self _).trans hh),
      le_min hu.2 ((neg_le_abs _).trans hh)⟩
  · exact hu
set_option maxHeartbeats 5000000 in
theorem head (B : Base N q b z P) (hL : 106 ≤ log N) (hn : 4 ≤ N)
    (ht : t ≤ log N / 2) (hr : log N ≤ r) (hr' : 2.4125*r+2.3 ≤ R) (he : P ++ seven = J ++ I)
    (hmin : 7 ≤ log N * v (P ++ seven))
    (hh : Head 1.0005 w r (2*R) (primePrice w R) I U) :
    Covers (data N q z P) 1 t w J I U ∧ Cap (data N q z P) 1 1.0005 (P ++ seven) := by
  have hcap := lattice hn B.positive (by linarith only [B.low])
    B.nodup B.cover B.clear hmin
  have hc : Cap (data N q z P) 1 1.0005 (P ++ seven) := by
    apply TFinite.tight hcap (by linarith only [hL])
    simp only [Sample.lam,Sample.L,data]
    have h : 0 < log N := by linarith
    field_simp
    linarith only [hmin]
  refine ⟨hh.covers hcap.coeff (by linarith only [hr,ht]) he hcap.odd hc ?_
    (fun he hu => improve B hL ht hr hr' he hu),hc⟩
  apply TFinite.initial hcap hc
  have hu := (lam_small hcap.large 1).2.1
  linarith only [hr,hr',hL,mul_le_mul_of_nonneg_right hu (log_natCast_nonneg N)]
end
section
open SpectralChen.Intervals.Rows.Ordered.Grid (mem_P_seven)
namespace Ordinary
variable {N q b i j k H' : ℕ} {Z Y t X : ℝ} {z : OpeningGroup} {W : Bounds}
    (h : Ordinary N Z Y t i j z H' W)
include h
theorem grid_pos : 0 < z.K := h.positive
theorem base (hq : 0 < q) (hu : N.Coprime q) (hb : b ∣ q)
    (hv : ∀ p, Nat.Prime p → p ∣ q → p = b)
    (hc : ∀ p ∈ P Z ++ seven, q.Coprime p) : Base N q b (exp Z) (P Z) :=
  ⟨by have := h.geo.hn; omega, by linarith only [h.geo.low],
    exp_le_exp.mpr h.geo.zmax,P_seven_nodup _,fun _ => mem_P_seven h.geo.zmin,
    hq,hu,hb,hv,hc⟩
theorem base_one : Base N 1 1 (exp Z) (P Z) := by
  apply h.base (by decide) (by simp) (by decide)
  · exact fun p hp hd => False.elim (hp.not_dvd_one hd)
  · simp
set_option maxHeartbeats 5000000 in
theorem base_power {u : ℝ} (hq : q ∈ activeBand N (exp Z) u)
    {e : ℕ} (he : 0 < e) : Base N (q^e) q (exp Z) (P Z) := by
  obtain ⟨hq',hu⟩ := mem_filter.mp hq
  obtain ⟨_,hp,hs⟩ := mem_filter.mp (mem_filter.mp hq').1
  apply h.base (pow_pos hp.pos e) ((hp.coprime_iff_not_dvd.mpr hu).symm.pow_right _)
    (dvd_pow_self _ he.ne')
  · exact fun p hpr hd => (Nat.prime_dvd_prime_iff_eq hpr hp).mp (hpr.dvd_of_dvd_pow hd)
  · intro p hm
    obtain ⟨hpr,_,hle⟩ := (mem_P_seven h.geo.zmin).mp hm
    apply Nat.Coprime.pow_left
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hqp := (Nat.prime_dvd_prime_iff_eq hp hpr).mp hd
    exact (hle.trans_lt hs).ne (congrArg Nat.cast hqp.symm)
set_option maxHeartbeats 5000000 in
theorem read (hb : Base N q b (exp Z) (P Z)) (hk : k*(1/(z.K:ℝ)) ≤ t - log q) :
    B .first N (exp Z) * (1-(W k).2) / q.totient ≤ TFinite.tS N (exp Z) q ∧
    TFinite.tS N (exp Z) q ≤ B .first N (exp Z) * (1+(W k).1) / q.totient := by
  have hz := h.geo.zmin
  have hmin : 7 ≤ log N * v (P Z ++ seven) := by
    have hd := SpectralChen.Intervals.Rows.Ordered.Grid.v_lower h.grh hz
    have hL := h.geo.low
    apply le_trans _ (mul_le_mul_of_nonneg_left hd (log_natCast_nonneg N))
    rw [←mul_div_assoc,le_div_iff₀ (by linarith)]
    linarith only [h.geo.zmax,hL]
  obtain ⟨hi,hc⟩ := TSharp.head hb h.geo.low h.geo.hn h.half h.upper h.price
    (SpectralChen.Lanes.split hz) hmin h.head
  exact prime_reading h.geo.hn h.geo.low h.even hb.positive hb.nodup hb.cover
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
  have hb : Base N q q (exp Z) (P Z) := by
    simpa only [pow_one] using h.base_power hq (by decide : 0 < 1)
  have hl : SpectralChen.Lanes.shift z.K q ≤ j := (SpectralChen.Lanes.shift_le h.grid_pos hp.pos).mpr (by rwa [h.cutoff])
  have hh := (h.read hb (h.index (shift_time h.grid_pos q) hl)).2
  rwa [Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one] at hh
theorem unmarked : B .first N (exp Z) * (1-(W i).2) ≤ TFinite.tS N (exp Z) 1 := by
  have hh := (h.read h.base_one (k:=i) (by
    rw [←div_eq_mul_one_div,h.budget]; simp)).1
  simpa using hh
end Ordinary
variable {r : Row} {z : OpeningGroup} {N H' : ℕ}
set_option maxHeartbeats 5000000 in
theorem ordinary_result (h : Entry r z) (hn : 4 ≤ N) (he : Even N)
    (G : GRH) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) (hprice : 2.4125*(z.H:ℝ)+2.3 ≤ H') (hf : Fact N r z H') :
    Ordinary N (r.iz/128) (r.iy/128) (r.lo/256) (r.k z)
      (r.upper z) z H' (ordinaryReading r (zP z H')) := by
  have hz := h.zmin
  have hu := (Grid.v_lower G hz).trans (Grid.v_le_V hz N)
  rw [div_le_iff₀ (by linarith : 0 < (r.iz:ℝ)/128),mul_comm] at hu
  have hgeo : Corrections.Geometry N (r.iz/128) (r.iy/128) :=
    ⟨hn,h.low.trans ha,hz,by linarith only [h.zmax,ha],by linarith only [h.ymin,hb],
      by linarith only [h.sum,ha],hu⟩
  exact ⟨hgeo,hprice,he,G,h.hk,hf.head,hb.trans h.hi,by linarith only [ha],
    by linarith only [h.sum,hz],h.i_eq,h.j_eq,hf.transfer⟩
end
section
open SpectralChen.Lanes
variable {r : Row} {z : OpeningGroup} {N H' : ℕ}
theorem level (h : Fact N r z H') (i : ℕ) :
    (ordinaryReading r (zP z H') (r.k z-i)).1 = val (lane (r.one (zP z H')).u (r.k z-i)) :=
  congrArg Prod.fst (view_at _ _ ((Nat.sub_le _ i).trans_lt h.fits))
set_option maxHeartbeats 5000000 in
theorem amount (G : GRH) (hn : 4 ≤ N) (hk : z.K ∣ 32)
    (hr : Entry r z) (h : Fact N r z H')
    (ho : Ordinary N (r.iz/128) (r.iy/128) (r.lo/256) (r.k z) (r.upper z) z H' (ordinaryReading r (zP z H'))) :
    (∑ q ∈ activeBand N (exp (r.iz/128)) (exp (r.iy/128)), TFinite.tS N (exp (r.iz/128)) q)
      ≤ B .first N (exp (r.iz/128))*units (r.debit (zP z H')) := by
  let s := activeBand N (exp (r.iz/128)) (exp (r.iy/128))
  let W := fun i => 1 + (ordinaryReading r (zP z H') (r.k z-i)).1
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
    exact add_nonneg zero_le_one (view_valid _ (limit_nonneg false) (r.one (zP z H')) _).1
  have hm : Monotone W := by
    intro i j hij
    have ht := anti_spec (limit_nonneg false) h.anti (Nat.sub_le_sub_left hij (r.k z))
    exact add_le_add le_rfl ht.1
  have hL : 9.875 ≤ (r.lower z:ℝ)/z.K := by rw [Row.lower,hr.z_eq]; exact hr.zmin
  have hpay := marked_bound G hk hr.hk hL h.band s hs W hW hm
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
  simp_rw [level h]
  exact (charge_cost _ _ _ _ _ h.band.le).le
set_option maxHeartbeats 5000000 in
theorem ordinary_book_core {L c d : ℝ} {i j : ℕ} (G : GRH) (he : Even N) (hn : 4 ≤ N) (hk : z.K ∣ 32)
    (hr : Entry r z) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (hl : L ≤ log N) (hz : 0.089*log N ≤ (r.iz:ℝ)/128)
    (hprice : 2.4125*(z.H:ℝ)+2.3 ≤ H') (h : Fact N r z H')
    (h₁ : 0 < L) (hi : (i:ℝ) ≤ 0.089*L) (hj : (j:ℝ) ≤ 0.16*L)
    (hai : 1/L ≤ 0.089) (hbj : 2/L ≤ 0.16)
    (hc : 0 < c) (hd : 0 < d)
    (hz' : (4/(c*7.38))*L^1 ≤ 2.7^i) (hu' : (8/(d*7.38))*L^2 ≤ 2.7^j) :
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
    linarith only [hsum,TFinite.cost hh.geo h₁ hl hz hi hj hai hbj hc hd hz' hu']
set_option maxHeartbeats 5000000 in
theorem ordinary_book_strong (G : GRH) (he : Even N) (hn : 4 ≤ N) (hk : z.K ∣ 32)
    (hr : Entry r z) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (hl : 170 ≤ log N) (hz : 0.089*log N ≤ (r.iz:ℝ)/128)
    (hprice : 2.4125*(z.H:ℝ)+2.3 ≤ H') (h : Fact N r z H') :
    let b := B .first N (exp (r.iz/128))
    b*(1 - val (r.minus (zP z H'))) ≤ TFinite.tS N (exp (r.iz/128)) 1 ∧
    TFinite.tDebit N (exp (r.iz/128)) (exp (r.iy/128))
      ≤ b*(units (r.debit (zP z H'))/2 + 0.00004) := by
  rw [show (0.00004:ℝ) = 0.000038+0.000002 by norm_num]
  apply ordinary_book_core (i:=15) (j:=27) G he hn hk hr ha hb hl hz hprice h <;> norm_num
end
end Packets.HalfLine.TSharp
namespace Reciprocal.S09.Near
namespace Extend227
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Packets.HalfLine.TFinite
def setup : OpeningGroup := ⟨227,230,32,3681,320318523496724,6305039478318696,8716,256,5328730941332315,257709988⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : setup.certificate = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : (zP3 setup).verified false = true := by decide +kernel
def p := job (zP3 setup) false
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
def p256:CPX p:=by
 have h:=prep p192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p320:CPX p:=by
 have h:=prep p256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p384:CPX p:=by
 have h:=prep p320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p448:CPX p:=by
 have h:=prep p384 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p480:CPX p:=by
 have h:=prep p448 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p503:CPX p:=by
 have h:=prep p480 23
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def q := job setup true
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
def q512:CPX q:=by
 have h:=prep q448 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q576:CPX q:=by
 have h:=prep q512 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q640:CPX q:=by
 have h:=prep q576 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q704:CPX q:=by
 have h:=prep q640 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q768:CPX q:=by
 have h:=prep q704 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q832:CPX q:=by
 have h:=prep q768 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q896:CPX q:=by
 have h:=prep q832 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q928:CPX q:=by
 have h:=prep q896 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q932:CPX q:=by
 have h:=prep q928 4
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 18 29056 0x18043801804370180436018043501004340080434010043301004330100c320100431008043101004300080430010042f008042f008042f0080c2e008042e
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 656 1085 true block0 :=
  restart p480.ok q896.ok (by decide +kernel)
def block1:=openRows 5 29320 0x18043d018043c018043b018043a0180439
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b1 : RowsOK setup 656 1085 true block1 :=
  restart p480.ok q928.ok (by decide +kernel)
def table := (block0 ++ block1)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 656 1085 true table = true :=
  (b0.join b1).entire p503.ok q932.ok
    (by decide +kernel) hv hc hc' (by decide +kernel)
end Extend227
namespace Extend230
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Packets.HalfLine.TFinite
def setup : OpeningGroup := ⟨230,236,32,3777,320318523496724,6305039478318696,8832,256,5328730941332315,205464317⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : setup.certificate = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : (zP3 setup).verified false = true := by decide +kernel
def p := job (zP3 setup) false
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
def p256:CPX p:=by
 have h:=prep p192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p320:CPX p:=by
 have h:=prep p256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p384:CPX p:=by
 have h:=prep p320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p448:CPX p:=by
 have h:=prep p384 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p480:CPX p:=by
 have h:=prep p448 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p512:CPX p:=by
 have h:=prep p480 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p520:CPX p:=by
 have h:=prep p512 8
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def q := job setup true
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
def q512:CPX q:=by
 have h:=prep q448 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q576:CPX q:=by
 have h:=prep q512 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q640:CPX q:=by
 have h:=prep q576 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q704:CPX q:=by
 have h:=prep q640 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q768:CPX q:=by
 have h:=prep q704 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q832:CPX q:=by
 have h:=prep q768 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q896:CPX q:=by
 have h:=prep q832 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q928:CPX q:=by
 have h:=prep q896 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q960:CPX q:=by
 have h:=prep q928 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q962:CPX q:=by
 have h:=prep q960 2
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 16 29440 0x20044c0200c4b018044a0200448018044701804460180445018044401804430180442018044101004410180440010043f0100c3e018043d
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 673 1115 true block0 :=
  restart p480.ok q928.ok (by decide +kernel)
def block1:=openRows 8 29824 0x30045702804560200454028045302004510280450018044f020044d
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b1 : RowsOK setup 673 1115 true block1 :=
  restart p512.ok q928.ok (by decide +kernel)
def block2:=openRows 2 30112 0x30045b0300459
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b2 : RowsOK setup 673 1115 true block2 :=
  restart p512.ok q960.ok (by decide +kernel)
def table := (block0 ++ (block1 ++ block2))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 673 1115 true table = true :=
  (b0.join (b1.join b2)).entire p520.ok q962.ok
    (by decide +kernel) hv hc hc' (by decide +kernel)
end Extend230
end Reciprocal.S09.Near
end SignedReflection
end
