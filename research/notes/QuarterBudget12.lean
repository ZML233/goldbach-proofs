import QuarterUnion12
namespace QuarterFifth.Dyadic11
open Finset Mass12 Real
open scoped Classical
noncomputable section
variable {N S Q B R : ℕ}

def shells12 (N B : ℕ) :=
  (family12 N B (Nat.log 2 N+1)).filter fun d => d.m*d.m < N

theorem all12 {s v X : ℕ} (hn : 0 < N) (hb : 0 < B)
    (hm : (B-1)^50 ≤ N^3) (h : multiplicity12 N X B s v ≠ 0) :
    (s,v) ∈ domain12 (shells12 N B) := by
  have ht : N ≤ 2^(Nat.log 2 N+1)*B := (Nat.lt_pow_succ_log_self
    (by decide : 1 < 2) N).le.trans (Nat.le_mul_of_pos_right _ hb)
  obtain ⟨d,hd,hz⟩ := mem_biUnion.mp (coverage12 hn hb hm
    ((Nat.pow_le_pow_right hn (by decide : 9 ≤ 100)).trans (Nat.pow_le_pow_left ht 100)) h)
  have hs : s^100 < N^9 := by
    unfold multiplicity12 at h
    split at h
    next hg => exact (of_decide_eq_true hg).2.2.2
    next => contradiction
  refine mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨hd,?_⟩,hz⟩
  have he : d.m ≤ s := (mem_Ico.mp (mem_product.mp hz).1).1
  by_contra! hh
  have h1 : N ≤ s^2 := by rw [sq]; exact hh.trans (Nat.mul_le_mul he he)
  apply (not_le.mpr hs)
  exact (Nat.pow_le_pow_left h1 9).trans (by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (active12 h).1.pos (by decide))

theorem geometry12 (hs : 2 ≤ S) (hu : S*S < N)
    (hb : N^3 ≤ S^50) (hr : R^6 ≤ S) (hq : 2*(Q*R)^2 ≤ N) :
    (doubling12 N S).valid N Q R := by
  have hp : 0 < S := by omega
  have hk : S ≤ (N-1)/S := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have he : S+S ≤ N := by nlinarith
  have hi : (Q*R)^2 ≤ S*((N-1)/S) := by
    have hm := Nat.mod_lt (N-1) hp
    have hd := Nat.mod_add_div (N-1) S
    omega
  have h2 : R^2 ≤ S := by
    by_cases h : R = 0
    · simp [h]
    exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (by decide : 2 ≤ 6)).trans hr
  refine double_valid12 (by omega) hb ?_ ?_ ?_
  · exact Real.le_sqrt_of_sq_le (by exact_mod_cast h2)
  · exact Real.le_sqrt_of_sq_le (by exact_mod_cast h2.trans hk)
  · rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast hi)

theorem log2bound12 (hn : 0 < N) (hq : Q ≤ N) :
    (Nat.log 2 Q : ℝ) ≤ 2*Real.log N := by
  have h := Nat.pow_log_le_self 2 hn.ne'
  have he := Real.log_le_log (by positivity : (0:ℝ) < 2^Nat.log 2 N)
    (show (2:ℝ)^Nat.log 2 N ≤ N by exact_mod_cast h)
  rw [Real.log_pow] at he
  have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  have hc : (Nat.log 2 Q : ℝ) ≤ Nat.log 2 N := by exact_mod_cast Nat.log_mono_right hq
  norm_num at h2
  nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (Nat.log 2 N))]

theorem lnBound12 (hq : Q ≤ N) : Real.log Q ≤ Real.log N := by
  by_cases h : Q = 0
  · simpa [h] using Real.log_natCast_nonneg N
  exact Real.log_le_log (by positivity) (by exact_mod_cast hq)

def factor12 (C : ℝ) := 2*((C*2*3^2+4)*w12 0)+2

theorem window12 {C : ℝ} (hc : 0 < C) (hn : 0 < N) (hl : 1 ≤ Real.log N)
    (hq : 0 < Q) (hq' : Q ≤ N) (hs : 2 ≤ S) (hu : S+S ≤ N) :
    windowCap12 C Q (S+S) N ≤ factor12 C * Real.sqrt S * (Real.log N)^2 := by
  have hs' : (1:ℝ) ≤ S := by exact_mod_cast (by omega : 1 ≤ S)
  have h1 : (1:ℝ) ≤ Real.sqrt S := Real.le_sqrt_of_sq_le (by simpa using hs')
  have h2 : Real.sqrt ↑(S+S) ≤ 2*Real.sqrt S := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · rw [mul_pow, Real.sq_sqrt (by positivity), Nat.cast_add]
      linarith
  have h3 : Real.log (2*(Q:ℝ)*↑(S+S)) ≤ 3*Real.log N := by
    have hs0 : 0 < S+S := by omega
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    linarith [lnBound12 hu,lnBound12 hq',Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h4 : 0 ≤ Real.log (2*(Q:ℝ)*↑(S+S)) := by
    apply Real.log_nonneg
    exact_mod_cast (by have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hq)
                          (show 0 < S+S by omega)
                       omega : 1 ≤ 2*Q*(S+S))
  have h5 := Real.log_natCast_nonneg (S+S)
  have hw : 0 ≤ w12 0 := inv_nonneg.mpr (Real.log_nonneg
    (le_trans (by norm_num : (1:ℝ) ≤ 2) (le_max_left _ _)))
  have hp : (N.primeFactors.card : ℝ) ≤ 2*Real.log N := by
    have hx : 2^N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p :=
      pow_card_le_prod _ id 2 fun p h => (Nat.mem_primeFactors.mp h).1.two_le
    have hy := Nat.le_log_of_pow_le (by decide : 1 < 2)
      (hx.trans (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd N)))
    exact (Nat.cast_le.mpr hy).trans (log2bound12 hn le_rfl)
  have hg : Real.log N ≤ Real.log N ^ 2 := by nlinarith
  have ha := (lnBound12 hu).trans hg
  unfold windowCap12 thetaCap12
  refine le_trans (b := 2*((C*(2*Real.sqrt S)*(3*Real.log N)^2 +
    2*(2*Real.sqrt S)*Real.log N^2)*w12 0) + 2*Real.log N) ?_ ?_
  · gcongr
  · unfold factor12
    linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.log N))]

def price12 (C : ℝ) := 420*factor12 C + 4*3*149*22

theorem factor_pos12 {C : ℝ} (hc : 0 < C) : 0 < factor12 C := by
  have hw : 0 ≤ w12 0 := inv_nonneg.mpr (Real.log_nonneg
    (le_trans (by norm_num : (1:ℝ) ≤ 2) (le_max_left _ _)))
  unfold factor12
  positivity

theorem single12 {C : ℝ} (hc : 0 < C) (hn : 0 < N) (hl : 1 ≤ Real.log N)
    (hr : 0 < R) (hq : R ≤ Q) (hq' : Q ≤ N)
    (hs : 2 ≤ S) (hu : S+S ≤ N) (hb : R^6 ≤ S) :
    stripCost12 C N Q R (doubling12 N S) ≤ price12 C * Real.log N^4 * N / R := by
  let k := (N-1)/S
  let L := Real.log N
  have hp : 0 < L := by unfold L; linarith
  have hf := factor_pos12 hc
  have h1 : (R:ℝ)^3 ≤ Real.sqrt S := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact_mod_cast hb
  have h2 : (k:ℝ)*S ≤ N := by
    exact_mod_cast (Nat.div_mul_le_self (N-1) S).trans (Nat.sub_le _ _)
  have h3 : (R:ℝ)^3 * k * Real.sqrt S ≤ N := by
    calc
      _ ≤ Real.sqrt S * k * Real.sqrt S := by gcongr
      _ = (k:ℝ)*S := by rw [mul_comm (Real.sqrt S),mul_assoc,Real.mul_self_sqrt (by positivity)]
      _ ≤ _ := h2
  have h4 : 1+Real.log Q ≤ 2*L := by unfold L; linarith [lnBound12 hq']
  have h5 : 1+Real.log ↑(Q/R : ℕ) ≤ 2*L := by
    unfold L
    linarith [lnBound12 ((Nat.div_le_self Q R).trans hq')]
  have h6 : (↑(Nat.log 2 (S+S)+1) : ℝ) ≤ 3*L := by
    push_cast
    unfold L
    linarith [log2bound12 hn hu]
  have h7 : 10 + 4*((Nat.log 2 (Q/R) : ℝ)+1) ≤ 22*L := by
    unfold L
    linarith [log2bound12 hn ((Nat.div_le_self Q R).trans hq')]
  have h8 := window12 hc hn hl (hr.trans_le hq) hq' hs hu
  have ha := Real.log_natCast_nonneg Q
  have hb' := Real.log_natCast_nonneg (Q/R)
  have hw : 0 ≤ windowCap12 C Q (S+S) N := by
    have hw0 : 0 ≤ w12 0 := inv_nonneg.mpr (Real.log_nonneg
      (le_trans (by norm_num : (1:ℝ) ≤ 2) (le_max_left _ _)))
    have h0 := Real.log_natCast_nonneg (S+S)
    unfold windowCap12 thetaCap12
    positivity
  dsimp only [stripCost12, doubling12]
  refine le_trans (b := (2*L)^2*((R:ℝ)*R*(k*(105*(factor12 C * Real.sqrt S * L^2)))) +
    (2*L)^2*(3*L)*149*(22*L)*N/R) ?_ ?_
  · gcongr
  · apply (le_div_iff₀ (by positivity : (0:ℝ) < R)).mpr
    rw [add_mul,div_mul_cancel₀ _ (by positivity : (R:ℝ) ≠ 0)]
    unfold price12
    change _ ≤ _ * L^4 * N
    linarith only [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 420*factor12 C*L^4)]

theorem sumCost12 {C : ℝ} (hc : 0 < C) (hn : 0 < N) (hl : 1 ≤ Real.log N)
    (hr : 0 < R) (hq : R ≤ Q) (hq' : Q ≤ N) (hb : 2 ≤ B) (hbr : R^6 ≤ B) :
    (∑ d ∈ shells12 N B, stripCost12 C N Q R d) + penalty12 Q * ((N/B : ℕ)*105) ≤
    (3*price12 C+840)*Real.log N^5*N/R := by
  let L := Real.log N
  have hp : 0 < L := by unfold L; linarith
  have hf := factor_pos12 hc
  have hprice : 0 < price12 C := by unfold price12; positivity
  have hR : R ≤ B := by simpa using (Nat.pow_le_pow_right hr (by decide : 1 ≤ 6)).trans hbr
  have hcard : ((shells12 N B).card : ℝ) ≤ 3*L := by
    have h : (shells12 N B).card ≤ Nat.log 2 N+1 :=
      (card_filter_le _ _).trans (card_image_le.trans (le_of_eq (card_range _)))
    have he : ((shells12 N B).card : ℝ) ≤ ↑(Nat.log 2 N+1) := by exact_mod_cast h
    push_cast at he
    unfold L
    linarith [log2bound12 hn le_rfl]
  have hsum : (∑ d ∈ shells12 N B, stripCost12 C N Q R d) ≤
      (3*L)*(price12 C*L^4*N/R) := by
    refine le_trans (sum_le_sum (g := fun _ => price12 C*L^4*N/R) ?_) ?_
    · intro d hd
      obtain ⟨hd,hu⟩ := mem_filter.mp hd
      obtain ⟨i,_,rfl⟩ := mem_image.mp hd
      have hs := Nat.le_mul_of_pos_left B (by positivity : 0 < 2^i)
      have h2 := hb.trans hs
      change 2^i*B*(2^i*B) < N at hu
      exact single12 hc hn hl hr hq hq' h2 (by nlinarith) (hbr.trans hs)
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hpen : penalty12 Q ≤ (2*L)^2*(2*L) := by
    have h1 : 1+Real.log Q ≤ 2*L := by unfold L; linarith [lnBound12 hq']
    have h2 := log2bound12 hn hq'
    have h3 := Real.log_natCast_nonneg Q
    unfold penalty12
    gcongr
  have hdiv : ((N/B : ℕ) : ℝ)*R ≤ N := by
    exact_mod_cast (Nat.mul_le_mul_left (N/B) hR).trans (Nat.div_mul_le_self _ _)
  refine (add_le_add hsum (mul_le_mul_of_nonneg_right hpen (by positivity))).trans ?_
  apply (le_div_iff₀ (by positivity : (0:ℝ) < R)).mpr
  rw [add_mul, mul_assoc (3*L), div_mul_cancel₀ _ (by positivity : (R:ℝ) ≠ 0)]
  have hpow : L^3 ≤ L^5 := pow_le_pow_right₀ hl (by decide)
  change _ ≤ _ * L^5 * N
  linarith only [mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ L^3),
    mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg (α := ℝ) N)]

theorem finiteBV12 (hg : Goldbach.GRH) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N X B Q R : ℕ) (T : Finset ℕ),
      0 < N → 1 ≤ Real.log N → 2 ≤ B → N^3 ≤ B^50 → (B-1)^50 ≤ N^3 →
      0 < R → R ≤ Q → Q ≤ N → R^6 ≤ B → 2*(Q*R)^2 ≤ N →
      T ⊆ Icc 1 Q → (∀ q ∈ T, N.Coprime q) →
      (∑ q ∈ T, |massAP12 N (coeff12 N X B (domain12 (shells12 N B))) (N : ZMod q) -
        invPhi q * total N (coeff12 N X B (domain12 (shells12 N B)))|) ≤
      K*Real.log N^5*N/R := by
  obtain ⟨C,hc,h⟩ := grhUnion12 hg
  have hf := factor_pos12 hc
  refine ⟨3*price12 C+840,by unfold price12; positivity,?_⟩
  intro N X B Q R T hn hl hb hB hm hr hq hq' hbr hqr ht hcop
  refine (h N X B Q R (shells12 N B) T hn hB hm hr hq ?_ ?_ ht hcop).trans
    (sumCost12 hc hn hl hr hq hq' hb hbr)
  · intro d hd e he hne
    exact separated12 N B (Nat.log 2 N+1) (mem_filter.mp hd).1 (mem_filter.mp he).1 hne
  · intro d hd
    obtain ⟨hd,hu⟩ := mem_filter.mp hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    have hs := Nat.le_mul_of_pos_left B (by positivity : 0 < 2^i)
    exact geometry12 (hb.trans hs) hu (hB.trans (Nat.pow_le_pow_left hs _)) (hbr.trans hs) hqr

#print axioms all12
#print axioms finiteBV12
end
end QuarterFifth.Dyadic11
