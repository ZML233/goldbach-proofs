import Mathlib
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionChebyshev
open ArithmeticFunction Finset
-- Mertens estimate supplied by AnalyticNumberTheory.PrimeDistribution.
open AnalyticNumberTheory.PrimeDistribution
namespace RHinge
noncomputable section
theorem sumD {ι : Type} {s : Finset ι} {f : ι → ℝ} {x : ℝ} :
    (∑ i ∈ s, f i) / x = ∑ i ∈ s, f i / x := by simp only [div_eq_mul_inv,sum_mul]
def B : ℝ := 2*(Real.log 4 + 8) + Real.log 2
def W (z v : ℝ) := Icc 1 ⌊Real.exp (v * Real.log z)⌋₊ \ Icc 1 ⌊z/2⌋₊
theorem mass {z v : ℝ} (hz : 2 ≤ z) (hv : 1 ≤ v) :
    (∑ m ∈ W z v, Λ m / m) ≤ (v-1)*Real.log z + B := by
  have hp : 0 < z := by linarith
  have h : z ≤ Real.exp (v * Real.log z) := (Real.log_le_iff_le_exp hp).mp
    (le_mul_of_one_le_left (Real.log_pos (by linarith : 1 < z)).le hv)
  have sub : Icc 1 ⌊z/2⌋₊ ⊆ Icc 1 ⌊Real.exp (v * Real.log z)⌋₊ :=
    Icc_subset_Icc le_rfl (Nat.floor_mono (by linarith))
  rw [W, sum_sdiff_eq_sub sub]
  have h1 := (abs_le.mp (abs_sum_vonMangoldt_div_sub_log_le
    (by linarith : 1 ≤ Real.exp (v * Real.log z)))).2
  have h2 := (abs_le.mp (abs_sum_vonMangoldt_div_sub_log_le (by linarith : 1 ≤ z/2))).1
  rw [Real.log_exp] at h1
  rw [Real.log_div hp.ne' (by norm_num)] at h2
  unfold B
  linarith
def t (z : ℝ) (d : ℕ) := Real.log d / Real.log z
def A (z : ℝ) (D : Finset ℕ) (u : ℝ) := ∑ d ∈ D, (if t z d ≤ u then t z d else 0) / (d:ℝ)
def G (z : ℝ) (D : Finset ℕ) (u : ℝ) := ∑ d ∈ D, max 0 (u-1-t z d)/(d:ℝ)
def J (z : ℝ) (D : Finset ℕ) (u : ℝ) := D.filter (fun d => t z d ≤ u)
theorem tpos {z : ℝ} (hz : 2 ≤ z) {d : ℕ} (hd : z ≤ d) : 1 ≤ t z d :=
  (one_le_div (Real.log_pos (by linarith : 1 < z))).mpr (Real.log_le_log (by linarith) hd)
set_option maxHeartbeats 1200000 in
theorem basic {z u : ℝ} (hz : 2 ≤ z) (hu : 1 ≤ u) (D : Finset ℕ)
    (hd : ∀ d ∈ D, z ≤ (d:ℝ))
    (hc : ∀ d ∈ D, ∀ k : ℕ, k ∣ d → k ≠ 1 → k ∈ D) :
    A z D u ≤ u-1 + G z D u + B/Real.log z * (1+A z D (u-1)) := by
  have hl := Real.log_pos (show 1 < z by linarith)
  let S := J z D u
  let K := insert 1 (J z D (u-1))
  let P := S.sigma (fun d => d.divisorsAntidiagonal.filter (fun x => x.1 ≠ 1))
  let R := K.sigma (fun k => W z (u-t z k))
  let g (x : Σ _ : ℕ, ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨x.2.2,x.2.1⟩
  let F (x : Σ _ : ℕ, ℕ) := Λ x.2 / x.2 / Real.log z / x.1
  have sub : P.image g ⊆ R := by
    intro x hx
    obtain ⟨⟨d,m,k⟩,h,rfl⟩ := mem_image.mp hx
    simp only [P,S,J,mem_sigma,mem_filter,Nat.mem_divisorsAntidiagonal] at h
    obtain ⟨⟨hdD,ht⟩,⟨hmk,h0⟩,hm⟩ := h
    subst d
    have hmD := hc _ hdD m (dvd_mul_right _ _) hm
    have hmz := hd _ hmD
    have hmp : 0 < (m:ℝ) := by linarith
    have hkp : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (right_ne_zero_of_mul h0)
    simp only [t,Nat.cast_mul,Real.log_mul hmp.ne' hkp.ne',add_div] at ht
    have ht' : t z m + t z k ≤ u := ht
    have hv := tpos hz hmz
    simp only [R,K,g,mem_sigma,mem_insert,J,mem_filter,W,mem_sdiff,mem_Icc]
    refine ⟨?_,⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul h0), Nat.le_floor ((Real.log_le_iff_le_exp hmp).mp
      ((div_le_iff₀ hl).mp (show t z m ≤ u-t z k by linarith)))⟩,?_⟩
    · by_cases hk : k = 1
      · exact Or.inl hk
      exact Or.inr ⟨hc _ hdD k (dvd_mul_left _ _) hk, by linarith⟩
    · intro a
      have := (Nat.le_floor_iff (show 0 ≤ z/2 by linarith)).mp a.2
      linarith
  have inj : Set.InjOn g ↑P := by
    rintro ⟨d,m,k⟩ ha ⟨e,n,l⟩ hb he
    simp only [g,Sigma.mk.injEq,heq_eq_eq] at he
    simp only [P,mem_coe,mem_sigma,mem_filter,Nat.mem_divisorsAntidiagonal] at ha hb
    obtain ⟨rfl,rfl⟩ := he
    rw [← ha.2.1.1,← hb.2.1.1]
  have eq : A z D u = ∑ x ∈ P.image g, F x := by
    unfold P at inj ⊢
    rw [sum_image inj, sum_sigma]
    unfold A
    simp only [ite_div,zero_div,← sum_filter]
    refine sum_congr rfl fun d _ => ?_
    unfold t
    rw [← vonMangoldt_sum,← Nat.sum_divisorsAntidiagonal (fun i _ => Λ i),sumD,sumD]
    rw [← sum_subset (filter_subset (fun x : ℕ × ℕ => x.1 ≠ 1) d.divisorsAntidiagonal)
      (fun x hx hn => by
        have h : x.1 = 1 := by simpa [hx] using hn
        simp [h])]
    refine sum_congr rfl fun x hx => ?_
    have hn := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hx).1).1
    simp only [F,g]
    rw [← hn,Nat.cast_mul]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  have hB : 0 ≤ B := by unfold B; positivity
  have hE := div_nonneg hB hl.le
  rw [eq]
  apply (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ =>
    div_nonneg (div_nonneg (div_nonneg vonMangoldt_nonneg (by positivity)) hl.le) (by positivity))).trans
  rw [show R = K.sigma (fun k => W z (u-t z k)) from rfl, sum_sigma]
  calc
    _ ≤ ∑ k ∈ K, (u-1-t z k+B/Real.log z)/(k:ℝ) := by
      refine sum_le_sum fun k hk => ?_
      have hv : 1 ≤ u-t z k := by
        rcases mem_insert.mp hk with rfl|h
        · simpa [t] using hu
        · linarith [(mem_filter.mp h).2]
      simp only [F,← sumD]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply (div_le_iff₀ hl).mpr
      apply (mass hz hv).trans
      rw [add_mul,div_mul_cancel₀ _ hl.ne']
      linarith
    _ ≤ _ := by
      have h1 : 1 ∉ D := by
        intro h
        have := hd _ h
        norm_num at this
        linarith
      have hj : 1 ∉ J z D (u-1) := by simp [J,h1]
      rw [show K = insert 1 (J z D (u-1)) from rfl,sum_insert hj]
      simp only [show t z 1 = 0 by simp [t],Nat.cast_one,div_one,sub_zero]
      unfold G A
      rw [J,sum_filter]
      rw [mul_add,mul_one,mul_sum,add_add_add_comm]
      apply add_le_add_right
      rw [← sum_add_distrib]
      refine sum_le_sum fun d h => ?_
      rw [← mul_div_assoc,← add_div]
      split
      · apply div_le_div_of_nonneg_right _ (by positivity)
        exact add_le_add (le_max_right _ _) (le_mul_of_one_le_right hE (tpos hz (hd d h)))
      · simp only [mul_zero,add_zero]
        exact div_nonneg (le_max_left _ _) (by positivity)
theorem bounded {z : ℝ} (hz : 2 ≤ z) (he : B / Real.log z ≤ 1) (D : Finset ℕ)
    (hd : ∀ d ∈ D, z ≤ (d:ℝ))
    (hc : ∀ d ∈ D, ∀ k : ℕ, k ∣ d → k ≠ 1 → k ∈ D) (n : ℕ)
    (v : ℝ) (hv : v ≤ n) (hv6 : v ≤ 6) : 1 + A z D v ≤ 8^n := by
  have small : ∀ x : ℝ, x < 1 → A z D x = 0 := by
    intro x hx
    refine sum_eq_zero fun d h => ?_
    rw [if_neg (not_le.mpr (hx.trans_le (tpos hz (hd d h)))),zero_div]
  induction n generalizing v with
  | zero =>
    rw [small _ (by norm_num at hv; linarith)]
    norm_num
  | succ n ih =>
    by_cases h : v < 1
    · rw [small _ h,add_zero]
      exact one_le_pow₀ (by norm_num)
    push Not at h
    have hg : G z D v ≤ 5*A z D (v-1) := by
      unfold G A
      rw [mul_sum]
      refine sum_le_sum fun d hdD => ?_
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have ht := tpos hz (hd d hdD)
      split <;> apply max_le <;> linarith
    have ha : 0 ≤ A z D (v-1) := by
      refine sum_nonneg fun d hdD => div_nonneg ?_ (by positivity)
      split
      · exact le_trans zero_le_one (tpos hz (hd d hdD))
      · exact le_rfl
    have hi := ih (v-1) (by push_cast at hv; linarith) (by linarith)
    rw [pow_succ]
    linarith [basic hz h D hd hc,mul_le_mul_of_nonneg_right he (show 0 ≤ 1+A z D (v-1) by linarith)]
end
end RHinge
open RHinge

theorem Conjectures.Goldbach.RoughUniformMangoldtHingesOnSiftedDivisors : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ Z : ℝ, 2 ≤ Z ∧
    ∀ (z : ℝ) (N : ℕ) (u : ℝ), Z ≤ z → 1 ≤ u → u ≤ 6 →
    let R : Finset ℕ := (Finset.Ico 2 N).filter (fun n : ℕ => ∀ p : ℕ, p ∈ n.primeFactors → z ≤ (p:ℝ))
    let D : Finset ℕ := R.filter (fun d : ℕ => (d:ℝ) * z ≤ (N:ℝ))
    let t := fun d : ℕ => Real.log d / Real.log z
    (∑ d ∈ D, ((if t d ≤ u then t d else 0) - max 0 (u-1-t d))/(d:ℝ))
         ≤ u-1+ε) := by
  classical
  intro ε hε
  refine ⟨max 2 (Real.exp (max B (B*8^6/ε))),le_max_left _ _,?_⟩
  intro z N u hz hu hu6 R D T
  obtain ⟨hz,hl⟩ := max_le_iff.mp hz
  have hz0 : 0 < z := by linarith
  have hlog := Real.log_pos (show 1 < z by linarith)
  obtain ⟨h1,h2⟩ := max_le_iff.mp ((Real.le_log_iff_exp_le hz0).mpr hl)
  have hd : ∀ d ∈ D, z ≤ (d:ℝ) := by
    intro d h
    simp only [D,R,mem_filter,mem_Ico] at h
    have hd2 := h.1.1.1
    exact (h.1.2 d.minFac (Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩)).trans
      (by exact_mod_cast Nat.minFac_le (show 0 < d by omega))
  have hc : ∀ d ∈ D, ∀ k : ℕ, k ∣ d → k ≠ 1 → k ∈ D := by
    intro d h k hk hk1
    simp only [D,R,mem_filter,mem_Ico] at h ⊢
    have hd2 := h.1.1.1
    have kp := Nat.pos_of_dvd_of_pos hk (by omega)
    have kd := Nat.le_of_dvd (by omega) hk
    refine ⟨⟨⟨by omega, by omega⟩,fun p hp => h.1.2 p ?_⟩,
      le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr kd) hz0.le) h.2⟩
    obtain ⟨a,b,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨a,b.trans hk,by omega⟩
  have hE : 0 ≤ B/Real.log z := div_nonneg (by unfold B; positivity) hlog.le
  have hb := bounded hz ((div_le_one hlog).mpr h1) D hd hc 6 (u-1)
    (by norm_num; linarith) (by linarith)
  have he := mul_le_mul_of_nonneg_left hb hE
  have hh : B/Real.log z*8^6 ≤ ε := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hlog,mul_comm ε]
    exact (div_le_iff₀ hε).mp h2
  simp only [sub_div, sum_sub_distrib]
  change A z D u - G z D u ≤ _
  linarith [basic hz hu D hd hc]
