import Mathlib
import Conjectures.Goldbach.TgfqtShort.FinalEstimate
import Conjectures.Goldbach.TgfqtLong.Descent
import Conjectures.Goldbach.TgfqtMainTerm
import Conjectures.TwinPrimes.FqtShortLongAssembly
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleSignBStatements
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts

section
namespace TwinWindow

theorem min_card {a p : ℕ} (hp : p.Prime) (ho : Odd p) (h : 685090 * p^2 < p^a) :
    3786^2 < p^a := by
  have h3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨t, ht⟩ := ho
    omega
  by_cases he : p = 3
  · subst p
    have ha : 15 ≤ a := by
      by_contra! h'
      have := Nat.pow_le_pow_right (by decide : 0 < 3) (show a ≤ 14 by omega)
      norm_num at h this
      omega
    exact lt_of_lt_of_le (by norm_num : 3786^2 < 3^15) (Nat.pow_le_pow_right (by decide) ha)
  · have h5 : 5 ≤ p := by obtain ⟨t, ht⟩ := ho; omega
    exact lt_trans (lt_of_lt_of_le (by norm_num : 3786^2 < 685090 * 5^2)
      (by gcongr : 685090 * 5^2 ≤ 685090 * p^2)) h

theorem width {n j k p M : ℕ} (hj : 51*n/100 < j) (hk : k ≤ n/2)
    (hp : 0 < p) (hm : M < 3*n) :
    M ≤ 300 * p * ((j-k+p-1)/p) := by
  have hr := Nat.mod_lt (j-k+p-1) hp
  have hd := Nat.mod_add_div (j-k+p-1) p
  rw [mul_assoc]
  omega

theorem arch {n m : ℕ} (hm : m < n) : 2*(m:ℝ) ≤ (19/10:ℝ)^n := by
  have hl : 2*(m:ℝ) ≤ (19/10:ℝ)^(m+1) := by
    clear hm
    induction m with
    | zero => norm_num
    | succ m ih =>
      by_cases h : m ≤ 1
      · interval_cases m <;> norm_num
      have hh : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
      rw [pow_succ (19/10:ℝ) (m+1),Nat.cast_succ]
      linarith
  exact hl.trans (pow_le_pow_right₀ (by norm_num) hm)

set_option maxHeartbeats 800000 in
theorem growth {n D : ℕ} (h : 49*n ≤ 100*D) :
    128*(n:ℝ)^2*(2:ℝ)^((D:ℝ)+16*n/3) ≤ 4608000000 * 3785^D := by
  have hn : (n:ℝ) ≤ 3*D := by exact_mod_cast (show n ≤ 3*D by omega)
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/2000 by norm_num) D
  rw [show (1:ℝ)+1/2000 = 2001/2000 by norm_num] at hb
  have ht : (n:ℝ) ≤ 6000*(2001/2000:ℝ)^D := by linarith
  have hex : (2:ℝ)^((D:ℝ)+16*n/3) ≤ (3781:ℝ)^D := by
    apply le_of_pow_le_pow_left₀ (n := 147) (by decide) (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num),← pow_mul, Nat.mul_comm D, pow_mul]
    have hx : 49*(n:ℝ) ≤ 100*D := by exact_mod_cast h
    calc
      _ ≤ (2:ℝ)^(((1747*D:ℕ):ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      _ ≤ _ := by
        rw [Real.rpow_natCast,pow_mul]
        apply pow_le_pow_left₀ (by positivity)
        exact_mod_cast (show (2:ℕ)^1747 ≤ 3781^147 by decide +kernel)
  calc
    _ ≤ 128*(6000*(2001/2000:ℝ)^D)^2*3781^D := by gcongr
    _ = 4608000000 * (((2001/2000:ℝ)^2)*3781)^D := by
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm D]; ring
    _ ≤ _ := by gcongr; norm_num
end TwinWindow
end

section
/- Derived from TgfqtShort.{Progressions,TraceMass,FinalEstimate} in goldbach-proofs,
   commit 01b5d1c04072538a3f69ad7000c5549cb895a6aa (Apache 2.0).
   Changed the degree cutoff, exponential majorant and treatment of degree two. -/
noncomputable section
namespace TgfqtShortProof.Window51
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical ComplexConjugate
section
open Real
def saving (q : ℝ) (p : ℕ) : ℝ :=
  Real.logb q (Real.sqrt q / (3786)) / 2
theorem degree_window {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ 51*n/100) :
    2 ≤ n ∧ m < n ∧ 98*n ≤ 200*(n-m) ∧ 49*n ≤ 100*(n-m) ∧
    5*n ≤ 11*(n-m) ∧ n ≤ 3*(n-m) := by
  omega

theorem base_lower {p : ℕ} (_hp : p.Prime) (_ho : Odd p) : (3785:ℝ) < 3786 := by norm_num
theorem saving_bounds {p : ℕ} {q : ℝ} (hp : p.Prime) (ho : Odd p)
    (h : (3786 : ℝ) ^ 2 < q) :
    1 < q ∧ 0 < saving q p ∧ saving q p < 1 / 4 := by
  have hb := base_lower hp ho
  have h1 : (1 : ℝ) < 3786 := by linarith only [hb]
  have h0 := zero_lt_one.trans h1
  have hq : 1 < q := by nlinarith only [h1, h]
  have hq0 := zero_lt_one.trans hq
  have hs : 3786 < Real.sqrt q := Real.lt_sqrt_of_sq_lt h
  have hr : 1 < Real.sqrt q / (3786) := (one_lt_div h0).mpr hs
  have hu : Real.sqrt q / (3786) < Real.sqrt q :=
    div_lt_self (Real.sqrt_pos.2 hq0) h1
  refine ⟨hq, div_pos (Real.logb_pos hq hr) (by norm_num), ?_⟩
  have hl := Real.logb_lt_logb hq (zero_lt_one.trans hr) hu
  rw [Real.sqrt_eq_rpow, Real.logb_rpow hq0 hq.ne'] at hl
  unfold saving
  rw [Real.sqrt_eq_rpow]
  linarith only [hl]

theorem target_base {p : ℕ} {q : ℝ} (hp : p.Prime) (ho : Odd p)
    (h : (3786 : ℝ) ^ 2 < q) :
    3785 * Real.sqrt q ≤ q ^ (1 - saving q p) := by
  obtain ⟨hq, hd, _⟩ := saving_bounds hp ho h
  have hq0 := zero_lt_one.trans hq
  let A := (3786:ℝ)
  have hA : 3785 < A := base_lower hp ho
  have hA0 : 0 < A := by linarith only [hA]
  have hs := Real.sqrt_pos.2 hq0
  have he : 2 * saving q p = Real.logb q (Real.sqrt q / A) := by
    unfold saving A
    ring
  calc
    3785 * Real.sqrt q ≤ A * Real.sqrt q :=
      mul_le_mul_of_nonneg_right hA.le hs.le
    _ = q ^ (1 - 2 * saving q p) := by
      rw [he, Real.rpow_sub hq0, Real.rpow_one, Real.rpow_logb hq0 hq.ne' (div_pos hs hA0)]
      rw [eq_div_iff (div_pos hs hA0).ne']
      calc
        A * Real.sqrt q * (Real.sqrt q / A) = (Real.sqrt q)^2 := by field_simp
        _ = q := Real.sq_sqrt hq0.le
    _ ≤ q ^ (1 - saving q p) :=
      Real.rpow_le_rpow_of_exponent_le hq.le (by linarith only [hd])

theorem absorb_loss {q : ℝ} {p n m : ℕ} (hp : p.Prime) (ho : Odd p)
    (h : (3786 : ℝ)^2 < q) (hmn : m ≤ 51*n/100) :
    (m : ℝ) ≤ 24 * q ^ ((1 - saving q p) * ((n-m : ℕ) : ℝ)) := by
  have hq := (saving_bounds hp ho h).1
  have hq0 := zero_lt_one.trans hq
  have hs : 1 ≤ Real.sqrt q := by
    rw [Real.sqrt_eq_rpow]
    exact Real.one_le_rpow hq.le (by norm_num)
  have ht : (9/8:ℝ) ≤ q ^ (1 - saving q p) :=
    le_trans (by linarith only [hs]) (target_base hp ho h)
  rw [Real.rpow_mul_natCast hq0.le]
  exact le_trans (linear_budget (n := m) (d := n-m) (by omega))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht _) (by norm_num))

end
section
variable {K : Type} [Field K] {m n k D : ℕ}
variable [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p]
theorem archBase_lb {q : ℝ} (hq : (19/10:ℝ)^24 < q) : 19/10 < archBase q := by
  unfold archBase
  have he : ((19/10:ℝ)^24)^((1:ℝ)/24) = 19/10 := by
    rw [← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  exact he.symm.trans_lt (Real.rpow_lt_rpow (by norm_num) hq (by norm_num))

theorem arch_ap_bound {q : ℝ} (hq : 19/10 < archBase q) (hq0 : 0 < q) {n s m : ℕ}
    (hmn : m < n) (hs : 1 ≤ s) :
    2 * ((m:ℝ) * Real.sqrt (q^s)^n) ≤ ((archBase q^n)^13)^s := by
  let b := archBase q
  have hb : 1 < b := by unfold b; linarith
  have hb0 : 0 < b := zero_lt_one.trans hb
  have he : Real.sqrt (q^s) = (Real.sqrt q)^s := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hq0.le,
      ← Real.rpow_natCast_mul hq0.le,mul_comm (s:ℝ)]
  rw [he,← archBase_pow hq0,← mul_assoc]
  have hx : 2*(m:ℝ) ≤ b^(n*s) :=
    (TwinWindow.arch hmn).trans ((pow_le_pow_left₀ (by norm_num) hq.le n).trans
      (pow_le_pow_right₀ hb.le (Nat.le_mul_of_pos_right _ hs)))
  refine (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ ((b^12)^s)^n)).trans_eq ?_
  simp only [b, ← pow_mul,← pow_add]
  congr 1
  ring

theorem arch_aps {g a b : K[X]} (hg : g.Monic) (hsq : Squarefree g)
    (ha : IsCoprime a g) (hb : IsCoprime b g)
    (hm : 1 ≤ g.natDegree) (hn : g.natDegree < n)
    (hq : (19/10:ℝ)^24 < Fintype.card K) {s : ℕ} (hs : 1 ≤ s) :
    |liftedAP p n g a s - liftedAP p n g b s| ≤ ((archBase (Fintype.card K)^n)^13)^s := by
  let _ : NeZero s := ⟨by omega⟩
  let E := FiniteField.Extension K p s
  let _ := Fintype.ofFinite E
  let i := algebraMap K E
  have he : (Fintype.card E : ℝ) = (Fintype.card K : ℝ)^s := by
    rw [Module.card_eq_pow_finrank (K:=K),FiniteField.finrank_extension K p s,Nat.cast_pow]
  have hsf : Squarefree (g.map i) :=
    PerfectField.separable_iff_squarefree.mp (PerfectField.separable_iff_squarefree.mpr hsq).map
  have ht := weil_pair (hg.map i) hsf (ha.map (mapRingHom i))
    (hb.map (mapRingHom i)) (hm.trans hn.le)
  rw [natDegree_map,he] at ht
  rw [liftedAP_pos,liftedAP_pos]
  exact ht.trans (arch_ap_bound (archBase_lb hq) (by positivity) (by omega) hs)

theorem ap_mass {g a b : K[X]} (hg : g.Monic) (hsq : Squarefree g)
    (ha : IsCoprime a g) (hb : IsCoprime b g)
    (hm : 1 ≤ g.natDegree) (hn : g.natDegree < n)
    (hn2 : 3 ≤ n) (hq : (19/10:ℝ)^24 < Fintype.card K)
    {L₁ L₂ : ℕ} (h₁ : rowInput p n g a L₁) (h₂ : rowInput p n g b L₂) :
    expansion (fun s => liftedAP p n g a s - liftedAP p n g b s)
      (2 * ((56:ℝ)*(L₁+L₂:ℕ)+1)) := by
  obtain ⟨ha₁,ha₂⟩ := integer_ap p hg hm hn.le a
  obtain ⟨hb₁,hb₂⟩ := integer_ap p hg hm hn.le b
  have hs : 4 < archBase (Fintype.card K)^n := by
    calc
      (4:ℝ) < (19/10)^3 := by norm_num
      _ < archBase (Fintype.card K)^3 :=
        pow_lt_pow_left₀ (archBase_lb hq) (by norm_num) (by norm_num)
      _ ≤ _ := pow_le_pow_right₀ (by linarith [archBase_lb hq]) hn2
  have hbound (s : ℕ) (h : 1 ≤ s) : |((apZ p n g a s - apZ p n g b s:ℤ):ℝ)| ≤
      ((archBase (Fintype.card K)^n)^13)^s := by
    rw [Int.cast_sub,ha₂ _ h,hb₂ _ h]
    exact arch_aps p hg hsq ha hb hm hn hq h
  have hr : 0 < aptRadius (Fintype.card K) n := by unfold aptRadius; positivity
  unfold rowInput at h₁ h₂
  have hc := capped.add hr h₁ (capped.neg h₂)
  rw [← pow_add] at hc
  have hh := quantitative_expansion (p:=p) (ha₁.sub hb₁) hs (L:=L₁+L₂) hbound (by
    simpa only [aptRadius,Int.cast_add,Int.cast_neg,sub_eq_add_neg] using hc)
  exact hh.congr fun s h => by rw [Int.cast_sub,ha₂ _ h,hb₂ _ h]

end

section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}
theorem pair_mass (p : ℕ) [Fact p.Prime] [CharP K p] {g a b : K[X]}
    (hg : g.Monic) (hsq : Squarefree g) (ha : IsCoprime a g) (hb : IsCoprime b g)
    (hm : 1 ≤ g.natDegree) (hn : g.natDegree < n) (hn2 : 3 ≤ n)
    (hq : (19/10:ℝ)^24 < Fintype.card K) :
    expansion (fun s => liftedAP p n g a s - liftedAP p n g b s)
      (totalMass (n-g.natDegree) n) :=
  ap_mass p hg hsq ha hb hm hn hn2 hq (row_realized p hg hm hn.le a) (row_realized p hg hm hn.le b)

end
section
variable {n D : ℕ} {q : ℝ} {p : ℕ} [Fact p.Prime]
theorem cost_budget (h : 49*n ≤ 100*D) :
    massCost D n ≤ 4608000000*(3785:ℝ)^D := by
  rw [cost_exact]
  exact TwinWindow.growth h
theorem total_budget (h : 49*n ≤ 100*D) :
    totalMass D n ≤ 1100000000000*(3785:ℝ)^D := by
  have hc := (Nat.floor_le (massCost_nonneg D n)).trans (cost_budget h)
  unfold totalMass
  rw [Nat.cast_add]
  linarith [one_le_pow₀ (show (1:ℝ) ≤ 3785 by norm_num) (n:=D)]

omit [Fact p.Prime] in
theorem total_absorb (hp : p.Prime) (ho : Odd p) (h : (3786 : ℝ)^2 < q)
    (hD : 49*n ≤ 100*D) :
    totalMass D n * radius q D ≤ 1100000000000 * Real.sqrt q * q ^ ((1-saving q p)*(D:ℝ)) := by
  have hq := zero_lt_one.trans (saving_bounds hp ho h).1
  rw [radius_eq hq,Real.rpow_mul_natCast hq.le]
  calc
    _ ≤ (1100000000000*(3785:ℝ)^D) * (Real.sqrt q * (Real.sqrt q)^D) :=
      mul_le_mul_of_nonneg_right (total_budget hD) (by positivity)
    _ = 1100000000000 * Real.sqrt q * (3785 * Real.sqrt q)^D := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (target_base hp ho h) D) (by positivity)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K p]

theorem pair_of_growth (p : ℕ) [Fact p.Prime] [CharP K p] (ho : Odd p)
    (h : (3786 : ℝ)^2 < Fintype.card K) {g a b : K[X]}
    (hm : 1 ≤ g.natDegree) (hn : g.natDegree ≤ 51*n/100) (hg : g.Monic)
    (hs : Squarefree g) (ha : IsCoprime a g) (hb : IsCoprime b g)
    (hw : weakInput p n g a b) :
    |ap n g a - ap n g b| ≤ 1100000000000 * Real.sqrt (Fintype.card K) *
      (Fintype.card K:ℝ)^((1-saving (Fintype.card K) p)*((n-g.natDegree:ℕ):ℝ)) := by
  have hp := Fact.out (p:=p.Prime)
  obtain ⟨C,hC,hR⟩ := hw
  obtain ⟨hn2,hglt,_,hD,_⟩ := degree_window hm hn
  by_cases h3 : 3 ≤ n
  swap
  · have he : n = 2 := by omega
    have hed : n-g.natDegree = 1 := by omega
    apply (ap_pair_trivial hg hglt.le a b).trans
    rw [hed,pow_one,Nat.cast_one,mul_one,he,Nat.cast_ofNat]
    have hb := target_base hp ho h
    apply le_trans _ (mul_le_mul_of_nonneg_left hb (by positivity :
      0 ≤ 1100000000000 * Real.sqrt (Fintype.card K)))
    nlinarith [Real.sq_sqrt (show 0 ≤ (Fintype.card K:ℝ) by positivity)]
  have ht := pair_mass p hg hs ha hb hm hglt h3 (lt_trans (by norm_num : (19/10:ℝ)^24 < 3786^2) h)
  have hr : 0 < radius (Fintype.card K) (n-g.natDegree) := Real.rpow_pos_of_pos (by positivity) _
  have hy := ht.apply_poles hC hr hR
  rw [liftedAP_one _ _ hg,liftedAP_one _ _ hg] at hy
  exact hy.trans (total_absorb hp ho h hD)

end


section
open ProductFiber
variable {K : Type} [Field K] [Fintype K] {g a b : K[X]} {n : ℕ}
theorem uniform_pair (p : ℕ) [Fact p.Prime] [CharP K p] [DecidableEq K]
    (ho : Odd p) (hq : (3786 : ℝ)^2 < Fintype.card K)
    (hm : 1 ≤ g.natDegree) (hn : g.natDegree ≤ 51*n/100) (hg : g.Monic)
    (hs : Squarefree g) (ha : IsCoprime a g) (hb : IsCoprime b g) :
    |ap n g a - ap n g b| ≤ 1100000000000 * Real.sqrt (Fintype.card K) *
      (Fintype.card K:ℝ)^((1-saving (Fintype.card K) p)*((n-g.natDegree:ℕ):ℝ)) := by
  obtain ⟨hn2,hlt,_,_,_⟩ := degree_window hm hn
  exact pair_of_growth p ho hq hm hn hg hs ha hb
    (weak_unconditional p ho hn2 hg hs hm hlt.le ha hb)

theorem uniform_ap (p : ℕ) [Fact p.Prime] [CharP K p] [DecidableEq K]
    (ho : Odd p) (hq : (3786 : ℝ)^2 < Fintype.card K) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n m : ℕ) (g a : K[X]), 1 ≤ m → m ≤ 51*n/100 →
      (g.Monic ∧ g.natDegree = m) → Squarefree g → IsCoprime a g →
      |original n g a - (Fintype.card K:ℝ)^n / phi g| ≤ B *
        (Fintype.card K:ℝ)^((1-saving (Fintype.card K) p)*((n-m:ℕ):ℝ)) := by
  refine ⟨1100000000000 * Real.sqrt (Fintype.card K) + 24,by positivity,?_⟩
  rintro n m g a hm hn ⟨hg,rfl⟩ hs ha
  have he (b) (hb : b ∈ reps g) := uniform_pair p ho hq hm hn hg hs
    ((rep_coprime g a).mpr ha) ((mem_reps hg).mp hb).2
  rw [add_mul]
  exact (error_le_of_pair (by omega) hg ha he).trans
    (add_le_add le_rfl (absorb_loss Fact.out ho hq hn))


end
end TgfqtShortProof.Window51
end
end

section
/- Adapted from goldbach-proofs, 01b5d1c04072538a3f69ad7000c5549cb895a6aa,
   TgfqtLong.LocalAverages, DivisorSums, Fourier, Descent (Apache 2.0).
   Keep the original Frame and Inputs, pass two strictly stronger estimates separately. -/
noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof
theorem tail_to_power51 {x : ℝ} {M t p : ℕ} (hx : 1 < x)
    (hs : (300 * Real.exp 1 * (p : ℝ)) ^ 2 < x)
    (ht : 1 ≤ t) (hM : 1 ≤ M) (hp : 0 < p) (hmt : M ≤ 300 * p * t) :
    2 * (∑ i ∈ Icc (t - 1) M, (Nat.choose M i : ℝ) * x ^ (-(i : ℝ) / 2)) ≤
    2 * Real.sqrt x * x ^ (-(Real.log (Real.sqrt x / (300 * Real.exp 1 * p)) /
      Real.log x) * (t : ℝ)) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hmq : (M : ℝ) ≤ 300 * p * (t : ℝ) := by exact_mod_cast hmt
  have hs' : 300 * Real.exp 1 * (p : ℝ) < Real.sqrt x :=
    (Real.lt_sqrt (by positivity)).2 hs
  have hb : Real.exp 1 * M ≤ (t : ℝ) * (300 * Real.exp 1 * p) := by
    calc
      _ ≤ Real.exp 1 * (300 * p * (t : ℝ)) := mul_le_mul_of_nonneg_left hmq (by positivity)
      _ = _ := by ring
  have hb' := hb.trans (mul_le_mul_of_nonneg_left hs'.le ht0.le)
  refine (Conjectures.TwinPrimes.FqtLocalCharacterSumsAndTailBound.2.2 t M x ht hM hx0 hb').trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.rpow_mul hx0.le, Real.rpow_natCast, Real.rpow_neg hx0.le,
    Real.rpow_def_of_pos hx0, mul_div_cancel₀ _ (Real.log_pos hx).ne',
    Real.exp_log (by positivity), inv_div]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg x) using 1
  ring

theorem tail_width51 {n d p M : ℕ} (hn : n < 100*d) (hp : 0 < p) (hm : M < 3*n) :
    1 ≤ (d+p-1)/p ∧ M ≤ 300 * p * ((d+p-1)/p) := by
  have hr := Nat.mod_lt (d+p-1) hp
  have hd := Nat.mod_add_div (d+p-1) p
  have hb : d ≤ p * ((d+p-1)/p) := by omega
  rw [mul_assoc]
  constructor
  · rw [Nat.le_div_iff_mul_le hp, one_mul]
    omega
  · omega

namespace FqtDerivativeTail
theorem long_gap51 {n j k : ℕ} (hj : 51*n/100 < j) (hk : k ≤ n/2) :
    (n : ℝ)/200 ≤ ((j-k : ℕ) : ℝ) := by
  apply long_gap (j:=j) (k:=k) (n:=n) (by omega) hk
end FqtDerivativeTail
namespace FqtDerivativeTail
open Finset
open scoped BigOperators

theorem long_sum_bound51 {α : Type*} (S : ℕ → Finset α) (q p : ℕ) (om : α → α → ℕ) (ok : ℕ → α → Prop)
    (hq : 2 ≤ q) (hp : 3 ≤ p) (M : ℝ)
    (hcS : ∀ k, (S k).card=q^k)
    (hlo : ∀ (n k : ℕ), 1 ≤ n → k ≤ n/2 → ∀ h : α, ok n h → ∀ Q ∈ S k, (om Q h : ℝ) ≤ M+(n : ℝ)/2400)
    (ε H E : ℝ) (he : 0 < ε) (hH : 0 < H) (hE : 0 < E) :
    let x := (q : ℝ)
    let bound := fun (n d : ℕ) (Q h : α) =>
      H * (2*(n : ℝ)+1) * (2:ℝ)^om Q h * x^((d:ℝ)/2+(width d p : ℝ)) +
        E*x^((d:ℝ)-ε*(width d p : ℝ))
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ h : α, ok n h →
      let long := Icc (51*n/100+1) n
      let small := Icc 0 (n/2)
      (∑ j ∈ long, ∑ k ∈ small, ∑ _B ∈ S (n-j), ∑ Q ∈ S k, (j : ℝ) * n * bound n (j-k) Q h)
        ≤ C*(n:ℝ)^4*x^((1-c)*(n:ℝ)) := by
  dsimp only
  let x := (q:ℝ)
  let c := min (1/4800 : ℝ) (ε/(400*(p:ℝ)))
  let A := 3*H*x^(M+1)+E
  let D := A*(c*Real.log x)⁻¹
  have hx : (2:ℝ) ≤ x := by dsimp [x]; exact_mod_cast hq
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hc : 0 < c := lt_min (by norm_num) (div_pos he (by positivity))
  have hA : 0 < A := by positivity
  have hD : 0 < D := mul_pos hA (inv_pos.mpr (mul_pos hc (Real.log_pos hx1)))
  have hc₁ : 2*c ≤ 1/2400 := by
    have hh : c ≤ 1/4800 := min_le_left _ _
    linarith
  have hc₂ : 2*c ≤ ε/(200*(p:ℝ)) := by
    have hh : c ≤ ε/(400*(p:ℝ)) := min_le_right _ _
    calc
      _ ≤ 2*(ε/(400*(p:ℝ))) := by linarith
      _ = _ := by ring
  refine ⟨c,4*D,hc,by positivity,?_⟩
  intro n hn h hok
  let J := Icc (51*n/100+1) n
  let K := Icc 0 (n/2)
  let bound := fun (d : ℕ) (Q : α) =>
    H*(2*(n:ℝ)+1)*(2:ℝ)^om Q h*x^((d:ℝ)/2+(width d p:ℝ)) +
      E*x^((d:ℝ)-ε*(width d p:ℝ))
  change (∑ j ∈ J, ∑ k ∈ K, ∑ B ∈ S (n-j), ∑ Q ∈ S k, (j:ℝ)*n*bound (j-k) Q)
    ≤ 4*D*(n:ℝ)^4*x^((1-c)*(n:ℝ))
  let T := D*x^((1-c)*(n:ℝ))
  have hT : 0 ≤ T := by positivity
  have hJK (j : ℕ) (hj : j ∈ J) (k : ℕ) (hk : k ∈ K) :
      (∑ B ∈ S (n-j), ∑ Q ∈ S k, (j:ℝ)*n*bound (j-k) Q) ≤ (n:ℝ)^2*T := by
    have hjn : j ≤ n := (mem_Icc.mp hj).2
    have hjl : 51*n/100 < j := by have := (mem_Icc.mp hj).1; omega
    have hkn : k ≤ n/2 := (mem_Icc.mp hk).2
    have hkj : k ≤ j := by
      have hxj : 51*n < j*100 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 100)).1 hjl
      have hxk : k*2 ≤ n := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).1 hkn
      omega
    let d := j-k
    let z := x^((n:ℝ)-d)
    have hz : 0 < z := by positivity
    have hN : ((S (n-j)).card : ℝ)*((S k).card : ℝ) = z := by
      simp_rw [hcS, Nat.cast_pow, ← pow_add]
      change x^(n-j+k) = x^((n:ℝ)-d)
      rw [← Real.rpow_natCast]
      congr 1
      dsimp [d]
      rw [Nat.cast_add, Nat.cast_sub hjn, Nat.cast_sub hkj]
      ring
    have hB (Q : α) (hQ : Q ∈ S k) : bound d Q ≤ T/z := by
      have hh := scaled_bound hx hH hE he hn hp (long_gap51 hjl hkn) hc₁ hc₂
        (hlo n k hn hkn h hok Q hQ)
      have hs : z*bound d Q ≤ A*(n:ℝ)*x^((1-2*c)*(n:ℝ)) := by simpa [z,d,bound,A] using hh
      have hab := absorbed_bound x c A hx1 hc hA.le n
      have hfinal : z*bound d Q ≤ T := hs.trans hab
      exact (le_div_iff₀ hz).2 (by simpa only [mul_comm] using hfinal)
    have hJ : (j:ℝ)*n ≤ (n:ℝ)^2 := by
      have hn' : (j:ℝ) ≤ n := by exact_mod_cast hjn
      simpa [pow_two] using mul_le_mul_of_nonneg_right hn' (by positivity : (0:ℝ) ≤ n)
    calc
      _ ≤ ∑ _B ∈ S (n-j), ∑ _Q ∈ S k, (n:ℝ)^2*(T/z) := by
        refine sum_le_sum fun B hB' => sum_le_sum fun Q hQ => ?_
        exact mul_le_mul hJ (hB Q hQ) (by positivity) (by positivity)
      _ = ((S (n-j)).card : ℝ)*((S k).card : ℝ) * ((n:ℝ)^2*(T/z)) := by
        simp [nsmul_eq_mul]
        ring
      _ = _ := by rw [hN]; field_simp [hz.ne']
  have hJc : (J.card : ℝ) ≤ 2*(n:ℝ) := by
    have h : J ⊆ range (n+1) := fun j hj => by
      rw [mem_range]; exact Nat.lt_succ_of_le (mem_Icc.mp hj).2
    have hh : J.card ≤ n+1 := by simpa using card_le_card h
    exact_mod_cast (show J.card ≤ 2*n by omega)
  have hKc : (K.card : ℝ) ≤ 2*(n:ℝ) := by
    have h : K ⊆ range (n+1) := fun k hk => by
      rw [mem_range]; have hh := (mem_Icc.mp hk).2; omega
    have hh : K.card ≤ n+1 := by simpa using card_le_card h
    exact_mod_cast (show K.card ≤ 2*n by omega)
  have hN : ((n:ℝ)^2*T) ≥ 0 := by positivity
  calc
    _ ≤ ∑ _j ∈ J, ∑ _k ∈ K, (n:ℝ)^2*T := sum_le_sum fun j hj => sum_le_sum fun k hk => hJK j hj k hk
    _ = (J.card:ℝ)*(K.card:ℝ)*((n:ℝ)^2*T) := by simp [nsmul_eq_mul]; ring
    _ ≤ (2*(n:ℝ))*(2*(n:ℝ))*((n:ℝ)^2*T) := by gcongr
    _ = _ := by dsimp [T]; ring

end FqtDerivativeTail
def ShortBound51 (K : Type) [Field K] [Fintype K] [DecidableEq K] (ε E : ℝ) : Prop :=
  ∀ (t : ℕ) (S : Finset K[X]) (w s : K[X] → ℕ) (u : K[X] → K[X] → ℝ),
    Inputs t S w s u → weighted S w ≤ 300*ringChar K*t →
    err t S u ≤ E * (Fintype.card K : ℝ) ^ (-ε * (t:ℝ))

section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open FqtPellet Shift
variable {n j k d : ℕ} {h B Q u v r D D' : K[X]}
theorem Frame.witness51 (ho : Odd (Fintype.card K)) (g : Frame n j k h B Q u v) (hw51 : 51*n/100 < j) (two : Bool)
    (hr : r ∈ mon (j-k)) (hd : D ≠ 0) (he : D = DerSigns.D Q u r.derivative)
    (hd' : D' ≠ 0) (he' : D' = secondD two B v r.derivative) :
    let t := width K (j-k)
    let S := allSet D D' Q B h
    ∃ (s : K[X] → ℕ) (z : K[X] → K[X] → ℝ),
      Inputs t S (TgfqtLongProof.marks D D' Q B h) s z ∧
      weighted S (TgfqtLongProof.marks D D' Q B h) ≤ 300*ringChar K*t ∧
      |fiberTotal (j-k) (U two B Q u v h) r.derivative| ≤
      (Fintype.card K : ℝ)^t * (DerSigns.mass Q u h r.derivative + err t S z) := by
  intro t S
  obtain ⟨c,b,γ,hc,hb,hγ,hval⟩ := g.rep ho two hr hd he hd' he'
  obtain ⟨s,hs,hs'⟩ := all_marked hd g.rel hc hb
  have hn := all_nice hd hd' g.nonzero Q B
  let z := signedAt D D' Q B h c b
  have hm := g.marks hd hd' (he.symm ▸ g.fits.1.degree_D hr)
    (he'.symm ▸ g.deg_second two hr)
  have hw := tail_width51 (show n < 100*(j-k) by have := g.half; omega)
    (CharP.char_is_prime K (ringChar K)).pos hm
  refine ⟨s,z,⟨hw.1,hn,fun _ hp => marks_pos hp,hs,hw.2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 300 ≤ 600)))⟩,hw.2,?_⟩
  have ht : activeSet D Q h ⊆ S := fun _ hp =>
    mem_union_left _ (mem_union_left _ (active_mem hp).1)
  have hprod : |∏ P ∈ S, avg P.natDegree (z P)| ≤ DerSigns.mass Q u h r.derivative := by
    rw [DerSigns.mass, DerSigns.rad, ← he, active_degree hd]
    exact complete_bound ho hn hs ht hs'
  apply (unnorm hr hγ hval).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change |avg t (value S z)| ≤ _
  let a := avg t (value S z)
  let b' := ∏ P ∈ S, avg P.natDegree (z P)
  change |a| ≤ DerSigns.mass Q u h r.derivative + |a-b'|
  exact (show |a| ≤ |b'| + |a-b'| by
    simpa only [add_sub_cancel] using abs_add_le b' (a-b')).trans
      (add_le_add_left hprod _)

theorem Frame.fiber_bound51 (ho : Odd (Fintype.card K)) (g : Frame n j k h B Q u v) (hw51 : 51*n/100 < j) (two : Bool)
    {ε E : ℝ} (hE : 0 ≤ E) (hs : ShortBound51 K ε E)
    (hr : r ∈ mon (j-k)) (hd : DerSigns.D Q u r.derivative ≠ 0) :
    |fiberTotal (j-k) (U two B Q u v h) r.derivative| ≤
      fiberCap h Q u r.derivative (j-k) ε E := by
  by_cases he : secondD two B v r.derivative = 0
  · rw [g.vanish ho two (Or.inr he),abs_zero]
    unfold fiberCap DerSigns.mass
    dsimp only
    positivity
  obtain ⟨s,z,hi,hi51,hb⟩ := g.witness51 ho hw51 two hr hd rfl he rfl
  apply hb.trans
  exact mul_le_mul_of_nonneg_left (add_le_add_right (hs _ _ _ _ _ hi hi51) _) (by positivity)

theorem Frame.sum_bound51 (ho : Odd (Fintype.card K)) (g : Frame n j k h B Q u v) (hw51 : 51*n/100 < j) (two : Bool)
    {ε E : ℝ} (hE : 0 ≤ E) (hs : ShortBound51 K ε E) :
    |∑ W ∈ mon (j-k), U two B Q u v h W| ≤ cap Q h (j-k) ε E :=
  g.accumulate ho two hE fun _ hr hd => g.fiber_bound51 ho hw51 two hE hs hr hd

end
section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

variable {n j k d : ℕ} {B Q h u v : K[X]} {ε E : ℝ}

def ByPair51 (K : Type) [Field K] [Fintype K] [DecidableEq K] (ε E : ℝ) : Prop :=
  ∀ {n j k : ℕ} {h B Q u v : K[X]}, Frame n j k h B Q u v → 51*n/100 < j → ∀ two,
    |∑ W ∈ mon (j-k), U two B Q u v h W| ≤ cap Q h (j-k) ε E
theorem Frame.cell_bound51 (g : Frame n j k h B Q u v) (hw51 : 51*n/100 < j) (hs : ByPair51 K ε E) :
    |cell n j k h B Q| ≤ (n:ℝ) * upper n (j-k) Q h ε E := by
  have hk := g.half
  have h0 := g.dpos
  have hn := g.top
  have hq := (mem_mon_iff.mp g.monQ).2
  have hb (two : Bool) := (hs g hw51 two).trans
    (cap_le (n:=n) (by omega))
  have h1 : |(k:ℝ) * mob Q| ≤ k := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_of_le_one_right (by positivity) (abs_mob_le Q)
  have h2 : |(if 2*k < n then ((n-k:ℕ):ℝ) else 0)| ≤ (n:ℝ)-k := by
    rw [← Nat.cast_sub (by omega)]
    split <;> simp
  rw [g.cell_eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (if 2*k < n then ((n-k:ℕ):ℝ) else 0)]
  apply (add_le_add (mul_le_mul h1 (hb false) (abs_nonneg _) (by positivity))
    (mul_le_mul h2 (hb true) (abs_nonneg _) ((abs_nonneg _).trans h2))).trans
  exact le_of_eq (by ring)

theorem term_bound51 (hE : 0 ≤ E) (hs : ByPair51 K ε E) (hn : h ≠ 0) (hh : h.natDegree < n)
    (hj : j ∈ Icc (51*n/100+1) n) :
    |term n h j| ≤ ∑ k ∈ Icc 0 (n/2), ∑ _B ∈ mon (F:=K) (n-j),
      ∑ Q ∈ mon k, (j:ℝ)*n*upper n (j-k) Q h ε E := by
  obtain ⟨hl,ht⟩ := mem_Icc.mp hj
  rw [term_cells ht hh,abs_neg,abs_mul,Nat.abs_cast]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : (0:ℝ) ≤ j)).trans
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hk' := (mem_Icc.mp hk).2
  have hb : units (n-j) h ⊆ mon (n-j) := fun _ hx => (mem_sel.mp hx).1
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hb (fun B _ _ =>
    sum_nonneg fun Q _ => mul_nonneg (by positivity) (upper_nn hE)))
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : (0:ℝ) ≤ j)).trans
  rw [mul_sum]
  refine sum_le_sum fun B hB => ?_
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : (0:ℝ) ≤ j)).trans
  rw [mul_sum]
  refine sum_le_sum fun Q hQ => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hc : IsCoprime B Q ∧ IsCoprime (B*Q) h
  · obtain ⟨u,v,hu,hv⟩ := choose_uv (h:=h) (mem_mon_iff.mp hQ).1 hc.1
    have g : Frame n j k h B Q u v := ⟨hn,hh,by omega,ht,by omega,hb hB,hQ,hc.1,hc.2,hu,hv⟩
    exact g.cell_bound51 hl hs
  rw [cell_zero hB hc,abs_zero]
  exact mul_nonneg (by positivity) (upper_nn hE)

def GoalField51 (K : Type) [Field K] [Fintype K] [DecidableEq K] : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (h : K[X]), h ≠ 0 → h.natDegree < n →
    |∑ j ∈ Ioc (51*n/100) n, term n h j| ≤ C*(n:ℝ)^4*(Fintype.card K:ℝ)^((1-c)*n)

theorem combine51 (hp : 3 ≤ ringChar K) (he : 0 < ε) (hE : 0 < E) (hs : ByPair51 K ε E) :
    GoalField51 K := by
  obtain ⟨c,C,hc,hC,hb⟩ := FqtDerivativeTail.long_sum_bound51 (mon (F:=K)) (Fintype.card K)
    (ringChar K) (fun Q h => (primes (Q*h)).card+(primes Q).card)
    (fun n h => h ≠ 0 ∧ h.natDegree < n) Fintype.one_lt_card hp
    ((2*(Fintype.card K)^5000:ℕ):ℝ) card_mon FqtGauss.hlo ε (coef K) E he (coef_pos K) hE
  refine ⟨c,C,hc,hC,?_⟩
  intro n h hn hh
  rw [long_Ioc]
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum (fun _ hj => term_bound51 hE.le hs hn hh hj)).trans
    (hb n (by omega) h ⟨hn,hh⟩)

theorem from_short51 (ho : Odd (Fintype.card K)) (hp : 3 ≤ ringChar K)
    (hx : ∃ ε E : ℝ, 0 < ε ∧ 0 < E ∧ ShortBound51 K ε E) : GoalField51 K := by
  obtain ⟨ε,E,he,hE,hs⟩ := hx
  apply combine51 hp he hE
  intro n j k h B Q u v g hw51 two
  exact g.sum_bound51 ho hw51 two hE.le hs


end
def ShortInput51 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p : ℕ) [CharP K p], p.Prime → Odd p →
    (300 * Real.exp 1 * p : ℝ)^2 < Fintype.card K →
    ∃ ε E : ℝ, 0 < ε ∧ 0 < E ∧ ShortBound51 K ε E

theorem link51 (h : ShortInput51) : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (f : Polynomial K) => f.Monic ∧ f.natDegree = n
    let L := fun (f : Polynomial K) => ∑ᶠ P : Polynomial K, if P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ f = P ^ a then (P.natDegree : ℝ) else 0
    let mu := fun (f : Polynomial K) => if Squarefree f then (-1 : ℝ) ^ Set.ncard {P : Polynomial K | P.Monic ∧ Irreducible P ∧ P ∣ f} else 0
    let term := fun (n : ℕ) (h : Polynomial K) (j : ℕ) =>
      (j : ℝ) * ∑ᶠ C : Polynomial K, if M j C ∧ IsCoprime C h then
        mu C * (∑ᶠ b : Polynomial K, if M (n-j) b ∧ IsCoprime b h then L (h+C*b) else 0)
      else 0
    ∀ (p : ℕ) [CharP K p], p.Prime → Odd p → (300 * Real.exp 1 * p : ℝ) ^ 2 < q →
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧
    ∀ (n : ℕ) (h : Polynomial K), h ≠ 0 → h.natDegree < n →
    |∑ j ∈ Finset.Ioc (51*n/100) n, term n h j| ≤ B * (n:ℝ)^4 * q ^ ((1-c) * n)) := by
  classical
  intro K f t q M L mu term p ch hp ho hq
  have hcard : Odd (Fintype.card K) := by
    obtain ⟨e,_,he⟩ := FiniteField.card K p
    rw [he]
    exact ho.pow
  have hp3 : 3 ≤ ringChar K := by
    rw [ringChar.eq K p]
    have h2 := hp.two_le
    obtain ⟨i,hi⟩ := ho
    omega
  exact from_short51 hcard hp3 (h K p hp ho hq)

namespace Wave
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open Shift

theorem from_top51 (hq : (300*Real.exp 1*ringChar K:ℝ)^2 < Fintype.card K) (hw : TopBound K) :
    ∃ ε E : ℝ, 0 < ε ∧ 0 < E ∧ ShortBound51 K ε E := by
  let x := (Fintype.card K:ℝ)
  have hx : 1 < x := by unfold x;exact_mod_cast Fintype.one_lt_card (α:=K)
  have hx0 := zero_lt_one.trans hx
  have hp := (CharP.char_is_prime K (ringChar K)).pos
  have hs : (300:ℝ)*Real.exp 1*ringChar K < Real.sqrt x := (Real.lt_sqrt (by positivity)).mpr hq
  have hlog := Real.log_pos ((one_lt_div (by positivity :
    (0:ℝ) < 300*Real.exp 1*ringChar K)).mpr hs)
  obtain ⟨ψ,hψ⟩ := nontrivial_char K
  refine ⟨_,x*Real.sqrt x,div_pos hlog (Real.log_pos hx),by positivity,?_⟩
  intro t S w s u hi hi51
  rcases le_total (wt S) t with h|h
  · rw [err_zero hi.primes (fun P hp => (hi.shape P hp).periodic) h]
    positivity
  have hm : wt S ≤ weighted S w := sum_le_sum
    (fun P hp => Nat.le_mul_of_pos_right P.natDegree (hi.slots P hp))
  apply (via_top hψ hi (fun d hd => hw t S w s u hi d hd ψ hψ) h).trans
  rw [mul_assoc x (Real.sqrt x)]
  apply mul_le_mul_of_nonneg_left _ hx0.le
  have hh := tail_to_power51 hx hq hi.pos ((hi.pos.trans h).trans hm) hp hi51
  rw [mul_assoc 2 (Real.sqrt x)] at hh
  exact le_of_mul_le_mul_left hh (by norm_num)

end Wave

namespace Fourier
theorem all_long51 (h : ∀ (K : Type) [Field K] [Fintype K],
    Odd (Fintype.card K) → (300 * Real.exp 1 * ringChar K:ℝ)^2 < Fintype.card K →
      NonemptyBound K) : ShortInput51 := by
  intro K _ _ p ch hp ho hq
  have hc : Odd (Fintype.card K) := by
    obtain ⟨e,_,he⟩ := FiniteField.card K p
    rw [he]
    exact ho.pow
  rw [← ringChar.eq K p] at hq
  exact Wave.from_top51 hq
    (Wave.from_pure (from_dual hc (complete_dual (h K hc hq))))

end Fourier

theorem improvedLong : ShortInput51 :=
  Fourier.all_long51 fun _ _ _ ho _ => Polar.Forms.Glass.nonempty_bound ho
end TgfqtLongProof
end
end

section
/- Adapted from goldbach-proofs, 01b5d1c04072538a3f69ad7000c5549cb895a6aa,
   TgfqtShort51, TgfqtMainTerm51, FqtShortLongAssembly and TgfqtTwins51 (Apache 2.0).
   Reassemble at 51/100 with distinct field-size bounds on the two pieces. -/
theorem Conjectures.Goldbach.TgfqtShort51 : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (f : Polynomial K) => f.Monic ∧ f.natDegree = n
    let L := fun (f : Polynomial K) => ∑ᶠ P : Polynomial K, if P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ f = P ^ a then (P.natDegree : ℝ) else 0
    let phi := fun (g : Polynomial K) => (Set.ncard {a : Polynomial K | a.degree < g.degree ∧ IsCoprime a g} : ℝ)
    ∀ (p : ℕ) [CharP K p], p.Prime → Odd p → (3786 : ℝ) ^ 2 < q →
    let δ := Real.logb q (Real.sqrt q / (3786)) / 2
    ∃ B : ℝ, 0 < B ∧ ∀ (n m : ℕ) (g a : Polynomial K), 1 ≤ m → m ≤ 51*n/100 → M m g → Squarefree g → IsCoprime a g →
    |(∑ᶠ f : Polynomial K, if M n f ∧ g ∣ f-a then L f else 0) - q^n / phi g| ≤ B * q ^ ((1-δ) * ((n-m : ℕ) : ℝ))) := by
  classical
  intro K _ _ q M L phi p _ hp ho hq
  let _ : Fact p.Prime := ⟨hp⟩
  exact TgfqtShortProof.Window51.uniform_ap (K := K) p ho hq

noncomputable section
open Polynomial Finset Filter Topology
open scoped Classical
namespace TgfqtM
variable {K : Type} [Field K] [Fintype K] {P A : K[X]} {s t : Finset K[X]}
lemma decay51 (n m d : ℕ) (hm : m = 51*n/100) (hd : d < n) :
    (2 * (m:ℝ) + 1) * Real.exp (d + 8) ≤ 24 * Real.exp 8 * (3/4)^n * 64^m := by
  have h1 : (2 * (m:ℝ) + 1) ≤ 3 * 2 ^ n := by
    have h2 : (n:ℝ) + 1 ≤ 2 ^ n := by
      clear hd hm
      induction n with
      | zero => norm_num
      | succ k ih =>
        have h : (k:ℝ) + 1 ≤ 2 ^ k := ih
        rw [pow_succ, Nat.cast_succ]; linarith
    have h3 : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
    linarith
  have h2 : Real.exp (d + 8) ≤ 3 ^ n * Real.exp 8 := by
    rw [Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    calc
      _ ≤ Real.exp n := Real.exp_le_exp.mpr (by exact_mod_cast hd.le)
      _ = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have h3 : (8:ℝ)^n ≤ 8 * 64^m := by
    calc
      _ ≤ (8:ℝ)^(2*m+1) := by gcongr <;> (norm_num <;> omega)
      _ = _ := by rw [pow_succ, pow_mul]; norm_num; ring
  calc
    _ ≤ 3 * 2 ^ n * (3 ^ n * Real.exp 8) := by gcongr
    _ = 3 * Real.exp 8 * (3/4)^n * 8^n := by
      rw [mul_assoc (3 * Real.exp 8), ← mul_pow, show (3:ℝ)/4 * 8 = 2*3 by norm_num, mul_pow]; ring
    _ ≤ 3 * Real.exp 8 * (3/4)^n * (8 * 64^m) := by gcongr
    _ = _ := by ring

lemma finish51 (hq : 128 ≤ q K) (n : ℕ) (h : K[X]) (hh : h ≠ 0) (hd : h.natDegree < n) :
    |(∑ j ∈ range (51*n/100+1), (j:ℝ) * slice h j) + ∏' p, localF h p| ≤
      24 * Real.exp 8 * q K ^ (-(-Real.log (3/4) / Real.log (q K)) * (n:ℝ)) := by
  have h1 := Real.log_pos (show 1 < q K by linarith)
  have he : q K ^ (-(-Real.log (3/4) / Real.log (q K)) * (n:ℝ)) = (3/4:ℝ)^n := by
    rw [Real.rpow_def_of_pos (qp K), show Real.log (q K) * (-(-Real.log (3/4) / Real.log (q K)) * (n:ℝ)) =
      (n:ℝ) * Real.log (3/4) by field_simp, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 3/4)]
  rw [he]
  exact le_of_mul_le_mul_right ((error hq h hh (51*n/100)).trans (decay51 n _ _ rfl hd)) (by positivity)
end TgfqtM
end

section
open TgfqtM Polynomial Finset
open scoped Classical

set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.TgfqtMainTerm51 : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (f : Polynomial K) => f.Monic ∧ f.natDegree = n
    let phi := fun (g : Polynomial K) => (Set.ncard {a : Polynomial K | a.degree < g.degree ∧ IsCoprime a g} : ℝ)
    let mu := fun (f : Polynomial K) => if Squarefree f then (-1 : ℝ) ^ Set.ncard {P : Polynomial K | P.Monic ∧ Irreducible P ∧ P ∣ f} else 0
    let factor := fun (h P : Polynomial K) =>
      let r := q ^ P.natDegree
      if P.Monic ∧ Irreducible P then (if P ∣ h then r / (r - 1) else 1 - 1 / (r - 1) ^ 2) else 1
    let S := fun h => ∏' P : Polynomial K, factor h P
    ∀ (p : ℕ) [CharP K p], p.Prime → Odd p → (300 * Real.exp 1 * p : ℝ) ^ 2 < q →
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧
    ∀ (n : ℕ) (h : Polynomial K), h ≠ 0 → h.natDegree < n →
    |(∑ j ∈ Finset.range (51*n/100+1), (j:ℝ) * ∑ᶠ C : Polynomial K, if M j C ∧ IsCoprime C h then mu C / phi C else 0) + S h| ≤ B * q ^ (-c * n)) := by
  intro K inst fi
  dsimp only
  intro p charp hp _ hq0
  have hq : 128 ≤ q K := by
    have h1 : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
    have h2 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have h3 : (300:ℝ) ≤ 300 * Real.exp 1 * p := by nlinarith
    unfold q
    nlinarith
  refine ⟨-Real.log (3/4) / Real.log (q K), 24 * Real.exp 8,
    div_pos (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))) (Real.log_pos (by linarith)),
    by positivity, ?_⟩
  intro n h hh hd
  refine le_trans (le_of_eq ?_) (finish51 hq n h hh hd)
  congr 2
  · apply sum_congr rfl
    intro j _
    exact congrArg ((j:ℝ) * ·) (slice_eq h j)
  · exact tprod_congr (factor_eq hq h)
end

open FqtBezoutUnitsAndProgressionAvgAux
open Polynomial Finset
open scoped Classical
namespace FqtAssembly
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
def cut51 (n : ℕ) := 51*n/100
lemma cut_le51 (n : ℕ) : cut51 n ≤ n := by unfold cut51; omega

lemma real_cut51 {n j : ℕ} (hj : j ≤ cut51 n) : 3 * (j : ℝ) ≤ 2 * (n : ℝ) := by
  exact_mod_cast (show 3 * j ≤ 2 * n by unfold cut51 at hj; omega)

lemma single_error51 {n j : ℕ} {h g : F[X]} (hh : h ≠ 0) (hlt : h.natDegree < n)
    (hj : j ≤ cut51 n) (hg : g ∈ units j h)
    {q δ A d : ℝ} (hq : 1 ≤ q) (hA : 0 < A) (hd : 0 < d) (hd1 : d ≤ 1/4)
    (hd2 : 3*d ≤ δ)
    (hap : Squarefree g → |ap n g h - q ^ n / phi g| ≤ A * q ^ ((1-δ)*((n : ℝ)-j))) :
    |(mu g : ℝ) * ((units (n-j) h).sum fun B => Λ (h + g * B)) -
        (mu g : ℝ) / phi g * q ^ n| ≤
      (1+A) * (n : ℝ)^2 * q ^ ((1-d)*(n : ℝ)-j) := by
  have hq0 : 0 < q := by linarith
  by_cases hs : Squarefree g
  · have he : |(mu g : ℝ)| = 1 := by simp [mu,hs,abs_pow]
    rw [div_mul_eq_mul_div, mul_div_assoc,←mul_sub,abs_mul,he,one_mul]
    apply (abs_sub_le _ (ap n g h) _).trans
    apply (add_le_add (ap_error hh hlt (hj.trans (cut_le51 n)) hg) (hap hs)).trans
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hnj := real_cut51 hj
    let r := (1-d)*(n : ℝ)-j
    have hr : 0 ≤ r := by unfold r; nlinarith
    have hr' : (1-δ)*((n : ℝ)-j) ≤ r := by
      have h1 : 0 ≤ (n : ℝ) - j := by linarith
      have h2 := mul_le_mul_of_nonneg_right hd2 h1
      have h3 := mul_le_mul_of_nonneg_left hnj hd.le
      unfold r
      linarith
    calc
      _ ≤ (n : ℝ)^2 * q^r + A * ((n : ℝ)^2 * q^r) := by
        apply add_le_add
        · exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow hq hr)
        · apply mul_le_mul_of_nonneg_left _ hA.le
          apply (Real.rpow_le_rpow_of_exponent_le hq hr').trans
          exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hn)
      _ = _ := by unfold r; ring
  · simp only [mu,ite_eq_right hs,Int.cast_zero,zero_mul,zero_div,sub_self,abs_zero]
    positivity

lemma short_error51 {n : ℕ} {h : F[X]} (hh : h ≠ 0) (hlt : h.natDegree < n)
    {q δ A d : ℝ} (hcard : q = (Fintype.card F : ℝ)) (hq : 1 ≤ q)
    (hA : 0 < A) (hd : 0 < d) (hd1 : d ≤ 1/4) (hd2 : 3*d ≤ δ)
    (hap : ∀ g : F[X], g.Monic → Squarefree g → 1 ≤ g.natDegree →
      g.natDegree ≤ cut51 n → IsCoprime h g →
      |ap n g h - q ^ n / phi g| ≤ A * q ^ ((1-δ)*((n : ℝ)-g.natDegree))) :
    |(Icc 1 (cut51 n)).sum (piece n h) -
      (Icc 1 (cut51 n)).sum (mainTerm h) * q^n| ≤ (1+A) * (n : ℝ)^4 * q ^ ((1-d)*(n : ℝ)) := by
  have hq0 : 0 < q := by linarith
  rw [Finset.sum_mul,← sum_sub_distrib]
  have hk : ((Icc 1 (cut51 n)).card : ℝ) ≤ n := by
    exact_mod_cast (show (Icc 1 (cut51 n)).card ≤ n by rw [Nat.card_Icc]; have := cut_le51 n; omega)
  let M := (1+A) * (n : ℝ)^2
  have hM : 0 ≤ M := by unfold M; positivity
  let r := (1-d)*(n : ℝ)
  calc
    _ ≤ (n : ℝ) * (n * (M * q ^ r)) := by
      apply box _ _ (by positivity) hk
      intro j hj
      obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
      have hjn := hj2.trans (cut_le51 n)
      have hjr : (j : ℝ) ≤ n := by exact_mod_cast hjn
      unfold piece mainTerm
      rw [mul_assoc,←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg j),
        Finset.sum_mul,← sum_sub_distrib]
      apply mul_le_mul hjr _ (abs_nonneg _) (Nat.cast_nonneg n)
      have hc : ((units j h).card : ℝ) ≤ q ^ j := by
        rw [hcard]
        exact_mod_cast (card_le_card (show units j h ⊆ mon j from
          fun _ h' => (mem_sel.mp h').1)).trans_eq (card_mon j)
      have he : M * q ^ r = q ^ j * (M * q ^ (r - j)) := by
        rw [← Real.rpow_natCast q j]
        rw [mul_left_comm, ←Real.rpow_add hq0, add_sub_cancel]
      rw [he]
      apply box _ _ (by positivity) hc
      intro g hg
      obtain ⟨⟨hm,he'⟩,hco⟩ := mem_units.mp hg
      apply single_error51 hh hlt hj2 hg hq hA hd hd1 hd2
      intro hs
      simpa only [he'] using hap g hm hs (by omega) (by omega) hco.symm
    _ = _ := by unfold M r; ring

lemma split_cut51 (n : ℕ) (h : F[X]) :
    (Icc 1 (cut51 n)).sum (piece n h) + (Icc (cut51 n+1) n).sum (piece n h) =
    -((units n h).sum fun f => Λ f * Λ (f+h)) := by
  have he (a b : ℕ) : Icc a b = Ico a (b+1) := by ext; simp
  rw [←split_sum, he, he, he, sum_Ico_consecutive _ (by omega) (Nat.succ_le_succ (cut_le51 n))]

lemma assembly_bound51 {n : ℕ} {h : F[X]} (hh : h ≠ 0) (hlt : h.natDegree < n)
    {q d A B D S b e : ℝ} (hcard : q = (Fintype.card F : ℝ))
    (hq : 1 < q) (hd1 : d ≤ 1/4) (hdb : d ≤ b) (hde : d ≤ e)
    (hB : 0 < B) (hD : 0 < D)
    (hshort : |(Icc 1 (cut51 n)).sum (piece n h) - (Icc 1 (cut51 n)).sum (mainTerm h) * q^n| ≤
      (1+A) * (n : ℝ)^4 * q ^ ((1-d)*(n : ℝ)))
    (hlong : |(Icc (cut51 n+1) n).sum (piece n h)| ≤ B * (n : ℝ)^4 * q ^ ((1-b)*(n : ℝ)))
    (htail : |(Icc 1 (cut51 n)).sum (mainTerm h) + S| ≤ D * q ^ (-e*(n : ℝ))) :
    let R := (4+A+B+D) * (n : ℝ)^4 * q ^ ((1-d)*(n : ℝ))
    |corr n h - S*q^n| ≤ R ∧ |countPairs n h * (n : ℝ)^2 - S*q^n| ≤ R := by
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 := Nat.cast_nonneg (α := ℝ) n
  have hq0 : 0 < q := by linarith
  let r := (1-d)*(n : ℝ)
  let M := (n : ℝ)^4 * q^r
  have hr : (n : ℝ)/2 ≤ r := by unfold r; nlinarith
  have h3 : (n : ℝ)^3 ≤ (n : ℝ)^4 := pow_le_pow_right₀ hn (by decide)
  have hm : (n : ℝ)^3 ≤ M :=
    h3.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hq.le (by linarith)))
  have h1 : |corr n h - ((units n h).sum fun f => Λ f * Λ (f+h))| ≤ M := by
    rw [abs_sub_comm]
    apply le_trans _ hm
    rw [show (n : ℝ)^3 = n * (n : ℝ)^2 by ring]
    apply restrict_error hh hlt (Subset.refl (mon n))
      (fun f hf => (mem_sel.mp hf).1) (fun f hf hc => mem_sel.mpr ⟨hf,hc⟩)
      (sq_nonneg _) (fun _ hf => corr_bound hlt hf)
    intro f hf
    simp [hf]
  have h2 : |countPairs n h * (n : ℝ)^2 - corr n h| ≤ 2*M := by
    apply (count_error hlt).trans
    rw [←hcard,←Real.rpow_natCast q (n/2),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hv : ((n/2 : ℕ) : ℝ) ≤ (n : ℝ)/2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ)<2)]
      exact_mod_cast (show n/2*2 ≤ n by omega)
    exact mul_le_mul h3 (Real.rpow_le_rpow_of_exponent_le hq.le (hv.trans hr))
      (by positivity) (by positivity)
  have h4 : |(Icc (cut51 n+1) n).sum (piece n h)| ≤ B*M := by
    apply hlong.trans
    unfold M r
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq.le
      (mul_le_mul_of_nonneg_right (by linarith) hn0)) (by positivity)
  have h5 : |((Icc 1 (cut51 n)).sum (mainTerm h) + S)*q^n| ≤ D*M := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < q^n)]
    apply (mul_le_mul_of_nonneg_right htail (by positivity : 0 ≤ q^n)).trans
    rw [mul_assoc, ← Real.rpow_add_natCast hq0.ne']
    apply mul_le_mul_of_nonneg_left _ hD.le
    apply le_trans _ (le_mul_of_one_le_left (by positivity : 0 ≤ q^r) (one_le_pow₀ (n := 4) hn))
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    unfold r
    nlinarith
  have hsh : |(Icc 1 (cut51 n)).sum (piece n h) - (Icc 1 (cut51 n)).sum (mainTerm h) * q^n| ≤
      (1+A)*M := by unfold M r; rwa [←mul_assoc]
  dsimp only
  rw [mul_assoc (4+A+B+D)]
  exact together (by positivity) h1 h2 hsh h4 h5 (split_cut51 n h)
end
end FqtAssembly

open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux FqtAssembly
open scoped Classical
noncomputable section


set_option maxHeartbeats 2000000 in
theorem Conjectures.Goldbach.TgfqtTwins51 : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (f : Polynomial K) => f.Monic ∧ f.natDegree = n
    let factor := fun (h P : Polynomial K) =>
      let r := q ^ P.natDegree
      if P.Monic ∧ Irreducible P then (if P ∣ h then r / (r - 1) else 1 - 1 / (r - 1) ^ 2) else 1
    let S := fun h => ∏' P : Polynomial K, factor h P
    ∀ (p : ℕ) [CharP K p], p.Prime → Odd p → (300 * Real.exp 1 * p : ℝ) ^ 2 < q → (3786:ℝ)^2 < q →
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧
    ∀ (n : ℕ) (h : Polynomial K), h ≠ 0 → h.natDegree < n →
    |(n:ℝ)^2 * (Set.ncard {f : Polynomial K | M n f ∧ Irreducible f ∧ Irreducible (f + h)} : ℝ) - S h * q^n| ≤ B * q ^ ((1-c) * n)) := by
  classical
  intro K _ _ q M factor S p _ hp ho hq hsmall
  have hq1 : 1 < q := by
    unfold q
    exact_mod_cast (Fintype.one_lt_card (α := K))
  let δ := Real.logb q (Real.sqrt q / (3786)) / 2
  have hδ : 0 < δ := by
    have hp' : 0 < p := hp.pos
    have hx : 3786 < Real.sqrt q :=
      (Real.lt_sqrt (by positivity)).mpr hsmall
    exact div_pos (Real.logb_pos hq1 ((one_lt_div (by positivity)).mpr hx)) (by norm_num)
  obtain ⟨A,hA,ha⟩ := Conjectures.Goldbach.TgfqtShort51 K p hp ho hsmall
  obtain ⟨b,B,hb,hB,hl⟩ := TgfqtLongProof.link51 TgfqtLongProof.improvedLong K p hp ho hq
  obtain ⟨e,D,he,hD,ht⟩ := Conjectures.Goldbach.TgfqtMainTerm51 K p hp ho hq
  let d := min (min (1/4) (δ/3)) (min b e)
  have hd : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hd2 : 3*d ≤ δ := by
    have hu : d ≤ δ/3 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [hu]
  have hdb : d ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hde : d ≤ e := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C,hC,habs⟩ := absorb hq1 hd (show 0 < 4+A+B+D by positivity)
  refine ⟨d/2,C,by positivity,hC,?_⟩
  intro n h hh hlt
  let φ (g : K[X]) : ℝ := Set.ncard {a : K[X] | a.degree < g.degree ∧ IsCoprime a g}
  have hφ (g : K[X]) (hg : g.Monic) : φ g = phi g := by
    have heq : {a : K[X] | a.degree < g.degree ∧ IsCoprime a g} =
        ↑(sel (low g.natDegree) (fun a => IsCoprime a g)) := by
      ext a
      rw [Set.mem_ofPred_eq,mem_coe,mem_sel,mem_low_iff_degree_lt,degree_eq_natDegree hg.ne_zero]
    unfold φ phi
    rw [heq,Set.ncard_coe_finset]
  have hap (g : K[X]) (hg : g.Monic) (hs : Squarefree g)
      (hg1 : 1 ≤ g.natDegree) (hg2 : g.natDegree ≤ cut51 n) (hc : IsCoprime h g) :
      |ap n g h - q^n / phi g| ≤ A * q ^ ((1-δ)*((n:ℝ)-g.natDegree)) := by
    have ha' := ha n g.natDegree g h hg1 hg2 ⟨hg,rfl⟩ hs hc
    let T := sel (mon n) (fun G => g ∣ G - h)
    have heq : (∑ᶠ f : K[X], if M n f ∧ g ∣ f-h then TgfqtLongProof.mang f else 0) =
        ap n g h := by
      rw [finsum_eq_sum_of_support_subset _ (s := T)]
      · apply sum_congr rfl
        intro f hf
        have hf' := mem_sel.mp hf
        have hfM := mem_mon_iff.mp hf'.1
        rw [ite_eq_left (show M n f ∧ g ∣ f-h from ⟨hfM,hf'.2⟩)]
        exact TgfqtLongProof.eq_mang hfM.1.ne_zero
      · intro f hf
        have hm : M n f ∧ g ∣ f-h := by
          by_contra hn
          exact hf (ite_eq_right hn)
        exact mem_sel.mpr ⟨mem_mon_iff.mpr hm.1,hm.2⟩
    rw [← heq,← hφ g hg,← Nat.cast_sub (hg2.trans (cut_le51 n))]
    exact ha'
  have hsh := short_error51 hh hlt (q := q) rfl hq1.le hA hd hd1 hd2 hap
  have hlong : |∑ j ∈ Icc (cut51 n+1) n, piece n h j| ≤
      B * (n:ℝ)^4 * q^((1-b)*n) := by
    have hl' := hl n h hh hlt
    change |∑ j ∈ Ioc (cut51 n) n, TgfqtLongProof.term n h j| ≤ _ at hl'
    rw [show Ioc (cut51 n) n = Icc (cut51 n + 1) n from (Finset.Icc_succ_left_eq_Ioc _ _).symm] at hl'
    suffices heq : (∑ j ∈ Icc (cut51 n+1) n, TgfqtLongProof.term n h j) =
        ∑ j ∈ Icc (cut51 n+1) n, piece n h j by rwa [heq] at hl'
    apply sum_congr rfl
    intro j hj
    rw [TgfqtLongProof.term_units, piece]
    apply congrArg ((j:ℝ) * ·)
    apply sum_congr rfl
    intro g hg
    rw [TgfqtLongProof.eq_mobZ]
    apply congrArg ((mu g:ℝ) * ·)
    apply sum_congr rfl
    intro u hu
    have hm := TgfqtLongProof.mon_add_prod hlt (mem_Icc.mp hj).2
      (mem_sel.mp hg).1 (mem_sel.mp hu).1
    exact TgfqtLongProof.eq_mang (mem_mon_iff.mp hm).1.ne_zero
  have htail : |(∑ j ∈ Icc 1 (cut51 n), mainTerm h j) + S h| ≤ D * q ^ (-e*n) := by
    have ht' := ht n h hh hlt
    let R (j : ℕ) := (j:ℝ) * ∑ᶠ g : K[X], if M j g ∧ IsCoprime g h then
      TgfqtLongProof.mob g / φ g else 0
    change |(∑ j ∈ range (cut51 n + 1), R j) + S h| ≤ _ at ht'
    have hR (j : ℕ) : R j = mainTerm h j := by
      unfold R M mainTerm
      rw [TgfqtLongProof.finsum_units]
      apply congrArg ((j:ℝ) * ·)
      apply sum_congr rfl
      intro g hg
      rw [TgfqtLongProof.eq_mobZ,hφ g (mem_mon_iff.mp (mem_sel.mp hg).1).1]
      rfl
    have heq : range (cut51 n + 1) = insert 0 (Icc 1 (cut51 n)) := by
      ext i
      simp only [mem_range,mem_insert,mem_Icc]
      omega
    rw [heq,sum_insert (by simp),show R 0 = 0 by simp [R],zero_add,
      sum_congr rfl (fun j _ => hR j)] at ht'
    exact ht'
  have hbound := assembly_bound51 hh hlt (q := q) rfl hq1 hd1 hdb hde hB hD
    (S := S h) hsh hlong htail
  have heq : {f : K[X] | M n f ∧ Irreducible f ∧ Irreducible (f+h)} =
      ↑(sel (mon n) (fun f => Irreducible f ∧ Irreducible (f+h))) := by
    ext f
    rw [Set.mem_ofPred_eq,mem_coe,mem_sel,mem_mon_iff]
  rw [heq,Set.ncard_coe_finset,mul_comm ((n:ℝ)^2)]
  exact hbound.2.trans (habs n)

end
end

section
/- The geometric estimates are kept separate from the changes of variables.
   Use the Euler factors in BundleSignBStatements and the monic-polynomial
   counting conventions of FqtShortLongAssembly. -/
noncomputable section
namespace TwinWindow
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux FqtAssembly
open scoped Classical
variable {F : Type} [Field F] [Fintype F]

def encode (n : ℕ) (a : Fin n → F) : F[X] :=
  X ^ n + ∑ i : Fin n, C (a i) * X ^ i.val

theorem encode_inj (n : ℕ) : Function.Injective (encode (F:=F) n) := by
  intro a b h
  have e := add_left_cancel (show X ^ n + (∑ i : Fin n, C (a i) * X ^ i.val) =
    X ^ n + (∑ i : Fin n, C (b i) * X ^ i.val) from h)
  funext i
  have hc := congrArg (fun f : F[X] => f.coeff i.val) e
  simpa only [polyOfVec_coeff, dite_eq_left i.isLt] using hc

def total (n : ℕ) (h : F[X]) : ℕ :=
  (univ.filter (fun a : Fin n → F => Irreducible (encode n a) ∧
    Irreducible (encode n a + h))).card

variable [DecidableEq F]

theorem encoded (n : ℕ) : (univ.image (encode (F:=F) n)) = mon n := by
  simp only [mon,low,image_image,Function.comp_def]
  rfl

theorem total_eq (n : ℕ) (h : F[X]) :
    (total n h : ℝ) = countPairs n h := by
  let P := fun f : F[X] => Irreducible f ∧ Irreducible (f+h)
  have he : (univ.filter (fun a => P (encode n a))).image (encode n) =
      sel (mon n) P := by
    rw [← encoded]
    ext f
    simp only [mem_image,mem_filter,mem_univ,true_and,mem_sel]
    constructor
    · rintro ⟨a,hp,rfl⟩
      exact ⟨⟨a,rfl⟩,hp⟩
    · rintro ⟨⟨a,rfl⟩,hp⟩
      exact ⟨a,hp,rfl⟩
  unfold countPairs total
  rw [← he, card_image_of_injective _ (encode_inj n)]

theorem total_set (n : ℕ) (h : F[X]) :
    {f : F[X] | (f.Monic ∧ f.natDegree = n) ∧ Irreducible f ∧ Irreducible (f+h)}.ncard =
      total n h := by
  have he : {f : F[X] | (f.Monic ∧ f.natDegree = n) ∧ Irreducible f ∧ Irreducible (f+h)} =
      ↑(sel (mon n) (fun f => Irreducible f ∧ Irreducible (f+h))) := by
    ext f
    rw [Set.mem_ofPred_eq,mem_coe,mem_sel,mem_mon_iff]
  rw [he,Set.ncard_coe_finset]
  exact (Nat.cast_inj (R:=ℝ)).mp (total_eq n h).symm

def atom (h P : F[X]) : ℝ :=
  let r := (Fintype.card F : ℝ)^P.natDegree
  if P ∣ h then (1 - r⁻¹)⁻¹ else 1 - (r - 1)⁻¹ ^ 2

def singular (h : F[X]) : ℝ :=
  ∏' P : {P : F[X] // P.Monic ∧ Irreducible P}, atom h P.val

open ChowlaAndTwinPrimeOverFqT in
theorem positive (hF : 3 ≤ Fintype.card F) (h : F[X]) (hh : h ≠ 0) :
    0 < singular h := by
  have hs := singularSeries_pos_of_three_le_card
    (by rw [Nat.card_eq_fintype_card]; exact hF) hh
  suffices he : singular h = 𝔖_q h by rwa [he]
  unfold singular 𝔖_q
  apply tprod_congr
  intro P
  let Q : ChowlaAndTwinPrimeOverFqT.primes F := P
  have hn : ‖Q‖ = (Fintype.card F:ℝ) ^ P.val.natDegree := by
    change ‖P.val‖ = _
    rw [norm_eq_pow_natDegree P.property.1.ne_zero, Nat.card_eq_fintype_card]
  have hx := one_lt_norm_primes Q
  change atom h P.val = (1 - ‖Q‖⁻¹ - ‖Q‖⁻¹ * indicator (¬ P.val ∣ h)) / (1 - ‖Q‖⁻¹)^2
  dsimp only [atom]
  rw [← hn]
  by_cases hd : P.val ∣ h
  · rw [ite_eq_left hd,eulerFactor_of_dvd hx (not_not.mpr hd)]
    have h0 := (zero_lt_one.trans hx).ne'
    rw [show 1 - ‖Q‖⁻¹ = (‖Q‖ - 1) / ‖Q‖ by rw [sub_div,div_self h0,one_div],inv_div]
  · rw [ite_eq_right hd,eulerFactor_of_not_dvd hx hd]
    simp [one_div]

theorem to_singular (h : F[X]) (f : F[X] → ℝ)
    (hf : ∀ P, P.Monic → Irreducible P → f P = atom h P) :
    (∏' P : F[X], if P.Monic ∧ Irreducible P then f P else 1) = singular h := by
  let g := fun P : F[X] => if P.Monic ∧ Irreducible P then f P else 1
  have hu : Function.mulSupport g ⊆ {P : F[X] | P.Monic ∧ Irreducible P} := by
    intro P hp
    by_contra hn
    exact hp (ite_eq_right hn)
  change (∏' P, g P) = _
  rw [← tprod_subtype_eq_of_mulSupport_subset hu]
  exact tprod_congr fun P => (ite_eq_left P.property).trans (hf _ P.property.1 P.property.2)

def wt (f : F[X]) : ℝ :=
  if h : ∃ (p : F[X]) (k : ℕ), p.Monic ∧ Irreducible p ∧ 0 < k ∧ f = p^k then
    ((Classical.choose h).natDegree : ℝ) else 0

theorem wt_eq (f : F[X]) : wt f = Λ f := by
  unfold wt
  split
  · rename_i u
    obtain ⟨k,hp,hi,hk,he⟩ := u.choose_spec
    exact ((congrArg Λ he).trans (lambda_pow hp hi hk)).symm
  · rename_i u
    symm
    apply lambda_eq_zero_of_not_prime_pow
    rintro ⟨P,hp,hi,k,hk,he⟩
    exact u ⟨P,k,hp,hi,hk,he⟩

theorem drop_weights (h : F[X]) {δ B : ℝ} (hd : 0 < δ) (hB : 0 < B)
    (hb : ∀ n : ℕ, h.natDegree < n →
      |corr n h - singular h * (Fintype.card F : ℝ)^n| ≤
      B * (Fintype.card F : ℝ)^((1-δ)*(n:ℝ))) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, h.natDegree < n →
      |(n:ℝ)^2 * total n h - singular h * (Fintype.card F : ℝ)^n| ≤
      C * (Fintype.card F : ℝ)^((1-c)*(n:ℝ)) := by
  let q : ℝ := Fintype.card F
  let d := min δ (1/2)
  have hq : 1 < q := by unfold q; exact_mod_cast Fintype.one_lt_card (α:=F)
  have hd' : 0 < d := lt_min hd (by norm_num)
  obtain ⟨C,hC,hc⟩ := absorb hq hd' (show 0 < 2+B by positivity)
  refine ⟨d/2,C,by positivity,hC,?_⟩
  intro n hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have he : q^(n/2:ℕ) ≤ q^((1-d)*(n:ℝ)) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    have h2 : 2*(((n/2:ℕ)):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
    nlinarith [min_le_right δ (1/2:ℝ),show d ≤ 1/2 from min_le_right _ _]
  have he' : q^((1-δ)*(n:ℝ)) ≤ q^((1-d)*(n:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hq.le (by gcongr; exact min_le_left _ _)
  rw [total_eq,mul_comm ((n:ℝ)^2)]
  apply le_trans (abs_sub_le _ (corr n h) _)
  apply le_trans (add_le_add (count_error hn) (hb n hn))
  apply le_trans _ (hc n)
  rw [add_mul,add_mul]
  exact add_le_add (mul_le_mul (by gcongr <;> norm_num) he (by positivity) (by positivity))
    (mul_le_mul (le_mul_of_one_le_right hB.le (one_le_pow₀ hn1)) he' (by positivity) (by positivity))
end TwinWindow
end
end

section
namespace TwinWindow
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux FqtAssembly
open scoped Classical

theorem normalize {q s c B x : ℝ} {n : ℕ} (hq : 1 < q) (hs : 0 < s)
    (hB : 0 < B) (hn : 1 ≤ n)
    (hx : |x - s*q^n| ≤ B * q^((1-c)*(n:ℝ))) :
    |x / (q^n*s) - 1| ≤ B/s * (n:ℝ)^2 * q^(-c*(n:ℝ)) := by
  have hq0 : 0 < q := by linarith
  have hp : 0 < q^n*s := by positivity
  have hr : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm (q^n) s]
  apply hx.trans
  calc
    _ = B/s * q^(-c*(n:ℝ)) * (s*q^n) := by
      rw [show (1-c)*(n:ℝ) = -c*n + n by ring,Real.rpow_add hq0,Real.rpow_natCast]
      field_simp
    _ ≤ _ := by
      have hb : B/s ≤ B/s * (n:ℝ)^2 :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr)
      gcongr

set_option maxHeartbeats 2800000 in
theorem assemble (oddEstimate : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (f : Polynomial K) => f.Monic ∧ f.natDegree = n
    let factor := fun (h P : Polynomial K) =>
      let r := q ^ P.natDegree
      if P.Monic ∧ Irreducible P then (if P ∣ h then r / (r - 1) else 1 - 1 / (r - 1) ^ 2) else 1
    let S := fun h => ∏' P : Polynomial K, factor h P
    ∀ (p : ℕ) [CharP K p], p.Prime → Odd p → (300 * Real.exp 1 * p : ℝ) ^ 2 < q → (3786:ℝ)^2 < q →
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧
    ∀ (n : ℕ) (h : Polynomial K), h ≠ 0 → h.natDegree < n →
    |(n:ℝ)^2 * (Set.ncard {f : Polynomial K | M n f ∧ Irreducible f ∧ Irreducible (f + h)} : ℝ) - S h * q^n| ≤ B * q ^ ((1-c) * n)))
    (evenEstimate : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] [CharP F 2],
    let q := Fintype.card F
    2^19 ≤ q →
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → F)).image (fun a =>
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.monomial i.1 (a i))
    let L := fun f : Polynomial F =>
      if h : ∃ (p : Polynomial F) (k : ℕ), p.Monic ∧ Irreducible p ∧ 0 < k ∧ f = p^k then
        ((Classical.choose h).natDegree : ℝ) else 0
    let S := fun D : Polynomial F => ∏' p : Polynomial F, if p.Monic ∧ Irreducible p then
      if p ∣ D then (1 - 1 / (q : ℝ) ^ p.natDegree)⁻¹
      else 1 - 1 / ((q : ℝ) ^ p.natDegree - 1)^2 else 1
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ h : Polynomial F, h ≠ 0 → h.natDegree < n →
        |(∑ f ∈ M n, L f * L (f+h)) - (q : ℝ)^n * S h| ≤
          C * (q : ℝ)^((1-δ)*(n : ℝ)))) : (by
  classical
  exact ∀ (p a : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F],
      Fintype.card F = p ^ a → 685090 * p ^ 2 < p ^ a →
      ∀ (h : Polynomial F), h ≠ 0 →
      let q : ℝ := (Fintype.card F : ℝ)
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
        ∀ n : ℕ, h.natDegree < n →
          let mkM : (Fin n → F) → Polynomial F := fun f =>
            Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)
          let pairCnt : ℕ := ((Finset.univ : Finset (Fin n → F)).filter
            (fun f => Irreducible (mkM f) ∧ Irreducible (mkM f + h))).card
          let sing : ℝ := ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
            if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
            else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
          0 < sing ∧
          |(n : ℝ) ^ 2 * (pairCnt : ℝ) / (q ^ n * sing) - 1| ≤
            C * (n : ℝ) ^ 2 * q ^ (-c * (n : ℝ))) := by
  classical
  intro p a hp F _ _ hc hq h hh q
  have hc' : ringChar F = p := by
    obtain ⟨d, hprime, hd⟩ := FiniteField.card F (ringChar F)
    have dvd : ringChar F ∣ p ^ a := by
      rw [← hc, hd]
      exact dvd_pow_self _ d.property.ne'
    exact (Nat.dvd_prime hp.out).mp (hprime.dvd_of_dvd_pow dvd) |>.resolve_left hprime.ne_one
  letI : CharP F p := hc' ▸ (inferInstance : CharP F (ringChar F))
  have hq1 : 1 < q := by unfold q; exact_mod_cast Fintype.one_lt_card (α:=F)
  have hq3 : 3 ≤ Fintype.card F := by
    rw [hc]
    have h2 : 4 ≤ p^2 := by have := hp.out.two_le; nlinarith
    omega
  have hs := positive hq3 h hh
  suffices H : ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ n : ℕ, h.natDegree < n →
      |(n:ℝ)^2 * total n h - singular h * q^n| ≤ B * q^((1-c)*(n:ℝ)) by
    obtain ⟨c,B,hc0,hB,hb⟩ := H
    refine ⟨c,hc0,B/singular h,div_pos hB hs,?_⟩
    intro n hn
    exact ⟨hs,normalize hq1 hs hB (by omega) (hb n hn)⟩
  by_cases he : p = 2
  · subst he
    have hlarge : 2^19 ≤ Fintype.card F := by
      rw [hc]
      exact le_trans (by norm_num : (2:ℕ)^19 ≤ 685090 * 2^2) hq.le
    obtain ⟨δ,B,hd,hB,hb⟩ := evenEstimate F hlarge
    apply drop_weights h hd hB
    intro n hn
    have hh' := hb n (by omega) h hh hn
    let f := fun P : F[X] => if P ∣ h then (1-1/q^P.natDegree)⁻¹
      else 1-1/(q^P.natDegree-1)^2
    have heq := to_singular h f (by
      intro P _ _
      simp only [f,atom,q,one_div,inv_pow])
    let v := fun a : Fin n → F => X^n + ∑ i : Fin n, Polynomial.monomial i.val (a i)
    have hm : univ.image v = mon n := by
      rw [← encoded]
      unfold v encode
      simp only [C_mul_X_pow_eq_monomial]
    change |(∑ g ∈ univ.image v, wt g * wt (g+h)) -
      q^n * (∏' P : F[X], if P.Monic ∧ Irreducible P then f P else 1)| ≤ _ at hh'
    rw [hm,heq,mul_comm (q^n)] at hh'
    simp_rw [wt_eq] at hh'
    exact hh'
  · have ho := hp.out.odd_of_ne_two he
    have hsmall : (3786:ℝ)^2 < q := by
      unfold q
      rw [hc]
      exact_mod_cast min_card hp.out ho hq
    have hlarge : (300 * Real.exp 1 * p : ℝ)^2 < q := by
      have hx : 300 * Real.exp 1 * p ≤ 825 * (p:ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (by positivity)
      calc
        _ ≤ (825*(p:ℝ))^2 := by gcongr
        _ ≤ 685090 * (p:ℝ)^2 := by nlinarith [sq_nonneg (p:ℝ)]
        _ < _ := by unfold q; rw [hc]; exact_mod_cast hq
    obtain ⟨c,B,hc0,hB,hb⟩ := oddEstimate F p hp.out ho hlarge hsmall
    refine ⟨c,B,hc0,hB,?_⟩
    intro n hn
    let f := fun P : F[X] => if P ∣ h then q^P.natDegree / (q^P.natDegree - 1)
      else 1 - 1 / (q^P.natDegree - 1)^2
    have heq := to_singular h f (by
      intro P _ _
      have h0 : q^P.natDegree ≠ 0 := pow_ne_zero _ (zero_lt_one.trans hq1).ne'
      change (if P ∣ h then q^P.natDegree / (q^P.natDegree - 1)
        else 1 - 1 / (q^P.natDegree - 1)^2) =
        (if P ∣ h then (1 - (q^P.natDegree)⁻¹)⁻¹ else 1 - (q^P.natDegree - 1)⁻¹^2)
      split
      · rw [show 1 - (q^P.natDegree)⁻¹ = (q^P.natDegree-1)/q^P.natDegree by
          rw [sub_div,div_self h0,one_div],inv_div]
      · simp only [one_div,inv_pow])
    rw [← total_set,← heq]
    exact hb n h hh hn
end TwinWindow
end

theorem Conjectures.TwinPrimes.FqsawinSs2022TwinPrimes : (by
  classical
  exact ∀ (p a : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F],
      Fintype.card F = p ^ a → 685090 * p ^ 2 < p ^ a →
      ∀ (h : Polynomial F), h ≠ 0 →
      let q : ℝ := (Fintype.card F : ℝ)
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
        ∀ n : ℕ, h.natDegree < n →
          let mkM : (Fin n → F) → Polynomial F := fun f =>
            Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)
          let pairCnt : ℕ := ((Finset.univ : Finset (Fin n → F)).filter
            (fun f => Irreducible (mkM f) ∧ Irreducible (mkM f + h))).card
          let sing : ℝ := ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
            if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
            else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
          0 < sing ∧
          |(n : ℝ) ^ 2 * (pairCnt : ℝ) / (q ^ n * sing) - 1| ≤
            C * (n : ℝ) ^ 2 * q ^ (-c * (n : ℝ))) := by
  exact TwinWindow.assemble Conjectures.Goldbach.TgfqtTwins51
    Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts
