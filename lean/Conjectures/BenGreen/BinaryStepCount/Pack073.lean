import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.Complex.Norm
import Conjectures.BenGreen.BinaryStepCount.Pack001
import Conjectures.BenGreen.BinaryStepCount.Pack008
import Conjectures.BenGreen.BinaryStepCount.Pack009
import Conjectures.BenGreen.BinaryStepCount.Pack010
import Conjectures.BenGreen.BinaryStepCount.Pack011
import Conjectures.BenGreen.BinaryStepCount.Pack028
import Conjectures.BenGreen.BinaryStepCount.Pack030

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/FairPhaseFill.lean
section
open scoped BigOperators
namespace Green17

noncomputable def phaseProductTest {I S : Type*} [Fintype I] [Fintype S]
    [DecidableEq I] (c : (I → S) → ℂ) (g : I → S → ℂ) : ℂ :=
  ∑ x, c x * ∏ i, g i (x i)

private noncomputable def fillOne {I S : Type*} [DecidableEq (I × S)]
    (g : I → S → ℂ) (z : I × S) (v : ℂ) (i : I) (a : S) : ℂ :=
  if (i,a) = z then v else g i a

private theorem prod_fill_midpoint {I S : Type*} [Fintype I] [DecidableEq I] [DecidableEq S]
    (g : I → S → ℂ) (z : I × S) (hg : g z.1 z.2 = 0) (x : I → S) :
    ((∏ i, fillOne g z 1 i (x i)) + (∏ i, fillOne g z (-1) i (x i))) / 2 =
      ∏ i, g i (x i) := by
  by_cases h : x z.1 = z.2
  · have hrest (v : ℂ) : (∏ i ∈ Finset.univ.erase z.1, fillOne g z v i (x i)) =
        ∏ i ∈ Finset.univ.erase z.1, g i (x i) := by
      apply Finset.prod_congr rfl
      intro i hi
      have he : (i, x i) ≠ z := fun he =>
        (Finset.ne_of_mem_erase hi) (congrArg Prod.fst he)
      exact ite_eq_right he
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z.1),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ z.1),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ z.1)]
    simp only [hrest]
    simp [fillOne,h,hg]
  · have hg' (v : ℂ) : (∏ i, fillOne g z v i (x i)) = ∏ i, g i (x i) := by
      apply Finset.prod_congr rfl
      intro i _
      have he : (i,x i) ≠ z := by
        intro he
        have h₁ : i = z.1 := congrArg Prod.fst he
        have h₂ : x i = z.2 := congrArg Prod.snd he
        exact h (h₁ ▸ h₂)
      exact ite_eq_right he
    rw [hg',hg']
    ring

private theorem phaseProductTest_fill_midpoint {I S : Type*} [Fintype I] [Fintype S]
    [DecidableEq I] [DecidableEq S] (c : (I → S) → ℂ) (g : I → S → ℂ)
    (z : I × S) (hg : g z.1 z.2 = 0) :
    phaseProductTest c g =
      (phaseProductTest c (fillOne g z 1) + phaseProductTest c (fillOne g z (-1)))/2 := by
  unfold phaseProductTest
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [← prod_fill_midpoint g z hg x]
  ring

 
theorem phaseProductTest_fill_zeros {I S : Type*} [Fintype I] [Fintype S]
    [DecidableEq I] (c : (I → S) → ℂ) (g : I → S → ℂ)
    (hg : ∀ i a, g i a = 0 ∨ ‖g i a‖ = 1) :
    ∃ q : I → S → ℂ, (∀ i a, ‖q i a‖ = 1) ∧
      (∀ i a, g i a ≠ 0 → q i a = g i a) ∧ ‖phaseProductTest c g‖ ≤ ‖phaseProductTest c q‖ := by
  classical
  have go (s : Finset (I × S)) (g : I → S → ℂ)
      (hg : ∀ i a, g i a = 0 ∨ ‖g i a‖ = 1)
      (hzero : ∀ i a, g i a = 0 → (i,a) ∈ s) :
      ∃ q : I → S → ℂ, (∀ i a, ‖q i a‖ = 1) ∧
        (∀ i a, g i a ≠ 0 → q i a = g i a) ∧ ‖phaseProductTest c g‖ ≤ ‖phaseProductTest c q‖ := by
    induction s using Finset.induction_on generalizing g with
    | empty =>
      exact ⟨g, fun i a => (hg i a).resolve_left (fun h => Finset.notMem_empty _ (hzero i a h)),
        fun _ _ _ => rfl, le_rfl⟩
    | insert z s hz ih =>
      by_cases hgz : g z.1 z.2 = 0
      · have hchoose : ∃ v : ℂ, ‖v‖ = 1 ∧
            ‖phaseProductTest c g‖ ≤ ‖phaseProductTest c (fillOne g z v)‖ := by
          let P := phaseProductTest c (fillOne g z 1)
          let N := phaseProductTest c (fillOne g z (-1))
          have hm : ‖phaseProductTest c g‖ ≤ (‖P‖+‖N‖)/2 := by
            rw [phaseProductTest_fill_midpoint c g z hgz]
            change ‖(P+N)/2‖ ≤ _
            rw [norm_div]
            simpa using (div_le_div_of_nonneg_right (norm_add_le P N) (by norm_num : 0 ≤ (2:ℝ)))
          rcases le_total ‖P‖ ‖N‖ with h | h
          · refine ⟨-1, by simp, hm.trans ?_⟩
            change (‖P‖+‖N‖)/2 ≤ ‖N‖
            linarith
          · refine ⟨1, by simp, hm.trans ?_⟩
            change (‖P‖+‖N‖)/2 ≤ ‖P‖
            linarith
        obtain ⟨v,hv,hvle⟩ := hchoose
        have hv0 : v ≠ 0 := by intro h; simp [h] at hv
        have hstay (i : I) (a : S) (h : g i a ≠ 0) : fillOne g z v i a = g i a := by
          have h' : (i,a) ≠ z := by
            intro h'
            have h₁ : i = z.1 := congrArg Prod.fst h'
            have h₂ : a = z.2 := congrArg Prod.snd h'
            subst i; subst a
            exact h hgz
          exact ite_eq_right h'
        have hv_valid (i : I) (a : S) : fillOne g z v i a = 0 ∨ ‖fillOne g z v i a‖ = 1 := by
          unfold fillOne
          split <;> first | exact Or.inr hv | exact hg i a
        have hv_zero (i : I) (a : S) (h : fillOne g z v i a = 0) : (i,a) ∈ s := by
          unfold fillOne at h
          split at h
          · exact (hv0 h).elim
          · rename_i h'
            exact (Finset.mem_insert.mp (hzero i a h)).resolve_left h'
        obtain ⟨q,hq,hqeq,hqle⟩ := ih (fillOne g z v) hv_valid hv_zero
        exact ⟨q,hq,fun i a h => (hqeq i a (by rwa [hstay i a h])).trans (hstay i a h),
          hvle.trans hqle⟩
      · apply ih g hg
        intro i a ha
        apply (Finset.mem_insert.mp (hzero i a ha)).resolve_left
        intro h
        have h₁ : i = z.1 := congrArg Prod.fst h
        have h₂ : a = z.2 := congrArg Prod.snd h
        subst i; subst a
        exact hgz ha
  exact go Finset.univ g hg (fun _ _ _ => Finset.mem_univ _)

end Green17
end

-- Green17/WeightedWitnessNet.lean
section
open scoped BigOperators
namespace Green17
namespace WeightedWitnessNet
open Classical
variable {T Z : Type*} [Fintype Z]

noncomputable def witnessSet (witness : T → Z → Prop) (a : T) : Finset Z :=
  Finset.univ.filter (witness a)

theorem packed_card (μ : Z → ℝ) (S : T → Finset Z) (q B : ℝ)
    (c : Finset T) (hμ : ∀ z, 0 ≤ μ z) (hq : 0 < q) (hB : ∑ z, μ z ≤ B)
    (hm : ∀ a ∈ c, q ≤ finiteSubsetMass μ (S a))
    (hpair : ∀ a ∈ c, ∀ b ∈ c, a ≠ b → Disjoint (S a) (S b)) :
    (c.card : ℝ) ≤ B/q := by
  apply (le_div_iff₀ hq).2
  calc
    _ = ∑ _a ∈ c, q := by simp [nsmul_eq_mul]
    _ ≤ ∑ a ∈ c, finiteSubsetMass μ (S a) := Finset.sum_le_sum hm
    _ = ∑ z ∈ c.biUnion S, μ z := by
      symm
      exact Finset.sum_biUnion (fun a ha b hb h => hpair a ha b hb h)
    _ ≤ ∑ z, μ z := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun z _ _ => hμ z)
    _ ≤ B := hB

 
theorem exists_maximal_witness_net (μ : Z → ℝ) (S : T → Finset Z) (q B : ℝ)
    (hμ : ∀ z, 0 ≤ μ z) (hq : 0 < q) (hB : ∑ z, μ z ≤ B) :
    ∃ c : Finset T, (c.card : ℝ) ≤ B/q ∧
      (∀ a ∈ c, q ≤ finiteSubsetMass μ (S a)) ∧
      ∀ a, q ≤ finiteSubsetMass μ (S a) →
        ∃ b ∈ c, ∃ z, z ∈ S a ∧ z ∈ S b := by
  let Good (c : Finset T) := (∀ a ∈ c, q ≤ finiteSubsetMass μ (S a)) ∧
    ∀ a ∈ c, ∀ b ∈ c, a ≠ b → Disjoint (S a) (S b)
  have cap (c : Finset T) (hc : Good c) := packed_card μ S q B c hμ hq hB hc.1 hc.2
  let feasible (n : ℕ) := ∃ c, Good c ∧ (c : Finset T).card = n
  have hz : feasible 0 := ⟨∅,by simp [Good],rfl⟩
  let m := Nat.findGreatest feasible ⌊B/q⌋₊
  obtain ⟨c,hc,hcm⟩ : feasible m := Nat.findGreatest_spec (Nat.zero_le _) hz
  refine ⟨c,cap c hc,hc.1,?_⟩
  intro a ha
  by_contra! hbad
  have himp (b : T) (hb : b ∈ c) : Disjoint (S a) (S b) := by
    rw [Finset.disjoint_left]
    intro z hz'
    exact hbad b hb z hz'
  have han : a ∉ c := by
    intro ha'
    have h := himp a ha'
    have he : S a = ∅ := by simpa using h
    rw [he] at ha
    have hh : finiteSubsetMass μ (∅ : Finset Z) = 0 := by simp [finiteSubsetMass]
    rw [hh] at ha
    exact hq.not_ge ha
  have hins : Good (insert a c) := by
    refine ⟨?_,?_⟩
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ha
      · exact hc.1 b hb
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with hx' | hx'
      · subst x
        rcases Finset.mem_insert.mp hy with hy' | hy'
        · exact (hxy hy'.symm).elim
        · exact himp y hy'
      · rcases Finset.mem_insert.mp hy with hy' | hy'
        · subst y
          exact (himp x hx').symm
        · exact hc.2 x hx' y hy' hxy
  have hn : (insert a c).card = m+1 := by rw [Finset.card_insert_of_notMem han,hcm]
  have hlimit := Nat.le_floor (cap _ hins)
  rw [hn] at hlimit
  have hcontra : m+1 ≤ m := Nat.le_findGreatest (P := feasible) hlimit ⟨insert a c,hins,hn⟩
  omega

 
theorem exists_weighted_shortlist (μ : Z → ℝ) (value : Z → T) (Valid : Z → Prop)
    (d : T → T → ℝ) (K q B : ℝ)
    (hμ : ∀ z, 0 ≤ μ z) (hq : 0 < q) (hB : ∑ z, μ z ≤ B)
    (htri : ∀ a b z, d a b ≤ 2*(d a z+d b z)) :
    let S := fun a => witnessSet (fun b z => Valid z ∧ d b (value z) ≤ K) a
    ∃ c : Finset T, (c.card : ℝ) ≤ B/q ∧
      (∀ a ∈ c, q ≤ finiteSubsetMass μ (S a)) ∧
      ∀ a, q ≤ finiteSubsetMass μ (S a) → ∃ b ∈ c, d a b ≤ 4*K := by
  dsimp only
  let S := witnessSet (fun b z => Valid z ∧ d b (value z) ≤ K)
  obtain ⟨c,hc,hvalid,hcover⟩ := exists_maximal_witness_net μ S q B hμ hq hB
  refine ⟨c,hc,hvalid,?_⟩
  intro a ha
  obtain ⟨b,hb,z,hza,hzb⟩ := hcover a ha
  simp only [S,witnessSet,Finset.mem_filter,Finset.mem_univ,true_and] at hza hzb
  exact ⟨b,hb,(htri a b (value z)).trans (by linarith [hza.2,hzb.2])⟩

end WeightedWitnessNet
end Green17
end

-- Green17/GaussianSmoothingError.lean
section
open scoped BigOperators
namespace Green17
open Classical

private theorem weightedCS {Z : Type*} [Fintype Z] (p x y : Z → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hx : ∀ z, 0 ≤ x z) (hy : ∀ z, 0 ≤ y z) :
    (∑ z, p z * (x z*y z))^2 ≤ (∑ z, p z * (x z)^2) * ∑ z, p z * (y z)^2 :=
  sum_sq_le_sum_mul_sum_of_pointwise Finset.univ p _ _ _
    (fun z _ => hp z) (fun z _ => mul_nonneg (hx z) (hy z))
    (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (fun _ _ => by rw [mul_pow])

private theorem weightedCS_le_units {Z : Type*} [Fintype Z] (p x y : Z → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hx : ∀ z, 0 ≤ x z) (hy : ∀ z, 0 ≤ y z)
    (hxx : ∑ z, p z * (x z)^2 ≤ 1) (hyy : ∑ z, p z * (y z)^2 ≤ 1) :
    ∑ z, p z * (x z*y z) ≤ 1 := by
  have h := (weightedCS p x y hp hx hy).trans (mul_le_mul hxx hyy
    (Finset.sum_nonneg fun z _ => mul_nonneg (hp z) (sq_nonneg _)) (by norm_num))
  exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (by simpa using h)

 
theorem finite_highAmplitude_tail {Z : Type*} [Fintype Z] (p R V : Z → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hR : ∀ z, 0 ≤ R z) (hV : ∀ z, 0 ≤ V z)
    (hRR : ∑ z, p z * (R z)^2 ≤ 1) (hVV : ∑ z, p z * (V z)^4 ≤ 1)
    (a : ℝ) (ha : 0 < a) :
    (∑ z, if 1/a^2 < R z then p z * (V z * R z) else 0) ≤ a := by
  let q (z : Z) := if 1/a^2 < R z then p z else 0
  have hq (z : Z) : 0 ≤ q z := by dsimp [q]; split <;> first | exact hp z | exact le_rfl
  have hql (z : Z) : q z ≤ p z := by dsimp [q]; split <;> first | exact le_rfl | exact hp z
  have hqR : ∑ z, q z * (R z)^2 ≤ 1 :=
    (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hql z) (sq_nonneg _)).trans hRR
  have hqV : ∑ z, q z * (V z)^4 ≤ 1 :=
    (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hql z) (by positivity)).trans hVV
  have hmark (z : Z) : q z ≤ a^4 * (q z * (R z)^2) := by
    by_cases hz : 1/a^2 < R z
    · have hh : 1 ≤ a^2 * R z := by
        have h := (div_lt_iff₀ (sq_pos_of_pos ha)).mp hz
        linarith
      have hs := pow_le_pow_left₀ zero_le_one hh 2
      have ht : 1 ≤ a^4 * (R z)^2 := by nlinarith only [hs]
      nlinarith only [mul_le_mul_of_nonneg_left ht (hq z)]
    · dsimp [q]; rw [ite_eq_right hz, zero_mul, mul_zero]
  have hmass : ∑ z, q z ≤ a^4 := by
    calc
      _ ≤ ∑ z, a^4 * (q z * (R z)^2) := Finset.sum_le_sum fun z _ => hmark z
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (by positivity) hqR
  have hqV2 : ∑ z, q z * (V z)^2 ≤ a^2 := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (sq_nonneg a)
    calc
      _ ≤ (∑ z, q z * ((V z)^2)^2) * ∑ z, q z * (1:ℝ)^2 := by
        simpa using weightedCS q (fun z => (V z)^2) (fun _ => 1) hq (fun _ => sq_nonneg _)
          (fun _ => zero_le_one)
      _ ≤ _ := by
        simp only [← pow_mul, one_pow, mul_one]
        exact (mul_le_mul hqV hmass (Finset.sum_nonneg fun z _ => hq z) zero_le_one).trans_eq
          (by ring)
  have hf : (∑ z, q z * (V z * R z)) ≤ a := by
    apply le_of_pow_le_pow_left₀ two_ne_zero ha.le
    exact (weightedCS q V R hq hV hR).trans
      ((mul_le_mul hqV2 hqR
        (Finset.sum_nonneg fun z _ => mul_nonneg (hq z) (sq_nonneg _)) (sq_nonneg _)).trans_eq
          (by ring))
  convert hf using 1
  apply Finset.sum_congr rfl
  intro z _
  simp [q, ite_mul]

 
theorem finite_logGaussian_smoothing_error {Z : Type*} [Fintype Z]
    (p R : Z → ℝ) (F : Z → ℂ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) (hr : ∀ z, 0 ≤ R z)
    (hR2 : ∑ z, p z * (R z)^2 ≤ 1) (hF4 : ∑ z, p z * ‖F z‖^4 ≤ 1) :
    let D := 2 * Real.log (8/δ)
    let η := δ / (4 * D^2)
    ‖(∑ z, (p z : ℂ) * F z * (R z : ℂ)) -
      ∑ z, (p z : ℂ) * F z * (R z : ℂ) *
        (Real.exp (-η * (Real.log (R z))^2) : ℂ)‖ ≤ δ/2 := by
  classical
  dsimp only
  let a := δ/8
  let D := 2 * Real.log (8/δ)
  let η := δ / (4 * D^2)
  let Δ (z : Z) := 1 - Real.exp (-η * (Real.log (R z))^2)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  have ha2 : a^2 ≤ a := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1)]
  have hD : 0 < D := by
    have hlog : 0 < Real.log (8/δ) := Real.log_pos ((lt_div_iff₀ hδ).2 (by linarith))
    dsimp [D]
    linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hηD : η * D^2 = δ/4 := by
    dsimp [η]
    field_simp
  have hDhi : Real.exp D = 1/a^2 := by
    dsimp [D,a]
    rw [two_mul, Real.exp_add, Real.exp_log (by positivity : 0 < 8/δ)]
    field_simp
  have hDlo : Real.exp (-D) = a^2 := by
    rw [Real.exp_neg, hDhi]
    simp
  have hlow (z : Z) : 0 ≤ Δ z := by
    have hh : Real.exp (-η * (Real.log (R z))^2) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) (sq_nonneg _))
    dsimp [Δ]
    linarith
  have hu (z : Z) : Δ z ≤ 1 := by
    dsimp [Δ]
    linarith [Real.exp_pos (-η * (Real.log (R z))^2)]
  have hpoint (z : Z) : R z * Δ z ≤ a^2 + (δ/4) * R z +
      (if 1/a^2 < R z then R z else 0) := by
    by_cases hhigh : 1/a^2 < R z
    · rw [ite_eq_left hhigh]
      have h := mul_le_mul_of_nonneg_left (hu z) (hr z)
      linarith [sq_nonneg a, mul_nonneg (show 0 ≤ δ/4 by positivity) (hr z)]
    rw [ite_eq_right hhigh, add_zero]
    by_cases hsmall : R z < a^2
    · have h := mul_le_mul_of_nonneg_left (hu z) (hr z)
      linarith [mul_nonneg (show 0 ≤ δ/4 by positivity) (hr z)]
    have hrpos : 0 < R z := (sq_pos_of_pos ha).trans_le (le_of_not_gt hsmall)
    have hl : -D ≤ Real.log (R z) := by
      apply (Real.le_log_iff_exp_le hrpos).2
      rw [hDlo]; exact le_of_not_gt hsmall
    have hh : Real.log (R z) ≤ D := by
      apply (Real.log_le_iff_le_exp hrpos).2
      rw [hDhi]; exact le_of_not_gt hhigh
    have hs : (Real.log (R z))^2 ≤ D^2 :=
      by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hD.le).2 (abs_le.mpr ⟨hl,hh⟩)
    have hΔ : Δ z ≤ δ/4 := by
      have hlin := Real.add_one_le_exp (-η*(Real.log (R z))^2)
      have hmul := mul_le_mul_of_nonneg_left hs hη.le
      rw [hηD] at hmul
      dsimp [Δ]
      linarith
    have h := mul_le_mul_of_nonneg_left hΔ (hr z)
    linarith [sq_nonneg a]
  have hV2 : ∑ z, p z * ‖F z‖^2 ≤ 1 := by
    apply le_of_pow_le_pow_left₀ two_ne_zero zero_le_one
    have h := weightedCS p (fun z => ‖F z‖^2) (fun _ => 1) hp (fun _ => sq_nonneg _)
      (fun _ => zero_le_one)
    simp only [mul_one, one_pow, ← pow_mul, hp1] at h
    exact h.trans (by simpa only [one_pow] using hF4)
  have hV : ∑ z, p z * ‖F z‖ ≤ 1 := by
    simpa using weightedCS_le_units p (fun z => ‖F z‖) (fun _ => 1) hp (fun _ => norm_nonneg _)
      (fun _ => zero_le_one) hV2 (by simpa using hp1.le)
  have hVR : ∑ z, p z * (‖F z‖ * R z) ≤ 1 :=
    weightedCS_le_units p _ R hp (fun _ => norm_nonneg _) hr hV2 hR2
  have hhigh := finite_highAmplitude_tail p R (fun z => ‖F z‖) hp hr (fun _ => norm_nonneg _)
    hR2 hF4 a ha
  have hsum : (∑ z, p z * (‖F z‖ * (R z * Δ z))) ≤
      a^2 * (∑ z, p z * ‖F z‖) + (δ/4) * (∑ z, p z * (‖F z‖ * R z)) +
        ∑ z, if 1/a^2 < R z then p z * (‖F z‖ * R z) else 0 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z _
    have h := mul_le_mul_of_nonneg_left (hpoint z) (mul_nonneg (hp z) (norm_nonneg (F z)))
    by_cases hh : 1/a^2 < R z
    · rw [ite_eq_left hh] at h ⊢
      nlinarith only [h]
    · rw [ite_eq_right hh] at h ⊢
      nlinarith only [h]
  calc
    _ = ‖∑ z, (p z : ℂ) * F z * (((R z * Δ z) : ℝ) : ℂ)‖ := by
      congr 1
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro z _
      dsimp [Δ]
      simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    _ ≤ ∑ z, p z * (‖F z‖ * (R z * Δ z)) := by
      refine (norm_sum_le _ _).trans_eq ?_
      apply Finset.sum_congr rfl
      intro z _
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp z),
        abs_of_nonneg (hr z), abs_of_nonneg (hlow z)]
      ring
    _ ≤ a^2 + δ/4 + a := by
      have h₁ := mul_le_of_le_one_right (sq_nonneg a) hV
      have h₂ := mul_le_of_le_one_right (show 0 ≤ δ/4 by positivity) hVR
      linarith
    _ ≤ δ/2 := by dsimp [a] at *; linarith

end Green17
end

-- Green17/SlotWitnessNet.lean
section
open scoped BigOperators
namespace Green17
namespace SlotWitnessNet
open Classical WeightedWitnessNet
variable {T Z : Type*} [Fintype Z]

noncomputable def slotWitnessMass {N : ℕ} (μ : Z → ℝ) (value : Z → Fin N → T)
    (valid : Z → Fin N → Prop) (d : T → T → ℝ) (K : ℝ) (a : T) : ℝ :=
  ∑ z, if ∃ i, valid z i ∧ d a (value z i) ≤ K then μ z else 0

private theorem mass_le_tags {N : ℕ} (μ : Z → ℝ) (value : Z → Fin N → T)
    (valid : Z → Fin N → Prop) (d : T → T → ℝ) (K : ℝ) (a : T) (hμ : ∀ z, 0 ≤ μ z) :
    slotWitnessMass μ value valid d K a ≤
      finiteSubsetMass (fun z : Z × Fin N => μ z.1)
        (witnessSet (fun a (z : Z × Fin N) => valid z.1 z.2 ∧ d a (value z.1 z.2) ≤ K) a) := by
  simp only [slotWitnessMass,finiteSubsetMass,witnessSet,Finset.sum_filter,Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : ∃ i, valid z i ∧ d a (value z i) ≤ K
  · obtain ⟨i,hi⟩ := hz
    calc
      _ = μ z := ite_eq_left (show ∃ i, valid z i ∧ d a (value z i) ≤ K from ⟨i,hi⟩)
      _ = (if valid z i ∧ d a (value z i) ≤ K then μ z else 0) := (ite_eq_left hi).symm
      _ ≤ _ := Finset.single_le_sum (f := fun j : Fin N =>
        if valid z j ∧ d a (value z j) ≤ K then μ z else 0)
        (fun j _ => by split <;> simp [hμ]) (Finset.mem_univ i)
  · have hsum : 0 ≤ ∑ i : Fin N, if valid z i ∧ d a (value z i) ≤ K then μ z else 0 :=
      Finset.sum_nonneg fun i _ => by split <;> simp [hμ]
    simpa [hz] using hsum

 
theorem exists_slot_witness_net {N : ℕ} (μ : Z → ℝ) (value : Z → Fin N → T)
    (valid : Z → Fin N → Prop) (d : T → T → ℝ) (K q : ℝ)
    (hμ : ∀ z, 0 ≤ μ z) (hμ1 : ∑ z, μ z = 1) (hq : 0 < q)
    (ht : ∀ a b z, d a b ≤ 2*(d a z+d b z)) :
    ∃ c : Finset T, (c.card : ℝ) ≤ (N:ℝ)/q ∧
      (∀ a ∈ c, q ≤ slotWitnessMass μ value valid d K a) ∧
      ∀ a, q ≤ slotWitnessMass μ value valid d K a → ∃ b ∈ c, d a b ≤ 4*K := by
  let G := {a : T // q ≤ slotWitnessMass μ value valid d K a}
  let w (z : Z × Fin N) := μ z.1
  let S (a : G) := witnessSet (fun a (z : Z × Fin N) =>
    valid z.1 z.2 ∧ d a (value z.1 z.2) ≤ K) a.val
  have hW : (∑ z, w z) ≤ (N:ℝ) := by
    rw [Fintype.sum_prod_type]
    simp [w,nsmul_eq_mul,← Finset.mul_sum,hμ1]
  obtain ⟨c,hcard,_,hcover⟩ := exists_maximal_witness_net w S q (N:ℝ)
    (fun z => hμ z.1) hq hW
  let e : G ↪ T := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨c.map e,by simpa using hcard,?_,?_⟩
  · intro a ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp ha
    exact b.property
  · intro a ha
    let a' : G := ⟨a,ha⟩
    have hmass : q ≤ finiteSubsetMass w (S a') := ha.trans (mass_le_tags μ value valid d K a hμ)
    obtain ⟨b,hb,z,hza,hzb⟩ := hcover a' hmass
    simp only [S,witnessSet,Finset.mem_filter,Finset.mem_univ,true_and] at hza hzb
    exact ⟨b.val,Finset.mem_map.mpr ⟨b,hb,rfl⟩,(ht _ _ _).trans (by linarith [hza.2,hzb.2])⟩

end SlotWitnessNet
end Green17
end

-- Green17/GaussianProductUpgrade.lean
section
open scoped BigOperators NNReal
namespace Green17

 
noncomputable def gaussianProductUpgradeBound (δ : ℝ) : ℝ :=
  δ / (4 * Real.exp (1 / (4 * (δ / (4 * (2 * Real.log (8/δ))^2)))))

theorem gaussianProductUpgradeBound_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < gaussianProductUpgradeBound δ := by
  unfold gaussianProductUpgradeBound
  positivity

private noncomputable def phasePol (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

private theorem phasePol_norm (z : ℂ) : ‖phasePol z‖ = 1 := by
  classical
  unfold phasePol
  by_cases h : z = 0
  · simp [h]
  · rw [ite_eq_right h, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]

private theorem phasePol_mul_norm (z : ℂ) : phasePol z * (‖z‖ : ℂ) = z := by
  classical
  unfold phasePol
  by_cases h : z = 0
  · simp [h]
  · rw [ite_eq_right h, div_mul_cancel₀ _ (by exact_mod_cast (norm_ne_zero_iff.mpr h))]

 
theorem gaussianUnitProductUpgrade {I S : Type*}
    [Fintype I] [Fintype S] [DecidableEq I]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hw : ∀ i a, 0 ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1)
    (hf : ∑ x : I → S, (∏ i, w i (x i)) * ‖f x‖^4 ≤ 1)
    (hP : ∀ i, ∑ a, w i a * ‖P i a‖^2 ≤ 1)
    (h : δ ≤ ‖phaseProductTest (fun x => ((∏ i, w i (x i) : ℝ) : ℂ) * f x) P‖) :
    ∃ q : I → S → ℂ, (∀ i a, ‖q i a‖ = 1) ∧
      gaussianProductUpgradeBound δ ≤
        ‖phaseProductTest (fun x => ((∏ i, w i (x i) : ℝ) : ℂ) * f x) q‖ := by
  classical
  let p (x : I → S) := ∏ i, w i (x i)
  let r (i : I) (a : S) := ‖P i a‖
  let u (i : I) (a : S) := phasePol (P i a)
  let R (x : I → S) := ∏ i, r i (x i)
  let F (x : I → S) := f x * ∏ i, u i (x i)
  let D := 2 * Real.log (8/δ)
  let eta := δ / (4 * D^2)
  have hD : 0 < D := by
    dsimp [D]
    exact mul_pos (by norm_num) (Real.log_pos ((lt_div_iff₀ hδ).2 (by linarith)))
  have heta : 0 < eta := by dsimp [eta]; positivity
  let η : ℝ≥0 := ⟨eta,heta.le⟩
  have hp (x : I → S) : 0 ≤ p x := Finset.prod_nonneg fun i _ => hw i _
  have hp1 : ∑ x, p x = 1 := by
    dsimp [p]
    have he := Finset.prod_univ_sum (fun _ : I => (Finset.univ : Finset S)) w
    simpa [hw1] using he.symm
  have hr (x : I → S) : 0 ≤ R x := Finset.prod_nonneg fun i _ => norm_nonneg _
  have hF (x : I → S) : ‖F x‖ = ‖f x‖ := by
    simp [F,u,norm_prod,phasePol_norm]
  have hF4 : ∑ x, p x * ‖F x‖^4 ≤ 1 := by simpa only [hF] using hf
  have hR2 : ∑ x, p x * (R x)^2 ≤ 1 := by
    have hpoint (x : I → S) : p x * (R x)^2 = ∏ i, w i (x i) * ‖P i (x i)‖^2 := by
      simp only [p,R,r,Finset.prod_pow,Finset.prod_mul_distrib]
    simp only [hpoint]
    have he := Finset.prod_univ_sum (fun _ : I => (Finset.univ : Finset S))
      (fun i a => w i a * ‖P i a‖^2)
    simp only [Fintype.piFinset_univ] at he
    rw [← he]
    exact Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg fun a _ => mul_nonneg (hw i a) (sq_nonneg _))
      (fun i _ => hP i)
  have hpolar (x : I → S) : (p x : ℂ) * F x * (R x : ℂ) =
      ((p x : ℝ) : ℂ) * f x * ∏ i, P i (x i) := by
    change (p x : ℂ) * (f x * ∏ i, u i (x i)) * ((∏ i, r i (x i) : ℝ) : ℂ) = _
    have hh : (∏ i, u i (x i)) * ((∏ i, r i (x i) : ℝ) : ℂ) = ∏ i, P i (x i) := by
      rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun i _ => phasePol_mul_norm _)
    simp only [mul_assoc, hh]
  have hbig : δ ≤ ‖∑ x, (p x : ℂ) * F x * (R x : ℂ)‖ := by
    simpa only [hpolar, phaseProductTest, p] using h
  have herr := finite_logGaussian_smoothing_error p R F δ hδ hδ1 hp hp1 hr hR2 hF4
  let sm := ∑ x, (p x : ℂ) * F x * (R x : ℂ) *
    (Real.exp (-eta*(Real.log (R x))^2) : ℂ)
  have hsm : δ/2 ≤ ‖sm‖ := by
    have htri := norm_add_le ((∑ x, (p x : ℂ) * F x * (R x : ℂ)) - sm) sm
    rw [sub_add_cancel] at htri
    change ‖(∑ x, (p x : ℂ) * F x * (R x : ℂ)) - sm‖ ≤ δ/2 at herr
    linarith
  let c (x : I → S) := if 0 < R x then (p x : ℂ) * F x else 0
  have hrewrite : (∑ x, c x *
    ((Real.exp (Real.log (R x)) * Real.exp (-(η : ℝ)*(Real.log (R x))^2) : ℝ) : ℂ)) = sm := by
    unfold sm
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : 0 < R x
    · simp only [c,ite_eq_left hx,Real.exp_log hx,Complex.ofReal_mul]
      change (p x : ℂ) * F x * ((R x : ℂ) * (Real.exp (-eta*(Real.log (R x))^2) : ℂ)) =
        (p x : ℂ) * F x * (R x : ℂ) * _
      ring
    · have hz : R x = 0 := le_antisymm (le_of_not_gt hx) (hr x)
      simp [c,hz]
  have hK : 0 < Real.exp (1/(4*(η : ℝ))) := Real.exp_pos _
  have hbound : gaussianProductUpgradeBound δ * Real.exp (1/(4*(η : ℝ))) = δ/4 := by
    change (δ / (4 * Real.exp (1/(4*eta)))) * Real.exp (1/(4*eta)) = δ/4
    field_simp [hK.ne']
  obtain ⟨θ,hθ⟩ := exists_frequency_of_logGaussian_gt η heta c (fun x => Real.log (R x))
    (gaussianProductUpgradeBound δ) (by rw [hbound,hrewrite]; linarith)
  let g (i : I) (a : S) := if 0 < r i a then u i a * smoothPhase (Real.log (r i a)) θ else 0
  have hg (i : I) (a : S) : g i a = 0 ∨ ‖g i a‖ = 1 := by
    unfold g
    split
    · right; simp [u,phasePol_norm,smoothPhase_norm]
    · exact Or.inl rfl
  have htest : phaseProductTest (fun x => (p x : ℂ) * f x) g =
      ∑ x, c x * smoothPhase (Real.log (R x)) θ := by
    unfold phaseProductTest
    apply Finset.sum_congr rfl
    intro x _
    change (p x : ℂ) * f x *
      (∏ i, if 0 < r i (x i) then u i (x i) * smoothPhase (Real.log (r i (x i))) θ else 0) = _
    rw [prod_logGaussianPhase (fun i => r i (x i)) (fun i => u i (x i)) (fun _ => norm_nonneg _) θ]
    change (p x : ℂ) * f x *
      (if 0 < R x then (∏ i, u i (x i)) * smoothPhase (Real.log (R x)) θ else 0) = _
    by_cases hx : 0 < R x
    · simp only [c,ite_eq_left hx,F]
      ring
    · simp [c,hx]
  obtain ⟨q,hq,_,hql⟩ := phaseProductTest_fill_zeros (fun x => (p x : ℂ) * f x) g hg
  rw [htest] at hql
  exact ⟨q,hq,hθ.le.trans hql⟩

end Green17
end

-- Green17/PaddedShortlist.lean
section
namespace Green17
open Classical
variable {T : Type*}

noncomputable def paddedShortlist {N : ℕ} (s : Finset T) (dummy : T) (i : Fin N) : T :=
  if hi : i.val < s.card then (s.equivFin.symm ⟨i.val,hi⟩).val
  else if hs : s.Nonempty then Classical.choose hs else dummy

theorem paddedShortlist_mem {N : ℕ} (s : Finset T) (dummy : T) (i : Fin N)
    (hs : s.Nonempty) : paddedShortlist s dummy i ∈ s := by
  unfold paddedShortlist
  split
  · exact Subtype.property _
  · exact Classical.choose_spec (show ∃ x, x ∈ s from hs)

theorem paddedShortlist_surj {N : ℕ} (s : Finset T) (dummy : T)
    (hN : s.card ≤ N) (a : T) (ha : a ∈ s) : ∃ i : Fin N, paddedShortlist s dummy i = a := by
  let j := s.equivFin ⟨a,ha⟩
  refine ⟨⟨j.val,j.isLt.trans_le hN⟩,?_⟩
  unfold paddedShortlist
  rw [dite_eq_left j.isLt]
  exact congrArg Subtype.val (s.equivFin.symm_apply_apply ⟨a,ha⟩)

theorem exists_slot_paddedShortlist {X : Type*} (s : X → Finset T) (dummy : T) (N : ℕ)
    (hN : ∀ x, (s x).card ≤ N) :
    ∃ L : X → Fin N → T, ∀ x a, a ∈ s x ↔ (s x).Nonempty ∧ ∃ i, L x i = a := by
  refine ⟨fun x => paddedShortlist (s x) dummy,?_⟩
  intro x a
  constructor
  · intro ha
    exact ⟨⟨a,ha⟩,paddedShortlist_surj _ _ (hN x) a ha⟩
  · rintro ⟨hs,i,rfl⟩
    exact paddedShortlist_mem _ _ _ hs

end Green17
end
