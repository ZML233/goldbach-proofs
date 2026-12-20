import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/FiniteClusterCover.lean
section
open scoped BigOperators
namespace Green17
open Classical

noncomputable def finiteSubsetMass {X : Type*} [Fintype X]
    (μ : X → ℝ) (A : Finset X) : ℝ := ∑ x ∈ A, μ x

noncomputable def finitePairEventMass {X : Type*} [Fintype X]
    (ν : X × X → ℝ) (A : X × X → Prop) : ℝ :=
  ∑ x : X × X, if A x then ν x else 0

theorem finite_cover_mass_le_multiplicity {X K : Type*}
    [Fintype X] [DecidableEq X] (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hμ1 : ∑ x, μ x = 1) (T : Finset K) (A : K → Finset X) (B : ℝ)
    (hB : ∀ x, ((T.filter fun k => x ∈ A k).card : ℝ) ≤ B) :
    (∑ k ∈ T, finiteSubsetMass μ (A k)) ≤ B := by
  have hp (k : K) : finiteSubsetMass μ (A k) = ∑ x : X, if x ∈ A k then μ x else 0 := by
    unfold finiteSubsetMass
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp
  simp_rw [hp]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x : X, ((T.filter fun k => x ∈ A k).card : ℝ) * μ x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ x : X, B*μ x := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hB x) (hμ x)
    _ = _ := by rw [← Finset.mul_sum,hμ1,mul_one]

 
theorem finite_cluster_mass_of_cover {X K : Type*}
    [Fintype X] [DecidableEq X] (μ : X → ℝ) (ν : X × X → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) (hν : ∀ x, 0 ≤ ν x)
    (T : Finset K) (A : K → Finset X) (Close : X × X → Prop)
    (B c ε : ℝ) (hB₀ : 0 < B) (hc : 0 < c) (hε : 0 < ε)
    (hB : ∀ x, ((T.filter fun k => x ∈ A k).card : ℝ) ≤ B)
    (hclose : ∀ x, Close x → ∃ k ∈ T, x.1 ∈ A k ∧ x.2 ∈ A k)
    (hsmall : ∀ k ∈ T, finitePairEventMass ν (fun x => x.1 ∈ A k ∧ x.2 ∈ A k) ≤
      (finiteSubsetMass μ (A k))^(1+c))
    (hm : ε ≤ finitePairEventMass ν Close) :
    ∃ k ∈ T, (ε/B)^(1/c) ≤ finiteSubsetMass μ (A k) := by
  have hpair : finitePairEventMass ν Close ≤
      ∑ k ∈ T, finitePairEventMass ν (fun x => x.1 ∈ A k ∧ x.2 ∈ A k) := by
    unfold finitePairEventMass
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : Close x
    · obtain ⟨k,hk,hA⟩ := hclose x hx
      rw [ite_eq_left hx]
      let G (j : K) : ℝ := @ite ℝ (x.1 ∈ A j ∧ x.2 ∈ A j)
        (Classical.propDecidable _) (ν x) 0
      change ν x ≤ ∑ j ∈ T, G j
      have hG : G k = ν x := by simp [G,hA]
      rw [← hG]
      exact Finset.single_le_sum (fun j _ => by dsimp [G]; split <;> simp [hν]) hk
    · simp only [hx,ite_false]
      exact Finset.sum_nonneg fun k _ => by split <;> simp [hν]
  have hεsum := hm.trans (hpair.trans (Finset.sum_le_sum hsmall))
  have hT : T.Nonempty := by
    by_contra! hn
    rw [hn,Finset.sum_empty] at hεsum
    exact (not_le_of_gt hε) hεsum
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image T (fun k => finiteSubsetMass μ (A k)) hT
  let M := finiteSubsetMass μ (A j)
  have hn (k : K) : 0 ≤ finiteSubsetMass μ (A k) := Finset.sum_nonneg fun x _ => hμ x
  have hh : ∑ k ∈ T, (finiteSubsetMass μ (A k))^(1+c) ≤ M^c*B := by
    calc
      _ ≤ ∑ k ∈ T, M^c * finiteSubsetMass μ (A k) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Real.rpow_add_of_nonneg (hn k) zero_le_one hc.le,Real.rpow_one,mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hn k) (hmax k hk) hc.le) (hn k)
      _ = M^c * ∑ k ∈ T, finiteSubsetMass μ (A k) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (finite_cover_mass_le_multiplicity μ hμ hμ1 T A B hB)
        (Real.rpow_nonneg (hn j) _)
  have hcM : ε/B ≤ M^c := (div_le_iff₀ hB₀).2 (hεsum.trans hh)
  refine ⟨j,hj,?_⟩
  have h := Real.rpow_le_rpow (div_nonneg hε.le hB₀.le) hcM (div_nonneg zero_le_one hc.le)
  rw [← Real.rpow_mul (hn j), ← mul_div_assoc,mul_one,div_self hc.ne',Real.rpow_one] at h
  exact h

end Green17
end

-- Green17/NearPairCenter.lean
section
open scoped BigOperators
namespace Green17
open Classical

theorem exists_center_of_independent_close {X : Type*} [Fintype X]
    (μ : X → ℝ) (G : X → Prop) (close : X → X → Prop) (δ : ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x ≤ 1) (hδ : 0 < δ)
    (hclose : δ ≤ finitePairEventMass (fun q : X × X => μ q.1 * μ q.2)
      (fun q => G q.1 ∧ G q.2 ∧ close q.1 q.2)) :
    ∃ a, G a ∧ δ ≤ ∑ b, if G b ∧ close a b then μ b else 0 := by
  let m (a : X) : ℝ := ∑ b, if G b ∧ close a b then μ b else 0
  have hmass : finitePairEventMass (fun q : X × X => μ q.1 * μ q.2)
      (fun q => G q.1 ∧ G q.2 ∧ close q.1 q.2) =
      ∑ a, μ a * (if G a then m a else 0) := by
    unfold finitePairEventMass
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hg : G a
    · simp only [hg, true_and, ite_true, m, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hh : G b ∧ close a b <;> simp [hh]
    · simp [hg]
  by_contra! h
  let k (a : X) : ℝ := if G a then m a else 0
  have hk (a : X) : k a < δ := by
    by_cases ha : G a
    · simpa only [k,ha,ite_true] using h a ha
    · simpa only [k,ha,ite_false] using hδ
  have hpos : ∃ a, 0 < μ a := by
    by_contra! hn
    have hzero : ∀ a, μ a = 0 := fun a => le_antisymm (hn a) (hμ a)
    have hm0 : (∑ a, μ a * (if G a then m a else 0)) = 0 := by simp [hzero]
    exact hδ.not_ge (hclose.trans_eq (hmass.trans hm0))
  obtain ⟨a, ha⟩ := hpos
  have hh : (∑ x, μ x * k x) < ∑ x, μ x * δ := by
    apply Finset.sum_lt_sum
    · exact fun b _ => mul_le_mul_of_nonneg_left (hk b).le (hμ b)
    · exact ⟨a, Finset.mem_univ _, mul_lt_mul_of_pos_left (hk a) ha⟩
  have hh' : (∑ x, μ x * δ) ≤ δ := by
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left hδ.le hμ1
  exact (not_lt_of_ge (hmass ▸ hclose)) (hh.trans_le hh')

end Green17
end

-- Green17/ReverseSubsampleVariance.lean
section
open scoped BigOperators
namespace Green17
open Classical

theorem weighted_subsample_variance {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (μ : X → ℝ) (b : I → X → ℝ) (w : I → ℝ) (p : ℝ)
    (hc : ∀ i j, (∑ x, μ x * ((b i x-p)*(b j x-p))) = if i=j then p*(1-p) else 0) :
    (∑ x, μ x*((∑ i, w i*b i x)-p*(∑ i, w i))^2) =
      p*(1-p)*(∑ i, w i^2) := by
  have hlin (x : X) : (∑ i, w i*b i x)-p*(∑ i, w i) = ∑ i, w i*(b i x-p) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  let H (x : X) (i j : I) := w i*w j*(μ x * ((b i x-p)*(b j x-p)))
  have hterm (x : X) : μ x * ((∑ i, w i*b i x)-p*(∑ i, w i))^2 = ∑ i, ∑ j, H x i j := by
    rw [hlin,pow_two,Finset.sum_mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [H]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hcomb (i : I) : (∑ x : X, ∑ j : I, H x i j) = p*(1-p)*(w i^2) := by
    rw [Finset.sum_comm]
    have hrow (j : I) : (∑ x : X, H x i j) = w i*w j*(if i=j then p*(1-p) else 0) := by
      rw [← hc i j,Finset.mul_sum]
    simp only [hrow,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    ring
  simp_rw [hcomb,Finset.mul_sum]

theorem reverse_subsample_event_mass_le {X : Type*} [Fintype X]
    (μ Z : X → ℝ) (p S M T : ℝ) (hp : 0 < p) (hS : 0 ≤ S) (hM : 0 ≤ M)
    (hT : 0 ≤ T) (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (hvar : ∑ x, μ x*(Z x-p*S)^2 ≤ p*M*S) :
    S * (∑ x, if Z x ≤ T then μ x else 0) ≤ 2*T/p+4*M/p := by
  let a := ∑ x, if Z x ≤ T then μ x else 0
  have ha₀ : 0 ≤ a := Finset.sum_nonneg fun x _ => by split <;> simp [hμ]
  have ha₁ : a ≤ 1 := by
    rw [← hμ1]
    apply Finset.sum_le_sum
    intro x _
    split <;> simp [hμ]
  by_cases hs : S ≤ 2*T/p
  · exact ((mul_le_of_le_one_right hS ha₁).trans hs).trans
      (le_add_of_nonneg_right (by positivity))
  · have hs' : 2*T < S*p := (div_lt_iff₀ hp).mp (lt_of_not_ge hs)
    have hS₀ : 0 < S := lt_of_le_of_ne hS (by intro h; rw [← h,zero_mul] at hs'; linarith)
    have hh : a*(p*S/2)^2 ≤ ∑ x, μ x*(Z x-p*S)^2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : Z x ≤ T
      · simp only [hx,ite_true]
        have hδ : p*S/2 ≤ p*S-Z x := by linarith
        have hpS : 0 ≤ p*S/2 := by positivity
        have H := pow_le_pow_left₀ hpS hδ 2
        have H' : (p*S/2)^2 ≤ (Z x-p*S)^2 := by nlinarith only [H]
        exact mul_le_mul_of_nonneg_left H' (hμ x)
      · simp only [hx,ite_false,zero_mul]
        exact mul_nonneg (hμ x) (sq_nonneg _)
    have ht := hh.trans hvar
    have hpS : 0 < p*S := mul_pos hp hS₀
    have H : (S*a)*p ≤ 4*M := by
      apply le_of_mul_le_mul_right _ hpS
      nlinarith only [ht]
    have H' : S*a ≤ 4*M/p := (le_div_iff₀ hp).mpr H
    exact H'.trans (le_add_of_nonneg_left (by positivity))

end Green17
end

-- Green17/VoteGoodEdges.lean
section
open scoped BigOperators
namespace Green17
namespace VoteGoodEdges
open Classical
variable {X : Type*} [Fintype X]

noncomputable def edgeMass (μ : X → ℝ) (K : X → X → ℝ) (a : X × X) : ℝ :=
  μ a.1 * K a.1 a.2

noncomputable def degree (K : X → X → ℝ) (E : X → X → Prop) (a : X) : ℝ :=
  ∑ b, if E a b then K a b else 0

theorem edgeMass_left_marginal (μ : X → ℝ) (K : X → X → ℝ)
    (hnorm : ∀ a, ∑ b, K a b = 1) (T : X → Prop) :
    finitePairEventMass (edgeMass μ K) (fun q => T q.1) = ∑ a, if T a then μ a else 0 := by
  unfold finitePairEventMass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : T a <;> simp [h, edgeMass, ← Finset.mul_sum, hnorm]

theorem edgeMass_symm (μ : X → ℝ) (K : X → X → ℝ)
    (hrev : ∀ a b, μ a * K a b = μ b * K b a) (T : X × X → Prop) :
    finitePairEventMass (edgeMass μ K) T =
      finitePairEventMass (edgeMass μ K) (fun q => T q.swap) := by
  unfold finitePairEventMass
  refine Fintype.sum_equiv (Equiv.prodComm X X) _ _ ?_
  rintro ⟨a,b⟩
  change (if T (a,b) then μ a * K a b else 0) =
    (if T (a,b) then μ b * K b a else 0)
  rw [hrev a b]

theorem edgeMass_cons_left_degree (μ : X → ℝ) (K : X → X → ℝ)
    (E : X → X → Prop) (T : X → Prop) :
    finitePairEventMass (edgeMass μ K) (fun q => E q.1 q.2 ∧ T q.1) =
      ∑ a, if T a then μ a * degree K E a else 0 := by
  unfold finitePairEventMass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : T a
  · simp only [h,and_true,ite_true,degree, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hab : E a b <;> simp [hab,edgeMass]
  · simp [h]

theorem edgeMass_drop (μ : X → ℝ) (K : X → X → ℝ) (Q B : X × X → Prop)
    (_hμ : ∀ a, 0 ≤ μ a) (_hK : ∀ a b, 0 ≤ K a b) :
    finitePairEventMass (edgeMass μ K) Q ≤
      finitePairEventMass (edgeMass μ K) (fun q => Q q ∧ B q) +
        finitePairEventMass (edgeMass μ K) (fun q => Q q ∧ ¬ B q) := by
  unfold finitePairEventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q _
  by_cases hq : Q q <;> by_cases hb : B q <;> simp [hq,hb]

theorem edgeMass_mono (μ : X → ℝ) (K : X → X → ℝ) (Q B : X × X → Prop)
    (hμ : ∀ a, 0 ≤ μ a) (hK : ∀ a b, 0 ≤ K a b)
    (h : ∀ q, Q q → B q) :
    finitePairEventMass (edgeMass μ K) Q ≤ finitePairEventMass (edgeMass μ K) B := by
  apply Finset.sum_le_sum
  intro q _
  by_cases hq : Q q
  · simp [hq,h q hq]
  · by_cases hb : B q <;> simp [hq,hb,edgeMass,mul_nonneg (hμ _) (hK _ _)]

theorem finite_markov_bound {Y : Type*} [Fintype Y] (w f : Y → ℝ)
    (t B : ℝ) (hw : ∀ y, 0 ≤ w y) (hf : ∀ y, 0 ≤ f y)
    (ht : 0 < t) (hB : ∑ y, w y * f y ≤ B) :
    (∑ y, if t < f y then w y else 0) ≤ B / t := by
  apply (le_div_iff₀ ht).2
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum ?_).trans hB
  intro y _
  by_cases h : t < f y
  · simpa [h] using mul_le_mul_of_nonneg_left h.le (hw y)
  · simpa [h] using mul_nonneg (hw y) (hf y)

theorem drop_low_degree_left (μ : X → ℝ) (K : X → X → ℝ) (E : X → X → Prop)
    (a : ℝ) (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) (ha : 0 ≤ a) :
    finitePairEventMass (edgeMass μ K) (fun q => E q.1 q.2 ∧ degree K E q.1 < a) ≤ a := by
  rw [edgeMass_cons_left_degree μ K E (fun x => degree K E x < a)]
  calc
    _ ≤ ∑ x, μ x * a := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hd : degree K E x < a
      · simp only [hd,ite_true]
        exact mul_le_mul_of_nonneg_left hd.le (hμ x)
      · simp [hd,mul_nonneg (hμ x) ha]
    _ = _ := by rw [← Finset.sum_mul,hμ1,one_mul]

theorem restrict_both_loss (μ : X → ℝ) (K : X → X → ℝ) (E : X → X → Prop)
    (G : X → Prop) (a : ℝ)
    (hrev : ∀ x y, μ x * K x y = μ y * K y x)
    (hsymm : ∀ x y, E x y ↔ E y x)
    (hμ : ∀ x, 0 ≤ μ x) (hK : ∀ x y, 0 ≤ K x y)
    (hbad : finitePairEventMass (edgeMass μ K) (fun q => E q.1 q.2 ∧ ¬ G q.1) ≤ a) :
    finitePairEventMass (edgeMass μ K) (fun q => E q.1 q.2) ≤
      finitePairEventMass (edgeMass μ K) (fun q => E q.1 q.2 ∧ G q.1 ∧ G q.2) + 2*a := by
  have hbad' : finitePairEventMass (edgeMass μ K) (fun q => E q.1 q.2 ∧ ¬ G q.2) ≤ a := by
    rw [edgeMass_symm μ K hrev]
    convert hbad using 2
    funext q
    exact propext (and_congr (hsymm q.2 q.1) Iff.rfl)
  have h1 := edgeMass_drop μ K (fun q => E q.1 q.2) (fun q => G q.1) hμ hK
  have h2 := edgeMass_drop μ K (fun q => E q.1 q.2 ∧ G q.1) (fun q => G q.2) hμ hK
  have h3 := edgeMass_mono μ K (fun q => (E q.1 q.2 ∧ G q.1) ∧ ¬ G q.2)
    (fun q => E q.1 q.2 ∧ ¬ G q.2) hμ hK (fun _ h => ⟨h.1.1,h.2⟩)
  simp only [and_assoc] at h2 h3
  linarith

 
theorem select_good_edges (μ : X → ℝ) (K : X → X → ℝ) (E : X → X → Prop)
    (U : X → ℝ) (V : X × X → ℝ) (ε B₂ B₃ : ℝ)
    (hε : 0 < ε) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (hK : ∀ x y, 0 ≤ K x y) (hnorm : ∀ x, ∑ y, K x y = 1)
    (hrev : ∀ x y, μ x * K x y = μ y * K y x)
    (hE : ∀ x y, E x y ↔ E y x)
    (hU : ∀ x, 0 ≤ U x) (hV : ∀ q, 0 ≤ V q)
    (hUav : ∑ x, μ x * U x ≤ B₂)
    (hVav : ∑ q, edgeMass μ K q * V q ≤ B₃)
    (hcons : ε ≤ finitePairEventMass (edgeMass μ K) (fun q => E q.1 q.2)) :
    let a := ε / 8
    let T₂ := (B₂ + 1) / a
    let T₃ := (B₃ + 1) / a
    let G := fun x => a ≤ degree K E x ∧ U x ≤ T₂
    (3 * ε) / 8 ≤ finitePairEventMass (edgeMass μ K)
      (fun q => E q.1 q.2 ∧ G q.1 ∧ G q.2 ∧ V q ≤ T₃) := by
  dsimp only
  let a := ε / 8
  let T₂ := (B₂ + 1) / a
  let T₃ := (B₃ + 1) / a
  let G := fun x => a ≤ degree K E x ∧ U x ≤ T₂
  have ha : 0 < a := by positivity
  have ht₂ : 0 < T₂ := div_pos (by linarith) ha
  have ht₃ : 0 < T₃ := div_pos (by linarith) ha
  have hcalc (B : ℝ) (hB : 0 ≤ B) : B / ((B+1)/a) ≤ a := by
    apply (div_le_iff₀ (div_pos (by linarith) ha)).2
    calc
      B ≤ B + 1 := by linarith
      _ = a * ((B+1)/a) := by field_simp
  have hu := (finite_markov_bound μ U T₂ B₂ hμ hU ht₂ hUav).trans (hcalc B₂ hB₂)
  have hv := (finite_markov_bound (edgeMass μ K) V T₃ B₃
    (fun q => mul_nonneg (hμ q.1) (hK q.1 q.2)) hV ht₃ hVav).trans (hcalc B₃ hB₃)
  have hdrop := drop_low_degree_left μ K E a hμ hμ1 ha.le
  have bad : finitePairEventMass (edgeMass μ K) (fun q => E q.1 q.2 ∧ ¬ G q.1) ≤ 2*a := by
    calc
      _ ≤ finitePairEventMass (edgeMass μ K) (fun q => E q.1 q.2 ∧ degree K E q.1 < a) +
          finitePairEventMass (edgeMass μ K) (fun q => T₂ < U q.1) := by
        unfold finitePairEventMass
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro q _
        have hnon : 0 ≤ edgeMass μ K q := mul_nonneg (hμ q.1) (hK q.1 q.2)
        by_cases he : E q.1 q.2 <;> by_cases hd : degree K E q.1 < a <;>
          by_cases hu' : T₂ < U q.1 <;>
          simp [G, he, hd, hu', not_le.mpr, le_of_not_gt, hnon]
      _ ≤ a + a := add_le_add hdrop (by
        rw [edgeMass_left_marginal μ K hnorm (fun x => T₂ < U x)]
        exact hu)
      _ = _ := by ring
  have H := restrict_both_loss μ K E G (2*a) hrev hE hμ hK bad
  have D := edgeMass_drop μ K (fun q => E q.1 q.2 ∧ G q.1 ∧ G q.2)
    (fun q => V q ≤ T₃) hμ hK
  have D' := edgeMass_mono μ K
    (fun q => (E q.1 q.2 ∧ G q.1 ∧ G q.2) ∧ ¬ V q ≤ T₃)
    (fun q => T₃ < V q) hμ hK (fun _ h => lt_of_not_ge h.2)
  have Hva : finitePairEventMass (edgeMass μ K) (fun q => T₃ < V q) ≤ a := hv
  simp only [and_assoc] at D D'
  change (3*ε)/8 ≤ finitePairEventMass (edgeMass μ K)
    (fun q => E q.1 q.2 ∧ G q.1 ∧ G q.2 ∧ V q ≤ T₃)
  dsimp only [a] at H Hva
  linarith

end VoteGoodEdges
end Green17
end

-- Green17/BernoulliMismatch.lean
section
open scoped BigOperators
namespace Green17
open Classical

def realBit (b : Bool) : ℝ := if b then 1 else 0

noncomputable def bernoulliBitMass (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1-p

noncomputable def bernoulliWordMass {I : Type*} [Fintype I]
    (p : ℝ) (b : I → Bool) : ℝ := ∏ i, bernoulliBitMass p (b i)

theorem bernoulliWordMass_total {I : Type*} [Fintype I] [DecidableEq I] (p : ℝ) :
    (∑ x : I → Bool, bernoulliWordMass p x) = 1 := by
  unfold bernoulliWordMass
  rw [← Fintype.prod_sum]
  have h : ∑ x : Bool, bernoulliBitMass p x = 1 := by simp [bernoulliBitMass]
  simp only [h,Finset.prod_const_one]

theorem bernoulli_centered_covariance {I : Type*} [Fintype I] [DecidableEq I]
    (p : ℝ) (i j : I) :
    (∑ x : I → Bool, bernoulliWordMass p x * ((realBit (x i)-p)*(realBit (x j)-p))) =
      if i=j then p*(1-p) else 0 := by
  let R (a k : I) (b : Bool) := if k=a then realBit b-p else 1
  let F (k : I) (b : Bool) := bernoulliBitMass p b*R i k b*R j k b
  have hR (a : I) (x : I → Bool) : (∏ k, R a k (x k)) = realBit (x a)-p := by
    simp [R,Finset.prod_ite_eq']
  have hsum :
      (∑ x : I → Bool, bernoulliWordMass p x*((realBit (x i)-p)*(realBit (x j)-p))) =
        ∏ k, ∑ b : Bool, F k b := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [← hR i x, ← hR j x]
    simp only [F,bernoulliWordMass,Finset.prod_mul_distrib]
    ring
  rw [hsum]
  by_cases h : i=j
  · subst j
    rw [ite_eq_left rfl]
    have H (k : I) : (∑ b : Bool, F k b) = if k=i then p*(1-p) else 1 := by
      by_cases hi : k=i
      · subst k
        simp [F,R,realBit,bernoulliBitMass]
        ring
      · simp [F,R,hi,bernoulliBitMass]
    simp only [H]; simp
  · rw [ite_eq_right h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [F,R,h,realBit,bernoulliBitMass]
    ring

theorem bernoulli_reverse_subsample {I : Type*} [Fintype I] [DecidableEq I]
    (p M T : ℝ) (hp : 0 < p) (hp₁ : p ≤ 1) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ M) :
    (∑ i, w i)*(∑ b : I → Bool,
      if (∑ i, w i*realBit (b i)) ≤ T then bernoulliWordMass p b else 0) ≤ 2*T/p+4*M/p := by
  apply reverse_subsample_event_mass_le (bernoulliWordMass p) (fun b => ∑ i, w i*realBit (b i))
    p (∑ i, w i) M T hp (Finset.sum_nonneg fun i _ => (hw i).1) hM hT
  · intro b
    apply Finset.prod_nonneg
    intro i _
    unfold bernoulliBitMass
    split
    · exact hp.le
    · exact sub_nonneg.mpr hp₁
  · exact bernoulliWordMass_total p
  · rw [weighted_subsample_variance _ _ _ _ (bernoulli_centered_covariance p)]
    have H : (∑ i, w i^2) ≤ M*∑ i, w i := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      simpa [pow_two] using mul_le_mul_of_nonneg_right (hw i).2 (hw i).1
    calc
      _ ≤ p*(1-p)*(M*∑ i, w i) :=
        mul_le_mul_of_nonneg_left H (mul_nonneg hp.le (sub_nonneg.mpr hp₁))
      _ = (p*M*∑ i, w i)*(1-p) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => (hw i).1)]) (by linarith)

end Green17
end

-- Green17/OneSiteHypercontractive.lean
section
open scoped BigOperators
namespace Green17

theorem oneSite_centered_quartic_bound {X : Type*} [Fintype X]
    (μ φ : X → ℝ) (a b θ : ℝ)
    (hmass : ∑ x, μ x = 1) (hzero : ∑ x, μ x*φ x = 0)
    (hunit : ∑ x, μ x*(φ x)^2 = 1)
    (hθ : 0 ≤ θ) (hθs : θ ≤ 1/4)
    (h3 : θ* |∑ x, μ x*(φ x)^3| ≤ 1)
    (h4 : θ^2*(∑ x, μ x*(φ x)^4) ≤ 1) :
    ∑ x, μ x*(a+θ*b*φ x)^4 ≤ (a^2+b^2)^2 := by
  let m3 := ∑ x, μ x*(φ x)^3
  let m4 := ∑ x, μ x*(φ x)^4
  have hE : ∑ x, μ x*(a+θ*b*φ x)^4 =
      a^4+6*a^2*θ^2*b^2+4*a*θ^3*b^3*m3+θ^4*b^4*m4 := by
    have hx (x : X) : μ x*(a+θ*b*φ x)^4 =
        a^4*μ x + (4*a^3*θ*b)*(μ x*φ x) + (6*a^2*θ^2*b^2)*(μ x*(φ x)^2) +
        (4*a*θ^3*b^3)*(μ x*(φ x)^3) + (θ^4*b^4)*(μ x*(φ x)^4) := by ring
    simp_rw [hx]
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,hmass,hzero,hunit,mul_zero,mul_one,add_zero, m3,m4]
  have hc : 2 * |a| * |b|^3 ≤ a^2*b^2+b^4 := by
    have h := mul_nonneg (sq_nonneg (|a|-|b|)) (sq_nonneg b)
    have hb : |b|^3 = |b| * b^2 := by rw [pow_succ',sq_abs]
    have hs : (|a|-|b|)^2*b^2 = a^2*b^2 - 2 * |a| * |b|^3+b^4 := by
      rw [hb]
      calc
        _ = (|a|^2 - 2* |a| * |b| + |b|^2)*b^2 := by ring
        _ = _ := by rw [sq_abs,sq_abs]; ring
    rw [hs] at h
    linarith
  have hC : 4*a*θ^3*b^3*m3 ≤ 2*θ^2*(a^2*b^2+b^4) := by
    have hk : 0 ≤ 4*θ^2* (|a| * |b|^3) := by positivity
    calc
      _ ≤ |4*a*θ^3*b^3*m3| := le_abs_self _
      _ = (4*θ^2*(|a| * |b|^3))*(θ* |m3|) := by
        simp only [abs_mul,abs_pow,abs_of_nonneg hθ,show |(4:ℝ)|=4 by norm_num]
        ring
      _ ≤ 4*θ^2*(|a| * |b|^3) := mul_le_of_le_one_right hk h3
      _ = 2*θ^2*(2* |a| * |b|^3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
  have hD : θ^4*b^4*m4 ≤ θ^2*b^4 := by
    calc
      _ = (θ^2*b^4)*(θ^2*m4) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h4
  have hθ2 : θ^2 ≤ 1/16 := by nlinarith [mul_nonneg hθ (sub_nonneg.mpr hθs)]
  rw [hE]
  calc
    _ ≤ a^4+(8*θ^2)*(a^2*b^2)+(3*θ^2)*b^4 := by nlinarith only [hC,hD]
    _ ≤ a^4+2*(a^2*b^2)+b^4 := by
      have h1 : (8*θ^2)*(a^2*b^2) ≤ 2*(a^2*b^2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : (3*θ^2)*b^4 ≤ b^4 :=
        mul_le_of_le_one_left (by positivity : 0 ≤ b^4) (by linarith)
      exact add_le_add (add_le_add le_rfl h1) h2
    _ = _ := by ring

theorem exists_oneSite_centered_noise {X : Type*} [Fintype X]
    (μ φ : X → ℝ) (hmass : ∑ x, μ x = 1) (hzero : ∑ x, μ x*φ x = 0)
    (hunit : ∑ x, μ x*(φ x)^2 = 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ a b : ℝ, ∑ x, μ x*(a+θ*b*φ x)^4 ≤ (a^2+b^2)^2 := by
  let m3 := ∑ x, μ x*(φ x)^3
  let m4 := ∑ x, μ x*(φ x)^4
  let D := 4+|m3|+|m4|
  let θ := D⁻¹
  have hD : 0 < D := by dsimp only [D]; linarith [abs_nonneg m3,abs_nonneg m4]
  have hθ : 0 < θ := inv_pos.mpr hD
  have hθs : θ ≤ 1/4 := by
    dsimp only [θ]
    simpa only [one_div] using (inv_le_inv₀ hD (by norm_num : 0 < (4:ℝ))).2
      (by dsimp only [D]; linarith [abs_nonneg m3,abs_nonneg m4])
  have h3 : θ* |m3| ≤ 1 := by
    change D⁻¹ * |m3| ≤ _
    rw [← div_eq_inv_mul]
    exact (div_le_one hD).2 (by dsimp only [D]; linarith [abs_nonneg m3,abs_nonneg m4])
  have h4 : θ^2*m4 ≤ 1 := by
    have H : θ* |m4| ≤ 1 := by
      change D⁻¹ * |m4| ≤ _
      rw [← div_eq_inv_mul]
      exact (div_le_one hD).2 (by dsimp only [D]; linarith [abs_nonneg m3,abs_nonneg m4])
    calc
      _ ≤ θ^2* |m4| := mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
      _ = θ*(θ* |m4|) := by ring
      _ ≤ θ*1 := mul_le_mul_of_nonneg_left H hθ.le
      _ ≤ 1 := by linarith
  exact ⟨θ,hθ,by linarith,fun a b => oneSite_centered_quartic_bound μ φ a b θ hmass hzero hunit hθ.le hθs h3 h4⟩

end Green17
end

-- Green17/BiasedBitNoise.lean
section
open scoped BigOperators
namespace Green17

noncomputable def bitNoiseKernel (p θ : ℝ) (x y : Bool) : ℝ :=
  (if x=y then θ else 0)+(1-θ)*bernoulliBitMass p y

theorem exists_biasedBit_quartic_noise (p : ℝ) (hp : 0 < p) (hp₁ : p < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ f : Bool → ℝ,
      (∑ x, bernoulliBitMass p x * (∑ y, bitNoiseKernel p θ x y*f y)^4) ≤
        (∑ y, bernoulliBitMass p y*(f y)^2)^2 := by
  let σ := √(p*(1-p))
  let φ (x : Bool) := (realBit x-p)/σ
  have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hp (sub_pos.mpr hp₁))
  have hσ2 : σ^2 = p*(1-p) := Real.sq_sqrt (mul_nonneg hp.le (sub_nonneg.mpr hp₁.le))
  have hw : ∑ a, bernoulliBitMass p a = 1 := by simp [bernoulliBitMass]
  have hm : ∑ a, bernoulliBitMass p a*φ a = 0 := by
    simp [φ,bernoulliBitMass,realBit]
    field_simp [hσ.ne']
    ring
  have hv : ∑ a, bernoulliBitMass p a*(φ a)^2 = 1 := by
    simp only [Fintype.sum_bool,φ,bernoulliBitMass,realBit,ite_true, Bool.false_eq_true,ite_false,zero_sub]
    rw [div_pow,div_pow,hσ2]
    field_simp [hp.ne',sub_ne_zero.mpr (ne_of_gt hp₁)]
    ring
  obtain ⟨θ,hθ,hθ1,H⟩ := exists_oneSite_centered_noise (bernoulliBitMass p) φ hw hm hv
  refine ⟨θ,hθ,hθ1,?_⟩
  intro f
  let a := p*f true+(1-p)*f false
  let b := σ*(f true-f false)
  have ho (x : Bool) : (∑ y, bitNoiseKernel p θ x y*f y) = a+θ*b*φ x := by
    cases x <;> simp [bitNoiseKernel,bernoulliBitMass,realBit,φ,a,b]
      <;> field_simp [hσ.ne'] <;> ring
  have he : (∑ y, bernoulliBitMass p y*(f y)^2) = a^2+b^2 := by
    simp [bernoulliBitMass,a,b,mul_pow,hσ2]
    ring
  simp only [ho,he]
  exact H a b

end Green17
end

-- Green17/FiniteAlphabetNoise.lean
section
open scoped BigOperators Real
namespace Green17
namespace FiniteAlphabetNoise

variable {X : Type*} [Fintype X]

noncomputable def average (μ f : X → ℝ) : ℝ := ∑ x, μ x * f x

noncomputable def resample (μ : X → ℝ) (θ : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  average μ f + θ * (f x - average μ f)

noncomputable def kernel [DecidableEq X] (μ : X → ℝ) (θ : ℝ) (x y : X) : ℝ :=
  (if x = y then θ else 0) + (1-θ)*μ y

theorem kernel_apply [DecidableEq X] (μ : X → ℝ) (θ : ℝ) (f : X → ℝ) (x : X) :
    (∑ y, kernel μ θ x y * f y) = resample μ θ f x := by
  unfold kernel resample average
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum]
  ring

theorem uniform_quartic_moments (μ φ : X → ℝ) (m θ : ℝ)
    (hm : 0 < m) (hμ : ∀ x, m ≤ μ x)
    (hθ : 0 ≤ θ) (hθm : θ ≤ m) (hθ₁ : θ ≤ 1)
    (hunit : (∑ x, μ x * (φ x)^2) = 1) :
    θ * |∑ x, μ x * (φ x)^3| ≤ 1 ∧
      θ^2 * (∑ x, μ x * (φ x)^4) ≤ 1 := by
  have hμ₀ (x : X) : 0 ≤ μ x := hm.le.trans (hμ x)
  have one_x (x : X) : μ x * (φ x)^2 ≤ 1 := by
    rw [← hunit]
    exact Finset.single_le_sum (fun i _ => mul_nonneg (hμ₀ i) (sq_nonneg _)) (Finset.mem_univ x)
  have scaled_sq (x : X) : θ^2 * (φ x)^2 ≤ 1 := by
    have hh : θ^2 ≤ θ := by simpa [pow_two] using mul_le_of_le_one_right hθ hθ₁
    exact (mul_le_mul_of_nonneg_right ((hh.trans hθm).trans (hμ x)) (sq_nonneg _)).trans (one_x x)
  have scaled_abs (x : X) : θ * |φ x| ≤ 1 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num : 0 ≤ (1:ℝ))).1
    simpa only [mul_pow, sq_abs, one_pow] using scaled_sq x
  constructor
  · apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hθ).trans
    rw [Finset.mul_sum,← hunit]
    apply Finset.sum_le_sum
    intro x _
    calc
      _ = (μ x * (φ x)^2) * (θ * |φ x|) := by
        rw [abs_mul, abs_of_nonneg (hμ₀ x), abs_pow, pow_succ', sq_abs]
        ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (hμ₀ x) (sq_nonneg _)) (scaled_abs x)
  · rw [Finset.mul_sum,← hunit]
    apply Finset.sum_le_sum
    intro x _
    calc
      _ = (μ x * (φ x)^2) * (θ^2 * (φ x)^2) := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (hμ₀ x) (sq_nonneg _)) (scaled_sq x)

 
theorem resample_quartic_le (μ : X → ℝ) (m θ : ℝ)
    (hm : 0 < m) (hμ : ∀ x, m ≤ μ x) (hmass : ∑ x, μ x = 1)
    (hθ : 0 ≤ θ) (hθm : θ ≤ m) (hθs : θ ≤ 1/4) (f : X → ℝ) :
    (∑ x, μ x * (resample μ θ f x)^4) ≤ (∑ x, μ x * (f x)^2)^2 := by
  let a := average μ f
  let g (x : X) := f x-a
  let V := ∑ x, μ x * (g x)^2
  have hμp (x : X) : 0 < μ x := hm.trans_le (hμ x)
  have hz : (∑ x, μ x * g x) = 0 := by
    simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, one_mul]
    exact sub_self a
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ => mul_nonneg (hμp i).le (sq_nonneg _)
  have henergy : (∑ x, μ x * (f x)^2) = a^2 + V := by
    have hg (x : X) : μ x * (f x)^2 = a^2*μ x + (2*a)*(μ x*g x) + μ x*(g x)^2 := by
      dsimp [g]
      ring
    simp_rw [hg]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hmass, hz, mul_zero, mul_one, add_zero, V]
  by_cases h0 : V = 0
  · have hg (x : X) : g x = 0 := by
      have hs := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => mul_nonneg (hμp i).le (sq_nonneg (g i)))).mp h0 x (Finset.mem_univ x)
      exact mul_self_eq_zero.mp (by
        simpa only [pow_two] using (mul_eq_zero.mp hs).resolve_left (hμp x).ne')
    have hr (x : X) : resample μ θ f x = a := by
      change a + θ * g x = a
      rw [hg, mul_zero, add_zero]
    simp only [hr, henergy, h0, add_zero, ← Finset.sum_mul, hmass, one_mul]
    rw [← pow_mul]
  · let b := √V
    let φ (x : X) := g x / b
    have hb : 0 < b := Real.sqrt_pos.mpr (lt_of_le_of_ne hV (Ne.symm h0))
    have hb₂ : b^2 = V := Real.sq_sqrt hV
    have hφ₁ : (∑ x, μ x * φ x) = 0 := by
      simp only [φ, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, hz, zero_mul]
    have hφ₂ : (∑ x, μ x * (φ x)^2) = 1 := by
      simp only [φ, div_pow, hb₂]
      simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
      exact mul_inv_cancel₀ h0
    obtain ⟨h3,h4⟩ := uniform_quartic_moments μ φ m θ hm hμ hθ hθm (by linarith) hφ₂
    have hcalc := oneSite_centered_quartic_bound μ φ a b θ hmass hφ₁ hφ₂ hθ hθs h3 h4
    have hr (x : X) : resample μ θ f x = a + θ*b*φ x := by
      change a + θ * g x = _
      dsimp only [φ]
      field_simp [hb.ne']
    simpa only [← hr, henergy, hb₂] using hcalc

 
theorem exists_uniform_resample_quartic (μ : X → ℝ) (hp : ∀ x, 0 < μ x)
    (hmass : ∑ x, μ x = 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1/4 ∧ ∀ f : X → ℝ,
      (∑ x, μ x * (resample μ θ f x)^4) ≤ (∑ x, μ x * (f x)^2)^2 := by
  classical
  have hu : (Finset.univ : Finset X).Nonempty := by
    by_contra! hh
    rw [hh, Finset.sum_empty] at hmass
    norm_num at hmass
  obtain ⟨x,_,hx⟩ := Finset.exists_min_image Finset.univ μ hu
  let θ := min (μ x) (1/4)
  have ht : 0 < θ := lt_min (hp x) (by norm_num)
  have hs : θ ≤ 1/4 := min_le_right _ _
  exact ⟨θ,ht,hs,resample_quartic_le μ (μ x) θ (hp x) (fun y => hx y (Finset.mem_univ y))
    hmass ht.le (min_le_left _ _) hs⟩

 
theorem exists_uniform_kernel_quartic [DecidableEq X] (μ : X → ℝ)
    (hp : ∀ x, 0 < μ x) (hmass : ∑ x, μ x = 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ f : X → ℝ,
      (∑ x, μ x * (∑ y, kernel μ θ x y * f y)^4) ≤ (∑ x, μ x * (f x)^2)^2 := by
  obtain ⟨θ,hθ,hθs,H⟩ := exists_uniform_resample_quartic μ hp hmass
  refine ⟨θ,hθ,by linarith,fun f => ?_⟩
  simpa only [kernel_apply] using H f

end FiniteAlphabetNoise
end Green17
end
