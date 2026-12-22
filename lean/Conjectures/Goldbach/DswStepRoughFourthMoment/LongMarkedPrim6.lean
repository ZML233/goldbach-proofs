import Conjectures.Goldbach.DswStepRoughFourthMoment.LongMarkedLayer6

section
-- LongMarkedPrim6
open Finset Polynomial
noncomputable section
namespace Seat6Long
open Seat6PrimitiveRow Seat6MarkedDivisors
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def den (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (ds:Multiset ℕ) (u M w A:K[X]) (a H r:ℕ) : ℂ :=
 (∑ t∈(Mi.V K H).erase 0, if IsCoprime t A then term ψ f b a H r ds u M w A t else 0)
def layerItems (a v:ℕ) (L:K[X]→Prop) : Finset (Item K) :=
  (allItems K a).filter fun x=> L x.1 ∧ (chosen x.2).natDegree=v
lemma local_to_ranges (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1)
    (f:K[X]→ℂ) (b:K→ℂ) (hb:∀x,‖b x‖≤1) (ds:Multiset ℕ) (u M w A:K[X]) (a H r:ℕ) (hA:A≠0) (hH:0<H) :
    ‖den ψ f b ds u M w A a H r‖ ≤
    ∑ S∈(DSWSharedMobius.marks A).powerset, ∑ γ:K, ∑ v∈range H,
     if (chosen S).natDegree=v then ‖exactSlice ψ f ds u M w a H r γ (A,S)‖ else 0 := by
  unfold den
  rw [DSWSharedMobius.true_expansion ψ f b a H r ds u M w A hA hH ha hn hnt]
  refine (norm_sum_le _ _).trans (sum_le_sum fun S hS=>?_)
  rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun γ _=>?_)
  change ‖DSWSharedFourier.weight ψ b γ * exactSlice ψ f ds u M w a H r γ (A,S)‖ ≤ _
  rw [norm_mul];refine (mul_le_of_le_one_left (norm_nonneg _) (DSWSharedFourier.weight_le ψ b hn hb γ)).trans ?_
  by_cases hv:(chosen S).natDegree<H
  · simp [hv]
  · have ht:=window_empty (chosen S) (monic_chosen A hA S (mem_powerset.mp hS)).ne_zero H (by omega)
    have hh:((Mi.V K H).erase 0).filter (fun t=>∀P∈S,P∣t)=∅ := by
      convert ht using 1
      apply filter_congr;intro t _;exact (chosen_dvd_iff A t S (mem_powerset.mp hS)).symm
    simp [exactSlice,hh,hv]
theorem sum_local_to_layers (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1)
    (f:K[X]→ℂ) (b:K→ℂ) (hb:∀x,‖b x‖≤1) (ds:Multiset ℕ) (u M w:K[X]) (a H r:ℕ) (hH:0<H)
    (L:K[X]→Prop) :
    ∑ A∈(Mi.M K a).filter L, ‖den ψ f b ds u M w A a H r‖ ≤
    ∑ γ:K,∑ v∈range H,∑ x∈layerItems a v L,‖exactSlice ψ f ds u M w a H r γ x‖ := by
  let T:=(Mi.M K a).filter L
  let F:=fun (x:Item K) γ=>‖exactSlice ψ f ds u M w a H r γ x‖
  refine (sum_le_sum fun A hA=>local_to_ranges ψ ha hn hnt f b hb ds u M w A a H r
     (Mi.miff.mp (mem_filter.mp hA).1).1.ne_zero hH).trans (le_of_eq ?_)
  have hjoin (v:ℕ) (γ:K) :
      ∑ A∈T, ∑ S∈(DSWSharedMobius.marks A).powerset,(if (chosen S).natDegree=v then F (A,S) γ else 0)
      = ∑ x∈layerItems a v L,F x γ := by
    unfold layerItems allItems
    unfold T
    simp only [sum_filter]
    rw [sum_biUnion]
    · simp only [sum_product,sum_singleton]
      apply sum_congr rfl;intro A hA
      by_cases hl:L A <;> simp [hl]
    · intro A hA B hB hne;apply disjoint_left.mpr;intro x hx hy
      exact hne ((mem_singleton.mp (mem_product.mp hx).1).symm.trans (mem_singleton.mp (mem_product.mp hy).1))
  change (∑ A∈T, ∑ S∈(DSWSharedMobius.marks A).powerset,∑ γ:K,∑ v∈range H,
     if (chosen S).natDegree=v then F (A,S) γ else 0) = ∑ γ:K,∑ v∈range H,∑ x∈layerItems a v L,F x γ
  conv_lhs => enter [2,A];rw [sum_comm];enter [2,γ];rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl;intro γ _
  rw [sum_comm];apply sum_congr rfl;intro v _;exact hjoin v γ
end Seat6Long
end
end
