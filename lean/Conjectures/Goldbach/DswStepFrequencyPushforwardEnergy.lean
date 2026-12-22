import Mathlib
open Finset Polynomial
namespace PushEng
open scoped Classical

lemma fiber {K : Type} [Field K] [Fintype K] (H : ℕ) (P Q : K[X]) (hp : P ≠ 0)
    (s : Finset (K[X] × K[X])) (m : K[X])
    (hx : ∀ v ∈ s, v.1 ∈ degreeLT K H) (hm : ∀ v ∈ s, v.1*Q-v.2*P = m) :
    s.card ≤ Fintype.card K ^ (H+(EuclideanDomain.gcd P Q).natDegree-P.natDegree) := by
  classical
  let G := EuclideanDomain.gcd P Q
  let r := H + G.natDegree - P.natDegree
  have hg : G ≠ 0 := by
    intro h
    have h' : G ∣ P := EuclideanDomain.gcd_dvd_left P Q
    rw [h,zero_dvd_iff] at h'
    exact hp h'
  by_cases h : s.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨a,ha⟩ := h
  have ex (v : ↥s) : ∃ t : degreeLT K r, (v.val.1-a.1)*G = P*t.val := by
    have he : (v.val.1-a.1)*Q = (v.val.2-a.2)*P := by
      rw [sub_mul,sub_mul]
      calc
        _ = (v.val.1*Q-v.val.2*P) - (a.1*Q-a.2*P) + (v.val.2*P-a.2*P) := by ring
        _ = _ := by rw [hm _ v.property,hm _ ha,sub_self,zero_add]
    have hd : P ∣ (v.val.1-a.1)*G := by
      refine ⟨(v.val.1-a.1)*EuclideanDomain.gcdA P Q +
        (v.val.2-a.2)*EuclideanDomain.gcdB P Q,?_⟩
      unfold G
      rw [EuclideanDomain.gcd_eq_gcd_ab,mul_add,← mul_assoc,← mul_assoc,he]
      ring
    obtain ⟨t,ht⟩ := hd
    refine ⟨⟨t,?_⟩,ht⟩
    by_cases ht0 : t = 0
    · rw [ht0];exact Submodule.zero_mem _
    have hn : v.val.1-a.1 ≠ 0 := fun h0 => mul_ne_zero hp ht0 (by rw [← ht,h0,zero_mul])
    have hdeg := (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp
      ((degreeLT K H).sub_mem (hx _ v.property) (hx _ ha)))
    have e := congrArg Polynomial.natDegree ht
    rw [natDegree_mul hn hg,natDegree_mul hp ht0] at e
    apply mem_degreeLT.mpr
    apply (natDegree_lt_iff_degree_lt ht0).mp
    unfold r;omega
  choose t ht using ex
  let i : ↥s → Fin r → K := fun v => degreeLTEquiv K r (t v)
  have hi : Function.Injective i := by
    intro v w he
    have hte := (degreeLTEquiv K r).injective he
    have h1 : v.val.1 = w.val.1 := by
      have hh := ht v
      rw [hte,← ht w] at hh
      exact sub_left_inj.mp (mul_right_cancel₀ hg hh)
    have h2 := (hm _ v.property).trans (hm _ w.property).symm
    rw [h1] at h2
    exact Subtype.ext (Prod.ext h1 (mul_right_cancel₀ hp (sub_right_inj.mp h2)))
  simpa [r,G,Fintype.card_fun] using Fintype.card_le_of_injective i hi

lemma energy {α β : Type} [DecidableEq β] (S : Finset α) (U : Finset β) (g : α → β)
    (f : α → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (B : ℕ)
    (hb : ∀ m, (S.filter fun a => g a = m).card ≤ B) :
    (∑ m ∈ U, ‖∑ a ∈ S, if g a = m then f a else 0‖^2) ≤ S.card * (B:ℝ) := by
  let C := fun m => S.filter fun a => g a = m
  have h : (∑ m ∈ U, ((C m).card:ℝ)) ≤ S.card := by
    simp only [C,card_filter]
    push_cast
    rw [sum_comm]
    apply le_trans (b := ∑ _a ∈ S, (1:ℝ))
    · apply sum_le_sum
      intro a _
      rw [sum_ite_eq]
      split <;> norm_num
    · simp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg B))
  rw [sum_mul]
  apply sum_le_sum
  intro m _
  rw [← sum_filter,sq]
  have hm : ‖∑ a ∈ C m, f a‖ ≤ (C m).card := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun a _ => hf a)).trans ?_)
    simp
  exact mul_le_mul hm (hm.trans (Nat.cast_le.mpr (hb m))) (norm_nonneg _) (Nat.cast_nonneg _)

end PushEng
theorem Conjectures.Goldbach.DswStepFrequencyPushforwardEnergy : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let V := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun x => ∑ i : Fin n, Polynomial.C (x i) * (Polynomial.X : Polynomial K) ^ i.val)
    let M := fun n : ℕ => (V n).image (fun x => Polynomial.X ^ n + x)
    ∀ (P Q : Polynomial K) (H z : ℕ), P.Monic → Q.Monic → P.natDegree = z → Q.natDegree = z →
    ∀ f : Polynomial K → Polynomial K → ℂ, (∀ x y, ‖f x y‖ ≤ 1) →
    let g := (EuclideanDomain.gcd P Q).natDegree
    (∑ m ∈ V (H+z), ‖∑ x ∈ V H, ∑ y ∈ V H, if x*Q-y*P = m then f x y else 0‖^2) ≤
      (q : ℝ)^(2*H+(H+g-z))) := by
  classical
  intro K instK instF q V M P Q H z hP hQ hp hq f hf g
  let S := V H ×ˢ V H
  have hc : (V H).card ≤ q^H := by
    unfold V
    exact card_image_le.trans (by simp [Fintype.card_fun,q])
  have hx (v : K[X]) (hv : v ∈ V H) : v ∈ degreeLT K H := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact mem_degreeLT.mpr (degree_sum_fin_lt x)
  simp only [← sum_product']
  refine le_trans (PushEng.energy S (V (H+z)) (fun a => a.1*Q-a.2*P)
    (fun a => f a.1 a.2) (fun a => hf _ _) (q^(H+g-z)) ?_) ?_
  · intro m
    rw [← hp]
    exact PushEng.fiber H P Q hP.ne_zero _ m
      (fun v hv => hx _ (mem_product.mp (mem_filter.mp hv).1).1)
      (fun v hv => (mem_filter.mp hv).2)
  · rw [pow_add, two_mul, pow_add]
    apply mul_le_mul _ (by simp) (by positivity) (by positivity)
    unfold S
    rw [card_product,Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast hc) (by exact_mod_cast hc) (by positivity) (by positivity)
