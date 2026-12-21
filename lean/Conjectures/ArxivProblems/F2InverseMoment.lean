import Mathlib

open Finset
open scoped ComplexConjugate

namespace F2Inverse

variable {K : Type} [Field K] [Fintype K] [CharP K 2] [DecidableEq K]

private abbrev nz (K : Type) [Field K] [Fintype K] [DecidableEq K] :=
  (univ : Finset K).erase 0

private def sig (p : K × K) : K × K := (p.1 + p.2, p.1⁻¹ + p.2⁻¹)

omit [Fintype K] [DecidableEq K] in
private lemma recover {a b c d : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hab : a ≠ b) :
    sig (a,b) = sig (c,d) ↔ (c,d) = (a,b) ∨ (c,d) = (b,a) := by
  simp only [sig, Prod.mk.injEq]
  constructor
  · rintro ⟨hs,hi⟩
    have hp : a*b = c*d := by
      apply mul_left_cancel₀ (show a + b ≠ 0 from mt CharTwo.add_eq_zero.mp hab)
      calc
        (a+b)*(a*b) = (c⁻¹+d⁻¹)*(c*d)*(a*b) := by rw [hs]; field_simp; ring
        _ = (a+b)*(c*d) := by rw [← hi]; field_simp; ring
    have hz : (c-a)*(c-b) = 0 := by linear_combination -c * hs + hp
    rcases mul_eq_zero.mp hz with h|h
    · left
      have e := sub_eq_zero.mp h
      exact ⟨e, by rw [e] at hs; exact (add_left_cancel hs).symm⟩
    · right
      have e := sub_eq_zero.mp h
      exact ⟨e, by rw [e, add_comm a] at hs; exact (add_left_cancel hs).symm⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [add_comm]

private lemma fiber {a b : K} (ha : a ∈ nz K) (hb : b ∈ nz K) :
    (∑ p ∈ nz K ×ˢ nz K, if sig (a,b) = sig p then (1:ℂ) else 0) =
      if a = b then ((nz K).card : ℂ) else 2 := by
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl, sum_product]
    have h0 (x y : K) : 0 = x + y ↔ x = y := eq_comm.trans CharTwo.add_eq_zero
    simp only [sig, Prod.mk.injEq, CharTwo.add_self_eq_zero, h0, inv_inj, and_self]
    calc
      _ = ∑ _x ∈ nz K, (1:ℂ) := by
        refine sum_congr rfl fun x hx => ?_
        rw [sum_ite_eq, ite_eq_left hx]
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right h, ← sum_filter]
    have he : {p ∈ nz K ×ˢ nz K | sig (a,b) = sig p} = {(a,b), (b,a)} := by
      ext ⟨c,d⟩
      rw [mem_filter, mem_product, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨hc,hd⟩,e⟩
        exact (recover (mem_erase.mp ha).1 (mem_erase.mp hb).1
          (mem_erase.mp hc).1 (mem_erase.mp hd).1 h).mp e
      · rintro (e|e) <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj e <;> simp [ha,hb,sig,add_comm]
    rw [he]
    simp [h, one_add_one_eq_two]

private lemma energy :
    (∑ p ∈ nz K ×ˢ nz K, ∑ q ∈ nz K ×ˢ nz K, if sig p = sig q then (1:ℂ) else 0) =
      ((Fintype.card K : ℂ) - 1)^2 +
      2 * ((Fintype.card K : ℂ) - 1) * ((Fintype.card K : ℂ) - 2) := by
  have hc : ((nz K).card : ℂ) = Fintype.card K - (1:ℂ) := by
    rw [nz, card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [sum_product]
  calc
    _ = ∑ _a ∈ nz K, (((nz K).card : ℂ) - 2 + (nz K).card * 2) := by
      refine sum_congr rfl fun a ha => ?_
      calc
        _ = ∑ b ∈ nz K, ((if a = b then ((nz K).card : ℂ) - 2 else 0) + 2) := by
          refine sum_congr rfl fun b hb => ?_
          rw [fiber ha hb]
          split <;> ring
        _ = _ := by simp [sum_add_distrib,ha]
    _ = _ := by rw [sum_const,nsmul_eq_mul,hc]; ring

private def S (θ : AddChar K ℂ) (u v : K) := ∑ x ∈ nz K, θ (u*x + v/x)

private def dot (t p : K × K) := t.1 * p.1 + t.2 * p.2

private lemma orth (θ : AddChar K ℂ) (hθ : θ ≠ 1) (p q : K × K) :
    (∑ t : K × K, θ (dot t p) * conj (θ (dot t q))) =
    (Fintype.card K : ℂ)^2 * (if p = q then 1 else 0) := by
  have hp := AddChar.IsPrimitive.of_ne_one hθ
  have hR : 0 < ringChar K := by rw [ringChar.eq K 2]; decide
  calc
    _ = ∑ u : K, ∑ v : K,
        θ (u * (p.1 - q.1)) * θ (v * (p.2 - q.2)) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      rw [AddChar.starComp_apply hR, AddChar.inv_apply,
        ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      simp only [dot]
      ring
    _ = _ := by
      simp only [← mul_sum, ← sum_mul, AddChar.sum_mulShift _ hp, sub_eq_zero]
      rcases p with ⟨a,b⟩
      rcases q with ⟨c,d⟩
      simp only [Prod.mk.injEq]
      split_ifs <;> simp_all [sq]

omit [CharP K 2] in
private lemma expand (θ : AddChar K ℂ) (t : K × K) :
    (‖S θ t.1 t.2‖ : ℂ)^4 =
    ∑ p ∈ nz K ×ˢ nz K, ∑ q ∈ nz K ×ˢ nz K,
      θ (dot t (sig p)) * conj (θ (dot t (sig q))) := by
  have e : S θ t.1 t.2 ^ 2 = ∑ p ∈ nz K ×ˢ nz K, θ (dot t (sig p)) := by
    rw [sq, S, sum_mul_sum, sum_product]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← AddChar.map_add_eq_mul]
    congr 1
    simp only [dot,sig,div_eq_mul_inv]
    ring
  rw [show (4:ℕ) = 2*2 from rfl, pow_mul, ← Complex.ofReal_pow, Complex.sq_norm,
    ← Complex.mul_conj, mul_pow, ← map_pow, e, map_sum, sum_mul_sum]

private lemma moment (θ : AddChar K ℂ) (hθ : θ ≠ 1) :
    (∑ u, ∑ v, ‖S θ u v‖ ^ 4) =
      (Fintype.card K : ℝ)^2 * (((Fintype.card K : ℝ) - 1)^2 +
      2 * ((Fintype.card K : ℝ) - 1) * ((Fintype.card K : ℝ) - 2)) := by
  apply Complex.ofReal_injective
  push_cast
  rw [← Fintype.sum_prod_type' (fun u v => (‖S θ u v‖ : ℂ)^4)]
  simp_rw [expand θ]
  rw [sum_comm, ← energy, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun q _ => orth θ hθ _ _

omit [CharP K 2] in
private lemma scaled (θ : AddChar K ℂ) (u v r : K) (hr : r ≠ 0) :
    S θ (u*r) (v/r) = S θ u v := by
  unfold S
  refine sum_bij' (fun x _ => r*x) (fun y _ => y/r) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_erase.mpr ⟨mul_ne_zero hr (mem_erase.mp hx).1, mem_univ _⟩
  · intro y hy
    exact mem_erase.mpr ⟨div_ne_zero (mem_erase.mp hy).1 hr, mem_univ _⟩
  · intro x _
    field_simp
  · intro y _
    field_simp
  · intro x _
    rw [mul_assoc]
    congr 1
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

omit [CharP K 2] in
private lemma orbit (θ : AddChar K ℂ) (u v : K) (h : (u,v) ≠ (0,0)) :
    ((Fintype.card K : ℝ) - 1) * ‖S θ u v‖^4 ≤ ∑ i, ∑ j, ‖S θ i j‖^4 := by
  let f := fun r : K => (u*r,v/r)
  let g := fun t : K × K => ‖S θ t.1 t.2‖ ^ 4
  have hf : Set.InjOn f ↑(nz K) := by
    intro a _ b _ e
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
    by_cases hu : u = 0
    · have hv : v ≠ 0 := fun hv => h (by rw [hu,hv])
      simp only [div_eq_mul_inv] at h₂
      exact inv_injective (mul_left_cancel₀ hv h₂)
    · exact mul_left_cancel₀ hu h₁
  have hc : ((nz K).card : ℝ) = Fintype.card K - (1:ℝ) := by
    rw [nz, card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  calc
    _ = ∑ r ∈ nz K, ‖S θ u v‖^4 := by rw [sum_const, nsmul_eq_mul, hc]
    _ = ∑ t ∈ (nz K).image f, g t := by
      rw [sum_image hf]
      refine sum_congr rfl fun r hr => ?_
      simp only [g,f,scaled θ u v r (mem_erase.mp hr).1]
    _ ≤ ∑ t : K × K, g t := by
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ => by unfold g; positivity
    _ = _ := Fintype.sum_prod_type g

end F2Inverse

open F2Inverse

theorem Conjectures.ArxivProblems.F2InverseMoment :
∀ (K : Type) [Field K] [Fintype K] [CharP K 2],
∀ θ : AddChar K ℂ, θ ≠ 1 →
let Q : ℝ := Fintype.card K
letI := Classical.decEq K
let S := fun u v : K => ∑ x ∈ Finset.univ.erase (0 : K), θ (u * x + v / x)
(∑ u, ∑ v, ‖S u v‖ ^ 4) =
    Q ^ 2 * ((Q - 1) ^ 2 + 2 * (Q - 1) * (Q - 2)) ∧
  ∀ u v : K, (u, v) ≠ (0, 0) → ‖S u v‖ ^ 4 ≤ 3 * Q ^ 3 := by
  intro K _ _ _ θ hθ Q T
  letI := Classical.decEq K
  refine ⟨moment θ hθ, ?_⟩
  intro u v h
  have hQ : 1 < Q := by
    dsimp [Q]
    exact_mod_cast (Fintype.one_lt_card (α := K))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hQ)
  refine (orbit θ u v h).trans ?_
  rw [moment θ hθ]
  change Q^2 * ((Q-1)^2 + 2*(Q-1)*(Q-2)) ≤ (Q-1)*(3*Q^3)
  nlinarith [show 0 ≤ Q^2 * (Q-1) by exact mul_nonneg (sq_nonneg _) (by linarith)]

