import Mathlib

noncomputable section
open Polynomial Finset
open scoped Classical
namespace PolyWindow
variable {K : Type} [Field K] [Fintype K]

def V (K : Type) [Field K] [Fintype K] (n : ℕ) :=
  (univ : Finset (Fin n → K)).image
    (fun x => ∑ i : Fin n, C (x i) * (X : K[X]) ^ i.val)

theorem as_coeff (n : ℕ) :
    V K n = univ.image (fun x => ((degreeLTEquiv K n).symm x).val) := by
  unfold V
  simp only [C_mul_X_pow_eq_monomial]
  rfl

theorem count (n : ℕ) : (V K n).card = (Fintype.card K)^n := by
  rw [as_coeff, card_image_of_injective _ (show Function.Injective (fun x => ((degreeLTEquiv K n).symm x).val) from Subtype.val_injective.comp (degreeLTEquiv K n).symm.injective)]
  simp

theorem mem {n : ℕ} {u : K[X]} : u ∈ V K n ↔ u ∈ degreeLT K n := by
  rw [as_coeff, mem_image]
  constructor
  · rintro ⟨f,-,rfl⟩
    exact ((degreeLTEquiv K n).symm f).property
  · intro h
    exact ⟨degreeLTEquiv K n ⟨u,h⟩,mem_univ _,by simp⟩

theorem mem_iff {n : ℕ} {u : K[X]} : u ∈ V K n ↔ u = 0 ∨ u.natDegree < n := by
  rw [mem,mem_degreeLT]
  by_cases h : u = 0
  · simp [h]
  simp [← natDegree_lt_iff_degree_lt h,h]

def E (ψ : K → ℂ) (c x : K[X]) := ψ ((x % c).coeff (c.natDegree-1))

omit [Fintype K] in
theorem zero_char (ψ : K → ℂ) (hψ : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hne : ∀ x, ‖ψ x‖ = 1) : ψ 0 = 1 := by
  have hn : ψ 0 ≠ 0 := by intro e; simpa [e] using hne 0
  apply mul_left_cancel₀ hn
  rw [← hψ,add_zero,mul_one]

theorem orth (ψ : K → ℂ) (hψ : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hne : ∀ x, ‖ψ x‖ = 1) (hnt : ∃ x, ψ x ≠ 1)
    (c y : K[X]) (hc : c ≠ 0) (hy : y.natDegree < c.natDegree) (m : ℕ) :
    (∑ u ∈ V K m, E ψ c (u*y)) =
      if y = 0 ∨ y.natDegree + m < c.natDegree then (Fintype.card K : ℂ)^m else 0 := by
  have hz := zero_char ψ hψ hne
  split
  · next h =>
      have he (u) (hu : u ∈ V K m) : E ψ c (u*y) = 1 := by
        rcases h with rfl|h
        · simp [E,hz]
        rcases mem_iff.mp hu with rfl|hu
        · simp [E,hz]
        have hdeg : (u*y).natDegree < c.natDegree-1 :=
          lt_of_le_of_lt (natDegree_mul_le) (by omega)
        rw [E, (mod_eq_self_iff hc).mpr (degree_lt_degree (by omega)),
          coeff_eq_zero_of_natDegree_lt hdeg,hz]
      rw [sum_congr rfl he, sum_const, count,nsmul_eq_mul,Nat.cast_pow,mul_one]
  · next h =>
      push Not at h
      let r := c.natDegree-1-y.natDegree
      have hr : r < m := by dsimp [r]; omega
      obtain ⟨b,hb⟩ := hnt
      have hl := leadingCoeff_ne_zero.mpr h.1
      have hb' : b ≠ 0 := by rintro rfl; exact hb hz
      let a := b / y.leadingCoeff
      have ha : a ≠ 0 := div_ne_zero hb' hl
      let t : K[X] := C a * X^r
      have ht : t.natDegree = r := by unfold t; rw [natDegree_C_mul ha,natDegree_X_pow]
      have htm : t ∈ degreeLT K m := mem.mp (mem_iff.mpr (.inr (ht.trans_lt hr)))
      have ht0 : t ≠ 0 := mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero _ X_ne_zero)
      have hd : (t*y).natDegree = c.natDegree-1 := by
        rw [natDegree_mul ht0 h.1,ht]
        dsimp [r]; omega
      have het : E ψ c (t*y) = ψ b := by
        unfold E
        rw [(mod_eq_self_iff hc).mpr (degree_lt_degree (by omega)), ← hd,coeff_natDegree,
          leadingCoeff_mul]
        simp [t,a,hl]
      let S := ∑ u ∈ V K m, E ψ c (u*y)
      have hs : S * ψ b = S := by
        unfold S
        rw [sum_mul]
        apply sum_nbij' (· + t) (· - t)
        · exact fun u hu => mem.mpr ((degreeLT K m).add_mem (mem.mp hu) htm)
        · exact fun u hu => mem.mpr ((degreeLT K m).sub_mem (mem.mp hu) htm)
        · exact fun u _ => add_sub_cancel_right u t
        · exact fun u _ => sub_add_cancel u t
        intro u _
        rw [← het,add_mul]
        simp only [E,Polynomial.add_mod, coeff_add,hψ]
      exact (mul_eq_zero.mp (show S * (ψ b - 1) = 0 by rw [mul_sub,hs,mul_one,sub_self])).resolve_right
        (sub_ne_zero.mpr hb)

end PolyWindow
end

open Finset Polynomial PolyWindow
open scoped Classical
theorem Conjectures.Goldbach.DswStepMonicInverseCompletion : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let V := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun x => ∑ i : Fin n, Polynomial.C (x i) * (Polynomial.X : Polynomial K) ^ i.val)
    let M := fun n : ℕ => (V n).image (fun x => Polynomial.X ^ n + x)
    ∀ ψ : K → ℂ, (∀ x y, ψ (x+y) = ψ x * ψ y) → (∀ x, ‖ψ x‖ = 1) → (∃ x, ψ x ≠ 1) →
    let E := fun c x : Polynomial K => ψ ((x % c).coeff (c.natDegree - 1))
    let Kl := fun c m l : Polynomial K =>
      ∑ x ∈ V c.natDegree, ∑ y ∈ V c.natDegree,
        if c ∣ x*y-1 then E c (m*x+l*y) else 0
    ∀ (c A : Polynomial K) (k d : ℕ), c.Monic → c.natDegree = d → k < d →
      (q : ℂ)^(d-k) * (∑ Z ∈ M k, ∑ x ∈ V d, if c ∣ x*Z-1 then E c (A*x) else 0) =
      ∑ l ∈ V (d-k), ψ (-(l.coeff (d-k-1))) * Kl c A l) := by
  classical
  intro K _ _ q W M ψ hψ hn ht χ S c A k d hc hd hk
  have miff (y : K[X]) : y ∈ M k ↔ y-X^k ∈ V K k := by
    change y ∈ (V K k).image (fun z => X^k + z) ↔ _
    rw [mem_image]
    constructor
    · rintro ⟨z,hz,rfl⟩
      simpa using hz
    · intro h
      exact ⟨_,h,add_sub_cancel _ _⟩
  have xm : X^k ∈ degreeLT K d :=
    mem.mp (mem_iff.mpr (.inr (by rw [natDegree_X_pow]; exact hk)))
  have subs : M k ⊆ W d := by
    intro y h
    have hm := mem_iff.mp ((miff y).mp h)
    have hm' : y-X^k ∈ degreeLT K d :=
      mem.mp (mem_iff.mpr (hm.imp_right (fun a => a.trans hk)))
    exact mem.mpr (by simpa using (degreeLT K d).add_mem hm' xm)
  have mask (y : K[X]) (hy : y ∈ W d) :
      (∑ l ∈ W (d-k), ψ (-l.coeff (d-k-1)) * χ c (l*y)) =
        if y ∈ M k then (q:ℂ)^(d-k) else 0 := by
    have hs : (y-X^k).natDegree < c.natDegree := by
      rw [hd]
      have h := mem_iff.mp (mem.mpr ((degreeLT K d).sub_mem (mem.mp hy) xm))
      rcases h with h|h
      · rw [h,natDegree_zero]; omega
      exact h
    have eq (l : K[X]) (hl : l ∈ W (d-k)) :
        ψ (-l.coeff (d-k-1)) * χ c (l*y) = E ψ c (l*(y-X^k)) := by
      have hl' : l.natDegree < d-k := by
        rcases mem_iff.mp hl with rfl|h
        · rw [natDegree_zero]; omega
        exact h
      have he : (l*X^k).natDegree < c.natDegree :=
        lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_X_pow]; omega)
      change ψ _ * E ψ c (l*y) = _
      rw [mul_sub,sub_eq_neg_add,E,E,Polynomial.add_mod,Polynomial.neg_mod,
        (mod_eq_self_iff hc.ne_zero).mpr (degree_lt_degree he),coeff_add,coeff_neg,
        coeff_mul_X_pow',hd,ite_eq_left (by omega : k ≤ d-1),show d-1-k=d-k-1 by omega,hψ]
    rw [sum_congr rfl eq, show W (d-k) = V K (d-k) from rfl, orth ψ hψ hn ht c _ hc.ne_zero hs,hd]
    have e : (y-X^k).natDegree+(d-k)<d ↔ (y-X^k).natDegree<k := by omega
    simp only [e, miff, mem_iff, q]
  have eqX (x : K[X]) :
      (q : ℂ)^(d-k) * (∑ y ∈ M k, if c ∣ x*y-1 then χ c (A*x) else 0) =
      ∑ l ∈ W (d-k), ψ (-l.coeff (d-k-1)) *
        ∑ y ∈ W d, if c ∣ x*y-1 then χ c (A*x+l*y) else 0 := by
    have e : (W d).filter (fun y => y ∈ M k) = M k := by
      ext y
      exact mem_filter.trans ⟨And.right,fun hy => ⟨subs hy,hy⟩⟩
    conv_lhs => rhs; arg 1; rw [← e]
    simp_rw [mul_sum]
    rw [sum_filter,sum_comm (s := W (d-k))]
    refine sum_congr rfl fun y hy => ?_
    have hmap (l : K[X]) : χ c (A*x+l*y) = χ c (A*x)*χ c (l*y) := by
      unfold χ; rw [Polynomial.add_mod,coeff_add,hψ]
    by_cases h : c ∣ x*y-1
    · simp only [h,ite_true,hmap]
      calc
        _ = (∑ l ∈ W (d-k), ψ (-l.coeff (d-k-1))*χ c (l*y))*χ c (A*x) := by
          rw [mask y hy]
          split <;> simp
        _ = _ := by rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
    · simp [h]
  unfold S
  rw [hd,sum_comm, mul_sum]
  simp_rw [eqX]
  rw [sum_comm]
  simp_rw [mul_sum]
