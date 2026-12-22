import Conjectures.Goldbach.DswStepRamanujanRoughCoeff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

section
-- Conjectures.Goldbach.DswFourthDiagonal
open scoped BigOperators Polynomial
open Polynomial

namespace DswFourthDiagonal


theorem one_order (b c : Fin 4 → ℕ) (a H D : ℕ) (hh : H ≤ a)
    (hb : ∑ i, b i = D) (hc : ∑ i, c i = D) (h : ∀ i, b i + c i ≤ a) :
    D ≤ (∑ i, min (b i) H) + 2*(a-H) ∨ D ≤ (∑ i, min (c i) H) + 2*(a-H) := by
  have hl (i : Fin 4) : b i - H + (c i - H) ≤ a-H := by
    have := h i
    omega
  have hs : ∑ i : Fin 4, (b i - H + (c i - H)) ≤ 4*(a-H) := by
    simpa [Nat.mul_comm] using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun i _ => hl i))
  have hsplit (e : Fin 4 → ℕ) :
      (∑ i, min (e i) H) + (∑ i, (e i - H)) = ∑ i, e i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by omega
  rw [Finset.sum_add_distrib] at hs
  have := hsplit b
  have := hsplit c
  omega



theorem quotient_mem {K : Type*} [Field K] {t U : K[X]} {H : ℕ}
    (ht : t ∈ degreeLT K H) (hu : U.Monic) :
    t /ₘ U ∈ degreeLT K (H - U.natDegree) := by
  rw [mem_degreeLT] at ht ⊢
  by_cases hq : t /ₘ U = 0
  · simp [hq]
  have htn : t ≠ 0 := by rintro rfl; simp at hq
  have hub : U.natDegree ≤ t.natDegree := by
    by_contra! hx
    apply hq
    exact (divByMonic_eq_zero_iff hu).2 (degree_lt_degree hx)
  rw [degree_eq_natDegree htn] at ht
  have hlt : t.natDegree < H := WithBot.coe_lt_coe.mp ht
  rw [degree_eq_natDegree hq, natDegree_divByMonic _ hu]
  have hs : t.natDegree - U.natDegree < H - U.natDegree := by omega
  exact_mod_cast hs



theorem triangular_injective {K : Type*} [Field K] {k : ℕ}
    (U W : Fin k → K[X]) (hu : ∀ i, (U i).Monic)
    (hc : ∀ i, IsCoprime (U i) (W i)) (he : ∀ i j, j < i → U i ∣ W j)
    {t v : Fin k → K[X]}
    (hZ : (∑ i, W i * t i) = ∑ i, W i * v i)
    (hquot : ∀ i, t i /ₘ U i = v i /ₘ U i) : t=v := by
  classical
  by_contra hn
  let S := Finset.univ.filter (fun i : Fin k => t i ≠ v i)
  have hS : S.Nonempty := by
    by_contra! hem
    apply hn
    funext i
    by_contra hi
    have hiS : i ∈ S := by simpa [S] using hi
    simp [hem] at hiS
  let i := S.max' hS
  have hiS : i ∈ S := Finset.max'_mem _ _
  have hsum : (∑ j, W j * (t j - v j)) = 0 := by
    simpa [mul_sub, Finset.sum_sub_distrib] using sub_eq_zero.mpr hZ
  have hdiv : U i ∣ (∑ j ∈ Finset.univ.erase i, W j * (t j - v j)) := by
    apply Finset.dvd_sum
    intro j hj
    have hjn : j ≠ i := (Finset.mem_erase.mp hj).1
    rcases lt_or_gt_of_ne hjn with hjlt|hjgt
    · exact dvd_mul_of_dvd_left (he i j hjlt) _
    · have htv : t j = v j := by
        by_contra neq
        have hm : j ∈ S := by simpa [S] using neq
        exact (not_lt_of_ge (Finset.le_max' S j hm)) hjgt
      simp [htv]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hsum
  have hs : U i ∣ W i * (t i - v i) := by
    have hh := dvd_sub (a := U i) (dvd_zero _) hdiv
    convert hh using 1; linear_combination hsum
  have htmod := (modByMonic_eq_zero_iff_dvd (hu i)).mpr
    ((hc i).dvd_of_dvd_mul_left hs)
  have hr : t i %ₘ U i = v i %ₘ U i := by
    apply sub_eq_zero.mp
    have hh := map_sub (modByMonicHom (U i)) (t i) (v i)
    change (t i - v i) %ₘ U i = t i %ₘ U i - v i %ₘ U i at hh
    exact hh.symm.trans htmod
  have eqi : t i = v i := by
    rw [← modByMonic_add_div (t i) (U i), ← modByMonic_add_div (v i) (U i), hr, hquot i]
  exact (Finset.mem_filter.mp hiS).2 eqi

end DswFourthDiagonal

namespace DswFourthDiagonal

theorem card_numerator_fiber {K : Type*} [Field K] [Fintype K] {k H : ℕ}
    (U W : Fin k → K[X]) (hu : ∀ i, (U i).Monic)
    (hc : ∀ i, IsCoprime (U i) (W i)) (he : ∀ i j, j < i → U i ∣ W j)
    (S : Finset (Fin k → K[X])) (z : K[X])
    (hZ : ∀ t ∈ S, (∑ i, W i * t i) = z)
    (hb : ∀ t ∈ S, ∀ i, t i ∈ degreeLT K H) :
    S.card ≤ (Fintype.card K)^(∑ i : Fin k, (H - (U i).natDegree)) := by
  classical
  let code (t : ↥S) (i : Fin k) : (Fin (H-(U i).natDegree) → K) :=
    degreeLTEquiv K _ ⟨t.val i /ₘ U i, quotient_mem (hb _ t.property i) (hu i)⟩
  have hi : Function.Injective code := by
    intro t v htv
    apply Subtype.ext
    apply triangular_injective U W hu hc he ((hZ _ t.property).trans (hZ _ v.property).symm)
    intro i
    exact congrArg Subtype.val ((degreeLTEquiv K _).injective (congrFun htv i))
  simpa [Fintype.card_pi, Fintype.card_fun, Finset.prod_pow_eq_pow_sum] using
    (Fintype.card_le_of_injective _ hi)



theorem endpoint_order {P : Type*} [Fintype P] (w : P → ℕ)
    (first last : P → Fin 4) (a H : ℕ) (hH : H ≤ a)
    (hneq : ∀ p, first p ≠ last p)
    (hrow : ∀ i, ∑ p, (if first p = i ∨ last p = i then w p else 0) ≤ a) :
    let b := fun i => ∑ p, if first p = i then w p else 0
    let c := fun i => ∑ p, if last p = i then w p else 0
    (∑ p, w p) ≤ (∑ i, min (b i) H) + 2*(a-H) ∨
    (∑ p, w p) ≤ (∑ i, min (c i) H) + 2*(a-H) := by
  classical
  dsimp only
  apply one_order _ _ _ _ _ hH
  · rw [Finset.sum_comm]; simp
  · rw [Finset.sum_comm]; simp
  · intro i
    rw [← Finset.sum_add_distrib]
    apply le_trans (Finset.sum_le_sum (s := Finset.univ) (f := fun p => (if first p=i then w p else 0) + (if last p=i then w p else 0)) (g := fun p => if first p=i ∨ last p=i then w p else 0) ?_) (hrow i)
    intro p _
    have := hneq p
    split_ifs <;> grind

end DswFourthDiagonal
end
section
-- Conjectures.Goldbach.DswFourthDiagonalBridge

open Polynomial Finset
open scoped BigOperators Polynomial

namespace DswFourthDiagonal

theorem exclude_single_pole {K : Type*} [Field K] {k : ℕ} (p : K[X]) (i : Fin k)
    (W t : Fin k → K[X]) (hw : IsCoprime p (W i))
    (hothers : ∀ j, j ≠ i → p ∣ W j) (hprimitive : ¬ p ∣ t i)
    (hz : (∑ j, W j * t j) = 0) : False := by
  classical
  have hd : p ∣ ∑ j ∈ univ.erase i, W j*t j :=
    Finset.dvd_sum (fun j hj => dvd_mul_of_dvd_left (hothers j (Finset.mem_erase.mp hj).1) _)
  have hsum := hz
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hsum
  have hp : p ∣ W i*t i := by
    have hh := dvd_sub (a := p) (dvd_zero _) hd
    convert hh using 1; linear_combination hsum
  exact hprimitive (hw.dvd_of_dvd_mul_left hp)



theorem real_fiber_count {K : Type} [Field K] [Fintype K] [DecidableEq K] {a H d : ℕ}
    (U W : Fin 4 → K[X]) (hu : ∀ i, (U i).Monic) (hha : H ≤ a)
    (hc : ∀ i, IsCoprime (U i) (W i)) (he : ∀ i j, j < i → U i ∣ W j)
    (gain : d ≤ (∑ i, min ((U i).natDegree) H) + 2*(a-H))
    (S : Finset (Fin 4 → K[X])) (hz : ∀ t ∈ S, (∑ i, W i * t i) = 0)
    (hb : ∀ t ∈ S, ∀ i, t i ∈ Mi.V K H) :
    (Fintype.card K)^d * S.card ≤ (Fintype.card K)^(2*(a+H)) := by
  classical
  have h := card_numerator_fiber U W hu hc he S 0 hz (fun t ht i =>
    mem_degreeLT.mpr (Mi.memV.mp (hb t ht i)))
  have hsum : (∑ i : Fin 4, (H-(U i).natDegree)) + (∑ i : Fin 4, min (U i).natDegree H) = 4*H := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ i : Fin 4, ((H-(U i).natDegree) + min (U i).natDegree H)) = ∑ _i : Fin 4, H :=
        Finset.sum_congr rfl (fun i _ => by omega)
      _ = _ := by simp
  calc (Fintype.card K)^d * S.card ≤
      (Fintype.card K)^d * (Fintype.card K)^(∑ i : Fin 4, (H-(U i).natDegree)) :=
        Nat.mul_le_mul_left _ h
    _ ≤ _ := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right Fintype.card_pos
      omega
end DswFourthDiagonal
end
section
-- Conjectures.Goldbach.DswFourthDiagonalSum

open Polynomial Finset
open scoped BigOperators Polynomial

namespace DswFourthDiagonal


theorem perm_fiber_count {K : Type} [Field K] [Fintype K] [DecidableEq K] {a H d : ℕ}
    (π : Equiv.Perm (Fin 4)) (U W : Fin 4 → K[X]) (hu : ∀ i, (U i).Monic)
    (hha : H ≤ a) (hc : ∀ i, IsCoprime (U i) (W (π i)))
    (he : ∀ i j, j < i → U i ∣ W (π j))
    (gain : d ≤ (∑ i, min ((U i).natDegree) H) + 2*(a-H))
    (S : Finset (Fin 4 → K[X])) (hz : ∀ t ∈ S, (∑ i, W i * t i) = 0)
    (hb : ∀ t ∈ S, ∀ i, t i ∈ Mi.V K H) :
    (Fintype.card K)^d * S.card ≤ (Fintype.card K)^(2*(a+H)) := by
  classical
  let e : (Fin 4 → K[X]) ↪ (Fin 4 → K[X]) :=
    ⟨fun t i => t (π i), by
      intro t v h
      funext i
      simpa using congrFun h (π.symm i)⟩
  have hzero (t) (ht : t ∈ S.map e) : (∑ i, W (π i) * t i) = 0 := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp ht
    exact (Equiv.sum_comp π (fun i => W i * v i)).trans (hz v hv)
  have hbound (t) (ht : t ∈ S.map e) (i) : t i ∈ Mi.V K H := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp ht
    exact hb v hv (π i)
  simpa using real_fiber_count U (W ∘ π) hu hha hc he gain (S.map e) hzero hbound



theorem sum_lcm_fibers {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {I : Type*} {a H κrows : ℕ} (A : K[X] → Finset I)
    (S : K[X] → I → Finset (Fin 4 → K[X]))
    (had : ∀ d ≤ 2*a, ∀ D ∈ Mi.M K d, (A D).card ≤ 16^κrows)
    (hf : ∀ d ≤ 2*a, ∀ D ∈ Mi.M K d, ∀ i ∈ A D,
      (Fintype.card K)^d * (S D i).card ≤ (Fintype.card K)^(2*(a+H))) :
    (∑ d ∈ Finset.range (2*a+1), ∑ D ∈ Mi.M K d, ∑ i ∈ A D, (S D i).card)
      ≤ (2*a+1) * 16^κrows * (Fintype.card K)^(2*(a+H)) := by
  classical
  let q := Fintype.card K
  have hq : 0 < q := Fintype.card_pos
  have hd (d : ℕ) (hd' : d ≤ 2*a) (D) (hm : D ∈ Mi.M K d) (i) (hi : i ∈ A D) :
      (S D i).card ≤ q^(2*(a+H)-d) := by
    apply Nat.le_of_mul_le_mul_left (c := q^d)
    · calc
        q^d * (S D i).card ≤ q^(2*(a+H)) := hf d hd' D hm i hi
        _ = q^d * q^(2*(a+H)-d) := by
          rw [← pow_add]; congr 1; omega
    · positivity
  have hrow (d : ℕ) (hd' : d ≤ 2*a) :
      (∑ D ∈ Mi.M K d, ∑ i ∈ A D, (S D i).card) ≤ 16^κrows * q^(2*(a+H)) := by
    calc
      _ ≤ ∑ _D ∈ Mi.M K d, 16^κrows * q^(2*(a+H)-d) := by
        apply Finset.sum_le_sum
        intro D hD
        calc
          _ ≤ ∑ _i ∈ A D, q^(2*(a+H)-d) := Finset.sum_le_sum (fun i hi => hd d hd' D hD i hi)
          _ ≤ _ := by simp only [Finset.sum_const, nsmul_eq_mul]; gcongr; exact had d hd' D hD
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, Mi.cardM]
        change q^d * (16^κrows * q^(2*(a+H)-d)) = _
        rw [mul_left_comm, ← pow_add]
        congr 2
        omega
  calc
    _ ≤ ∑ _d ∈ Finset.range (2*a+1), 16^κrows * q^(2*(a+H)) :=
      Finset.sum_le_sum (fun d hd => hrow d (by have := Finset.mem_range.mp hd; omega))
    _ = _ := by simp [mul_assoc, q]

end DswFourthDiagonal
end
section
-- Conjectures.Goldbach.DswFourthPoleProducts
open Polynomial Finset
open scoped BigOperators Polynomial
namespace DswFourthDiagonal



theorem pole_products {K P : Type*} [Field K] [Fintype P] [DecidableEq P]
    (g : P → K[X]) (gm : ∀ p, (g p).Monic)
    (gc : ∀ p r, p ≠ r → IsCoprime (g p) (g r))
    (s : Fin 4 → Finset P) (earliest : P → Fin 4)
    (hmem : ∀ p, p ∈ s (earliest p)) (hmin : ∀ p i, p ∈ s i → earliest p ≤ i) :
    let U := fun i => ∏ p ∈ (univ.filter (fun p => earliest p = i)), g p
    let W := fun i => ∏ p ∈ (univ \ s i), g p
    (∀ i, (U i).Monic) ∧
    (∀ i, IsCoprime (U i) (W i)) ∧
    (∀ i j, j < i → U i ∣ W j) ∧
    (∀ i, (U i).natDegree = ∑ p, if earliest p=i then (g p).natDegree else 0) := by
  classical
  dsimp only
  refine ⟨fun i => monic_prod_of_monic _ _ (fun p _ => gm p), ?_, ?_, ?_⟩
  · intro i
    apply IsCoprime.prod_left
    intro p hp
    apply IsCoprime.prod_right
    intro r hr
    apply gc
    intro e
    subst r
    have hpi := (mem_filter.mp hp).2
    exact (mem_sdiff.mp hr).2 (hpi ▸ hmem p)
  · intro i j hj
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    apply mem_sdiff.mpr
    refine ⟨mem_univ _, ?_⟩
    intro h
    have hh := hmin p j h
    have hi := (mem_filter.mp hp).2
    exact (not_lt_of_ge (hi ▸ hh)) hj
  · intro i
    rw [natDegree_prod_of_monic _ _ (fun p _ => gm p), Finset.sum_filter]


theorem assignment_count {P : Type*} [Fintype P] (T : Finset (Fin 4 → Finset P)) :
    T.card ≤ 16 ^ Fintype.card P := by
  calc
    T.card ≤ Fintype.card (Fin 4 → Finset P) := Finset.card_le_univ _
    _ = 16 ^ Fintype.card P := by
      rw [Fintype.card_fun, Fintype.card_finset, Fintype.card_fin, ← pow_mul,
          Nat.mul_comm, pow_mul]
      norm_num

end DswFourthDiagonal

namespace DswFourthDiagonal

theorem pole_complement_eq_div {K P : Type*} [Field K] [Fintype P] [DecidableEq P]
    (g : P → K[X]) (gm : ∀ p, (g p).Monic) (s : Finset P) :
    (∏ p ∈ (Finset.univ \ s), g p) = (∏ p, g p)/(∏ p ∈ s, g p) := by
  apply EuclideanDomain.eq_div_of_mul_eq_left
  · exact (monic_prod_of_monic _ _ (fun p _ => gm p)).ne_zero
  · exact Finset.prod_sdiff (f := g) (Finset.subset_univ s)
end DswFourthDiagonal
end
section
-- Conjectures.Goldbach.DswFourthNoSingle

open Polynomial Finset
open scoped BigOperators Polynomial
namespace DswFourthDiagonal



theorem second_occurrence {K P : Type} [Field K] [Fintype P] [DecidableEq P]
    (g : P → K[X]) (gm : ∀ p, (g p).Monic) (gnu : ∀ p, ¬ IsUnit (g p))
    (gc : ∀ p r, p ≠ r → IsCoprime (g p) (g r))
    (s : Fin 4 → Finset P) (neg : Fin 4 → Bool) (t : Fin 4 → K[X])
    (ht : ∀ i, IsCoprime (∏ p ∈ s i, g p) (t i))
    (hz : (∑ i, (if neg i then -((∏ p, g p)/(∏ p ∈ s i, g p)) else
        (∏ p, g p)/(∏ p ∈ s i, g p)) * t i) = 0)
    (p : P) (i : Fin 4) (hpi : p ∈ s i) : ∃ j, j ≠ i ∧ p ∈ s j := by
  classical
  by_contra! hu
  let m := fun i => ∏ x ∈ (univ \ s i), g x
  let W := fun i => if neg i then -(m i) else m i
  have hn : ¬ g p ∣ t i := fun h => gnu p ((ht i).of_isCoprime_of_dvd_left
    (Finset.dvd_prod_of_mem g hpi) |>.isUnit_of_dvd h)
  have hi : IsCoprime (g p) (m i) := by
    apply IsCoprime.prod_right
    intro x hx
    apply gc
    intro hpx; subst x
    exact (mem_sdiff.mp hx).2 hpi
  apply exclude_single_pole (g p) i W t _ _ hn _
  · by_cases hn : neg i <;> simp [W, hn, hi, hi.neg_right]
  · intro j hij
    have hv : g p ∣ m j := Finset.dvd_prod_of_mem g
      (mem_sdiff.mpr ⟨mem_univ _, hu j hij⟩)
    by_cases hn : neg j <;> simp [W, hn, hv]
  · simpa [W, m, pole_complement_eq_div g gm] using hz

end DswFourthDiagonal
end
section
-- Conjectures.Goldbach.DswFourthActualZeros
open Polynomial Finset
open scoped BigOperators Polynomial
namespace DswFourthDiagonal



theorem signed_actual_zero_fiber {K P : Type} [Field K] [Fintype K] [DecidableEq K]
    [Fintype P] [DecidableEq P] (g : P → K[X]) (gm : ∀ p, (g p).Monic)
    (gc : ∀ p r, p ≠ r → IsCoprime (g p) (g r)) (s : Fin 4 → Finset P)
    (f l : P → Fin 4) (hf : ∀ p, p ∈ s (f p)) (hl : ∀ p, p ∈ s (l p))
    (hfl : ∀ p, f p ≠ l p) (hlo : ∀ p i, p ∈ s i → f p ≤ i) (hhi : ∀ p i, p ∈ s i → i ≤ l p)
    {a H : ℕ} (hha : H ≤ a) (ha : ∀ i, (∑ p ∈ s i, (g p).natDegree) ≤ a)
    (neg : Fin 4 → Bool) (S : Finset (Fin 4 → K[X]))
    (hb : ∀ t ∈ S, ∀ i, t i ∈ Mi.V K H)
    (hz : ∀ t ∈ S, (∑ i, (if neg i then -((∏ p, g p)/(∏ p ∈ s i, g p)) else
      (∏ p, g p)/(∏ p ∈ s i, g p)) * t i) = 0) :
    (Fintype.card K)^(∏ p, g p).natDegree * S.card ≤ (Fintype.card K)^(2*(a+H)) := by
  classical
  let d := ∑ p, (g p).natDegree
  let m := fun i => ∏ p ∈ (univ \ s i), g p
  let W := fun i => if neg i then -(m i) else m i
  have hp : ∀ t ∈ S, (∑ i, W i * t i) = 0 := by
    simpa [W, m, pole_complement_eq_div g gm] using hz
  have hbudget (i : Fin 4) : (∑ p, if f p = i ∨ l p = i then (g p).natDegree else 0) ≤ a := by
    apply le_trans _ (ha i)
    calc _ ≤ ∑ p, if p ∈ s i then (g p).natDegree else 0 := by
             apply sum_le_sum; intro p _
             by_cases h : f p = i ∨ l p = i
             · have hx : p ∈ s i := h.elim (fun z => z ▸ hf p) (fun z => z ▸ hl p)
               simp [h,hx]
             · simp [h]
         _ = _ := by rw [← Finset.sum_filter]; simp
  have orden (π : Equiv.Perm (Fin 4)) (e : P → Fin 4)
      (he : ∀ p, p ∈ s (π (e p))) (hem : ∀ p i, p ∈ s (π i) → e p ≤ i)
      (Hgain : d ≤ (∑ i, min (∑ p, if e p=i then (g p).natDegree else 0) H)+2*(a-H)) :
      (Fintype.card K)^d * S.card ≤ (Fintype.card K)^(2*(a+H)) := by
    let U := fun i => ∏ p ∈ (univ.filter (fun p => e p=i)), g p
    obtain ⟨hum,huc,hue,hud⟩ := pole_products g gm gc (s ∘ π) e he hem
    apply perm_fiber_count π U W hum hha _ _ _ S hp hb
    · intro i
      by_cases h : neg (π i)
      · simpa [W,m,h,U] using (huc i).neg_right
      · simpa [W,m,h,U] using huc i
    · intro i j hij
      by_cases h : neg (π j) <;> simpa [W,m,h,U] using hue i j hij
    · simpa [U, hud] using Hgain
  rw [natDegree_prod_of_monic _ _ (fun p _ => gm p)]
  rcases endpoint_order (fun p => (g p).natDegree) f l a H hha hfl hbudget with h|h
  · exact orden (Equiv.refl _) f hf hlo h
  · apply orden Fin.revPerm (fun p => (l p).rev)
    · intro p; simpa using hl p
    · intro p i hpi; exact Fin.rev_le_iff.mpr (hhi p _ hpi)
    · let F : Fin 4 → ℕ := fun i => min (∑ p, if l p = i then (g p).natDegree else 0) H
      have heq := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin 4)) F
      change (∑ i : Fin 4, F i.rev) = ∑ i, F i at heq
      simp only [Fin.rev_eq_iff]
      change d ≤ (∑ i : Fin 4, F i.rev) + 2*(a-H)
      rw [heq]
      exact h



theorem primitive_actual_zero_fiber {K P : Type} [Field K] [Fintype K] [DecidableEq K]
    [Fintype P] [DecidableEq P] (g : P → K[X]) (gm : ∀ p, (g p).Monic)
    (gnu : ∀ p, ¬IsUnit (g p)) (gc : ∀ p r, p ≠ r → IsCoprime (g p) (g r))
    (s : Fin 4 → Finset P) (used : ∀ p, ∃ i, p ∈ s i)
    {a H : ℕ} (hha : H ≤ a) (ha : ∀ i, (∑ p ∈ s i, (g p).natDegree) ≤ a)
    (neg : Fin 4 → Bool) (S : Finset (Fin 4 → K[X]))
    (hb : ∀ t ∈ S, ∀ i, t i ∈ Mi.V K H)
    (hp : ∀ t ∈ S, ∀ i, IsCoprime (∏ p ∈ s i, g p) (t i))
    (hz : ∀ t ∈ S, (∑ i, (if neg i then -((∏ p, g p)/(∏ p ∈ s i, g p)) else
      (∏ p, g p)/(∏ p ∈ s i, g p)) * t i) = 0) :
    (Fintype.card K)^(∏ p, g p).natDegree * S.card ≤ (Fintype.card K)^(2*(a+H)) := by
  classical
  rcases S.eq_empty_or_nonempty with hs|⟨t,ht⟩
  · simp [hs]
  let J (p : P) := Finset.univ.filter (fun i : Fin 4 => p ∈ s i)
  have hJ (p : P) : (J p).Nonempty := by
    obtain ⟨i, hi⟩ := used p
    exact ⟨i, by simpa [J] using hi⟩
  let f := fun p => (J p).min' (hJ p)
  let l := fun p => (J p).max' (hJ p)
  have hf (p : P) : p ∈ s (f p) := (Finset.mem_filter.mp (Finset.min'_mem _ (hJ p))).2
  have hl (p : P) : p ∈ s (l p) := (Finset.mem_filter.mp (Finset.max'_mem _ (hJ p))).2
  have hlo (p : P) (i : Fin 4) (hi : p ∈ s i) : f p ≤ i :=
    Finset.min'_le _ _ (by simpa [J] using hi)
  have hhi (p : P) (i : Fin 4) (hi : p ∈ s i) : i ≤ l p :=
    Finset.le_max' _ _ (by simpa [J] using hi)
  apply signed_actual_zero_fiber g gm gc s f l hf hl _ hlo hhi hha ha neg S hb hz
  intro p eq
  obtain ⟨j,hj,hsj⟩ := second_occurrence g gm gnu gc s neg t (hp _ ht) (hz _ ht) p (f p) (hf p)
  apply hj
  exact le_antisymm (by simpa [eq] using hhi p j hsj) (hlo p j hsj)
end DswFourthDiagonal
end
section
-- Conjectures.Goldbach.DswFourthFrozenRows
open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators Polynomial
noncomputable section
namespace DswFourthDiagonal
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
set_option maxHeartbeats 650000 in
def rowFactors (A : K[X]) := (normalizedFactors A).toFinset
set_option maxHeartbeats 650000 in
def allFactors (A : Fin 4 → K[X]) := Finset.univ.biUnion fun i => rowFactors (A i)
set_option maxHeartbeats 650000 in
def actualD (A : Fin 4 → K[X]) := ∏ p ∈ allFactors A, p

set_option maxHeartbeats 650000 in
theorem prod_rowFactors (A : K[X]) (hA : A.Monic) (hs : Squarefree A) :
    (∏ p ∈ rowFactors A,p) = A := by
  classical
  have hn := (squarefree_iff_nodup_normalizedFactors hA.ne_zero).mp hs
  rw [rowFactors, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hn.dedup]
  simpa using (prod_normalizedFactors_eq hA.ne_zero).trans ((normalize_eq_self_iff_monic hA.ne_zero).2 hA)

set_option maxHeartbeats 650000 in
theorem factor_props {A : Fin 4 → K[X]} (hA : ∀ i, (A i).Monic) {p : K[X]}
    (hp : p ∈ allFactors A) : Irreducible p ∧ p.Monic := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  have h := (Polynomial.mem_normalizedFactors_iff (hA i).ne_zero).mp (Multiset.mem_toFinset.mp hi)
  exact ⟨h.1,h.2.1⟩

set_option maxHeartbeats 650000 in
theorem factors_coprime {p r : K[X]} (hp : Irreducible p ∧ p.Monic)
    (hr : Irreducible r ∧ r.Monic) (hne : p ≠ r) : IsCoprime p r := by
  apply (hp.1.isCoprime_or_dvd r).resolve_right
  intro hd
  exact hne (eq_of_monic_of_associated hp.2 hr.2 (hp.1.associated_of_dvd hr.1 hd))



set_option maxHeartbeats 650000 in
theorem frozen_zero_fiber (A : Fin 4 → K[X]) {a H : ℕ} (ha : ∀ i, A i ∈ Mi.M K a)
    (hs : ∀ i, Squarefree (A i)) (hha : H ≤ a)
    (neg : Fin 4 → Bool) (S : Finset (Fin 4 → K[X]))
    (hb : ∀ t ∈ S, ∀ i, t i ∈ Mi.V K H)
    (hp : ∀ t ∈ S, ∀ i, IsCoprime (A i) (t i))
    (hz : ∀ t ∈ S, (∑ i, (if neg i then -(actualD A / A i) else actualD A / A i) * t i) = 0) :
    (Fintype.card K)^(actualD A).natDegree * S.card ≤ (Fintype.card K)^(2*(a+H)) := by
  classical
  let P := ↥(allFactors A)
  let g : P → K[X] := Subtype.val
  let s (i : Fin 4) := (rowFactors (A i)).subtype (· ∈ allFactors A)
  have sub (i : Fin 4) : rowFactors (A i) ⊆ allFactors A := fun _ h =>
    mem_biUnion.mpr ⟨i,mem_univ _,h⟩
  have hm (i : Fin 4) := (Mi.miff.mp (ha i)).1
  have gps (p : P) : Irreducible (g p) ∧ (g p).Monic := factor_props hm p.property
  have hg (i : Fin 4) : (∏ p ∈ s i,g p) = A i := by
    calc _ = ∏ p ∈ rowFactors (A i), p := Finset.prod_subtype_of_mem id (sub i)
         _ = _ := prod_rowFactors _ (hm i) (hs i)
  have hd : (∏ p, g p) = actualD A := Finset.prod_coe_sort (s := allFactors A) (f := id)
  have used (p : P) : ∃ i, p ∈ s i := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp p.property
    exact ⟨i, Finset.mem_subtype.mpr hi⟩
  rw [← hd]
  refine primitive_actual_zero_fiber g (fun p => (gps p).2) (fun p => (gps p).1.not_isUnit)
    (fun p r h => factors_coprime (gps p) (gps r) (fun eq => h (Subtype.ext eq))) s used hha ?_ neg S hb ?_ ?_
  · intro i
    rw [← natDegree_prod_of_monic _ _ (fun p _ => (gps p).2), hg i, (Mi.miff.mp (ha i)).2]
  · intro t ht i
    rw [hg i]
    exact hp t ht i
  · intro t ht
    calc
      _ = ∑ i, (if neg i then -(actualD A / A i) else actualD A / A i) * t i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hd,hg i]
      _ = 0 := hz t ht

set_option maxHeartbeats 650000 in
theorem factors_actualD (A : Fin 4 → K[X]) (hm : ∀ i, (A i).Monic) :
    rowFactors (actualD A) = allFactors A := by
  classical
  let U := allFactors A
  have hD : actualD A = U.val.prod := by
    change (U.val.map id).prod = U.val.prod
    rw [Multiset.map_id]
  have hmap : U.val.map normalize = U.val.map id :=
    Multiset.map_congr rfl (fun p hp =>
      (normalize_eq_self_iff_monic (factor_props hm hp).1.ne_zero).2 (factor_props hm hp).2)
  rw [rowFactors,hD, normalizedFactors_prod_eq U.val (fun p hp => (factor_props hm hp).1),
      hmap,Multiset.map_id]
  simp [U]

set_option maxHeartbeats 650000 in
theorem den_assign_bound (D : K[X]) (T : Finset (Fin 4 → K[X]))
    (hD : ∀ A ∈ T, actualD A = D) (hm : ∀ A ∈ T, ∀ i, (A i).Monic)
    (hs : ∀ A ∈ T, ∀ i, Squarefree (A i)) :
    T.card ≤ 16^(rowFactors D).card := by
  classical
  let F (A : Fin 4 → K[X]) (i : Fin 4) :=
    (rowFactors (A i)).subtype (· ∈ rowFactors D)
  have sub (A) (h : A ∈ T) (i) : rowFactors (A i) ⊆ rowFactors D := by
    rw [← hD A h, factors_actualD A (hm A h)]
    exact fun p hp => mem_biUnion.mpr ⟨i,mem_univ _,hp⟩
  have recov (A) (h : A ∈ T) (i) : (∏ p ∈ F A i, (p : K[X])) = A i :=
    (Finset.prod_subtype_of_mem id (sub A h i)).trans (prod_rowFactors _ (hm A h i) (hs A h i))
  have inj : (T : Set (Fin 4 → K[X])).InjOn F := by
    intro A hA B hB eq
    funext i
    simpa only [← recov A hA i, ← recov B hB i] using
      congrArg (fun v : Finset ↥(rowFactors D) => ∏ p ∈ v, (p : K[X])) (congrFun eq i)
  calc
    T.card ≤ (T.image F).card := (Finset.card_image_of_injOn inj).symm.le
    _ ≤ 16^(rowFactors D).card := by simpa using assignment_count (T.image F)

set_option maxHeartbeats 650000 in
theorem den_roots_cap (A : Fin 4 → K[X]) (m : ℕ)
    (h : ∀ i, (rowFactors (A i)).card ≤ m) :
    (allFactors A).card ≤ 4*m := by
  simpa [allFactors] using Finset.card_biUnion_le_card_mul (univ : Finset (Fin 4))
    (fun i => rowFactors (A i)) m (fun i _ => h i)

end DswFourthDiagonal
end
end
section
-- Conjectures.Goldbach.DswFourthAllZeros
open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators Polynomial
noncomputable section
namespace DswFourthDiagonal
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]



theorem all_zero_count {a H : ℕ} (hha : H ≤ a) (ds : Multiset ℕ) (neg : Fin 4 → Bool)
    (T : Finset (Fin 4 → K[X])) (S : (Fin 4 → K[X]) → Finset (Fin 4 → K[X]))
    (ha : ∀ A ∈ T, ∀ i, A i ∈ Mi.M K a)
    (hs : ∀ A ∈ T, ∀ i, Squarefree (A i))
    (hds : ∀ A ∈ T, ∀ i, (normalizedFactors (A i)).map Polynomial.natDegree = ds)
    (hb : ∀ A ∈ T, ∀ t ∈ S A, ∀ i, t i ∈ Mi.V K H)
    (hp : ∀ A ∈ T, ∀ t ∈ S A, ∀ i, IsCoprime (A i) (t i))
    (hz : ∀ A ∈ T, ∀ t ∈ S A, (∑ i, (if neg i then -(actualD A / A i) else
        actualD A / A i) * t i) = 0) :
    (∑ A ∈ T, (S A).card) ≤ (2*(a+H)+1) * 16^(4*ds.card) * (Fintype.card K)^(2*(a+H)) := by
  classical
  let q := Fintype.card K
  let B := 2*(a+H)
  let m := 4*ds.card
  have hf (A) (h : A ∈ T) : q^(actualD A).natDegree * (S A).card ≤ q^B :=
    frozen_zero_fiber A (ha A h) (hs A h) hha neg (S A) (hb A h) (hp A h) (hz A h)
  let NN := T.filter (fun A => (S A).Nonempty)
  have re : (∑ A ∈ NN, (S A).card) = ∑ A ∈ T, (S A).card := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro A hT hn
    rw [Finset.card_eq_zero]
    by_contra! he
    exact hn (mem_filter.mpr ⟨hT, he⟩)
  rw [← re]
  have hdegree (A) (h : A ∈ NN) : (actualD A).natDegree ≤ B := by
    have h0 := mem_filter.mp h
    apply (Nat.pow_le_pow_iff_right (show 1 < q from Fintype.one_lt_card)).mp
    exact (Nat.le_mul_of_pos_right _ (Finset.card_pos.mpr h0.2)).trans (hf A h0.1)
  have hsum := Finset.sum_fiberwise_of_maps_to (fun A (h : A ∈ NN) =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hdegree A h))) (fun A => (S A).card)
  rw [← hsum]
  have hm (A) (h : A ∈ T) : ∀ i, (A i).Monic := fun i => (Mi.miff.mp (ha A h i)).1
  have hmon (A) (h : A ∈ T) : (actualD A).Monic :=
    monic_prod_of_monic _ _ (fun p hp => (factor_props (hm A h) hp).2)
  have hroots (A) (hA : A ∈ T) : (allFactors A).card ≤ m := by
    apply den_roots_cap
    intro i
    have hn := (squarefree_iff_nodup_normalizedFactors (hm A hA i).ne_zero).mp (hs A hA i)
    rw [rowFactors, Multiset.toFinset_card_of_nodup hn, ← hds A hA i,Multiset.card_map]
  change _ ≤ (B+1)*16^m*q^B
  calc
    _ ≤ ∑ _d ∈ Finset.range (B+1), 16^m*q^B := by
      apply Finset.sum_le_sum
      intro d _
      let U := NN.filter fun A => (actualD A).natDegree = d
      have hT (A) (hA : A ∈ U) : A ∈ T := (mem_filter.mp (mem_filter.mp hA).1).1
      have hmaps (A) (hA : A ∈ U) : actualD A ∈ Mi.M K d :=
        Mi.miff.mpr ⟨hmon A (hT A hA), (mem_filter.mp hA).2⟩
      change (∑ A ∈ U, (S A).card) ≤ _
      rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun A => (S A).card)]
      apply Nat.le_of_mul_le_mul_left (c := q^d)
      · rw [Finset.mul_sum]
        calc
          _ ≤ ∑ _D ∈ Mi.M K d, 16^m*q^B := by
            apply Finset.sum_le_sum
            intro D hM
            let F := U.filter fun A => actualD A = D
            change q^d * (∑ A ∈ F, (S A).card) ≤ _
            have hc : F.card ≤ 16^m := by
              rcases F.eq_empty_or_nonempty with h|⟨v,hv⟩
              · simp [h]
              have sub (A) (h : A ∈ F) := hT A (mem_filter.mp h).1
              have eqD (A) (h : A ∈ F) : actualD A = D := (mem_filter.mp h).2
              apply (den_assign_bound D F eqD (fun A h => hm A (sub A h)) (fun A h => hs A (sub A h))).trans
              apply Nat.pow_le_pow_right (by decide)
              rw [← eqD v hv,factors_actualD v (hm v (sub v hv))]
              exact hroots v (sub v hv)
            rw [Finset.mul_sum]
            calc
              _ ≤ ∑ _A ∈ F, q^B := by
                apply Finset.sum_le_sum
                intro A h
                have hu := (mem_filter.mp h).1
                simpa only [(mem_filter.mp hu).2] using hf A (hT A hu)
              _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ hc
          _ = _ := by simp [Mi.cardM,q]
      · exact pow_pos (show 0 < q from Fintype.card_pos) d
    _ = _ := by simp [mul_assoc]
end DswFourthDiagonal
end
end
section
-- Conjectures.Goldbach.DswFourthTrueTuples
open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators Polynomial
noncomputable section
namespace DswFourthDiagonal
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]



theorem prod_zero_to_lcm (A t : Fin 4 → K[X]) (hm : ∀ i, (A i).Monic)
    (hs : ∀ i, Squarefree (A i))
    (hz : (∑ i, (if i.val < 2 then t i else -t i) * ∏ k ∈ univ.erase i, A k) = 0) :
    (∑ i, (if decide (¬ i.val < 2) then -(actualD A/A i) else actualD A/A i) * t i) = 0 := by
  classical
  let V := ∏ i, A i
  let D := actualD A
  have hv : V ≠ 0 := (monic_prod_of_monic _ _ (fun i _ => hm i)).ne_zero
  have hd (i : Fin 4) : A i ∣ D := by
    rw [← prod_rowFactors _ (hm i) (hs i)]
    apply Finset.prod_dvd_prod_of_subset
    exact fun p hp => mem_biUnion.mpr ⟨i,mem_univ _,hp⟩
  have key (i : Fin 4) : V*(D/A i) = D*(∏ k ∈ univ.erase i, A k) := by
    have h1 := EuclideanDomain.mul_div_cancel' (hm i).ne_zero (hd i)
    have h2 : (∏ k ∈ univ.erase i, A k)*A i=V := prod_erase_mul _ _ (mem_univ i)
    calc V*(D/A i) = (∏ k ∈ univ.erase i, A k)*(A i*(D/A i)) := by rw [←h2];ring
         _ = _ := by rw [h1];ring
  apply (mul_left_cancel₀ hv)
  rw [mul_zero,Finset.mul_sum,← mul_zero D,← hz, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val < 2 <;> simp [hi]
  all_goals first | linear_combination t i * key i | linear_combination -(t i) * key i

theorem true_zero_tuples {a H : ℕ} (hha : H ≤ a) (ds : Multiset ℕ)
    (Z : Finset (Fin 4 → K[X] × K[X]))
    (ha : ∀ x ∈ Z, ∀ i, (x i).1 ∈ Mi.M K a) (hs : ∀ x ∈ Z, ∀ i, Squarefree (x i).1)
    (hds : ∀ x ∈ Z, ∀ i, (normalizedFactors (x i).1).map Polynomial.natDegree = ds)
    (hb : ∀ x ∈ Z, ∀ i, (x i).2 ∈ Mi.V K H)
    (hp : ∀ x ∈ Z, ∀ i, IsCoprime (x i).1 (x i).2)
    (hz : ∀ x ∈ Z, (∑ i, (if i.val < 2 then (x i).2 else -(x i).2) *
      ∏ k ∈ univ.erase i, (x k).1) = 0) :
    Z.card ≤ (2*(a+H)+1)*16^(4*ds.card)*(Fintype.card K)^(2*(a+H)) := by
  classical
  let A (x : Fin 4 → K[X] × K[X]) := fun i => (x i).1
  let t (x : Fin 4 → K[X] × K[X]) := fun i => (x i).2
  let T := Z.image A
  let U (r : Fin 4 → K[X]) := Z.filter fun x => A x = r
  let S (r : Fin 4 → K[X]) := (U r).image t
  have rep (r) (v) (hv : v ∈ S r) : ∃ x ∈ Z, A x=r ∧ t x=v := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,rfl⟩
  have eq (r) : (S r).card = (U r).card := by
    apply card_image_of_injOn
    intro x hx y hy hxy
    have hA := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    funext i
    exact Prod.ext (congrFun hA i) (congrFun hxy i)
  rw [Finset.card_eq_sum_card_image A Z]
  change (∑ r ∈ T, (U r).card) ≤ _
  simp_rw [← eq]
  apply all_zero_count hha ds (fun i => decide (¬i.val<2)) T S
  · intro r hr; obtain ⟨x,hx,rfl⟩ := mem_image.mp hr; exact ha x hx
  · intro r hr; obtain ⟨x,hx,rfl⟩ := mem_image.mp hr; exact hs x hx
  · intro r hr; obtain ⟨x,hx,rfl⟩ := mem_image.mp hr; exact hds x hx
  · intro r _ v hv; obtain ⟨x,hx,rfl,rfl⟩ := rep r v hv; exact hb x hx
  · intro r _ v hv; obtain ⟨x,hx,rfl,rfl⟩ := rep r v hv; exact hp x hx
  · intro r _ v hv; obtain ⟨x,hx,rfl,rfl⟩ := rep r v hv
    exact prod_zero_to_lcm _ _ (fun i => (Mi.miff.mp (ha x hx i)).1) (hs x hx) (hz x hx)
end DswFourthDiagonal
end
end
section
-- Conjectures.Goldbach.DswFourthZeroWeight
open Finset Polynomial UniqueFactorizationMonoid
open scoped BigOperators Polynomial Classical
noncomputable section
namespace DswFourthDiagonal
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]



set_option maxHeartbeats 650000 in
theorem kernel_abs (ψ : K → ℂ) (hn : ∀ x, ‖ψ x‖=1) (r : ℕ) (D z : K[X]) :
    ‖∑ c ∈ (Mi.M K r).filter (fun c => IsCoprime c D),
      ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), Mi.E ψ c (w*z)‖ ≤
    (Fintype.card K:ℝ)^r * (Fintype.card K:ℝ)^r := by
  classical
  let q : ℝ := Fintype.card K
  have hq : 0≤q := by dsimp [q]; positivity
  have a (c : K[X]) : ‖∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), Mi.E ψ c (w*z)‖ ≤ q^r := by
    calc
      _ ≤ ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), ‖Mi.E ψ c (w*z)‖ := norm_sum_le _ _
      _ = (((Mi.V K r).filter (fun w => IsCoprime w c)).card:ℝ) := by simp [Mi.E,hn]
      _ ≤ ((Mi.V K r).card:ℝ) := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
      _ = q^r := by simp [Mi.cardV,q]
  calc
    _ ≤ ∑ c ∈ (Mi.M K r).filter (fun c => IsCoprime c D),
        ‖∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), Mi.E ψ c (w*z)‖ := norm_sum_le _ _
    _ ≤ ∑ _c ∈ (Mi.M K r).filter (fun c => IsCoprime c D), q^r := sum_le_sum (fun c _ => a c)
    _ ≤ ((Mi.M K r).card:ℝ)*q^r := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (pow_nonneg hq _)
    _ = _ := by simp [Mi.cardM,q]



set_option maxHeartbeats 650000 in
theorem weighted_zero_terminal {a H r j : ℕ} (hha : H ≤ a) (ds : Multiset ℕ)
    (ψ : K→ℂ) (hn : ∀ x, ‖ψ x‖=1)
    (Z : Finset (Fin 4 → K[X] × K[X])) (W : (Fin 4 → K[X] × K[X]) → ℂ)
    (hW : ∀ x ∈ Z, ‖W x‖≤1)
    (ha : ∀ x ∈ Z, ∀ i, (x i).1 ∈ Mi.M K a) (hs : ∀ x ∈ Z, ∀ i, Squarefree (x i).1)
    (hds : ∀ x ∈ Z, ∀ i, (normalizedFactors (x i).1).map Polynomial.natDegree = ds)
    (hb : ∀ x ∈ Z, ∀ i, (x i).2 ∈ Mi.V K H)
    (hp : ∀ x ∈ Z, ∀ i, IsCoprime (x i).1 (x i).2)
    (hz : ∀ x ∈ Z, (∑ i, (if i.val < 2 then (x i).2 else -(x i).2) *
      ∏ k ∈ univ.erase i, (x k).1) = 0) :
    let q : ℝ := Fintype.card K
    ‖∑ x ∈ Z, W x * (∑ c ∈ (Mi.M K r).filter (fun c => IsCoprime c (∏ i, (x i).1)),
      ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), Mi.E ψ c (w*(0:K[X])))‖ *
      q^j / q^(4*(a+H)+r+j) ≤ (((2*(a+H)+1)*16^(4*ds.card):ℕ):ℝ) * q^r / q^(2*(a+H)) := by
  classical
  let q : ℝ := Fintype.card K
  let L := 2*(a+H)
  let C := ((L+1)*16^(4*ds.card):ℕ)
  have hq : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  let k (x : Fin 4 → K[X] × K[X]) := ∑ c ∈ (Mi.M K r).filter (fun c => IsCoprime c (∏ i, (x i).1)),
      ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), Mi.E ψ c (w*(0:K[X]))
  have bound := true_zero_tuples hha ds Z ha hs hds hb hp hz
  have hcard : (Z.card:ℝ) ≤ (C:ℝ)*q^L := by dsimp [C,L,q];exact_mod_cast bound
  have sumle : ‖∑ x ∈ Z, W x*k x‖ ≤ (C:ℝ)*q^L*(q^r*q^r) := by
    calc
      _ ≤ ∑ x ∈ Z, ‖W x*k x‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ Z, q^r*q^r := by
        apply Finset.sum_le_sum
        intro x hx
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hW x hx)).trans (kernel_abs ψ hn r _ 0)
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; gcongr
  change ‖∑ x ∈ Z, W x*k x‖ * q^j / q^(4*(a+H)+r+j) ≤ (C:ℝ)*q^r/q^L
  calc
    _ ≤ ((C:ℝ)*q^L*(q^r*q^r))*q^j/q^(4*(a+H)+r+j) := by gcongr
    _ = _ := by
      rw [show 4*(a+H)+r+j=L+L+r+j by dsimp[L]; omega]
      simp only [pow_add]
      field_simp
end DswFourthDiagonal
end
end
