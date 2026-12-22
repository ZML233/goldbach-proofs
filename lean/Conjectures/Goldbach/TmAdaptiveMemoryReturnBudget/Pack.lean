import Conjectures.Goldbach.TmAdaptiveMemoryReturnBudget.Cross
import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Choose
open Finset
namespace Adaptive

theorem packing {n k h : ℕ} (hk : 2 ≤ k)
    (S : Fin n → Finset ℤ) (v : Fin n → ℤ → Bool)
    (a : Fin n → Fin k × Fin h) (w : Fin n → List (Fin k))
    (pre : ∀ i j, i ≠ j → a i = a j →
      (∀ x, x ∈ S i → x ∈ S j → v i x = v j x) →
      ¬ ∃ tail : List (Fin k), w j = w i ++ tail) :
    ∑ i, (1 / (2:ℝ)) ^ (S i).card * (1 / (k:ℝ)) ^ (w i).length ≤ (k:ℝ) * h := by
  classical
  letI : NeZero k := ⟨by omega⟩
  let U := univ.biUnion S
  have sub (i : Fin n) : S i ⊆ U := fun x hx => mem_biUnion.mpr ⟨i,mem_univ i,hx⟩
  let X := (i : Fin n) × (↥(U \ S i) → Bool)
  let key : X → (Fin k × Fin h) × (↥U → Bool) := fun p =>
    (a p.1, fun x => if h : x.val ∈ S p.1 then v p.1 x.val else p.2 ⟨x.val,mem_sdiff.mpr ⟨x.property,h⟩⟩)
  let word : X → List (Fin k) := fun p => w p.1
  have uniq (p q : X) (he : key p = key q) (hp : ∃ t, word q = word p ++ t) : p = q := by
    rcases p with ⟨i,f⟩
    rcases q with ⟨j,g⟩
    have h1 : a i = a j := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    have hij : i = j := by
      by_contra hne
      apply pre i j hne h1 _ hp
      intro x hi hj
      simpa only [key,dite_eq_left hi,dite_eq_left hj] using congrFun h2 ⟨x,sub i hi⟩
    subst j
    have hfg : f = g := by
      funext x
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp x.property
      simpa only [key,dite_eq_right hx'] using congrFun h2 ⟨x.val,hx⟩
    rw [hfg]
  have fiber (z : (Fin k × Fin h) × (↥U → Bool)) :
      ∑ p ∈ univ.filter (fun p => key p = z), (1 / (k:ℝ)) ^ (word p).length ≤ 1 := by
    let F := univ.filter (fun p => key p = z)
    have eqkey (p q : X) (hp : p ∈ F) (hq : q ∈ F) : key p = key q :=
      (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    have inj : Set.InjOn word F :=
      fun p hp q hq he => uniq p q (eqkey p q hp hq) ⟨[],by simp [he]⟩
    have pf : InformationTheory.IsPrefixFree ((F.image word : Finset _) : Set (List (Fin k))) := by
      intro x hx y hy hh
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
      obtain ⟨t,ht⟩ := hh
      exact congrArg word (uniq p q (eqkey p q hp hq) ⟨t,ht.symm⟩)
    have h := pf.finsetSum_one_div_card_pow_length_le_one
    rw [sum_image inj] at h
    simpa only [Fintype.card_fin] using h
  have hl := sum_le_sum (s:=univ) (fun z _ => fiber z)
  rw [sum_fiberwise_of_maps_to (g:=key) (fun p _ => mem_univ _) (fun p => (1 / (k:ℝ)) ^ (word p).length)] at hl
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_bool, Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hl
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^U.card by positivity)
  refine le_trans (le_of_eq ?_) hl
  rw [sum_mul]
  unfold word
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hz : U.card = (S i).card + (U \ S i).card := by
    rw [card_sdiff_of_subset (sub i)]
    have := card_le_card (sub i)
    omega
  rw [hz,pow_add,div_pow,one_pow]
  field_simp
end Adaptive
