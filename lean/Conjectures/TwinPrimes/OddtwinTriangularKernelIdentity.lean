import Mathlib

open Finset
namespace TpGrid
noncomputable section
open scoped Classical

lemma triang (I : Finset ℕ) (f : ℕ → ℕ → ℝ) (hs : ∀ a b, f a b = f b a) :
    (∑ p ∈ (I ×ˢ I).filter (fun p => p.2 ≤ p.1),
      (if p.1=p.2 then (1:ℝ) else 2)*f p.1 p.2) = ∑ i ∈ I, ∑ j ∈ I, f i j := by
  rw [sum_filter,sum_product]
  have h : (∑ i ∈ I, ∑ j ∈ I, if i < j then f i j else 0) =
      ∑ i ∈ I, ∑ j ∈ I, if j < i then f i j else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]
  calc
    _ = (∑ i ∈ I, ∑ j ∈ I, if j ≤ i then f i j else 0) +
         ∑ i ∈ I, ∑ j ∈ I, if j < i then f i j else 0 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with h | h | h
      · simp [h.not_ge,h.not_gt]
      · simp [h]
      · simp [h.le,h,h.ne',two_mul]
    _ = _ := by
      rw [← h,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : j ≤ i
      · simp [h,not_lt.mpr h]
      · simp [h,not_le.mp h]

def I := Finset.Ico 2400 3420
def band (i : ℕ) := Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
lemma slice (t z : ℝ) :
    (if t ∈ Set.Ico (1/3:ℝ) (19/40) then z else 0) =
      ∑ i ∈ I, if t ∈ band i then z else 0 := by
  by_cases h : t ∈ Set.Ico (1/3:ℝ) (19/40)
  · rw [if_pos h]
    obtain ⟨ha,hb⟩ := h
    let k := ⌊7200*t⌋₊
    have hk : (k:ℝ) ≤ 7200*t := Nat.floor_le (by linarith)
    have hk' : 7200*t < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have hit : ∀ i : ℕ, t ∈ band i ↔ k = i := by
      intro i
      refine ⟨fun ⟨u,v⟩ => ?_,fun e => by subst i; constructor <;> linarith⟩
      have h₁ : k < i+1 := by exact_mod_cast (show (k:ℝ) < i+1 by linarith)
      have h₂ : i < k+1 := by exact_mod_cast (show (i:ℝ) < k+1 by linarith)
      omega
    have he : k ∈ I := mem_Ico.mpr ⟨by
      have : 2399 < k := by exact_mod_cast (show 2399 < (k:ℝ) by linarith)
      omega, by exact_mod_cast (show (k:ℝ) < 3420 by linarith)⟩
    simp [hit,he]
  · rw [if_neg h]
    symm
    refine sum_eq_zero fun i hi => if_neg fun ⟨hp,hq⟩ => h ?_
    obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
    have hn : (2400:ℝ) ≤ i := by exact_mod_cast hi
    have hm : (i:ℝ)+1 ≤ 3420 := by exact_mod_cast (show i+1 ≤ 3420 from hi')
    constructor <;> linarith
end
end TpGrid
open Finset
namespace TpGrid
lemma total {V : Type} (D : V → V → ℝ)
    (sy : ∀ a b, D a b = D b a)
    (go : ∀ (x : V) (f : ℕ → V) (y : V),
      ((∀ t : V, D x t = ∑ i ∈ I, D (f i) t)) → D y x = ∑ i ∈ I, D y (f i))
    (t b o : ℕ → V) (T B O : V) (k : ℝ) (s : ℕ → ℝ)
    (ht : ∀ y, D T y = ∑ i ∈ I, D (t i) y)
    (hb : ∀ y, D B y = ∑ i ∈ I, D (b i) y)
    (ho : ∀ y, D O y = ∑ i ∈ I, D (o i) y) :
    D T T - (∑ p ∈ (I ×ˢ I).filter (fun p => p.2 ≤ p.1),
      (if p.1=p.2 then (1:ℝ) else 2) *
      (D (t p.1) (t p.2) - s p.1 * D (o p.1) (b p.2) -
       s p.2 * D (b p.1) (o p.2) - k * D (o p.1) (o p.2))) =
    k * D O O + 2 * ∑ i ∈ I, s i * D (o i) B := by
  let g (i j : ℕ) := s i * D (o i) (b j)
  let f (i j : ℕ) := D (t i) (t j) - g i j - g j i - k * D (o i) (o j)
  have sym i j : f i j = f j i := by
    unfold f
    rw [sy (t i) (t j),sy (o i) (o j)]
    ring
  simp_rw [show ∀ i j, D (b i) (o j) = D (o j) (b i) from fun _ _ => sy _ _]
  change D T T - (∑ p ∈ (I ×ˢ I).filter (fun p => p.2 ≤ p.1),
    (if p.1=p.2 then (1:ℝ) else 2) * f p.1 p.2) = _
  rw [triang _ f sym, ht, ho]
  simp_rw [fun i => go _ _ (t i) ht,fun i => go _ _ (o i) ho,
    fun i => go _ _ (o i) hb,mul_sum]
  have hh : (∑ i ∈ I, ∑ j ∈ I, g j i) = ∑ i ∈ I, ∑ j ∈ I, g i j := sum_comm
  simp only [f,sum_sub_distrib,hh]
  unfold g
  simp only [← mul_sum]
  ring
end TpGrid
namespace TpGrid
noncomputable def bigBand : Set ℝ := Set.Ico (1/3:ℝ) (19/40)
open scoped Classical
lemma sliceAux (t z : ℝ) :
    (if t ∈ bigBand then z else 0) = ∑ i ∈ I, if t ∈ band i then z else 0 := by
  rw [← slice]
  by_cases ht : t ∈ bigBand
  · exact (if_pos ht).trans (if_pos (show t ∈ Set.Ico (1/3:ℝ) (19/40) from ht)).symm
  · exact (if_neg ht).trans (if_neg (show t ∉ Set.Ico (1/3:ℝ) (19/40) from ht)).symm
end TpGrid
open Finset TpGrid
set_option maxHeartbeats 400000 in
theorem Conjectures.TwinPrimes.OddtwinTriangularKernelIdentity : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let Z := fun (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := (∑ a ∈ S, wt n m a)
        if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0
    let Zc := fun (n : ℕ) (c : ℝ) (I : Set ℝ) => Z n I (fun t => t-c)
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let M : Set ℝ := Set.Ico (1/3) (19/40)
    let box := fun i : ℕ => Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
    let grid := ((Finset.Ico 2400 3420) ×ˢ (Finset.Ico 2400 3420)).filter (fun p : ℕ × ℕ => p.2 ≤ p.1)
    let flat := fun (n : ℕ) => Z n M (fun _ => 1)
    let adj := fun (step : ℕ → ℝ) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      2 * ∑ i ∈ Finset.Ico 2400 3420, step i *
        D κ n s h (Z n (box i) (fun _ => 1)) (Zc n (1/3) M)
    ∀ c k : ℝ, ∀ step : ℕ → ℝ,
    let S := fun (T : Finset (ℕ × ℕ)) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      ∑ x ∈ T,
        let i := x.1
        let j := x.2
        let pair := fun (f g : ℝ → ℝ) => D κ n s h (Z n (box i) f) (Z n (box j) g)
        let t := fun x : ℝ => x-c
        let b := fun x : ℝ => x-1/3
        let o := fun _ : ℝ => (1:ℝ)
        (if i=j then (1:ℝ) else 2) *
          (pair t t - step i * pair o b - step j * pair b o - k * pair o o)
    ∀ (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F),
      D κ n s h (Zc n c M) (Zc n c M) - S grid κ n s h =
      k * D κ n s h (flat n) (flat n) + adj step κ n s h) := by
  classical
  intro F _ _ q sing enc labels wt Z Zc y typ emp model dir D M box grid flat adj c k step S κ n s h
  let E := emp κ n s h
  let P := model κ n
  let R := D κ n s h
  have sym (x y) : R x y = R y x := by
    change (_ + _)/2 = (_ + _)/2
    rw [add_comm]
  have ex (f : ℝ → ℝ) (m : Multiset ℕ) :
      Z n M f m = ∑ i ∈ I, Z n (box i) f m := by
    unfold Z
    rw [sum_comm (s := I)]
    refine sum_congr rfl fun U _ => ?_
    let t := ∑ a ∈ U, wt n m a
    exact TpGrid.sliceAux t ((if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Uᶜ.card)
  have lin (f : ℝ → ℝ) (g : Multiset ℕ → ℝ) :
      R (Z n M f) g = ∑ i ∈ I, R (Z n (box i) f) g := by
    let X := Z n M f
    let Xs := fun i => Z n (box i) f
    have hx (m : Multiset ℕ) : X m = ∑ i ∈ I, Xs i m := ex f m
    change R X g = ∑ i ∈ I, R (Xs i) g
    clear_value X Xs
    clear ex
    generalize TpGrid.I = T at hx ⊢
    have h₁ : E X g = ∑ i ∈ T, E (Xs i) g := by
      unfold E emp
      rw [← mul_sum, sum_comm (s := T)]
      refine congrArg (fun x : ℝ => _ * x) ?_
      refine sum_congr rfl fun p _ => ?_
      dsimp only
      split <;> rename_i hi <;> simp only [hi, if_true, if_false,hx,sum_mul,sum_const_zero,not_false_eq_true]
    have h₂ : E g X = ∑ i ∈ T, E g (Xs i) := by
      unfold E emp
      rw [← mul_sum, sum_comm (s := T)]
      refine congrArg (fun x : ℝ => _ * x) ?_
      refine sum_congr rfl fun p _ => ?_
      dsimp only
      split <;> rename_i hi <;> simp only [hi, if_true, if_false,hx,mul_sum,sum_const_zero,not_false_eq_true]
    have h₃ : P X = ∑ i ∈ T, P (Xs i) := by
      unfold P model
      rw [sum_comm (s := T)]
      exact sum_congr rfl fun p _ => by rw [hx, mul_sum]
    change (E X g - P X * P g + (E g X - P g * P X))/2 =
      ∑ i ∈ T, (E (Xs i) g - P (Xs i) * P g + (E g (Xs i) - P g * P (Xs i)))/2
    rw [h₁,h₂,h₃,sum_mul,mul_sum,← sum_div,sum_add_distrib,sum_sub_distrib,sum_sub_distrib]
  have rev (x) (f : ℕ → Multiset ℕ → ℝ) (y) (h : ∀ t, R x t = ∑ i ∈ I, R (f i) t) :
      R y x = ∑ i ∈ I, R y (f i) := by
    rw [sym,h]
    exact sum_congr rfl fun _ _ => sym _ _
  exact total R sym rev (fun i => Zc n c (box i)) (fun i => Zc n (1/3) (box i))
    (fun i => Z n (box i) (fun _ => 1)) (Zc n c M) (Zc n (1/3) M) (flat n)
    k step (lin (fun x => x-c)) (lin (fun x => x-1/3)) (lin (fun _ => 1))
