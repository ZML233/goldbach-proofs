import Conjectures.TwinPrimes.OddtwinLowUnsignedFourSquare
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Squarefree.Basic
import Conjectures.TwinPrimes.OddtwinLowWeightedParityModel

section
open Finset Polynomial
open scoped Classical
noncomputable section
namespace MCell

variable {F : Type} [Field F] [Fintype F]

def sing (h : Polynomial F) := ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
  if π.val ∣ h then (1 - ((Fintype.card F:ℝ) ^ π.val.natDegree)⁻¹)⁻¹
  else 1 - (((Fintype.card F:ℝ) ^ π.val.natDegree) - 1)⁻¹ ^ 2

def enc (n : ℕ) (x : Fin n → F) := Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)

def good (n : ℕ) (s : Fˣ) (h : Polynomial F) :=
  h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n

def labels (m : Multiset ℕ) := m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)

def wt (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) := (x.1.1:ℝ) / n

def y (κ : ℝ) (n : ℕ) := min ⌊κ * n⌋₊ (n-1)

def typ (X : Polynomial F) := (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree

def emp (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) :=
  (n:ℝ)^2 / ((Fintype.card F:ℝ)^n * sing h) * ∑ x : Fin n → F,
    let X := enc n x
    let Y := Polynomial.C (s:F)*X+h
    if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
        (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
    then f (typ X) * g (typ Y) else 0

def vanish (H : ℝ → ℕ → Fˣ → Polynomial F → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
    ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε

def model (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) :=
  ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
    ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
      ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts

def dir (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) :=
  emp κ n s h f g - model κ n f * model κ n g

def D (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) :=
  (dir κ n s h f g + dir κ n s h g f)/2

end MCell
end
end

section
open Finset Filter MCell TPLowSq
open scoped Classical
namespace LCmp
noncomputable section
def rough (y : ℕ) (m : Multiset ℕ) : ℝ := if ∀ i ∈ m, y < i then 1 else 0
def S (y n : ℕ) := ∑ p : Nat.Partition n, weight p.parts * rough y p.parts
lemma cons (y j : ℕ) (m : Multiset ℕ) :
    rough y (j ::ₘ m) = if y < j then rough y m else 0 := by
  by_cases hj : y < j <;> simp [rough, hj, Multiset.mem_cons, or_imp, forall_and]
lemma recS (y n : ℕ) :
    (n:ℝ)* S y n = ∑ j ∈ range (n-y), S y j := by
  classical
  have e : (n:ℝ) * S y n = ∑ j ∈ Icc 1 n, ∑ q : Nat.Partition (n-j),
      weight q.parts * rough y (j ::ₘ q.parts) := by
    rw [← remove_one n (fun j m => rough y (j ::ₘ m))]
    unfold S
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    have hw : ∑ j ∈ p.parts.toFinset, (p.parts.count j:ℝ) * j = n := by
      have he := sum_multiset_map_count p.parts id
      simp only [Multiset.map_id',id_eq,p.parts_sum,smul_eq_mul] at he
      exact_mod_cast he.symm
    conv => lhs; rw [← hw, sum_mul]
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [Multiset.cons_erase (Multiset.mem_toFinset.mp hj)]
    ring
  rw [e]
  have e' (j : ℕ) : (∑ q : Nat.Partition (n-j),
      weight q.parts * rough y (j ::ₘ q.parts)) = if y < j then S y (n-j) else 0 := by
    by_cases h : y < j <;> simp [cons,h,S]
  simp_rw [e']
  rw [← sum_filter]

  apply sum_bij (fun j _ => n-j)
  · intro i hi
    simp only [mem_filter,mem_Icc,mem_range] at *
    omega
  · intro i hi j hj he
    simp only [mem_filter,mem_Icc] at *
    omega
  · intro i hi
    refine ⟨n-i,?_,by simp only [mem_range] at hi;omega⟩
    simp only [mem_range,mem_filter,mem_Icc] at *
    omega
  · intro i _
    rfl

lemma bound (t n : ℕ) (hn : 0 < n) : S t n ≤ 1 / ((t:ℝ)+1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [← mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < n),recS]
    by_cases h : t < n
    · rw [← Nat.Ico_zero_eq_range,sum_eq_sum_Ico_succ_bot (by omega : 0 < n-t)]
      have u := sum_le_sum (s := Ico 1 (n-t)) (f := S t) (g := fun _ => 1/((t:ℝ)+1))
        (fun j hj => ih j (by simp only [mem_Ico] at hj; omega) (mem_Ico.mp hj).1)
      apply (add_le_add_right u _).trans
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show S t 0 = 1 by simp [S,weight,rough]]
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
      field_simp
      linarith
    · rw [Nat.sub_eq_zero_of_le (by omega : n ≤ t),range_zero,sum_empty]
      positivity

lemma model_bound {b : ℝ} (hb : 238/1000 ≤ b) (κ : ℝ) (n : ℕ) (hn : 0 < n)
    (f : Multiset ℕ → ℝ) (hf : ∀ m, f m = if m.card = 4 ∧ ∀ i ∈ m, b*(n:ℝ) ≤ (i:ℝ) then 1 else 0) :
    |model κ n f| ≤ 5 := by
  let t := n/5
  have ht : (t:ℝ)*5 ≤ n := by exact_mod_cast (show t*5 ≤ n by unfold t; omega)
  calc
    _ ≤ (n:ℝ) * S t n := by
      unfold model S
      rw [sum_filter,mul_sum]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro p _
      have hw := weight_nonneg p.parts
      change |if _ then (n:ℝ)*weight p.parts * f p.parts else 0| ≤ _
      rw [hf,rough]
      split_ifs <;> try positivity
      all_goals try simp only [mul_one,mul_zero,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hw), abs_zero]; first | exact le_rfl | positivity
      · exfalso
        rename_i h₁ h₂ h₃
        apply h₃
        intro j hj
        have hj' := h₂.2 j hj
        have hn' : (0:ℝ) < n := by positivity
        exact_mod_cast (show (t:ℝ) < j by nlinarith)
    _ ≤ (n:ℝ) * (1/((t:ℝ)+1)) := mul_le_mul_of_nonneg_left (bound t n hn) (by positivity)
    _ ≤ 5 := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      have h : (n:ℝ) < ((t:ℝ)+1)*5 := by exact_mod_cast (show n < (t+1)*5 by unfold t; omega)
      linarith

variable {F : Type} [Field F] [Fintype F]
lemma sgn (h : Polynomial F) : 0 ≤ sing h := by
  apply tprod_nonneg
  intro π
  have hp := π.property.2.natDegree_pos
  have hq : (2:ℝ) ≤ Fintype.card F := by exact_mod_cast (show 2 ≤ Fintype.card F from Fintype.one_lt_card)
  have hx : (2:ℝ) ≤ (Fintype.card F:ℝ)^π.val.natDegree := by
    exact hq.trans (by simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ Fintype.card F by linarith) hp)
  split
  · exact inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith)))
  · apply sub_nonneg.mpr
    exact pow_le_one₀ (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ (by linarith))

lemma emp_abs (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) :
    |emp κ n s h f g| ≤ emp κ n s h (fun m => |f m|) (fun m => |g m|) := by
  unfold emp
  have hs := sgn h
  rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ)^2 / ((Fintype.card F:ℝ)^n * sing h) by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x _
  dsimp only
  split <;> simp only [abs_mul,abs_zero,le_refl]

lemma combine {x z u v a b d ε : ℝ} (hx : |x| ≤ u) (hz : |z| ≤ v)
    (ha : |a| ≤ 5) (hd : |d| ≤ ε/10)
    (hu : |(u-a*b+(v-b*a))/2| ≤ ε/2) :
    |(x-a*d+(z-d*a))/2| ≤ a*b+ε := by
  have ht := abs_le.mp ((abs_mul a d).le.trans (mul_le_mul ha hd (abs_nonneg _) (by norm_num)))
  have hx' := abs_le.mp hx
  have hz' := abs_le.mp hz
  have hu' := le_trans (le_abs_self _) hu
  apply abs_le.mpr
  constructor <;> linarith

set_option maxHeartbeats 1000000 in
theorem comparison (hu : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    ∀ c : ℝ, 0 < c →
    ∀ b : ℝ, 238/1000 ≤ b → b < 1/4 →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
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
    let four := fun (n : ℕ) (m : Multiset ℕ) =>
      if m.card = 4 ∧ ∀ i ∈ m, b*(n:ℝ) ≤ (i:ℝ) then (1:ℝ) else 0
    let g := fun t : ℝ => min 1 (max (8/100-t) 0 / (56/1000))
    let alt := fun (n : ℕ) (m : Multiset ℕ) (V : Finset ↥(labels m)) =>
      ∑ S ∈ V.powerset, (-1:ℝ)^S.card * g (∑ x ∈ S, wt n m x)
    let W := fun (n : ℕ) (m : Multiset ℕ) (V : Finset ↥(labels m)) =>
      c * (alt n m V)^2 + ∑ x ∈ V, if wt n m x ≤ 24/1000
        then wt n m x * (alt n m (V.erase x))^2 else 0
    let pos := fun (n : ℕ) (m : Multiset ℕ) => W n m Finset.univ
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    vanish (fun κ n s h => D κ n s h (four n) (pos n)))) : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    ∀ c : ℝ, 0 < c →
    ∀ b : ℝ, 238/1000 ≤ b → b < 1/4 →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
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
    let four := fun (n : ℕ) (m : Multiset ℕ) =>
      if m.card = 4 ∧ ∀ i ∈ m, b*(n:ℝ) ≤ (i:ℝ) then (1:ℝ) else 0
    let g := fun t : ℝ => min 1 (max (8/100-t) 0 / (56/1000))
    let alt := fun (n : ℕ) (m : Multiset ℕ) (V : Finset ↥(labels m)) =>
      ∑ S ∈ V.powerset, (-1:ℝ)^S.card * g (∑ x ∈ S, wt n m x)
    let W := fun (n : ℕ) (m : Multiset ℕ) (V : Finset ↥(labels m)) =>
      c * (alt n m V)^2 + ∑ x ∈ V, if wt n m x ≤ 24/1000
        then wt n m x * (alt n m (V.erase x))^2 else 0
    let pos := fun (n : ℕ) (m : Multiset ℕ) => W n m Finset.univ
    let signed := fun (n : ℕ) (m : Multiset ℕ) => (-1:ℝ)^m.card * pos n m
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h →
        |D κ n s h (four n) (signed n)| ≤ model κ n (four n) * model κ n (pos n) + ε) := by
  classical
  intro F _ _ h2 c hc b hb hb' q sing enc good labels wt y typ emp model dir D four g alt W pos signed ε he
  obtain ⟨k,hk,hU⟩ := hu F h2 c hc b hb hb' (ε/2) (by positivity)
  obtain ⟨l,hl,hL⟩ := Conjectures.TwinPrimes.OddtwinLowWeightedParityModel c hc (ε/10) (by positivity)
  refine ⟨min k l,lt_min hk hl,?_⟩
  intro κ hκ hκ'
  filter_upwards [hU κ hκ (le_min_iff.mp hκ').1,hL κ hκ (le_min_iff.mp hκ').2,
    eventually_gt_atTop (0:ℕ)] with n hn hm hn'
  intro s h hg
  have hf : (fun m => |four n m|) = four n := by
    funext m
    unfold four
    split <;> simp
  have hp : (fun m => |signed n m|) = pos n := by
    funext m
    unfold signed
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    apply abs_of_nonneg
    unfold pos W
    apply add_nonneg (by positivity)
    apply sum_nonneg
    intro x _
    unfold wt
    split <;> positivity
  have e := emp_abs κ n s h (four n) (signed n)
  have e' := emp_abs κ n s h (signed n) (four n)
  rw [hf,hp] at e e'
  exact combine e e' (model_bound hb κ n hn' (four n) (fun _ => rfl))
    (show |model κ n (signed n)| ≤ ε/10 from hm)
    (show |(emp κ n s h (four n) (pos n)-model κ n (four n)*model κ n (pos n)+
      (emp κ n s h (pos n) (four n)-model κ n (pos n)*model κ n (four n)))/2| ≤ ε/2 from hn s h hg)
end
end LCmp
end

set_option maxHeartbeats 1200000 in
theorem Conjectures.TwinPrimes.OddtwinLowSquareComparison : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    ∀ c : ℝ, 0 < c →
    ∀ b : ℝ, 238/1000 ≤ b → b < 1/4 →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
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
    let four := fun (n : ℕ) (m : Multiset ℕ) =>
      if m.card = 4 ∧ ∀ i ∈ m, b*(n:ℝ) ≤ (i:ℝ) then (1:ℝ) else 0
    let g := fun t : ℝ => min 1 (max (8/100-t) 0 / (56/1000))
    let alt := fun (n : ℕ) (m : Multiset ℕ) (V : Finset ↥(labels m)) =>
      ∑ S ∈ V.powerset, (-1:ℝ)^S.card * g (∑ x ∈ S, wt n m x)
    let W := fun (n : ℕ) (m : Multiset ℕ) (V : Finset ↥(labels m)) =>
      c * (alt n m V)^2 + ∑ x ∈ V, if wt n m x ≤ 24/1000
        then wt n m x * (alt n m (V.erase x))^2 else 0
    let pos := fun (n : ℕ) (m : Multiset ℕ) => W n m Finset.univ
    let signed := fun (n : ℕ) (m : Multiset ℕ) => (-1:ℝ)^m.card * pos n m
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h →
        |D κ n s h (four n) (signed n)| ≤ model κ n (four n) * model κ n (pos n) + ε) := by
  exact LCmp.comparison Conjectures.TwinPrimes.OddtwinLowUnsignedFourSquare
