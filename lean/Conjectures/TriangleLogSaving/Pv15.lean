import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace PV
open Finset

def a (i : ℕ) : ℕ := [0,0,0,2,3,4,5,7,7,7,9,10,12,12,12].getD i 0
def b (i : ℕ) : ℕ := [0,0,0,2,3,5,5,5,7,8,9,10,12,12,12].getD i 0
def bump (m t : ℕ) : ℕ := if t = 0 ∨ t = m-1 then 0 else 1
def val (q : ℕ → ℕ) (m G i : ℕ) : ℕ := G*i + q (i/m) + bump m (i % m)
def top (m G : ℕ) := G*(15*m-1)+12
def idx (m k t : ℕ) := m*k+t
theorem block (q : ℕ → ℕ) (m G k t : ℕ) (ht : t < m) :
    val q m G (m*k+t) = G*(m*k+t) + q k + bump m t := by
  have hm : 0 < m := by omega
  simp [val, Nat.mul_add_div hm, Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht,
    Nat.mul_add_mod]
theorem reflect (k : ℕ) (hk : k < 15) : a k + b (14-k) = 12 := by
  interval_cases k <;> decide
end PV

namespace PV
open Finset

theorem countB (m G : ℕ) (hm : 100 ≤ m) :
    m-2 ≤ ((range (15*m)).filter fun i => ∃ j < 15*m, val b m G i + val b m G j = top m G).card := by
  let T := (Icc 1 (m-2)).image fun t => m*7+t
  have hc : T.card = m-2 := by
    unfold T
    rw [card_image_of_injective _ (fun x y hx => by omega), Nat.card_Icc]
    omega
  rw [← hc]
  apply card_le_card
  intro i hi
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
  obtain ⟨ht,ht'⟩ := mem_Icc.mp ht
  refine mem_filter.mpr ⟨mem_range.mpr (by omega), m*7+(m-1-t), by omega, ?_⟩
  rw [block _ _ _ _ _ (by omega), block _ _ _ _ _ (by omega)]
  have h1 : bump m t = 1 := ite_eq_right (by omega)
  have h2 : bump m (m-1-t) = 1 := ite_eq_right (by omega)
  have h3 : 15*m-1 = (m*7+t)+(m*7+(m-1-t)) := by omega
  unfold top
  rw [h1,h2,show b 7 = 5 by rfl,h3,Nat.mul_add G (m*7+t)]
  omega

theorem groupSum (m G : ℕ) (q : ℕ → ℕ) (hm : 100 ≤ m) :
    (∑ i ∈ range (15*m), val q m G i) =
      ∑ z ∈ range 15 ×ˢ range m, (G*(m*z.1+z.2) + bump m z.2 + q z.1) := by
  symm
  refine sum_bij (fun z _ => m*z.1+z.2) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨h1,h2⟩ := mem_product.mp hz
    have h : m*(z.1+1) ≤ m*15 := Nat.mul_le_mul_left m (mem_range.mp h1)
    rw [Nat.mul_add, Nat.mul_one] at h
    exact mem_range.mpr (by have := mem_range.mp h2; omega)
  · intro z hz y hy e
    have hz' := mem_range.mp (mem_product.mp hz).2
    have hy' := mem_range.mp (mem_product.mp hy).2
    have h := congrArg (fun t : ℕ => t/m) e
    simp only [Nat.mul_add_div (show 0 < m by omega), Nat.div_eq_of_lt hz',
      Nat.div_eq_of_lt hy', Nat.add_zero] at h
    exact Prod.ext h (by rw [h] at e; omega)
  · intro i hi
    have hi' := mem_range.mp hi
    have h : i/m < 15 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hi'
    refine ⟨(i/m,i % m),mem_product.mpr ⟨mem_range.mpr h,mem_range.mpr (Nat.mod_lt _ (by omega))⟩,?_⟩
    exact Nat.div_add_mod i m
  · intro z hz
    rw [block _ _ _ _ _ (mem_range.mp (mem_product.mp hz).2)]
    omega

theorem sumEq (m G : ℕ) (hm : 100 ≤ m) :
    (∑ i ∈ range (15*m), val a m G i) = ∑ i ∈ range (15*m), val b m G i := by
  rw [groupSum _ _ a hm, groupSum _ _ b hm]
  simp only [sum_add_distrib]
  congr 1
  have h : (∑ i ∈ range 15, a i) = ∑ i ∈ range 15, b i := by
    decide +kernel
  rw [sum_product,sum_product]
  simp only [sum_const,card_range,smul_eq_mul,← mul_sum,h]
end PV

namespace PV
open Finset

theorem countBound (m G : ℕ) (hm : 100 ≤ m) (hg : 30 ≤ G) :
    ((range (15*m)).filter fun i => ∃ j < 15*m,
      val a m G i + val a m G j = top m G).card ≤ 30 := by
  have hm' : 0 < m := by omega
  have ha (k : ℕ) (hk : k < 15) : a k ≤ 12 ∧ a k + a (14-k) ≠ 10 := by
    interval_cases k <;> decide
  have hdiv (i : ℕ) (hi : i < 15*m) : i/m < 15 :=
    (Nat.div_lt_iff_lt_mul hm').mpr hi
  have hb (t : ℕ) : bump m t ≤ 1 := by
    unfold bump
    split <;> omega
  let S := range 15 ×ˢ ({0,m-1} : Finset ℕ)
  have hc : (S.image (fun z => m*z.1+z.2)).card ≤ 30 := by
    refine card_image_le.trans ?_
    unfold S
    rw [card_product, card_range, card_insert_of_notMem (by simp; omega), card_singleton]
  refine le_trans (card_le_card ?_) hc
  intro i hi
  obtain ⟨hri, j, hj, he⟩ := mem_filter.mp hi
  have hi' := mem_range.mp hri
  have hk := hdiv i hi'
  have hl := hdiv j hj
  have eq : i+j = 15*m-1 := by
    have hai := (ha _ hk).1
    have haj := (ha _ hl).1
    have hbi := hb (i % m)
    have hbj := hb (j % m)
    unfold val top at he
    rcases lt_trichotomy (i+j) (15*m-1) with h|h|h
    · have hh := Nat.mul_le_mul_left G (show i+j+1 ≤ 15*m-1 from h)
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at hh
      omega
    · exact h
    · have hh := Nat.mul_le_mul_left G (show 15*m-1+1 ≤ i+j from h)
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at hh
      omega
  let k := i/m
  let t := i % m
  have ht : t < m := Nat.mod_lt _ hm'
  have hiq : m*k+t = i := Nat.div_add_mod i m
  have hjq : m*(14-k)+(m-1-t) = j := by
    have hh : m*k + m*(14-k) = 14*m := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (show k ≤ 14 from Nat.le_of_lt_succ hk), Nat.mul_comm]
    omega
  refine mem_image.mpr ⟨(k,t), mem_product.mpr ⟨mem_range.mpr hk,?_⟩,hiq⟩
  change t ∈ ({0,m-1} : Finset ℕ)
  simp only [mem_insert,mem_singleton]
  by_contra hn
  have hb1 : bump m t = 1 := by simp [bump,hn]
  have hb2 : bump m (m-1-t) = 1 := by unfold bump; split <;> omega
  have eq1 := block a m G k t ht
  have eq2 := block a m G (14-k) (m-1-t) (by omega)
  rw [hiq,hb1] at eq1
  rw [hjq,hb2] at eq2
  unfold top at he
  rw [← eq, Nat.mul_add] at he
  have hane := (ha k hk).2
  omega

end PV

namespace PV
open Finset

private def revPair (m : ℕ) (ij : ℕ × ℕ) : ℕ × ℕ :=
  (m*(14-ij.2/m)+ij.1 % m, m*(14-ij.1/m)+ij.2 % m)

private theorem revBlock (m k l t u : ℕ) (ht : t < m) (hu : u < m) :
    revPair m (m*k+t, m*l+u) = (m*(14-l)+t, m*(14-k)+u) := by
  have hm : 0 < m := by omega
  simp [revPair, Nat.mul_add_div hm, Nat.div_eq_of_lt ht, Nat.div_eq_of_lt hu,
    Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hu]

private theorem revProps (m G : ℕ) (hm : 100 ≤ m) (ij : ℕ × ℕ)
    (h : ij ∈ (range (15*m)) ×ˢ (range (15*m))) :
    revPair m ij ∈ (range (15*m)) ×ˢ (range (15*m)) ∧
    revPair m (revPair m ij) = ij ∧
    (val a m G ij.1:ℤ) - val a m G ij.2 =
      (val b m G (revPair m ij).1:ℤ) - val b m G (revPair m ij).2 := by
  have hm' : 0 < m := by omega
  have dec (i : ℕ) (hi : i < 15*m) : ∃ k t, k < 15 ∧ t < m ∧ i = m*k+t :=
    ⟨i/m, i % m, (Nat.div_lt_iff_lt_mul hm').mpr hi, Nat.mod_lt i hm',
     (Nat.div_add_mod i m).symm⟩
  rcases ij with ⟨i,j⟩
  simp only [mem_product, mem_range] at h
  obtain ⟨k,t,hk,ht,rfl⟩ := dec i h.1
  obtain ⟨l,u,hl,hu,rfl⟩ := dec j h.2
  rw [revBlock m k l t u ht hu, revBlock m (14-l) (14-k) t u ht hu]
  refine ⟨?_, ?_, ?_⟩
  · have ht' := Nat.mul_le_mul_left m (show 14-l ≤ 14 by omega)
    have hu' := Nat.mul_le_mul_left m (show 14-k ≤ 14 by omega)
    simp only [mem_product, mem_range]
    constructor <;> omega
  · rw [show 14-(14-k) = k by omega, show 14-(14-l) = l by omega]
  · simp only [block a m G k t ht, block a m G l u hu,
      block b m G (14-l) t ht, block b m G (14-k) u hu]
    have hbase : m*k+t+(m*(14-k)+u) = m*l+u+(m*(14-l)+t) := by
      have e (r : ℕ) (hr : r < 15) : m*r+m*(14-r) = m*14 := by
        rw [← Nat.mul_add, show r+(14-r) = 14 by omega]
      have ek := e k hk
      have el := e l hl
      omega
    have hmul := congrArg (G * ·) hbase
    rw [Nat.mul_add G, Nat.mul_add G (m*l+u)] at hmul
    have ea := reflect k hk
    have eb := reflect l hl
    omega

theorem histEq (m G : ℕ) (hm : 100 ≤ m) (d : ℤ) :
    (((range (15*m)) ×ˢ (range (15*m))).filter fun ij =>
      (val a m G ij.1:ℤ) - val a m G ij.2 = d).card =
    (((range (15*m)) ×ˢ (range (15*m))).filter fun ij =>
      (val b m G ij.1:ℤ) - val b m G ij.2 = d).card := by
  refine card_bij' (fun ij _ => revPair m ij) (fun ij _ => revPair m ij) ?_ ?_ ?_ ?_
  · intro ij h
    obtain ⟨hij, hd⟩ := mem_filter.mp h
    obtain ⟨hp, _, he⟩ := revProps m G hm ij hij
    exact mem_filter.mpr ⟨hp, he.symm.trans hd⟩
  · intro ij h
    obtain ⟨hij, hd⟩ := mem_filter.mp h
    obtain ⟨hp, hr, _⟩ := revProps m G hm ij hij
    have he := (revProps m G hm (revPair m ij) hp).2.2
    rw [hr] at he
    exact mem_filter.mpr ⟨hp, he.trans hd⟩
  · intro ij h
    exact (revProps m G hm ij (mem_filter.mp h).1).2.1
  · intro ij h
    exact (revProps m G hm ij (mem_filter.mp h).1).2.1

end PV

namespace PV
open Finset

theorem ok (q : ℕ → ℕ) (hq : q = a ∨ q = b) (m g : ℕ) (hm : 100 ≤ m) (hg : 30 ≤ g) :
    val q m (g+1) 0 = 0 ∧ val q m (g+1) (15*m-1) = top m (g+1) ∧
    ∀ i < 15*m-1, val q m (g+1) i < val q m (g+1) (i+1) ∧
      g ≤ val q m (g+1) (i+1) - val q m (g+1) i ∧
      val q m (g+1) (i+1) - val q m (g+1) i ≤ g+3 := by
  have h0 : q 0 = 0 := by rcases hq with rfl|rfl <;> decide
  have h14 : q 14 = 12 := by rcases hq with rfl|rfl <;> decide
  have hstep (k : ℕ) (hk : k < 14) :
      q k ≤ q (k+1) ∧ q (k+1) ≤ q k + 2 := by
    rcases hq with rfl|rfl <;> interval_cases k <;> decide
  have hb (t : ℕ) : bump m t ≤ 1 := by unfold bump; split <;> omega
  have hl : bump m 0 = 0 := by simp [bump]
  have hr : bump m (m-1) = 0 := by simp [bump]
  refine ⟨by simp [val,h0,hl],?_,?_⟩
  · have h := block q m (g+1) 14 (m-1) (by omega)
    rw [show m*14 + (m-1) = 15*m-1 by omega,h14,hr, Nat.add_zero] at h
    exact h
  intro i hi
  let k := i/m
  let t := i % m
  have ht : t < m := Nat.mod_lt _ (by omega)
  have hiq : m*k+t = i := Nat.div_add_mod i m
  have hi1 := block q m (g+1) k t ht
  rw [hiq] at hi1
  by_cases he : t = m-1
  · have hk : k < 14 := by
      by_contra! hh
      have := Nat.mul_le_mul_left m hh
      omega
    have hi2 := block q m (g+1) (k+1) 0 (by omega)
    have hnext : m*(k+1)+0 = i+1 := by rw [Nat.mul_succ]; omega
    rw [hnext,hl,Nat.mul_succ] at hi2
    rw [he,hr] at hi1
    have := hstep k hk
    omega
  · have hi2 := block q m (g+1) k (t+1) (by omega)
    rw [← Nat.add_assoc,hiq,Nat.mul_succ] at hi2
    have hb1 := hb t
    have hb2 := hb (t+1)
    omega

end PV

namespace PV
open Finset

private def wordP (k : ℕ) : ℕ := [5,6,7,8,9,3,4,0,1,2,10,11,12,13,14].getD k 0
private def wordQ (k : ℕ) : ℕ := [7,8,9,5,6,0,1,2,3,4,10,11,12,13,14].getD k 0
private def wordMap (p : ℕ → ℕ) (m i : ℕ) := m*p (i/m)+i % m

private theorem wordBlock (p : ℕ → ℕ) (m k t : ℕ) (ht : t < m) :
    wordMap p m (m*k+t) = m*p k+t := by
  have hm : 0 < m := by omega
  simp [wordMap, Nat.mul_add_div hm, Nat.div_eq_of_lt ht,
    Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

private theorem wordPreserve (p q : ℕ → ℕ)
    (hp : ∀ k : Fin 15, q (p k) = k ∧ (p k < 10 ∨ p k = k))
    (m r i : ℕ) (hm : 0 < m) (hr : r ≤ 5*m) (hi : i < 15*m-r) :
    wordMap p m i < 15*m-r ∧ wordMap q m (wordMap p m i) = i := by
  obtain ⟨k,t,hk,ht,rfl⟩ : ∃ k t, k < 15 ∧ t < m ∧ i = m*k+t :=
    ⟨i/m,i % m,(Nat.div_lt_iff_lt_mul hm).mpr (by omega),
      Nat.mod_lt i hm, (Nat.div_add_mod i m).symm⟩
  obtain ⟨h1,h2⟩ : q (p k) = k ∧ (p k < 10 ∨ p k = k) := hp ⟨k,hk⟩
  rw [wordBlock p m k t ht, wordBlock q m (p k) t ht, h1]
  refine ⟨?_,rfl⟩
  rcases h2 with hh | hh
  · have hu := Nat.mul_le_mul_left m (show p k ≤ 9 by omega)
    omega
  · rwa [hh]

private theorem wordLetter (k l : ℕ) (hk : k < 15) (hl : l < 6) :
    a (k+l) + b (wordP k) = b (wordP k+l) + a k := by
  have hh : ∀ k : Fin 15, ∀ l : Fin 6,
      a (k.val+l.val) + b (wordP k.val) = b (wordP k.val+l.val) + a k.val := by decide
  exact hh ⟨k,hk⟩ ⟨l,hl⟩

private theorem wordDiff (m G r i : ℕ) (hm : 0 < m) (hr : r ≤ 5*m)
    (hi : i < 15*m-r) (j : ℕ) (hj : j < r) :
    val a m G (i+j+1) - val a m G (i+j) =
    val b m G (wordMap wordP m i+j+1) - val b m G (wordMap wordP m i+j) := by
  obtain ⟨k,t,hk,ht,rfl⟩ : ∃ k t, k < 15 ∧ t < m ∧ i = m*k+t :=
    ⟨i/m,i % m,(Nat.div_lt_iff_lt_mul hm).mpr (by omega),
      Nat.mod_lt i hm, (Nat.div_add_mod i m).symm⟩
  rw [wordBlock wordP m k t ht]
  have hh (u : ℕ) (hu : u ≤ r) :
      val a m G (m*k+t+u) + (G*(m*wordP k) + b (wordP k)) =
      val b m G (m*wordP k+t+u) + (G*(m*k) + a k) := by
    have hl : (t+u)/m < 6 := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
    have h := wordLetter k ((t+u)/m) hk hl
    simp only [val, Nat.add_assoc, Nat.mul_add_div hm, Nat.mul_add_mod, Nat.mul_add]
    omega
  rw [Nat.add_assoc (m*k+t) j 1, Nat.add_assoc (m*wordP k+t) j 1]
  have h0 := hh j hj.le
  have h1 := hh (j+1) hj
  omega

theorem wordsEq (m G : ℕ) (hm : 100 ≤ m) (r : ℕ) (hr : r ≤ 5*m) (w : ℕ → ℕ) :
    ((range (15*m-r)).filter fun i => ∀ j < r,
      val a m G (i+j+1) - val a m G (i+j) = w j).card =
    ((range (15*m-r)).filter fun i => ∀ j < r,
      val b m G (i+j+1) - val b m G (i+j) = w j).card := by
  have hm0 : 0 < m := by omega
  have hf := wordPreserve wordP wordQ (by decide) m r
  have hg := wordPreserve wordQ wordP (by decide) m r
  refine card_bij' (fun i _ => wordMap wordP m i) (fun i _ => wordMap wordQ m i)
    ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    have h := mem_range.mp h1
    refine mem_filter.mpr ⟨mem_range.mpr (hf i hm0 hr h).1, fun j hj => ?_⟩
    exact (wordDiff m G r i hm0 hr h j hj).symm.trans (h2 j hj)
  · intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    obtain ⟨h3,h4⟩ := hg i hm0 hr (mem_range.mp h1)
    refine mem_filter.mpr ⟨mem_range.mpr h3, fun j hj => ?_⟩
    rw [wordDiff m G r _ hm0 hr h3 j hj, h4]
    exact h2 j hj
  · intro i hi
    exact (hf i hm0 hr (mem_range.mp (mem_filter.mp hi).1)).2
  · intro i hi
    exact (hg i hm0 hr (mem_range.mp (mem_filter.mp hi).1)).2

end PV

theorem Conjectures.TriangleLogSaving.Pv15 : (open scoped Classical in
let hist := fun (n : ℕ) (A : ℕ → ℕ) (d : ℤ) =>
 (((Finset.range n) ×ˢ (Finset.range n)).filter fun ij => (A ij.1:ℤ) - A ij.2 = d).card
let gap := fun (A : ℕ → ℕ) (i : ℕ) => A (i+1) - A i
let words := fun (n : ℕ) (A : ℕ → ℕ) (r : ℕ) (w : ℕ → ℕ) =>
 ((Finset.range (n-r)).filter fun i => ∀ j < r, gap A (i+j) = w j).card
∃ c : ℝ, 0 < c ∧ ∀ b : ℕ, ∃ n M : ℕ, b ≤ n ∧ 3 ≤ n ∧
 let g := ⌈Real.log n⌉₊
 let ok := fun A : ℕ → ℕ => A 0 = 0 ∧ A (n-1) = M ∧
   ∀ i < n-1, A i < A (i+1) ∧ g ≤ gap A i ∧ gap A i ≤ g+3
 let cnt := fun A : ℕ → ℕ => ((Finset.range n).filter fun i => ∃ j < n, A i + A j = M).card
 ∃ A B : ℕ → ℕ, ok A ∧ ok B ∧
 (∑ i ∈ Finset.range n, A i) = (∑ i ∈ Finset.range n, B i) ∧
 (∀ d, hist n A d = hist n B d) ∧
 (∀ r ∈ Finset.Icc 1 (n/3), ∀ w, words n A r w = words n B r w) ∧
 c*n ≤ |(cnt A:ℝ) - cnt B|) := by
  classical
  intro hist gap words
  refine ⟨1/30, by norm_num, ?_⟩
  intro lo
  let m := 100 + lo + ⌈Real.exp 30⌉₊
  have hm : 100 ≤ m := by unfold m; omega
  let g := ⌈Real.log (15*m : ℕ)⌉₊
  have hg : 30 ≤ g := by
    have h : Real.exp 30 ≤ ((15*m : ℕ) : ℝ) := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast (show ⌈Real.exp 30⌉₊ ≤ 15*m by unfold m; omega)
    have hh := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h)).mpr h
    have hh' : (30:ℝ) ≤ (g:ℝ) := hh.trans (Nat.le_ceil _)
    exact_mod_cast hh'
  let G := g+1
  refine ⟨15*m, PV.top m G, by unfold m; omega, by omega, ?_⟩
  intro g' ok cnt
  refine ⟨PV.val PV.a m G, PV.val PV.b m G,
    PV.ok _ (Or.inl rfl) m g hm hg, PV.ok _ (Or.inr rfl) m g hm hg,
    PV.sumEq m G hm, PV.histEq m G hm, ?_, ?_⟩
  · intro r hr w
    exact PV.wordsEq m G hm r (by have := (Finset.mem_Icc.mp hr).2; omega) w
  · have ha : cnt (PV.val PV.a m G) ≤ 30 := PV.countBound m G hm (by unfold G; omega)
    have hb : m-2 ≤ cnt (PV.val PV.b m G) := PV.countB m G hm
    have hi : 15*m + 30 * cnt (PV.val PV.a m G) ≤ 30 * cnt (PV.val PV.b m G) := by omega
    have hi' : ((15*m:ℕ):ℝ) + 30 * cnt (PV.val PV.a m G) ≤ 30 * (cnt (PV.val PV.b m G):ℝ) := by
      exact_mod_cast hi
    apply le_trans _ (neg_le_abs _)
    linarith only [hi']
