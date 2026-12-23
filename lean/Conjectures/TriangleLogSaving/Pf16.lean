import Conjectures.TriangleLogSaving.Pf16.Conclusion

theorem Conjectures.TriangleLogSaving.Pf16 : (open scoped Classical in
let rough := fun n x : ℕ =>
 ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
let R := fun n : ℕ => (Finset.range n).filter fun x =>
 n ≤ 3*x ∧ 2*x < n ∧ rough n x ∧ rough n (n-x)
∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 1025 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
let E := (Finset.Ico X (2*X)).filter Even
let L := Real.log X
let pool := fun n : ℕ => (Finset.Icc 3 n).filter fun l =>
 Nat.Prime l ∧ L^2 < (l:ℝ) ∧ ¬ l ∣ n ∧ l^3 ≤ n
let k := fun n => ⌊Real.log (R n).card / Real.log 2⌋₊
let good := fun n => 4 ≤ (R n).card ∧ k n ≤ (pool n).card
let cols := fun n => (pool n).filter fun l => ((pool n).filter fun p => p < l).card < k n
let a := fun l x : ℕ => if jacobiSym (x:ℤ) l = -1 then (1:ℕ) else 0
let sign := fun n x => (-1:ℝ)^(∑ l ∈ cols n, a l x * a l (n-x))
let S := E.filter fun n => good n ∧ δ*n/(Real.log n)^2 ≤ ((R n).card:ℝ) ∧
 ∀ t ∈ ({-1,1} : Finset ℝ), δ*(R n).card ≤ (((R n).filter fun x => sign n x = t).card:ℝ)
let mean := fun n (f : ℕ → ℝ) => (∑ x ∈ R n, f x)/((R n).card:ℝ)
let u := fun x : ℕ => if Nat.Prime x then (1:ℝ) else 0
let v := fun n x : ℕ => u (n-x)
let J := fun n => mean n fun x =>
 (sign n x - mean n (sign n))*(u x - mean n u)*(v n x - mean n (v n))
c*E.card ≤ (S.card:ℝ) ∧ (∑ n ∈ S, |J n|) < ε*S.card) := by
  classical
  intro rough R
  have hR : R = Six.R := by
    funext n
    apply Finset.filter_congr
    intro x _
    rfl
  obtain ⟨δ,c,hd,hc,h⟩ := Six.complete16
  refine ⟨δ,c,hd,hc,fun ε he => ?_⟩
  obtain ⟨N,hN,hx⟩ := h ε he
  refine ⟨N,hN,fun X hX => ?_⟩
  intro E L pool k good cols a sign S mean u v J
  have hk : k = Six.k := by unfold k; rw [hR]; rfl
  have hg : good = Six.good X := by unfold good; rw [hR,hk]; rfl
  have hcol : cols = Six.cols X := by unfold cols; rw [hk]; rfl
  have hsg : sign = Six.sign X := by unfold sign; rw [hcol]; rfl
  have hs : S = Six.S δ X := by
    unfold S
    ext n
    simp only [Six.S, Finset.mem_filter, hg, hR, hsg]
    rfl
  have hm : mean = Six.mean := by unfold mean; rw [hR]; rfl
  have hj : J = Six.J X := by unfold J; rw [hsg,hm]; rfl
  rw [hs,hj]
  exact hx X hX
