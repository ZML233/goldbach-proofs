import Conjectures.TriangleLogSaving.Pf17.Conclusion

theorem Conjectures.TriangleLogSaving.Pf17 : (open scoped Classical in
let rough := fun n x : ℕ =>
 ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
let R := fun n : ℕ => (Finset.range n).filter fun q =>
 n < 2*q ∧ 4*q ≤ 3*n ∧ Nat.Prime q ∧ rough n (n-q)
∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 1025 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
let E := (Finset.Ico X (2*X)).filter Even
let L := Real.log X
let pool := fun n : ℕ => (Finset.Icc 3 n).filter fun l =>
 Nat.Prime l ∧ L^2 < (l:ℝ) ∧ ¬ l ∣ n ∧ l^3 ≤ n
let k := fun n => ⌊Real.log (R n).card / (2*Real.log 2)⌋₊
let good := fun n => 4 ≤ (R n).card ∧ k n ≤ (pool n).card
let cols := fun n => (pool n).filter fun l => ((pool n).filter fun p => p < l).card < k n
let a := fun l x : ℕ => if jacobiSym (x:ℤ) l = -1 then (1:ℕ) else 0
let S := E.filter fun n => good n ∧ δ*n/(Real.log n)^2 ≤ ((R n).card:ℝ)
let mean := fun n (f : ℕ → ℝ) => (∑ x ∈ R n, f x)/((R n).card:ℝ)
let y := fun n q : ℕ => if Nat.Prime (n-q) then (1:ℝ) else 0
let score := fun n (U : Finset ℕ) =>
 |mean n (fun q => (-1:ℝ)^(∑ l ∈ U, a l q) * (y n q - mean n (y n)))|
let best := fun n =>
 let G := (cols n).powerset.erase ∅
 if h : G.Nonempty then G.sup' h (score n) else 0
c*E.card ≤ (S.card:ℝ) ∧ (∑ n ∈ S, best n) < ε*S.card) := by
  classical
  intro rough R
  have hR : R = PF.R := by
    funext n
    apply Finset.filter_congr
    intro q _
    rfl
  obtain ⟨δ,c,hd,hc,h⟩ := PF.complete_proof
  refine ⟨δ,c,hd,hc,fun ε he => ?_⟩
  obtain ⟨N,hN,hx⟩ := h ε he
  refine ⟨N,hN,fun X hX => ?_⟩
  intro E L pool k good cols a S mean y score best
  have hk : k = PF.k := by unfold k; rw [hR]; rfl
  have hg : good = PF.good X := by unfold good; rw [hR,hk]; rfl
  have hcol : cols = PF.cols X := by unfold cols; rw [hk]; rfl
  have hs : S = PF.S δ X := by
    unfold S
    ext n
    simp only [PF.S, Finset.mem_filter, hg, hR]
    rfl
  have hm : mean = PF.mean := by unfold mean; rw [hR]; rfl
  have hu : score = PF.score := by unfold score; rw [hm]; rfl
  have hb : best = PF.best X := by unfold best; rw [hu,hcol]; rfl
  rw [hs,hb]
  exact hx X hX
