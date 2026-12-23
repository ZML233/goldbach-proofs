import Conjectures.TwinPrimes.OddtwinMinimalPrimeCell
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell

/- The ordered grid has j ≤ i. Failure of the cusp cut implies every linear
   retention bound and excludes the four-margin region. The only other
   discarded indices are therefore in the minimal-prime region. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 9500 in
theorem Conjectures.TwinPrimes.OddtwinSpectralDiscardedCells : (
by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let Z := fun (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := (∑ a ∈ S, wt n m a)
        if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let grid := ((Finset.Ico 2400 3420) ×ˢ (Finset.Ico 2400 3420)).filter (fun p : ℕ × ℕ => p.2 ≤ p.1)
    let c : ℝ := 391/1000
    let k : ℝ := 1247157000031/4320000000000000
    let step := fun i : ℕ =>
      if 8*(i+1) ≥ 3*7200 then (0:ℝ) else
      let t : ℝ := (i+1:ℝ)/7200
      let m := max (1/3+2/7200) (min (9/20) (1/3+(7/2)*(t-1/3)))
      (⌊(10:ℝ)^9 * 7200 * (t-c)*(m-c)/(m-1/3)⌋ : ℝ) / (10^9 * 7200)
    let keep := fun i j : ℕ =>
      let N : ℕ := 7200
      let x := N-2*(j+1)
      ¬ (50*j ≥ 17*N ∧ 2*i+3*j>2*N ∧ 4*i+3*j>3*N ∧ 9*i+2*j>5*N ∧ N+2*j>3*(i+1)) ∧
      ¬ (4*x>N ∧ i+2*x>N) ∧ 7*j ≤ 3*N ∧ 2*i+5*j ≤ 3*N ∧ 5*i+2*j ≤ 3*N
    let live := grid.filter (fun p => keep p.1 p.2)
    let box := fun i : ℕ => Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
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
    vanish (fun κ n s h => S grid κ n s h - S live κ n s h)
) := by
  classical
  intro F _ _ h₂ q sg enc good labels wt Z y typ emp vanish model dir D grid c k step keep live box S
  let f := fun (p : ℕ × ℕ) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
    let pair := fun (a b : ℝ → ℝ) => D κ n s h (Z n (box p.1) a) (Z n (box p.2) b)
    let t := fun x : ℝ => x-c
    let b := fun x : ℝ => x-1/3
    let o := fun _ : ℝ => (1:ℝ)
    (if p.1=p.2 then (1:ℝ) else 2) *
      (pair t t - step p.1 * pair o b - step p.2 * pair b o - k * pair o o)
  let kept := fun p : ℕ × ℕ => keep p.1 p.2
  let cut := grid.filter (fun p => ¬kept p)
  have cell : ∀ p ∈ cut, vanish (f p) := by
    rintro ⟨i,j⟩ hp
    simp only [cut,grid,kept,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico] at hp
    have hx : 2400 ≤ j := hp.1.1.2.1
    have hy : j ≤ i := hp.1.2
    have hz : i < 3420 := hp.1.1.1.2
    by_cases h : 5*i+2*j > 3*7200
    · exact Conjectures.TwinPrimes.OddtwinDoubleCuspCell F h₂ i j hx hy hz h c k (step i) (step j)
    have h' : 4*(7200-2*(j+1))>7200 ∧ i+2*(7200-2*(j+1))>7200 := by
      by_contra hn
      apply hp.2
      exact ⟨fun hM => by have h₀ := hM.2.2.1; omega,hn,by omega,by omega,by omega⟩
    exact Conjectures.TwinPrimes.OddtwinMinimalPrimeCell F h₂ i j hx hy hz h' c k (step i) (step j)
  have add {x y : ℝ → ℕ → Fˣ → Polynomial F → ℝ} (hx : vanish x) (hy : vanish y) :
      vanish (fun κ n s h => x κ n s h + y κ n s h) := by
    intro ε hε
    obtain ⟨u,hu,hf⟩ := hx (ε/2) (half_pos hε)
    obtain ⟨v,hv,hg⟩ := hy (ε/2) (half_pos hε)
    refine ⟨min u v,lt_min hu hv,fun κ hκ hκ' => ?_⟩
    filter_upwards [hf κ hκ (le_min_iff.mp hκ').1,hg κ hκ (le_min_iff.mp hκ').2] with n ha hb
    intro s h hh
    exact (abs_add_le _ _).trans ((add_le_add (ha s h hh) (hb s h hh)).trans_eq (add_halves ε))
  have total (T : Finset (ℕ × ℕ)) (ht : ∀ p ∈ T, vanish (f p)) :
      vanish (fun κ n s h => ∑ p ∈ T, f p κ n s h) := by
    induction T using Finset.induction_on with
    | empty =>
      intro ε hε
      exact ⟨1,one_pos,fun _ _ _ => Filter.Eventually.of_forall fun _ _ _ _ => by simp [hε.le]⟩
    | @insert p T h ih =>
      simp only [Finset.sum_insert h]
      exact add (ht p (by simp)) (ih fun i hi => ht i (by simp [hi]))
  have heq : (fun κ n s h => S grid κ n s h - S live κ n s h) =
      (fun κ n s h => ∑ p ∈ cut, f p κ n s h) := by
    funext κ n s h
    exact sub_eq_iff_eq_add'.mpr (Finset.sum_filter_add_sum_filter_not grid kept
      (fun p => f p κ n s h)).symm
  rw [heq]
  exact total cut cell
