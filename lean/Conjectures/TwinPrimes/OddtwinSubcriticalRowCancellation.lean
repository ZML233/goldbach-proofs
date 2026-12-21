import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.Combine

namespace SubRow

open Hat Finset

private lemma van_rows {F : Type} [Field F]
    (f : ℕ → ℝ → ℕ → Fˣ → Polynomial F → ℝ) (S : Finset ℕ)
    (hf : ∀ i ∈ S, Vanish (f i)) :
    Vanish (F:=F) (fun κ n s h => ∑ i ∈ S, f i κ n s h) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ε hε
    refine ⟨1, one_pos, fun _ _ _ => Filter.Eventually.of_forall fun _ _ _ _ => ?_⟩
    simpa only [sum_empty, abs_zero] using hε.le
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact van_add (hf i (mem_insert_self i S))
      (ih fun j hj => hf j (mem_insert_of_mem hj))

end SubRow

open Hat SubRectSelected SubRow Finset

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16384 in
theorem Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation : (by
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
    let M : Set ℝ := Set.Ico (1/3) (19/40)
    let box := fun i : ℕ => Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
    let adj := fun (step : ℕ → ℝ) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      2 * ∑ i ∈ Finset.Ico 2400 3420, step i *
        D κ n s h (Z n (box i) (fun _ => 1)) (Zc n (1/3) M)
    ∀ step : ℕ → ℝ, (∀ i, 8*(i+1) ≥ 3*7200 → step i = 0) →
      vanish (adj step)) := by
  classical
  intro F _ _ h2 q sing enc good labels wt Z Zc y typ emp vanish model dir D M box adj step hstep
  have hz (n : ℕ) (J : Set ℝ) (g : ℝ → ℝ) :
      Z n J g = raw J (fun t => (if t = 1/2 then (1:ℝ)/2 else 1) * g t) n := by
    funext m
    dsimp only [Z, raw]
    refine sum_congr rfl fun S _ => ?_
    exact if_congr Iff.rfl rfl rfl
  have hunit (n : ℕ) (J : Set ℝ) (hJ : ∀ t ∈ J, t ≠ 1/2) :
      Z n J (fun _ => 1) = raw J (fun _ => 1) n := by
    refine (hz n J (fun _ => 1)).trans ?_
    funext m
    dsimp only [raw]
    refine sum_congr rfl fun S _ => ?_
    refine ite_congr rfl (fun ht => ?_) (fun _ => rfl)
    rw [ite_eq_right (hJ _ ht), one_mul]
  have hleft (i : ℕ) (hi : i ≤ 2698) (n : ℕ) :
      Z n (box i) (fun _ => 1) = boxRow i n := by
    refine hunit n (box i) ?_
    intro t ht
    have hi' : (i:ℝ) ≤ 2698 := by exact_mod_cast hi
    have ht' : t < ((i:ℝ)+1)/7200 := ht.2
    linarith only [ht', hi']
  have hright (n : ℕ) : Zc n (1/3) M = marks middle n :=
    hz n M (fun t => t-1/3)
  let f := fun (i : ℕ) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
    step i * Hat.D κ n s h (Z n (box i) (fun _ => 1)) (Zc n (1/3) M)
  have hf : ∀ i ∈ Finset.Ico 2400 3420, Hat.Vanish (F:=F) (f i) := by
    intro i hi
    by_cases hsmall : i ≤ 2698
    · have hv := van_mul (step i) (SubRow.cell F h2 i (mem_Ico.mp hi).1 hsmall)
      dsimp only [f]
      simp only [hleft i hsmall, hright]
      exact hv
    · have hz := hstep i (by omega)
      intro ε hε
      refine ⟨1, one_pos, fun _ _ _ => Filter.Eventually.of_forall fun _ _ _ _ => ?_⟩
      simpa only [f, hz, zero_mul, abs_zero] using hε.le
  exact Hat.van_mul 2 (SubRow.van_rows f (Finset.Ico 2400 3420) hf)
