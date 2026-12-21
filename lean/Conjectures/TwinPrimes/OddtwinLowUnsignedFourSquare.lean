import Conjectures.TwinPrimes.OddtwinLowUnsignedFourSquare.Identity
open scoped BigOperators Classical Polynomial
open Polynomial Finset Filter UniqueFactorizationMonoid
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.Mark DswCubicOT.Certs.Char3
open DswCubicOT.Char3ClosureAssembly DswCubicOT.RoughDiscrepancy
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Char3UnsignedClosure
open Conjectures.Goldbach.DswCubic.Prop26Bridge
open DswCubicOT.WeightedBox MinimalCell
set_option maxHeartbeats 4000000 in
theorem Conjectures.TwinPrimes.OddtwinLowUnsignedFourSquare : (by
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
    vanish (fun κ n s h => D κ n s h (four n) (pos n))) := by
  classical
  intro F _ _ h2 c hc b hb hb' q sing enc good labels wt y typ emp model dir D four g alt W pos vanish
  have hp : 3 ≤ ringChar F := by
    have hp2 := (CharP.char_is_prime F (ringChar F)).two_le
    have hn : ringChar F ≠ 2 := by
      intro h'
      apply h2
      have heq := CharP.cast_eq_zero F (ringChar F)
      rw [h'] at heq
      simpa using heq
    omega
  have hq3 : 3 ≤ Fintype.card F := by
    have hdvd : ringChar F ∣ Fintype.card F := by
      have hord : addOrderOf (1 : F) = ringChar F := CharP.eq F (CharP.addOrderOf_one F) inferInstance
      rw [← hord]
      exact addOrderOf_dvd_card
    exact hp.trans (Nat.le_of_dvd Fintype.card_pos hdvd)

  have pos_eq (n : ℕ) : pos n = RemainderLift.W c n := by
    funext m
    have he := RemainderLift.W_as (TPLowSq.len m) Finset.univ n c
    rw [TPLowSq.stored] at he
    exact he.symm
  have hv := vanishes_weighted (F := F) hq3 (c := 184/1000)
    (B := 1+c) (C₁ := 1) (C₂ := 0) (by norm_num) (by norm_num) (by positivity)
    zero_le_one le_rfl (cap c) (capBd c hc) (capFine c hc) four
    (fun n _ m _ _ => by unfold four; split <;> norm_num)
  intro ε hε
  obtain ⟨k,hk,H⟩ := hv ε hε
  refine ⟨min k (1/2), by positivity, fun κ hk0 hle => ?_⟩
  have hk1 : κ < 1 := lt_of_le_of_lt (hle.trans (min_le_right _ _)) (by norm_num)
  filter_upwards [H κ hk0 (hle.trans (min_le_left _ _)), eventually_ge_atTop (1:ℕ)] with n hn hn1
  have direct (s : Fˣ) (h : Polynomial F) (hh : good n s h) :
      |empRaw κ n s h (pos n) (four n) - modelMeasure κ n (pos n) * modelMeasure κ n (four n)| ≤ ε := by
    rw [raw_bridge, pos_eq]
    have he : directedRoughDiscrepancy F κ n s h (RemainderLift.W c n) (four n) =
        directedRoughDiscrepancy F κ n s h (multiMark n (184/1000) (cap c κ n)) (four n) :=
      directedRoughDiscrepancy_congr_left F fun _ m hs hr => cap_eq c hk0 hk1 hn1 m hs hr
    specialize hn s h hh
    rw [← he] at hn
    exact hn
  intro s h hh
  have md (f : Multiset ℕ → ℝ) : model κ n f = modelMeasure κ n f := model_bridge κ n f
  dsimp only [D, dir]
  rw [md, md]
  change |((empRaw κ n s h (four n) (pos n) - modelMeasure κ n (four n) * modelMeasure κ n (pos n)) +
    (empRaw κ n s h (pos n) (four n) - modelMeasure κ n (pos n) * modelMeasure κ n (four n)))/2| ≤ ε
  rw [empRaw_inverse hp κ n s h (four n) (pos n) hh, mul_comm (modelMeasure κ n (four n))]
  have h₁ := direct s h hh
  have h₂ := direct s⁻¹ (-Polynomial.C ((s:F)⁻¹)*h) (good_inverse s h hh)
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

