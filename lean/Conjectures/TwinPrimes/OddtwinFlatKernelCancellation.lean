import Conjectures.TwinPrimes.OddtwinPrimeToHalfBand
import Conjectures.TwinPrimes.OddtwinLowerBandCompression
import Conjectures.TwinPrimes.OddtwinUpperBandElimination
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Linear
import Mathlib
import Conjectures.TwinPrimes.OddtwinLowEmptyPair
import Conjectures.TwinPrimes.OddtwinLowOneZeroAxis
import Conjectures.TwinPrimes.OddtwinLowHalfCountSwap
import Conjectures.TwinPrimes.OddtwinLowNonemptyRows
import Conjectures.TwinPrimes.OddtwinLowClosedSwap
import Conjectures.TwinPrimes.OddtwinLowFourRemoval
import Conjectures.TwinPrimes.OddtwinLowSquareRemainder
import Conjectures.TwinPrimes.OddtwinLowSquareComparison
import Conjectures.TwinPrimes.OddtwinLowSquareModel
import Conjectures.TwinPrimes.OddtwinLowFourModel
set_option maxHeartbeats 950000 in
private theorem SmallHalf.unsigned : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    ∀ c : ℝ, 0 < c →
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
    let L := fun (n : ℕ) => Zc n c (Set.Ico 0 (6/25))
    let count := fun (n j : ℕ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := ∑ x ∈ S, wt n m x
        if S.card = j ∧ t ≤ 1/2 then (if t = 1/2 then (1:ℝ)/2 else 1) else 0
    let Q := fun (n : ℕ) (m : Multiset ℕ) =>
      (2 - (-1:ℝ)^m.card - count n 1 m - count n 2 m)/3
    vanish (fun κ n s h => D κ n s h (Q n) (L n))) := by
  classical
  intro F _ _ h2 c hc q sing enc good labels wt Z Zc y typ emp vanish model dir D L count Q ε he
  let E0 := fun (n : ℕ) => Zc n c ({0} : Set ℝ)
  have hA : vanish (fun κ n s h => D κ n s h (E0 n) (L n) - D κ n s h (E0 n) (E0 n)) :=
    Conjectures.TwinPrimes.OddtwinLowOneZeroAxis F h2 c hc
  have hB : vanish (fun κ n s h => D κ n s h (E0 n) (E0 n)) :=
    Conjectures.TwinPrimes.OddtwinLowEmptyPair F h2 c hc
  have hC : vanish (fun κ n s h => 3*c*D κ n s h (Q n) (L n) - D κ n s h (E0 n) (L n)) :=
    Conjectures.TwinPrimes.OddtwinLowHalfCountSwap F h2 c hc
  have hp : 0 < 3*c := by positivity
  let δ := c*ε
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨a,ha,hα⟩ := hA δ hd
  obtain ⟨b,hb,hβ⟩ := hB δ hd
  obtain ⟨d,hk,hγ⟩ := hC δ hd
  refine ⟨min (min a b) d,lt_min (lt_min ha hb) hk,?_⟩
  intro κ hκ hk'
  obtain ⟨hab,hkd⟩ := le_min_iff.mp hk'
  obtain ⟨hka,hkb⟩ := le_min_iff.mp hab
  filter_upwards [hα κ hκ hka,hβ κ hκ hkb,hγ κ hκ hkd] with n h1 h2 h3
  intro s h hg
  have aux (x y z : ℝ) (h1 : |y-z| ≤ δ) (h2 : |z| ≤ δ)
      (h3 : |3*c*x-y| ≤ δ) : |x| ≤ ε := by
    apply le_of_mul_le_mul_left _ hp
    rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp]
    unfold δ at h1 h2 h3
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith
  exact aux _ _ _ (h1 s h hg) (h2 s h hg) (h3 s h hg)
set_option maxHeartbeats 2600000 in
private theorem smallFlat : (by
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
    ∀ c : ℝ, 0 < c → vanish (fun κ n slope h => D κ n slope h (Zc n c (Set.Ico 0 (6 / 25))) (Zc n c (Set.Ico 0 (6 / 25)))) ∧ vanish (fun κ n slope h => D κ n slope h (Zc n c (Set.Icc (6 / 25) (1 / 2))) (Zc n c (Set.Ico 0 (6 / 25))))) := by
  classical
  intro F _ _ h2 q sing enc good labels wt Z Zc y typ emp vanish model dir D c hc
  let L := fun (n : ℕ) => Zc n c (Set.Ico 0 (6/25))
  let count := fun (n j : ℕ) (m : Multiset ℕ) =>
    ∑ S : Finset ↥(labels m),
      let t := ∑ x ∈ S, wt n m x
      if S.card = j ∧ t ≤ 1/2 then (if t = 1/2 then (1:ℝ)/2 else 1) else 0
  let Q := fun (n : ℕ) (m : Multiset ℕ) =>
    (2 - (-1:ℝ)^m.card - count n 1 m - count n 2 m)/3
  let E0 := fun (n : ℕ) => Zc n c ({0} : Set ℝ)
  let H := fun (n : ℕ) => Zc n c (Set.Icc (6/25) (1/2))
  let prime := fun m : Multiset ℕ => if m.card = 1 then (1:ℝ) else 0
  let g := fun t : ℝ => min 1 (max (8/100-t) 0 / (56/1000))
  let alt := fun (n : ℕ) (m : Multiset ℕ) (V : Finset ↥(labels m)) =>
    ∑ S ∈ V.powerset, (-1:ℝ)^S.card * g (∑ x ∈ S, wt n m x)
  let W := fun (n : ℕ) (m : Multiset ℕ) (V : Finset ↥(labels m)) =>
    c * (alt n m V)^2 + ∑ x ∈ V, if wt n m x ≤ 24/1000
      then wt n m x * (alt n m (V.erase x))^2 else 0
  let pos := fun (n : ℕ) (m : Multiset ℕ) => W n m Finset.univ
  let signed := fun (n : ℕ) (m : Multiset ℕ) => (-1:ℝ)^m.card * pos n m
  have hL : vanish (fun κ n s h => D κ n s h (L n) (L n)) := by
    intro ε he
    obtain ⟨a,ha,A⟩ := Conjectures.TwinPrimes.OddtwinLowNonemptyRows F h2 c hc (ε/2) (by positivity)
    obtain ⟨b,hb,B⟩ := Conjectures.TwinPrimes.OddtwinLowEmptyPair F h2 c hc (ε/2) (by positivity)
    refine ⟨min a b,lt_min ha hb,fun κ hκ hk => ?_⟩
    filter_upwards [A κ hκ (le_min_iff.mp hk).1, B κ hκ (le_min_iff.mp hk).2] with n hn hm
    intro s h hg
    have aux (x y : ℝ) (h1 : |x-y| ≤ ε/2) (h2 : |y| ≤ ε/2) : |x| ≤ ε := by
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    exact aux _ _ (hn s h hg) (hm s h hg)
  refine ⟨hL,?_⟩
  intro ε he
  obtain ⟨K,hK,t,ht,hT⟩ := Conjectures.TwinPrimes.OddtwinLowSquareModel c hc
  let δ := ε / 10
  have hd : 0 < δ := by unfold δ; positivity
  let r := min (1/100:ℝ) (δ/(4*K))
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1/100 := min_le_left _ _
  have hr2 : r * (4*K) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let b := (1-r)/4
  have hb : 238/1000 ≤ b := by unfold b; linarith
  have hb' : b < 1/4 := by unfold b; linarith
  let four := fun (n : ℕ) (m : Multiset ℕ) =>
    if m.card = 4 ∧ ∀ i ∈ m, b*(n:ℝ) ≤ (i:ℝ) then (1:ℝ) else 0
  obtain ⟨a,ha,A⟩ := hL δ hd
  obtain ⟨d,hD,D1⟩ := Conjectures.TwinPrimes.OddtwinLowClosedSwap F h2 c hc δ hd
  obtain ⟨e,hE,E1⟩ := SmallHalf.unsigned F h2 c hc δ hd
  obtain ⟨f,hF,F1⟩ := Conjectures.TwinPrimes.OddtwinLowFourRemoval F h2 c hc b hb hb' δ hd
  obtain ⟨i,hI,I1⟩ := Conjectures.TwinPrimes.OddtwinLowSquareRemainder F h2 c hc b hb hb' δ hd
  obtain ⟨j,hJ,J1⟩ := Conjectures.TwinPrimes.OddtwinLowSquareComparison F h2 c hc b hb hb' δ hd
  refine ⟨min t (min a (min d (min e (min f (min i j))))),by positivity,fun κ hk hk' => ?_⟩
  simp only [le_min_iff] at hk'
  obtain ⟨kt,ka,kd,ke,kf,ki,kj⟩ := hk'
  filter_upwards [hT κ hk kt,A κ hk ka,D1 κ hk kd,E1 κ hk ke,F1 κ hk kf,I1 κ hk ki,J1 κ hk kj,
    Conjectures.TwinPrimes.OddtwinLowFourModel b hb hb'] with n tn an dn en fn' inn jn mn
  intro s h hg
  have ht1 : model κ n (pos n) ≤ K := tn
  have hm : 0 ≤ model κ n (four n) ∧ model κ n (four n) ≤ 4*(1-4*b)^3 := mn κ
  have hm' : model κ n (four n) * model κ n (pos n) ≤ δ := by
    have h3 : r^3 ≤ r := by
      simpa using pow_le_pow_of_le_one hr.le (by linarith : r ≤ 1) (show 1 ≤ 3 by decide)
    refine (mul_le_mul_of_nonneg_left ht1 hm.1).trans ((mul_le_mul_of_nonneg_right hm.2 hK.le).trans ?_)
    rw [show 1-4*b = r by unfold b;ring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 4)) hK.le).trans (by linarith)
  have hj : |D κ n s h (four n) (signed n)| ≤ 2*δ :=
    (show |D κ n s h (four n) (signed n)| ≤ model κ n (four n)*model κ n (pos n)+δ from
      jn s h hg).trans (by linarith only [hm'])
  have aux (x y p q w z : ℝ)
      (hl : |x| ≤ δ) (hs : |p-x-y| ≤ δ) (hq : |q| ≤ δ)
      (hw : |p-q-2*w| ≤ δ) (hz : |w+z| ≤ δ) (hzz : |z| ≤ 2*δ) : |y| ≤ ε := by
    rw [abs_le] at hl hs hq hw hz hzz ⊢
    unfold δ at hl hs hq hw hz hzz
    constructor <;> linarith only [hl,hs,hq,hw,hz,hzz]
  exact aux (D κ n s h (L n) (L n)) (D κ n s h (H n) (L n)) (D κ n s h prime (L n))
    (D κ n s h (Q n) (L n)) (D κ n s h (four n) (L n)) (D κ n s h (four n) (signed n))
    (an s h hg) (dn s h hg) (en s h hg) (fn' s h hg) (inn s h hg) hj


set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem Conjectures.TwinPrimes.OddtwinFlatKernelCancellation : (by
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
    let M : Set ℝ := Set.Ico (1/3) (19/40)
    let flat := fun (n : ℕ) => Z n M (fun _ => 1)
    ∀ k : ℝ, vanish (fun κ n s h => k * D κ n s h (flat n) (flat n))) := by
  classical
  intro F _ _ h2 q sing enc good labels wt Z y typ emp vanish model dir D M flat k
  let I : Set ℝ := Set.Ico (6/25) (19/40)
  let Zc := fun (n : ℕ) (c : ℝ) (I : Set ℝ) => Z n I (fun t => t-c)
  let L : Set ℝ := Set.Ico 0 (6/25)
  let H : Set ℝ := Set.Icc (6/25) (1/2)
  let B : Set ℝ := Set.Icc (19/40) (1/2)
  let A : Set ℝ := Set.Iic (1/2)
  let P := fun m : Multiset ℕ => if m.card = 1 then (1:ℝ) else 0
  let diag := fun (c : ℝ) (T : Set ℝ) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
    D κ n s h (Zc n c T) (Zc n c T)
  have sym (κ n s h x y) : D κ n s h x y = D κ n s h y x := by
    unfold D
    rw [add_comm]
  have lin (κ n s h) (x u v w : Multiset ℕ → ℝ) (hx : ∀ m, x m = u m + v m) :
      D κ n s h x w = D κ n s h u w + D κ n s h v w := by
    have ex : emp κ n s h x w = emp κ n s h u w + emp κ n s h v w := by
      unfold emp
      rw [← mul_add,← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only
      split
      · rw [hx,add_mul]
      · simp
    have ey : emp κ n s h w x = emp κ n s h w u + emp κ n s h w v := by
      unfold emp
      rw [← mul_add,← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only
      split
      · rw [hx,mul_add]
      · simp
    have mx : model κ n x = model κ n u + model κ n v := by
      unfold model
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by rw [hx,mul_add]
    unfold D dir
    rw [ex,ey,mx]
    ring
  have quad (κ n s h) (x u v : Multiset ℕ → ℝ) (hx : ∀ m, x m = u m + v m) :
      D κ n s h x x = D κ n s h u u + 2 * D κ n s h u v + D κ n s h v v := by
    rw [lin κ n s h x u v x hx,sym κ n s h u x,sym κ n s h v x,
      lin κ n s h x u v u hx,lin κ n s h x u v v hx,sym κ n s h v u]
    ring
  have za (n : ℕ) (d : ℝ) (m : Multiset ℕ) :
      Zc n d A m = Zc n d H m + Zc n d L m := by
    unfold Zc Z
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U _ => ?_
    have ht : 0 ≤ ∑ x ∈ U, wt n m x := Finset.sum_nonneg fun x _ => by unfold wt; positivity
    dsimp only
    simp only [A,H,L,Set.mem_Iic,Set.mem_Icc,Set.mem_Ico]
    by_cases h : (∑ x ∈ U, wt n m x) < 6/25
    · have hu : (∑ x ∈ U, wt n m x) ≤ 1/2 := by linarith
      simp only [h,ht,hu,not_le.mpr h, false_and, true_and, ite_true, ite_false, zero_add]
    · simp only [h,le_of_not_gt h, true_and, and_false, ite_false, add_zero]
  have zh (n : ℕ) (d : ℝ) (m : Multiset ℕ) :
      Zc n d H m = Zc n d I m + Zc n d B m := by
    unfold Zc Z
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U _ => ?_
    dsimp only
    simp only [H,I,B,Set.mem_Icc,Set.mem_Ico]
    by_cases h : (∑ x ∈ U, wt n m x) < 19/40
    · have hu : (∑ x ∈ U, wt n m x) ≤ 1/2 := by linarith
      simp only [h,hu,not_le.mpr h, and_true, ite_false, add_zero]
    · have hl : 6/25 ≤ (∑ x ∈ U, wt n m x) := by linarith
      simp only [h,hl,le_of_not_gt h,true_and,and_false,ite_false,zero_add]
  have zm (n : ℕ) (d : ℝ) (m : Multiset ℕ) :
      Zc n d M m = Zc n (d+1) M m + flat n m := by
    unfold flat Zc Z
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U _ => ?_
    dsimp only
    split <;> ring
  have comp (d : ℝ) (hd : 0 < d) :
      vanish (fun κ n s h => D κ n s h P P - diag d M κ n s h) := by
    have hp : vanish (fun κ n s h => D κ n s h P P - diag d A κ n s h) :=
      Conjectures.TwinPrimes.OddtwinPrimeToHalfBand F h2 d hd
    have hs : vanish (diag d L) ∧ vanish (fun κ n s h => D κ n s h (Zc n d H) (Zc n d L)) :=
      smallFlat F h2 d hd
    have hu : vanish (diag d B) ∧ vanish (fun κ n s h => D κ n s h (Zc n d I) (Zc n d B)) :=
      Conjectures.TwinPrimes.OddtwinUpperBandElimination F h2 d hd
    have hl : vanish (fun κ n s h => diag d I κ n s h - diag d M κ n s h) :=
      Conjectures.TwinPrimes.OddtwinLowerBandCompression F h2 d hd
    have hv := Hat.van_add hp (Hat.van_add hs.1 (Hat.van_add (Hat.van_mul 2 hs.2)
      (Hat.van_add hu.1 (Hat.van_add (Hat.van_mul 2 hu.2) hl))))
    intro ε he
    obtain ⟨r,hr,R⟩ := hv ε he
    refine ⟨r,hr,fun κ hk hkr => ?_⟩
    filter_upwards [R κ hk hkr] with n hn s h hh
    have z := hn s h hh
    dsimp only [diag] at z ⊢
    rw [quad κ n s h _ _ _ (za n d),quad κ n s h _ _ _ (zh n d)] at z
    convert z using 2
    ring
  have flatV : vanish (fun κ n s h => D κ n s h (flat n) (flat n)) := by
    have hv := Hat.van_add (Hat.van_mul (-1/2) (comp 1 (by norm_num)))
      (Hat.van_add (comp (1+1) (by norm_num)) (Hat.van_mul (-1/2) (comp (1+1+1) (by norm_num))))
    intro ε he
    obtain ⟨r,hr,R⟩ := hv ε he
    refine ⟨r,hr,fun κ hk hkr => ?_⟩
    filter_upwards [R κ hk hkr] with n hn s h hh
    have z := hn s h hh
    dsimp only [diag] at z
    rw [quad κ n s h _ _ _ (zm n 1),quad κ n s h _ _ _ (zm n (1+1)),
      lin κ n s h _ _ _ (flat n) (zm n (1+1))] at z
    convert z using 2
    ring
  exact Hat.van_mul k flatV
