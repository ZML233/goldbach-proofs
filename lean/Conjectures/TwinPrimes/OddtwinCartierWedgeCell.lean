import Conjectures.TwinPrimes.OddtwinCartierWedgeCell.Limit
import Conjectures.TwinPrimes.OddtwinFourMarginCell.Linear

set_option maxHeartbeats 6000000 in
theorem Conjectures.TwinPrimes.OddtwinCartierWedgeCell : (by
  classical
  exact ∀ (p : ℕ) (F : Type) [Field F] [Fintype F] [CharP F p], (p=5 ∨ p=7) →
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
    let box := fun i : ℕ => Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
    ∀ (i j : ℕ), 2400 ≤ j → j ≤ i → i < 3420 →
      (7200+(p-2)*j > p*(i+1)) →
      ∀ c k α β : ℝ, vanish (fun κ n s h =>
        let pair := fun (f g : ℝ → ℝ) => D κ n s h (Z n (box i) f) (Z n (box j) g)
        let t := fun x : ℝ => x-c
        let b := fun x : ℝ => x-1/3
        let o := fun _ : ℝ => (1:ℝ)
        (if i=j then (1:ℝ) else 2) *
          (pair t t - α * pair o b - β * pair b o - k * pair o o))) := by
  classical
  intro p F _ _ _ hp q sing enc good labels wt Z y typ emp vanish model dir D box i j hi hj hu hm
  refine OddtwinFourMarginCellProof.linear F i j ?_
  intro c d hc hd
  have hp3 : 3 ≤ p := by omega
  letI : OddCarrier.Data p := DswRoughEmpty.mkOddData3 F p hp3
  let l : ℝ := j / (7200:ℝ)
  let r : ℝ := ((i:ℝ)+1)/7200
  have hj0 : (2400:ℝ) ≤ j := by exact_mod_cast hi
  have hij : (j:ℝ) ≤ i := by exact_mod_cast hj
  have hi1 : (i:ℝ) ≤ 3419 := by exact_mod_cast (show i ≤ 3419 by omega)
  have hl : 0 < l := by unfold l; linarith only [hj0]
  have hr : r ≤ 19/40 := by unfold r; linarith only [hi1]
  have hI (x : ℝ) (hx : x ∈ box i) : x ∈ Set.Ico l r :=
    ⟨le_trans (by unfold l; linarith only [hij]) hx.1, hx.2⟩
  have hJ (x : ℝ) (hx : x ∈ box j) : x ∈ Set.Ico l r :=
    ⟨hx.1, lt_of_lt_of_le hx.2 (by unfold r; linarith only [hij])⟩
  let f := fun x : ℝ => if x ∈ box i then x-c else 0
  let g := fun x : ℝ => if x ∈ box j then x-d else 0
  let X := fun n : ℕ => Z n (box i) (fun x => x-c)
  let Y := fun n : ℕ => Z n (box j) (fun x => x-d)
  let mix := fun (a b : ℝ) (u v : Multiset ℕ → ℝ) (m : Multiset ℕ) => a * u m + b * v m
  let band := fun (b : ℝ) => Wedge.Band.mk l r (fun x => (1/2)*f x + b*g x) hl hr
  have fit (b : ℝ) : (band b).fit p := by
    refine ⟨hp, ?_⟩
    change (p:ℝ)*r + 1/7200 ≤ 1 + ((p:ℝ)-2)*l
    dsimp only [r, l]
    rcases hp with hp|hp
    · have hx : 5*(i+1)+1 ≤ 7200 + 3*j := by subst p; norm_num at hm; omega
      have hy : (5:ℝ)*(i+1)+1 ≤ 7200 + 3*j := by exact_mod_cast hx
      rw [hp]; push_cast; linarith only [hy]
    · have hx : 7*(i+1)+1 ≤ 7200 + 5*j := by subst p; norm_num at hm; omega
      have hy : (7:ℝ)*(i+1)+1 ≤ 7200 + 5*j := by exact_mod_cast hx
      rw [hp]; push_cast; linarith only [hy]
  have ok (b : ℝ) (hb : |b| ≤ 1/2) : (band b).ok := by
    intro x hx
    change x ∈ Set.Ico l r at hx
    have hp₀ := hl.trans_le hx.1
    have hp₁ := hx.2.trans_le hr
    have hf : |f x| ≤ 1 := by
      unfold f
      split
      · rw [abs_le]; constructor <;> linarith only [hc.1, hc.2, hp₀, hp₁]
      · norm_num
    have hg : |g x| ≤ 1 := by
      unfold g
      split
      · rw [abs_le]; constructor <;> linarith only [hd.1, hd.2, hp₀, hp₁]
      · norm_num
    change |1/2*f x+b*g x| ≤ 1
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith only [hf, mul_le_mul hb hg (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)]
  have mark (b : ℝ) (n : ℕ) :
      Wedge.B n (band b) = mix (1/2) b (X n) (Y n) := by
    funext m
    rw [Wedge.B_as]
    dsimp only [X, Y, mix, Z, labels, wt, TPLowSq.marks]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    have aux (x u : ℝ) :
        u * Wedge.φ (band b) x =
        1/2 * (if x ∈ box i then (if x = 1/2 then (1:ℝ)/2 else 1) * (x-c) * u else 0)
        + b * (if x ∈ box j then (if x = 1/2 then (1:ℝ)/2 else 1) * (x-d) * u else 0) := by
      dsimp only [Wedge.φ, band, f, g]
      by_cases hs : x ∈ Set.Ico l r
      · have hn : x ≠ 1/2 := by linarith only [hs.2, hr]
        rw [ite_eq_left hs]
        simp only [ite_eq_right hn]
        split_ifs <;> ring
      · have hni : x ∉ box i := fun h => hs (hI x h)
        have hnj : x ∉ box j := fun h => hs (hJ x h)
        simp only [ite_eq_right hs, ite_eq_right hni, ite_eq_right hnj]
        ring
    rw [aux] <;> split_ifs <;> rfl
  have decay (b : ℝ) (hb : |b| ≤ 1/2) :
      vanish (fun κ n s h => dir κ n s h (mix (1/2) b (X n) (Y n)) (mix (1/2) b (X n) (Y n))) := by
    intro ε he
    obtain ⟨k, hk, hh⟩ := Wedge.combine (baseChar := p) (band b)
      (by rw [OddCarrier.char_eq]; exact fit b) ε (ok b hb) he
    refine ⟨k, hk, fun κ hκ hκk => ?_⟩
    filter_upwards [hh κ hκ hκk] with n hn
    intro s h hgood
    try dsimp only
    rw [← mark b n]
    exact hn s h hgood
  have linearModel (κ : ℝ) (n : ℕ) (a b : ℝ) (f g : Multiset ℕ → ℝ) :
      model κ n (mix a b f g) = a * model κ n f + b * model κ n g := by
    dsimp only [model, mix]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have empLeft (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (a b : ℝ)
      (f g t : Multiset ℕ → ℝ) :
      emp κ n s h (mix a b f g) t = a * emp κ n s h f t + b * emp κ n s h g t := by
    dsimp only [emp, mix]
    rw [mul_left_comm a, mul_left_comm b, ← mul_add]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    split <;> ring
  have empRight (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (a b : ℝ)
      (f g t : Multiset ℕ → ℝ) :
      emp κ n s h t (mix a b f g) = a * emp κ n s h t f + b * emp κ n s h t g := by
    dsimp only [emp, mix]
    rw [mul_left_comm a, mul_left_comm b, ← mul_add]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    split <;> ring
  intro ε he
  obtain ⟨k, hk, hk'⟩ := decay (1/2) (by norm_num) (ε/2) (by positivity)
  obtain ⟨v, hv, hv'⟩ := decay (-(1/2)) (by norm_num) (ε/2) (by positivity)
  refine ⟨min k v, lt_min hk hv, ?_⟩
  intro κ hκ hκ'
  filter_upwards [hk' κ hκ (hκ'.trans (min_le_left _ _)),
    hv' κ hκ (hκ'.trans (min_le_right _ _))] with n h₁ h₂
  intro s h hh
  let T := fun b : ℝ => mix (1/2) b (X n) (Y n)
  have heq : D κ n s h (X n) (Y n) =
      dir κ n s h (T (1/2)) (T (1/2)) - dir κ n s h (T (-(1/2))) (T (-(1/2))) := by
    dsimp only [D, dir, T]
    simp only [empLeft, empRight, linearModel]
    ring
  change |D κ n s h (X n) (Y n)| ≤ ε
  rw [heq]
  exact (abs_sub _ _).trans ((add_le_add (h₁ s h hh) (h₂ s h hh)).trans_eq (add_halves ε))
