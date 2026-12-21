import Conjectures.TwinPrimes.OddtwinHatLayerDensity
import Conjectures.TwinPrimes.OddtwinHatModelLayers
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer
import Conjectures.TwinPrimes.OddtwinHatUnsignedAverage
import Conjectures.TwinPrimes.OddtwinHatCornerExpansion

open scoped Classical
noncomputable section
private def GoodB {α : Type} (good : ℕ → α → Prop) (f : ℝ → ℕ → α → ℝ) (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
    ∀ᶠ n in Filter.atTop, ∀ z, good n z → |f κ n z| ≤ C + ε

private lemma GoodB.sum {ι α : Type} {good : ℕ → α → Prop} (S : Finset ι)
    (f : ι → ℝ → ℕ → α → ℝ) (C : ι → ℝ) (h : ∀ i ∈ S, GoodB good (f i) (C i)) :
    GoodB good (fun κ n z => ∑ i ∈ S, f i κ n z) (∑ i ∈ S, C i) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ε he
    exact ⟨1,one_pos,fun _ _ _ => Filter.Eventually.of_forall fun _ _ _ => by simp [he.le]⟩
  | @insert i s hi ih =>
    intro ε he
    have hp : 0 < ε/2 := by positivity
    obtain ⟨k,hk,hf⟩ := h i (Finset.mem_insert_self _ _) (ε/2) hp
    obtain ⟨l,hl,hg⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) (ε/2) hp
    refine ⟨min k l,lt_min hk hl,fun κ hκ hc => ?_⟩
    filter_upwards [hf κ hκ (le_min_iff.mp hc).1,hg κ hκ (le_min_iff.mp hc).2] with n ha hb z hz
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (abs_add_le _ _).trans ((add_le_add (ha z hz) (hb z hz)).trans_eq (by ring))

private lemma GoodB.mul {α : Type} {good : ℕ → α → Prop} {f : ℝ → ℕ → α → ℝ} {C : ℝ}
    (r : ℝ) (h : GoodB good f C) : GoodB good (fun κ n z => r*f κ n z) (|r| * C) := by
  intro ε he
  by_cases hr : r = 0
  · exact ⟨1,one_pos,fun _ _ _ => Filter.Eventually.of_forall fun _ _ _ => by simp [hr,he.le]⟩
  have hp := abs_pos.mpr hr
  obtain ⟨k,hk,hf⟩ := h (ε/|r|) (by positivity)
  refine ⟨k,hk,fun κ hκ hc => ?_⟩
  filter_upwards [hf κ hκ hc] with n ha z hz
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (ha z hz) hp.le).trans_eq (by rw [mul_add,mul_div_cancel₀ _ hp.ne'])


private lemma layer_add {ε d m a t C : ℝ} (h₁ : d ≤ C + ε/4)
    (h₂ : m ≤ d + ε/4) (h₃ : a ≤ m + ε/4) (h₄ : |t| ≤ a + ε/4) :
    |t| ≤ C + ε := by linarith

private lemma gb_change {α : Type} {good : ℕ → α → Prop} {f g : ℝ → ℕ → α → ℝ} {C D : ℝ}
    (h : GoodB good f C) (he : ∀ κ n z, g κ n z = f κ n z) (hc : D = C) : GoodB good g D := by
  rw [funext fun κ => funext fun n => funext fun z => he κ n z,hc]
  exact h

private lemma cost_eq (P : Prop) [Decidable P] (corners u v : ℝ) (A : ℕ) :
    6*(71/125)*7200^2 * corners * u * v / ((A:ℝ)^2 * (if P then 2 else 1)) =
      |(if P then (1:ℝ) else 2)| * (corners * (3*(71/125)*7200^2 * u * v / ((A:ℝ)^2))) := by
  split <;> norm_num <;> ring


set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem Conjectures.TwinPrimes.OddtwinSevenBuchstabEnvelope : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] [CharP F 7],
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
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let grid := ((Finset.Ico 2400 3420) ×ˢ (Finset.Ico 2400 3420)).filter (fun p : ℕ × ℕ => p.2 ≤ p.1)
    let c : ℝ := 3781749/10000000
    let k : ℝ := c^2-1426217/10000000
    let step := fun i : ℕ =>
      if 8*(i+1) ≥ 3*7200 then (0:ℝ) else
      let t : ℝ := (i + 1/2 : ℝ)/7200
      let top := min (min (4*t-1) ((3-2*t)/5)) (max ((9-14*t)/8) ((3-t)/6))
      let m := max (365/1000) ((top+t+(1-2*t)/7)/2)
      (⌊(10:ℝ)^7 * ((t-c)*(m-c)-k)/(m-1/3)⌋ : ℝ) / 10^7
    let keep := fun i j : ℕ =>
      i+7200 ≤ 4*(j+1) ∧ 5*i+2*j ≤ 3*7200 ∧ 7200+5*j ≤ 7*(i+1) ∧
      (14*j+8*i ≤ 9*7200 ∨ j+6*i ≤ 3*7200)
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
    let rho := fun i d : ℕ =>
      let top : ℝ := 71/(125*(d:ℝ))
      if i+1 ≤ 2*d then 1/(i:ℝ)
      else max (1/(i:ℝ)) top
    let cost : ℝ := ∑ x ∈ live,
      let i := x.1
      let j := x.2
      let A := 7200-2*(j+1)
      let B := 7200-2*(i+1)
      let w := fun (u v : ℝ) => |(u-c)*(v-c) - step j*(v-1/3) - step i*(u-1/3) - k|
      let corners := ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, w (((j:ℝ)+a)/7200) (((i:ℝ)+b)/7200)
      6*(71/125)*7200^2 * corners * rho i A * rho j B / ((A:ℝ)^2 * (if i=j then 2 else 1))
    ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k₀ →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |S live κ n s h| ≤ cost + ε) := by
  classical
  intro F _ _ hp q sing enc good labels wt Z y typ emp model dir D grid c k step keep live box S rho cost
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have he : ((2:ℕ) : F) = 0 := by simpa using h
    have hh := (CharP.cast_eq_zero_iff F 7 2).mp he
    norm_num at hh
  let G := fun (n : ℕ) (z : Fˣ × Polynomial F) => good n z.1 z.2
  let part := fun (x : ℕ × ℕ) (κ : ℝ) (n : ℕ) (z : Fˣ × Polynomial F) =>
        let i := x.1
        let j := x.2
        let pair := fun (f g : ℝ → ℝ) => D κ n z.1 z.2 (Z n (box i) f) (Z n (box j) g)
        let t := fun x : ℝ => x-c
        let b := fun x : ℝ => x-1/3
        let o := fun _ : ℝ => (1:ℝ)
        (if i=j then (1:ℝ) else 2) *
          (pair t t - step i * pair o b - step j * pair b o - k * pair o o)
  let price := fun (x : ℕ × ℕ) =>
      let i := x.1
      let j := x.2
      let A := 7200-2*(j+1)
      let B := 7200-2*(i+1)
      let w := fun (u v : ℝ) => |(u-c)*(v-c) - step j*(v-1/3) - step i*(u-1/3) - k|
      let corners := ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, w (((j:ℝ)+a)/7200) (((i:ℝ)+b)/7200)
      6*(71/125)*7200^2 * corners * rho i A * rho j B / ((A:ℝ)^2 * (if i=j then 2 else 1))
  have hcell (x : ℕ × ℕ) : x ∈ live → GoodB G (part x) (price x) := by
    rcases x with ⟨i,j⟩
    unfold live grid
    generalize hlo : (2400 : ℕ) = lo, hhi : (3420 : ℕ) = hi
    intro hx
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Ico] at hx
    have hj0 : 2400 ≤ j := hlo.le.trans hx.1.1.2.1
    have hji : j ≤ i := hx.1.2
    have hi1 : i < 3420 := lt_of_lt_of_le hx.1.1.1.2 hhi.ge
    have hkeep : keep i j := hx.2
    dsimp only [keep] at hkeep
    have hcond : 7200 - 2*(j+1) < 6*(7200 - 2*(i+1)) ∧
        2*(7200 - 2*(j+1)) < 3*j ∧ 4*(7200 - 2*(j+1)) < 3*(7200-i-1) := by
      omega
    obtain ⟨hA,hB,hC⟩ := hcond
    let A := 7200-2*(j+1)
    let B := 7200-2*(i+1)
    let C := 3*(71/125)*7200^2 * rho i A * rho j B / ((A:ℝ)^2)
    let hat := fun (i a : ℕ) (t : ℝ) =>
      if a = 0 then (i:ℝ)+1-7200*t else 7200*t-i
    let f := fun (a b : ℕ) (κ : ℝ) (n : ℕ) (z : Fˣ × Polynomial F) =>
      D κ n z.1 z.2 (Z n (box i) (hat i a)) (Z n (box j) (hat j b))
    have hhat (a b : ℕ) (ha : a < 2) (hb : b < 2) : GoodB G (f a b) C := by
      intro ε hε
      have ht : 0 < ε/4 := by positivity
      obtain ⟨m,hm,ξ,hξ,hξa,hξb,k₁,hk₁,H₁⟩ :=
        Conjectures.TwinPrimes.OddtwinHatLayerDensity i j hj0 hji hi1 hA hB hC a b ha hb false (ε/4) ht
      obtain ⟨k₂,hk₂,H₂⟩ :=
        Conjectures.TwinPrimes.OddtwinHatModelLayers i j hj0 hji hi1 hA hB hC a b ha hb m hm ξ hξ hξa hξb (ε/4) ht
      obtain ⟨k₃,hk₃,H₃⟩ :=
        Conjectures.TwinPrimes.OddtwinHatUnsignedAverage F h2 i j hj0 hji hi1 hA hB hC a b ha hb m hm ξ hξ hξa hξb (ε/4) ht
      obtain ⟨k₄,hk₄,H₄⟩ :=
        Conjectures.TwinPrimes.OddtwinHatSquareTransfer F h2 i j hj0 hji hi1 hA hB hC a b ha hb m hm ξ hξ hξa hξb (ε/4) ht
      refine ⟨min (min k₁ k₂) (min k₃ k₄), by positivity, fun κ hκ hk => ?_⟩
      obtain ⟨h12,h34⟩ := le_min_iff.mp hk
      obtain ⟨h1,h2'⟩ := le_min_iff.mp h12
      obtain ⟨h3,h4⟩ := le_min_iff.mp h34
      filter_upwards [H₁ κ hκ h1, H₂ κ hκ h2', H₃ κ hκ h3, H₄ κ hκ h4] with n hd hm' hu hs
      rintro ⟨s,h⟩ hh
      exact layer_add hd hm' (hu s h hh) (hs s h hh)
    let w := fun (y x : ℕ) =>
      let p := ((j:ℝ)+y)/7200
      let qx := ((i:ℝ)+x)/7200
      (p-c)*(qx-c)-step j*(qx-1/3)-step i*(p-1/3)-k
    let total := fun y κ n z => ∑ x ∈ Finset.range 2, w y x * f x y κ n z
    have hrow (y : ℕ) (hy : y ∈ Finset.range 2) :
        GoodB G (total y) (∑ x ∈ Finset.range 2, |w y x| * C) :=
      GoodB.sum (Finset.range 2) (fun x κ n z => w y x * f x y κ n z)
        (fun x => |w y x| * C) (fun x hx => GoodB.mul (w y x)
          (hhat x y (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)))
    have hbound := GoodB.mul (if i=j then (1:ℝ) else 2) (GoodB.sum (Finset.range 2)
      total (fun y => ∑ x ∈ Finset.range 2, |w y x| * C) hrow)
    apply gb_change hbound
    · intro κ n z
      exact congrArg (fun v : ℝ => (if i=j then (1:ℝ) else 2)*v)
        (Conjectures.TwinPrimes.OddtwinHatCornerExpansion F h2 i j hj0 hji hi1 κ n z.1 z.2 c k (step i) (step j))
    · simp_rw [← Finset.sum_mul]
      exact cost_eq (i=j) (∑ y ∈ Finset.range 2, ∑ x ∈ Finset.range 2, |w y x|) (rho i A) (rho j B) A
  intro ε hε
  obtain ⟨k₀,hk₀,H⟩ := GoodB.sum live part price hcell ε hε
  refine ⟨k₀,hk₀,fun κ hκ hk => ?_⟩
  filter_upwards [H κ hκ hk] with n hn s h hh
  exact hn (s,h) hh
