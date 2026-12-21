import Conjectures.TwinPrimes.OddtwinHatUnsignedAverage.Lift
open scoped BigOperators Classical Polynomial
open Polynomial Finset Filter UniqueFactorizationMonoid
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.Mark DswCubicOT.Certs.Char3
open DswCubicOT.Char3ClosureAssembly DswCubicOT.RoughDiscrepancy
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Char3UnsignedClosure
open Conjectures.Goldbach.DswCubic.Prop26Bridge
open DswCubicOT.WeightedBox MinimalCell
open HatBox
set_option maxHeartbeats 4000000 in
theorem Conjectures.TwinPrimes.OddtwinHatUnsignedAverage : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    ∀ i j : ℕ, 2400 ≤ j → j ≤ i → i < 3420 →
    7200 - 2*(j+1) < 6*(7200 - 2*(i+1)) →
    2*(7200 - 2*(j+1)) < 3*j → 4*(7200 - 2*(j+1)) < 3*(7200-i-1) →
    ∀ a b : ℕ, a < 2 → b < 2 →
    let A := (7200 - 2*(j+1) : ℕ)
    let B := (7200 - 2*(i+1) : ℕ)
    ∀ m : ℕ, 0 < m → ∀ ξ : ℝ, 0 < ξ → ξ < (A:ℝ)/7200 →
    5*ξ < (6*(B:ℝ)-(A:ℝ))/7200 →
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
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let box := fun i : ℕ => Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
    let joint := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f : Multiset ℕ → Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) (typ Y) else 0
    let hat := fun (i a : ℕ) (t : ℝ) =>
      if a = 0 then (i:ℝ)+1-7200*t else 7200*t-i
    let cutX := (A:ℝ)/7200 - ξ
    let cutY := (B:ℝ)/7200 - ξ
    let H := cutX / (2*(3+1/(m:ℝ)))
    let gap := H / (m:ℝ)
    let height := fun r : Fin m => ((r.val:ℝ)+1)*gap
    let d := fun r : Fin m => cutX - 2*H - 2*height r
    let alpha := fun r : Fin m => d r / ∑ t : Fin m, d t
    let mass := fun (n : ℕ) (X : Multiset ℕ) (S : Finset ↥(labels X)) => ∑ x ∈ S, wt n X x
    let gate := fun (n : ℕ) (X : Multiset ℕ) (r : Fin m) =>
      if ∀ x ∈ X, d r ≤ (x:ℝ)/n then alpha r else 0
    let PX := fun (n : ℕ) (X : Multiset ℕ) =>
      ∑ S : Finset ↥(labels X), if (∀ x ∈ S, cutX ≤ wt n X x) ∧ mass n X S ∈ box i
        then hat i a (mass n X S) else 0
    let P := fun (n : ℕ) (Y : Multiset ℕ) (U : Finset ↥(labels Y)) (r : Fin m) =>
      ∑ V : Finset ↥(labels Y), if Disjoint V U then
        (-1:ℝ)^V.card * min 1 (max (height r - mass n Y V) 0 / gap) else 0
    let major := fun (n : ℕ) (X Y : Multiset ℕ) =>
      PX n X * ∑ U : Finset ↥(labels Y), if (∀ x ∈ U, cutY ≤ wt n Y x) ∧ mass n Y U ∈ box j
        then hat j b (mass n Y U) * (∑ r : Fin m, gate n X r * P n Y U r)^2 else 0
    let avg := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      (joint κ n s h (major n) + joint κ n s h (fun X Y => major n Y X))/2
    let modelPair := fun (κ : ℝ) (n : ℕ) =>
      model κ n (fun X => model κ n (major n X))
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → avg κ n s h ≤ modelPair κ n + ε) := by
  classical
  intro F _ _ h2 i j hj hji hi _ _ _ a b _ _ A B m hm ξ hξ hξ' _ q sing enc good labels wt y typ model box joint hat cutX cutY H gap height d alpha mass gate PX P major avg modelPair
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

  have hx : 0 < cutX := sub_pos.mpr hξ'
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hH : 0 < H := by unfold H; positivity
  have hg : 0 < gap := by unfold gap; positivity
  have hht (r : Fin m) : height r ≤ H := by
    have hr : (r.val:ℝ)+1 ≤ m := by exact_mod_cast r.isLt
    exact (mul_le_mul_of_nonneg_right hr hg.le).trans_eq (mul_div_cancel₀ _ hm'.ne')
  let R := (j+1:ℝ)/7200 + (H+H)
  have hR : 0 ≤ R := by unfold R; positivity
  have hR' : R < 1/2 := by
    have hA : (A:ℝ) + 2*((j:ℝ)+1) = 7200 := by exact_mod_cast (show A+2*(j+1) = 7200 by unfold A; omega)
    have hhh : H < cutX / 4 := by
      apply div_lt_div_of_pos_left hx (by norm_num)
      linarith [show 0 < 1/(m:ℝ) by positivity]
    unfold R
    unfold cutX at hhh
    linarith only [hhh,hξ,hA]
  let f := fun t : Fin m × Fin m => fun n : ℕ =>
    bundle (wtMark j b cutY n) (probe (height t.1) gap n) (probe (height t.2) gap n)
  let g := fun t : Fin m × Fin m => fun n : ℕ => fun x : Multiset ℕ =>
    PX n x * (gate n x t.1 * gate n x t.2)
  have hx' (n : ℕ) (x : Multiset ℕ) : |PX n x| ≤ 2^x.card := by
    have he := px_bd i a cutX n x
    simp only [wt_eq] at he
    exact he
  have hb (n : ℕ) (x : Multiset ℕ) (r : Fin m) : |gate n x r| ≤ |alpha r| := by
    unfold gate
    split
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  have hg' (t : Fin m × Fin m) (n : ℕ) (x : Multiset ℕ) :
      |g t n x| ≤ (|alpha t.1| * |alpha t.2|) * 2^x.card := by
    unfold g
    rw [abs_mul,abs_mul,mul_comm (|PX n x|)]
    exact mul_le_mul (mul_le_mul (hb n x _) (hb n x _) (abs_nonneg _) (abs_nonneg _))
      (hx' n x) (abs_nonneg _) (by positivity)
  have he (n : ℕ) (x y : Multiset ℕ) :
      major n x y = ∑ t, g t n x * f t n y := by
    have h := HatBox.expand (PX n x)
      (fun U : Finset ↥(TPLowSq.marks y) => wtMark j b cutY n (U.val.map (TPLowSq.len y)))
      (gate n x) (P n y)
    dsimp only [g,f,major,hat]
    simp only [bundle_eq,tr_eq,wt_eq,ite_mul,zero_mul] at h ⊢
    exact h
  have hv := vanishSum (fun t κ n (s : Fˣ) h =>
      empRaw κ n s h (f t n) (g t n) - modelMeasure κ n (f t n) * modelMeasure κ n (g t n))
    (fun t => vanishBundle hq3 hR hR' (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (f t) (g t)
      (fun n => bundle_high n _ _ _ _ _ (wt_sup j b cutY n)
        (probe_sup (hht t.1) gap n) (probe_sup (hht t.2) gap n))
      (fun n => bundle_bd _ _ _ (wt_bd j b cutY n)
        (probe_bd _ gap hg n) (probe_bd _ gap hg n))
      (hg' t)) univ
  intro ε hε
  obtain ⟨k,hk,hv'⟩ := hv ε hε
  refine ⟨k,hk, fun κ hk0 hk' => ?_⟩
  filter_upwards [hv' κ hk0 hk'] with n hn s h hh
  have hjt (z : Fin m × Fin m → Multiset ℕ → Multiset ℕ → ℝ) :
      joint κ n s h (fun x y => ∑ t, z t x y) = ∑ t, joint κ n s h (z t) := by
    dsimp only [joint]
    rw [← Finset.mul_sum,Finset.sum_comm (s := univ) (t := univ) (f := fun t x => _)]
    apply congrArg
    refine Finset.sum_congr rfl fun x _ => ?_
    split <;> simp only [*,↓reduceIte,Finset.sum_const_zero]
  have hj₁ : joint κ n s h (major n) =
      ∑ t, empRaw κ n s⁻¹ (-Polynomial.C ((s:F)⁻¹)*h) (f t n) (g t n) := by
    rw [show major n = _ from funext (fun x => funext (he n x))]
    rw [hjt (fun t x y => g t n x * f t n y)]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact empRaw_inverse hp κ n s h (g t n) (f t n) hh
  have hj₂ : joint κ n s h (fun x y => major n y x) =
      ∑ t, empRaw κ n s h (f t n) (g t n) := by
    simp only [he,mul_comm (g _ n _)]
    exact hjt (fun t x y => f t n x * g t n y)
  have hms (z : Fin m × Fin m → Multiset ℕ → ℝ) :
      model κ n (fun x => ∑ t, z t x) = ∑ t, model κ n (z t) := by
    dsimp only [model]
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have hmc (z : Multiset ℕ → ℝ) (c : ℝ) :
      model κ n (fun x => c * z x) = c * model κ n z := by
    dsimp only [model]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have hmd : modelPair κ n = ∑ t, modelMeasure κ n (f t n) * modelMeasure κ n (g t n) := by
    have hi' (x : Multiset ℕ) : model κ n (major n x) =
        ∑ t, model κ n (f t n) * g t n x := by
      rw [show major n x = _ from funext (he n x),hms (fun t y => g t n x * f t n y)]
      exact Finset.sum_congr rfl fun t _ => (hmc (f t n) (g t n x)).trans (mul_comm _ _)
    dsimp only [modelPair]
    simp only [hi']
    rw [hms (fun t x => model κ n (f t n) * g t n x)]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hd (z : Multiset ℕ → ℝ) : model κ n z = modelMeasure κ n z := model_bridge κ n z
    rw [hmc,hd,hd]
  have h₁ := (abs_le.mp (hn s h hh)).2
  have h₂ := (abs_le.mp (hn s⁻¹ (-Polynomial.C ((s:F)⁻¹)*h) (good_inverse s h hh))).2
  rw [Finset.sum_sub_distrib] at h₁ h₂
  dsimp only [avg]
  rw [hj₁,hj₂,hmd]
  linarith only [h₁,h₂]

