import Conjectures.TwinPrimes.OddtwinHatLayerDensity
import Conjectures.TwinPrimes.OddtwinHatModelLayers
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Sum
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Geometry
import Conjectures.TwinPrimes.OddtwinHatUnsignedAverage.Lift
import Conjectures.Goldbach.DswStepSevenFreeStep

namespace DswStratifiedHatBridge

open scoped BigOperators Classical Polynomial
open Polynomial Finset Filter UniqueFactorizationMonoid
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.Mark DswCubicOT.Certs.Char3
open DswCubicOT.Char3ClosureAssembly DswCubicOT.RoughDiscrepancy
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Char3UnsignedClosure
open Conjectures.Goldbach.DswCubic.Prop26Bridge
open DswCubicOT.WeightedBox MinimalCell HatBox

noncomputable section

private lemma same_if {p q : Prop} {d : Decidable p} {e : Decidable q} {x y : ℝ}
    (h : p ↔ q) : @ite ℝ p d x y = @ite ℝ q e x y := by
  cases propext h
  rw [Subsingleton.elim d e]

private lemma same_if_eq {p q : Prop} {d : Decidable p} {e : Decidable q} {x₁ x₂ y₁ y₂ : ℝ}
    (h : p ↔ q) (hx : x₁ = x₂) (hy : y₁ = y₂) : @ite ℝ p d x₁ y₁ = @ite ℝ q e x₂ y₂ := by
  subst hx; subst hy; exact same_if h

private lemma joint_abs_bound {F : Type} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (hh : Hat.good n s h)
    (S M : Multiset ℕ → Multiset ℕ → ℝ) (hS : ∀ x y, |S x y| ≤ M x y) :
    |Hat.joint κ n s h S| ≤ Hat.joint κ n s h M := by
  have hsing : 0 < Hat.sing h := by
    change 0 < TubeSieve.series h
    rw [TubeSieve.series_eq]
    exact TubeSieve.sing_pos (TubeSieve.parity h2) hh.1
  have hc : 0 ≤ (n : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ n * Hat.sing h) := by positivity
  unfold Hat.joint
  rw [abs_mul, abs_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) hc
  refine sum_le_sum fun x _ => ?_
  dsimp only
  split
  · exact hS _ _
  · exact abs_zero.le

private lemma directed_transfer : (by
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
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h →
        |Hat.emp κ n s h (Hat.plain i a 0 n) (Hat.plain j b 0 n)| ≤ joint κ n s h (major n) + ε) := by
  classical
  intro F _ _ h2 i j hj hji hi h6 h3 h4 a b _ _ A B m hm ξ hξ hA hAB
  intro q sing enc good labels wt y typ box joint hat cutX cutY H gap height d alpha mass gate PX P major
  obtain ⟨hx, hy, hg, hxl, hxe, hyl, hye, hh, _, ha, hd⟩ :=
    Hat.geometry i j hj hji hi h6 h3 h4 m hm ξ hξ hA hAB
  have hheight (r : Fin m) : gap ≤ height r ∧ height r < cutY :=
    ⟨Hat.height_ge hg r, (hh r).2⟩
  have hv := Hat.sum_steps F h2 i j a b cutX cutY gap height d alpha
    hx hy hg hxl hxe hyl hye hheight ha hd
  have hpx : PX = Hat.PX i a cutX := by
    funext n X
    dsimp only [PX, Hat.PX]
    refine Finset.sum_congr rfl fun S _ => same_if Iff.rfl
  have hmajor : major = Hat.major i j a b cutX cutY gap height d alpha := by
    funext n X Y
    dsimp only [major, Hat.major]
    rw [hpx]
    congr 1
    refine Finset.sum_congr rfl fun U _ => same_if Iff.rfl
  intro ε hε
  obtain ⟨k, hk, hv'⟩ := hv ε hε
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  filter_upwards [hv' κ hκ hκk] with n hn s h hh
  have he : |Hat.emp κ n s h (Hat.plain i a 0 n) (Hat.plain j b 0 n) -
      Hat.joint κ n s h (Hat.signed i j a b cutX cutY gap height d alpha n)| ≤ ε := hn s h hh
  have hmaj := joint_abs_bound h2 κ n s h hh
    (Hat.signed i j a b cutX cutY gap height d alpha n)
    (Hat.major i j a b cutX cutY gap height d alpha n)
    (Hat.signed_bound i j a b cutX cutY gap height d alpha n)
  rw [hmajor]
  calc
    |Hat.emp κ n s h (Hat.plain i a 0 n) (Hat.plain j b 0 n)|
        = |Hat.emp κ n s h (Hat.plain i a 0 n) (Hat.plain j b 0 n) -
            Hat.joint κ n s h (Hat.signed i j a b cutX cutY gap height d alpha n) +
            Hat.joint κ n s h (Hat.signed i j a b cutX cutY gap height d alpha n)| := by
          rw [sub_add_cancel]
    _ ≤ Hat.joint κ n s h (Hat.major i j a b cutX cutY gap height d alpha n) + ε :=
          (abs_add_le _ _).trans ((add_le_add he hmaj).trans_eq (add_comm _ _))

private lemma directed_unsigned_avg : (by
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
    let modelPair := fun (κ : ℝ) (n : ℕ) =>
      model κ n (fun X => model κ n (major n X))
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → joint κ n s h (major n) ≤ modelPair κ n + ε) := by
  classical
  intro F _ _ h2 i j hj hji hi _ _ _ a b _ _ A B m hm ξ hξ hξ' _ q sing enc good labels wt y typ model box joint hat cutX cutY H gap height d alpha mass gate PX P major modelPair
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
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hH : 0 < H := by unfold H; positivity
  have hg : 0 < gap := by unfold gap; positivity
  have hht (r : Fin m) : height r ≤ H := by
    have hr : (r.val : ℝ) + 1 ≤ m := by exact_mod_cast r.isLt
    exact (mul_le_mul_of_nonneg_right hr hg.le).trans_eq (mul_div_cancel₀ _ hm'.ne')
  let R := (j + 1 : ℝ) / 7200 + (H + H)
  have hR : 0 ≤ R := by unfold R; positivity
  have hR' : R < 1 / 2 := by
    have hA : (A : ℝ) + 2 * ((j : ℝ) + 1) = 7200 := by
      exact_mod_cast (show A + 2 * (j + 1) = 7200 by unfold A; omega)
    have hhh : H < cutX / 4 := by
      apply div_lt_div_of_pos_left hx (by norm_num)
      linarith [show 0 < 1 / (m : ℝ) by positivity]
    unfold R
    unfold cutX at hhh
    linarith only [hhh, hξ, hA]
  let f := fun t : Fin m × Fin m => fun n : ℕ =>
    bundle (wtMark j b cutY n) (probe (height t.1) gap n) (probe (height t.2) gap n)
  let g := fun t : Fin m × Fin m => fun n : ℕ => fun x : Multiset ℕ =>
    PX n x * (gate n x t.1 * gate n x t.2)
  have hx' (n : ℕ) (x : Multiset ℕ) : |PX n x| ≤ 2 ^ x.card := by
    have he := px_bd i a cutX n x
    simp only [wt_eq] at he
    exact he
  have hb (n : ℕ) (x : Multiset ℕ) (r : Fin m) : |gate n x r| ≤ |alpha r| := by
    unfold gate
    split
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  have hg' (t : Fin m × Fin m) (n : ℕ) (x : Multiset ℕ) :
      |g t n x| ≤ (|alpha t.1| * |alpha t.2|) * 2 ^ x.card := by
    unfold g
    rw [abs_mul, abs_mul, mul_comm (|PX n x|)]
    exact mul_le_mul (mul_le_mul (hb n x _) (hb n x _) (abs_nonneg _) (abs_nonneg _))
      (hx' n x) (abs_nonneg _) (by positivity)
  have he (n : ℕ) (x y : Multiset ℕ) :
      major n x y = ∑ t, g t n x * f t n y := by
    have h := HatBox.expand (PX n x)
      (fun U : Finset ↥(TPLowSq.marks y) => wtMark j b cutY n (U.val.map (TPLowSq.len y)))
      (gate n x) (P n y)
    dsimp only [g, f, major, hat]
    simp only [bundle_eq, tr_eq, wt_eq, ite_mul, zero_mul] at h ⊢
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
  obtain ⟨k, hk, hv'⟩ := hv ε hε
  refine ⟨k, hk, fun κ hk0 hk' => ?_⟩
  filter_upwards [hv' κ hk0 hk'] with n hn s h hh
  have hjt (z : Fin m × Fin m → Multiset ℕ → Multiset ℕ → ℝ) :
      joint κ n s h (fun x y => ∑ t, z t x y) = ∑ t, joint κ n s h (z t) := by
    dsimp only [joint]
    rw [← Finset.mul_sum, Finset.sum_comm (s := univ) (t := univ) (f := fun t x => _)]
    apply congrArg
    refine Finset.sum_congr rfl fun x _ => ?_
    split <;> simp only [*, Finset.sum_const_zero]
  have hj₁ : joint κ n s h (major n) =
      ∑ t, empRaw κ n s⁻¹ (-Polynomial.C ((s : F)⁻¹) * h) (f t n) (g t n) := by
    rw [show major n = _ from funext (fun x => funext (he n x))]
    rw [hjt (fun t x y => g t n x * f t n y)]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact empRaw_inverse hp κ n s h (g t n) (f t n) hh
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
      rw [show major n x = _ from funext (he n x), hms (fun t y => g t n x * f t n y)]
      exact Finset.sum_congr rfl fun t _ => (hmc (f t n) (g t n x)).trans (mul_comm _ _)
    dsimp only [modelPair]
    simp only [hi']
    rw [hms (fun t x => model κ n (f t n) * g t n x)]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hd (z : Multiset ℕ → ℝ) : model κ n z = modelMeasure κ n z := model_bridge κ n z
    rw [hmc, hd, hd]
  have h₂ := (abs_le.mp (hn s⁻¹ (-Polynomial.C ((s : F)⁻¹) * h) (good_inverse s h hh))).2
  rw [Finset.sum_sub_distrib] at h₂
  rw [hj₁, hmd]
  linarith only [h₂]

private def rhoCoarse (r d : ℕ) : ℝ :=
  let top : ℝ := 71 / (125 * (d : ℝ))
  if r + 1 ≤ 2 * d then 1 / (r : ℝ)
  else max (1 / (r : ℝ)) top

private theorem chain_quarters {ε x y z w t : ℝ}
    (h₁ : x ≤ y + ε / 4) (h₂ : y ≤ z + ε / 4)
    (h₃ : z ≤ w + ε / 4) (h₄ : w ≤ t + ε / 4) : x ≤ t + ε := by
  linarith

set_option maxHeartbeats 1800000 in
private lemma directed_hat_corner (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (i j : ℕ) (hj : 2400 ≤ j) (hji : j ≤ i) (hi : i < 3420)
    (h6 : 7200 - 2 * (j + 1) < 6 * (7200 - 2 * (i + 1)))
    (h3 : 2 * (7200 - 2 * (j + 1)) < 3 * j)
    (h4 : 4 * (7200 - 2 * (j + 1)) < 3 * (7200 - i - 1))
    (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    let An := 7200 - 2 * (j + 1)
    let Bn := 7200 - 2 * (i + 1)
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ (s : Fˣ) (h : Polynomial F), Hat.good n s h →
        |Hat.emp κ n s h (Hat.plain i a 0 n) (Hat.plain j b 0 n)| ≤
          3 * (71 / 125) * 7200 ^ 2 * rhoCoarse i An * rhoCoarse j Bn / ((An : ℝ) ^ 2) + ε := by
  intro An Bn ε hε
  have hq : 0 < ε / 4 := by positivity
  obtain ⟨m, hm, ξ, hξ, hx, hy, k₁, hk₁, hd⟩ :=
    Conjectures.TwinPrimes.OddtwinHatLayerDensity i j hj hji hi h6 h3 h4 a b ha hb false (ε / 4) hq
  obtain ⟨k₂, hk₂, hl⟩ :=
    Conjectures.TwinPrimes.OddtwinHatModelLayers i j hj hji hi h6 h3 h4 a b ha hb m hm ξ hξ hx hy (ε / 4) hq
  obtain ⟨k₃, hk₃, ht⟩ :=
    directed_transfer F h2 i j hj hji hi h6 h3 h4 a b ha hb m hm ξ hξ hx hy (ε / 4) hq
  obtain ⟨k₄, hk₄, hav⟩ :=
    directed_unsigned_avg F h2 i j hj hji hi h6 h3 h4 a b ha hb m hm ξ hξ hx hy (ε / 4) hq
  refine ⟨min (min k₁ k₂) (min k₃ k₄), lt_min (lt_min hk₁ hk₂) (lt_min hk₃ hk₄), ?_⟩
  intro κ hκ hle
  obtain ⟨hl₁, hl₂⟩ := le_min_iff.mp (le_min_iff.mp hle).1
  obtain ⟨hl₃, hl₄⟩ := le_min_iff.mp (le_min_iff.mp hle).2
  filter_upwards [hd κ hκ hl₁, hl κ hκ hl₂, ht κ hκ hl₃, hav κ hκ hl₄]
    with n hdn hln htn han s h hh
  exact chain_quarters (ε := ε) (htn s h hh) (han s h hh) hln hdn

private lemma raw_eq_plain (r a n : ℕ) :
    SubRectSelected.raw (Set.Ico ((r : ℝ) / 7200) (((r : ℝ) + 1) / 7200)) (Hat.hat r a) n =
      Hat.plain r a 0 n := by
  funext m
  unfold SubRectSelected.raw Hat.plain
  refine Finset.sum_congr rfl fun U _ => ?_
  have h0 : ∀ x ∈ U, (0 : ℝ) ≤ (x.1.1 : ℝ) / n := fun _ _ => by positivity
  exact same_if ⟨fun ht => ⟨h0, ht⟩, fun ht => ht.2⟩

private lemma C_eq_mul_rhoCoarse (r d : ℕ) (hd : 0 < d) :
    (if ((r : ℝ) + 1) / 7200 ≤ 2 * ((d : ℝ) / 7200) then (7200 : ℝ) / (r : ℝ)
      else max ((7200 : ℝ) / (r : ℝ)) (71 / (125 * ((d : ℝ) / 7200)))) =
    7200 * rhoCoarse r d := by
  unfold rhoCoarse
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hcond : (((r : ℝ) + 1) / 7200 ≤ 2 * ((d : ℝ) / 7200)) ↔ (r + 1 ≤ 2 * d) := by
    constructor
    · intro h
      have h1 : (r : ℝ) + 1 ≤ 2 * (d : ℝ) := by linarith
      exact_mod_cast h1
    · intro h
      have h1 : (r : ℝ) + 1 ≤ 2 * (d : ℝ) := by exact_mod_cast h
      linarith
  by_cases hc : r + 1 ≤ 2 * d
  · rw [if_pos (hcond.mpr hc), if_pos hc]
    ring
  · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 7200)]
    congr 1
    · ring
    · field_simp [hdR.ne']

private lemma bound_eq_target (i j : ℕ) (hj : 2400 ≤ j) (hji : j ≤ i) (hi : i < 3420) :
    let A := 1 - 2 * ((j : ℝ) + 1) / 7200
    let B := 1 - 2 * ((i : ℝ) + 1) / 7200
    let An := 7200 - 2 * (j + 1)
    let Bn := 7200 - 2 * (i + 1)
    let C := fun (r d : ℝ) => if (r + 1) / 7200 ≤ 2 * d then 7200 / r else max (7200 / r) (71 / (125 * d))
    3 * (71 / 125) * 7200 ^ 2 * rhoCoarse i An * rhoCoarse j Bn / ((An : ℝ) ^ 2) =
      3 * (71 / 125) * C i A * C j B / (A ^ 2 * 7200 ^ 2) := by
  intro A B An Bn C
  have hAn_pos : 0 < An := by unfold An; omega
  have hBn_pos : 0 < Bn := by unfold Bn; omega
  have hA_eq : A = (An : ℝ) / 7200 := by
    unfold A An
    have hle : 2 * (j + 1) ≤ 7200 := by omega
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hB_eq : B = (Bn : ℝ) / 7200 := by
    unfold B Bn
    have hle : 2 * (i + 1) ≤ 7200 := by omega
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hCi : C (i : ℝ) A = 7200 * rhoCoarse i An := by
    dsimp only [C]
    rw [hA_eq]
    exact C_eq_mul_rhoCoarse i An hAn_pos
  have hCj : C (j : ℝ) B = 7200 * rhoCoarse j Bn := by
    dsimp only [C]
    rw [hB_eq]
    exact C_eq_mul_rhoCoarse j Bn hBn_pos
  have hAnR : (An : ℝ) ≠ 0 := by exact_mod_cast hAn_pos.ne'
  rw [hCi, hCj, hA_eq]
  field_simp [hAnR]

end
end DswStratifiedHatBridge

set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.DswStepStratifiedHatBridge : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun a => (Polynomial.X : Polynomial K)^n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val)
    let upto := fun n : ℕ => (Finset.range (n+1)).biUnion M
    let rough := fun y (X : Polynomial K) => Squarefree X ∧ ∀ P ∈ upto y, Irreducible P → ¬ P ∣ X
    let S := fun h : Polynomial K => ∏' P : {P : Polynomial K // P.Monic ∧ Irreducible P},
      let x : ℝ := q ^ P.val.natDegree
      if P.val ∣ h then (1 - 1/x)⁻¹ else 1 - 1/(x-1)^2
    let Z := fun (n : ℕ) (s t : ℝ) (w : ℝ → ℝ) (X : Polynomial K) =>
      ∑ D ∈ (upto n).filter (fun D => D ∣ X ∧ s*n ≤ (D.natDegree : ℝ) ∧ (D.natDegree : ℝ) < t*n),
        w (D.natDegree / (n:ℝ)) * (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors (X/D)).card
    5 ≤ ringChar K → ∀ i j : ℕ, 2400 ≤ j → j ≤ i → i < 3420 →
    let A := 1 - 2*((j:ℝ)+1)/7200
    let B := 1 - 2*((i:ℝ)+1)/7200
    6*B > A → 2*A < 3*(j:ℝ)/7200 → 4*A < 3*(1-((i:ℝ)+1)/7200) →
    let C := fun (r d : ℝ) => if (r+1)/7200 ≤ 2*d then 7200/r else max (7200/r) (71/(125*d))
    let hat := fun (r : ℝ) (b : Bool) (x : ℝ) => if b then 7200*x-r else r+1-7200*x
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a : K, a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
      (h - Polynomial.C (1-a) * Polynomial.X ^ n).natDegree < n →
      let D := fun (f g : Polynomial K → ℝ) => ((n:ℝ)^2 / (q^n * S h)) *
        ∑ X ∈ M n, let Y := Polynomial.C a * X + h
                   if rough ⌊κ*n⌋₊ (X*Y) then f X * g Y else 0
      ∀ b c : Bool,
        |D (Z n ((i:ℝ)/7200) (((i:ℝ)+1)/7200) (hat i b))
           (Z n ((j:ℝ)/7200) (((j:ℝ)+1)/7200) (hat j c))| ≤
        3*(71/125)*C i A * C j B / (A^2 * 7200^2) + ε) := by
  classical
  intro K _ _ q M upto rough S Z hchar i j hj hji hi A B h6 h3 h4 C hat ε hε
  have h2 : (2 : K) ≠ 0 := by
    intro h0
    have hc : ((2 : ℕ) : K) = 0 := by exact_mod_cast h0
    have hd : ringChar K ∣ 2 := (ringChar.spec K 2).mp hc
    have hle : ringChar K ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    omega
  have hAn_nat : 7200 - 2 * (j + 1) < 6 * (7200 - 2 * (i + 1)) := by
    have hA' : A = ((7200 - 2 * (j + 1) : ℕ) : ℝ) / 7200 := by
      unfold A; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hB' : B = ((7200 - 2 * (i + 1) : ℕ) : ℝ) / 7200 := by
      unfold B; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hR : ((7200 - 2 * (j + 1) : ℕ) : ℝ) < 6 * ((7200 - 2 * (i + 1) : ℕ) : ℝ) := by
      rw [hA', hB'] at h6; linarith
    exact_mod_cast hR
  have h3_nat : 2 * (7200 - 2 * (j + 1)) < 3 * j := by
    have hA' : A = ((7200 - 2 * (j + 1) : ℕ) : ℝ) / 7200 := by
      unfold A; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hR : 2 * ((7200 - 2 * (j + 1) : ℕ) : ℝ) < 3 * (j : ℝ) := by
      rw [hA'] at h3; linarith
    exact_mod_cast hR
  have h4_nat : 4 * (7200 - 2 * (j + 1)) < 3 * (7200 - i - 1) := by
    have hA' : A = ((7200 - 2 * (j + 1) : ℕ) : ℝ) / 7200 := by
      unfold A; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hI' : 1 - ((i : ℝ) + 1) / 7200 = ((7200 - i - 1 : ℕ) : ℝ) / 7200 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hR : 4 * ((7200 - 2 * (j + 1) : ℕ) : ℝ) < 3 * ((7200 - i - 1 : ℕ) : ℝ) := by
      rw [hA', hI'] at h4; linarith
    exact_mod_cast hR
  have hcorner (a₀ b₀ : ℕ) (ha₀ : a₀ < 2) (hb₀ : b₀ < 2) :=
    DswStratifiedHatBridge.directed_hat_corner K h2 i j hj hji hi hAn_nat h3_nat h4_nat a₀ b₀ ha₀ hb₀ ε hε
  obtain ⟨k00, hk00, H00⟩ := hcorner 0 0 (by omega) (by omega)
  obtain ⟨k01, hk01, H01⟩ := hcorner 0 1 (by omega) (by omega)
  obtain ⟨k10, hk10, H10⟩ := hcorner 1 0 (by omega) (by omega)
  obtain ⟨k11, hk11, H11⟩ := hcorner 1 1 (by omega) (by omega)
  refine ⟨min (min (min k00 k01) (min k10 k11)) (1 / 2),
    lt_min (lt_min (lt_min hk00 hk01) (lt_min hk10 hk11)) (by norm_num),
    fun κ hκ hκk => ?_⟩
  have hκ1 : κ < 1 / 2 := lt_of_lt_of_le hκk (min_le_right _ _)
  have hκ' : κ ≤ min (min k00 k01) (min k10 k11) := (lt_of_lt_of_le hκk (min_le_left _ _)).le
  obtain ⟨hκ0, hκ1'⟩ := le_min_iff.mp hκ'
  obtain ⟨hκ00, hκ01⟩ := le_min_iff.mp hκ0
  obtain ⟨hκ10, hκ11⟩ := le_min_iff.mp hκ1'
  obtain ⟨N00, hN00⟩ := Filter.eventually_atTop.mp (H00 κ hκ hκ00)
  obtain ⟨N01, hN01⟩ := Filter.eventually_atTop.mp (H01 κ hκ hκ01)
  obtain ⟨N10, hN10⟩ := Filter.eventually_atTop.mp (H10 κ hκ hκ10)
  obtain ⟨N11, hN11⟩ := Filter.eventually_atTop.mp (H11 κ hκ hκ11)
  refine ⟨max (max (max N00 N01) (max N10 N11)) 1, fun n hn a ha h hh0 hdeg => ?_⟩
  intro D b c
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn' : max (max N00 N01) (max N10 N11) ≤ n := le_trans (le_max_left _ _) hn
  have hN00' : N00 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn'
  have hN01' : N01 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn'
  have hN10' : N10 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn'
  have hN11' : N11 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn'
  have hsl : ((Units.mk0 a ha : Kˣ) : K) = a := Units.val_mk0 ha
  have hgood : Hat.good n (Units.mk0 a ha) h := by
    refine ⟨hh0, ?_⟩
    rw [hsl, Polynomial.mem_degreeLT]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hdeg)
  let a₀ : ℕ := if b then 1 else 0
  let b₀ : ℕ := if c then 1 else 0
  have hhat_eq (r : ℕ) (fl : Bool) : hat (r : ℝ) fl = Hat.hat r (if fl then 1 else 0) := by
    funext x
    cases fl <;> simp [hat, Hat.hat]
  have hS : S h = Hat.sing h := by
    simp only [S, q, Hat.sing]
    refine tprod_congr fun π => ?_
    simp only [one_div, inv_pow]
  have hsum : ∀ G : Polynomial K → ℝ, (∑ X ∈ M n, G X) = ∑ x : Fin n → K, G (Hat.enc n x) :=
    fun G => Finset.sum_image (fun x _ y _ hxy => OddtwinTerminalStripProof.enc_inj n hxy)
  have hy : Hat.y κ n = ⌊κ * n⌋₊ := by
    unfold Hat.y
    apply min_eq_left
    have hlt : ⌊κ * (n : ℝ)⌋₊ < n := by
      rw [Nat.floor_lt (by positivity)]
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      nlinarith
    omega
  have hpt : ∀ x : Fin n → K,
      (if rough ⌊κ * n⌋₊ (Hat.enc n x * (Polynomial.C a * Hat.enc n x + h)) then
        Z n ((i : ℝ) / 7200) (((i : ℝ) + 1) / 7200) (hat i b) (Hat.enc n x) *
          Z n ((j : ℝ) / 7200) (((j : ℝ) + 1) / 7200) (hat j c) (Polynomial.C a * Hat.enc n x + h) else 0) =
      (if (Polynomial.C ((Units.mk0 a ha : Kˣ) : K) * Hat.enc n x + h).Monic ∧
          (Polynomial.C ((Units.mk0 a ha : Kˣ) : K) * Hat.enc n x + h).natDegree = n ∧
          Squarefree (Hat.enc n x * (Polynomial.C ((Units.mk0 a ha : Kˣ) : K) * Hat.enc n x + h)) ∧
          (∀ d ∈ Hat.typ (Hat.enc n x), Hat.y κ n < d) ∧
          (∀ d ∈ Hat.typ (Polynomial.C ((Units.mk0 a ha : Kˣ) : K) * Hat.enc n x + h), Hat.y κ n < d)
        then Hat.plain i a₀ 0 n (Hat.typ (Hat.enc n x)) *
          Hat.plain j b₀ 0 n (Hat.typ (Polynomial.C ((Units.mk0 a ha : Kˣ) : K) * Hat.enc n x + h)) else 0) := by
    intro x
    obtain ⟨hXm, hXd⟩ := SfsBridge.enc_monicB n x
    obtain ⟨hYm, hYd⟩ := SfsBridge.affine_monicB n a h (Hat.enc n x) hdeg hXm hXd
    rw [hsl, hy]
    have hiff := SfsBridge.rough_iffB ⌊κ * n⌋₊ (Hat.enc n x) (Polynomial.C a * Hat.enc n x + h) hXm hYm
    by_cases hr : rough ⌊κ * n⌋₊ (Hat.enc n x * (Polynomial.C a * Hat.enc n x + h))
    · have hr' := hiff.mp hr
      rw [if_pos hr, if_pos ⟨hYm, hYd, hr'⟩]
      have hXsq : Squarefree (Hat.enc n x) := hr'.1.squarefree_of_dvd (dvd_mul_right _ _)
      have hYsq : Squarefree (Polynomial.C a * Hat.enc n x + h) :=
        hr'.1.squarefree_of_dvd (dvd_mul_left _ _)
      have e1 : Z n ((i : ℝ) / 7200) (((i : ℝ) + 1) / 7200) (hat i b) (Hat.enc n x) =
          Hat.plain i a₀ 0 n (Hat.typ (Hat.enc n x)) := by
        rw [hhat_eq i b]
        exact (SfsBridge.Z_eqB n hn1 _ hXm hXd hXsq _ _ _).trans
          (congrFun (DswStratifiedHatBridge.raw_eq_plain i a₀ n) _)
      have e2 : Z n ((j : ℝ) / 7200) (((j : ℝ) + 1) / 7200) (hat j c) (Polynomial.C a * Hat.enc n x + h) =
          Hat.plain j b₀ 0 n (Hat.typ (Polynomial.C a * Hat.enc n x + h)) := by
        rw [hhat_eq j c]
        exact (SfsBridge.Z_eqB n hn1 _ hYm hYd hYsq _ _ _).trans
          (congrFun (DswStratifiedHatBridge.raw_eq_plain j b₀ n) _)
      rw [e1, e2]
    · rw [if_neg hr, if_neg (fun hc => hr (hiff.mpr hc.2.2))]
  have heq : D (Z n ((i : ℝ) / 7200) (((i : ℝ) + 1) / 7200) (hat i b))
      (Z n ((j : ℝ) / 7200) (((j : ℝ) + 1) / 7200) (hat j c)) =
      Hat.emp κ n (Units.mk0 a ha) h (Hat.plain i a₀ 0 n) (Hat.plain j b₀ 0 n) := by
    simp only [D]
    unfold Hat.emp
    rw [hS, hsum]
    exact congrArg _ (Finset.sum_congr rfl fun x _ => hpt x)
  rw [heq, ← DswStratifiedHatBridge.bound_eq_target i j hj hji hi]
  cases b <;> cases c
  · exact hN00 n hN00' (Units.mk0 a ha) h hgood
  · exact hN01 n hN01' (Units.mk0 a ha) h hgood
  · exact hN10 n hN10' (Units.mk0 a ha) h hgood
  · exact hN11 n hN11' (Units.mk0 a ha) h hgood
