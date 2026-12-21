import Conjectures.TwinPrimes.OddtwinMinimalPrimeCell.Bridge
import Conjectures.TwinPrimes.OddtwinFourMarginCell.Linear
open scoped BigOperators Classical Polynomial
open Polynomial Finset Filter UniqueFactorizationMonoid
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.Mark DswCubicOT.Certs.Char3
open DswCubicOT.Char3ClosureAssembly DswCubicOT.RoughDiscrepancy
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Char3UnsignedClosure
open MinimalCell
set_option maxHeartbeats 5000000 in
theorem Conjectures.TwinPrimes.OddtwinMinimalPrimeCell : (by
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
    let box := fun i : ℕ => Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
    ∀ (i j : ℕ), 2400 ≤ j → j ≤ i → i < 3420 →
      (4*(7200-2*(j+1))>7200 ∧ i+2*(7200-2*(j+1))>7200) →
      ∀ c k α β : ℝ, vanish (fun κ n s h =>
        let pair := fun (f g : ℝ → ℝ) => D κ n s h (Z n (box i) f) (Z n (box j) g)
        let t := fun x : ℝ => x-c
        let b := fun x : ℝ => x-1/3
        let o := fun _ : ℝ => (1:ℝ)
        (if i=j then (1:ℝ) else 2) *
          (pair t t - α * pair o b - β * pair b o - k * pair o o))) := by
  classical
  intro F _ _ h2 q sing enc good labels wt Z y typ emp vanish model dir D box i j hj hji hi hm
  refine OddtwinFourMarginCellProof.linear F i j ?_
  intro z c hz hc ε hε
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
  let a := (j:ℝ)/7200
  let b := ((j:ℝ)+1)/7200
  let l := (i:ℝ)/7200
  let e := ((i:ℝ)+1)/7200
  have hj' : (2400:ℝ) ≤ j := by exact_mod_cast hj
  have hij' : (j:ℝ) ≤ i := by exact_mod_cast hji
  have hi' : (i:ℝ) < 3420 := by exact_mod_cast hi
  have hu : 8*((j:ℝ)+1) < 3*7200 := by exact_mod_cast (show 8*(j+1) < 3*7200 by omega)
  have ht : 4*((j:ℝ)+1) < (i:ℝ)+7200 := by exact_mod_cast (show 4*(j+1) < i+7200 by omega)
  have ha : 0 < a := by unfold a; linarith
  have hab : a < b := by unfold a b; linarith
  have hb : b < 1/2 := by unfold b; linarith
  have hl : 0 < l := by unfold l; linarith
  have he : e < 1/2 := by unfold e; linarith
  have he0 : 0 ≤ e := by unfold e; positivity
  let x := 1-2*b
  let r := max (1/4:ℝ) ((1-l)/2)
  have hr : r < x := by unfold r x b l; apply max_lt <;> linarith
  have hr₁ : 1/4 ≤ r := le_max_left _ _
  have hr₂ : (1-l)/2 ≤ r := le_max_right _ _
  let u := (r+x)/2
  let v := (u+x)/2
  have hu₁ : 1/4 < u := by unfold u; linarith
  have hu₂ : 1 < l + 2*u := by unfold u; linarith
  have huv : u < v := by unfold v u; linarith
  have hv : 0 < v := by linarith
  have hvx : v < x := by unfold v u; linarith
  have hv₁ : 4*v < 1+a := by unfold x b at hvx; unfold a; linarith
  have hv₂ : v + 2*b < 1 := by unfold x at hvx; linarith
  have htV : VanishesUniformly (F := F) (fun κ n s h =>
      directedRoughDiscrepancy F κ n s h (scaledV l e z n) (scaledA a b c n)) := by
    simp only [veq]
    refine vanishesUniformly_unsignedMark_of_bounded hq3 (M_φ := 1) (C₁ := 0) (C₂ := 1)
      he0 he (by norm_num) (by norm_num) (by norm_num) (tag l e z) ?_ (scaledA a b c) ?_
    · intro t
      unfold tag
      split
      next ht => exact w_le hl he hz.1 hz.2 ht
      next => norm_num
    · intro n _ m _ _
      rw [zero_add, one_mul]
      exact scaled_A_bound a b ha hb n c hc.1 hc.2 m
  have hε4 : 0 < ε/4 := by positivity
  obtain ⟨kP,hP,HP⟩ := emp_peeled_vanish F h2 a b l e u v z ha hab hb hl he hu₁ hu₂ hv huv hv₁ hv₂
    hz.1 hz.2 c hc.1 hc.2 (ε/4) hε4
  obtain ⟨kV,hV,HV⟩ := htV (ε/4) hε4
  obtain ⟨kA,hA,HA⟩ := small (Set.Ico a b) (w c) (fun t h => by linarith [h.2])
    (fun t h => w_le ha hb hc.1 hc.2 h) 1 zero_lt_one
  obtain ⟨kH,hH,HH⟩ := small (Set.Ico l e) (w z) (fun t h => by linarith [h.2])
    (fun t h => w_le hl he hz.1 hz.2 h) (ε/4) hε4
  have hlq : 1/4 < l := by unfold l; linarith
  obtain ⟨kU,hU,HU⟩ := small (Set.Ioc (1-e) (1-l)) (fun t => w z (1-t))
    (fun t h => by linarith [h.2, hlq])
    (fun t h => w_le hl he hz.1 hz.2 (by constructor <;> linarith [h.1,h.2])) (ε/4) hε4
  refine ⟨min kP (min kV (min kA (min kH kU))), by positivity, fun κ hκ hk => ?_⟩
  simp only [le_min_iff] at hk
  filter_upwards [HP κ hκ hk.1, HV κ hκ hk.2.1, HA κ hκ hk.2.2.1,
    HH κ hκ hk.2.2.2.1, HU κ hκ hk.2.2.2.2, eventually_ge_atTop (1:ℕ)]
    with n hpn hvn han hhn hun hn
  let A := scaledA a b c n
  let H := scaledH l e z n
  let V := scaledV l e z n
  have eA : A = ZRawType n (Set.Ico a b) (w c) := aeq a b c n
  have eH : H = ZRawType n (Set.Ico l e) (w z) := aeq l e z n
  have eV : modelMeasure κ n (ZRawType n (Set.Ioc (1-e) (1-l)) (fun t => w z (1-t))) =
      modelMeasure κ n V := by
    unfold modelMeasure
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [vcompl l e z hn p.parts_sum]
  rw [← eA] at han
  rw [← eH] at hhn
  rw [eV] at hun
  have HHb : |modelMeasure κ n H * modelMeasure κ n A| ≤ ε/4 := by
    rw [abs_mul]
    exact (mul_le_mul hhn han (abs_nonneg _) hε4.le).trans (by rw [mul_one])
  have HVb : |modelMeasure κ n V * modelMeasure κ n A| ≤ ε/4 := by
    rw [abs_mul]
    exact (mul_le_mul hun han (abs_nonneg _) hε4.le).trans (by rw [mul_one])
  have direct (s : Fˣ) (h : Polynomial F) (hh : good n s h) :
      |empRaw κ n s h H A - modelMeasure κ n H * modelMeasure κ n A| ≤ ε := by
    have hp' := hpn s h hh
    have hv' : |empRaw κ n s h V A - modelMeasure κ n V * modelMeasure κ n A| ≤ ε/4 := by
      rw [raw_bridge]
      exact hvn s h hh
    have hs : empRaw κ n s h (scaledPeeled l e z n) A = empRaw κ n s h H A - empRaw κ n s h V A := by
      dsimp only [empRaw, scaledPeeled, H, V]
      rw [← mul_sub]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      split <;> ring
    change |empRaw κ n s h (scaledPeeled l e z n) A| ≤ ε/4 at hp'
    rw [hs] at hp'
    rw [abs_le] at hp' hv' HHb HVb ⊢
    constructor <;> linarith only [hp',hv',HHb,HVb]
  intro s h hh
  have htH : Z n (box i) (fun t => t-z) = H := by
    funext m
    dsimp only [Z, box, H, scaledH, labels, wt, OddtwinHalfOddPeelingProof.mLabels, l, e]
    simp only [div_one, Set.mem_Ico] <;> rfl
  have htA : Z n (box j) (fun t => t-c) = A := by
    funext m
    dsimp only [Z, box, A, scaledA, labels, wt, OddtwinHalfOddPeelingProof.mLabels, a, b]
    simp only [div_one, Set.mem_Ico] <;> rfl
  have md (f : Multiset ℕ → ℝ) : model κ n f = modelMeasure κ n f := model_bridge κ n f
  change |D κ n s h (Z n (box i) (fun t => t-z)) (Z n (box j) (fun t => t-c))| ≤ ε
  rw [htH, htA]
  dsimp only [D, dir]
  rw [md, md]
  change |((empRaw κ n s h H A - modelMeasure κ n H * modelMeasure κ n A) +
    (empRaw κ n s h A H - modelMeasure κ n A * modelMeasure κ n H))/2| ≤ ε
  rw [empRaw_inverse hp κ n s h A H hh, mul_comm (modelMeasure κ n A)]
  have h₁ := direct s h hh
  have h₂ := direct s⁻¹ (-Polynomial.C ((s:F)⁻¹)*h) (good_inverse s h hh)
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

