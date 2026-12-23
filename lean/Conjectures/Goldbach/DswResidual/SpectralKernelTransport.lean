import Mathlib
import Conjectures.TwinPrimes.OddtwinTriangularKernelIdentity
import Conjectures.TwinPrimes.OddtwinLowerBandCompression
import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation
import Conjectures.Goldbach.DswResidual.SmallBandElimination
import Conjectures.TwinPrimes.OddtwinUpperBandElimination
import Conjectures.TwinPrimes.OddtwinHalfRemainderDiagonal
import Conjectures.TwinPrimes.OddtwinHalfComplementCross
import Conjectures.TwinPrimes.OddtwinHalfIntermediateSwap

-- Copy of OddtwinSpectralKernelTransport by zsyty; module and space names changed only (HalfSelected to HalfSelectedLow).

set_option maxHeartbeats 1000000 in
private theorem flatViaHalfBands : (by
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
    let p1 := fun m : Multiset ℕ => if m.card = 1 then (1:ℝ) else 0
    ∀ c : ℝ, 0 < c → vanish (fun κ n slope h => D κ n slope h p1 p1 - D κ n slope h (Zc n c (Set.Iic (1 / 2))) (Zc n c (Set.Iic (1 / 2))))) := by
  classical
  intro F _ _ hF q sing enc good labels wt Z Zc y typ emp vanish model dir D p1 c hc
  have combine (a b z u v ε : ℝ)
      (r : |a - 2*b + z| ≤ ε/7) (s : |b - z - u| ≤ ε/7)
      (t : |u - v| ≤ ε/7) (w : |v| ≤ ε/7) : |a-z| ≤ ε := by
    rw [abs_le] at r s t w ⊢
    constructor <;> linarith only [r.1, r.2, s.1, s.2, t.1, t.2, w.1, w.2]
  intro ε hε
  have hδ : 0 < ε/7 := by positivity
  obtain ⟨kr, hkr, br⟩ := Conjectures.TwinPrimes.OddtwinHalfRemainderDiagonal F hF c hc (ε/7) hδ
  obtain ⟨ks, hks, bs⟩ := Conjectures.TwinPrimes.OddtwinHalfComplementCross F hF c hc (ε/7) hδ
  obtain ⟨kt, hkt, bt⟩ := Conjectures.TwinPrimes.OddtwinHalfIntermediateSwap F hF c hc (ε/7) hδ
  obtain ⟨kw, hkw, bw⟩ := SmallClosed.complete F hF c hc (ε/7) hδ
  refine ⟨min (min kr ks) (min kt kw), lt_min (lt_min hkr hks) (lt_min hkt hkw), ?_⟩
  intro κ hk h
  obtain ⟨hrs, htw⟩ := le_min_iff.mp h
  obtain ⟨hr, hs⟩ := le_min_iff.mp hrs
  obtain ⟨ht, hw⟩ := le_min_iff.mp htw
  filter_upwards [br κ hk hr, bs κ hk hs, bt κ hk ht, bw κ hk hw] with n r s t w
  intro slope shift hadm
  exact combine _ _ _ _ _ ε (r slope shift hadm) (s slope shift hadm)
    (t slope shift hadm) (w slope shift hadm)

set_option maxHeartbeats 3000000 in
private theorem flatCenteredBand : (by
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
  intro F _ _ hchar q sing enc good labels wt Z y typ emp vanish model dir D M flat k
  let Zc := fun (n : ℕ) (c : ℝ) (I : Set ℝ) => Z n I (fun t => t-c)
  let p := fun m : Multiset ℕ => if m.card = 1 then (1:ℝ) else 0
  let I : Set ℝ := Set.Ico (6/25) (19/40)
  have vadd (u v : ℝ → ℕ → Fˣ → Polynomial F → ℝ) (hu : vanish u) (hv : vanish v) :
      vanish (fun a n s t => u a n s t + v a n s t) := by
    intro ε he
    obtain ⟨m,hm,hu'⟩ := hu _ (half_pos he)
    obtain ⟨l,hl,hv'⟩ := hv _ (half_pos he)
    refine ⟨min m l,lt_min hm hl,?_⟩
    intro a ha h
    filter_upwards [hu' a ha (le_min_iff.mp h).1,hv' a ha (le_min_iff.mp h).2] with n hn ht
    intro s t hg
    exact (abs_add_le _ _).trans ((add_le_add (hn s t hg) (ht s t hg)).trans_eq (add_halves ε))
  have vmul (b : ℝ) (u : ℝ → ℕ → Fˣ → Polynomial F → ℝ) (hu : vanish u) :
      vanish (fun a n s t => b * u a n s t) := by
    intro ε he
    have hb : 0 < |b|+1 := by positivity
    obtain ⟨l,hl,hu'⟩ := hu _ (div_pos he hb)
    refine ⟨l,hl,?_⟩
    intro a ha h
    filter_upwards [hu' a ha h] with n hn
    intro s t hg
    rw [abs_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left (show |b| ≤ |b|+1 by linarith) (abs_nonneg _)).trans
      ((le_div_iff₀ hb).mp (hn s t hg))
  have replaceV (u v : ℝ → ℕ → Fˣ → Polynomial F → ℝ) (hu : vanish u)
      (h : ∀ a n s t, v a n s t = u a n s t) : vanish v := by
    rwa [show v = u by funext a n s t; exact h a n s t]
  have plus (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g r : Multiset ℕ → ℝ) :
      D κ n s h (f+g) r = D κ n s h f r + D κ n s h g r := by
    have mAdd (f g : Multiset ℕ → ℝ) : model κ n (f+g) = model κ n f + model κ n g := by
      simp only [model, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have eLeft (f g r : Multiset ℕ → ℝ) :
        emp κ n s h (f+g) r = emp κ n s h f r + emp κ n s h g r := by
      unfold emp
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Pi.add_apply, add_mul]
      split <;> simp
    have eRight (f g r : Multiset ℕ → ℝ) :
        emp κ n s h r (f+g) = emp κ n s h r f + emp κ n s h r g := by
      unfold emp
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Pi.add_apply, mul_add]
      split <;> simp

    simp only [D, dir, eLeft, eRight, mAdd]
    ring
  have comm (κ : ℝ) (n : ℕ) (s : Fˣ) (t : Polynomial F) (f g : Multiset ℕ → ℝ) :
      D κ n s t f g = D κ n s t g f := by
    unfold D
    rw [add_comm]
  have plusR (κ : ℝ) (n : ℕ) (s : Fˣ) (t : Polynomial F) (f g r : Multiset ℕ → ℝ) :
      D κ n s t r (f+g) = D κ n s t r f + D κ n s t r g := by
    rw [comm,plus,comm _ _ _ _ f r,comm _ _ _ _ g r]
  have centered (c : ℝ) (hc : 0 < c) :
      vanish (fun κ n s t => D κ n s t p p - D κ n s t (Zc n c M) (Zc n c M)) := by
    have splitValue {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
        (z : ℝ) (cover : p ↔ q ∨ r) (disj : q → ¬r) :
        (if p then z else 0) = (if q then z else 0) + (if r then z else 0) := by
      by_cases hq : q
      · simp [hq, disj hq, cover.mpr (.inl hq)]
      · simp [hq,cover]
    let L := fun n => Zc n c (Set.Ico 0 (6/25))
    let R := fun n => Zc n c (Set.Icc (6/25) (1/2))
    let H := fun n => Zc n c (Set.Icc (19/40) (1/2))
    let J := fun n => Zc n c I
    let B := fun n => Zc n c (Set.Iic (1/2))
    have z1 (n) : B n = L n + R n := by
      funext m
      simp only [B,L,R,Zc,Z,Pi.add_apply,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      have pos : 0 ≤ ∑ a ∈ S, wt n m a := by
        exact Finset.sum_nonneg fun a _ => by unfold wt; positivity
      refine @splitValue _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) (Classical.propDecidable _) _ ?_ ?_
      · simp only [Set.mem_Iic,Set.mem_Ico,Set.mem_Icc]
        constructor
        · intro ht
          rcases lt_or_ge (∑ a ∈ S, wt n m a) (6/25) with hl | hr
          · exact .inl ⟨pos,hl⟩
          · exact .inr ⟨hr,ht⟩
        · rintro (h | h)
          · exact le_trans h.2.le (by norm_num)
          · exact h.2
      · exact fun h h' => (not_le.mpr h.2) h'.1
    have z2 (n) : R n = J n + H n := by
      funext m
      simp only [R,J,H,I,Zc,Z,Pi.add_apply,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      refine @splitValue _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) (Classical.propDecidable _) _ ?_ ?_
      · simp only [Set.mem_Ico,Set.mem_Icc]
        constructor
        · intro h
          rcases lt_or_ge (∑ a ∈ S, wt n m a) (19/40) with hl | hr
          · exact .inl ⟨h.1,hl⟩
          · exact .inr ⟨hr,h.2⟩
        · rintro (h | h)
          · exact ⟨h.1, le_trans h.2.le (by norm_num)⟩
          · exact ⟨le_trans (by norm_num) h.1, h.2⟩
      · exact fun h h' => (not_le.mpr h.2) h'.1
    have bp : vanish (fun κ n s t => D κ n s t p p - D κ n s t (B n) (B n)) := flatViaHalfBands F hchar c hc
    have bl : vanish (fun κ n s t => D κ n s t (L n) (L n)) := (Conjectures.Goldbach.DswResidual.SmallBandElimination F hchar c hc).1
    have br : vanish (fun κ n s t => D κ n s t (R n) (L n)) := (Conjectures.Goldbach.DswResidual.SmallBandElimination F hchar c hc).2
    have bh : vanish (fun κ n s t => D κ n s t (H n) (H n)) := (Conjectures.TwinPrimes.OddtwinUpperBandElimination F hchar c hc).1
    have bj : vanish (fun κ n s t => D κ n s t (J n) (H n)) := (Conjectures.TwinPrimes.OddtwinUpperBandElimination F hchar c hc).2
    have bi : vanish (fun κ n s t =>
        D κ n s t (J n) (J n) - D κ n s t (Zc n c M) (Zc n c M)) := Conjectures.TwinPrimes.OddtwinLowerBandCompression F hchar c hc
    refine replaceV _ _ (vadd _ _ bp (vadd _ _ bl (vadd _ _ (vmul 2 _ br)
      (vadd _ _ bh (vadd _ _ (vmul 2 _ bj) bi))))) ?_
    intro κ n s t
    rw [z1,plus,plusR,plusR,comm κ n s t (L n) (R n)]
    rw [z2,plus κ n s t (J n) (H n) (J n + H n),plusR,plusR,comm κ n s t (H n) (J n)]
    ring
  have shift (n : ℕ) (c : ℝ) : Zc n c M = flat n + Zc n (c+1) M := by
    funext m
    simp only [Zc,flat,Z,Pi.add_apply,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    split <;> ring
  refine replaceV _ _ (vmul (-k/2) _ (vadd _ _ (centered 1 (by norm_num))
    (vadd _ _ (centered 3 (by norm_num)) (vmul (-2) _ (centered 2 (by norm_num)))))) ?_
  intro κ n s t
  have s1 : Zc n 1 M = flat n + Zc n 2 M := by convert shift n 1 using 2; norm_num
  have s2 : Zc n 2 M = flat n + Zc n 3 M := by convert shift n 2 using 2; norm_num
  rw [s1,s2]
  simp only [plus,plusR]
  ring

set_option maxHeartbeats 2400000 in
theorem Conjectures.Goldbach.DswResidual.SpectralKernelTransport : (by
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
    let grid := ((Finset.Ico 2400 3420) ×ˢ (Finset.Ico 2400 3420)).filter (fun p : ℕ × ℕ => p.2 ≤ p.1)
    let c : ℝ := 391/1000
    let k : ℝ := 1247157000031/4320000000000000
    let step := fun i : ℕ =>
      if 8*(i+1) ≥ 3*7200 then (0:ℝ) else
      let t : ℝ := (i+1:ℝ)/7200
      let m := max (1/3+2/7200) (min (9/20) (1/3+(7/2)*(t-1/3)))
      (⌊(10:ℝ)^9 * 7200 * (t-c)*(m-c)/(m-1/3)⌋ : ℝ) / (10^9 * 7200)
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
    let I : Set ℝ := Set.Ico (6/25) (19/40)
    vanish (fun κ n s h => D κ n s h (Zc n c I) (Zc n c I) - S grid κ n s h)) := by
  classical
  intro F inst ft hchar q sing enc good labels wt Z Zc y typ emp vanish model dir D grid c k step box S I ε he

  let M : Set ℝ := Set.Ico (1/3) (19/40)
  let flat := fun (n : ℕ) => Z n M (fun _ => 1)
  let adj := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
    2 * ∑ i ∈ Finset.Ico 2400 3420, step i *
      D κ n s h (Z n (box i) (fun _ => 1)) (Zc n (1/3) M)
  have hstep : ∀ i, 8*(i+1) ≥ 3*7200 → step i = 0 := by
    intro i hi
    unfold step
    exact ite_eq_left hi
  have hal : vanish (fun κ n s h => D κ n s h (Zc n c I) (Zc n c I) -
      D κ n s h (Zc n c M) (Zc n c M)) :=
    Conjectures.TwinPrimes.OddtwinLowerBandCompression F hchar c (by unfold c; norm_num)
  have hfl : vanish (fun κ n s h => k * D κ n s h (flat n) (flat n)) :=
    flatCenteredBand F hchar k
  have had : vanish adj := Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation F hchar step hstep
  have hthird : 0 < ε/3 := by positivity
  obtain ⟨K, hK, hA⟩ := hal _ hthird
  obtain ⟨L, hL, hB⟩ := hfl _ hthird
  obtain ⟨P, hP, hC⟩ := had _ hthird
  refine ⟨min K (min L P), lt_min hK (lt_min hL hP), ?_⟩
  intro κ hκ h
  obtain ⟨hk, hl, hp⟩ := (le_min_iff.trans (and_congr_right fun _ => le_min_iff)).mp h
  filter_upwards [hA κ hκ hk, hB κ hκ hl, hC κ hκ hp] with n ha hb hd
  intro s u hu
  have hid : D κ n s u (Zc n c M) (Zc n c M) - S grid κ n s u =
      k * D κ n s u (flat n) (flat n) + adj κ n s u :=
    Conjectures.TwinPrimes.OddtwinTriangularKernelIdentity F c k step κ n s u
  have hmid := (abs_add_le _ _).trans (add_le_add (hb s u hu) (hd s u hu))
  rw [← hid] at hmid
  have htotal := (abs_sub_le _ _ _).trans (add_le_add (ha s u hu) hmid)
  exact htotal.trans (by linarith only)
