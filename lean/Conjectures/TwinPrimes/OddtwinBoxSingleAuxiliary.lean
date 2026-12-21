import Conjectures.TwinPrimes.OddtwinBoxSingleAuxiliary.Body

namespace BoxSingle

private lemma same_if {p q : Prop} {d : Decidable p} {e : Decidable q} {x y : ℝ}
    (h : p ↔ q) : @ite ℝ p d x y = @ite ℝ q e x y := by
  cases propext h
  rw [Subsingleton.elim d e]

private lemma lower_bound (j : ℕ) (hj : j < 4) :
    let knots : List ℝ := [240/1000,309/1000,400/1000,455/1000,475/1000]
    1/10000 < knots[j]?.getD 0 := by
  interval_cases j <;> norm_num

private lemma peel_bounds (a b l e : ℝ) (ha : 0 < a) (hb : b ≤ 475/1000)
    (hl : 1/10000 < l) (he : e ≤ 475/1000) :
    let dY := min (1-2*b) ((1+a)/4) - 1/10000
    let R := min ((1-2*e)/6) (199/100*dY)
    let dX := min l (1-2*e-2*R) - 1/10000
    0 < dX ∧ dX < l ∧ dX + 2*(e+R) < 1 ∧ 0 < R ∧ R/2 < dY := by
  intro dY R dX
  have hy : 0 < dY :=
    sub_pos.mpr (lt_min (by linarith only [hb]) (by linarith only [ha]))
  have hr : 0 < R := lt_min (by linarith only [he]) (by positivity)
  have hr' : R ≤ (1-2*e)/6 := min_le_left _ _
  dsimp only [dX]
  refine ⟨sub_pos.mpr (lt_min hl (by linarith only [hr', he])), ?_, ?_, hr, ?_⟩
  · linarith only [min_le_left l (1-2*e-2*R)]
  · linarith only [min_le_right l (1-2*e-2*R)]
  · have hh : R ≤ 199/100*dY := min_le_right _ _
    linarith only [hy, hh]

end BoxSingle

set_option maxHeartbeats 1800000 in
theorem Conjectures.TwinPrimes.OddtwinBoxSingleAuxiliary : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    let knots : List ℝ := [240/1000,309/1000,400/1000,455/1000,475/1000]
    ∀ i j : ℕ, i < 4 → j ≤ i →
    let a := knots[i]?.getD 0
    let b := knots[i+1]?.getD 0
    let l := knots[j]?.getD 0
    let e := knots[j+1]?.getD 0
    let c := (425:ℝ)/1000
    let dY := min (1-2*b) ((1+a)/4) - 1/10000
    let R := min ((1-2*e)/6) (199/100*dY)
    let dX := min l (1-2*e-2*R) - 1/10000
    let refl := 17 ≤ 50*l ∧ 0 < 2*a+3*l-2 ∧ 0 < 4*a+3*l-3 ∧ 0 < 9*a+2*l-5 ∧ 0 < 1-3*b+2*l
    ¬ (e ≤ dY ∨ refl) →
    ∀ lam : ℝ → ℕ → ℕ → ℝ, (∀ κ n, lam κ n 0 = 1) →
    (∀ κ n j, 0 ≤ lam κ n j ∧ lam κ n j ≤ 1) →
    ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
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
    let minGe := fun (n : ℕ) (d : ℝ) (f : Multiset ℕ → ℝ) (m : Multiset ℕ) =>
      if ∀ x ∈ m, d * (n:ℝ) < (x:ℝ) then f m else 0
    let mass := fun (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) => ∑ x ∈ U, wt n m x
    let valid := fun (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) =>
      (∀ x ∈ U, dY < wt n m x) ∧ mass n m U ∈ Set.Ico l e
    let Vsum := fun (κ : ℝ) (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) =>
      ∑ V : Finset ↥(labels m),
        if V.Nonempty ∧ Disjoint V U ∧ mass n m V ≤ R/2 then
          (-1:ℝ)^V.card * lam κ n (∑ x ∈ V, x.1.1) else 0
    let piece := fun (κ : ℝ) (n : ℕ) (m : Multiset ℕ) =>
      ∑ U : Finset ↥(labels m), if valid n m U then
        (mass n m U-c) * (-1:ℝ)^Uᶜ.card * (2 * Vsum κ n m U) else 0
    let X := fun n : ℕ => Zc n c (Set.Ico a b)
    let raw := fun (n : ℕ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m), if mass n m S ∈ Set.Ico a b then
        (mass n m S-c) * (-1:ℝ)^S.card else 0
    let changed := fun (n : ℕ) (m : Multiset ℕ) => X n m - w * raw n m
    let cut := fun n : ℕ => minGe n dX (changed n)
    vanish (fun κ n s h => emp κ n s h (changed n) (piece κ n) - emp κ n s h (cut n) (piece κ n))) := by
  classical
  intro F _ _ h2 knots i j hi hj a b l e c dY R dX refl _ lam _ hlam w hw0 hw1
  intro q sing enc good labels wt Z Zc y typ emp vanish minGe mass valid Vsum piece X raw changed cut
  obtain ⟨ha, _, hb, hb'⟩ := (show 0 < a ∧ a < b ∧ b < 1/2 ∧ b ≤ 475/1000 from
    EightSecondProof.interval_bounds i hi)
  obtain ⟨hl, hle, he, he'⟩ := (show 0 < l ∧ l < e ∧ e < 1/2 ∧ e ≤ 475/1000 from
    EightSecondProof.interval_bounds j (hj.trans_lt hi))
  have hl' : 1/10000 < l := BoxSingle.lower_bound j (hj.trans_lt hi)
  obtain ⟨hdX, hxl, hxe, hR, hRd⟩ := BoxSingle.peel_bounds a b l e ha hb' hl' he'
  have hT : piece = (fun κ n => BoxSingle.piece l e dY R (lam κ n) n) := by
    funext κ n m
    dsimp only [piece, BoxSingle.piece]
    refine Finset.sum_congr rfl fun U _ => ?_
    exact BoxSingle.same_if Iff.rfl
  have hX : ∀ n m, X n m = BoxBase.baseZ n (Set.Ico a b) m := by
    intro n m
    dsimp only [X, Zc, Z, BoxBase.baseZ]
    refine Finset.sum_congr rfl fun S _ => ?_
    exact BoxSingle.same_if Iff.rfl
  have hraw : raw = BoxBase.baseRaw a b := by
    funext n m
    dsimp only [raw, BoxBase.baseRaw]
    refine Finset.sum_congr rfl fun S _ => ?_
    exact BoxSingle.same_if Iff.rfl
  have hc : changed = BoxBase.changed a b w := by
    funext n m
    dsimp only [changed, BoxBase.changed]
    rw [hX, hraw]
  have hp : (fun n m => changed n m - cut n m) = BoxBase.peeled a b w dX := by
    funext n m
    dsimp only [cut, minGe, BoxBase.peeled]
    rw [hc]
  have hlin (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
      (f g t : Multiset ℕ → ℝ) :
      emp κ n s h f t - emp κ n s h g t = emp κ n s h (fun m => f m - g m) t := by
    dsimp only [emp]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ite_sub_ite, sub_self, sub_mul]
  have estimate : vanish (fun κ n s h =>
      emp κ n s h (BoxBase.peeled a b w dX n) (BoxSingle.piece l e dY R (lam κ n) n)) :=
    BoxSingle.body F h2 a b l e dY R dX w ha hb hl hle he hdX hxl hxe hR hRd hw0 hw1 lam hlam
  rw [← hp] at estimate
  rw [hT]
  simp_rw [hlin]
  exact estimate
