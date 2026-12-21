import Conjectures.TwinPrimes.OddtwinBoxUnsignedSwitch.Body
import Conjectures.TwinPrimes.OddtwinBoxUnsignedSwitch.Weight

namespace BoxUnsigned

private lemma same_if {p q : Prop} {d : Decidable p} {e : Decidable q} {x y : ℝ}
    (h : p ↔ q) : @ite ℝ p d x y = @ite ℝ q e x y := by
  cases propext h
  rw [Subsingleton.elim d e]

private lemma interval_bounds (j : ℕ) (hj : j < 4) :
    let knots : List ℝ := [240/1000,309/1000,400/1000,455/1000,475/1000]
    1/5 ≤ knots[j]?.getD 0 ∧ 0 ≤ knots[j+1]?.getD 0 ∧ knots[j+1]?.getD 0 < 1/2 := by
  interval_cases j <;> norm_num

end BoxUnsigned

set_option maxHeartbeats 1800000 in
theorem Conjectures.TwinPrimes.OddtwinBoxUnsignedSwitch : (by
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
    let mass := fun (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) => ∑ x ∈ U, wt n m x
    let valid := fun (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) =>
      (∀ x ∈ U, dY < wt n m x) ∧ mass n m U ∈ Set.Ico l e
    let sq := fun (κ : ℝ) (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) =>
      (∑ V : Finset ↥(labels m),
        if Disjoint V U ∧ mass n m V ≤ R/2 then
          (-1:ℝ)^V.card * lam κ n (∑ x ∈ V, x.1.1) else 0)^2
    let T := fun (κ : ℝ) (n : ℕ) (m : Multiset ℕ) =>
      ∑ U : Finset ↥(labels m), if valid n m U then
        (mass n m U-c) * (-1:ℝ)^Uᶜ.card * sq κ n m U else 0
    let X := fun n : ℕ => Zc n c (Set.Ico a b)
    let raw := fun (n : ℕ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m), if mass n m S ∈ Set.Ico a b then
        (mass n m S-c) * (-1:ℝ)^S.card else 0
    let changed := fun (n : ℕ) (m : Multiset ℕ) => X n m - w * raw n m
    vanish (fun κ n s h => emp κ n s h (X n) (T κ n) - emp κ n s h (changed n) (T κ n))) := by
  classical
  intro F _ _ h2 knots i j hi hj a b l e c dY R dX refl _ lam _ hbLam w hw0 hw1
  intro q sing enc good labels wt Z Zc y typ emp vanish mass valid sq T X raw changed
  obtain ⟨ha, hb0, hb⟩ := (show 1/5 ≤ a ∧ 0 ≤ b ∧ b < 1/2 from
    BoxUnsigned.interval_bounds i hi)
  obtain ⟨hl, _, he⟩ := (show 1/5 ≤ l ∧ 0 ≤ e ∧ e < 1/2 from
    BoxUnsigned.interval_bounds j (hj.trans_lt hi))
  have hT : ∀ κ n m, |T κ n m| ≤ (8:ℝ)^m.card :=
    BoxUnsigned.weight_bound l e dY R (lt_of_lt_of_le (by norm_num) hl) he lam hbLam
  have hraw : raw = BoxUnsigned.raw a b := by
    funext n m
    dsimp only [raw, BoxUnsigned.raw]
    refine Finset.sum_congr rfl fun S _ => ?_
    exact BoxUnsigned.same_if Iff.rfl
  have hlin (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
      (f r t : Multiset ℕ → ℝ) :
      emp κ n s h f t - emp κ n s h (fun m => f m - w * r m) t =
        w * emp κ n s h r t := by
    dsimp only [emp]
    rw [← mul_sub, ← Finset.sum_sub_distrib, mul_left_comm w]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  have estimate : vanish (fun κ n s h => emp κ n s h (BoxUnsigned.raw a b n) (T κ n)) :=
    BoxUnsigned.body F h2 a b ha hb0 hb T hT
  rw [← hraw] at estimate
  intro ε hε
  obtain ⟨k, hk, hbound⟩ := estimate ε hε
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  filter_upwards [hbound κ hκ hκk] with n hn
  intro s h hh
  dsimp only [changed]
  rw [hlin, abs_mul, abs_of_nonneg hw0]
  exact (mul_le_of_le_one_left (abs_nonneg _) hw1).trans (hn s h hh)
