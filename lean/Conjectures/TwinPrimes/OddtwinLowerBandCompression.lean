import Conjectures.TwinPrimes.OddtwinLowerBandCompression.Grid
import Conjectures.TwinPrimes.OddtwinLowerBandCompression.Big

namespace Compress
open Hat LowerRectSelected EightSecondProof Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F]

private lemma diagonal_scale (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (a : ℝ) (f : Multiset ℕ → ℝ) :
    D κ n s h (fun m => a*f m) (fun m => a*f m) = a^2 * D κ n s h f f := by
  have hm : model κ n (fun m => a*f m) = a * model κ n f := by
    unfold model
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have he : emp κ n s h (fun m => a*f m) (fun m => a*f m) = a^2 * emp κ n s h f f := by
    unfold emp
    rw [mul_left_comm (a^2), mul_sum _ _ (a^2)]
    congr 1
    refine sum_congr rfl fun _ _ => ?_
    dsimp only
    split <;> ring
  unfold D dir
  rw [he, hm]
  ring

private lemma norm_vanish (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (c : ℝ) (hc : 0 < c) :
    let I : Set ℝ := Set.Ico (6/25) (19/40)
    let M : Set ℝ := Set.Ico (1/3) (19/40)
    Vanish (F:=F) (fun κ n s h => pair c I I κ n s h - pair c M M κ n s h) := by
  intro I M
  have hl : Inside low := fun _ ht => ⟨ht.1, ht.2.le.trans (by norm_num)⟩
  have hm : Inside middle := fun _ ht =>
    ⟨(by norm_num : (6:ℝ)/25 ≤ 1/3).trans ht.1, ht.2.le⟩
  have v₁ := grid F h2 c hc low hl
  have v₂ := grid F h2 c hc middle hm
  have v₃ := big F h2 c hc
  have ve := van_add v₁ (van_mul 2 (van_add v₂ v₃))
  have heq : (fun κ n (s : Fˣ) h => pair c I I κ n s h - pair c M M κ n s h) =
      (fun κ n s h => pair c low low κ n s h +
        2*(pair c low middle κ n s h + pair c low high κ n s h)) := by
    funext κ n s h
    have e₁ (J : Set ℝ) :
        pair c I J κ n s h = pair c low J κ n s h + pair c M J κ n s h :=
      grid_adj c J (6/25) (1/3) (19/40) (by norm_num) (by norm_num) κ n s h
    have e₂ : pair c M low κ n s h =
        pair c middle low κ n s h + pair c high low κ n s h :=
      grid_adj c low (1/3) (42/100) (19/40) (by norm_num) (by norm_num) κ n s h
    rw [e₁ I, grid_symm c low I, grid_symm c M I, e₁ low, e₁ M,
      grid_symm c low M, e₂, grid_symm c middle low, grid_symm c high low]
    ring
  rw [heq]
  exact ve

end
end Compress

open Hat LowerRectSelected EightSecondProof Compress Finset

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 16384 in
theorem Conjectures.TwinPrimes.OddtwinLowerBandCompression : (by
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
    let M : Set ℝ := Set.Ico (1/3) (19/40)
    let I : Set ℝ := Set.Ico (6/25) (19/40)
    ∀ c : ℝ, 0 < c →
    vanish (fun κ n s h => D κ n s h (Zc n c I) (Zc n c I) -
      D κ n s h (Zc n c M) (Zc n c M))) := by
  classical
  intro F _ _ h2 q sing enc good labels wt Z Zc y typ emp vanish model dir D M I c hc
  have he (n : ℕ) (J : Set ℝ) (hJ : ∀ t ∈ J, t < 19/40) :
      Zc n c J = fun m => (c+1) * B c J n m := by
    let f (t : ℝ) := (if t = 1/2 then (1:ℝ)/2 else 1) * (t-c)
    have hz : Zc n c J = raw J f n := by
      funext m
      dsimp only [Zc, Z, raw, f]
      refine sum_congr rfl fun S _ => ?_
      exact if_congr Iff.rfl rfl rfl
    rw [hz]
    funext m
    dsimp only [B, raw, f]
    rw [mul_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [mul_ite, mul_zero]
    refine ite_congr rfl (fun ht => ?_) (fun _ => rfl)
    have ht' : mass n m S < 19/40 := hJ _ ht
    have hhalf : mass n m S ≠ 1/2 := by linarith only [ht']
    rw [ite_eq_right hhalf, one_mul, ← mul_assoc (c+1), w,
      mul_div_cancel₀ _ (by positivity : c+1 ≠ 0)]
  have hv := Hat.van_mul ((c+1)^2) (Compress.norm_vanish F h2 c hc)
  intro ε hε
  obtain ⟨k, hk, H⟩ := hv ε hε
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  filter_upwards [H κ hκ hκk] with n hn s h hh
  have hd (f g : Multiset ℕ → ℝ) : D κ n s h f g = Hat.D κ n s h f g := rfl
  rw [hd, hd, he n I (fun _ ht => ht.2), he n M (fun _ ht => ht.2),
    Compress.diagonal_scale, Compress.diagonal_scale, ← mul_sub]
  exact hn s h hh
