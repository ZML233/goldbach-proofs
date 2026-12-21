import Conjectures.Goldbach.AlreadZetaCompositumC4.Block030
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block048
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block045
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block038
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block042
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block043

section FileGBSmallTrial
/-!
# 同一旧历史的实测小素位三列

把共同的旧列、新列原顶、降顶和混合顶放在一起。
温读数只取本次实际尺度，费用的偏差不取绝对值。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open OAI.NumberTheory.Beal.Jets Goldbach.Cubic.Period.LatticeData
open Harmonic Moving Small
open Real (log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype E] [Fintype U] [LinearOrder Gal(K/ℚ)]
  {D a ν s l j : ℕ} [NeZero D]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)

variable (c : Fin s → OptionAt B U a ν v.resPrime.val) (b : Fin s → Bool)
  (G : Schedule.Layout M ρ l j (M.notch u (multiple q ν)))
  (A : Glass.Realization K) (hs : s < 2^ν) (o : OptionAt B U a ν v.resPrime.val)
  (m : ℕ) [NeZero m] (f : ℕ) (w : ℝ) (i t : ℕ)

def coldGrid : Small.Costs K :=
  let H := ((2^ν:ℕ):ℝ)^300
  let y := ((2^ν:ℕ):ℝ)^250
  let d := Scale.depth (2^ν) w i
  let e := prepend o c
  let z := prepend false b
  let s := prepend true b
  let Ω := A.posted
  let κ := (T.input e hs).κ
  { old := Board.scale B * T.measured c b G Ω.C (powers m f t) H y d hs.le
    start := Board.scale B * T.before_price e hs z G (powers m f t) H y d Ω.C
    left := Board.scale B * T.measured e z G Ω.C (powers m f t) H y d hs
    right := Board.scale B * T.measured e s G Ω.C (powers m f t) H y d hs
    warm := fun r => Board.scale B * T.before_price e hs z G (powers m f t) H y d (Ω.W r κ)
    mixed := fun r => Board.scale B * T.measured e s G (Ω.W r κ) (powers m f t) H y d hs }

private theorem scale_saving (V : Finset ℕ) (S a h : ℝ) (g : FinPlace K → ℝ) :
    Period.Book.total V (fun v => S*a - S*g v) + S*a - S*h =
      S*((∑ v ∈ Period.Book.above K V, v.place.weight * (a-g v)) + a - h) := by
  change (∑ v ∈ Period.Book.above K V, v.place.weight * (S*a - S*g v)) + S*a - S*h = _
  rw [mul_sub S (_+a),mul_add,Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun v _ => by ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1100000 in
theorem grid_saving (V : Finset ℕ) :
    (T.coldGrid c b G A hs o m f w i t).saving V =
      Board.scale B*T.saving (prepend o c) hs (prepend false b) G A (powers m f t)
        (((2^ν:ℕ):ℝ)^300) (((2^ν:ℕ):ℝ)^250) (Scale.depth (2^ν) w i)
        (Period.Book.above K V) := by
  exact scale_saving V (Board.scale B) _ _ (fun r =>
    T.before_price (prepend o c) hs (prepend false b) G (powers m f t)
      (((2^ν:ℕ):ℝ)^300) (((2^ν:ℕ):ℝ)^250) (Scale.depth (2^ν) w i)
      (A.posted.W r (T.input (prepend o c) hs).κ))

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2000000 in
theorem grid_pure :
    (T.coldGrid c b G A hs o m f w i t).pureGap
      (M.clean u (multiple q ν) (prices K (target Y.w D (2^ν) (a+1)) (powers m f) t) G.U G.t)
      ((Fintype.card B:ℝ)*G.U*(prices K (target Y.w D (2^ν) (a+1)) (powers m f) t))
      (M.leftOff u (multiple q ν) (prices K (target Y.w D (2^ν) (a+1)) (powers m f) t) G.U G.t) =
        T.charge c b G A.posted m f w hs o false i t := by
  rw [T.charge_eq]
  dsimp only [Small.Costs.pureGap,coldGrid,Mixer.leftOff,excess,invoice,value]
  rw [T.measured_global,T.measured_global]
  ring

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2000000 in
theorem grid_mix :
    (T.coldGrid c b G A hs o m f w i t).mixGap
      (M.clean u (multiple q ν) (prices K (target Y.w D (2^ν) (a+1)) (powers m f) t) G.U G.t)
      (M.rightOff u (multiple q ν) (prices K (target Y.w D (2^ν) (a+1)) (powers m f) t) G.U G.t) =
        T.charge c b G A.posted m f w hs o true i t := by
  rw [T.charge_eq]
  dsimp only [Small.Costs.mixGap,coldGrid,Mixer.rightOff,excess,invoice,value]
  rw [T.measured_global,T.measured_global]
  ring

def missing :=
  -(T.coldGrid c b G A hs o m f w i t).gap
    (M.clean u (multiple q ν) (prices K (target Y.w D (2^ν) (a+1)) (powers m f) t) G.U G.t)
    ((Fintype.card B:ℝ)*G.U*(prices K (target Y.w D (2^ν) (a+1)) (powers m f) t))

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end

/-!
# 对账时把叶片的温接触和前缀一起移走

这里只用小素位表的两个截断和被测集合。所有乘数均保留在原账上，
特别是重复列数乘叶片贡献，不再乘已经重复过的深度。
-/
noncomputable section
namespace Goldbach.Arithmetic.Small
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Book
open Terminal Terminal.Scale NumberField Finset
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  (a p N f t : ℕ) (w d Z : ℝ) (g : FinPlace K → ℝ)

def due (v : FinPlace K) := Z*g v + digitCost f t v*d

theorem due_sum :
    total (run a p N) (due f t d Z g) +
      prices K w (powers (modulus a p N) f) t * (d/Fintype.card Gal(K/ℚ)) =
        Z*total (run a p N) g + d*w := by
  have he : due f t d Z g =
      Z • g + (fun v : FinPlace K => digitCost f t v*d) := by
    funext v
    simp only [due,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [he,map_add,map_smul,smul_eq_mul,add_assoc,width_recovery]

def report (fee : FinPlace K → ℝ) (left right adj : ℝ) :=
  total (run a p N) fee - (run a p N).card*right - left - adj

set_option maxHeartbeats 600000 in
theorem settle (C : Costs K) (fee : FinPlace K → ℝ) (H z l r L b : ℝ) (E : ℝ × ℝ)
    (hb : b = prices K w (powers (modulus a p N) f) t)
    (hs : C.saving (run a p N) ≤ Z*(L+total (run a p N) g)+d*(w+E.1)+E.2) :
    report a p N fee l r (b*(d/Fintype.card Gal(K/ℚ))) ≤
      Z*L+d*E.1+E.2 +
      C.pureGap H z l + (run a p N).card*C.mixGap H r +
      (((run a p N).card:ℝ)+1)*(-C.gap H z) +
      total (run a p N) (C.contact (due f t d Z g) + C.overlap fee z) := by
  rw [report,C.balance a p N (due f t d Z g) fee H z l r,hb,
    due_sum,mul_neg,← sub_eq_add_neg]
  refine add_le_add (sub_le_sub (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl) le_rfl
  linarith only [hs]

end Goldbach.Arithmetic.Small
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open OAI.NumberTheory.Beal.Jets Goldbach.Cubic.Period.LatticeData
open Harmonic Moving Small
open Real (log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype E] [Fintype U] [LinearOrder Gal(K/ℚ)]
  {D a ν s l j : ℕ} [NeZero D]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)

variable (c : Fin s → OptionAt B U a ν v.resPrime.val) (b : Fin s → Bool)
  (G : Schedule.Layout M ρ l j (M.notch u (multiple q ν)))
  (A : Glass.Realization K) (hs : s < 2^ν) (o : OptionAt B U a ν v.resPrime.val)
  (m : ℕ) [NeZero m] (f : ℕ) (w : ℝ) (i t : ℕ)

variable (rates : ∀ p : Nat.Primes, ℝ → Goldbach.Cubic.Period.LatticeData p)
  (labs : ∀ w : FinPlace K, Prism w.resPrime K)
  (F : Period.FormData K) (p N : ℕ) (x : ℝ)

def unpaid :=
  (T.coldGrid c b G A hs o m f w i t).contact
    (Small.due f t (depthSum u (multiple q ν)) (2^(a+1)*((ν^2:ℕ):ℝ))
      (fun z => ∑ b, ∑ j, Period.LatticeData.amount rates labs x u (R b j) z)) +
  (T.coldGrid c b G A hs o m f w i t).overlap
    (M.assessed rates labs x u (multiple q ν) 2 j G.t)
    ((Fintype.card B:ℝ)*G.U*(prices K (target Y.w D (2^ν) (a+1)) (powers m f) t))

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 8000 in
theorem small_price (hρ : 0 < ρ) (hg : 0 < (l:ℝ)+j)
    (hG : 1+G.U ≤ (ν:ℝ)^10) (hw₀ : 0 ≤ w) (hw : w ≤ ((2^ν:ℕ):ℝ))
    (hi : i < (2^ν:ℕ)^6)
    (ht : t < (2^ν:ℕ)^6) (hm : m ∣ D) (hf : (f:ℝ)*log m ≤ ((2^ν:ℕ):ℝ))
    {C : ℝ} (hC : Accurate K (Substitution.Local.cutoff K) C) (hc : C ≤ ((2^ν:ℕ):ℝ))
    (χ : (K →+* ℂ) → Gal(K/ℚ)) (hχ : ∀ σ, χ σ*χ σ = 1)
    (hconj : ∀ σ, ComplexEmbedding.IsConj σ (χ σ)) (r₀ : Gal(K/ℚ) ≃ (K →+* ℂ))
    (hD : F.disc = Chorus.discriminant K) (hG₀ : F.conj = fun g => χ (r₀ g))
    (hcov : ∀ t, (rates t x).covers u) (hcap : capIndex u ≤ N)
    (hbad : ∀ t : ℕ, t.Prime → F.cutoff < t → ¬ (t:ℤ) ∣ NumberField.discr K)
    (ha : F.cutoff ≤ (2^ν:ℕ)^500) (hn : N ≤ (2^ν:ℕ)^500)
    (hm₀ : m = Period.Book.modulus F.cutoff p N) :
    Small.report F.cutoff p N (M.assessed rates labs x u (multiple q ν) 2 j G.t)
      (M.leftOff u (multiple q ν) (prices K (target Y.w D (2^ν) (a+1)) (powers m f) t) G.U G.t)
      (M.rightOff u (multiple q ν) (prices K (target Y.w D (2^ν) (a+1)) (powers m f) t) G.U G.t)
      ((prices K (target Y.w D (2^ν) (a+1)) (powers m f) t) *
        (depthSum u (multiple q ν) / Fintype.card Gal(K/ℚ))) ≤
      2^(a+1)*((ν^2:ℕ):ℝ)*Inputs.leaf_read u R (Period.Book.data rates labs F p) x +
      depthSum u (multiple q ν)*(2^(a+1)*ε) +
      Board.scale B*(2/((2^ν:ℕ):ℝ) + (((2^ν:ℕ):ℝ)^40)⁻¹) +
      T.charge c b G A.posted m f w hs o false i t +
      ((Period.Book.run F.cutoff p N).card:ℝ)*T.charge c b G A.posted m f w hs o true i t +
      (((Period.Book.run F.cutoff p N).card:ℝ)+1)*T.missing c b G A hs o m f w i t +
      Period.Book.total (Period.Book.run F.cutoff p N)
        (T.unpaid c b G A hs o m f w i t rates labs x) := by
  have hd := (T.large_avoids (p := p) (prepend o c) hs ha hn).symm
  have hu := T.without_history (prepend o c) hs (prepend false b) G (head _ _)
    hρ hg hG hw₀ hw hi A ht hm hf hC hc _ hd χ hχ hconj r₀ rates labs F p N x hD
    hG₀ hcov hcap hbad
  rw [← T.grid_saving c b G A hs o m f w i t (Period.Book.run F.cutoff p N)] at hu
  have he := Small.settle F.cutoff p N f t (target Y.w D (2^ν) (a+1))
    (depthSum u (multiple q ν)) (2^(a+1)*((ν^2:ℕ):ℝ))
    (fun z => ∑ b, ∑ j, Period.LatticeData.amount rates labs x u (R b j) z)
    (T.coldGrid c b G A hs o m f w i t) (M.assessed rates labs x u (multiple q ν) 2 j G.t)
    (M.clean u (multiple q ν) (prices K (target Y.w D (2^ν) (a+1)) (powers m f) t) G.U G.t)
    ((Fintype.card B:ℝ)*G.U*(prices K (target Y.w D (2^ν) (a+1)) (powers m f) t))
    (M.leftOff u (multiple q ν) (prices K (target Y.w D (2^ν) (a+1)) (powers m f) t) G.U G.t)
    (M.rightOff u (multiple q ν) (prices K (target Y.w D (2^ν) (a+1)) (powers m f) t) G.U G.t)
    (Inputs.leaf_read u R (Period.Book.data rates labs F p) x)
    (prices K (target Y.w D (2^ν) (a+1)) (powers m f) t)
    (2^(a+1)*ε,Board.scale B*(2/((2^ν:ℕ):ℝ) + (((2^ν:ℕ):ℝ)^40)⁻¹))
    (by rw [hm₀]) hu
  rw [T.grid_pure,T.grid_mix] at he
  exact he

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end

noncomputable section
namespace Goldbach.Arithmetic.Small
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets NumberField Finset Moving Mixer
open scoped Classical BigOperators

theorem fixed {B E K : Type} [Field K] [NumberField K] [Fintype B] [Fintype E]
    (M : Mixer B) (u : E → Band Gal(K/ℚ)) (q : B → E → ℕ)
    (a p N : ℕ) (fee : FinPlace K → ℝ) (y z U : ℝ) (t : B → ℝ) :
    report a p N fee (M.leftOff u q y U t) (M.rightOff u q y U t)
      (y*(depthSum u q/Fintype.card Gal(K/ℚ))) =
    report a p N fee (M.leftOff u q z U t) (M.rightOff u q z U t)
      (z*(depthSum u q/Fintype.card Gal(K/ℚ))) := by
  simp only [report,M.leftOff_eq,M.rightOff_eq]
  ring

theorem average {I : Type} [Fintype I] [Nonempty I] {N : ℕ} (hn : 0 < N)
    {x y loss err : I → Cell} {s a z bill : ℝ} (hs : 0 ≤ s)
    (h : ∀ u, ∀ i < N, ∀ l < N, bill ≤
      z+x u i l+s*y u i l+(s+1)*loss u i l+err u i l)
    (hx : ∀ u, table N (x u) ≤ a) (hy : ∀ u, table N (y u) ≤ a) :
    bill ≤ z+(1+s)*(a+mean N loss)+mean N err := by
  let f : I → Cell := fun u i l => x u i l+s*y u i l+(1+s)*loss u i l+err u i l
  have he : mean N (fun _ : I => fun _ _ => bill-z) ≤ mean N f := by
    refine mean_mono fun u i hi l hl => ?_
    unfold f
    linarith only [h u i hi l hl]
  rw [mean_const hn] at he
  have hu := pool (f := f) (x := x) (y := y) (loss := loss) (err := err) N hs
    (fun _ _ _ => rfl) hx hy le_rfl le_rfl
  linarith only [he,hu]

end Goldbach.Arithmetic.Small
end

/-!
# 同一历史上的联合有限平均

选择历史之后仍允许任意非空候选表和任意共同余额。
这里只余原顶的平均下界、混合接触和共同探针差额。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open OAI.NumberTheory.Beal.Jets Goldbach.Cubic.Period.LatticeData
open Harmonic Moving Small
open Real (log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype E] [Fintype U] [LinearOrder Gal(K/ℚ)]
  {D a ν s l j : ℕ} [NeZero D]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)

variable (G : Schedule.Layout M ρ l j (M.notch u (multiple q ν)))
  (A : Glass.Realization K) (m : ℕ) [NeZero m] (f : ℕ) (w : ℝ)
variable (rates : ∀ p : Nat.Primes, ℝ → Goldbach.Cubic.Period.LatticeData p)
  (labs : ∀ w : FinPlace K, Prism w.resPrime K)
  (F : Period.FormData K) (p N : ℕ) (x : ℝ)

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 8000 in
theorem small_mean (hρ : 0 < ρ) (hg : 0 < (l:ℝ)+j)
    (hG : 1+G.U ≤ (ν:ℝ)^10) (hw₀ : 0 ≤ w) (hw : w ≤ ((2^ν:ℕ):ℝ))
    (hl : log m ≤ ((2^ν:ℕ):ℝ)) (hm : m ∣ D) (hf : (f:ℝ)*log m ≤ ((2^ν:ℕ):ℝ))
    {C : ℝ} (hC : Accurate K (Substitution.Local.cutoff K) C) (hc : C ≤ ((2^ν:ℕ):ℝ))
    (χ : (K →+* ℂ) → Gal(K/ℚ)) (hχ : ∀ σ, χ σ*χ σ = 1)
    (hconj : ∀ σ, ComplexEmbedding.IsConj σ (χ σ)) (r₀ : Gal(K/ℚ) ≃ (K →+* ℂ))
    (hD : F.disc = Chorus.discriminant K) (hG₀ : F.conj = fun g => χ (r₀ g))
    (hcov : ∀ t, (rates t x).covers u) (hcap : capIndex u ≤ N)
    (hbad : ∀ t : ℕ, t.Prime → F.cutoff < t → ¬ (t:ℤ) ∣ NumberField.discr K)
    (ha : F.cutoff ≤ (2^ν:ℕ)^500) (hn : N ≤ (2^ν:ℕ)^500)
    (hm₀ : m = Period.Book.modulus F.cutoff p N) :
    ∃ (s : ℕ) (hs : s < 2^ν) (c : Fin s → OptionAt B U a ν v.resPrime.val)
      (b : Fin s → Bool),
      ∀ {I : Type} [Fintype I] [Nonempty I] (o : I → OptionAt B U a ν v.resPrime.val) (b₀ : ℝ),
    Small.report F.cutoff p N (M.assessed rates labs x u (multiple q ν) 2 j G.t)
      (M.leftOff u (multiple q ν) b₀ G.U G.t)
      (M.rightOff u (multiple q ν) b₀ G.U G.t)
      (b₀ *
        (depthSum u (multiple q ν) / Fintype.card Gal(K/ℚ))) ≤
      2^(a+1)*((ν^2:ℕ):ℝ)*Inputs.leaf_read u R (Period.Book.data rates labs F p) x +
      depthSum u (multiple q ν)*(2^(a+1)*ε) +
      Board.scale B*(2/((2^ν:ℕ):ℝ) + (((2^ν:ℕ):ℝ)^40)⁻¹) +
      (1+((Period.Book.run F.cutoff p N).card:ℝ))*(Board.scale B*(125/(ν:ℝ)^10) +
        Moving.mean ((2^ν:ℕ)^6) (fun y => T.missing c b G A hs (o y) m f w)) +
      Moving.mean ((2^ν:ℕ)^6)
        (fun y i t => Period.Book.total (Period.Book.run F.cutoff p N)
          (T.unpaid c b G A hs (o y) m f w i t rates labs x)) := by
  obtain ⟨s,hs,c,b,hpick⟩ := T.pick G A.posted m f w hρ hG hw₀ hw hm hl hf
  refine ⟨s,hs,c,b,?_⟩
  intro I _ _ o b₀
  refine Small.average (x := fun y => T.charge c b G A.posted m f w hs (o y) false)
    (y := fun y => T.charge c b G A.posted m f w hs (o y) true)
    (loss := fun y => T.missing c b G A hs (o y) m f w)
    (err := (fun y i t => Period.Book.total (Period.Book.run F.cutoff p N)
          (T.unpaid c b G A hs (o y) m f w i t rates labs x))) (by positivity) (by positivity)
    ?_ (fun y => hpick (o y) false) (fun y => hpick (o y) true)
  intro y i hi t ht
  rw [Small.fixed M u (multiple q ν) F.cutoff p N _ b₀
    (prices K (target Y.w D (2^ν) (a+1)) (powers m f) t)]
  exact T.small_price c b G A hs (o y) m f w i t rates labs F p N x
    hρ hg hG hw₀ hw hi ht hm hf hC hc χ hχ hconj r₀ hD hG₀ hcov hcap hbad ha hn hm₀

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end
end FileGBSmallTrial

section FileGBJointGap
/-!
# 同一历史的首位缺口

先对齐原顶和抬升顶，在同一个旧历史中同时比较所有槽。
旧列的支出与预付项在乘以行数之后分别消去。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open OAI.NumberTheory.Beal.Jets Goldbach.Cubic.Period.LatticeData
open Moving Small Batch.Divide Batch.Restore Batch.Parallel
open Real (exp log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype E] [Fintype U] [LinearOrder Gal(K/ℚ)]
  {D a ν s l j : ℕ} [NeZero D]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)

variable (c : Fin s → OptionAt B U a ν v.resPrime.val) (b : Fin s → Bool)
  (G : Schedule.Layout M ρ l j (M.notch u (multiple q ν)))
  (hs : s < 2^ν) (o : OptionAt B U a ν v.resPrime.val)
  (h d : ℝ) (Ω : PriceSystem K) (m : ℕ) [NeZero m]


theorem raised_gross :
    raised b G d = Inputs.gross M u (multiple q ν) 0 (prepend false b) G d := by
  funext y
  obtain ⟨⟨z,i⟩,rfl⟩ := (splitAtZero (Row B) s).surjective y
  exact (raised_eq b G d z i).trans (gross_top b G d z i).symm

private theorem cancel_gross (S V p q a w y z r : ℝ) (hs : 0 < S) (hy : S*y = r+S*z) :
    S * ((p-(w+S*a))/(S*V) - y - ((q-a)/V - z)) =
      (p-S*q-w)/V - r := by
  rw [mul_sub,mul_sub,← mul_div_assoc,mul_div_mul_left _ _ hs.ne',hy]
  ring

set_option maxRecDepth 7600 in
set_option maxHeartbeats 2600000 in
theorem tender_eq (x : Fin ((2^ν)^2)) :
    Board.scale B *
      (T.before_price (prepend (offer o x) c) hs (prepend false b) G m
        (((2^ν:ℕ):ℝ)^300) h d Ω.C -
       T.measured c b G Ω.C m (((2^ν:ℕ):ℝ)^300) h d hs.le) =
        T.tender c b G hs o h d Ω m x := by
  rw [T.before_eq,measured,T.size_step,T.spent_step,tender,grossTrial,raised_gross]
  exact cancel_gross _ _ _ _ _ _ _ _ _ M.scale_positive
    (T.credit_all c hs (offer o x) m (((2^ν:ℕ):ℝ)^300) h)

variable (A : Glass.Realization K) (f : ℕ) (w : ℝ) (i t : ℕ)

set_option maxRecDepth 7500 in
set_option maxHeartbeats 2400000 in
theorem missing_eq (x : Fin ((2^ν)^2)) :
    T.missing c b G A hs (offer o x) m f w i t =
      M.clean u (multiple q ν) (prices K (target Y.w D (2^ν) (a+1)) (powers m f) t) G.U G.t +
      Fintype.card B*G.U*prices K (target Y.w D (2^ν) (a+1)) (powers m f) t -
        T.tender c b G hs o (((2^ν:ℕ):ℝ)^250) (Scale.depth (2^ν) w i)
          A.posted (powers m f t) x := by
  dsimp only [missing,Small.Costs.gap,coldGrid]
  rw [neg_sub,← mul_sub,T.tender_eq]

include hs in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 1700000 in
theorem bill_each (hρ : 0 < ρ) (hG : 1+G.U ≤ (ν:ℝ)^10) (k : B) :
    rowBill M m G.U G.t u (multiple q ν) (2^ν) (finrank ℚ K) (T.rangeCap s) k ≤
      (lifted G.U G.t (2^ν) k-G.t k)*(finrank ℚ K*(target Y.w D (2^ν) (a+1)-log m)) -
        (G.U-G.t k)*M.dst u (multiple q ν) k + 2 := by
  have hj : Fintype.card (Fin s) ≤ 2^ν := by simpa only [Fintype.card_fin] using hs.le
  have hu := (lifted_le (r := 2^ν) G.U G.t k (M.peak u (multiple q ν) G hρ k)).1
  have hg : G.U ≤ (ν:ℝ)^10 := (le_add_of_nonneg_left zero_le_one).trans hG
  have hp := T.work.time.micro_fee (P := m) hj (sub_nonneg.mpr hu) (lift_step G.t hg k (G.bot k))
  have hf : 2/((ν:ℝ)^10)^6 ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ T.work.time.time.one)
  rw [sub_add_eq_add_sub _ _ (2:ℝ),rowBill]
  exact sub_le_sub (hp.trans (add_le_add le_rfl hf)) le_rfl

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end
/-!
# 联合位移账

辅助素位只挑一次，要求它覆盖同一网格内的全部整数前缀。
每个格点先平均所有试槽，随后才把格点求平均。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open OAI.NumberTheory.Beal.Jets Goldbach.Cubic.Period.LatticeData
open Moving Small Batch.Divide Batch.Restore Batch.Parallel
open Real (exp log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype E] [Fintype U] [LinearOrder Gal(K/ℚ)]
  {D a ν s l j : ℕ} [NeZero D]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)

variable (c : Fin s → OptionAt B U a ν v.resPrime.val) (b : Fin s → Bool)
  (G : Schedule.Layout M ρ l j (M.notch u (multiple q ν)))
  (hs : s < 2^ν) (o : OptionAt B U a ν v.resPrime.val)
  (h d : ℝ) (Ω : PriceSystem K) (m : ℕ) [NeZero m]


structure TenderPrime (K : Type) [Field K] [NumberField K] (ν m f : ℕ) (W : ℝ) where
  place : FinPlace K
  norm : ‖(NumberField.discr K : ℂ_[place.resPrime])‖ = 1
  covers : exp (((2^ν:ℕ):ℝ)^7) ≤ place.resPrime.val
  binary : ∀ n : ℕ, (2^n).Coprime place.resPrime.val
  coprime : ∀ t < (2^ν:ℕ)^6, (powers m f t).Coprime place.resPrime.val
  fits : ∀ t < (2^ν:ℕ)^6, ((place.resPrime.val^(2^ν):ℕ):ℝ) ≤ exp (W-log (powers m f t))

variable (A : Glass.Realization K) (f : ℕ) (w : ℝ)

set_option maxRecDepth 9400 in
set_option maxHeartbeats 3900000 in
theorem point_missing (hρ : 0 < ρ) (hl : 1 ≤ l) (hr : 1/ρ ≤ ((2^ν:ℕ):ℝ))
    (hG : 1+G.U ≤ (ν:ℝ)^10)
    (hm : m ∣ D) (hf : (f:ℝ)*log m ≤ ((2^ν:ℕ):ℝ))
    (hw₀ : 0 ≤ w) (hw : w ≤ ((2^ν:ℕ):ℝ))
    (ho : o.coefficient = 2^j) (V : TenderPrime K ν m f (target Y.w D (2^ν) (a+1)))
    {i t : ℕ} (hi : i < (2^ν:ℕ)^6) (ht : t < (2^ν:ℕ)^6) :
    (𝔼 x, T.missing c b G A hs (offer o x) m f w i t) ≤
      2*Fintype.card B*T.missedStep c b G hs A.posted m f w G.U i t +
        (∑ k, T.missedStep c b G hs A.posted m f w (lifted G.U G.t (2^ν) k) i t) +
          6*Fintype.card B := by
  let r : ℕ := 2^ν
  let W := target Y.w D r (a+1)
  let n := powers m f t
  let d₀ := Scale.depth r w i
  let h₀ := (r:ℝ)^250
  have Q := T.box_ready A.posted hm hf hw (prepend o c) hs G hρ hG hw₀
    (a' := 0) (b' := 0) (by rw [Nat.cast_zero]; positivity) (by decide)
  obtain ⟨hd,hh⟩ := Q.range i (by simpa only [add_zero] using hi)
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hh
  have hz : log n ≤ T.rangeCap s :=
    (Q.px t (by simpa only [add_zero] using ht)).trans (T.range_above s)
  have hu : G.U ≤ (ν:ℝ)^10 := (le_add_of_nonneg_left zero_le_one).trans hG
  have hp := lift_order G hu (step_separation T.work.time.time (j := j) hl hρ hr)
  have hcp : v.resPrime.val.Coprime n := (T.work.coprime.of_dvd_right hm).pow_right _
  have ho' : o.coefficient.Coprime V.place.resPrime.val := by rw [ho]; exact V.binary j
  have hlim := (V.fits t ht).trans
    (Real.exp_le_exp.mpr (sub_le_sub (T.range_above s) le_rfl))
  have ha := T.tender_limit c b G hs o h₀ d₀ A.posted n hρ hd hh T.work.time.markers
    hcp hp V.place V.norm (V.coprime t ht) ho' hz hlim V.covers
  have he := displacement G.t (lifted G.U G.t r) (M.dst u (multiple q ν))
    (fun k => T.moveCost c b G hs h₀ d₀ A.posted n (lifted G.U G.t r k))
    (rowBill M n G.U G.t u (multiple q ν) r (finrank ℚ K) (T.rangeCap s))
    G.U (prices K W (powers m f) t) (T.moveCost c b G hs h₀ d₀ A.posted n G.U)
    (𝔼 x, T.tender c b G hs o h₀ d₀ A.posted n x) ha (T.bill_each G hs n hρ hG)
  simp only [T.missing_eq c b G hs o m A f w i t,expect_sub_distrib,Fintype.expect_const]
  exact he

set_option maxRecDepth 9000 in
set_option maxHeartbeats 3000000 in
theorem missing_budget (hρ : 0 < ρ) (hl : 1 ≤ l) (hr : 1/ρ ≤ ((2^ν:ℕ):ℝ))
    (hG : 1+G.U ≤ (ν:ℝ)^10)
    (hm : m ∣ D) (hf : (f:ℝ)*log m ≤ ((2^ν:ℕ):ℝ))
    (hw₀ : 0 ≤ w) (hw : w ≤ ((2^ν:ℕ):ℝ))
    (hw₁ : (((2^ν:ℕ)^2:ℕ):ℝ)*w = G.U)
    (hw₂ : w ≤ (ν:ℝ)^10/((2^ν:ℕ):ℝ)^2)
    (ho : o.coefficient = 2^j) (V : TenderPrime K ν m f (target Y.w D (2^ν) (a+1))) :
    Moving.mean ((2^ν:ℕ)^6) (fun x => T.missing c b G A hs (offer o x) m f w) ≤
      24*Fintype.card B := by
  have h₀ := (G.bot M.root).trans (M.peak u (multiple q ν) G hρ M.root)
  have ht (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ G.U) :
      table ((2^ν:ℕ)^6) (T.missedStep c b G hs A.posted m f w z) ≤ 6 :=
    (T.step_table c b G hs A.posted m f w hρ hG hm hf hw₀ hw hw₁ hw₂ hz hu).trans
      (six_clock T.work.time.time.one)
  refine joint_displacement (pow_pos T.work.time.time.pos _)
    (fun x => T.missing c b G A hs (offer o x) m f w)
    (T.missedStep c b G hs A.posted m f w G.U)
    (fun k => T.missedStep c b G hs A.posted m f w (lifted G.U G.t (2^ν) k))
    (ht _ h₀ le_rfl) ?_ (fun _ hi _ ht =>
      T.point_missing c b G hs o m A f w hρ hl hr hG hm hf hw₀ hw ho V hi ht)
  intro k
  have hu := lifted_le (r := 2^ν) G.U G.t k (M.peak u (multiple q ν) G hρ k)
  exact ht _ ((G.bot k).trans hu.1) hu.2

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end
end FileGBJointGap

section FileGBLeafScale
/-!
# 同一格网在共同深度的读价

格子的两端同乘正数。标记和对数长度保留，倒数宽度及交叉收费
同除这个数。格网的嵌入次序及所有分歧素位也保留。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Mesh
open Finset NumberField
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {N : ℕ} {p : Nat.Primes} {D G : Type}
  (J : Mesh p N D) {c : ℝ} (hc : 0 < c)

def squeeze : Mesh p N D where
  whole := J.whole.scale c hc
  single := by
    change c * J.whole.hi = p.val * (c*J.whole.lo)
    rw [J.single]
    ring
  band d := (J.band d).scale c hc
  inside d := fun _ hx => (Band.mem_scale _ _ hc).mpr (J.inside d ((Band.mem_scale _ _ hc).mp hx))
  sep d e h := Set.disjoint_left.mpr fun _ hx hy =>
    Set.disjoint_left.mp (J.sep d e h) ((Band.mem_scale _ _ hc).mp hx)
      ((Band.mem_scale _ _ hc).mp hy)
  cover x hx := by
    obtain ⟨d,hd⟩ := J.cover _ ((Band.mem_scale _ _ hc).mp hx)
    exact ⟨d,(Band.mem_scale _ _ hc).mpr hd⟩

theorem squeeze_slab (s : Fin N) (d : D) :
    (J.squeeze hc).slab s d = (J.slab s d).scale c hc := by
  apply Band.ext
  · change factor p s.val*(c*(J.band d).lo) = c*(factor p s.val*(J.band d).lo)
    ring
  change factor p s.val*(c*(J.band d).hi) = c*(factor p s.val*(J.band d).hi)
  ring

variable {K : Type} [Field K] [NumberField K] [Fintype G] [LinearOrder G]
  (e : G ≃ (K →+* ℂ_[p])) (P : Prism p K) {R : ℝ}

theorem squeeze_rate {m : ℕ} (hu : c ≤ 1) (hr : (J.toTable e).Rate P m R) :
    ((J.squeeze hc).toTable e).Rate P m (R/c) := by
  have he (d) : (((J.squeeze hc).toTable e).band d).lo * (R/c) = (J.band d).lo*R := by
    change c*(J.band d).lo * (R/c) = _
    field_simp
  refine ⟨div_pos hr.pos hc,fun d => ?_,fun d a => ?_,fun d a => ?_⟩
  · rw [he]
    exact hr.contacts d
  · rw [he]
    exact hr.up d a
  change c*(J.band d).hi ≤ R/c * _
  have hlo := (J.band d).pos.trans_le (J.band d).lt.le
  exact (mul_le_of_le_one_left hlo.le hu).trans ((hr.down d a).trans
    (mul_le_mul_of_nonneg_right (le_div_iff₀ hc |>.mpr (mul_le_of_le_one_right hr.pos.le hu))
      (threshold_pos ..).le))

variable [Fintype D] (q : D → Fin N ×ₗ G → ℕ)

theorem squeeze_cross :
    ((J.squeeze hc).toTable e).cross P q = (J.toTable e).cross P q / c := by
  rw [Table.cross,Table.cross,Finset.sum_div]
  refine sum_congr rfl fun d _ => ?_
  change ((J.band d).scale c hc).width * (J.toTable e).pair P q d =
    (J.band d).width * (J.toTable e).pair P q d / c
  rw [Band.width_scale,div_mul_eq_mul_div]

end OAI.NumberTheory.Beal.Jets.Mesh
end


noncomputable section
namespace Goldbach.Cubic.Period.Family
open OAI.NumberTheory.Beal.Jets NumberField Finset
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {N : ℕ} {p : Nat.Primes} {D G E : Type} {c : ℝ}
  (u : E → Period.Band G) (hc : 0 < c) (J : Mesh p N D) (a : E → ℕ)

def shrunk (i : E) := (u i).move c hc

theorem scaled_point (hc : 0 < c) {lo hi x : ℝ} :
    x ∈ Set.Ico (lo*c) (hi*c) ↔ x/c ∈ Set.Ico lo hi := by
  simp only [Set.mem_Ico,le_div_iff₀ hc,div_lt_iff₀ hc]

theorem scaled_left (hc : 0 < c) {lo hi x : ℝ} :
    c*x ∈ Set.Ico (lo*c) (hi*c) ↔ x ∈ Set.Ico lo hi := by
  rw [scaled_point hc,mul_div_cancel_left₀ _ hc.ne']

theorem shrunk_onMesh (h : onMesh u J) :
    onMesh (shrunk u hc) (J.squeeze hc) := by
  refine ⟨fun i => ?_,fun i => ?_,fun i s d x hx => ?_⟩
  · change c*J.whole.lo ≤ (u i).lo*c
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_right (h.1 i) hc.le
  · change (u i).hi*c ≤ factor p N * (c*J.whole.lo)
    rw [mul_comm c,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.2.1 i) hc.le
  rw [J.squeeze_slab] at hx ⊢
  simp only [shrunk,Period.Band.move,OAI.NumberTheory.Beal.Band.lo_scale]
  rw [scaled_left hc,scaled_point hc]
  exact h.2.2 i s d _ ((OAI.NumberTheory.Beal.Band.mem_scale _ _ hc).mp hx)

variable [Fintype E]

theorem shrunk_marks :
    marks (shrunk u hc) (J.squeeze hc) a = marks u J a := by
  funext d z
  unfold marks Mesh.orders
  refine sum_congr rfl fun i _ => ?_
  simp only [shrunk,Period.Band.move,Mesh.active,J.squeeze_slab,
    OAI.NumberTheory.Beal.Band.lo_scale,scaled_left hc]
  split_ifs <;> first
    | rfl
    | (symm; apply if_pos; assumption)
    | (symm; apply if_neg; assumption)

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
  [Fintype D] (v : FinPlace K) (P : Prism v.resPrime K) (M : Mesh v.resPrime N D)
  (s : E → Period.Band Gal(K/ℚ))

theorem shrunk_volume (h : onMesh s M) :
    (actual v (M.squeeze hc)).volume (marks (shrunk s hc) (M.squeeze hc) a) =
      width (withOrders s a) := by
  rw [shrunk_marks,← (moments s a h (Prism.branchEquiv (Prism.atPlace v))).1]
  unfold actual Table.volume
  refine sum_congr rfl fun d _ => ?_
  simp only [Mesh.toTable,Mesh.squeeze,OAI.NumberTheory.Beal.Band.len_scale]

theorem shrunk_cross :
    (actual v (M.squeeze hc)).cross P (marks (shrunk s hc) (M.squeeze hc) a) =
      (actual v M).cross P (marks s M a) / c := by
  rw [shrunk_marks]
  exact M.squeeze_cross hc _ _ _

end Goldbach.Cubic.Period.Family
end

/-!
# 叶上同一格网的实际扣费

一个叶的一列只用一把探针，同时给出全部非空标签的标记。
原读数先做统一的逆作用，表的标签则在右边乘同一元素。
-/

noncomputable section
namespace Goldbach.Arithmetic.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Jets ProbeCalculus Cone Filter NumberField WindowPrice Finset
open Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.LatticeData
open scoped Classical BigOperators

variable {K X E D : Type} [Field K] [NumberField K] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
  [Finite X] [Nonempty X] [Fintype E] [Fintype D] {A : Env X} {ω κ t R : ℝ}
  {b n N r : ℕ} [NeZero n] {F : Leaf K b} (p : Fan.Source A F ω) {v : FinPlace K}
  (L : ScaledModel v κ) [L.WindowLaws] (s u : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
  (a q : E → ℕ) (I : E → Band) (z : Gal(K/ℚ)) (J : Mesh v.resPrime N D)
  {P : Prism v.resPrime K} {B : Budget v.resPrime} {T : Frame L.series P B}

def listen (L : ScaledModel v κ) (I : Sector) (Q : BProbe L.series I (fun _ => ModO K n))
    (x : X → 𝓞 K) (A : Env X) : Read L.series (fun _ => A) :=
  Q.raw.read (fun _ y => modO n (x y))

theorem listen_fee {I : Sector} (Q : BProbe L.series I (fun _ => ModO K n))
    (x : X → 𝓞 K) (hx : A.Typed I x) :
    (listen L I Q x A).UB ⊥ (Asymptotic.const L.U (I.mass*Q.cap)) := by
  rw [← BProbe.defect_bot Q,← BProbe.defect_raw]
  exact Probe.read_ub_bot (.of_forall fun _ => hx.post (modO n)) _

def signal (i : Fin b) (x : X) := z⁻¹ • F.sig (p.letter x) i

theorem typed (i : Fin b) : A.Typed p.arc (signal p z i) :=
  p.typed.post (fun y => z⁻¹ • F.sig y i)

set_option maxHeartbeats 1200000 in
theorem produces (hT : Ready T) (hn : v.resPrime.val^B.n ∣ n)
    (hu : onMesh u J) (ht : (actual v J).fits B t) (hl : (actual v J).legal B)
    (hq : ∀ d g, 2*marks u J q d g ≤ B.n)
    (e : E) (he : covered u q ((s e).tag*z) (I e)) (i : Fin b) :
    (Test.win (p.mark s e i) ((I e).scale κ hT.pos) t).read L ≤
      listen L p.arc ((actual v J).bundle T p.arc hn (marks u J q) t) (signal p z i) A := by
  refine Read.le_iff.mpr fun W y hy => ?_
  have ht' := typed p z i
  have hw : W.Typed p.arc (fun j w => signal p z i (y j w)) :=
    hy.assigns.typed (.of_forall fun _ => ht')
  have h₀ : W.At 0 (fun j w => signal p z i (y j w)) :=
    hy.assigns.zero.map (fun _ => signal p z i)
  have hread := (World.sees_read (A := fun _ => A)
    (f := fun _ x => modO n (signal p z i x)) (.of_forall fun _ => ht'.post (modO n))).mp hy
  have hc := read_leaf u q J ((s e).tag*z) (C := .full p.arc) hT hn hu he ht hl hq hw h₀
    (World.supplies_full.mpr hread.2)
  let y' : W.Val (fun _ => 𝓞 K) := fun j w => F.sig (p.letter (y j w)) i
  change L.RealizesProfile W (.full p.arc) (((I e).scale κ hT.pos).up 0 t)
    (((s e).tag*z) • (z⁻¹ • y')) at hc
  rw [mul_smul,smul_inv_smul] at hc
  rw [Test.read_win,Win.slope_one (w := p.mark s e i) rfl,Win.sees_read,Band.lid_zero]
  exact ⟨hy.assigns,hc⟩

set_option maxHeartbeats 1400000 in
theorem leaf_fee (av : Available v P) (hk : 0 < κ) (hr : 1 ≤ r)
    (hu : onMesh u J) (ha : ∀ e, 0 < a e → covered u q ((s e).tag*z) (I e))
    (hq : ∑ e, q e ≤ r) (hR : (actual v J).Rate P 1 R) (hm : (r:ℝ)*R ≤ t) :
    ((p.sheet s a (fun e => (I e).scale κ hk) t).read L).UB ⊥
      (Asymptotic.const L.U (ω*b*((actual v J).volume (marks u J q)*t -
        (actual v J).cross P (marks u J q)))) := by
  have ht := (mul_nonneg (Nat.cast_nonneg _) hR.pos.le).trans hm
  obtain ⟨B,hfit,hlegal,hb⟩ := (actual v J).sized ht r
  obtain ⟨T,hT⟩ := choose_ready av L hk B
  let n := v.resPrime.val^B.n
  haveI : NeZero n := ⟨pow_ne_zero _ v.resPrime.prop.ne_zero⟩
  have hn : v.resPrime.val^B.n ∣ n := dvd_refl _
  let Q := (actual v J).bundle T p.arc hn (marks u J q) t
  let g (i : Fin b) := listen L p.arc Q (signal p z i) A
  have ho := bounded_orders u q J hq
  have h₁ : ((p.sheet s a (fun e => (I e).scale κ hk) t).read L) ≤ univ.sup g := by
    simp only [Fan.Source.sheet,Test.read_sum]
    refine Finset.sup_le fun e he => Finset.sup_le fun i _ => ?_
    exact (produces p L s u q I z J hT hn hu hfit hlegal
      (fun d k => (Nat.mul_le_mul_left 2 (ho d k)).trans hb) e
        (ha e (mem_filter.mp he).2) i).trans (Finset.le_sup (f := g) (mem_univ i))
  have h₂ : (univ.sup g).UB ⊥ (Asymptotic.const L.U (ω*b*Q.cap)) := by
    have he : ω*b*Q.cap = ∑ _ : Fin b, p.arc.mass*Q.cap := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,p.mass]
      ring
    rw [he,map_sum]
    simpa only [Finset.sup_bot] using
      Read.ub_finset_sup (d := univ) (R := g) (S := fun _ => ⊥)
        fun i _ => listen_fee L Q _ (typed p z i)
  rw [← (actual v J).leaf_cost (L := L) T hn p.arc hr hlegal hb ho hfit hR hm]
  exact h₂.mono h₁ le_rfl

end Goldbach.Arithmetic.Prior
end


noncomputable section
namespace Goldbach.Arithmetic.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Jets ProbeCalculus Cone Filter NumberField WindowPrice Finset Fan
open Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.LatticeData
open scoped Classical BigOperators

variable {K X E : Type} [Field K] [NumberField K] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
  [Finite X] [Nonempty X] [Fintype E] {A : Env X} {ω κ t R c : ℝ}
  {b r : ℕ} {F : Leaf K b} (p : Fan.Source A F ω) {v : FinPlace K}
  (L : ScaledModel v κ) [L.WindowLaws] (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
  (a : E → ℕ) (hc : 0 < c) (B : Goldbach.Cubic.Period.LatticeData v.resPrime)
  {P : Prism v.resPrime K}

def inner (e : E) := (actualBand s e).scale c hc

theorem width_live (hk : 0 < κ) (ha : ∀ e, a e ≤ 1) (z : Gal(K/ℚ)) :
    width (withOrders (rotate s z) a) =
      Plain.weight (live s a) (fun e => (inner s hc e).scale κ hk) := by
  rw [width,Plain.weight,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  rw [Band.len_scale,inner,Band.len_scale]
  by_cases he : (s e).lo < (s e).hi
  · have hd : a e = 0 ∨ a e = 1 := by have := ha e; omega
    rcases hd with h|h <;>
      simp [Goldbach.Cubic.Period.Band.width,withOrders,rotate,live,actualBand,he,h,Band.len]
  have he' := le_antisymm (s e).ordered (not_lt.mp he)
  simp [Goldbach.Cubic.Period.Band.width,withOrders,rotate,live,he,← he',
    div_self (s e).pos.ne']

theorem covers_live (z : Gal(K/ℚ)) (e : E) (h : 0 < live s a e) :
    covered (shrunk (rotate s z) hc) a ((s e).tag*z) (inner s hc e) := by
  by_cases he : (s e).lo < (s e).hi
  · rw [live,if_pos he] at h
    intro x hx
    refine ⟨e,rfl,h,?_⟩
    rw [inner,Band.mem_scale,actualBand,dif_pos he] at hx
    exact (scaled_point hc).mpr hx
  simp [live,he] at h

theorem choose_label (P : Prism v.resPrime K) :
    ∃ z, averaged v P B s a ≤ value v P B s a z := by
  obtain ⟨z,_,hz⟩ := exists_max_image univ (value v P B s a) univ_nonempty
  refine ⟨z,?_⟩
  rw [averaged,div_le_iff₀ (by positivity),mul_comm,← card_univ,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum hz

set_option maxHeartbeats 1550000 in
theorem inner_price (av : Available v P) (hk : 0 < κ) (hu : c ≤ 1) (hr : 1 ≤ r)
    (ha : ∀ e, a e ≤ 1) (hq : ∑ e, a e ≤ r) (hs : B.covers s)
    (hR : letI := B.sized
          (actual v B.mesh).Rate P 1 R) (hm : (r:ℝ)*(R/c) ≤ t) :
    ((p.sheet s (live s a) (fun e => (inner s hc e).scale κ hk) t).read L).UB ⊥
      (Asymptotic.const L.U (ω*b*(
        Plain.weight (live s a) (fun e => (inner s hc e).scale κ hk)*t -
        averaged v P B s a/c))) := by
  letI := B.sized
  obtain ⟨z,hz⟩ := choose_label s a B P
  have hs' : onMesh (rotate s z) B.mesh := hs
  have h := leaf_fee p L s (shrunk (rotate s z) hc) (live s a) a (inner s hc) z
    (B.mesh.squeeze hc) av hk hr (shrunk_onMesh (rotate s z) hc B.mesh hs')
    (covers_live s a hc z) hq (B.mesh.squeeze_rate hc _ P hu hR) hm
  rw [shrunk_volume (s := rotate s z) (v := v) (a := a) (hc := hc) (M := B.mesh) hs',
    width_live s a hc hk ha z,shrunk_cross] at h
  refine h.weaken (Asymptotic.const_le.mpr (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (div_le_div_of_nonneg_right hz hc.le) _)
    (mul_nonneg ?_ (Nat.cast_nonneg _))))
  rw [← p.mass]
  exact p.arc.mass_pos.le

end Goldbach.Arithmetic.Prior
end

/-!
# 当叶的外窗和全体旧列

从缩放后的内窗放宽到使用中的外窗，只付两窗的对数长度之差。
每张叶表沿位置精确拆开，故扣到的接触项只按当前列出现一次。
-/

noncomputable section
namespace Goldbach.Arithmetic.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Jets ProbeCalculus Cone Filter NumberField WindowPrice Finset Fan
open Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.LatticeData
open MeasureTheory Profile
open scoped Classical BigOperators

variable {K X E : Type} [Field K] [NumberField K]
  [Finite X] [Nonempty X] [Fintype E] {A : Env X} {ω κ t : ℝ}
  {b : ℕ} {F : Leaf K b} (p : Fan.Source A F ω) {v : FinPlace K}
  (L : ScaledModel v κ) [L.WindowLaws] (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
  (a : E → ℕ) (I V : E → Band)

set_option maxHeartbeats 670000 in
theorem band_extension (w : Win K A) {D U : Band} (h : D ≤ U) (ht : 0 ≤ t) :
    (w.read L U t 0).UB (w.read L D t 0)
      (Asymptotic.const L.U (w.cut.J.mass * (U.len*t-D.len*t))) := by
  have hh (B : Band) : Integrable (B.lid 0 t 0) logHaar := by
    simpa only [sub_zero] using (B.window_lid 0 t 0).logIntegrable
  have hi : Integrable (fun r => max (U.lid 0 t 0 r - D.lid 0 t 0 r) 0) logHaar :=
    ((hh U).sub (hh D)).sup (integrable_zero ..)
  have hv (B : Band) : ∫ r, B.lid 0 t 0 r ∂logHaar = B.len*t := by
    simpa only [sub_zero,zero_mul,add_zero] using
      B.integral_lid 0 t 0 (fun _ _ => by simpa using ht)
  have he : ∫ r, max (U.lid 0 t 0 r-D.lid 0 t 0 r) 0 ∂logHaar = U.len*t-D.len*t := by
    rw [← hv,← hv,← integral_sub (hh U) (hh D)]
    refine integral_congr_ae (logHaar_ae_pos.mono fun r hr =>
      max_eq_left (sub_nonneg.mpr ?_))
    by_cases hd : r ∈ D
    · rw [D.lid_of_mem _ _ _ hd,U.lid_of_mem _ _ _ (h hd)]
    rw [D.lid_of_notMem _ _ _ hd]
    exact (U.window_lid ..).le hr
  refine (Probe.read_ub w.glob_typed _ _).weaken ?_
  rw [L.view_defect (U.window_lid ..).toRadial (D.window_lid ..).toRadial hi,
    ScaledModel.Shape.card_id,Nat.cast_one,one_mul,he]

theorem sheet_extension (h : ∀ e, I e ≤ V e) (ht : 0 ≤ t) :
    ((p.sheet s a V t).read L).UB ((p.sheet s a I t).read L)
      (Asymptotic.const L.U (ω*b*(Plain.weight a V*t - Plain.weight a I*t))) := by
  have eq : ω*b*(Plain.weight a V*t - Plain.weight a I*t) =
      ∑ e ∈ univ.filter (fun e => 0 < a e), ∑ _ : Fin b, ω*((V e).len*t-(I e).len*t) := by
    rw [Plain.weight,Plain.weight,sum_mul,sum_mul,← sum_sub_distrib,Finset.mul_sum]
    exact sum_congr rfl fun e _ => by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
  rw [eq]
  simp only [Fan.Source.sheet,Test.read_sum,Test.read_win,map_sum]
  refine Read.ub_finset_sup fun e _ => Read.ub_finset_sup fun i _ => ?_
  rw [Win.slope_one (w := p.mark s e i) rfl]
  have hm : (p.mark s e i).cut.J.mass = ω := p.mass
  simpa only [hm] using band_extension L (p.mark s e i) (h e) ht

theorem sheet_full (ht : 0 ≤ t) :
    ((p.sheet s a V t).read L).UB ⊥
      (Asymptotic.const L.U (ω*b*(Plain.weight a V*t))) := by
  have eq : ω*b*(Plain.weight a V*t) =
      ∑ e ∈ univ.filter (fun e => 0 < a e), ∑ _ : Fin b, ω*((V e).len*t) := by
    rw [Plain.weight,sum_mul,Finset.mul_sum]
    exact sum_congr rfl fun e _ => by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
  have he (e : E) (j : Fin b) :
      ((Test.win (p.mark s e j) (V e) t).read L).UB ⊥
        (Asymptotic.const L.U (ω*((V e).len*t))) := by
    rw [Test.read_win,Win.slope_one (w := p.mark s e j) rfl]
    have hm : (p.mark s e j).cut.J.mass = ω := p.mass
    simpa only [hm,zero_mul,add_zero] using
      (p.mark s e j).read_ub_bot L (D := V e) ht (le_refl 0)
  rw [eq,Fan.Source.sheet,Test.read_sum,map_sum]
  have h (e : E) : ((∑ j, Test.win (p.mark s e j) (V e) t).read L).UB ⊥
      (Asymptotic.const L.U (∑ _ : Fin b, ω*((V e).len*t))) := by
    rw [Test.read_sum,map_sum]
    simpa only [Finset.sup_bot] using
      Read.ub_finset_sup (d := univ) (S := fun _ => ⊥) fun j _ => he e j
  simpa only [Finset.sup_bot] using
    Read.ub_finset_sup (d := univ.filter (fun e => 0 < a e)) (S := fun _ => ⊥) fun e _ => h e

variable [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
  {c R : ℝ} {r : ℕ} (hc : 0 < c) (B : Goldbach.Cubic.Period.LatticeData v.resPrime)
  {P : Prism v.resPrime K}

theorem sheet_current (av : Available v P) (hk : 0 < κ) (hu : c ≤ 1) (hr : 1 ≤ r)
    (ha : ∀ e, a e ≤ 1) (hq : ∑ e, a e ≤ r) (hs : B.covers s)
    (hR : letI := B.sized
          (actual v B.mesh).Rate P 1 R) (hm : (r:ℝ)*(R/c) ≤ t)
    (hv : ∀ e, (inner s hc e).scale κ hk ≤ V e) :
    ((p.sheet s (live s a) V t).read L).UB ⊥
      (Asymptotic.const L.U (ω*b*(Plain.weight (live s a) V*t-averaged v P B s a/c))) := by
  letI := B.sized
  have ht : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hR.pos.le hc.le)).trans hm
  have h := sheet_extension p L s (live s a) _ V hv ht
  refine (h.trans (inner_price p L s a hc B av hk hu hr ha hq hs hR hm)).weaken ?_
  rw [← map_add,Asymptotic.const_le]
  exact le_of_eq (by ring)

end Goldbach.Arithmetic.Prior
end


noncomputable section
namespace Goldbach.Arithmetic.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Jets ProbeCalculus Cone Filter NumberField WindowPrice Finset Fan
open Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.LatticeData
open scoped Classical BigOperators

variable {K X E J : Type} [Field K] [NumberField K] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
  [Finite X] [Nonempty X] [Fintype E] [Fintype J] [DecidableEq J]
  {A : Env X} {ω κ t R c : ℝ} {b n r : ℕ} {F : Leaf K b} (p : Fan.Source A F ω)
  {v : FinPlace K} (L : ScaledModel v κ) [L.WindowLaws]
  (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
  (u : J × E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
  (a : J × E → ℕ) (V : J × E → Band)
  (hc : 0 < c) (B : Goldbach.Cubic.Period.LatticeData v.resPrime)
  {P : Prism v.resPrime K} (o : J)

def col {Y : Type} (f : J × E → Y) (j : J) := fun e => f (j,e)

theorem columns_sheet :
    p.sheet u (live u a) V t =
      ∑ j, p.sheet (col u j) (live (col u j) (col a j)) (col V j) t := by
  simp only [Fan.Source.sheet,sum_filter,Fintype.sum_prod_type]
  rfl

theorem columns_weight :
    Plain.weight (live u a) V =
      ∑ j, Plain.weight (live (col u j) (col a j)) (col V j) := by
  simp only [Plain.weight,sum_filter,Fintype.sum_prod_type]
  rfl

set_option maxHeartbeats 1350000 in
theorem columns_price (av : Available v P) (hk : 0 < κ) (hu : c ≤ 1) (hr : 1 ≤ r)
    (ha : ∀ e, a (o,e) ≤ 1) (hq : ∑ e, a (o,e) ≤ r) (hs : B.covers s)
    (hR : letI := B.sized
          (actual v B.mesh).Rate P 1 R) (hm : (r:ℝ)*(R/c) ≤ t)
    (ho : ∀ e, u (o,e) = s e) (hv : ∀ e, (inner s hc e).scale κ hk ≤ V (o,e)) :
    ((p.sheet u (live u a) V t).read L).UB ⊥
      (Asymptotic.const L.U (ω*b*(Plain.weight (live u a) V*t-averaged v P B s (col a o)/c))) := by
  letI := B.sized
  have ht : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hR.pos.le hc.le)).trans hm
  let value := averaged v P B s (col a o)/c
  have eq : Plain.weight (live u a) V*t-value =
      ∑ j, (Plain.weight (live (col u j) (col a j)) (col V j)*t -
        if j = o then value else 0) := by
    rw [columns_weight,sum_mul,sum_sub_distrib]
    simp
  have h (j : J) :
      ((p.sheet (col u j) (live (col u j) (col a j)) (col V j) t).read L).UB ⊥
        (Asymptotic.const L.U (ω*b*(Plain.weight (live (col u j) (col a j)) (col V j)*t -
          if j = o then value else 0))) := by
    by_cases hj : j = o
    · subst j
      rw [if_pos rfl,show col u o = s from funext ho]
      exact sheet_current p L s (col a o) (col V o) hc B av hk hu hr ha hq hs hR hm hv
    rw [if_neg hj,sub_zero]
    exact sheet_full p L _ _ _ ht
  rw [columns_sheet,Test.read_sum,eq,mul_sum,map_sum]
  simpa only [Finset.sup_bot] using
    Read.ub_finset_sup (d := univ) (S := fun _ => ⊥) fun j _ => h j

def earnings (v : FinPlace K) (P : Prism v.resPrime K)
    (B : Goldbach.Cubic.Period.LatticeData v.resPrime) (o : J)
    (q : Path n → J × E → ℕ) := ∑ i, averaged v P B s (col (q i) o)

set_option maxHeartbeats 1800000 in
theorem priced_tree (y : Path n → Fan.Source A F ω) (q : Path n → J × E → ℕ)
    (av : Available v P) (hk : 0 < κ) (hu : c ≤ 1) (hr : 1 ≤ r)
    (ha : ∀ i e, q i (o,e) ≤ 1) (hq : ∀ i, ∑ e, q i (o,e) ≤ r) (hs : B.covers s)
    (hR : letI := B.sized
          (actual v B.mesh).Rate P 1 R) (hm : (r:ℝ)*(R/c) ≤ t)
    (ho : ∀ e, u (o,e) = s e) (hv : ∀ e, (inner s hc e).scale κ hk ≤ V (o,e)) :
    ((stack u (live u ∘ q) y V t).read L).UB ⊥
      (Asymptotic.const L.U (ω*b*(Plain.bands (live u ∘ q) V*t - earnings s v P B o q/c))) := by
  rw [Plain.bands,earnings,sum_mul,Finset.sum_div,← sum_sub_distrib,mul_sum,map_sum,
    stack,Test.read_sum]
  simpa only [Finset.sup_bot,Function.comp_apply] using
    Read.ub_finset_sup (d := univ) (S := fun _ => ⊥) fun i _ =>
      columns_price (y i) L s u (q i) V hc B o av hk hu hr (ha i) (hq i) hs hR hm ho hv

end Goldbach.Arithmetic.Prior
end
end FileGBLeafScale

section FileGBPriorRows
/-!
# 同一读数上的叶接触和前缀两笔费用

把基底保留在比较右侧。先给出整包的标记，再读出新的整数前缀。
两个容量差用的是同一个扇区和同一个局部模型。
-/

noncomputable section
namespace Goldbach.Arithmetic.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Jets ProbeCalculus Cone Filter NumberField WindowPrice Finset Fan
open Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.LatticeData
open scoped Classical BigOperators

variable {K E J : Type} [Field K] [NumberField K] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
  [Fintype E] [Fintype J] [DecidableEq J] {I : Sector}
  {b n r m j : ℕ} [NeZero m] {κ H h R η : ℝ}
  {v : FinPlace K} (L : ScaledModel v κ) [L.WindowLaws]
  (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
  (u : J × E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (q : E → ℕ)
  (a : Path n → J × E → ℕ) (V : J × E → Band)
  (P : Prism v.resPrime K) (B : Goldbach.Cubic.Period.LatticeData v.resPrime) (o : J)

def returnAt (j : ℕ) :=
  j*Real.log v.resPrime.val*depth (withOrders s q) + (2:ℝ)^n * earnings s v P B o a

def changes (H h : ℝ) (m : ℕ) :=
  H * Plain.bands (live u ∘ a) V + h*Plain.slope K m

theorem compare_ub (D : Pack K b I) {x y : ℝ}
    (hm : (D.mark.read L).UB ⊥ (Asymptotic.const L.U (I.mass*b*x)))
    (hp : ((Plain.prior D m h).read L).UB (D.all.read L)
      (Asymptotic.const L.U (I.mass*b*y))) :
    ((D.all + Plain.prior D m h).read L).UB (D.base.read L)
      (Asymptotic.const L.U (I.mass*b*(x+y))) := by
  rw [Test.read_add]
  have hu : (D.all.read L).UB (D.base.read L) (Asymptotic.const L.U (I.mass*b*x)) := by
    rw [Pack.all,Test.read_add]
    simpa only [sup_bot_eq] using hm.sup_left (D.base.read L)
  have hv := (hp.sup_left (D.all.read L))
  rw [sup_idem] at hv
  rw [mul_add,add_comm,map_add]
  exact hv.trans hu

structure Cover (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
    (v : FinPlace K) (P : Prism v.resPrime K) (B : Goldbach.Cubic.Period.LatticeData v.resPrime)
    (R : ℝ) : Prop where
  mesh : B.covers s
  av : Available v P
  one : letI := B.sized
        (actual v B.mesh).Rate P 1 R
  prime : letI := B.sized
          (actual v B.mesh).Rate P v.resPrime.val R

theorem relative_inside (g : Stretch η) (hk : 0 < κ) (n : ℕ) (e : E) :
    (inner s (c := ((2:ℝ)^n)⁻¹) (by positivity) e).scale κ hk ≤ windows s g n hk e := by
  have h₁ : ((1-η)/2)^n ≤ ((2:ℝ)^n)⁻¹ := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ g.pos_lo.le (by linarith [g.pos]) _
  have h₂ : ((2:ℝ)^n)⁻¹ ≤ ((1+η)/2)^n := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [g.pos]) _
  apply Band.le_iff.mpr
  let D := actualBand s e
  change ((1-η)/2)^n*(κ*D.lo) ≤ κ*(((2:ℝ)^n)⁻¹*D.lo) ∧
    κ*(((2:ℝ)^n)⁻¹*D.hi) ≤ ((1+η)/2)^n*(κ*D.hi)
  rw [mul_left_comm κ,mul_left_comm κ]
  exact ⟨mul_le_mul_of_nonneg_right h₁ (mul_pos hk D.pos).le,
    mul_le_mul_of_nonneg_right h₂ (mul_pos hk D.hi_pos).le⟩

set_option maxHeartbeats 1700000 in
theorem compare_at (D : Pack K b I) (F : Leaf K b) (g : Stretch η)
    (Z : Cover s v P B R) (hk : 0 < κ) (hr : 1 ≤ r)
    (hm : v.resPrime.val^j ∣ m) (hq : ∑ e, q e ≤ r)
    (ha : ∀ i e, a i (o,e) ≤ 1) (had : ∀ i, ∑ e, a i (o,e) ≤ r)
    (ho : ∀ e, u (o,e) = s e) (hz : ∀ e, windows u g n hk e ≤ V e)
    (ht : ((r:ℝ)+j)*R ≤ h) (hH : (r:ℝ)*(R*2^n) ≤ H)
    (hmark : D.Marks s q (fun D => D.scale κ hk) h)
    (hy : ∃ y : Path n → Fan.Source D.env F I.mass, D.mark = stack u (live u ∘ a) y V H) :
    ((D.all + Plain.prior D m h).read L).UB (D.base.read L)
      (Asymptotic.const L.U (I.mass*b*(changes (K := K) u a V H h m -
        returnAt s q a P B o j))) := by
  letI := B.sized
  have hp := prefix_allowance L D s q B.mesh Z.av hk hr hm hq Z.mesh Z.one Z.prime ht hmark
  obtain ⟨y,hy⟩ := hy
  let c := ((2:ℝ)^n)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hc₁ : c ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hh : (r:ℝ)*(R/c) ≤ H := by simpa only [c,div_inv_eq_mul] using hH
  have hv (e : E) : (inner s hc e).scale κ hk ≤ V (o,e) := by
    refine (relative_inside s g hk n e).trans ?_
    have he : windows s g n hk e = windows u g n hk (o,e) := by
      simp only [windows,actualBand,ho]
    rw [he]
    exact hz _
  have hw := priced_tree L s u V hc B o y a Z.av hk hc₁ hr ha had Z.mesh Z.one hh ho hv
  rw [← hy] at hw
  refine (compare_ub L D hw hp).weaken (Asymptotic.const_le.mpr ?_)
  unfold changes returnAt c
  rw [div_inv_eq_mul]
  exact le_of_eq (by ring)

end Goldbach.Arithmetic.Prior
end


noncomputable section
namespace Goldbach.Arithmetic.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Jets ProbeCalculus Cone Filter NumberField WindowPrice Finset Fan
open Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.LatticeData
open scoped Classical BigOperators

variable {K E J Y : Type} [Field K] [NumberField K] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
  [Fintype E] [Fintype J] [DecidableEq J] [Finite Y] {I : Sector}
  {b n r m j : ℕ} [NeZero m] {κ H h R η ℓ : ℝ}
  {v : FinPlace K} (L : ScaledModel v κ) [L.WindowLaws]
  (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
  (u : J × E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (q : E → ℕ)
  (a : Path n → J × E → ℕ) (V : J × E → Band)
  (P : Prism v.resPrime K) (B : Goldbach.Cubic.Period.LatticeData v.resPrime) (o : J)
  (F : Leaf K b) (S : ℕ → Stage K b) (β : Module.Basis Y ℤ (𝓞 K)) (radius : ℕ → Fin b → ℝ)

theorem row_limit (hq : ∑ e, q e ≤ r) (h : ∀ e, ∑ i, a i (o,e) = q e) (i : Path n) :
    ∑ e, a i (o,e) ≤ r := by
  refine le_trans ?_ hq
  refine sum_le_sum fun e _ => ?_
  rw [← h e]
  exact single_le_sum (f := fun j => a j (o,e)) (fun _ _ => Nat.zero_le _) (mem_univ i)

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 5000 in
theorem assembled (T : Tree η n I) (g : Stretch η)
    (Z : Cover s v P B R) (hk : 0 < κ) (hr : 1 ≤ r)
    (hm : v.resPrime.val^j ∣ m) (hq : ∑ e, q e ≤ r)
    (ha : ∀ i e, a i (o,e) ≤ 1) (had : ∀ e, ∑ i, a i (o,e) = q e)
    (hd : Goldbach.Cubic.Period.Arch.DisjointTags s)
    (hs : ∀ e, (s e).lo < (s e).hi)
    (ho : ∀ e, u (o,e) = s e) (hz : ∀ e, windows u g n hk e ≤ V e)
    (ht : ((r:ℝ)+j)*R ≤ h) (hH : (r:ℝ)*(R*2^n) ≤ H) (he : 3^n*h ≤ H) :
    let D := assemble F S β radius H ℓ u V T (live u ∘ a)
    ((D.all + Plain.prior D m h).read L).UB (D.base.read L)
      (Asymptotic.const L.U (I.mass*b*(changes (K := K) u a V H h m -
        returnAt s q a P B o j))) := by
  letI := B.sized
  intro D
  have hh : 0 ≤ h := (mul_nonneg (by positivity) Z.one.pos.le).trans ht
  have hj (e : E) (i : Path n) : (live u ∘ a) i (o,e) = a i (o,e) := by
    simp only [Function.comp_apply,live,ho,if_pos (hs e)]
  have hmark : D.Marks s q (fun D => D.scale κ hk) h := by
    refine Fan.chosen F S β radius H ℓ u V g T (live u ∘ a) s (fun e => (o,e)) q
      hd ho (fun e i => (hj e i).trans_le (ha i e)) ?_ hk hz h hh he
    intro e
    simp_rw [hj]
    exact had e
  refine compare_at L s u q a V P B o D F g Z hk hr hm hq ha (row_limit q a o hq had)
    ho hz ht hH hmark ?_
  rw [T.mass]
  exact (Fan.trace F S β radius H ℓ u V T (live u ∘ a)).2

end Goldbach.Arithmetic.Prior
end


noncomputable section
namespace Goldbach.Arithmetic.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Jets ProbeCalculus Cone Filter NumberField WindowPrice Finset Fan
open Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.LatticeData
open scoped Classical BigOperators

variable {K E J Y : Type} [Field K] [NumberField K] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
  [Fintype E] [Fintype J] [DecidableEq J] [Finite Y] {I : Sector} [Profiles]
  {b n r m j : ℕ} [NeZero m] {κ H h R η ℓ : ℝ}
  {v : FinPlace K} (Ξ : PriceSystem K)
  (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
  (u : J × E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (q : E → ℕ)
  (a : Path n → J × E → ℕ) (V : J × E → Band)
  (P : Prism v.resPrime K) (B : Goldbach.Cubic.Period.LatticeData v.resPrime) (o : J)
  (F : Leaf K b) (S : ℕ → Stage K b) (β : Module.Basis Y ℤ (𝓞 K)) (radius : ℕ → Fin b → ℝ)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1750000 in
theorem cost_at (T : Tree η n I) (g : Stretch η)
    (Z : Cover s v P B R) (hk : 0 < κ) (hr : 1 ≤ r)
    (hm : v.resPrime.val^j ∣ m) (hq : ∑ e, q e ≤ r)
    (ha : ∀ i e, a i (o,e) ≤ 1) (had : ∀ e, ∑ i, a i (o,e) = q e)
    (hd : Goldbach.Cubic.Period.Arch.DisjointTags s)
    (hs : ∀ e, (s e).lo < (s e).hi)
    (ho : ∀ e, u (o,e) = s e) (hz : ∀ e, windows u g n hk e ≤ V e)
    (ht : ((r:ℝ)+j)*R ≤ h) (hH : (r:ℝ)*(R*2^n) ≤ H) (he : 3^n*h ≤ H) :
    let D := assemble F S β radius H ℓ u V T (live u ∘ a)
    (Ξ.W v κ).cost (D.all + Plain.prior D m h) ≤ Ξ.C.cost D.base +
      I.mass*b*(changes (K := K) u a V H h m - returnAt s q a P B o j) := by
  intro D
  have hbase : D.base.Taps := (Fan.trace F S β radius H ℓ u V T (live u ∘ a)).1
  rw [← Ξ.taps v hk hbase]
  exact (Ξ.W_transfer v hk).cost_le_of_ub fun L =>
    assembled (ℓ := ℓ) L s u q a V P B o F S β radius T g Z hk hr hm hq ha had hd hs ho hz ht hH he

theorem balance {C W B A U s D X z V : ℝ}
    (hv : 0 < V) (hs : 0 ≤ s)
    (hc : A ≤ V * D) (hu : U ≤ s*B + V*(s*X-z))
    (hw : W ≤ U + (1-s)*C + s*A) :
    z + s*((C-B)/V-X-D) ≤ ((C-B)/V-X) - ((W-B)/V-X) := by
  have he := mul_le_mul_of_nonneg_left hc hs
  field_simp
  linarith only [hu,hw,he]

end Goldbach.Arithmetic.Prior
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Module
open scoped Classical BigOperators

variable {K B J : Type} [Field K] [NumberField K] [Profiles]
  [Fintype B] [Fintype J] [DecidableEq J] {I : Sector} {b : ℕ}
  (M : Mixer B) (c : J → ℕ) (F : (J → Row B) → Pack K b I)
  (P : ℕ) [NeZero P] {h κ s D : ℝ} (y : (J → Row B) → ℝ)
  (Ξ : PriceSystem K) (v : FinPlace K) (x z : (J → Row B) → ℝ)

theorem reserve_total (hk : 0 < κ)
    (hu : ∀ i, (Ξ.W v κ).cost (((F i).all + Plain.prior (F i) P h).scale s) ≤
      s*Ξ.C.cost (F i).base + I.mass*b*(s*x i-z i)) :
    (Ξ.W v κ).cost ((prepaid F P h).scale s) ≤
      s*(∑ i, Ξ.C.cost (F i).base) + volume I b (J → Row B)*(s*(𝔼 i, x i)-(𝔼 i, z i)) := by
  have eq : (prepaid F P h).scale s =
      bundle F (fun i => ((F i).all + Plain.prior (F i) P h).scale s) := by
    simp only [prepaid,bundle,map_sum,Test.pull_scale]
  rw [eq,group_cost F (Ξ.W_transfer v hk),mul_sum,mul_expect,← expect_sub_distrib,
    volume,mul_assoc (I.mass*(b:ℝ)),← Finset.card_univ,Finset.card_mul_expect,Finset.mul_sum,
    ← sum_add_distrib]
  exact sum_le_sum fun i _ => hu i

set_option maxHeartbeats 930000 in
theorem reserve_rebate (hk : 0 < κ) (hb : 0 < b) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ i, (F i).base.Taps)
    (hp : Ξ.C.cost (∑ i, peakTest M c F y i) ≤ volume I b (J → Row B)*D)
    (hu : ∀ i, (Ξ.W v κ).cost (((F i).all + Plain.prior (F i) P h).scale s) ≤
      s*Ξ.C.cost (F i).base + I.mass*b*(s*x i-z i)) :
    (𝔼 i, z i) + s*(normalized M c F P h y Ξ.C x-D) ≤
      normalized M c F P h y Ξ.C x - normalized M c F P h y (Ξ.W v κ) x := by
  let _ : Nonempty B := ⟨M.root⟩
  have hv : 0 < volume I b (J → Row B) :=
    mul_pos (mul_pos I.mass_pos (Nat.cast_pos.mpr hb)) (Nat.cast_pos.mpr Fintype.card_pos)
  have he : (∑ i, (Ξ.W v κ).cost (F i).base) = ∑ i, Ξ.C.cost (F i).base :=
    sum_congr rfl fun i _ => Ξ.taps v hk (hc i)
  have ht : (∑ i, peakTest M c F y i).Taps := by
    rw [Test.Taps,Test.all_sum]
    exact fun i _ => peak_taps M c F y i
  have hw := Ξ.recession_add v hk hs ht.pure (prepaid F P h)
  rw [add_comm (∑ i, peakTest M c F y i),← finish] at hw
  unfold normalized premium
  rw [he]
  exact Prior.balance hv hs.1 hp (reserve_total F P Ξ v x z hk hu) hw

end Goldbach.Arithmetic.Terminal.Batch
end

/-!
# 按右平移平均的真实叶账

先对每个源行用它自己的路径排列，再对三种行求均值。
前缀按总阶扣一次，接触按实际出现的副本数扣。
-/

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Inputs
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.LatticeData
open WindowPrice Jets Cone ProbeCalculus NumberField Finset Board Mixer Fan Batch EqualEdge
open scoped Classical BigOperators

variable {K B J E U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype E] [Fintype U]
  {n k : ℕ} {C ℓ η W z : ℝ}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (A : Inputs u q J n k C ℓ η W z) (o : J) (R : B → U → E → ℕ)
  (v : FinPlace K) (P : Prism v.resPrime K) (G : Period.LatticeData v.resPrime)
  (j : ℕ)

def prior_order (i : J → Row B) : E → ℕ := (i o).elim q (fun _ => 0)

def prior_return (i : J → Row B) :=
  Prior.returnAt u (prior_order (q := q) o i) (A.a i) P G o j

theorem prior_exact (i : J → Row B) (e : E) :
    ∑ t, A.a i t (o,e) = prior_order (q := q) o i e := by
  simpa only [Finset.sum_apply,local_order,prior_order] using congrFun (A.sum_orders o i) e

theorem prior_size {r : ℕ} (hq : ∀ b, ∑ e, q b e ≤ r) (i : J → Row B) :
    ∑ e, prior_order (q := q) o i e ≤ r := by
  unfold prior_order
  rcases i o with b|b
  · exact hq b
  simp

theorem zero_label (s : E → Period.Band Gal(K/ℚ)) :
    averaged v P G s 0 = 0 := by
  letI := G.sized
  simp [averaged,Period.LatticeData.value,Jets.Table.cross,Jets.Table.pair,Mesh.orders]

def prior_origin (u : E → Period.Band Gal(K/ℚ)) (b : B) :=
  j*Real.log v.resPrime.val * depth (withOrders u (q b)) +
    (2:ℝ)^n * ∑ l, averaged v P G u (R b l)

theorem earnings_row (ha : A.assigned o R) (i : J → Row B) :
    A.prior_return o v P G j i =
      source_pay (prior_origin (n := n) (q := q) R v P G j u) (i o) := by
  unfold prior_return Prior.returnAt Prior.earnings prior_order
  have he (t : Path n) : Prior.col (A.a i t) o = A.local_order o i t := rfl
  simp_rw [he]
  rcases hi : i o with b|b
  · obtain ⟨π,hπ⟩ := ha i b hi
    have h : ∑ t, averaged v P G u (A.local_order o i t) =
        ∑ l, averaged v P G u (R b l) := by
      exact Fintype.sum_equiv π _ _ fun t => by rw [hπ]
    rw [h]
    rfl
  simp only [Sum.elim_inr,source_pay,A.empty_order o hi,zero_label,sum_const_zero,
    mul_zero,add_zero,depth,withOrders,Period.Band.depth,Pi.zero_apply,Nat.cast_zero,zero_mul]

theorem prior_total [Nonempty B] (ha : A.assigned o R) :
    Board.scale B * (𝔼 i, A.prior_return o v P G j i) =
      j*Real.log v.resPrime.val * depthSum u q +
        (2:ℝ)^n * (∑ b, ∑ l, averaged v P G u (R b l)) := by
  simp_rw [A.earnings_row o R v P G j ha]
  rw [Board.source_at,depthSum,mul_sum,mul_sum,← sum_add_distrib]
  rfl

theorem prior_duplicate [Nonempty B] (d : ℕ)
    (ha : A.assigned o (duplicate (Fin d) R)) (f t : ℕ) :
    Board.scale B * (𝔼 i, A.prior_return o v P G (1+t*f) i) =
      (2:ℝ)^n*d*(∑ b, ∑ l, averaged v P G u (R b l)) +
        Period.Book.digitCost f t v * depthSum u q := by
  rw [A.prior_total o _ v P G _ ha]
  simp only [Fintype.sum_prod_type,duplicate,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Period.Book.digitCost,← Finset.mul_sum]
  ring

end Goldbach.Arithmetic.Terminal.Inputs
end
end FileGBPriorRows

section FileGBSlidePair
/-!
# 小素位的两份储备

整张高度表使用同一格距，整张模数表使用同一指数增量。
有素位参与时，模数至少为二，于是指数增长可直接由前缀预算控制。
-/

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.Clock
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset
open Real (log)
open scoped Classical BigOperators

variable {r f l j i t s : ℕ} {x w ρ U : ℝ} (F : Clock r x)
include F

theorem prefix_size (S : Finset Nat.Primes) {p : Nat.Primes}
    (hp : p ∈ S) (hf : (f:ℝ)*log (Schedule.base S) ≤ r) :
    (f:ℝ) ≤ (r:ℝ)^3 := by
  have he : Schedule.base S = p.val * Schedule.base (S.erase p) :=
    (mul_prod_erase S (fun p => p.val) hp).symm
  have h₂ : 2 ≤ Schedule.base S :=
    p.property.two_le.trans (Nat.le_of_dvd (Schedule.base_pos S) (by rw [he]; exact dvd_mul_right ..))
  have hc : 1 ≤ 2*log (Schedule.base S) := by
    have ht := (Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast h₂ : (2:ℝ) ≤ Schedule.base S))
    linarith only [ht]
  have hh := Scale.grow F.oneR (by decide : 1 < 3) 2 (by linarith only [F.rank])
  rw [pow_one] at hh
  linarith only [hh,hf,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg f : (0:ℝ) ≤ f)]

theorem shift_room (hρ : 0 < ρ) (hl : 1 ≤ l) (hu : ((l:ℝ)+j)*ρ ≤ U)
    (hU : 1+U ≤ x) (hw : w ≤ r) (hs : s < r) (hi : i < r^6) (ht : t < r^6)
    (hf : l ≤ f) (hf' : (f:ℝ) ≤ (r:ℝ)^3) :
    ((l:ℝ)+↑(1+t*f:ℕ))*ρ ≤ (r:ℝ)^250-(Scale.depth r w i+s*U)-U := by
  have ha₀ : ((0 : ℕ) : ℝ) ≤ x * (r:ℝ)^2 := by
    rw [Nat.cast_zero]
    exact mul_nonneg F.xpos.le (sq_nonneg (r:ℝ))
  have hv := F.ceiling (i := i) (a := 0) (j := s+1) hs hU hw ha₀ hi
  rw [Nat.cast_succ,add_mul,one_mul] at hv
  have h₀ : 1 ≤ (l:ℝ)+j :=
    (by exact_mod_cast hl : (1:ℝ) ≤ l).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have h₁ : ρ ≤ r := by
    linarith only [F.le,hu,hU,le_mul_of_one_le_left hρ.le h₀]
  have h₂ : (t:ℝ)*f ≤ (r:ℝ)^9 := by
    have ht' : (t:ℝ) ≤ (r:ℝ)^6 := by exact_mod_cast ht.le
    exact (mul_le_mul ht' hf' (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  have h₃ : (l:ℝ) ≤ (r:ℝ)^9 :=
    ((Nat.cast_le.mpr hf).trans hf').trans (pow_le_pow_right₀ F.oneR (by decide))
  have h₄ : ((l:ℝ)+↑(1+t*f:ℕ))*ρ ≤ (r:ℝ)^10*3 := by
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul]
    have ha : (l:ℝ)+(1+t*f:ℝ) ≤ 3*(r:ℝ)^9 := by
      linarith only [h₂,h₃,one_le_pow₀ (n := 9) F.oneR]
    exact (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)).trans_eq (by ring)
  rw [Scale.depth]
  linarith only [h₄,hv,pow_le_pow_right₀ F.oneR (by decide : 9 ≤ 10),
    Scale.grow F.oneR (by decide : 10 < 250) 4 (by linarith only [F.rank])]

end Goldbach.Arithmetic.Terminal.Scale.Clock
end


noncomputable section
namespace Goldbach.Arithmetic.Small
open NumberField Finset
open scoped Classical BigOperators

def slide_toll (B : Type) [Fintype B] (ν : ℕ) :=
  (Fintype.card B:ℝ)*(3*(4/((ν:ℝ)^10)^7)+2*((((2^ν:ℕ):ℝ)^40)⁻¹))

end Goldbach.Arithmetic.Small
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open OAI.NumberTheory.Beal.Jets Goldbach.Cubic.Period.LatticeData
open Moving Small
open Real (log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype E] [Fintype U] [LinearOrder Gal(K/ℚ)]
  {D a ν s l j : ℕ} [NeZero D]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)

variable (c : Fin s → OptionAt B U a ν v.resPrime.val) (b : Fin s → Bool)
  (G : Schedule.Layout M ρ l j (M.notch u (multiple q ν)))
  (hs : s < 2^ν) (o : OptionAt B U a ν v.resPrime.val)
  (rates : ∀ p : Nat.Primes, ℝ → Period.LatticeData p)
  (labs : ∀ v : FinPlace K, Prism v.resPrime K) (x : ℝ)
  (S : Finset Nat.Primes) (f : ℕ) (A : Glass.Realization K)
  (z : ℝ) (w : FinPlace K)

def overlap_grid (i t : ℕ) :=
  let m := Schedule.base S
  (T.coldGrid c b G A hs o m f z i t).overlap
    (M.assessed rates labs x u (multiple q ν) 2 j G.t)
    ((Fintype.card B:ℝ)*G.U*(prices K (target Y.w D (2^ν) (a+1)) (powers m f) t)) w

set_option maxRecDepth 6400 in
set_option maxHeartbeats 2100000 in
theorem slide_ready (ho : o.coefficient = 2^j) (hρ : 0 < ρ)
    (hr : 1 ≤ l) (hQ : ∀ i, ∑ e, multiple q ν i e ≤ l)
    (hJ : (rates w.resPrime x).covers u) (hp : w.resPrime ∈ S)
    (av : Available w (labs w)) (hR : Schedule.priced (ρ := ρ) rates labs x w)
    (hf : l+⌈ρ*G.U⌉₊ ≤ f)
    (hm : Schedule.base S ∣ D) (hP : (f:ℝ)*log (Schedule.base S) ≤ ((2^ν:ℕ):ℝ))
    (hG : 1+G.U ≤ (ν:ℝ)^10) (hz₀ : 0 ≤ z) (hz : z ≤ ((2^ν:ℕ):ℝ))
    {m : ℕ} (hm₁ : (m:ℝ) ≤ (ν:ℝ)^10*((2^ν:ℕ):ℝ)^2) (hm₂ : (m:ℝ)*z = G.U) :
    table ((2^ν:ℕ)^6) (T.overlap_grid c b G hs o rates labs x S f A z w) ≤
      slide_toll B ν := by
  let r : ℕ := 2^ν
  let n := powers (Schedule.base S) f
  let d := (r:ℝ)^6
  let H := (r:ℝ)^300
  let h := (r:ℝ)^250
  let W := target Y.w D r (a+1)
  let y := entry (T.input c hs.le) b G A.posted n H h d z
  let κ := Board.center (board M u (multiple q ν) b G)
  let p := (f:ℝ)*log (Schedule.base S)
  have hp' (t) : log (n (1+t)) - log (n t) = p := by
    exact Goldbach.Arithmetic.Terminal.Scale.rate (Schedule.base S) f t
  have E := T.box_ready A.posted hm hP hz c hs.le G hρ hG hz₀ hm₁ (b' := 0) (by decide)
  have J := T.box_ready A.posted hm hP hz c hs.le G hρ hG hz₀
    (a' := 0) (b' := 1) (by rw [Nat.cast_zero]; positivity) le_rfl
  refine Moving.two_slides (N := r^6) (m := m) (by unfold r; positivity) y
    (prices K W n) (d+κ) z (finrank ℚ K*p) (((r:ℝ)^40)⁻¹) (Fintype.card B)
    (4/((ν:ℝ)^10)^7) (Nat.cast_nonneg _)
    (Box.ascend (m := b) T.work.time E hm₁)
    (Box.paid (m := b) T.work.time J hp') _ ?_
  intro i hi t ht
  have ht₀ := T.work.time.time.prefix_size S hp hP
  have hd := T.work.time.time.shift_room hρ hr G.top hG hz hs hi ht
    ((Nat.le_add_right _ _).trans hf) ht₀
  have hi₀ := J.range i hi
  rw [Fintype.card_fin] at hi₀
  have hr₀ := T.work.time.time.pos
  have h₀ := T.chilled_overlap c b G hs o H h (Scale.depth r z i) rates labs x
    S f t w A (prices K W n t) ho hρ hr hQ hJ hp av hR hf (by unfold h r; positivity)
    J.main hi₀.1 hi₀.2 hd
  have hm₃ : d + (((m+i:ℕ):ℝ)*z) = Scale.depth r z i + G.U := by
    rw [Nat.cast_add,add_mul,hm₂,Scale.depth]
    unfold d
    ring
  have h₁ : d+κ+i*z = Scale.depth r z i+κ := by
    rw [Scale.depth]
    unfold d
    ring
  dsimp only [move,y,entry]
  rw [Nat.zero_add,Nat.zero_add,hm₃,hm₂,h₁,mul_comm (finrank ℚ K*p)]
  exact h₀

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end


noncomputable section
namespace Goldbach.Arithmetic.Small
open OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Book
open NumberField Finset Moving
open scoped Classical BigOperators

variable {K I : Type} [Field K] [NumberField K] [Fintype I]

theorem total_mean (n : ℕ) (V : Finset ℕ) (f : I → ℕ → ℕ → FinPlace K → ℝ) :
    mean n (fun y i t => total V (f y i t)) =
      total V (fun w => mean n (fun y i t => f y i t w)) := by
  have he : (fun y i t => total V (f y i t)) =
      ∑ w ∈ above K V, w.place.weight • (fun y i t => f y i t w) := by
    funext y i t
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  rw [he,map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl

theorem total_limit (n A p N : ℕ) (f : I → ℕ → ℕ → FinPlace K → ℝ)
    (e : ℝ) (h : ∀ w ∈ above K (run A p N), mean n (fun y i t => f y i t w) ≤ e) :
    mean n (fun y i t => total (run A p N) (f y i t)) ≤ (run A p N).card * e := by
  rw [total_mean,← total_const (K := K)]
  exact sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (h w hw) w.place.weight_pos.le

end Goldbach.Arithmetic.Small
end


noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open OAI.NumberTheory.Beal.Jets Goldbach.Cubic.Period.LatticeData
open Moving Small
open Real (log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype E] [Fintype U] [LinearOrder Gal(K/ℚ)]
  {D a ν s l j : ℕ} [NeZero D]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)

variable (c : Fin s → OptionAt B U a ν v.resPrime.val) (b : Fin s → Bool)
  (G : Schedule.Layout M ρ l j (M.notch u (multiple q ν)))
  (hs : s < 2^ν) 
  (rates : ∀ p : Nat.Primes, ℝ → Period.LatticeData p)
  (labs : ∀ v : FinPlace K, Prism v.resPrime K) (x : ℝ)
  (f : ℕ) (A : Glass.Realization K)
  (z : ℝ) (F p N : ℕ) {I : Type} [Fintype I] [Nonempty I]
  (o : I → OptionAt B U a ν v.resPrime.val)
open Goldbach.Cubic.Period.Book

def contact_grid (w : FinPlace K) (y : I) (i t : ℕ) :=
  (T.coldGrid c b G A hs (o y) (modulus F p N) f z i t).contact
    (Small.due f t (depthSum u (multiple q ν)) (2^(a+1)*((ν^2:ℕ):ℝ))
      (fun v => ∑ b, ∑ j, Period.LatticeData.amount rates labs x u (R b j) v)) w

set_option maxRecDepth 7700 in
set_option maxHeartbeats 3000000 in
theorem tally_limit (ho : ∀ y, (o y).coefficient = 2^j) (hρ : 0 < ρ)
    (hr : 1 ≤ l) (hQ : ∀ i, ∑ e, multiple q ν i e ≤ l)
    (hJ : ∀ q, (rates q x).covers u)
    (av : ∀ w ∈ above K (run F p N), Available w (labs w))
    (hR : ∀ w ∈ above K (run F p N), Schedule.priced (ρ := ρ) rates labs x w)
    (hf : l+⌈ρ*G.U⌉₊ ≤ f)
    (hm : modulus F p N ∣ D) (hP : (f:ℝ)*log (modulus F p N) ≤ ((2^ν:ℕ):ℝ))
    (hG : 1+G.U ≤ (ν:ℝ)^10) (hz₀ : 0 ≤ z) (hz : z ≤ ((2^ν:ℕ):ℝ))
    {m : ℕ} (hm₁ : (m:ℝ) ≤ (ν:ℝ)^10*((2^ν:ℕ):ℝ)^2) (hm₂ : (m:ℝ)*z = G.U)
    {e : ℝ}
    (hc : ∀ w ∈ above K (run F p N),
      mean ((2^ν:ℕ)^6) (T.contact_grid c b G hs rates labs x f A z F p N o w) ≤ e) :
    mean ((2^ν:ℕ)^6) (fun y i t => total (run F p N)
      (T.unpaid c b G A hs (o y) (modulus F p N) f z i t rates labs x)) ≤
      (run F p N).card * (e+slide_toll B ν) := by
  refine total_limit _ _ _ _ _ _ fun w hw => ?_
  let g := T.contact_grid c b G hs rates labs x f A z F p N o w
  let h := fun y => T.overlap_grid c b G hs (o y) rates labs x (bag F p N) f A z w
  change mean ((2^ν:ℕ)^6) (g+h) ≤ _
  rw [map_add]
  refine add_le_add (hc w hw) (mean_le fun y => ?_)
  exact T.slide_ready c b G hs (o y) rates labs x (bag F p N) f A z w
    (ho y) hρ hr hQ (hJ _) ((in_bag _ _ _ _).mpr (above_iff.mp hw))
    (av w hw) (hR w hw) hf hm hP hG hz₀ hz hm₁ hm₂

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end
end FileGBSlidePair

section FileGBPriorTally
/-!
# 保留基底和前缀的缩放

同一次缩放同时作用于列顶、标记以及已有的整数前缀。
行顶的整基费用在全部实读之后统一扣除。
-/

noncomputable section
namespace Goldbach.Arithmetic.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Jets ProbeCalculus Cone Filter NumberField WindowPrice Finset
open scoped Classical BigOperators

theorem scale_prior {K : Type} [Field K] [NumberField K] {I : Sector} {b : ℕ}
    (D : Pack K b I) (m : ℕ) [NeZero m] (h α : ℝ) :
    (D.all + Plain.prior D m h).scale α =
      (D.temper α).all + Plain.prior (D.temper α) m (α*h) := by
  rw [map_add,Pack.temper_all]
  simp only [Plain.prior,Purse.test,Test.tap,Test.scale_run,Pack.temper]
  rfl

end Goldbach.Arithmetic.Prior
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Inputs
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.LatticeData
open WindowPrice Jets Cone ProbeCalculus NumberField Finset Board Mixer Fan Batch EqualEdge
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype E] [Profiles]
  {n k l m j : ℕ} [NeZero m] {C ℓ η W z H h α R : ℝ}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (A : Inputs u q J n k C ℓ η W z) (o : J) (Ξ : PriceSystem K)
  (v : FinPlace K) (P : Prism v.resPrime K) (G : Period.LatticeData v.resPrime)

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 6800 in
theorem scaled_row (Z : Prior.Cover u v P G R) (hα : 0 ≤ α) (hl : 1 ≤ l)
    (hm : v.resPrime.val^j ∣ m) (hq : ∀ b, ∑ e, q b e ≤ l)
    (hd : Period.Arch.DisjointTags u) (hs : ∀ e, (u e).lo < (u e).hi)
    (ho : ∀ e, A.V (o,e) = u e)
    (ht : ((l:ℝ)+j)*R ≤ α*h) (hH : (l:ℝ)*(R*2^n) ≤ α*H) (he : 3^n*h ≤ H)
    (i : J → Row B) :
    let D := prepared A.V A.R A.S A.β C ℓ H A.T A.activeAt A.grid.mother i
    (Ξ.W v A.κ).cost ((D.all + Plain.prior D m h).scale α) ≤ α*Ξ.C.cost D.base +
      A.I.mass*A.b*(α*reference (K := K) H A.activeAt m h A.grid.mother i -
        A.prior_return o v P G j i) := by
  intro D
  let D₁ := prepared A.V A.R A.S A.β C ℓ (α*H) A.T A.activeAt A.grid.mother i
  let a := Goldbach.Arithmetic.radius (A.R i) C ℓ
  have he₁ : D.temper α = D₁ :=
    Fan.temper (A.R i) (A.S i) A.β a H ℓ A.V A.grid.mother (A.T i) (A.activeAt i) α
  have hz : 3^n*(α*h) ≤ α*H := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left he hα
  have hu := Prior.cost_at Ξ u A.V (prior_order (q := q) o i) (A.a i) A.grid.mother
    P G o (A.R i) (A.S i) A.β a (ℓ := ℓ) (A.T i) A.g Z A.hk hl
    hm (prior_size o hq i) (fun p e => A.ha i p (o,e)) (A.prior_exact o i)
    hd hs ho A.grid.cover ht hH hz
  change (Ξ.W v A.κ).cost (D₁.all + Plain.prior D₁ m (α*h)) ≤ Ξ.C.cost D₁.base +
    A.I.mass*A.b*(Prior.changes (K := K) A.V (A.a i) A.grid.mother (α*H) (α*h) m -
      A.prior_return o v P G j i) at hu
  rw [← he₁,← Prior.scale_prior] at hu
  have hfee : Prior.changes (K := K) A.V (A.a i) A.grid.mother (α*H) (α*h) m =
      α*reference (K := K) H A.activeAt m h A.grid.mother i := by
    unfold Prior.changes reference activeAt
    ring
  rw [← Ξ.C_scale_nonneg hα D.base,← hfee]
  exact hu

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 6800 in
theorem small_rebate (M : Mixer B) (y : (J → Row B) → ℝ)
    (Z : Prior.Cover u v P G R) (hα : α ∈ Set.Icc (0:ℝ) 1) (hl : 1 ≤ l)
    (hm : v.resPrime.val^j ∣ m) (hq : ∀ b, ∑ e, q b e ≤ l)
    (hd : Period.Arch.DisjointTags u) (hs : ∀ e, (u e).lo < (u e).hi)
    (ho : ∀ e, A.V (o,e) = u e)
    (ht : ((l:ℝ)+j)*R ≤ α*h) (hH : (l:ℝ)*(R*2^n) ≤ α*H) (he : 3^n*h ≤ H)
    {t L : ℝ} (hr : 0 ≤ L) (ht₀ : 0 ≤ t) (hy : ∀ i, y i ≤ t)
    (hx : let F := prepared A.V A.R A.S A.β C ℓ H A.T A.activeAt A.grid.mother
          ∀ i x b d, |coord A.β d ((result M A.c F i).out x b)| ≤ Real.exp L) :
    (𝔼 i, A.prior_return o v P G j i) +
      α*(A.tally M m H h y Ξ.C - integerFee (K →+* ℂ) L t) ≤
      A.tally M m H h y Ξ.C - A.tally M m H h y (Ξ.W v A.κ) := by
  let F := prepared A.V A.R A.S A.β C ℓ H A.T A.activeAt A.grid.mother
  refine reserve_rebate M A.c F m y Ξ v
    (reference (K := K) H A.activeAt m h A.grid.mother) (A.prior_return o v P G j)
    A.hk A.hb hα ?_ (row_bound M A.c F A.β y Ξ hr ht₀ hy hx)
    (A.scaled_row o Ξ v P G Z hα.1 hl hm hq hd hs ho ht hH he)
  exact fun i => (Fan.trace (A.R i) (A.S i) A.β
    (Goldbach.Arithmetic.radius (A.R i) C ℓ) H ℓ A.V A.grid.mother (A.T i) (A.activeAt i)).1

end Goldbach.Arithmetic.Terminal.Inputs
end


noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width Jets
open Real (log exp)
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K] [Fintype B] [Fintype E] [Fintype J]
  {n k l j r i : ℕ} {η C ℓ H h W z ρ x w : ℝ} {M : Mixer B}
variable [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq J] [LinearOrder Gal(K/ℚ)]
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  {A : Inputs u q J n k C ℓ η W z} (o : J) (b : J → Bool)
  {Y : Schedule.Layout M ρ l j (M.notch u q)} {Ξ : PriceSystem K}
  {P : ℕ → ℕ} [∀ t, NeZero (P t)] {a c t : ℕ}
  (F : Deep M K E r n k x C ℓ η W z h)
  (Q : Box A Y Ξ P r a c x H h ((r:ℝ)^6) w)

include F Q

set_option maxRecDepth 5600 in
set_option maxHeartbeats 1500000 in
theorem Box.value_floor (hi : i < r^6) (ht : t < r^6) :
    -(2*(r:ℝ)^3) ≤ A.value M b Y Ξ (P t) H h (depth r w i) := by
  let _ : Nonempty B := ⟨M.root⟩
  have hi' := lt_of_lt_of_le hi (Nat.le_add_right (r^6) a)
  have ht' := lt_of_lt_of_le ht (Nat.le_add_right (r^6) c)
  obtain ⟨hd,hg⟩ := Q.range i hi'
  have h₀ : 0 ≤ depth r w i + center (board M u q b Y) := by
    rw [← mean_height]
    exact expect_nonneg fun e _ => hd.trans (height_limits M u q b Y Q.base _ e).1
  have hh := F.remainder A b Y Ξ (P t) Q.length Q.base Q.peak hd hg Q.main Q.high
    Q.step (Q.px t ht') Q.width (Q.lower i hi' t ht')
  have hr : 0 ≤ (depth r w i + center (board M u q b Y))*(finrank ℚ K*(W-log (P t))) :=
    mul_nonneg h₀ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Q.px t ht')))
  unfold depth at *
  linarith only [hr,(abs_le.mp hh).1]

set_option maxRecDepth 6700 in
set_option maxHeartbeats 2600000 in
theorem Box.contact (hi : i < r^6) (ht : t < r^6) (hw : w ≤ r)
    (v : FinPlace K) (p : Prism v.resPrime K) (G : Period.LatticeData v.resPrime)
    {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1) (Z : Prior.Cover u v p G ρ)
    {d : ℕ} (hl : 1 ≤ l) (hm : v.resPrime.val^d ∣ P t)
    (hq : ∀ e, ∑ y, q e y ≤ l) (hd : Period.Arch.DisjointTags u)
    (hs : ∀ e, (u e).lo < (u e).hi) (ho : ∀ e, A.V (o,e) = u e)
    (ht₁ : ((l:ℝ)+d)*ρ ≤ α*h) (hH : (l:ℝ)*(ρ*2^n) ≤ α*H) :
    let y := height (board M u q b Y) (depth r w i)
    (𝔼 e, A.prior_return o v p G d e) - α*(r:ℝ)^110 ≤
      A.tally M (P t) H h y Ξ.C - A.tally M (P t) H h y (Ξ.W v A.κ) := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  intro y
  let L := excessWidth M J z C ℓ n k
  let D₀ := prepared A.V A.R A.S A.β C ℓ H A.T A.activeAt A.grid.mother
  have hb (e) : RangeBound.Bounded (A.R e) C ℓ n (D₀ e) :=
    bounded (A.hbox e) A.V A.grid.mother (A.T e) (A.activeAt e)
  have hx (e) (ξ) (s) (j) : |coord A.β j ((result M A.c D₀ e).out ξ s)| ≤ exp (W+L) := by
    rw [result_out]
    exact (pack_length M A.c A.β D₀ (fun i (x : Domain D₀) => x i)
      A.hbox hb A.hsize A.hc A.hs e ξ s j).trans (Real.exp_le_exp.mpr (upper_radius M F.z0 e))
  have hr : 0 ≤ W+L := add_nonneg F.wr (positive_width M F.c0 F.l0 F.z0)
  have hu := (Y.bot M.root).trans (M.peak u q Y Q.base _)
  have hy (e) : y e ≤ 4*(r:ℝ)^7 := by
    refine (height_limits M u q b Y Q.base _ e).2.trans ?_
    exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) hu)).trans
      (F.time.with_relief Q.length Q.peak hu hw hi)
  have hc := A.small_rebate o Ξ v p G M y Z hα hl hm hq hd hs ho ht₁ hH Q.main hr
    (by positivity) hy hx
  have ht₀ : -(2*(r:ℝ)^3) ≤ A.tally M (P t) H h y Ξ.C := Box.value_floor b F Q hi ht
  have h₀ : -((r:ℝ)^110) ≤ A.tally M (P t) H h y Ξ.C -
      integerFee (K →+* ℂ) (W+L) (4*(r:ℝ)^7) := by
    unfold L
    linarith only [ht₀,F.integer_window Q.length]
  rw [sub_eq_add_neg,← mul_neg]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₀ hα.1)).trans hc

end Goldbach.Arithmetic.Terminal.Scale
end


noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale
open scoped Classical

def thin (r : ℕ) := ((r:ℝ)^190)⁻¹

namespace Clock
variable {r n f t l j : ℕ} {x ρ H : ℝ} (F : Clock r x)

include F

theorem thin_mem : thin r ∈ Set.Icc (0:ℝ) 1 :=
  ⟨inv_nonneg.mpr (by positivity),inv_le_one_of_one_le₀ (one_le_pow₀ F.oneR)⟩

set_option maxRecDepth 5200 in
theorem thin_top (d : ℕ) : thin r*(r:ℝ)^(190+d) = (r:ℝ)^d := by
  have he : (r:ℝ) ≠ 0 := (zero_lt_one.trans_le F.oneR).ne'
  rw [thin,pow_add,inv_mul_cancel_left₀ (pow_ne_zero _ he)]

theorem prior_axis (hp : 0 < ρ) (h : ((l:ℝ)+j)*ρ ≤ H) (hh : 1+H ≤ x) :
    (l:ℝ)*ρ ≤ r := by
  linarith only [F.le,h,hh,mul_nonneg (Nat.cast_nonneg j) hp.le]

set_option maxRecDepth 6200 in
theorem thin_leaf (hp : 0 < ρ) (h : ((l:ℝ)+j)*ρ ≤ H) (hh : 1+H ≤ x)
    (hn : (2:ℝ)^n ≤ r) :
    (l:ℝ)*(ρ*2^n) ≤ thin r*(r:ℝ)^300 := by
  rw [← mul_assoc,F.thin_top 110]
  exact (mul_le_mul (F.prior_axis hp h hh) hn (by positivity) (Nat.cast_nonneg _)).trans
    ((sq _).symm.le.trans (pow_le_pow_right₀ F.oneR (by decide)))

set_option maxRecDepth 5600 in
theorem thin_prior (hp : 0 < ρ) (hl : 1 ≤ l) (h : ((l:ℝ)+j)*ρ ≤ H) (hh : 1+H ≤ x)
    (ht : t < r^6) (hf : (f:ℝ) ≤ (r:ℝ)^3) :
    ((l:ℝ)+↑(1+t*f:ℕ))*ρ ≤ thin r*(r:ℝ)^250 := by
  have hl' := F.prior_axis hp h hh
  have he : ρ ≤ r := (le_mul_of_one_le_left hp.le (by exact_mod_cast hl)).trans hl'
  have ht' : (t:ℝ) ≤ (r:ℝ)^6 := by exact_mod_cast ht.le
  have hz : (t:ℝ)*f*ρ ≤ (r:ℝ)^10 := by
    refine (mul_le_mul (mul_le_mul ht' hf (Nat.cast_nonneg _) (by positivity))
      he hp.le (by positivity)).trans_eq ?_
    ring
  have hu : (r:ℝ) ≤ (r:ℝ)^10 := le_self_pow₀ F.oneR (by decide)
  rw [F.thin_top 60,Nat.cast_add,Nat.cast_one,Nat.cast_mul,add_mul,add_mul,one_mul]
  linarith only [hl',he,hz,hu,Scale.grow F.oneR (by decide : 10 < 60) 3
    (by linarith only [F.rank])]

set_option maxRecDepth 5600 in
theorem thin_error : thin r*(r:ℝ)^110 ≤ ((r:ℝ)^40)⁻¹ := by
  have ht : (0:ℝ) < r := zero_lt_one.trans_le F.oneR
  rw [thin,inv_mul_eq_div,div_le_iff₀ (by positivity),← div_eq_inv_mul,le_div_iff₀ (by positivity),
    ← pow_add]
  exact pow_le_pow_right₀ F.oneR (by decide)

end Clock
end Goldbach.Arithmetic.Terminal.Scale
end

/-!
# 真实试验上逐格扣清小素位

同一高度和同一前缀上比较混合试验的冷价和指定位置处的局部价。
最后才对所有候选、步数和前缀号求均值。
-/

noncomputable section
namespace Goldbach.Arithmetic.Small
open NumberField Board

def residual_fee (B : Type) [Fintype B] (ν : ℕ) :=
  Board.scale B * (((2^ν:ℕ):ℝ)^40)⁻¹

theorem subtract_fee {k d y z u v h : ℝ}
    (hk : 0 ≤ k) (he : k*d = y) (hu : d-h ≤ u-v) (hh : h ≤ z) :
    y - (k*u-k*v) ≤ k*z := by
  rw [← he,← mul_sub,← mul_sub]
  exact mul_le_mul_of_nonneg_left ((sub_le_comm.mp hu).trans hh) hk

end Goldbach.Arithmetic.Small
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open OAI.NumberTheory.Beal.Jets Goldbach.Cubic.Period.LatticeData
open Moving Small
open Real (log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype E] [Fintype U] [LinearOrder Gal(K/ℚ)]
  {D a ν s l j : ℕ} [NeZero D]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)

variable (c : Fin s → OptionAt B U a ν v.resPrime.val) (b : Fin s → Bool)
  (G : Schedule.Layout M ρ l j (M.notch u (multiple q ν)))
  (hs : s < 2^ν) 
  (rates : ∀ p : Nat.Primes, ℝ → Period.LatticeData p)
  (labs : ∀ v : FinPlace K, Prism v.resPrime K) (x : ℝ)
  (f : ℕ) (A : Glass.Realization K)
  (z : ℝ) (F p N : ℕ) {I : Type} [Fintype I] [Nonempty I]
  (o : I → OptionAt B U a ν v.resPrime.val)
open Goldbach.Cubic.Period.Book


set_option maxRecDepth 8200 in
set_option maxHeartbeats 3700000 in
theorem point_contact (w : FinPlace K) (hw : w ∈ above K (run F p N))
    (hc : Prior.Cover u w (labs w) (rates w.resPrime x) ρ)
    (hρ : 0 < ρ) (hl : 1 ≤ l) (hq : ∀ i, ∑ e, multiple q ν i e ≤ l)
    (hm : modulus F p N ∣ D) (hP : (f:ℝ)*log (modulus F p N) ≤ ((2^ν:ℕ):ℝ))
    (hG : 1+G.U ≤ (ν:ℝ)^10) (hz₀ : 0 ≤ z) (hz : z ≤ ((2^ν:ℕ):ℝ))
    (y : I) {i t : ℕ} (hi : i < (2^ν:ℕ)^6) (ht : t < (2^ν:ℕ)^6) :
    T.contact_grid c b G hs rates labs x f A z F p N o w y i t ≤ residual_fee B ν := by
  let _ : Nonempty B := ⟨M.root⟩
  let r : ℕ := 2^ν
  let m := modulus F p N
  let d := prepend (o y) c
  let g := prepend true b
  let U₀ := T.input d hs
  let H := (r:ℝ)^300
  let h := (r:ℝ)^250
  let C := T.work.time.time
  have hbag : w.resPrime ∈ bag F p N := (in_bag _ _ _ _).mpr (above_iff.mp hw)
  have hdiv : w.resPrime.val ∣ m :=
    Finset.dvd_prod_of_mem (fun p : Nat.Primes => p.val) hbag
  have hv : w.resPrime.val^(1+t*f) ∣ powers m f t := pow_dvd_pow_of_dvd hdiv _
  have hd := C.thin_prior hρ hl G.top hG ht (C.prefix_size _ hbag hP)
  have ht' := C.thin_leaf hρ G.top hG T.Z.depth
  have Q := T.box_ready A.posted hm hP hz d hs G hρ hG hz₀
    (a' := 0) (b' := 0) (by rw [Nat.cast_zero]; positivity) (by decide)
  have hu := Box.contact (0 : Fin (s+1)) g T.work.time Q hi ht hz w (labs w)
    (rates w.resPrime x) C.thin_mem hc hl hv hq T.layout.tags T.layout.strict
    (T.front_window c hs (o y)) hd ht'
  have he := U₀.prior_duplicate 0 R w (labs w) (rates w.resPrime x)
    (ν^2) (T.assigned d hs 0) f t
  refine subtract_fee (k := Board.scale B)
    (u := T.measured d g G A.posted.C (powers m f t) H h (Scale.depth r z i) hs)
    (v := T.measured d g G (A.posted.W w U₀.κ) (powers m f t) H h (Scale.depth r z i) hs)
    (by unfold Board.scale; positivity) he hu C.thin_error

set_option maxRecDepth 7300 in
set_option maxHeartbeats 1700000 in
theorem small_contact (w : FinPlace K) (hw : w ∈ above K (run F p N))
    (hc : Prior.Cover u w (labs w) (rates w.resPrime x) ρ)
    (hρ : 0 < ρ) (hl : 1 ≤ l) (hq : ∀ i, ∑ e, multiple q ν i e ≤ l)
    (hm : modulus F p N ∣ D) (hP : (f:ℝ)*log (modulus F p N) ≤ ((2^ν:ℕ):ℝ))
    (hG : 1+G.U ≤ (ν:ℝ)^10) (hz₀ : 0 ≤ z) (hz : z ≤ ((2^ν:ℕ):ℝ)) :
    mean ((2^ν:ℕ)^6) (T.contact_grid c b G hs rates labs x f A z F p N o w) ≤
      residual_fee B ν := by
  refine le_trans ?_ (mean_const (I := I) (N := (2^ν:ℕ)^6) (by positivity) _).le
  exact mean_mono fun y _ hi _ ht =>
    T.point_contact c b G hs rates labs x f A z F p N o w hw hc hρ hl hq hm hP hG hz₀ hz y hi ht

set_option maxRecDepth 7400 in
set_option maxHeartbeats 2400000 in
theorem small_tally (ho : ∀ y, (o y).coefficient = 2^j) (hρ : 0 < ρ)
    (hl : 1 ≤ l) (hq : ∀ i, ∑ e, multiple q ν i e ≤ l)
    (hJ : ∀ q, (rates q x).covers u)
    (hc : ∀ w ∈ above K (run F p N), Prior.Cover u w (labs w) (rates w.resPrime x) ρ)
    (hR : ∀ w ∈ above K (run F p N), Schedule.priced (ρ := ρ) rates labs x w)
    (hf : l+⌈ρ*G.U⌉₊ ≤ f)
    (hm : modulus F p N ∣ D) (hP : (f:ℝ)*log (modulus F p N) ≤ ((2^ν:ℕ):ℝ))
    (hG : 1+G.U ≤ (ν:ℝ)^10) (hz₀ : 0 ≤ z) (hz : z ≤ ((2^ν:ℕ):ℝ))
    {m : ℕ} (hm₁ : (m:ℝ) ≤ (ν:ℝ)^10*((2^ν:ℕ):ℝ)^2) (hm₂ : (m:ℝ)*z = G.U) :
    mean ((2^ν:ℕ)^6) (fun y i t => total (run F p N)
      (T.unpaid c b G A hs (o y) (modulus F p N) f z i t rates labs x)) ≤
      (run F p N).card * (residual_fee B ν+slide_toll B ν) := by
  refine T.tally_limit c b G hs rates labs x f A z F p N o ho hρ hl hq hJ
    (fun w hw => (hc w hw).av) hR hf hm hP hG hz₀ hz hm₁ hm₂ ?_
  exact fun w hw => T.small_contact c b G hs rates labs x f A z F p N o w hw (hc w hw)
    hρ hl hq hm hP hG hz₀ hz

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end
end FileGBPriorTally

section FileRieszClockPair
/-!
SPDX-License-Identifier: Apache-2.0

# 固定历史上的两项平均

先于模数和步长选定辅助素位。对任意已经给出的旧历史、位置和布局，
用同一个行系数产生所有候选，同时估计缺口与尚未回收的前缀费用。
-/

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open NumberField Finset Mixer Width
open OAI.NumberTheory.Beal.Jets Goldbach.Cubic.Period.LatticeData
open Goldbach.Cubic.Period.Book
open Real (log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype E] [Fintype U] {D a ν s l j : ℕ} [NeZero D]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)

include T in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
theorem fixed_tender :
    ∃ y : FinPlace K, ∀ (m f : ℕ) [NeZero m], log m ≤ ((2^ν:ℕ):ℝ) →
      (f:ℝ)*log m ≤ ((2^ν:ℕ):ℝ) →
      ∃ V : TenderPrime K ν m f (target Y.w D (2^ν) (a+1)), V.place = y := by
  obtain ⟨y,hn,hc,hb,h⟩ := Goldbach.Arithmetic.Diagonal.uniform_place T
  refine ⟨y,?_⟩
  intro m f _ hl hf
  exact ⟨⟨y,hn,hc,hb,fun t ht => (h m f hl hf t ht.le).1,
    fun t ht => (h m f hl hf t ht.le).2⟩,rfl⟩

variable [IsTotallyComplex K] [LinearOrder Gal(K/ℚ)]
  (c : Fin s → OptionAt B U a ν v.resPrime.val) (b : Fin s → Bool)
  (G : Schedule.Layout M ρ l j (M.notch u (multiple q ν)))
  (hs : s < 2^ν)
  (rates : ∀ p : Nat.Primes, ℝ → Period.LatticeData p)
  (labs : ∀ y : FinPlace K, Prism y.resPrime K) (x : ℝ)
  (f : ℕ) (A : Glass.Realization K) (w : ℝ) (F p N : ℕ)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4300000 in
theorem paired_costs
    (hrow : (2:ℝ)^j*2^ν ≤ (v.resPrime.val:ℝ)^(ν^2*Fintype.card U))
    (hρ : 0 < ρ) (hl : 1 ≤ l) (hr : 1/ρ ≤ ((2^ν:ℕ):ℝ))
    (hq : ∀ i, ∑ e, multiple q ν i e ≤ l)
    (hJ : ∀ t, (rates t x).covers u)
    (hc : ∀ y ∈ above K (run F p N), Prior.Cover u y (labs y) (rates y.resPrime x) ρ)
    (hR : ∀ y ∈ above K (run F p N), Schedule.priced (ρ := ρ) rates labs x y)
    (hf : l+⌈ρ*G.U⌉₊ ≤ f) (hm : modulus F p N ∣ D)
    (hL : log (modulus F p N) ≤ ((2^ν:ℕ):ℝ))
    (hP : (f:ℝ)*log (modulus F p N) ≤ ((2^ν:ℕ):ℝ))
    (hG : 1+G.U ≤ (ν:ℝ)^10) (hw₀ : 0 ≤ w) (hw : w ≤ ((2^ν:ℕ):ℝ))
    (hm₁ : (((2^ν:ℕ)^2:ℕ):ℝ) ≤ (ν:ℝ)^10*((2^ν:ℕ):ℝ)^2)
    (hw₁ : (((2^ν:ℕ)^2:ℕ):ℝ)*w = G.U)
    (hw₂ : w ≤ (ν:ℝ)^10/((2^ν:ℕ):ℝ)^2) :
    let o := T.letter (j := j) hrow
    Moving.mean ((2^ν:ℕ)^6)
      (fun y => T.missing c b G A hs (offer o y) (modulus F p N) f w) ≤
        24*Fintype.card B ∧
    Moving.mean ((2^ν:ℕ)^6) (fun y i t => total (run F p N)
      (T.unpaid c b G A hs (offer o y) (modulus F p N) f w i t rates labs x)) ≤
        (run F p N).card * (Goldbach.Arithmetic.Small.residual_fee B ν+Goldbach.Arithmetic.Small.slide_toll B ν) := by
  intro o
  obtain ⟨_,h⟩ := T.fixed_tender
  obtain ⟨V,_⟩ := h (modulus F p N) f hL hP
  have h₀ : o.coefficient = 2^j := rfl
  exact ⟨T.missing_budget c b G hs o (modulus F p N) A f w hρ hl hr hG hm hP
    hw₀ hw hw₁ hw₂ h₀ V,
    T.small_tally c b G hs rates labs x f A w F p N (offer o)
      (fun _ => h₀) hρ hl hq hJ hc hR hf hm hP hG hw₀ hw hm₁ hw₁⟩

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end
end FileRieszClockPair

section FileRieszClockTally
/-!
SPDX-License-Identifier: Apache-2.0

# 固定布局的统一读数界

候选表取同一个系数。对每个初始余额直接给出上界，界中没有
历史号、候选号或相位。核对时把两项均值在同一个历史上消去。
-/

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open NumberField Finset Mixer Width
open OAI.NumberTheory.Beal.Jets Goldbach.Cubic.Period.LatticeData
open Goldbach.Cubic.Period.Book
open Real (log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [IsTotallyComplex K] [LinearOrder Gal(K/ℚ)] [Fintype B] [Fintype E] [Fintype U]
  {D a ν l j : ℕ} [NeZero D] {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)
  (G : Schedule.Layout M ρ l j (M.notch u (multiple q ν)))
  (A : Glass.Realization K) (f : ℕ) (w : ℝ)
  (rates : ∀ p : Nat.Primes, ℝ → Period.LatticeData p)
  (labs : ∀ y : FinPlace K, Prism y.resPrime K)
  (F : Period.FormData K) (p N : ℕ) (x : ℝ)

include T A in
set_option maxRecDepth 11000 in
set_option maxHeartbeats 5800000 in
theorem uniform_report
    (hrow : (2:ℝ)^j*2^ν ≤ (v.resPrime.val:ℝ)^(ν^2*Fintype.card U))
    (hρ : 0 < ρ) (hl : 1 ≤ l) (hr : 1/ρ ≤ ((2^ν:ℕ):ℝ))
    (hq : ∀ i, ∑ e, multiple q ν i e ≤ l)
    (hg : 0 < (l:ℝ)+j) (hJ : ∀ t, (rates t x).covers u)
    (hc : ∀ y ∈ above K (run F.cutoff p N),
      Prior.Cover u y (labs y) (rates y.resPrime x) ρ)
    (hR : ∀ y ∈ above K (run F.cutoff p N),
      Schedule.priced (ρ := ρ) rates labs x y)
    (hf : l+⌈ρ*G.U⌉₊ ≤ f) (hm : modulus F.cutoff p N ∣ D)
    (hL : log (modulus F.cutoff p N) ≤ ((2^ν:ℕ):ℝ))
    (hP : (f:ℝ)*log (modulus F.cutoff p N) ≤ ((2^ν:ℕ):ℝ))
    (hG : 1+G.U ≤ (ν:ℝ)^10) (hw₀ : 0 ≤ w) (hw : w ≤ ((2^ν:ℕ):ℝ))
    (hm₁ : (((2^ν:ℕ)^2:ℕ):ℝ) ≤ (ν:ℝ)^10*((2^ν:ℕ):ℝ)^2)
    (hw₁ : (((2^ν:ℕ)^2:ℕ):ℝ)*w = G.U)
    (hw₂ : w ≤ (ν:ℝ)^10/((2^ν:ℕ):ℝ)^2)
    {C : ℝ} (hC : Harmonic.Accurate K (Substitution.Local.cutoff K) C)
    (hsize : C ≤ ((2^ν:ℕ):ℝ))
    (χ : (K →+* ℂ) → Gal(K/ℚ)) (hχ : ∀ σ, χ σ*χ σ = 1)
    (hconj : ∀ σ, ComplexEmbedding.IsConj σ (χ σ)) (r₀ : Gal(K/ℚ) ≃ (K →+* ℂ))
    (hD : F.disc = Chorus.discriminant K) (hG₀ : F.conj = fun g => χ (r₀ g))
    (hcap : capIndex u ≤ N)
    (hbad : ∀ t : ℕ, t.Prime → F.cutoff < t → ¬ (t:ℤ) ∣ NumberField.discr K)
    (ha : F.cutoff ≤ (2^ν:ℕ)^500) (hn : N ≤ (2^ν:ℕ)^500) :
    ∀ b₀ : ℝ,
    Small.report F.cutoff p N (M.assessed rates labs x u (multiple q ν) 2 j G.t)
      (M.leftOff u (multiple q ν) b₀ G.U G.t)
      (M.rightOff u (multiple q ν) b₀ G.U G.t)
      (b₀ * (depthSum u (multiple q ν) / Fintype.card Gal(K/ℚ))) ≤
      2^(a+1)*((ν^2:ℕ):ℝ)*Inputs.leaf_read u R (data rates labs F p) x +
      depthSum u (multiple q ν)*(2^(a+1)*ε) +
      Board.scale B*(2/((2^ν:ℕ):ℝ) + (((2^ν:ℕ):ℝ)^40)⁻¹) +
      (1+((run F.cutoff p N).card:ℝ))*(Board.scale B*(125/(ν:ℝ)^10) +
        24*Fintype.card B) +
      ((run F.cutoff p N).card:ℝ) *
        (Board.scale B * (((2^ν:ℕ):ℝ)^40)⁻¹ +
          (Fintype.card B:ℝ)*(3*(4/((ν:ℝ)^10)^7)+2*((((2^ν:ℕ):ℝ)^40)⁻¹))) := by
  obtain ⟨s,hs,c,b,h⟩ := T.small_mean G A (modulus F.cutoff p N) f w rates labs F p N x
    hρ hg hG hw₀ hw hL hm hP hC hsize χ hχ hconj r₀ hD hG₀ hJ hcap hbad ha hn rfl
  obtain ⟨gap,owe⟩ := T.paired_costs c b G hs rates labs x f A w F.cutoff p N
    hrow hρ hl hr hq hJ hc hR hf hm hL hP hG hw₀ hw hm₁ hw₁ hw₂
  have hh : 0 ≤ 1+((run F.cutoff p N).card:ℝ) := by positivity
  intro b₀
  refine (h (offer (T.letter (j := j) hrow)) b₀).trans ?_
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl gap) hh)) owe

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end

/-!
SPDX-License-Identifier: Apache-2.0

# 一次历史选择的总账

先定热端允许的素位，再选一个行指数和一个共同布局。
缺口界与小素位界对同一段历史及同一族候选求平均。
固定行数后选定缺口系数，再让复制次数增长。
-/

noncomputable section
namespace Goldbach.Arithmetic.Diagonal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open Goldbach.Carry.Cyc.Fiber NumberField Finset Filter Mixer
open Terminal.Scale.BatchWidth
open Real (log)
open scoped Classical

variable {K B E : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype E] {D a : ℕ} [NeZero D]
  {ε : ℝ} {L : Width.Low K D} {v : FinPlace K} {Y : Grounds L v.resPrime.val ε}
  {u : E → Band Gal(K/ℚ)} {q : B → E → ℕ} {M : Mixer B}

variable [IsTotallyComplex K] [LinearOrder Gal(K/ℚ)]
  {N z d j : ℕ} {F : FormData K} {R : B → Fin z → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  {rates : RealBook.Schedule} {labs : ∀ y : FinPlace K, Prism y.resPrime K}
  {X w ρ C : ℝ} {G : Plan u q M d j ρ}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6800000 in
theorem pay (T : Terminal.Scale.BatchWidth.Trial Y P q M a (digits d))
    (D₀ : Record v.resPrime F N) (hm : Book.modulus F.cutoff v.resPrime.val N ∣ D)
    (H : Diagonal.Ticket u q M rates labs F v.resPrime N X z d a j ρ G w)
    (hcap : capIndex u ≤ N) (A : Glass.Realization K)
    (hC : Harmonic.Accurate K (Substitution.Local.cutoff K) C)
    (hc : C ≤ (rounds d:ℝ)) (hr : 1/ρ ≤ (rounds d:ℝ)) :
    Counted u q M rates labs F v.resPrime N X R ε d j (a+1) (24*Fintype.card B) := by
  have hK : ∀ y ∈ Book.above K (Book.run F.cutoff v.resPrime.val N),
      Prior.Cover u y (labs y) (rates y.resPrime X) ρ := by
    intro y hy
    have h := H.ready.rates.local_rates y hy
    exact ⟨H.ready.grid _,H.ready.available y hy,h.1,h.2.2⟩
  have hrow : (2:ℝ)^j * 2^digits d ≤
      (v.resPrime.val:ℝ)^((digits d)^2 * Fintype.card (Fin z)) := by
    rw [Fintype.card_fin]
    exact H.exponent.1
  have h := T.uniform_report G A G.stepSize w rates labs F v.resPrime.val N X
    hrow H.ready.rates.pos H.ready.positive hr H.ready.rows H.orders H.ready.grid
    hK H.priced G.clearing hm H.base_log H.step_log H.ready.limits.height
    H.advance H.small H.moves H.total H.cap hC hc
    D₀.chi D₀.invol D₀.actual D₀.index D₀.plain D₀.matching hcap
    D₀.excludes H.cutoff H.horizon 0
  refine ⟨0,G.U,G.t,?_⟩
  constructor
  exact ⟨24*Fintype.card B,_,h,reserve_rows B d,le_rfl⟩

set_option maxRecDepth 9200 in
set_option maxHeartbeats 3700000 in
theorem grid_paid : GridCost := by
  intro K _ _ _ _ _ B _ ι _ w f z M F p N n rates labs e ρ
  intro X u q s S D h hw _ _ hn _ hcap _ _ he _
  obtain ⟨C,hC⟩ := Harmonic.accurate K (Substitution.Local.cutoff K)
  obtain ⟨A⟩ := Glass.realize K
  obtain ⟨v,hv,L,Y,P,hT⟩ := sample M D.positive D.unit D.unram D.split h hw hn he ρ C
  subst p
  refine ⟨24*Fintype.card B,?_⟩
  filter_upwards [hT] with d hd
  intro a j G w H
  obtain ⟨T⟩ := hd.2.2 a H.width
  exact pay T D (dvd_refl _) H hcap A hC hd.2.1 hd.1

end Goldbach.Arithmetic.Diagonal
end
end FileRieszClockTally
