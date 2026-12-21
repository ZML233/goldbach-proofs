import Conjectures.Goldbach.AlreadZetaCompositumC4.Block043
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block044
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block030
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block041
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block026
import Conjectures.Erdos.Oai14Beal.JetBoundsPart04
import Conjectures.Erdos.Oai14Beal.CalibrationPart01
import Conjectures.Erdos.Oai14Beal.JetBoundsPart03
import Conjectures.Erdos.Oai14Beal.PrimeEstimatePart01
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart06
import Conjectures.Erdos.Oai14Beal.ProfilePart03
import Conjectures.Erdos.Oai14Beal.SectorTapPart01
import Conjectures.Erdos.Oai14Beal.WindowPricePart01
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithGauge2
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithGeometry
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace2
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block033
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block035

section FileGBAward
/-!
# 当前标记费用与联合票价

只使用外扩网格上付过费的实际价格。加入当前一组的损失有四项，
三项来自恢复，一个单位来自母窗相对输入带的额外宽度。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Restore
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice Finset Board Mixer
open scoped Classical BigOperators

theorem extra_width {I : Type} [Fintype I] {r h : ℝ}
    (hr : 120 ≤ r) (hh : 0 < h) (hs : r^810 ≤ h) (he : (Fintype.card I:ℝ) ≤ r)
    (q : I → ℕ) (z w : I → ℝ) (hq : ∀ i, (q i:ℝ) ≤ r)
    (hz : ∀ i, z i ≤ w i + 5 * (1/(16*h))) :
    r^300 * (∑ i, q i * z i) ≤ r^300 * (∑ i, q i * w i) + 1 := by
  have hr₁ : 1 ≤ r := by linarith
  have hr₀ := zero_lt_one.trans_le hr₁
  have hu (i : I) : (q i:ℝ)*z i ≤ q i*w i + r*(5*(1/(16*h))) := by
    refine (mul_le_mul_of_nonneg_left (hz i) (Nat.cast_nonneg _)).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hq i) (by positivity))
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun i _ => hu i))
    (pow_nonneg hr₀.le 300)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_add]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ r^300*(r*(r*(5*(1/(16*h))))) := by gcongr
    _ = 5*r^302/(16*h) := by ring
    _ ≤ 1 := (div_le_one (by positivity)).mpr
      ((mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hr₁ (by decide : 302 ≤ 810)).trans hs)
        (by norm_num : (0:ℝ) ≤ 5)).trans (by linarith only [hh]))

theorem front_collect {B : Type} [Fintype B] (u v w z : B → ℝ) (p a : ℝ) (ha : 0 ≤ a)
    (hx : ∀ k, p + v k + a*w k ≤ u k + 3*a)
    (hy : ∀ k, z k ≤ w k + 1) :
    Fintype.card B*p + (∑ k, v k) + a*(∑ k, z k) ≤
      (∑ k, u k) + 4*Fintype.card B*a := by
  have hf (k : B) : p + v k + a*z k ≤ u k + 4*a := by
    have hz := mul_le_mul_of_nonneg_left (hy k) ha
    linarith only [hx k,hz]
  have hs := sum_le_sum (s := univ) fun i _ => hf i
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum] at hs
  exact hs.trans_eq (by ring)

theorem normalized {B I : Type} [Fintype B] [Fintype I] [Nonempty I]
    (u v w z : I → ℝ) (y : B → ℝ) (p p₀ a f : ℝ) (ha : 0 < a)
    (hx : ∀ i, Fintype.card B*p + v i + a*w i ≤ u i + 4*Fintype.card B*a)
    (hy : (∑ i, (u i + (∑ k, y k) + ∑ _ : B, p)) ≤ ∑ i, (z i + a*f)) :
    2*Fintype.card B*((p-p₀)/a) + (∑ k, (y k-p₀)/a) ≤
      (𝔼 i, ((z i - Board.scale B*p₀-v i)/a - w i)) + f + 4*Fintype.card B := by
  let k := (Fintype.card B:ℝ)
  have h₁ : (𝔼 i, (k*p+v i+a*w i-4*k*a+(∑ j, y j)+∑ _ : B, p)) ≤
      𝔼 i, (z i+a*f) := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
    refine div_le_div_of_nonneg_right ((sum_le_sum fun i _ => ?_).trans hy) (Nat.cast_nonneg _)
    exact add_le_add (add_le_add (sub_le_iff_le_add.mpr (hx i)) le_rfl) le_rfl
  simp only [expect_add_distrib,expect_sub_distrib,Fintype.expect_const,← mul_expect,
    sum_const,card_univ,nsmul_eq_mul,k] at h₁
  rw [← Finset.sum_div,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    expect_sub_distrib,← expect_div,expect_sub_distrib,expect_sub_distrib,Fintype.expect_const,
    Board.scale]
  field_simp
  linarith only [h₁]

end Goldbach.Arithmetic.Terminal.Batch.Restore
end
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open OAI.NumberTheory.Beal.Jets Goldbach.Cubic.Period.LatticeData
open Moving Small Batch.Divide Batch.Restore Parallel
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
  (H h d : ℝ)


set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5800 in
theorem fresh_length (e : E) :
    T.width_now c hs o e ≤ log ((u e).hi/(u e).lo) +
      5*(1/(16*(blocks Y.base ν:ℝ))) := by
  let A := T.input (prepend o c) hs
  have hi : A.V (0,e) = u e := T.front_window c hs o e
  have hu := (T.old_grid (prepend o c) hs).grid.lengths A.grid (0,e)
  have he : (actualBand A.V (0,e)).len = log ((u e).hi/(u e).lo) := by
    simp only [actualBand,hi,dif_pos (T.layout.strict e),Band.len]
  rw [he,← Grid.length] at hu
  exact hu

theorem fresh_limit (k : B) :
    ((2^ν:ℕ):ℝ)^300 * T.fresh c hs o (.inl k) ≤
      ((2^ν:ℕ):ℝ)^300 * src u (multiple q ν) k + 1 := by
  rw [T.fresh_eq c hs o k]
  exact extra_width T.Z.large (Nat.cast_pos.mpr T.Z.rows) T.Z.size T.work.time.cardE
    (multiple q ν k) (T.width_now c hs o) (fun e => log ((u e).hi/(u e).lo))
    (fun e => Nat.cast_le.mpr (T.order_fits k e)) (T.fresh_length c hs o)

variable (Ω : PriceSystem K) (m : ℕ) [NeZero m]

def claim := ∑ k, ((2^ν:ℕ):ℝ)^300*T.fresh c hs o (.inl k)

def tender (x : Fin ((2^ν)^2)) :=
  (T.grossTrial c b G hs o (((2^ν:ℕ):ℝ)^300) h d Ω m x -
    Board.scale B * T.paid c b G Ω.C m (((2^ν:ℕ):ℝ)^300) h d hs.le -
    T.deposit c Ω.C (((2^ν:ℕ):ℝ)^300) hs (offer o x)) / T.size s -
    T.claim c hs (offer o x)

def moveCost (z : ℝ) :=
  T.measured c b G Ω.C m (((2^ν:ℕ):ℝ)^300) h (d+z) hs.le -
    T.measured c b G Ω.C m (((2^ν:ℕ):ℝ)^300) h d hs.le

theorem move_eq (z : ℝ) :
    T.moveCost c b G hs h d Ω m z =
      (T.paid c b G Ω.C m (((2^ν:ℕ):ℝ)^300) h (d+z) hs.le -
        T.paid c b G Ω.C m (((2^ν:ℕ):ℝ)^300) h d hs.le) / T.size s := by
  rw [moveCost,measured,measured,sub_sub_sub_cancel_right,← sub_div,sub_sub_sub_cancel_right]

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6900 in
theorem fresh_paid (hρ : 0 < ρ) (hc : v.resPrime.val.Coprime m)
    (ht : 3^(a+1)*h ≤ ((2^ν:ℕ):ℝ)^300) (hh : d+((s:ℝ)+1)*G.U ≤ h)
    (x : Fin ((2^ν)^2)) :
    Fintype.card B*T.paid c b G Ω.C m (((2^ν:ℕ):ℝ)^300) h (d+G.U) hs.le +
      T.deposit c Ω.C (((2^ν:ℕ):ℝ)^300) hs (offer o x) +
      T.size s*T.claim c hs (offer o x) ≤
      T.frontTrial c b G hs o (((2^ν:ℕ):ℝ)^300) h d Ω m x + 4*Fintype.card B*T.size s := by
  let D₀ := height (board M u (multiple q ν) b G) (d+G.U)
  have hd (i) : D₀ i ≤ h := by
    have hu := (height_limits M u (multiple q ν) b G hρ (d+G.U) i).2
    rw [Fintype.card_fin] at hu
    unfold D₀
    linarith only [hu,hh]
  have hv := T.size_strict s
  rw [frontTrial,rowCost,oldHeight,up_top b G d]
  exact front_collect (T.turnPay c hs (offer o x) Ω m h D₀)
    (T.turnBase c hs (offer o x) Ω)
    (fun k => ((2^ν:ℕ):ℝ)^300 * src u (multiple q ν) k)
    (fun k => ((2^ν:ℕ):ℝ)^300 * T.fresh c hs (offer o x) (.inl k))
    (T.oldPay c hs Ω m h D₀) (T.size s) hv.le
    (fun k => T.identity_row c hs (offer o x) Ω m h D₀ k hv hc ht hd)
    (T.fresh_limit c hs (offer o x))

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open OAI.NumberTheory.Beal.Jets Goldbach.Cubic.Period.LatticeData
open Moving Small Batch.Divide Batch.Restore Parallel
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
  (H h d : ℝ)

variable (Ω : PriceSystem K) (m : ℕ) [NeZero m]

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 8700 in
theorem tender_limit (hρ : 0 < ρ) (hd : 0 ≤ d)
    (hh : d + ((s:ℝ)+1)*G.U ≤ h) (hH : 3^(a+1)*h ≤ ((2^ν:ℕ):ℝ)^300)
    (hm : v.resPrime.val.Coprime m)
    (hp : ∀ i k, M.rank i < M.rank k → lifted G.U G.t (2^ν) i ≤ G.t k)
    (w : FinPlace K) (hw : ‖(NumberField.discr K : ℂ_[w.resPrime])‖ = 1)
    (hc : m.Coprime w.resPrime.val) (hl : o.coefficient.Coprime w.resPrime.val)
    (hZ : log m ≤ T.rangeCap s)
    (hz : ((w.resPrime.val^(2^ν):ℕ):ℝ) ≤ exp (T.rangeCap s-log m))
    (hprime : exp (((2^ν:ℕ):ℝ)^7) ≤ w.resPrime.val) :
    2*Fintype.card B*T.moveCost c b G hs h d Ω m G.U +
      (∑ i, T.moveCost c b G hs h d Ω m (lifted G.U G.t (2^ν) i)) ≤
      (𝔼 x, T.tender c b G hs o h d Ω m x) +
        T.sumBill (s := s) G m + 4*Fintype.card B := by
  let H₀ := ((2^ν:ℕ):ℝ)^300
  have hn := T.actual_gain c b G hs o H₀ h d Ω m hρ hd hh hH hp w hw hc hl hZ hz hprime
  have hu := T.fresh_paid c b G hs o h d Ω m hρ hm hH hh
  simp only [T.move_eq c b G hs h d Ω m]
  exact normalized (T.frontTrial c b G hs o H₀ h d Ω m)
    (fun x => T.deposit c Ω.C H₀ hs (offer o x)) (fun x => T.claim c hs (offer o x))
    (T.grossTrial c b G hs o H₀ h d Ω m)
    (fun i => T.paid c b G Ω.C m H₀ h (d+lifted G.U G.t (2^ν) i) hs.le)
    (T.paid c b G Ω.C m H₀ h (d+G.U) hs.le) (T.paid c b G Ω.C m H₀ h d hs.le)
    (T.size s) (T.sumBill (s := s) G m) (T.size_strict s) hu hn

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end
end FileGBAward

section FileRieszTreeRaise
/-!
# 异顶旧行的整基升价

沿用 GBEnd.advance 的整商读法，保留任意鲜字母而不置零。
旧值及鲜字母仅需在各自的起点可读，高点只另用旧值的模 P 余数。
整个比较不假设中间历史的标记饱和、行排序或主元。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal
open OAI.NumberTheory.Beal ProbeCalculus Cone NumberField Finset
open Real (log exp)
open scoped Classical BigOperators

variable {K X Y : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
  [Fintype Y] {I : Sector} {A : Env X} {b P : ℕ} {R t h : ℝ}
  {ι : Type} {u : Ultrafilter ι} {L : Series u}
  (β : Module.Basis Y ℤ (𝓞 K))

set_option maxHeartbeats 750000 in
theorem advance_fresh (old : Read L (fun _ => A)) (x z : X → Fin b → 𝓞 K)
    (hp : 0 < P) (hr : log P ≤ R) (ht : t ≤ h)
    (he : A.Typed I x) (hf : A.Typed I z)
    (hx : ∀ w j i, |coord β i (x w j)| ≤ exp R)
    (hz : ∀ w j i, |coord β i (z w j)| ≤ exp (R-log P))
    (hl : Read.tap (up t) (fun _ => x) ≤ old)
    (hs : Read.tap (up t) (fun _ => z) ≤ old)
    (hm : ∀ j, Read.tap (up h) (fun _ w => modO P (x w j)) ≤ old) :
    (old ⊔ Read.tap (up h) (fun _ w j => x w j + P • z w j)).cost ≤ old.cost +
      Asymptotic.const u (I.mass*b*((h-t)*(Fintype.card Y*(R-log P+log 7)))) := by
  let q := vector β P x z
  have hq : Read.tap (up t) (fun _ => q) ≤ old := by
    refine Read.le_iff.mpr fun W y hy => ?_
    exact World.sees_tap.mpr ⟨hy.assigns,(World.sees_tap.mp (hy.mono hl)).2.map₂
      (World.sees_tap.mp (hy.mono hs)).2 (fun _ a c j => reveal β P (a j) (c j))⟩
  have hd : Read.tap (up h) (fun _ w j => x w j + P • z w j) ≤
      old ⊔ Read.tap (up h) (fun _ => q) := by
    refine vector_read fun j => Read.le_iff.mpr fun W y hy => ?_
    obtain ⟨ha,hb⟩ := World.sees_sup.mp hy
    have hn := modular β old (fun w => x w j) hp (hm j)
    have hk := (World.sees_tap.mp (ha.mono hn)).2
    have hw := (World.sees_tap.mp hb).2.map (fun _ w => w j)
    have hu := hk.map₂ hw (fun _ v r => v + P • r)
    refine World.sees_tap.mpr ⟨ha.assigns,hu.congr ?_⟩
    exact .of_forall fun i => funext fun w =>
      reconstruct β P (x (y i w) j) (z (y i w) j)
  have hu := ((tap β L hp hr ht x z he hf hx hz).sup_left old).cost
  rw [sup_eq_left.mpr hq,Fintype.card_fin] at hu
  refine (Read.cost_mono (sup_le le_sup_left hd)).trans (hu.trans_eq ?_)
  congr 2
  ring

end Goldbach.Arithmetic.Terminal

namespace Goldbach.Arithmetic.Terminal
open OAI.NumberTheory.Beal ProbeCalculus Cone NumberField Finset
open Real (log exp)
open scoped Classical BigOperators

variable {K X Y D : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
  [Fintype Y] [Fintype D] {I : Sector} {A : Env X} {b P : ℕ} {R : ℝ}
  {ι : Type} {u : Ultrafilter ι} {L : Series u}
  (β : Module.Basis Y ℤ (𝓞 K))

/-- 同一张表任意有限组异顶行，可同时带有批坐标和额外索引。 -/
theorem fresh_rows (old : Read L (fun _ => A)) (x z : D → X → Fin b → 𝓞 K)
    (t h : D → ℝ) (hp : 0 < P) (hr : log P ≤ R) (ht : ∀ a, t a ≤ h a)
    (he : ∀ a, A.Typed I (x a)) (hf : ∀ a, A.Typed I (z a))
    (hx : ∀ a w j i, |coord β i (x a w j)| ≤ exp R)
    (hz : ∀ a w j i, |coord β i (z a w j)| ≤ exp (R-log P))
    (hl : ∀ a, Read.tap (up (t a)) (fun _ => x a) ≤ old)
    (hs : ∀ a, Read.tap (up (t a)) (fun _ => z a) ≤ old)
    (hm : ∀ a j, Read.tap (up (h a)) (fun _ w => modO P (x a w j)) ≤ old) :
    (old ⊔ univ.sup (fun a =>
      Read.tap (up (h a)) (fun _ w j => x a w j + P • z a w j))).cost ≤ old.cost +
      Asymptotic.const u (I.mass*b*∑ a, (h a-t a)*(Fintype.card Y*(R-log P+log 7))) := by
  rw [Finset.mul_sum]
  exact read_all old _ (fun _ => 0) _ fun extra ho a _ =>
    advance_fresh β extra (x a) (z a) hp hr (ht a) (he a) (hf a) (hx a) (hz a)
      ((hl a).trans ho) ((hs a).trans ho) (fun j => (hm a j).trans ho)

end Goldbach.Arithmetic.Terminal

namespace Goldbach.Arithmetic.Terminal.Batch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Module
open Real (log exp)
open scoped Classical BigOperators

variable {K B J Y : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype Y] {I : Sector} {b : ℕ}
  (M : Mixer B) (c : J → ℕ) (F : (J → Row B) → Pack K b I)
  (β : Basis Y ℤ (𝓞 K)) (P : ℕ) [NeZero P] (H : ℝ)
  (t h : (J → Row B) → ℝ) {R : ℝ}
  {v : FinPlace K} {δ : ℝ} (L : ScaledModel v δ)

set_option maxHeartbeats 900000 in
theorem lift_rows (hr : log P ≤ R) (ht : ∀ a, t a ≤ h a) (hh : ∀ a, h a ≤ H)
    (hx : ∀ a z i j, |coord β j ((result M c F a).out z i)| ≤ exp R) :
    ((finish M c F P H h).read L).cost ≤ ((finish M c F P H t).read L).cost +
      Asymptotic.const L.U (I.mass*b*∑ a, (h a-t a)*(Fintype.card Y*(R-log P+log 7))) := by
  let out (a : J → Row B) : Read L.series (fun _ => env F) :=
    Read.tap (up (h a)) (fun _ => transformed M c (raw F) a)
  let fee (a : J → Row B) := I.mass*b*((h a-t a)*(Fintype.card Y*(R-log P+log 7)))
  let D := (finish M c F P H t).read L
  rw [read_finish,tops,Finset.mul_sum]
  refine (Read.cost_mono (sup_le_sup (advance_paid M c F P H t L) le_rfl)).trans ?_
  refine read_all D out (fun _ => 0) fee ?_
  intro old ho a _
  refine advance β old (result M c F a).out (NeZero.pos P) hr (ht a)
    (result M c F a).typed (hx a) ((advance_row M c F P H t L a).trans ho) ?_
  exact fun i => lower_tap (hh a) ((residue_signal M c (raw F) H D a
    (advance_high M c F P H t L) i).trans ho)

set_option maxHeartbeats 700000 in
theorem lift_price {Ξ : TestPrice K} (hΞ : Ξ.At v δ)
    (hr : log P ≤ R) (ht : ∀ a, t a ≤ h a) (hh : ∀ a, h a ≤ H)
    (hx : ∀ a z i j, |coord β j ((result M c F a).out z i)| ≤ exp R) :
    Ξ.cost (finish M c F P H h) ≤ Ξ.cost (finish M c F P H t) +
      I.mass*b*∑ a, (h a-t a)*(Fintype.card Y*(R-log P+log 7)) := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  let charge := I.mass*b*∑ a, (h a-t a)*(Fintype.card Y*(R-log P+log 7))
  refine hΞ.le (.cost (finish M c F P H h))
    ((TestPrice.Aff.cost (finish M c F P H t)).add (.const charge)) fun L => ?_
  rw [← Asymptotic.const_le (u := L.U),map_add,L.const_testPrice,L.const_testPrice]
  exact lift_rows M c F β P H t h L hr ht hh hx

end Goldbach.Arithmetic.Terminal.Batch
end
end FileRieszTreeRaise

section FileRieszTreeMicro
/-!
# 同一历史的异顶冷价

在实际变换行上升价，始终扣除同一批原标记、前缀和基底。
q = r² 个候选只控制每行升幅，不在整基余量前再乘 q。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Module Fan Batch
open TreePrice TreePrice.Depth TreePrice.Zoom Launch Scale Moving
open Real (log exp)
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype E]
  {n k r a D l : ℕ} {η C ℓ W z H h x : ℝ}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  {M : Mixer B} {P : ℕ} [NeZero P]

namespace Inputs

variable (A : Inputs u q J n k C ℓ η W z)

/-- 任意逐行高度。取 board 高度时按定义就是 nominal。 -/
def cold (M : Mixer B) (Ξ : PriceSystem K) (P : ℕ) [NeZero P] (H h : ℝ)
    (t : (J → Row B) → ℝ) :=
  let F := A.original H
  premium F Ξ.C (finish M A.c F P h t) (fixed H A.V A.g A.hk A.a P h)

theorem row_coords (M : Mixer B) (H : ℝ) (hz : 0 ≤ z) (i : J → Row B)
    (y : Domain (A.original H)) (s : Fin A.b) (j : K →+* ℂ) :
    |coord A.β j ((result M A.c (A.original H) i).out y s)| ≤
      exp (W + excessWidth M J z C ℓ n k) := by
  let F := A.original H
  have hbounded (i) : RangeBound.Bounded (A.R i) C ℓ n (F i) :=
    bounded (A.hbox i) A.V (windows A.V A.g n A.hk) (A.T i) (live A.V ∘ A.a i)
  rw [result_out]
  exact (pack_length M A.c A.β F (fun i (x : Domain F) => x i)
    A.hbox hbounded A.hsize A.hc A.hs i y s j).trans (Real.exp_le_exp.mpr (upper_radius M hz i))

private theorem normalize {T : Type} [Fintype T] [Nonempty T]
    (g : T → ℝ) (x y z w s : ℝ) (hs : 0 < s) (hb : x ≤ y + s*∑ i, g i) :
    (x-z)/(s*Fintype.card T)-w ≤ (y-z)/(s*Fintype.card T)-w + (𝔼 i, g i) := by
  have hc : (0:ℝ) < Fintype.card T := Nat.cast_pos.mpr Fintype.card_pos
  rw [Fintype.expect_eq_sum_div_card]
  field_simp
  linarith only [hb]

set_option maxHeartbeats 1400000 in
theorem cold_lift (M : Mixer B) (Ξ : PriceSystem K) (H : ℝ)
    (hP : log P ≤ W) (hz : 0 ≤ z) (t y : (J → Row B) → ℝ)
    (ht : ∀ i, t i ≤ y i) (hh : ∀ i, y i ≤ h) :
    A.cold M Ξ P H h y ≤ A.cold M Ξ P H h t +
      (𝔼 i, (y i-t i)*(finrank ℚ K*(W+excessWidth M J z C ℓ n k-log P+log 7))) := by
  let _ : Nonempty B := ⟨M.root⟩
  let i₀ : J → Row B := fun _ => .inl M.root
  have hl : 0 ≤ excessWidth M J z C ℓ n k :=
    positive_width M (A.hbox i₀).pos (A.hbox i₀).margin hz
  have he := lift_price M A.c (A.original H) A.β P h t y Ξ.C_transfer
    (hP.trans (le_add_of_nonneg_right hl)) ht hh (A.row_coords M H hz)
  rw [Embeddings.card] at he
  exact normalize _ _ _ _ _ _ (mul_pos A.I.mass_pos (Nat.cast_pos.mpr A.hb)) he

set_option maxHeartbeats 1400000 in
theorem cold_floor (M : Mixer B) (Ξ : PriceSystem K) (H : ℝ)
    (w : FinPlace K) (D l a : ℕ) [NeZero (D^l)] [NeZero (Purse.modulus D l a)]
    (hp : P ∣ Purse.modulus D l a) (t : (J → Row B) → ℝ) (ht : ∀ i, t i ≤ h) :
    (𝔼 i, t i) * (capacity w (Purse.modulus D l a) a - Plain.slope K P) -
      (𝔼 i, A.gap w D l a Ξ H h i) ≤ A.cold M Ξ P H h t := by
  let _ : Nonempty B := ⟨M.root⟩
  let F := A.original H
  let slope := capacity w (Purse.modulus D l a) a - Plain.slope K P
  have hb := finish_cost w D l a M A.c F h t Ξ.C_transfer hp ht
  have hu : (𝔼 i, (h*slope - A.gap w D l a Ξ H h i)) ≤
      A.cold M Ξ P H h t + (𝔼 i, (h-t i)*slope) := by
    simp_rw [show ∀ i, h*slope - A.gap w D l a Ξ H h i =
      net w D l a Ξ.C (F i) h / (A.I.mass*A.b) -
        fixed H A.V A.g A.hk A.a P h i from A.gap_identity w D l a Ξ P H h]
    exact reverse_average (fun i => Ξ.C.cost (Depth.full w D l a (F i) h))
      (fun i => Ξ.C.cost (F i).base) (fixed H A.V A.g A.hk A.a P h)
      (fun i => (h-t i)*slope) _ (A.I.mass*A.b)
      (mul_pos A.I.mass_pos (Nat.cast_pos.mpr A.hb)) hb
  rw [expect_sub_distrib,Fintype.expect_const,← expect_mul,expect_sub_distrib,
    Fintype.expect_const] at hu
  dsimp only [slope] at hu
  linarith only [hu]

end Inputs

namespace Scale.Deep
variable (F : Deep M K E r n k x C ℓ η W z h)
include F

omit [DecidableEq J] in
theorem row_loss (hj : Fintype.card J ≤ r) :
    finrank ℚ K * (excessWidth M J z C ℓ n k + log 7) ≤ 2*((r:ℝ)*x) := by
  have hJ : (Fintype.card J:ℝ) ≤ r := by exact_mod_cast hj
  have hp := (payment_le M (n := n) (Nat.cast_nonneg (finrank ℚ K)) F.c0 F.l0
    (hJ.trans F.gain)).trans F.cap
  calc
    _ = payment M C ℓ n k (Fintype.card J) (finrank ℚ K) +
        (Fintype.card J:ℝ) * (finrank ℚ K*z) := by
      unfold payment excessWidth drift
      ring
    _ ≤ x+r*x := add_le_add hp (mul_le_mul hJ F.axis
      (mul_nonneg (Nat.cast_nonneg _) F.z0) (Nat.cast_nonneg _))
    _ ≤ _ := by linarith only [le_mul_of_one_le_left F.time.xpos.le F.time.oneR]

omit [NeZero P] in
/-- 允许前缀和鲜字母各占 r^10 的对数宽度。 -/
theorem fresh_room (hp : log P ≤ (r:ℝ)^10) :
    (r:ℝ)^10 ≤ W - log P := by
  have h₂ : 2*(r:ℝ)^10 ≤ (r:ℝ)^12 :=
    grow F.time.oneR (by decide) _ (by linarith only [F.time.minR])
  linarith only [F.lo,h₂,hp]

theorem micro_fee (hj : Fintype.card J ≤ r) {δ : ℝ}
    (hδ : 0 ≤ δ) (hs : δ ≤ x/(r:ℝ)^2) :
    δ*(finrank ℚ K*(W + excessWidth M J z C ℓ n k - log P + log 7)) ≤
      δ*(finrank ℚ K*(W-log P)) + 2/x^6 := by
  have hr : (0:ℝ) < r := Nat.cast_pos.mpr F.time.pos
  have hx := F.time.xpos
  have he : δ*(finrank ℚ K*(excessWidth M J z C ℓ n k + log 7)) ≤ 2/x^6 := by
    calc
      _ ≤ δ*(2*((r:ℝ)*x)) := mul_le_mul_of_nonneg_left (F.row_loss hj) hδ
      _ ≤ x/(r:ℝ)^2*(2*((r:ℝ)*x)) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = 2*x^2/r := by field_simp <;> ring
      _ ≤ 2/x^6 := by
        rw [div_le_div_iff₀ hr (by positivity)]
        linarith only [F.time.power]
  linarith only [he]

variable (A : Inputs u q J n k C ℓ η W z)

set_option maxHeartbeats 1100000 in
theorem micro_lift (Ξ : PriceSystem K) (H : ℝ) (hj : Fintype.card J ≤ r)
    (hP : log P ≤ W) (t y : (J → Row B) → ℝ)
    (ht : ∀ i, t i ≤ y i) (hs : ∀ i, y i-t i ≤ x/(r:ℝ)^2) (hh : ∀ i, y i ≤ h) :
    A.cold M Ξ P H h y ≤ A.cold M Ξ P H h t +
      ((𝔼 i, (y i-t i)*(finrank ℚ K*(W-log P))) + 2/x^6) := by
  let _ : Nonempty B := ⟨M.root⟩
  refine (A.cold_lift M Ξ H hP F.z0 t y ht hh).trans (add_le_add le_rfl ?_)
  have he := expect_le_expect (s := univ)
    (fun i _ => F.micro_fee (P := P) hj (sub_nonneg.mpr (ht i)) (hs i))
  rw [expect_add_distrib,Fintype.expect_const] at he
  exact he

set_option maxHeartbeats 1200000 in
theorem cold_upper (Ξ : PriceSystem K) (hj : Fintype.card J ≤ r)
    (hP : log P ≤ W) (hx : ∀ i, src u q i = finrank ℚ K*z)
    {d U : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ U) (hU : 1+U ≤ x)
    (hh : d + Fintype.card J*U ≤ h) (hH : 3^n*h ≤ H)
    (t : (J → Row B) → ℝ) (ht : ∀ i, d ≤ t i)
    (hy : ∀ i, t i ≤ d + Fintype.card J*U) :
    A.cold M Ξ P H h t ≤
      (𝔼 i, t i)*(finrank ℚ K*(W-log P)) + (r:ℝ)^3 + 1 := by
  have hm := midway M u q A.c A.R A.S A.β A.V A.g A.hk A.T A.a Ξ P t
    A.hb hd ht hy hh hH F.size A.hv hP F.z0 A.hc A.hs A.ha A.he hx A.hsize A.hbox
  have hdh := (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg (Fintype.card J)) hu)).trans hh
  exact hm.trans (add_le_add (add_le_add le_rfl (F.rough_bound hj hu hU)) (F.loss hd hdh))

end Scale.Deep

namespace Inputs
variable [IsGalois ℚ K] {w : FinPlace K} [NeZero (D^l)] [NeZero (Purse.modulus D l a)]
  {A : Inputs u q J (a+1) k C ℓ η W z}
  (Ξ : PriceSystem K) (F : Deep M K E r (a+1) k x C ℓ η W z h)
  (hb : (r:ℝ)^810 ≤ A.b) (hl : ℓ = 64*log A.b) (hη : η = ((A.b:ℝ)^4)⁻¹)
  (hh : 0 < h) (hj : Fintype.card J ≤ r) (hx : ∀ i, src u q i = finrank ℚ K*z)
  (X : ∀ i, A.Route w D l r i) (hp : P ∣ Purse.modulus D l a)

include F hb hl hη hh hj hx X hp
set_option maxHeartbeats 1200000 in
theorem cold_lower (t : (J → Row B) → ℝ) (ht : ∀ i, t i ≤ h) :
    (𝔼 i, t i)*(finrank ℚ K*(W-log P)) - (r:ℝ)^2 ≤ A.cold M Ξ P ((r:ℝ)^300) h t := by
  let _ : Nonempty B := ⟨M.root⟩
  let i : J → Row B := fun _ => .inl M.root
  have hw : finrank ℚ K*W = capacity w (Purse.modulus D l a) a := by
    rw [capacity,Purse.amount (X i).G A.β l a A.hb,mul_assoc]
    exact congrArg (fun y : ℝ => (finrank ℚ K:ℝ)*y) (X i).base_width
  refine le_trans ?_ (A.cold_floor M Ξ _ w D l a hp t ht)
  refine sub_le_sub ?_ (expect_le univ_nonempty fun j _ =>
    (X j).gap_square Ξ F hb hl hη hh hj hx)
  rw [mul_sub (finrank ℚ K:ℝ),hw,Plain.slope]

end Inputs
end Goldbach.Arithmetic.Terminal
end
end FileRieszTreeMicro

section FileGBRounding
/-!
# 旧行微升与共同网格

格点的高度差先做整格望远镜。实际抬升不必位于格点，
向上补足的部分按旧行自身的整坐标界收费。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField WindowPrice Finset Board Mixer Moving
open Goldbach.Cubic Goldbach.Cubic.Period.Family Batch Batch.Parallel
open scoped Classical BigOperators

theorem round_step {n : ℕ} {w z : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z)
    (ht : z ≤ n*w) :
    ∃ m ≤ n, z ≤ m*w ∧ m*w-z ≤ w := by
  have he : ∃ m : ℕ, z ≤ m*w := ⟨n,ht⟩
  refine ⟨Nat.find he,Nat.find_min' he ht,Nat.find_spec he,?_⟩
  cases h : Nat.find he with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    linarith only [hw,hz]
  | succ i =>
    have hi : i < Nat.find he := by rw [h]; exact Nat.lt_succ_self i
    have hv := lt_of_not_ge (Nat.find_min he hi)
    rw [Nat.cast_succ]
    linarith only [hv]

theorem lift_step {B : Type} (t : B → ℝ) {U x : ℝ} {r : ℕ}
    (h : U ≤ x) (i : B) (hi : 0 ≤ t i) :
    lifted U t r i-t i ≤ x/(r:ℝ)^2 := by
  rw [lifted,Extra.raised,add_sub_cancel_left,Fintype.card_fin,Nat.cast_pow]
  exact div_le_div_of_nonneg_right ((sub_le_self _ hi).trans h) (sq_nonneg _)

theorem lift_order {B : Type} [Fintype B] {M : Mixer B} {δ : B → ℝ}
    {l j r : ℕ} {ρ x : ℝ} (G : Schedule.Layout M ρ l j δ)
    (hg : G.U ≤ x) (hf : x/(r:ℝ)^2 ≤ ((l:ℝ)+j)*ρ) :
    ∀ i k, M.rank i < M.rank k → lifted G.U G.t r i ≤ G.t k := by
  intro i k h
  refine le_trans ?_ (G.prev i k h)
  exact (sub_le_sub_iff_right (G.t i)).mp
    ((lift_step G.t hg i (G.bot i)).trans (hf.trans (G.gap i)))

theorem same_correct {I : Type} [Fintype I] (f : I → ℝ)
    (a d x : ℝ) (ha : 0 < a) (hb : (Fintype.card I:ℝ)*d = a)
    (he : ∀ i, f i = x) :
    d*(∑ i, f i)/a = x := by
  rw [show f = fun _ => x from funext he,sum_const,card_univ,nsmul_eq_mul,
    ← mul_assoc,mul_comm d,hb,mul_comm a,mul_div_cancel_right₀ _ ha.ne']

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end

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
  (H h d : ℝ)


theorem row_bound (i : Fin s → Row B) (x : Domain (T.packet c hs.le H))
    (k : Fin (blocks Y.base ν)) (y : K →+* ℂ) :
    |coord (T.input c hs.le).β y
      ((result M (T.input c hs.le).c (T.packet c hs.le H) i).out x k)| ≤
        exp (T.rangeCap s) := by
  exact T.old_bound c hs H (M.root,i,k) (fun z => x z.2) y

include T in
theorem range_above (s : ℕ) : target Y.w D (2^ν) (a+1) ≤ T.rangeCap s :=
  le_add_of_nonneg_right (positive_width M T.work.time.c0 T.work.time.l0 T.work.time.z0)

variable (Ω : PriceSystem K) (m : ℕ) [NeZero m]

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 6900 in
theorem uniform_lift (hρ : 0 < ρ) (hp : log m ≤ target Y.w D (2^ν) (a+1))
    (x y : ℝ) (hxy : x ≤ y) (hs' : y-x ≤ (ν:ℝ)^10/((2^ν:ℕ):ℝ)^2)
    (hh : y + (s:ℝ)*G.U ≤ h) :
    T.measured c b G Ω.C m H h y hs.le - T.measured c b G Ω.C m H h x hs.le ≤
      (y-x)*(finrank ℚ K*(target Y.w D (2^ν) (a+1)-log m)) + 2/((ν:ℝ)^10)^6 := by
  let d₀ := height (board M u (multiple q ν) b G) x
  let d₁ := height (board M u (multiple q ν) b G) y
  have hj : Fintype.card (Fin s) ≤ 2^ν := by rw [Fintype.card_fin]; exact hs.le
  have he (i) : d₀ i ≤ d₁ i := add_le_add hxy le_rfl
  have ht (i) : d₁ i ≤ h := (height_limits M u (multiple q ν) b G hρ y i).2.trans
    (by simpa only [Fintype.card_fin] using hh)
  have hl := lift_price M (T.input c hs.le).c (T.packet c hs.le H) (T.input c hs.le).β
    m h d₀ d₁ Ω.C_transfer (hp.trans (T.range_above s)) he ht (T.row_bound c hs H)
  rw [Embeddings.card] at hl
  have hv := T.size_strict s
  have hcard : (Fintype.card (Fin s → Row B):ℝ) *
      (T.Z.sector.mass * blocks Y.base ν) = T.size s := by rw [size,volume,mul_comm]
  have heq (i) : d₁ i-d₀ i = y-x := add_sub_add_right_eq_sub ..
  rw [measured,measured,sub_sub_sub_cancel_right,← sub_div,sub_sub_sub_cancel_right,paid,paid]
  refine (div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr hl) hv.le).trans ?_
  refine le_trans (le_of_eq (same_correct _ _ _ ((y-x) *
    (finrank ℚ K*(T.rangeCap s-log m+log 7))) hv hcard ?_)) ?_
  · intro i
    rw [heq]
  exact T.work.time.micro_fee (P := m) hj (sub_nonneg.mpr hxy) hs'

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end
noncomputable section
namespace Goldbach.Arithmetic.Moving
open Finset
open scoped Classical BigOperators

theorem off_lattice {N m : ℕ} (hN : 0 < N) (v : Cell) (b : ℕ → ℝ)
    (w e δ : ℝ) (z : Cell)
    (hm : |table N (move m 0 v) - table N v -
      (m*w) * (𝔼 t ∈ range N, b t)| ≤ e)
    (hz : ∀ i < N, ∀ t < N,
      z i t ≤ m*w*b t - (move m 0 v i t-v i t) + δ) :
    table N z ≤ e + δ := by
  have hp := nonempty_range_iff.mpr hN.ne'
  refine (mono N hz).trans ?_
  have hb : table N (fun _ t => m*w*b t) = m*w*(𝔼 t ∈ range N, b t) := by
    rw [table,expect_const hp,← mul_expect]
  rw [add,subtract,subtract,hb,constant N hN]
  linarith only [(abs_le.mp hm).1]

end Goldbach.Arithmetic.Moving
end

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
  (H h d : ℝ)


variable (Ω : PriceSystem K) (m : ℕ) [NeZero m] (f : ℕ) (w : ℝ)

def missedStep (z : ℝ) (i t : ℕ) :=
  z*prices K (target Y.w D (2^ν) (a+1)) (powers m f) t -
    T.moveCost c b G hs (((2^ν:ℕ):ℝ)^250) (Scale.depth (2^ν) w i) Ω (powers m f t) z

set_option maxRecDepth 7400 in
set_option maxHeartbeats 3600000 in
theorem step_table (hρ : 0 < ρ) (hG : 1+G.U ≤ (ν:ℝ)^10)
    (hm : m ∣ D) (hf : (f:ℝ)*log m ≤ ((2^ν:ℕ):ℝ))
    (hw₀ : 0 ≤ w) (hw : w ≤ ((2^ν:ℕ):ℝ))
    (hw₁ : (((2^ν:ℕ)^2:ℕ):ℝ)*w = G.U)
    (hw₂ : w ≤ (ν:ℝ)^10/((2^ν:ℕ):ℝ)^2)
    {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ G.U) :
    table ((2^ν:ℕ)^6) (T.missedStep c b G hs Ω m f w z) ≤
      4/((ν:ℝ)^10)^7 + 2/((ν:ℝ)^10)^6 := by
  let r : ℕ := 2^ν
  let n := powers m f
  let H := (r:ℝ)^300
  let h := (r:ℝ)^250
  let W := target Y.w D r (a+1)
  let V := entry (T.input c hs.le) b G Ω n H h ((r:ℝ)^6) w
  obtain ⟨j,hj,hl,hd⟩ := round_step hw₀ hz (hu.trans_eq hw₁.symm)
  have ha : (j:ℝ) ≤ (ν:ℝ)^10*(r:ℝ)^2 := by
    have h₀ : (j:ℝ) ≤ (r:ℝ)^2 := by exact_mod_cast hj
    exact h₀.trans (le_mul_of_one_le_left (sq_nonneg _) T.work.time.time.one)
  have Q := T.box_ready Ω hm hf hw c hs.le G hρ hG hw₀ ha (b' := 0) (by decide)
  refine Moving.off_lattice (m := j) (N := r^6) (pow_pos T.work.time.time.pos _)
    V (prices K W n) w _ _ _ (Box.ascend (m := b) T.work.time Q ha) ?_
  intro i hi t ht
  let d₀ := Scale.depth r w i
  have he : (r:ℝ)^6 + ((j+i:ℕ):ℝ)*w = d₀ + (j:ℝ)*w := by
    rw [Nat.cast_add]
    unfold d₀ Scale.depth
    ring
  have hlim : d₀ + (j:ℝ)*w + (s:ℝ)*G.U ≤ h := by
    have hh := (Q.range (j+i) (by change j+i < r^6+j; omega)).2
    rw [Fintype.card_fin,he] at hh
    exact hh
  have hx : log (n t) ≤ W := Q.px t (by simpa only [add_zero] using ht)
  have hδ : d₀ + (j:ℝ)*w - (d₀+z) ≤ (ν:ℝ)^10/(r:ℝ)^2 :=
    (add_sub_add_left_eq_sub ..).trans_le (hd.trans hw₂)
  have hy := T.uniform_lift c b G hs H h Ω (n t) hρ hx (d₀+z) (d₀+(j:ℝ)*w)
    (add_le_add le_rfl hl) hδ hlim
  have hmove : move j 0 V i t = T.measured c b G Ω.C (n t) H h (d₀+(j:ℝ)*w) hs.le := by
    rw [move,Nat.zero_add,← he,T.measured_global]
    rfl
  have hbase : V i t = T.measured c b G Ω.C (n t) H h d₀ hs.le := rfl
  rw [hmove,hbase]
  change z*(finrank ℚ K*(W-log (n t))) -
      (T.measured c b G Ω.C (n t) H h (d₀+z) hs.le -
       T.measured c b G Ω.C (n t) H h d₀ hs.le) ≤
    (j:ℝ)*w*(finrank ℚ K*(W-log (n t))) - _ + _
  rw [add_sub_add_left_eq_sub] at hy
  linarith only [hy]

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField WindowPrice Finset Board Mixer Moving
open Goldbach.Cubic Goldbach.Cubic.Period.Family Batch Batch.Parallel
open scoped Classical BigOperators

theorem displacement {B : Type} [Fintype B]
    (t y f g u : B → ℝ) (U p q z : ℝ)
    (h₀ : 2*Fintype.card B*q + (∑ i, g i) ≤ z + (∑ i, u i) + 4*Fintype.card B)
    (h₁ : ∀ i, u i ≤ (y i-t i)*p - (U-t i)*f i + 2) :
    Board.prior f p U t + Fintype.card B*U*p - z ≤
      2*Fintype.card B*(U*p-q) + (∑ i, (y i*p-g i)) + 6*Fintype.card B := by
  have hu := sum_le_sum (s := univ) fun i _ => h₁ i
  simp only [sum_add_distrib,sum_sub_distrib,← sum_mul,sum_const,card_univ,nsmul_eq_mul] at hu
  rw [Board.prior,sum_sub_distrib (f := fun i => y i*p),← sum_mul]
  linarith only [h₀,hu]

theorem joint_displacement {B I : Type} [Fintype B] [Fintype I]
    {N : ℕ} (hN : 0 < N) (a : I → Cell) (v : Cell) (u : B → Cell)
    (hw : table N v ≤ 6) (hu : ∀ k, table N (u k) ≤ 6)
    (hp : ∀ i < N, ∀ t < N, (𝔼 x, a x i t) ≤
      2*Fintype.card B*v i t + (∑ k, u k i t) + 6*Fintype.card B) :
    Moving.mean N a ≤ 24*Fintype.card B := by
  have ht : table N (fun i t => ∑ k, u k i t) = ∑ k, table N (u k) := by
    simp only [table,expect_sum_comm]
  have hs := sum_le_sum (s := univ) fun k _ => hu k
  rw [sum_const,card_univ,nsmul_eq_mul] at hs
  rw [Moving.swap]
  refine (Moving.mono N hp).trans ?_
  rw [Moving.add,Moving.add,Moving.line,ht,Moving.constant N hN]
  linarith only [mul_le_mul_of_nonneg_left hw
    (by positivity : (0:ℝ) ≤ 2*Fintype.card B),hs]

theorem six_clock {x : ℝ} (hx : 1 ≤ x) :
    4/x^7 + 2/x^6 ≤ 6 := by
  have h₁ : 4/x^7 ≤ 4 := div_le_self (by norm_num) (one_le_pow₀ hx)
  have h₂ : 2/x^6 ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ hx)
  linarith only [h₁,h₂]

theorem step_separation {r : ℕ} {x ρ : ℝ} (F : Clock r x) {l j : ℕ} (hl : 1 ≤ l)
    (hρ : 0 < ρ) (hr : 1/ρ ≤ r) :
    x/(r:ℝ)^2 ≤ ((l:ℝ)+j)*ρ := by
  have ha := (le_self_pow₀ F.one (by decide : 8 ≠ 0)).trans F.power
  have hp := F.oneR
  have hb : 1 ≤ ((l:ℝ)+j) := (show (1:ℝ) ≤ l by exact_mod_cast hl).trans
    (le_add_of_nonneg_right (Nat.cast_nonneg j))
  refine le_trans ?_ (le_mul_of_one_le_left hρ.le hb)
  have hc : 1 ≤ (r:ℝ)*ρ := (div_le_iff₀ hρ).mp hr
  rw [div_le_iff₀ (by positivity)]
  exact (ha.trans (le_mul_of_one_le_right (Nat.cast_nonneg r) hc)).trans_eq (by ring)

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end
end FileGBRounding

section FileGBNeutralPrice
/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/-
Selected sections of NeutralSubstitutionPart01, platform0227.
SHA256 553f0634e0c3b2e6ac28e9f8a4b413dfc9298a4f2ac07851d8356bdc25a3030b.
Uses the local window price port in GBSystem and the verified local jets.
-/
/- OAI/NumberTheory/Beal/NeutralSubstitution/Minkowski.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open OAI.NumberTheory.Transcendence.Arith.Gauge
open Module (finrank)

abbrev Row (R : Type*) := Fin 2 → R

private theorem small {g : Place K → Row K → ℝ} (hg : Good g)
    {E} (hE : Rounds g E) :
    ∃ x ≠ 0, x ∈ ball g (cost g / 2 + (loss 2 E + fieldLoss K + mean E)) := by
  have hn : finrank K (Row K) = 2 := by simp [Row]
  have hs := (hg.sum_minHeight hE).2
  rw [hn] at hs
  norm_num [Finset.sum_range_succ] at hs
  have hm : minHeight g 0 ≤ minHeight g 1 :=
    hg.discrete.minimum_mono zero_le_one (by rw [hn]; decide)
  obtain ⟨x, -, hx, hx'⟩ := hg.discrete.exists_eq (i := 0) (by rw [hn]; decide)
  obtain ⟨c, hc, hx''⟩ := hg.represent hE x
  exact ⟨c • x, smul_ne_zero hc hx, ball_mono (by rw [hx']; linarith) hx''⟩

structure Box (K : Type) where
  b : Fin 2 → Row K
  w : Fin 2 → ℝ

namespace Box

omit [NumberField K] in

def std : Box K := ⟨Pi.basisFun K _, 0⟩

variable (B : Box K) (v : FinPlace K)

omit [NumberField K] in
def det : K := B.b 0 0 * B.b 1 1 - B.b 0 1 * B.b 1 0

omit [Field K] [NumberField K] in
def vol : ℝ := ∑ i, B.w i

def UnitDet : Prop := v.abv B.det = 1

def Exact : Prop := ∀ i, ∃ a : K, v.abv a = exp (B.w i)

def Contains (x : Row K) : Prop :=
  ∃ c : Fin 2 → K, (∀ i, v.abv (c i) ≤ exp (B.w i)) ∧ x = ∑ i, c i • B.b i

omit [NumberField K] in
private lemma det_eq : (Pi.basisFun K _).det B.b = B.det := by
  simp only [Pi.basisFun_repr, Module.Basis.det_apply, Matrix.det_fin_two,
    Module.Basis.toMatrix_apply, det, mul_comm]

@[simp] lemma unitDet_std : UnitDet std v := by simp [UnitDet, det, std]

omit [NumberField K] in
@[simp] lemma vol_std : (std : Box K).vol = 0 := by simp [std, vol]

@[simp] lemma exact_std : Exact std v := fun _ => ⟨1, by simp [std]⟩

lemma integral_std {x : Row K} (h : Contains std v x) (i : Fin 2) :
    v.abv (x i) ≤ 1 := by
  obtain ⟨c, hc, rfl⟩ := h
  simpa [std, Finset.sum_apply, Pi.single_apply] using hc i

private lemma gauge (hd : B.UnitDet v) :
    ∃ g, IsGauge v.place g ∧ logDet v.place g (Pi.basisFun K (Fin 2)) ≤ -B.vol ∧
      (B.Exact v → ∀ x, ∃ a : K, v.abv a = g x) ∧
      (B = std → g = Gauge.sup v.place) ∧ ∀ x, g x ≤ 1 → B.Contains v x := by
  rw [UnitDet, ← det_eq] at hd
  obtain ⟨b, hb⟩ := exists_basis_det (Pi.basisFun K (Fin 2)) (x := B.b) (by
    intro h
    rw [h, map_zero] at hd
    exact zero_ne_one hd)
  let g (x : Row K) := ⨆ i, exp (-B.w i) * v.abv (b.repr x i)
  have hs : IsSeminorm v.place g :=
    isSeminorm_iSup (fun i =>
      ((isSeminorm_abv v.place).comp (b.coord i)).scale (exp_pos _).le)
      (fun _ => Set.finite_range _ |>.bddAbove)
  have hl x i : v.abv (b.repr x i) ≤ exp (B.w i) * g x := by
    rw [← inv_mul_le_iff₀ (exp_pos _), ← exp_neg]
    exact le_ciSup (f := fun i => exp (-B.w i) * v.abv (b.repr x i))
      (Set.finite_range _ |>.bddAbove) i
  obtain ⟨c, hc⟩ := exists_exp_upper (exp ∘ B.w)
  have hg : IsGauge v.place g := isGauge_of_basis hs b c fun x i =>
    (hl x i).trans (mul_le_mul_of_nonneg_right (hc i) (hs.nonneg x))
  refine ⟨g, hg, ?_, ?_, ?_, ?_⟩
  · have hd' : abv v.place (((Pi.basisFun K (Fin 2))).det b) = 1 := by rw [hb]; exact hd
    have h := hg.logDet_change (Pi.basisFun K (Fin 2)) b
    rw [hd', log_one, add_zero] at h
    rw [← h, vol, ← Finset.sum_neg_distrib]
    refine hg.logDet_le_of_basis b _ fun i => ciSup_le fun j => ?_
    by_cases h : i = j
    · simp [h]
    · simp [h, (exp_pos _).le]
  · intro e x
    choose a ha using e
    simpa [Gauge.sup, g, ha, exp_neg] using
      sup_mem_value v.place (fun i => (a i)⁻¹ * b.repr x i)
  · rintro rfl
    have hb' : b = (Pi.basisFun K (Fin 2)) := DFunLike.coe_injective hb
    funext x
    simp [g, hb', std, Gauge.sup]
  · intro x hx
    exact ⟨_, fun i => (hl x i).trans (mul_le_of_le_one_right (exp_pos _).le hx),
      by rw [← hb, b.sum_repr]⟩

lemma minkowski (A : Set (FinPlace K)) (hA : A.Finite) :
    ∃ C : ℝ, ∀ (F : FinPlace K → Box K),
      (∀ᶠ v in cofinite, F v = std) →
      (∀ v, (F v).UnitDet v) →
      (∀ v ∉ A, (F v).Exact v) →
      ∀ {r : Place K → ℝ} {m}, HasMean r m →
        (∀ v, r (.fin v) ≤ (F v).vol) → (∀ v, r (.inf v) ≤ 0) →
        ∃ x : Row K, x ≠ 0 ∧ (∀ v, (F v).Contains v x) ∧
          ∀ (v : InfinitePlace K) (i : Fin 2), v (x i) ≤ exp (C - m / 2) := by
  obtain ⟨E, -, -, hE⟩ := exists_roundBudget _ (hA.image Place.fin)
  refine ⟨loss 2 E + fieldLoss K + mean E, ?_⟩
  intro F hc hd he r m hm hf hi
  choose g hg hd' he' hc' hbox using fun v => (F v).gauge v (hd v)
  let G : Place K → Row K → ℝ
    | .inf v => Gauge.sup (.inf v : Place K)
    | .fin v => g v
  have hG : Good G := by
    refine good_of_eventuallyEq ?_ good_sup (Place.eventually_iff_fin.mpr ?_)
    · rintro (v | v)
      · exact isGauge_sup _
      · exact hg v
    · exact hc.mono hc'
  have hcst : cost G ≤ -m := by
    refine (hG.hasMean_logDet (Pi.basisFun K (Fin 2))).le hm.neg ?_
    rintro (v | v)
    · exact (logDet_sup_le_zero _).trans (neg_nonneg.mpr <| hi v)
    · exact (hd' v).trans (neg_le_neg (hf v))
  have heG := hE G hG.nonneg (by
    rintro (v | v) hv hi
    · simp at hi
    · exact he' v (he v fun h => hv ⟨v, h, rfl⟩))
  obtain ⟨x, hx, hx'⟩ := small hG heG
  refine ⟨x, hx, fun v => hbox v x ?_, fun v i => ?_⟩
  · simpa [arch] using hx' (.fin v)
  · refine (Gauge.le_sup (.inf v : Place K) x i).trans <|
      (hx' (.inf v)).trans <| exp_le_exp.mpr ?_
    rw [arch_eq (by simp)]
    linarith

end Box
end OAI.NumberTheory.Beal.NeutralSubstitution

end
end
end

/- OAI/NumberTheory/Beal/NeutralSubstitution/LocalBoxes.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open OAI.NumberTheory.Transcendence.Arith.Gauge Spectral

section mean

def finitePart (S : Finset (FinPlace K)) (f : FinPlace K → ℝ) : Place K → ℝ
  | .inf _ => 0
  | .fin v => if v ∈ S then f v else 0

lemma finitePart_mean (S : Finset (FinPlace K)) (f : FinPlace K → ℝ) :
    HasMean (finitePart S f) (∑ v ∈ S, v.place.weight * f v) := by
  have hl : Light (finitePart S f) := by
    rw [light_iff_eventually, Place.eventually_iff_fin]
    filter_upwards [S.finite_toSet.eventually_cofinite_notMem] with v hv
    exact ite_eq_right hv
  refine ⟨hl, ?_⟩
  have hs : Function.HasFiniteSupport (fun v => v.weight * finitePart S f v) :=
    hl.hasFiniteSupport.mul_right _
  rw [mean_place, Place.finsum_split hs]
  simp only [finitePart, mul_zero, Finset.sum_const_zero, zero_add]
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · exact Finset.sum_congr rfl fun v hv => by simp [hv]
  · intro v hv
    by_contra h
    change v ∉ S at h
    exact hv (by simp [h])

def primePart (P : Finset Nat.Primes) (f : Nat.Primes → ℝ) : Place K → ℝ
  | .inf _ => 0
  | .fin v => if v.resPrime ∈ P then f v.resPrime else 0

variable (K) in
lemma primePart_mean (P : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    HasMean (primePart (K := K) P f) (∑ p ∈ P, f p) := by
  let g : Option Nat.Primes → ℝ
    | none => 0
    | some p => if p ∈ P then f p else 0
  have hs : Function.support g ⊆ ↑(P.image some) := by
    rintro (_|p) h
    · exact (h rfl).elim
    · by_cases hp : p ∈ P
      · exact Finset.mem_image_of_mem _ hp
      · exact (h (ite_eq_right hp)).elim
  have hf : Function.HasFiniteSupport g := Finset.finite_toSet _ |>.subset hs
  rw [show primePart P f = (fun v : Place K => g v.base) by funext v; cases v <;> rfl]
  refine ⟨Place.hasFiniteSupport_base hf, ?_⟩
  rw [mean_place, Place.weighted_base K hf, finsum_eq_sum_of_support_subset _ hs,
    Finset.sum_image (Option.some_injective _).injOn]
  exact Finset.sum_congr rfl fun _ hp => ite_eq_left hp

lemma finite_primes (P : Finset Nat.Primes) :
    {v : FinPlace K | v.resPrime ∈ P}.Finite :=
  P.finite_toSet.preimage' (fun p _ =>
    (FinPlace.finite_resPrime K p.val).subset fun _ h => congrArg Subtype.val h)

lemma denominators_eventually (I : Band) {Q : FinPlace K → Prop} (h : ∀ᶠ v in cofinite, Q v) :
    ∃ B : ℝ, ∀ D : Band, B ≤ D.lo → ∀ v, v.resPrime ∈ denominators I D → Q v := by
  obtain ⟨a, ha⟩ := ((eventually_cofinite.mp h).image
    (fun v => (v.resPrime.val : ℝ))).bddAbove
  obtain ⟨B, hB⟩ := denominators_large I (a + 1)
  refine ⟨B, fun D hD v hv => ?_⟩
  by_contra hq
  exact (hB D hD _ hv).not_gt ((ha ⟨v, hq, rfl⟩).trans_lt (lt_add_one _))

end mean

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

/- OAI/NumberTheory/Beal/NeutralSubstitution/Cooling.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open Spectral Gauge

def cooling (I : Band) (δ : ℝ) (p : Nat.Primes) : ℝ :=
  (2 / (I.lo * δ)) * (log p.val / p.val)

variable {I D : Band} {δ : ℝ} {p : Nat.Primes}

lemma cooling_pos (hδ : 0 < δ) : 0 < cooling I δ p :=
  mul_pos (div_pos zero_lt_two (mul_pos I.pos hδ))
    (div_pos (prime_log_pos _) (prime_pos _))

lemma cooling_budget (hδ : 0 < δ) (hp : p ∈ denominators I D) {u : ℝ} (hu : u ∈ D) :
    2 * log p.val / u ≤ cooling I δ p * δ := by
  have hlo := I.pos
  have hpp := prime_pos p
  calc
    _ ≤ 2 * log p.val / (p.val * I.lo) :=
      div_le_div_of_nonneg_left (mul_nonneg zero_le_two (prime_log_pos p).le)
        (by positivity) ((mem_denominators.mp hp).1.trans hu.1)
    _ = _ := by unfold cooling; field_simp

private lemma cooling_sum_band (hpnt : PrimeEstimate.Result) (I : Band) (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∃ B : ℝ, ∀ D : Band, B ≤ D.lo →
      ∀ V : Finset (FinPlace K),
        ∑ v ∈ V, v.place.weight *
          (if v.resPrime ∈ denominators I D then cooling I δ v.resPrime else 0) ≤ C := by
  obtain ⟨C, hC, B, h⟩ := denominators_sum_bound hpnt I
  have ha : 0 < 2 / (I.lo * δ) := div_pos zero_lt_two (mul_pos I.pos hδ)
  refine ⟨_, mul_pos ha hC, B, fun D hD V => ?_⟩
  refine ((finitePart_mean V _).le
    (primePart_mean K (denominators I D) (cooling I δ)) ?_).trans ?_
  · rintro (v | v)
    · exact le_rfl
    · rw [finitePart, primePart]
      split
      · exact le_rfl
      · split
        · exact (cooling_pos hδ).le
        · exact le_rfl
  · unfold cooling
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h D hD) ha.le

structure Plan (I : Band) (δ : ℝ) (G : FinPlace K → Prop)
    {m : ℕ} (D : Fin m → Band) (M : ℝ) where
  scale : FinPlace K → ℝ
  range (v) : scale v ∈ Set.Icc (0 : ℝ) 1
  hits (v i) : v.resPrime ∈ denominators I (D i) → G v ∧ scale v = cooling I δ v.resPrime
  cost (V : Finset (FinPlace K)) : ∑ v ∈ V, v.place.weight * scale v ≤ M

lemma cooling_plan (hpnt : PrimeEstimate.Result) (I : Band) (hδ : 0 < δ)
    {G : FinPlace K → Prop} (hG : ∀ᶠ v in cofinite, G v) :
    ∃ C > (0 : ℝ), ∃ B : ℝ, ∀ (m : ℕ) (D : Fin m → Band), (∀ i, B ≤ (D i).lo) →
      Nonempty (Plan I δ G D (m * C)) := by
  obtain ⟨C, hC, B, hB⟩ := cooling_sum_band (K := K) hpnt I hδ
  obtain ⟨A, hA⟩ := denominators_eventually I hG
  obtain ⟨pmin, hpmin⟩ := eventually_atTop.mp
    ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (2 / (I.lo * δ))).eventually_le_const
      (show 2 / (I.lo * δ) * 0 < 1 by simp))
  obtain ⟨R, hR⟩ := denominators_large I pmin
  refine ⟨C, hC, max B (max A R), fun m D hD => ?_⟩
  let hit (v : FinPlace K) := ∃ i, v.resPrime ∈ denominators I (D i)
  refine ⟨⟨fun v => if hit v then cooling I δ v.resPrime else 0, ?_, ?_, ?_⟩⟩
  · intro v
    split
    · rename_i hv
      obtain ⟨i, hi⟩ := hv
      exact ⟨(cooling_pos hδ).le, hpmin _ (hR (D i)
        (le_trans (le_trans (le_max_right ..) (le_max_right ..)) (hD i)) _ hi)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · intro v i hi
    exact ⟨hA (D i) (le_trans (le_trans (le_max_left ..) (le_max_right ..)) (hD i)) v hi,
      ite_eq_left (show hit v from ⟨i, hi⟩)⟩
  · intro V
    calc
      _ ≤ ∑ v ∈ V, v.place.weight *
          (∑ i, if v.resPrime ∈ denominators I (D i) then cooling I δ v.resPrime else 0) := by
        refine Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left ?_ v.place.weight_pos.le
        have hpos i : 0 ≤ if v.resPrime ∈ denominators I (D i)
            then cooling I δ v.resPrime else 0 :=
          ite_nonneg (cooling_pos hδ).le le_rfl
        split
        · rename_i hv
          obtain ⟨i, hi⟩ := hv
          exact le_trans (by rw [ite_eq_left hi])
            (Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i))
        · exact Finset.sum_nonneg fun i _ => hpos i
      _ ≤ ∑ _i : Fin m, C := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun i _ => hB (D i) (le_trans (le_max_left ..) (hD i)) V
      _ = m * C := by simp

end OAI.NumberTheory.Beal.NeutralSubstitution

end
end
end
/- OAI/NumberTheory/Beal/NeutralSubstitution/Balance.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

section

variable {ι : Type} (n : ι → ℝ)

def charge (S H : Finset ι) (C : ℝ) : ℝ :=
  2 + (∑ v ∈ S, n v) + (∑ v ∈ H, n v) + C

lemma charge_pos (hn : ∀ v, 0 ≤ n v) (S H : Finset ι) {C : ℝ} (hC : 0 ≤ C) :
    0 < charge n S H C := by
  unfold charge
  linarith [S.sum_nonneg (fun v _ => hn v), H.sum_nonneg (fun v _ => hn v)]

lemma balance (hn : ∀ v, 0 ≤ n v) {S H V : Finset ι}
    (hSH : Disjoint S H) (hSV : S ⊆ V) (hHV : H ⊆ V)
    {c c0 cdisc fee C L ε : ℝ} {w wf w0 r : ι → ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hgap : (c0 - c) * L ≤ ε)
    (hpf : ∑ v ∈ V, n v * (c - w v) ≤ cdisc - c + fee + ε)
    (hS : ∀ v ∈ S, w v ≤ wf v)
    (hH : ∀ v ∈ H, w v ≤ w0 v)
    (hr : ∀ v, 0 ≤ r v) (hC : ∀ W : Finset ι, ∑ v ∈ W, n v * r v ≤ C * L)
    (hout : ∀ v ∉ S, v ∉ H → w v ≤ r v * c0 + (1 - r v) * c) :
    (∑ v ∈ S, n v * (c0 - wf v)) + (∑ v ∈ H, n v * (c0 - w0 v)) ≤
      cdisc - c0 + fee + ε * charge n S H C := by
  have hpos := zero_lt_one.trans_le hL
  have hδ := (le_div_iff₀ hpos).mpr hgap
  have hδ' := hδ.trans (div_le_self hε.le hL)
  let g v := n v * (c - w v)
  have inside (A : Finset ι) (f : ι → ℝ) (hf : ∀ v ∈ A, w v ≤ f v) :
      ∑ v ∈ A, n v * (c0 - f v) ≤ (∑ v ∈ A, g v) + (∑ v ∈ A, n v) * ε := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    unfold g
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [hf v hv]) (hn _)
  let W := V \ (S ∪ H)
  have outside : -(∑ v ∈ W, g v) ≤ C * ε := calc
    _ ≤ (∑ v ∈ W, n v * r v) * (ε / L) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun v hv => ?_
      have hout' := hout v (fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ h))
        (fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ h))
      unfold g
      rw [← mul_neg, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by
        linarith [mul_le_mul_of_nonneg_left hδ (hr v)]) (hn _)
    _ ≤ C * L * (ε / L) := mul_le_mul_of_nonneg_right (hC W) (by positivity)
    _ = C * ε := by field_simp
  change ∑ v ∈ V, g v ≤ _ at hpf
  rw [← Finset.sum_sdiff (Finset.union_subset hSV hHV), Finset.sum_union hSH] at hpf
  unfold charge
  linarith [inside S wf hS, inside H w0 hH]

end
end OAI.NumberTheory.Beal.NeutralSubstitution

end
end
end
/- OAI/NumberTheory/Beal/NeutralSubstitution/Tile.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

lemma tapped_conj {W : World L.series} {c : Cut} (σ : Gal(K/ℚ)) {y : W.Val (fun _ => 𝓞 K)} {t : ℝ}
    (hy : W.HasTapMod c t 0 y) : W.HasTapMod c t 0 (σ • y) :=
  hy.map (fun _ => ⟨⟨fun a => σ • a, smul_zero _⟩, smul_add _⟩)

private lemma refocus {W : World L.series} {c : Cut} {g : ℝ → ℝ}
    {x : W.Val (fun _ => 𝓞 K)}
    (hx : L.RealizesProfile W c g x) (ht : W.Typed c.J x) :
    L.RealizesProfile W (.full c.J) g x := by
  refine ⟨ht, hx.floor, ?_⟩
  rw [ScaledModel.view_full, ← L.view_res (c := c)]
  exact (World.has_res c.le).mpr ⟨ht.map _, hx.has⟩

private abbrev play {n : ℕ} : ModO K n → 𝓞 K :=
  ModO.rep (RingOfIntegers.basis K)

variable {ι : Type} [Fintype ι]

private def tile (I : Sector) (t : ℝ) (D : ι → Band) (n : ℕ) :
    Test K (Env.atom I (ModO K n)) :=
  ∑ σ : Gal(K/ℚ), ∑ i, Test.win
    (.marker I (fun x => σ • play x) Env.typed_atom) (D i) t

variable {I : Sector} {t : ℝ} {D : ι → Band} {n : ℕ} [NeZero n]

private lemma sees_tile {W : World L.series} {x : W.Val (fun _ => ModO K n)}
    (ha : W.Assigns (fun _ => Env.atom I (ModO K n)) x) :
    W.Sees ((tile I t D n).read L) x ↔ ∀ σ : Gal(K/ℚ), ∀ i,
      L.RealizesProfile W (.full I) ((D i).up 0 t) (σ • (fun j ω => play (x j ω))) := by
  simp only [tile, Test.read_sum, World.sees_finset_sup, ha, true_and, Finset.mem_univ,
    forall_true_left, Test.read_win, Win.sees_read,
    Win.slope_one (w := Win.marker _ _ _) rfl, Band.lid_zero]
  rfl

private lemma tile_lower [Profiles] [IsGalois ℚ K] [JetAPI K]
    (P : PriceSystem K) (ht : 0 ≤ t)
    (hu : v.abv (discr K) = 1) (hc : Covers v.resPrime D)
    [NeZero v.resPrime.val] :
    I.mass * t * Module.finrank ℚ K * log v.resPrime.val ≤
      P.C.cost (tile I t D v.resPrime.val) := by
  obtain ⟨κ, hk, low⟩ : ∃ κ > 0, ∀ i, t * (D i).hi ≤ κ * log v.resPrime.val := by
    obtain ⟨M, hM⟩ := (Set.finite_range (fun i => t * (D i).hi / log v.resPrime.val)).bddAbove
    exact ⟨max 1 M, lt_max_of_lt_left zero_lt_one, fun i =>
      (div_le_iff₀ (prime_log_pos _)).mp ((hM (Set.mem_range_self i)).trans (le_max_right ..))⟩
  apply le_trans _ (P.dom v hk (by simp [tile, Test.Pure, Win.marker]))
  refine TestPrice.transferLE (P.W_transfer v hk) (fun oracle => I.mass * t * ↑(Module.finrank ℚ K) * log ↑↑v.resPrime) (fun oracle => oracle.cost (tile I t D ↑v.resPrime)) (TestPrice.Aff.const (I.mass * t * ↑(Module.finrank ℚ K) * log ↑↑v.resPrime)) (TestPrice.Aff.cost (tile I t D ↑v.resPrime)) ?_
  intro L
  have he : I.mass * t * Module.finrank ℚ K * log v.resPrime.val =
      I.mass * t * log (Nat.card (ModO K v.resPrime.val)) := by
    rw [ModO.card, Nat.cast_pow, log_pow]
    ring
  rw [← Asymptotic.const_le (u := L.U), he, L.const_testPrice, ← Read.cost_tap_id_atom_up ht]
  refine Read.cost_mono (Read.le_iff.mpr fun W x hx => ?_)
  rw [World.sees_tap]
  refine ⟨hx.assigns, ?_⟩
  have got := JetAPI.covers hk hu ht hc low ((sees_tile hx.assigns).mp hx)
  simpa [play] using got

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  (c : Cut) {f : X → 𝓞 K} {T : Test K A}

def HasWindows (L : ScaledModel v κ) (D : ι → Band) (t : ℝ)
    (f : X → 𝓞 K) (T : Test K A) : Prop :=
  ∀ (W : World L.series) x, W.Sees (T.read L) x → ∀ (σ : Gal(K/ℚ)) i,
    L.RealizesProfile W c ((D i).up 0 t) (σ • (fun j ω => f (x j ω)))

omit [Finite X] [Nonempty X] in
private lemma sum_typed (hf : A.Typed c.I f) (n : ℕ) :
    (A.prod (Env.atom c.J (ModO K n))).Typed c.I (fun x => f x.1 + play x.2) := by
  intro x y h
  simp only [hf h.1, h.2 c.le]

private lemma decouple [L.WindowLaws] (hf : A.Typed c.I f) (hw : HasWindows c L D t f T) :
    ((T + Test.tap ⟨c, f, hf, 0⟩ t).read L).cost + ((tile c.J t D n).read L).cost ≤
      ((T.read L).left (fun _ => Env.atom c.J (ModO K n)) ⊔
        Read.tapMod c t 0 (fun x => f x.1 + play x.2)).cost := by
  refine Read.cost_decouple ?_ (Read.tapMod c t 0 play) ?_
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_sup, World.sees_left, World.sees_tapMod (sum_typed c hf n), World.sees_right]
    rintro ⟨⟨ha, ht⟩, -, hs⟩
    have hy := (World.assigns_prod.mp ha).2
    refine ⟨ha, (sees_tile hy).mpr fun σ i => ?_⟩
    refine refocus ?_ ((World.assigns_atom.mp hy).1.map fun _ y => σ • play y)
    have hprofile := ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ hs) (D i)
    exact (hprofile.sub (hw W _ ht σ i)).congr (.of_forall fun j => funext fun ω => by simp)
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_sup, World.sees_sup, World.sees_left,
      World.sees_tapMod (sum_typed c hf n), World.sees_right,
      World.sees_tapMod (Env.typed_atom.mono c.le), World.sees_left, Test.read_add,
      World.sees_sup, Test.read_tap, Tap.sees_read]
    rintro ⟨⟨⟨ha, ht⟩, -, hs⟩, -, -, hy⟩
    exact ⟨ha, ht, (World.assigns_prod.mp ha).1,
      (hs.sub hy).congr (.of_forall fun j => funext fun ω => by simp)⟩

lemma increment [Profiles] [IsGalois ℚ K] [JetAPI K]
    (P : PriceSystem K) (hf : A.Typed c.I f) (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ {v : FinPlace K}, v.abv (discr K) = 1 → R ≤ log v.resPrime.val →
      ∀ {ι : Type} [Fintype ι] {D : ι → Band}, Covers v.resPrime D →
      ∀ T : Test K A, (∀ L : ScaledModel P.v₀ 0, HasWindows c L D t f T) →
        P.C.cost (T + Test.tap ⟨c, f, hf, 0⟩ t) ≤ P.C.cost T + ε / log v.resPrime.val := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Read.tile_ub (RingOfIntegers.basis K) ht hf ε hε)
  refine ⟨N, fun {v} hu hv {ι} _ {D} hc T hw => ?_⟩
  have hp : N ≤ v.resPrime.val := by
    exact_mod_cast hv.trans (log_le_self (prime_pos _).le)
  have : NeZero v.resPrime.val := ⟨v.resPrime.property.ne_zero⟩
  let cap := c.J.mass * t * Module.finrank ℚ K * log v.resPrime.val
  have lo : cap ≤ P.C.cost (tile c.J t D v.resPrime.val) := tile_lower P ht hu hc
  suffices P.C.cost (T + Test.tap ⟨c, f, hf, 0⟩ t) + P.C.cost (tile c.J t D v.resPrime.val)
      ≤ P.C.cost T + (cap + ε / log v.resPrime.val) by linarith
  refine TestPrice.transferLE (PriceSystem.C_transfer P) (fun oracle => oracle.cost (T + Test.tap { cut := c, x := f, typed := hf, m := 0 } t) + oracle.cost (tile c.J t D ↑v.resPrime)) (fun oracle => oracle.cost T + (cap + ε / log ↑↑v.resPrime)) (TestPrice.Aff.add (id (TestPrice.Aff.cost (T + Test.tap { cut := c, x := f, typed := hf, m := 0 } t))) (id (TestPrice.Aff.cost (tile c.J t D ↑v.resPrime)))) (TestPrice.Aff.add (id (TestPrice.Aff.cost T)) (id (TestPrice.Aff.const (cap + ε / log ↑↑v.resPrime)))) ?_
  intro L
  rw [← Asymptotic.const_le (u := L.U), map_add, map_add]
  simp only [L.const_testPrice]
  refine (decouple c hf (hw L)).trans ?_
  simpa only [sup_bot_eq, Read.cost_left] using
    ((hN _ hp L.series).sup_left ((T.read L).left _)).cost

end OAI.NumberTheory.Beal.NeutralSubstitution

end
end
end

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/-
Specialization of the box and denominator arguments of NeutralSubstitutionPart01, platform0227.
SHA256 553f0634e0c3b2e6ac28e9f8a4b413dfc9298a4f2ac07851d8356bdc25a3030b.
Uses the local window price port in GBSystem and the verified local jets.
-/

 /-!
# 两个相同限额与单个非零系数

取两坐标相同的有限位限额。每位体积恰为所需对数的二倍。
对无穷位使用同一个非零坐标，随后清分母。
-/
noncomputable section
namespace Goldbach.Arithmetic.Scalar
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Filter Real NeutralSubstitution Spectral Cone WindowPrice ProbeCalculus Profile
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

def capAt (v : FinPlace K) (n : ℕ) := (n:ℝ) * log v.resPrime.val

def square (v : FinPlace K) (n : ℕ) : Box K :=
  ⟨Pi.basisFun K _,fun _ => capAt v n⟩

theorem square_zero (v : FinPlace K) : square v 0 = Box.std := by
  simp [square,Box.std,capAt] <;> rfl

theorem square_unit (v : FinPlace K) (n : ℕ) : (square v n).UnitDet v :=
  Box.unitDet_std v

theorem square_exact (v : FinPlace K) (n : ℕ) : (square v n).Exact v := by
  intro i
  refine ⟨((v.resPrime.val:K)⁻¹)^n,?_⟩
  simp [square,capAt,v.abv_resPrime,exp_nat_mul,exp_log (prime_pos _)]

theorem square_volume (v : FinPlace K) (n : ℕ) :
    (square v n).vol = 2 * capAt v n := by
  simp [square,Box.vol,Fin.sum_univ_two,two_mul]

theorem square_bound {v : FinPlace K} {n : ℕ} {x : Row K}
    (h : (square v n).Contains v x) (i : Fin 2) :
    v.abv (x i) ≤ exp (capAt v n) := by
  obtain ⟨c,hc,rfl⟩ := h
  simpa [square, Finset.sum_apply, Pi.single_apply] using hc i

def available (V : Finset (FinPlace K)) (q : FinPlace K → ℕ) :=
  ∑ v ∈ V, v.place.weight * capAt v (q v)

structure Fits (q : FinPlace K → ℕ) (τ : ℝ) (χ : K) : Prop where
  ne : χ ≠ 0
  small : ∀ v : InfinitePlace K, v χ ≤ exp (-τ)
  limit : ∀ v : FinPlace K, v.abv χ ≤ exp (capAt v (q v))

theorem exists_scalar (K : Type) [Field K] [NumberField K] :
    ∃ C ≥ (0:ℝ), ∀ (V : Finset (FinPlace K)) (q : FinPlace K → ℕ) (τ : ℝ),
      (∀ v, v ∉ V → q v = 0) →
      (τ = 0 ∨ τ + C ≤ available V q) →
      ∃ χ, Fits q τ χ := by
  obtain ⟨C,hC⟩ := Box.minkowski (∅ : Set (FinPlace K)) Set.finite_empty
  refine ⟨max 0 C,le_max_left ..,?_⟩
  intro V q τ hz ht
  rcases ht with rfl | ht
  · refine ⟨1,one_ne_zero,by simp,fun v => ?_⟩
    rw [map_one]
    exact one_le_exp (mul_nonneg (Nat.cast_nonneg _) (prime_log_pos _).le)
  let F := fun v => square v (q v)
  have he : ∀ᶠ v in cofinite, F v = Box.std := by
    filter_upwards [V.finite_toSet.eventually_cofinite_notMem] with v hv
    exact (congrArg (square v) (hz v hv)).trans (square_zero v)
  let f := fun v => 2 * capAt v (q v)
  have hf (v) : finitePart V f (.fin v) ≤ (F v).vol := by
    rw [finitePart,square_volume]
    split
    · exact le_rfl
    next hv => simp [hz v hv,capAt]
  obtain ⟨x,hx,hxv,hxi⟩ := hC F he (fun v => square_unit v _)
    (fun v _ => square_exact v _) (finitePart_mean V f) hf (fun _ => le_rfl)
  have hm : (∑ v ∈ V, v.place.weight * f v) = 2 * available V q := by
    rw [available,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by unfold f; ring
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! hn
    exact hx (funext hn)
  refine ⟨x i,hi,fun v => (hxi v i).trans (exp_le_exp.mpr ?_),fun v => square_bound (hxv v) i⟩
  rw [hm]
  linarith [le_max_right (0:ℝ) C]

structure Clear (χ : K) where
  d : 𝓞 K
  den : d ≠ 0
  a : 𝓞 K
  eqn : (a : K) = d * χ

theorem cleared (χ : K) : Nonempty (Clear χ) := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) (fun _ : Unit => χ)
  obtain ⟨a,ha⟩ := hd ()
  exact ⟨⟨d,nonZeroDivisors.coe_ne_zero _,a,ha⟩⟩

def fraction (χ : K) := Classical.choice (cleared χ)

theorem num_ne {χ : K} (hχ : χ ≠ 0) : (fraction χ).a ≠ 0 := by
  have hd : ((fraction χ).d : K) ≠ 0 := by exact_mod_cast (fraction χ).den
  have hn : ((fraction χ).a : K) ≠ 0 := (fraction χ).eqn.symm ▸ mul_ne_zero hd hχ
  exact_mod_cast hn

variable {X : Type} {A : Env X} {c : Cut} {f : X → 𝓞 K}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {χ : K} {τ : ℝ} {D : Band} {t : ℝ}

def win (hf : A.Typed c.I f) (σ : Gal(K/ℚ)) (χ : K) (hτ : 0 ≤ τ) : Win K A where
  cut := c
  x a := (fraction χ).a * (σ • f a)
  typed := hf.post (fun y => (fraction χ).a * (σ • y))
  d := (fraction χ).d
  ne := (fraction χ).den
  tau := τ
  nonneg := hτ

theorem bound {C : ℝ} (hf : A.Typed c.I f) (σ : Gal(K/ℚ)) (hτ : 0 ≤ τ)
    (hχ : ∀ v : InfinitePlace K, v χ ≤ exp (-τ)) (θ : K →+* ℂ) (a : X)
    (h : ‖θ ((σ • f a : 𝓞 K) : K)‖ ≤ C) :
    exp τ * ‖θ ((win (c := c) hf σ χ hτ).x a)‖ ≤ C * ‖θ (win (c := c) hf σ χ hτ).d‖ := by
  change exp τ * ‖θ (((fraction χ).a * (σ • f a) : 𝓞 K) : K)‖ ≤ C * ‖θ (fraction χ).d‖
  have he : (((fraction χ).a * (σ • f a) : 𝓞 K) : K) =
      (fraction χ).d * χ * ((σ • f a : 𝓞 K) : K) := by
    exact congrArg (fun z : K => z * ((σ • f a : 𝓞 K) : K)) (fraction χ).eqn
  rw [he,map_mul,map_mul,norm_mul,norm_mul]
  calc
    _ ≤ exp τ * (‖θ (fraction χ).d‖ * exp (-τ) * C) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left (hχ (.mk θ)) (norm_nonneg _))
          h (norm_nonneg _) (by positivity)) (exp_pos _).le
    _ = _ := by rw [exp_neg]; field_simp

def Carries (L : ScaledModel v κ) (W : World L.series) (c : Cut) (D : Band)
    (t : ℝ) (χ : K) (y : W.Val (fun _ => 𝓞 K)) :=
  L.RealizesProfile W c (D.lid 0 t (κ * -log (v.abv (fraction χ).d))) ((fraction χ).a • y)

variable {y : W.Val (fun _ => 𝓞 K)} [L.WindowLaws]

theorem carry_of_profile (hχ : χ ≠ 0) {g : ℝ → ℝ}
    (hg : Radial 0 g) (hy : L.RealizesProfile W c g y)
    (h : ∀ r ∈ D, t*r + κ * log (v.abv χ) ≤ g r*r) :
    Carries L W c D t χ y := by
  refine hy.smul_boost hg (D.window_lid ..).toRadial ?_
  intro _ r hr hh
  by_cases hm : r ∈ D
  · have hd : ((fraction χ).d : K) ≠ 0 := by exact_mod_cast (fraction χ).den
    rw [D.lid_of_mem _ _ _ hm] at hh ⊢
    rw [max_eq_right ((lt_max_iff.mp hh).resolve_left (lt_irrefl _)).le,
      (fraction χ).eqn,map_mul,log_mul (v.abv.pos hd).ne' (v.abv.pos hχ).ne']
    field_simp
    linarith [h r hm]
  rw [D.lid_of_notMem _ _ _ hm] at hh
  exact False.elim (lt_irrefl _ hh)

theorem carry_of_tap (σ : Gal(K/ℚ)) (hχ : χ ≠ 0) (hy : W.HasTapMod c t 0 y)
    (h : κ = 0 ∨ v.abv χ ≤ 1) : Carries L W c D t χ (σ • y) := by
  refine carry_of_profile hχ (D.window_up ..).toRadial
    (ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ hy) D) ?_
  intro r hr
  rw [D.up_of_mem _ _ hr]
  have hu : κ * log (v.abv χ) ≤ 0 := by
    rcases h with h | h
    · simp [h]
    exact mul_nonpos_of_nonneg_of_nonpos L.nonneg (log_nonpos (v.abv.nonneg _) h)
  exact (add_le_of_nonpos_right hu).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (D.pos.le.trans hr.1))

theorem carry_of_lid (hχ : χ ≠ 0) {n : ℕ} (hc : v.abv χ ≤ exp (capAt v n))
    (hy : L.RealizesProfile W c (D.lid 0 t (κ * capAt v n)) y) :
    Carries L W c D t χ y := by
  refine carry_of_profile hχ (D.window_lid ..).toRadial hy ?_
  intro r hr
  have hr₀ := D.pos.trans_le hr.1
  rw [D.lid_of_mem _ _ _ hr]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) hr₀.le)
  rw [add_mul,div_mul_cancel₀ _ hr₀.ne']
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((log_le_iff_le_exp (v.abv.pos hχ)).mpr hc) L.nonneg)

theorem recover {L : ScaledModel v 0} [L.WindowLaws] {W : World L.series}
    {y : W.Val (fun _ => 𝓞 K)} (hχ : χ ≠ 0) (hy : Carries L W c D t χ y) :
    L.RealizesProfile W c (D.up 0 t) y := by
  simp only [Carries,zero_mul,Band.lid_zero] at hy
  have hr := (D.window_up 0 t).toRadial
  rw [ScaledModel.RealizesProfile.smul_iff hr (num_ne hχ)] at hy
  simp only [zero_mul,zero_div,sub_zero] at hy
  exact hy.mono (by simpa using hr.tilt (le_refl (0:ℝ))) hr
    fun _ _ => le_max_right ..

end Goldbach.Arithmetic.Scalar
end
end FileGBNeutralPrice

section FileGBDiscount
/-!
# 给每一列留下独立的折扣变量

所有累积层仍取同一初段积。只有正折扣窗的信号项附加变量，
其他信号与噪声都不附加。附加变量取零权重时，恢复原始的价格读数。
-/
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss OAI.NumberTheory.Transcendence.Arith Finset Filter
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] {A : Env X}
  {N : ℕ} (P : Mux K A J D N)

abbrev Rail (N : ℕ) := Option (Fin (N+1))

def rail (i : D) (t : P.Term i) : Finset (Rail N) :=
  let z := (P.factorsAt i t).image some
  if t.2.isSome = true ∨ (P.win i).tau = 0 then z else insert none z

def tariff (h T : ℝ) (δ : D → ℝ) (β : D → Fin (N+1) → ℝ)
    (i : D) (r : Rail N) :=
  r.elim (-δ i) (P.levels h T β i)

theorem rail_sum (f : ∀ _ : D, Rail N → ℝ) (i : D) (t : P.Term i) :
    PowerPrice.score P.rail f i t =
      (∑ j ∈ P.factorsAt i t, f i (some j)) +
        if t.2.isSome = true ∨ (P.win i).tau = 0 then 0 else f i none := by
  simp only [PowerPrice.score,rail]
  split
  · rw [sum_image (fun _ _ _ _ h => Option.some.inj h),add_zero]
  · rw [sum_insert (by simp),sum_image (fun _ _ _ _ h => Option.some.inj h),add_comm]

theorem rail_score (h T : ℝ) (β : D → Fin (N+1) → ℝ) (i : D) (t : P.Term i) :
    PowerPrice.score P.rail (P.tariff h T 0 β) i t = P.score h T 0 β i t := by
  rw [rail_sum,score]
  simp only [tariff,Option.elim_some,Option.elim_none,factorsAt,levels,prefix_total,
    Pi.zero_apply,neg_zero,ite_self,add_zero,sub_zero]

theorem rail_product {R : Type} [CommMonoid R] (f : ∀ _ : D, Rail N → R)
    (i : D) (t : P.Term i) :
    PowerPrice.monomial P.rail f i t =
      (∏ j ∈ P.factorsAt i t, f i (some j)) *
        if t.2.isSome = true ∨ (P.win i).tau = 0 then 1 else f i none := by
  simp only [PowerPrice.monomial,rail]
  split
  · rw [prod_image (fun _ _ _ _ h => Option.some.inj h),mul_one]
  · rw [prod_insert (by simp),prod_image (fun _ _ _ _ h => Option.some.inj h),mul_comm]

theorem rail_positive {h : ℝ} (hh : 0 < h) (β : D → Fin (N+1) → ℝ) [Finite D] :
    ∀ᶠ T in atTop, ∀ i t, P.floorScore h T i <
      PowerPrice.score P.rail (P.tariff h T 0 β) i t := by
  filter_upwards [P.eventually_floorScore_lt hh 0 β] with T ht
  intro i t
  rw [rail_score]
  exact ht i t

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
WindowProtocolPart01 SHA256 fe37d513db87d8e352ea9950d122eb8f007932465aef0f7eefc89ad3b4b8d9ab.
The simultaneous sensor and passage proofs of GBColumns and GBPass
are applied to rail products with one extra variable on the carrier.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss OAI.NumberTheory.Transcendence.Arith Finset Filter Asymptotic
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
variable [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (P : Mux K A J D N)
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (e : K →+* F)
variable {v : FinPlace K} {κ : ℝ}
variable (L : ScaledModel v κ) (a : Arena F L.B)
  (h : ℝ) (β : D → Fin (N+1) → ℝ) (T : ℝ)

def extended (b : L.I → ℝ) : Asymptotic L.u :=
  Asymptotic.mk L.u fun k => ((P.rig e h T true (b k)).powers P.rail).price a (L.lab k).toPriceAt
    (PowerPrice.extend _ (PowerPrice.wt (P.tariff h T 0 β) (L.b k)) 0)

theorem extended_eq (b : L.I → ℝ) (ha : ∀ k, a.Generic (L.lab k).toPriceAt) :
    P.extended e L a h β T b = P.raw h T true L b e a.emb (fun k =>
      PowerPrice.monomial P.rail (PowerPrice.vars (P.Assign (b k)) a
        (PowerPrice.wt (P.tariff h T 0 β) (L.b k)))) := by
  unfold extended raw
  apply congrArg
  funext k
  exact (P.rig e h T true (b k)).powers_price P.rail (ha k)
    (PowerPrice.wt (P.tariff h T 0 β) (L.b k)) (f := 0) (fun _ => rfl)

theorem extended_sensor (hf : SensorFormula) {ε : ℝ} (hε : 0 < ε) (hh : 0 < h) :
    ∀ᶠ T in atTop, ∀ (L : ScaledModel v κ) (b : L.I → ℝ),
      (∃ g > 0, ∀ k, L.b k = g * b k) →
      ∀ a : Arena F L.B, a.emb.comp e = L.emb →
        (∀ k, a.Generic (L.lab k).toPriceAt) →
        Near (P.extended e L a h β T b - P.baseline h T L b)
          (P.cost L 0 - P.correction v κ β) ε := by
  filter_upwards [(hf P).1 v κ hh 0 β hε] with T ht
  intro L b hb a he ha
  rw [extended_eq P e L a h β T b ha]
  refine ht true L b hb e a.emb he _ ?_
  intro k i t
  erw [PowerPrice.monomial_av _ (ha k),PowerPrice.score_wt,P.rail_score]

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss OAI.NumberTheory.Transcendence.Arith Finset Filter Asymptotic
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
variable [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (P : Mux K A J D N)
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : Gauss.PriceSystem e} (Z : Zoom S)
variable {v : FinPlace K} {κ : ℝ}
variable (T : ℝ)

def extended_trial (e : K →+* F) (n : ℕ) :=
  ((P.rig e 1 T true n).powers P.rail)

def opening_weight (n : ℕ) :=
  PowerPrice.extend (P.Assign n) (PowerPrice.wt (P.tariff 1 T 0 0) n) 0

def opening_price : Asymptotic Z.U :=
  Asymptotic.mk Z.U fun j => S.coldPrice (P.extended_trial T e (Z.b j)) (P.opening_weight T (Z.b j))

def place_price (z : Z.Z v κ) : Asymptotic Z.U :=
  Asymptotic.mk Z.U fun j => (P.extended_trial T e (Z.b j)).price S.arena (S.lab (Z.pr z j))
    (P.opening_weight T (Z.b j))

theorem opening_eq (v : FinPlace K) (hs : S.Valid) :
    P.opening_price Z T =
      P.extended e (Z.coldLab v) S.arena 1 0 T (fun k => Z.b k) :=
  mk_eq.mpr (Z.loss_cold hs v (P.extended_trial T e) (P.opening_weight T))

theorem place_eq (hk : 0 < κ) (z : Z.Z v κ) :
    P.place_price Z T z =
      P.extended e (Z.thermalLab hk z) S.arena 1 0 T (fun k => Z.b k) := rfl

theorem opening_near (hf : SensorFormula) (hs : S.Valid) (v : FinPlace K) :
    OAI.NumberTheory.Beal.Asymptotic.Tracks (fun T => P.opening_price Z T - P.common Z T v) (P.cost (Z.coldLab v) 0) := by
  intro ε hε
  filter_upwards [P.extended_sensor (v := v) (κ := 0) e 1 0 hf hε one_pos] with T ht
  rw [P.opening_eq Z T v hs,common]
  have h := ht (Z.coldLab v) (fun k => Z.b k)
    ⟨1,one_pos,fun _ => (one_mul _).symm⟩ S.arena rfl (fun k => S.generic_lab (Z.cold v k))
  simp [Mux.correction] at h
  exact h

theorem place_near [UnivBose] (hf : SensorFormula) (hs : S.Valid) (v₀ v : FinPlace K)
    (hk : 0 < κ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ z : Z.Z v κ,
      Near (P.place_price Z T z - P.common Z T v₀)
        (P.cost (Z.thermalLab hk z) 0 - P.dues κ v) ε := by
  filter_upwards [P.extended_sensor (v := v) (κ := κ) e 1 0 hf hε one_pos] with T ht
  intro z
  have hc : P.correction v κ 0 = P.dues κ v := by
    simp [Mux.correction,Mux.dues,Win.slope]
  rw [← hc,P.common_warm Z T hs v₀ hk z,P.place_eq Z T hk z]
  exact ht (Z.thermalLab hk z) (fun k => Z.b k)
    ⟨1,one_pos,fun _ => (one_mul _).symm⟩ S.arena rfl (fun k => S.generic_lab (Z.pr z k))

theorem extended_difference [UnivBose] (hf : SensorFormula) (hs : S.Valid)
    (v₀ v : FinPlace K) (hk : 0 < κ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ z : Z.Z v κ,
      Near (P.opening_price Z T - P.place_price Z T z)
        (P.cost (Z.coldLab v₀) 0 - P.cost (Z.thermalLab hk z) 0 + P.dues κ v) ε := by
  filter_upwards [P.opening_near Z hf hs v₀ (ε/2) (half_pos hε),
    P.place_near Z hf hs v₀ v hk (half_pos hε)] with T ht hu
  intro z
  rw [show P.cost (Z.coldLab v₀) 0 - P.cost (Z.thermalLab hk z) 0 + P.dues κ v =
    P.cost (Z.coldLab v₀) 0 - (P.cost (Z.thermalLab hk z) 0 - P.dues κ v) by ring]
  exact ht.diff (hu z)

end OAI.NumberTheory.Beal.WindowPrice.Mux
end
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss OAI.NumberTheory.Transcendence.Arith Sensor Finset Filter Asymptotic Topology
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K]
variable {A : Env X} {N : ℕ} (P : Mux K A J D N)

variable [Finite X] [Nonempty X] [Fintype J] [Fintype D]
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : Gauss.PriceSystem e} (Z : Zoom S)
variable (T : ℝ)

def closing_weight (α : D → ℝ) (ε : ℝ) (n : ℕ) :=
  PowerPrice.extend (P.Assign n) (PowerPrice.wt (P.tariff 1 T 0 0) n)
    (PowerPrice.fines P.weight α n ε)

theorem place_reduced [Costs] (α : D → ℝ) {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ} (hn : 0 < n)
    {v : FinPlace K} {t : ℝ} (z : S.Ω v t) :
    (P.extended_trial T e n).price S.arena (S.lab z) (P.closing_weight T α ε n) ≤
      (P.extended_trial T e n).price S.arena (S.lab z) (P.opening_weight T n) :=
  (P.rig e 1 T true n).powers_le P.rail (S.generic_lab z) _
    (PowerPrice.fines_zero P.weight α n ε)
    (PowerPrice.fines_mono P.weight α (by exact_mod_cast hn : (0:ℝ) < n) hε)

theorem small_dimension (e : K →+* F) :
    Tendsto (fun n : ℕ => (P.extended_trial T e n).dim/n) atTop (𝓝 0) := by
  simp only [extended_trial,PowerPrice.Rig.powers_dim,mul_div_assoc]
  simpa only [mul_zero,Function.comp_def] using
    (P.tends_log_card.comp tendsto_natCast_atTop_atTop).const_mul
      (1 + (Fintype.card D : ℝ))

theorem pay_extended [Degree.PenaltyTheory] (v : FinPlace K) (hs : S.Valid) :
    ∀ᶠ T in atTop, ∀ (α : D → ℝ) (ε : ℝ), 0 < ε →
      (Asymptotic.mk Z.U fun j =>
        S.coldPrice (P.extended_trial T e (Z.b j)) (P.opening_weight T (Z.b j)) -
        S.coldPrice (P.extended_trial T e (Z.b j)) (P.closing_weight T α ε (Z.b j))) ≤
        const Z.U (ε * P.fine_budget α) := by
  filter_upwards [eventually_gt_atTop 0,P.rail_positive one_pos 0] with T hT ht
  intro α ε hε
  refine PowerPrice.powers_pay Z (fun n => P.rig e 1 T true n) P.rail
    (P.tariff 1 T 0 0) v hs P.sector (fun _ => P.rig_typed _ _ _ _ _)
    (fun _ => height_pos one_pos hT) (fun _ => rfl)
    (P.floorScore_pos one_pos hT) P.weight_pos (fun i => ?_) ht α hε
  exact mul_div_mul_left _ _ (height_pos one_pos hT).ne'

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith Finset Filter Topology Asymptotic
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
variable [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (P : Mux K A J D N)
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
  {e : K →+* F} {S : Gauss.PriceSystem e} (Z : Zoom S)
  (V : Finset (FinPlace K)) {κ : ℝ}

def ExtendedRuns (κ : ℝ) (α : D → ℝ) (c : (K →+* ℂ) → ℝ) (B : ℝ) : Prop :=
  letI useAssign (b : ℝ) : Fintype (P.Assign b) := Fintype.ofFinite _
  ∀ ε > 0, ∀ᶠ T in atTop, ∀ q : ℝ, 0 ≤ q →
    ∃ (s : ℕ → (K →+* ℂ) → ℝ) (a : ℕ → ℝ),
      (∀ σ, Asymptotic.mk Z.U (fun j => s (Z.b j) σ) ≤ const Z.U (c σ + ε)) ∧
      (Asymptotic.mk Z.U (fun j => κ/Z.b j*a (Z.b j)) ≤ const Z.U (κ*B+ε)) ∧
      ∀ᶠ n in atTop, Nonempty (Exchange.Sample S (P.extended_trial T e n) V
        (P.opening_weight T n) (P.closing_weight T α (κ/(1+q)) n) (κ/n) q (s n) (a n))

variable [Degree.PenaltyTheory] [Costs] [Algebra.IsAlgebraic ℚ F]
  {H : ColdPrice F}



set_option maxHeartbeats 1100000 in
theorem transmit_extended (v₀ : FinPlace K) (hs : S.Valid) (hc : JointCore H S) (hk : 0 < κ)
    (g : ∀ v, Z.Z v κ → ℝ) (hb : ∀ v ∈ V, Mean.Bdd (g v))
    (hg : ∀ v ∈ V, ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, ∀ z,
      Near (P.opening_price Z T - P.place_price Z T z) (g v z) ε)
    {α : D → ℝ} {c : (K →+* ℂ) → ℝ} {B : ℝ}
    (ha : P.ExtendedRuns Z V κ α c B) :
    ∑ v ∈ V, v.place.weight * Z.mean v κ (g v) ≤
      (𝔼 σ, c σ) + κ*(B + P.fine_budget α) := by
  have hl : Continuous (fun ε : ℝ => ∑ v ∈ V, v.place.weight * (Z.mean v κ (g v) - ε)) := by
    fun_prop
  have hr : Continuous (fun ε : ℝ =>
      (𝔼 σ, c σ) + ε + κ*((B+ε/κ) + P.fine_budget α)) := by fun_prop
  have hl' := (hl.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hr' := (hr.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [sub_zero,zero_div,add_zero] at hl' hr'
  apply le_of_tendsto_of_tendsto hl' hr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨T,hp,hv,hrun⟩ := ((P.pay_extended Z v₀ hs).and
    ((V.eventually_all.mpr (fun v hv => hg v hv ε hε)).and (ha ε hε))).exists
  letI useAssign (b : ℝ) : Fintype (P.Assign b) := Fintype.ofFinite _
  have h : Exchange.Feasible Z (P.extended_trial T e) (P.opening_weight T) V
      (fun σ => c σ + ε) κ (B+ε/κ) (P.fine_budget α) := by
    intro q hq
    obtain ⟨s,a,hu,ha,hd⟩ := hrun q hq
    refine ⟨P.closing_weight T α (κ/(1+q)),s,a,hu,?_,hp α _ (by positivity),hd⟩
    rw [mul_add,mul_div_cancel₀ _ hk.ne']
    exact ha
  have hb' := Exchange.joint Z (P.extended_trial T e) (P.opening_weight T) V hs hc hk
    (fun v z => g v z - ε) (fun v h => (hb v h).sub (.const ε))
    (fun v h z => (hv v h z).lower)
    (P.small_dimension T e) h
  simpa only [Mean.sub,Mean.const,Finset.expect_add_distrib,Fintype.expect_const] using hb'

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace Goldbach.Arithmetic.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith WindowPrice Cone Gauss Finset Asymptotic
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
  [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (P : Mux K A J D N)
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
  {e : K →+* F} {S : Gauss.PriceSystem e} (Z : Zoom S)
  (v₀ : FinPlace K) {κ : ℝ} (hk : 0 < κ) (V : Finset (FinPlace K))
variable {H : ColdPrice F} [Algebra.IsAlgebraic ℚ F]

set_option maxHeartbeats 1150000 in
theorem extended_charge (hs : S.Valid) (hc : JointCore H S) {α : D → ℝ}
    {c : (K →+* ℂ) → ℝ} {B : ℝ} (ha : P.ExtendedRuns Z V κ α c B) (δ : D → ℝ) :
    net Z v₀ hk V P δ ≤ chargeAt P Z v₀ V α c B κ δ := by
  let _ : Cone.Costs := Cone.costs
  let _ : Bose := bose
  let _ : UnivBose := univBose
  let _ : Profiles := profiles
  let _ : Degree.PenaltyTheory := Degree.penaltyTheory
  have hf : SensorFormula := fun Q => sensorFormula Q
  have h := P.transmit_extended Z V v₀ hs hc hk
    (fun v z => P.cost (Z.coldLab v₀) 0 - P.cost (Z.thermalLab hk z) 0 + P.dues κ v)
    (fun v _ => by
      obtain ⟨M,hm⟩ := (hf P).2 v κ 0
      exact ((Mean.Bdd.const _).sub ⟨M,fun _ => hm _⟩).add (.const _))
    (fun v _ _ he => P.extended_difference Z hf hs v₀ v hk he) ha
  simp only [Mean.add,Mean.sub,Mean.const,mul_add,sum_add_distrib] at h
  unfold net chargeAt raiseBy
  linarith only [h]
end Goldbach.Arithmetic.Cascade
end

/-!
# 分母的加权乘积公式

乘积公式的有限支撑消元沿用 GBSystem 的证明。
保留每个嵌入的单独读数，供末步和折扣同时消去。
-/
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Real Finset OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators
variable {K X J D : Type} [Field K] [NumberField K]
  {A : Env X} {N : ℕ} [Fintype D] (P : Mux K A J D N)

def dueAt (κ : ℝ) (σ : K →+* ℂ) :=
  ∑ i, P.weight i * (κ * log ‖σ (P.win i).d‖)

private lemma denominator_sum (x : K) {V : Finset (FinPlace K)}
    (hV : ∀ v : FinPlace K, v ∉ V → v.abv x = 1) :
    ∑ v ∈ V, v.place.weight * -log (v.abv x) = 𝔼 σ : K →+* ℂ, log ‖σ x‖ := by
  have h := Place.hasFiniteSupport_log x
  suffices hv : ∑ᶠ v : FinPlace K, v.place.weight * log (v.abv x) =
      -(𝔼 σ : K →+* ℂ, log ‖σ x‖) by
    rw [finsum_eq_sum_of_support_subset _ (s := V) (by
      intro v hv
      by_contra hv'
      exact hv (by simp [hV v hv']))] at hv
    simp only [mul_neg,Finset.sum_neg_distrib,hv,neg_neg]
  apply eq_neg_of_add_eq_zero_right
  have he : (𝔼 σ : K →+* ℂ, log ‖σ x‖) =
      ∑ᶠ v : Place K, (if v.base = none then v.weight * log (v.abv x) else 0) :=
    Emb.expect_place none (fun v ↦ log (v.abv x))
  rw [he, Place.finsum_split]
  · have hp := Place.product_formula x
    rw [Place.finsum_split] at hp
    · simpa using hp
    · exact h.mul_right Place.weight
  · exact (Place.finite_base K none).subset (fun v hv ↦ Classical.byContradiction fun hn ↦ hv (ite_eq_right hn))

theorem dues_total {V : Finset (FinPlace K)} (hc : P.Covered V) (κ : ℝ) :
    ∑ v ∈ V, v.place.weight * P.dues κ v = 𝔼 σ, P.dueAt κ σ := by
  simp only [dues,dueAt,Finset.mul_sum,expect_sum_comm,← mul_expect]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← denominator_sum ((P.win i).d : K) (V := V) (hc i)]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace Goldbach.Arithmetic.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith WindowPrice Cone Gauss Finset
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
  [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (P : Mux K A J D N)
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]
  {e : K →+* F} {S : Gauss.PriceSystem e} (Z : Zoom S)
  (v₀ : FinPlace K) {κ : ℝ} (hk : 0 < κ) (V : Finset (FinPlace K))
  {H : ColdPrice F}

theorem balanced (hs : S.Valid) (hc : JointCore H S) (hv : P.Covered V)
    {α : D → ℝ} {c : (K →+* ℂ) → ℝ} {B : ℝ} (δ : D → ℝ)
    (ha : P.ExtendedRuns Z V κ α
      (fun σ => raiseBy P Z v₀ δ + P.dueAt κ σ - κ*c σ) B) :
    net Z v₀ hk V P δ ≤ κ*(B + P.fine_budget α - (𝔼 σ, c σ)) := by
  have ht := extended_charge P Z v₀ hk V hs hc ha δ
  rw [chargeAt,P.dues_total hv,expect_sub_distrib,expect_add_distrib,
    Fintype.expect_const,← Finset.mul_expect] at ht
  exact ht.trans_eq (by ring)

end Goldbach.Arithmetic.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Proofs for the page and the noise use the reading rules of
SensorPart02, OpenAI/math d8a83e95f2784780115951f4e26343f0de305676,
SHA256 ae4365e5a3a178124fa49d5af96bccaf6d0dc647b9c33689bd43d9876bd8d1a0.
-/

/-!
# 同一读数中分开折扣、信号与噪声

使用零尺度的原梯度。只将有折扣的信号乘上额外的系数。
噪声与尾种子都乘分母，故各处只需原来的顶。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Sensor.Ridge ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith
open World Filter Finset Asymptotic
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  (P : Mux K A J D N) (v : FinPlace K) (δ : D → ℝ)

def marked : Schedule P v 0 := ⟨1,one_pos,δ,0⟩

theorem marked_zero : (P.marked v δ).γ = 0 := P.quiet v

variable {P v δ} {T : ℝ} {M : (P.scene v).ArrayPlan} {q : D → Fin (N+1) → ℝ}

theorem cheaper (hm : M.Ready q T) (i : D) (hd : δ i ≤ 0) (j : Fin N) (r : ℝ) (hr : 0 < r) :
    intake M.G q T i j.castSucc r - (-δ i)/r ≤
      (P.marked v δ).target i j r + ((P.marked v δ).port T i).level j := by
  have h := hm.page i j r hr
  rw [Schedule.target,M.calm i] at h
  change _ ≤ (P.band i j).lid 0 (P.top i j) (δ i + (P.win i).slope v 0) r +
    ((P.scene v).port T i).level j
  have hs : (P.win i).slope v 0 = 0 := by simpa [scene] using M.calm i
  have hn := div_nonpos_of_nonpos_of_nonneg hd hr.le
  rw [hs,add_zero,neg_div,sub_neg_eq_add]
  by_cases hy : r ∈ P.band i j
  · rw [Band.lid_of_mem _ _ _ _ hy,zero_div,add_zero] at h
    rw [Band.lid_of_mem _ _ _ _ hy]
    rcases le_total 0 (P.top i j) with ha|ha
    · rw [max_eq_right ha] at h
      linarith only [h,le_max_right (0 : ℝ) (P.top i j + δ i/r)]
    rw [max_eq_left ha] at h
    linarith only [h,hn,le_max_left (0 : ℝ) (P.top i j + δ i/r)]
  rw [Band.lid_of_notMem _ _ _ _ hy] at h ⊢
  exact (add_le_of_nonpos_right hn).trans h

namespace Schedule.Run
variable {L : ScaledModel v 0} (R : (P.marked v δ).Run T L)
  [Finite X] [Nonempty X] [Fintype D] [Fintype J]
  {W : World L.series} {x : W.Val R.Data}

def rootSignal (u : L.I → L.B) (i : D) (j : Fin N) : R.Tone :=
  fun k x => L.red k (u k.1) * R.sig i k (x.1 (P.page i j)) +
    L.glob k (P.win i).d * R.noise k (x.2 ⟨i,j.castSucc,P.core i⟩)

def lastSeed (i : D) : R.Tone :=
  fun k x => L.glob k (P.win i).d * R.tail i k x

set_option maxHeartbeats 1250000 in
theorem marked_coord (M : ArrayPlan (P.scene v)) (hx : W.Sees R.paid x) (i : D) (j : Fin N) (a : D) :
    W.At (X := fun k => X × Seed (R.b k.1)) (up (((P.scene v).port T i).level j + M.m))
      (fun k w => R.bundle j k (x k w) a) := by
  obtain ⟨hp,hn⟩ := sees_prod.mp hx
  have ht := R.raw_page (R.sees_direct hp).1 a j
  have hu := R.raw_noise hn a j
  have h₁ : ((P.scene v).port T i).level j + M.m ≤ ((P.scene v).port T a).level j := by
    rw [M.common T i a]
    exact add_le_of_nonpos_right M.low
  have h₂ : ((P.scene v).port T i).level j + M.m ≤ ((P.scene v).port T a).level j + P.top a j := by
    rw [M.common T i a]
    exact add_le_add le_rfl (M.underneath a j)
  have h₃ := ht.cool (b := up (((P.scene v).port T i).level j + M.m))
    (fun _ => by simp only [temp_up]; exact h₁)
  have h₄ := hu.cool (b := up (((P.scene v).port T i).level j + M.m))
    (fun _ => by simp only [temp_up]; exact h₂)
  exact h₃.pair h₄

set_option maxHeartbeats 1250000 in
theorem marked_bundle (M : ArrayPlan (P.scene v)) (hx : W.Sees R.paid x) (i : D) (j : Fin N) :
    W.At (up (((P.scene v).port T i).level j + M.m)) (fun k w => R.bundle j k (x k w)) :=
  (at_pi (W := W) (κ := D) (X := fun _ k => X × Seed (R.b k.1))
    (x := fun k w => R.bundle j k (x k w))).mpr (R.marked_coord M hx i j)

variable [Profiles]

theorem marked_correction (hm : M.Ready q T) (hx : W.Sees R.paid x) (i : D) (j : Fin N)
    (c : L.I → L.B) (hc : L.Weak c M.d) (f : ∀ k, R.Bundle k → L.R k)
    (ht : ∀ᶠ k in L.U, (R.env k).Typed (P.win i).cut.I (fun a => f k (R.bundle j k a))) :
    W.Has (L.view (P.win i).cut .id 0 (intake M.G q T i j.castSucc))
      (fun k w => L.red k (c k.1) * f k (R.bundle j k (x k w))) := by
  have hf := (hm.good i j.castSucc).1
  refine hc.scale M.pos hf ?_
  have hr : Radial 0 (fun r => max 0 (intake M.G q T i j.castSucc r - M.d/r)) := by
    have he : (fun r => max 0 (intake M.G q T i j.castSucc r - M.d/r)) =
        listen 0 M.d (intake M.G q T i j.castSucc) := by
      funext r
      simp only [Sensor.listen,zero_add]
    rw [he]
    exact radial_listen le_rfl M.pos.le hf
  refine World.Has.mono ?_ (ScaledModel.view_le_tap hr
    (fun r h => max_le (hm.nonneg i j) (hm.cut i j r h)))
  exact has_tap.mpr ⟨hx.assigns.typed ht,(R.marked_bundle M hx i j).map f⟩

theorem marked_noise (hm : M.Ready q T) (hx : W.Sees R.paid x) (i : D) (j : Fin (N+1)) :
    W.Has (L.view (P.win i).cut .id 0 (intake M.G q T i j))
      (fun k w => R.noise k ((x k w).2 ⟨i,j,P.core i⟩)) := by
  refine R.noise_has (sees_prod.mp hx).2 (M.full i) (hm.good i j).1 ?_
  intro r _
  rcases lt_or_ge r (M.G i).l with hr|hr
  · rw [intake,((M.G i).below (q i) T hr j).2]
    exact R.level_nonneg _
  rw [← (P.marked v δ).spine_level T i j (q i)]
  exact (M.G i).cap (q i) T hr j

theorem given_seed (hm : M.Ready q T) (hx : W.Sees R.paid x) (i : D) (j : Fin (N+1)) :
    W.Has (L.view (P.win i).cut .id 0 (intake M.G q T i j))
      (fun k w => L.glob k (P.win i).d * R.noise k ((x k w).2 ⟨i,j,P.core i⟩)) :=
  ScaledModel.has_view_const_mul (hm.good i j).1 (fun k => L.glob k (P.win i).d)
    (R.marked_noise hm hx i j)

set_option maxHeartbeats 1450000 in
theorem root_has (hm : M.Ready q T) (hx : W.Sees R.paid x) (i : D) (j : Fin N)
    {u : L.I → L.B} (hd : δ i ≤ 0) (hu : L.Weak u (-δ i)) :
    W.Has (L.view (P.win i).cut .id 0 (intake M.G q T i j.castSucc))
      (R.atData x (R.rootSignal u i j)) := by
  have hf := (hm.good i j.castSucc).1
  have hh := (sees_prod.mp hx).1
  have hs := cheaper hm i hd j
  suffices h : W.Has (L.view (P.win i).cut .id 0 (intake M.G q T i j.castSucc))
      (fun k w => L.red k (u k.1) * R.sig i k ((x k w).1 (P.page i j))) from
    h.add (R.given_seed hm hx i j.castSucc)
  rcases hd.eq_or_lt with he|he
  · refine ScaledModel.has_view_const_mul hf (fun k => L.red k (u k.1)) (R.direct_has hh hf ?_)
    intro r hr
    simpa only [he,neg_zero,zero_div,sub_zero] using hs r hr
  have hp := neg_pos.mpr he
  refine hu.scale hp hf (R.direct_has hh ?_ (fun r hr => max_le ?_ (hs r hr)))
  · have hlisten : (fun r => max 0 (intake M.G q T i j.castSucc r - -δ i / r)) =
        Sensor.listen 0 (-δ i) (intake M.G q T i j.castSucc) := by
      funext r
      rw [Sensor.listen,zero_add]
    rw [hlisten]
    exact radial_listen le_rfl hp.le hf
  · exact add_nonneg ((Band.window_lid ..).toRadial.le hr) ((R.ok.port i).level j)

structure Act (M : ArrayPlan (P.scene v)) (q : D → Fin (N+1) → ℝ) where
  y : D → Fin (N+1) → R.Tone
  typed : ∀ i j, ∀ᶠ k in L.U, (R.env k).Typed (P.win i).cut.I (y i j k)
  u : D → L.I → L.B
  cut : ∀ i, δ i ≤ 0
  weak : ∀ i, L.Weak (u i) (-δ i)
  c : D → Fin N → L.I → L.B
  f : D → Fin N → ∀ k, R.Bundle k → L.R k
  move : D → Fin N → D → L.I → L.B
  local_price : ∀ i j, L.Weak (c i j) M.d
  typed_f : ∀ i j, ∀ᶠ k in L.U,
    (R.env k).Typed (P.win i).cut.I (fun a => f i j k (R.bundle j k a))
  toll : ∀ i j a, move i j a ≠ 0 → (P.win a).cut = (P.win i).cut ∧
    ∃ d : ℝ, 0 < d ∧ L.Weak (move i j a) d ∧
      (M.G i).tariff (M.G a) (q i) (q a) T j ≤ d
  end_eq : ∀ i, ∀ᶠ k in L.U, y i (Fin.last N) k = R.lastSeed i k
  step_eq : ∀ i (j : Fin N), ∀ᶠ k in L.U,
    y i j.castSucc k = R.rootSignal (u i) i j k + R.bump j (c i j) (f i j) k +
      R.combine (move i j) (fun a => y a j.succ) k

namespace Act
variable {R} (H : R.Act M q)

def list (g : D → Fin (N+1) → ℝ → ℝ) (j : Fin (N+1)) :=
  layer (L := L) R.env (fun i => (P.win i).cut) H.y g j

theorem read_list {g : D → Fin (N+1) → ℝ → ℝ} {j : Fin (N+1)} :
    W.Sees (H.list g j) x ↔ W.Assigns R.env x ∧ ∀ i,
      W.Has (L.view (P.win i).cut .id 0 (g i j)) (R.atData x (H.y i j)) := by
  rw [list,layer,sees_finset_sup]
  refine and_congr_right fun a => ?_
  simp only [mem_univ,forall_true_left,sees_read (H.typed _ _),a,true_and]
  rfl

theorem terminal (hm : M.Ready q T) :
    H.list (intake M.G q T) (Fin.last N) ≤ R.paid := by
  refine Read.le_iff.mpr fun W x hx => H.read_list.mpr ⟨hx.assigns,fun i => ?_⟩
  refine (R.given_seed hm hx i (Fin.last N)).congr ?_
  filter_upwards [H.end_eq i] with k hk
  change _ = fun w => H.y i (Fin.last N) k (x k w)
  rw [hk]
  rfl

set_option maxHeartbeats 990000 in
theorem descend (hm : M.Ready q T) (j : Fin N) :
    H.list (intake M.G q T) j.castSucc ≤ R.paid ⊔ H.list (Ridge.target M.G q T) j.succ := by
  refine Read.le_iff.mpr fun W x hx => H.read_list.mpr ⟨hx.assigns,fun i => ?_⟩
  obtain ⟨ha,hb⟩ := sees_sup.mp hx
  have hy := (H.read_list.mp hb).2
  have hs := R.root_has hm ha i j (H.cut i) (H.weak i)
  have hc := R.marked_correction hm ha i j _ (H.local_price i j) _ (H.typed_f i j)
  have hu : W.Has (L.view (P.win i).cut .id 0 (intake M.G q T i j.castSucc))
      (R.atData x (R.combine (H.move i j) (fun a => H.y a j.succ))) := by
    rw [combine_eval]
    refine ScaledModel.channel_view (hm.good i j.castSucc).1 _ _
      (fun a => (hm.good a j.succ).2) hy ?_
    intro a he
    obtain ⟨ht,d,hd,hw,hp⟩ := H.toll i j a he
    exact ⟨ht,d,hd,hw,fun r hr => (M.G i).passes (M.G a) (q i) (q a) T (M.sync i a)
      j r hr hd.le hp⟩
  refine ((hs.add hc).add hu).congr ?_
  filter_upwards [H.step_eq i j] with k hk
  funext w
  simp only [Pi.add_apply,atData,hk,bump]

variable [Costs]

theorem price (hm : M.Ready q T) :
    (R.paid ⊔ H.list (Ridge.target M.G q T) 0).UB R.paid
      (∑ i, (M.G i).cost (q i) L T (P.win i).cut) :=
  joint_transfer M.G q T (fun i => (P.win i).cut) H.y R.paid H.typed
    (H.terminal hm) (H.descend hm)

end Act

theorem marked_excess (M : ArrayPlan (P.scene v)) :
    R.excess = ∑ i, toll L (P.win i).cut.J (((P.scene v).spine i).curve 0 T).resid := by
  rw [excess]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (P.core i) (mem_univ _) (fun a _ ha => (ha (M.single i a)).elim)]
  rw [curve,P.marked_zero v δ,(P.marked v δ).path_curve]
  rfl


namespace Act
variable {R} (H : R.Act M q)

def call (i : D) : Read L.series R.env :=
  (L.win (P.win i).cut.I .id 0 (ask0 q (P.scene v) T i)).read (H.y i 0)

def picked : Read L.series R.env := R.base ⊔ univ.sup H.call

structure Lift where
  u : D → L.I → L.B
  inside : D → ∀ k, P.Assign (R.b k) → L.B
  positive : ∀ i, 0 < lead q (P.scene v) T i
  size : ∀ i, ∀ᶠ k in L.u, (L.lab k).av (u i k) = Real.exp (-(lead q (P.scene v) T i / L.b k))
  good : ∀ i, ∀ᶠ k in L.U, (R.env k).Typed (P.win i).cut.I (inside i k.1) ∧
    ∀ x, inside i k.1 x ∈ (L.lab k.1).S k.2
  actual : ∀ i, ∀ᶠ k in L.U, H.y i 0 k = fun x => L.red k (inside i k.1 x)

variable {H} (E : H.Lift)

def Lift.output (i : D) (k : L.I) (x : P.Assign (R.b k)) :=
  E.u i k * E.inside i k x

variable [Bose] [Costs]

theorem Lift.represent (i : D) :
    (H.call i).Realizes (fun k =>
      (Leg.power (L.series.lab k) (E.output i k.1)).atSite (up (height (P.marked v δ).h T))) := by
  rw [call,Probe.read_congr (H.typed i 0) (E.actual i)]
  exact L.realizes_hinge (t := height (P.marked v δ).h T) (E.positive i) (E.size i) (E.good i)



theorem Lift.heard_eq :
    H.picked.cost = outer L.u (LocalModel.U L.B) (R.heard E.output) := by
  have h := R.realizes_base.sup (Read.realizes_finset_sup
    (d := univ) (fun i _ => E.represent i))
  rw [picked,h.cost,heard,outer_mk]
  congr 1
  funext k
  rw [← add_assoc,add_comm (Body.tap ..),PowerPrice.Rig.absorb_tap]
  rfl

include E in
theorem Lift.selected (hm : M.Ready q T) :
    H.picked ≤ R.paid ⊔ H.list (Ridge.target M.G q T) 0 := by
  rw [picked,list,layer]
  refine sup_le_sup R.base_le (Finset.sup_mono_fun fun i _ => ?_)
  have he : L.view (P.win i).cut .id 0 (Ridge.target M.G q T i 0) =
      L.win (P.win i).cut.I .id 0 (Ridge.target M.G q T i 0) := by
    exact (show ∀ p : Cut, p.J = p.I → L.view p .id 0 (Ridge.target M.G q T i 0) =
      L.win p.I .id 0 (Ridge.target M.G q T i 0) from by
        intro p h
        rcases p with ⟨I,J,hIJ⟩
        change J = I at h
        subst J
        exact ScaledModel.view_full) _ (M.full i)
  rw [he]
  refine Probe.read_mono (H.typed i 0)
    (ScaledModel.win_mono (Radial.hinge _ _ (E.positive i)) (hm.good i 0).2 ?_)
  intro r hr
  exact max_le ((hm.good i 0).2.le hr) ((M.G i).full (q i) T r)

set_option maxHeartbeats 1150000 in
theorem Lift.upper (hm : M.Ready q T) (hl : R.live = true)
    {ε : ℝ}
    (hsp : ∑ i, (M.G i).cost (q i) L T (P.win i).cut ≤
      (∑ i, Sensor.toll L (P.win i).cut.J (((P.scene v).spine i).curve 0 T).resid) -
        const L.U ((P.scene v).savings q - ε)) :
    R.heard E.output - P.baseline (P.marked v δ).h T L R.b ≤ const L.u (P.cost L (P.marked v δ).δ - ((P.scene v).savings q - ε)) := by
  have hb := ((Read.cost_mono (E.selected hm)).trans (H.price hm).cost).trans
    (add_le_add le_rfl hsp)
  rw [E.heard_eq,← R.marked_excess M,← add_sub_assoc,R.paid_cost hl] at hb
  rw [← outer_le (v := LocalModel.U L.B),map_sub,outer_const,← R.backing_eq (P.marked_zero v δ),
    sub_le_iff_le_add,map_sub]
  exact hb.trans_eq (by abel)

end Act
end Schedule.Run

open Gauss
variable (P v δ)
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {e : K →+* F}
  {S : Gauss.PriceSystem e} (Z : Zoom S) {T : ℝ}

variable [Fintype D] [Fintype J]

def ticketRun (h : (P.marked v δ).OK T) : (P.marked v δ).Run T (Z.coldLab v) where
  ok := h
  live := true
  b k := Z.b k
  scale := ⟨1,one_pos,fun _ => (one_mul _).symm⟩
  F := F
  e := e
  σ := S.arena.emb
  emb := rfl
  z k i t := ((Z.coldLab v).lab k).lab.scl (P.score 1 T δ 0 i t / Z.b k)
  av k _ _ := ((Z.coldLab v).lab k).lab.av_scl _

variable [Finite X] [Nonempty X] [Profiles] [Bose] [Costs]

set_option maxHeartbeats 2650000 in
theorem lowered_gain (hs : S.Valid) (hf : SensorFormula)
    (M : (P.scene v).ArrayPlan) (κ : ℝ) (ρ : D → Fin (N+1) → ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ (h : (P.marked v δ).OK T)
      (H : (P.ticketRun v δ Z h).Act M (accum κ ρ)) (E : H.Lift),
      (show Asymptotic Z.U from (P.ticketRun v δ Z h).heard E.output) - P.opening_price Z T ≤
        const Z.U (Goldbach.Arithmetic.Cascade.raiseBy P Z v δ - κ*P.rebate ρ + ε) := by
  filter_upwards [P.opening_near Z hf hs v _ (half_pos he),M.ready (accum κ ρ),
    Ridge.together (v := v) (κ := 0) M.G (accum κ ρ) (fun i => (P.win i).cut)
      (half_pos he)] with T ht hm hc
  intro h H E
  have hu : (show Asymptotic Z.U from (P.ticketRun v δ Z h).heard E.output) - P.common Z T v ≤
      const Z.U (P.cost (Z.coldLab v) δ - ((P.scene v).savings (accum κ ρ) - ε/2)) :=
    E.upper hm rfl (hc (Z.coldLab v))
  have hb := sub_le_sub hu ht.lower
  rw [sub_sub_sub_cancel_right,← map_sub,P.savings_eq v κ ρ M] at hb
  unfold Goldbach.Arithmetic.Cascade.raiseBy
  exact hb.trans_eq (congrArg _ (by ring))

end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end FileGBDiscount
