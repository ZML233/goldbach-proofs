import Conjectures.Goldbach.AlreadZetaCompositumC4.Block044
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block047
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block020
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block028
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block037
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block030

section FileGBBridgeWarm
/-!
# 把首行分解放回已有真实历史

新行的输入带倍率恰为一。逐个提取该行输入带上的阶数，
再分别计算抬升和未抬升的储备高度。
-/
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
  (H h d : ℝ)

theorem gross_top (y : Row B) (i : Fin s → Row B) :
    Inputs.gross M u (multiple q ν) 0 (prepend false b) G d (prepend y i) =
      Parallel.topAt (height (board M u (multiple q ν) b G) d) G.U G.t
        (fun z => height (board M u (multiple q ν) b G) d z + G.U) i y := by
  rw [Inputs.gross,height_prepend,Inputs.relief,head]
  rcases y with k|k|k <;> simp [Parallel.topAt,roof,three] <;> ring

theorem mixed_top (y : Row B) (i : Fin s → Row B) :
    height (board M u (multiple q ν) (prepend true b) G) d (prepend y i) =
      Parallel.topAt (height (board M u (multiple q ν) b G) d) G.U G.t
        (height (board M u (multiple q ν) b G) d) i y := by
  rw [height_prepend]
  rcases y with k|k|k <;> simp [Parallel.topAt,roof,three]

variable (Ξ : TestPrice K) (m : ℕ) [NeZero m] (n : ℕ) [NeZero n]

def gross_paid :=
  Ξ.cost (finish M (T.input (prepend o c) hs).c (T.packet (prepend o c) hs H) m h
    (Inputs.gross M u (multiple q ν) 0 (prepend false b) G d))

theorem before_eq :
    T.before_price (prepend o c) hs (prepend false b) G m H h d Ξ =
      (T.gross_paid c b G hs o H h d Ξ m - T.spent (prepend o c) Ξ H hs) / T.size (s+1) -
        (𝔼 i, T.credit (prepend o c) hs m H h i) := rfl

set_option maxRecDepth 6900 in
set_option maxHeartbeats 2700000 in
theorem depot_fee {w : FinPlace K} (hΞ : Ξ.At w (T.input (prepend o c) hs).κ)
    (z : ℝ) (ho : o.coefficient = 2^j) (hρ : 0 < ρ)
    (hh : 0 ≤ h) (he : 3^(a+1)*h ≤ H) (hd : d + (s:ℝ)*G.U ≤ h)
    (hn : m ∣ n)
    (hp : ∀ (L' : ScaledModel w (T.input (prepend o c) hs).κ) [L'.WindowLaws], ∀ i,
      Nonempty (Schedule.Both M G u (multiple q ν) L' (T.input (prepend o c) hs).hk (.full T.Z.sector)
        (height (board M u (multiple q ν) b G) d i) h 2 m n z)) :
    T.gross_paid c b G hs o H h d Ξ m +
        (Fintype.card B*T.paid c b G Ξ n H h d hs.le +
          Fintype.card B*T.paid c b G Ξ n H h d hs.le) ≤
      T.paid (prepend o c) (prepend true b) G Ξ m H h d hs +
        Fintype.card B*T.paid c b G Ξ m H h d hs.le +
        Fintype.card B*T.paid c b G Ξ m H h (d+G.U) hs.le +
          T.size s * (Small.extra K (B ⊕ B)
            (h-(d+Board.center (board M u (multiple q ν) b G))) m n - z) := by
  let _ : Nonempty B := ⟨M.root⟩
  have h₀ := height_limits M u (multiple q ν) b G hρ d
  have ha := Parallel.average_fee M (T.input c hs.le).c (splitAtZero (Row B) s)
    (T.packet (prepend o c) hs H) (T.input (prepend o c) hs).c m h
    (height (board M u (multiple q ν) b G) d) n G u (multiple q ν)
    (T.input (prepend o c) hs).hk z (T.packet c hs.le H)
    (Inputs.gross M u (multiple q ν) 0 (prepend false b) G d)
    (height (board M u (multiple q ν) (prepend true b) G) d) (d+Board.center (board M u (multiple q ν) b G)) hΞ hp
    (by
      intro y i k
      rw [← ho]
      exact T.current_gate c hs o y i k)
    (gross_top b G d) (mixed_top b G d)
    (fun k i => T.old_packet c hs o H i (.inr k))
    (T.front_marks c hs o H h hh he)
    ((G.bot M.root).trans (M.peak u (multiple q ν) G hρ _)) (mean_height _ _)
    (fun i => (h₀ i).2.trans (by simpa only [Fintype.card_fin] using hd)) hn
  rw [up_top b G d,← mul_assoc T.Z.sector.mass,T.site_units] at ha
  exact ha


theorem prefix_credit (hs₀ : s ≤ 2^ν) :
    (𝔼 i, T.credit c hs₀ n H h i) = (𝔼 i, T.credit c hs₀ m H h i) +
      h*(finrank ℚ K*(log n-log m)) := by
  let _ : Nonempty B := ⟨M.root⟩
  simp only [credit,reference,expect_add_distrib,Fintype.expect_const,Plain.slope]
  ring

set_option maxRecDepth 6800 in
set_option maxHeartbeats 1850000 in
theorem difference_fee {w : FinPlace K} (hΞ : Ξ.At w (T.input (prepend o c) hs).κ)
    (z b₀ : ℝ) (ho : o.coefficient = 2^j) (hρ : 0 < ρ)
    (hh : 0 ≤ h) (he : 3^(a+1)*h ≤ H) (hd : d + (s:ℝ)*G.U ≤ h)
    (hn : m ∣ n)
    (hp : ∀ (L' : ScaledModel w (T.input (prepend o c) hs).κ) [L'.WindowLaws], ∀ i,
      Nonempty (Schedule.Both M G u (multiple q ν) L' (T.input (prepend o c) hs).hk (.full T.Z.sector)
        (height (board M u (multiple q ν) b G) d i) h 2 m n z)) :
    z - (Board.scale B*T.measured (prepend o c) (prepend true b) G Ξ m H h d hs -
      Board.scale B*T.before_price (prepend o c) hs (prepend false b) G m H h d Ξ +
      Fintype.card B*G.U*b₀) ≤
      Fintype.card B*(T.measured c b G Ξ m H h (d+G.U) hs.le -
        T.measured c b G Ξ m H h d hs.le - G.U*b₀) +
      2*Fintype.card B*(T.measured c b G Ξ m H h d hs.le - T.measured c b G Ξ n H h d hs.le -
        (d+Board.center (board M u (multiple q ν) b G))*(finrank ℚ K*(log n-log m))) := by
  have h₁ := T.depot_fee c b G hs o H h d Ξ m n hΞ z ho hρ hh he hd hn hp
  rw [Small.extra,Fintype.card_sum,Nat.cast_add] at h₁
  rw [T.before_eq,measured,measured,measured,measured,T.size_step]
  exact Small.split_overlap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M.scale_positive
    (T.size_strict s) (T.prefix_credit c H h m n hs.le) h₁


variable (rates : ∀ p : Nat.Primes, ℝ → Period.LatticeData p)
  (labs : ∀ v : FinPlace K, Prism v.resPrime K) (x : ℝ)
  (S : Finset Nat.Primes) (f t : ℕ)

def warm (w : FinPlace K) (A : Glass.Realization K) (t : ℕ) (d : ℝ) :=
  T.measured c b G (A.posted.W w (T.input (prepend o c) hs).κ)
    (powers (Schedule.base S) f t) H h d hs.le

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2500000 in
theorem warm_overlap (w : FinPlace K) (A : Glass.Realization K) (b₀ : ℝ)
    (ho : o.coefficient = 2^j) (hρ : 0 < ρ)
    (hr : 1 ≤ l) (hQ : ∀ i, ∑ e, multiple q ν i e ≤ l)
    (hJ : (rates w.resPrime x).covers u) (hp : w.resPrime ∈ S)
    (av : Available w (labs w)) (hR : Schedule.priced (ρ := ρ) rates labs x w)
    (hf : l+⌈ρ*G.U⌉₊ ≤ f)
    (hh : 0 ≤ h) (he : 3^(a+1)*h ≤ H) (hd : 0 ≤ d) (hle : d + (s:ℝ)*G.U ≤ h)
    (ha : ((l:ℝ)+↑(1+t*f:ℕ))*ρ ≤ h-(d+(s:ℝ)*G.U)-G.U) :
    let Ξ := A.posted.W w (T.input (prepend o c) hs).κ
    let m := powers (Schedule.base S) f t
    let v₀ := T.warm c b G hs o H h S f w A
    M.assessed rates labs x u (multiple q ν) 2 j G.t w -
        (Board.scale B*T.measured (prepend o c) (prepend true b) G Ξ m H h d hs -
        Board.scale B*T.before_price (prepend o c) hs (prepend false b) G m H h d Ξ +
        Fintype.card B*G.U*b₀) ≤
      Fintype.card B*(v₀ t (d+G.U) - v₀ t d - G.U*b₀) +
        2*Fintype.card B*(v₀ t d - v₀ (1+t) d - (d+Board.center (board M u (multiple q ν) b G))*(finrank ℚ K*((f:ℝ)*log (Schedule.base S)))) := by
  have hk := (T.input (prepend o c) hs).hk
  have hv := A.posted.W_transfer w hk
  have hl : log (powers (Schedule.base S) f (1+t)) - log (powers (Schedule.base S) f t) =
      (f:ℝ)*log (Schedule.base S) := by
    exact Goldbach.Arithmetic.Terminal.Scale.rate (Schedule.base S) f t
  dsimp only
  rw [← hl]
  refine T.difference_fee c b G hs o H h d _
    (powers (Schedule.base S) f t) (powers (Schedule.base S) f (1+t))
    hv _ _ ho hρ hh he hle (Schedule.extend_dvd _ _ _) ?_
  intro L' _ i
  have ⟨h₁,h₂⟩ := height_limits M u (multiple q ν) b G hρ d i
  rw [Fintype.card_fin] at h₂
  refine Schedule.at_average M G u (multiple q ν) rates labs x S f t av hp
    hR hr hQ hJ L' hk _ _ h (hd.trans h₁) (h₂.trans hle) ?_ hf
  exact ha.trans (sub_le_sub_left h₂ h |> fun hv' => sub_le_sub_right hv' _)

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end

/-!
# 把重读旧行的费用转回共同冷表

首列与储备列都使用本次历史的同一倍率。只有相邻模数上的负项
需要控制从温读数切换到冷读数的误差。
-/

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
  (H h d : ℝ)

variable (S : Finset Nat.Primes) (f : ℕ) (w : FinPlace K) (A : Glass.Realization K)

theorem shifted_scale :
    stride (2^ν) * (T.input (prepend o c) hs).κ ≤ (T.input c hs.le).κ := by
  change stride (2^ν) * Station.carrier (slotMap (prepend o c)) T.layout.κ ≤
    Station.carrier (slotMap c) T.layout.κ
  rw [slot_prepend]
  exact Station.carrier_step _ _ hs T.layout.hk

def chill (t : ℕ) (d : ℝ) :=
  T.measured c b G A.posted.C (powers (Schedule.base S) f t) H h d hs.le

set_option maxRecDepth 6800 in
set_option maxHeartbeats 1900000 in
theorem warm_gap (t : ℕ) :
    T.chill c b G hs H h S f A t d - T.warm c b G hs o H h S f w A t d ∈
      Set.Icc 0 ((((2^ν:ℕ):ℝ)^40)⁻¹) := by
  let m := powers (Schedule.base S) f t
  let y := height (board M u (multiple q ν) b G) d
  let F := T.packet c hs.le H
  let κ := (T.input (prepend o c) hs).κ
  have hk : 0 < κ := (T.input (prepend o c) hs).hk
  have he : T.spent c (A.posted.W w κ) H hs.le = T.spent c A.posted.C H hs.le :=
    sum_congr rfl fun i _ => A.posted.taps w hk (T.base_row c hs.le H i).1
  have hp := finish_pure M (T.input c hs.le).c F m h y
    (fun i => (T.base_row c hs.le H i).2)
  have hf := A.posted.pf_single w hk hp
  rw [finish_fee] at hf
  rw [chill,warm,measured,measured,he,sub_sub_sub_cancel_right,
    ← sub_div,sub_sub_sub_cancel_right]
  exact ⟨div_nonneg (sub_nonneg.mpr (A.posted.dom w hk hp)) (T.size_strict s).le,
    reset_fee T.work.fit.min (T.size_strict s) w.place.weight_pos
      (T.work.time.time.place_size w T.work.time.deg) hk (T.shifted_scale c hs o)
      (T.older_fee c hs.le H) hf⟩

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end

namespace Goldbach.Arithmetic.Small

theorem change_columns {a b c x y z u p e k r : ℝ} (hk : 0 ≤ k)
    (h : r ≤ k*(a-b-u) + 2*k*(b-c-p))
    (ha : 0 ≤ x-a) (hb : 0 ≤ y-b) (hc : z-c ≤ e) :
    r ≤ k*(x-y-u) + 2*k*(y-z-p) + 2*k*e := by
  linarith only [h,mul_nonneg hk ha,mul_nonneg hk hb,mul_le_mul_of_nonneg_left hc hk]

end Goldbach.Arithmetic.Small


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
  (H h d : ℝ)
variable (rates : ∀ p : Nat.Primes, ℝ → Period.LatticeData p)
  (labs : ∀ v : FinPlace K, Prism v.resPrime K) (x : ℝ)
  (S : Finset Nat.Primes) (f t : ℕ)

set_option maxRecDepth 7200 in
set_option maxHeartbeats 2300000 in
theorem chilled_overlap (w : FinPlace K) (A : Glass.Realization K) (b₀ : ℝ)
    (ho : o.coefficient = 2^j) (hρ : 0 < ρ)
    (hr : 1 ≤ l) (hQ : ∀ i, ∑ e, multiple q ν i e ≤ l)
    (hJ : (rates w.resPrime x).covers u) (hp : w.resPrime ∈ S)
    (av : Available w (labs w)) (hR : Schedule.priced (ρ := ρ) rates labs x w)
    (hf : l+⌈ρ*G.U⌉₊ ≤ f)
    (hh : 0 ≤ h) (he : 3^(a+1)*h ≤ H) (hd : 0 ≤ d) (hle : d + (s:ℝ)*G.U ≤ h)
    (ha : ((l:ℝ)+↑(1+t*f:ℕ))*ρ ≤ h-(d+(s:ℝ)*G.U)-G.U) :
    let Ξ := A.posted.W w (T.input (prepend o c) hs).κ
    let m := powers (Schedule.base S) f t
    let v₀ := T.chill c b G hs H h S f A
    M.assessed rates labs x u (multiple q ν) 2 j G.t w -
        (Board.scale B*T.measured (prepend o c) (prepend true b) G Ξ m H h d hs -
        Board.scale B*T.before_price (prepend o c) hs (prepend false b) G m H h d Ξ +
        Fintype.card B*G.U*b₀) ≤
      Fintype.card B*(v₀ t (d+G.U) - v₀ t d - G.U*b₀) +
        2*Fintype.card B*(v₀ t d - v₀ (1+t) d - (d+Board.center (board M u (multiple q ν) b G))*(finrank ℚ K*((f:ℝ)*log (Schedule.base S)))) +
        2*Fintype.card B*((((2^ν:ℕ):ℝ)^40)⁻¹) := by
  have hx := T.warm_overlap c b G hs o H h d rates labs x S f t w A b₀
    ho hρ hr hQ hJ hp av hR hf hh he hd hle ha
  exact Small.change_columns (Nat.cast_nonneg _) hx
    (T.warm_gap c b G hs o H h (d+G.U) S f w A t).1
    (T.warm_gap c b G hs o H h d S f w A t).1
    (T.warm_gap c b G hs o H h d S f w A (1+t)).2

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end


/-!
# 两个平移共用一个冷表

同一表的两次移位分别付一次高度误差和两次前缀误差。
-/
noncomputable section
namespace Goldbach.Arithmetic.Moving
open Finset
open scoped Classical BigOperators

theorem two_slides {N m : ℕ} (hN : 0 < N) (v : Cell) (b : ℕ → ℝ)
    (d w p e k δ : ℝ) (hk : 0 ≤ k)
    (h₁ : |table N (move m 0 v) - table N v - m*w*(𝔼 t ∈ range N, b t)| ≤ δ)
    (h₂ : |table N v - table N (move 0 1 v) -
      p*(𝔼 i ∈ range N, (d + (i:ℝ)*w))| ≤ δ)
    (a : Cell)
    (ha : ∀ i < N, ∀ t < N,
      a i t ≤ k*(move m 0 v i t - v i t - m*w*b t) +
        2*k*(v i t - move 0 1 v i t - p*(d+(i:ℝ)*w)) + 2*k*e) :
    table N a ≤ k*(3*δ+2*e) := by
  have hp := nonempty_range_iff.mpr hN.ne'
  refine (mono N ha).trans ?_
  have hb : table N (fun _ t => m*w*b t) = m*w*(𝔼 t ∈ range N, b t) := by
    rw [table,expect_const hp,← mul_expect]
  have hc : table N (fun i _ => p*(d+(i:ℝ)*w)) = p*(𝔼 i ∈ range N, (d+(i:ℝ)*w)) := by
    simp only [table,expect_const hp,← mul_expect]
  rw [add,add,line,line,subtract,subtract,subtract,subtract,hb,hc,constant N hN]
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp h₁).2 hk,
    mul_le_mul_of_nonneg_left (abs_le.mp h₂).2 hk]

end Goldbach.Arithmetic.Moving
end
end FileGBBridgeWarm

section FileGBRecovery
/-!
# 实端点的加权素数和

只利用一次项的有效误差。每一步走至多到下一个整数，新增的整数
只能是右端点。以 t 的负十分之一次幂控制所有步长的误差总和。
-/
noncomputable section
namespace Goldbach.Arithmetic.Harmonic
open NumberField Finset Real Goldbach.Cubic
open Goldbach.Quotient.Window (primeShare)
open scoped Classical

variable {x y C d : ℝ}

def decay (x : ℝ) := x^(-(1/10:ℝ))

theorem pos (hx : 0 < x) : 0 < decay x := Real.rpow_pos_of_pos hx _

theorem anti (hx : 0 < x) (hxy : x ≤ y) : decay y ≤ decay x :=
  Real.rpow_le_rpow_of_nonpos hx hxy (by norm_num)

theorem ratio (hx : 0 < x) :
    x^(9/10:ℝ) / x = decay x := by
  rw [decay,show -(1/10:ℝ) = 9/10-1 by norm_num,Real.rpow_sub_one hx.ne']

theorem toll (hx : 0 < x) (hy : 0 < y) :
    x^(9/10:ℝ) * (1/x - 1/y) ≤ 10*(decay x - decay y) := by
  let r := (x/y)^(1/10:ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hx hy) _
  have hp : r^10 = x/y := by
    unfold r
    rw [← Real.rpow_mul_natCast (div_pos hx hy).le,show (1/10:ℝ)*(↑(10:ℕ):ℝ) = 1 by norm_num,
      Real.rpow_one]
  have hq := one_add_mul_le_pow (show -2 ≤ r-1 by linarith) 10
  rw [show 1+(r-1) = r by ring,hp] at hq
  norm_num at hq
  have hr' : decay x * r = decay y := by
    unfold decay r
    rw [Real.div_rpow hx.le hy.le,Real.rpow_neg hx.le,Real.rpow_neg hy.le]
    have ha : 0 < x^(1/10:ℝ) := Real.rpow_pos_of_pos hx _
    field_simp
  have hs : x^(9/10:ℝ)*(1/x-1/y) = decay x*(1-x/y) := by
    rw [← ratio hx]
    field_simp
    <;> ring
  rw [hs,← hr']
  linarith only [mul_le_mul_of_nonneg_left (show 1-x/y ≤ 10*(1-r) by linarith only [hq])
    (pos hx).le]

theorem short_log (hx : 0 < x) (hxy : x ≤ y) (h : y ≤ x+1) :
    |log y-log x - x*(1/x-1/y)| ≤ 1/x-1/y := by
  have hy := hx.trans_le hxy
  have hl := log_le_sub_one_of_pos (div_pos hx hy)
  have hu := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hx.ne' hy.ne'] at hl
  rw [log_div hy.ne' hx.ne'] at hu
  have h₀ : x*(1/x-1/y) = 1-x/y := by field_simp <;> ring
  have h₁ : y/x-1 = y*(1/x-1/y) := by field_simp <;> ring
  have hp := sub_nonneg.mpr (one_div_le_one_div_of_le hx hxy)
  rw [h₁] at hu
  rw [abs_of_nonneg (by linarith only [hl,h₀] : 0 ≤ log y-log x-x*(1/x-1/y))]
  linarith only [hu,mul_le_mul_of_nonneg_right h hp]

variable (f : ℕ → ℝ)

def mass (x : ℝ) := ∑ p ∈ Iic ⌊x⌋₊, f p
def paid (x : ℝ) := ∑ p ∈ Iic ⌊x⌋₊, f p / p

theorem step (hx : 0 ≤ x) (hxy : x ≤ y) (h : y ≤ (⌊x⌋₊:ℝ)+1) :
    paid f y - paid f x = (mass f y - mass f x)/y := by
  have hs : Iic ⌊x⌋₊ ⊆ Iic ⌊y⌋₊ := Iic_subset_Iic.mpr (Nat.floor_mono hxy)
  rw [paid,paid,mass,mass,← sum_sdiff_eq_sub hs,← sum_sdiff_eq_sub hs,Finset.sum_div]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
  have hu : (p:ℝ) ≤ y := (Nat.le_floor_iff (hx.trans hxy)).mp (mem_Iic.mp h₁)
  have hl : ⌊x⌋₊+1 ≤ p := Nat.succ_le_of_lt (lt_of_not_ge fun ht => h₂ (mem_Iic.mpr ht))
  have he := le_antisymm hu (h.trans (by exact_mod_cast hl))
  rw [he]

def rest (d x : ℝ) := paid f x - mass f x / x - d*log x


theorem short (hx : 2 ≤ x) (hxy : x ≤ y) (h : y ≤ (⌊x⌋₊:ℝ)+1)
    (hd : d ∈ Set.Icc (0:ℝ) 1) (hC : 0 ≤ C)
    (hm : |mass f x - d*x| ≤ C*x^(9/10:ℝ)) :
    |rest f d y-rest f d x| ≤ 10*(C+1)*(decay x-decay y) := by
  have hx' : 0 < x := by linarith
  have hy := hx'.trans_le hxy
  have hl := short_log hx' hxy (h.trans (add_le_add (Nat.floor_le hx'.le) le_rfl))
  have hp := sub_nonneg.mpr (one_div_le_one_div_of_le hx' hxy)
  have he : rest f d y-rest f d x = (mass f x-d*x)*(1/x-1/y) -
      d*(log y-log x-x*(1/x-1/y)) := by
    have hs := step f hx'.le hxy h
    unfold rest
    rw [show paid f y = paid f x + (mass f y - mass f x)/y by linarith only [hs]]
    ring
  have h₁ : 1 ≤ x^(9/10:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg hd.1]
  calc
    _ ≤ C*x^(9/10:ℝ)*(1/x-1/y) + 1*(1/x-1/y) :=
      by exact add_le_add (mul_le_mul_of_nonneg_right hm hp) (mul_le_mul hd.2 hl (abs_nonneg _) zero_le_one)
    _ ≤ C*x^(9/10:ℝ)*(1/x-1/y) + x^(9/10:ℝ)*(1/x-1/y) :=
      by exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h₁ hp)
    _ = (C+1)*(x^(9/10:ℝ)*(1/x-1/y)) := by ring
    _ ≤ (C+1)*(10*(decay x-decay y)) := mul_le_mul_of_nonneg_left (toll hx' hy) (by positivity)
    _ = _ := by ring

theorem join_steps (F G : ℝ → ℝ)
    (hs : ∀ x y, 2 ≤ x → x ≤ y → y ≤ (⌊x⌋₊:ℝ)+1 → |F y-F x| ≤ G x-G y)
    (hx : 2 ≤ x) (hxy : x ≤ y) : |F y-F x| ≤ G x-G y := by
  suffices ∀ n : ℕ, ∀ a : ℝ, 2 ≤ a → a ≤ y → ⌊y⌋₊ ≤ ⌊a⌋₊+n →
      |F y-F a| ≤ G a-G y from this ⌊y⌋₊ x hx hxy (Nat.le_add_left ..)
  intro n
  induction n with
  | zero =>
    intro a ha h h₀
    rw [Nat.add_zero] at h₀
    exact hs a y ha h ((Nat.lt_floor_add_one y).le.trans
      (add_le_add (by exact_mod_cast h₀) le_rfl))
  | succ n ih =>
    intro a ha h h₀
    let b := ((⌊a⌋₊+1:ℕ):ℝ)
    have hb : b = (⌊a⌋₊:ℝ)+1 := by simp [b]
    by_cases hy : y ≤ b
    · exact hs a y ha h (hy.trans_eq hb)
    have hab : a ≤ b := (Nat.lt_floor_add_one a).le.trans_eq hb.symm
    have hi : ⌊y⌋₊ ≤ ⌊b⌋₊+n := by
      rw [show ⌊b⌋₊ = ⌊a⌋₊+1 by simp only [b,Nat.floor_natCast]]
      omega
    have hl := hs a b ha hab hb.le
    have hr := ih b (ha.trans hab) (le_of_not_ge hy) hi
    exact (abs_sub_le (F y) (F b) (F a)).trans
      ((add_le_add hr hl).trans_eq (by ring))

theorem effective (hd : d ∈ Set.Icc (0:ℝ) 1) (hC : 0 ≤ C)
    (hm : ∀ t : ℝ, 2 ≤ t → |mass f t-d*t| ≤ C*t^(9/10:ℝ))
    (hx : 2 ≤ x) (hxy : x ≤ y) :
    |paid f y-paid f x - d*log (y/x)| ≤ (12*C+10)*decay x := by
  have hx' : 0 < x := by linarith
  have hy := hx'.trans_le hxy
  have ht := join_steps (rest f d) (fun t => 10*(C+1)*decay t)
    (fun a b ha hb h => by rw [← mul_sub]; exact short f ha hb h hd hC (hm _ ha)) hx hxy
  have draw (t : ℝ) (ha : 2 ≤ t) : |mass f t / t - d| ≤ C*decay t := by
    have hp : 0 < t := by linarith
    rw [show mass f t/t - d = (mass f t-d*t)/t by field_simp <;> ring,abs_div,abs_of_pos hp,
      ← ratio hp,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hm _ ha) hp.le
  have he : paid f y-paid f x-d*log (y/x) =
      rest f d y-rest f d x + ((mass f y/y-d)-(mass f x/x-d)) := by
    rw [log_div hy.ne' hx'.ne']
    unfold rest
    ring
  rw [he]
  have hh := (abs_sub _ _).trans (add_le_add (draw y (hx.trans hxy)) (draw x hx))
  refine (abs_add_le _ _).trans ((add_le_add ht hh).trans ?_)
  have hi := mul_le_mul_of_nonneg_left (anti hx' hxy) hC
  linarith only [hi,mul_nonneg hC (pos hy).le,(pos hy).le]

end Goldbach.Arithmetic.Harmonic
end

noncomputable section
namespace Goldbach.Arithmetic.Harmonic
open NumberField Finset Real Goldbach.Cubic
open Goldbach.Quotient.Window (primeShare)
open scoped Classical

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
  (k : ℕ) (g : Gal(K/ℚ)) {x y : ℝ}

def packet (k : ℕ) (x y : ℝ) :=
  (Iic ⌊y⌋₊).filter fun p : ℕ => p.Prime ∧ k < p ∧ x < (p:ℝ)

def unitShare (p : ℕ) :=
  if p.Prime ∧ k < p then log p * primeShare K g p else 0

def gain (x y : ℝ) :=
  ∑ p ∈ packet k x y, (log p * primeShare K g p) / p

theorem value (z : ℝ) :
    mass (unitShare K k g) z = Primes.theta (primeShare K) k g z := by
  rw [Primes.theta,sum_filter]
  rfl

theorem gain_eq (hx : 0 ≤ x) (hxy : x ≤ y) :
    gain K k g x y = paid (unitShare K k g) y - paid (unitShare K k g) x := by
  have hs : Iic ⌊x⌋₊ ⊆ Iic ⌊y⌋₊ := Iic_subset_Iic.mpr (Nat.floor_mono hxy)
  rw [gain,paid,paid,← sum_sdiff_eq_sub hs]
  have he : packet k x y =
      (Iic ⌊y⌋₊ \ Iic ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ k < p) := by
    ext p
    simp only [packet,mem_filter,mem_sdiff,mem_Iic,Nat.le_floor_iff hx,not_le]
    tauto
  rw [he,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  unfold unitShare
  split <;> simp_all only [zero_div,ite_true,ite_false,not_false_eq_true]

def Accurate (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ g : Gal(K/ℚ), ∀ x y : ℝ, 2 ≤ x → x ≤ y →
    |gain K k g x y - log (y/x) / Fintype.card Gal(K/ℚ)| ≤ C * decay x

theorem accurate : ∃ C, Accurate K k C := by
  obtain ⟨C,hC,hθ⟩ := Primes.uniform_error K k
  have hn : (1:ℝ) ≤ Fintype.card Gal(K/ℚ) := by
    exact_mod_cast (show 1 ≤ Fintype.card Gal(K/ℚ) from Fintype.card_pos)
  let d := 1/(Fintype.card Gal(K/ℚ):ℝ)
  have hd : d ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold d; positivity,(div_le_one (zero_lt_one.trans_le hn)).mpr hn⟩
  refine ⟨12*C+10,by positivity,fun g x y hx hxy => ?_⟩
  rw [gain_eq K k g (by linarith) hxy,
    show log (y/x) / Fintype.card Gal(K/ℚ) = d * log (y/x) by unfold d; ring]
  refine effective _ hd hC (fun t ht => ?_) hx hxy
  rw [value,show d*t = t/Fintype.card Gal(K/ℚ) by unfold d; ring]
  exact hθ g t ht

end Goldbach.Arithmetic.Harmonic
end

/-!
# 旧带与当前带在大素位上的交叠

按实际频率取两个斜窗的交。每个当前频率对应一段左开右闭的素数区间。
旧母带在右端有严格余量，可以完整取到上端素数。
-/
noncomputable section
namespace Goldbach.Arithmetic.Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Quotient.Window
open NumberField Finset Jets NeutralSubstitution Filter Real Profile MeasureTheory
open Substitution
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {κ : ℝ} (hk : 0 < κ) (I D A : Band) (g σ : Gal(K/ℚ)) (v : FinPlace K)

def phase (v : FinPlace K) (κ : ℝ) := κ * log v.resPrime.val

def zoom (v : FinPlace K) (κ : ℝ) := (v.resPrime.val:ℝ) * κ

include hk in
theorem zoom_pos : 0 < zoom v κ := mul_pos (prime_pos _) hk
include hk in
theorem phase_pos : 0 < phase v κ := mul_pos hk (prime_log_pos _)

def common (r : ℝ) :=
  min (A.lid 0 0 (phase v κ) r)
    ((I.scale (zoom v κ) (zoom_pos hk v)).lid 0 0 (phase v κ) r)

def matchAt (r : ℝ) :=
  if frob v * g = σ then common hk I A v r else 0

def credit := ∫ r, matchAt hk I A g σ v r ∂logHaar

theorem common_window : Window 0 (common hk I A v) :=
  (A.window_lid ..).inf ((I.scale _ (zoom_pos hk v)).window_lid ..)

theorem match_window : Window 0 (matchAt hk I A g σ v) := by
  unfold matchAt
  by_cases h : frob v*g = σ
  · simp only [if_pos h]
    exact common_window hk I A v
  simp only [if_neg h]
  exact Window.const _

theorem match_int : Integrable (matchAt hk I A g σ v) logHaar := by
  simpa only [sub_zero] using (match_window hk I A g σ v).logIntegrable

theorem match_low {r : ℝ} (hr : 0 < r) : 0 ≤ matchAt hk I A g σ v r :=
  (match_window hk I A g σ v).le hr

theorem credit_nonneg : 0 ≤ credit hk I A g σ v :=
  integral_nonneg_of_ae (logHaar_ae_pos.mono fun r hr => match_low hk I A g σ v hr)

theorem low (x y : ℝ) (hy : 0 ≤ y) {p : ℕ} :
    p ∈ packet (Local.cutoff K) x y ↔
      p.Prime ∧ Local.cutoff K < p ∧ x < (p:ℝ) ∧ (p:ℝ) ≤ y := by
  rw [packet,mem_filter,mem_Iic,Nat.le_floor_iff hy]
  tauto

def band (k : ℕ) (I D : Band) := packet k (D.lo / I.hi) (D.hi / I.lo)

theorem subpacket {t : ℝ} (ht : t ∈ I) :
    packet (Local.cutoff K) (D.lo/t) (D.hi/t) ⊆ band (Local.cutoff K) I D := by
  intro p hp
  have hx := I.mem_pos ht
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (low (K := K) _ _ (div_pos D.hi_pos hx).le).mp hp
  refine (low _ _ (div_pos D.hi_pos I.pos).le).mpr ⟨h₁,h₂,?_,?_⟩
  · exact (div_le_div_of_nonneg_left D.pos.le hx ht.2.le).trans_lt h₃
  exact h₄.trans (div_le_div_of_nonneg_left D.hi_pos.le I.pos ht.1)

def labelPrice (v : FinPlace K) :=
  if frob v * g = σ then log v.resPrime.val / v.resPrime.val else 0

theorem one (p : ℕ) (hp : p.Prime) (hu : Local.cutoff K < p) :
    ∑ v ∈ pPlaces K p, v.place.weight * labelPrice g σ v =
      log p * primeShare K (Local.target g σ) p / p := by
  let f := fun z : Gal(K/ℚ) => if z = Local.target g σ then log p / p else 0
  have h := Shares.weighted (K := K) ⟨p,hp⟩ (Local.free hu) f (labelPrice g σ)
  have hh : ∀ (v : FinPlace K), v.resPrime = (⟨p,hp⟩ : Nat.Primes) →
      ∀ z, IsArithFrobAt ℤ z v.asIdeal → f z = labelPrice g σ v := by
    intro v hv z hz
    have hv' : v.resPrime.val = p := congrArg Subtype.val hv
    have he := Local.label (Local.free (K := K) (p := v.resPrime.val) (by rwa [hv'])) hz
    simp [f,labelPrice,he,hv',Local.target,eq_mul_inv_iff_mul_eq]
  rw [← h hh]
  simp [f,mul_ite,div_eq_mul_inv]
  <;> ring

theorem total (x y : ℝ) (hy : 0 ≤ y) :
    ∑ v ∈ Period.Book.above K (packet (Local.cutoff K) x y),
      v.place.weight * labelPrice g σ v =
        gain K (Local.cutoff K) (Local.target g σ) x y := by
  rw [Period.Book.fibers,gain]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h₁,h₂,_⟩ := (low (K := K) x y hy).mp hp
  exact one g σ p h₁ h₂

def Wide (D A : Band) (κ : ℝ) := A.lo ≤ κ*D.lo ∧ κ*D.hi < A.hi

theorem point (hw : Wide D A κ) {t : ℝ} (ht : t ∈ I)
    (hp : v.resPrime.val ∈ packet (Local.cutoff K) (D.lo/t) (D.hi/t)) :
    matchAt hk I A g σ v (zoom v κ*t) = labelPrice g σ v / t := by
  have hx := I.mem_pos ht
  obtain ⟨_,_,hl,hh⟩ := (low (K := K) _ _ (div_pos D.hi_pos hx).le).mp hp
  have hv := prime_pos v.resPrime
  have hm : zoom v κ*t ∈ A := by
    rw [zoom,mul_comm (v.resPrime.val:ℝ),mul_assoc]
    exact ⟨hw.1.trans (mul_le_mul_of_nonneg_left ((div_lt_iff₀ hx).mp hl).le hk.le),
      (mul_le_mul_of_nonneg_left ((le_div_iff₀ hx).mp hh) hk.le).trans_lt hw.2⟩
  have hi := (I.mul_mem_scale _ (zoom_pos hk v)).mpr ht
  unfold matchAt labelPrice
  split
  · rw [common,A.lid_of_mem _ _ _ hm,Band.lid_of_mem _ _ _ _ hi,min_self,zero_add,
      max_eq_right (div_nonneg (phase_pos hk v).le (A.mem_pos hm).le)]
    unfold phase zoom
    field_simp
  rw [zero_div]


variable {V : Finset (FinPlace K)} {C : ℝ}

def due (K : Type) [Field K] [NumberField K] (I D : Band) (C : ℝ) :=
  D.len / Fintype.card Gal(K/ℚ) - C * decay (D.lo / I.hi)

theorem census (hC : Accurate K (Local.cutoff K) C)
    (hb : 2 ≤ D.lo/I.hi) {t : ℝ} (ht : t ∈ I) :
    due K I D C ≤ gain K (Local.cutoff K) (Local.target g σ) (D.lo/t) (D.hi/t) := by
  have hx := I.mem_pos ht
  have h₀ := div_le_div_of_nonneg_left D.pos.le hx ht.2.le
  have hh := hC.2 (Local.target g σ) _ _ (hb.trans h₀)
    (div_le_div_of_nonneg_right D.lt.le hx.le)
  rw [div_div_div_cancel_right₀ hx.ne'] at hh
  have he := mul_le_mul_of_nonneg_left (anti (div_pos D.pos I.hi_pos) h₀) hC.1
  unfold due Band.len
  linarith only [(abs_le.mp hh).1,he]

def sampled (t : ℝ) := v.place.weight * matchAt hk I A g σ v (zoom v κ*t)

theorem sampled_low {t : ℝ} (ht : 0 < t) : 0 ≤ sampled hk I A g σ v t :=
  mul_nonneg v.place.weight_pos.le
    (match_low hk I A g σ v (mul_pos (zoom_pos hk v) ht))

theorem sampled_integrable : Integrable (sampled hk I A g σ v) logHaar :=
  ((logHaar_integrable_mul (zoom_pos hk v) _).mpr
    (match_int hk I A g σ v)).const_mul _

theorem sampled_eq :
    ∫ t, sampled hk I A g σ v t ∂logHaar = v.place.weight * credit hk I A g σ v := by
  unfold sampled credit
  rw [integral_const_mul,logHaar_integral_mul (zoom_pos hk v)]

theorem point_total (hC : Accurate K (Local.cutoff K) C)
    (hw : Wide D A κ) (hb : 2 ≤ D.lo/I.hi)
    (hv : Period.Book.above K (band (Local.cutoff K) I D) ⊆ V)
    {t : ℝ} (ht : 0 < t) :
    due K I D C * I.lid 0 0 1 t ≤ ∑ v ∈ V, sampled hk I A g σ v t := by
  by_cases hi : t ∈ I
  · rw [I.lid_of_mem _ _ _ hi,zero_add,max_eq_right (one_div_pos.mpr ht).le,
      ← mul_div_assoc,mul_one]
    have hs : Period.Book.above K (packet (Local.cutoff K) (D.lo/t) (D.hi/t)) ⊆ V := by
      intro v hv'
      exact hv (Period.Book.above_iff.mpr
        (subpacket I D hi (Period.Book.above_iff.mp hv')))
    refine (div_le_div_of_nonneg_right (census I D g σ hC hb hi) ht.le).trans ?_
    rw [← total g σ _ _ (div_pos D.hi_pos ht).le,Finset.sum_div]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun v _ _ =>
      sampled_low hk I A g σ v ht)
    refine le_of_eq (sum_congr rfl fun v h => ?_)
    rw [sampled,point hk I D A g σ v hw hi (Period.Book.above_iff.mp h),mul_div_assoc]
  rw [I.lid_of_notMem _ _ _ hi,mul_zero]
  exact sum_nonneg fun v _ => sampled_low hk I A g σ v ht

theorem collect (hC : Accurate K (Local.cutoff K) C)
    (hw : Wide D A κ) (hb : 2 ≤ D.lo/I.hi)
    (hv : Period.Book.above K (band (Local.cutoff K) I D) ⊆ V) :
    due K I D C * I.width ≤
      ∑ v ∈ V, v.place.weight * credit hk I A g σ v := by
  have hi : Integrable (I.lid 0 0 1) logHaar := by
    simpa only [sub_zero] using (I.window_lid 0 0 1).logIntegrable
  have he : ∫ t, I.lid 0 0 1 t ∂logHaar = I.width := by
    simpa only [sub_zero,mul_zero,zero_add,one_mul] using
      I.integral_lid 0 0 1 (fun r hr => add_nonneg le_rfl (one_div_pos.mpr (I.mem_pos hr)).le)
  have hsum : (∫ t, ∑ v ∈ V, sampled hk I A g σ v t ∂logHaar) =
      ∑ v ∈ V, v.place.weight * credit hk I A g σ v := by
    rw [integral_finsetSum _ (fun v _ => sampled_integrable hk I A g σ v)]
    exact sum_congr rfl fun v _ => sampled_eq hk I A g σ v
  rw [← hsum,← he,← integral_const_mul]
  refine integral_mono_ae (hi.const_mul _) (integrable_finsetSum _
    (fun v _ => sampled_integrable hk I A g σ v)) ?_
  exact logHaar_ae_pos.mono fun _ ht => point_total hk I D A g σ hC hw hb hv ht

end Goldbach.Arithmetic.Harmonic
end

/-!
# 由当前标记实际供给的旧带读数

低斜窗经一次 Frobenius 换位得到。每个旧标记只选择实际共轭吻合
的当前片。同一标签下片段互斥，故它们在旧带上可累加。
-/
noncomputable section
namespace Goldbach.Arithmetic.Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice ProbeCalculus Cone NumberField Finset Jets NeutralSubstitution
open Real Profile MeasureTheory Filter
open scoped Classical BigOperators

variable {K E X : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {κ m : ℝ} (hk : 0 < κ) (I A : Band) {J : Sector}
  (g σ : Gal(K/ℚ)) (v : FinPlace K)

def ask (v : FinPlace K) (I : Band) := log v.resPrime.val / v.resPrime.val / I.lo

theorem outside {r : ℝ} (hr : 0 < r) (hn : r / zoom v κ ∉ I) :
    common hk I A v r = 0 := by
  have he := (A.window_lid 0 0 (phase v κ)).le hr
  rw [common,Band.lid_of_notMem _ _ _ _ (mt (Band.mem_scale _ _ (zoom_pos hk v)).mp hn),
    min_eq_right he]

theorem threshold {r : ℝ} (hr : 0 < r) :
    r * common hk I A v r ≤ phase v κ := by
  refine (mul_le_mul_of_nonneg_left (min_le_left ..) hr.le).trans ?_
  by_cases hi : r ∈ A
  · rw [A.lid_of_mem _ _ _ hi,zero_add,max_eq_right (div_nonneg (phase_pos hk v).le hr.le),
      mul_div_cancel₀ _ hr.ne']
  rw [A.lid_of_notMem _ _ _ hi,mul_zero]
  exact (phase_pos hk v).le

theorem peak {r : ℝ} (hr : 0 < r) : common hk I A v r ≤ ask v I := by
  have ht : phase v κ / (zoom v κ*I.lo) = ask v I := by
    have hp := prime_pos v.resPrime
    have hi := I.pos
    unfold phase zoom ask
    field_simp
  rw [← ht]
  by_cases h : r / zoom v κ ∈ I
  · have hi : zoom v κ * I.lo ≤ r := (le_div_iff₀' (zoom_pos hk v)).mp h.1
    have hx : common hk I A v r ≤ phase v κ / r :=
      (le_div_iff₀' hr).mpr (threshold hk I A v hr)
    exact hx.trans (div_le_div_of_nonneg_left (phase_pos hk v).le
      (mul_pos (zoom_pos hk v) I.pos) hi)
  rw [outside hk I A v hr h]
  exact div_nonneg (phase_pos hk v).le (mul_pos (zoom_pos hk v) I.pos).le

theorem paid_by (hm : 0 ≤ m) (ht : ask v I ≤ m) {r : ℝ} (hr : 0 < r) :
    common hk I A v (v.resPrime.val*r) ≤ (I.scale κ hk).up 0 m r := by
  have hp := prime_pos v.resPrime
  by_cases h : r ∈ I.scale κ hk
  · rw [Band.up_of_mem _ _ _ h,max_eq_right hm]
    exact (peak hk I A v (mul_pos hp hr)).trans ht
  have ha : v.resPrime.val*r / zoom v κ ∉ I := by
    rw [zoom,mul_div_mul_left _ _ hp.ne']
    exact mt (Band.mem_scale _ _ hk).mpr h
  rw [outside hk I A v (mul_pos hp hr) ha,Band.up_of_notMem _ _ _ h]

variable {L : ScaledModel v κ} {W : World L.series}
  {x : W.Val (fun _ => 𝓞 K)}

theorem read_match [Profiles] (hu : v.abv (NumberField.discr K) = 1)
    (hm : 0 ≤ m) (ht : ask v I ≤ m) (ty : W.Typed J (σ • x)) (hz : W.At 0 (σ • x))
    (hx : L.RealizesProfile W (.full J) ((I.scale κ hk).up 0 m) (g • x)) :
    L.RealizesProfile W (.full J) (matchAt hk I A g σ v) (σ • x) := by
  by_cases he : frob v*g = σ
  · have h₁ := common_window hk I A v
    have h₂ := h₁.dilate (prime_pos v.resPrime)
    have ha := hx.mono (Band.window_up ..).toRadial h₂.toRadial
      (fun _ hr => paid_by hk I A v hm ht hr)
    have h := (Jets.jets K).realizesProfile_frob hk hu h₁
      (fun _ hr => threshold hk I A v hr) ha
    rw [← mul_smul,he] at h
    have hmatch : matchAt hk I A g σ v = common hk I A v := by
      funext t
      rw [matchAt,if_pos he]
    rw [hmatch]
    exact h
  exact ScaledModel.RealizesProfile.of_nonpos ty hz (match_window hk I A g σ v).toRadial
    (fun _ _ => by simp [matchAt,he])

variable (s : Finset E) (B : E → Band) (z : E → Gal(K/ℚ))

def Apart (s : Finset E) (B : E → Band) (z : E → Gal(K/ℚ)) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → z i = z j → ∀ t, t ∈ B i → t ∉ B j

def group (r : ℝ) := ∑ i ∈ s, matchAt hk (B i) A (z i) σ v r

theorem group_max (ha : Apart s B z) {i : E} (hi : i ∉ s)
    (he : ∀ j ∈ s, z i = z j → ∀ t, t ∈ B i → t ∉ B j) :
    group hk A σ v (insert i s) B z = fun r =>
      max (matchAt hk (B i) A (z i) σ v r) (group hk A σ v s B z r) := by
  funext r
  rw [group,sum_insert hi]
  by_cases hr : 0 < r
  · have h₁ := match_low hk (B i) A (z i) σ v hr
    by_cases h : matchAt hk (B i) A (z i) σ v r = 0
    · have hp : 0 ≤ group hk A σ v s B z r :=
        sum_nonneg fun j _ => match_low hk (B j) A (z j) σ v hr
      rw [h,zero_add,max_eq_right hp]
      rfl
    have hn : frob v * z i = σ := by
      by_contra hn
      exact h (ite_eq_right hn)
    have hx : r / zoom v κ ∈ B i := by
      by_contra hx
      exact h (by rw [matchAt,if_pos hn,outside hk _ _ _ hr hx])
    have hz : group hk A σ v s B z r = 0 := by
      refine sum_eq_zero fun j hj => ?_
      unfold matchAt
      split
      · next hj' => exact outside hk _ _ _ hr (he j hj (mul_left_cancel (hn.trans hj'.symm)) _ hx)
      rfl
    change _ + group hk A σ v s B z r = _
    rw [hz,add_zero,max_eq_left h₁]
  have off (j : E) : matchAt hk (B j) A (z j) σ v r = 0 := by
    have h₁ : r ∉ A := fun h => hr (A.mem_pos h)
    have h₂ : r ∉ (B j).scale _ (zoom_pos hk v) := fun h => hr (Band.mem_pos _ h)
    simp [matchAt,common,A.lid_of_notMem _ _ _ h₁,Band.lid_of_notMem _ _ _ _ h₂]
  simp [group,off]


theorem incl (hm : 0 ≤ m) (ht : ask v I ≤ m) (r : ℝ) (hr : 0 < r) :
    matchAt hk I A g σ v r ≤ A.lid 0 m 0 r := by
  have hb := (A.window_lid 0 m 0).le hr
  rw [matchAt]
  split
  · by_cases h : r ∈ A
    · rw [A.lid_of_mem _ _ _ h,zero_div,add_zero,max_eq_right hm]
      exact (peak hk I A v hr).trans ht
    apply (min_le_left ..).trans
    rw [A.lid_of_notMem _ _ _ h]
    exact hb
  exact hb

theorem together [Profiles] (ha : Apart s B z) (hu : v.abv (NumberField.discr K) = 1)
    (hm : 0 ≤ m) (ht : ∀ i ∈ s, ask v (B i) ≤ m)
    (ty : W.Typed J (σ • x)) (hz : W.At 0 (σ • x))
    (hx : ∀ i ∈ s, L.RealizesProfile W (.full J) (((B i).scale κ hk).up 0 m) (z i • x)) :
    Window 0 (group hk A σ v s B z) ∧
      (∀ r, 0 < r → group hk A σ v s B z r ≤ A.lid 0 m 0 r) ∧
      L.RealizesProfile W (.full J) (group hk A σ v s B z) (σ • x) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show group hk A σ v ∅ B z = fun _ => 0 by funext r; simp [group]]
    exact ⟨Window.const _,fun _ hr => (A.window_lid ..).le hr,
      .of_nonpos ty hz (Radial.const _) (fun _ _ => le_rfl)⟩
  | @insert i s hi ih =>
    have hb : Apart s B z := fun j hj k hk =>
      ha j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)
    obtain ⟨h₁,h₂,h₃⟩ := ih hb
      (fun j hj => ht j (mem_insert_of_mem hj)) (fun j hj => hx j (mem_insert_of_mem hj))
    rw [group_max hk A σ v s B z hb hi
      (fun j hj => ha i (mem_insert_self ..) j (mem_insert_of_mem hj)
        (fun he => hi (he.symm ▸ hj)))]
    have hi' := mem_insert_self i s
    have hh := match_window hk (B i) A (z i) σ v
    have hr := read_match hk (B i) A (z i) σ v hu hm (ht i hi') ty hz (hx i hi')
    exact ⟨hh.sup h₁,fun r h => max_le (incl hk (B i) A (z i) σ v hm (ht i hi') r h)
      (h₂ r h),hr.sup h₃ hh.toRadial h₁.toRadial⟩

def recovered := ∑ i ∈ s, credit hk (B i) A (z i) σ v

theorem integral_group :
    ∫ r, group hk A σ v s B z r ∂logHaar = recovered hk A σ v s B z := by
  unfold group recovered credit
  exact integral_finsetSum _ (fun i _ => match_int hk (B i) A (z i) σ v)

end Goldbach.Arithmetic.Harmonic
end

noncomputable section
namespace Goldbach.Arithmetic.Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice ProbeCalculus Cone NumberField Finset Jets NeutralSubstitution
open Real Profile MeasureTheory Filter
open scoped Classical BigOperators

variable {K E X : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {κ m : ℝ} (hk : 0 < κ) (I A : Band) {J : Sector}
  (g σ : Gal(K/ℚ)) (v : FinPlace K)

variable {U : Env X} [Finite X] [Nonempty X]
  (L : ScaledModel v κ) [L.WindowLaws] (w : Win K U) (R : Read L.series (fun _ => U))

def profile (f : ℝ → ℝ) : Read L.series (fun _ => U) :=
  (L.view w.cut .id 0 f).read (fun j x => L.glob j (w.x x))

theorem full_fee {f : ℝ → ℝ} (hf : Window 0 f) (hm : 0 ≤ m)
    (h : ∀ r, 0 < r → f r ≤ A.lid 0 m 0 r)
    (he : profile v L w f ≤ R) :
    (w.read L A m 0).UB R (Asymptotic.const L.U
      (w.cut.J.mass * (A.len*m - ∫ r, f r ∂logHaar))) := by
  have hw := A.window_lid 0 m 0
  have hf' : Integrable f logHaar := by simpa only [sub_zero] using hf.logIntegrable
  have hw' : Integrable (A.lid 0 m 0) logHaar := by
    simpa only [sub_zero] using hw.logIntegrable
  have hu := hw'.sub hf'
  have hi : Integrable (fun r => max (A.lid 0 m 0 r - f r) 0) logHaar :=
    hu.sup (integrable_zero ..)
  have heq : ∫ r, max (A.lid 0 m 0 r - f r) 0 ∂logHaar =
      A.len*m - ∫ r, f r ∂logHaar := by
    have h₁ : ∫ r, A.lid 0 m 0 r ∂logHaar = A.len*m := by
      simpa only [sub_zero,zero_mul,add_zero] using
        A.integral_lid 0 m 0 (fun _ _ => by simpa using hm)
    rw [← h₁,← integral_sub hw' hf']
    exact integral_congr_ae (logHaar_ae_pos.mono fun _ hr => max_eq_left (sub_nonneg.mpr (h _ hr)))
  refine Read.UB.mono ?_ le_rfl he
  unfold profile
  refine (Probe.read_ub w.glob_typed _ _).weaken ?_
  rw [L.view_defect hw.toRadial hf.toRadial hi,ScaledModel.Shape.card_id,Nat.cast_one,one_mul,heq]

end Goldbach.Arithmetic.Harmonic
end

/-!
# 同一叶信号的当前标记和历史标记

把历史窗口相对于当前读数的实际费用逐项计入。比较对象可以同时含有
别的测试，当前集合与历史集合均可为空。
-/
noncomputable section
namespace Goldbach.Arithmetic.Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice ProbeCalculus Cone NumberField Finset Jets NeutralSubstitution
open Real Profile MeasureTheory Filter
open scoped Classical BigOperators

variable {K E X : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {κ m : ℝ} (hk : 0 < κ) (I A : Band) {J : Sector}
  (g σ : Gal(K/ℚ)) (v : FinPlace K)

variable (s : Finset E) (B : E → Band) (z : E → Gal(K/ℚ))

theorem regular (ha : Apart s B z) (hm : 0 ≤ m) (ht : ∀ i ∈ s, ask v (B i) ≤ m) :
    Window 0 (group hk A σ v s B z) ∧
      ∀ r, 0 < r → group hk A σ v s B z r ≤ A.lid 0 m 0 r := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show group hk A σ v ∅ B z = fun _ => 0 by funext r; simp [group]]
    exact ⟨Window.const _,fun _ hr => (A.window_lid ..).le hr⟩
  | @insert i s hi ih =>
    have hb : Apart s B z := fun j hj k hl =>
      ha j (mem_insert_of_mem hj) k (mem_insert_of_mem hl)
    obtain ⟨h₁,h₂⟩ := ih hb (fun j hj => ht j (mem_insert_of_mem hj))
    rw [group_max hk A σ v s B z hb hi
      (fun j hj => ha i (mem_insert_self ..) j (mem_insert_of_mem hj)
        (fun he => hi (he.symm ▸ hj)))]
    exact ⟨(match_window hk (B i) A (z i) σ v).sup h₁,
      fun r h => max_le (incl hk (B i) A (z i) σ v hm (ht i (mem_insert_self ..)) r h)
        (h₂ r h)⟩

variable {U : Env X} [Finite X] [Nonempty X] {b : ℕ} {ω : ℝ} {F : Leaf K b}
  (L : ScaledModel v κ) [L.WindowLaws] (R : Read L.series (fun _ => U))
  (u : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (p : Fan.Source U F ω)
  (V : E → Band) (a : E → ℕ)

def tags (u : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) := fun i => (u i).tag

variable [Profiles]

set_option maxHeartbeats 640000 in
theorem from_current (ha : Apart s B (tags u)) (hu : v.abv (NumberField.discr K) = 1)
    (hm : 0 ≤ m) (ht : ∀ i ∈ s, ask v (B i) ≤ m)
    (hv : ∀ i ∈ s, (B i).scale κ hk ≤ V i)
    (hr : ∀ i ∈ s, ∀ j, (Test.win (p.mark u i j) (V i) m).read L ≤ R)
    (e : E) (j : Fin b) :
    profile v L (p.mark u e j) (group hk A (tags u e) v s B (tags u)) ≤ R := by
  refine Read.le_iff.mpr fun W x hx => ?_
  rw [profile,World.sees_read (p.mark u e j).glob_typed]
  refine ⟨hx.assigns,?_⟩
  let y : W.Val (fun _ => 𝓞 K) := fun d w => F.sig (p.letter (x d w)) j
  have ty : W.Typed p.arc (tags u e • y) :=
    hx.assigns.typed (.of_forall fun _ => (p.mark u e j).typed)
  have hz : W.At 0 (tags u e • y) := hx.assigns.zero.map (fun _ => (p.mark u e j).x)
  have source (i : E) (hi : i ∈ s) :
      L.RealizesProfile W (.full p.arc) (((B i).scale κ hk).up 0 m) (tags u i • y) := by
    have hi' := hx.mono (hr i hi j)
    rw [Test.read_win,Win.slope_one (w := p.mark u i j) rfl] at hi'
    have hh := hi'.mono ((p.mark u i j).read_mono_band L (h := m) (s := 0)
      (hv i hi) (fun _ _ => le_rfl))
    have hw := (Win.sees_read (w := p.mark u i j) (L := L) (W := W)
      (D := (B i).scale κ hk) (h := m) (s := 0) (x := x)).mp hh
    rw [Band.lid_zero] at hw
    exact hw.2
  exact (together hk A (tags u e) v (L := L) (x := y) s B (tags u) ha hu hm ht ty hz source).2.2.has

theorem marker_fee (ha : Apart s B (tags u)) (hu : v.abv (NumberField.discr K) = 1)
    (hm : 0 ≤ m) (ht : ∀ i ∈ s, ask v (B i) ≤ m)
    (hv : ∀ i ∈ s, (B i).scale κ hk ≤ V i)
    (hr : ∀ i ∈ s, ∀ j, (Test.win (p.mark u i j) (V i) m).read L ≤ R)
    (e : E) (j : Fin b) :
    ((Test.win (p.mark u e j) A m).read L).UB R (Asymptotic.const L.U
      (ω * (A.len*m - recovered hk A (tags u e) v s B (tags u)))) := by
  obtain ⟨h₁,h₂⟩ := regular hk A (tags u e) v s B (tags u) ha hm ht
  have h := full_fee A v L (p.mark u e j) R h₁ hm h₂
    (from_current hk A v s B L R u p V ha hu hm ht hv hr e j)
  have he : (p.mark u e j).cut.J.mass = ω := p.mass
  rw [integral_group,he] at h
  rw [Test.read_win,Win.slope_one (w := p.mark u e j) rfl]
  exact h

end Goldbach.Arithmetic.Harmonic
end

noncomputable section
namespace Goldbach.Arithmetic.Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice ProbeCalculus Cone NumberField Finset Jets NeutralSubstitution
open Real Profile MeasureTheory Filter
open scoped Classical BigOperators

variable {K E X : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {κ m : ℝ} (hk : 0 < κ) (I A : Band) {J : Sector}
  (g σ : Gal(K/ℚ)) (v : FinPlace K)

variable {U : Env X} [Finite X] [Nonempty X] {b : ℕ} {ω : ℝ} {F : Leaf K b}
  (L : ScaledModel v κ) [L.WindowLaws] (u : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
  (p : Fan.Source U F ω) (B V : E → Band) (a : E → ℕ) (s : Finset E)

def portion (m : ℝ) : Test K U :=
  ∑ e ∈ s, ∑ j, Test.win (p.mark u e j) (V e) m

def seats [Fintype E] (a : E → ℕ) := univ.filter fun e => 0 < a e

def covers (m : ℝ) := ∑ e ∈ s, (V e).len * m

def retained (t : Finset E) := ∑ e ∈ t, recovered hk (V e) (tags u e) v s B (tags u)

theorem portion_fee (hm : 0 ≤ m) :
    ((portion u p V s m).read L).UB ⊥ (Asymptotic.const L.U (ω*b*covers V s m)) := by
  have eq : ω*b*covers V s m = ∑ e ∈ s, ∑ _ : Fin b, ω*((V e).len*m) := by
    unfold covers
    rw [mul_sum]
    exact sum_congr rfl fun e _ => by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
  rw [eq,portion,Test.read_sum,map_sum]
  have entry (e : E) (j : Fin b) :
      ((Test.win (p.mark u e j) (V e) m).read L).UB ⊥
        (Asymptotic.const L.U (ω*((V e).len*m))) := by
    rw [Test.read_win,Win.slope_one (w := p.mark u e j) rfl]
    have he : (p.mark u e j).cut.J.mass = ω := p.mass
    simpa only [he,zero_mul,add_zero] using
      (p.mark u e j).read_ub_bot L (D := V e) hm (le_refl 0)
  have entry' (e : E) :
      ((∑ j, Test.win (p.mark u e j) (V e) m).read L).UB ⊥
        (Asymptotic.const L.U (∑ _ : Fin b, ω*((V e).len*m))) := by
    rw [Test.read_sum,map_sum]
    simpa only [Finset.sup_bot] using
      Read.ub_finset_sup (d := univ) (S := fun _ => ⊥) fun j _ => entry e j
  simpa only [Finset.sup_bot] using
    Read.ub_finset_sup (d := s) (S := fun _ => ⊥) fun e _ => entry' e

theorem portion_le {i : E} (hi : i ∈ s) (j : Fin b) :
    (Test.win (p.mark u i j) (V i) m).read L ≤ (portion u p V s m).read L := by
  rw [portion,Test.read_sum]
  refine Finset.le_sup_of_le hi ?_
  rw [Test.read_sum]
  exact Finset.le_sup (f := fun j => (Test.win (p.mark u i j) (V i) m).read L) (mem_univ j)

variable [Profiles] (t : Finset E)

set_option maxHeartbeats 640000 in
theorem old_fee (ha : Apart s B (tags u)) (hu : v.abv (NumberField.discr K) = 1)
    (hm : 0 ≤ m) (ht : ∀ i ∈ s, ask v (B i) ≤ m)
    (hv : ∀ i ∈ s, (B i).scale κ hk ≤ V i) :
    ((portion u p V t m).read L).UB ((portion u p V s m).read L)
      (Asymptotic.const L.U (ω*b*(covers V t m - retained hk v u B V s t))) := by
  let R := (portion u p V s m).read L
  let D (e : E) := (V e).len*m - recovered hk (V e) (tags u e) v s B (tags u)
  have eq : ω*b*(covers V t m - retained hk v u B V s t) =
      ∑ e ∈ t, ∑ _ : Fin b, ω*D e := by
    rw [covers,retained,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun e _ => by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold D
      ring
  have entry (e : E) (j : Fin b) :
      ((Test.win (p.mark u e j) (V e) m).read L).UB R (Asymptotic.const L.U (ω*D e)) :=
    marker_fee hk (V e) v s B L R u p V ha hu hm ht hv
      (fun _ hi j => portion_le v L u p V s hi j) e j
  have entry' (e : E) :
      ((∑ j, Test.win (p.mark u e j) (V e) m).read L).UB R
        (Asymptotic.const L.U (∑ _ : Fin b, ω*D e)) := by
    rw [Test.read_sum,map_sum]
    exact (Read.ub_finset_sup (d := univ) (S := fun _ => R)
      fun j _ => entry e j).mono le_rfl (Finset.sup_le fun _ _ => le_rfl)
  rw [eq,portion,Test.read_sum,map_sum]
  exact (Read.ub_finset_sup (d := t) (S := fun _ => R)
    fun e _ => entry' e).mono le_rfl (Finset.sup_le fun _ _ => le_rfl)

variable [Fintype E]

theorem sheet_fee (ha : Apart s B (tags u)) (hu : v.abv (NumberField.discr K) = 1)
    (hm : 0 ≤ m) (ht : ∀ i ∈ s, ask v (B i) ≤ m)
    (hv : ∀ i ∈ s, (B i).scale κ hk ≤ V i) (hs : s ⊆ seats a) :
    ((p.sheet u a V m).read L).UB ⊥ (Asymptotic.const L.U
      (ω*b*(Plain.weight a V*m - retained hk v u B V s (seats a \ s)))) := by
  have eq : p.sheet u a V m = portion u p V s m + portion u p V (seats a \ s) m := by
    change portion u p V (seats a) m = _
    unfold portion
    rw [add_comm,Finset.sum_sdiff hs]
  have h := (old_fee hk v L u p B V s (seats a \ s) ha hu hm ht hv).sup_left
    ((portion u p V s m).read L)
  rw [sup_idem] at h
  rw [eq,Test.read_add]
  refine (h.trans (portion_fee v L u p V s hm)).weaken ?_
  rw [← map_add,Asymptotic.const_le]
  have hx : covers V s m + covers V (seats a \ s) m = Plain.weight a V*m := by
    unfold covers
    rw [add_comm,Finset.sum_sdiff hs]
    unfold Plain.weight seats
    rw [sum_mul]
  rw [← hx]
  exact le_of_eq (by ring)

end Goldbach.Arithmetic.Harmonic
end
end FileGBRecovery

section FileGBLarge
/-!
# 分开控制前缀与整数输出

保持实际联合包的环境，前缀按完整模数空间计费，变换后的整数输出
按本身的坐标半径计费。背景逐包原样保留，全部扣减先在未归一层处理。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Module
open Real (log exp)
open scoped Classical BigOperators

variable {K B J Y : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype Y] {I : Sector} {b : ℕ}
  (M : Mixer B) (c : J → ℕ) (F : (J → Row B) → Pack K b I)
  (β : Basis Y ℤ (𝓞 K)) (P : ℕ) [NeZero P] {h t : ℝ}
  (y : (J → Row B) → ℝ) {R : ℝ}
  {v : FinPlace K} {δ : ℝ} (L : ScaledModel v δ)

def integerFee (Y : Type) [Fintype Y] (R t : ℝ) := t * (Fintype.card Y * (R + log 7))

theorem integer_read (D : Pack K b I) (hr : 0 ≤ R) (ht : 0 ≤ t)
    (hx : ∀ z i j, |coord β j (D.out z i)| ≤ exp R) :
    ((Plain.root D t).read L).UB ⊥ (Asymptotic.const L.U (I.mass*b*integerFee Y R t)) := by
  let x : D.X → Fin b → 𝓞 K := fun _ _ => 0
  have hr' : log (↑(1:ℕ):ℝ) ≤ R := by simpa using hr
  have hs := range_bound β (P := 1) one_pos hr' x D.out
    (fun _ _ _ => by simpa only [x,map_zero,abs_zero] using (Real.exp_pos R).le) (by simpa using hx)
  have he : vector β 1 x D.out = D.out := by
    have h₀ : quotient β 1 0 = 0 := by
      apply β.equivFun.injective
      funext j
      simp [quotient]
    funext z i
    rw [vector,reveal,show x z i = 0 from rfl,h₀,zero_add]
  rw [he,Fintype.card_fin,Nat.cast_one,Real.log_one,sub_zero] at hs
  have hu := Read.tap_ub (L := L.series) (up t) 0 (.of_forall fun _ => D.typed)
  simp only [Read.tap_zero,temp_up,temp_zero,sub_zero,max_eq_left ht,Sector.width_const,
    Asymptotic.mk_const] at hu
  rw [Plain.read_root]
  refine hu.weaken (Asymptotic.const_le.mpr ?_)
  refine (mul_le_mul_of_nonneg_left hs (mul_nonneg I.mass_pos.le ht)).trans_eq ?_
  unfold integerFee
  ring

theorem prior_read (D : Pack K b I) (hh : 0 ≤ h) :
    ((Plain.prior D P h).read L).UB ⊥
      (Asymptotic.const L.U (I.mass*b*(h*Plain.slope K P))) := by
  have hu := Fresh.single L.series h (D.typed.post (fun x i => modO P (x i))) hh
  rw [Plain.log_mod] at hu
  rw [Plain.read_prior]
  refine hu.weaken (Asymptotic.const_le.mpr ?_)
  exact le_of_eq (by ring)

variable [Profiles] (Ξ : PriceSystem K)

theorem prior_bound (D : Pack K b I) (hh : 0 ≤ h) :
    Ξ.C.cost (D.base + Plain.prior D P h) ≤
      Ξ.C.cost D.base + I.mass*b*(h*Plain.slope K P) := by
  refine Ξ.C_transfer.cost_le_of_ub fun L => ?_
  rw [Test.read_add]
  simpa only [sup_bot_eq] using (prior_read P L D hh).sup_left (D.base.read L)

theorem row_bound (hr : 0 ≤ R) (ht : 0 ≤ t) (hy : ∀ a, y a ≤ t)
    (hx : ∀ a z i j, |coord β j ((result M c F a).out z i)| ≤ exp R) :
    Ξ.C.cost (∑ a, peakTest M c F y a) ≤
      volume I b (J → Row B) * integerFee Y R t := by
  have hw : volume I b (J → Row B) * integerFee Y R t =
      ∑ _a : J → Row B, I.mass*b*integerFee Y R t := by
    rw [volume,sum_const,card_univ,nsmul_eq_mul]
    ring
  rw [hw,← zero_add (∑ _a : J → Row B, I.mass*b*integerFee Y R t),
    ← Ξ.C_transfer.cost_zero (A := env F)]
  refine Ξ.C_transfer.cost_le_of_ub fun L => ?_
  have hi (a : J → Row B) :
      ((peakTest M c F y a).read L).UB ⊥
        (Asymptotic.const L.U (I.mass*b*integerFee Y R t)) := by
    have hu := integer_read β L (result M c F a) hr ht (hx a)
    refine hu.mono ?_ le_rfl
    rw [peak_read,Plain.read_root]
    refine Read.le_iff.mpr fun W x h => ?_
    exact World.sees_tap.mpr ⟨h.assigns,(World.sees_tap.mp h).2.cool
      (fun _ => by simpa only [temp_up] using hy a)⟩
  rw [Test.read_sum,Test.read_zero,map_sum]
  simpa only [Finset.sup_bot] using
    Read.ub_finset_sup (d := univ) (S := fun _ => ⊥) fun a _ => hi a

theorem skeleton_bound (hh : 0 ≤ h) (hr : 0 ≤ R) (ht : 0 ≤ t) (hy : ∀ a, y a ≤ t)
    (hx : ∀ a z i j, |coord β j ((result M c F a).out z i)| ≤ exp R) :
    Ξ.C.cost (skeleton M c F P h y) ≤
      (∑ a, Ξ.C.cost (F a).base) + volume I b (J → Row B) *
        (h*Plain.slope K P + integerFee Y R t) := by
  unfold skeleton
  refine (Ξ.C_add_le _ _).trans ?_
  rw [group_cost F Ξ.C_transfer]
  refine (add_le_add (sum_le_sum fun i _ => prior_bound P Ξ (F i) hh)
    (row_bound M c F β y Ξ hr ht hy hx)).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,volume]
  ring

end Goldbach.Arithmetic.Terminal.Batch
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Module
open Real (log exp)
open scoped Classical BigOperators

variable {K B J Y : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype Y] {I : Sector} {b : ℕ}
  (M : Mixer B) (c : J → ℕ) (F : (J → Row B) → Pack K b I)
  (β : Basis Y ℤ (𝓞 K)) (P : ℕ) [NeZero P] {h t : ℝ}
  (y : (J → Row B) → ℝ) {R : ℝ}
  {v : FinPlace K} {δ : ℝ} (L : ScaledModel v δ)


theorem normalized_saving {C W B A U m s D X z V : ℝ}
    (hv : 0 < V) (hs : 0 ≤ s)
    (hc : A ≤ B + V * (m + D)) (hu : U ≤ V*(s*(X-m)-z))
    (hw : W ≤ U + (1-s)*C + s*A) :
    z + s*((C-B)/V-X-D) ≤ ((C-B)/V-X) - ((W-B)/V-X) := by
  have he := mul_le_mul_of_nonneg_left hc hs
  field_simp
  linarith only [hu,hw,he]

variable [Profiles] (Ξ : PriceSystem K)

set_option maxHeartbeats 680000 in
theorem rebate_at (v : FinPlace K) {κ : ℝ} (hk : 0 < κ) (hb : 0 < b)
    (hc : ∀ i, (F i).base.Taps)
    (hh : 0 ≤ h) (hr : 0 ≤ R) (ht : 0 ≤ t) (hy : ∀ a, y a ≤ t)
    (hx : ∀ a z i j, |coord β j ((result M c F a).out z i)| ≤ exp R)
    (x : (J → Row B) → ℝ) {s z : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hu : (Ξ.W v κ).cost ((bundle F (fun i => (F i).mark)).scale s) ≤
      volume I b (J → Row B) * (s*((𝔼 i, x i)-h*Plain.slope K P)-z)) :
    z + s*(normalized M c F P h y Ξ.C x - integerFee Y R t) ≤
      normalized M c F P h y Ξ.C x - normalized M c F P h y (Ξ.W v κ) x := by
  let _ : Nonempty B := ⟨M.root⟩
  have hv : 0 < volume I b (J → Row B) :=
    mul_pos (mul_pos I.mass_pos (Nat.cast_pos.mpr hb)) (Nat.cast_pos.mpr Fintype.card_pos)
  have he : (∑ i, (Ξ.W v κ).cost (F i).base) = ∑ i, Ξ.C.cost (F i).base :=
    sum_congr rfl fun i _ => Ξ.taps v hk (hc i)
  have hw := Ξ.recession_add v hk hs (skeleton_taps M c F P h y hc).pure
    (bundle F (fun i => (F i).mark))
  rw [← finish_eq] at hw
  unfold normalized premium
  rw [he]
  exact normalized_saving hv hs.1 (skeleton_bound M c F β P y Ξ hh hr ht hy hx) hu hw

end Goldbach.Arithmetic.Terminal.Batch
end

/-!
# 缩放后的整批标记收费

当前集 f 只按源位置选取，与列数和树的路径无关。每条路径只用实际
打开的当前窗口，历史侧保留所有实际出现的标记。
-/
noncomputable section
namespace Goldbach.Arithmetic.Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice ProbeCalculus Cone NumberField Finset Jets NeutralSubstitution
open Terminal Terminal.Batch Fan Module Board Filter
open Real (log exp)
open scoped Classical BigOperators

variable {K E X : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Fintype E]
  {κ H w m : ℝ} (hk : 0 < κ) (v : FinPlace K)
  (u : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (B V : E → Band) (f : Finset E)
  {I : Sector} {n b : ℕ} {η : ℝ}

def opened (f : Finset E) (a : E → ℕ) := seats a ∩ f

def old (f : Finset E) (a : E → ℕ) := seats a \ opened f a

def saved (a : Path n → E → ℕ) :=
  ∑ j, retained hk v u B V (opened f (a j)) (old f (a j))

structure Eligible (m : ℝ) : Prop where
  apart : Apart f B (tags u)
  unram : v.abv (NumberField.discr K) = 1
  depth : 0 ≤ m
  enough : ∀ e ∈ f, ask v (B e) ≤ m
  covered : ∀ e ∈ f, (B e).scale κ hk ≤ V e

theorem Eligible.restrict {g : Finset E} (h : Eligible hk v u B V f m) (hg : g ⊆ f) :
    Eligible hk v u B V g m :=
  ⟨fun _ hi _ hj => h.apart _ (hg hi) _ (hg hj),h.unram,h.depth,
    fun _ hi => h.enough _ (hg hi),fun _ hi => h.covered _ (hg hi)⟩

variable [Finite X] [Nonempty X] {U : Env X} {F : Leaf K b}
  {ω : ℝ} (p : Path n → Fan.Source U F ω) (a : Path n → E → ℕ)

theorem scale_stack (H w : ℝ) :
    (stack u a p V H).scale w = stack u a p V (w*H) := by
  simp only [stack,Fan.Source.sheet,map_sum,Test.win,Test.scale_run]

variable [Profiles]

theorem stack_price (L : ScaledModel v κ) [L.WindowLaws]
    (h : Eligible hk v u B V f m) :
    ((stack u a p V m).read L).UB ⊥ (Asymptotic.const L.U
      (ω*b*(Plain.bands a V*m - saved hk v u B V f a))) := by
  have hh (j : Path n) :
      (((p j).sheet u (a j) V m).read L).UB ⊥ (Asymptotic.const L.U
        (ω*b*(Plain.weight (a j) V*m - retained hk v u B V (opened f (a j)) (old f (a j))))) := by
    have hj : Eligible hk v u B V (opened f (a j)) m :=
      Eligible.restrict hk v u B V f h Finset.inter_subset_right
    exact sheet_fee hk v L u (p j) B V (a j) (opened f (a j)) hj.apart hj.unram
      hj.depth hj.enough hj.covered (Finset.inter_subset_left)
  rw [Plain.bands,saved,sum_mul,← sum_sub_distrib,mul_sum,map_sum,stack,Test.read_sum]
  simpa only [Finset.sup_bot] using
    Read.ub_finset_sup (d := univ) (S := fun _ => ⊥) fun j _ => hh j

theorem scaled_cost (Ξ : PriceSystem K) (h : Eligible hk v u B V f (w*H)) :
    (Ξ.W v κ).cost ((stack u a p V H).scale w) ≤
      ω*b*(w*(H*Plain.bands a V) - saved hk v u B V f a) := by
  rw [scale_stack,show w*(H*Plain.bands a V) = Plain.bands a V*(w*H) by ring]
  have hx : (Ξ.W v κ).cost (0 : Test K U) = 0 := (Ξ.W_transfer v hk).cost_zero
  rw [← zero_add (ω*b*_),← hx]
  refine (Ξ.W_transfer v hk).cost_le_of_ub fun L => ?_
  rw [Test.read_zero]
  exact stack_price hk v u B V f p a L h

end Goldbach.Arithmetic.Harmonic
end

noncomputable section
namespace Goldbach.Arithmetic.Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice ProbeCalculus Cone NumberField Finset Jets NeutralSubstitution
open Terminal Terminal.Batch Fan Module Board Filter
open Real (log exp)
open scoped Classical BigOperators

variable {K E X : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Fintype E]
  {κ H w m : ℝ} (hk : 0 < κ) (v : FinPlace K)
  (u : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (B V : E → Band) (f : Finset E)
  {I : Sector} {n b : ℕ} {η : ℝ}

variable {D J : Type} [Fintype D] [Fintype J] [DecidableEq J] (M : Mixer D)
  (c : J → ℕ) (P : ℕ) [NeZero P] {h t R : ℝ} (y : (J → Board.Row D) → ℝ)
  (L : (J → Board.Row D) → Leaf K b) (S : (J → Board.Row D) → ℕ → Stage K b)
  (β : Basis (K →+* ℂ) ℤ (𝓞 K)) (C ℓ : ℝ) (T : (J → Board.Row D) → Tree η n I)
  (a : (J → Board.Row D) → Path n → E → ℕ)
  (Ξ : PriceSystem K)

def avgSaved := 𝔼 i, saved hk v u B V f (a i)

variable [Profiles]

set_option maxHeartbeats 940000 in
theorem bundle_cost [Nonempty D] (h₀ : ℝ) (he : Eligible hk v u B V f (w*H)) :
    let F := prepared u L S β C ℓ H T a V
    (Ξ.W v κ).cost ((bundle F (fun i => (F i).mark)).scale w) ≤
      volume I b (J → Board.Row D) * (w*((𝔼 i, reference (K := K) H a P h₀ V i) -
        h₀*Plain.slope K P) - avgSaved hk v u B V f a) := by
  intro F
  let r (i : J → Board.Row D) :=
    w*(H*Plain.bands (a i) V)-saved hk v u B V f (a i)
  have eq : w*((𝔼 i, reference (K := K) H a P h₀ V i) - h₀*Plain.slope K P) -
      avgSaved hk v u B V f a = 𝔼 i, r i := by
    simp only [reference,avgSaved,r,expect_add_distrib,expect_sub_distrib,
      Fintype.expect_const,add_sub_cancel_right,← mul_expect]
  rw [eq,scale_bundle,group_cost F (Ξ.W_transfer v hk),volume,mul_assoc,
    ← Finset.card_univ,Finset.card_mul_expect,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hi : (F i).base.Taps ∧ ∃ z : Path n → Fan.Source (F i).env (L i) (η^2/100),
      (F i).mark = stack u (a i) z V H :=
    Fan.trace (L i) (S i) β (Goldbach.Arithmetic.radius (L i) C ℓ) H ℓ u V (T i) (a i)
  obtain ⟨z,hz⟩ := hi.2
  rw [hz,(T i).mass]
  exact scaled_cost hk v u B V f z (a i) Ξ he

set_option maxRecDepth 5200 in
set_option maxHeartbeats 1550000 in
theorem color_saving (he : Eligible hk v u B V f (w*H))
    (hw : w ∈ Set.Icc (0:ℝ) 1) (hb : 0 < b) (hh : 0 ≤ h)
    (hr : 0 ≤ R) (ht : 0 ≤ t) (hy : ∀ i, y i ≤ t)
    (hx : let F := prepared u L S β C ℓ H T a V
          ∀ i z j k, |coord β k ((result M c F i).out z j)| ≤ exp R) :
    let Φ := fun ξ => color u β C ℓ H P h M c L S T a y ξ V
    avgSaved hk v u B V f a + w*(Φ Ξ.C - integerFee (K →+* ℂ) R t) ≤
      Φ Ξ.C - Φ (Ξ.W v κ) := by
  let _ : Nonempty D := ⟨M.root⟩
  let F := prepared u L S β C ℓ H T a V
  have hc (i : J → Board.Row D) : (F i).base.Taps :=
    (Fan.trace (L i) (S i) β (Goldbach.Arithmetic.radius (L i) C ℓ) H ℓ u V (T i) (a i)).1
  exact rebate_at M c F β P y Ξ v hk hb hc hh hr ht hy hx
    (reference (K := K) H a P h V) hw (bundle_cost hk v u B V f P L S β C ℓ T a Ξ h he)

end Goldbach.Arithmetic.Harmonic
end

/-!
# 大素位处缩放误差的统一显式界

每个素位留存 w 倍的整输出成本。全部参数随同一个试验增长，当前深度
允许达到 r 的七次方量级。沿用整树的实际列宽、整数半径和缺额记录。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open Harmonic
open Real (log exp)
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K] [Fintype B] [Fintype E] [Fintype J]
  {n k l j r i : ℕ} {η C ℓ H h W z ρ x w d : ℝ} {M : Mixer B}

theorem Clock.with_relief (F : Clock r x) {U : ℝ} {N : ℕ} (hj : N ≤ r)
    (hU : 1+U ≤ x) (hu : 0 ≤ U) (hw : w ≤ r) (hi : i < r^6) :
    depth r w i + N*U + 2*U ≤ 4*(r:ℝ)^7 := by
  have ht := F.oneR
  have h₀ : U ≤ (r:ℝ) := by linarith only [hU,F.le]
  have hd : (i:ℝ)*w ≤ (r:ℝ)^7 := by
    have hi' : (i:ℝ) ≤ (r:ℝ)^6 := by exact_mod_cast hi.le
    rw [pow_succ _ 6]
    exact (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg i)).trans
      (mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg _))
  have hn : N*U ≤ (r:ℝ)^7 := by
    have hj' : (N:ℝ) ≤ r := by exact_mod_cast hj
    exact (mul_le_mul hj' h₀ hu (Nat.cast_nonneg _)).trans
      ((sq (r:ℝ)).symm.le.trans (pow_le_pow_right₀ ht (by decide)))
  have ha : 2*U ≤ (r:ℝ)^7 :=
    (mul_le_mul_of_nonneg_left h₀ (by norm_num)).trans
      (by simpa using grow ht (by decide : 1 < 7) 2 (by linarith only [F.minR]))
  unfold depth
  linarith only [hd,hn,ha,pow_le_pow_right₀ ht (by decide : 6 ≤ 7)]

namespace Deep

variable (F : Deep M K E r n k x C ℓ η W z h)
include F

theorem integer_window (hj : Fintype.card J ≤ r) :
    integerFee (K →+* ℂ) (W+excessWidth M J z C ℓ n k) (4*(r:ℝ)^7) +
      2*(r:ℝ)^3 ≤ (r:ℝ)^110 := by
  have hj' : (Fintype.card J:ℝ) ≤ r := by exact_mod_cast hj
  have hp := (payment_le M (n := n) (Nat.cast_nonneg (finrank ℚ K)) F.c0 F.l0
    (hj'.trans F.gain)).trans F.cap
  have h₁ : finrank ℚ K * (excessWidth M J z C ℓ n k + log 7) ≤ x + r*x := by
    calc
      _ = payment M C ℓ n k (Fintype.card J) (finrank ℚ K) +
          (Fintype.card J:ℝ) * (finrank ℚ K*z) := by
        unfold payment excessWidth drift
        ring
      _ ≤ _ := add_le_add hp (mul_le_mul hj' F.axis
        (mul_nonneg (Nat.cast_nonneg _) F.z0) (Nat.cast_nonneg _))
  have h₂ : finrank ℚ K * W ≤ (r:ℝ)^102 :=
    (mul_le_mul F.deg F.hi F.wr (Nat.cast_nonneg _)).trans_eq (pow_succ' _ _).symm
  have h₃ : x ≤ (r:ℝ)^102 :=
    F.time.le.trans (le_self_pow₀ F.time.oneR (by decide : (102:ℕ) ≠ 0))
  have h₄ : r*x ≤ (r:ℝ)^102 :=
    (mul_le_mul_of_nonneg_left F.time.le (Nat.cast_nonneg _)).trans
      ((sq _).symm.le.trans (pow_le_pow_right₀ F.time.oneR (by decide)))
  have ht : finrank ℚ K * (W+excessWidth M J z C ℓ n k + log 7) ≤ 3*(r:ℝ)^102 := by
    linarith only [h₁,h₂,h₃,h₄]
  rw [integerFee,Embeddings.card]
  refine (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity)) le_rfl).trans ?_
  refine le_trans ?_ (grow F.time.oneR (by decide : 109 < 110) 14
    (by linarith only [F.time.rank]))
  have h₅ := pow_le_pow_right₀ F.time.oneR (by decide : 3 ≤ 109)
  linarith only [h₅]

end Deep

end Goldbach.Arithmetic.Terminal.Scale
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open Harmonic
open Real (log exp)
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K] [Fintype B] [Fintype E] [Fintype J]
  {n k l j r i : ℕ} {η C ℓ H h W z ρ x w d : ℝ} {M : Mixer B}
variable [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq J]
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  {A : Inputs u q J n k C ℓ η W z} (o : J) (b : J → Bool)
  {Y : Schedule.Layout M ρ l j (M.notch u q)} {Ξ : PriceSystem K}
  {P : ℕ → ℕ} [∀ t, NeZero (P t)] {a c t : ℕ}
  (F : Deep M K E r n k x C ℓ η W z h)
  (Q : Box A Y Ξ P r a c x H h ((r:ℝ)^6) w)

include F Q

set_option maxHeartbeats 900000 in
theorem Box.start_lower (hi : i < r^6) (ht : t < r^6) :
    -(2*(r:ℝ)^3) ≤ A.tally M (P t) H h (Inputs.gross M u q o b Y (depth r w i)) Ξ.C := by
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
  refine le_trans (b := A.value M b Y Ξ (P t) H h (depth r w i)) ?_ ?_
  · unfold depth at *
    linarith only [hr,(abs_le.mp hh).1]
  · exact premium_mono M A.c (prepared A.V A.R A.S A.β C ℓ H A.T A.activeAt A.grid.mother)
      (P t) h (height (board M u q b Y) (depth r w i)) Ξ.C_transfer
      (fun e => le_add_of_nonneg_right (Inputs.relief_nonneg M u q o e))
      (reference (K := K) H A.activeAt (P t) h A.grid.mother)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2000000 in
theorem Box.reclaim (hi : i < r^6) (ht : t < r^6) (hw : w ≤ r)
    {v : FinPlace K} {α : ℝ} (ha : α ∈ Set.Icc (0:ℝ) 1)
    {D : J × E → Band} {f : Finset (J × E)}
    (he : Eligible A.hk v A.V D A.grid.mother f (α*H)) :
    let Φ := A.tally M (P t) H h (Inputs.gross M u q o b Y (depth r w i))
    avgSaved A.hk v A.V D A.grid.mother f A.activeAt - α*(r:ℝ)^110 ≤
      Φ Ξ.C - Φ (Ξ.W v A.κ) := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  intro Φ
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
  have hh : 0 ≤ h := by
    obtain ⟨h₁,h₂⟩ := Q.range i (lt_of_lt_of_le hi (Nat.le_add_right _ _))
    exact (add_nonneg h₁ (mul_nonneg (Nat.cast_nonneg _) hu)).trans h₂
  have hy (e) : Inputs.gross M u q o b Y (depth r w i) e ≤ 4*(r:ℝ)^7 := by
    refine le_trans ?_ (F.time.with_relief Q.length Q.peak hu hw hi)
    exact (le_add_of_nonneg_right (mul_nonneg (by positivity) Q.base.le)).trans
      (Inputs.gross_bound M u q o b Y _ Q.base e)
  have hm := color_saving A.hk v A.V D A.grid.mother f M A.c (P t)
    (Inputs.gross M u q o b Y (depth r w i)) A.R A.S A.β C ℓ A.T A.activeAt Ξ
    he ha A.hb hh hr (by positivity) hy hx
  have ht₀ : -(2*(r:ℝ)^3) ≤ Φ Ξ.C := Box.start_lower o b F Q hi ht
  have h₀ : -((r:ℝ)^110) ≤ Φ Ξ.C - integerFee (K →+* ℂ) (W+L) (4*(r:ℝ)^7) := by
    unfold L
    linarith only [ht₀,F.integer_window Q.length]
  rw [sub_eq_add_neg,← mul_neg]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₀ ha.1)).trans hm

end Goldbach.Arithmetic.Terminal.Scale
end

/-!
# 各带对的素位并集

按位置对取并，不按试验的行或路径取并。先在一个素位把所有标签相加，
再用统一的调和权误差估计每对带的总费用。历史为空时并集为空。
-/
noncomputable section
namespace Goldbach.Arithmetic.Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic NumberField Finset Jets NeutralSubstitution
open Real Substitution
open scoped Classical BigOperators

variable {K E : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {r : ℕ} {C : ℝ}

theorem union_fee {X : Type} (s : Finset E) (H : E → Finset X) (F : X → ℝ)
    (hf : ∀ x, 0 ≤ F x) :
    ∑ x ∈ s.biUnion H, F x ≤ ∑ i ∈ s, ∑ x ∈ H i, F x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [biUnion_insert,sum_insert hi]
    refine le_trans ?_ (add_le_add le_rfl ih)
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun x _ => hf x)

def tollAt (v : FinPlace K) := log v.resPrime.val / v.resPrime.val

def taxed (v : FinPlace K) := v.place.weight * tollAt v

theorem toll_pos (v : FinPlace K) : 0 < tollAt v :=
  div_pos (prime_log_pos v.resPrime) (prime_pos _)

theorem toll_one (v : FinPlace K) : tollAt v ≤ 1 := by
  rw [tollAt,div_le_iff₀ (prime_pos v.resPrime),one_mul]
  exact (Real.log_le_sub_one_of_pos (prime_pos _)).trans (sub_le_self _ zero_le_one)

theorem taxed_nonneg (v : FinPlace K) : 0 ≤ taxed v :=
  mul_nonneg v.place.weight_pos.le (toll_pos v).le

theorem paid_by_all (v : FinPlace K) :
    ∑ σ : Gal(K/ℚ), v.place.weight * labelPrice 1 σ v = taxed v := by
  simp [labelPrice,taxed,tollAt,mul_ite]

theorem window_sum (hC : Accurate K (Local.cutoff K) C) {x y : ℝ}
    (hx : 2 ≤ x) (hy : x ≤ y) :
    ∑ v ∈ Period.Book.above K (packet (Local.cutoff K) x y), taxed v ≤
      log (y/x) + Fintype.card Gal(K/ℚ) * (C*decay x) := by
  have hy₀ : 0 ≤ y := by linarith
  have hp : (Fintype.card Gal(K/ℚ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [← paid_by_all]
  rw [sum_comm]
  calc
    _ ≤ ∑ _σ : Gal(K/ℚ), (log (y/x) / Fintype.card Gal(K/ℚ) + C*decay x) := by
      refine sum_le_sum fun σ _ => ?_
      rw [total 1 σ _ _ hy₀]
      exact (sub_le_iff_le_add'.mp (abs_le.mp (hC.2 _ x y hx hy)).2)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_add,mul_div_cancel₀ _ hp]

variable (I D : Band)

theorem packet_len :
    log ((D.hi/I.lo)/(D.lo/I.hi)) = D.len + I.len := by
  rw [show (D.hi/I.lo)/(D.lo/I.hi) = D.hi/D.lo*(I.hi/I.lo) by
      have h₁ := I.pos
      have h₂ := D.pos
      have h₃ := I.hi_pos
      field_simp,Real.log_mul (div_pos D.hi_pos D.pos).ne' (div_pos I.hi_pos I.pos).ne']
  rfl

theorem packet_range : D.lo/I.hi ≤ D.hi/I.lo :=
  (div_le_div_of_nonneg_left D.pos.le I.pos I.lt.le).trans
    (div_le_div_of_nonneg_right D.lt.le I.pos.le)

theorem pair_bound (hC : Accurate K (Local.cutoff K) C)
    (h₀ : 2 ≤ D.lo/I.hi) :
    ∑ v ∈ Period.Book.above K (band (Local.cutoff K) I D), taxed v ≤
      D.len + I.len + Fintype.card Gal(K/ℚ) * C := by
  refine (window_sum hC h₀ (packet_range I D)).trans ?_
  rw [packet_len]
  have h₁ : decay (D.lo/I.hi) ≤ 1 :=
    (anti zero_lt_one (show 1 ≤ D.lo/I.hi by linarith)).trans_eq (by simp [decay])
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hC.1 h₁)
    (Nat.cast_nonneg _))

theorem decay_at (hr : (1:ℝ) ≤ r) (hd : (r:ℝ)^500 ≤ D.lo/I.hi) :
    decay (D.lo/I.hi) ≤ ((r:ℝ)^50)⁻¹ := by
  have hp := zero_lt_one.trans_le hr
  refine (anti (by positivity : 0 < (r:ℝ)^500) hd).trans_eq ?_
  rw [decay,Real.rpow_neg (by positivity),← Real.rpow_natCast_mul hp.le,
    show ((500:ℕ):ℝ)*(1/10:ℝ) = ((50:ℕ):ℝ) by norm_num,Real.rpow_natCast]

end Goldbach.Arithmetic.Harmonic
end

noncomputable section
namespace Goldbach.Arithmetic.Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic NumberField Finset Jets NeutralSubstitution
open Real Substitution
open scoped Classical BigOperators

variable {K E : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {r : ℕ} {C : ℝ}

variable [Fintype E] (B : E → Band) (f : Finset E)

def pool (K : Type) [Field K] [NumberField K] :=
  (univ \ f).biUnion fun j => f.biUnion fun i =>
    Period.Book.above K (band (Local.cutoff K) (B i) (B j))

def Far (r : ℕ) : Prop :=
  ∀ j ∉ f, ∀ i ∈ f, (r:ℝ)^500 ≤ (B j).lo/(B i).hi

theorem above_pool {i j : E} (hi : i ∈ f) (hj : j ∉ f) :
    Period.Book.above K (band (Local.cutoff K) (B i) (B j)) ⊆ pool B f K := by
  intro v hv
  exact mem_biUnion.mpr ⟨j,mem_sdiff.mpr ⟨mem_univ _,hj⟩,mem_biUnion.mpr ⟨i,hi,hv⟩⟩

set_option maxRecDepth 4600 in
theorem pool_mem (hf : Far B f r) {v : FinPlace K} (hv : v ∈ pool B f K) :
    (r:ℝ)^500 < v.resPrime.val ∧ v.abv (NumberField.discr K) = 1 := by
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp hv
  obtain ⟨i,hi,hv'⟩ := mem_biUnion.mp h
  obtain ⟨_,hp,hl,_⟩ := (low (K := K) _ _ (div_pos (B j).hi_pos (B i).pos).le).mp
    (Period.Book.above_iff.mp hv')
  refine ⟨(hf j (mem_sdiff.mp hj).2 i hi).trans_lt hl,?_⟩
  rw [← Prism.norm_atPlace_int]
  exact Prism.unit_place v (Local.free hp)

set_option maxRecDepth 4600 in
theorem avoids (hf : Far B f r) {A p T : ℕ} (ha : A ≤ r^500) (ht : T ≤ r^500) :
    Disjoint (pool B f K) (Period.Book.above K (Period.Book.run A p T)) := by
  refine disjoint_left.mpr fun v hv hw => ?_
  have hp : r^500 < v.resPrime.val := by exact_mod_cast (pool_mem B f hf hv).1
  rcases mem_union.mp (Period.Book.above_iff.mp hw) with h|h
  · exact hp.not_ge ((mem_Iic.mp (mem_filter.mp h).1).trans ht)
  exact hp.not_ge ((mem_Iic.mp (mem_filter.mp h).1).trans ha)

theorem pool_total (hC : Accurate K (Local.cutoff K) C) (hr : 2 ≤ (r:ℝ))
    (hc : C ≤ r) (hg : (Fintype.card Gal(K/ℚ):ℝ) ≤ r)
    (he : (Fintype.card E:ℝ) ≤ (r:ℝ)^2) (hs : ∀ i, (B i).len ≤ r)
    (hf : Far B f r) : ∑ v ∈ pool B f K, taxed v ≤ 3*(r:ℝ)^6 := by
  have h₁ : 1 ≤ (r:ℝ) := by linarith
  have h₂ := hr.trans (le_self_pow₀ h₁ (by decide : (500:ℕ) ≠ 0))
  have pair (j : E) (hj : j ∉ f) (i : E) (hi : i ∈ f) :
      ∑ v ∈ Period.Book.above K (band (Local.cutoff K) (B i) (B j)), taxed v ≤
        3*(r:ℝ)^2 := by
    refine (pair_bound _ _ hC (h₂.trans (hf j hj i hi))).trans ?_
    have hn : (Fintype.card Gal(K/ℚ):ℝ)*C ≤ (r:ℝ)^2 :=
      (mul_le_mul hg hc hC.1 (Nat.cast_nonneg _)).trans_eq (sq _).symm
    linarith only [hn,hs i,hs j,le_self_pow₀ h₁ (by decide : (2:ℕ) ≠ 0)]
  have size (s : Finset E) : (s.card:ℝ) ≤ (r:ℝ)^2 :=
    (Nat.cast_le.mpr (card_le_univ s)).trans he
  unfold pool
  refine (union_fee _ _ _ taxed_nonneg).trans ?_
  calc
    _ ≤ ∑ _ ∈ univ \ f, ∑ _ ∈ f, 3*(r:ℝ)^2 := by
      refine sum_le_sum fun j hj => (union_fee _ _ _ taxed_nonneg).trans ?_
      exact sum_le_sum fun i hi => pair j (mem_sdiff.mp hj).2 i hi
    _ ≤ (r:ℝ)^2*((r:ℝ)^2*(3*(r:ℝ)^2)) := by
      rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      exact mul_le_mul (size _) (mul_le_mul_of_nonneg_right (size _) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by ring

end Goldbach.Arithmetic.Harmonic
end

/-!
# 逐叶相对频率与统一的大素位集合

母带首先包含伸展角带，后者再包含没有端点放宽的相对频率。
最后一格的严格余量来自格点位置，叶条数等于一时也保留。
-/
noncomputable section
namespace Goldbach.Arithmetic.Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Arch
open WindowPrice ProbeCalculus Cone NumberField Finset Jets NeutralSubstitution
open Terminal Terminal.Batch Terminal.Scale Terminal.Scale.BatchWidth Fan EqualEdge
open Real (log exp)
open scoped Classical BigOperators

variable {K E : Type} [Field K] [NumberField K] [Fintype E]
  {κ h η : ℝ} (hk : 0 < κ)
  (u : E → Period.Band Gal(K/ℚ)) (n : ℕ) (g : Stretch η)
  (Z : Grid h (windows u g n hk))

def relative (i : E) := (actualBand u i).scale ((2:ℝ)^n)⁻¹ (by positivity)

theorem endpoints (i : E) (hi : (u i).lo < (u i).hi) :
    (relative u n i).lo = ((2:ℝ)^n)⁻¹*(u i).lo ∧
    (relative u n i).hi = ((2:ℝ)^n)⁻¹*(u i).hi := by
  simp [relative,actualBand,hi]

theorem lengths (i : E) (hi : (u i).lo < (u i).hi) :
    (relative u n i).len = log ((u i).hi/(u i).lo) := by
  rw [relative,Band.len_scale,actualBand,dif_pos hi]
  rfl

theorem widths (i : E) (hi : (u i).lo < (u i).hi) :
    (relative u n i).width = (2:ℝ)^n*(1/(u i).lo-1/(u i).hi) := by
  rw [relative,Band.width_scale,div_inv_eq_mul,mul_comm,actualBand,dif_pos hi]
  rfl

theorem relative_le (i : E) :
    (relative u n i).scale κ hk ≤ windows u g n hk i := by
  have h₁ : ((1-η)/2)^n ≤ ((2:ℝ)^n)⁻¹ := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ g.pos_lo.le (by linarith [g.pos]) _
  have h₂ : ((2:ℝ)^n)⁻¹ ≤ ((1+η)/2)^n := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [g.pos]) _
  apply Band.le_iff.mpr
  let I := actualBand u i
  change ((1-η)/2)^n*(κ*I.lo) ≤ κ*(((2:ℝ)^n)⁻¹*I.lo) ∧
    κ*(((2:ℝ)^n)⁻¹*I.hi) ≤ ((1+η)/2)^n*(κ*I.hi)
  rw [mul_left_comm κ,mul_left_comm κ]
  exact ⟨mul_le_mul_of_nonneg_right h₁ (mul_pos hk I.pos).le,
    mul_le_mul_of_nonneg_right h₂ (mul_pos hk I.hi_pos).le⟩

theorem has_slack (i : E) : Wide (relative u n i) (Z.mother i) κ := by
  have ht := Band.le_iff.mp (relative_le hk u n g i)
  exact ⟨(Z.first_lt i).le.trans ht.1,ht.2.trans_lt (Z.last_gt i)⟩

theorem apart_tags (hd : DisjointTags u) (hs : ∀ i, (u i).lo < (u i).hi) (f : Finset E) :
    Apart f (relative u n) (tags u) := by
  intro i _ j _ hne he t hi hj
  rw [relative,Band.mem_scale,actualBand,dif_pos (hs i),Band.mem_iff] at hi
  rw [relative,Band.mem_scale,actualBand,dif_pos (hs j),Band.mem_iff] at hj
  rcases hd i j hne he with h|h
  · exact hi.2.not_ge (h.trans hj.1)
  exact hj.2.not_ge (h.trans hi.1)

variable [IsGalois ℚ K] {r : ℕ} (f : Finset E)

def fraction (r : ℕ) (v : FinPlace K) := (r:ℝ)^2*tollAt v/(r:ℝ)^300

theorem fraction_bounds (hr : (1:ℝ) ≤ r) (v : FinPlace K) :
    fraction r v ∈ Set.Icc (0:ℝ) 1 := by
  have hr' := zero_lt_one.trans_le hr
  refine ⟨div_nonneg (mul_nonneg (by positivity) (toll_pos v).le) (by positivity),
    (div_le_one (by positivity)).mpr ?_⟩
  exact (mul_le_of_le_one_right (by positivity) (toll_one v)).trans
    (pow_le_pow_right₀ hr (by decide))

theorem eligible_on (hr : (1:ℝ) ≤ r) (hd : DisjointTags u)
    (hs : ∀ i, (u i).lo < (u i).hi)
    (hi : ∀ i ∈ f, 1/(relative u n i).lo ≤ (r:ℝ)^2)
    (hf : Far (relative u n) f r)
    {v : FinPlace K} (hv : v ∈ pool (relative u n) f K) :
    Eligible hk v u (relative u n) Z.mother f (fraction r v*(r:ℝ)^300) := by
  have hr' := zero_lt_one.trans_le hr
  rw [fraction,div_mul_cancel₀ _ (by positivity)]
  refine ⟨apart_tags u n hd hs f,(pool_mem _ _ hf hv).2,
    mul_nonneg (by positivity) (toll_pos v).le,?_,
    fun i _ => (relative_le hk u n g i).trans (Z.cover i)⟩
  intro i he
  rw [ask,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using hi i he) (toll_pos v).le

end Goldbach.Arithmetic.Harmonic
end
end FileGBLarge

section FileGBLargePrice
/-!
# 大素位权和与历史交叉主项

每个名义带对只损失一个绝对余项。先按旧标记和当前标记求和，再逐叶
求和，最后取联合包平均。把逐位缩放费与调和余项留作两个独立界。
-/
noncomputable section
namespace Goldbach.Arithmetic.Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Arch
open WindowPrice ProbeCalculus Cone NumberField Finset Jets NeutralSubstitution
open Terminal Terminal.Batch Terminal.Scale Terminal.Scale.BatchWidth Fan EqualEdge
open Real (log exp)
open scoped Classical BigOperators

variable {K E : Type} [Field K] [NumberField K] [Fintype E]
  {κ h η : ℝ} (hk : 0 < κ)
  (u : E → Period.Band Gal(K/ℚ)) (n : ℕ) (g : Stretch η)
  (Z : Grid h (windows u g n hk))
variable [IsGalois ℚ K] (f : Finset E) {r : ℕ}

structure RangeData (r : ℕ) : Prop where
  rank : 120 ≤ (r:ℝ)
  size : (Fintype.card E:ℝ) ≤ (r:ℝ)^2
  paths : (2:ℝ)^n ≤ r
  degree : (Fintype.card Gal(K/ℚ):ℝ) ≤ r
  width : ∀ i ∈ f, 1/(relative u n i).lo ≤ (r:ℝ)^2
  length : ∀ i, (relative u n i).len ≤ r
  separated : Far (relative u n) f r
  positive : ∀ i, (u i).lo < (u i).hi
  disjoint : DisjointTags u

def charge (s : Finset (FinPlace K)) (d : FinPlace K → ℝ) :=
  ∑ v ∈ s, v.place.weight * d v

theorem charge_sum {D : Type} (s : Finset (FinPlace K)) (t : Finset D)
    (a : D → ℝ) (d : D → FinPlace K → ℝ) {L c : ℝ} (hc : 0 ≤ c)
    (ht : (t.card:ℝ) ≤ L) (h : ∀ i ∈ t, a i ≤ charge s (d i) + c) :
    ∑ i ∈ t, a i ≤ charge s (fun v => ∑ i ∈ t, d i v) + L*c := by
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right ht hc)
  apply le_of_eq
  simp only [charge,mul_sum]
  rw [sum_comm]

theorem charge_avg {D : Type} [Fintype D] [Nonempty D]
    (s : Finset (FinPlace K)) (a : D → ℝ) (d : D → FinPlace K → ℝ)
    {c : ℝ} (h : ∀ i, a i ≤ charge s (d i) + c) :
    (𝔼 i, a i) ≤ charge s (fun v => 𝔼 i, d i v) + c := by
  refine (expect_le_expect fun i _ => h i).trans ?_
  rw [expect_add_distrib,Fintype.expect_const]
  apply le_of_eq
  simp only [charge,expect_sum_comm,mul_expect]

def cross (K : Type) [Field K] [NumberField K] (I D : Band) :=
  D.len / Fintype.card Gal(K/ℚ) * I.width

def estimate (a : E → ℕ) :=
  ∑ j ∈ old f a, ∑ i ∈ opened f a, cross K (relative u n i) (relative u n j)

def pairError (r : ℕ) := (r:ℝ) * ((r:ℝ)^50)⁻¹ * (r:ℝ)^2

def pathError (r : ℕ) := (r:ℝ)^2 * ((r:ℝ)^2 * pairError r)

def groupError (r : ℕ) := (r:ℝ) * pathError r

namespace RangeData
variable (A : RangeData u n f r)
include A

theorem two : 2 ≤ (r:ℝ) := by linarith only [A.rank]

theorem count (t : Finset E) : (t.card:ℝ) ≤ (r:ℝ)^2 :=
  (Nat.cast_le.mpr (card_le_univ t)).trans A.size

theorem rational {i : E} (hi : i ∈ f) (j : E) (hj : j ∉ f)
    {C : ℝ} (hC : Accurate K (Substitution.Local.cutoff K) C) (hc : C ≤ r) :
    cross K (relative u n i) (relative u n j) ≤
      charge (pool (relative u n) f K) (credit hk (relative u n i) (Z.mother j) (tags u i)
        (tags u j)) + pairError r := by
  have hr : (1:ℝ) ≤ r := by linarith only [A.rank]
  have hg := A.separated j hj i hi
  have hx := collect hk (relative u n i) (relative u n j) (Z.mother j) (tags u i) (tags u j)
    hC (has_slack hk u n g Z j) (le_trans (by linarith only [A.rank] : 2 ≤ (r:ℝ))
      ((le_self_pow₀ hr (by decide : (500:ℕ) ≠ 0)).trans hg))
    (above_pool (relative u n) f hi hj)
  have hi' := A.width i hi
  have hi'' : (relative u n i).width ≤ (r:ℝ)^2 :=
    (sub_le_self _ (one_div_pos.mpr (relative u n i).hi_pos).le).trans hi'
  have hd := decay_at _ _ hr hg
  have h₀ := pos (div_pos (relative u n j).pos (relative u n i).hi_pos)
  have he := mul_le_mul (mul_le_mul hc hd h₀.le (Nat.cast_nonneg _)) hi''
    (relative u n i).width_pos.le (by positivity)
  unfold cross charge pairError
  unfold due at hx
  linarith only [he,hx]

end RangeData

end Goldbach.Arithmetic.Harmonic
end

noncomputable section
namespace Goldbach.Arithmetic.Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Arch
open WindowPrice ProbeCalculus Cone NumberField Finset Jets NeutralSubstitution
open Terminal Terminal.Batch Terminal.Scale Terminal.Scale.BatchWidth Fan EqualEdge
open Real (log exp)
open scoped Classical BigOperators

variable {K E : Type} [Field K] [NumberField K] [Fintype E]
  {κ h η : ℝ} (hk : 0 < κ)
  (u : E → Period.Band Gal(K/ℚ)) (n : ℕ) (g : Stretch η)
  (Z : Grid h (windows u g n hk))
variable [IsGalois ℚ K] (f : Finset E) {r : ℕ}

variable {D : Type} [Fintype D]

def totalEstimate (a : D → Path n → E → ℕ) := 𝔼 i, ∑ j, estimate u n f (a i j)

def scaleLoss (r : ℕ) := ((r:ℝ)^2/(r:ℝ)^300 * (r:ℝ)^110) * (3*(r:ℝ)^6)

namespace RangeData
variable (A : RangeData u n f r)
  {C : ℝ} (hC : Accurate K (Substitution.Local.cutoff K) C) (hc : C ≤ r)
include A hC hc

theorem one_path (a : E → ℕ) :
    estimate u n f a ≤ charge (pool (relative u n) f K)
      (fun v => retained hk v u (relative u n) Z.mother (opened f a) (old f a)) +
        pathError r := by
  let I := relative u n
  let H := pool I f K
  let priced := fun j v => recovered hk (Z.mother j) (tags u j) v (opened f a) I (tags u)
  have hp : 0 ≤ pairError r := by unfold pairError; positivity
  refine charge_sum H (old f a) (fun j => ∑ i ∈ opened f a, cross K (I i) (I j))
    priced (mul_nonneg (sq_nonneg _) hp) (count u n f A _) ?_
  intro j hj
  have hn : j ∉ f := fun h => (mem_sdiff.mp hj).2
    (mem_inter.mpr ⟨(mem_sdiff.mp hj).1,h⟩)
  exact charge_sum H (opened f a) (fun i => cross K (I i) (I j))
    (fun i => credit hk (I i) (Z.mother j) (tags u i) (tags u j)) hp (count u n f A _)
    (fun _ hi => rational hk u n g Z f A (mem_inter.mp hi).2 j hn hC hc)

theorem paths_total (a : Path n → E → ℕ) :
    ∑ j, estimate u n f (a j) ≤ charge (pool (relative u n) f K)
      (fun v => saved hk v u (relative u n) Z.mother f a) + groupError r := by
  have hp : 0 ≤ pathError r := by unfold pathError pairError; positivity
  have hn : ((univ : Finset (Path n)).card:ℝ) ≤ (r:ℝ) := by
    rw [card_univ,Fan.cardinal,Nat.cast_pow,Nat.cast_ofNat]
    exact A.paths
  exact charge_sum _ univ (fun j => estimate u n f (a j))
    (fun j v => retained hk v u (relative u n) Z.mother (opened f (a j)) (old f (a j)))
    hp hn (fun j _ => one_path hk u n g Z f A hC hc (a j))

theorem total_saved [Nonempty D] (a : D → Path n → E → ℕ) :
    totalEstimate u n f a ≤ charge (pool (relative u n) f K)
      (fun v => 𝔼 i, saved hk v u (relative u n) Z.mother f (a i)) + groupError r :=
  charge_avg _ _ (fun i v => saved hk v u (relative u n) Z.mother f (a i))
    (fun i => paths_total hk u n g Z f A hC hc (a i))

theorem scaled_loss :
    charge (pool (relative u n) f K) (fun v => fraction r v * (r:ℝ)^110) ≤ scaleLoss r := by
  let H := pool (relative u n) f K
  let z := (r:ℝ)^2/(r:ℝ)^300 * (r:ℝ)^110
  have eq : charge H (fun v => fraction r v * (r:ℝ)^110) = z * ∑ v ∈ H, taxed v := by
    rw [charge,mul_sum]
    refine sum_congr rfl fun v _ => ?_
    unfold fraction taxed z
    ring
  rw [eq]
  exact mul_le_mul_of_nonneg_left
    (pool_total _ _ hC (two u n f A) hc A.degree A.size A.length A.separated)
    (by unfold z; positivity)

theorem deduct [Nonempty D] (a : D → Path n → E → ℕ) (d : FinPlace K → ℝ)
    (hd : ∀ v ∈ pool (relative u n) f K,
      (𝔼 i, saved hk v u (relative u n) Z.mother f (a i)) - fraction r v*(r:ℝ)^110 ≤ d v) :
    totalEstimate u n f a ≤ charge (pool (relative u n) f K) d + scaleLoss r + groupError r := by
  refine (total_saved hk u n g Z f A hC hc a).trans (add_le_add ?_ le_rfl)
  refine le_trans ?_ (add_le_add le_rfl (scaled_loss u n f A hC hc))
  rw [charge,charge,charge,← sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (hd v hv)) v.place.weight_pos.le

end RangeData

theorem combined_error (hr : 2 ≤ (r:ℝ)) :
    scaleLoss r + groupError r ≤ ((r:ℝ)^40)⁻¹ := by
  have hp : 0 < (r:ℝ) := by linarith
  have h₁ : 1 ≤ (r:ℝ) := by linarith
  have h₂ : 4 ≤ (r:ℝ)^2 := by nlinarith
  have h₃ : 1 ≤ (r:ℝ)^140 := one_le_pow₀ h₁
  have h₄ : (r:ℝ)^2 * (r:ℝ)^140 ≥ 4*(r:ℝ)^140 :=
    mul_le_mul_of_nonneg_right h₂ (by positivity)
  have ha : 3 + (r:ℝ)^140 ≤ (r:ℝ)^142 := by
    rw [show (142:ℕ) = 2+140 by rfl,pow_add]
    linarith only [h₃,h₄]
  calc
    _ = (3 + (r:ℝ)^140)/(r:ℝ)^182 := by
      unfold scaleLoss groupError pathError pairError
      field_simp
      <;> ring
    _ ≤ (r:ℝ)^142/(r:ℝ)^182 := div_le_div_of_nonneg_right ha (by positivity)
    _ = _ := by field_simp <;> ring

end Goldbach.Arithmetic.Harmonic
end

/-!
# 交叉主项的精确计算

对每条路径，把出现次数为一的当前带倒数宽与历史带对数长分离。
历史每个源位置有固定的对数宽；当前条带的路径和回到原深度。
最后才对行求平均，保留不同位置独立产生的三分之一。
-/
noncomputable section
namespace Goldbach.Arithmetic.Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open WindowPrice ProbeCalculus Cone NumberField Finset Jets NeutralSubstitution
open Terminal Terminal.Batch Fan Board Mixer
open Real (log)
open scoped Classical BigOperators

variable {K B E J : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype E] [Fintype J] [DecidableEq J] [Fintype B]

def positions (E : Type) [Fintype E] (s : Finset J) : Finset (J × E) :=
  univ.filter fun i => i.1 ∈ s

def first (E : Type) [Fintype E] (o : J) := positions E {o}

theorem first_mem {x : J × E} {o : J} : x ∈ first E o ↔ x.1 = o := by
  simp [first,positions]

theorem erased (a : J × E → ℕ) (o : J) :
    old (first E o) a = opened (positions E (univ.erase o)) a := by
  ext x
  simp only [old,opened,mem_sdiff,mem_inter,first_mem,positions,mem_filter,mem_univ,
    true_and,mem_erase]
  tauto

theorem position_sum (a : J × E → ℕ) (ha : ∀ x, a x ≤ 1)
    (s : Finset J) (F : J × E → ℝ) :
    ∑ x ∈ opened (positions E s) a, F x = ∑ j ∈ s, ∑ e, (a (j,e):ℝ) * F (j,e) := by
  have hs : opened (positions E s) a = univ.filter (fun x => x.1 ∈ s ∧ 0 < a x) := by
    ext x
    simp [opened,seats,positions,and_comm]
  rw [hs,sum_filter,Fintype.sum_prod_type]
  have ht : (univ.filter fun i => i ∈ s) = s := by ext i; simp
  conv_rhs => rw [← ht,Finset.sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ s
  · rw [if_pos hj]
    refine sum_congr rfl fun e _ => ?_
    have h : a (j,e) = 0 ∨ a (j,e) = 1 := by have := ha (j,e); omega
    rcases h with h|h <;> simp [h,hj]
  simp [hj]

theorem estimate_split (u : E → Period.Band Gal(K/ℚ)) (n : ℕ) (f : Finset E)
    (a : E → ℕ) :
    estimate u n f a =
      (∑ i ∈ opened f a, (relative u n i).width) *
      ((∑ j ∈ old f a, (relative u n j).len) / Fintype.card Gal(K/ℚ)) := by
  rw [Finset.sum_div,Finset.mul_sum]
  unfold estimate
  exact sum_congr rfl fun j _ => by
    rw [Finset.sum_mul]
    exact sum_congr rfl fun i _ => mul_comm _ _

variable (u : E → Period.Band Gal(K/ℚ))
  (V : J × E → Period.Band Gal(K/ℚ)) (n : ℕ) (o : J)
  (a : J × E → ℕ)

theorem live_eq (hs : ∀ x, (V x).lo < (V x).hi) : live V a = a := by
  funext i
  exact if_pos (hs i)

theorem current_width (hs : ∀ x, (V x).lo < (V x).hi)
    (ho : ∀ e, (V (o,e)).lo = (u e).lo ∧ (V (o,e)).hi = (u e).hi)
    (ha : ∀ x, a x ≤ 1) :
    ∑ i ∈ opened (first E o) a, (relative V n i).width =
      2^n * depth (withOrders u (fun e => a (o,e))) := by
  rw [first,position_sum a ha,sum_singleton,depth,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [widths V n _ (hs _),(ho e).1,(ho e).2]
  simp only [withOrders,Period.Band.depth]
  ring

theorem past_width (hs : ∀ x, (V x).lo < (V x).hi)
    (hv : aligned u V) (ha : ∀ x, a x ≤ 1) :
    ∑ j ∈ old (first E o) a, (relative V n j).len =
      ∑ j ∈ univ.erase o, Period.Family.width (withOrders u (fun e => a (j,e))) := by
  rw [erased,position_sum a ha]
  refine sum_congr rfl fun j _ => ?_
  rw [Period.Family.width]
  exact sum_congr rfl fun e _ => by rw [lengths V n _ (hs _),hv (j,e)] <;> rfl

end Goldbach.Arithmetic.Harmonic
end

noncomputable section
namespace Goldbach.Arithmetic.Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open WindowPrice ProbeCalculus Cone NumberField Finset Jets NeutralSubstitution
open Terminal Terminal.Batch Fan Board Mixer
open Real (log)
open scoped Classical BigOperators

variable {K B E J : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype E] [Fintype J] [DecidableEq J] [Fintype B]

def past (o : J) (z : ℝ) (i : J → Board.Row B) :=
  ∑ j ∈ univ.erase o, gamma z (i j)

theorem past_mean [Nonempty B] (o : J) (z : ℝ) (g : B → ℝ) :
    Board.scale B * (𝔼 i : J → Board.Row B, source_pay g (i o) * past o z i) =
      (∑ b, g b) * Inputs.old_mean J z := by
  have hp : 1 ≤ Fintype.card J := @Fintype.card_pos J _ ⟨o⟩
  have he (j : J) (hj : j ∈ univ.erase o) :
      (𝔼 i : J → Board.Row B, source_pay g (i o)*gamma z (i j)) =
        (𝔼 i : J → Board.Row B, source_pay g (i o))*(z/3) :=
    Board.other_source o g z (mem_erase.mp hj).1
  simp only [past,mul_sum,expect_sum_comm]
  rw [← Finset.mul_sum,Finset.sum_congr rfl he,sum_const,card_erase_of_mem (mem_univ o),card_univ,
    nsmul_eq_mul,Nat.cast_sub hp,Nat.cast_one,Inputs.old_mean,← Board.source_at o g]
  ring

variable {U : Type} [Fintype U] {n k : ℕ} {C ℓ η W z δ : ℝ}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (A : Inputs u q J n k C ℓ η W z)
  (o : J) {R : B → U → E → ℕ}
  (ha : ∀ j, A.assigned j R)
  (hw : ∀ b j, Period.Family.width (withOrders u (R b j)) =
    Fintype.card Gal(K/ℚ)*δ)
  (hs : ∀ x, (A.V x).lo < (A.V x).hi)
  (ho : ∀ e, (A.V (o,e)).lo = (u e).lo ∧ (A.V (o,e)).hi = (u e).hi)

include ha hw

theorem slot_len (i : J → Board.Row B) (x : Path n) (j : J) :
    Period.Family.width (withOrders u (A.local_order j i x)) =
      Fintype.card Gal(K/ℚ) * gamma δ (i j) := by
  rcases he : i j with b|b
  · obtain ⟨π,hπ⟩ := ha j i b he
    rw [hπ]
    exact hw b (π x)
  rw [A.empty_order j he]
  simp [Period.Family.width,withOrders,Period.Band.width]
  <;> cases b <;> simp [gamma,three]

include hs ho

theorem leaf_main (i : J → Board.Row B) (x : Path n) :
    estimate A.V n (first E o) (A.activeAt i x) =
      depth (withOrders u (A.local_order o i x)) * past o (2^n*δ) i := by
  have hi : A.activeAt i x = A.a i x := live_eq A.V _ hs
  rw [hi,estimate_split,current_width u A.V n o _ hs ho (A.ha i x),
    past_width u A.V n o _ hs A.hv (A.ha i x)]
  have hp : (Fintype.card Gal(K/ℚ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hx : (∑ j ∈ univ.erase o,
      Period.Family.width (withOrders u (fun e => A.a i x (j,e)))) =
      Fintype.card Gal(K/ℚ) * past o δ i := by
    rw [past,mul_sum]
    exact sum_congr rfl fun j _ => slot_len A ha hw i x j
  have hδ : past o (2^n*δ) i = 2^n * past o δ i := by
    rw [past,past,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rcases i j with b|b|b <;> simp [gamma,three]
  rw [hx,mul_div_cancel_left₀ _ hp,hδ]
  unfold Inputs.local_order
  ring

theorem recovery [Nonempty B] :
    Board.scale B * totalEstimate A.V n (first E o) A.activeAt =
      depthSum u q * Inputs.old_mean J (2^n*δ) := by
  have row (i : J → Board.Row B) :
      ∑ x, estimate A.V n (first E o) (A.activeAt i x) =
        source_pay (fun b => depth (withOrders u (q b))) (i o) * past o (2^n*δ) i := by
    simp only [leaf_main A o ha hw hs ho,← Finset.sum_mul,A.depth_row]
  simp only [totalEstimate,row]
  exact past_mean o _ _

end Goldbach.Arithmetic.Harmonic
end

/-!
# 在实际试验中生成大素位集合

只使用已选历史的源位置和标签，集合与联合行、路径和时间格无关。
保持小素位表的两个独立截断，包含空历史。
-/
noncomputable section
namespace Goldbach.Arithmetic.Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Arch
open WindowPrice ProbeCalculus Cone NumberField Finset Jets NeutralSubstitution
open Terminal Terminal.Batch Terminal.Scale Terminal.Scale.BatchWidth Fan EqualEdge
open Real (log exp)
open scoped Classical BigOperators

variable {K E : Type} [Field K] [NumberField K] [Fintype E]
  {κ h η : ℝ} (hk : 0 < κ)
  (u : E → Period.Band Gal(K/ℚ)) (n : ℕ) (g : Stretch η)
  (Z : Grid h (windows u g n hk))

theorem relative_far {i j : E}
    (hi : (u i).lo < (u i).hi) (hj : (u j).lo < (u j).hi) {x : ℝ}
    (hh : x*(u i).hi ≤ (u j).lo) :
    x ≤ (relative u n j).lo/(relative u n i).hi := by
  rw [(endpoints u n i hi).2,(endpoints u n j hj).1,
    mul_div_mul_left _ _ (by positivity)]
  exact (le_div_iff₀ ((u i).pos.trans hi)).mpr hh

theorem relative_width {i : E} (hi : (u i).lo < (u i).hi) {r : ℕ}
    (hl : 1/(u i).lo ≤ (r:ℝ)) (hn : (2:ℝ)^n ≤ r) :
    1/(relative u n i).lo ≤ (r:ℝ)^2 := by
  rw [(endpoints u n i hi).1,one_div,mul_inv,inv_inv,← one_div,sq]
  exact mul_le_mul hn hl (one_div_pos.mpr (u i).pos).le (Nat.cast_nonneg _)

end Goldbach.Arithmetic.Harmonic
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open OAI.NumberTheory.Beal.Jets Goldbach.Cubic.Period.LatticeData
open Harmonic Moving
open Real (log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype E] [Fintype U] [LinearOrder Gal(K/ℚ)]
  {D a ν s m l j : ℕ} [NeZero D] [NeZero m]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)

variable (c : Fin (s+1) → OptionAt B U a ν v.resPrime.val) (hs : s+1 ≤ 2^ν)
  (b : Fin (s+1) → Bool) (G : Schedule.Layout M ρ l j (M.notch u (multiple q ν)))
  {w : ℝ} {i : ℕ}



theorem band_positive (i : Fin (s+1) × E) :
    ((T.input c hs).V i).lo < ((T.input c hs).V i).hi :=
  mul_lt_mul_of_pos_right (T.layout.strict i.2) (Station.loc_pos (slotMap c) i.1)

set_option maxRecDepth 4800 in
set_option maxHeartbeats 1250000 in
theorem range_data :
    RangeData (T.input c hs).V (a+1) (Harmonic.first E 0) (2^ν) := by
  let A := T.input c hs
  let F := T.work.time
  have hj : (Fintype.card (Fin (s+1)):ℝ) ≤ ((2^ν:ℕ):ℝ) := by
    rw [Fintype.card_fin]
    exact_mod_cast hs
  refine ⟨F.time.rank,?_,F.mult,?_,?_,?_,?_,T.band_positive c hs,
    (T.work.stageEnds T.layout c hs).2.2⟩
  · rw [Fintype.card_prod,Nat.cast_mul,sq]
    exact mul_le_mul hj F.cardE (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
    exact F.deg
  · rintro ⟨j,e⟩ hi
    have he : j = 0 := first_mem.mp hi
    subst j
    refine relative_width _ _ (T.band_positive c hs _) ?_ F.mult
    rw [(T.unmoved c hs e).1]
    exact T.work.fit.initial e
  · intro i
    rw [lengths _ _ i (T.band_positive c hs i),A.hv i]
    exact T.span.top i.2
  · rintro ⟨j,e⟩ hj ⟨i,f⟩ hi
    have hi' : i = 0 := first_mem.mp hi
    subst i
    have hj' : j ≠ 0 := fun h => hj (first_mem.mpr h)
    refine relative_far _ _ (T.band_positive c hs _) (T.band_positive c hs _) ?_
    have hr := T.work.fit.rank
    have hv := T.work.fit.stationEarlier (slotMap c) (Fin.pos_of_ne_zero hj')
    have ht : (u f).hi ≤ P.top := (P.side f).2
    have hh : 0 < (u f).hi := (u f).pos.trans (T.layout.strict f)
    have hp := Station.loc_pos (slotMap c) (0 : Fin (s+1))
    change ((2^ν:ℕ):ℝ)^500 * ((u f).hi*Station.loc (slotMap c) (0 : Fin (s+1))) ≤
      (u e).lo*Station.loc (slotMap c) j
    rw [mul_comm (u f).hi,mul_comm (u e).lo]
    exact (mul_le_mul (pow_le_pow_right₀ hr (by decide : 500 ≤ 502))
      (mul_le_mul_of_nonneg_left ht hp.le) (mul_pos hp hh).le (by positivity)).trans
      (hv.trans (mul_le_mul_of_nonneg_left (P.side e).1 (Station.loc_pos (slotMap c) _).le))

def large :=
  pool (relative (T.input c hs).V (a+1)) (Harmonic.first E 0) K

theorem large_avoids {A p N : ℕ} (ha : A ≤ (2^ν:ℕ)^500) (hn : N ≤ (2^ν:ℕ)^500) :
    Disjoint (T.large c hs) (Period.Book.above K (Period.Book.run A p N)) :=
  avoids _ _ (T.range_data c hs).separated ha hn

theorem main_term :
    Board.scale B * totalEstimate (T.input c hs).V (a+1)
      (Harmonic.first E 0) (T.input c hs).activeAt =
    depthSum u (multiple q ν) * (s*((2^(a+1)*log v.resPrime.val)/3)) := by
  let _ : Nonempty B := ⟨M.root⟩
  rw [← previous]
  exact recovery (T.input c hs) 0 (T.assigned c hs) T.work.per_leaf (T.band_positive c hs)
    (T.unmoved c hs)

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open OAI.NumberTheory.Beal.Jets Goldbach.Cubic.Period.LatticeData
open Harmonic Moving
open Real (log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype E] [Fintype U] [LinearOrder Gal(K/ℚ)]
  {D a ν s m l j : ℕ} [NeZero D] [NeZero m]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)

variable (c : Fin (s+1) → OptionAt B U a ν v.resPrime.val) (hs : s+1 ≤ 2^ν)
  (b : Fin (s+1) → Bool) (G : Schedule.Layout M ρ l j (M.notch u (multiple q ν)))
  {w : ℝ} {i : ℕ}



def cold_gap (Ξ : PriceSystem K) (p : ℕ) [NeZero p] (H y d : ℝ) (u₀ : FinPlace K) :=
  T.before_price c hs b G p H y d Ξ.C -
    T.before_price c hs b G p H y d (Ξ.W u₀ (T.input c hs).κ)

variable (Ξ : PriceSystem K) {f t : ℕ} {C : ℝ}

set_option maxRecDepth 7200 in
set_option maxHeartbeats 3100000 in
theorem large_cut (hm : m ∣ D) (hf : (f:ℝ)*log m ≤ ((2^ν:ℕ):ℝ))
    (hρ : 0 < ρ) (hG : 1+G.U ≤ (ν:ℝ)^10)
    (hw₀ : 0 ≤ w) (hw : w ≤ ((2^ν:ℕ):ℝ)) (hi : i < (2^ν:ℕ)^6) (ht : t < (2^ν:ℕ)^6)
    (hC : Accurate K (Substitution.Local.cutoff K) C) (hc : C ≤ ((2^ν:ℕ):ℝ)) :
    let r : ℕ := 2^ν
    totalEstimate (T.input c hs).V (a+1) (Harmonic.first E 0) (T.input c hs).activeAt ≤
      Harmonic.charge (T.large c hs)
        (T.cold_gap c hs b G Ξ (powers m f t) ((r:ℝ)^300) ((r:ℝ)^250) (Scale.depth r w i)) +
      ((r:ℝ)^40)⁻¹ := by
  let _ : Nonempty B := ⟨M.root⟩
  intro r
  let A := T.input c hs
  let Z := T.range_data c hs
  let Q := T.box_ready Ξ hm hf hw c hs G hρ hG hw₀
    (a' := 0) (b' := 0) (by rw [Nat.cast_zero]; positivity) (by decide)
  have h₁ := T.work.time.time.oneR
  have h₂ := RangeData.two _ _ _ Z
  refine le_trans ?_ (add_le_add le_rfl (combined_error h₂))
  rw [← add_assoc]
  refine RangeData.deduct A.hk A.V (a+1) A.g A.grid (Harmonic.first E 0) Z
    hC hc A.activeAt _ ?_
  intro v₁ hv
  have he := eligible_on A.hk A.V (a+1) A.g A.grid (Harmonic.first E 0)
    h₁ Z.disjoint Z.positive Z.width Z.separated hv
  exact Box.reclaim 0 b T.work.time Q hi ht hw (fraction_bounds h₁ v₁) he

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2300000 in
theorem large_price (hm : m ∣ D) (hf : (f:ℝ)*log m ≤ ((2^ν:ℕ):ℝ))
    (hρ : 0 < ρ) (hG : 1+G.U ≤ (ν:ℝ)^10)
    (hw₀ : 0 ≤ w) (hw : w ≤ ((2^ν:ℕ):ℝ)) (hi : i < (2^ν:ℕ)^6) (ht : t < (2^ν:ℕ)^6)
    (hC : Accurate K (Substitution.Local.cutoff K) C) (hc : C ≤ ((2^ν:ℕ):ℝ)) :
    let r : ℕ := 2^ν
    depthSum u (multiple q ν) * (s*((2^(a+1)*log v.resPrime.val)/3)) ≤
      Board.scale B * (Harmonic.charge (T.large c hs)
        (T.cold_gap c hs b G Ξ (powers m f t) ((r:ℝ)^300) ((r:ℝ)^250) (Scale.depth r w i)) +
      ((r:ℝ)^40)⁻¹) := by
  intro r
  rw [← T.main_term c hs]
  exact mul_le_mul_of_nonneg_left (T.large_cut c hs b G Ξ hm hf hρ hG hw₀ hw hi ht hC hc)
    (by unfold Board.scale; positivity)

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open OAI.NumberTheory.Beal.Jets Goldbach.Cubic.Period.LatticeData
open Harmonic Moving
open Real (log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype E] [Fintype U] [LinearOrder Gal(K/ℚ)]
  {D a ν s m l j : ℕ} [NeZero D] [NeZero m]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)

variable (c : Fin (s+1) → OptionAt B U a ν v.resPrime.val) (hs : s+1 ≤ 2^ν)
  (b : Fin (s+1) → Bool) (G : Schedule.Layout M ρ l j (M.notch u (multiple q ν)))
  {w : ℝ} {i : ℕ}



theorem saving_union (A : Glass.Realization K) (p : ℕ) [NeZero p] (H h d : ℝ)
    (V W : Finset (FinPlace K)) (hv : Disjoint V W) :
    T.saving c hs b G A p H h d (V ∪ W) =
      T.saving c hs b G A p H h d V + Harmonic.charge W (T.cold_gap c hs b G A.posted p H h d) := by
  unfold saving Harmonic.charge cold_gap
  rw [sum_union hv]
  ring

theorem remove_history {S x y D w z z₀ z₁ e : ℝ}
    (h : S*(x+y) ≤ D + w*(z+z₀) + S*z₁) (h' : w*z₀ ≤ S*(y+e)) :
    S*x ≤ D + w*z + S*(z₁+e) := by
  linarith only [h,h']

set_option maxRecDepth 7500 in
set_option maxHeartbeats 3500000 in
theorem without_history (hb : b 0 = false) (hρ : 0 < ρ) (hg : 0 < (l:ℝ)+j)
    (hG : 1+G.U ≤ (ν:ℝ)^10) (hw₀ : 0 ≤ w) (hw : w ≤ ((2^ν:ℕ):ℝ))
    (hi : i < (2^ν:ℕ)^6) (A : Glass.Realization K) {f t : ℕ}
    (ht : t < (2^ν:ℕ)^6) (hm : m ∣ D) (hf : (f:ℝ)*log m ≤ ((2^ν:ℕ):ℝ))
    {C : ℝ} (hC : Accurate K (Substitution.Local.cutoff K) C) (hc : C ≤ ((2^ν:ℕ):ℝ))
    (V : Finset (FinPlace K)) (hv : Disjoint V (T.large c hs))
    (χ : (K →+* ℂ) → Gal(K/ℚ)) (hχ : ∀ σ, χ σ*χ σ = 1)
    (hconj : ∀ σ, ComplexEmbedding.IsConj σ (χ σ)) (r₀ : Gal(K/ℚ) ≃ (K →+* ℂ))
    (rates : ∀ p : Nat.Primes, ℝ → Goldbach.Cubic.Period.LatticeData p)
    (labs : ∀ w : FinPlace K, Prism w.resPrime K)
    (F : Period.FormData K) (p N : ℕ) (x : ℝ)
    (hD : F.disc = Chorus.discriminant K) (hG₀ : F.conj = fun g => χ (r₀ g))
    (hcov : ∀ t, (rates t x).covers u) (hcap : capIndex u ≤ N)
    (hbad : ∀ t : ℕ, t.Prime → F.cutoff < t → ¬ (t:ℤ) ∣ NumberField.discr K) :
    Board.scale B * T.saving c hs b G A (powers m f t) (((2^ν:ℕ):ℝ)^300)
      (((2^ν:ℕ):ℝ)^250) (Scale.depth (2^ν) w i) V ≤
    2^(a+1)*((ν^2:ℕ):ℝ)*(Inputs.leaf_read u R (Period.Book.data rates labs F p) x +
      Period.Book.total (Period.Book.run F.cutoff p N)
        (fun t => ∑ b, ∑ j, Period.LatticeData.amount rates labs x u (R b j) t)) +
    depthSum u (multiple q ν) * (target Y.w D (2^ν) (a+1) + 2^(a+1)*ε) +
    Board.scale B*(2/((2^ν:ℕ):ℝ) + (((2^ν:ℕ):ℝ)^40)⁻¹) := by
  have hu := T.current_price (m := powers m f t) c hs b G hb hρ hg hG hw₀ hw hi A
    (((2^ν:ℕ):ℝ)^250) (V ∪ T.large c hs) χ hχ hconj r₀ rates labs F p N x hD hG₀
    hcov hcap hbad
  rw [T.saving_union c hs b G _ _ _ _ _ _ _ hv] at hu
  exact remove_history hu (T.large_price c hs b G A.posted hm hf hρ hG hw₀ hw hi ht hC hc)

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end
end FileGBLargePrice
