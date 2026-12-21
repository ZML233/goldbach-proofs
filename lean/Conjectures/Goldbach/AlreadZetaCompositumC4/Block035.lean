import Conjectures.Goldbach.AlreadZetaCompositumC4.Block034
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block033

section FileGBFront
/-!
# 首层三角校正与无限处多项式

每个首层行变换使用其自身的相位。首层对角项预留给原信号。
二次项和乘子用减去常数项的多项式，保持原问题的精确退化。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Tracks
open Cone Gauss Gauss.Quadratic NumberField Filter Topology Finset Matrix
open Real (exp)
open scoped Classical BigOperators Matrix

variable {K X J D I : Type} [Field K] [NumberField K] [IsTotallyComplex K] {A : Env X}
  {N : ℕ} [Fintype D] [DecidableEq D] (P : Mux K A J D N)
  (B : Chain D N) (ρ : D → Fin (N+1) → ℝ) (c : ℝ) (σ : K →+* ℂ)

def start (i k : D) := if i = k then (0:ℂ) else
  (exp c : ℂ) * B.lower 0 i k / Disk.scale ρ ⟨i,0⟩

def offDiag (n : ℕ) (i k : D) : K :=
  if start B ρ c i k = 0 then 0 else
    (Disk.polynomials ρ σ (fun _ => start B ρ c i k) n).constantCoeff

theorem offDiag_limit (i k : D) :
    Tendsto (fun n => σ (offDiag B ρ c σ n i k)) atTop (𝓝 (start B ρ c i k)) := by
  by_cases h : start B ρ c i k = 0
  · simp only [offDiag,h,ite_true,map_zero]
    exact tendsto_const_nhds
  simp only [offDiag,ite_eq_right h]
  exact (Disk.works ρ σ ((Disk.algebra ρ σ).constant (start B ρ c i k))).atOrigin

def second (i k : D) (z : Disk D N) :=
  (exp (2*c) : ℂ) * B.feedback (Disk.phase z) 0 i k

theorem second_zero (i k : D) : second B c i k Disk.zero = 0 := by
  rw [second,Disk.phase_zero,B.feedback_zero]
  exact mul_zero _

theorem second_mem (i k : D) : second B c i k ∈ (Disk.algebra ρ σ).ring :=
  (Disk.algebra ρ σ).ring.mul_mem ((Disk.algebra ρ σ).constant (exp (2*c)))
    (B.closed_feedback (Disk.normalized ρ σ) Disk.phase_le 0 i k)

def signal (n : ℕ) (z : Disk D N) (u : ℂ) (x : ArrayVec D N) :=
  (bank B ρ σ n).stream P (Disk.probe ρ σ z) u x (fun j => star (x j.castSucc)) 0

def Y (n : ℕ) (z : Disk D N) (u : ℂ) (x : ArrayVec D N) (i : D) : ℂ :=
  Disk.raw ρ ⟨i,0⟩ z * signal P B ρ σ n z u x i +
    ∑ k, (u * Disk.raw ρ ⟨i,0⟩ z * σ (offDiag B ρ c σ n i k)) * signal P B ρ σ n z u x k

def perturb (n : ℕ) (z : Disk D N) (u : ℂ) (f : Disk D N → ℂ) :=
  u * (Disk.probe ρ σ z (Disk.polynomials ρ σ f n) -
    σ (Disk.polynomials ρ σ f n).constantCoeff)

def Z (n : ℕ) (z : Disk D N) (u : ℂ) : Mat D :=
  Matrix.of fun i k => perturb ρ σ n z u (second B c i k)

variable {Y₀ U : Type} [Fintype Y₀] [Fintype U] (b : Y₀ → (U → ℂ) → ArrayVec D N)

def factor (z : Disk D N) := Complex.exp (B.tilt b (Disk.phase z))

def gain (n : ℕ) (z : Disk D N) (u : ℂ) := 1 + perturb ρ σ n z u (factor B b)

theorem factor_zero : factor B b Disk.zero = 1 := by
  rw [factor,Disk.phase_zero,B.tilt_zero,Complex.exp_zero]

variable {B ρ P c} {g : D → I} (H : P.Tracks B ρ c g)

include H in
theorem triangular (n : ℕ) (i k : D) (h : offDiag B ρ c σ n i k ≠ 0) :
    (P.base k).lo < (P.base i).lo := by
  have hs : start B ρ c i k ≠ 0 := by
    intro hc
    exact h (by rw [offDiag,ite_eq_left hc])
  refine H.lower i k (fun he => hs (by rw [start,ite_eq_left he])) ?_
  intro h0
  exact hs (by simp [start,h0])

include H in
theorem diag_eq (z : Disk D N) (v : Vec D) (i : D) :
    Disk.raw ρ ⟨i,0⟩ z * v i +
        ∑ k, (1 * Disk.raw ρ ⟨i,0⟩ z * start B ρ c i k) * v k =
      (exp c • (Matrix.diagonal (Disk.phase z 0) *ᵥ B.lower 0 *ᵥ v)) i := by
  rw [Pi.smul_apply,Complex.real_smul,spin]
  change _ = (exp c:ℂ) * (Disk.phase z 0 i * (B.lower 0 i ⬝ᵥ v))
  rw [dotProduct,mul_sum,mul_sum]
  rw [show Disk.raw ρ ⟨i,0⟩ z * v i =
      ∑ k, if k = i then Disk.raw ρ ⟨i,0⟩ z * v k else 0 by simp,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rcases eq_or_ne i k with e|e
  · subst k
    rw [ite_eq_left rfl,start,ite_eq_left rfl,Disk.raw_eq,← H.first]
    ring
  rw [ite_eq_right e.symm,start,ite_eq_right e,Disk.raw_eq]
  have hs := Disk.scale_pos ρ ⟨i,0⟩
  field_simp
  rw [zero_add]

variable {L : Type} {l : Filter L} {n : L → ℕ} {x : L → Disk D N} {z : Disk D N}
  (hn : Tendsto n l atTop) (hx : Tendsto x l (𝓝 z)) {u : L → ℂ} (hu : Tendsto u l (𝓝 1))

include hn hx hu

theorem shift_limit {f : Disk D N → ℂ} (hf : f ∈ (Disk.algebra ρ σ).ring) :
    Tendsto (fun t => perturb ρ σ (n t) (x t) (u t) f) l (𝓝 (f z - f Disk.zero)) := by
  have he := hu.mul (((Disk.works ρ σ hf).offset z).comp (hn.prodMk hx))
  rw [one_mul] at he
  exact he

theorem second_limit (B : Chain D N) (ρ : D → Fin (N+1) → ℝ) (c : ℝ) :
    Tendsto (fun t => Z B ρ c σ (n t) (x t) (u t)) l
      (𝓝 (exp (2*c) • B.feedback (Disk.phase z) 0)) := by
  change Tendsto (fun t i k => Z B ρ c σ (n t) (x t) (u t) i k) l
    (𝓝 (fun i k => (exp (2*c) • B.feedback (Disk.phase z) 0) i k))
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k => ?_
  have he := shift_limit σ hn hx hu (second_mem B ρ c σ i k)
  rw [second_zero,sub_zero] at he
  simpa only [Z,Matrix.of_apply,Matrix.smul_apply,Complex.real_smul,second] using he

theorem gain_limit (B : Chain D N) (ρ : D → Fin (N+1) → ℝ) :
    Tendsto (fun t => gain B ρ σ b (n t) (x t) (u t)) l (𝓝 (factor B b z)) := by
  have hf : factor B b ∈ (Disk.algebra ρ σ).ring :=
    B.closed_gain b (Disk.normalized ρ σ) Disk.phase_le
  have h := (shift_limit σ hn hx hu hf).const_add 1
  rw [factor_zero,add_comm,sub_add_cancel] at h
  exact h

include H in
theorem first_limit {y : L → ArrayVec D N} {w : ArrayVec D N}
    (hy : ∀ j i, Tendsto (fun t => y t j i) l (𝓝 (w j i))) :
    Tendsto (fun t => Y P B ρ c σ (n t) (x t) (u t) (y t)) l
      (𝓝 (exp c • B.read (Disk.phase z) w 0)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  rw [Chain.read,← H.diag_eq z _ i]
  have hv := ((Disk.raw ρ ⟨i,0⟩).continuous.tendsto _).comp hx
  have hs (k) := H.stream_limit σ hn hx hu hy 0 k
  exact (hv.mul (hs i)).add (tendsto_finsetSum _ fun k _ =>
    ((hu.mul hv).mul ((offDiag_limit B ρ c σ i k).comp hn)).mul (hs k))

end OAI.NumberTheory.Beal.WindowPrice.Mux.Tracks
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Tracks
open Cone Gauss Gauss.Quadratic NumberField Filter Topology Finset Matrix
open Real (exp)
open scoped Classical BigOperators Matrix

variable {K X J D I : Type} [Field K] [NumberField K] [IsTotallyComplex K] {A : Env X}
  {N : ℕ} [Fintype D] [DecidableEq D] {P : Mux K A J D N}
  {B : Chain D N} {ρ : D → Fin (N+1) → ℝ} {c : ℝ} (σ : K →+* ℂ)
  {g : D → I} (H : P.Tracks B ρ c g)
  {E U : Type} [Fintype E] [Fintype U] (b : E → (U → ℂ) → ArrayVec D N)

abbrev UnitPhase := Metric.sphere (0 : ℂ) 1
abbrev Space (D U : Type) (N : ℕ) := Torus D N × (U → UnitPhase) × UnitPhase

def usePhase (p : Space D U N) := Disk.circle p.1
def letters (p : Space D U N) (i : U) : ℂ := (p.2.1 i).val
def direction (n : ℕ) (p : Space D U N) := 1 - (exp (-(n:ℝ)) : ℂ) * p.2.2.val

theorem phases_continuous : Continuous (usePhase (D := D) (U := U) (N := N)) :=
  Disk.circle_continuous.comp continuous_fst

theorem letter_continuous : Continuous (letters (D := D) (U := U) (N := N)) :=
  continuous_pi fun _ => continuous_subtype_val.comp
    ((continuous_apply _).comp (continuous_fst.comp continuous_snd))

theorem direction_limit (p : Space D U N) :
    Tendsto (fun t : ℕ × Space D U N => direction t.1 t.2)
      (atTop ×ˢ 𝓝 p) (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (exp (-(n:ℝ)) : ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero,Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 0).comp
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
  have hc : Continuous (fun q : Space D U N => q.2.2.val) := by fun_prop
  have h₁ : Tendsto Prod.fst (atTop ×ˢ 𝓝 p) (atTop : Filter ℕ) := tendsto_fst
  have hu := ((h.comp h₁).mul ((hc.tendsto p).comp tendsto_snd)).const_sub 1
  rw [zero_mul,sub_zero] at hu
  exact hu

def Price (P : Mux K A J D N) (B : Chain D N) (ρ : D → Fin (N+1) → ℝ)
    (c : ℝ) (σ : K →+* ℂ) (b : E → (U → ℂ) → ArrayVec D N)
    (ε : ℝ) (n : ℕ) (z : Disk D N) (u : ℂ) (a : E) (v : U → ℂ) :=
  ∃ h q : ℝ, ‖gain B ρ σ b n z u‖ ≤ exp h ∧
    Hermite.Dominates (exp (-2*c)) (Y P B ρ c σ n z u (b a v))
      (fun i j => Z B ρ c σ n z u i j) q ∧
    h + q ≤ B.value b (Disk.phase z) a v + ε

include H
variable (hb : ∀ a j i, Continuous (fun v => b a v j i)) {ε : ℝ} (he : 0 < ε)
include hb he

set_option maxHeartbeats 1500000 in
theorem local_price (a : E) (p : Space D U N) :
    ∀ᶠ t : ℕ × Space D U N in atTop ×ˢ 𝓝 p,
      Price P B ρ c σ b ε t.1 (usePhase t.2) (direction t.1 t.2) a (letters t.2) := by
  have hn : Tendsto Prod.fst (atTop ×ˢ 𝓝 p) (atTop : Filter ℕ) := tendsto_fst
  have hx := (phases_continuous.tendsto p).comp (tendsto_snd (f := (atTop : Filter ℕ)))
  have hu := direction_limit p
  have hv (j) : Continuous (fun q : Space D U N => b a (letters q) j) :=
    continuous_pi fun i => (hb a j i).comp letter_continuous
  have hy := H.first_limit σ hn hx hu (y := fun t => b a (letters t.2))
    (w := b a (letters p)) (fun j i =>
      (((hb a j i).comp letter_continuous).tendsto p).comp tendsto_snd)
  have hz := second_limit σ hn hx hu B ρ c
  have hg := gain_limit σ b hn hx hu B ρ
  have ht := B.continuous_bill (Disk.normalized ρ σ) Disk.phase_le phases_continuous hv 0
  have hh := Approximation.Algebra.continuous_of_mem
    (B.closed_tilt b (Disk.normalized ρ σ) Disk.phase_le)
  obtain ⟨s,hw,hm,hv'⟩ := B.at_top (Disk.phase (usePhase p)) (b a (letters p))
    (Disk.circle_unit p.1)
  rw [← hw] at hy
  rw [← hm] at hz
  have hq : Tendsto (fun t : ℕ × Space D U N =>
      (B.bill (Disk.phase (usePhase t.2)) (b a (letters t.2)) 0).re)
      (atTop ×ˢ 𝓝 p) (𝓝 s.Q) := by
    rw [hv']
    exact ((Complex.continuous_re.comp ht).tendsto p).comp tendsto_snd
  exact s.price c he hy hz hq hg (((Complex.continuous_re.comp hh).tendsto _).comp hx)

theorem uniform_price : ∀ᶠ n : ℕ in atTop, ∀ a : E, ∀ z : Torus D N, ∀ v : U → ℂ,
    (∀ i, ‖v i‖ = 1) → ∀ s : ℂ, ‖s‖ = exp (-(n:ℝ)) →
      Price P B ρ c σ b ε n (Disk.circle z) (1-s) a v := by
  refine eventually_all.mpr fun a => ?_
  have h : ∀ᶠ n : ℕ in atTop, ∀ p : Space D U N,
      Price P B ρ c σ b ε n (usePhase p) (direction n p) a (letters p) :=
    Approximation.across _ (H.local_price σ b hb he a)
  filter_upwards [h] with n hn
  intro z v hv s hs
  have hw : s / (exp (-(n:ℝ)) : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_div,hs,Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le,div_self (Real.exp_pos _).ne']
  let p : Space D U N :=
    (z,(fun i => ⟨v i,mem_sphere_zero_iff_norm.mpr (hv i)⟩),⟨_,hw⟩)
  have hd : direction n p = 1-s :=
    congrArg (1 - ·) (mul_div_cancel₀ s (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'))
  have hr := hn p
  rw [hd] at hr
  exact hr

end OAI.NumberTheory.Beal.WindowPrice.Mux.Tracks
end
end FileGBFront

section FileGBActor
/-
SPDX-License-Identifier: Apache-2.0
Proofs for the page and the noise use the reading rules of
SensorPart02, OpenAI/math d8a83e95f2784780115951f4e26343f0de305676,
SHA256 ae4365e5a3a178124fa49d5af96bccaf6d0dc647b9c33689bd43d9876bd8d1a0.
-/

/-!
# 同一层的混列读数

每一列先买足本身下一层的读数。跨列传递只比较两个分数，
分别保证门槛以下的共同供给和窗口内部的额外供给。
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Sensor.Ridge.Ladder
open Profile Filter
open scoped Classical

variable {N : ℕ} {A B : Trajectory N} (D : Ladder A) (E : Ladder B)
  (q p : Fin (N+1) → ℝ) (T : ℝ)

def stepScore (A : Trajectory N) (q : Fin (N+1) → ℝ) (T : ℝ) (j : Fin N) :=
  (A.curve q T).slope j.succ - (A.curve q T).slope j.castSucc

def tariff (j : Fin N) :=
  max (stepScore B p T j + (D.rank j.castSucc - E.rank j.castSucc))
    (stepScore A q T j - D.R)

structure Same : Prop where
  low : D.l = E.l
  scale : A.h = B.h
  off : A.off = B.off
  price : D.F = E.F

theorem passes (he : D.Same E) (j : Fin N) (r : ℝ) (hr : 0 < r)
    {d : ℝ} (hd : 0 ≤ d) (hf : D.tariff E q p T j ≤ d) :
    D.give q T r j.castSucc - d/r ≤ E.ask p T j.succ r := by
  rcases lt_or_ge r D.l with hl|hl
  · rw [(D.below q T hl j.castSucc).2,ask,need,Fin.cases_succ,listen,zero_add]
    exact (sub_le_self _ (div_nonneg hd hr.le)).trans
      ((le_max_left ..).trans (le_max_right ..))
  have hm : E.l ≤ r := he.low ▸ hl
  have h₁ := (max_le_iff.mp hf).1
  have h₂ := (max_le_iff.mp hf).2
  have hb : D.base T r j.castSucc - d/r ≤ E.ask p T j.succ r :=
    (sub_le_sub_left (div_le_div_of_nonneg_right h₁ hr.le) _).trans
      (cross E D p j T r hm hl he.scale.symm he.off.symm he.price.symm)
  have hx : D.extra q T r j.castSucc - d/r ≤ E.ask p T j.succ r :=
    (sub_le_sub_left (div_le_div_of_nonneg_right h₂ hr.le) _).trans
      (bonus D E q p j T r hl hm he.scale he.off he.price)
  rw [give]
  split
  · rw [← max_sub_sub_right]
    exact max_le hb hx
  exact hb

theorem base_below {j : Fin (N+1)} {b : ℝ} (hb : 0 ≤ depth A T j + b)
    (hh : D.rank j / D.l ≤ D.F + b) (r : ℝ) :
    D.base T r j ≤ depth A T j + b := by
  rw [base]
  split
  next hr =>
    have ht := (div_le_div_of_nonneg_left (D.good j) D.pos hr).trans hh
    linarith only [ht]
  exact hb

theorem capped {j : Fin (N+1)} (hc : (A.curve q T).Valid) (r : ℝ) :
    D.give q T r j ≤ (A.curve q T).level j := by
  rcases lt_or_ge r D.l with hr|hr
  · rw [(D.below q T hr j).2]
    exact hc.level j
  exact D.cap q T hr j

def premium (A : Trajectory N) (j : Fin N) (b : ℝ) :=
  max 0 (A.top j.castSucc - b) * (bandAt A.B j.val).hi

theorem local_shift (j : Fin N) {b d : ℝ} (hb : 0 ≤ depth A T j.castSucc + b)
    (hh : D.rank j.castSucc / D.l ≤ D.F + b)
    (hd : 0 ≤ d) (hp : premium A j b ≤ d) (r : ℝ) (hr : 0 < r) :
    D.give q T r j.castSucc - d/r ≤ depth A T j.castSucc + b := by
  have hm := D.base_below T hb hh r
  have h₁ := (sub_le_self _ (div_nonneg hd hr.le)).trans hm
  rw [give]
  split
  next hin =>
    rw [← max_sub_sub_right]
    refine max_le h₁ ?_
    rw [region_cast] at hin
    have hu : A.top j.castSucc - b ≤ d/r := by
      refine (le_max_right 0 _).trans ((le_div_iff₀ hr).mpr ?_)
      exact (mul_le_mul_of_nonneg_left hin.2.le (le_max_left ..)).trans hp
    refine (sub_le_sub (D.extra_le q T r j.castSucc) (le_refl (d/r))).trans ?_
    change depth A T j.castSucc + A.top j.castSucc - _ ≤ _
    linarith only [hu]
  exact h₁

end OAI.NumberTheory.Beal.Sensor.Ridge.Ladder
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule
open Cone Sensor Sensor.Ridge ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  (S : Schedule P v κ) {T : ℝ}

abbrev spine (i : D) := S.path i (P.core i)

omit [NumberField K] in
theorem spine_top (i : D) (j : Fin N) :
    (S.spine i).top j.castSucc = P.top i j := by
  simp only [spine,path,core,if_true,Fin.lastCases_castSucc]

omit [NumberField K] in
theorem spine_time (T : ℝ) (i : D) (j : Fin N) :
    Ladder.depth (S.spine i) T j.castSucc = (S.port T i).level j := by
  rw [Ladder.depth,spine,S.off_core]
  rfl

omit [NumberField K] in
theorem spine_level (T : ℝ) (i : D) (j : Fin (N+1)) (q : Fin (N+1) → ℝ) :
    ((S.spine i).curve q T).level j = P.level S.h T ⟨i,j,P.core i⟩ := by
  rw [spine,← S.path_curve]
  rfl

omit [NumberField K] in
theorem level_slot (T : ℝ) (i : D) (j : Fin N) :
    P.level S.h T ⟨i,j.castSucc,P.core i⟩ = (S.port T i).level j + P.top i j := by
  rw [← S.spine_level T i j.castSucc 0]
  change Ladder.depth _ _ _ + (S.spine i).top _ = _
  rw [spine_time,spine_top]

variable {S}
structure ArrayPlan (S : Schedule P v κ) where
  G : ∀ i, Ladder (S.spine i)
  sync : ∀ i k, (G i).Same (G k)
  m : ℝ
  low : m ≤ 0
  underneath : ∀ i j, m ≤ P.top i j
  room : ∀ i j, (G i).rank j / (G i).l ≤ (G i).F + m
  calm : ∀ i, S.δ i + (P.win i).slope v κ = 0
  full : ∀ i, (P.win i).cut.J = (P.win i).cut.I
  d : ℝ
  pos : 0 < d
  margin : ∀ i j, Ladder.premium (S.spine i) j m ≤ d

namespace ArrayPlan
variable (M : ArrayPlan S) (q : D → Fin (N+1) → ℝ)

structure Ready (T : ℝ) : Prop where
  sufficient : ∀ i j, (M.G i).F ≤ Ladder.depth (S.spine i) T j
  good : ∀ i j, Radial 0 (intake M.G q T i j) ∧ Radial 0 (Ridge.target M.G q T i j)

theorem ready [Finite D] : ∀ᶠ T in atTop, M.Ready q T := by
  filter_upwards [eventually_all.mpr fun i => (M.G i).ready,
    eventually_all.mpr fun i => (M.G i).rise_radial (q i)] with T h₁ h₂
  exact ⟨h₁,h₂⟩

include M in
theorem common (T : ℝ) (i k : D) (j : Fin N) :
    (S.port T i).level j = (S.port T k).level j := by
  rw [← S.spine_time,← S.spine_time,Ladder.depth,Ladder.depth,
    (M.sync i k).off,(M.sync i k).scale]

variable {M q} (h : M.Ready q T)
include h

theorem Ready.nonneg (i : D) (j : Fin N) : 0 ≤ (S.port T i).level j + M.m := by
  rw [← S.spine_time]
  exact (div_nonneg ((M.G i).good j.castSucc) (M.G i).pos.le).trans
    ((M.room i j.castSucc).trans (add_le_add (h.sufficient i j.castSucc) le_rfl))

theorem Ready.cut (i : D) (j : Fin N) (r : ℝ) (hr : 0 < r) :
    intake M.G q T i j.castSucc r - M.d/r ≤ (S.port T i).level j + M.m := by
  have hb := h.nonneg i j
  rw [← S.spine_time] at hb ⊢
  exact (M.G i).local_shift (q i) T j hb (M.room i _) M.pos.le (M.margin i j) r hr

theorem Ready.page (i : D) (j : Fin N) (r : ℝ) (hr : 0 < r) :
    intake M.G q T i j.castSucc r ≤ S.target i j r + (S.port T i).level j := by
  have hb := h.nonneg i j
  rw [← S.spine_time] at hb
  have hm := (M.G i).base_below T hb (M.room i j.castSucc) r
  rw [spine_time] at hm
  have ha : (M.G i).base T r j.castSucc ≤ (S.port T i).level j :=
    hm.trans (add_le_of_nonpos_right M.low)
  rw [intake,Ladder.give,region_cast]
  change (if r ∈ P.band i j then _ else _) ≤ _
  rw [Schedule.target,M.calm i]
  split
  next hin =>
    rw [Band.lid_of_mem _ _ _ _ hin,zero_div,add_zero]
    refine max_le (ha.trans (le_add_of_nonneg_left (le_max_left ..))) ?_
    have hx := (M.G i).extra_le (q i) T r j.castSucc
    rw [S.spine_level,S.level_slot,add_comm] at hx
    exact hx.trans (add_le_add (le_max_right ..) le_rfl)
  next hn =>
    rw [Band.lid_of_notMem _ _ _ _ hn,zero_add]
    exact ha

end ArrayPlan
end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
open Cone Sensor Sensor.Ridge ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith
open World Filter Finset
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ} (R : S.Run T L)
  [Finite X] [Nonempty X] [Fintype D] [Fintype J]

abbrev Bundle (k : L.ι) := D → X × Seed (R.b k.1)

def bundle (j : Fin N) (k : L.ι) (x : R.Data k) : R.Bundle k :=
  fun i => (x.1 (P.page i j),x.2 ⟨i,j.castSucc,P.core i⟩)

abbrev Tone := ∀ k, R.Data k → L.R k

def initial (i : D) (j : Fin N) : R.Tone :=
  fun k x => R.sig i k (x.1 (P.page i j)) + R.noise k (x.2 ⟨i,j.castSucc,P.core i⟩)

def tail (i : D) : R.Tone :=
  fun k x => R.noise k (x.2 ⟨i,Fin.last N,P.core i⟩)

def atData {W : World L.series} (x : W.Val R.Data) (f : R.Tone) : W.Val L.R :=
  fun k w => f k (x k w)

def combine (c : D → L.I → L.B) (y : D → R.Tone) : R.Tone :=
  fun k x => ∑ i, L.red k (c i k.1) * y i k x

theorem combine_eval {W : World L.series} (x : W.Val R.Data) (c : D → L.I → L.B)
    (y : D → R.Tone) :
    R.atData x (R.combine c y) =
      ScaledModel.channel (W := W) c (fun i => R.atData x (y i)) := by
  funext k w
  rw [ScaledModel.channel_eq]
  rfl

variable {W : World L.series} {x : W.Val R.Data}
  {M : ArrayPlan S} {q : D → Fin (N+1) → ℝ}

set_option maxHeartbeats 1100000 in
theorem raw_page {z : W.Val (fun _ => J → X)} (hz : W.Sees R.pageBase z) (a : D) (j : Fin N) :
    W.At (X := fun _ => X) (up ((S.port T a).level j))
      (fun k w => z k w (P.page a j)) := by
  have ht := (R.sees_pageBase.mp hz (P.page a j)).assigns.zero
  rw [shift_at,sub_neg_eq_add,zero_add,at_slot] at ht
  exact ht

set_option maxHeartbeats 1100000 in
theorem raw_noise {z : W.Val R.Random} (hz : W.Sees R.noiseBase z) (a : D) (j : Fin N) :
    W.At (X := fun k => Seed (R.b k.1)) (up ((S.port T a).level j + P.top a j))
      (fun k w => z k w ⟨a,j.castSucc,P.core a⟩) := by
  have hu := (R.sees_noiseBase.mp hz ⟨a,j.castSucc,P.core a⟩).zero
  rw [shift_at,sub_neg_eq_add,zero_add,S.level_slot] at hu
  exact hu

set_option maxHeartbeats 1250000 in
theorem bundle_coord (M : ArrayPlan S) (hx : W.Sees R.paid x) (i : D) (j : Fin N) (a : D) :
    W.At (X := fun k => X × Seed (R.b k.1)) (up ((S.port T i).level j + M.m))
      (fun k w => R.bundle j k (x k w) a) := by
  obtain ⟨hp,hn⟩ := sees_prod.mp hx
  have ht := R.raw_page (R.sees_direct hp).1 a j
  have hu := R.raw_noise hn a j
  have h₁ : (S.port T i).level j + M.m ≤ (S.port T a).level j := by
    rw [M.common T i a]
    exact add_le_of_nonpos_right M.low
  have h₂ : (S.port T i).level j + M.m ≤ (S.port T a).level j + P.top a j := by
    rw [M.common T i a]
    exact add_le_add le_rfl (M.underneath a j)
  have h₃ := ht.cool (b := up ((S.port T i).level j + M.m))
    (fun _ => by simpa only [temp_up] using h₁)
  have h₄ := hu.cool (b := up ((S.port T i).level j + M.m))
    (fun _ => by simpa only [temp_up] using h₂)
  exact h₃.pair h₄

set_option maxHeartbeats 1250000 in
theorem bundle_at (M : ArrayPlan S) (hx : W.Sees R.paid x) (i : D) (j : Fin N) :
    W.At (up ((S.port T i).level j + M.m)) (fun k w => R.bundle j k (x k w)) :=
  (at_pi (W := W) (κ := D) (X := fun _ k => X × Seed (R.b k.1))
    (x := fun k w => R.bundle j k (x k w))).mpr (R.bundle_coord M hx i j)

variable [Profiles]

theorem correction_has (hm : M.Ready q T) (hx : W.Sees R.paid x) (i : D) (j : Fin N)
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
  exact has_tap.mpr ⟨hx.assigns.typed ht,(R.bundle_at M hx i j).map f⟩

theorem noise_top (hm : M.Ready q T) (hx : W.Sees R.paid x) (i : D) (j : Fin (N+1)) :
    W.Has (L.view (P.win i).cut .id 0 (intake M.G q T i j))
      (fun k w => R.noise k ((x k w).2 ⟨i,j,P.core i⟩)) := by
  refine R.noise_has (sees_prod.mp hx).2 (M.full i) (hm.good i j).1 ?_
  intro r _
  rcases lt_or_ge r (M.G i).l with hr|hr
  · rw [intake,((M.G i).below (q i) T hr j).2]
    exact R.level_nonneg _
  rw [← S.spine_level T i j (q i)]
  exact (M.G i).cap (q i) T hr j

theorem initial_has (hm : M.Ready q T) (hx : W.Sees R.paid x) (i : D) (j : Fin N) :
    W.Has (L.view (P.win i).cut .id 0 (intake M.G q T i j.castSucc))
      (R.atData x (R.initial i j)) := by
  exact (R.direct_has (sees_prod.mp hx).1 (hm.good i j.castSucc).1
    (hm.page i j)).add (R.noise_top hm hx i j.castSucc)

def bump (j : Fin N) (c : L.I → L.B) (f : ∀ k, R.Bundle k → L.R k) : R.Tone :=
  fun k a => L.red k (c k.1) * f k (R.bundle j k a)

structure Play (M : ArrayPlan S) (q : D → Fin (N+1) → ℝ) where
  y : D → Fin (N+1) → R.Tone
  c : D → Fin N → L.I → L.B
  f : D → Fin N → ∀ k, R.Bundle k → L.R k
  move : D → Fin N → D → L.I → L.B
  local_price : ∀ i j, L.Weak (c i j) M.d
  typed_f : ∀ i j, ∀ᶠ k in L.U,
    (R.env k).Typed (P.win i).cut.I (fun a => f i j k (R.bundle j k a))
  toll : ∀ i j a, move i j a ≠ 0 → (P.win a).cut = (P.win i).cut ∧
    ∃ d : ℝ, 0 < d ∧ L.Weak (move i j a) d ∧
      (M.G i).tariff (M.G a) (q i) (q a) T j ≤ d
  end_eq : ∀ i, ∀ᶠ k in L.U, y i (Fin.last N) k = R.tail i k
  step_eq : ∀ i (j : Fin N), ∀ᶠ k in L.U,
    y i j.castSucc k = R.initial i j k + R.bump j (c i j) (f i j) k +
      R.combine (move i j) (fun a => y a j.succ) k

namespace Play
variable {R} (H : R.Play M q)

set_option maxHeartbeats 770000 in
theorem typed (i : D) (j : Fin (N+1)) :
    ∀ᶠ k in L.U, (R.env k).Typed (P.win i).cut.I (H.y i j k) := by
  revert i
  refine Fin.reverseInduction (motive := fun j => ∀ i : D,
    ∀ᶠ k in L.U, (R.env k).Typed (P.win i).cut.I (H.y i j k)) ?_ ?_ j
  · intro i
    filter_upwards [H.end_eq i] with k he
    rw [he]
    intro x y h
    rw [tail,tail,h.2 ⟨i,Fin.last N,P.core i⟩ (P.win i).cut.le]
  intro j ih i
  filter_upwards [H.step_eq i j,H.typed_f i j,R.sig_typed i,eventually_all.mpr ih]
    with k he ht hs ha
  rw [he]
  intro x y h
  simp only [Pi.add_apply,initial,bump,combine,hs (h.1 (P.page i j)),
    h.2 ⟨i,j.castSucc,P.core i⟩ (P.win i).cut.le,ht h]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  by_cases hc : H.move i j a = 0
  · rw [hc,Pi.zero_apply]
    change (L.lab k.1).red k.2 0 * _ = (L.lab k.1).red k.2 0 * _
    rw [LocalModel.red_zero,zero_mul,zero_mul]
  have hw := ha a
  rw [(H.toll i j a hc).1] at hw
  rw [hw h]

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
  refine (R.noise_top hm hx i (Fin.last N)).congr ?_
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
  have hs := R.initial_has hm ha i j
  have hc := R.correction_has hm ha i j _ (H.local_price i j) _ (H.typed_f i j)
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

end Play
end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end

/-
SPDX-License-Identifier: Apache-2.0
The use of realizes_hinge and the conversion to the outer price adapt
SensorPart02 from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676,
SHA256 ae4365e5a3a178124fa49d5af96bccaf6d0dc647b9c33689bd43d9876bd8d1a0.
-/

/-!
# 从零尺度联合升段收回实际冷价

同一全扇区在原模型中只含一个中心片。零偏置时，原模型的
公共基准与整页、噪声的底价和未扰动的余量逐项相同。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule
open Cone Sensor Sensor.Ridge ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith
open World Filter Finset Asymptotic
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ} {M : ArrayPlan S} {q : D → Fin (N+1) → ℝ}
  [Finite X] [Nonempty X] [Fintype D] [Fintype J]

theorem ArrayPlan.single (M : ArrayPlan S) (i : D) (a : P.Piece i) :
    a = P.core i := by
  apply Subtype.ext
  rcases (P.win i).cut.mem_parts_iff.mp a.property with ha|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ha
  · exact False.elim (a.val.lt.ne (h₁.trans ((congrArg Sector.lo (M.full i)).symm.trans h₂.symm)))
  · exact False.elim (a.val.lt.ne (h₁.trans ((congrArg Sector.hi (M.full i)).trans h₂.symm)))

def savings (S : Schedule P v κ) (q : D → Fin (N+1) → ℝ) :=
  ∑ i, Ladder.cutback (S.spine i) (q i) (P.win i).cut.J

namespace Run
variable (R : S.Run T L)

theorem excess_eq (M : ArrayPlan S) (hz : S.γ = 0) :
    R.excess = ∑ i, toll L (P.win i).cut.J ((S.spine i).curve 0 T).resid := by
  rw [excess]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (P.core i) (mem_univ _) (fun a _ ha => (ha (M.single i a)).elim)]
  rw [curve,hz,S.path_curve]
  rfl

theorem backing_eq (hz : S.γ = 0) :
    R.backing = P.baseline S.h T L R.b := by
  unfold backing curve
  rw [hz]
  rfl

def heard (y : D → ∀ k, P.Assign (R.b k) → L.B) :=
  Asymptotic.mk L.u fun k =>
    (Body.view (L.lab k).lab (R.hardware k).tap +
      ∑ i, (Leg.power (L.lab k).lab (y i k)).atSite (up (height S.h T))).cost (P.rigEnv (R.b k))

def lead (q : D → Fin (N+1) → ℝ) (S : Schedule P v κ) (T : ℝ) (i : D) :=
  ((S.spine i).curve (q i) T).Q + ((S.spine i).curve (q i) T).slope 0

def ask0 (q : D → Fin (N+1) → ℝ) (S : Schedule P v κ) (T : ℝ) (i : D) (r : ℝ) :=
  max 0 (height S.h T - lead q S T i / r)

namespace Play
variable {R} (H : R.Play M q)

def call (i : D) : Read L.series R.env :=
  (L.win (P.win i).cut.I .id 0 (ask0 q S T i)).read (H.y i 0)

def picked : Read L.series R.env := R.base ⊔ univ.sup H.call

structure Lift where
  u : D → L.I → L.B
  inside : D → ∀ k, P.Assign (R.b k) → L.B
  positive : ∀ i, 0 < lead q S T i
  size : ∀ i, ∀ᶠ k in L.u, (L.lab k).av (u i k) = Real.exp (-(lead q S T i / L.b k))
  good : ∀ i, ∀ᶠ k in L.U, (R.env k).Typed (P.win i).cut.I (inside i k.1) ∧
    ∀ x, inside i k.1 x ∈ (L.lab k.1).S k.2
  actual : ∀ i, ∀ᶠ k in L.U, H.y i 0 k = fun x => L.red k (inside i k.1 x)

variable {H} (E : H.Lift)

def Lift.output (i : D) (k : L.I) (x : P.Assign (R.b k)) :=
  E.u i k * E.inside i k x

variable [Profiles] [Bose]

theorem Lift.represent (i : D) :
    (H.call i).Realizes (fun k =>
      (Leg.power (L.series.lab k) (E.output i k.1)).atSite (up (height S.h T))) := by
  rw [call,Probe.read_congr (H.typed i 0) (E.actual i)]
  exact L.realizes_hinge (t := height S.h T) (E.positive i) (E.size i) (E.good i)

variable [Costs]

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
theorem Lift.upper (hm : M.Ready q T) (hl : R.live = true) (hz : S.γ = 0)
    {ε : ℝ}
    (hsp : ∑ i, (M.G i).cost (q i) L T (P.win i).cut ≤
      (∑ i, Sensor.toll L (P.win i).cut.J ((S.spine i).curve 0 T).resid) -
        const L.U (S.savings q - ε)) :
    R.heard E.output - P.baseline S.h T L R.b ≤ const L.u (P.cost L S.δ - (S.savings q - ε)) := by
  have hb := ((Read.cost_mono (E.selected hm)).trans (H.price hm).cost).trans
    (add_le_add le_rfl hsp)
  rw [E.heard_eq,← R.excess_eq M hz,← add_sub_assoc,R.paid_cost hl] at hb
  rw [← outer_le (v := LocalModel.U L.B),map_sub,outer_const,← R.backing_eq hz,
    sub_le_iff_le_add,map_sub]
  exact hb.trans_eq (by abel)

end Play
end Run
end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule
end

/-!
# 整列传递所需的统一底与秩

允许不同列属于不同扇区。每列的阶只由同一层的频率比较产生。
把最低输入的偏移和所有本地修正所需的分数一次选定。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Sensor.Ridge ProbeCalculus OAI.NumberTheory.Transcendence.Arith
open Filter Finset Asymptotic
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  (P : Mux K A J D N) (v : FinPlace K)

def scene : Schedule P v 0 := ⟨1,one_pos,0,0⟩

theorem quiet : (P.scene v).γ = 0 := by
  funext i a
  simp [scene,Schedule.γ,Win.slope]

theorem center (i : D) (T κ : ℝ) (ρ : D → Fin (N+1) → ℝ) :
    Schedule.Run.lead (accum κ ρ) (P.scene v) T i = P.shifted T κ ρ i 0 := by
  rw [Schedule.Run.lead,shifted_zero]
  change 1*T^2*(P.base i).lo + (rate (P.base i) 0 * (1*T) + accum κ ρ i 0) = _
  rw [accum_zero]
  ring

theorem next_step (i : D) (T κ : ℝ) (ρ : D → Fin (N+1) → ℝ) (j : Fin N) :
    Ladder.stepScore ((P.scene v).spine i) (accum κ ρ i) T j = P.rateAt T κ ρ j i := by
  rw [Ladder.stepScore,rateAt,shifted_next]
  change rate (P.base i) (j.val+1) * (1*T) + accum κ ρ i j.succ -
    (rate (P.base i) j.val * (1*T) + accum κ ρ i j.castSucc) = _
  rw [rate_succ,lo_succ,← accum_step κ ρ i j]
  ring

variable [Fintype D]

theorem setup (hs : ∀ i k, P.start i = P.start k)
    (hw : ∀ i, (P.win i).cut.J = (P.win i).cut.I)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : (P.scene v).ArrayPlan, ∀ i, (M.G i).R = R ∧
      (M.G i).rank = P.position R i := by
  obtain ⟨b,hb⟩ := (Set.finite_range fun i => 1 / (P.base i).lo).bddAbove
  obtain ⟨a,ha⟩ := (Set.finite_range fun t : D × Fin N => P.top t.1 t.2).bddBelow
  let m := min 0 a
  let l := 1 / max 1 b
  let F := R * Fintype.card D / l - m
  have hl : 0 < l := one_div_pos.mpr (lt_max_of_lt_left one_pos)
  have hl' (i) : l ≤ (P.base i).lo := by
    have hr : 1 / (P.base i).lo ≤ max 1 b :=
      (hb (Set.mem_range_self i)).trans (le_max_right ..)
    simpa only [l,one_div,inv_inv] using
      one_div_le_one_div_of_le (one_div_pos.mpr (P.base i).pos) hr
  have hm : m ≤ 0 := min_le_left ..
  have hm' (i j) : m ≤ P.top i j :=
    (min_le_right ..).trans (ha (Set.mem_range_self (i,j)))
  have htop (i j) : m ≤ ((P.scene v).spine i).top j := by
    cases j using Fin.lastCases with
    | last => rw [Trajectory.last]; exact hm
    | cast j => rw [Schedule.spine_top]; exact hm' i j
  have hr (i j) : P.position R i j / l ≤ F + m := by
    rw [show F + m = R * Fintype.card D / l from sub_add_cancel ..]
    exact div_le_div_of_nonneg_right (P.position_le hR i j) hl.le
  let G (i : D) : Ladder ((P.scene v).spine i) :=
    { l, pos := hl, low := hl' i
      large := by rw [Schedule.spine,Schedule.off_core]; exact P.start_gt i
      F, R, rank := P.position R i
      good := P.position_nonneg hR i
      room := fun j => (hr i j).trans (add_le_add le_rfl (htop i j)) }
  obtain ⟨d,hd⟩ := (Set.finite_range fun t : D × Fin N =>
    Ladder.premium ((P.scene v).spine t.1) t.2 m).bddAbove
  refine ⟨{
    G
    sync := fun i k => ⟨rfl,rfl,?_,rfl⟩
    m
    low := hm
    underneath := hm'
    room := hr
    calm := ?_
    full := hw
    d := max 1 d
    pos := lt_max_of_lt_left one_pos
    margin := fun i j => (hd (Set.mem_range_self (i,j))).trans (le_max_right ..) },
    fun i => ⟨rfl,rfl⟩⟩
  · simp only [Schedule.spine,Schedule.off_core,hs i k]
  · intro i
    simp [scene,Win.slope]

theorem savings_eq (κ : ℝ) (ρ : D → Fin (N+1) → ℝ) (M : (P.scene v).ArrayPlan) :
    (P.scene v).savings (accum κ ρ) = κ * P.rebate ρ := by
  rw [Schedule.savings,rebate,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Ladder.cutback,M.full i]
  exact P.per_column κ ρ i

variable {P v} {R T κ : ℝ} {ρ : D → Fin (N+1) → ℝ}
  {M : (P.scene v).ArrayPlan}

theorem channel_fee (hG : ∀ i, (M.G i).R = R ∧ (M.G i).rank = P.position R i)
    (hE : P.Separated T κ R ρ M.d) (j : Fin N) (i a : D)
    (ht : P.freq (j.val+1) i = P.freq (j.val+1) a → i = a) :
    (M.G i).tariff (M.G a) (accum κ ρ i) (accum κ ρ a) T j ≤ P.allowance T κ R ρ j i a := by
  rw [Ladder.tariff,next_step,next_step,(hG i).1,(hG i).2,(hG a).2]
  exact hE.fee j i a ht

theorem channel_ok {L : ScaledModel v 0} {j : Fin N} {i a : D}
    (hG : ∀ i, (M.G i).R = R ∧ (M.G i).rank = P.position R i)
    (hE : P.Separated T κ R ρ M.d)
    (ht : P.freq (j.val+1) i = P.freq (j.val+1) a → i = a)
    {c : L.I → L.B} (hc : L.Weak c (P.allowance T κ R ρ j i a)) :
    ∃ d : ℝ, 0 < d ∧ L.Weak c d ∧
      (M.G i).tariff (M.G a) (accum κ ρ i) (accum κ ρ a) T j ≤ d :=
  ⟨_,M.pos.trans_le (hE.low j i a),hc,channel_fee hG hE j i a ht⟩

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Sensor.Ridge ProbeCalculus OAI.NumberTheory.Transcendence.Arith
open Gauss Filter Finset Asymptotic
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  (P : Mux K A J D N) (v : FinPlace K) [Fintype D] [Fintype J]
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {e : K →+* F}
  {S : Gauss.PriceSystem e} (Z : Zoom S) {T : ℝ}

def showing (h : (P.scene v).OK T) : (P.scene v).Run T (Z.coldLab v) where
  ok := h
  live := true
  b k := Z.b k
  scale := ⟨1,one_pos,fun _ => (one_mul _).symm⟩
  F := F
  e := e
  σ := S.arena.emb
  emb := rfl
  z k i t := ((Z.coldLab v).lab k).lab.scl (P.score 1 T 0 0 i t / Z.b k)
  av k _ _ := ((Z.coldLab v).lab k).lab.av_scl _

variable [Finite X] [Nonempty X] [Profiles] [Bose] [Costs]

set_option maxHeartbeats 2650000 in
theorem gain (hs : S.Valid) (hf : SensorFormula)
    (M : (P.scene v).ArrayPlan) (κ : ℝ) (ρ : D → Fin (N+1) → ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ (h : (P.scene v).OK T)
      (H : (P.showing v Z h).Play M (accum κ ρ)) (E : H.Lift),
      (show Asymptotic Z.U from (P.showing v Z h).heard E.output) - P.static_price Z T ≤
        const Z.U (-(κ*P.rebate ρ) + ε) := by
  filter_upwards [P.static_near Z hf hs v _ (half_pos he),M.ready (accum κ ρ),
    Ridge.together (v := v) (κ := 0) M.G (accum κ ρ) (fun i => (P.win i).cut)
      (half_pos he)] with T ht hm hc
  intro h H E
  have hu : (show Asymptotic Z.U from (P.showing v Z h).heard E.output) - P.common Z T v ≤
      const Z.U (P.cost (Z.coldLab v) 0 - ((P.scene v).savings (accum κ ρ) - ε/2)) :=
    E.upper hm rfl (P.quiet v) (hc (Z.coldLab v))
  have hb := sub_le_sub hu ht.lower
  rw [sub_sub_sub_cancel_right,← map_sub,P.savings_eq v κ ρ M] at hb
  exact hb.trans_eq (congrArg _ (by ring))

end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end FileGBActor

section FileGBMarket
/-!
# 变形多项式在同一个零尺度模型内的模拟

对每个位置读取同一套变量。在缩放模型里只约化整项，
不约化单独的负分数变量。全部估计都在原试验的分配空间上进行。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Sensor.Ridge Gauss OAI.NumberTheory.Transcendence.Arith
open Filter Finset Asymptotic
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Finite X] [Nonempty X] [Fintype D] [Fintype J]
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
  {e : K →+* F} {S : Gauss.PriceSystem e}

structure Performance (P : Mux K A J D N) (Z : Zoom S) (v : FinPlace K)
    (T κ M : ℝ) (ρ : D → Fin (N+1) → ℝ) where
  U : Bank D N F
  f : K →+* F
  ok : (P.scene v).OK T
  plan : (P.scene v).ArrayPlan
  ranks : ∀ i, (plan.G i).R = κ*M+1 ∧ (plan.G i).rank = P.position (κ*M+1) i
  sep : P.Separated T κ (κ*M+1) ρ (plan.d+1)
  price : 0 ≤ κ*M

namespace Performance
variable {P : Mux K A J D N} {Z : Zoom S} {v : FinPlace K} {T κ M : ℝ}
  {ρ : D → Fin (N+1) → ℝ}
  (C : P.Performance Z v T κ M ρ)

abbrev run := P.showing v Z C.ok

def carry (i : D) (j : Fin (N+1)) (k : Z.I) (x : P.Assign (Z.b k)) :=
  C.U.pulse P e C.f S.arena.emb (P.point S.arena T κ M ρ (Z.b k))
    (1 - P.diagonal S.arena T κ M ρ (Z.b k)) x j i

def tx (i : D) (j : Fin N) (a : D) (k : Z.I) :=
  C.U.via P (P.point S.arena T κ M ρ (Z.b k)) (1 - P.diagonal S.arena T κ M ρ (Z.b k)) j i a

def rawLocal (i : D) (j : Fin N) (k : Z.I) (x : Packet D X (Z.b k)) :=
  C.U.localValue P e C.f S.arena.emb (P.point S.arena T κ M ρ (Z.b k))
    (1 - P.diagonal S.arena T κ M ρ (Z.b k)) j i x

def readLocal (i : D) (j : Fin N) (k : (Z.coldLab v).ι) (x : C.run.Bundle k) :=
  (Z.coldLab v).red k ((show (Z.coldLab v).B from C.rawLocal i j k.1 x) /
    (show (Z.coldLab v).B from (Z.coldLab v).chip C.plan.d k.1))

def response (i : D) (j : Fin (N+1)) : C.run.Tone :=
  fun k x => (Z.coldLab v).red k (C.carry i j k.1 x)

theorem read_typed (i : D) (j : Fin N) (k : (Z.coldLab v).ι) :
    (C.run.env k).Typed (P.win i).cut.I (fun x => C.readLocal i j k (C.run.bundle j k x)) := by
  intro x y h
  have hh := C.U.local_typed P e C.f S.arena.emb (P.point S.arena T κ M ρ (Z.b k.1))
    (1-P.diagonal S.arena T κ M ρ (Z.b k.1)) j i h
  exact congrArg (fun a : (Z.coldLab v).B => (Z.coldLab v).red k
    (a / (show (Z.coldLab v).B from (Z.coldLab v).chip C.plan.d k.1))) hh

theorem carry_typed (i : D) (j : Fin (N+1)) (k : (Z.coldLab v).ι) :
    (C.run.env k).Typed (P.win i).cut.I (C.carry i j k.1) :=
  C.U.pulse_typed P e C.f _ _ _ j i

theorem shape : P.Separated T κ (κ*M+1) ρ C.plan.d := by
  refine ⟨C.sep.nonneg,?_,C.sep.gap⟩
  intro i j
  exact (add_le_add (lt_add_one _).le le_rfl).trans (C.sep.high i j)

theorem connected_tx (i : D) (j : Fin N) (a : D) (h : C.tx i j a ≠ 0) :
    P.connected j i a := by
  by_contra hn
  apply h
  funext k
  rw [tx,Bank.via,ite_eq_right hn,Pi.zero_apply]

variable [Algebra.IsAlgebraic ℚ F]

theorem rated :
    ∀ᶠ k in Z.U, C.U.AtPrice P S T κ M (C.plan.d+1) ρ (Z.b k) (S.lab (Z.cold v k)) :=
  C.U.at_zoom Z v C.sep (add_nonneg C.plan.pos.le zero_le_one) C.price

theorem tx_weak (i : D) (j : Fin N) (a : D) :
    (Z.coldLab v).Weak (C.tx i j a) (P.allowance T κ (κ*M+1) ρ j i a) := by
  filter_upwards [C.rated] with k hk
  unfold Bank.AtPrice at hk
  exact hk.via_grade j i a

theorem tx_signal (i : D) (j : Fin N) (a : D) (h : C.tx i j a ≠ 0) :
    (P.win a).cut = (P.win i).cut ∧ ∃ d : ℝ, 0 < d ∧ (Z.coldLab v).Weak (C.tx i j a) d ∧
      (C.plan.G i).tariff (C.plan.G a) (accum κ ρ i) (accum κ ρ a) T j ≤ d := by
  have hc := C.connected_tx i j a h
  exact ⟨hc.1,channel_ok C.ranks C.shape hc.2 (C.tx_weak i j a)⟩

theorem tx_member : ∀ᶠ k : (Z.coldLab v).ι in (Z.coldLab v).U,
    ∀ i j a, C.tx i j a k.1 ∈ ((Z.coldLab v).lab k.1).S k.2 :=
  eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun a =>
    (C.tx_weak i j a).reduces (C.plan.pos.trans_le (C.shape.low j i a))

theorem local_match : ∀ᶠ k : (Z.coldLab v).ι in (Z.coldLab v).U, ∀ i j x,
    (Z.coldLab v).Match k (C.rawLocal i j k.1 x)
      ((Z.coldLab v).red k ((Z.coldLab v).chip C.plan.d k.1) * C.readLocal i j k x) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (Z.coldLab v).split_chip C.plan.pos (C.rawLocal i j) ?_
  filter_upwards [C.rated] with k hk
  exact fun x => hk.local_score C.f j i x

def expanded (i : D) : Fin (N+1) → C.run.Tone :=
  Fin.lastCases (C.run.tail i) (fun j => C.run.initial i j +
    C.run.bump j ((Z.coldLab v).chip C.plan.d) (C.readLocal i j) +
    C.run.combine (C.tx i j) (fun a => C.response a j.succ))

theorem note_match {k : (Z.coldLab v).ι}
    (hs : ∀ x : Seed (Z.b k.1:ℝ), (Z.coldLab v).Match k (S.arena.emb (Seed.value F x))
      ((Z.coldLab v).red k (S.arena.emb (Seed.value F x))))
    (i : D) (j : Fin N) (x : C.run.Data k) :
    (Z.coldLab v).Match k (S.arena.emb (P.note e (P.parcel j x) i))
      (C.run.initial i j k x) := by
  let L := Z.coldLab v
  let z := (P.win i).x (x.1 (P.page i j))
  have hw : L.Match k (S.arena.emb (e z)) (L.glob k z) :=
    ⟨L.emb_mem z _ _,L.red_emb ..⟩
  rw [note,map_add]
  exact hw.add (hs (x.2 ⟨i,j.castSucc,P.core i⟩))

set_option maxHeartbeats 1400000 in
theorem reduces : ∀ᶠ k : (Z.coldLab v).ι in (Z.coldLab v).U, ∀ j i x,
    (Z.coldLab v).Match k (C.carry i j k.1 x) (C.expanded i j k x) := by
  filter_upwards [C.tx_member,C.local_match,
    (Z.coldLab v).seed_mem S.arena.emb (fun k => Z.b k)] with k ht hc hs
  intro j
  induction j using Fin.reverseInduction with
  | last =>
    intro i x
    unfold carry expanded
    erw [Bank.last_pulse,Fin.lastCases_last]
    exact hs _
  | cast j ih =>
    intro i x
    unfold carry expanded
    erw [Bank.pulse_step,Fin.lastCases_castSucc,Pi.add_apply,Pi.add_apply]
    refine ((C.note_match hs i j x).add (hc i j (P.parcel j x))).add ?_
    unfold Schedule.Run.combine
    refine ScaledModel.Match.all fun a => ?_
    exact (ScaledModel.Match.of_mem (L := Z.coldLab v) (k := k) (ht i j a)).mul
      (ScaledModel.Match.of_mem (L := Z.coldLab v) (k := k) (ih a x).1)

theorem represented (i : D) (j : Fin (N+1)) :
    ∀ᶠ k in (Z.coldLab v).U, C.response i j k = C.expanded i j k :=
  C.reduces.mono fun _ hk => funext fun x => (hk j i x).2

def play : C.run.Play C.plan (accum κ ρ) where
  y := C.response
  c _ _ := (Z.coldLab v).chip C.plan.d
  f := C.readLocal
  move := C.tx
  local_price _ _ := (Z.coldLab v).chip_weak _
  typed_f i j := Eventually.of_forall (C.read_typed i j)
  toll := C.tx_signal
  end_eq i := by
    filter_upwards [C.represented i (Fin.last N)] with k h
    rw [h,expanded,Fin.lastCases_last]
  step_eq i j := by
    filter_upwards [C.represented i j.castSucc] with k h
    rw [h,expanded,Fin.lastCases_castSucc]
    rfl

def leadEdge (_C : P.Performance Z v T κ M ρ) (i : D) (k : Z.I) :=
  P.point S.arena T κ M ρ (Z.b k) (Bank.V i 0)

include C in
theorem lead_pos (i : D) :
    0 < Schedule.Run.lead (accum κ ρ) (P.scene v) T i := by
  rw [center]
  exact (add_pos_of_pos_of_nonneg (add_pos C.plan.pos one_pos) C.sep.nonneg).trans_le
    (C.sep.high i 0)

def lift : C.play.Lift where
  u := C.leadEdge
  inside i := C.carry i 0
  positive := C.lead_pos
  size i := by
    refine Eventually.of_forall fun k => ?_
    rw [center]
    exact P.point_av S.arena T κ M ρ (Z.b k) (S.generic_lab (Z.cold v k)) i 0
  good i := C.reduces.mono fun k hk => ⟨C.carry_typed i 0 k,fun x => (hk 0 i x).1⟩
  actual _ := Eventually.of_forall fun _ => rfl

theorem output_eq (i : D) (k : Z.I) (x : P.Assign (Z.b k)) :
    C.lift.output i k x = S.arena.eval (P.targetWeight T κ M ρ (Z.b k))
      (C.U.output P e C.f (Z.b k) i x) := by
  rw [Bank.evaluated]
  rfl

end Performance
end OAI.NumberTheory.Beal.WindowPrice.Mux
end

/-!
# 从实际混列到共同价

同一张系数表同时进入零尺度模型的读数和无穷处的矩阵。
变形的价格按原试验直接相减，并在所有嵌入上同时取到误差界。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Gauss OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith Finset Filter Asymptotic
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Finite X] [Nonempty X] [Fintype D] [Fintype J]
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]
  {e : K →+* F} {S : Gauss.PriceSystem e}
  (P : Mux K A J D N) (Z : Zoom S)
  (U : (K →+* ℂ) → Bank D N F) (f : (K →+* ℂ) → K →+* F)
  (T κ : ℝ) (M : (K →+* ℂ) → ℝ) (ρ : (K →+* ℂ) → D → Fin (N+1) → ℝ)

def instruments (e : K →+* F) (n : ℕ) (σ : K →+* ℂ) :=
  (U σ).output P e (f σ) n

def weights (n : ℕ) (σ : K →+* ℂ) := P.targetWeight T κ (M σ) (ρ σ) n

section
variable [∀ n : ℕ, Fintype (P.Assign n)]

def movement (S : Gauss.PriceSystem e) (n : ℕ) :=
  Exchange.change (P.cumulative_trial T e n) (P.instruments U f e n)
    (P.zero_weight T n) (P.weights T κ M ρ n) S

set_option maxHeartbeats 1100000 in
theorem Performance.reading {v : FinPlace K} (σ : K →+* ℂ)
    (C : P.Performance Z v T κ (M σ) (ρ σ)) (hu : C.U = U σ) (hf : C.f = f σ) :
    Exchange.raw (ν := P.Nodes) (X := fun n => P.Assign n) Z (P.cumulative_trial T e)
      (P.instruments U f e) (P.weights T κ M ρ) v σ = C.run.heard C.lift.output := by
  have he : C.lift.output = fun i k x => S.arena.eval (P.weights T κ M ρ (Z.b k) σ)
      (P.instruments U f e (Z.b k) σ i x) := by
    funext i k x
    refine (C.output_eq i k x).trans ?_
    rw [hu,hf]
    rfl
  rw [he]
  rfl

variable [Profiles] [Bose] [Costs] (v : FinPlace K) (hs : S.Valid) (hf : SensorFormula)
  (ht : ∀ i k, P.start i = P.start k) (hw : ∀ i, (P.win i).cut.J = (P.win i).cut.I)
  (hm : ∀ σ, 0 ≤ κ * M σ)

include v hs hf ht hw hm

set_option maxHeartbeats 1300000 in
theorem movement_le {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ σ,
      Asymptotic.mk Z.U (fun j => P.movement U f T κ M ρ S (Z.b j) σ) ≤
        const Z.U (-(κ*P.rebate (ρ σ)) + ε) ∧
      ∀ n : ℕ, 0 < n → ∀ i x, S.cold.av (S.arena.eval (P.weights T κ M ρ n σ)
        (P.instruments U f e n σ i x)) ≤ 1 := by
  refine eventually_all.mpr fun σ => ?_
  obtain ⟨L,hL⟩ := P.setup v ht hw (add_nonneg (hm σ) zero_le_one)
  filter_upwards [(P.scene v).eventually_ok,
    P.separated κ (ρ σ) (add_nonneg (hm σ) zero_le_one) (L.d+1),
    P.gain v Z hs hf L κ (ρ σ) he] with T ho hd hg
  let C : P.Performance Z v T κ (M σ) (ρ σ) := ⟨U σ,f σ,ho,L,hL,hd,hm σ⟩
  constructor
  · refine (Exchange.change_le (ν := P.Nodes) (X := fun n => P.Assign n)
      Z (P.cumulative_trial T e) (P.instruments U f e) (P.zero_weight T)
      (P.weights T κ M ρ) hs v σ ?_).trans ?_
    · filter_upwards [C.rated] with j hj
      exact hj.sound (f σ)
    · rw [Performance.reading P Z U f T κ M ρ σ C rfl rfl]
      exact hg ho C.play C.lift
  · intro n hn
    exact ((U σ).at_cold S hn hd (add_nonneg L.pos.le zero_le_one) (hm σ)).sound (f σ)

end
end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Gauss OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith Finset Filter Asymptotic
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Finite X] [Nonempty X] [Fintype D] [Fintype J]
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]
  {e : K →+* F} {S : Gauss.PriceSystem e}
  (P : Mux K A J D N) (Z : Zoom S) (V : Finset (FinPlace K))
  (U : (K →+* ℂ) → Bank D N F) (f : (K →+* ℂ) → K →+* F)
  {κ : ℝ} (hk : 0 < κ) (M : (K →+* ℂ) → ℝ)
  (ρ : (K →+* ℂ) → D → Fin (N+1) → ℝ) (α : D → ℝ) (B : ℝ)

def matrices (S : Gauss.PriceSystem e) : Prop :=
  letI useAssign (b : ℝ) : Fintype (P.Assign b) := Fintype.ofFinite _
  ∀ δ : ℝ, 0 < δ → ∀ᶠ T in atTop, ∀ q : ℝ, ∀ hq : 0 ≤ q, ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y)
      (G : (K →+* ℂ) → (P.cumulative_trial T e n).MatrixCoeff)
      (L W : (K →+* ℂ) → ℝ) (sign : Y → P.Nodes n → Bool),
      (P.cumulative_trial T e n).Bounds e (P.run_params V hk hq T ρ α hn) G M L W sign ∧
      (∀ σ x j, Deform.close (G σ x j) = (P.cumulative_trial T e n).gears.coeff x j) ∧
      (∀ σ j, (fun x => G σ x j) ∈ envelope S.arena S.cold (P.weights T κ M ρ n σ)
        (P.instruments U f e n σ)) ∧
      (𝔼 σ, L σ) ≤ n*(B+δ)

set_option maxHeartbeats 1700000 in
theorem attainable (v : FinPlace K) (hs : S.Valid)
    (ht : ∀ i k, P.start i = P.start k) (hw : ∀ i, (P.win i).cut.J = (P.win i).cut.I)
    (hm : ∀ σ, 0 ≤ κ * M σ) (h : P.matrices V U f hk M ρ α B S) :
    P.Runs Z V κ α (fun σ => -(κ*P.rebate (ρ σ))) B := by
  let _ : Cone.Costs := Cone.costs
  let _ : Bose := bose
  let _ : Profiles := profiles
  have hf : SensorFormula := fun Q => sensorFormula Q
  letI useAssign (b : ℝ) : Fintype (P.Assign b) := Fintype.ofFinite _
  intro ε he
  filter_upwards [P.movement_le Z U f κ M ρ v hs hf ht hw hm he,
    h (ε/κ) (div_pos he hk)] with T hc hT
  intro q hq
  refine ⟨P.movement U f T κ M ρ S,fun n => n*(B+ε/κ),fun σ => (hc σ).1,?_,?_⟩
  · rw [← mk_const,mk_le]
    intro η hη
    refine Eventually.of_forall fun j => le_trans (le_of_eq ?_) (le_add_of_nonneg_right hη.le)
    have hj := Z.b_pos_real j
    field_simp
    <;> ring
  filter_upwards [hT q hq,eventually_gt_atTop 0] with n ha hn
  obtain ⟨Y,fi,ne,G,L,W,sign,hb,hg,hm',hp⟩ := ha hn
  letI := fi
  letI := ne
  have hr : Exchange.Reduced S (P.cumulative_trial T e n) (κ/n) (P.zero_weight T n)
      (P.final_weight T α (κ/(1+q)) n) :=
    fun _ z => P.sample_reduced T α (by positivity) hn z
  obtain ⟨E⟩ := Exchange.sample (T := P.cumulative_trial T e n) (P.instruments U f e n)
    (div_pos hk (Nat.cast_pos.mpr hn)) hq (a := fun σ => P.row_weight T κ (ρ σ) n)
    (h := up (height 1 T)) (fun _ => rfl) hr hb hg (fun σ => (hc σ).2 n hn) hm'
  exact ⟨{ E with height := E.height.trans hp }⟩

end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end FileGBMarket

section FileGBPanel
/-!
# 将第一层三角矩阵和相位修正接到原始幂指标

每项修正都减去常数项。首层只准严格低频的输入混到高频的输出。
权重门槛与幂试验的大小无关。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss Gauss.Deform Gauss.Hermite OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith Filter Finset
open Real (exp)
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Finite X] [Nonempty X] [Fintype D] [Fintype J]
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
  {e : K →+* F} (S : Gauss.PriceSystem e)
  (P : Mux K A J D N) (n : ℕ)

def tailPoly (p : Part D N F) := p - MvPolynomial.C p.constantCoeff

theorem tail_zero (p : Part D N F) : (tailPoly p).constantCoeff = 0 := by
  simp [tailPoly]

theorem tail_add (p q : Part D N F) : tailPoly (p+q) = tailPoly p + tailPoly q := by
  simp only [tailPoly,map_add]
  ring

theorem tail_mul_X (p : Part D N F) (a : Axis D N) :
    tailPoly (p*MvPolynomial.X a) = p*MvPolynomial.X a := by
  simp [tailPoly]

variable (w : P.Nodes n → ℝ) (L : ℝ)

set_option maxHeartbeats 730000 in
theorem wire_size (hL : 0 ≤ L) (hw : ∀ i, L ≤ w (.inl i)) (p : Part D N F) :
    size S w L (P.wire F n p) ≤ 1 ∧ size S w L (P.wire F n (tailPoly p)) ≤ exp (-L) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show tailPoly (MvPolynomial.C a : Part D N F) = 0 by simp [tailPoly],
      map_zero,wire,MvPolynomial.eval₂Hom_C]
    exact ⟨size_C ..,by rw [size,map_zero,map_zero];exact (Real.exp_pos _).le⟩
  | add p q h k =>
    rw [tail_add,map_add,map_add]
    exact ⟨(size_add ..).trans (max_le h.1 k.1),(size_add ..).trans (max_le h.2 k.2)⟩
  | mul_X p a h =>
    rw [tail_mul_X,map_mul,show P.wire F n (MvPolynomial.X a) = edge (.inl a) by
      rw [wire,MvPolynomial.eval₂Hom_X'],size_mul,size_edge]
    have hu := (mul_le_mul_of_nonneg_right h.1 (Real.exp_pos (-(w (.inl a)))).le).trans_eq
      (one_mul _)
    have ht := hu.trans (Real.exp_le_exp.mpr (neg_le_neg (hw a)))
    exact ⟨ht.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL)),ht⟩

def adjust (p : Part D N F) : Poly (P.Nodes n) F :=
  knob (P.Nodes n) F * P.wire F n (tailPoly p)

theorem adjust_close (p : Part D N F) : close (P.adjust n p) = 0 := by
  rw [adjust,map_mul,close_knob,zero_mul]

theorem adjust_size (hL : 0 ≤ L) (hw : ∀ i, L ≤ w (.inl i)) (p : Part D N F) :
    size S w L (P.adjust n p) ≤ 1 :=
  perturb_small S w L hL (P.wire_size S n w L hL hw p).2

structure Panel (D : Type) (N : ℕ) (F : Type) [Field F] where
  c : D → D → F
  h : D → Part D N F
  z : D → D → Part D N F
  gain : Part D N F

namespace Panel
variable (B : Panel D N F) (U : Bank D N F) (ι f : K →+* F)

def Triangular : Prop := ∀ i j, B.c i j ≠ 0 → (P.base j).lo < (P.base i).lo

def board : Table D (P.Nodes n) (P.Assign n) F where
  y i := blend (P.portZero n) (U.inlet P ι f n) i (B.c i) (P.wire F n (tailPoly (B.h i)))
  Z i j := P.adjust n (B.z i j)
  φ := 1 + P.adjust n B.gain

theorem recover (T : ℝ) (h₁ : ∀ i, (P.win i).d = 1)
    (h₂ : ∀ i (a : P.Piece i), a = P.core i) (i : D) (x : P.Assign n) :
    close ((B.board P n U ι f).y i x) = P.originalSignal ι n T i x := by
  rw [← U.specialize P ι f n T h₁ h₂,U.carrier_eq,board,blend_close,carriers,map_mul,close_edge]

set_option maxHeartbeats 800000 in
theorem original (T : ℝ) (h₁ : ∀ i, (P.win i).d = 1)
    (h₂ : ∀ i (a : P.Piece i), a = P.core i) (x : P.Assign n)
    (k : ∀ i, (P.cumulative_trial T ι n).idx i) :
    close ((B.board P n U ι f).entry n x k) = (P.cumulative_trial T ι n).gears.coeff x k := by
  have hz (i j) : close ((B.board P n U ι f).Z i j) = 0 := P.adjust_close n _
  have hp : close (B.board P n U ι f).φ = 1 := by
    change close (1 + P.adjust n B.gain) = 1
    rw [map_add,map_one,adjust_close,add_zero]
  let r : D → Fin (Nat.card (P.Assign n)) := k
  refine (Table.original (B.board P n U ι f) n r hz hp x).trans ?_
  change _ = ∏ i : D, (PowerPrice.mark MvPolynomial.X i (r i) :
    MvPolynomial (P.Nodes n) F) * P.originalSignal ι n T i x ^ (r i).val
  exact prod_congr rfl fun i _ => by rw [B.recover P n U ι f T h₁ h₂]

end Panel

namespace Panel
variable (B : Panel D N F) (U : Bank D N F) (f : K →+* F)

set_option maxHeartbeats 800000 in
theorem adapted (ht : B.Triangular P) (hL : 0 ≤ L) (hw : ∀ i, L ≤ w (.inl i))
    (he : ∀ i j, (P.base j).lo < (P.base i).lo → w (P.portZero n j) + L ≤ w (P.portZero n i)) :
    (B.board P n U e f).Adapted S w L (U.output P e f n) := by
  rw [U.carrier_eq]
  refine ⟨fun i => ?_,fun i j => P.adjust_size S n w L hL hw (B.z i j),?_⟩
  · exact blend_mem S w L (P.portZero n) (U.inlet P e f n) i (B.c i) _
      hL (P.wire_size S n w L hL hw (B.h i)).2 (fun j h => he i j (ht i j h))
  · refine (size_add ..).trans (max_le ?_ (P.adjust_size S n w L hL hw B.gain))
    rw [size,map_one,map_one]

theorem belongs (ht : B.Triangular P) (hL : 0 ≤ L) (hw : ∀ i, L ≤ w (.inl i))
    (he : ∀ i j, (P.base j).lo < (P.base i).lo → w (P.portZero n j) + L ≤ w (P.portZero n i))
    (hm : ∀ i a, w (.inr (i,a)) = 0) (k : D → Fin (Nat.card (P.Assign n))) :
    (fun x => (B.board P n U e f).entry n x k) ∈
      envelope S.arena S.cold (put w (-L)) (U.output P e f n) :=
  Table.entry_mem _ _ _ _ _ _ _ hm (B.adapted S P n w L U f ht hL hw he)

end Panel
end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss Gauss.Deform Gauss.Hermite OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith Filter Finset Topology
open Real (exp)
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Finite X] [Nonempty X] [Fintype D] [Fintype J]
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]
  {e : K →+* F} (S : Gauss.PriceSystem e)
  (P : Mux K A J D N) (U : (K →+* ℂ) → Bank D N F)
  (B : (K →+* ℂ) → Panel D N F) (f : (K →+* ℂ) → K →+* F)
  (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ)
  (M : (K →+* ℂ) → ℝ) (ρ : (K →+* ℂ) → D → Fin (N+1) → ℝ)
  (c : ℝ)

def margin (n : ℕ) := overhead D (Nat.card (P.Assign n))

theorem margin_limit : Tendsto (fun n : ℕ => P.margin n / n) atTop (𝓝 0) := by
  have h := P.tends_log_card.comp tendsto_natCast_atTop_atTop
  have ha := (tendsto_const_nhds (x := (2:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [margin,overhead,mul_div_assoc,add_div,Function.comp_def,zero_add,mul_zero]
    using (ha.add h).const_mul (Fintype.card D : ℝ)

theorem margin_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, P.margin n ≤ n * ε := by
  filter_upwards [P.margin_limit.eventually (ge_mem_nhds he),eventually_gt_atTop 0] with n hn hp
  rw [mul_comm]
  exact (div_le_iff₀ (Nat.cast_pos.mpr hp)).mp hn

def penalties (c : ℝ) (i : D) := PowerPrice.alpha c (P.weight i)

def Measured (e : K →+* F) (b : ℝ) : Prop :=
  letI useAssign (a : ℝ) : Fintype (P.Assign a) := Fintype.ofFinite _
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    ∃ W R : (K →+* ℂ) → ℝ, (𝔼 σ, R σ) ≤ b + δ ∧
      ∀ σ, ∀ τ : F →+* ℂ, τ.comp e = σ → ∀ z : ℂ, ‖z‖ = exp (-M σ) →
      ∀ w : P.Nodes n → ℂ, (∀ i j, ‖w (.inl ⟨i,j⟩)‖ = exp (ρ σ i j)) →
        ((B σ).board P n (U σ) e (f σ)).Comparison τ (put w z)
          (exp (-2*c)) (W σ) (R σ)

variable {T q : ℝ} (hq : 0 ≤ q) {n : ℕ} (hn : 0 < n)

def exhibit (e : K →+* F) (n : ℕ) (σ : K →+* ℂ) :=
  ((B σ).board P n (U σ) e (f σ)).entry n

def unflipped (n : ℕ) : Unit → P.Nodes n → Bool := fun _ _ => false

section
variable [Fintype (P.Assign n)] (W R : (K →+* ℂ) → ℝ)

set_option maxHeartbeats 1200000 in
theorem bound_exhibit
    (ha : ∀ σ, ∀ τ : F →+* ℂ, τ.comp e = σ → ∀ z : ℂ, ‖z‖ = exp (-M σ) →
      ∀ w : P.Nodes n → ℂ, (∀ i j, ‖w (.inl ⟨i,j⟩)‖ = exp (ρ σ i j)) →
        ((B σ).board P n (U σ) e (f σ)).Comparison τ (put w z)
          (exp (-2*c)) (W σ) (R σ)) :
    (P.cumulative_trial T e n).Bounds e (P.run_params V hk hq T ρ (P.penalties c) hn)
      (P.exhibit U B f e n) M (fun σ => n*R σ+P.margin n) (fun σ => n*W σ)
      (P.unflipped n) := by
  intro σ τ hτ z hz w hw
  have hr := P.uniform_radius V hk hq T ρ hn σ c
  rw [show (P.run_params V hk hq T ρ (P.penalties c) hn).radius σ = _ from hr] at hw
  have hu := ha σ τ hτ z hz w (fun i j => hw (.inl ⟨i,j⟩))
  obtain ⟨b,hb,hu',hv⟩ := Table.comparison_bound τ
    (fun i k => hw (.inr (i,k))) hu (Real.exp_pos _) hn
  refine ⟨fun _ => b,fun _ => hb,?_,?_⟩
  · intro j x k
    have h : signed (P.unflipped n j) w = w := by
      funext a
      simp [signed,unflipped]
    rw [h]
    exact hu' x k
  rw [Fintype.expect_const]
  exact hv

end

variable (T : ℝ)

theorem early_enough :
    ∀ᶠ T in atTop, ∀ σ, ∀ n : ℕ, 0 < n → ∀ a,
      κ/n*M σ ≤ P.row_weight T κ (ρ σ) n (.inl a) := by
  refine eventually_all.mpr fun σ => ?_
  filter_upwards [P.high κ (ρ σ) (κ*M σ)] with T ht
  rintro n _ ⟨i,j⟩
  change κ/n*M σ ≤ P.shifted T κ (ρ σ) i j/n
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (ht i j) (Nat.cast_nonneg _)

set_option maxHeartbeats 950000 in
theorem all_generated (hm : ∀ σ, 0 ≤ κ*M σ) (ht : ∀ σ, (B σ).Triangular P) :
    ∀ᶠ T in atTop, ∀ n : ℕ, 0 < n → ∀ σ k,
      (fun x => P.exhibit U B f e n σ x k) ∈ envelope S.arena S.cold
        (P.weights T κ M ρ n σ) (P.instruments U f e n σ) := by
  filter_upwards [P.early_enough (κ := κ) M ρ,P.edge_order (κ := κ) ρ M] with T h₁ h₂
  intro n hn σ k
  have hL : 0 ≤ κ/n * M σ := by
    rw [div_mul_eq_mul_div]
    exact div_nonneg (hm σ) (Nat.cast_nonneg _)
  exact (B σ).belongs S P n (P.row_weight T κ (ρ σ) n) (κ/n*M σ) (U σ) (f σ)
    (ht σ) hL (h₁ σ n hn) (fun i j h => h₂ σ i j h n hn) (fun _ _ => rfl) k

set_option maxHeartbeats 1500000 in
theorem assemble (hm : ∀ σ, 0 ≤ κ*M σ) (ht : ∀ σ, (B σ).Triangular P)
    (hd : ∀ i, (P.win i).d = 1) (ha : ∀ i (a : P.Piece i), a = P.core i)
    {b : ℝ} (hc : P.Measured U B f M ρ c e b) :
    P.matrices V U f hk M ρ (P.penalties c) b S := by
  letI useAssign (a : ℝ) : Fintype (P.Assign a) := Fintype.ofFinite _
  intro δ hδ
  filter_upwards [P.all_generated S U B f M ρ hm ht] with T he
  intro q hq
  filter_upwards [hc (δ/2) (half_pos hδ),P.margin_small (half_pos hδ)] with n h hδ'
  intro hn
  obtain ⟨W,R,hR,ha'⟩ := h
  refine ⟨Unit,inferInstance,inferInstance,P.exhibit U B f e n,
    fun σ => n*R σ+P.margin n,fun σ => n*W σ,P.unflipped n,
    P.bound_exhibit (T := T) U B f V hk M ρ c hq hn W R ha',
    fun σ => (B σ).original P n (U σ) e (f σ) T hd ha,he n hn,?_⟩
  rw [Finset.expect_add_distrib,Fintype.expect_const,← Finset.mul_expect]
  linarith only [mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℝ) n),hδ']

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace Goldbach.Arithmetic.Glass.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith WindowPrice WindowPrice.Mux Cone Finset
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Finite X] [Nonempty X] [Fintype D] [Fintype J]
  (Z : Realization K) (P : Mux K A J D N) (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ)
  (ρ : (K →+* ℂ) → D → Fin (N+1) → ℝ) (c : ℝ) (b : ℝ)

def arch : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (U : (K →+* ℂ) → Bank D N (AlgebraicClosure K))
      (B : (K →+* ℂ) → Panel D N (AlgebraicClosure K))
      (f : (K →+* ℂ) → K →+* AlgebraicClosure K)
      (M : (K →+* ℂ) → ℝ), (∀ σ, 0 ≤ M σ) ∧ (∀ σ, (B σ).Triangular P) ∧
        P.Measured U B f M ρ c (algebraMap K (AlgebraicClosure K)) (b+ε)

set_option maxHeartbeats 1600000 in
theorem joint (hs : ∀ i k, P.start i = P.start k)
    (hw : ∀ i, (P.win i).cut.J = (P.win i).cut.I)
    (hd : ∀ i, (P.win i).d = 1) (h : arch P ρ c b) (δ : D → ℝ) :
    Cascade.net Z.Z Z.v₀ hk V P δ + Cascade.raiseBy P Z.Z Z.v₀ δ ≤
      κ*(b + P.fine_budget (P.penalties c) - (𝔼 σ, P.rebate (ρ σ))) := by
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  obtain ⟨L,_⟩ := P.setup Z.v₀ hs hw (le_refl (0:ℝ))
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨U,B,f,M,hm,ht,hc⟩ := h (ε/κ) (div_pos he hk)
  have hm' (σ) := mul_nonneg hk.le (hm σ)
  have ha := P.assemble Z.S U B f V hk M ρ c hm' ht hd L.single hc
  have hr := P.attainable Z.Z V U f hk M ρ (P.penalties c) (b + ε/κ) Z.v₀
    Z.valid hs hw hm' ha
  have hu := Cascade.pure_le P Z.Z Z.v₀ hk V Z.valid Z.core hd hr δ
  rw [Finset.expect_neg_distrib,← Finset.mul_expect] at hu
  have he' : κ*(ε/κ) = ε := mul_div_cancel₀ _ hk.ne'
  linarith only [hu,he']

end Goldbach.Arithmetic.Glass.Realization
end
end FileGBPanel

section FileGBLifted
/-!
# 同一多项式在所有延拓嵌入的值

系数由基域送入代数闭包。共轭用原域的一个自同构记录，
噪声的共轭用单位根的逆元记录。对延拓嵌入只固定它在基域上的限制。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Bank
open Cone Gauss Gauss.Deform NumberField Filter Topology Finset Matrix
open scoped Classical BigOperators Matrix

variable {D K F X J : Type} [Field K] [Field F] {N : ℕ} {A : Env X}
  (P : Mux K A J D N) (U : Bank D N K) (e : K →+* F) (τ : F →+* ℂ)
  (w : Axis D N → ℂ) (u : ℂ)

def lift : Bank D N F where
  single j i k a := MvPolynomial.map e (U.single j i k a)
  double j i k a b := MvPolynomial.map e (U.double j i k a b)
  direct j i k a := MvPolynomial.map e (U.direct j i k a)
  dual j i k a := MvPolynomial.map e (U.dual j i k a)

variable [Fintype D]

theorem lift_via (j : Fin N) (i k : D) :
    (U.lift e).via P (MvPolynomial.eval₂Hom τ w) u j i k =
      U.via P (MvPolynomial.eval₂Hom (τ.comp e) w) u j i k := by
  simp only [via,start,V,linear,higher,lift,apply_ite (MvPolynomial.eval₂Hom _ _),
    map_sum,map_zero,map_mul,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_map_hom]

theorem lift_revise (j : Fin N) (i : D) (x y : D → ℂ) :
    (U.lift e).revise P (MvPolynomial.eval₂Hom τ w) u j i x y =
      U.revise P (MvPolynomial.eval₂Hom (τ.comp e) w) u j i x y := by
  simp only [revise,lift,V,MvPolynomial.eval₂Hom_map_hom,MvPolynomial.eval₂Hom_X']

theorem lift_stream (x : Fin (N+1) → D → ℂ) (y : Fin N → D → ℂ)
    (j : Fin (N+1)) (i : D) :
    (U.lift e).stream P (MvPolynomial.eval₂Hom τ w) u x y j i =
      U.stream P (MvPolynomial.eval₂Hom (τ.comp e) w) u x y j i := by
  revert i
  induction j using Fin.reverseInduction with
  | last => intro i;rw [end_stream,end_stream]
  | cast j ih =>
    intro i
    rw [step_stream,step_stream,jump,jump]
    simp only [lift_revise,lift_via,ih]

end OAI.NumberTheory.Beal.WindowPrice.Mux.Bank
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Gauss Gauss.Deform NumberField Filter Topology Finset Matrix
open Gauss.Quadratic
open scoped Classical BigOperators Matrix ComplexConjugate

variable {D K F X J : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
  {N : ℕ} {A : Env X} (P : Mux K A J D N) (σ : K →+* ℂ)

theorem reflection [IsGalois ℚ K] : ∃ f : K →+* K, ∀ x, σ (f x) = star (σ x) := by
  obtain ⟨f,hf⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq
    (k := ℚ) σ (ComplexEmbedding.conjugate σ) (Subsingleton.elim _ _)
  exact ⟨f.symm.toRingEquiv.toRingHom,fun x => DFunLike.congr_fun hf x⟩

def feed (a : J → X) (v : P.Noise → ℂ) (j : Fin (N+1)) (i : D) :=
  σ (P.carrier true i j a) + v ⟨i,j,P.core i⟩

def seedAt {b : ℝ} (τ : F →+* ℂ) (x : P.Assign b) (a : P.Noise) :=
  τ (Seed.value F (x.2 a))

variable (e f : K →+* F) (τ : F →+* ℂ) (he : τ.comp e = σ)
  (hf : ∀ x, τ (f x) = star (σ x)) {b : ℝ}

include he in
theorem source_at (x : P.Assign b) (j : Fin (N+1)) (i : D) :
    τ (P.source e x j i) = P.feed σ x.1 (P.seedAt τ x) j i := by
  rw [source,map_add,← RingHom.comp_apply,he]
  rfl

include he hf in
theorem reflected_at (x : P.Assign b) (j : Fin N) (i : D) :
    τ (P.reflected f x j i) = star (P.feed σ x.1 (P.seedAt τ x) j.castSucc i) := by
  have he' : ∀ x, τ (e x) = σ x := fun x => DFunLike.congr_fun he x
  rw [← P.source_at σ e τ he,P.head_note,reflected,note,echo,map_add,map_add,map_inv₀,
    star_add,hf,he',Complex.inv_eq_conj (Seed.norm_embedding_value F τ _)]
  rfl

variable [Fintype D] [Finite X] [Nonempty X] [Fintype J]
  (n : ℕ) (w : P.Nodes n → ℂ) (s : ℂ)

theorem wire_at :
    (MvPolynomial.eval₂Hom τ (put w s)).comp (P.wire F n) =
      MvPolynomial.eval₂Hom τ (fun a => w (.inl a)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply,wire,MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_C]
  intro a
  rw [RingHom.comp_apply,wire,MvPolynomial.eval₂Hom_X',edge,
    MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X']
  rfl

include he hf in
theorem inlet_at (U : Bank D N K) (x : P.Assign n) (i : D) :
    MvPolynomial.eval₂Hom τ (put w s) ((U.lift e).inlet P e f n i x) =
      U.stream P (MvPolynomial.eval₂Hom σ (fun a => w (.inl a))) (1-s)
        (P.feed σ x.1 (P.seedAt τ x)) (fun j => star (P.feed σ x.1 (P.seedAt τ x) j.castSucc))
        0 i := by
  have hc : (MvPolynomial.eval₂Hom τ (put w s)).comp MvPolynomial.C = τ := by
    ext1 r
    exact MvPolynomial.eval₂Hom_C .. 
  have hk : MvPolynomial.eval₂Hom τ (put w s) (knob (P.Nodes n) F) = 1-s := by
    rw [knob,map_sub,map_one,MvPolynomial.eval₂Hom_X']
    rfl
  have hx : (fun j => τ ∘ P.source e x j) = P.feed σ x.1 (P.seedAt τ x) :=
    funext fun j => funext fun k => P.source_at σ e τ he x j k
  have hy : (fun j => τ ∘ P.reflected f x j) =
      fun j : Fin N => star (P.feed σ x.1 (P.seedAt τ x) j.castSucc) :=
    funext fun j => funext fun k => P.reflected_at σ e f τ he hf x j k
  rw [Bank.inlet,Bank.inner,Bank.map_pulse,hc,P.wire_at,hk,Bank.pulse,hx,hy,
    Bank.lift_stream,he]

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Gauss Gauss.Deform Gauss.Quadratic Gauss.Hermite NumberField Filter Topology Finset
open Real (exp)
open scoped Classical BigOperators Matrix

variable {D K F X J : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  [Field F] [CharZero F] [IsAlgClosed F] {N : ℕ} {A : Env X}
  [Fintype D] [DecidableEq D] [Fintype J] [Fintype X] [Nonempty X]
  (P : Mux K A J D N) (σ : K →+* ℂ) (B : Chain D N)
  (ρ : D → Fin (N+1) → ℝ) (c : ℝ) (e f : K →+* F) (m n : ℕ)

def stand : Panel D N F where
  c i k := e (Tracks.offDiag B ρ c σ m i k)
  h _ := 0
  z i k := MvPolynomial.map e (Disk.polynomials ρ σ (Tracks.second B c i k) m)
  gain := MvPolynomial.map e (Disk.polynomials ρ σ (Tracks.factor B (P.feed σ)) m)

def castBank : Bank D N F := (Tracks.bank B ρ σ m).lift e

def rack := (P.stand σ B ρ c e m).board P n (castBank σ B ρ e m) e f

theorem stand_triangular {I : Type} {g : D → I} (H : P.Tracks B ρ c g) :
    (P.stand σ B ρ c e m).Triangular P := by
  intro i k h
  exact H.triangular σ m i k fun hk => h (by simp only [stand,hk,map_zero])

variable (τ : F →+* ℂ) (he : τ.comp e = σ)
  (hf : ∀ x, τ (f x) = star (σ x))
  (w : P.Nodes n → ℂ) (s : ℂ) (z : Disk D N)
  (hw : (fun a => w (.inl a)) = fun a => Disk.raw ρ a z)

include he hw in
theorem adjust_at (p : Disk D N → ℂ) :
    MvPolynomial.eval₂Hom τ (put w s) (P.adjust n
      (MvPolynomial.map e (Disk.polynomials ρ σ p m))) =
        Tracks.perturb ρ σ m z (1-s) p := by
  let h := MvPolynomial.eval₂Hom τ (put w s)
  have hk : h (knob (P.Nodes n) F) = 1-s := by
    rw [knob,map_sub,map_one]
    exact congrArg (1 - ·) (MvPolynomial.eval₂Hom_X' ..)
  rw [adjust,map_mul,hk,← RingHom.comp_apply,P.wire_at,hw,tailPoly,map_sub,
    MvPolynomial.eval₂Hom_C,MvPolynomial.constantCoeff_map,MvPolynomial.eval₂Hom_map_hom,
    ← RingHom.comp_apply τ e,he]
  rfl

include he hw in
theorem rack_z (i k : D) :
    MvPolynomial.eval₂Hom τ (put w s) ((P.rack σ B ρ c e f m n).Z i k) =
      Tracks.Z B ρ c σ m z (1-s) i k :=
  P.adjust_at σ ρ e m n τ he w s z hw (Tracks.second B c i k)

include he hw in
theorem rack_gain :
    MvPolynomial.eval₂Hom τ (put w s) (P.rack σ B ρ c e f m n).φ =
      Tracks.gain B ρ σ (P.feed σ) m z (1-s) := by
  rw [rack,Panel.board,stand,map_add,map_one,P.adjust_at σ ρ e m n τ he w s z hw]
  rfl

include he hf hw in
theorem rack_inlet (x : P.Assign n) (i : D) :
    MvPolynomial.eval₂Hom τ (put w s) ((castBank σ B ρ e m).inlet P e f n i x) =
      Tracks.signal P B ρ σ m z (1-s) (P.feed σ x.1 (P.seedAt τ x)) i := by
  rw [castBank,P.inlet_at σ e f τ he hf n w s,hw]
  rfl

include he hf hw in
set_option maxHeartbeats 1000000 in
theorem rack_y (x : P.Assign n) (i : D) :
    MvPolynomial.eval₂Hom τ (put w s) ((P.rack σ B ρ c e f m n).y i x) =
      Tracks.Y P B ρ c σ m z (1-s) (P.feed σ x.1 (P.seedAt τ x)) i := by
  have ht : w (P.portZero n i) = Disk.raw ρ ⟨i,0⟩ z := congrFun hw ⟨i,0⟩
  have h₁ (x : K) : τ (e x) = σ x := DFunLike.congr_fun he x
  have h₂ : MvPolynomial.eval₂Hom τ (put w s) (knob (P.Nodes n) F) = 1-s := by
    rw [knob,map_sub,map_one,MvPolynomial.eval₂Hom_X']
    rfl
  have h₃ : MvPolynomial.eval₂Hom τ (put w s) (edge (P.portZero n i)) = Disk.raw ρ ⟨i,0⟩ z := by
    rw [edge,MvPolynomial.eval₂Hom_X']
    exact ht
  have h₄ (j : D) := P.rack_inlet σ B ρ e f m n τ he hf w s z hw x j
  simp only [rack,Panel.board,stand,blend,carriers,tailPoly,map_sub,map_add,map_mul,map_zero,
    map_sum,h₁,h₂,h₃,h₄,MvPolynomial.eval₂Hom_C,sub_zero,mul_zero,zero_add,Tracks.Y]

include he hf hw in
theorem rack_price {ε : ℝ} (x : P.Assign n)
    (hp : Tracks.Price P B ρ c σ (P.feed σ) ε m z (1-s) x.1 (P.seedAt τ x)) :
    (P.rack σ B ρ c e f m n).Priced τ (put w s) (exp (-2*c)) x
      (B.value (P.feed σ) (Disk.phase z) x.1 (P.seedAt τ x) + ε) := by
  obtain ⟨h,a,hg,hd,ha⟩ := hp
  refine ⟨h,a,?_,?_,ha⟩
  · rw [P.rack_gain σ B ρ c e f m n τ he w s z hw]
    exact hg
  simp_rw [P.rack_y σ B ρ c e f m n τ he hf w s z hw,
    P.rack_z σ B ρ c e f m n τ he w s z hw]
  exact hd

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Gauss Gauss.Deform Gauss.Quadratic Gauss.Hermite NumberField Filter Topology Finset
open Real (exp)
open scoped Classical BigOperators Matrix

variable {D K F X J : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  [Field F] [CharZero F] [IsAlgClosed F] {N : ℕ} {A : Env X}
  [Fintype D] [DecidableEq D] [Fintype J] [Fintype X] [Nonempty X]
  (P : Mux K A J D N) (σ : K →+* ℂ) (B : Chain D N)
  (ρ : D → Fin (N+1) → ℝ) (c : ℝ)

def quoted := (B.ideal (P.feed σ) 0).re / 2

theorem feed_continuous (a : J → X) (j : Fin (N+1)) (i : D) :
    Continuous (fun v => P.feed σ a v j i) :=
  continuous_const.add (continuous_apply _)

theorem feed_linear (a : J → X) (j : Fin (N+1)) :
    LinearNoise (fun _ : Disk D N => fun v => P.feed σ a v j) := by
  intro i
  exact (Noise.Affine.fixed (I := P.Noise) (Ω := Disk D N)
    (c := fun _ => σ (P.carrier true i j a)) continuous_const).add
      (Noise.Affine.letter (I := P.Noise) ⟨i,j,P.core i⟩)

theorem guard_price :
    ∃ W : ℝ, ∀ p : Torus D N, ∀ a v,
      0 ≤ B.value (P.feed σ) (Disk.phase (Disk.circle p)) a v + W := by
  have hc : Continuous (fun z : Disk D N => (B.tilt (P.feed σ) (Disk.phase z)).re) :=
    Complex.continuous_re.comp (Approximation.Algebra.continuous_of_mem
      (B.closed_tilt (P.feed σ) (Disk.normalized (fun _ _ => 0) σ) Disk.phase_le))
  obtain ⟨L,hL⟩ := (isCompact_range hc).bddBelow
  refine ⟨-L,fun p a v => ?_⟩
  have hl : L ≤ (B.tilt (P.feed σ) (Disk.phase (Disk.circle p))).re :=
    hL (Set.mem_range_self _)
  obtain ⟨s,_,_,hq⟩ := B.at_top _ (P.feed σ a v) (Disk.circle_unit p)
  rw [Chain.value,← hq]
  linarith only [s.nonneg,hl]

variable {δ : ℝ}

private theorem mean_pair {A I E : Type} [Fintype A] [Fintype I] [Fintype E]
    (fi : Fintype (A × (I → E))) (f : A → (I → E) → ℝ) :
    (𝔼 p ∈ @Finset.univ (A × (I → E)) fi, f p.1 p.2) =
      𝔼 a : A, 𝔼 b : I → E, f a b := by
  rw [Subsingleton.elim fi (instFintypeProd A (I → E))]
  exact Finset.expect_product (univ : Finset A) (univ : Finset (I → E))
    (fun p => f p.1 p.2)

set_option maxHeartbeats 1000000 in
theorem paid_mean (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ [Fintype (P.Assign n)], ∀ (τ : F →+* ℂ) (z : Disk D N),
      (𝔼 x : P.Assign n, B.value (P.feed σ) (Disk.phase z) x.1 (P.seedAt τ x)) ≤
        P.quoted σ B + δ := by
  have h := B.mean_price (P.feed σ) (Disk.normalized (fun _ _ => 0) σ) Disk.phase_le
    (P.feed_linear σ) hd
  have h₁ := (Seed.tends_cutoff.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)
  filter_upwards [Seed.tiny.eventually h,h₁] with n hn hh
  intro fi τ z
  letI : Fintype (Seed n) := Fintype.ofFinite _
  let g : Seed n → ℂ := fun t => τ (Seed.value F t)
  let z₀ := Disk.phase z
  have hp := mean_pair (A := J → X) (I := P.Noise) (E := Seed n) fi
    (fun a y => B.value (P.feed σ) z₀ a (g ∘ y))
  exact hp.trans_le (hn (Seed n) g (Noise.actual τ hh) z)

variable {I : Type} {g : D → I} {P σ B ρ c} (H : P.Tracks B ρ c g)

def Suitable (P : Mux K A J D N) (σ : K →+* ℂ) (B : Chain D N)
    (ρ : D → Fin (N+1) → ℝ) (c ε : ℝ) (m : ℕ) :=
  ∀ a : J → X, ∀ z : Torus D N, ∀ v : P.Noise → ℂ,
    (∀ i, ‖v i‖ = 1) → ∀ s : ℂ, ‖s‖ = exp (-(m:ℝ)) →
      Tracks.Price P B ρ c σ (P.feed σ) ε m (Disk.circle z) (1-s) a v

include H in
theorem suitable (σ : K →+* ℂ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, P.Suitable σ B ρ c ε m :=
  H.uniform_price σ (P.feed σ) (P.feed_continuous σ) he

variable (e f : K →+* F) {m : ℕ} {ε : ℝ}

set_option maxHeartbeats 1400000 in
theorem measured_at (hm : P.Suitable σ B ρ c ε m) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ [Fintype (P.Assign n)], ∃ W : ℝ, ∀ τ : F →+* ℂ,
      τ.comp e = σ → (∀ x, τ (f x) = star (σ x)) →
      ∀ s : ℂ, ‖s‖ = exp (-(m:ℝ)) → ∀ w : P.Nodes n → ℂ,
      (∀ i j, ‖w (.inl ⟨i,j⟩)‖ = exp (ρ i j)) →
      (P.rack σ B ρ c e f m n).Comparison τ (put w s) (exp (-2*c)) W (P.quoted σ B+ε+δ) := by
  obtain ⟨W,hW⟩ := P.guard_price σ B
  filter_upwards [P.paid_mean (F := F) σ B hd] with n hn
  intro fi
  refine ⟨W,fun τ ht hf s hs w hw => ?_⟩
  obtain ⟨z,hz⟩ := Disk.cover ρ (fun a => w (.inl a)) hw
  let d := Disk.phase (Disk.circle z)
  let a (x : P.Assign n) := B.value (P.feed σ) d x.1 (P.seedAt τ x)
  refine ⟨fun x => a x+ε,fun x => ?_,fun x => ?_,?_⟩
  · have hw' : 0 ≤ a x + W := hW z x.1 (P.seedAt τ x)
    linarith only [hw',he]
  · exact P.rack_price σ B ρ c e f m n τ ht hf w s (Disk.circle z) hz.symm x
      (hm _ z _ (fun i => Seed.norm_embedding_value _ _ _) _ hs)
  rw [expect_add_distrib,Fintype.expect_const,add_right_comm (P.quoted σ B)]
  exact add_le_add (hn τ (Disk.circle z)) le_rfl

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace Goldbach.Arithmetic.Glass.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open OAI.NumberTheory.Transcendence.Arith WindowPrice WindowPrice.Mux Cone Finset Filter
open Gauss.Quadratic
open scoped Classical BigOperators

variable {K X J D I : Type} [Field K] [NumberField K] [IsTotallyComplex K] [IsGalois ℚ K]
  {A : Env X} {N : ℕ} [Fintype X] [Nonempty X] [Fintype D] [DecidableEq D] [Fintype J]
  (P : Mux K A J D N) (B : (K →+* ℂ) → Chain D N)
  (ρ : (K →+* ℂ) → D → Fin (N+1) → ℝ) (c : ℝ)

def quoteMean := 𝔼 σ, P.quoted σ (B σ)

variable {P B ρ c} {g : D → I} (hc : ∀ σ, P.Tracks (B σ) (ρ σ) c g)

include hc

set_option maxHeartbeats 1600000 in
theorem actual_arch : arch P ρ c (quoteMean P B) := by
  let F := AlgebraicClosure K
  let e := algebraMap K F
  choose r hr using (fun σ : K →+* ℂ => reflection σ)
  let f (σ : K →+* ℂ) := e.comp (r σ)
  intro ε he
  obtain ⟨m,hm⟩ := (eventually_all.mpr fun σ => P.suitable (hc σ) σ he).exists
  refine ⟨fun σ => castBank σ (B σ) (ρ σ) e m,
    fun σ => P.stand σ (B σ) (ρ σ) c e m,f,fun _ => m,
    fun _ => Nat.cast_nonneg m,fun σ => P.stand_triangular σ _ _ _ _ _ (hc σ),?_⟩
  letI useAssign (a : ℝ) : Fintype (P.Assign a) := Fintype.ofFinite _
  intro δ hd
  filter_upwards [eventually_all.mpr fun σ =>
    measured_at e (f σ) (hm σ) he hd] with n hn
  choose W hW using fun σ => hn σ
  refine ⟨W,fun σ => P.quoted σ (B σ)+ε+δ,?_,?_⟩
  · rw [expect_add_distrib,Fintype.expect_const,expect_add_distrib,Fintype.expect_const]
    exact le_rfl
  intro σ τ ht
  refine hW σ τ ht ?_
  intro x
  exact (DFunLike.congr_fun ht (r σ x)).trans (hr σ x)

theorem actual_joint (Z : Realization K) (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ)
    (hs : ∀ i k, P.start i = P.start k)
    (hw : ∀ i, (P.win i).cut.J = (P.win i).cut.I)
    (hd : ∀ i, (P.win i).d = 1) (δ : D → ℝ) :
    Cascade.net Z.Z Z.v₀ hk V P δ + Cascade.raiseBy P Z.Z Z.v₀ δ ≤
      κ*(quoteMean P B + P.fine_budget (P.penalties c) - (𝔼 σ, P.rebate (ρ σ))) :=
  Z.joint P V hk ρ c _ hs hw hd (actual_arch hc) δ

end Goldbach.Arithmetic.Glass.Realization
end
end FileGBLifted

section FileGBSettle
/-!
# 原点的二次费用

先在四个根的乘积上取平均。不同列的交叉项消失，带共轭的同列项留下迹。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Noise
open Finset
open scoped Classical BigOperators ComplexConjugate

abbrev Coins (I : Type) := I → Bool × Bool

variable {I : Type} [Fintype I] [DecidableEq I]

theorem grid_mean (b : Bool) (i : I) :
    (𝔼 u : Coins I, turn b (grid (u i))) = 0 := by
  rw [one_coord i (fun a => turn b (grid a)),turn_mean _ exact_grid.first,Complex.ofReal_zero]

theorem grid_second (b : Bool) (i k : I) :
    (𝔼 u : Coins I, turn b (grid (u i)) * grid (u k)) =
      if i = k then (if b then (1:ℂ) else 0) else 0 := by
  have h := exact_grid.both (some (i,b)) (some (k,false))
  cases b <;> simpa [feature,turn,covariance] using h

theorem shifted (b : Bool) (i k : I) (x y : ℂ) :
    (𝔼 u : Coins I, turn b (x + grid (u i)) * (y + grid (u k))) =
      turn b x * y + if i = k then (if b then (1:ℂ) else 0) else 0 := by
  have add (z : ℂ) : turn b (x + z) = turn b x + turn b z := by
    cases b <;> simp [turn]
  simp only [add,add_mul,mul_add,expect_add_distrib,Fintype.expect_const,
    ← mul_expect,← expect_mul,grid_second,grid_mean]
  have h : (𝔼 u : Coins I, grid (u k)) = 0 := grid_mean false k
  rw [h,mul_zero,zero_mul,zero_add,add_zero]

end OAI.NumberTheory.Beal.Gauss.Noise
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic
open Finset Matrix Noise
open scoped Classical BigOperators ComplexConjugate Matrix

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  {N : ℕ}

def form (b : Bool) (A : Mat D) (x : Vec D) : ℂ :=
  ∑ i, ∑ k, A i k * (turn b (x i) * x k)

theorem form_eq (b : Bool) (A : Mat D) (x : Vec D) :
    form b A x = (fun i => turn b (x i)) ⬝ᵥ A *ᵥ x := by
  rw [form,dotProduct]
  refine sum_congr rfl fun i _ => ?_
  change _ = turn b (x i) * ∑ k, A i k * x k
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem mean_form (b : Bool) (A : Mat D) (x : Vec D) {l : D → I} (hl : Function.Injective l) :
    (𝔼 u : Coins I, form b A (fun i => x i + grid (u (l i)))) =
      form b A x + if b then ∑ i, A i i else 0 := by
  simp only [form,expect_sum_comm,← mul_expect,shifted,hl.eq_iff]
  simp only [mul_add,sum_add_distrib]
  cases b <;> simp [mul_ite]

def Node.gram (B : Node D) := B.Hᵀ * B.H
def Node.coupling (B : Node D) := B.Hᵀ * B.gate.C * B.H
def Node.quad (B : Node D) (x : Vec D) :=
  form true B.gram x - form false B.coupling x

def Node.fee (B : Node D) (x : Vec D) : ℝ :=
  (∑ i, B.gram i i).re + (B.quad x).re

theorem dot_pull (A : Mat D) (x y : Vec D) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ Aᵀ *ᵥ y := by
  rw [dotProduct_mulVec,vecMul_transpose]

theorem Node.exact (B : Node D) (x : Vec D) :
    B.quad x = (star (B.H *ᵥ x) ⬝ᵥ B.H *ᵥ x) -
      ((B.H *ᵥ x) ⬝ᵥ B.gate.C *ᵥ B.H *ᵥ x) := by
  rw [quad,form_eq,form_eq,B.realH.commute,dot_pull,dot_pull,gram,coupling]
  simp only [mulVec_mulVec,Matrix.mul_assoc]
  rfl

theorem Node.average (B : Node D) (x : Vec D) {l : D → I} (hl : Function.Injective l) :
    (𝔼 u : Coins I, (B.quad (fun i => x i + grid (u (l i)))).re) = B.fee x := by
  rw [← re_mean,fee]
  simp only [quad,expect_sub_distrib,mean_form _ _ _ hl,if_true,Bool.false_eq_true,if_false,
    Complex.sub_re,Complex.add_re,add_zero]
  ring

theorem Chain.unroll (B : Chain D N) (x : ArrayVec D N) :
    (B.bill 0 x 0).re = energy (B.last *ᵥ x (Fin.last N)) +
      ∑ j : Fin N, ((B.atStep j).quad (x j.castSucc)).re := by
  rw [B.telescope,Complex.add_re,Complex.re_sum]
  refine congrArg₂ _ rfl (sum_congr rfl fun j _ => ?_)
  rw [B.fee_zero,Node.exact]

end OAI.NumberTheory.Beal.Gauss.Quadratic
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Gauss Gauss.Quadratic NumberField Finset Matrix
open Real
open scoped Classical BigOperators Matrix

variable {K X J D I : Type} [Field K] {A : Env X} {N : ℕ}
  (P : Mux K A J D N)

def amount (i : D) (j : Fin (N+1)) := (P.win i).cut.I.mass / P.freq j.val i

theorem amount_pos (i : D) (j : Fin (N+1)) : 0 < P.amount i j :=
  div_pos (P.win i).cut.I.mass_pos (bandAt (P.base i) j.val).pos

theorem amount_first (i : D) : P.amount i 0 = P.weight i := by
  simp [amount,freq,weight]

def principal (p : ℝ) := p*(log p - eulerMascheroniConstant)/2

def changeAt (p q l u : ℝ) := principal p - principal q - (p*log l + q*log u)

def residue (p : ℝ) := (1-eulerMascheroniConstant)*p/2

theorem log_prod {u l : ℂ} {r : ℝ} (h : u*l = (exp r : ℝ)) :
    r = log ‖u‖ + log ‖l‖ := by
  have he := congrArg norm h
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)] at he
  have hn : ‖u‖ * ‖l‖ ≠ 0 := he.symm ▸ (exp_pos r).ne'
  rw [← log_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),he,log_exp]

theorem roll (p ρ l : Fin (N+1) → ℝ) (u : Fin N → ℝ) (c : ℝ)
    (h : ρ 0 = c + log (l 0))
    (ht : ∀ j : Fin N, ρ j.succ = log (u j) + log (l j.succ)) :
    (∑ j, p j * ρ j) =
      p 0 * c + p (Fin.last N) * log (l (Fin.last N)) +
      ∑ j : Fin N, (p j.castSucc * log (l j.castSucc) + p j.succ * log (u j)) := by
  have hh : (∑ j : Fin N, p j.castSucc * log (l j.castSucc)) +
      p (Fin.last N)*log (l (Fin.last N)) = p 0*log (l 0) +
        ∑ j : Fin N, p j.succ*log (l j.succ) :=
    (Fin.sum_univ_castSucc (fun j => p j * log (l j))).symm.trans
      (Fin.sum_univ_succ (fun j => p j * log (l j)))
  rw [Fin.sum_univ_succ,h]
  simp only [ht,mul_add,sum_add_distrib]
  linarith only [hh]

theorem charges (p ρ l : Fin (N+1) → ℝ) (u : Fin N → ℝ) (c : ℝ)
    (hp : ∀ j, 0 < p j) (h : ρ 0 = c + log (l 0))
    (ht : ∀ j : Fin N, ρ j.succ = log (u j) + log (l j.succ))
    (hl : l (Fin.last N) = √(p (Fin.last N))) :
    p (Fin.last N)/2 + p 0 * PowerPrice.lossRate (PowerPrice.alpha c (p 0)) -
      (∑ j, p j * ρ j) =
      (∑ j : Fin N, changeAt (p j.castSucc) (p j.succ) (l j.castSucc) (u j)) +
        residue (p (Fin.last N)) + exp (-2*c)/2 := by
  have hh : (∑ j : Fin N, principal (p j.castSucc)) + principal (p (Fin.last N)) =
      principal (p 0) + ∑ j : Fin N, principal (p j.succ) :=
    (Fin.sum_univ_castSucc (fun j => principal (p j))).symm.trans
      (Fin.sum_univ_succ (fun j => principal (p j)))
  rw [PowerPrice.term (hp 0),roll p ρ l u c h ht,hl,log_sqrt (hp _).le]
  simp only [changeAt,sum_sub_distrib,residue,principal] at hh ⊢
  linarith only [hh]

variable [Fintype D] [DecidableEq D] (B : Chain D N)
  (ρ : D → Fin (N+1) → ℝ) (c : ℝ)

def endBlock := Matrix.diagonal (fun i => (√(P.amount i (Fin.last N)) : ℂ))

def spread (j : Fin N) (i : D) :=
  changeAt (P.amount i j.castSucc) (P.amount i j.succ)
    ‖(B.atStep j).L i i‖ ‖(B.atStep j).U i i‖

def finalTail := ∑ i, residue (P.amount i (Fin.last N))

namespace Tracks

variable {P B ρ c} {g : D → I} (H : P.Tracks B ρ c g)

include H

theorem log_first (i : D) : ρ i 0 = c + log ‖B.lower 0 i i‖ := by
  have h : ρ i 0 = log ‖(exp c : ℂ)‖ + log ‖B.lower 0 i i‖ := log_prod (H.first i)
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),log_exp] using h

theorem log_step (i : D) (j : Fin N) :
    ρ i j.succ = log ‖(B.atStep j).U i i‖ + log ‖B.lower j.succ i i‖ :=
  log_prod (H.next j i)

theorem price_column (he : B.last = P.endBlock) (i : D) :
    P.amount i (Fin.last N)/2 + P.weight i * PowerPrice.lossRate
      (PowerPrice.alpha c (P.weight i)) - ∑ j, P.amount i j * ρ i j =
      (∑ j : Fin N, P.spread B j i) + residue (P.amount i (Fin.last N)) + exp (-2*c)/2 := by
  have ht := charges (P.amount i) (ρ i) (fun j => ‖B.lower j i i‖)
    (fun j => ‖(B.atStep j).U i i‖) c (P.amount_pos i) (H.log_first i) (H.log_step i)
    (by rw [B.lower_last,he,endBlock,diagonal_apply_eq,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)])
  simpa only [spread,P.amount_first,B.lower_step] using ht

end Tracks
end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end FileGBSettle

section FileGBChainBill
/-!
# 真实列的有限级联总价

在每一页上先把四次单位根的费用求完，再求原样本的平均。
末页只有噪声，其值由原倒数端点给定。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Gauss Gauss.Quadratic NumberField Filter Finset Matrix
open Real (exp log)
open scoped Classical BigOperators Matrix

variable {K X J D I : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Fintype D] [DecidableEq D] [Fintype J] [Fintype X] [Nonempty X]
  (P : Mux K A J D N) (σ : K →+* ℂ) (B : Chain D N)

def centre (a : J → X) (j : Fin N) (i : D) : ℂ :=
  σ ((P.win i).x (a (P.page i j)))

def markAt (j : Fin (N+1)) (i : D) : P.Noise := ⟨i,j,P.core i⟩

theorem mark_injective (j : Fin (N+1)) : Function.Injective (P.markAt j) :=
  fun _ _ h => congrArg Sigma.fst h

theorem feed_last (a : J → X) (v : P.Noise → ℂ) (i : D) :
    P.feed σ a v (Fin.last N) i = v (P.markAt (Fin.last N) i) := by
  simp [feed,carrier,markAt]

theorem feed_step (a : J → X) (v : P.Noise → ℂ) (j : Fin N) :
    P.feed σ a v j.castSucc =
      (fun i => P.centre σ a j i + v (P.markAt j.castSucc i)) := by
  funext i
  simp [feed,carrier,markAt,centre]

theorem last_energy (a : J → X) (u : Noise.Coins P.Noise) :
    energy (P.endBlock *ᵥ P.feed σ a (Noise.grid ∘ u) (Fin.last N)) =
      ∑ i, P.amount i (Fin.last N) := by
  rw [energy_eq]
  refine sum_congr rfl fun i _ => ?_
  rw [endBlock,mulVec_diagonal,P.feed_last,Function.comp_apply,norm_mul,
    Noise.exact_grid.norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (P.amount_pos _ _).le]

theorem average_step (a : J → X) (j : Fin N) :
    (𝔼 u : Noise.Coins P.Noise,
      ((B.atStep j).quad (P.feed σ a (Noise.grid ∘ u) j.castSucc)).re) =
        (B.atStep j).fee (P.centre σ a j) := by
  simp only [P.feed_step,Function.comp_apply]
  exact (B.atStep j).average _ (P.mark_injective j.castSucc)

theorem average_origin (he : B.last = P.endBlock) (a : J → X) :
    (𝔼 u : Noise.Coins P.Noise, (B.bill 0 (P.feed σ a (Noise.grid ∘ u)) 0).re) =
      (∑ i, P.amount i (Fin.last N)) + ∑ j, (B.atStep j).fee (P.centre σ a j) := by
  simp only [Chain.unroll,he,P.last_energy,expect_add_distrib,Fintype.expect_const,
    expect_sum_comm,P.average_step]

def pageFee (j : Fin N) :=
  (𝔼 a : J → X, (B.atStep j).fee (P.centre σ a j))/2

private theorem read_ideal {S V : Type} [Fintype S] [Fintype V]
    (f : S → (V → ℂ) → ArrayVec D N) (fi : Fintype (Noise.Coins V)) (g : S → ℝ)
    (h : ∀ a, (𝔼 u ∈ @Finset.univ (Noise.Coins V) fi,
      (B.bill 0 (f a (Noise.grid ∘ u)) 0).re) = g a) :
    (B.ideal f 0).re = 𝔼 a, g a := by
  simp only [Chain.ideal,re_mean]
  refine expect_congr rfl fun a _ => Eq.trans ?_ (h a)
  refine expect_congr ?_ fun _ _ => rfl
  exact congrArg (@Finset.univ (V → Bool × Bool)) (Subsingleton.elim _ fi)

theorem quote_origin (he : B.last = P.endBlock) :
    P.quoted σ B = (∑ i, P.amount i (Fin.last N)/2) + ∑ j, P.pageFee σ B j := by
  have ha := read_ideal B (P.feed σ) (inferInstance : Fintype (Noise.Coins P.Noise))
    (fun a => (∑ i, P.amount i (Fin.last N)) + ∑ j, (B.atStep j).fee (P.centre σ a j))
    (P.average_origin σ B he)
  rw [quoted,ha]
  simp only [expect_add_distrib,Fintype.expect_const,expect_sum_comm,add_div,
    Finset.sum_div,pageFee]

def pageTotal (j : Fin N) := P.pageFee σ B j + ∑ i, P.spread B j i

def total := (∑ j, P.pageTotal σ B j) + P.finalTail

def noiseLoss (D : Type) [Fintype D] (c : ℝ) := Fintype.card D * (exp (-2*c)/2)

theorem offset_limit : Tendsto (noiseLoss D) atTop (nhds 0) := by
  have h : Tendsto (fun c : ℝ => exp (-2*c)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have he := (h.div_const 2).const_mul (Fintype.card D:ℝ)
  rw [zero_div,mul_zero] at he
  exact he

namespace Tracks
variable {P B} {g : D → I} {c : ℝ} {ρ : D → Fin (N+1) → ℝ}
  (H : P.Tracks B ρ c g)
include H

theorem account (he : B.last = P.endBlock) :
    P.quoted σ B + P.fine_budget (P.penalties c) - P.rebate ρ =
      P.total σ B + noiseLoss D c := by
  have h := Finset.sum_congr (s₁ := (univ : Finset D)) rfl
    (fun i _ => H.price_column he i)
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at h
  rw [Finset.sum_comm (f := fun i j => P.spread B j i)] at h
  rw [P.quote_origin σ B he,total]
  simp only [pageTotal,sum_add_distrib,fine_budget,penalties,rebate,finalTail,noiseLoss,amount] at h ⊢
  linarith only [h]

end Tracks
end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace Goldbach.Arithmetic.Glass.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open OAI.NumberTheory.Transcendence.Arith WindowPrice WindowPrice.Mux Cone Finset Filter
open Gauss.Quadratic
open scoped Classical BigOperators Topology

variable {K X J D I : Type} [Field K] [NumberField K] [IsTotallyComplex K] [IsGalois ℚ K]
  {A : Env X} {N : ℕ} [Fintype X] [Nonempty X] [Fintype D] [DecidableEq D] [Fintype J]
  (P : Mux K A J D N) (B : (K →+* ℂ) → Chain D N)

def bill := 𝔼 σ, P.total σ (B σ)

variable {P B} {g : D → I} (he : ∀ σ, (B σ).last = P.endBlock)
  (h : ∀ (c : ℝ) (σ : K →+* ℂ), ∃ ρ, P.Tracks (B σ) ρ c g)

include he h

theorem all_offsets (Z : Realization K) (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ)
    (hs : ∀ i t, P.start i = P.start t)
    (hw : ∀ i, (P.win i).cut.J = (P.win i).cut.I)
    (hd : ∀ i, (P.win i).d = 1) (δ : D → ℝ) (c : ℝ) :
    Cascade.net Z.Z Z.v₀ hk V P δ + Cascade.raiseBy P Z.Z Z.v₀ δ ≤
      κ * (bill P B + Mux.noiseLoss D c) := by
  choose ρ hr using h c
  have hp := Z.actual_joint hr V hk hs hw hd δ
  have ha := expect_congr (s := univ) rfl fun σ _ => (hr σ).account σ (he σ)
  rw [expect_sub_distrib,expect_add_distrib,Fintype.expect_const,expect_add_distrib,
    Fintype.expect_const] at ha
  rw [bill,← ha]
  exact hp

theorem finite_price (Z : Realization K) (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ)
    (hs : ∀ i t, P.start i = P.start t)
    (hw : ∀ i, (P.win i).cut.J = (P.win i).cut.I)
    (hd : ∀ i, (P.win i).d = 1) (δ : D → ℝ) :
    Cascade.net Z.Z Z.v₀ hk V P δ + Cascade.raiseBy P Z.Z Z.v₀ δ ≤ κ * bill P B := by
  have ht : Tendsto (fun c : ℝ => κ * (bill P B + Mux.noiseLoss D c)) atTop
      (𝓝 (κ * bill P B)) := by
    simpa using (Mux.offset_limit (D := D)).const_add (bill P B) |>.const_mul κ
  exact ge_of_tendsto ht (Eventually.of_forall (Z.all_offsets he h V hk hs hw hd δ))

end Goldbach.Arithmetic.Glass.Realization
end

/-!
# 把一页矩阵按同比例移到每个层位

U 的比例与 H 的比例互逆，门保持不动。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic
open WindowPrice Finset Matrix
open scoped Classical BigOperators Matrix

variable {D I : Type} [Fintype D] [DecidableEq D]

def Positive (z : ℂ) := ∃ t : ℝ, 0 < t ∧ z = (t:ℂ)

theorem Positive.norm {z : ℂ} (h : Positive z) : z = (‖z‖:ℂ) := by
  obtain ⟨t,ht,rfl⟩ := h
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]

theorem Positive.ne {z : ℂ} (h : Positive z) : z ≠ 0 := by
  obtain ⟨t,ht,rfl⟩ := h
  exact Complex.ofReal_ne_zero.mpr ht.ne'

theorem Positive.mul {x y : ℂ} (h : Positive x) (k : Positive y) : Positive (x*y) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := k
  exact ⟨a*b,mul_pos ha hb,(Complex.ofReal_mul _ _).symm⟩

theorem Positive.inv {x : ℂ} (h : Positive x) : Positive x⁻¹ := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a⁻¹,inv_pos.mpr ha,(Complex.ofReal_inv _).symm⟩

theorem Positive.log {x : ℂ} (h : Positive x) : x = (Real.exp (Real.log ‖x‖) : ℂ) := by
  rw [Real.exp_log (norm_pos_iff.mpr h.ne)]
  exact h.norm

theorem Grouped.scale {g : D → I} {X : Mat D} (h : Grouped g X) (t : ℂ) :
    Grouped g (t • X) := by
  intro i j hij
  change t * X i j = 0
  rw [h i j hij,mul_zero]

theorem form_scale (b : Bool) (A : Mat D) (x : Vec D) (t : ℂ) :
    form b (t • A) x = t * form b A x := by
  rw [form,form,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun k _ => mul_assoc _ _ _

namespace Node
variable (R : Node D) (t : Factor)

def root (t : Factor) : ℂ := √t.val

theorem root_pos : Positive (root t) := ⟨_,Real.sqrt_pos.mpr t.property,rfl⟩

theorem root_norm : ‖root t‖ = √t.val := by
  rw [root,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]

theorem root_square : root t * root t = (t.val : ℂ) := by
  rw [root,← Complex.ofReal_mul,Real.mul_self_sqrt t.property.le]

def sized : Node D where
  gate := R.gate
  U := (root t)⁻¹ • R.U
  H := root t • R.H
  realH i j := by
    change star (root t * R.H i j) = root t * R.H i j
    rw [star_mul,R.realH,root,Complex.star_def,Complex.conj_ofReal,mul_comm]
  undo := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ (root_pos t).ne,
      one_smul,R.undo]

theorem sized_L : (R.sized t).L = root t • R.L := by
  rw [L,sized,L,Matrix.mul_smul]

theorem sized_gram : (R.sized t).gram = (t.val:ℂ) • R.gram := by
  simp only [gram,sized,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,root_square]

theorem sized_coupling : (R.sized t).coupling = (t.val:ℂ) • R.coupling := by
  simp only [coupling,sized,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,root_square]

theorem sized_quad (x : Vec D) : (R.sized t).quad x = (t.val:ℂ) * R.quad x := by
  rw [quad,quad,sized_gram,sized_coupling,form_scale,form_scale,mul_sub]

theorem sized_fee (x : Vec D) : (R.sized t).fee x = t.val * R.fee x := by
  rw [fee,fee,sized_quad,sized_gram,mul_add]
  change (∑ i, (t.val:ℂ) * R.gram i i).re + _ = _
  rw [← mul_sum]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem sized_group {g : D → I} (h : R.Respects g) : (R.sized t).Respects g :=
  ⟨h.1,h.2.1.scale _,h.2.2.scale _⟩

end Node
end OAI.NumberTheory.Beal.Gauss.Quadratic
end

noncomputable section
namespace Goldbach.Arithmetic.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Pool Cone Sensor Finset Matrix Gauss.Quadratic
open Real (log exp)
open scoped Classical BigOperators Matrix

variable {K X D I : Type} [Field K] {A : Env X}
  [Fintype D] [DecidableEq D]
  (P : Mux K A Unit D 1) (q g : Factor) (n : ℕ) (R : Node D)

structure Page (tag : D → I) : Prop where
  same : ∀ i, ratio (P.base i) = q.val
  cut : ∀ i k, tag i = tag k → (P.win k).cut = (P.win i).cut
  unique : ∀ i k, tag i = tag k → (P.base i).lo = (P.base k).lo → i = k
  grouped : R.Respects tag
  lo : ∀ i, Positive (R.L i i)
  up : ∀ i, Positive (R.U i i)
  lower : ∀ i k, i ≠ k → R.L i k ≠ 0 → (P.base k).lo < (P.base i).lo
  upper : ∀ i k, i ≠ k → R.U i k ≠ 0 → (P.base i).lo < (P.base k).lo

def series : Chain D n where
  last := (chain P q g n).endBlock
  atStep j := R.sized (g * share q n j)

def tune (c : ℝ) (i : D) : Fin (n+1) → ℝ :=
  let B := series P q g n R
  Fin.cases (c + log ‖B.lower 0 i i‖)
    (fun j => log ‖(B.atStep j).U i i‖ + log ‖B.lower j.succ i i‖)

namespace Page
variable {P q R} {tag : D → I} (U : Page P q R tag)

include U

theorem aligned (j : ℕ) (i k : D) (ht : tag i = tag k)
    (he : (chain P q g n).freq j i = (chain P q g n).freq j k) : i = k := by
  rw [Mux.freq,Mux.freq,left P q g n U.same,left P q g n U.same] at he
  exact U.unique i k ht (mul_left_cancel₀
    (inv_pos.mpr (mul_pos g.property (pow_pos q.property j))).ne' he)

theorem lower_pos (j : Fin (n+1)) (i : D) : Positive ((series P q g n R).lower j i i) := by
  cases j using Fin.lastCases with
  | last =>
    rw [Chain.lower_last]
    change Positive ((chain P q g n).endBlock i i)
    rw [Mux.endBlock,diagonal_apply_eq]
    exact ⟨_,Real.sqrt_pos.mpr ((chain P q g n).amount_pos _ _),rfl⟩
  | cast j =>
    rw [Chain.lower_step,series,Node.sized_L]
    exact (Node.root_pos _).mul (U.lo i)

theorem upper_pos (j : Fin n) (i : D) : Positive (((series P q g n R).atStep j).U i i) :=
  (Node.root_pos _).inv.mul (U.up i)

theorem lower_lt (j : Fin (n+1)) (i k : D) (hi : i ≠ k)
    (h : (series P q g n R).lower j i k ≠ 0) : (P.base k).lo < (P.base i).lo := by
  cases j using Fin.lastCases with
  | last =>
    rw [Chain.lower_last] at h
    change (chain P q g n).endBlock i k ≠ 0 at h
    rw [Mux.endBlock,diagonal_apply_ne _ hi] at h
    exact (h rfl).elim
  | cast j =>
    rw [Chain.lower_step,series,Node.sized_L] at h
    exact U.lower i k hi (right_ne_zero_of_mul
      (show Node.root (g * share q n j) * R.L i k ≠ 0 from h))

theorem upper_lt (j : Fin n) (i k : D) (hi : i ≠ k)
    (h : ((series P q g n R).atStep j).U i k ≠ 0) : (P.base i).lo < (P.base k).lo :=
  U.upper i k hi (right_ne_zero_of_mul
    (show (Node.root (g * share q n j))⁻¹ * R.U i k ≠ 0 from h))

theorem tuned (c : ℝ) :
    (chain P q g n).Tracks (series P q g n R) (tune P q g n R c) c tag := by
  refine ⟨⟨grouped_diagonal _ _,fun j => R.sized_group _ U.grouped⟩,U.cut,
    fun j i k he => ⟨U.cut _ _ he,U.aligned g n _ i k he⟩,?_,?_,?_,?_,?_⟩
  · intro i
    simp only [Mux.Disk.scale,tune,Fin.cases_zero,Real.exp_add,Complex.ofReal_mul]
    exact congrArg ((exp c:ℂ) * ·) (U.lower_pos g n 0 i).log
  · intro j i
    simp only [Mux.Disk.scale,tune,Fin.cases_succ,Real.exp_add,Complex.ofReal_mul]
    exact congrArg₂ (· * ·) (U.upper_pos g n j i).log (U.lower_pos g n j.succ i).log
  · intro i k hi hh
    have h := (order P q g n U.same k i 0).mpr (U.lower_lt g n 0 i k hi hh)
    simpa only [bandAt_zero] using h
  · intro j i k hh
    rcases eq_or_ne i k with he|he
    · exact Or.inl he
    exact Or.inr ((order P q g n U.same i k _).mpr (U.upper_lt g n j i k he hh))
  · intro j k i hh
    rcases eq_or_ne k i with he|he
    · exact Or.inl he
    exact Or.inr ((order P q g n U.same k i _).mpr (U.lower_lt g n j.succ i k he.symm hh))

end Page
end Goldbach.Arithmetic.Cascade
end

noncomputable section
namespace Goldbach.Arithmetic.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Pool Cone Sensor Finset Matrix Gauss.Quadratic
open Real (log exp)
open scoped Classical BigOperators Matrix

variable {K X D I : Type} [Field K] {A : Env X}
  [Fintype D] [DecidableEq D]
  (P : Mux K A Unit D 1) (q g : Factor) (n : ℕ) (R : Node D)

theorem move_principal {p : ℝ} (hp : 0 < p) (t : Factor) :
    Mux.principal (t.val*p) =
      t.val * (Mux.principal p + p * log t.val /2) := by
  rw [Mux.principal,Mux.principal,Real.log_mul t.property.ne' hp.ne']
  ring

theorem move_change {p r l u : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hl : 0 < l) (hu : 0 < u) (t : Factor) :
    Mux.changeAt (t.val*p) (t.val*r) (√t.val*l) ((√t.val)⁻¹*u) =
      t.val * Mux.changeAt p r l u := by
  have ht := Real.sqrt_pos.mpr t.property
  rw [Mux.changeAt,move_principal hp,move_principal hr,Real.log_mul ht.ne' hl.ne',
    Real.log_mul (inv_pos.mpr ht).ne' hu.ne',Real.log_inv,Real.log_sqrt t.property.le,
    Mux.changeAt]
  ring

def gap (i : D) :=
  Mux.changeAt (P.weight i) (q.val * P.weight i) ‖R.L i i‖ ‖R.U i i‖

def tailCost := ∑ i, Mux.residue (P.weight i)

section
variable (same : ∀ i, ratio (P.base i) = q.val)
include same

theorem amount_eq (j : Fin (n+1)) (i : D) :
    (chain P q g n).amount i j = (g.val * q.val^j.val) * P.weight i := by
  rw [Mux.amount,Mux.freq,left P q g n same,Mux.weight]
  change (P.win i).cut.I.mass / ((g.val * q.val^j.val)⁻¹ * (P.base i).lo) = _
  rw [div_mul_eq_div_div,div_inv_eq_mul]
  ring

theorem small (j : Fin n) (i : D) :
    (chain P q g n).amount i j.castSucc = (g * share q n j).val * P.weight i :=
  amount_eq P q g n same j.castSucc i

theorem big (j : Fin n) (i : D) :
    (chain P q g n).amount i j.succ =
      (g * share q n j).val * (q.val * P.weight i) := by
  rw [amount_eq P q g n same,Fin.val_succ,pow_succ]
  change _ = (g.val * q.val^j.val) * _
  ring

theorem end_scaled : (chain P q g n).finalTail = g.val * q.val^n * tailCost P := by
  rw [Mux.finalTail,tailCost,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [amount_eq P q g n same,Fin.val_last,Mux.residue,Mux.residue]
  ring
end

theorem spread_eq {tag : D → I} (U : Page P q R tag) (j : Fin n) (i : D) :
    (chain P q g n).spread (series P q g n R) j i =
      (g * share q n j).val * gap P q R i := by
  have hp : 0 < P.weight i := div_pos (P.win i).cut.I.mass_pos (P.base i).pos
  rw [Mux.spread,small P q g n U.same,big P q g n U.same,gap,series,Node.sized_L]
  change Mux.changeAt _ _ ‖Node.root (g * share q n j) * R.L i i‖
    ‖(Node.root (g * share q n j))⁻¹ * R.U i i‖ = _
  rw [norm_mul,norm_mul,norm_inv,Node.root_norm]
  exact move_change hp (mul_pos q.property hp) (norm_pos_iff.mpr (U.lo i).ne)
    (norm_pos_iff.mpr (U.up i).ne) _

variable [NumberField K] [Fintype X] [Nonempty X] (σ : K →+* ℂ)

def values (a : X) (i : D) : ℂ := σ ((P.win i).x a)

def oneFee := (𝔼 a : X, R.fee (values P σ a))/2 + ∑ i, gap P q R i

theorem coordinate (j : Fin n) (f : X → ℝ) :
    (𝔼 a : Fin n → X, f (a j)) = 𝔼 x, f x := by
  calc
    _ = 𝔼 a : X × ({i // i ≠ j} → X), f a.1 :=
      Fintype.expect_equiv (Equiv.piSplitAt j (fun _ => X)) _ _ (fun _ => rfl)
    _ = _ := by rw [← univ_product_univ,expect_product];simp

private theorem coordinate_any (j : Fin n) (f : X → ℝ) (fi : Fintype (Fin n → X)) :
    (𝔼 a ∈ @Finset.univ (Fin n → X) fi, f (a j)) = 𝔼 x, f x := by
  refine Eq.trans ?_ (coordinate n j f)
  refine expect_congr ?_ fun _ _ => rfl
  exact congrArg (@Finset.univ (Fin n → X)) (Subsingleton.elim fi _)

theorem page_eq {tag : D → I} (U : Page P q R tag) (j : Fin n) :
    (chain P q g n).pageTotal σ (series P q g n R) j =
      (g * share q n j).val * oneFee P q R σ := by
  have hc (a : Fin n → X) : (chain P q g n).centre σ a j = values P σ (a j) := rfl
  rw [Mux.pageTotal,Mux.pageFee,oneFee,mul_add,mul_sum]
  refine congrArg₂ _ ?_ (sum_congr rfl fun i _ => spread_eq P q g n R U j i)
  simp only [series,hc,Node.sized_fee]
  rw [← mul_expect,← mul_div_assoc]
  exact congrArg (fun t : ℝ => ((g * share q n j).val * t)/2)
    (coordinate_any n j (fun a => R.fee (values P σ a)) _)

theorem fee_eq {tag : D → I} (U : Page P q R tag) :
    (chain P q g n).total σ (series P q g n R) =
      (∑ j, (g * share q n j).val) * oneFee P q R σ + g.val*q.val^n * tailCost P := by
  rw [Mux.total,end_scaled P q g n U.same,sum_mul]
  exact congrArg (· + _) (sum_congr rfl fun j _ => page_eq P q g n R σ U j)

end Goldbach.Arithmetic.Cascade
end

noncomputable section
namespace Goldbach.Arithmetic.Glass.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open OAI.NumberTheory.Transcendence.Arith WindowPrice Cone Finset Filter Cascade
open Gauss.Quadratic
open scoped Classical BigOperators

variable {K X D I : Type} [Field K] [NumberField K] [IsTotallyComplex K] [IsGalois ℚ K]
  {A : Env X} [Fintype X] [Nonempty X] [Fintype D] [DecidableEq D]
  (P : Mux K A Unit D 1) (q : Factor) (R : (K →+* ℂ) → Node D)

def ticket := 𝔼 σ, oneFee P q (R σ) σ

variable {P q R} {tag : D → I} (U : ∀ σ, Page P q (R σ) tag)
  (hw : ∀ i, (P.win i).cut.J = (P.win i).cut.I)
  (hd : ∀ i, (P.win i).d = 1)
  (Z : Realization K) (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ)

include U hw hd

theorem price_chain (g : Factor) (n : ℕ) :
    net Z.Z Z.v₀ hk V (chain P q g n) 0 ≤
      (∑ j, (g * share q n j).val) * (κ * ticket P q R) +
        g.val * q.val^n * (κ * tailCost P) := by
  have h := Z.finite_price (P := chain P q g n) (B := fun σ => series P q g n (R σ))
    (g := tag) (fun _ => rfl) (fun c σ => ⟨_,(U σ).tuned g n c⟩) V hk
    (fun _ _ => rfl) hw hd 0
  simp only [raiseBy,sub_self,add_zero,bill,fun σ => fee_eq P q g n (R σ) σ (U σ),
    expect_add_distrib,Fintype.expect_const,← mul_expect] at h
  refine h.trans_eq ?_
  rw [ticket]
  ring

variable [Finite X] in
def witnessAt (P : Mux K A Unit D 1) (q : Factor) (r : ℝ) :=
  ∀ T : ℝ, ∀ᶠ m : ℕ in atTop, ∃ g : Factor,
    (∑ j, (g * share q (m+1) j).val) * r + g.val * q.val^m * T <
      net Z.Z Z.v₀ hk V (chain P q g (m+1)) 0

theorem collapse {r : ℝ} (h : Z.witnessAt V hk P q r) : r < κ * ticket P q R := by
  obtain ⟨m,g,hg⟩ := (h (q.val * (κ * tailCost P))).exists
  have h₁ := hg.trans_le (Z.price_chain U hw hd V hk g (m+1))
  rw [pow_succ,← mul_assoc g.val, mul_assoc (g.val * q.val^m)] at h₁
  have hp : 0 < ∑ j, (g * share q (m+1) j).val :=
    sum_pos (fun j _ => (g * share q (m+1) j).property) univ_nonempty
  exact (mul_lt_mul_iff_right₀ hp).mp (lt_of_add_lt_add_right h₁)

end Goldbach.Arithmetic.Glass.Realization
end
end FileGBChainBill
