import Conjectures.Erdos.Oai14OrderTriple.Experiment

/-
SPDX-License-Identifier: Apache-2.0
The generic valuations of the initial segment products are the unperturbed signal and noise scores.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
open Lid
variable {p : PriceAt B} {a : Arena A B} {b : ℝ} {h T : ℝ} [Fintype D]
omit [Fintype D] in
lemma exact_prefix {v : Rows D n B} {R : Rows D n ℝ}
    (hv : ∀ j i, Exact p b (R j i) (v j i)) (j : Fin (n+1)) (i : D) :
    Exact p b (acc R j i) (pref v j i) := by
  induction j using Fin.induction with
  | zero => exact hv 0 i
  | succ j ih =>
    rw [acc_succ,Pi.add_apply,pref_succ,Pi.mul_apply]
    exact ih.mul (hv ..)

open MvPolynomial
omit [Fintype D] in
lemma eval_pref (σ : A →+* B) (z : Vars D n → B) (j : Fin (n+1)) (i : D) :
    eval₂Hom σ z (pref edges j i) = pref (fun j k => z (.inl (j,k))) j i := by
  induction j using Fin.induction with
  | zero => exact eval₂Hom_X' ..
  | succ j ih =>
    rw [pref_succ,pref_succ,Pi.mul_apply,Pi.mul_apply,map_mul,ih]
    simp only [edges,eval₂Hom_X']

lemma exact_read (ha : a.Generic p) (b : ℕ) (i : D) (t : P.Term i) :
    Exact p b (P.score h T 0 0 i t)
      (reads (P.Assign b) a (inst P m A) (Lid.scale (weights P h T) b) i t) := by
  let z := scalars (D:=D) (P.Assign b) a (Lid.scale (weights P h T) b)
  have hv (j : Fin (n+1)) (k : D) :
      Exact p b (increment P h T j k) (z (.inl (j,k))) := av_read _ ha _
  have ht := exact_prefix (v:=fun j k => z (.inl (j,k))) hv t.1 i
  have hh : p.av (z (.inr i)) = 1 := by
    simp [z,av_read _ ha,weights,Lid.scale]
  simp only [reads,inst,Exact,map_mul,eval_pref]
  change p.av (pref _ _ _) * _ = _
  unfold Exact at ht
  rw [ht,acc_increment]
  have hx : p.av (eval₂Hom a.emb z (if t.2.isSome then marks m extra i else 1)) = 1 := by
    unfold marks
    split_ifs <;> simp [extra,hh]
  rw [hx,mul_one]
  simp [Mux.score]

variable [Fintype J] [Fintype X] [Nonempty X] [CharZero A] [IsAlgClosed A]
lemma price_base (ha : a.Generic p) (b : ℕ) :
    (Lid.trial (P.rig e h T true b) (inst P m A)).price a p
      (Lid.ext _ (Lid.scale (weights P h T) b) 0) =
      (P.rig e h T true b).cost p a.emb
        (reads (P.Assign b) a (inst P m A) (Lid.scale (weights P h T) b)) :=
  Lid.price_eq (f:=0) _ _ _ ha (fun _ => rfl)

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Match the undeformed prices at zero scale and positive scale to the same sensor baseline.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
open Asymptotic Lid
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
local instance : UnivBose := univBose
variable [Fintype J] [Fintype X] [Nonempty X] [Fintype D]
    [NumberField K] [CharZero A] [IsAlgClosed A] {e : K →+* A} {S : PriceSystem e}
    (Z : Zoom S) {κ h T M H : ℝ} {v : FinPlace K} {ε : ℝ}

abbrev rig (P : Mux K env J D n) (e : K →+* A) (T : ℝ) (b : ℕ) :=
  P.rig e 1 T true b

def ice (T : ℝ) := zeroPrice Z (rig P e T) (inst P m A) (weights P 1 T)
def fire (z : Z.Z v κ) (T : ℝ) := price Z (rig P e T) (inst P m A) (weights P 1 T) z
def original (L : ScaledModel v κ) (b : L.I → ℕ) (a : Arena A L.B) (T : ℝ) :=
  P.raw 1 T true L (fun i => b i) e a.emb
    (fun i => reads (P.Assign (b i)) a (inst P m A) (Lid.scale (weights P 1 T) (b i)))

lemma ice_eq (hs : S.Valid) (v : FinPlace K) (T : ℝ) :
    ice P m Z T = original P (e:=e) m (Z.coldLab v) Z.b S.arena T := by
  unfold ice zeroPrice cold original Mux.raw
  refine (mk_eq.mpr (Z.loss_cold hs v (fun n => Lid.trial (rig P e T n) (inst P m A))
    (fun n => Lid.ext (P.Assign n) (Lid.scale (weights P 1 T) n)
      (0 : D → ℕ → ℝ)))).trans ?_
  simp_rw [rig,price_base P e m (S.generic_lab _)]
  rfl

lemma fire_eq (hk : 0 < κ) (z : Z.Z v κ) (T : ℝ) :
    fire P m Z z T = original P (e:=e) m (Z.thermalLab hk z) Z.b S.arena T := by
  unfold fire price original Mux.raw
  simp_rw [rig,price_base P e m (S.generic_lab _)]
  rfl

lemma quote (v : FinPlace K) (κ : ℝ) (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ (L : ScaledModel v κ) (b : L.I → ℕ) (a : Arena A L.B),
      (∀ i, L.b i = b i) → a.emb.comp e = L.emb → (∀ k, a.Generic (L.lab k).toPriceAt) →
      Near (original P (e:=e) m L b a T - P.baseline 1 T L (fun k => b k))
        (P.cost L 0 - P.dues κ v) ε := by
  filter_upwards [(sensorFormula P).1 v κ one_pos 0 0 he] with T ht
  intro L b a hb he ha
  have hc : P.correction v κ 0 = P.dues κ v := by
    simp [Mux.correction,Mux.dues,Win.slope]
  rw [← hc]
  exact ht true L (fun k => b k) ⟨1,one_pos,fun k => (hb k).trans (one_mul _).symm⟩
    e a.emb he _ (fun k i t => by
      rw [hb k]
      exact exact_read P m (ha k) _ _ _)

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform control of the undeformed terms, including the power penalty and the weighted finite-place differences.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
open Asymptotic Lid
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
local instance : UnivBose := univBose
variable [Fintype J] [Fintype X] [Nonempty X] [Fintype D]
    [NumberField K] [CharZero A] [IsAlgClosed A] {e : K →+* A} {S : PriceSystem e}
    (Z : Zoom S) {κ h T M H : ℝ} {v : FinPlace K} {ε : ℝ}

variable (v₀ : FinPlace K) (hs : S.Valid)

include hs
lemma payable (v : FinPlace K) :
    ∀ᶠ T in atTop, Lid.Payable Z (rig P e T) (inst P m A) (weights P 1 T) P.weight := by
  filter_upwards [eventually_gt_atTop 0, P.eventually_floorScore_lt one_pos 0 0] with T hT he
  refine Lid.payable Z _ _ _ Degree.penaltyTheory v hs P.sector (fun _ => P.rig_typed _ _ _ _ _)
    (fun _ => Mux.height_pos one_pos hT) (fun _ => rfl)
    (P.floorScore_pos one_pos hT) P.weight_pos (fun i => ?_) ?_
  · exact mul_div_mul_left _ _ (Mux.height_pos one_pos hT).ne'
  intro j i t
  have hval := exact_read P m (S.generic_lab (Z.cold v j)) (h:=1) (T:=T) (Z.b j) i t
  unfold Exact at hval
  rw [hval]
  exact Real.exp_lt_exp.mpr (neg_lt_neg (div_lt_div_of_pos_right (he i t) (Z.b_pos_real j)))

lemma ice_price :
    Tracks (fun T => ice P m Z T - Z.bench P v₀ T) (P.cost (Z.coldLab v₀) 0) := by
  intro ε hε
  filter_upwards [quote (e:=e) P m v₀ 0 hε] with T ht
  rw [ice_eq _ _ _ hs v₀]
  have hu := ht (Z.coldLab v₀) Z.b S.arena (fun _ => rfl) rfl (fun _ => S.generic_lab _)
  simp only [Mux.dues,zero_mul,mul_zero,Finset.sum_const_zero,sub_zero] at hu
  exact hu

lemma fire_price (v : FinPlace K) (hk : 0 < κ) (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ z : Z.Z v κ,
      Near (fire P m Z z T - Z.bench P v₀ T)
        (P.cost (Z.thermalLab hk z) 0 - P.dues κ v) ε := by
  filter_upwards [quote (e:=e) P m v κ he] with T ht
  intro z
  rw [fire_eq _ _ _ hk, Z.bench_warm P hs v₀ hk z]
  exact ht (Z.thermalLab hk z) Z.b S.arena (fun _ => rfl) rfl (fun _ => S.generic_lab _)

def earnings (hk : 0 < κ) (v : FinPlace K) (z : Z.Z v κ) :=
  P.cost (Z.coldLab v₀) 0 - (P.cost (Z.thermalLab hk z) 0 - P.dues κ v)

lemma base_gap (v : FinPlace K) (hk : 0 < κ) (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ z : Z.Z v κ,
      const Z.U (earnings P Z v₀ hk v z - ε) ≤ ice P m Z T - fire P m Z z T := by
  filter_upwards [ice_price P m Z v₀ hs _ (half_pos he),
    fire_price P m Z v₀ hs v hk (half_pos he)] with T hi hf
  exact fun z => (hi.diff (hf z)).lower

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Sufficient simultaneous price inequality for a cascade at scale zero.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
open Asymptotic Lid
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
local instance : UnivBose := univBose
variable [Fintype J] [Fintype X] [Nonempty X] [Fintype D]
    [NumberField K] [CharZero A] [IsAlgClosed A] {e : K →+* A} {S : PriceSystem e}
    (Z : Zoom S) {κ h T M H : ℝ} {v : FinPlace K} {ε : ℝ}

variable [IsGalois ℚ K] [Algebra.IsAlgebraic ℚ A]
    (v₀ : FinPlace K) (F : PlaceC K → Recipe D n) (Q' : PlaceC K → Template K D n)
    {α C : ℝ}

def change (κ : ℝ) (η : D → ℝ) (i : D) : ℝ := if m i then κ*η i else 0

def correction (κ : ℝ) (ρ : Rows D n ℝ) (η : D → ℝ) (i : D) (j : Fin (n+1)) :=
  κ*acc ρ j i + change m κ η i

def net (κ : ℝ) (F : Recipe D n) :=
  P.cost (Z.coldLab v₀) (change m κ F.η) -
    P.correction v₀ 0 (correction m κ F.ρ F.η)

def Upper (κ : ℝ) :=
  ∀ (τ : PlaceC K) (Q : Template K D n), Ordered P m Q → ∀ F : Recipe D n, ∀ M : ℝ,
    ∀ ε, 0 < ε → ∀ᶠ T in atTop,
    (mk Z.U fun j => S.coldPrice (game P e m τ Q 1 T (Z.b j))
      (config P 1 T κ M F.ρ F.η (Z.b j))) - Z.bench P v₀ T ≤
      const Z.U (net P m Z v₀ κ F + ε)

omit [Algebra.IsAlgebraic ℚ A] in
lemma upper_gap (hs : S.Valid) (hu : Upper P m Z v₀ κ)
    (ho : ∀ τ, Ordered P m (Q' τ)) (hε : 0 < ε) (M : ℝ) :
    ∀ᶠ T in atTop, ∀ τ : PlaceC K,
      (mk Z.U fun j => coldBill P m S F Q' 1 T κ M (Z.b j) τ) - ice P m Z T ≤
        const Z.U ((net P m Z v₀ κ (F τ) - P.cost (Z.coldLab v₀) 0) + ε) := by
  filter_upwards [ice_price P m Z v₀ hs _ (half_pos hε),
    eventually_all.mpr (fun τ => hu τ _ (ho τ) (F τ) M _ (half_pos hε))] with T hi ht
  intro τ
  have hh := sub_le_sub (ht τ) hi.lower
  rw [sub_sub_sub_cancel_right,← map_sub] at hh
  rw [show net P m Z v₀ κ (F τ) + ε/2 - (P.cost (Z.coldLab v₀) 0 - ε/2) =
    net P m Z v₀ κ (F τ) - P.cost (Z.coldLab v₀) 0 + ε by ring] at hh
  exact hh

omit [IsGalois ℚ K] [Algebra.IsAlgebraic ℚ A] in
lemma earnings_bdd (hk : 0 < κ) (v : FinPlace K) :
    Mean.Bdd (earnings P Z v₀ hk v) := by
  obtain ⟨d,hd⟩ := (sensorFormula P).2 v κ 0
  exact (Mean.Bdd.const _).sub ((show Mean.Bdd (fun z : Z.Z v κ =>
    P.cost (Z.thermalLab hk z) 0) from ⟨d,fun _ => hd _⟩).sub (.const _))

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Apply the empirical product formula and remove both finite-grid and sensor errors.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
open Asymptotic Lid
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
local instance : UnivBose := univBose
variable [Fintype J] [Fintype X] [Nonempty X] [Fintype D]
    [NumberField K] [CharZero A] [IsAlgClosed A] {e : K →+* A} {S : PriceSystem e}
    (Z : Zoom S) {κ h T M H : ℝ} {v : FinPlace K} {ε : ℝ}

variable [IsGalois ℚ K] [Algebra.IsAlgebraic ℚ A]
    (v₀ : FinPlace K) (F : PlaceC K → Recipe D n) (Q' : PlaceC K → Template K D n)
    {α C : ℝ}

variable (core : Core S) (hu : Upper P m Z v₀ κ)
    (hd : ∀ τ : PlaceC K, DenseRange (intEmb τ))
    (hk : 0 < κ) (V : Finset (FinPlace K))
    (hr : ∀ τ, Ready P m P.weight α (F τ))

include core hu hd hr
lemma with_error (he : 0 < ε) (hk : 0 < κ) :
    ∑ v ∈ V, v.place.weight * (Z.mean v κ (earnings P Z v₀ hk v) - ε) ≤
      (𝔼 τ, (net P m Z v₀ κ (F τ) - P.cost (Z.coldLab v₀) 0)) + ε +
      κ * ((𝔼 τ, fee P m τ (F τ)) + 2*ε + ∑ s, P.weight s * lossRate α) := by
  obtain ⟨Q,M,C,H,hp⟩ := configure e hd hr he κ
  obtain ⟨T,hq,hl,hv,hf⟩ := ((payable P m Z core.valid v₀).and
    ((layout P F one_pos κ H).and ((V.eventually_all.mpr fun v _ =>
      base_gap P m Z v₀ core.valid v hk he).and (upper_gap P m Z v₀ F Q core.valid hu
        (fun τ => (hp.pre τ).ordered) he M)))).exists
  have hh := Lid.pf Z _ _ _ core hq (P.tends_log_card.comp tendsto_natCast_atTop_atTop)
    V hk α (fun v z => earnings P Z v₀ hk v z - ε)
    (fun v _ => (earnings_bdd P Z v₀ hk v).sub (.const ε)) (fun v h => hv v h)
    (𝔼 τ, (fee P m τ (F τ) + 2*ε)) (fun τ => net P m Z v₀ κ (F τ) -
      P.cost (Z.coldLab v₀) 0 + ε) (coldBill P m S F Q 1 T κ M) hf
    (fun _ h => hp.admissible P.weight_pos hl h)
  simpa only [Mean.sub,Mean.const,Finset.expect_add_distrib,Fintype.expect_const] using hh

lemma passage (hk : 0 < κ) :
    ∑ v ∈ V, v.place.weight * Z.mean v κ (earnings P Z v₀ hk v) ≤
      (𝔼 τ, (net P m Z v₀ κ (F τ) - P.cost (Z.coldLab v₀) 0)) +
      κ * ((𝔼 τ, fee P m τ (F τ)) + ∑ s, P.weight s * lossRate α) := by
  have hl : Continuous (fun ε : ℝ => ∑ v ∈ V, v.place.weight *
      (Z.mean v κ (earnings P Z v₀ hk v) - ε)) := by fun_prop
  have ht : Continuous (fun ε : ℝ =>
      (𝔼 τ, (net P m Z v₀ κ (F τ) - P.cost (Z.coldLab v₀) 0)) + ε +
      κ * ((𝔼 τ, fee P m τ (F τ)) + 2*ε + ∑ s, P.weight s * lossRate α)) := by fun_prop
  have hh := (hl.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have hg := (ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  simp only [sub_zero,add_zero,mul_zero] at hh hg
  apply le_of_tendsto_of_tendsto hh hg
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact with_error P m Z v₀ F core hu hd V hr he hk

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Recover the edge weights by summation by parts and cancel the logarithms of the cleared denominators.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
open Asymptotic Lid
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
local instance : UnivBose := univBose
variable [Fintype J] [Fintype X] [Nonempty X] [Fintype D]
    [NumberField K] [CharZero A] [IsAlgClosed A] {e : K →+* A} {S : PriceSystem e}
    (Z : Zoom S) {κ h T M H : ℝ} {v : FinPlace K} {ε : ℝ}

variable [IsGalois ℚ K] [Algebra.IsAlgebraic ℚ A]
    (v₀ : FinPlace K) (F : PlaceC K → Recipe D n) (Q' : PlaceC K → Template K D n)
    {α C : ℝ}

open Sensor Finset
lemma prob_cast (B : Band) (j : Fin n) :
    prob B j.castSucc = ratio B ^ j.val - ratio B ^ (j.val+1) := by
  simp [prob,pow_succ,mul_sub]

lemma prob_last (B : Band) : prob B (Fin.last n) = ratio B ^ n := by simp [prob]

omit [Fintype D] in
lemma prob_acc (B : Band) (ρ : Rows D n ℝ) (i : D) :
    (∑ j, prob B j * acc ρ j i) =
      ∑ j : Fin (n+1), ratio B ^ j.val * ρ j i := by
  have he : ∑ j : Fin (n+1), ratio B ^ j.val * acc ρ j i =
      ρ 0 i + ∑ j : Fin n, ratio B ^ (j.val+1) * (acc ρ j.castSucc i + ρ j.succ i) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,one_mul,acc_zero,Fin.val_succ,acc_succ,Pi.add_apply]
  rw [Fin.sum_univ_castSucc] at he
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ (fun j => ratio B ^ j.val * ρ j i)]
  simp only [prob_cast,prob_last,Fin.val_castSucc,Fin.val_last,Fin.val_zero,pow_zero,one_mul,
    Fin.val_succ,mul_add,sub_mul,sum_sub_distrib,sum_add_distrib] at he ⊢
  linarith

def units (j : Fin (n+1)) (i : D) := (P.win i).cut.I.mass / freq P j i
def slopeCost (F : Recipe D n) :=
  (∑ i, P.weight i * (if m i then F.η i else 0)) + ∑ i, ∑ j, units P j i * F.ρ j i

omit [Fintype J] [Fintype X] [Nonempty X] [Fintype D] [NumberField K] [IsGalois ℚ K] in
lemma units_eq (j : Fin (n+1)) (i : D) :
    units P j i = P.weight i * ratio (P.base i) ^ j.val := by
  rw [units,freq,bandAt_lo,Mux.weight,div_div_eq_mul_div,mul_div_right_comm]

omit [Fintype J] [Fintype X] [Nonempty X] [IsGalois ℚ K] in
lemma correction_eq (κ : ℝ) (F : Recipe D n) :
    P.correction v₀ 0 (correction m κ F.ρ F.η) = κ*slopeCost P m F := by
  simp only [Mux.correction,correction,change,Win.slope,zero_mul,add_zero,mul_add,sum_add_distrib,
    ← sum_mul,sum_prob,one_mul,mul_left_comm (prob _ _) κ,← mul_sum,prob_acc]
  simp only [slopeCost,mul_add,mul_sum,units_eq,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp only [add_comm,mul_comm,mul_left_comm]
  ring

def tab (α : ℝ) (τ : PlaceC K) (F : Recipe D n) :=
  fee P m τ F + (∑ i, P.weight i * lossRate α) - slopeCost P m F - P.duesInf 1 τ

omit [Fintype J] [Fintype X] [Nonempty X] [NumberField K] [IsGalois ℚ K] in
lemma dues_scale (κ : ℝ) (τ : PlaceC K) : P.duesInf κ τ = κ * P.duesInf 1 τ := by
  simp [Mux.duesInf,mul_sum,mul_left_comm]

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Product formula at one fixed penalty scale, with exact charges at the complex embeddings.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
open Asymptotic Lid
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
local instance : UnivBose := univBose
variable [Fintype J] [Fintype X] [Nonempty X] [Fintype D]
    [NumberField K] [CharZero A] [IsAlgClosed A] {e : K →+* A} {S : PriceSystem e}
    (Z : Zoom S) {κ h T M H : ℝ} {v : FinPlace K} {ε : ℝ}

variable [IsGalois ℚ K] [Algebra.IsAlgebraic ℚ A]
    (v₀ : FinPlace K) (F : PlaceC K → Recipe D n) (Q' : PlaceC K → Template K D n)
    {α C : ℝ}

open Finset
def gap (V : Finset (FinPlace K)) (hk : 0 < κ) :=
  ∑ v ∈ V, v.place.weight * (P.cost (Z.coldLab v₀) 0 -
    Z.mean v κ fun z => P.cost (Z.thermalLab hk z) 0)

def shiftedPrice (κ : ℝ) (F : Recipe D n) :=
  P.cost (Z.coldLab v₀) (change m κ F.η) - P.cost (Z.coldLab v₀) 0

lemma joint_formula (core : Core S) (hu : Upper P m Z v₀ κ)
    (hd : ∀ τ : PlaceC K, DenseRange (intEmb τ))
    (hk : 0 < κ) {V : Finset (FinPlace K)} (hc : P.Covered V)
    (hr : ∀ τ, Ready P m P.weight α (F τ)) :
    gap P Z v₀ V hk ≤ 𝔼 τ, (shiftedPrice P m Z v₀ κ (F τ) + κ*tab P m α τ (F τ)) := by
  have hh := passage P m Z v₀ F core hu hd V hr hk
  have hl : (∑ v ∈ V, v.place.weight * Z.mean v κ (earnings P Z v₀ hk v)) =
      gap P Z v₀ V hk + 𝔼 τ, P.duesInf κ τ := by
    rw [← P.dues_eq hc]
    unfold earnings
    simp only [gap,Mean.sub,Mean.const,← sum_add_distrib]
    exact sum_congr rfl fun v _ => by ring
  rw [hl,add_comm,← le_sub_iff_add_le'] at hh
  refine hh.trans_eq ?_
  simp only [net,correction_eq,tab,shiftedPrice,dues_scale P κ,expect_add_distrib,expect_sub_distrib,
    Fintype.expect_const,← mul_expect]
  ring

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Total decreases of a sequence that can rise only after all its decreases.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K X D J : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env J D n)
def Valley (y : Fin (n+1) → ℝ) : Prop :=
  ∀ j k : Fin n, j < k → y j.castSucc < y j.succ → y k.castSucc ≤ y k.succ

def Falls (x : ℝ) (y : Fin (n+1) → ℝ) : Prop :=
  Valley y ∧ (x < y 0 → ∀ k : Fin n, y k.castSucc ≤ y k.succ)

def decrease (x : ℝ) (y : Fin (n+1) → ℝ) :=
  max 0 (x-y 0) + ∑ k : Fin n, max 0 (y k.castSucc - y k.succ)

variable {x c : ℝ} {y : Fin (n+1) → ℝ}

lemma Falls.bound (h : Falls x y) (hc : c ≤ x) (hy : ∀ k, c ≤ y k) :
    decrease x y ≤ x-c := by
  induction n generalizing x with
  | zero =>
    simp only [decrease,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    exact max_le (sub_nonneg.mpr hc) (sub_le_sub_left (hy _) _)
  | succ n ih =>
    by_cases hu : x < y 0
    · have he (k : Fin (n+1)) : max 0 (y k.castSucc - y k.succ) = 0 :=
        max_eq_left (sub_nonpos.mpr (h.2 hu k))
      rw [decrease,max_eq_left (sub_nonpos.mpr hu.le),Finset.sum_eq_zero (fun k _ => he k),
        zero_add]
      exact sub_nonneg.mpr hc
    let z : Fin (n+1) → ℝ := fun j => y j.succ
    have hv : Falls (y 0) z := by
      refine ⟨fun j k hj => h.1 j.succ k.succ (Fin.succ_lt_succ_iff.mpr hj),
        fun e k => h.1 0 k.succ (Fin.succ_pos _) e⟩
    have ht := ih hv (hy _) (fun k => hy k.succ)
    rw [decrease,Fin.sum_univ_succ,max_eq_right (sub_nonneg.mpr (le_of_not_gt hu))]
    exact (add_le_add (le_refl (x - y 0)) ht).trans_eq (by ring)

lemma max_le_max_left_of_order {a b c : ℝ} (h : a ≤ b) : max a c ≤ max b c :=
  max_le_max h le_rfl

lemma Falls.clip (h : Falls x y) (hc : c ≤ x) : Falls x (fun j => max (y j) c) := by
  constructor
  · intro j k hj he
    exact max_le_max_left_of_order (h.1 j k hj (lt_of_not_ge fun e =>
      he.not_ge (max_le_max_left_of_order e)))
  intro he k
  exact max_le_max_left_of_order (h.2 (lt_of_not_ge fun e => he.not_ge (max_le e hc)) k)

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Intermediate reading profiles in reciprocal frequency, using a common low cutoff.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K X D J : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env J D n)
structure Schedule (P : Mux K env J D n) where
  a : ℝ
  pos : 0 < a
  low : ∀ i, a < (P.base i).lo
  d : ℝ
  rank : D → Fin (n+1) → ℝ
  up : ∀ i j, 0 ≤ rank i j
  β : D → Fin (n+1) → ℝ

namespace Schedule
variable {P} (s : Schedule P) (T : ℝ) (i : D) (j : Fin (n+1)) (r : ℝ)

def top (P : Mux K env J D n) (i : D) (j : Fin (n+1)) : ℝ := Fin.lastCases 0 (P.top i) j
def node (P : Mux K env J D n) (T : ℝ) (i : D) (j : Fin (n+1)) := (P.start i - j.val) * T
def curve := P.curve 1 T (s.β i) i (P.core i)
def p := (s.curve T i).slope j
def step (j : Fin n) := s.p T i j.succ - s.p T i j.castSucc
def first := P.floorScore 1 T i + s.p T i 0
def base := node P T i j - s.d + s.rank i j / r
def gate := if s.a ≤ r then s.base T i j r else 0
def aid := max (s.gate T i j r) (Sensor.listen 0 (s.p T i j) (s.curve T i).cap r)
def ask : Fin (n+1) → ℝ → ℝ := Fin.cases
  (fun r => max 0 (T^2-s.first T i/r))
  (fun j => Sensor.listen 0 (s.step T i j) (s.aid T i j.castSucc))
def grant := max (s.ask T i j r) (s.aid T i j r)
def path := s.base T i j r + s.p T i j / r

lemma level : (s.curve T i).level j = node P T i j + top P i j := by
  simp [curve,Mux.curve,Mux.level,node,top,Mux.core]

lemma full : (s.curve T i).full r = max 0 (T^2 - (T^2*(P.base i).lo)/r) := by
  simp [curve,Mux.curve,Curve.full,Mux.floorScore,Mux.height]

lemma pitch : s.p T i j = rate (P.base i) j.val * T + s.β i j := by
  simp [p,curve,Mux.curve,score_step]

lemma first_eq : s.first T i = T^2*(P.base i).lo + rate (P.base i) 0 * T + s.β i 0 := by
  simp [first,pitch,Mux.floorScore,Mux.height,add_assoc]

lemma step_eq (j : Fin n) :
    s.step T i j = freq P j.succ i * T + (s.β i j.succ - s.β i j.castSucc) := by
  simp only [step,pitch,Fin.val_succ,rate_succ,Fin.val_castSucc,freq,lo_succ]
  ring

lemma low_succ (j : Fin n) :
    node P T i j.succ = node P T i j.castSucc - T := by
  simp only [node,Fin.val_succ,Nat.cast_add,Nat.cast_one,Fin.val_castSucc]
  ring

lemma path_succ (j : Fin n) :
    s.path T i j.succ r - s.path T i j.castSucc r =
      -T + (s.step T i j + s.rank i j.succ - s.rank i j.castSucc) / r := by
  unfold path base step
  rw [low_succ]
  ring

lemma ask_zero : s.ask T i 0 r = max 0 (T^2-s.first T i/r) := rfl

lemma ask_succ (j : Fin n) : s.ask T i j.succ r =
    max 0 (s.aid T i j.castSucc r - s.step T i j/r) := by
  simp [ask,Fin.cases_succ,Sensor.listen]

end Schedule

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Consecutive differences are ordered, including the sign transition from the first query.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K X D J : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env J D n)
namespace Schedule
variable {P} (s : Schedule P) (T : ℝ) (i : D) (j : Fin (n+1)) (r : ℝ)

lemma freq_strict {j k : Fin (n+1)} (hle : j < k) : freq P j i < freq P k i := by
  have hs : StrictMono (fun n => (bandAt (P.base i) n).lo) :=
    strictMono_nat_of_lt_succ fun n => (bandAt _ _).lt.trans_eq (lo_succ ..).symm
  exact hs hle

def offset (j : Fin n) :=
  s.β i j.succ - s.β i j.castSucc + s.rank i j.succ - s.rank i j.castSucc

lemma increasing (j : Fin n) (hr : 0 < r) :
    s.path T i j.castSucc r ≤ s.path T i j.succ r ↔
      T*r ≤ freq P j.succ i*T + s.offset i j := by
  rw [← sub_nonneg,s.path_succ,s.step_eq,← sub_eq_neg_add,sub_nonneg,
    le_div_iff₀ hr,offset]
  constructor <;> intro hu <;> linarith

lemma tail_convex :
    ∀ᶠ T in atTop, ∀ r, 0 < r → Valley (fun j => s.path T i j r) := by
  have h : ∀ᶠ T in atTop, ∀ j k : Fin n, j < k →
      freq P j.succ i*T + s.offset i j ≤ freq P k.succ i*T + s.offset i k := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases h : j < k
    · have hh := freq_strict (P:=P) i (Fin.succ_lt_succ_iff.mpr h)
      filter_upwards [late_affine one_pos (sub_pos.mpr hh) (s.offset i j - s.offset i k)]
        with T ht _
      linarith
    exact .of_forall fun _ hk => False.elim (h hk)
  filter_upwards [h] with T ht r hr j k hj hu
  exact (s.increasing T i r k hr).mpr (((s.increasing T i r j hr).mp hu.le).trans (ht _ _ hj))

lemma start_large {l : ℝ} (hl : (P.base i).lo < l) :
    ∀ᶠ T in atTop, ∀ r, l ≤ r → s.path T i 0 r ≤ (s.curve T i).full r := by
  have hc := late_quadratic one_pos (sub_pos.mpr hl)
    (-(l*P.start i)-rate (P.base i) 0) (s.rank i 0 + s.β i 0 - l*s.d)
  have ht := late_quadratic one_pos one_pos (-P.start i) (-s.d)
  filter_upwards [hc,ht] with T h hT r hr
  have hp := (P.base i).pos.trans (hl.trans_le hr)
  have hu : 0 ≤ T^2 - P.start i*T + s.d := by linarith
  have hu' := mul_le_mul_of_nonneg_right hr hu
  rw [full]
  apply le_max_of_le_right
  simp only [path,base,node,pitch,Fin.val_zero,Nat.cast_zero,sub_zero]
  field_simp
  linarith

lemma falls_eventually : ∀ᶠ T in atTop, ∀ r, 0 < r →
    Falls ((s.curve T i).full r) (fun j => s.path T i j r) := by
  have h : ∀ᶠ T in atTop, ∀ j : Fin n, ∀ r, 0 < r →
      (s.curve T i).full r < s.path T i 0 r →
      s.path T i j.castSucc r ≤ s.path T i j.succ r := by
    refine eventually_all.mpr fun j => ?_
    have hl : (P.base i).lo < freq P j.succ i :=
      (freq_zero P i).symm.trans_lt (freq_strict i (Fin.succ_pos j))
    obtain ⟨l,hl,hu⟩ := exists_between hl
    filter_upwards [s.start_large i hl,late_affine one_pos (sub_pos.mpr hu) (-s.offset i j),
      eventually_gt_atTop 0] with T ht hb hp r hr he
    have hrl : r ≤ l := le_of_not_gt fun hj => he.not_ge (ht r hj.le)
    exact (s.increasing T i r j hr).mpr (by linarith [mul_le_mul_of_nonneg_left hrl hp.le])
  filter_upwards [s.tail_convex i,h] with T hc ht r hr
  exact ⟨hc r hr,fun he j => ht j r hr he⟩

end Schedule

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Radial profiles available for propagation and the charge made at each edge.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K X D J : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env J D n)
namespace Schedule
variable {P} (s : Schedule P) (T : ℝ) (i : D) (j : Fin (n+1)) (r : ℝ)

structure Valid : Prop where
  curve : (s.curve T i).Valid
  low : ∀ j, s.d ≤ node P T i j
  step : ∀ j, 0 ≤ s.step T i j
  falls : ∀ r, 0 < r → Falls ((s.curve T i).full r) (fun j => s.path T i j r)

lemma nodes_grow (x : ℝ) : ∀ᶠ T in atTop, x ≤ node P T i j := by
  have ht : 0 < P.start i - j.val :=
    sub_pos.mpr ((Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)).trans_lt (P.start_gt i))
  simpa only [node,one_mul] using late_affine one_pos ht x

lemma step_grows (j : Fin n) (x : ℝ) : ∀ᶠ T in atTop, x ≤ s.step T i j := by
  filter_upwards [late_affine one_pos (freq_pos P j.succ i)
    (x-(s.β i j.succ - s.β i j.castSucc))] with T ht
  rw [step_eq]
  linarith

lemma eventually_valid : ∀ᶠ T in atTop, s.Valid T i := by
  let y : Trajectory n := ⟨P.base i,1,one_pos,P.start i,(P.start_gt i).le,top P i,
    by simp [top]⟩
  have he (T) : s.curve T i = y.curve (s.β i) T := by
    unfold curve Mux.curve Trajectory.curve
    congr 1
    funext j
    simp [Mux.level,Mux.core,y,top]
  filter_upwards [y.eventually_curve (s.β i),
    eventually_all.mpr fun j => nodes_grow (P:=P) i j s.d,
    eventually_all.mpr fun j => s.step_grows i j 0,s.falls_eventually i] with T hc hd ht hf
  exact ⟨he T |>.symm ▸ hc,hd,ht,hf⟩

variable {s T i} (h : s.Valid T i)
include h

lemma Valid.first : 0 < s.first T i := add_pos_of_pos_of_nonneg h.curve.Q (h.curve.slope 0)

lemma Valid.gate (j : Fin (n+1)) : Radial 0 (s.gate T i j) := by
  refine ⟨?_,?_,⟨node P T i j - s.d + s.rank i j/s.a,?_⟩,?_⟩
  · unfold Schedule.gate base
    exact Measurable.ite measurableSet_Ici (measurable_const.add
      (measurable_const.div measurable_id')) measurable_const
  · intro r hr
    unfold Schedule.gate base
    split
    · exact add_nonneg (sub_nonneg.mpr (h.low j)) (div_nonneg (s.up ..) hr.le)
    exact le_rfl
  · intro r _
    unfold Schedule.gate base
    split
    · rename_i he
      exact add_le_add le_rfl (div_le_div_of_nonneg_left (s.up ..) s.pos he)
    exact add_nonneg (sub_nonneg.mpr (h.low j)) (div_nonneg (s.up ..) s.pos.le)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds s.pos)] with r hr
  exact ite_eq_right (not_le.mpr hr)

lemma Valid.aid (j : Fin (n+1)) : Radial 0 (s.aid T i j) :=
  (h.gate j).sup (radial_listen le_rfl (h.curve.slope j) h.curve.radial_cap)

lemma Valid.ask (j : Fin (n+1)) : Radial 0 (s.ask T i j) := by
  cases j using Fin.cases with
  | zero => exact Radial.hinge _ _ h.first
  | succ j =>
    simp only [Schedule.ask,Fin.cases_succ]
    exact radial_listen le_rfl (h.step j) (h.aid _)

lemma Valid.grant (j : Fin (n+1)) : Radial 0 (s.grant T i j) :=
  (h.ask j).sup (h.aid j)

end Schedule

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Pointwise accounting for the entire list of raises, without deleting neighborhoods of endpoints.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K X D J : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env J D n)
namespace Schedule
variable {P} (s : Schedule P) (T : ℝ) (i : D) (j : Fin (n+1)) (r : ℝ)

open Finset
def paid := s.grant T i j r - s.aid T i j r
def raised := s.aid T i j r + s.p T i j / r

lemma max_pay {x y : ℝ} (hy : 0 ≤ y) :
    max (max 0 x) y - y = max 0 (x-y) := by
  rw [max_comm 0,max_assoc,max_eq_right hy,← max_sub_sub_right,sub_self,max_comm]

variable {s T i r} (h : s.Valid T i)
include h

lemma Valid.paid_start (hr : 0 < r) :
    s.paid T i 0 r = max 0 ((s.curve T i).full r - s.raised T i 0 r) := by
  rw [paid,Schedule.grant,ask_zero,max_pay ((h.aid 0).le hr),full,raised]
  have he : 0 ≤ s.aid T i 0 r + s.p T i 0 / r := add_nonneg ((h.aid 0).le hr) (div_nonneg (h.curve.slope 0) hr.le)
  rw [← max_sub_sub_right,← max_assoc,max_eq_left (sub_nonpos.mpr he)]
  congr 1
  unfold Schedule.first Mux.floorScore Mux.height
  ring

lemma Valid.paid_step (j : Fin n) (hr : 0 < r) :
    s.paid T i j.succ r =
      max 0 (s.raised T i j.castSucc r - s.raised T i j.succ r) := by
  rw [paid,Schedule.grant,ask_succ,max_pay ((h.aid j.succ).le hr)]
  congr 1
  unfold Schedule.step raised
  ring

omit h in
lemma off (hr : 0 < r) (hl : r < s.a) : (s.curve T i).full r = 0 := by
  rw [full,max_eq_left]
  exact sub_nonpos.mpr ((le_div_iff₀ hr).mpr
    (mul_le_mul_of_nonneg_left (hl.trans (s.low i)).le (sq_nonneg _)))

lemma Valid.vanish (hr : 0 < r) (hl : r < s.a) :
    s.aid T i j r = 0 := by
  have hc := ((s.curve T i).cap_le_full r).trans_eq (off (s:=s) (T:=T) (i:=i) hr hl)
  have hp : 0 ≤ s.p T i j / r := div_nonneg (h.curve.slope j) hr.le
  rw [Schedule.aid,Schedule.gate,ite_eq_right (not_le.mpr hl),Sensor.listen,zero_add,
    max_eq_left (sub_nonpos.mpr (hc.trans hp)),max_self]

lemma Valid.ask_off (hr : 0 < r) (hl : r < s.a) :
    s.ask T i j r = 0 := by
  cases j using Fin.cases with
  | zero =>
    rw [ask_zero,max_eq_left]
    apply sub_nonpos.mpr
    apply (le_div_iff₀ hr).mpr
    have hh : T^2*r ≤ T^2*(P.base i).lo :=
      mul_le_mul_of_nonneg_left (hl.trans (s.low i)).le (sq_nonneg _)
    rw [Schedule.first,Mux.floorScore,Mux.height,one_mul]
    exact hh.trans (le_add_of_nonneg_right (h.curve.slope _))
  | succ j =>
    rw [ask_succ,h.vanish _ hr hl,max_eq_left]
    exact sub_nonpos.mpr (div_nonneg (h.step _) hr.le)

lemma Valid.raised (hr : 0 < r) (hl : s.a ≤ r) :
    s.raised T i j r = max (s.path T i j r) ((s.curve T i).cap r) := by
  have hg := (h.gate j).le hr
  rw [Schedule.raised,Schedule.aid,Sensor.listen,zero_add,← max_assoc,max_eq_left hg,
    Schedule.gate,ite_eq_left hl,← max_add_add_right,sub_add_cancel]
  rfl

lemma Valid.sum_paid (hr : 0 < r) :
    ∑ j, s.paid T i j r ≤ (s.curve T i).resid r := by
  rcases lt_or_ge r s.a with hl|hl
  · simp only [paid,Schedule.grant,h.vanish _ hr hl,h.ask_off _ hr hl,max_self,sub_self,
      sum_const_zero]
    exact Curve.resid_nonneg ..
  have ht := ((h.falls _ hr).clip ((s.curve T i).cap_le_full r)).bound
    ((s.curve T i).cap_le_full r) (fun _ => le_max_right ..)
  rw [Fin.sum_univ_succ,h.paid_start hr]
  simp_rw [h.paid_step _ hr,h.raised _ hr hl]
  exact ht

end Schedule

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Sum the defects along a reverse sequence of dependent readings.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K X D J : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env J D n)
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {Y : ι → Type}
    [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)] {A : ∀ i, Env (Y i)}

lemma backward {R : Read L A} {g f : Fin (n+1) → Read L A} {c : Fin (n+1) → Asymptotic u}
    (hub : ∀ j, (g j).UB (f j) (c j))
    (ht : f (Fin.last n) ≤ R)
    (hs : ∀ j : Fin n, f j.castSucc ≤ R ⊔ g j.succ) :
    (R ⊔ g 0).UB R (∑ j, c j) := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_one]
    exact ((hub 0).sup_left R).mono le_rfl (sup_le le_rfl ht)
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    refine (((hub 0).sup_left R).mono le_rfl
      (sup_le (le_sup_left (a:=R) (b:=g (Fin.succ 0))) (hs 0))).trans ?_
    exact ih (g:=fun j => g j.succ) (f:=fun j => f j.succ) (c:=fun j => c j.succ)
      (fun _ => hub _) ht (fun j => hs j.succ)

lemma stacked [Fintype D] {R : Read L A} {g f : Fin (n+1) → D → Read L A}
    {c : Fin (n+1) → D → Asymptotic u} {E : D → Asymptotic u}
    (hub : ∀ j i, (g j i).UB (f j i) (c j i))
    (ht : ∀ i, f (Fin.last n) i ≤ R)
    (hs : ∀ j : Fin n, ∀ i, f j.castSucc i ≤ R ⊔ Finset.univ.sup (g j.succ))
    (hc : ∀ i, ∑ j, c j i ≤ E i) :
    (R ⊔ Finset.univ.sup (g 0)).UB R (∑ i, E i) := by
  refine (backward (f:=fun j => Finset.univ.sup (f j)) (g:=fun j => Finset.univ.sup (g j))
    (c:=fun j => ∑ i, c j i) (fun j => Read.ub_finset_sup (fun i _ => hub j i))
    (Finset.sup_le fun i _ => ht i) (fun j => Finset.sup_le fun i _ => hs j i)).weaken ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ => hc i

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Bound the sum of the individual defects by the exact old toll, at every finite-scale measure.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K X D J : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env J D n)
namespace Schedule
variable {P} (s : Schedule P) (T : ℝ) (i : D) (j : Fin (n+1)) (r : ℝ)

open MeasureTheory Asymptotic
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
variable [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

variable {s T i} (h : s.Valid T i)
include h
lemma Valid.defect (I : Sector) (j : Fin (n+1)) :
    (L.win I .id 0 (s.grant T i j)).defect (L.win I .id 0 (s.aid T i j)) =
      toll L I (s.paid T i j) := by
  rw [Probe.defect_of_ge
    (L.win_mono (h.aid j) (h.grant j) (fun _ _ => le_max_right ..)),
    len_win _ _ (h.grant j),len_win _ _ (h.aid j),toll_sub _ _ (h.grant j) (h.aid j)]
  rfl

lemma Valid.paid_le (I : Sector) :
    ∑ j, toll L I (s.paid T i j) ≤ toll L I (s.curve T i).resid := by
  simp only [toll]
  rw [← mk_sum]
  refine mk_mono (.of_forall fun k => ?_)
  have hi (j : Fin (n+1)) : Integrable (s.paid T i j) ((L.lab k.1).μ I (L.b k.1)) :=
    (integral_ready _ _ _ (h.grant j)).sub (integral_ready _ _ _ (h.aid j))
  dsimp only
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  refine integral_mono_ae (integrable_finsetSum _ (fun j _ => hi j))
    (integral_ready _ _ _ h.curve.radial_resid) ?_
  filter_upwards [μ_ae_pos _ _ _] with r hr
  exact h.sum_paid hr

lemma Valid.defects (I : Sector) :
    ∑ j, (L.win I .id 0 (s.grant T i j)).defect (L.win I .id 0 (s.aid T i j)) ≤
      toll L I (s.curve T i).resid := by
  simp_rw [h.defect L]
  exact h.paid_le L I

end Schedule

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Choose positive cutoffs and rank offsets to control mixing within one edge.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K X D J : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env J D n)
namespace Schedule
variable {P} (s : Schedule P) (T : ℝ) (i : D) (j : Fin (n+1)) (r : ℝ)

structure Buffered (M R C : ℝ) : Prop where
  pos : 0 < M
  Rpos : 0 < R
  Cpos : 0 < C
  sep : ∀ (i k : D) (j : Fin n), freq P j.succ i < freq P j.succ k →
    s.rank i j.castSucc + M ≤ s.rank k j.castSucc
  large : ∀ (i : D) (j : Fin (n+1)), freq P j i < R
  floor : ∀ (i k : D) (j : Fin (n+1)),
    s.rank i j / s.a - s.d ≤ min 0 (top P k j)
  slack : ∀ (i : D) (j : Fin (n+1)), R * (top P i j + s.d) ≤ C

lemma choose_buffer [Finite D] (P : Mux K env J D n) (β : D → Fin (n+1) → ℝ)
    {M : ℝ} (hm : 0 < M) :
    ∃ s : Schedule P, ∃ R C, s.β = β ∧ s.Buffered M R C := by
  have ha : ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ i, x < (P.base i).lo :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (P.base i).pos)
  obtain ⟨a,ha,ha'⟩ := (ha.and self_mem_nhdsWithin).exists
  have hr : ∀ᶠ u in atTop, ∀ (i k : D) (j : Fin n), freq P j.succ i < freq P j.succ k →
      u*freq P j.succ i + M ≤ u*freq P j.succ k := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => eventually_all.mpr fun j => ?_
    by_cases h : freq P j.succ i < freq P j.succ k
    · filter_upwards [late_affine one_pos (sub_pos.mpr h) M] with u hu _
      linarith
    exact .of_forall fun _ e => False.elim (h e)
  obtain ⟨u,hu,hu'⟩ := (hr.and (eventually_gt_atTop 0)).exists
  let π (i : D) (j : Fin (n+1)) : ℝ := Fin.lastCases 0 (fun k => u * freq P k.succ i) j
  have up (i j) : 0 ≤ π i j := by
    cases j using Fin.lastCases with
    | last => simp [π]
    | cast j =>
      simp only [π,Fin.lastCases_castSucc]
      exact mul_nonneg hu'.le (freq_pos ..).le
  have hd : ∀ᶠ d in atTop, ∀ i k j, π i j / a - min 0 (top P k j) ≤ d :=
    eventually_all.mpr fun i => eventually_all.mpr fun k =>
      eventually_all.mpr fun j => eventually_ge_atTop _
  obtain ⟨d,hd⟩ := hd.exists
  refine ⟨⟨a,ha',ha,d,π,up,β⟩,?_⟩
  have hR : ∀ᶠ R in atTop, ∀ i j, freq P j i < R :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_gt_atTop _
  obtain ⟨R,hR,hR'⟩ := (hR.and (eventually_gt_atTop 0)).exists
  have hC : ∀ᶠ C in atTop, ∀ i j, R*(top P i j + d) ≤ C :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_ge_atTop _
  obtain ⟨C,hC,hC'⟩ := (hC.and (eventually_gt_atTop 0)).exists
  refine ⟨R,C,rfl,hm,hR',hC',?_,hR,?_,?_⟩
  · intro i k j h
    simpa [π] using hu i k j h
  · intro i k j
    exact sub_le_comm.mp (hd i k j)
  exact hC

end Schedule

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Choose a single late scale for the rank offsets, upper frequency cutoff and transfer gains.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K X D J : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env J D n)
namespace Schedule
variable {P} (s : Schedule P) (T : ℝ) (i : D) (j : Fin (n+1)) (r : ℝ)

structure Large (M R C : ℝ) : Prop where
  buffer : s.Buffered M R C
  valid : ∀ i, s.Valid T i
  spare : ∀ i j, 2*M+C ≤ s.step T i j
  gap : ∀ i k (j : Fin n), freq P j.succ i < freq P j.succ k →
    s.step T i j + (2*M+C) ≤ s.step T k j
  high : ∀ i j, s.step T i j ≤ R*(T-top P i j.succ-s.d)

variable {s T i r} {M R C : ℝ} {k : D}

lemma Buffered.late [Finite D] (h : s.Buffered M R C) :
    ∀ᶠ T in atTop, s.Large T M R C := by
  have he : ∀ᶠ T in atTop, ∀ i k (j : Fin n), freq P j.succ i < freq P j.succ k →
      s.step T i j + (2*M+C) ≤ s.step T k j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => eventually_all.mpr fun j => ?_
    by_cases hf : freq P j.succ i < freq P j.succ k
    · filter_upwards [late_affine one_pos (sub_pos.mpr hf)
        ((s.β i j.succ-s.β i j.castSucc)+ (2*M+C)-(s.β k j.succ-s.β k j.castSucc))]
        with T ht _
      rw [step_eq,step_eq]
      linarith
    exact .of_forall fun _ hj => False.elim (hf hj)
  have hu : ∀ᶠ T in atTop, ∀ i j, s.step T i j ≤ R*(T-top P i j.succ-s.d) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [late_affine one_pos (sub_pos.mpr (h.large i j.succ))
      (s.β i j.succ - s.β i j.castSucc + R*(top P i j.succ+s.d))] with T ht
    rw [step_eq]
    linarith
  filter_upwards [eventually_all.mpr s.eventually_valid,he,hu,
    eventually_all.mpr fun i => eventually_all.mpr fun j => s.step_grows i j (2*M+C)]
    with T hv he hu ht
  exact ⟨h,hv,ht,he,hu⟩

variable (h : s.Large T M R C)
include h
lemma Large.npos (i : D) (j : Fin (n+1)) : 0 ≤ node P T i j := by
  have he := (min_le_left _ _ : min (0:ℝ) (top P i j) ≤ 0)
  linarith [(h.buffer.floor i i j).trans he,(h.valid i).low j,
    div_nonneg (s.up i j) s.pos.le]

lemma Large.gate (i k : D) (j : Fin (n+1)) (_hr : 0 < r) :
    s.gate T i j r ≤ node P T i j + min 0 (top P k j) ∨ r < s.a := by
  rcases lt_or_ge r s.a with hr'|hr'
  · exact .inr hr'
  left
  rw [Schedule.gate,ite_eq_left hr',base]
  linarith [h.buffer.floor i k j,div_le_div_of_nonneg_left (s.up i j) s.pos hr']

lemma Large.signal (i : D) (j : Fin (n+1)) (hr : 0 < r) :
    s.gate T i j r ≤ node P T i j := by
  rcases h.gate i i j hr with hl|hl
  · linarith [min_le_left 0 (top P i j)]
  rw [Schedule.gate,ite_eq_right hl.not_ge]
  exact h.npos ..

lemma Large.noise (i : D) (j : Fin (n+1)) (hr : 0 < r) :
    s.aid T i j r ≤ (s.curve T i).level j := by
  have hc := (h.valid i).curve
  refine max_le ?_ (max_le (hc.level _) ?_)
  · rcases h.gate i i j hr with hl|hl
    · rw [level]
      linarith [min_le_right 0 (top P i j)]
    rw [Schedule.gate,ite_eq_right hl.not_ge]
    exact hc.level _
  rw [zero_add]
  exact sub_le_iff_le_add.mpr ((s.curve T i).cap_le_line r j)

end Schedule

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Any extra available depth above the gate occurs in a bounded range of frequencies.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K X D J : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env J D n)
namespace Schedule
variable {P} (s : Schedule P) (T : ℝ) (i : D) (j : Fin (n+1)) (r : ℝ)
variable {s T i r} {M R C : ℝ} {k : D}
variable (h : s.Large T M R C)
include h

lemma Large.gate_pos (i : D) (j : Fin (n+1)) (hr : 0 < r) :
    0 ≤ s.gate T i j r := ((h.valid i).gate j).le hr

lemma Large.split (i : D) (j : Fin n) (hr : 0 < r) :
    s.aid T i j.castSucc r = s.gate T i j.castSucc r ∨
    s.aid T i j.castSucc r ≤
      node P T i j.succ + top P i j.succ + s.step T i j/r := by
  by_cases he : s.aid T i j.castSucc r = s.gate T i j.castSucc r
  · exact .inl he
  right
  have hx : s.gate T i j.castSucc r < Sensor.listen 0 (s.p T i j.castSucc) (s.curve T i).cap r :=
    lt_of_not_ge fun hy => he (max_eq_left hy)
  have ht := (s.curve T i).cap_le_line r j.succ
  rw [Curve.line,level] at ht
  rw [aid,max_eq_right hx.le,Sensor.listen,zero_add]
  apply max_le
  · exact add_nonneg (by rw [← level s]; exact (h.valid i).curve.level _)
      (div_nonneg ((h.valid i).step _) hr.le)
  rw [step,sub_div]
  unfold p
  linarith

lemma Large.high_gate (i : D) (j : Fin n) (hr : 0 < r) (hl : R ≤ r) :
    s.aid T i j.castSucc r = s.gate T i j.castSucc r := by
  rcases lt_or_ge r s.a with he|he
  · rw [(h.valid i).vanish _ hr he,Schedule.gate,ite_eq_right he.not_ge]
  rcases h.split i j hr with ha|ha
  · exact ha
  have hu : s.step T i j / r ≤ T - top P i j.succ - s.d :=
    (div_le_div_of_nonneg_left ((h.valid i).step j) h.buffer.Rpos hl).trans
      ((div_le_iff₀' h.buffer.Rpos).mpr (h.high i j))
  refine le_antisymm (ha.trans ?_) (le_max_left ..)
  rw [Schedule.gate,ite_eq_left he,base,low_succ]
  linarith [div_nonneg (s.up i j.castSucc) hr.le]

lemma Large.rank_le (i : D) (j : Fin (n+1)) : s.rank i j ≤ C := by
  have he : s.rank i j / s.a ≤ top P i j + s.d := by
    linarith [h.buffer.floor i i j,min_le_right 0 (top P i j)]
  have hh : s.a ≤ R := ((s.low i).trans_le (lo_base (P.base i) j.val)).le.trans
    (h.buffer.large i j).le
  exact ((div_le_iff₀' h.buffer.Rpos).mp
    ((div_le_div_of_nonneg_left (s.up i j) s.pos hh).trans he)).trans (h.buffer.slack i j)

lemma Large.slack (i : D) (j : Fin (n+1)) (hr : 0 < r) (hl : r ≤ R) :
    top P i j + s.d ≤ C / r :=
  ((le_div_iff₀' h.buffer.Rpos).mpr (h.buffer.slack i j)).trans
    (div_le_div_of_nonneg_left h.buffer.Cpos.le hr hl)

lemma Large.common (hp : P.start i = P.start k) (j : Fin n) (hr : 0 < r) :
    s.aid T i j.castSucc r ≤ s.gate T k j.castSucc r + C / r := by
  rcases lt_or_ge r s.a with ha|ha
  · rw [(h.valid i).vanish _ hr ha]
    exact add_nonneg (h.gate_pos _ _ hr) (div_nonneg h.buffer.Cpos.le hr.le)
  rw [Schedule.gate,ite_eq_left ha,base,node,← hp]
  rcases le_total r R with hl|hl
  · apply (h.noise i _ hr).trans
    rw [level,node]
    linarith [h.slack i j.castSucc hr hl,div_nonneg (s.up k j.castSucc) hr.le]
  rw [h.high_gate i j hr hl,Schedule.gate,ite_eq_left ha,base,node]
  linarith [div_nonneg (s.up k j.castSucc) hr.le,
    div_le_div_of_nonneg_right (h.rank_le i j.castSucc) hr.le]

end Schedule

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Sharp diagonal transmission and simultaneous supply of all output rows from one reading per input.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K X D J : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env J D n)
namespace Schedule
variable {P} (s : Schedule P) (T : ℝ) (i : D) (j : Fin (n+1)) (r : ℝ)

def rateIn (M C : ℝ) (j : Fin n) (i k : D) :=
  s.step T k j + if freq P j.succ i < freq P j.succ k then -M else C

lemma diagonal (i : D) (j : Fin n) (r : ℝ) :
    s.aid T i j.castSucc r ≤ s.grant T i j.succ r + s.step T i j/r := by
  rw [← sub_le_iff_le_add,grant,ask_succ]
  exact le_sup_of_le_left (le_max_right ..)

variable {s T i r} {M R C : ℝ} {k : D}
variable (h : s.Large T M R C)
include h

lemma Large.rate_pos (i k : D) (j : Fin n) : 0 < s.rateIn T M C j i k := by
  unfold rateIn
  split <;> linarith [h.spare k j,h.buffer.Cpos,h.buffer.pos]

lemma Large.from_gate (hp : P.start i = P.start k) (j : Fin n)
    (hf : freq P j.succ i < freq P j.succ k) (hr : 0 < r) (ha : s.a ≤ r) :
    s.gate T i j.castSucc r ≤ s.grant T k j.succ r + (s.step T k j + -M)/r := by
  have he := h.buffer.sep i k j hf
  have ht : s.gate T k j.castSucc r ≤ s.grant T k j.succ r + s.step T k j/r :=
    (le_max_left ..).trans (s.diagonal T k j r)
  simp only [Schedule.gate,ite_eq_left ha,base,node,hp] at ht ⊢
  rw [add_div,neg_div]
  have hh := div_le_div_of_nonneg_right he hr.le
  rw [add_div] at hh
  linarith

lemma Large.reach (hp : P.start i = P.start k) (j : Fin n) (hr : 0 < r) :
    s.aid T i j.castSucc r ≤ s.grant T k j.succ r + s.rateIn T M C j i k / r := by
  rcases lt_or_ge r s.a with ha|ha
  · rw [(h.valid i).vanish _ hr ha]
    exact add_nonneg (((h.valid k).grant _).le hr)
      (div_nonneg (h.rate_pos ..).le hr.le)
  unfold rateIn
  split
  · rename_i hf
    rcases le_total R r with hl|hl
    · rw [h.high_gate i j hr hl]
      exact h.from_gate hp j hf hr ha
    rcases h.split i j hr with hu|hu
    · rw [hu]
      exact h.from_gate hp j hf hr ha
    have hx : s.gate T k j.succ r ≤ s.grant T k j.succ r :=
      le_sup_of_le_right (le_max_left ..)
    rw [Schedule.gate,ite_eq_left ha,base,node] at hx
    rw [node,hp] at hu
    have he : C + s.step T i j ≤ s.step T k j + -M := by
      linarith [h.gap i k j hf,h.buffer.pos]
    have hh := div_le_div_of_nonneg_right he hr.le
    rw [add_div] at hh
    linarith [h.slack i j.succ hr hl,div_nonneg (s.up k j.succ) hr.le]
  · have ht : s.gate T k j.castSucc r ≤ s.grant T k j.succ r + s.step T k j/r :=
      (le_max_left ..).trans (s.diagonal T k j r)
    rw [add_div]
    linarith [h.common hp j hr]

lemma Large.local_signal (hp : P.start i = P.start k) (j : Fin n) (hr : 0 < r) :
    s.aid T i j.castSucc r ≤ node P T k j.castSucc + C/r :=
  (h.common hp j hr).trans (add_le_add (h.signal _ _ hr) le_rfl)

lemma Large.local_noise (hp : P.start i = P.start k) (j : Fin n) (hr : 0 < r) :
    s.aid T i j.castSucc r ≤ (s.curve T k).level j.castSucc + C/r :=
  (h.common hp j hr).trans (add_le_add ((le_max_left ..).trans (h.noise _ _ hr)) le_rfl)

end Schedule

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Split the exact recurrence into its diagonal, propagation error, and two fresh input corrections.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K X D J : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env J D n)
open Matrix
variable {B : Type} [Field B] [Fintype D] (U : Chain D n B) (v : D → B) (d : B) (j : Fin n)

def via (N : Matrix D D B) := U.hi j * diagonal v * N
def straight := via U v j (U.lo j.succ) - diagonal v
def detour := via U v j (U.jump j) * diagonal v * U.lo j.succ
def carry := (1-d) • (straight U v j + detour U v j)
def localA := (1-d) • via U v j (U.direct j)
def localC := (1-d) • via U v j (U.adj j)

lemma via_row (N : Matrix D D B) (i k : D) :
    via U v j N i k = ∑ r, U.hi j i r * v r * N r k := by
  rw [via,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

lemma detour_row (i k : D) : detour U v j i k =
    ∑ r, via U v j (U.jump j) i r * v r * U.lo j.succ r k := by
  rw [detour,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

lemma via_vec (N : Matrix D D B) (x : D → B) :
    via U v j N *ᵥ x = U.hi j *ᵥ (v * (N *ᵥ x)) := by
  rw [via,← mulVec_mulVec,← mulVec_mulVec]
  exact congrArg (U.hi j *ᵥ ·) (funext (mulVec_diagonal _ _))

lemma detour_vec (x : D → B) : detour U v j *ᵥ x =
    U.hi j *ᵥ (v * (U.jump j *ᵥ U.liftAt v j x)) := by
  rw [detour,← mulVec_mulVec,← mulVec_mulVec,via_vec,
    show diagonal v *ᵥ (U.lo j.succ *ᵥ x) = U.liftAt v j x from funext (mulVec_diagonal _ _)]

lemma wire_step (a c w : D → B) :
    U.step v a c d j w = a + (v*w + (carry U v d j *ᵥ w +
      localA U v d j *ᵥ a + localC U v d j *ᵥ c)) := by
  simp only [Chain.step,Chain.dest,carry,localA,localC,smul_mulVec,add_mulVec,straight,
    sub_mulVec,via_vec,detour_vec,mul_add,mulVec_add,smul_add,smul_sub,
    show diagonal v *ᵥ w = v*w from funext (mulVec_diagonal _ _)]
  unfold Chain.liftAt
  abel

structure Form (P : Mux K env J D n) (m : D → Bool) (U : Chain D n B) : Prop where
  keeps : Keeps P m U
  lo : ∀ j i, U.lo j i i = 1
  hi : ∀ j i, U.hi j i i = 1
  lower : ∀ j i k, U.lo j i k ≠ 0 → i = k ∨ freq P j k < freq P j i
  upper : ∀ j i k, U.hi j i k ≠ 0 → i = k ∨ freq P j.succ i < freq P j.succ k

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Cancellation of the unit diagonal and preservation of sector support by the transmission matrices.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K X D J : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env J D n)
open Matrix
variable {B : Type} [Field B] [Fintype D] (U : Chain D n B) (v : D → B) (d : B) (j : Fin n)

variable {P U} {m : D → Bool} (h : Form P m U)

omit [Fintype D] in
lemma evaluated_form {Q : Template K D n} (ho : Ordered P m Q)
    (a : MvPolynomial (Noise.Edge D n) (𝓞 K) →+* B) : Form P m (Q.map a).inner := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro j i k hk; simp [Sketch.map,Chain.map,ho.keeps.lo j i k hk]
  · intro j i k hk; simp [Sketch.map,Chain.map,ho.keeps.hi j i k hk]
  · intro j i k hk; simp [Sketch.map,Chain.map,ho.keeps.jump j i k hk]
  · intro j i k hk; simp [Sketch.map,Chain.map,ho.keeps.direct j i k hk]
  · intro j i k hk; simp [Sketch.map,Chain.map,ho.keeps.adj j i k hk]
  · intro j i; simp [Sketch.map,Chain.map,ho.lo]
  · intro j i; simp [Sketch.map,Chain.map,ho.hi]
  · intro j i k hk
    exact ho.lower j i k (fun e => hk (by simp [Sketch.map,Chain.map,e]))
  · intro j i k hk
    exact ho.upper j i k (fun e => hk (by simp [Sketch.map,Chain.map,e]))

include h
lemma Form.straight_row (i k : D) :
    straight U v j i k = ∑ r, if i = r ∧ r = k then 0 else
      U.hi j i r * v r * U.lo j.succ r k := by
  rw [straight,Matrix.sub_apply,via_row]
  by_cases he : i = k
  · subst k
    rw [diagonal_apply,← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        ← Finset.sum_erase_add _ (fun r => if i = r ∧ r = i then 0 else
          U.hi j i r * v r * U.lo j.succ r i) (Finset.mem_univ i)]
    simp only [h.hi,h.lo,one_mul,mul_one,add_sub_cancel_right,ite_true,and_self,add_zero]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [ite_eq_right (fun e => (Finset.ne_of_mem_erase hr) e.2)]
  rw [diagonal_apply_ne _ he,sub_zero]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact (ite_eq_right (fun e => he (e.1.trans e.2))).symm

lemma Form.via (N : Matrix D D B) (hn : ∀ i k, ¬(group P m).rel i k → N i k = 0)
    (i k : D) (hk : ¬(group P m).rel i k) : via U v j N i k = 0 := by
  rw [via_row]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hh : (group P m).together i r
  · have h' : ¬(group P m).rel r k := by
      intro e
      rcases hh with rfl|l
      · exact hk e
      exact hk ((group P m).trans l e)
    rw [hn _ _ h',mul_zero]
  rw [h.keeps.hi _ _ _ hh,zero_mul,zero_mul]

lemma Form.extend (i k : D) (hk : ¬(group P m).rel i k) :
    straight U v j i k = 0 ∧ detour U v j i k = 0 := by
  rw [h.straight_row,detour_row]
  constructor
  · refine Finset.sum_eq_zero fun r _ => ?_
    split
    · rfl
    rename_i hs
    by_cases hi : (group P m).together i r
    · have he : ¬(group P m).together r k := by
        rintro (rfl|he) <;> rcases hi with rfl|hi
        · exact hs ⟨rfl,rfl⟩
        · exact hk hi
        · exact hk he
        exact hk ((group P m).trans hi he)
      rw [h.keeps.lo _ _ _ he,mul_zero]
    rw [h.keeps.hi _ _ _ hi,zero_mul,zero_mul]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hi : (group P m).rel i r
  · have he : ¬(group P m).together r k := by
      rintro (rfl|e)
      · exact hk hi
      exact hk ((group P m).trans hi e)
    rw [h.keeps.lo _ _ _ he,mul_zero]
  rw [h.via _ _ _ (h.keeps.jump _) _ _ hi,zero_mul,zero_mul]

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Zero entries outside a single type and start, and the unmixed scalar recursion.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K X D J : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env J D n)
open Matrix
variable {B : Type} [Field B] [Fintype D] (U : Chain D n B) (v : D → B) (d : B) (j : Fin n)

variable {P U} {m : D → Bool} (h : Form P m U)

open PowerPrice
variable {s : Schedule P} {T M R C b : ℝ} {p : PriceAt B}

include h
lemma Form.out (i k : D) (hk : ¬(group P m).rel i k) :
    carry U v d j i k = 0 ∧ localA U v d j i k = 0 ∧ localC U v d j i k = 0 := by
  obtain ⟨hs,hd⟩ := h.extend v j i k hk
  simp [carry,localA,localC,hs,hd,h.via v j _ (h.keeps.direct _) i k hk,
    h.via v j _ (h.keeps.adj _) i k hk]

lemma Form.unmixed (i : D) (hi : m i = true) (a c w : D → B) :
    U.step v a c d j w i = a i + v i * w i := by
  have he := fun k => h.out v d j i k (fun e => Bool.false_ne_true (e.1.symm.trans hi))
  simp [wire_step,mulVec,dotProduct,fun k => (he k).1,fun k => (he k).2.1,fun k => (he k).2.2]

omit h [Fintype D] in
def Over (p : PriceAt B) (b r : ℝ) (x : B) := p.av x < Real.exp (-(r/b))

omit h [Fintype D] in
lemma Gets.over {r r' : ℝ} {x : B} (hx : Gets p b r' x) (hb : 0 < b)
    (hr : r < r') : Over p b r x :=
  lt_of_le_of_lt hx (Real.exp_lt_exp.mpr (neg_lt_neg (div_lt_div_of_pos_right hr hb)))

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Ultrametric valuation gain on the propagating and local error terms.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K X D J : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env J D n)
open Matrix
variable {B : Type} [Field B] [Fintype D] (U : Chain D n B) (v : D → B) (d : B) (j : Fin n)

variable {P U} {m : D → Bool} (h : Form P m U)

open PowerPrice
variable {s : Schedule P} {T M R C b : ℝ} {p : PriceAt B}
variable {v d j}

structure Wire (s : Schedule P) (T M R C : ℝ) (p : PriceAt B) (b : ℝ)
    (U : Chain D n B) (v : D → B) (d : B) (j : Fin n) : Prop where
  large : s.Large T M R C
  pos : 0 < b
  entries : Inside p.int U
  edge : ∀ i, Gets p b (s.step T i j) (v i)
  deform : Over p b (-M) (1-d)

variable (w : Wire s T M R C p b U v d j)
include w
lemma Wire.via_gain {N : Matrix D D B} (hn : ∀ i k, N i k ∈ p.int) (i k : D) :
    Gets p b (2*M+C) (via U v j N i k) := by
  rw [via_row]
  exact Gets.sum fun r _ => (((w.edge r).weaken w.pos (w.large.spare r j)).left
    (w.entries.hi ..)).right (hn ..)

include h
lemma Wire.detour_gain (i k : D) :
    Gets p b (s.step T k j + (2*M+C)) (detour U v j i k) := by
  rw [detour_row,add_comm (s.step T k j)]
  refine Gets.sum fun r _ => ?_
  by_cases hl : U.lo j.succ r k = 0
  · rw [hl,mul_zero]; exact .zero
  refine ((w.via_gain (w.entries.jump _) _ _).mul
    ((w.edge r).weaken w.pos ?_)).right (w.entries.lo ..)
  rcases h.lower _ _ _ hl with rfl|e
  · exact le_rfl
  linarith [w.large.gap k r j e,w.large.buffer.pos,w.large.buffer.Cpos]

lemma Wire.straight_gain (i k : D) :
    Gets p b (s.step T k j + if freq P j.succ i < freq P j.succ k then 0 else 2*M+C)
      (straight U v j i k) := by
  rw [h.straight_row]
  refine Gets.sum fun r _ => ?_
  by_cases he : i = r ∧ r = k
  · rw [ite_eq_left he]; exact .zero
  rw [ite_eq_right he]
  by_cases hl : U.lo j.succ r k = 0
  · rw [hl,mul_zero]; exact .zero
  by_cases hu : U.hi j i r = 0
  · rw [hu,zero_mul,zero_mul]; exact .zero
  refine (((w.edge r).weaken w.pos ?_).left (w.entries.hi ..)).right (w.entries.lo ..)
  rcases h.lower _ _ _ hl with rfl|e
  · rcases h.upper _ _ _ hu with rfl|e
    · exact (he ⟨rfl,rfl⟩).elim
    rw [ite_eq_left e,add_zero]
  split
  · linarith [w.large.gap k r j e,w.large.buffer.pos,w.large.buffer.Cpos]
  exact w.large.gap k r j e

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Strict score surplus for transferring errors through a scaled local model.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K X D J : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env J D n)
open Matrix
variable {B : Type} [Field B] [Fintype D] (U : Chain D n B) (v : D → B) (d : B) (j : Fin n)

variable {P U} {m : D → Bool} (h : Form P m U)

open PowerPrice
variable {s : Schedule P} {T M R C b : ℝ} {p : PriceAt B}
variable {v d j}

variable (w : Wire s T M R C p b U v d j)

omit [Fintype D] in
lemma Over.times {r t a : ℝ} {x y : B}
    (hx : Over p b r x) (hy : Gets p b t y) (hb : 0 < b)
    (he : a ≤ r+t) : Over p b a (x*y) := by
  unfold Over
  rw [map_mul]
  refine lt_of_lt_of_le (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hx hy
    (p.av.nonneg _) (Real.exp_pos _)) ?_
  rw [← Real.exp_add,← neg_add,← add_div]
  exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right he hb.le))

include w
lemma Wire.locals (i k : D) :
    Over p b C (localA U v d j i k) ∧ Over p b C (localC U v d j i k) := by
  have he : C ≤ -M + (2*M+C) := by linarith [w.large.buffer.pos]
  exact ⟨w.deform.times (w.via_gain (w.entries.direct _) _ _) w.pos he,
    w.deform.times (w.via_gain (w.entries.adj _) _ _) w.pos he⟩

include h
lemma Wire.carries (i k : D) : Over p b (s.rateIn T M C j i k) (carry U v d j i k) := by
  refine w.deform.times ((w.straight_gain h i k).add
    ((w.detour_gain h i k).weaken w.pos ?_)) w.pos ?_
  · split <;> linarith [w.large.buffer.pos,w.large.buffer.Cpos]
  unfold Schedule.rateIn
  split <;> linarith [w.large.buffer.pos]

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Multiplier coordinates for the comparison sensor and their exact scores.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
variable {z : Option (Vars D n) → B}
  {T M C R κ u b : ℝ} {η : D → ℝ} {ρ : Rows D n ℝ}
  {p : PriceAt B} {P} {s : Schedule P}

def anchor (P : Mux K env J D n) (z : Option (Vars D n) → B) (i : D) (t : P.Term i) :=
  pref (wireVars z) t.1 i * (if t.2.isSome then marks m (fun k => z (some (.inr k))) i else 1)

lemma ExactValues.anchor_av (h : ExactValues p z b κ u η (adjusted P 1 T κ ρ)) (i : D) (t : P.Term i) :
    Exact p b (P.score 1 T (change m κ η) (correction m κ ρ η) i t) (anchor m P z i t) := by
  have he := exact_prefix h.edge t.1 i
  rw [acc_adjusted] at he
  simp only [anchor,Mux.score,correction,change,marks]
  split_ifs <;> first | (rw [mul_one]; convert he using 1; ring) |
    (convert he.mul (h.mark i) using 1; ring)

lemma Schedule.shift (hs : s.β = correction m κ ρ η) (i : D) (j : Fin n) :
    s.step T i j = adjusted P 1 T κ ρ j.succ i := by
  simp only [step_eq,hs,correction,acc_succ,Pi.add_apply,adjusted,step_succ]
  ring

lemma Schedule.origin (hs : s.β = correction m κ ρ η) (i : D) (hi : m i = false) :
    s.first T i = adjusted P 1 T κ ρ 0 i := by
  simp [first,pitch,hs,correction,change,hi,adjusted,step_zero,score_step,add_assoc]

lemma ExactValues.wire (h : ExactValues p z b κ u η (adjusted P 1 T κ ρ))
    (hs : s.β = correction m κ ρ η) (hl : s.Large T M R C) (hb : 0 < b)
    (hm : κ*u < M) {U : Chain D n B} (he : Inside p.int U) (j : Fin n) :
    Wire s T M R C p b U (wireVars z j.succ) (z none) j := by
  refine ⟨hl,hb,he,fun i => ?_,?_⟩
  · rw [s.shift m hs]
    exact (h.edge ..).gets
  have hh : Gets p b (0:ℝ) 1 := gets_zero.mpr (one_mem _)
  exact ((hh.weaken hb (show -(max 0 (κ*u)) ≤ 0 by simp)).sub
    (h.ind.gets.weaken hb (by linarith [le_max_right 0 (κ*u)]))).over hb
    (neg_lt_neg (max_lt hl.buffer.pos hm))

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Unmixed outputs evaluate exactly to the original powered experiment.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
variable [NumberField K] [IsGalois ℚ K] [CharZero A] [IsAlgClosed A]
  [Fintype D] {b : ℝ} (τ : K →+* ℂ)
  (Q : Template K D n)

open MvPolynomial
variable (σ : A →+* B) (z : Option (Vars D n) → B)

omit [NumberField K] [IsGalois ℚ K] [Fintype D] in
lemma at_node (x : P.Assign b) (j : Fin (n+1)) (i : D) :
    reading P e m σ z x j i = σ (e (P.carrier true i j x.1)) +
      ∑ a : P.Piece i, marks m (fun k => z (some (.inr k))) i *
        σ (e (P.win i).d * Seed.value A (x.2 ⟨i,j,a⟩)) := by
  simp only [reading,Chain.each,liftSig,eval₂Hom_rename,signal,map_add,map_sum,eval₂Hom_C]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [map_mul,eval₂Hom_C,marks]
  split <;> simp [extra]

lemma standalone [Fintype J] (ho : Ordered P m Q) (i : D) (hi : m i = true)
    (x : P.Assign b) (T : ℝ) :
    vals P e m τ Q σ z i x =
    (P.rig e 1 T true b).signal σ (anchor m P z) i x := by
  let U := (read Q z (σ.comp e)).inner
  let v := wireVars z
  let a := reading P e m σ z x
  let c := reflection P e τ σ z x
  have hu : Form P m U := evaluated_form ho _
  have he (j : Fin (n+1)) : U.run v a c (z none) j i = U.run v a c 1 j i := by
    induction j using Fin.reverseInduction with
    | last => simp
    | cast j ih => rw [Chain.run_cast,Chain.run_cast,hu.unmixed _ _ _ i hi,hu.unmixed _ _ _ i hi,ih]
  rw [vals_eq,row]
  change v 0 i * U.run v a c (z none) 0 i = _
  rw [he,← Pi.mul_apply,← Chain.final_one,U.final_sum v a c (pref v) rfl (pref_succ v)]
  rw [Rig.signal,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_option]
  simp only [a,at_node,v,anchor,Mux.rig,Mux.coefficient,Option.isSome_none,
    Option.isSome_some,Bool.false_eq_true,↓reduceIte,mul_one,mul_add,Finset.mul_sum,mul_assoc]

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Reading a field-valued function after reduction with a prescribed radial probe.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K X D J : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env J D n)

open PowerPrice World Asymptotic
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
variable [NumberField K] {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {Y : L.I → Type} [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    {E : ∀ i, Env (Y i)} {I : Sector} {f g : ℝ → ℝ}
    {H G : Read L.series (fun k => E k.1)} {y y' : ∀ i, Y i → L.B}

def screen (L : ScaledModel v κ) {Y : L.I → Type} (y : ∀ i, Y i → L.B) (k : L.ι) (x : Y k.1) :=
  L.red k (y k.1 x)

structure Clean (L : ScaledModel v κ) {Y : L.I → Type} (E : ∀ i, Env (Y i))
    (I : Sector) (y : ∀ i, Y i → L.B) : Prop where
  typed : ∀ i, (E i).Typed I (y i)
  mem : ∀ i x, y i x ∈ (L.lab i).O

structure Visible (H : Read L.series (fun k => E k.1)) (I : Sector)
    (f : ℝ → ℝ) (y : ∀ i, Y i → L.B) : Prop extends Clean L E I y where
  showAt : ∀ {W : World L.series} {z : W.Val (fun k => Y k.1)}, W.Sees H z →
    W.Has (L.win I .id 0 f) (fun k w => screen L y k (z k w))

omit [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)] in
lemma Clean.screen (h : Clean L E I y) :
    ∀ᶠ k in L.U, (E k.1).Typed I (Cascade.screen L y k) :=
  .of_forall fun k _ _ e => congrArg (L.red k) (h.typed _ e)

omit [∀ i, Nonempty (Y i)] in
lemma Clean.event (h : Clean L E I y) :
    ∀ᶠ (k : L.ι) in L.U, ∀ x, y k.1 x ∈ (L.lab k.1).S k.2 :=
  L.eventually_iff.mpr (.of_forall fun i => eventually_all.mpr fun x : Y i =>
    (L.lab i).eventually_mem_S (h.mem i x))

lemma Visible.below (h : Visible H I f y) : (L.win I .id 0 f).read (screen L y) ≤ H :=
  Read.le_iff.mpr fun _ _ hx => (sees_read h.toClean.screen).mpr ⟨hx.assigns,h.showAt hx⟩

lemma Clean.visible (h : Clean L E I y) (he : (L.win I .id 0 f).read (Cascade.screen L y) ≤ H) :
    Visible H I f y :=
  ⟨h, fun hx => ((sees_read h.screen).mp (hx.mono he)).2⟩

lemma Visible.change (h : Visible H I f y) (hf : Radial 0 f) (hg : Radial 0 g)
    (e : ∀ r, 0 < r → g r ≤ f r) : Visible H I g y :=
  ⟨h.toClean, fun hx => (h.showAt hx).mono (L.win_mono hg hf e)⟩

lemma Visible.relax (h : Visible H I f y) (e : H ≤ G) : Visible G I f y :=
  ⟨h.toClean, fun hx => h.showAt (hx.mono e)⟩

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Visibility is additive and closed under finite sums.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K X D J : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env J D n)

open PowerPrice World Asymptotic
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
variable [NumberField K] {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {Y : L.I → Type} [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    {E : ∀ i, Env (Y i)} {I : Sector} {f g : ℝ → ℝ}
    {H G : Read L.series (fun k => E k.1)} {y y' : ∀ i, Y i → L.B}

lemma Visible.zero : Visible H I f (fun _ _ => 0) := by
  refine ⟨⟨fun _ _ _ _ => rfl,fun _ _ => zero_mem _⟩,?_⟩
  intro W z _
  refine has_zero.congr (.of_forall fun k => funext fun w => ?_)
  exact ((L.lab k.1).red_zero _).symm

lemma Visible.add (h : Visible H I f y) (h' : Visible H I f y') :
    Visible H I f (fun i x => y i x + y' i x) := by
  refine ⟨⟨fun i _ _ e => congrArg₂ (·+·) (h.typed i e) (h'.typed i e),
    fun _ _ => add_mem (h.mem ..) (h'.mem ..)⟩,?_⟩
  intro W z hz
  refine ((h.showAt hz).add (h'.showAt hz)).congr ?_
  filter_upwards [h.toClean.event,h'.toClean.event] with k hu hv
  exact funext fun w => ((L.lab k.1).red_add (hu (z k w)) (hv (z k w))).symm

lemma Visible.sum {ι : Type} {t : Finset ι} {a : ι → ∀ i, Y i → L.B}
    (h : ∀ j, Visible H I f (a j)) :
    Visible H I f (fun i x => ∑ j ∈ t, a j i x) := by
  induction t using Finset.induction_on with
  | empty => simpa using (Visible.zero (H:=H) (I:=I) (f:=f))
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Transfer through constant and exactly scored factors.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K X D J : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env J D n)

open PowerPrice World Asymptotic
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
variable [NumberField K] {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {Y : L.I → Type} [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    {E : ∀ i, Env (Y i)} {I : Sector} {f g : ℝ → ℝ}
    {H G : Read L.series (fun k => E k.1)} {y y' : ∀ i, Y i → L.B}
variable {a : L.I → L.B} {d : ℝ}

lemma Visible.act (h : Visible H I g y) (ha : ∀ i, a i ∈ (L.lab i).O)
    (he : ∀ {W : World L.series} {z : W.Val L.R},
      W.Has (L.win I .id 0 g) z →
      W.Has (L.win I .id 0 f) (fun k w => L.red k (a k.1) * z k w)) :
    Visible H I f (fun i x => a i * y i x) := by
  refine ⟨⟨fun i _ _ e => congrArg (a i * ·) (h.typed i e),
    fun _ _ => mul_mem (ha _) (h.mem ..)⟩,?_⟩
  intro W z hz
  refine (he (h.showAt hz)).congr ?_
  have hev : ∀ᶠ (k : L.ι) in L.U, a k.1 ∈ (L.lab k.1).S k.2 :=
    L.eventually_iff.mpr (.of_forall fun i => (L.lab i).eventually_mem_S (ha i))
  filter_upwards [hev,h.toClean.event] with k hu hv
  exact funext fun w => ((L.lab k.1).red_mul hu (hv (z k w))).symm

lemma Visible.constant (h : Visible H I f y) (hf : Radial 0 f)
    (ha : ∀ i, a i ∈ (L.lab i).O) :
    Visible H I f (fun i x => a i * y i x) := by
  apply h.act ha
  intro W z hz
  rw [← L.view_full] at hz ⊢
  exact ScaledModel.has_view_const_mul hf _ hz

open Real
def Scored (L : ScaledModel v κ) (d : ℝ) (a : L.I → L.B) :=
  ∀ i, (L.lab i).av (a i) = exp (-(d/L.b i))

lemma Scored.mem (h : Scored L d a) (hd : 0 < d) (i : L.I) : a i ∈ (L.lab i).O := by
  apply (L.lab i).mem_O_of_lt
  rw [h i,exp_lt_one_iff,neg_neg_iff_pos]
  exact div_pos hd (L.b_pos _)

lemma Scored.val (h : Scored L d a) (hd : 0 < d) :
    L.Val (fun k => L.red k (a k.1)) d := by
  refine ⟨a,.of_forall fun i => ⟨h.mem hd i,?_⟩,.of_forall fun _ => rfl,?_⟩
  · exact ne_zero_of_map ((h i).trans_ne (exp_pos _).ne')
  refine tendsto_const_nhds.congr (fun i => ?_)
  rw [h i,log_exp,neg_neg,mul_div_cancel₀ _ (L.b_pos i).ne']

lemma Visible.scale (h : Visible H I g y) (hf : Radial 0 f) (hg : Radial 0 g)
    (ha : Scored L d a) (hd : 0 < d) (e : ∀ r, 0 < r → f r ≤ g r + d/r) :
    Visible H I f (fun i x => a i * y i x) := by
  have ht := h.change hg (hf.tilt hd.le) (fun r hr => max_le (hg.le hr)
    (sub_le_iff_le_add.mpr (e r hr)))
  apply ht.act (ha.mem hd)
  intro W z hz
  rw [← L.win_pull_scale hf (ha.val hd)] at hz
  exact (has_pull.mp hz).2

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Transfer a coefficient with surplus valuation and use a direct tap for fresh terms.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K X D J : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env J D n)

open PowerPrice World Asymptotic
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
variable [NumberField K] {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {Y : L.I → Type} [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    {E : ∀ i, Env (Y i)} {I : Sector} {f g : ℝ → ℝ}
    {H G : Read L.series (fun k => E k.1)} {y y' : ∀ i, Y i → L.B}
variable {a : L.I → L.B} {d : ℝ}

lemma Visible.over (h : Visible H I g y) (hf : Radial 0 f) (hg : Radial 0 g)
    (ha : ∀ i, Over (L.lab i).toPriceAt (L.b i) d (a i)) (hd : 0 < d)
    (e : ∀ r, 0 < r → f r ≤ g r + d/r) :
    Visible H I f (fun i x => a i * y i x) := by
  let t := fun i => (L.lab i).lab.scl (d/L.b i)
  have ht : Scored L d t := fun i => (L.lab i).lab.av_scl _
  have hu (i : L.I) : a i / t i ∈ (L.lab i).O := by
    apply (L.lab i).mem_O_of_lt
    rw [map_div₀,ht i,div_lt_one (Real.exp_pos _)]
    exact ha i
  have he := (h.scale hf hg ht hd e).constant hf hu
  convert he using 1
  exact funext fun i => funext fun x => by
    dsimp only
    rw [← mul_assoc,div_mul_cancel₀ _ ((L.lab i).lab.scl_ne_zero _)]

lemma Clean.tap (h : Clean L E I y) (hf : Radial 0 f) {t : ℝ}
    (he : ∀ r, 0 < r → f r ≤ t)
    (ha : ∀ {W : World L.series} {z : W.Val (fun k => Y k.1)}, W.Sees H z →
      W.At (up t) (fun k w => Cascade.screen L y k (z k w))) :
    Visible H I f y := by
  refine ⟨h,?_⟩
  intro W z hz
  exact Has.mono (has_tap.mpr ⟨hz.assigns.typed h.screen,ha hz⟩) (L.win_le_tap hf he)

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Transmit reads across a matrix coupling only compatible mixed columns.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K X D J : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env J D n)

open PowerPrice World Asymptotic
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
variable [NumberField K] {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {Y : L.I → Type} [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    {E : ∀ i, Env (Y i)} {I : Sector} {f g : ℝ → ℝ}
    {H G : Read L.series (fun k => E k.1)} {y y' : ∀ i, Y i → L.B}

open Matrix
variable [Fintype D] {P} {m : D → Bool} {s : Schedule P} {T M R C : ℝ}
    {j : Fin n} {i : D} {r : D → ℝ} {q : D → ℝ → ℝ}
    {N : L.I → Matrix D D L.B} {x : ∀ t, Y t → D → L.B}

lemma Visible.matrix (hf : Radial 0 f) (hg : ∀ k, Radial 0 (q k))
    (hp : ∀ k, 0 < r k)
    (hs : ∀ t k, ¬(group P m).rel i k → N t i k = 0)
    (hn : ∀ t k, Over (L.lab t).toPriceAt (L.b t) (r k) (N t i k))
    (hy : ∀ k, m k = false → Visible H (P.sector k) (q k) (fun t y => x t y k))
    (he : ∀ k, P.start i = P.start k → ∀ u, 0 < u → f u ≤ q k u + r k/u) :
    Visible H (P.sector i) f (fun t y => (N t *ᵥ x t y) i) := by
  refine Visible.sum (a:=fun k t y => N t i k * x t y k) fun k => ?_
  by_cases e : (group P m).rel i k
  · rw [show P.sector i = P.sector k from e.2.2.1]
    exact (hy k e.2.1).over hf (hg k) (fun t => hn t k) (hp _) (he k e.2.2.2)
  simp only [fun t => hs t k e,zero_mul]
  exact Visible.zero

structure Sending (s : Schedule P) (T M R C : ℝ) (m : D → Bool) (L : ScaledModel v κ)
    (U : L.I → Chain D n L.B) (V : L.I → D → L.B) (d : L.I → L.B) (j : Fin n) : Prop where
  large : s.Large T M R C
  form : ∀ t, Form P m (U t)
  wire : ∀ t, Wire s T M R C (L.lab t).toPriceAt (L.b t) (U t) (V t) (d t) j
  exactEdge : ∀ i, Scored L (s.step T i j) (fun t => V t i)

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
One reverse step of the coupled chain supplies all available readings.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K X D J : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env J D n)

open PowerPrice World Asymptotic
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
variable [NumberField K] {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {Y : L.I → Type} [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    {E : ∀ i, Env (Y i)} {I : Sector} {f g : ℝ → ℝ}
    {H G : Read L.series (fun k => E k.1)} {y y' : ∀ i, Y i → L.B}

open Matrix
variable [Fintype D] {P} {m : D → Bool} {s : Schedule P} {T M R C : ℝ}
    {j : Fin n} {i : D} {r : D → ℝ} {q : D → ℝ → ℝ}
    {N : L.I → Matrix D D L.B} {x : ∀ t, Y t → D → L.B}
variable {U : L.I → Chain D n L.B} {V : L.I → D → L.B} {d : L.I → L.B}
    {a c : ∀ t, Y t → D → L.B}
    (w : Sending s T M R C m L U V d j)
include w

lemma Sending.down (hi : m i = false)
    (ha : ∀ k, m k = false → Visible H (P.sector k) (s.aid T k j.castSucc)
      (fun t y => a t y k))
    (hc : ∀ k, m k = false → Visible H (P.sector k) (s.gate T k j.castSucc)
      (fun t y => c t y k))
    (hx : ∀ k, m k = false → Visible H (P.sector k) (s.grant T k j.succ)
      (fun t y => x t y k)) :
    Visible H (P.sector i) (s.aid T i j.castSucc)
      (fun t y => (U t).step (V t) (a t y) (c t y) (d t) j (x t y) i) := by
  have hg := fun k => (w.large.valid k).gate j.castSucc
  have hf := (w.large.valid i).aid j.castSucc
  have hm := w.large.buffer.Cpos
  have he : 0 < s.step T i j := by linarith [w.large.buffer.pos,w.large.spare i j]
  simp only [wire_step,Pi.add_apply,Pi.mul_apply]
  refine (ha i hi).add (((hx i hi).scale hf ((w.large.valid i).grant _) (w.exactEdge i) he
    (fun r _ => s.diagonal T i j r)).add ((Visible.add ?_ ?_).add ?_))
  · exact Visible.matrix (m:=m) (N:=fun t => carry (U t) (V t) (d t) j) (x:=x)
      (q:=fun k => s.grant T k j.succ) (r:=s.rateIn T M C j i)
      hf (fun k => (w.large.valid k).grant _) (fun k => w.large.rate_pos i k j)
      (fun t k hk => ((w.form t).out _ _ _ i k hk).1)
      (fun t k => (w.wire t).carries (w.form t) i k) hx
      (fun _ eq _ => w.large.reach eq j)
  · exact Visible.matrix (m:=m) (N:=fun t => localA (U t) (V t) (d t) j) (x:=a)
      (q:=fun k => s.gate T k j.castSucc) (r:=fun _ => C) hf hg (fun _ => hm)
      (fun t k hk => ((w.form t).out _ _ _ i k hk).2.1)
      (fun t k => ((w.wire t).locals i k).1)
      (fun k hk => (ha k hk).change ((w.large.valid k).aid _) (hg k) (fun _ _ => le_max_left ..))
      (fun _ eq _ => w.large.common eq j)
  exact Visible.matrix (m:=m) (N:=fun t => localC (U t) (V t) (d t) j) (x:=c)
    (q:=fun k => s.gate T k j.castSucc) (r:=fun _ => C) hf hg (fun _ => hm)
    (fun t k hk => ((w.form t).out _ _ _ i k hk).2.2)
    (fun t k => ((w.wire t).locals i k).2) hc
    (fun _ eq _ => w.large.common eq j)

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
A network of mixed rows is available one level at a time.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K X D J : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env J D n)

open PowerPrice World Asymptotic
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
variable [NumberField K] {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {Y : L.I → Type} [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    {E : ∀ i, Env (Y i)} {I : Sector} {f g : ℝ → ℝ}
    {H G : Read L.series (fun k => E k.1)} {y y' : ∀ i, Y i → L.B}

open Matrix
variable [Fintype D] {P} {m : D → Bool} {s : Schedule P} {T M R C : ℝ}
    {j : Fin n} {i : D} {r : D → ℝ} {q : D → ℝ → ℝ}
    {N : L.I → Matrix D D L.B} {x : ∀ t, Y t → D → L.B}

variable {U : L.I → Chain D n L.B} {V : L.I → Rows D n L.B} {d : L.I → L.B}
    {a c u : ∀ t, Y t → Rows D n L.B}

structure Network (s : Schedule P) (T M R C : ℝ) (m : D → Bool)
    (H : Read L.series (fun k => E k.1)) (U : L.I → Chain D n L.B)
    (V : L.I → Rows D n L.B) (d : L.I → L.B)
    (a c u : ∀ t, Y t → Rows D n L.B) : Prop where
  large : s.Large T M R C
  send : ∀ j : Fin n, Sending s T M R C m L U (fun t => V t j.succ) d j
  run : ∀ t y, u t y = (U t).run (V t) (a t y) (c t y) (d t)
  fresh : ∀ j i, m i = false → Visible H (P.sector i) (s.aid T i j)
    (fun t y => a t y j i)
  conjugate : ∀ j i, m i = false → Visible H (P.sector i) (s.gate T i j)
    (fun t y => c t y j i)

namespace Network
variable (Nw : Network s T M R C m H U V d a c u)
def get (_ : Network s T M R C m H U V d a c u) (j : Fin (n+1)) (i : D)
    (f : ℝ → ℝ) : Read L.series (fun k => E k.1) :=
  if m i then ⊥ else (L.win (P.sector i) .id 0 f).read
    (screen L (Y:=Y) (fun t y => u t y j i))

def granted (j : Fin (n+1)) (i : D) := Nw.get j i (s.grant T i j)
def available (j : Fin (n+1)) (i : D) := Nw.get j i (s.aid T i j)
def before (j : Fin (n+1)) := H ⊔ Finset.univ.sup (Nw.granted j)

include Nw
lemma tail (hi : m i = false) :
    Visible H (P.sector i) (s.aid T i (Fin.last n)) (fun t y => u t y (Fin.last n) i) := by
  simp only [Nw.run,Chain.run_last]
  exact Nw.fresh _ i hi

lemma step (hi : m i = false)
    (hx : ∀ k, m k = false → Visible (Nw.before j.succ) (P.sector k)
      (s.grant T k j.succ) (fun t y => u t y j.succ k)) :
    Visible (Nw.before j.succ) (P.sector i) (s.aid T i j.castSucc)
      (fun t y => u t y j.castSucc i) := by
  have he (t) (y : Y t) : u t y j.castSucc =
      (U t).step (V t j.succ) (a t y j.castSucc) (c t y j.castSucc) (d t) j
        (u t y j.succ) := by rw [Nw.run, Chain.run_cast]
  simp only [he]
  exact (Nw.send j).down (a:=fun t y => a t y j.castSucc) (c:=fun t y => c t y j.castSucc)
    (x:=fun t y => u t y j.succ) hi (fun k h => (Nw.fresh _ k h).relax le_sup_left)
    (fun k h => (Nw.conjugate _ k h).relax le_sup_left) hx

lemma known (j : Fin (n+1)) (i : D) (hi : m i = false) :
    Visible (Nw.before j) (P.sector i) (s.grant T i j) (fun t y => u t y j i) := by
  have make (j : Fin (n+1)) (i : D) (hi : m i = false) (h : Clean L E (P.sector i) (fun t y => u t y j i)) : Visible (Nw.before j) (P.sector i) (s.grant T i j) (fun t y => u t y j i) := by
    apply h.visible
    apply le_sup_of_le_right
    simpa only [granted,get,hi,Bool.false_eq_true,↓reduceIte] using
      (Finset.le_sup (f:=Nw.granted j) (Finset.mem_univ i))
  induction j using Fin.reverseInduction generalizing i with
  | last => exact make _ _ hi (Nw.tail hi).toClean
  | cast j ih => exact make _ _ hi (Nw.step hi ih).toClean
end Network

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Cost of all the mixed rows, with individual tolls and no extra charge on unchanged rows.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K X D J : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env J D n)

open PowerPrice World Asymptotic
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
variable [NumberField K] {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {Y : L.I → Type} [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    {E : ∀ i, Env (Y i)} {I : Sector} {f g : ℝ → ℝ}
    {H G : Read L.series (fun k => E k.1)} {y y' : ∀ i, Y i → L.B}

open Matrix
variable [Fintype D] {P} {m : D → Bool} {s : Schedule P} {T M R C : ℝ}
    {j : Fin n} {i : D} {r : D → ℝ} {q : D → ℝ → ℝ}
    {N : L.I → Matrix D D L.B} {x : ∀ t, Y t → D → L.B}

variable {U : L.I → Chain D n L.B} {V : L.I → Rows D n L.B} {d : L.I → L.B}
    {a c u : ∀ t, Y t → Rows D n L.B}

namespace Network
variable (Nw : Network s T M R C m H U V d a c u)

def amount (_ : Network s T M R C m H U V d a c u) (j : Fin (n+1)) (i : D) :=
  if m i then 0 else
    (L.win (P.sector i) .id 0 (s.grant T i j)).defect
      (L.win (P.sector i) .id 0 (s.aid T i j))

def expense (_ : Network s T M R C m H U V d a c u) (i : D) :=
  if m i then 0 else toll L (P.sector i) (s.curve T i).resid

include Nw
lemma bill : (Nw.before 0).UB H (∑ i, Nw.expense i) := by
  apply stacked (g:=Nw.granted) (f:=Nw.available) (c:=Nw.amount)
  · intro j i
    by_cases hi : m i = true
    · simp only [available,granted,get,amount,hi,↓reduceIte]
      exact Read.ub_refl _
    simp only [available,granted,get,amount,hi]
    exact Probe.read_ub (Nw.known j i (Bool.eq_false_iff.mpr hi)).toClean.screen _ _
  · intro i
    unfold available get
    split
    · exact bot_le
    next hi => exact (Nw.tail (Bool.eq_false_iff.mpr hi)).below
  · intro j i
    unfold available get
    split
    · exact bot_le
    next hi => exact (Nw.step (Bool.eq_false_iff.mpr hi) (Nw.known j.succ)).below
  intro i
  by_cases hi : m i = true
  · simp [expense,amount,hi]
  simp only [expense,amount,hi]
  exact (Nw.large.valid i).defects L _

lemma request (hi : m i = false) :
    Visible (Nw.before 0) (P.sector i) (s.ask T i 0) (fun t y => u t y 0 i) :=
  (Nw.known 0 i hi).change ((Nw.large.valid i).grant _) ((Nw.large.valid i).ask _)
    (fun _ _ => le_max_left ..)

end Network

end OrderTriple.Cascade
end
