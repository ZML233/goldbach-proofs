import Conjectures.Erdos.Oai14OrderTriple.Gates
import Conjectures.Erdos.Oai14OrderTriple.Pooled

/-
SPDX-License-Identifier: Apache-2.0
The comparison sensor at scale zero and the direct noise taps.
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
variable {P} {s : Schedule P} {δ : D → ℝ} {T M R C : ℝ} {i : D}
    [Fintype J] [Fintype D] [Finite X] [Nonempty X]

def Schedule.baseLine (s : Schedule P) (v : FinPlace K) (δ : D → ℝ) :
    Mux.Schedule P v 0 := ⟨1,one_pos,δ,s.β⟩

omit [Fintype J] [Fintype D] [Finite X] [Nonempty X] in
lemma Schedule.curve_eq (i : D) :
    (s.baseLine v δ).curve T i (P.core i) = s.curve T i := by
  have he : (s.baseLine v δ).γ i = s.β i := by funext j; simp [Mux.Schedule.γ,baseLine]
  unfold Mux.Schedule.curve
  rw [he]; rfl

omit [Fintype J] [Fintype D] [Finite X] [Nonempty X] in
omit [NumberField K] in
lemma Schedule.node_eq (i : D) (j : Fin n) :
    ((s.baseLine v δ).port T i).level j = node P T i j.castSucc := by
  simp [Mux.Schedule.port,baseLine,node]

variable {Z : ScaledModel v 0} (r : (s.baseLine v δ).Run T Z)

abbrev deck : Read Z.series (fun k => P.rigEnv (r.b k.1)) :=
  (r.pages false).prod r.noiseBase

abbrev Audience (I : Sector) (f : ℝ → ℝ) (y : ∀ t, P.Assign (r.b t) → Z.B) :=
  Visible (L:=Z) (E:=fun t => P.rigEnv (r.b t)) (deck r) I f y

lemma seed_tap (i : D) (j : Fin (n+1))
    (a : ∀ t, Seed (r.b t) → Z.B) (ha : ∀ t x, a t x ∈ (Z.lab t).O)
    {f : ℝ → ℝ} (hf : Radial 0 f)
    (he : ∀ u, 0 < u → f u ≤ (s.curve T i).level j) :
    Audience r (P.sector i) f
      (fun t x => a t (x.2 ⟨i,j,P.core i⟩)) := by
  have h : Clean Z (fun t => P.rigEnv (r.b t)) (P.sector i)
      (fun t x => a t (x.2 ⟨i,j,P.core i⟩)) :=
    ⟨fun t _ _ e => congrArg (a t) (e.2 ⟨i,j,P.core i⟩ (P.win i).cut.le),fun _ _ => ha ..⟩
  refine h.tap hf he ?_
  intro W z hz
  let l : P.Noise := ⟨i,j,P.core i⟩
  have hu := ((r.sees_noiseBase.mp (sees_prod.mp hz).2 l).zero.map
    (fun k x => Z.red k (a k.1 x)))
  rw [shift_at,sub_neg_eq_add,zero_add] at hu
  exact hu

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Fresh signal values and their field conjugates are available at the low gate.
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
variable {P} {s : Schedule P} {δ : D → ℝ} {T M R C : ℝ} {i : D}
    [Fintype J] [Fintype D] [Finite X] [Nonempty X]
variable {Z : ScaledModel v 0} (r : (s.baseLine v δ).Run T Z)

lemma page_gate (h : s.Large T M R C) (i : D) (j : Fin (n+1))
    (a : 𝓞 K → Z.B) (ha : ∀ t x, a x ∈ (Z.lab t).O) (hz : a 0 = 0) :
    Audience r (P.sector i) (s.gate T i j)
      (fun _ x => a (P.carrier true i j x.1)) := by
  cases j using Fin.lastCases with
  | last =>
    simp only [Mux.carrier,↓reduceIte,Fin.lastCases_last,hz]
    exact Visible.zero
  | cast j =>
    have hh : Clean Z (fun t => P.rigEnv (r.b t)) (P.sector i)
        (fun _ x => a (P.carrier true i j.castSucc x.1)) := by
      refine ⟨fun _ _ _ e => congrArg a ?_,fun _ _ => ha ..⟩
      simp only [Mux.carrier,↓reduceIte,Fin.lastCases_castSucc]
      exact (P.win i).typed (e.1 _)
    refine hh.tap ((h.valid i).gate _) (fun _ => h.signal i j.castSucc) ?_
    intro W z hw
    have hx := ((r.sees_pages false).mp (sees_prod.mp hw).1).1
    have hu := ((r.sees_pageBase.mp hx (P.page i j)).assigns.zero.map
      (fun k x => Z.red k (a ((P.win i).x x))))
    rw [shift_at,sub_neg_eq_add,zero_add,Mux.Schedule.Run.at_slot,Schedule.node_eq] at hu
    simp only [screen,Mux.carrier,↓reduceIte,Fin.lastCases_castSucc]
    exact hu

omit [Fintype J] [Fintype D] [Finite X] [Nonempty X] in
lemma integral_emb (t : Z.I) (x : 𝓞 K) : r.σ (r.e x) ∈ (Z.lab t).O :=
  (Z.lab t).mem_O_of_isIntegral (x.prop.map (r.σ.comp r.e).toIntAlgHom)

omit [Fintype J] [Fintype D] [Finite X] [Nonempty X] in
lemma integral_conj [IsGalois ℚ K] (τ : K →+* ℂ) (t : Z.I) (x : 𝓞 K) :
    r.σ (r.e (reflect τ x)) ∈ (Z.lab t).O :=
  (Z.lab t).mem_O_of_isIntegral ((x.prop.map (reflect τ).toRingEquiv.toRingHom.toIntAlgHom).map
    (r.σ.comp r.e).toIntAlgHom)

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Reuse the original signal channel for the deeper part of a whole-sector reading.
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
variable {P} {s : Schedule P} {δ : D → ℝ} {T M R C : ℝ} {i : D}
    [Fintype J] [Fintype D] [Finite X] [Nonempty X]
variable {Z : ScaledModel v 0} (r : (s.baseLine v δ).Run T Z)

omit [Fintype J] [Fintype D] [Finite X] [Nonempty X] in
lemma full_win {c : Cut} (hc : c.J = c.I) (f : ℝ → ℝ) :
    Z.view c .id 0 f = Z.win c.I .id 0 f := by
  cases c with
  | mk i j h =>
    change j = i at hc
    subst j
    exact Z.view_full

open Mux.Schedule.Run
lemma signal_deep (h : s.Large T M R C)
    (hf : (P.win i).cut.J = (P.win i).cut.I) (hd : δ i = 0) (j : Fin n)
    {W : World Z.series} {x : W.Val (fun _ => J → X)} (hx : W.Sees (r.pages false) x) :
    W.Has (Z.win (P.sector i) .id 0
      (fun u => max 0 ((s.curve T i).cap u - s.p T i j.castSucc/u)))
      (r.sIn W x i j) := by
  have hu : Z.Val (r.sigCoeff i j) (s.p T i j.castSucc) := by
    have hh := r.val_sigCoeff i j
    simpa [Mux.Schedule.port,Mux.Schedule.η,Schedule.baseLine,Schedule.p,Schedule.curve,
      Mux.curve,hd] using hh
  have he := ((r.sees_pages false).mp hx).2 i j
  rw [channel,Port.channel_upper,Schedule.curve_eq,full_win hf] at he
  have hb := ((r.sees_pages false).mp hx).1
  rw [← Z.win_pull_scale (h.valid i).curve.radial_cap hu,has_pull,has_tap]
  exact ⟨⟨r.typed_sIn hb i j,(r.at_sIn hb i j).cool (by simp [(r.ok.port i).level j])⟩,he⟩

omit [Fintype J] [Fintype D] [Finite X] [Nonempty X] in
lemma page_eq (hl : r.live = true) (j : Fin n) (W : World Z.series) (x : W.Val r.Data) :
    (fun k w => Z.red k (r.σ (r.e (P.carrier true i j.castSucc (x k w).1)))) =
      r.sIn W (fun k w => (x k w).1) i j := by
  funext k w
  simp only [Mux.carrier,↓reduceIte,Fin.lastCases_castSucc,sIn,Mux.Schedule.Run.sig,hl]
  rw [← RingHom.comp_apply,r.emb]
  exact Z.red_emb ..

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Join the two readings and reduce the set of noises to the whole-sector one.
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
variable {P} {s : Schedule P} {δ : D → ℝ} {T M R C : ℝ} {i : D}
    [Fintype J] [Fintype D] [Finite X] [Nonempty X]
variable {Z : ScaledModel v 0} (r : (s.baseLine v δ).Run T Z)

lemma page_visible (hl : r.live = true) (h : s.Large T M R C)
    (hf : (P.win i).cut.J = (P.win i).cut.I) (hd : δ i = 0) (j : Fin (n+1)) :
    Audience r (P.sector i) (s.aid T i j) (fun _ x => r.σ (r.e (P.carrier true i j x.1))) := by
  cases j using Fin.lastCases with
  | last =>
    simp only [Mux.carrier,↓reduceIte,Fin.lastCases_last,map_zero]
    exact Visible.zero
  | cast j =>
    have hp := page_gate r h i j.castSucc (fun x => r.σ (r.e x)) (integral_emb r) (by simp)
    refine ⟨hp.toClean,?_⟩
    intro W z hz
    have hc := (h.valid i).curve.radial_cap
    have hs := (h.valid i).curve.slope j.castSucc
    have he := Z.win_sup (I:=P.sector i) (S:=.id) ((h.valid i).gate j.castSucc)
      (hc.tilt hs)
    have ht : s.aid T i j.castSucc = (fun u => max (s.gate T i j.castSucc u)
        (max 0 ((s.curve T i).cap u - s.p T i j.castSucc / u))) := by
      funext u; simp only [Schedule.aid,Sensor.listen,zero_add]
    rw [ht, Schedule.p,← he,has_sup]
    refine ⟨hp.showAt hz,?_⟩
    unfold screen
    rw [page_eq r hl j W z]
    exact signal_deep r h hf hd j (sees_prod.mp hz).1

omit [NumberField K] [Fintype J] [Fintype D] [Finite X] [Nonempty X] in
lemma core_only (hf : (P.win i).cut.J = (P.win i).cut.I) (k : P.Piece i) :
    k = P.core i := by
  apply Subtype.ext
  exact ((Finset.mem_singleton.mp ((P.win i).cut.parts_self hf ▸ k.property))).trans hf.symm

omit [Fintype J] [Fintype D] [Finite X] [Nonempty X] in
lemma seed_inverse (t : Z.I) (x : Seed (r.b t)) :
    r.σ ((Seed.value r.F x)⁻¹) ∈ (Z.lab t).O := by
  obtain ⟨l,hl,he⟩ := (Seed.value_finOrder r.F x).exists_pow_eq_one
  apply (Z.lab t).mem_O_of_isIntegral
  apply IsIntegral.of_pow hl
  rw [← map_pow,inv_pow,he,inv_one,map_one]
  exact isIntegral_one

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
The two input vectors have all required readings for the mixed rows.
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
variable {P} {s : Schedule P} {δ : D → ℝ} {T M R C : ℝ} {i : D}
    [Fintype J] [Fintype D] [Finite X] [Nonempty X]
variable {Z : ScaledModel v 0} (r : (s.baseLine v δ).Run T Z)
variable {m : D → Bool} (z : Z.I → Option (Vars D n) → Z.B)

omit [NumberField K] [Fintype J] [Fintype D] [Finite X] [Nonempty X] in
lemma piece_sum {A : Type} [AddCommMonoid A]
    (hf : (P.win i).cut.J = (P.win i).cut.I) (g : P.Piece i → A) :
    ∑ k, g k = g (P.core i) :=
  Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun k _ he => (he (core_only hf k)).elim

lemma fresh (hl : r.live = true) (h : s.Large T M R C)
    (hf : (P.win i).cut.J = (P.win i).cut.I) (hd : δ i = 0) (hi : m i = false)
    (j : Fin (n+1)) :
    Audience r (P.sector i) (s.aid T i j)
      (fun t x => reading P r.e m r.σ (z t) x j i) := by
  simp only [at_node,marks,hi,Bool.false_eq_true,↓reduceIte,one_mul,piece_sum hf]
  refine (page_visible r hl h hf hd j).add
    (seed_tap r i j (fun _ x => r.σ (r.e (P.win i).d * Seed.value r.F x)) ?_
      ((h.valid i).aid j) (fun _ => h.noise i j))
  intro t x
  rw [map_mul]
  exact mul_mem (integral_emb r ..) ((Z.lab t).mem_O_of_isIntegral
    ((Seed.value_integral r.F x).map r.σ.toIntAlgHom))

open MvPolynomial
lemma fresh_ref [IsGalois ℚ K] (τ : K →+* ℂ) (h : s.Large T M R C)
    (hf : (P.win i).cut.J = (P.win i).cut.I) (j : Fin (n+1)) :
    Audience r (P.sector i) (s.gate T i j)
      (fun t x => reflection P r.e τ r.σ (z t) x j i) := by
  simp only [reflection,Chain.each,liftRef,eval₂Hom_C,mirror,piece_sum hf,map_add]
  refine (page_gate r h i j (fun x => r.σ (r.e (reflect τ x))) (integral_conj r τ)
    (by simp)).add (seed_tap r i j
      (fun _ x => r.σ (r.e (reflect τ (P.win i).d) * (Seed.value r.F x)⁻¹))
      ?_ ((h.valid i).gate j) (fun _ hu => (le_max_left ..).trans (h.noise i j hu)))
  intro t x
  rw [map_mul]
  exact mul_mem (integral_conj r τ ..) (seed_inverse r ..)

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Conditions on scaled coordinates giving a reading network for the actual emitted signals.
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
variable {P} {s : Schedule P} {δ : D → ℝ} {T M R C : ℝ} {i : D}
    [Fintype J] [Fintype D] [Finite X] [Nonempty X]
variable {Z : ScaledModel v 0} (r : (s.baseLine v δ).Run T Z)
variable {m : D → Bool} (z : Z.I → Option (Vars D n) → Z.B)
variable [IsGalois ℚ K] (τ : K →+* ℂ) (Q : Template K D n)

def Whole (P : Mux K env J D n) (m : D → Bool) : Prop :=
  ∀ i, m i = false → (P.win i).cut.J = (P.win i).cut.I

structure Socket (m : D → Bool) (r : (s.baseLine v δ).Run T Z)
    (z : Z.I → Option (Vars D n) → Z.B) (Q : Template K D n) (M R C : ℝ) : Prop where
  whole : Whole P m
  live : r.live = true
  large : s.Large T M R C
  ordered : Ordered P m Q
  anchored : ∀ t, r.z t = anchor m P (z t)
  free : ∀ i, m i = false → δ i = 0
  first : ∀ i, m i = false → Scored Z (s.first T i) (fun t => wireVars (z t) 0 i)
  sends : ∀ j : Fin n, Sending s T M R C m Z
    (fun t => (read Q (z t) (r.σ.comp r.e)).inner)
    (fun t => wireVars (z t) j.succ) (fun t => z t none) j

variable {r z Q}
namespace Socket
variable (h : Socket m r z Q M R C)
include h
lemma network :
    Network (L:=Z) (E:=fun t => P.rigEnv (r.b t)) s T M R C m (deck r)
      (fun t => (read Q (z t) (r.σ.comp r.e)).inner)
      (fun t => wireVars (z t)) (fun t => z t none)
      (fun t => reading P r.e m r.σ (z t))
      (fun t => reflection P r.e τ r.σ (z t))
      (fun t => row P r.e m τ Q r.σ (z t)) :=
  ⟨h.large,h.sends,fun _ _ => rfl,
    fun j i hi => fresh r z h.live h.large (h.whole i hi) (h.free i hi) hi j,
    fun j i hi => fresh_ref r z τ h.large (h.whole i hi) j⟩

omit [Finite X] [Nonempty X] in
lemma unchanged (hi : m i = true) (t : Z.I) (x : P.Assign (r.b t)) :
    vals P r.e m τ Q r.σ (z t) i x = r.sensed i t x := by
  rw [Mux.Schedule.Run.sensed,Mux.Schedule.Run.hardware,h.live,h.anchored]
  exact standalone P r.e m τ Q _ _ h.ordered i hi x T
end Socket

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Realize the power of each emitted scalar as a scaled hinge or the original sensor read.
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
variable {P} {s : Schedule P} {δ : D → ℝ} {T M R C : ℝ} {i : D}
    [Fintype J] [Fintype D] [Finite X] [Nonempty X]
variable {Z : ScaledModel v 0} (r : (s.baseLine v δ).Run T Z)
variable {m : D → Bool} (z : Z.I → Option (Vars D n) → Z.B)
variable [IsGalois ℚ K] (τ : K →+* ℂ) (Q : Template K D n)

variable {r z Q}
namespace Socket
variable (h : Socket m r z Q M R C)

def output (i : D) : Read Z.series r.env :=
  if m i then r.send i (r.full i) else (h.network τ).get 0 i (s.ask T i 0)

def leg (_ : Socket m r z Q M R C) (t : Z.I) (i : D) :=
  Leg.power (Z.lab t).lab (vals P r.e m τ Q r.σ (z t) i (b:=r.b t))

def body (i : D) (k : Z.ι) : Body (Z.series.lab k) (r.Data k) :=
  (h.leg τ k.1 i).atSite (up (T^2))

include h
lemma realizes (i : D) : (h.output τ i).Realizes (h.body τ i) := by
  unfold output
  by_cases hi : m i = true
  · simp only [hi,↓reduceIte]
    refine (r.realizes_send i).congr (.of_forall fun k => ?_)
    have he : vals P r.e m τ Q r.σ (z k.1) i (b:=r.b k.1) =
        r.sensed i k.1 := funext (h.unchanged τ hi _)
    simp only [body,leg,he,Mux.Schedule.Run.signalBody,Schedule.baseLine,Mux.height,one_mul]
  simp only [hi]
  have hh := ((h.network τ).request (Bool.eq_false_iff.mpr hi)).toClean
  have hu := Eventually.of_forall (f:=Z.u.toFilter) (h.first i (Bool.eq_false_iff.mpr hi))
  have hx := hh.event.mono fun k hk => And.intro (hh.typed k.1) hk
  simp only [Network.get,hi]
  refine (Z.realizes_hinge (t:=T^2) (h.large.valid i).first hu hx).congr ?_
  exact .of_forall fun k => by
    unfold body leg
    rw [show vals P r.e m τ Q r.σ (z k.1) i (b:=r.b k.1) = _ from
      funext (vals_eq P r.e m τ Q r.σ (z k.1) i)]

lemma integral (t : Z.I) (i : D) (x : P.Assign (r.b t)) :
    (Z.lab t).av (vals P r.e m τ Q r.σ (z t) i x) ≤ 1 := by
  by_cases hi : m i = true
  · rw [h.unchanged τ hi]; exact r.sensed_integral ..
  rw [vals_eq]
  have he := Bool.eq_false_iff.mpr hi
  exact (Z.lab t).av_le_one (mul_mem ((h.first i he).mem (h.large.valid i).first _)
    (((h.network τ).request he).mem t x))
end Socket

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Disjoint accounting of whole-sector and unchanged sensor outputs.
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
variable {P} {s : Schedule P} {δ : D → ℝ} {T M R C : ℝ} {i : D}
    [Fintype J] [Fintype D] [Finite X] [Nonempty X]
variable {Z : ScaledModel v 0} (r : (s.baseLine v δ).Run T Z)
variable {m : D → Bool} (z : Z.I → Option (Vars D n) → Z.B)
variable [IsGalois ℚ K] (τ : K →+* ℂ) (Q : Template K D n)

variable {r z Q}
namespace Socket
variable (h : Socket m r z Q M R C)

open Mux.Schedule.Run

def residue (_ : Socket m r z Q M R C) (i : D) :=
  ∑ p : P.Piece i, toll Z p.val ((s.baseLine v δ).curve T i p).resid

def rest (i : D) := if m i then h.residue i else 0

def record := r.base ⊔ Finset.univ.sup (h.output τ)

include h
lemma tally (i : D) : h.rest i + (h.network τ).expense i = h.residue i := by
  by_cases hi : m i = true
  · simp [rest,Network.expense,hi]
  have hf := h.whole i (Bool.eq_false_iff.mpr hi)
  have he : (P.core i).val = P.sector i := hf
  simp only [rest,Network.expense,hi,Bool.false_eq_true,↓reduceIte,zero_add,residue,piece_sum hf,he,Schedule.curve_eq]

omit [IsGalois ℚ K] in
lemma old_charge (i : D) : (r.send i (r.full i)).UB (deck r) (h.residue i) := by
  have hu : (r.send i (r.full i)).UB (r.send i (r.cap i)) (h.residue i) := by
    refine Read.ub_finset_sup fun p _ => ?_
    exact (Probe.read_ub (r.mix_typed i) _ _).weaken
      (toll_resid Z (focus P i p) (r.ok.curve i p)).le
  exact hu.mono le_rfl (le_trans (le_sup_of_le_right
    (Finset.le_sup (f:=fun k => r.send k (r.cap k)) (Finset.mem_univ i))) r.cap_upper)

lemma once (i : D) : (h.output τ i).UB ((h.network τ).before 0) (h.rest i) := by
  by_cases hi : m i = true
  · simp only [output,rest,hi,↓reduceIte]
    exact (h.old_charge i).mono le_rfl le_sup_left
  simp only [output,Network.get,rest,hi]
  exact Read.ub_zero ((h.network τ).request (Bool.eq_false_iff.mpr hi)).below

lemma combined : (h.record τ).UB (deck r) r.excess := by
  have he : r.excess = ∑ i, h.rest i + ∑ i, (h.network τ).expense i := by
    rw [← Finset.sum_add_distrib]
    simp_rw [h.tally τ]
    rfl
  have hh : r.base ≤ deck r := le_trans le_sup_left r.cap_upper
  rw [he]
  refine Read.UB.trans ?_ (h.network τ).bill
  exact ((Read.ub_finset_sup (d:=Finset.univ) (fun i _ => h.once τ i)).sup_left
    r.base).mono le_rfl (sup_le (le_trans hh le_sup_left) (Finset.sup_le (fun _ _ => le_rfl)))

lemma cost : (h.record τ).cost ≤ (r.pages false).cost + r.noiseBase.cost + r.excess := by
  rw [← Read.prod_cost]
  exact (h.combined τ).cost

end Socket

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
The power experiment has the computed cost and satisfies the upper side of the bracket.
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
variable {P} {s : Schedule P} {δ : D → ℝ} {T M R C : ℝ} {i : D}
    [Fintype J] [Fintype D] [Finite X] [Nonempty X]
variable {Z : ScaledModel v 0} (r : (s.baseLine v δ).Run T Z)
variable {m : D → Bool} (z : Z.I → Option (Vars D n) → Z.B)
variable [IsGalois ℚ K] (τ : K →+* ℂ) (Q : Template K D n)

variable {r z Q}
namespace Socket
variable (h : Socket m r z Q M R C)

def amount (t : Z.I) :=
  (Body.view (Z.lab t).lab (r.hardware t).tap +
    (∑ i, h.leg τ t i).atSite (up (T^2))).cost (P.rigEnv (r.b t))

def total := Asymptotic.mk Z.u (h.amount τ)

include h
lemma outer_total :
    (h.record τ).cost = outer Z.u (LocalModel.U Z.B) (h.total τ) := by
  have he := r.realizes_base.sup (Read.realizes_finset_sup (d:=Finset.univ)
    (fun i _ => h.realizes τ i))
  rw [record,he.cost,total,outer_mk]
  congr 1
  funext k
  rw [← add_assoc,add_comm (Body.tap ..),Rig.absorb_tap,amount,BoseSlice.atSite_sum]
  rfl

lemma upper :
    h.total τ - r.backing - const Z.u r.protocol ≤
      const Z.u ((s.baseLine v δ).error T false) := by
  rw [← outer_le (v:=LocalModel.U Z.B),map_sub,map_sub,
    outer_const,outer_const,← h.outer_total τ,r.outer_backing]
  refine le_trans (sub_le_sub (sub_le_sub (h.cost τ) le_rfl) le_rfl) ?_
  rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  exact (abs_le.mp (r.pages_cost false)).2

lemma priced {ε : ℝ}
    (he : (s.baseLine v δ).error T false ≤ ε/2)
    (ha : |(s.baseLine v δ).adjustment T - P.correction v 0 s.β| ≤ ε/2) :
    h.total τ - P.baseline 1 T Z r.b ≤
      const Z.u (P.cost Z δ - P.correction v 0 s.β + ε) := by
  have had : P.baseline 1 T Z r.b - r.backing = const Z.u ((s.baseLine v δ).adjustment T) :=
    r.adjustment_eq
  have hp : r.protocol = P.cost Z δ := by rw [Mux.Schedule.Run.protocol,h.live]; rfl
  rw [sub_eq_iff_eq_add.mp had,← hp]
  have hx := (h.upper τ).trans (const_le.mpr he)
  have hy := const_le (u:=Z.u) |>.mpr (abs_le.mp ha).1
  calc
    _ = h.total τ - r.backing - const Z.u r.protocol +
        -const Z.u ((s.baseLine v δ).adjustment T - P.correction v 0 s.β) +
        const Z.u (r.protocol - P.correction v 0 s.β) := by simp only [map_sub]; abel
    _ ≤ const Z.u (ε/2) + const Z.u (ε/2) + const Z.u (r.protocol - P.correction v 0 s.β) := by
      refine add_le_add (add_le_add hx ?_) le_rfl
      rw [map_neg] at hy
      exact neg_le.mp hy
    _ = _ := by rw [← map_add,add_halves,← map_add,add_comm]
end Socket

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Construct the reference sensor and wire it to the given coordinates.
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
variable {P} {s : Schedule P} {δ : D → ℝ} {T M R C : ℝ} {i : D}
    [Fintype J] [Fintype D] [Finite X] [Nonempty X]

variable {m : D → Bool} {Z : ScaledModel v 0} {u : ℝ} {ρ : Rows D n ℝ} {η : D → ℝ}
    {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    {e : K →+* A} {σ : A →+* Z.B} {z : Z.I → Option (Vars D n) → Z.B}
    {Q : Template K D n}

structure AtScale (s : Schedule P) (T M R C : ℝ) (m : D → Bool)
    (Z : ScaledModel v 0) (z : Z.I → Option (Vars D n) → Z.B)
    (κ u : ℝ) (ρ : Rows D n ℝ) (η : D → ℝ) : Prop where
  beta : s.β = correction m κ ρ η
  enough : κ*u < M
  large : s.Large T M R C
  ok : (s.baseLine v (change m κ η)).OK T
  gains : ∀ j i, 0 ≤ adjusted P 1 T κ ρ j i
  coord : ∀ t, ExactValues (Z.lab t).toPriceAt (z t) (Z.b t) κ u η (adjusted P 1 T κ ρ)

namespace AtScale
variable (h : AtScale s T M R C m Z z κ u ρ η) (hemb : σ.comp e = Z.emb)

def reference : (s.baseLine v (change m κ η)).Run T Z where
  ok := h.ok
  live := true
  b := Z.b
  scale := ⟨1, one_pos, fun _ => (one_mul _).symm⟩
  F := A
  e := e
  σ := σ
  emb := hemb
  z t := anchor m P (z t)
  av t i l := by
    have he := (h.coord t).anchor_av m i l
    rw [← h.beta] at he
    exact he

include h hemb
omit [Fintype J] [Fintype D] [Finite X] [Nonempty X] in
lemma socket (hw : Whole P m) (ho : Ordered P m Q) :
    Socket m (h.reference hemb) z Q M R C := by
  refine ⟨hw,rfl,h.large,ho,fun _ => rfl,fun i hi => ?_,fun i hi t => ?_,fun j => ?_⟩
  · simp [change,hi]
  · rw [s.origin m h.beta i hi]
    exact (h.coord t).edge ..
  refine ⟨h.large,fun _ => evaluated_form ho _,fun t => ?_,fun i t => ?_⟩
  · refine (h.coord t).wire m h.beta h.large (Z.b_pos t) h.enough ?_ j
    apply inside
    refine fun g => eval_into ?_ ?_ g
    · exact fun x => (Z.lab t).O_le_int (integral_emb (h.reference hemb) t x)
    intro k
    exact ((h.coord t).edge k.1 k.2).gets.int (Z.b_pos t) (h.gains ..)
  rw [s.shift m h.beta]
  exact (h.coord t).edge ..
end AtScale

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Express the measured amount through a polynomial evaluation before specializing to an arena.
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
variable {P} {s : Schedule P} {δ : D → ℝ} {T M R C : ℝ} {i : D}
    [Fintype J] [Fintype D] [Finite X] [Nonempty X]

variable {m : D → Bool} {Z : ScaledModel v 0} {u : ℝ} {ρ : Rows D n ℝ} {η : D → ℝ}
    {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    {e : K →+* A} {σ : A →+* Z.B} {z : Z.I → Option (Vars D n) → Z.B}
    {Q : Template K D n}

variable [IsGalois ℚ K]
def measured {B : Type} [Field B] (P : Mux K env J D n) (e : K →+* A)
    (m : D → Bool) (τ : K →+* ℂ) (Q : Template K D n) (T b : ℝ)
    (σ : A →+* B) (p : PriceAt B) (z : Option (Vars D n) → B) : ℝ :=
  (Body.view p.lab (P.rig e 1 T true b).tap +
    (offer p (vals P e m τ Q σ z)).atSite (up (T^2))).cost (P.rigEnv b)

variable (h : AtScale s T M R C m Z z κ u ρ η) (hemb : σ.comp e = Z.emb)
    (hw : Whole P m) (ho : Ordered P m Q) (τ : K →+* ℂ)

omit [Nonempty X] in
lemma AtScale.amount (t : Z.I) :
    (h.socket hemb hw ho).amount τ t =
      measured P e m τ Q T (Z.b t) σ (Z.lab t).toPriceAt (z t) := rfl

def Controlled {B : Type} [Field B] (P : Mux K env J D n) (e : K →+* A)
    (m : D → Bool) (τ : K →+* ℂ) (Q : Template K D n) (b : ℝ)
    (σ : A →+* B) (p : PriceAt B) (z : Option (Vars D n) → B) : Prop :=
  ∀ i (x : P.Assign b), p.av (vals P e m τ Q σ z i x) ≤ 1

include h hemb hw ho in
lemma AtScale.controlled (t : Z.I) :
    Controlled P e m τ Q (Z.b t) σ (Z.lab t).toPriceAt (z t) :=
  (h.socket hemb hw ho).integral τ t

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Recover the price of a controlled game at one evaluation.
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
open Lid Newton
local instance : UnivBose := univBose
variable [Fintype J] [Fintype X] [Nonempty X] [Fintype D]
    {A : Type} [Field A] [CharZero A] [IsAlgClosed A] {e : K →+* A} {S : PriceSystem e}
    [IsGalois ℚ K] [Algebra.IsAlgebraic ℚ A]
    (W : Zoom S) {u T M R C ε : ℝ} {m : D → Bool} {P} {s : Schedule P}
    {ρ : Rows D n ℝ} {η : D → ℝ} {Q : Template K D n}

variable {B : Type} [Field B]
omit [Algebra.IsAlgebraic ℚ A] in
lemma body_match (τ : K →+* ℂ) (p : PriceAt B) (a : Arena A B) (b : ℕ)
    (h : Controlled P e m τ Q b a.emb p (coords P a 1 T κ u ρ η b)) :
    (game P e m τ Q 1 T b).price a p (config P 1 T κ u ρ η b) =
      measured P e m τ Q T b a.emb p (coords P a 1 T κ u ρ η b) := by
  have hh := bill P e m τ Q 1 T b a p (Lid.scale (weights P 1 T) b) (κ/b) (radii u ρ η) h
  rw [show Mux.height 1 T = T^2 by simp [Mux.height]] at hh
  exact hh

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Specialize the sensor certificate to the cold model of a price system.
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
open Lid Newton
local instance : UnivBose := univBose
variable [Fintype J] [Fintype X] [Nonempty X] [Fintype D]
    {A : Type} [Field A] [CharZero A] [IsAlgClosed A] {e : K →+* A} {S : PriceSystem e}
    [IsGalois ℚ K]
    (W : Zoom S) {u T M R C ε : ℝ} {m : D → Bool} {P} {s : Schedule P}
    {ρ : Rows D n ℝ} {η : D → ℝ} {Q : Template K D n}

abbrev actual (P : Mux K env J D n) (v : FinPlace K) (T κ u : ℝ)
    (ρ : Rows D n ℝ) (η : D → ℝ) (t : (W.coldLab v).I) :
    Option (Vars D n) → (W.coldLab v).B :=
  coords P S.arena 1 T κ u ρ η (W.b t)

variable (h : AtScale s T M R C m (W.coldLab v) (actual W P v T κ u ρ η) κ u ρ η)
    (hw : Whole P m) (ho : Ordered P m Q)
include h hw ho
lemma AtScale.exact (hs : S.Valid) (τ : PlaceC K) :
    (Asymptotic.mk W.U fun t => S.coldPrice (game P e m τ Q 1 T (W.b t))
        (config P 1 T κ u ρ η (W.b t))) =
      (h.socket (σ:=S.arena.emb) (e:=e) rfl hw ho).total τ := by
  refine (mk_eq.mpr (W.loss_cold hs v (fun b => game P e m τ Q 1 T b)
    (config P 1 T κ u ρ η))).trans ?_
  unfold Socket.total
  apply congrArg (Asymptotic.mk W.U)
  funext t
  have hc := h.controlled (σ:=S.arena.emb) (e:=e) rfl hw ho τ t
  have he := h.amount (σ:=S.arena.emb) (e:=e) rfl hw ho τ t
  refine Eq.trans ?_ he.symm
  exact body_match (T:=T) (κ:=κ) (u:=u) (ρ:=ρ) (η:=η) (Q:=Q) (P:=P) (m:=m) (e:=e)
    τ (S.lab (W.cold v t)) S.arena (W.b t) hc

lemma AtScale.bound (hs : S.Valid) (τ : PlaceC K)
    (he : (s.baseLine v (change m κ η)).error T false ≤ ε/2)
    (ha : |(s.baseLine v (change m κ η)).adjustment T - P.correction v 0 s.β| ≤ ε/2) :
    (Asymptotic.mk W.U fun t => S.coldPrice (game P e m τ Q 1 T (W.b t))
        (config P 1 T κ u ρ η (W.b t))) - W.bench P v T ≤
      const W.U (P.cost (W.coldLab v) (change m κ η) - P.correction v 0 s.β + ε) := by
  rw [h.exact W hw ho hs τ]
  have hfinal := (h.socket (σ:=S.arena.emb) (e:=e) rfl hw ho).priced τ he ha
  exact hfinal

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
The cold price bound for all sufficiently late scales, without a pointwise exceptional set.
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
open Lid Newton
local instance : UnivBose := univBose
variable [Fintype J] [Fintype X] [Nonempty X] [Fintype D]
    {A : Type} [Field A] [CharZero A] [IsAlgClosed A] {e : K →+* A} {S : PriceSystem e}
    [IsGalois ℚ K]
    (W : Zoom S) {u T M R C ε : ℝ} {m : D → Bool} {P} {s : Schedule P}
    {ρ : Rows D n ℝ} {η : D → ℝ} {Q : Template K D n}

lemma Whole.upper (hw : Whole P m) (hs : S.Valid) : Upper P m W v κ := by
  intro τ Q ho F u ε hε
  let M := max 0 (κ*u)+1
  have hm : 0 < M := by unfold M; linarith [le_max_left 0 (κ*u)]
  have hu : κ*u < M := by unfold M; linarith [le_max_right 0 (κ*u)]
  obtain ⟨s,R,C,hβ,hb⟩ := Schedule.choose_buffer P (correction m κ F.ρ F.η) hm
  let G := s.baseLine v (change m κ F.η)
  filter_upwards [G.eventually_ok,hb.late,late_adjusted P one_pos 0 κ F.ρ,
    (G.tends_error false).eventually (ge_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.mp G.tends_adjustment _ (half_pos hε)] with T hok hl hg he ha
  have h : AtScale s T M R C m (W.coldLab v) (actual W P v T κ u F.ρ F.η) κ u F.ρ F.η :=
    ⟨hβ, hu, hl, hok, hg.1, fun t =>
      regular P (S.generic_lab (W.cold v t)) (W.b t)⟩
  rw [Real.dist_eq] at ha
  unfold net
  rw [← hβ]
  exact h.bound W hw ho hs τ he ha.le

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Changing the first radius together with the normalization of the penalty.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology Real Finset
open scoped Classical BigOperators Matrix
variable {K X D J : Type} [Field K] {env : Env X} {n : ℕ}
  (P : Mux K env J D n) (m : D → Bool) [Fintype D]
  {α t : ℝ} (F : Recipe D n)
def retune (t : ℝ) : Recipe D n := {F with
  ρ := fun j i => F.ρ j i + if j = 0 then t else 0
  s := fun i => exp t * F.s i}

lemma ready_retune (h : Ready P m P.weight α F) (t : ℝ) :
    Ready P m P.weight (α+t) (retune F t) := by
  refine ⟨h.matchFlow,⟨fun i => ?_,fun j i => ?_⟩,fun i => mul_pos (exp_pos _) (h.pos i),fun i => ?_⟩
  · simp only [retune,ite_true,exp_add,Complex.ofReal_mul,h.tune.1]
    ring
  · simp only [retune,Fin.succ_ne_zero,ite_false,add_zero,h.tune.2]
  · change P.weight i * exp (-2 * (α+t)) * (exp t * F.s i)^2 = 1
    rw [mul_pow,← exp_nat_mul,show (-2:ℝ)*(α+t) = -2*α - (↑(2:ℕ):ℝ)*t by norm_num;ring,exp_sub]
    have he := h.normalize i
    field_simp
    simpa only [neg_mul] using he

lemma retune_slope (t : ℝ) :
    slopeCost P m (retune F t) = slopeCost P m F + ∑ i, P.weight i * t := by
  rw [slopeCost,slopeCost,add_assoc]
  apply congrArg (fun y : ℝ => (∑ i, P.weight i * (if m i then F.η i else 0)) + y)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [retune,Fin.sum_univ_succ,ite_true,Fin.succ_ne_zero,ite_false,
    units_eq,Fin.val_zero,pow_zero,mul_one,mul_add]
  ring_nf

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Sending the free radius parameter to infinity removes the exponential term from the charge.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology Real Finset
open scoped Classical BigOperators Matrix
variable {K X D J : Type} [Field K] {env : Env X} {n : ℕ}
  (P : Mux K env J D n) (m : D → Bool) [Fintype D]
  {α t : ℝ} (F : Recipe D n)
def baseRate (α : ℝ) := α - eulerMascheroniConstant/2

variable [Fintype J] [Fintype X] (τ : K →+* ℂ)

def sharpTab (α : ℝ) (τ : K →+* ℂ) (F : Recipe D n) :=
  fee P m τ F + (∑ i, P.weight i * baseRate α) - slopeCost P m F - P.duesInf 1 τ

lemma retune_tab (α t : ℝ) :
    tab P m (α+t) τ (retune F t) =
      sharpTab P m α τ F + (∑ i, P.weight i) * (exp (-2*(α+t))/2) := by
  rw [tab,sharpTab,retune_slope,← sum_mul,← sum_mul,← sum_mul]
  have he : fee P m τ (retune F t) = fee P m τ F := rfl
  rw [he,baseRate,lossRate]
  ring

lemma sharp_limit (α : ℝ) :
    Tendsto (fun t => tab P m (α+t) τ (retune F t)) atTop (𝓝 (sharpTab P m α τ F)) := by
  have h : Tendsto (fun t : ℝ => -2*(α+t)) atTop atBot :=
    (tendsto_atTop_add_const_left _ _ tendsto_id).const_mul_atTop_of_neg (by norm_num)
  simpa only [retune_tab,zero_div,mul_zero,add_zero,Function.comp_def] using
    (((tendsto_exp_atBot.comp h).div_const 2).const_mul (∑ i, P.weight i)).const_add
      (sharpTab P m α τ F)

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Joint product formula for arbitrary admissible recipes and whole mixed columns.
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
open Lid Newton
local instance : UnivBose := univBose
variable [Fintype J] [Fintype X] [Nonempty X] [Fintype D]
    {A : Type} [Field A] [CharZero A] [IsAlgClosed A] {e : K →+* A} {S : PriceSystem e}
    [IsGalois ℚ K] [Algebra.IsAlgebraic ℚ A]
    (W : Zoom S) {u T M R C ε : ℝ} {m : D → Bool} {P} {s : Schedule P}
    {ρ : Rows D n ℝ} {η : D → ℝ} {Q : Template K D n}

open Finset
lemma cascade_rule (hw : Whole P m) (core : Core S)
    (hd : ∀ τ : PlaceC K, DenseRange (intEmb τ))
    (hk : 0 < κ) {V : Finset (FinPlace K)} (hc : P.Covered V)
    {α : ℝ} {F : PlaceC K → Recipe D n} (hr : ∀ τ, Ready P m P.weight α (F τ)) :
    gap P W v V hk ≤ 𝔼 τ, (shiftedPrice P m W v κ (F τ) + κ*sharpTab P m α τ (F τ)) := by
  let r := fun t : ℝ => 𝔼 τ, (shiftedPrice P m W v κ (F τ) + κ*tab P m (α+t) τ (retune (F τ) t))
  have he : Tendsto r atTop (𝓝 (𝔼 τ, (shiftedPrice P m W v κ (F τ) + κ*sharpTab P m α τ (F τ)))) := by
    simp only [r,Fintype.expect_eq_sum_div_card]
    refine (tendsto_finsetSum _ (fun τ _ => ?_)).div_const _
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul (sharp_limit P m (F τ) τ α))
  exact ge_of_tendsto he (Eventually.of_forall fun t =>
    joint_formula P m W v (fun τ => retune (F τ) t) core (hw.upper W core.valid) hd hk hc
      (fun τ => ready_retune P m (F τ) (hr τ) t))

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Repeat a single family of equal-ratio windows on a common progression of dilations.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
variable {K X D : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env Unit D 1)
variable (r g : Factor)

def tick (j : ℕ) : Factor := ⟨r.val ^ j,pow_pos r.property _⟩
def sizeAt (j : ℕ) := (g*tick r j).val
lemma size_eq (j : ℕ) : sizeAt r g j = g.val * r.val^j := rfl
lemma size_pos' (j : ℕ) : 0 < sizeAt r g j := (g*tick r j).property
@[simp] lemma size_zero : sizeAt r g 0 = g.val := by rw [size_eq,pow_zero,mul_one]
lemma size_next (j : ℕ) : sizeAt r g (j+1) = sizeAt r g j*r.val := by
  rw [size_eq,size_eq,pow_succ,mul_assoc]

def repeatAt (n : ℕ) : Mux K env (Fin n) D n where
  off j := n+1-(j.val:ℝ)
  off_pos j := sub_pos.mpr (by exact_mod_cast j.isLt.trans (Nat.lt_succ_self _))
  tap j := (P.stretch (g*tick r j.val)).tap ()
  win := P.win
  base := (P.stretch g).base
  start _ := n+1
  start_gt _ := lt_add_one _
  page _ j := j
  page_off _ _ := rfl
  top i j := (P.stretch (g*tick r j.val)).top i 0

def EvenGrid := ∀ i, ratio (P.base i) = r.val

lemma EvenGrid.bands (h : EvenGrid P r) (i : D) (j : Fin n) :
    (repeatAt P r g n).band i j = (P.stretch (g*tick r j.val)).base i := by
  apply Band.ext <;> simp [Mux.band,bandAt,repeatAt,Mux.stretch,Positive.val_mul,tick,h i,mul_assoc]

lemma EvenGrid.freqs (h : EvenGrid P r) (i : D) (j : Fin (n+1)) :
    freq (repeatAt P r g n) j i = (P.base i).lo / sizeAt r g j.val := by
  simp [freq,bandAt,repeatAt,Mux.stretch,h i,size_eq,div_eq_mul_inv,mul_assoc]
  ring

lemma EvenGrid.units (h : EvenGrid P r) (i : D) (j : Fin (n+1)) :
    units (repeatAt P r g n) j i = sizeAt r g j.val * P.weight i := by
  rw [Cascade.units,h.freqs P r g,div_div_eq_mul_div,mul_comm _ (sizeAt ..),mul_div_assoc]
  rfl

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
The cost of a geometric stack splits as the exact weighted dilation sum.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
variable {K X D : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env Unit D 1)
variable (r g : Factor)

variable [NumberField K] [Finite X] [Nonempty X] [Fintype D]
    {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    {e : K →+* A} {S : Gauss.PriceSystem e} (Z : Zoom S) (v₀ : FinPlace K)
    {κ : ℝ} {t t' : Test K env}
open Pool
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles

lemma join_at {J : Type} {α : Type*} [Fintype J] [DecidableEq J] [SemilatticeSup α] [OrderBot α]
    (f : J → α) (j : J) :
    (Finset.univ.sup fun k => if k = j then f k else ⊥) = f j := by
  refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.le_sup_of_le (f:=fun k => if k = j then f k else ⊥) (Finset.mem_univ j) ?_)
  · split
    · next e => rw [e]
    exact bot_le
  simp

lemma EvenGrid.cost (h : EvenGrid P r) {v : FinPlace K} (L : ScaledModel v κ) (δ : D → ℝ) :
    (repeatAt P r g n).cost L δ =
      ∑ j : Fin n, (P.stretch (g*tick r j.val)).cost L δ := by
  have he (j : Fin n) (i : D) :
      (repeatAt P r g n).slot L δ i j =
      ((P.stretch (g*tick r j.val)).win i).read L
        ((P.stretch (g*tick r j.val)).base i) ((P.stretch (g*tick r j.val)).top i 0)
        (δ i + ((P.stretch (g*tick r j.val)).win i).slope v κ) := by
    rw [Mux.slot,h.bands P r g]
    rfl
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Mux.solo_cost,Mux.solo_read,Mux.read]
  simp only [he,show (repeatAt P r g n).page = (fun _ j => j) from rfl]
  simp only [join_at]
  rfl

variable (h : EvenGrid P r) (sheet : Z.WindowProtocol)
include h sheet
lemma cold_stack (δ : D → ℝ) :
    (repeatAt P r g n).cost (Z.coldLab v₀) δ =
    ∑ j : Fin n, sizeAt r g j.val * P.cost (frozen Z v₀ (g*tick r j.val)) δ := by
  rw [h.cost P r g]
  exact Finset.sum_congr rfl fun j _ => Pool.stretch _ _ _ sheet _ _

lemma hot_stack (hm : P.Match t) (v : FinPlace K) (hk : 0 < κ) :
    Z.mean v κ (fun z => (repeatAt P r g n).cost (Z.thermalLab hk z) 0) =
    ∑ j : Fin n, sizeAt r g j.val * (thermal Z v hk (g*tick r j.val)).cost t := by
  have he (z : Z.Z v κ) :
      (repeatAt P r g n).cost (Z.thermalLab hk z) 0 =
        ∑ j : Fin n, sizeAt r g j.val *
          (scaledWarm Z v hk (g*tick r j.val) z).testPrice.cost t := by
    rw [h.cost P r g]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pool.stretch_v _ _ sheet,hm.cost₀]
    rfl
  simp only [he,Mean.sum,Mean.mul]
  rfl

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
A fixed averaged system retaining both the ordinary product formula and access to its models.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
variable {K X D : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env Unit D 1)
variable (r g : Factor)

variable [NumberField K] [Finite X] [Nonempty X] [Fintype D]
    {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    {e : K →+* A} {S : Gauss.PriceSystem e} (Z : Zoom S) (v₀ : FinPlace K)
    {κ : ℝ} {t t' : Test K env}
open Pool
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles

def pooled (hs : Z.WindowProtocol) : WindowPrice.PriceSystem K :=
  let F := Pool.frame Z v₀
  let ok : ∀ {Y : Type} [Finite Y] [Nonempty Y] {E : Env Y} (a : Test K E), F.OK a :=
    F.allOK fun _ => Pool.literal Z v₀ hs
  { C := F.C
    W := F.W
    v₀ := v₀
    C_transfer' := F.ice.reindex (fun i => ⟨F.lab i, fun ht => (ok _).same i ht⟩) (fun _ => rfl)
    W_transfer := F.warm
    C_scale := fun hg x => (ok x).hom hg
    dom := fun v _ hk _ ht => (ok _).dom v hk ht
    pf := fun hk _ _ ht => (ok _).pf hk ht }

variable (V : Finset (FinPlace K)) (hk : 0 < κ)
def gapAt (t t' : Test K env) (g : Factor) : ℝ :=
  ∑ v ∈ V, v.place.weight * ((frozen Z v₀ g).testPrice.cost t - (thermal Z v hk g).cost t)
    - ((frozen Z v₀ g).testPrice.cost t' - (frozen Z v₀ g).testPrice.cost t)

open Mean
lemma diff_bdd (t t' : Test K env) : Bdd (gapAt Z v₀ V hk t t') :=
  (Bdd.sum V _ (fun v _ =>
    ((TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) t).sub
      (TestPrice.cost_bdd (thermal_at Z v hk) t)).smul v.place.weight)).sub
    ((TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) t').sub
      (TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) t))

lemma pool_rule (hs : Z.WindowProtocol) {d : ℝ}
    (he : factorMean (gapAt Z v₀ V hk t t') ≤ d) :
    ∑ v ∈ V, v.place.weight * ((pooled Z v₀ hs).C.cost t - ((pooled Z v₀ hs).W v κ).cost t) ≤
      (pooled Z v₀ hs).C.cost t' - (pooled Z v₀ hs).C.cost t + d := by
  rw [← sub_le_iff_le_add']
  unfold gapAt at he
  simpa only [pooled,frame,hk,↓reduceDIte,TestPrice.mean,Mean.sub,Mean.sum,Mean.mul]
    using he

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Gap in the averaged frame after a common change in top slopes.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
variable {K X D : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env Unit D 1)
variable (r g : Factor)

variable [NumberField K] [Fintype X] [Nonempty X] [Fintype D]
    {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    {e : K →+* A} {S : Gauss.PriceSystem e} (Z : Zoom S) (v₀ : FinPlace K)
    {κ : ℝ} {t t' : Test K env}
open Pool
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles

variable (h : EvenGrid P r) (sheet : Z.WindowProtocol)
    (hm : P.Match t) (V : Finset (FinPlace K)) (hk : 0 < κ)

open Finset

def quoted {J : Type} [Fintype J] (P : Mux K env J D n) (δ : D → ℝ) :=
  P.cost (Z.coldLab v₀) δ - P.cost (Z.coldLab v₀) 0

include h sheet hm
lemma cold_at (n : ℕ) :
    (repeatAt P r g n).cost (Z.coldLab v₀) 0 =
    ∑ j : Fin n, sizeAt r g j.val * (frozen Z v₀ (g*tick r j.val)).testPrice.cost t := by
  rw [cold_stack P r g Z v₀ h sheet]
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) (hm.cost₀ _)

lemma gap_stack (δ : D → ℝ)
    (hu : ∀ g, P.cost (frozen Z v₀ g) δ ≤ (frozen Z v₀ g).testPrice.cost t') :
    ∑ j : Fin n, sizeAt r g j.val * gapAt Z v₀ V hk t t' (g*tick r j.val) ≤
      gap (repeatAt P r g n) Z v₀ V hk -
      quoted Z v₀ (repeatAt P r g n) δ := by
  have hh : (repeatAt P r g n).cost (Z.coldLab v₀) δ ≤
      ∑ j : Fin n, sizeAt r g j.val * (frozen Z v₀ (g*tick r j.val)).testPrice.cost t' := by
    rw [cold_stack P r g Z v₀ h sheet]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hu _) (size_pos' r g _).le
  unfold quoted
  refine le_trans ?_ (sub_le_sub le_rfl (sub_le_sub hh le_rfl))
  simp only [Cascade.gap,cold_at P r g Z v₀ h sheet hm,
    hot_stack P r g Z h sheet hm]
  apply le_of_eq
  simp only [gapAt,mul_sub,mul_sum,sum_sub_distrib]
  congr 2
  all_goals rw [sum_comm]; simp only [mul_left_comm]

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Averaging an arbitrarily long stack removes a finite terminal fee.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
variable {K X D : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env Unit D 1)
variable (r g : Factor)

def pagesMass (n : ℕ) := ∑ j : Fin n, sizeAt r g j.val
lemma mass_le (n : ℕ) : g.val ≤ pagesMass r g (n+1) := by
  rw [pagesMass,Fin.sum_univ_succ,Fin.val_zero,size_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (size_pos' ..).le)

open Mean
lemma stack_mean {f : Factor → ℝ} {a b : ℝ} (hr : r.val < 1) (hf : Bdd f)
    (he : ∀ (n : ℕ) (g : Factor), ∑ j : Fin n, sizeAt r g j.val * f (g*tick r j.val) ≤
      pagesMass r g n * a + sizeAt r g n * b) :
    factorMean f ≤ a := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one r.property.le hr).mul_const (|b|)
  rw [zero_mul] at ht
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨l,hl⟩ := ((tendsto_add_atTop_nat 1).eventually
    (ht.eventually (ge_mem_nhds hε))).exists
  apply factorMean_le hf (fun j : Fin (l+1) => tick r j.val)
  intro g
  refine (he _ g).trans ?_
  change _ ≤ pagesMass r g (l+1)*(a+ε)
  rw [mul_add]
  refine add_le_add le_rfl ?_
  rw [size_eq,mul_assoc]
  refine (mul_le_mul_of_nonneg_left ?_ g.property.le).trans
    (mul_le_mul_of_nonneg_right (mass_le r g l) hε.le)
  exact (mul_le_mul_of_nonneg_left (le_abs_self b) (pow_nonneg r.property.le _)).trans hl

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
An abstract sufficient estimate for the matrix rule on a common ratio.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
variable {K X D : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env Unit D 1)
variable (r g : Factor)

variable [NumberField K] [Fintype X] [Nonempty X] [Fintype D]
    {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    {e : K →+* A} {S : Gauss.PriceSystem e} (Z : Zoom S) (v₀ : FinPlace K)
    {κ : ℝ} {t t' : Test K env}
open Pool
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles

variable (h : EvenGrid P r) (sheet : Z.WindowProtocol)
    (hm : P.Match t) (V : Finset (FinPlace K)) (hk : 0 < κ)

variable [IsGalois ℚ K] [Algebra.IsAlgebraic ℚ A] {m : D → Bool}

def FitsStack (m : D → Bool) (η : D → ℝ) (a b : ℝ) : Prop :=
  ∀ (n : ℕ) (g : Factor), ∃ (α : ℝ) (F : PlaceC K → Recipe D n),
    (∀ τ, Ready (repeatAt P r g n) m (repeatAt P r g n).weight α (F τ)) ∧
    (∀ τ, (F τ).η = η) ∧
    (𝔼 τ, sharpTab (repeatAt P r g n) m α τ (F τ)) ≤ pagesMass r g n*a + sizeAt r g n*b

include h hm hk
lemma dilate (hs : Z.WindowProtocol) (core : Core S)
    (hd : ∀ τ : PlaceC K, DenseRange (intEmb τ)) (hr : r.val < 1)
    (hc : t.Covered V) (hw : Whole P m)
    {η : D → ℝ} {a b : ℝ} (hf : FitsStack P r m η a b)
    (hu : ∀ g, P.cost (frozen Z v₀ g) (change m κ η) ≤ (frozen Z v₀ g).testPrice.cost t') :
    ∑ v ∈ V, v.place.weight * ((pooled Z v₀ hs).C.cost t - ((pooled Z v₀ hs).W v κ).cost t) ≤
      (pooled Z v₀ hs).C.cost t' - (pooled Z v₀ hs).C.cost t + κ*a := by
  apply pool_rule Z v₀ V hk hs
  refine stack_mean r (b:=κ*b) hr (diff_bdd ..) fun n g => ?_
  obtain ⟨α,F,hh,hη,hf⟩ := hf n g
  have hw' : Whole (repeatAt P r g n) m := hw
  have hm' : (repeatAt P r g n).Covered V := fun i => hm.win _ hc i
  have hl := cascade_rule (v:=v₀) Z hw' core hd hk hm' hh
  simp only [shiftedPrice,hη,Finset.expect_add_distrib,Fintype.expect_const,
    ← Finset.mul_expect] at hl
  refine (gap_stack P r g Z v₀ h hs hm V hk _ hu).trans ?_
  have he := (sub_le_iff_le_add'.mpr hl).trans (mul_le_mul_of_nonneg_left hf hk.le)
  exact he.trans_eq (by ring)

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
A single pair of triangular endpoint factors gives the matrices on each dilated page.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
variable {K X D : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env Unit D 1)
open Matrix Real
variable [Fintype D] (m : D → Bool) (r g : Factor)

structure BasisPair (D : Type) [Fintype D] where
  node : Node D
  L : Matrix D D ℂ
  U : Matrix D D ℂ
  R : Matrix D D ℂ
  μ : D → ℂ
  ℓ : D → ℝ
  u : D → ℝ
  lp : ∀ i, 0 < ℓ i
  up : ∀ i, 0 < u i
  ld : ∀ i, L i i = ℓ i
  ud : ∀ i, U i i = u i
  factor : node.T = L * U
  cancel : U * R = 1

namespace BasisPair
variable (B : BasisPair D)
structure Aligned : Prop where
  lower : ∀ i k, B.L i k ≠ 0 → i = k ∨ (P.base k).lo < (P.base i).lo
  upper : ∀ i k, B.U i k ≠ 0 → i = k ∨ (P.base i).lo < (P.base k).lo
  C : (group P m).Sparse B.node.C
  D' : (group P m).Sparse B.node.D
  T : (group P m).Block B.node.T
  R : (group P m).Block B.R
  low : (group P m).Block B.L
  high : (group P m).Block B.U

def amp (j : ℕ) := √(sizeAt r g j)
lemma amp_pos (j : ℕ) : 0 < amp r g j := sqrt_pos.mpr (size_pos' ..)
lemma amp_sq (j : ℕ) : amp r g j ^ 2 = sizeAt r g j := sq_sqrt (size_pos' ..).le
lemma amp_ne (j : ℕ) : (amp r g j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (amp_pos ..).ne'

def chain (n : ℕ) : Flow D n where
  node _ := B.node
  L j := (amp r g j.val : ℂ) • B.L
  U j := (amp r g j.val : ℂ)⁻¹ • B.U
  R j := (amp r g j.val : ℂ) • B.R
  factor j := by
    rw [B.factor,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Fin.val_castSucc,
      mul_inv_cancel₀ (amp_ne r g j.val),one_smul]
  cancel j := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ (amp_ne r g j.val),
      one_smul,B.cancel]

end BasisPair

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
A repeated common mesh preserves the admissible sparsity and order.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
variable {K X D : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env Unit D 1)
open Matrix Real
variable [Fintype D] (m : D → Bool) (r g : Factor)
namespace BasisPair
variable (B : BasisPair D)

omit [Fintype D] in
lemma group_stack (n : ℕ) : group (repeatAt P r g n) m = group P m := by
  have hp : ∀ i, P.start i = P.off () := by
    intro i
    simpa using (P.page_off i 0).symm
  suffices h : (group (repeatAt P r g n) m).rel = (group P m).rel by
    unfold group at *
    congr 1
  funext i k
  simp only [group,repeatAt,Mux.sector,hp]

lemma Aligned.suits (h : B.Aligned P m) (hr : EvenGrid P r) (n : ℕ) :
    Suits (repeatAt P r g n) m (B.chain r g n) := by
  constructor
  · intro j i k hne
    have h' := h.lower i k (by intro he; exact hne (by simp [chain,he]))
    rw [hr.freqs P r g,hr.freqs P r g]
    exact h'.imp_right fun e => div_lt_div_of_pos_right e (size_pos' ..)
  · intro j i k hne
    have h' := h.upper i k (by intro he; exact hne (by simp [chain,he]))
    rw [hr.freqs P r g,hr.freqs P r g]
    exact h'.imp_right fun e => div_lt_div_of_pos_right e (size_pos' ..)
  · rw [group_stack]
    refine ⟨fun _ => h.C,fun _ => h.D',fun _ => h.T,?_⟩
    intro j i k hn
    simp [chain,h.R _ _ hn]
  · rw [group_stack]
    intro j i k hn
    simp [chain,h.low _ _ hn]
  · rw [group_stack]
    intro j i k hn
    simp [chain,h.high _ _ hn]

end BasisPair

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Radii for the initial edge and every internal edge of the repeated chain.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
variable {K X D : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env Unit D 1)
open Matrix Real
variable [Fintype D] (m : D → Bool) (r g : Factor)
namespace BasisPair
variable (B : BasisPair D)

variable (η : D → ℝ)
def first (i : D) := log (B.ℓ i / √(P.weight i))
def step (i : D) := log (B.u i * (√r.val * B.ℓ i))
def build (n : ℕ) : Recipe D n where
  L := B.chain r g n
  η := η
  μ _ := B.μ
  ρ := Fin.cases (B.first P) (fun _ => B.step r)
  s i := (√(g.val * P.weight i))⁻¹

omit [Fintype D] in
lemma repeat_weight (hr : EvenGrid P r) (n : ℕ) (i : D) :
    (repeatAt P r g n).weight i = g.val * P.weight i := by
  simpa [units_eq] using hr.units P r g i (0 : Fin (n+1))

lemma tune (n : ℕ) : (B.chain r g n).Tuned (B.build P r g η n).ρ (B.build P r g η n).s := by
  constructor
  · intro i
    have hp := P.weight_pos i
    have hg := g.property
    have hl := B.lp i
    simp only [build,Fin.cases_zero,first,Real.exp_log (div_pos hl (sqrt_pos.mpr hp)),
      Flow.ell,chain,Matrix.smul_apply,smul_eq_mul,B.ld,Fin.val_zero,amp,size_zero,
      Real.sqrt_mul hg.le,Complex.ofReal_div,Complex.ofReal_inv,Complex.ofReal_mul]
    have ha : (√g.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr hg).ne'
    field_simp
  · intro j i
    have hp := size_pos' r g j.val
    have hs := sqrt_pos.mpr r.property
    have he := mul_pos (B.up i) (mul_pos hs (B.lp i))
    simp only [build,Fin.cases_succ,step,Real.exp_log he,Flow.ell,Flow.u,chain,
      Matrix.smul_apply,smul_eq_mul,B.ld,B.ud,Fin.val_succ,amp,size_next,
      Real.sqrt_mul hp.le,Complex.ofReal_mul]
    have ha : (√(sizeAt r g j.val) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr hp).ne'
    field_simp

lemma Aligned.ready (h : B.Aligned P m) (hr : EvenGrid P r) (n : ℕ) :
    Ready (repeatAt P r g n) m (repeatAt P r g n).weight 0 (B.build P r g η n) := by
  refine ⟨h.suits P m r g B hr n,B.tune P r g η n,fun i =>
    inv_pos.mpr (sqrt_pos.mpr (mul_pos g.property (P.weight_pos i))),?_⟩
  intro i
  have hp := mul_pos g.property (P.weight_pos i)
  rw [repeat_weight P r g hr]
  simp only [build,mul_zero,Real.exp_zero,mul_one,inv_pow,sq_sqrt hp.le,mul_inv_cancel₀ hp.ne']

end BasisPair

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
At zero rotation the total splits into identical quadratic costs and the terminal cost.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
variable {K X D : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env Unit D 1)
open Matrix Real
variable [Fintype D] (m : D → Bool) (r g : Factor)
namespace BasisPair
variable (B : BasisPair D)

open Finset
def energy (x : D → ℂ) :=
  (Hermite.sq (B.R *ᵥ x) - (B.R *ᵥ x ⬝ᵥ B.node.C *ᵥ B.R *ᵥ x).re)/2

def reserve (x : D → ℂ) := Hermite.sq (B.L *ᵥ x)/2

lemma sq_amp (j : ℕ) (x : D → ℂ) :
    Hermite.sq ((amp r g j : ℂ) • x) = sizeAt r g j * Hermite.sq x := by
  rw [Hermite.sq,star_smul,smul_dotProduct,dotProduct_smul,smul_smul,smul_eq_mul,
    Complex.star_def,Complex.conj_ofReal,← pow_two,← Complex.ofReal_pow,amp_sq,Complex.re_ofReal_mul]
  rfl

lemma pair_amp (j : ℕ) (x : D → ℂ) (M : Matrix D D ℂ) :
    ((amp r g j : ℂ) • x ⬝ᵥ M *ᵥ ((amp r g j : ℂ) • x)).re =
    sizeAt r g j * (x ⬝ᵥ M *ᵥ x).re := by
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_smul,smul_eq_mul,
    ← pow_two,← Complex.ofReal_pow,amp_sq,Complex.re_ofReal_mul]

lemma cost_split (a : Stream D n) :
    ((B.chain r g n).total 0 a).re / 2 =
      sizeAt r g n * B.reserve (a (Fin.last n)) +
        ∑ j : Fin n, sizeAt r g j.val * B.energy (a j.castSucc) := by
  rw [Flow.total_zero,add_div,sum_div]
  simp only [reserve,energy,Flow.tail,Flow.h,chain,smul_mulVec,sq_amp,pair_amp,
    Fin.val_last,← mul_sub,mul_div_assoc]

end BasisPair

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
A single page of the full assignment has the uniform product distribution.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
variable {K X D : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env Unit D 1)
open Matrix Real
variable [Fintype D] (m : D → Bool) (r g : Factor)
namespace BasisPair
variable (B : BasisPair D)

open Finset
abbrev Pieces := Σ i, P.Piece i
abbrev Toss := Pieces P → Fin 4
abbrev Trials (n : ℕ) := Noise.Data (Fin n → X) (repeatAt P r g n).Noise (Fin 4)
def tosses (n : ℕ) :
    ((repeatAt P r g n).Noise → Fin 4) ≃ (Fin (n+1) → Toss P) where
  toFun w j u := w ⟨u.1,j,u.2⟩
  invFun z u := z u.2.1 ⟨u.1,u.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype D] in
lemma marginal {J Z : Type} [Fintype J] [d : DecidableEq J] [Fintype Z] [Nonempty Z] (i : J) (f : Z → ℝ) :
    (𝔼 x : J → Z, f (x i)) = 𝔼 x, f x := by
  have hd : d = fun j k => Classical.propDecidable (j = k) := Subsingleton.elim _ _
  subst d
  simpa only [Noise.avg_re,Complex.ofReal_re] using
    congrArg Complex.re (Noise.avg_at i (fun z => (f z : ℂ)))

omit [Fintype D] in
lemma product_avg {J Z : Type} [Fintype J] [Fintype Z] (f : J × Z → ℝ) :
    (𝔼 p, f p) = 𝔼 j, 𝔼 z, f (j,z) := by
  simpa only [Noise.avg_re,Complex.ofReal_re] using
    congrArg Complex.re (Noise.avg_prod (fun p => (f p : ℂ)))

lemma draw_one (j : Fin (n+1)) (f : Toss P → ℝ) :
    (𝔼 w, f (tosses P r g n w j)) = 𝔼 u, f u := by
  exact (Fintype.expect_equiv (tosses P r g n) _ (fun z => f (z j))
    (fun _ => rfl)).trans (marginal j f)

variable [Fintype X] [Nonempty X]
lemma read_page (j : Fin n) (f : X → Toss P → ℝ) :
    (𝔼 t : Trials P r g n, f (t.1 j) (tosses P r g n t.2 j.castSucc)) = 𝔼 x, 𝔼 u, f x u := by
  rw [product_avg]
  simp only [draw_one]
  exact marginal j (fun x => 𝔼 u, f x u)
lemma read_last (n : ℕ) (f : Toss P → ℝ) :
    (𝔼 t : Trials P r g n, f (tosses P r g n t.2 (Fin.last n))) = 𝔼 u, f u := by
  rw [product_avg]
  simp only [draw_one,Fintype.expect_const]

end BasisPair

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Separate the internal slope charge from the deposit on the first edge.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
variable {K X D : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env Unit D 1)
open Matrix Real
variable [Fintype D] (m : D → Bool) (r g : Factor)
namespace BasisPair
variable (B : BasisPair D)

open Finset
variable (η : D → ℝ) (τ : PlaceC K)

omit [Fintype D] in
lemma telescope (n : ℕ) : pagesMass r g n * (1-r.val) + sizeAt r g n = g.val := by
  induction n with
  | zero => simp [pagesMass]
  | succ n ih =>
    have he : pagesMass r g (n+1) = pagesMass r g n + sizeAt r g n := by
      rw [pagesMass,Fin.sum_univ_castSucc]
      rfl
    rw [he,size_next]
    linarith

def firstFee (i : D) :=
  P.weight i * (baseRate 0 - (if m i then η i else 0) - B.first P i - log ‖τ (P.win i).d‖)
def stepFee (i : D) :=
  (1-r.val) * B.firstFee P m η τ i - r.val * P.weight i * B.step r i

lemma table_line (hr : EvenGrid P r) (n : ℕ) (i : D) :
    let Y := repeatAt P r g n
    let F := B.build P r g η n
    Y.weight i * baseRate 0 - (Y.weight i * (if m i then F.η i else 0) +
      ∑ j, units Y j i * F.ρ j i) - Y.weight i * (1 * log ‖τ (Y.win i).d‖) =
      pagesMass r g n * B.stepFee P m r η τ i + sizeAt r g n * B.firstFee P m η τ i := by
  dsimp only
  rw [repeat_weight P r g hr,Fin.sum_univ_succ]
  simp only [hr.units P r g,build,Fin.cases_succ,Fin.cases_zero,Fin.val_zero,Fin.val_succ,
    size_zero,size_next,mul_assoc,← sum_mul]
  rw [show (repeatAt P r g n).win = P.win from rfl]
  unfold stepFee
  have ht := congrArg (fun x => x * B.firstFee P m η τ i) (telescope r g n)
  dsimp only [firstFee] at *
  unfold pagesMass at *
  linarith

variable [Fintype X]
lemma table (hr : EvenGrid P r) (n : ℕ) :
    sharpTab (repeatAt P r g n) m 0 τ (B.build P r g η n) =
      fee (repeatAt P r g n) m τ (B.build P r g η n) +
        (pagesMass r g n * ∑ i, B.stepFee P m r η τ i +
          sizeAt r g n * ∑ i, B.firstFee P m η τ i) := by
  rw [sharpTab,slopeCost,Mux.duesInf,add_sub_assoc,add_sub_assoc,← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => B.table_line P m r g η τ hr n i)

end BasisPair

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
The chain reads one independent copy of the signal per page and only the perturbations at the terminal edge.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
variable {K X D : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env Unit D 1)
open Matrix Real
variable [Fintype D] (m : D → Bool) (r g : Factor)
namespace BasisPair
variable (B : BasisPair D)
open Finset
variable (η : D → ℝ) (τ : PlaceC K)

def perturb (z : Toss P) (i : D) :=
  ∑ a : P.Piece i, amplitude P m τ η i * Noise.unit (z ⟨i,a⟩)

def input (x : X) (z : Toss P) (i : D) :=
  τ ((P.win i).x x) + perturb P m η τ z i - B.μ i

def actual (t : Trials P r g n) : Stream D n :=
  let Y := repeatAt P r g n
  ref (carrier Y τ) (noiseCoeff Y m τ η) t - (fun _ => B.μ)

lemma actual_cast (t : Trials P r g n) (j : Fin n) :
    B.actual P m r g η τ t j.castSucc =
      B.input P m η τ (t.1 j) (tosses P r g n t.2 j.castSucc) := by
  funext i
  simp only [actual,Pi.sub_apply,ref,mix]
  rw [sum_mix _ m τ η (fun e => Noise.unit (t.2 e))]
  simp only [carrier,Mux.carrier,ite_true,Fin.lastCases_castSucc]
  rfl

lemma actual_last (t : Trials P r g n) :
    B.actual P m r g η τ t (Fin.last n) =
      perturb P m η τ (tosses P r g n t.2 (Fin.last n)) - B.μ := by
  funext i
  simp only [actual,Pi.sub_apply,ref,mix]
  rw [sum_mix _ m τ η (fun e => Noise.unit (t.2 e))]
  simp only [carrier,Mux.carrier,ite_true,Fin.lastCases_last,map_zero,zero_add]
  rfl

variable [Fintype X] [Nonempty X]
def price := 𝔼 x, 𝔼 z, B.energy (B.input P m η τ x z)
def deposit := 𝔼 z, B.reserve (perturb P m η τ z - B.μ)

omit [Fintype X] [Nonempty X] [Fintype D] in
lemma switch_avg {Z : Type} (a b : Fintype Z) (f : Z → ℂ) :
    (letI := a; 𝔼 z, f z) = (letI := b; 𝔼 z, f z) := by
  cases Subsingleton.elim a b
  rfl

lemma fee_eq (n : ℕ) :
    fee (repeatAt P r g n) m τ (B.build P r g η n) =
      sizeAt r g n * B.deposit P m η τ + pagesMass r g n * B.price P m η τ := by
  unfold fee Noise.cost Noise.avg
  rw [switch_avg _ (inferInstance : Fintype (Trials P r g n))]
  change (𝔼 t : Trials P r g n, (B.chain r g n).total 0
    (B.actual P m r g η τ t)).re / 2 = _
  rw [Noise.avg_re,div_eq_mul_inv,expect_mul]
  simp only [← div_eq_mul_inv,cost_split,actual_cast,actual_last,expect_add_distrib,
    expect_sum_comm,← mul_expect]
  rw [read_last P r g n (fun z => B.reserve (perturb P m η τ z - B.μ))]
  congr 1
  rw [pagesMass,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [read_page P r g j (fun x z => B.energy (B.input P m η τ x z))]
  rfl

end BasisPair

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
An admissible node supplies every finite repeated experiment with a fixed terminal allowance.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
variable {K X D : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env Unit D 1)
open Matrix Real
variable [Fintype D] (m : D → Bool) (r g : Factor)
namespace BasisPair
variable (B : BasisPair D)

open Finset
variable [Fintype X] [Nonempty X] [NumberField K]
    (η : D → ℝ)
def charge (τ : PlaceC K) :=
  B.price P m η τ + ∑ i, B.stepFee P m r η τ i
def remainder (τ : PlaceC K) :=
  B.deposit P m η τ + ∑ i, B.firstFee P m η τ i

omit [NumberField K] in
lemma tab_eq (hr : EvenGrid P r) (n : ℕ) (τ : PlaceC K) :
    sharpTab (repeatAt P r g n) m 0 τ (B.build P r g η n) =
    pagesMass r g n * B.charge P m r η τ + sizeAt r g n * B.remainder P m η τ := by
  rw [B.table P m r g η τ hr,B.fee_eq,charge,remainder]
  ring

lemma fits (F : PlaceC K → BasisPair D) (hr : EvenGrid P r)
    (h : ∀ τ, (F τ).Aligned P m) :
    FitsStack P r m η (𝔼 τ, (F τ).charge P m r η τ) (𝔼 τ, (F τ).remainder P m η τ) := by
  intro n g
  refine ⟨0,fun τ => (F τ).build P r g η n,fun τ =>
    (h τ).ready P m r g _ η hr _,fun _ => rfl,le_of_eq ?_⟩
  simp only [tab_eq P m r g _ η hr,expect_add_distrib,← mul_expect]

end BasisPair

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Single-page Gaussian comparison on any common ratio subdivision.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
variable {K X D : Type} [Field K] {env : Env X} {n : ℕ} (P : Mux K env Unit D 1)
variable (r g : Factor)

variable [NumberField K] [Fintype X] [Nonempty X] [Fintype D]
    {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    {e : K →+* A} {S : Gauss.PriceSystem e} (Z : Zoom S) (v₀ : FinPlace K)
    {κ : ℝ} {t t' : Test K env}
open Pool
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles

variable (h : EvenGrid P r) (sheet : Z.WindowProtocol)
    (hm : P.Match t) (V : Finset (FinPlace K)) (hk : 0 < κ)

variable [IsGalois ℚ K] [Algebra.IsAlgebraic ℚ A] {m : D → Bool}

include h hm hk
lemma single_page (hs : Z.WindowProtocol) (core : Core S)
    (hd : ∀ τ : PlaceC K, DenseRange (intEmb τ)) (hr : r.val < 1)
    (hc : t.Covered V) (hw : Whole P m)
    (η : D → ℝ) (F : PlaceC K → BasisPair D) (ha : ∀ τ, (F τ).Aligned P m)
    (hu : ∀ g, P.cost (frozen Z v₀ g) (change m κ η) ≤ (frozen Z v₀ g).testPrice.cost t') :
    ∑ v ∈ V, v.place.weight * ((pooled Z v₀ hs).C.cost t - ((pooled Z v₀ hs).W v κ).cost t) ≤
      (pooled Z v₀ hs).C.cost t' - (pooled Z v₀ hs).C.cost t +
        κ * 𝔼 τ, (F τ).charge P m r η τ :=
  dilate P r Z v₀ h hm V hk hs core hd hr hc hw (BasisPair.fits P m r η F h ha) hu

end OrderTriple.Cascade
end
