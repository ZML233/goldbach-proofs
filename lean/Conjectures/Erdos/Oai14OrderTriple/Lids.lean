import Conjectures.Erdos.Oai14OrderTriple.Patching
import Conjectures.Erdos.Oai14Beal.BosePart03
import Conjectures.Erdos.Oai14Beal.ProfilePart04
import Conjectures.Erdos.Oai14Beal.SensorPart02

/-
SPDX-License-Identifier: Apache-2.0
One integral map at the common site turns a closed leg into the deformed power array.
-/
noncomputable section
namespace OrderTriple.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real NumberField
open scoped Classical BigOperators
variable {A B K X ν : Type} [Field A] [Field B] [Field K] [NumberField K] [Fintype X]
  {i : K →+* A} {S : PriceSystem i} {p : PriceAt B} {a : Arena A B}
  {L : Layout Plane X} {J : Finset Plane}

open Hermite
variable {L' : PriceModel} {M : Leg L' X} {T : Trial A ν X}

omit [Fintype X] in
lemma site_sim (b : Plane) (G : Fam L'.K X)
    (hl : ∀ i j, G.lay.rel b i j → i = j)
    (h : ∀ k, (fun x => G.coeff x k) ∈ M.space) :
    (M.atSite b).out.Sim L'.int G := by
  obtain ⟨n,F,hF⟩ := M.exists_gen
  refine ((M.atSite b).out_gen.sim (hF.atSite b).mem).trans ?_
  rw [← hF] at h
  choose k hk using fun j => (Submodule.mem_span_range_iff_exists_fun _).mp (h j)
  refine Fam.sim_iff.mpr ⟨(fun p => k p.2 p.1), Layout.At.pure (s:=b) ?_,?_⟩
  · intro x y hy
    rw [Prod.ext (hy.1 rfl) (hl _ _ hy.2)]
  · intro x j
    have he := congrFun (hk j) x
    rw [Finset.sum_apply] at he
    exact he.symm.trans (Finset.sum_congr rfl fun i _ => mul_comm (k j i : L'.K) _)

lemma represented [Finite ν] {M : Leg p.lab X} {Q : Changes T} {b : Plane} {v : Option ν → ℝ}
    (he : ∀ s, T.site s = b)
    (h : ∀ k, (fun x => a.eval v (Q x k)) ∈ M.space) :
    Represents T Q a p v (M.atSite b) := by
  refine ⟨(Body.sep_view (V:=T.tap) (fun _ _ => T.sep _ _)).add_right _, site_sim _ _ ?_ h⟩
  exact fun i j hij => funext fun s => hij s (he s).symm

omit [Fintype X] in
lemma entry_mem {ι : Type} [Fintype ι] (hM : M.Closed) (a : ℚ →+* L'.K)
    (ha : ∀ q, L'.av (a q) ≤ 1) (k : ι →₀ ℕ) {Y : ι → X → L'.K} {Z : Matrix ι ι L'.K}
    (hy : ∀ i, Y i ∈ M.space) (hz : ∀ i j, L'.av (Z i j) ≤ 1) :
    (fun x => entry a k (fun i => Y i x) Z) ∈ M.space := by
  let R := hM.subring
  let ar : ℚ →+* R := (Pi.constRingHom X _ |>.comp a).codRestrict R
    (fun q => M.const_mem _ (ha q))
  let yr : ι → R := fun i => ⟨Y i,hy i⟩
  let zr : Matrix ι ι R := Matrix.of fun i j => ⟨fun _ => Z i j, M.const_mem _ (hz i j)⟩
  have he : (fun x => entry a k (fun i => Y i x) Z) = ↑(entry ar k yr zr) := by
    funext x
    exact (map_entry ((Pi.evalRingHom _ x).comp R.subtype) ar a k yr zr).symm
  rw [he]
  exact (entry ar k yr zr).property

end OrderTriple.Newton
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676
OAI/NumberTheory/Beal/Gauss/Existence. Recover validity for the same Core used in the deformed formula.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.Transcendence.Arith Filter Topology
open scoped BigOperators

variable {K A ν X : Type} [Field K] [NumberField K] [Field A]
    {i : K →+* A} {S : PriceSystem i} [Fintype X] [Nonempty X] {T : Trial A ν X}

section
local instance : Costs := Cone.costs
variable (hs : Core S) [Finite ν]
  {J : Type} [Fintype J] [Nonempty J]
  {sign : J → ν → Bool} {d : Params K ν} {M : (K →+* ℂ) → ℝ}

include hs

private theorem pf_stage (R : Rows X) {ε : ℝ} (hε : 0 < ε)
    (h : T.Arch i d.radius M sign) :
    ∀ᶠ r in atTop,
      PolynomialFormula S d (fun σ => (1+ε) * M σ + T.dim) (T.stage S.arena R r)
        (T.stage S.arena R r S.cold d.w - ε) := by
  filter_upwards [Costs.concentration R (T.body_sep S.arena S.cold d.w) ε hε]
    with r hr
  obtain ⟨n,s,hn,hne,hcold,htyp⟩ := hr
  let := Fintype.ofFinite (T.batchTape R r s).idx
  refine PolynomialFormula.transfer hs (Nat.cast_pos.mpr hn)
    (hs.pf_sign (T.batchTape R r s).lay (T.batchTape_ne R r hne)
      (T.batchTape_int R r s) (h.batch R r hε htyp))
    (hs.bounded_poly _) (hs.bounded_stage T R r) ?_
  intro p _ w
  simp only [PriceSystem.polyProf, ← T.batchTape_ord, Trial.stage]
  apply (sub_le_sub (Costs.ord_batch_le _ _ _ hne) hcold).trans
  exact le_of_eq (by ring)

private theorem empirical_pf (h : T.Arch i d.radius M sign) :
    PolynomialFormula S d (fun σ => M σ + T.dim) (T.price S.arena) (S.coldPrice T d.w) := by
  refine pf_eps (fun ε σ => (1+ε) * M σ + T.dim) (fun σ => ?_) ?_
  · have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ((h0.const_add 1).mul_const (M σ)).add_const T.dim
  intro ε hε
  obtain ⟨R,hR⟩ := T.env.rows_exists
  exact pf_limit atTop _ (T.stage S.arena R)
    (fun r => T.stage S.arena R r S.cold d.w - ε)
    (fun _ => tendsto_const_nhds) (T.tendsto_stage _ hR.symm _)
    (fun v => hs.tendsto_stage T hR.symm _ v _)
    ((T.tendsto_stage _ hR.symm _ _).sub_const ε)
    (pf_stage hs R hε h)
end

section
variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

private theorem torus_bound (P : MvPolynomial ν A) :
    ∃ c, ∀ σ : A →+* ℂ, ∀ z : ν → ℂ, (∀ j, ‖z j‖ = 1) →
      ‖MvPolynomial.eval₂Hom σ z P‖ ≤ Real.exp c := by
  obtain ⟨M,hM⟩ := exists_arch (algebraMap ℚ A) (fun d : P.support => P.coeff d)
  obtain ⟨c,hc⟩ := (Set.finite_range M).bddAbove
  refine ⟨c, fun σ z hz => ?_⟩
  rw [expand le_rfl]
  apply (norm_sum_le _ _).trans
  apply le_trans _ ((hM σ).trans (Real.exp_le_exp.mpr (hc ⟨_,rfl⟩)))
  simp [mon, Finsupp.prod, norm_prod, hz]

omit [NumberField K] in
private theorem uniform (i : K →+* A) (T : Trial A ν X) :
    ∃ c, T.Arch i (fun _ _ => 0) (fun _ => c) (fun _ : Unit => fun _ => false) := by
  choose B hB using fun t : X × T.gears.idx => torus_bound (T.gears.coeff t.1 t.2)
  obtain ⟨c,hc⟩ := (Set.finite_range B).bddAbove
  refine ⟨c, fun σ z hz => ⟨fun _ _ => c, ?_, by simp⟩⟩
  intro _ x k
  rw [← norm_prod, ← map_prod]
  exact (hB (x,k) σ z (by simpa using hz)).trans (Real.exp_le_exp.mpr (hc ⟨_,rfl⟩))

local instance : Costs := Cone.costs

private theorem bound [Finite ν] (hs : Core S) (T : Trial A ν X) (v : FinPlace K) :
    ∃ C, ∀ w t, 0 < t → S.mean v t (S.loss T w) ≤ t * C := by
  obtain ⟨c,hc⟩ := uniform i T
  refine ⟨(c + T.dim) / v.place.weight, fun w t ht => ?_⟩
  let d : Params K ν := ⟨{v}, t, ht, w, fun _ => w, fun _ => w, 0, le_rfl⟩
  have hz : d.radius = fun _ _ => 0 := by funext σ j; simp [Params.radius, d]
  rw [← hz] at hc
  rw [← mul_div_assoc, le_div_iff₀' v.place.weight_pos]
  unfold PriceSystem.loss
  simpa [PolynomialFormula, d, PriceSystem.coldPrice] using empirical_pf hs hc

theorem Core.valid (hs : Core S) : S.Valid where
  hom := hs.cold_hom
  nonneg T w _ _ _ s := sub_nonneg.mpr (hs.price_le T w s)
  bdd T w v _ _ := (Mean.Bdd.const (S.coldPrice T w)).sub (hs.bounded_price T v _ w)
  bound := by
    intro ν X _ _ _ T v
    let := Fintype.ofFinite X
    exact bound hs T v
  pf := by
    intro ν X _ _ _ T w V t ht M w₁ w₂ q hq J _ _ sign h
    exact empirical_pf (d := ⟨V,_,ht,w,w₁,w₂,q,hq⟩) hs h

end
end OAI.NumberTheory.Beal.Gauss
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676
OAI/NumberTheory/Beal/PowerPrice/Loss. Allow arbitrary sensor multipliers of the specified valuation.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.PowerPrice
open Gauss Cone Degree OAI.NumberTheory.Transcendence.Arith Finset Asymptotic Filter Real

variable {S : Type} [Fintype S]

private lemma telescope {Ω Y : Type} {U : Ultrafilter Ω} [Zero Y]
    (P : (Ω → S → Y) → Asymptotic U) (f : Ω → S → Y) (g : S → Asymptotic U)
    (h : ∀ (s : S) (a b : Ω → S → Y), (∀ j, a j s = 0) → (∀ j, b j s = f j s) →
      (∀ j t, t ≠ s → b j t = a j t) → P a ≤ P b + g s) :
    P 0 - P f ≤ ∑ s, g s := by
  classical
  suffices ∀ T : Finset S, P 0 ≤ P (fun j => (T : Set S).indicator (f j)) + ∑ s ∈ T, g s by
    rw [sub_le_iff_le_add']
    simpa using this univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp; exact le_rfl
  | insert s T hs ih =>
    rw [sum_insert hs, ← add_assoc]
    refine ih.trans (add_le_add (h _ _ _ ?_ ?_ ?_) le_rfl)
    · simp [hs]
    · simp
    · intro j t ht
      simp [Set.indicator, ht]

variable {A B : Type} [Field A] [Field B] {ι : S → Type} [∀ s, Fintype (ι s)]

namespace Rig

variable {X : Type} [Finite X] (R : Rig A X ι)
  (p : PriceAt B) (e : A →+* B) (z : ∀ s, ι s → B)
  (s : S) (a b : S → ℕ → ℝ)

private lemma absorb (f : X → B) :
    R.body p e z a + Body.tap _ (up 0) f = R.body p e z a := by
  rw [body, add_right_comm, up_zero, Body.tap, ← Body.view_sup, sup_eq_left.mpr]
  exact (show R.tap.Has 0 f from fun _ _ h => congrArg f (R.tap_zero h)).copy_le

variable [DecidableEq S]
private def rest : Body p.lab X :=
  Body.view _ R.tap + ∑ t ∈ univ.erase s, (R.leg p e z t (a t)).atSite (up (R.top t))

private lemma sep_rest : (R.rest p e z s a).Sep :=
  (Body.sep_view R.separates).add_right _

private lemma restore (h : ∀ t, t ≠ s → b t = a t)
    {H : ℝ} (ht : R.top s = H) {g : ℕ → ℝ} (hg : b s = g) :
    R.rest p e z s a + (Leg.series _ (R.signal e z s) g).atSite (up H) = R.body p e z b := by
  rw [rest, body, add_assoc, ← ht, ← hg,
    ← sum_erase_add _ (fun t => (R.leg p e z t (b t)).atSite _) (mem_univ s)]
  congr 2
  refine sum_congr rfl fun t ht => ?_
  rw [h t (mem_erase.mp ht).1]

end Rig


lemma unmark_loss (hh : PenaltyTheory) [CharZero B] {p : Nat.Primes} {Ω : Type} (U : Ultrafilter Ω)
    (L : Ω → LocalModel B p) (b : Ω → ℝ) (hb : ∀ j, 0 < b j) (hr : Rate U L b)
    {X : Ω → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] (R : ∀ j, Rig A (X j) ι)
    (I : S → Sector) (ht : ∀ j, (R j).Typed I)
    {H : S → ℝ} (hH : ∀ s, 0 < H s) (htop : ∀ j, (R j).top = H)
    {a m : S → ℝ} (ha : ∀ s, 0 < a s) (hm : ∀ s, 0 < m s)
    (hme : ∀ s, H s * (I s).mass / a s = m s)
    (e : A →+* B) (z : Ω → ∀ s, ι s → B)
    (hz : ∀ j s i, (L j).av (z j s i) < exp (-(a s / b j)))
    (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    mk U (fun j => (R j).charge (L j).toPriceAt e (z j) 0)
     - mk U (fun j => (R j).charge (L j).toPriceAt e (z j) (charges m α (b j) ε)) ≤
       const U (ε * ∑ s, m s * lossRate α) := by
  classical
  let := hh
  rw [mul_sum, map_sum]
  refine telescope (fun f => mk U fun j => (R j).charge (L j).toPriceAt e (z j) (f j))
    (fun j => charges m α (b j) ε) _ ?_
  intro s f g hf hg hgf
  have htop' (j) : (R j).top s = H s := congrFun (htop j) s
  have h := PenaltyTheory.bound U L b hr (fun j => (R j).env)
    (fun j => (R j).rest (L j).toPriceAt e (z j) s (f j))
    (I s) (fun j => (R j).signal e (z j) s)
    0 (H s) (a s) (hH s) (ha s) (fun j => charges m α (b j) ε s)
    (fun x => ε * G (m s * exp (-2*α)) x)
    (by rw [sub_zero, hme]; exact (G_continuousAt _ (hm s)).const_mul ε)
    (Eventually.of_forall fun j =>
      ⟨Rig.sep_rest ..,
       (R j).signal_typed (ht j) _ _ _,
       (R j).av_signal_lt (L j).toPriceAt e (z j) s (exp_pos _) (hz j s),
       charges_zero .., charges_mono _ _ (hb j) hε.le _,
       fun n _ k => by
         unfold charges
         rw [← mul_expect]
         exact mul_le_mul_of_nonneg_left
           (expect_pen_le (mul_pos (hm s) (exp_pos _)) (hb j) k 0) hε.le⟩)
  rw [sub_zero, hme, G_limit (hm s)] at h
  refine Eq.trans_le ?_ (h.trans_eq (congrArg (· + _) ?_))
  · apply congrArg
    funext j
    rw [(R j).restore _ _ _ s _ _ (fun _ _ => rfl) (htop' j) (hf j)]
    rfl
  · apply congrArg
    funext j
    rw [(R j).restore _ _ _ s _ _ (hgf j) (htop' j) (hg j), (R j).absorb]
    rfl

end OAI.NumberTheory.Beal.PowerPrice
end

/-
SPDX-License-Identifier: Apache-2.0
Polynomial substitution in the original power experiment, with independent variables for the penalties.
-/
noncomputable section
namespace OrderTriple.Lid
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField Filter Topology
open scoped Classical BigOperators
variable {A B K X ν D : Type} [Field A] [Field B] [Field K] [NumberField K]
    {e : K →+* A} {S : PriceSystem e} {p : PriceAt B} {a : Arena A B}
    {ι : D → Type} [Fintype D] [∀ s, Fintype (ι s)]
    [Finite X] [Nonempty X]
abbrev Code (X D ν : Type) := ν ⊕ D × Fin (Nat.card X)

def tag {R : Type} [One R] (z : Code X D ν → R) (s : D) (k : Fin (Nat.card X)) :=
  if k.val = 0 then 1 else z (.inr (s,k))

def ext (X : Type) (w : ν → ℝ) (f : D → ℕ → ℝ) : Code X D ν → ℝ :=
  Sum.elim w fun p => f p.1 p.2.val

structure Input (A ν : Type) [Field A] {D : Type} (ι : D → Type) where
  var : ∀ s, ι s → MvPolynomial ν A
  integral : ∀ s i, var s i ∈ intPoly ν A

variable (R : Rig A X ι) (I : Input A ν ι)

def input (s : D) (x : X) := R.signal MvPolynomial.C I.var s x

omit [Finite X] [Nonempty X] [Fintype D] in
lemma input_int (s : D) (x : X) : input R I s x ∈ intPoly ν A :=
  sum_mem fun i _ => mul_mem (I.integral s i) (intPoly_C (R.integral s i x))

lemma rename_int {μ : Type} (f : ν → μ) {Q : MvPolynomial ν A} (h : Q ∈ intPoly ν A) :
    MvPolynomial.rename f Q ∈ intPoly μ A := by
  obtain ⟨P,rfl⟩ := h
  exact ⟨MvPolynomial.rename f P,by rw [MvPolynomial.map_rename]⟩

def trial : Trial A (Code X D ν) X where
  env := R.env
  tap := R.tap
  S := D
  idx _ := Fin (Nat.card X)
  site s := up (R.top s)
  coeff s k x := tag (X:=X) MvPolynomial.X s k *
    (MvPolynomial.rename Sum.inl (input R I s x)) ^ k.val
  sep := R.separates
  unit s := ⟨⟨0,Nat.card_pos⟩,fun x => by simp [tag]⟩
  integral s k x := by
    refine mul_mem ?_ (pow_mem (rename_int _ (input_int R I s x)) _)
    unfold tag
    split
    · exact one_mem _
    · exact intPoly_X _

lemma dim : (trial R I).dim = (1 + Fintype.card D) * Real.log (Nat.card X) := by
  change Real.log _ + (∑ _s : D, Real.log (Nat.card (Fin (Nat.card X)))) = _
  simp [add_mul]

lemma eval (σ : A →+* B) (z : Code X D ν → B) (s : D) (k : Fin (Nat.card X)) (x : X) :
    MvPolynomial.eval₂Hom σ z ((trial R I).coeff s k x) =
      tag z s k * R.signal σ (fun t i => MvPolynomial.eval₂Hom σ (z ∘ Sum.inl) (I.var t i)) s x ^ k.val := by
  dsimp only [trial]
  rw [map_mul,map_pow]
  congr 1
  · unfold tag
    split <;> simp
  rw [MvPolynomial.eval₂Hom_rename]
  simp [input,Rig.signal]

end OrderTriple.Lid
end

/-
SPDX-License-Identifier: Apache-2.0
A price identity for the substituted experiment and monotonicity under penalties.
-/
noncomputable section
namespace OrderTriple.Lid
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField Filter Topology
open scoped Classical BigOperators
variable {A B K X ν D : Type} [Field A] [Field B] [Field K] [NumberField K]
    {e : K →+* A} {S : PriceSystem e} {p : PriceAt B} {a : Arena A B}
    {ι : D → Type} [Fintype D] [∀ s, Fintype (ι s)]
    [Finite X] [Nonempty X]
variable [Finite ν] (R : Rig A X ι) (I : Input A ν ι) (w : ν → ℝ)
    {f : D → ℕ → ℝ}
local instance : Costs := Cone.costs

def scalars (X : Type) (a : Arena A B) (w : ν → ℝ) :=
  a.x (ext X w (0 : D → ℕ → ℝ)) ∘ Sum.inl

def reads (X : Type) (a : Arena A B) (I : Input A ν ι) (w : ν → ℝ) (s : D) (i : ι s) :=
  MvPolynomial.eval₂Hom a.emb (scalars (D:=D) X a w) (I.var s i)

omit [Finite X] [Nonempty X] in
lemma av_read (h : a.Generic p) (i : ν) :
    p.av (scalars (D:=D) X a w i) = Real.exp (-w i) := h _ _

omit [Finite X] [Nonempty X] in
lemma av_tag (h : a.Generic p) (s : D) (hs : f s 0 = 0) (k : Fin (Nat.card X)) :
    p.av (tag (a.x (ext X w f)) s k) = Real.exp (-f s k.val) := by
  unfold tag
  split
  · rename_i hk
    rw [map_one,hk,hs,neg_zero,Real.exp_zero]
  exact h _ _

lemma leg_eq (ha : a.Generic p) (s : D) (hs : f s 0 = 0) :
    (trial R I).leg a p (ext X w f) s = R.leg p a.emb (reads X a I w) s (f s) := by
  apply ((trial R I).gen_leg ..).unique
  erw [show (fun k x => a.eval _ _) =
       (fun k : Fin (Nat.card X) => tag (a.x (ext X w f)) s k •
          R.signal a.emb (reads X a I w) s ^ k.val)
      from funext fun k => funext fun x => eval R I _ (a.x (ext X w f)) s k x]
  exact (Leg.gen_series_card _ _ hs).rescale fun k =>
    (av_tag w ha s hs k).trans (p.lab.av_scl _).symm

lemma price_eq (ha : a.Generic p) (hf : ∀ s, f s 0 = 0) :
    (trial R I).price a p (ext X w f) = R.charge p a.emb (reads X a I w) f := by
  unfold Trial.price Rig.charge
  change Body.cost _ R.env = Body.cost _ R.env
  congr 1
  unfold Trial.body Rig.body
  change Body.view p.lab R.tap + (∑ s : D, _) = _
  congr 1
  exact Finset.sum_congr rfl fun s _ => congrArg (Leg.atSite · _) (leg_eq R I w ha s (hf s))

lemma price_le (ha : a.Generic p) (hf : ∀ s, f s 0 = 0) (hm : ∀ s, Monotone (f s)) :
    (trial R I).price a p (ext X w f) ≤ (trial R I).price a p (ext X w 0) := by
  rw [price_eq R I w ha hf,price_eq R I w ha (fun _ => rfl)]
  refine Costs.cost_mono R.env (R.sep_body ..) (R.sep_body ..)
    (add_le_add le_rfl (Finset.sum_le_sum fun s _ => Leg.atSite_mono ?_ _))
  apply (Leg.gen_series_card p.lab _ (hf s)).le
  intro k
  exact p.lab.shrink_scl ((hf s).ge.trans (hm s (Nat.zero_le _)))
    ((Leg.gen_series_card _ _ (pen := 0) rfl).mem k)

end OrderTriple.Lid
end

/-
SPDX-License-Identifier: Apache-2.0
Compare the original and penalized debits at the sampled finite places.
-/
noncomputable section
namespace OrderTriple.Lid
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField Filter Topology
open scoped Classical BigOperators
variable {A B K X ν D : Type} [Field A] [Field B] [Field K] [NumberField K]
    {e : K →+* A} {S : PriceSystem e} {p : PriceAt B} {a : Arena A B}
    {ι : D → Type} [Fintype D] [∀ s, Fintype (ι s)]
    [Finite X] [Nonempty X]
variable [Finite ν] (R : Rig A X ι) (I : Input A ν ι) (w : ν → ℝ)
    {f : D → ℕ → ℝ} (S : PriceSystem e) (V : Finset (FinPlace K))
local instance : Costs := Cone.costs

open Finset Newton

def cold := S.coldPrice (trial R I) (ext X w 0)

def drop (f : D → ℕ → ℝ) :=
  cold R I w S - S.coldPrice (trial R I) (ext X w f)

def debit (t : ℝ) (f : D → ℕ → ℝ) :=
  ∑ v ∈ V, v.place.weight * S.mean v t (S.loss (trial R I) (ext X w f))

lemma debit_transfer (h : S.Valid)
    {t : ℝ} (ht : 0 < t) (hf : ∀ s, f s 0 = 0) (hm : ∀ s, Monotone (f s)) :
    debit R I w S V t 0 ≤
      debit R I w S V t f + (∑ v ∈ V, v.place.weight) * drop R I w S f := by
  rw [debit,debit,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
  rw [add_comm, ← sub_le_iff_le_add, ← map_sub]
  apply (S.mean v t).le_const ((h.bdd _ _ _ ht).sub (h.bdd _ _ _ ht))
  intro s
  rw [Pi.sub_apply, PriceSystem.loss, PriceSystem.loss, sub_sub_sub_comm]
  exact sub_le_self _ (sub_nonneg.mpr (price_le R I w (S.generic_lab s) hf hm))

lemma estimate {ι' : Type} [Fintype ι'] [Nonempty ι']
    {b κ q d c p a z z' W : ℝ} {M c' H : ι' → ℝ}
    (hb : 0 < b) (hk : 0 < κ) (hM : 𝔼 i, M i ≤ b * a)
    (ht : z ≤ z' + W * (c-p))
    (hh : ∀ i, H i ≤ c' i)
    (hpf : z' ≤ 𝔼 i, (κ/b * (M i + d) + (H i - p) + q * (c-p))) :
    z ≤ (𝔼 i, (c' i - c)) + κ/b * d + κ*a + (1+q+W) * (c-p) := by
  rw [expect_add_distrib, Fintype.expect_const, expect_add_distrib, ← mul_expect,
    expect_add_distrib, Fintype.expect_const, expect_sub_distrib, Fintype.expect_const] at hpf
  rw [expect_sub_distrib, Fintype.expect_const]
  have ub : κ/b * (𝔼 i, M i) ≤ κ*a :=
    (mul_le_mul_of_nonneg_left hM (div_nonneg hk.le hb.le)).trans_eq (by field_simp)
  have hh' : 𝔼 i, H i ≤ 𝔼 i, c' i := Finset.expect_le_expect fun _ _ => hh _
  linear_combination ht + hpf + ub + hh'

end OrderTriple.Lid
end

/-
SPDX-License-Identifier: Apache-2.0
The two shifted states reproduce the required radii of all sensor and penalty variables.
-/
noncomputable section
namespace OrderTriple.Lid
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField Filter Topology
open scoped Classical BigOperators
variable {A B K X ν D : Type} [Field A] [Field B] [Field K] [NumberField K]
    {e : K →+* A} {S : PriceSystem e} {p : PriceAt B} {a : Arena A B}
    {ι : D → Type} [Fintype D] [∀ s, Fintype (ι s)]
    [Fintype X] [Nonempty X]
open Newton
def arc (X : Type) (m : D → ℝ) (α b : ℝ) (ρ : Option ν → ℝ) :
    Option (Code X D ν) → ℝ
  | none => ρ none
  | some (.inl i) => ρ (some i)
  | some (.inr (i,k)) => -b*pen (m i * Real.exp (-2*α)) b k.val

def state (X D : Type) (w : ν → ℝ) (t : ℝ) (ρ : Option ν → ℝ) :
    Option (Code X D ν) → ℝ
  | none => t * ρ none
  | some (.inl i) => w i + t * ρ (some i)
  | some (.inr _) => 0

def data (V : Finset (FinPlace K)) (w : ν → ℝ) (X : Type) (m : D → ℝ)
    (α : ℝ) {q b κ : ℝ} (hq : 0 ≤ q) (hb : 0 < b) (hk : 0 < κ) :
    Params K (Code X D ν) :=
  ⟨V,κ/b,div_pos hk hb,ext X w (charges m α b (κ/(1+q))),
    fun _ => ext X w 0,fun _ => ext X w 0,q,hq⟩

omit [Fintype X] [Nonempty X] [Fintype D] in
lemma radii_eq (V : Finset (FinPlace K)) (w : ν → ℝ) (m : D → ℝ) (α : ℝ)
    {q b κ : ℝ} (hq : 0 ≤ q) (hb : 0 < b) (hk : 0 < κ) (ρ : PlaceC K → Option ν → ℝ) :
    radii (data V w X m α hq hb hk) (fun τ => state X D w (κ/b) (ρ τ)) =
      fun τ => arc X m α b (ρ τ) := by
  funext τ i
  have ht : 0 < 1+q := by positivity
  rcases i with _|(_|⟨i,k⟩) <;>
    simp [radii,data,torus,pad,ext,arc,state,charges] <;> field_simp;  ring

variable [Finite ν]
def Admits (S : PriceSystem e) (R : Rig A X ι) (I : Input A ν ι) (w : ν → ℝ)
    (m : D → ℝ) (α κ b a : ℝ) (c : PlaceC K → ℝ) :=
  ∃ (M : PlaceC K → ℝ) (C : ℝ) (ρ : PlaceC K → Option ν → ℝ)
    (Q : PlaceC K → Changes (trial R I)) (H : PlaceC K → Body S.cold.lab X),
    (𝔼 τ, M τ) ≤ b*a ∧ (∀ τ, Specializes (trial R I) (Q τ)) ∧
    (∀ τ, Represents (trial R I) (Q τ) S.arena S.cold (state X D w (κ/b) (ρ τ)) (H τ)) ∧
    (∀ τ, (Body.view S.cold.lab R.tap + H τ).cost R.env ≤ c τ) ∧
    TorArch (trial R I) Q e (fun τ => arc X m α b (ρ τ)) M C

variable [CharZero A] [Algebra.IsAlgebraic ℚ A] {R : Rig A X ι} {I : Input A ν ι} {w : ν → ℝ}
    {m : D → ℝ} {α κ b a₀ : ℝ} {c : PlaceC K → ℝ}

set_option maxHeartbeats 450000 in
lemma Admits.debit_le (h : Admits S R I w m α κ b a₀ c) (core : Core S)
    (V : Finset (FinPlace K)) (hk : 0 < κ) (hb : 0 < b) {q : ℝ} (hq : 0 ≤ q) :
    debit R I w S V (κ/b) 0 ≤ (𝔼 τ, (c τ - cold R I w S)) + κ/b * (trial R I).dim +
      κ*a₀ + (1+q+∑ v ∈ V,v.place.weight)*drop R I w S (charges m α b (κ/(1+q))) := by
  obtain ⟨M,C,ρ,Q,H,hm,hs,hr,hh,ha⟩ := h
  rw [← radii_eq V w m α hq hb hk ρ] at ha
  have ht := debit_transfer R I w S V core.valid (div_pos hk hb)
       (f:=charges m α b (κ/(1+q))) (fun s => charges_zero _ _ _ _ s)
       (charges_mono _ _ hb (by positivity))
  have hu := empirical (d:=data V w X m α hq hb hk) (T:=trial R I) (M:=M) (C:=C)
    (Q:=Q) (H:=H) (v:=fun τ => state X D w (κ/b) (ρ τ)) core hs hr ha
  exact estimate (q:=q) (d:=(trial R I).dim) (c:=cold R I w S)
    (p:=S.coldPrice (trial R I) (ext X w (charges m α b (κ/(1+q)))))
    hb hk hm ht hh hu

end OrderTriple.Lid
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Beal/PowerPrice.
The lower semicontinuity estimate for the substituted experiment.
-/
noncomputable section
namespace OrderTriple.Lid
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField Filter Topology
open scoped Classical BigOperators
variable {A B K ν D : Type} [Field A] [Field B] [Field K] [NumberField K]
    {e : K →+* A} {P : PriceSystem e} {p : PriceAt B} {a : Arena A B}
    {ι : D → Type} [Fintype D] [∀ s, Fintype (ι s)]

open Finset Asymptotic Degree
variable [Finite ν] (Z : Zoom P) {X : ℕ → Type} (R : ∀ n, Rig A (X n) ι)
    [∀ n, Nonempty (X n)] [∀ n, Fintype (X n)] (I : Input A ν ι) (w : ν → ℝ)
local instance : Costs := Cone.costs
def scale (w : ν → ℝ) (n : ℕ) := fun i => w i / n
def zeroPrice : Asymptotic Z.U :=
  mk Z.U fun j => cold (R (Z.b j)) I (scale w (Z.b j)) P
def price {v : FinPlace K} {κ : ℝ} (z : Z.Z v κ) : Asymptotic Z.U :=
  mk Z.U fun j => (trial (R (Z.b j)) I).price P.arena (P.lab (Z.pr z j))
    (ext _ (scale w (Z.b j)) 0)

def Payable (m : D → ℝ) : Prop :=
  ∀ α ε : ℝ, 0 < ε →
    (mk Z.U fun j =>
      drop (R (Z.b j)) I (scale w (Z.b j)) P (charges m α (Z.b j) ε)) ≤
        const Z.U (ε * ∑ s, m s * lossRate α)

lemma debit_lower (h : P.Valid) (V : Finset (FinPlace K))
    {κ : ℝ} (hk : 0 < κ) (g : ∀ v, Z.Z v κ → ℝ)
    (hb : ∀ v ∈ V, Mean.Bdd (g v))
    (hg : ∀ v ∈ V, ∀ z, const Z.U (g v z) ≤ zeroPrice Z R I w - price Z R I w z) :
    const Z.U (∑ v ∈ V, v.place.weight * Z.mean v κ (g v)) ≤
      mk Z.U fun j => debit (R (Z.b j)) I (scale w (Z.b j)) P V (κ/Z.b j) 0 := by
  unfold debit
  rw [map_sum, mk_sum]
  refine sum_le_sum fun v hv => ?_
  rw [const_mul, mk_const_mul]
  apply smul_le_smul_of_nonneg_left _ v.place.weight_pos.le
  rw [← mk_const, mk_le]
  have ht (j) : 0 < κ / Z.b j := div_pos hk (Nat.cast_pos.mpr (Z.b_pos j))
  refine Z.fatou _ (fun j => h.bdd _ _ _ (ht j)) (fun j => h.nonneg _ _ (ht j))
    (hb v hv) (fun z => ?_)
  specialize hg v hv z
  rw [zeroPrice, price, ← mk_const, ← mk_sub] at hg
  exact mk_le.mp hg

end OrderTriple.Lid
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Beal/PowerPrice.
Application of the sector penalty theorem in the reference local model.
-/
noncomputable section
namespace OrderTriple.Lid
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField Filter Topology
open scoped Classical BigOperators
variable {A B K ν D : Type} [Field A] [Field B] [Field K] [NumberField K]
    {e : K →+* A} {P : PriceSystem e} {p : PriceAt B} {a : Arena A B}
    {ι : D → Type} [Fintype D] [∀ s, Fintype (ι s)]

open Finset Asymptotic Degree
variable [Finite ν] (Z : Zoom P) {X : ℕ → Type} (R : ∀ n, Rig A (X n) ι)
    [∀ n, Nonempty (X n)] [∀ n, Fintype (X n)] (I : Input A ν ι) (w : ν → ℝ)
local instance : Costs := Cone.costs
private lemma price_charge (v : FinPlace K) (h : P.Valid) (f : ℕ → D → ℕ → ℝ)
    (hf : ∀ n s, f n s 0 = 0) :
    (mk Z.U fun j => P.coldPrice (trial (R (Z.b j)) I)
      (ext _ (scale w (Z.b j)) (f (Z.b j)))) =
    mk Z.U fun j => (R (Z.b j)).charge (P.lab (Z.cold v j)) P.arena.emb
      (reads (X (Z.b j)) P.arena I (scale w (Z.b j))) (f (Z.b j)) := by
  simp_rw [← price_eq _ _ _ (P.generic_lab _) (hf _)]
  exact mk_eq.mpr (Z.loss_cold h v (fun n => trial (R n) I)
    (fun n => ext _ (scale w n) (f n)))

theorem payable [CharZero A] [IsAlgClosed A] (hh : PenaltyTheory)
    (v : FinPlace K) (h : P.Valid) (L : D → Sector) (ht : ∀ n, (R n).Typed L)
    {H : D → ℝ} (hH : ∀ s, 0 < H s) (htop : ∀ n, (R n).top = H)
    {a m : D → ℝ} (ha : ∀ s, 0 < a s) (hm : ∀ s, 0 < m s)
    (hme : ∀ s, H s * (L s).mass / a s = m s)
    (hQ : ∀ j s i, (P.lab (Z.cold v j)).av
      (reads (X (Z.b j)) P.arena I (scale w (Z.b j)) s i) < Real.exp (-(a s / Z.b j))) :
    Payable Z R I w m := by
  intro α ε hε
  unfold drop cold
  rw [mk_sub,
      price_charge Z R I w v h (fun _ => 0) (fun _ _ => rfl),
      price_charge Z R I w v h (fun n => charges m α n ε) (fun _ _ => charges_zero ..)]
  exact unmark_loss hh Z.U (Z.coldLab v).lab (fun j => Z.b j) Z.b_pos_real (Z.coldLab v).rate
    (fun j => R (Z.b j)) L (fun _ => ht _) hH (fun _ => htop _) ha hm hme
    P.arena.emb (fun j => reads (X (Z.b j)) P.arena I (scale w (Z.b j))) hQ α hε

end OrderTriple.Lid
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Beal/PowerPrice.
Pass to the limits in the penally weighted deformed price inequality.
-/
noncomputable section
namespace OrderTriple.Lid
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField Filter Topology
open scoped Classical BigOperators
variable {A B K ν D : Type} [Field A] [Field B] [Field K] [NumberField K]
    {e : K →+* A} {P : PriceSystem e} {p : PriceAt B} {a : Arena A B}
    {ι : D → Type} [Fintype D] [∀ s, Fintype (ι s)]

open Finset Asymptotic Degree
variable [Finite ν] (Z : Zoom P) {X : ℕ → Type} (R : ∀ n, Rig A (X n) ι)
    [∀ n, Nonempty (X n)] [∀ n, Fintype (X n)] (I : Input A ν ι) (w : ν → ℝ)
local instance : Costs := Cone.costs
private lemma arch_expect {I J : Type} [Fintype I] (U : Ultrafilter J)
    (f : J → I → ℝ) (F : I → ℝ)
    (h : ∀ i, mk U (fun j => f j i) ≤ const U (F i)) :
    mk U (fun j => 𝔼 i, f j i) ≤ const U (𝔼 i, F i) := by
  simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  rw [mk_const_mul, const_mul]
  apply smul_le_smul_of_nonneg_left _ (by positivity)
  rw [mk_sum, map_sum]
  exact sum_le_sum fun i _ => h i

private lemma close {a c κ W x y : ℝ}
    (h : ∀ q : ℝ, 0 ≤ q → a ≤ c + κ*x + (1+q+W) * (κ/(1+q) * y)) :
    a ≤ c + κ*(x+y) := by
  have ht : Tendsto (fun q : ℝ => κ/(1+q)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop _ tendsto_id)
  have ht' : Tendsto (fun q => c + κ*(x+y) + W * (κ/(1+q) * y)) atTop
      (𝓝 (c + κ*(x+y))) := by
    simpa using ((ht.mul_const y).const_mul W).const_add (c + κ*(x+y))
  refine ge_of_tendsto ht' ?_
  filter_upwards [eventually_ge_atTop 0] with q hq
  exact (h q hq).trans_eq (by field_simp; ring)


omit [Finite ν] in
private lemma dim_vanish
    (hX : Tendsto (fun n => Real.log (Nat.card (X n)) / n) atTop (𝓝 0)) (κ : ℝ) :
    (mk Z.U fun j => κ/Z.b j * (trial (R (Z.b j)) I).dim) = 0 := by
  rw [mk_eq_zero]
  have h := (hX.comp Z.tendsto_b).const_mul (κ * (1 + Fintype.card D))
  rw [mul_zero] at h
  refine h.congr (fun j => ?_)
  rw [Function.comp_apply, dim]
  simp only [div_eq_mul_inv]
  ac_rfl

variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

theorem pf (core : Core P) {m : D → ℝ} (hp : Payable Z R I w m)
    (hX : Tendsto (fun n => Real.log (Nat.card (X n)) / n) atTop (𝓝 0))
    (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ) (α : ℝ)
    (g : ∀ v, Z.Z v κ → ℝ) (hb : ∀ v ∈ V, Mean.Bdd (g v))
    (hg : ∀ v ∈ V, ∀ z, const Z.U (g v z) ≤ zeroPrice Z R I w - price Z R I w z)
    (a : ℝ) (H : (K →+* ℂ) → ℝ) (c : ℕ → (K →+* ℂ) → ℝ)
    (hH : ∀ σ, (mk Z.U fun j => c (Z.b j) σ) - zeroPrice Z R I w ≤ const Z.U (H σ))
    (had : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      Admits P (R n) I (scale w n) m α κ n (a+ε) (c n)) :
    ∑ v ∈ V, v.place.weight * Z.mean v κ (g v) ≤
      (𝔼 σ, H σ) + κ * (a + ∑ s, m s * lossRate α) := by
  have ht : Tendsto (fun ε : ℝ => a+ε) (𝓝[>] 0) (𝓝 a) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi (0:ℝ))
      ((tendsto_id (α:=ℝ) (x:=(𝓝 0))).const_add a)
  refine ge_of_tendsto (((ht.add_const (∑ s, m s * lossRate α)).const_mul κ).const_add (𝔼 σ,H σ)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  apply close (W := ∑ v ∈ V, v.place.weight)
  intro q hq
  apply (const_le (u := Z.U)).mp
  refine (debit_lower Z R I w core.valid V hk g hb hg).trans ?_
  refine (mk_mono ((Z.tendsto_b.eventually (had ε he)).mono fun j hj =>
    hj.debit_le core V hk (Z.b_pos_real j) hq)).trans ?_
  rw [mk_add, mk_add, mk_add, dim_vanish Z R I hX, add_zero, map_add, map_add]
  apply add_le_add
  · apply add_le_add
    · apply arch_expect
      intro σ
      rw [mk_sub]
      exact hH σ
    · rw [mk_const]
  · rw [mk_const_mul, const_mul]
    exact smul_le_smul_of_nonneg_left (hp α _ (by positivity))
      (add_nonneg (by positivity) (sum_nonneg fun v _ => v.place.weight_pos.le))

end OrderTriple.Lid
end

/-
SPDX-License-Identifier: Apache-2.0
A joint polynomial Hermite experiment and its specialization.
-/
noncomputable section
namespace OrderTriple.Lid
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField Filter Topology
open scoped Classical BigOperators
variable {A B K X ν D : Type} [Field A] [Field B] [Field K] [NumberField K]
    {e : K →+* A} {S : PriceSystem e} {p : PriceAt B} {a : Arena A B}
    {ι : D → Type} [Fintype D] [∀ s, Fintype (ι s)]
    [Fintype X] [Nonempty X]
open Newton Hermite
variable [CharZero A] (R : Rig A X ι) (I : Input A ν ι)

structure Art (A X D ν : Type) [Field A] where
  y : D → X → MvPolynomial (Option ν) A
  Z : Matrix D D (MvPolynomial (Option ν) A)
  φ : MvPolynomial (Option ν) A

variable (L : Art A X D ν)

def Art.plain (R : Rig A X ι) (I : Input A ν ι) :=
  (∀ i x, freeze (L.y i x) = input R I i x) ∧
    (∀ i j, freeze (L.Z i j) = 0) ∧ freeze L.φ = 1

abbrev includeVar (X D : Type) := Option.map (Sum.inl : ν → Code X D ν)

abbrev exps (k : D → Fin (Nat.card X)) :=
  Finsupp.equivFunOnFinite.symm (fun i => (k i).val)

omit [Fintype X] [Nonempty X] in
lemma exps_eq (k : D → Fin (Nat.card X)) (i : D) : exps k i = (k i).val := by simp [exps]

def Art.poly (b : ℕ) (x : X) (k : D → Fin (Nat.card X)) :=
  L.φ ^ b * entry (algebraMap ℚ _) (exps k) (fun i => L.y i x) L.Z

def Art.changes (b : ℕ) : Changes (trial R I) :=
  fun x k => (∏ i : D, tag (X:=X) (fun t => MvPolynomial.X (some t)) i (k i)) *
    MvPolynomial.rename (includeVar X D) (L.poly b x k)

omit [CharZero A] in
lemma include_freeze (X D : Type) (f : MvPolynomial (Option ν) A) :
    freeze (MvPolynomial.rename (includeVar X D) f) =
      MvPolynomial.rename Sum.inl (freeze f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp [hf,hg]
  | mul_X f i hf => cases i <;> simp [hf,includeVar]

lemma Art.specializes {L : Art A X D ν} (hl : L.plain R I) (b : ℕ) :
    Specializes (trial R I) (L.changes R I b) := by
  intro x k
  let k' : D → Fin (Nat.card X) := k
  have he : L.Z.map freeze = 0 := Matrix.ext fun i j => hl.2.1 i j
  have hy : freeze ∘ (fun i => L.y i x) = fun i => input R I i x :=
    funext fun i => hl.1 i x
  unfold changes poly
  rw [map_mul,map_prod,include_freeze,map_mul,map_pow,hl.2.2,one_pow,one_mul,
    map_entry _ _ (algebraMap ℚ _),he,hy,linear,map_prod,← Finset.prod_mul_distrib]
  change _ = ∏ i : D, (trial R I).coeff i (k' i) x
  refine Finset.prod_congr rfl fun i _ => ?_
  change freeze (tag (X:=X) (fun t => MvPolynomial.X (some t)) i (k' i)) *
    MvPolynomial.rename Sum.inl (input R I i x ^ exps k' i) = _
  rw [map_pow,exps_eq]
  change _ = tag (X:=X) MvPolynomial.X i (k' i) * _
  unfold tag
  split <;> simp

end OrderTriple.Lid
end

/-
SPDX-License-Identifier: Apache-2.0
Evaluation of the deformation in all coefficient fields.
-/
noncomputable section
namespace OrderTriple.Lid
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField Filter Topology
open scoped Classical BigOperators
variable {A B K X ν D : Type} [Field A] [Field B] [Field K] [NumberField K]
    {e : K →+* A} {S : PriceSystem e} {p : PriceAt B} {a : Arena A B}
    {ι : D → Type} [Fintype D] [∀ s, Fintype (ι s)]
    [Fintype X] [Nonempty X]
open Newton Hermite
variable [CharZero A] (R : Rig A X ι) (I : Input A ν ι)

variable (L : Art A X D ν)

def stamp (z : Option (Code X D ν) → B) (k : D → Fin (Nat.card X)) :=
  ∏ i : D, tag (X:=X) (z ∘ some) i (k i)

lemma Art.map (b : ℕ) (x : X) (k : D → Fin (Nat.card X)) (σ : A →+* B)
    (z : Option (Code X D ν) → B) (d : ℚ →+* B) :
    MvPolynomial.eval₂Hom σ z (L.changes R I b x k) =
      stamp z k * ((MvPolynomial.eval₂Hom σ (z ∘ includeVar X D) L.φ)^b *
        entry d (exps k) (fun i => MvPolynomial.eval₂Hom σ (z ∘ includeVar X D) (L.y i x))
        (L.Z.map (MvPolynomial.eval₂Hom σ (z ∘ includeVar X D)))) := by
  unfold changes
  rw [map_mul,map_prod,MvPolynomial.eval₂Hom_rename,poly,map_mul,map_pow,map_entry _ _ d]
  refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
  unfold tag
  split <;> simp

omit [CharZero A] [Fintype X] [Nonempty X] in
lemma stamp_av [Finite ν] (h : a.Generic p) (w : ν → ℝ) (t : ℝ) (ρ : Option ν → ℝ)
    (k : D → Fin (Nat.card X)) :
    p.av (stamp (a.x (state X D w t ρ)) k) = 1 := by
  rw [stamp,map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  unfold tag
  split
  · exact map_one _
  rw [Function.comp_apply,h.av_x]
  simp [state]

omit [Fintype X] [Nonempty X] in
lemma stamp_norm (m : D → ℝ) (α b : ℝ) (ρ : Option ν → ℝ)
    (z : Option (Code X D ν) → ℂ) (hz : ∀ j, ‖z j‖ = Real.exp (arc X m α b ρ j))
    (k : D → Fin (Nat.card X)) :
    ‖stamp z k‖ = Real.exp (-b*(∑ i, pen (m i * Real.exp (-2*α)) b (exps k i))) := by
  rw [stamp,norm_prod,Finset.mul_sum,Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [exps_eq]
  unfold tag
  split
  · rename_i hk
    simp [hk]
  exact hz _

end OrderTriple.Lid
end

/-
SPDX-License-Identifier: Apache-2.0
From integral approximants to one joint simulation, independently of the power range.
-/
noncomputable section
namespace OrderTriple.Lid
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField Filter Topology
open scoped Classical BigOperators
variable {A B K X ν D : Type} [Field A] [Field B] [Field K] [NumberField K]
    {e : K →+* A} {S : PriceSystem e} {p : PriceAt B} {a : Arena A B}
    {ι : D → Type} [Fintype D] [∀ s, Fintype (ι s)]
    [Fintype X] [Nonempty X]
open Newton Hermite
variable [Finite ν] {R : Rig A X ι} {I : Input A ν ι}
    {L : Art A X D ν} {M : Leg S.cold.lab X} {w : ν → ℝ} {ρ : Option ν → ℝ} {t : ℝ}

def vars (X D : Type) [Finite X] [Finite D] (a : Arena A B) (w : ν → ℝ) (t : ℝ) (ρ : Option ν → ℝ) :=
  a.x (state X D w t ρ) ∘ includeVar X D

def subst (X D : Type) [Finite X] [Finite D] (a : Arena A B) (w : ν → ℝ) (t : ℝ) (ρ : Option ν → ℝ) :=
  MvPolynomial.eval₂Hom a.emb (vars X D a w t ρ)

def Art.supplied (S : PriceSystem e) (L : Art A X D ν) (w : ν → ℝ)
    (t : ℝ) (ρ : Option ν → ℝ) (M : Leg S.cold.lab X) : Prop :=
  M.Closed ∧ S.cold.av (subst X D S.arena w t ρ L.φ) ≤ 1 ∧
    (∀ i j, S.cold.av (subst X D S.arena w t ρ (L.Z i j)) ≤ 1) ∧
    ∀ i, (fun x => subst X D S.arena w t ρ (L.y i x)) ∈ M.space

variable [CharZero A]

omit [Fintype X] [Nonempty X] in
lemma cold_rat (S : PriceSystem e) (q : ℚ) :
    S.cold.av (algebraMap ℚ S.B q) ≤ 1 := by
  have he : algebraMap ℚ S.B = S.arena.emb.comp (algebraMap ℚ A) := Subsingleton.elim ..
  rw [he,RingHom.comp_apply,S.cold_emb]
  change (if _ = 0 then (0:ℝ) else 1) ≤ 1
  split <;> norm_num

lemma Art.supplied.represents (hl : L.supplied S w t ρ M)
    {H : ℝ} (htop : ∀ i, R.top i = H) (b : ℕ) :
    Represents (trial R I) (L.changes R I b) S.arena S.cold (state X D w t ρ)
      (M.atSite (up H)) := by
  refine represented (fun i => congrArg up (htop i)) ?_
  intro k
  let z := S.arena.x (state X D w t ρ)
  let k' : D → Fin (Nat.card X) := k
  have h1 := M.const_mem (stamp z k') (stamp_av S.generic_cold w t ρ k').le
  have h2 := hl.1.pow_mem (M.const_mem _ hl.2.1) b
  have h3 := entry_mem hl.1 (algebraMap ℚ S.B) (cold_rat S) (exps k')
    (Y:=fun i x => subst X D S.arena w t ρ (L.y i x))
    (Z:=L.Z.map (subst X D S.arena w t ρ)) hl.2.2.2 hl.2.2.1
  convert hl.1.mul_mem h1 (hl.1.mul_mem h2 h3) using 1
  exact funext fun x => L.map R I b x k' S.arena.emb z (algebraMap ℚ S.B)

end OrderTriple.Lid
end

/-
SPDX-License-Identifier: Apache-2.0
Norm of each penalized entry from a Gaussian majorant and a common multiplier.
-/
noncomputable section
namespace OrderTriple.Lid
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField Filter Topology
open scoped Classical BigOperators
variable {A B K X ν D : Type} [Field A] [Field B] [Field K] [NumberField K]
    {e : K →+* A} {S : PriceSystem e} {p : PriceAt B} {a : Arena A B}
    {ι : D → Type} [Fintype D] [∀ s, Fintype (ι s)]
    [Fintype X] [Nonempty X]
open Newton Hermite Real
variable {L : Art A X D ν} {σ : A →+* ℂ} {z : Option ν → ℂ} {b : ℕ} {m : D → ℝ} {α : ℝ}

def Art.Bounded (L : Art A X D ν) (σ : A →+* ℂ) (z : Option ν → ℂ) (b : ℕ)
    (m : D → ℝ) (α a C : ℝ) :=
  ∃ (q : X → ℝ) (r : ℝ),
    (∀ x, Major (fun i => MvPolynomial.eval₂Hom σ z (L.y i x))
      (L.Z.map (MvPolynomial.eval₂Hom σ z)) (fun i => m i * exp (-2*α)) b (q x)) ∧
    ‖MvPolynomial.eval₂Hom σ z L.φ‖ ≤ exp r ∧
    (∀ x, 0 ≤ q x/2 + r + C) ∧ (𝔼 x, (q x/2 + r)) ≤ a

def overhead (X D : Type) [Fintype D] := (Fintype.card D : ℝ) * (2 + log (Nat.card X)) + log 2

lemma overhead_pos (X D : Type) [Finite X] [Nonempty X] [Fintype D] :
    0 ≤ overhead X D := by
  have h : 1 ≤ (Nat.card X:ℝ) := by exact_mod_cast (Nat.card_pos (α:=X))
  have hh := Real.log_nonneg h
  unfold overhead
  positivity

variable [CharZero A] (R : Rig A X ι) (I : Input A ν ι) {ρ : Option ν → ℝ}

lemma Art.entry_bound (hb : 0 < (b:ℝ)) (hm : ∀ i, 0 < m i)
    (u : Option (Code X D ν) → ℂ) (hu : ∀ j, ‖u j‖ = exp (arc X m α b ρ j))
    (x : X) (k : D → Fin (Nat.card X)) {q r : ℝ}
    (hq : Major (fun i => MvPolynomial.eval₂Hom σ (u ∘ includeVar X D) (L.y i x))
      (L.Z.map (MvPolynomial.eval₂Hom σ (u ∘ includeVar X D))) (fun i => m i * exp (-2*α)) b q)
    (hr : ‖MvPolynomial.eval₂Hom σ (u ∘ includeVar X D) L.φ‖ ≤ exp r) :
    ‖MvPolynomial.eval₂Hom σ u (L.changes R I b x k)‖ ≤ exp (b*(q/2 + r) + overhead X D) := by
  rw [L.map R I b x k _ _ (algebraMap ℚ ℂ),norm_mul,norm_mul,norm_pow,stamp_norm _ _ _ _ _ hu,
    mul_left_comm]
  have h := hq.bound hb (fun i => mul_pos (hm i) (exp_pos _))
    (N:=Nat.card X) (fun i => (exps_eq k i).trans_lt (k i).isLt)
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hr b) h
    (mul_nonneg (exp_pos _).le (norm_nonneg _)) (by positivity)).trans_eq ?_
  rw [← exp_nat_mul,← exp_add]
  unfold overhead
  congr 1
  ring

end OrderTriple.Lid
end

/-
SPDX-License-Identifier: Apache-2.0
Use the specialization, the simulation and the torus bound in a single experiment.
-/
noncomputable section
namespace OrderTriple.Lid
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField Filter Topology
open scoped Classical BigOperators
variable {A B K X ν D : Type} [Field A] [Field B] [Field K] [NumberField K]
    {e : K →+* A} {S : PriceSystem e} {p : PriceAt B} {a : Arena A B}
    {ι : D → Type} [Fintype D] [∀ s, Fintype (ι s)]
    [Fintype X] [Nonempty X]
open Newton Hermite Real Finset
local instance : Costs := Cone.costs
variable [Finite ν] {R : Rig A X ι} {I : Input A ν ι}
    {w : ν → ℝ} {ρ : PlaceC K → Option ν → ℝ} {L : PlaceC K → Art A X D ν}
    {M : PlaceC K → Leg S.cold.lab X} {b : ℕ} {m : D → ℝ} {α κ H C a₀ : ℝ}
    {h c : PlaceC K → ℝ}

def Art.Tests (e : K →+* A) (L : Art A X D ν) (τ : PlaceC K) (ρ : Option ν → ℝ)
    (b : ℕ) (m : D → ℝ) (α a C : ℝ) :=
  ∀ σ : A →+* ℂ, σ.comp e = τ → ∀ z : Option ν → ℂ, (∀ i, ‖z i‖ = exp (ρ i)) →
    L.Bounded σ z b m α a C

lemma admit_art [CharZero A] (hb : 0 < (b:ℝ)) (hm : ∀ i, 0 < m i)
    (htop : ∀ i, R.top i = H) (hl : ∀ τ, (L τ).plain R I)
    (hs : ∀ τ, (L τ).supplied S w (κ/b) (ρ τ) (M τ))
    (hc : ∀ τ, (Body.view S.cold.lab R.tap + (M τ).atSite (up H)).cost R.env ≤ c τ)
    (ht : ∀ τ, (L τ).Tests e τ (ρ τ) b m α (h τ) C)
    (ha : (𝔼 τ, h τ) + overhead X D / b ≤ a₀) : Admits S R I w m α κ b a₀ c := by
  refine ⟨fun τ => b*h τ + overhead X D,b*C,ρ,fun τ => (L τ).changes R I b,
    fun τ => (M τ).atSite (up H),?_,fun τ => Art.specializes _ _ (hl τ) b,
    fun τ => (hs τ).represents htop b,hc,?_⟩
  · rw [expect_add_distrib,Fintype.expect_const,← mul_expect]
    exact le_trans (le_of_eq (show (b:ℝ)*(𝔼 τ,h τ)+overhead X D =
        b*((𝔼 τ,h τ)+overhead X D/b) by field_simp)) (mul_le_mul_of_nonneg_left ha hb.le)
  intro σ z hz
  have hu (i : Option ν) : ‖(z ∘ includeVar X D) i‖ = exp (ρ (σ.comp e) i) := by
    cases i <;> exact hz _
  obtain ⟨q,r,hq,hr,hb',hR⟩ := ht _ σ rfl _ hu
  refine ⟨fun x => b*(q x/2+r) + overhead X D,fun x k =>
    Art.entry_bound R I hb hm z hz x k (hq x) hr,fun x => ?_,?_⟩
  · linarith only [overhead_pos X D,mul_nonneg hb.le (hb' x)]
  rw [expect_add_distrib,Fintype.expect_const,← mul_expect]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hR hb.le) _

end OrderTriple.Lid
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676
OAI/NumberTheory/Beal/WindowProtocol. Use only the valuation, slope and scaling lemmas, with the order-three protocol supplied separately.
-/
noncomputable section
local instance : OAI.NumberTheory.Beal.Cone.Costs := OAI.NumberTheory.Beal.Cone.costs
open scoped BigOperators
namespace OAI.NumberTheory.Beal.Asymptotic
open Filter

variable {I : Type} {U : Ultrafilter I} {x y b : Asymptotic U} {r s ε : ℝ}

def Near (x : Asymptotic U) (r ε : ℝ) : Prop :=
  |x - const U r| ≤ const U ε

lemma Near.lower (h : Near x r ε) : const U (r-ε) ≤ x := by
  rw [map_sub, sub_le_comm]
  exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact h)

lemma Near.upper (h : Near x r ε) : x ≤ const U (r+ε) := by
  rw [map_add, ← sub_le_iff_le_add']
  exact (le_abs_self _).trans h

lemma Near.sub (h : Near x r (ε/2)) (h' : Near y s (ε/2)) :
    Near (x-y) (r-s) ε := by
  rw [Near, map_sub, sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add h h').trans_eq (by rw [← map_add, add_halves]))

lemma Near.diff (h : Near (x-b) r (ε/2)) (h' : Near (y-b) s (ε/2)) :
    Near (x-y) (r-s) ε := by simpa using h.sub h'

lemma Near.smul {g : ℝ} (hg : 0 < g) (h : Near x r (ε/g)) : Near (g • x) (g*r) ε := by
  rw [Near, const_mul, ← smul_sub]
  rcases abs_le.mp h with ⟨a,b⟩
  apply abs_le.mpr
  rw [show const U ε = g • const U (ε/g) by rw [← const_mul, mul_div_cancel₀ _ hg.ne'],
    ← smul_neg]
  exact ⟨smul_le_smul_of_nonneg_left a hg.le, smul_le_smul_of_nonneg_left b hg.le⟩

def Tracks (f : ℝ → Asymptotic U) (r : ℝ) : Prop :=
  ∀ ε, 0 < ε → ∀ᶠ t in atTop, Near (f t) r ε

namespace Tracks
variable {f g c : ℝ → Asymptotic U}

lemma diff (h : Tracks (fun t => f t - c t) r) (h' : Tracks (fun t => g t - c t) s) :
    Tracks (fun t => f t - g t) (r-s) := by
  intro ε hε
  exact ((h _ (half_pos hε)).and (h' _ (half_pos hε))).mono fun _ p => p.1.diff p.2

lemma smul {a : ℝ} (h : Tracks f r) (ha : 0 < a) : Tracks (fun t => a • f t) (a*r) :=
  fun _ hε => (h _ (div_pos hε ha)).mono fun _ => Near.smul ha

lemma le (h : Tracks f r) (h' : Tracks g s) (hle : ∀ t, f t ≤ g t) : r ≤ s := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨t, ht, ht'⟩ := ((h _ (half_pos hε)).and (h' _ (half_pos hε))).exists
  rw [← add_halves ε, ← add_assoc, ← sub_le_iff_le_add]
  exact const_le.mp (ht.lower.trans ((hle t).trans ht'.upper))

lemma eq (h : Tracks f r) (h' : Tracks g s) (he : ∀ t, f t = g t) : r = s :=
  le_antisymm (h.le h' fun t => (he t).le) (h'.le h fun t => (he t).ge)

end Tracks
end OAI.NumberTheory.Beal.Asymptotic
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor OAI.NumberTheory.Transcendence.Arith

variable {K X J D : Type} [Field K] [NumberField K]
variable {A : Env X} {N : ℕ} (P : Mux K A J D N)

def Covered (V : Finset (FinPlace K)) : Prop :=
  ∀ i v, v ∉ V → v.abv (P.win i).d = 1

omit [NumberField K] in
lemma weight_pos (i : D) : 0 < P.weight i :=
  div_pos (P.win i).cut.I.mass_pos (P.base i).pos

open Real Finset
variable [Fintype D]

def dues (κ : ℝ) (v : FinPlace K) :=
  ∑ i, P.weight i * (κ * -log (v.abv (P.win i).d))

def duesInf (κ : ℝ) (σ : K →+* ℂ) :=
  ∑ i, P.weight i * (κ * log ‖σ (P.win i).d‖)

open Weighted in
lemma dues_eq {V : Finset (FinPlace K)} (hc : P.Covered V) (κ : ℝ) :
    ∑ v ∈ V, v.place.weight * P.dues κ v = 𝔼 σ, P.duesInf κ σ := by
  have ht : Total (P.dues κ) (𝔼 σ, P.duesInf κ σ) := by
    simp only [duesInf, expect_sum_comm, ← mul_expect]
    refine Total.sum (fun i _ => Total.mul _ (Total.mul _ ?_))
    simpa using (total_log ((P.win i).d : K)).neg
  rw [← ht.eq, wsum, finsum_eq_sum_of_support_subset]
  intro v hv
  by_contra hn
  exact hv (by simp [dues, hc _ v hn])
end OAI.NumberTheory.Beal.WindowPrice.Mux
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss OAI.NumberTheory.Transcendence.Arith

variable {K X J D : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
variable [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (P : Mux K A J D N)
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {v : FinPlace K} {κ : ℝ}
variable (h : ℝ) (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) (live : Bool)

section
variable (e : K →+* F) (L : ScaledModel v κ) (a : Arena F L.B)

def bid (b : L.I → ℝ) (T : ℝ) : Asymptotic L.u :=
  Asymptotic.mk L.u fun i => (P.rig e h T live (b i)).bid a (L.lab i).toPriceAt
    (PowerPrice.wt (P.score h T δ β) (L.b i))

lemma bid_scale {g : ℝ} (hg : 0 < g) (b : L.I → ℝ) (T : ℝ) :
    P.bid h δ β live e (L.scale g hg) (a.scale g) b T =
      g⁻¹ • (P.scale g g⁻¹ (inv_pos.mpr hg)).bid (g*h) δ β live e L a b T := by
  unfold bid PowerPrice.Rig.bid
  rw [← Asymptotic.mk_const_mul]
  change Asymptotic.mk L.u _ = _
  apply congrArg
  funext i
  change Trial.price _ (a.scale g) ((L.lab i).toPriceAt.scale hg)
    (PowerPrice.extend _ (PowerPrice.wt _ (g * L.b i)) 0) = _
  rw [Trial.price_scale, PowerPrice.smul_extend, rig_scale, ← PowerPrice.Rig.trial_scale]
  have hwt : g • PowerPrice.wt (P.score h T δ β) (g * L.b i) =
      PowerPrice.wt ((P.scale g g⁻¹ (inv_pos.mpr hg)).score (g*h) T δ β) (L.b i) := by
    funext s t
    have he := P.score_scale g g⁻¹ (inv_pos.mpr hg) h T δ β s t
    rw [mul_inv_cancel₀ hg.ne', one_smul, one_smul, one_mul] at he
    simp only [Pi.smul_apply, PowerPrice.wt, he, smul_eq_mul]
    rw [div_mul_eq_div_div_swap, mul_div_cancel₀ _ hg.ne']
  rw [hwt]
  rfl

end

variable {e : K →+* F} {S : Gauss.PriceSystem e} (Z : Zoom S)

def frozen (T : ℝ) : Asymptotic Z.U :=
  PowerPrice.frozen Z (fun n => P.rig e h T live n) (P.score h T δ β)

def warm (z : Z.Z v κ) (T : ℝ) : Asymptotic Z.U :=
  PowerPrice.warm Z (fun n => P.rig e h T live n) (P.score h T δ β) z

lemma frozen_eq (hs : S.Valid) (v : FinPlace K) :
    P.frozen h δ β live Z =
      P.bid h δ β live e (Z.coldLab v) S.arena (fun i => Z.b i) :=
  funext fun _ => PowerPrice.frozen_eq _ _ _ hs v

lemma warm_eq (hk : 0 < κ) (z : Z.Z v κ) :
    P.warm h δ β live Z z =
      P.bid h δ β live e (Z.thermalLab hk z) S.arena (fun i => Z.b i) := rfl

lemma warm_le (hs : S.Valid) (hk : 0 < κ) (z : Z.Z v κ) (T : ℝ) :
    P.warm h δ β live Z z T ≤ P.frozen h δ β live Z T :=
  PowerPrice.warm_le _ _ _ hs hk z

lemma frozen_scale (hs : S.Valid) {g : ℝ} (hg : 0 < g) (T : ℝ) :
    (P.scale g 1 one_pos).frozen (g*h) (g • δ) (g • β) live Z T =
      g • P.frozen h δ β live Z T := by
  have he : (P.scale g 1 one_pos).score (g*h) T (g • δ) (g • β) = g • P.score h T δ β := by
    funext s t
    change _ = g * P.score h T δ β s t
    simpa only [mul_one] using P.score_scale g 1 one_pos h T δ β s t
  simp only [frozen, rig_scale, he]
  exact PowerPrice.frozen_scale _ _ _ hs hg

end OAI.NumberTheory.Beal.WindowPrice.Mux

namespace OAI.NumberTheory.Beal.Gauss.Zoom
open Cone WindowPrice OAI.NumberTheory.Transcendence.Arith Asymptotic Filter

variable {K : Type} [Field K] [NumberField K]
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : Gauss.PriceSystem e} (Z : Zoom S)
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {J D : Type} [Fintype J] [Fintype D] {N : ℕ} (P : Mux K A J D N)
variable {v : FinPlace K} {κ h : ℝ}
variable (hf : SensorFormula)
include hf

lemma near_bid (e : K →+* F) (v : FinPlace K) (κ : ℝ) (hh : 0 < h)
    (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ (live : Bool) (L : ScaledModel v κ) (b : L.I → ℝ),
      (∃ g > 0, ∀ k, L.b k = g * b k) →
      ∀ a : Arena F L.B, a.emb.comp e = L.emb →
        (∀ k, a.Generic (L.lab k).toPriceAt) →
        Near (P.bid h δ β live e L a b T - P.baseline h T L b)
          ((if live then P.cost L δ else 0) - P.correction v κ β) ε := by
  filter_upwards [(hf P).1 v κ hh δ β hε] with T ht
  intro live L b hb a he ha
  unfold Mux.bid
  simp_rw [PowerPrice.Rig.bid_eq _ (ha _)]
  exact ht live L b hb e a.emb he
    (fun k => PowerPrice.vars (P.Assign (b k)) a (PowerPrice.wt (P.score h T δ β) (L.b k)))
    (fun k => PowerPrice.av_vars (ha k) _)

lemma net (e : K →+* F) (L : ScaledModel v κ) (a : Arena F L.B)
    (he : a.emb.comp e = L.emb) (ha : ∀ k, a.Generic (L.lab k).toPriceAt)
    (b : L.I → ℝ) (hb : ∃ g > 0, ∀ k, L.b k = g * b k)
    (hh : 0 < h) (δ : D → ℝ) :
    Tracks (fun T => P.bid h δ 0 true e L a b T - P.bid h δ 0 false e L a b T)
      (P.cost L δ) := by
  intro ε hε
  filter_upwards [near_bid P hf e v κ hh δ 0 (half_pos hε)] with T ht
  simpa only [sub_sub_sub_cancel_right, ↓reduceIte, Bool.false_eq_true, sub_zero]
    using (ht true L b hb a he ha).diff (ht false L b hb a he ha)

lemma covary (e : K →+* F) (L : ScaledModel v κ) (a : Arena F L.B)
    (he : a.emb.comp e = L.emb) (ha : ∀ k, a.Generic (L.lab k).toPriceAt)
    (δ : D → ℝ) {g : ℝ} (hg : 0 < g) :
    P.cost (L.scale g hg) δ = g⁻¹ * (P.scale g g⁻¹ (inv_pos.mpr hg)).cost L δ := by
  refine (net P hf e (L.scale g hg) (a.scale g) he (fun k => (ha k).scale hg)
    L.b ⟨g, hg, fun _ => rfl⟩ one_pos δ).eq
    ((net (P.scale g g⁻¹ (inv_pos.mpr hg)) hf e L a he ha
      L.b ⟨1, one_pos, fun _ => (one_mul _).symm⟩ (mul_pos hg one_pos) δ).smul
        (inv_pos.mpr hg)) ?_
  intro T
  rw [Mux.bid_scale, Mux.bid_scale, smul_sub]
  rfl

variable (hs : S.Valid)
include hs

lemma ice_net (v : FinPlace K) (hh : 0 < h) (δ : D → ℝ) :
    Tracks (fun T => P.frozen h δ 0 true Z T - P.frozen h δ 0 false Z T)
      (P.cost (Z.coldLab v) δ) := by
  rw [P.frozen_eq _ _ _ _ _ hs v, P.frozen_eq _ _ _ _ _ hs v]
  exact net P hf e (Z.coldLab v) S.arena rfl (fun k => S.generic_lab (Z.cold v k))
    (fun k => Z.b k) ⟨1, one_pos, fun _ => (one_mul _).symm⟩ hh δ

lemma homogeneous (v : FinPlace K) (δ : D → ℝ) {g : ℝ} (hg : 0 < g) :
    (P.scale g 1 one_pos).cost (Z.coldLab v) (g • δ) = g * P.cost (Z.coldLab v) δ := by
  refine (ice_net Z _ hf hs v (mul_pos hg one_pos) (g • δ)).eq
    ((ice_net Z P hf hs v one_pos δ).smul hg) ?_
  intro T
  rw [smul_sub, ← P.frozen_scale _ _ _ _ _ hs hg, ← P.frozen_scale _ _ _ _ _ hs hg,
    smul_zero]

def bench (v : FinPlace K) (T : ℝ) : Asymptotic Z.U :=
  P.baseline 1 T (Z.coldLab v) (fun k => Z.b k)

lemma ice (v : FinPlace K) (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) :
    Tracks (fun T => P.frozen 1 δ β true Z T - bench Z P v T)
      (P.cost (Z.coldLab v) δ - P.correction v 0 β) := by
  intro ε hε
  rw [P.frozen_eq _ _ _ _ _ hs v]
  filter_upwards [near_bid P hf e v 0 one_pos δ β hε] with T ht
  exact ht true (Z.coldLab v) (fun k => Z.b k)
    ⟨1, one_pos, fun _ => (one_mul _).symm⟩ S.arena rfl (fun k => S.generic_lab (Z.cold v k))

lemma ice₀ (v : FinPlace K) (δ : D → ℝ) :
    Tracks (fun T => P.frozen 1 δ 0 true Z T - bench Z P v T)
      (P.cost (Z.coldLab v) δ) := by
  simpa [Mux.correction] using ice Z P hf hs v δ 0

local instance : OAI.NumberTheory.Beal.UnivBose := OAI.NumberTheory.Beal.univBose

omit hf [Finite X] [Nonempty X] in
lemma bench_warm (v₀ : FinPlace K) (hk : 0 < κ) (z : Z.Z v κ) (T : ℝ) :
    bench Z P v₀ T = P.baseline 1 T (Z.thermalLab hk z) (fun k => Z.b k) := by
  change Asymptotic.mk Z.U (fun k =>
      P.baseCost 1 T (Z.b k) (fun I => ((Z.coldLab v₀).lab k).μ I (Z.b k))) =
    Asymptotic.mk Z.U (fun k =>
      P.baseCost 1 T (Z.b k) (fun I => ((Z.thermalLab hk z).lab k).μ I (Z.b k)))
  apply congrArg
  funext k
  have he := UnivBose.μ_eq hs (Z.t_pos k) (div_pos hk (Z.b_pos_real k))
    (Z.cold v₀ k) (Z.pr z k)
    ((Z.coldLab v₀).lab k) ((Z.thermalLab hk z).lab k) (Z.coldLab_price v₀ k) (Z.thermalLab_price hk z k)
  exact congrArg (P.baseCost 1 T (Z.b k)) (funext fun I => congrFun (congrFun he I) (Z.b k))

lemma melt (v₀ v : FinPlace K) (hk : 0 < κ) (δ : D → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ z : Z.Z v κ,
      Near (P.warm 1 δ 0 true Z z T - bench Z P v₀ T)
        (P.cost (Z.thermalLab hk z) δ - P.dues κ v) ε := by
  filter_upwards [near_bid P hf e v κ one_pos δ 0 hε] with T ht
  intro z
  have hc : P.correction v κ 0 = P.dues κ v := by
    simp [Mux.correction, Mux.dues, Win.slope]
  rw [← hc, bench_warm Z P hs v₀ hk z, P.warm_eq _ _ _ _ _ hk z]
  exact ht true (Z.thermalLab hk z) (fun k => Z.b k)
    ⟨1, one_pos, fun _ => (one_mul _).symm⟩ S.arena rfl (fun k => S.generic_lab (Z.pr z k))

lemma dominance (v₀ : FinPlace K) (hd : ∀ i, (P.win i).d = 1)
    (hk : 0 < κ) (z : Z.Z v κ) (δ : D → ℝ) :
    P.cost (Z.thermalLab hk z) δ ≤ P.cost (Z.coldLab v₀) δ := by
  have ht : Tracks (fun T => P.warm 1 δ 0 true Z z T - bench Z P v₀ T)
      (P.cost (Z.thermalLab hk z) δ - P.dues κ v) :=
    fun _ hε => (melt Z P hf hs v₀ v hk δ hε).mono fun _ h => h z
  rw [show P.dues κ v = 0 by simp [Mux.dues, hd], sub_zero] at ht
  exact ht.le (ice₀ Z P hf hs v₀ δ)
    (fun T => sub_le_sub (P.warm_le _ _ _ _ _ hs hk z T) le_rfl)

end OAI.NumberTheory.Beal.Gauss.Zoom
end
