import Conjectures.Bsd.LfunctionRational.Part04
import Conjectures.Bsd.LfunctionRational.Part06
import Conjectures.Bsd.LfunctionRational.Part08
import Conjectures.Bsd.LfunctionRational.Part10
import Conjectures.Bsd.LfunctionRational.Part13
import Conjectures.Bsd.LfunctionRational.Part17
import Conjectures.Bsd.LfunctionRational.Part19
import Conjectures.Bsd.LfunctionRational.Part20
import Conjectures.Bsd.LfunctionRational.Part49
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.GK.Reading -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Analytic Analytic.FieldChart
open scoped LaurentSeries PowerSeries
open PowerSeries hiding X

variable {N : ℕ} [NeZero N] {p : Primes}

def Reading (N : ℕ) [NeZero N] (n : ℕ) (w : V p) (b : ℂ) : Prop :=
  ∃ L : Subfield ℂ, NumberField L ∧ ∃ G ∈ ink L.toSubring, Mark N w G ∧
    Fleck (stock L p) p.val n (G^p.val) b


def Hidden (N : ℕ) [NeZero N] (n : ℕ) (w : V p) : Prop :=
  ∃ b, Reading N n w b

variable {n : ℕ} {w w' : V p} {b b' : ℂ} {G G' : ℂ⟦X⟧}

lemma Mark.one : Mark N (0 : V p) 1 :=
  ⟨1,Rep.one,by simp⟩

lemma Mark.mul (h : Mark N w G) (h' : Mark N w' G') :
    Mark N (w+w') (G * G') := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨f',hf',e'⟩ := h'
  exact ⟨_,hf.add hf',by rw [map_mul,e,e',map_mul,mul_pow]⟩

lemma Reading.kill (h : Reading N n w b) : p.val • w = 0 :=
  let ⟨_,_,_,_,m,_⟩ := h; m.kill

lemma Reading.value (h : Reading N n w b) : b ∈ atP p :=
  let ⟨_,_,_,_,_,f⟩ := h; (mem_stock.mp f.value).2

lemma Reading.hidden (h : Reading N n w b) : Hidden N n w := ⟨b,h⟩

lemma Reading.zero (hn : 0 < n) : Reading N n (0 : V p) 0 := by
  let E : IntermediateField ℚ ℂ := ⊥
  exact ⟨E.toSubfield,NumberField.of_module_finite ℚ E,1,one_mem _, Mark.one, by rw [one_pow]; exact Fleck.one hn⟩

lemma Reading.add (h : Reading N n w b) (h' : Reading N n w' b') (hn : 0 < n) :
    Reading N n (w+w') (b+b') := by
  obtain ⟨K,hK,G,hg,m,f⟩ := h
  obtain ⟨L,hL,G',hg',m',f'⟩ := h'
  obtain ⟨E,hE,hke,hle⟩ := common K L
  refine ⟨E,hE,_,mul_mem (ink_mono ?_ hg) (ink_mono ?_ hg'),m.mul m',?_⟩
  · exact hke
  · exact hle
  · rw [mul_pow]
    exact (f.widen (stock_mono p hke)).mul (f'.widen (stock_mono p hle)) hn

lemma Reading.sum {ι : Type*} {s : Finset ι} {w : ι → V p} {b : ι → ℂ}
    (hn : 0 < n) (h : ∀ i ∈ s, Reading N n (w i) (b i)) :
    Reading N n (∑ i ∈ s, w i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Reading.zero (N:=N) (p:=p) hn
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj]))) hn


lemma Reading.nsmul (h : Reading N n w b) (hn : 0 < n) (d : ℕ) :
    Reading N n (d • w) (d*b) := by
  induction d with
  | zero => rw [zero_smul, Nat.cast_zero,zero_mul]; exact Reading.zero hn
  | succ d ih =>
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact ih.add h hn

lemma Reading.neg (h : Reading N n w b) (hn : 0 < n) :
    Reading N n (-w) (p.val*b-b) := by
  have hp : 1 ≤ p.val := p.prop.pos
  have e : (p.val-1) • w + w = 0 := by
    rw [← succ_nsmul, Nat.sub_add_cancel hp, h.kill]
  have r := h.nsmul hn (p.val-1)
  rwa [eq_neg_of_add_eq_zero_left e,Nat.cast_sub hp,Nat.cast_one, sub_mul,one_mul] at r

lemma Reading.dead [Canvas] (h : Reading N n (0 : V p) b) (hn : 0 < n) :
    b / p.val ∈ atP p := by
  obtain ⟨L,hL,G,hg,m,f⟩ := h
  exact (mem_stock.mp (f.value_zero p.prop.ne_zero hn
    (m.clean hg f.ink_mem) m.ne)).2


lemma Reading.cut (h : Reading N n w b) {m} (hm : 0 < m) (hlt : m < n) :
    Reading N m w 0 :=
  let ⟨L,hL,G,hg,M,F⟩ := h
  ⟨L,hL,G,hg,M,F.shrink hm hlt⟩

lemma Hidden.cut (h : Hidden N n w) {m} (hm : 0 < m) (hlt : m < n) :
    Reading N m w 0 := let ⟨_,hb⟩ := h; hb.cut hm hlt

lemma Hidden.mono (h : Hidden N n w) {m} (hm : 0 < m) (hle : m ≤ n) :
    Hidden N m w := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact h
  · exact (h.cut hm hlt).hidden

lemma Reading.low [Canvas] (h : Reading N n w b) (hn : 0 < n)
    (h0 : Reading N n w 0) : b / p.val ∈ atP p := by
  have r := h.add (h0.neg hn) hn
  rw [add_neg_cancel, mul_zero, sub_zero, add_zero] at r
  exact r.dead hn

lemma lift_value {L : Subfield ℂ} (hb : b ∈ stock L p)
    (h : b / p.val ∈ atP p) : b / p.val ∈ stock L p :=
  mem_stock.mpr ⟨div_mem (mem_stock.mp hb).1 (natCast_mem ..), h⟩

lemma Reading.grow (h : Reading N n w b) (hn : 0 < n) (hb : b / p.val ∈ atP p) :
    Hidden N (n+1) w :=
  let ⟨L,hL,G,hg,m,f⟩ := h
  let ⟨z,hz⟩ := f.push hn p.prop.ne_zero (lift_value f.value hb)
  ⟨z,L,hL,G,hg,m,hz⟩

lemma Reading.grow_sub (h : Reading N n w b) (h' : Reading N n w' b')
    (hn : 0 < n) (hb : Near p b b') : Hidden N (n+1) (w-w') := by
  rw [sub_eq_add_neg]
  apply (h.add (h'.neg hn) hn).grow hn
  rw [show b + ((p.val:ℂ)*b'-b') = (b-b')+p.val*b' by ring, add_div,
    mul_div_cancel_left₀ _ (by exact_mod_cast p.prop.ne_zero)]
  exact add_mem hb h'.value

variable [Canvas] {L : Subfield ℂ} [NumberField L]

lemma Fine.start (h : Fine L N w G) (hN : 3 ≤ N) (hL : HasRoots L N) :
    Hidden N 1 w :=
  let ⟨b,hb⟩ := h.fleck hN hL p
  ⟨b,L,‹_›,G,h.ink_mem,h.mark,hb⟩

lemma Fine.deep (h : Fine L N w G) (hN : 3 ≤ N) (hL : HasRoots L N)
    (hn : 0 < n) (hw : Hidden N n w) :
    ∃ b, Fleck (stock L p) p.val n (G^p.val) b := by
  induction n, hn using Nat.le_induction with
  | base => exact h.fleck hN hL p
  | succ n hn ih =>
    have old := hw.cut hn (by omega)
    obtain ⟨b,f⟩ := ih old.hidden
    have r : Reading N n w b := ⟨L,‹_›,G,h.ink_mem,h.mark,f⟩
    exact f.push hn p.prop.ne_zero (lift_value f.value (r.low hn old))


lemma Fine.digit (h : Fine L N w G) (hN : 3 ≤ N) (hL : HasRoots L N)
    (hn : 0 < n) (hw : Hidden N n w) :
    ∃ b, Reading N n w b ∧ ∃ d : Alphabet L p.val, spellsNear p b d :=
  let ⟨b,f⟩ := h.deep hN hL hn hw
  ⟨b,⟨L,‹_›,G,h.ink_mem,h.mark,f⟩, spellsNear_exists f.value⟩

omit [Canvas] in
lemma atP_inv_other {q : Primes} (h : p ≠ q) : (p.val : ℂ)⁻¹ ∈ atP q := by
  have : ¬ (q.val:ℤ) ∣ (p.val:ℤ) := by
    rw [Int.natCast_dvd_natCast]
    intro hd
    rcases (Nat.dvd_prime p.prop).mp hd with he|he
    · exact q.prop.ne_one he
    · exact h (Subtype.ext he.symm)
  simpa only [Int.cast_natCast] using atP_inv this


lemma Fine.integral_scaled (h : Fine L N w G) (hN : 3 ≤ N) (hL : HasRoots L N)
    (hn : 0 < n) (hw : Hidden N n w) {c : ℂ} (hc : c^n = (p.val:ℂ)^2) (i : ℕ) :
    IsIntegral ℤ (coeff i (rescale c G)) := by
  apply integral_of_loc
  intro q
  have hcq : c ∈ atP q := atP_pow hn.ne' (hc.symm ▸ pow_mem (natCast_mem ..) 2)
  apply fun e => mem_ink.mp e i
  by_cases he : p = q
  · subst q
    obtain ⟨_,f⟩ := h.deep hN hL hn hw
    apply (f.widen (show stock L p ≤ atP p from inf_le_right)).scaled_root p.prop.ne_zero hcq
    rw [hc,div_self (pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero))]
    exact one_mem _
  · obtain ⟨_,f⟩ := h.fleck hN hL q
    apply (f.widen (show stock L q ≤ atP q from inf_le_right)).scaled_root p.prop.ne_zero hcq
    rw [pow_one,div_eq_mul_inv, ← inv_pow]
    exact mul_mem hcq (pow_mem (atP_inv_other he) _)

end OAI.NumberTheory.RankCircuits.XL.GK
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.GK.Glow -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open scoped Manifold
open UpperHalfPlane
open Real (pi)
open Metric

open scoped LaurentSeries PowerSeries
open PowerSeries hiding X
open LaurentSeries (HasSumAt Represents)

def Glow (N : ℕ) (g : ℂ⟦X⟧) (A : ℝ) : Prop :=
  ∃ f : ℍ → ℂ, (∀ τ, HasSumAt (g:ℂ⸨X⸩) (q N τ) (f τ)) ∧
    (∀ τ, f (skew N • τ) = f τ) ∧
    (∀ τ : ℍ, τ.im = 1/N^5 → ‖f τ‖ ≤ Real.exp A)

variable {N : ℕ} {g h : ℂ⟦X⟧} {A B : ℝ}

lemma Glow.mono (h : Glow N g A) (h' : A ≤ B) : Glow N g B :=
  let ⟨f,hf,hi,hb⟩ := h
  ⟨f,hf,hi,fun τ ht => (hb τ ht).trans (Real.exp_le_exp.mpr h')⟩

lemma Glow.mul (hg : Glow N g A) (hh : Glow N h B) :
    Glow N (g*h) (A+B) := by
  obtain ⟨f,hf,hi,hb⟩ := hg
  obtain ⟨v,hv,hi',hb'⟩ := hh
  refine ⟨fun τ => f τ * v τ, ?_, fun τ => by simp only [hi,hi'], ?_⟩
  · intro τ
    rw [coe_mul]
    exact (hf τ).mul (hv τ) (q_ne _ _)
  · intro τ ht
    rw [norm_mul,Real.exp_add]
    gcongr
    · exact hb τ ht
    · exact hb' τ ht

lemma Glow.pow (hg : Glow N g A) (n : ℕ) : Glow N (g^n) (n*A) := by
  obtain ⟨f,hf,hi,hb⟩ := hg
  refine ⟨fun τ => f τ ^ n, ?_, fun τ => by simp only [hi], ?_⟩
  · intro τ
    rw [coe_pow]
    exact (hf τ).pow (q_ne _ _) n
  · intro τ ht
    rw [norm_pow,Real.exp_nat_mul]
    gcongr
    exact hb τ ht

lemma Glow.intCast {c : ℤ} (hc : |(c:ℝ)| ≤ Real.exp A) : Glow N c A := by
  refine ⟨fun _ => c, ?_,fun _ => rfl, fun _ _ => by simpa⟩
  intro τ
  rw [map_intCast,← map_intCast (HahnSeries.C (Γ:=ℤ) (R:=ℂ))]
  exact .C _

lemma Glow.sum {ι : Type*} [Fintype ι] {x : ι → ℂ⟦X⟧}
    (hx : ∀ i, Glow N (x i) A) (hc : Fintype.card ι ≤ Real.exp B) :
    Glow N (∑ i, x i) (B+A) := by
  choose f hf hi hb using hx
  refine ⟨fun τ => ∑ i, f i τ, ?_, fun _ => Finset.sum_congr rfl (fun _ _ => hi _ _), ?_⟩
  · intro τ
    rw [map_sum]
    exact HasSumAt.sum _ fun i _ => hf i τ
  · intro τ ht
    refine (norm_sum_le_of_le _ (fun i _ => hb i τ ht)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Real.exp_add]
    gcongr

variable [NeZero N] {f : ℍ → ℂ}

private lemma disk (hf : ∀ τ, HasSumAt (g:ℂ⸨X⸩) (q N τ) (f τ)) :
    Represents (g:ℂ⸨X⸩) 1 (LaurentSeries.sumAt g) := by
  intro z hz hw
  obtain ⟨τ,rfl⟩ := pre_q (N:=N) hz hw
  rw [(hf τ).sumAt]; exact hf τ

lemma glow_exists (hf : ∀ τ, HasSumAt (g:ℂ⸨X⸩) (q N τ) (f τ))
    (hi : ∀ τ, f (skew N • τ) = f τ) : ∃ A, Glow N g A := by
  obtain ⟨B,hb⟩ := (isCompact_sphere (0:ℂ) (circleR N)).exists_bound_of_continuousOn
    ((disk hf).differentiableOn.continuousOn.mono (fun z hz => by
      obtain ⟨τ,rfl,_⟩ := pre_q_circle (sphere_arc hz)
      exact q_mem N τ))
  refine ⟨B,f,hf,hi,?_⟩
  intro τ ht
  rw [← (hf τ).sumAt]
  exact (hb (q N τ) (by simpa using (circleR_eq τ).mpr ht)).trans
    (by linarith [Real.add_one_le_exp B])

lemma Glow.gain (hn : (10:ℝ) ≤ N) (h : Glow N g A)
    {m : ℕ} (hm : coeff m g ≠ 0) (hz : ∀ i < m, coeff i g = 0) :
    ‖coeff m g‖ ≤ Real.exp (A-m/N^4) := by
  have him : (g:ℂ⸨X⸩).coeff m ≠ 0 := by rwa [LaurentSeries.coeff_coe_powerSeries]
  have ord : (g:ℂ⸨X⸩).order = m := by
    refine (HahnSeries.order_le_of_coeff_ne_zero him).antisymm
      ((LaurentSeries.hasOrder_iff_of_ne_zero (fun e => him (by simp [e]))).mp
        (LaurentSeries.hasOrder_iff.mpr ?_))
    intro i hi
    by_cases h : i < 0
    · exact (LaurentSeries.hasOrder_coe g).coeff_eq_zero h
    lift i to ℕ using le_of_not_gt h
    rw [LaurentSeries.coeff_coe_powerSeries,hz i (by exact_mod_cast hi)]
  obtain ⟨f,hf,hi,hb⟩ := h
  obtain ⟨v,hv,e,he⟩ := (disk hf).normal
  rw [ord,LaurentSeries.coeff_coe_powerSeries] at he
  rw [← he]
  refine circle_gain hn hv.differentiableOn ?_ hi hb
  intro τ
  rw [← (hf τ).sumAt,e (q_mem N τ),ord]
  simp only [zpow_natCast]

end OAI.NumberTheory.RankCircuits.XL.GK
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.GK.Backlight -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open scoped LaurentSeries PowerSeries
open PowerSeries hiding X
open LaurentSeries (HasSumAt Represents)

open IntermediateField

lemma high_auto {x : ℂ} (hx : x ≠ 0) (hi : IsIntegral ℤ x) :
    ∃ σ : Gal(ℂ/ℚ), 1 ≤ ‖σ x‖ := by
  by_contra! h
  let K := ℚ⟮x⟯
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional (hi.tower_top (A:=ℚ))
  have : NumberField K := NumberField.of_module_finite ℚ K
  let a : K := ⟨x,mem_adjoin_simple_self _ _⟩
  have ha : a ≠ 0 := fun e => hx (congrArg Subtype.val e)
  obtain ⟨n,hn,e⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ ha
    ((isIntegral_algHom_iff (K.val.restrictScalars ℤ) K.val.injective).mp hi) (by
      intro φ
      obtain ⟨σ,hσ⟩ := OAI.NumberTheory.Transcendence.Fields.exists_extend_adjoin
        (Set.finite_singleton x) φ.toRatAlgHom
      exact (hσ a) ▸ (h σ).le)
  have eq : ‖x‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (congrArg Subtype.val e) hn.ne'
  exact (h 1).ne eq

abbrev tint (σ : Gal(ℂ/ℚ)) := PowerSeries.map σ.toRingEquiv.toRingHom

open Filter

lemma uniform_tint {L : Subfield ℂ} [NumberField L] {g : ℂ⟦X⟧}
    (hg : ∀ i, coeff i g ∈ L) {ι : Type*} {F : Filter ι} {P : ι → ℂ⟦X⟧ → Prop}
    (h : ∀ σ, ∀ᶠ i in F, P i (tint σ g)) :
    ∀ᶠ i in F, ∀ σ, P i (tint σ g) := by
  let r (σ : Gal(ℂ/ℚ)) := σ.toAlgHom.comp L.subtype.toRatAlgHom
  have q (φ : L →ₐ[ℚ] ℂ) : ∀ᶠ i in F, ∀ σ, r σ = φ → P i (tint σ g) := by
    by_cases e : ∃ σ, r σ = φ
    · obtain ⟨τ,rfl⟩ := e
      filter_upwards [h τ] with i hi σ he
      have : tint σ g = tint τ g := by
        ext n
        rw [coeff_map,coeff_map]
        exact DFunLike.congr_fun he ⟨_,hg n⟩
      rwa [this]
    · exact .of_forall fun _ σ he => (e ⟨σ,he⟩).elim
  filter_upwards [eventually_all.mpr q] with i hi σ using hi _ σ rfl

variable {N : ℕ} [NeZero N]

def Dimmer (N : ℕ) (u : ℂ) : Prop :=
  u ≠ 0 ∧ ∀ σ : Gal(ℂ/ℚ), ‖σ u‖ ≤ Real.exp (1/(2*(N:ℝ)^4))

lemma dimmer_of (hn : (10:ℝ) ≤ N) {p : Primes} (hp : p.val ≤ N)
    {u : ℂ} (hu : u ^ (N^10) = p.val ^ 2) : Dimmer N u := by
  have np : (0:ℝ) < N := by linarith
  constructor
  · rintro rfl
    rw [zero_pow (NeZero.ne _)] at hu
    exact pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero) hu.symm
  intro σ
  apply le_of_pow_le_pow_left₀ (NeZero.ne (N^10)) (Real.exp_pos _).le
  rw [← norm_pow,← map_pow,hu,map_pow,map_natCast,norm_pow,Complex.norm_natCast,
    ← Real.exp_nat_mul,Nat.cast_pow,show (N:ℝ)^10*(1/(2*N^4)) = N^6/2 by field_simp]
  calc
    _ ≤ (N:ℝ)^2 := by gcongr
    _ ≤ N^6/2 + 1 := by
      have : (2:ℝ) ≤ (N:ℝ)^4 := by
        exact le_trans (by norm_num : (2:ℝ) ≤ 10^4) (by gcongr)
      nlinarith [mul_nonneg (sq_nonneg (N:ℝ)) (sub_nonneg.mpr this)]
    _ ≤ _ := Real.add_one_le_exp _


lemma same_black (hn : (10:ℝ) ≤ N)
    {A : ℕ} (ha : 0 < A) {u : ℂ} (hu : Dimmer N u) {g : ℂ⟦X⟧}
    (hg : ∀ σ, Glow N (tint σ g) A)
    (hi : ∀ i, IsIntegral ℤ (coeff i (rescale u g)))
    (hz : ∀ i < A*N^5, IsIntegral ℤ (coeff i (rescale u g) / ↑((2:ℕ)^(2*A)))) :
    g = 0 := by
  classical
  have np : (0:ℝ) < N := by linarith
  by_contra hne
  have ex : ∃ m, coeff m g ≠ 0 := by
    by_contra! h
    exact hne (by ext; rw [h,map_zero])
  let m := Nat.find ex
  have hm : coeff m g ≠ 0 := Nat.find_spec ex
  let x := coeff m (rescale u g)
  have hx : x ≠ 0 := by
    rw [show x = _ from coeff_rescale ..]
    exact mul_ne_zero (pow_ne_zero _ hu.1) hm
  have H (σ : Gal(ℂ/ℚ)) : ‖σ x‖ ≤ Real.exp (A-m/(2*(N:ℝ)^4)) := by
    have h := (hg σ).gain hn (m:=m) (by simpa [tint] using hm) (by
      intro i hi
      rw [coeff_map,not_ne_iff.mp (Nat.find_min ex hi),map_zero])
    rw [coeff_map] at h
    unfold x; rw [coeff_rescale,map_mul,map_pow,norm_mul,norm_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hu.2 σ) _) h
      (norm_nonneg _) (by positivity)).trans ?_
    rw [← Real.exp_nat_mul,← Real.exp_add]
    exact le_of_eq (by ring_nf)
  have hlt : m < A*N^5 := by
    obtain ⟨σ,hσ⟩ := high_auto hx (hi m)
    have bd := hσ.trans (H σ)
    rw [Real.one_le_exp_iff,sub_nonneg,div_le_iff₀ (by positivity)] at bd
    have : (m:ℝ) < A*(N:ℝ)^5 := by
      refine bd.trans_lt ?_
      rw [pow_succ' (N:ℝ) 4]
      gcongr
      linarith
    exact_mod_cast this
  obtain ⟨σ,hσ⟩ := high_auto (hi:=hz m hlt) (div_ne_zero hx (Nat.cast_ne_zero.mpr (by positivity)))
  rw [map_div₀,map_natCast,norm_div,Complex.norm_natCast,Nat.cast_pow,Nat.cast_ofNat,
    le_div_iff₀ (by positivity),one_mul,pow_mul] at hσ
  refine not_lt_of_ge (hσ.trans (H σ)) ?_
  calc
    _ ≤ Real.exp A := Real.exp_le_exp.mpr (sub_le_self _ (by positivity))
    _ < _ := by
      rw [← mul_one (A:ℝ),Real.exp_nat_mul]
      exact pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_three]) (Real.exp_pos _).le ha.ne'



lemma bright_rows (hn : (10:ℝ) ≤ N)
    {A : ℕ} (ha : 0 < A) {u : ℂ} (hu : Dimmer N u)
    {ι : Type*} [Finite ι] (row : ι → ℂ⟦X⟧) (hr : Function.Injective row)
    (L : Subfield ℂ) [NumberField L]
    (hl : ∀ i m, coeff m (rescale u (row i)) ∈ L)
    (hi : ∀ i m, IsIntegral ℤ (coeff m (rescale u (row i))))
    (hg : ∀ i j σ, Glow N (tint σ (row i - row j)) A) :
    Nat.card ι ≤ 2 ^ (2*A * Module.finrank ℚ L * (A*N^5)) := by
  let C := 2 ^ (2*A)
  have hc : C ≠ 0 := NeZero.ne _
  choose code hcode using fun i (m : Fin (A*N^5)) =>
    spells_exists (m:=C) (hl i m) (hi i m)
  have : Finite (Alphabet L C) := Nat.finite_of_card_ne_zero (by
    rw [card_Alphabet]
    exact pow_ne_zero _ hc)
  rw [pow_mul,pow_mul _ (2*A),← card_Alphabet,← Nat.card_fin (A*N^5),← Nat.card_fun]
  refine Nat.card_le_card_of_injective code ?_
  intro i j e
  apply hr
  exact sub_eq_zero.mp (same_black hn ha hu (hg i j)
    (fun m => by rw [map_sub,map_sub]; exact (hi i m).sub (hi j m))
    (fun m hm => by
      rw [map_sub,map_sub]
      exact spells_div (hcode i ⟨m,hm⟩) (by rw [e]; exact hcode _ _) hc))

end OAI.NumberTheory.RankCircuits.XL.GK
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.GK.Amplify -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Analytic Analytic.FieldChart
open scoped LaurentSeries PowerSeries
open PowerSeries hiding X

structure Lamp (L : Subfield ℂ) (N : ℕ) [NeZero N] (D : ℂ⟦X⟧) : Prop where
  ne : D ≠ 0
  zero : constantCoeff D = 0
  ink_mem : D ∈ ink L.toSubring
  integral : ∀ i, IsIntegral ℤ (coeff i D)
  expands : ∃ x, qxp x = puff N D
  glow (σ) : Glow N (tint σ D) ((N:ℝ)^6)

def Seen (L : Subfield ℂ) (N : ℕ) [NeZero N] {p : Primes} (w : V p) : Prop :=
  ∃ G, Fine L N w G ∧ ∀ σ, ∃ A, Glow N (tint σ G) A

section
variable {ι : Type*} [Fintype ι] {k : ℕ}

private def band (B : ι × Fin k → ℂ⟦X⟧) (r : ι × Fin k → Fin (2^k)) : ℂ⟦X⟧ :=
  ∑ i, (r i).val * B i

private lemma band_sub (B : ι × Fin k → ℂ⟦X⟧) (r s : ι × Fin k → Fin (2^k)) :
    band B r - band B s =
    ∑ i, (((r i).val:ℤ)-(s i).val:ℤ) * B i := by
  simp only [band,Int.cast_sub,Int.cast_natCast,sub_mul,Finset.sum_sub_distrib]

private def fly (D : ℂ⟦X⟧) (G : ι → ℂ⟦X⟧) (i : ι × Fin k) := D^i.2.val * G i.1

variable {N : ℕ} {D : ℂ⟦X⟧} {G : ι → ℂ⟦X⟧}

private lemma band_ink (R : Subring ℂ) (u : ℂ)
    (hD : rescale u D ∈ ink R) (hG : ∀ i, rescale u (G i) ∈ ink R)
    (r : ι × Fin k → Fin (2^k)) :
    rescale u (band (fly D G) r) ∈ ink R := by
  simp only [band,fly,map_sum,map_mul,map_natCast,map_pow]
  exact sum_mem (fun _ _ => mul_mem (natCast_mem ..) (mul_mem (pow_mem hD _) (hG _)))

private lemma band_glow (hn : (10:ℝ) ≤ N) (hk : Fintype.card ι ≤ k)
    (σ : Gal(ℂ/ℚ)) (hD : Glow N (tint σ D) ((N:ℝ)^6))
    (hG : ∀ i, Glow N (tint σ (G i)) k)
    (r s : ι × Fin k → Fin (2^k)) :
    Glow N (tint σ (band (fly D G) r - band (fly D G) s)) (k*(N:ℝ)^7) := by
  rw [band_sub,map_sum]
  refine (Glow.sum (B:=(k:ℝ)+k) (A:=k+(k*(N:ℝ)^6+k)) ?_ ?_).mono ?_
  · intro i
    rw [fly,map_mul,map_mul,map_pow,map_intCast]
    apply (Glow.intCast _).mul
    · exact ((hD.pow _).mono (by gcongr; exact i.2.isLt.le)).mul (hG _)
    · have b : |((r i).val:ℤ)-(s i).val| ≤ ((2^k:ℕ):ℤ) := by rw [abs_le]; omega
      refine le_trans (show _ ≤ (2:ℝ)^k by exact_mod_cast b) ?_
      rw [← mul_one (k:ℝ),Real.exp_nat_mul]
      gcongr
      linarith [Real.add_one_le_exp 1]
  · rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Real.exp_add]
    have : (k:ℝ) ≤ Real.exp k := by linarith [Real.add_one_le_exp k]
    gcongr
    exact le_trans (by exact_mod_cast hk) this
  · have : (N:ℝ)^6 + 4 ≤ (N:ℝ)^7 := by
      have := one_le_pow₀ (by linarith : (1:ℝ) ≤ N) (n:=6)
      nlinarith
    apply le_trans _ (mul_le_mul_of_nonneg_left this (by positivity))
    exact le_of_eq (by ring)
end

open Filter



lemma amplified [Canvas] {N : ℕ} [NeZero N] {p : Primes}
    (hn : 10 ≤ N) (hp : p.val ≤ N)
    {L : Subfield ℂ} [NumberField L] (hl : HasRoots L N)
    (d : ∃ D, Lamp L N D)
    {ι : Type*} [Finite ι] (w : ι → V p) (hw : Function.Injective w)
    (h : ∀ i, Seen L N (w i))
    (hz : ∀ i, Hidden N (N^10) (w i)) :
    Nat.card ι ≤ 2 * N^29 * dim L := by
  cases nonempty_fintype ι
  obtain ⟨D,hD⟩ := d
  choose G hG hm using h
  have hv : ∀ᶠ k : ℕ in atTop, ∀ i σ, Glow N (tint σ (G i)) k := by
    refine eventually_all.mpr fun i => uniform_tint
      (P:=fun (k : ℕ) g => Glow N g k) (L:=L) (mem_ink.mp (hG i).ink_mem) fun σ => ?_
    obtain ⟨A,hA⟩ := hm i σ
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop A)] with k hk
    exact hA.mono hk
  obtain ⟨k,gl,kc,kp⟩ := (hv.and ((eventually_ge_atTop (Fintype.card ι)).and
    (eventually_gt_atTop 0))).exists
  have np : 0 < N ^ 10 := NeZero.pos _
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq ((p.val:ℂ)^2) np
  obtain ⟨E,hE,hle,hue,ed⟩ := adjoin_root L np.ne' (x:=u)
    (by rw [hu]; exact pow_mem (natCast_mem ..) _)
  have hi : IsIntegral ℤ u := IsIntegral.of_pow np
    (by rw [hu]; exact (isIntegral_natCast _).pow _)
  have nr : (10:ℝ) ≤ N := by exact_mod_cast hn
  have b := bright_rows nr (A:=k*N^7) (mul_pos kp (NeZero.pos _)) (dimmer_of nr hp hu)
    (band (k:=k) (fly D G)) (by
      intro r s e
      rw [← sub_eq_zero,band_sub] at e
      funext i
      have z := separate_columns w hw G (fun i => (hG i).mark)
        hD.ne hD.zero hD.expands k _ e i
      exact Fin.ext (by exact_mod_cast sub_eq_zero.mp z))
    E
    (fun r => mem_ink.mp (band_ink E.toSubring u
      (ink_rescale hue (ink_mono hle hD.ink_mem))
      (fun i => ink_rescale hue (ink_mono hle (hG i).ink_mem)) r))
    (fun r => mem_ink.mp (band_ink (integralClosure ℤ ℂ).toSubring u
      (ink_rescale hi (mem_ink.mpr hD.integral))
      (fun i => mem_ink.mpr ((hG i).integral_scaled (by omega) hl np (hz i) hu)) r))
    (fun r s σ => by
      rw [Nat.cast_mul,Nat.cast_pow]
      exact band_glow nr kc σ (hD.glow σ) (fun i => gl i σ) r s)
  rw [Nat.card_fun,Nat.card_prod,Nat.card_fin,Nat.card_fin,
    ← pow_mul,pow_le_pow_iff_right₀ (by decide : (1:ℕ)<2)] at b
  apply le_of_mul_le_mul_left _ (pow_pos kp 2)
  calc
    _ = k * (Nat.card ι * k) := by ring
    _ ≤ 2 * (k * N ^ 7) * (dim L * N ^ 10) * (k * N ^ 7 * N ^ 5) := by
        refine b.trans ?_
        gcongr
    _ = _ := by ring

end OAI.NumberTheory.RankCircuits.XL.GK
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.GK.Tack -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Analytic Analytic.FieldChart
open scoped LaurentSeries PowerSeries
open PowerSeries hiding X

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable {L : Subfield ℂ} [NumberField L] {x : X} {N : ℕ} [NeZero N]
variable [Weighted]

lemma primitive_denominator (hx : Light x) (hb : x ∈ based L) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ r, IsIntegral ℤ (d*((qxp x).coeff r)) := by
  classical
  obtain ⟨s,hs,h⟩ := hx.coeff_fin
  let f (z : ↥s) : L := ⟨z.val, by
    obtain ⟨i,e⟩ := hs z.property
    rw [← e]; exact mem_based.mp hb _⟩
  obtain ⟨d,hd,he⟩ := exists_integral_multiples ℤ ℚ (s.attach.image f)
  refine ⟨d,hd,fun r => ?_⟩
  specialize h r
  generalize (qxp x).coeff r = z at *
  induction h using Submodule.span_induction with
  | zero => rw [mul_zero]; exact isIntegral_zero
  | add _ _ _ _ hx hy => rw [mul_add]; exact hx.add hy
  | smul _ _ _ hx => rw [zsmul_eq_mul,mul_left_comm]; exact (isIntegral_intCast _).mul hx
  | mem y hy =>
    have b := (he (f ⟨y,hy⟩) (Finset.mem_image_of_mem _ (by simp))).map L.subtype.toIntAlgHom
    rwa [zsmul_eq_mul,map_mul,map_intCast] at b

private lemma thin (hx : x ∈ fiber N L) (hl : Light x) (q : Primes) :
    qxp x ∈ Subfield.closure (port N (stock L q)).range := by
  obtain ⟨d,hd,h⟩ := primitive_denominator hl hx.2
  obtain ⟨s,e⟩ := reads hx.1
  have hp : C (d:ℂ) * s.powerSeriesPart ∈ ink (stock L q) := by
    refine mem_ink.mpr fun i => ?_
    rw [coeff_C_mul,LaurentSeries.powerSeriesPart_coeff,← e.coeff]
    exact mem_stock.mpr
      ⟨mul_mem (intCast_mem ..) (mem_based.mp hx.2 _), atP_of (h _)⟩
  rw [e, ← s.single_order_mul_powerSeriesPart, map_mul]
  apply mul_mem
  · rw [RatFunc.single_zpow,map_zpow₀]
    apply zpow_mem
    refine Subfield.subset_closure ⟨PowerSeries.X,?_⟩
    rw [port,RingHom.comp_apply,map_X,puff_apply,coe_X]
  · have ne' : (d:Series) ≠ 0 := by
      rw [← map_intCast (HahnSeries.C (Γ:=ℚ) (R:=ℂ)),map_ne_zero]
      exact_mod_cast hd
    rw [← puff_apply, ← mul_div_cancel_left₀ (puff N _) ne']
    obtain ⟨a,ha⟩ := hp
    refine div_mem (Subfield.subset_closure ⟨a,?_⟩) (intCast_mem ..)
    rw [port, RingHom.comp_apply,ha,map_intCast,map_mul,map_intCast]

theorem tack : Canvas where
  horizontal {N} hn _ _ hL v h _ f hf := by
    have : NeZero N := ⟨by omega⟩
    exact hf.val_ring hL v h f
  frac _ _ _ _ q _ hx := by
    obtain ⟨a,ha,b,hb,la,lb,_,rfl⟩ := fiber_light hx
    rw [map_div₀]
    have h := div_mem (thin ha la q) (thin hb lb q)
    rw [Subfield.mem_closure_iff,Subring.closure_eq] at h
    obtain ⟨_,⟨A,rfl⟩,_,⟨B,rfl⟩,e⟩ := h
    rw [← e]
    by_cases zero : B = 0
    · rw [zero,map_zero,div_zero]
      exact ⟨0,1,one_ne_zero,by rw [zero_mul,map_zero]⟩
    exact ⟨A,B,zero,div_mul_cancel₀ _ ((map_ne_zero_iff _ port_inj).mpr zero)⟩

end OAI.NumberTheory.RankCircuits.XL.GK
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.GK.Wick -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Analytic Analytic.FieldChart
open scoped LaurentSeries PowerSeries
open PowerSeries hiding X

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve Filter

variable {x : X} {N : ℕ} [NeZero N]

lemma puff_exists (hx : x ∈ full N) (hf : far x ≤ 1) :
    ∃ P, qxp x = puff N P := by
  obtain ⟨s,hs⟩ := reads hx
  have ho : LaurentSeries.HasOrder s 0 := hs.far_le_one.mp hf
  refine ⟨mk fun i => s.coeff i, ?_⟩
  rw [hs,puff_apply]
  congr 1
  ext i
  by_cases h : i < 0
  · rw [ho.coeff_eq_zero h, (LaurentSeries.hasOrder_coe _).coeff_eq_zero h]
  · lift i to ℕ using le_of_not_gt h
    rw [LaurentSeries.coeff_coe_powerSeries,coeff_mk]

lemma puff_zero (hf : far x < 1) {P} (hp : qxp x = puff N P) : constantCoeff P = 0 := by
  rw [far_def,← mag_zero,mag_strictAnti.lt_iff_gt] at hf
  rw [← coeff_zero_eq_constantCoeff_apply, ← puff_coeff (N:=N), ← hp,
    Nat.cast_zero, zero_div]
  exact HahnSeries.coeff_eq_zero_of_lt_orderTop hf

lemma wick_ink {K : Subfield ℂ} (hk : x ∈ based K) {P} (hp : qxp x = puff N P) :
    P ∈ ink K.toSubring := by
  refine mem_ink.mpr fun i => ?_
  rw [← puff_coeff (N:=N), ← hp]
  exact mem_based.mp hk _

open CongruenceSubgroup in
omit [NeZero N] in
lemma skew_gamma : skew N ∈ Γ(N) := by
  rw [Gamma_mem]
  simp [skew]

open UpperHalfPlane in
lemma wick_glow (hl : Light x) (hx : x ∈ full N) {P} (hp : qxp x = puff N P)
    {A : ℝ} (h : ∀ τ : ℍ, τ.im = 1/N^5 → ‖face x τ‖ ≤ Real.exp A) :
    Glow N P A := by
  have w := hl.weak hx
  refine ⟨face x,?_,fun τ => ?_,h⟩
  · intro τ
    have e := w.hasSum τ
    rwa [(hl.read hx).unique hp] at e
  · rw [← slash_weight_zero (face x),w.fixed _ skew_gamma]

variable [Weighted]

lemma puff_tint (σ : Gal(ℂ/ℚ)) {P} (hp : qxp x = puff N P) :
    qxp (diagAct σ x) = puff N (tint σ P) := by
  ext i; rw [diagAct_coeff,hp,puff_map]; rfl

def Glint (b : ℕ) [NeZero b] (K : Subfield ℂ) : Prop :=
  ∃ x, Light x ∧ x ∈ fiber b K ∧ x ≠ 0 ∧ far x < 1 ∧
    ∀ i, IsIntegral ℤ ((qxp x).coeff i)

lemma glint_exists {K : Subfield ℂ} [NumberField K]
    (hl : Light x) (hx : x ∈ fiber N K) (hn : x ≠ 0) (hf : far x < 1) :
    Glint N K := by
  obtain ⟨d,hd,hi⟩ := primitive_denominator hl hx.2
  have dc : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  refine ⟨constX d * x,(Light.const _).mul hl,mul_mem
    (constX_mem_fiber.mpr (intCast_mem ..)) hx,
    mul_ne_zero ((map_ne_zero _).mpr dc) hn, by rw [map_mul,far_const dc,one_mul]; exact hf, ?_⟩
  intro i
  rw [map_mul,qxp_constX,HahnSeries.C_apply,HahnSeries.coeff_single_mul,sub_zero]
  exact hi i

lemma glint_lamp {K : Subfield ℂ} [NumberField K] {b : ℕ} [NeZero b]
    (h : Glint b K) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], b ∣ N → ∀ L : Subfield ℂ, K ≤ L →
      ∃ D, Lamp L N D := by
  obtain ⟨x,hl,hx,hn,hf,hi⟩ := h
  obtain ⟨P,hp⟩ := puff_exists hx.1 hf.le
  let H (N : ℕ) (g : ℂ⟦X⟧) : Prop :=
    ∀ [NeZero N], b ∣ N → ∀ D, puff b g = puff N D → Glow N D ((N:ℝ)^6)
  have hu : ∀ᶠ N : ℕ in atTop, ∀ σ, H N (tint σ P) := by
    refine uniform_tint (L:=K) (mem_ink.mp (wick_ink hx.2 hp)) fun σ => ?_
    have hs := diagAct_full hx.1 σ
    have ls := hl.diagonal σ
    filter_upwards [shade (ls.weak hs)] with N hN
    intro _ hd D e
    exact wick_glow ls (full_mono hd hs) ((puff_tint σ hp).trans e) hN
  filter_upwards [hu] with N hN _ hd L hL
  obtain ⟨D,e⟩ := puff_exists (full_mono hd hx.1) hf.le
  refine ⟨D,?_,puff_zero hf e,wick_ink (based_mono hL hx.2) e,
    fun i => ?_, ⟨x,e⟩, fun σ => hN σ hd _ ((puff_tint σ hp).symm.trans (puff_tint σ e))⟩
  · rintro rfl; exact (map_ne_zero qxp).mpr hn (by rw [e,map_zero])
  · rw [← puff_coeff (N:=N), ← e]; exact hi _

end OAI.NumberTheory.RankCircuits.XL.GK
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.GK.Kindle -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Analytic Analytic.FieldChart
open scoped LaurentSeries PowerSeries
open PowerSeries hiding X

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

variable {p : Primes} {N : ℕ} [NeZero N] {L : Subfield ℂ}
variable {x : X}


private lemma adjust {F G : Series} (hg : G ≠ 0) (e : F^p.val = G^p.val) :
    ∃ c : ℂ, F = HahnSeries.C c * G := by
  have h : (F/G)^p.val = 1 := by rw [div_pow,e,div_self (pow_ne_zero _ hg)]
  obtain ⟨i,_,hi⟩ := ((Complex.isPrimitiveRoot_exp p.val p.prop.ne_zero).map_of_injective
    (HahnSeries.C (Γ:=ℚ) (R:=ℂ)).injective).eq_pow_of_pow_eq_one h
  rw [← map_pow] at hi
  exact ⟨_, (div_eq_iff hg).mp hi.symm⟩

private lemma hue {Y : ℂ⟦X⟧} (hx : x ≠ 0) (e : qxp x = (puff N Y)^p.val)
    (hb : x ∈ based L) (hl : HasRoots L p.val)
    {a : ℂ} (ha : a ∈ L) (hs : shine x = a^p.val) :
    Y ∈ ink L.toSubring := by
  have hy : puff N Y ≠ 0 := by
    intro h
    rw [h,zero_pow p.prop.ne_zero] at e
    exact (map_ne_zero qxp).mpr hx e
  let c := (puff N Y).leadingCoeff
  have lc (n : ℕ) : ((puff N Y)^n).leadingCoeff = c^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,HahnSeries.leadingCoeff_mul,ih,pow_succ]
  rw [shine_apply,e,lc] at hs
  have cn : c ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hy
  have an : a ≠ 0 := fun z => pow_ne_zero p.val cn (by rw [hs,z,zero_pow p.prop.ne_zero])

  have hc : c ∈ L := by
    have b := hl (c/a) (by rw [div_pow,hs,div_self (pow_ne_zero _ an)])
    exact (div_mul_cancel₀ c an) ▸ mul_mem b ha
  refine mem_ink.mpr fun i => ?_
  suffices ∀ σ : Gal(ℂ/L), σ (coeff i Y) = coeff i Y by
    obtain ⟨z,hz⟩ := North.of_gal_fixed L this
    rw [← hz]; exact z.property
  intro σ
  let f := σ.toRingEquiv.toRingHom
  have fix (z) (hz : z ∈ L) : f z = z := σ.commutes ⟨z,hz⟩
  have pow : (puff N (PowerSeries.map f Y))^p.val = (puff N Y)^p.val := by
    ext r
    rw [← map_pow, ← map_pow,puff_map,map_pow,← e,fix _ (mem_based.mp hb r)]
  obtain ⟨b,eq⟩ := adjust hy pow
  have cb : c = b*c := by
    have cc : c = (puff N Y).coeff (puff N Y).order := HahnSeries.leadingCoeff_eq
    calc
      _ = (puff N (PowerSeries.map f Y)).coeff (puff N Y).order := by
        rw [puff_map, ← cc,fix _ hc]
      _ = _ := by rw [eq,HahnSeries.C_apply,HahnSeries.coeff_single_mul,sub_zero,← cc]
  have : b = 1 := mul_right_cancel₀ cn (cb.symm.trans (one_mul _).symm)
  rw [this,map_one,one_mul] at eq
  change f _ = _
  rw [← coeff_map, puff_inj eq]


variable [Candles]

private lemma peel (hn : 3 ≤ N)
    (hx : Horiz (full N) p.val x) (hl : Light x) (hf : far x ≤ 1) :
    ∃ Y, qxp x = (puff N Y)^p.val := by
  obtain ⟨s,_,h⟩ := Candles.root hn p.prop.ne_zero hx hl
  have ho : (s^p.val).HasOrder 0 := h.reads.far_le_one.mp hf
  have ne := h.reads.ne.mpr hx.ne
  have ns : s ≠ 0 := fun z => ne (by rw [z,zero_pow p.prop.ne_zero])
  rw [LaurentSeries.hasOrder_iff_of_ne_zero ne,HahnSeries.order_pow,nsmul_eq_mul] at ho
  have ho' : s.HasOrder 0 := (LaurentSeries.hasOrder_iff_of_ne_zero ns).mpr
    (nonneg_of_mul_nonneg_right ho (by exact_mod_cast p.prop.pos))
  let Y := mk fun i => s.coeff i
  have ey : s = (Y : ℂ⸨X⸩) := by
    ext i
    by_cases hn : i < 0
    · rw [ho'.coeff_eq_zero hn, (LaurentSeries.hasOrder_coe _).coeff_eq_zero hn]
    · lift i to ℕ using le_of_not_gt hn
      rw [LaurentSeries.coeff_coe_powerSeries,coeff_mk]
  exact ⟨Y,by rw [h.reads, ey,map_pow,puff_apply]⟩


private lemma bloom (hn : 3 ≤ N)
    (hx : Horiz (full N) p.val x) (hl : Light x) {Y}
    (e : qxp x = (puff N Y)^p.val) : ∃ A, Glow N Y A := by
  obtain ⟨s,F,h⟩ := Candles.root hn p.prop.ne_zero hx hl
  have pow : qxp x = (widen N s)^p.val := by rw [h.reads, map_pow]
  have ns : widen N s ≠ 0 := fun z =>
    (map_ne_zero qxp).mpr hx.ne (by rw [pow,z,zero_pow p.prop.ne_zero])
  obtain ⟨c,ec⟩ := adjust ns (e.symm.trans pow)
  have eq : (Y : ℂ⸨X⸩) = HahnSeries.C c * s :=
    (widen N).injective (by
      change widen N _ = widen N _
      rw [map_mul,widen_C,← puff_apply,ec])
  refine glow_exists (f:=fun τ => c * F τ) (fun τ => ?_) (fun τ => ?_)
  · rw [eq]
    exact (LaurentSeries.HasSumAt.C c).mul (h.sum τ) (q_ne _ _)
  · rw [h.skew _ skew_gamma rfl]


private structure Bud (L : Subfield ℂ) (N : ℕ) (w : V p) (x : X) : Prop where
  rep : Rep p.val w x
  horiz : Horiz (full N) p.val x
  based : x ∈ based L
  light : Light x
  shine : ∃ a ∈ L, shine x = a^p.val

variable {w : V p}

omit [Candles] [NeZero N] in
private lemma Bud.shift (h : Bud L N w x)
    {y : X} (hy : y ∈ fiber N L) (hl : Light y) (hne : y ≠ 0) :
    Bud L N w (x*y^p.val) :=
  let ⟨a,ha,e⟩ := h.shine
  ⟨h.rep.shift hne,h.horiz.mul (Horiz.nth hy.1 hne),
   mul_mem h.based (pow_mem hy.2 _),h.light.mul (hl.pow _),
   _,mul_mem ha (shine_mem hy.2),by rw [map_mul,map_pow,e,mul_pow]⟩

private lemma unfurl (hn : 3 ≤ N)
    (hl : HasRoots L N) (pd : p.val ∣ N)
    (h : Bud L N w x) (hf : far x ≤ 1)
    (hi : ∀ i, IsIntegral ℤ ((qxp x).coeff i)) :
    Seen L N w := by
  obtain ⟨Y,e⟩ := peel hn h.horiz h.light hf
  obtain ⟨a,ha,hs⟩ := h.shine
  refine ⟨Y, ⟨hue h.rep.ne e h.based (hl.of_dvd pd) ha hs,
    ?_, _, h.rep,e,h.horiz.to_fiber hn hl h.based⟩, ?_⟩
  · intro i
    rw [← puff_coeff (N:=N),map_pow,← e]
    exact hi _

  · intro σ
    refine bloom (p:=p) hn ?_ (h.light.diagonal σ) ?_
    · rw [← companion_diag]
      exact h.horiz.smul_full ⟨_,rfl⟩
    · rw [← map_pow,← map_pow]
      exact puff_tint σ (by rw [map_pow,e])

variable [NumberField L]

private lemma kindle (hn : 3 ≤ N)
    (hl : HasRoots L N) (pd : p.val ∣ N)
    (h : Bud L N w x) (hf : far x ≤ 1) :
    Seen L N w := by
  obtain ⟨d,hd,hi⟩ := primitive_denominator h.light h.based
  have dc : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  refine unfurl hn hl pd
    (h.shift (constX_mem_fiber.mpr (intCast_mem L d))
      (.const _) ((map_ne_zero _).mpr dc)) ?_ ?_
  · rwa [map_mul,map_pow,far_const dc,one_pow,mul_one]
  · intro i
    rw [mul_comm,← map_pow,map_mul,qxp_constX,HahnSeries.C_apply,
      HahnSeries.coeff_single_mul,sub_zero,← Nat.sub_add_cancel p.prop.pos,
      pow_succ,mul_assoc]
    exact ((isIntegral_intCast d).pow _).mul (hi _)


open Filter Topology

lemma seen_of_candles (hn : 3 ≤ N) (hd : 3 ∣ N)
    (hl : HasRoots L N) (pd : p.val ∣ N)
    (hw : At N w) (hk : p.val • w = 0) (ho : OverField L w) :
    Seen L N w := by
  obtain ⟨x,r,g,b,l,s⟩ := ho.rep_prime hn hw hk
  have h : Bud L N w x :=
    ⟨r,g,b,l,1,one_mem _,by rw [s,one_pow]⟩
  obtain ⟨y,ly,my,ny,fy⟩ := Candles.wick (hl.of_dvd hd)
  have mm : y ∈ fiber N L := ⟨full_mono hd my.1,my.2⟩
  have t : Tendsto (fun k : ℕ => far x * ((far y)^k)^p.val) atTop (𝓝 0) := by
    simpa [zero_pow p.prop.ne_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (far.nonneg y) fy).pow p.val).const_mul (far x)
  obtain ⟨k,hk⟩ := (t.eventually (ge_mem_nhds zero_lt_one)).exists
  exact kindle hn hl pd
    (h.shift (pow_mem mm k) (ly.pow k) (pow_ne_zero k ny))
    (by rw [map_mul,map_pow,map_pow]; exact hk)

end OAI.NumberTheory.RankCircuits.XL.GK
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.GK.Slots -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Auto North Analytic Analytic.FieldChart
open Filter Topology

variable {U : Subgroup GQ}

def Oversees (K : Subfield ℂ) (U : Subgroup GQ) : Prop :=
  ∀ σ : Gal(ℂ/ℚ), (∀ x ∈ K, σ x = x) → resC σ ∈ U

lemma Oversees.mono {K L : Subfield ℂ} (h : Oversees K U) (le : K ≤ L) : Oversees L U :=
  fun σ hσ => h σ fun _ hx => hσ _ (le hx)

lemma oversees_exists (hU : IsOpen (U : Set GQ)) :
    ∃ K : Subfield ℂ, NumberField K ∧ Oversees K U := by
  obtain ⟨E,hE,he⟩ := (krullTopology_mem_nhds_one_iff ..).mp (hU.mem_nhds (one_mem U))
  let f : QB →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ QB ℂ
  let L := E.map f
  have : FiniteDimensional ℚ L := (E.equivMap f).toLinearEquiv.finiteDimensional
  refine ⟨L.toSubfield,NumberField.of_module_finite ℚ L,
    fun σ hσ => he ((E.mem_fixingSubgroup_iff _).mpr fun x hx => arch.injective ?_)⟩
  rw [arch_resC]
  exact hσ _ ⟨x,hx,rfl⟩

lemma slot_fixed {N : ℕ} [NeZero N] {K : Subfield ℂ} (h : HasRoots K N)
    {σ : Gal(ℂ/ℚ)} (hσ : ∀ x ∈ K, σ x = x) :
    UnitHat.res N (cyclHat (resC σ)) = 1 := by
  have hz := (primitive_zeta (NeZero.ne N)).pow_eq_one
  apply Units.ext
  rw [Units.val_one,← Nat.cast_one]
  apply cyclHat_exponent
  rw [root_nat hz,pow_one]
  apply arch.injective
  rw [arch_resC]
  exact hσ _ (h _ (by rw [← map_pow,hz,map_one]))


def slot (i : GQ ⧸ U) : UnitHat := cyclHat i.out

lemma slot_exists (U : Subgroup GQ) (a : UnitHat) :
    ∃ (i : GQ ⧸ U) (σ : Gal(ℂ/ℚ)), resC σ ∈ U ∧ cyclHat (resC σ) * slot i = a := by
  obtain ⟨g,rfl⟩ := surjective_cyclHat a
  let i : GQ ⧸ U := g
  obtain ⟨σ,hσ⟩ := surjective_resC (i.out⁻¹ * g)
  refine ⟨i,σ,hσ.symm ▸ QuotientGroup.eq.mp i.out_eq,?_⟩
  rw [hσ, mul_comm, slot, ← map_mul, mul_inv_cancel_left]

end OAI.NumberTheory.RankCircuits.XL.GK
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.GK.Carry -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Analytic Analytic.FieldChart
open scoped LaurentSeries PowerSeries
open PowerSeries hiding X

variable {N M n : ℕ} [NeZero N] [NeZero M] {p : Primes} {w w' : V p} {b : ℂ}

lemma Reading.map (h : Reading N n w b) (σ : ℂ →+* ℂ) (t : X → X)
    (ht : ∀ f r, (qxp (t f)).coeff r = σ ((qxp f).coeff r))
    (hw : ∀ f, Rep p.val w f → Rep p.val w' (t f)) :
    Reading N n w' (σ b) := by
  obtain ⟨L,hL,G,hg,⟨f,hf,e⟩,fl⟩ := h
  obtain ⟨E,hE,hs⟩ := field_image L σ
  refine ⟨E,hE,PowerSeries.map σ G,ink_map σ hs hg, ⟨_,hw f hf,?_⟩,?_⟩
  · ext r
    rw [← map_pow,← map_pow,puff_map,map_pow,ht,e]
  · rw [← map_pow]
    exact fl.map σ fun x hx => mem_stock.mpr
      ⟨hs _ (mem_stock.mp hx).1,atP_map σ (mem_stock.mp hx).2⟩

lemma Reading.expand (h : Reading N n w b) (d : ℕ+) :
    Reading (N*d) (n*d) w b := by
  obtain ⟨L,hL,G,hg,⟨f,hf,e⟩,fl⟩ := h
  refine ⟨L,hL,_,ink_expand hg d.val d.pos.ne', ⟨_,hf,?_⟩, ?_⟩
  · rw [puff_expand,e]
  · rw [← map_pow]
    exact fl.expand _ _


lemma puff_phase (t : ℚ) (G : ℂ⟦X⟧) (r : ℚ) :
    (puff N (rescale (phase t N : ℂ) G)).coeff r =
      Complex.exp (2*Real.pi*Complex.I*t*r) * (puff N G).coeff r := by
  by_cases h : ∃ i : ℕ, r = i/N
  · obtain ⟨i,rfl⟩ := h
    rw [puff_coeff,puff_coeff,coeff_rescale, phase,Units.val_mk0,
      ← Complex.exp_nat_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
    congr 2
    ring
  · rw [puff_out _ h,puff_out _ h,mul_zero]

lemma Reading.line (h : Reading N n w b) {g : Auto.QG} {a t : ℚ}
    (hg : FieldChart.Line g⁻¹ a t) (d : ℕ+) (hd : a/N = (d:ℚ)/M)
    (hw : ∀ f, Rep p.val w f → Rep p.val w' (ratAct g f))
    (hz : (phase t N : ℂ)^n = 1) (hn : n ≠ 0) :
    Reading M (n*d) w' b := by
  obtain ⟨L,hL,G,hG,⟨f,hf,e⟩,fl⟩ := h
  obtain ⟨E,hE,hle,hz',_⟩ := adjoin_root L hn (x:=(phase t N : ℂ))
    (hz.symm ▸ one_mem L)
  have hz'' : (phase t N : ℂ) ∈ stock E p :=
    mem_stock.mpr ⟨hz', atP_pow hn (hz.symm ▸ one_mem _)⟩
  have he : G ∈ ink E.toSubring := ink_mono hle hG
  refine ⟨E,hE,_,ink_expand (ink_rescale hz' he) d.val d.pos.ne', ⟨_,hw f hf,?_⟩,?_⟩
  · ext r
    rw [← mul_div_cancel₀ r hg.pos.ne',
      ← map_pow, ← map_pow, ← map_pow,hg.coeff,
      puff_expand_coeff hg.pos.ne' d hd,puff_phase,map_pow,e]
  · rw [← map_pow,← map_pow]
    have f' := (fl.widen (stock_mono p hle)).rescale hz''
    rw [hz,one_mul] at f'
    exact f'.expand _ _

end OAI.NumberTheory.RankCircuits.XL.GK
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.GK.Flank -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Auto Auto.Hecke


def flank (a : UnitHat) : GA := ig (KA.diagA a)

variable {X : Type*} [AddCommGroup X] [DistribMulAction QG X]
  {s : Sect X} {N : ℕ} [NeZero N]

lemma flank_ext {t : Sect X} (hs : Fixed (Level.full N) s)
    (ht : Fixed (Level.full N) t) (h : ∀ a, s (flank a) = t (flank a)) :
    s = t :=
  (cover_comp N).ext hs ht fun _ => h _

lemma flank_res (hs : Fixed (Level.full N) s) {a b : UnitHat}
    (hab : UnitHat.res N a = UnitHat.res N b) :
    s (flank a) = s (flank b) :=
  hs.of_res (by simp [hab])

lemma flank_mul (a b : UnitHat) : flank (a*b) = flank a * flank b := by
  simp [flank]

lemma flank_hec {q : Primes} (hq : ¬ q.val ∣ N) (hs : Fixed (Level.full N) s)
    (c : Centered s) (a : UnitHat) :
    Hec q s (flank a) = step q N none • s (flank (primeHat q * a)) +
      ∑ i : Fin q.val, step q N (some i) • s (flank ((primeHat q)⁻¹ * a)) := by
  rw [flank, Sect.Hec_ig (hs.sph (Level.full_of_not_dvd hq)) hq, Fintype.sum_option]
  congr 1
  · congr 1
    let u := primeHat q
    change s (ig ((KA.diagD u)⁻¹ * KA.diagA a)) = s (ig (KA.diagA (u*a)))
    have z : ig (KA.scalar u) ∈ Subgroup.center GA :=
      (ig_mem_center _).mpr ((KA.mem_center_iff _).mpr ⟨_,rfl⟩)
    conv_lhs => rw [← c _ z]
    rw [Sect.shift_apply, Subgroup.mem_center_iff.mp z _, ← map_mul, ← mul_assoc]
    have sc : KA.diagA u * KA.diagD u = KA.scalar u :=
      funext fun _ => GL2.diagA_mul_diagD _
    rw [← sc, mul_inv_cancel_right, map_mul KA.diagA]
  · apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply hs.of_res
    
    have h : offQ q (i.val*N) = offQ q i.val * (N : ZHat) := by
      funext l
      by_cases h : l = q <;> simp [offQ,h]
    simp [stepK,stepAK,h]

end OAI.NumberTheory.RankCircuits.XL.GK
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.GK.Free -/
section
section
noncomputable section


namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Auto Auto.Hecke
open Analytic Analytic.FieldChart

variable {N n : ℕ} {p : Primes}

lemma step_line_none (q : Primes) :
    FieldChart.Line (step q N none)⁻¹ q.val 0 := by
  have hq : (q.val : ℚ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  convert line_of_upper ((step q N none)⁻¹) (by simp [GL2.inv_c]) using 1
  all_goals simp [GL2.inv_a, GL2.inv_b, GL2.inv_d, step, hq]

lemma step_line_some (q : Primes) (i : Fin q.val) :
    FieldChart.Line (step q N (some i))⁻¹ (q.val : ℚ)⁻¹ (-(i.val*N : ℚ)/q.val) := by
  have hq : (q.val : ℚ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  convert line_of_upper ((step q N (some i))⁻¹) (by simp [GL2.inv_c]) using 1
  all_goals simp [GL2.inv_a, GL2.inv_b, GL2.inv_d, step, stepA, hq, GL2.inv_c]
  ring


variable [NeZero N]

lemma step_phase (q : Primes) (i : Fin q.val) (hd : q.val ∣ n) :
    (phase (-(i.val*N : ℚ)/q.val) N : ℂ)^n = 1 := by
  obtain ⟨j,rfl⟩ := hd
  have hq : (q.val : ℂ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  rw [pow_mul,phase,Units.val_mk0,← Complex.exp_nat_mul]
  suffices Complex.exp ((q.val : ℂ) * (2*Real.pi*Complex.I*
    ((-(i.val*N:ℚ)/q.val:ℚ):ℂ)/N)) = 1 by rw [this,one_pow]
  rw [Complex.exp_eq_one_iff]
  refine ⟨-(i.val:ℤ),?_⟩
  push_cast
  have : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne _
  field_simp


lemma pass_free [Canvas] [DistribMulAction QG (V p)] [SMulCommClass QG ℤ_[p] (V p)]
    (move : ∀ (g : QG) (w : V p) (f : X), Rep p.val w f → Rep p.val (g • w) (ratAct g f))
    {s : Sect (V p)} (hs : Fixed (Level.full N) s) (c : Centered s)
    {q : Primes} (hq : ¬ q.val ∣ N) (hne : p ≠ q)
    {t : ℤ_[p]} (eig : Hec q s = t • s) (hn : 0 < n) (hd : q.val ∣ n)
    (h : ∀ a, Hidden N n (s (flank a))) (b : UnitHat) :
    Hidden N (n+1) (s (flank b)) := by
  obtain ⟨z,hz⟩ := h b
  refine hz.grow hn ?_
  let a := primeHat q * b
  have ba : (primeHat q)⁻¹ * a = b := inv_mul_cancel_left _ _
  have qq : (q.val : ℚ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  let M := N*q.val
  have left : Reading M n (Hec q s (flank a)) 0 := by
    obtain ⟨y,r⟩ := h a
    rw [eig, Sect.smul_apply,
      Primary.smul_eq_residue t (k:=1) (by rw [pow_one]; exact r.kill)]
    let k : ℕ+ := ⟨q.val, q.prop.pos⟩
    haveI : NeZero (N * (k : ℕ)) := ⟨mul_ne_zero (NeZero.ne N) q.prop.ne_zero⟩
    exact ((r.nsmul hn _).expand k).cut hn
      (lt_mul_of_one_lt_right hn q.prop.one_lt)

  have right : Reading M n (Hec q s (flank a)) (q.val*z) := by
    rw [flank_hec hq hs c, ba, show q.val*z = 0 + ∑ _ : Fin q.val, z from by simp]
    refine Reading.add ?_ (Reading.sum hn (fun i _ => ?_)) hn
    · obtain ⟨y,r⟩ := h (primeHat q * a)
      refine (r.line (step_line_none (N:=N) q) ⟨q.val^2,pow_pos q.prop.pos 2⟩ ?_
        (move _ _) (by simp [phase]) hn.ne').cut hn
        (lt_mul_of_one_lt_right hn (one_lt_pow₀ q.prop.one_lt (by decide)))
      change _ = ((q.val^2 : ℕ) : ℚ) / ((N*q.val : ℕ) : ℚ)
      push_cast
      field_simp
    · have speed : (q.val : ℚ)⁻¹ / N = ((1:ℕ+) : ℚ) / M := by simp [M]; ring
      have hz' := hz.line (step_line_some (N:=N) q i) 1 speed
        (move _ _) (step_phase q i hd) hn.ne'
      simpa using hz'
  have hq' : (q.val : ℂ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  have mem := mul_mem (atP_inv_other (Ne.symm hne)) (right.low hn left)
  rwa [← mul_div_assoc,inv_mul_cancel_left₀ hq'] at mem

end OAI.NumberTheory.RankCircuits.XL.GK
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.GK.Film -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Analytic Analytic.FieldChart
open scoped LaurentSeries PowerSeries
open PowerSeries hiding X

open Finset

def Paid (b n : ℕ) : Prop := ∀ q : Primes, q.val ∣ n → q.val < b

open Classical in
private def paid (b n m : ℕ) : Finset ℕ := (Ico n m).filter (Paid b)

private lemma paid_bound {m H : ℕ} (hm : m ≤ 2^H) (b : ℕ) :
    (paid b 1 m).card ≤ (H+1)^b := by
  classical
  let S := paid b 1 m
  have hn (n : ↥S) : n.val ≠ 0 := Nat.ne_zero_of_lt
    (mem_Ico.mp (mem_filter.mp n.property).1).1

  have flag (n : ↥S) (p : ℕ) (h : n.val.factorization p ≠ 0) : p.Prime ∧ p < b := by
    have hs := Finsupp.mem_support_iff.mpr h
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hs
    exact ⟨hs.1,(mem_filter.mp n.property).2 ⟨p,hs.1⟩ hs.2.1⟩
  let f (n : ↥S) (i : Fin b) : Fin (H+1) := ⟨n.val.factorization i.val, by
    by_cases z : n.val.factorization i.val = 0
    · simp [z]
    refine Nat.lt_succ_iff.mpr (Nat.factorization_le_of_le_pow
      ((mem_Ico.mp (mem_filter.mp n.property).1).2.le.trans (hm.trans ?_)))
    gcongr; exact (flag n _ z).1.two_le⟩
  have inj : Function.Injective f := by
    intro x y e
    refine Subtype.ext (Nat.eq_of_factorization_eq (hn x) (hn y) fun p => ?_)
    by_cases h : p < b
    · exact congrArg Fin.val (congrFun e ⟨p,h⟩)
    have z (n : ↥S) : n.val.factorization p = 0 := by
      by_contra a; exact h (flag n p a).2
    rw [z,z]
  simpa using Fintype.card_le_of_injective f inj

private lemma fiber_cost {G A : Type*} [AddGroup G] [Finite A]
    (S : Finset G) (code : S → A) {P : G → Prop}
    (h : ∀ x y : ↥S, code x = code y → P (x.val-y.val))
    {m : ℕ} (bound : ∀ T : Finset G, (∀ x ∈ T, P x) → T.card ≤ m) :
    S.card ≤ Nat.card A * m := by
  classical
  cases nonempty_fintype A
  rw [Nat.card_eq_fintype_card,← card_univ, ← smul_eq_mul,← sum_const]
  have e := sum_card_fiberwise_eq_card_filter univ univ code
  rw [filter_true_of_mem (by simp),card_univ,Fintype.card_coe] at e
  rw [← e]
  apply sum_le_sum
  intro a _
  let t := univ.filter (fun x => code x = a)
  change t.card ≤ m
  rcases t.eq_empty_or_nonempty with z | ⟨y,hy⟩
  · simp [z]
  let f : S ↪ G := ⟨fun x => x.val-y.val,
    fun _ _ e => Subtype.ext (sub_left_inj.mp e)⟩
  rw [← card_map (f:=f)]
  apply bound
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
  exact h z y ((mem_filter.mp hz).2.trans (mem_filter.mp hy).2.symm)

private lemma tuple_cost {G ι A : Type*} [Finite ι]
    (S : Finset G) (f : G → ι → A) (hinj : Set.InjOn f ↑S)
    {m : ℕ}
    (bound : ∀ i, ∀ T : Finset A, (∀ y ∈ T, ∃ x ∈ S, f x i = y) → T.card ≤ m) :
    S.card ≤ m ^ Nat.card ι := by
  classical
  cases nonempty_fintype ι
  let T (i : ι) := S.image (fun x => f x i)
  let s := Fintype.piFinset T
  have sub : S.image f ⊆ s := by
    intro _ hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact Fintype.mem_piFinset.mpr fun _ => mem_image.mpr ⟨x,hx,rfl⟩
  rw [← card_image_iff.mpr hinj]
  refine (card_le_card sub).trans ?_
  unfold s; rw [Fintype.card_piFinset,Nat.card_eq_fintype_card,← card_univ, ← prod_const]
  exact Finset.prod_le_prod fun i _ => bound i _ fun _ hy => mem_image.mp hy

private def Costs {G : Type*} (P : G → Prop) (m : ℕ) : Prop :=
  ∀ S : Finset G, (∀ x ∈ S, P x) → S.card ≤ m

private lemma reel {G : Type*} {P : ℕ → G → Prop} {M H : ℕ} (b : ℕ)
    (hm : 0 < M) (hm' : M ≤ 2^H)
    {tail : ℕ} (ht : Costs (P M) tail)
    (free : ∀ n : ℕ, 0 < n → ∀ q : Primes, b ≤ q.val → q.val ∣ n →
      ∀ x, P n x → P (n+1) x)
    {price : ℕ} (hp : 0 < price)
    (step : ∀ n : ℕ, 0 < n → ∀ c, Costs (P (n+1)) c → Costs (P n) (price*c)) :
    Costs (P 1) (price ^ ((H+1)^b) * tail) := by
  classical
  have aux (n) (hn : n ≤ M) (npos : 0 < n) :
      Costs (P n) (price ^ (paid b n M).card * tail) := by
    induction hn using Nat.decreasingInduction with
    | self => simpa [paid]
    | of_succ n hn ih =>
      specialize ih (by omega)
      have e : Ico n M = insert n (Ico (n+1) M) := by
        ext x; simp; omega
      unfold paid
      rw [e,filter_insert]
      split
      · rw [card_insert_of_notMem (by simp),pow_succ',mul_assoc]
        exact step n npos _ ih
      · rename_i h
        unfold Paid at h
        push Not at h
        obtain ⟨q,hq,hb⟩ := h
        exact fun S hs => ih S (fun x hx => free n npos q hb hq x (hs x hx))
  intro S hs
  refine (aux 1 hm (by decide) S hs).trans ?_
  gcongr
  exact paid_bound hm' b

lemma film [Canvas] {p : Primes} {N : ℕ} [NeZero N] (hn : 10 ≤ N) (hp : p.val ≤ N)
    {L : Subfield ℂ} [NumberField L] (hl : HasRoots L N)
    (d : ∃ D, Lamp L N D)
    {G ι : Type*} [AddGroup G] [Finite ι]
    (P : G → Prop) (w : G → ι → V p)
    (sub : ∀ x y, P x → P y → P (x-y))
    (ws : ∀ x y i, w (x-y) i = w x i - w y i)
    (inj : ∀ x y, P x → P y → (∀ i, w x i = w y i) → x = y)
    (seen : ∀ x, P x → ∀ i, Seen L N (w x i))
    (b : ℕ)
    (free : ∀ n : ℕ, 0 < n → ∀ q : Primes, b ≤ q.val → q.val ∣ n →
      ∀ x, P x → (∀ i, Hidden N n (w x i)) → ∀ i, Hidden N (n+1) (w x i))
    {H : ℕ} (hh : N^10 ≤ 2^H)
    (S : Finset G) (hs : ∀ x ∈ S, P x) :
    S.card ≤ p.val ^ ((dim L * (H+1)^b + (1+N*29+dim L))*Nat.card ι) := by
  have pc := p.prop.two_le
  let Q (n) (x) := P x ∧ ∀ i, Hidden N n (w x i)
  let tail := p.val ^ (1+N*29+dim L)
  have t : 2*N^29*dim L ≤ tail := by
    rw [show tail = _ from pow_add .., pow_add,pow_one,pow_mul]
    have h (n : ℕ) : n ≤ p.val ^ n := (Nat.lt_pow_self pc).le
    gcongr
    all_goals exact h _
  have ht : Costs (Q (N^10)) (tail ^ Nat.card ι) := by
    intro T hT
    refine tuple_cost T w (fun x hx y hy h =>
      inj x y (hT x hx).1 (hT y hy).1 (congrFun h)) ?_
    intro i U hU
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine (amplified hn hp hl d (Subtype.val : U → V p)
      Subtype.val_injective ?_ ?_).trans t
    · rintro ⟨y,hy⟩
      obtain ⟨x,hx,rfl⟩ := hU y hy
      exact seen x (hT x hx).1 i
    · rintro ⟨y,hy⟩
      obtain ⟨x,hx,rfl⟩ := hU y hy
      exact (hT x hx).2 i
  rw [add_mul,mul_right_comm (dim L),pow_add,pow_mul _ _ ((H+1)^b),
    pow_mul _ (1+N*29+dim L)]
  refine reel b (NeZero.pos _) hh ht (fun n nn q hq dn x hx =>
    ⟨hx.1, free n nn q hq dn x hx.1 hx.2⟩)
    (pow_pos p.prop.pos _) ?_ S (fun x hx => ⟨hs x hx, fun i =>
      let ⟨_,fine,_⟩ := seen x (hs x hx) i
      fine.start (by omega) hl⟩)
  intro n nn c hc T hT
  choose r read code spells using fun (x : ↥T) i =>
    let ⟨_,fine,_⟩ := seen x (hT x x.property).1 i
    fine.digit (by omega) hl nn ((hT x x.property).2 i)

  have : Finite (Alphabet L p.val) := Nat.finite_of_card_ne_zero (by
    rw [card_Alphabet]; exact pow_ne_zero _ p.prop.ne_zero)
  rw [pow_mul,dim,← card_Alphabet, ← Nat.card_fun]
  refine fiber_cost T code (fun x y e =>
    ⟨sub _ _ (hT _ x.property).1 (hT _ y.property).1, ?_⟩) hc
  intro i
  rw [ws]
  exact (read x i).grow_sub (read y i) nn
    (spellsNear_close (spells x i) (by rw [e]; exact spells _ _))


lemma envelope_cash (p : Primes) (B k b slots : ℕ) :
    ∃ C : ℕ, ∀ r N d : ℕ, N ≤ B*p.val^r → d ≤ k*N → ∃ H : ℕ, N^10 ≤ 2^H ∧
      (d * (H+1)^b + (1+N*29+d))*slots ≤ C*p.val^r*(r+1)^C := by
  let h := (B+p.val)*10+1
  let C := (k*B*h^b + (1+B*29+k*B))*slots
  refine ⟨max C b, fun r N d hn hd => ?_⟩
  let H := (B+p.val*r)*10
  have hl : H+1 ≤ h*(r+1) := by dsimp [h,H]; nlinarith
  have op : 1 ≤ p.val^r := pow_pos p.prop.pos r
  have or : 0 < (r+1)^b := by positivity
  refine ⟨H, ?_, ?_⟩
  · dsimp [H]
    rw [pow_mul,pow_add,pow_mul]
    gcongr
    refine hn.trans ?_
    gcongr <;> exact (Nat.lt_pow_self (by decide)).le
  · have kd : d ≤ k*(B*p.val^r) := hd.trans (Nat.mul_le_mul_left _ hn)
    calc
      _ ≤ ((k*(B*p.val^r)) * (h*(r+1))^b + (p.val^r+B*p.val^r*29+
        k*(B*p.val^r))*((r+1)^b))*slots := by
          gcongr
          apply le_trans _ (Nat.le_mul_of_pos_right _ or)
          gcongr
      _ = C*p.val^r*(r+1)^b := by unfold C; rw [mul_pow h]; ring
      _ ≤ _ := by gcongr <;> simp

end OAI.NumberTheory.RankCircuits.XL.GK
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.GK.Exposure -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Auto Analytic Analytic.FieldChart North

variable {p : Primes} {U : Subgroup GQ} {N N' b n : ℕ}
    {t : Primes → ℤ_[p]} {s s' : Sect (V p)}

namespace Admissible


lemma sub (h : Admissible U N b t s) (h' : Admissible U N b t s') :
    Admissible U N b t (s-s') where
  kill := by rw [smul_sub,h.kill,h'.kill,sub_zero]
  centered := h.centered.sub h'.centered
  fixed := h.fixed.sub h'.fixed
  galois σ m := by rw [smul_sub,h.galois σ m,h'.galois σ m]
  stage k := (h.stage k).sub (h'.stage k)
  eigen q g d := by rw [Hec_sub,h.eigen q g d,h'.eigen q g d,smul_sub]

lemma enlarge (h : Admissible U N b t s) (z : N' ≠ 0) (d : N ∣ N') :
    Admissible U N' b t s where
  kill := h.kill
  centered := h.centered
  fixed := h.fixed.mono (Level.full_anti z d)
  galois := h.galois
  stage k := (h.stage k).mono d
  eigen q g qn := h.eigen q g fun qd => qn (qd.trans d)

section
variable [Globe]

lemma move (h : Admissible U N b t s)
    (σ : GQ) (m : σ ∈ U) (a : UnitHat) :
    Duo.diag cyclHat σ • s (flank a) = s (flank (cyclHat σ * a)) := by
  rw [flank_mul, ← sect_action]
  exact congrArg (fun v : Sect (V p) => v _) (h.galois σ m)

variable [NeZero N]

lemma unique (h : Admissible U N b t s) (h' : Admissible U N b t s')
    (eq : ∀ i : GQ ⧸ U, s (flank (slot i)) = s' (flank (slot i))) :
    s = s' := by
  refine flank_ext h.fixed h'.fixed fun a => ?_

  obtain ⟨i,σ,m,rfl⟩ := slot_exists U a
  rw [← h.move _ m, ← h'.move _ m,eq]

lemma hidden (h : Admissible U N b t s)
    (hz : ∀ i : GQ ⧸ U, Hidden N n (s (flank (slot i)))) (a : UnitHat) :
    Hidden N n (s (flank a)) := by
  obtain ⟨i,σ,m,rfl⟩ := slot_exists U a
  rw [← h.move _ m]
  obtain ⟨_,r⟩ := hz i
  refine (r.map σ.toRingEquiv.toRingHom (diagAct σ)
    (fun _ _ => diagAct_coeff ..) ?_).hidden
  intro x hx
  rw [← cxCV_diag, ← companion_diag]
  exact hx.smul _

lemma propagate (h : Admissible U N b t s)
    (pd : p.val ∣ N) (hn : 0 < n) (q : Primes) (g : b < q.val)
    (qn : ¬ q.val ∣ N) (qd : q.val ∣ n)
    (hz : ∀ i : GQ ⧸ U, Hidden N n (s (flank (slot i)))) (a : UnitHat) :
    Hidden N (n+1) (s (flank a)) :=
  letI := tack
  pass_free (fun g _ _ hx => by rw [← companion_rat]; exact hx.rat g)
    h.fixed h.centered qn (by rintro rfl; exact qn pd)
    (h.eigen q g qn) hn qd (h.hidden hz) a

lemma over_slot (h : Admissible U N b t s)
    {L : Subfield ℂ} (o : Oversees L U) (hl : HasRoots L N) (a : UnitHat) :
    OverField L (s (flank a)) :=
  fun σ m => (h.move _ (o σ m) a).trans
    (flank_res h.fixed (by rw [map_mul,slot_fixed hl m,one_mul]))

end

lemma seen [Candles] [NeZero N] (h : Admissible U N b t s)
    (nn : 10 ≤ N) (d : 3 ∣ N) (pd : p.val ∣ N)
    {L : Subfield ℂ} [NumberField L] (o : Oversees L U)
    (hl : HasRoots L N) (a : UnitHat) :
    Seen L N (s (flank a)) := by
  refine seen_of_candles (by omega) d hl pd (h.stage _) ?_
    (h.over_slot o hl a)
  exact DFunLike.congr_fun h.kill (flank a)

end Admissible

variable [Candles]

private lemma count_here [NeZero N]
    (nn : 10 ≤ N) (d : 3 ∣ N) (pd : p.val ∣ N)
    (hU : IsOpen (U : Set GQ))
    {L : Subfield ℂ} [NumberField L] (o : Oversees L U)
    (hl : HasRoots L N) (dl : ∃ D, Lamp L N D)
    (b' : ℕ) (bb : b < b') (good : ∀ q : Primes, b' ≤ q.val → ¬ q.val ∣ N)
    {H : ℕ} (hh : N^10 ≤ 2^H)
    (S : Finset (Sect (V p))) (hs : ∀ s ∈ S, Admissible U N b t s) :
    S.card ≤ p.val ^ ((dim L * (H+1)^b' + (1+N*29+dim L))*Nat.card (GQ ⧸ U)) :=
  letI := tack
  haveI := U.quotient_finite_of_isOpen hU
  film nn (Nat.le_of_dvd (NeZero.pos _) pd) hl dl
    (Admissible U N b t) (fun s i => s (flank (slot i)))
    (fun _ _ => Admissible.sub) (fun _ _ _ => rfl)

    (fun _ _ => Admissible.unique) (fun _ h _ => h.seen nn d pd o hl _) b'
    (fun _ hn q g qd _ h hz _ =>
      h.propagate pd hn q (bb.trans_le g) (good q g) qd hz _)
    hh S hs

theorem envelope : Envelope where
  bound p U hU B hB b := by
    obtain ⟨K₀,_,h₀⟩ := oversees_exists hU
    obtain ⟨K,_,k₀,r₃,_⟩ := adjoin_mu K₀ 3
    obtain ⟨_,l,m,xn,xf⟩ := Candles.wick r₃
    obtain ⟨R,hR⟩ := Filter.eventually_atTop.mp
      (glint_lamp (glint_exists l m xn xf))
    let A := B*3*p.val*(R+10)
    have bp := Nat.pos_of_ne_zero hB
    have rp := p.prop.pos
    have ra : R+10 ≤ A := Nat.le_mul_of_pos_left _ (by positivity)
    let b' := b + A + p.val + 1
    obtain ⟨C,hC⟩ := envelope_cash p A (dim K) b' (Nat.card (GQ ⧸ U))
    refine ⟨C,fun r t S hs => ?_⟩
    let N := A*p.val^r
    have an : A ≤ N := Nat.le_mul_of_pos_right _ (pow_pos rp r)
    have : NeZero N := ⟨by omega⟩

    have d : 3 ∣ N := by
      simp only [N,A,mul_assoc]
      exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
    have pd : p.val ∣ N := by
      exact (dvd_mul_left ..).trans ((dvd_mul_right ..).trans (dvd_mul_right ..))
    have e : B*p.val^r ∣ N :=
      mul_dvd_mul_right (((dvd_mul_right ..).trans (dvd_mul_right ..)).trans (dvd_mul_right ..)) _
    have good (q : Primes) (g : b' ≤ q.val) : ¬ q.val ∣ N := by
      intro h
      rcases q.prop.dvd_mul.mp h with a | z
      · have := Nat.le_of_dvd (by omega : 0 < A) a; omega
      · have := Nat.le_of_dvd rp (q.prop.dvd_of_dvd_pow z); omega

    obtain ⟨L,_,kl,hl,ld⟩ := adjoin_mu K N
    obtain ⟨H,hh,money⟩ := hC r N _ le_rfl ld
    exact (count_here (by omega) d pd hU (h₀.mono (k₀.trans kl)) hl
      (hR N (by omega) d L kl)
      b' (by omega) good hh S
      (fun s m => (hs s m).enlarge (NeZero.ne _) e)).trans
      (Nat.pow_le_pow_right rp money)

end OAI.NumberTheory.RankCircuits.XL.GK
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Branch -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

open Topology

variable {p q : Nat.Primes}

private def spur (g : GLoc q) := (Subgroup.zpowers g).topologicalClosure

private lemma compact (g : GLoc q) : IsCompact (spur g : Set (GLoc q)) :=
  Subgroup.isClosed_topologicalClosure _ |>.isCompact

private lemma sits (g : GLoc q) : g ∈ spur g :=
  Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers g)

private lemma close_in {g x : GLoc q} (hx : x ∈ spur g) :
    x ∈ closure (Set.range fun n : ℕ => g ^ n) := by
  rw [← closure_range_zpow_eq_pow, ← Subgroup.coe_zpowers]
  exact hx

lemma spread {P : GLoc q → Prop} {i} (hi : i ∈ inertia q)
    (hc : IsClosed {i | P i}) (h : ∀ (n : ℕ), ∀ w ∈ wild q, P (tau q ^ n * w)) :
    P i := by
  have hs : inertia q ≤ spur (tau q) ⊔ wild q := by
    refine inertia_generates q _ ?_ le_sup_right (Subgroup.mem_sup_left (sits _))
    rw [Subgroup.mul_normal]
    exact ((compact _).mul (isClosed_wild q).isCompact).isClosed
  have ht : i ∈ (↑(spur (tau q) ⊔ wild q) : Set (GLoc q)) := hs hi
  rw [Subgroup.mul_normal] at ht
  obtain ⟨x,hx,w,hw,rfl⟩ := Set.mem_mul.mp ht
  exact (hc.preimage (continuous_id.mul_const w)).closure_subset_iff.mpr
    (Set.range_subset_iff.mpr fun n => h n w hw) (close_in hx)

private lemma spur_disjoint {g : GLoc q} (hg : g ∈ spur (frob q)) (hi : g ∈ inertia q) :
    g = 1 := by
  ext x
  obtain ⟨d,hd,hx⟩ := gal_period _ (frob q) x
  let z := via q (zeta (q.val^d-1))
  have ht := tame_degree q hd
  have hz : IsPrimitiveRoot z _ := via_primitive q (level_ne_zero ht)
  obtain ⟨hp,hm⟩ := (froben_frob q).cycle hd hz
  obtain ⟨_,⟨n,rfl⟩,ex,ez⟩ := ((mem_closure_iff_frequently.mp (close_in hg)).and_eventually
    ((eventually_eval _ g x).and (eventually_eval _ g z))).exists
  dsimp only at ex ez
  rw [inertia_root q hi hz.pow_eq_one ht] at ez
  rw [← Nat.mod_add_div n d, pow_add, pow_mul, AlgEquiv.mul_apply, gal_pow_all hp] at ez
  have he : n % d = 0 := Classical.byContradiction fun h => hm _ (Nat.mod_lt _ hd) h ez
  rw [← ex, ← Nat.mod_add_div n d, he, zero_add, pow_mul, gal_pow_all hx]
  rfl


lemma projection (q : Nat.Primes) :
    ∃ f : GLoc q →* GLoc q, Continuous f ∧ f (frob q) = frob q ∧
      (∀ g ∈ inertia q, f g = 1) ∧ ∀ g, g / f g ∈ inertia q := by
  let U := spur (frob q)
  have : CompactSpace U := isCompact_iff_compactSpace.mp (compact _)
  let a := (air q).comp U.subtype
  have ac : Continuous a := (continuous_air q).comp continuous_subtype_val
  have ai : Function.Injective a := (injective_iff_map_eq_one _).mpr fun g h =>
    Subtype.ext (spur_disjoint g.2 ((air_eq_one _).mp h))
  let F : U := ⟨_, sits _⟩
  have sur := MonoidHom.range_eq_top.mp (drift_generates q a.range
    (isCompact_range ac).isClosed ⟨F, (air_eq_drift q).mpr (froben_frob q)⟩)
  let e := MulEquiv.ofBijective a ⟨ai,sur⟩
  let b := e.symm.toMonoidHom.comp (air q)
  have eq (g) : a (b g) = air q g := e.apply_symm_apply _
  refine ⟨U.subtype.comp b, continuous_subtype_val.comp ?_,
    congrArg Subtype.val (ai (show a (b _) = a F from eq _)), fun g hg => ?_, fun g => ?_⟩
  · exact (ac.isClosedEmbedding ai).isEmbedding.continuous_iff.mpr
      ((continuous_air q).congr fun g => (eq g).symm)
  · rw [MonoidHom.comp_apply, show b g = 1 from ai (by rw [eq, map_one]; exact (air_eq_one q).mpr hg),
      map_one]
  · exact (air_eq_one q).mp (by rw [map_div, ← eq g]; exact div_self' _)
end OAI.NumberTheory.RankCircuits.XL.Gal.Lode
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Eigen -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

namespace Two

variable {K : Type*} [Field K]

def t (u : Kˣ) : K := u + (u : K)⁻¹

lemma t_one : t (1 : Kˣ) = 2 := by simp [t, one_add_one_eq_two]

lemma t_eq {u v : Kˣ} : t u = t v ↔ u = v ∨ u = v⁻¹ := by
  have h : ((u:K) - v) * ((u:K) - (↑(v⁻¹):K)) = u * (t u - t v) := by
    simp [t]
    field_simp
    ring
  simpa only [mul_eq_zero, Units.ne_zero, false_or, sub_eq_zero, Units.val_inj] using
    (congrArg (· = 0) h.symm).to_iff

lemma t_two {u : Kˣ} : t u = 2 ↔ u = 1 := by rw [← t_one, t_eq, inv_one, or_self]

lemma t_mul (u v : Kˣ) : t u * t v = t (u*v) + t (u*v⁻¹) := by
  simp [t]
  ring

lemma has_t [CharZero K] [IsAlgClosed K] (x : K) : ∃ u, x = t u := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^2 - 4) (show 0 < 2 by decide)
  have h : ((x+y)/2)*((x-y)/2) = 1 := by linear_combination -hy / 4
  refine ⟨⟨_,_,h,(mul_comm ..).trans h⟩, ?_⟩
  rw [t, ← Units.val_inv_eq_inv_val]
  change x = (x+y)/2 + (x-y)/2
  ring

lemma vec {M : Mat K} (hd : M.det = 1) {u : Kˣ} (ht : M.trace = t u) :
    ∃ v, v ≠ 0 ∧ M *ᵥ v = (u : K) • v := by
  have : ((1 : K) • M - (u : K) • 1).det = 0 := by
    rw [det_pencil, hd, ht, t]
    field_simp
    ring
  obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr this
  rw [Matrix.sub_mulVec, one_smul, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hmv
  exact ⟨v, hv, hmv⟩

lemma trace_pow {M : Mat K} (hd : M.det = 1) {u : Kˣ} (ht : M.trace = t u) (n : ℕ) :
    (M^n).trace = t (u^n) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [pow_zero, pow_zero, t_one, tr_one]
  | one => rwa [pow_one, pow_one]
  | more n h i =>
    nth_rw 1 [Nat.add_comm]
    rw [pow_add, tr_step hd, ht, ← pow_succ', i, h, mul_comm, t_mul,
      ← pow_succ, pow_succ u n, mul_inv_cancel_right, add_sub_cancel_right]

lemma tame_period {M : Mat K} (hd : M.det = 1) {u : Kˣ} (ht : M.trace = t u)
    {q : ℕ} (hq : 1 ≤ q) (h : (M^q).trace = M.trace) : u^(q^2 - 1) = 1 := by
  have hu : u^(q^2) = u := by
    rw [pow_two q, pow_mul]
    rw [trace_pow hd ht, ht] at h
    rcases t_eq.mp h with e|e
    · rw [e, e]
    · rw [e, inv_pow, e, inv_inv]
  apply mul_right_cancel (b := u^1)
  rw [pow_sub_mul_pow _ (one_le_pow₀ hq), hu, pow_one, one_mul]

open scoped Classical in
lemma t_sum {u : Kˣ} {d : ℕ} (h : u^d = 1) :
    ∑ j ∈ Finset.range d, t (u^j) = if u = 1 then (d : K) * 2 else 0 := by
  split_ifs with e
  · subst u
    simp [t_one]
  · have zs {v : Kˣ} (hv : v^d = 1) (hn : v ≠ 1) :
        ∑ j ∈ Finset.range d, (v:K)^j = 0 := by
      rw [geom_sum_eq (fun hh => hn (Units.ext hh)), ← Units.val_pow_eq_pow_val, hv,
        Units.val_one, sub_self, zero_div]
    simp only [t, Units.val_pow_eq_pow_val, ← inv_pow,
      ← Units.val_inv_eq_inv_val, Finset.sum_add_distrib]
    rw [zs h e, zs (by rw [inv_pow, h, inv_one]) (by simpa using e), add_zero]

variable [CharZero K] [IsAlgClosed K]

lemma trace_tame {M : Mat K} (hd : M.det = 1) {q : ℕ} (hq : 1 ≤ q)
    (h : (M^q).trace = M.trace) (d : ℕ) : (M^(d * (q^2 - 1))).trace = 2 := by
  obtain ⟨u,ht⟩ := has_t M.trace
  rw [trace_pow hd ht, Nat.mul_comm, pow_mul, tame_period hd ht hq h, one_pow, t_one]

lemma zero_sum {M : Mat K} (hd : M.det = 1) {d : ℕ} (hp : 0 < d)
    (h : M^d = 1) (hn : M ≠ 1) :
    ∑ j ∈ Finset.range d, (M^j).trace = 0 := by
  obtain ⟨u,ht⟩ := has_t M.trace
  have hu : u^d = 1 := t_two.mp (by rw [← trace_pow hd ht, h, tr_one])
  have hnu : u ≠ 1 := fun e => hn (finite_pos hd
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hp, h⟩) (ht.trans (t_two.mpr e)))
  simp only [trace_pow hd ht]
  rw [t_sum hu, ite_eq_right hnu]

lemma selector {M N : Mat K} (hd : M.det = 1) (he : N.det = 1)
    {d : ℕ} (hp : 0 < d) (hm : (M^d).trace = 2) (hn : (N^d).trace = 2) :
    (∑ j ∈ Finset.range d, (M^j).trace * (N^j).trace) ≠ 0 ↔ M.trace = N.trace := by
  obtain ⟨u,hu⟩ := has_t M.trace
  obtain ⟨v,hv⟩ := has_t N.trace
  rw [trace_pow hd hu, t_two] at hm
  rw [trace_pow he hv, t_two] at hn
  simp only [trace_pow hd hu, trace_pow he hv, t_mul, ← inv_pow,
    ← mul_pow, Finset.sum_add_distrib]
  have h2 : (2 : K) ≠ 0 := by norm_num
  have h1 : (d : K) * 2 ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') h2
  have hs : (d : K)*2 + d*2 ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h2 h1
  rw [t_sum (by rw [mul_pow, hm, hn, one_mul]),
    t_sum (by rw [mul_pow, hm, inv_pow, hn, one_mul, inv_one]), hu, hv, t_eq]
  rw [← mul_eq_one_iff_eq_inv, ← (show u * v⁻¹ = 1 ↔ u = v by rw [mul_eq_one_iff_eq_inv, inv_inv])]
  split_ifs with e f f
  · exact iff_of_true hs (.inr e)
  · rw [add_zero]; exact iff_of_true h1 (.inr e)
  · rw [zero_add]; exact iff_of_true h1 (.inl f)
  · rw [zero_add]; exact iff_of_false (· rfl) (not_or.mpr ⟨f,e⟩)

end Two
end OAI.NumberTheory.RankCircuits.XL.Gal.Lode
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Pith -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

open Topology

variable {p q : Nat.Primes}

variable (hq : q ≠ p) {r : LRes p q} (Y : Lifting r)

lemma residual_period (r : LRes p q) {w} (hw : w ∈ wild q) :
    ∃ k : ℕ, r.rho w ^ (q.val ^ k) = 1 := by
  have h : ∀ᶠ g in 𝓝 1, r.rho g = 1 :=
    r.continuous.continuousAt.eventually (show ∀ᶠ x in 𝓝 (r.rho 1), x = 1 by simp)
  obtain ⟨k,hk⟩ := ((wild_tendsto hw).eventually h).exists
  exact ⟨k, by rw [← map_pow]; exact hk⟩

lemma tau_period (r : LRes p q) : ∃ n : ℕ, ¬ q.val ∣ n ∧ r.rho (tau q) ^ n = 1 := by
  have h : ∀ᶠ g in 𝓝 1, r.rho g = 1 :=
    r.continuous.continuousAt.eventually (show ∀ᶠ x in 𝓝 (r.rho 1), x = 1 by simp)
  obtain ⟨n,hn,e⟩ := (gentle_tau q).hit h
  exact ⟨n,hn,by rw [← map_pow]; exact e⟩

lemma residual_finite (r : LRes p q) (g) : IsOfFinOrder (r.rho g) :=
  isOfFinOrder_iff_isUnit.mpr (r.rho.toHomUnits g).isUnit

include hq

lemma not_dvd : ¬ p.val ∣ q.val :=
  fun e => hq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).mp e).symm)

lemma cyc {i} (hi : i ∈ inertia q) : locCyc p q i = 1 := cycl_unram hq.symm hi

lemma det (r : LRes p q) {i} (hi : i ∈ inertia q) : (r.rho i).det = 1 := by
  rw [r.det, cyc hq hi, Units.val_one, map_one]

lemma detY {i} (hi : i ∈ inertia q) : (Y.rho i).det = 1 := by
  rw [Y.det, cyc hq hi, Units.val_one, map_one]

open IsUltrametricDist in
lemma wild_iff {w} (hw : w ∈ wild q) : Y.rho w = 1 ↔ r.rho w = 1 := by
  refine ⟨fun e => (Y.reduction w).unique (by rw [e]; exact .one), fun e => ?_⟩
  let E (g) := Y.rho g - 1
  let X := E w
  obtain ⟨⟨i,j⟩, hmax⟩ := Finite.exists_max fun ij : Fin 2 × Fin 2 => ‖X ij.1 ij.2‖
  apply sub_eq_zero.mp
  by_cases hp : 0 < ‖X i j‖
  swap
  · exact Matrix.ext fun s t => norm_le_zero_iff.mp ((hmax (s,t)).trans (not_lt.mp hp))
  exfalso
  have h (n : ℕ) : ‖E (w^n) i j - n * X i j‖ < ‖X i j‖ := by
    induction n with
    | zero => simpa [E] using hp
    | succ n ih =>
      have he : E (w^(n+1)) = E (w^n) + X + E (w^n) * X := by
        unfold X E; rw [pow_succ, map_mul]; noncomm_ring
      rw [he, Matrix.add_apply, Matrix.add_apply, Nat.cast_succ, add_mul, one_mul,
  /- -/ add_sub_right_comm, add_sub_add_right_eq_sub]
      refine (norm_add_le_max ..).trans_lt (max_lt ih ?_)
      rw [Matrix.mul_apply]
      obtain ⟨k,_,hle⟩ := exists_norm_finsetSum_le_of_nonempty Finset.univ_nonempty
        (fun k => E (w^n) i k * X k j)
      apply hle.trans_lt
      rw [norm_mul]
      have hlt : ‖E (w^n) i k‖ < 1 := (Y.reduction (w^n) i k).close (by
        rw [map_pow, e, one_pow]; exact MatRed.one i k)
      exact (mul_le_mul_of_nonneg_left (hmax (k,j)) (norm_nonneg _)).trans_lt
        (mul_lt_of_lt_one_left hp hlt)
  have ht : Continuous fun g => ‖E g i j‖ :=
    ((Y.continuous.sub continuous_const).matrix_elem ..).norm
  have hh : ∀ᶠ g in 𝓝 1, ‖E g i j‖ < ‖X i j‖ :=
    ht.continuousAt.eventually (gt_mem_nhds (by simpa [E] using hp))
  obtain ⟨k,hk⟩ := ((wild_tendsto hw).eventually hh).exists
  have hc : ‖↑(q.val^k) * X i j‖ < ‖X i j‖ := by
    rw [← sub_sub_self (E (w^(q.val^k)) i j) (↑(q.val^k) * X i j)]
    rw [sub_eq_add_neg]
    exact (norm_add_le_max ..).trans_lt (max_lt hk (by rw [norm_neg]; exact h _))
  rw [norm_mul, Nat.cast_pow, norm_pow, norm_nat_unit p (not_dvd hq), one_pow, one_mul] at hc
  exact hc.false

lemma wild_finite {w} (hw : w ∈ wild q) : IsOfFinOrder (Y.rho w) := by
  obtain ⟨k,hk⟩ := residual_period r hw
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨q.val^k, pow_pos q.2.pos k, ?_⟩
  rw [← map_pow, wild_iff hq Y ((wild q).pow_mem hw _), map_pow, hk]

lemma wild_rigid {w} (hw : w ∈ wild q) {k : ℕ} (h : (Y.rho w - 1)^k = 0) :
    Y.rho w = 1 := by
  have d := detY hq Y (wild_le_inertia q hw)
  refine Two.finite_pos d (wild_finite hq Y hw) ?_
  have hs := congrArg Matrix.det h
  rw [Matrix.det_pow, Two.det_sub_one d, Matrix.det_zero] at hs
  exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hs)).symm

omit hq


def cut := QuotientGroup.mk' (wild q)

lemma cut_one {w : GLoc q} : cut w = 1 ↔ w ∈ wild q :=
  QuotientGroup.eq_one_iff _

lemma brings {G M : Type*} [Group G] [Monoid M] (f : G →* M) (u v : G) :
    f u = f v ↔ f (u / v) = 1 := by
  constructor
  · intro e; rw [div_eq_mul_inv, map_mul, e, ← map_mul, mul_inv_cancel, map_one]
  intro e
  exact (congrArg f (div_mul_cancel u v)).symm.trans (by rw [map_mul, e, one_mul])

def sample (r : LRes p q) : Mat (ZMod p) → wild q :=
  Function.invFun fun w : wild q => r.rho w

include hq

lemma transport {u v} (h : cut u = cut v) (e : r.rho u = r.rho v) : Y.rho u = Y.rho v := by
  have hw := cut_one.mp ((brings _ _ _).mp h)
  rwa [brings, wild_iff hq Y hw, ← brings]

lemma commutes {g} (hg : r.rho g = 1) {w} (hw : w ∈ wild q) :
    Commute (Y.rho g) (Y.rho w) := by
  unfold Commute SemiconjBy
  rw [← map_mul, ← map_mul]
  exact transport hq Y (by simp [cut_one.mpr hw]) (by simp [hg])

lemma sample_rho {w} (hw : w ∈ wild q) :
    Y.rho (sample r (r.rho w)) = Y.rho w :=
  transport hq Y (by rw [cut_one.mpr hw]; exact cut_one.mpr (Subtype.property _))
    (Function.invFun_eq (f := fun w : wild q => r.rho w) ⟨⟨w,hw⟩, rfl⟩)

lemma finite_of_tau (hf : IsOfFinOrder (Y.rho (tau q))) : Y.FinIn := by
  have he := hf.finite_powers.mul (Set.finite_range (fun a => Y.rho (sample r a)))
  rw [Lifting.FinIn]
  refine he.subset (Set.range_subset_iff.mpr fun i => spread i.2 (he.isClosed.preimage Y.continuous)
    (fun n w hw => ?_))
  rw [map_mul, map_pow]
  exact Set.mul_mem_mul ⟨n,rfl⟩ ⟨_, sample_rho hq Y hw⟩

omit hq

lemma finite_order (hf : Y.FinIn) {i} (hi : i ∈ inertia q) :
    IsOfFinOrder (Y.rho i) := by
  have : IsOfFinOrder (Y.rho.toHomUnits i) := by
    refine finite_powers.mp ((Set.Finite.preimage (Set.injOn_of_injective Units.val_injective)
      hf).subset ?_)
    rintro _ ⟨n,rfl⟩
    exact ⟨⟨i^n, (inertia q).pow_mem hi n⟩, (by simp)⟩
  obtain ⟨n,hn,e⟩ := this.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by simpa using congrArg Units.val e⟩
end OAI.NumberTheory.RankCircuits.XL.Gal.Lode
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Echoes -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

open Topology

variable {p q : Nat.Primes}

variable (hq : q ≠ p) {r : LRes p q} (Y : Lifting r)

lemma cross (q : Nat.Primes) {w} (hw : w ∈ wild q) :
    tau q * w ∈ inertia q := (inertia q).mul_mem (tau_mem q) (wild_le_inertia q hw)

lemma profile {Z : Lifting r} (e : Y.profile = Z.profile) {i} (hi : i ∈ inertia q) :
    Y.tr i = Z.tr i := congrFun e ⟨i,hi⟩

lemma two (h : Y.profile = fun _ => 2) {i} (hi : i ∈ inertia q) : Y.tr i = 2 :=
  congrFun h ⟨i,hi⟩

lemma tr_one {i} (e : Y.rho i = 1) : Y.tr i = 2 := by rw [Lifting.tr, e, Two.tr_one]

lemma tr_tail (ht : Y.Tame) (g) {w} (hw : w ∈ wild q) : Y.tr (g*w) = Y.tr g := by
  rw [Lifting.tr, map_mul, ht w hw, mul_one, Lifting.tr]

lemma tau_trace : (Y.rho (tau q)^q.val).trace = Y.tr (tau q) := by
  rw [← map_pow]
  exact (congrArg Y.tr (show tau q ^ q.val = frob q * tau q * (frob q)⁻¹ by
    rw [frob_mul_tau, mul_inv_cancel_right])).trans (Y.tr_conj ..)

include hq

lemma recurs (w) (n : ℕ) :
    Y.tr (tau q^(n+2)*w) =
      Y.tr (tau q)*Y.tr (tau q^(n+1)*w) - Y.tr (tau q^n*w) := by
  simp only [Lifting.tr, map_mul, map_pow]
  rw [Nat.add_comm n 2, pow_add, mul_assoc, Two.tr_step (detY hq Y (tau_mem q)),
    ← mul_assoc, pow_succ']

lemma two_tests (Z : Lifting r) (h : ∀ w ∈ wild q,
    Y.tr w = Z.tr w ∧ Y.tr (tau q*w) = Z.tr (tau q*w)) : Y.profile = Z.profile := by
  funext i
  refine spread i.2 (isClosed_eq Y.continuous_tr Z.continuous_tr) fun n w hw => ?_
  induction n using Nat.twoStepInduction with
  | zero => rw [pow_zero, one_mul]; exact (h w hw).1
  | one => rw [pow_one]; exact (h w hw).2
  | more n b c =>
    have he : Y.tr (tau q) = Z.tr (tau q) := by simpa using (h 1 (wild q).one_mem).2
    rw [recurs hq, he, b, c, ← recurs hq]

lemma tame (ht : r.Tame) : Y.Tame :=
  fun w hw => (wild_iff hq Y hw).mpr (ht w hw)

lemma tame_match (Z : Lifting r) (ht : r.Tame) :
    Y.profile = Z.profile ↔ Y.tr (tau q) = Z.tr (tau q) := by
  refine ⟨fun e => profile Y e (tau_mem q), fun e => ?_⟩
  have hy := tame hq Y ht
  have hz := tame hq Z ht
  exact two_tests hq Y Z fun w hw => ⟨by rw [tr_one Y (hy w hw), tr_one Z (hz w hw)],
    by rw [tr_tail Y hy _ hw, tr_tail Z hz _ hw, e]⟩

lemma eigen :
    ∃ θ : QL p, θ ^ (q.val^2 - 1) = 1 ∧ Y.tr (tau q) = θ + θ⁻¹ ∧
      ∃ v, v ≠ 0 ∧ Y.rho (tau q) *ᵥ v = θ • v := by
  obtain ⟨u,e⟩ := Two.has_t (Y.tr (tau q))
  have d := detY hq Y (tau_mem q)
  refine ⟨u, ?_, e, Two.vec d e⟩
  rw [← Units.val_pow_eq_pow_val, Two.tame_period d e q.2.pos (tau_trace Y), Units.val_one]

lemma tau_power (d : ℕ) : Y.tr (tau q ^ (d * (q.val^2 - 1))) = 2 := by
  rw [Lifting.tr, map_pow]
  exact Two.trace_tame (detY hq Y (tau_mem q)) q.2.pos (tau_trace Y) d

lemma tame_two (ht : Y.Tame) (h : Y.tr (tau q) = 2) :
    Y.profile = (fun _ => 2) ∧ Y.HasInv := by
  have d := detY hq Y (tau_mem q)
  have e := h.trans Two.t_one.symm
  constructor
  · funext i
    refine spread i.2 (isClosed_eq Y.continuous_tr continuous_const) fun n w hw => ?_
    rw [tr_tail Y ht _ hw, Lifting.tr, map_pow, Two.trace_pow d e, one_pow, Two.t_one]
  obtain ⟨v,hv,he⟩ := Two.vec d e
  rw [Units.val_one, one_smul] at he
  refine ⟨v,hv,fun _ hi => spread hi
    (isClosed_eq (Y.continuous.matrix_mulVec continuous_const) continuous_const)
    fun n w hw => ?_⟩
  rw [map_mul, ht w hw, mul_one, map_pow]
  induction n with
  | zero => rw [pow_zero, Matrix.one_mulVec]
  | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, he]

lemma tame_of_two (h : Y.profile = fun _ => 2) : Y.Tame := by
  intro w hw
  have hi := wild_le_inertia q hw
  exact Two.finite_pos (detY hq Y hi) (wild_finite hq Y hw) (two Y h hi)

lemma two_inv (h : Y.profile = fun _ => 2) : Y.HasInv :=
  (tame_two hq Y (tame_of_two hq Y h) (two Y h (tau_mem q))).2

lemma interface (hu : r.Ur) (hy : Y.Solid) {s} (hs : Y.StSign s) :
    ∃ Z : Lifting r, Z.Solid ∧ Z.Ur ∧ Z.StSign s := by
  obtain ⟨f,c,e,hf,h⟩ := projection q
  let Z : Lifting r :=
    { rho := Y.rho.comp f
      continuous := Y.continuous.comp c
      det := fun g => by
        rw [MonoidHom.comp_apply, Y.det, ← (brings _ _ _).mpr (cyc hq (h g))]
      reduction := fun g => by
        rw [(brings _ _ _).mpr (hu _ (h g))]
        exact Y.reduction _ }
  have hz : Z.Ur := by
    intro i hi
    change Y.rho (f i) = 1
    rw [hf i hi, map_one]
  exact ⟨Z, fun g => hy (f g), hz, funext (fun i => tr_one Z (hz _ i.2)),
    (congrArg Y.tr e).trans hs.2⟩
end OAI.NumberTheory.RankCircuits.XL.Gal.Lode
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Meter -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

open Topology

variable {p q : Nat.Primes}

variable (hq : q ≠ p) {r : LRes p q} (Y : Lifting r)

def last (p q : Nat.Primes) := Nat.card (Mat (ZMod p))ˣ * (q.val^2 - 1)

lemma last_pos : 0 < last p q :=
  Nat.mul_pos Nat.card_pos (Nat.sub_pos_of_lt (one_lt_pow₀ q.2.one_lt (by decide)))

lemma last_r (r : LRes p q) (g) : r.rho (g ^ last p q) = 1 := by
  have : r.rho.toHomUnits g ^ last p q = 1 := by
    rw [last, pow_mul, pow_card_eq_one', one_pow]
  rw [map_pow]; exact (Units.val_pow_eq_pow_val _ _).symm.trans (congrArg Units.val this)

include hq in
lemma last_two {i} (hi : i ∈ inertia q) : ((Y.rho i)^(last p q)).trace = 2 := by
  rw [← map_pow, ← Lifting.tr]
  refine spread hi (isClosed_eq (Y.continuous_tr.comp (continuous_pow _)) continuous_const)
    fun n w hw => ?_
  have e := transport hq Y (u := (tau q^n*w)^last p q) (v := (tau q^n)^last p q)
    (by simp [cut_one.mpr hw]) (by rw [last_r,last_r])
  rw [Function.comp_apply, Lifting.tr, e, ← Lifting.tr, ← pow_mul, last, ← mul_assoc]
  exact tau_power hq Y _

private def marked (P : Lifting r → Prop) : Prop :=
  ∃ m : FreeAlgebra ℤ_[p] (GLoc q), ∀ Z : Lifting r, FreeAlgebra.lift ℤ_[p] Z.tr m ≠ 0 ↔ P Z

private lemma both {P Q : Lifting r → Prop} (h : marked P) (k : marked Q) :
    marked (fun Z => P Z ∧ Q Z) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := k
  exact ⟨m*n,fun Z => by rw [map_mul,mul_ne_zero_iff,hm,hn]⟩

private lemma every {A : Type*} [Fintype A] {P : A → Lifting r → Prop}
    (h : ∀ a, marked (P a)) : marked (fun Z => ∀ a, P a Z) := by
  classical
  suffices ∀ s : Finset A, marked (fun Z => ∀ a ∈ s, P a Z) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a s _ ih => simpa using both (h a) ih

include hq

private lemma test (hy : Y.Solid) {i} (hi : i ∈ inertia q) :
    marked (fun Z : Lifting r => Z.tr i = Y.tr i) := by
  refine ⟨∑ j ∈ Finset.range (last p q),
    FreeAlgebra.ι ℤ_[p] (i^j) * algebraMap _ _ (unink (Y.tr (i^j))), fun Z => ?_⟩
  have hu (g) : algebraMap ℤ_[p] (QL p) (unink (Y.tr g)) = Y.tr g := (hy.tr _).eq
  simp only [map_sum, map_mul, FreeAlgebra.lift_ι_apply, AlgHom.commutes, hu]
  simp only [Lifting.tr, map_pow]
  exact Two.selector (detY hq Z hi) (detY hq Y hi) last_pos (last_two hq Z hi) (last_two hq Y hi)

lemma selector (hy : Y.Solid) :
    ∃ P : FreeAlgebra ℤ_[p] (GLoc q), ∀ Z : Lifting r,
      FreeAlgebra.lift ℤ_[p] Z.tr P ≠ 0 ↔ Z.profile = Y.profile := by
  obtain ⟨m,hm⟩ := every fun a => both
    (test hq Y hy (wild_le_inertia q (sample r a).2))
    (test hq Y hy (cross q (sample r a).2))
  refine ⟨m, fun Z => (hm Z).trans ⟨fun h => ?_, fun e a =>
    ⟨profile Z e (wild_le_inertia q (sample r a).2), profile Z e (cross q (sample r a).2)⟩⟩⟩
  exact two_tests hq Z Y fun w hw => by
    simpa only [Lifting.tr, map_mul, sample_rho hq Z hw, sample_rho hq Y hw] using h (r.rho w)
end OAI.NumberTheory.RankCircuits.XL.Gal.Lode
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Edge -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

open Topology

variable {p q : Nat.Primes}

variable (hq : q ≠ p) {r : LRes p q} (Y : Lifting r)

lemma two_red : Reduces (2 : QL p) 2 := by simpa using Reduces.natCast (p := p) 2

lemma reduced_two {i} (h : Y.tr i = 2) : r.tr i = 2 :=
  (Y.reduces_tr i).unique (by rw [h]; exact two_red)

lemma ur (ht : Y.Tame) (e : Y.rho (tau q) = 1) : Y.Ur := by
  intro _ hi
  exact spread hi (isClosed_eq Y.continuous continuous_const) fun n w hw => by
    rw [map_mul,map_pow,e,ht w hw,one_pow,one_mul]

lemma ur_r (ht : r.Tame) (e : r.rho (tau q) = 1) : r.Ur :=
  fun _ hi => spread hi (isClosed_eq r.continuous continuous_const) fun n w hw => by
    rw [map_mul,map_pow,e,ht w hw,one_pow,one_mul]

lemma scalar_of_ur (hu : r.Ur) : r.ScalarI :=
  fun w hw => ⟨1, by rw [one_smul, hu w hw]⟩

include hq

lemma scalar (hm : r.Mild) (hs : r.ScalarI) : r.Ur := by
  obtain ⟨ht,hne⟩ := hm (fun w hw => hs w (wild_le_inertia q hw))
  refine ur_r ht ((Two.signed (det hq r (tau_mem q)) (hs _ (tau_mem q))).resolve_right fun e =>
    hne (by rw [Resid.tr, e, Matrix.trace_neg, Two.tr_one]))

lemma monodromy (h : Y.profile = fun _ => 2) :
          (Y.rho (tau q) - 1)^2 = 0 ∧
          Y.rho (frob q) * (Y.rho (tau q) - 1) =
            (q.val : QL p) • ((Y.rho (tau q) - 1) * Y.rho (frob q)) := by
        have hs := Two.tr_two (detY hq Y (tau_mem q)) (two Y h (tau_mem q))
        refine ⟨hs,?_⟩
        rw [mul_sub,mul_one,← map_mul, frob_mul_tau,map_mul,map_pow,Two.pow_unip hs,
    /- -/ add_mul,one_mul,add_sub_cancel_left,smul_mul_assoc]

lemma two_st (h : Y.profile = fun _ => 2) (hu : ¬Y.Ur) : Y.St := by
  obtain ⟨hs,he⟩ := monodromy hq Y h
  have hn : Y.rho (tau q) - 1 ≠ 0 := sub_ne_zero.mpr fun e =>
    hu (ur Y (tame_of_two hq Y h) e)
  have hd : (Y.rho (frob q)).det = (q.val : QL p) := by
    rw [Y.det,locCyc, MonoidHom.comp_apply,cycl_frob hq.symm,map_natCast]
  have hh := Two.critical hs hn he
  rw [hd,mul_comm _ (q.val : QL p)] at hh
  have ht := mul_left_cancel₀ (Nat.cast_ne_zero.mpr q.2.ne_zero) hh
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with e|e
  · exact ⟨1,h,by simpa [Lifting.tr] using e⟩
  · exact ⟨-1,h,by simpa [Lifting.tr] using e⟩

lemma st_column {s} (h : Y.StSign s) :
    Y.rho (frob q) * (Y.rho (tau q) - 1) =
      (((s : ℤ) : QL p) * q.val) • (Y.rho (tau q) - 1) := by
  obtain ⟨hs,he⟩ := monodromy hq Y h.1
  apply (smul_right_inj (show (q.val : QL p) + 1 ≠ 0 from by
    exact_mod_cast q.val.succ_ne_zero)).mp
  rw [he, smul_comm, Two.edge hs he, ← Lifting.tr, h.2]
  module

lemma infinite_profile (hm : r.Mild) (hf : ¬Y.FinIn) :
    Y.profile = fun _ => 2 := by
  let g := tau q ^ last p q
  have hg := last_r r (tau q)
  have d := detY hq Y ((inertia q).pow_mem (tau_mem q) (last p q))
  have hs : (Y.rho g - 1)^2 = 0 := Two.tr_two d
    (by rw [map_pow]; exact last_two hq Y (tau_mem q))
  have hn : Y.rho g - 1 ≠ 0 := sub_ne_zero.mpr fun e =>
    hf (finite_of_tau hq Y (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨last p q,last_pos,by rw [← map_pow]; exact e⟩))
  have scalar_w : r.ScalarW := by
    intro w hw
    have dw := detY hq Y (wild_le_inertia q hw)
    have comm : Commute (Y.rho w) (Y.rho g - 1) :=
      (commutes hq Y hg hw).symm.sub_right (Commute.one_right _)
    have wf := wild_finite hq Y hw
    rcases Two.double_root hs hn comm.eq dw with e|e
    · exact ⟨1,(Y.reduction w).unique (by rw [one_smul, Two.finite_pos dw wf e]; exact .one)⟩
    · exact ⟨-1,(Y.reduction w).unique
        (by rw [neg_one_smul, Two.finite_minus dw wf e]; exact MatRed.one.neg)⟩
  obtain ⟨ht,hne⟩ := hm scalar_w
  refine (tame_two hq Y (tame hq Y ht) ?_).1
  have comm : Commute (Y.rho (tau q)) (Y.rho g - 1) :=
    (((Commute.refl _).pow_right _).map Y.rho).sub_right (Commute.one_right _)
  exact (Two.double_root hs hn comm.eq (detY hq Y (tau_mem q))).resolve_right fun e =>
    hne ((Y.reduces_tr _).unique (by rw [Lifting.tr,e]; exact two_red.neg))

lemma dichotomy (hm : r.Mild) : Y.FinIn ∨ Y.Strict := by
  refine or_iff_not_imp_left.mpr fun hf => ?_
  have hu : ¬Y.Ur := fun h => hf h.finIn
  exact ⟨two_st hq Y (infinite_profile hq Y hm hf) hu, hu⟩

lemma wild_finIn (hm : r.Mild) (ht : ¬r.Tame) : Y.FinIn := by
  by_contra hf
  exact ht (tame_of_two hq Y (infinite_profile hq Y hm hf)).res
end OAI.NumberTheory.RankCircuits.XL.Gal.Lode
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Solid -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

open Topology

variable {p q : Nat.Primes}

open IsUltrametricDist

lemma ink_gap {x} (h : IsInk (p := p) x) (hr : Reduces x 0) :
    ‖x‖ ≤ ‖(p.val : QL p)‖ := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp (show ‖a‖ < 1 by
    rw [← ink_norm]; exact reduces_zero.mp hr)
  rw [map_mul,map_natCast,norm_mul,ink_norm]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)

lemma short {x y : QL p} (hx : ‖x‖ ≤ ‖(p.val : QL p)‖) (hy : ‖y‖ ≤ ‖(p.val : QL p)‖) :
    ‖x*y‖ < ‖(p.val : QL p)‖ := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_lt
    (mul_lt_of_lt_one_left (norm_p_pos p) (hx.trans_lt (norm_p_lt_one p)))

variable (hp : 3 ≤ p.val) (hq : q ≠ p) {r : LRes p q} (Y : Lifting r)

include hp

lemma two_mod : (2 : ZMod p) ≠ 0 := by
  simpa using (mt (CharP.cast_eq_zero_iff (ZMod p) p.val 2).mp
    (Nat.not_dvd_of_pos_of_lt (by decide) hp))

lemma two_ne_neg : (2 : ZMod p) ≠ -2 := by
  intro h
  have : (2 : ZMod p)*2 = 0 := by linear_combination h
  exact mul_ne_zero (two_mod hp) (two_mod hp) this

lemma prime_bound {ℓ} (h : Nat.Prime ℓ) : ‖(p.val : QL p)‖ ≤ ‖(ℓ : QL p) * 2‖ := by
  rw [norm_mul,two_red.norm_eq (two_mod hp),mul_one]
  by_cases e : p.val ∣ ℓ
  · rw [← (Nat.prime_dvd_prime_iff_eq p.2 h).mp e]
  rw [norm_nat_unit p e]
  exact (norm_p_lt_one p).le

include hq

omit hp in
lemma gap (hy : Y.Solid) {i} (hi : i ∈ inertia q) (hr : r.rho i = 1) :
    ‖2 - Y.tr i‖ < ‖(p.val : QL p)‖ := by
  have b s t : ‖(Y.rho i - 1) s t‖ ≤ ‖(p.val : QL p)‖ := by
    refine ink_gap ((hy i s t).sub ?_) ?_
    · rw [Matrix.one_apply]; split
      · exact .one
      · exact .zero
    · have e := (Y.reduction i).sub .one
      rw [hr,sub_self] at e
      exact e s t
  rw [Lifting.tr, ← Two.det_sub_one (detY hq Y hi), Matrix.det_fin_two, sub_eq_add_neg]
  exact (norm_add_le_max ..).trans_lt (max_lt (short (b ..) (b ..)) (by
    rw [norm_neg]; exact short (b ..) (b ..)))

lemma no_prime (hy : Y.Solid) {i} (hi : i ∈ inertia q) (hr : r.rho i = 1) :
    ¬ Nat.Prime (orderOf (Y.rho i)) := by
  intro hl
  have h := Two.zero_sum (detY hq Y hi) hl.pos (pow_orderOf_eq_one _)
    (mt orderOf_eq_one_iff.mpr hl.ne_one)
  obtain ⟨j,_,b⟩ := exists_norm_finsetSum_le_of_nonempty
    (Finset.nonempty_range_iff.mpr hl.ne_zero) (fun k => 2 - ((Y.rho i)^k).trace)
  rw [Finset.sum_sub_distrib,h,sub_zero,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul, ← map_pow] at b
  exact (prime_bound hp hl).not_gt (b.trans_lt (gap hq Y hy ((inertia q).pow_mem hi j)
    (by rw [map_pow,hr,one_pow])))

lemma solid_one (hy : Y.Solid) (hf : Y.FinIn) {i} (hi : i ∈ inertia q)
    (hr : r.rho i = 1) : Y.rho i = 1 := by
  by_contra h
  obtain ⟨ℓ,hp',hd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp h)
  refine no_prime hp hq Y hy ((inertia q).pow_mem hi (orderOf (Y.rho i)/ℓ))
    (by rw [map_pow,hr,one_pow]) ?_
  rw [map_pow,orderOf_pow_orderOf_div (finite_order Y hf hi).orderOf_pos.ne' hd]
  exact hp'

lemma solid_ur (hy : Y.Solid) (hu : r.Ur) (hf : Y.FinIn) : Y.Ur :=
  fun i hi => solid_one hp hq Y hy hf hi (hu i hi)

omit hp hq


structure Aligned (M : Mat (QL p)) (A : Mat (ZMod p)) : Prop where
  odd : 3 ≤ p.val
  det : M.det = 1
  det₀ : A.det = 1
  red : MatRed M A
  period (n : ℕ) : A^n = 1 → M^n = 1

include hp hq

lemma aligned {i} (hi : i ∈ inertia q) (h : ∀ n : ℕ, r.rho (i^n) = 1 → Y.rho (i^n) = 1) :
    Aligned (Y.rho i) (r.rho i) :=
  ⟨hp,detY hq Y hi,det hq r hi,Y.reduction _,by simpa only [map_pow] using h⟩

lemma solid_aligned (hy : Y.Solid) (hf : Y.FinIn) {i} (hi : i ∈ inertia q) :
    Aligned (Y.rho i) (r.rho i) :=
  aligned hp hq Y hi (fun n => solid_one hp hq Y hy hf ((inertia q).pow_mem hi n))

lemma wild_aligned {w} (hw : w ∈ wild q) : Aligned (Y.rho w) (r.rho w) :=
  aligned hp hq Y (wild_le_inertia q hw) (fun n => (wild_iff hq Y ((wild q).pow_mem hw n)).mpr)

omit hp hq

namespace Aligned

variable {M : Mat (QL p)} {A : Mat (ZMod p)} (e : Aligned M A)
include e

lemma one : M = 1 ↔ A = 1 :=
  ⟨fun h => e.red.unique (by rw [h]; exact .one), by simpa using e.period 1⟩

lemma power (n : ℕ) : Aligned (M^n) (A^n) := by
  refine ⟨e.odd, by rw [Matrix.det_pow,e.det,one_pow],by rw [Matrix.det_pow,e.det₀,one_pow], ?_,
    fun k => by rw [← pow_mul,← pow_mul]; exact e.period _⟩
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact .one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul e.red

lemma minus (h : A = -1) : M = -1 := by
  refine (Two.sq_one e.det (e.period 2 (by rw [h,neg_sq,one_pow]))).resolve_left fun h' =>
    two_ne_neg e.odd ?_
  simpa only [Matrix.trace_neg,Two.tr_one] using congrArg Matrix.trace ((e.one.mp h').symm.trans h)

lemma neg : Aligned (-M) (-A) := by
  refine ⟨e.odd,(Two.det_neg _).trans e.det,(Two.det_neg _).trans e.det₀,e.red.neg, fun n => ?_⟩
  rcases Nat.even_or_odd n with h|h
  · rw [h.neg_pow,h.neg_pow]
    exact e.period _
  rw [h.neg_pow,h.neg_pow,neg_eq_iff_eq_neg,neg_eq_iff_eq_neg]
  exact (e.power n).minus
end Aligned
end OAI.NumberTheory.RankCircuits.XL.Gal.Lode
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Small -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

open Topology

variable {p q : Nat.Primes}

lemma three_cases (h : p.val = 3) : ∀ a : ZMod p, a = 0 ∨ a = -1 ∨ a = 1 := by
  obtain ⟨_,_⟩ := p
  cases h
  exact (show ∀ a : ZMod 3, a = 0 ∨ a = -1 ∨ a = 1 by decide)

lemma five_cases (h : p.val = 5) : ∀ a : ZMod p, a = 0 ∨ a = -1 ∨ a = 1 ∨ a = 2 ∨ a = -2 := by
  obtain ⟨_,_⟩ := p
  cases h
  exact (show ∀ a : ZMod 5, a = 0 ∨ a = -1 ∨ a = 1 ∨ a = 2 ∨ a = -2 by decide)

lemma three_two (h : p.val = 3) : (2 : ZMod p) = -1 := by
  obtain ⟨_,_⟩ := p
  cases h
  exact (show (2 : ZMod 3) = -1 by decide)

namespace Two

variable {K : Type*} [Field K] {A B : Mat K}

lemma mirror (d : A.det = 1) (h : A * B = 1) : B.trace = A.trace := by
  have e := tr_step d B
  rw [pow_two,mul_assoc,h,mul_one,tr_one] at e
  linear_combination e

lemma zero_sq (d : A.det = 1) (t : A.trace = 0) : A^2 = -1 := by
  rw [sq,t,d,zero_smul,one_smul,zero_sub]

lemma cubed (d : A.det = 1) (t : A.trace = -1) : A^3 = 1 := by
  rw [pow_succ,sq,t,d,neg_one_smul,one_smul,sub_mul,one_mul,neg_mul,
    ← pow_two,sq,t,d,neg_one_smul,one_smul]
  abel

variable [CharZero K] [IsAlgClosed K]

lemma cube_value (d : A.det = 1) (h : A^3 = 1) (hn : A ≠ 1) : A.trace = -1 := by
  have s := zero_sum d (by decide) h hn
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, tr_one, pow_one] at s
  rw [mirror d (by rw [← pow_succ', h] : A * A^2 = 1)] at s
  linear_combination s / 2

lemma fifth_value (d : A.det = 1) (h : A^5 = 1) (hn : A ≠ 1) :
    A.trace^2 + A.trace - 1 = 0 := by
  have s := zero_sum d (by decide) h hn
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, tr_one, pow_one] at s
  have d2 : (A^2).det = 1 := by rw [Matrix.det_pow,d,one_pow]
  rw [mirror d (by rw [← pow_succ', h] : A * A^4 = 1),
    mirror d2 (by rw [← pow_add,h] : A^2 * A^3 = 1), tr_sq, d] at s
  linear_combination s / 2
end Two

lemma two_ink : IsInk (2 : QL p) := by
  rw [← one_add_one_eq_two]; exact IsInk.one.add .one

namespace Aligned

variable {M N : Mat (QL p)} {A : Mat (ZMod p)} (e : Aligned M A) (f : Aligned N A)
include e

lemma zero_sq (t : A.trace = 0) : M^2 = -1 :=
  (e.power 2).minus (Two.zero_sq e.det₀ t)

lemma zero (t : A.trace = 0) : M.trace = 0 := by
  have h := Two.tr_sq M
  rw [e.zero_sq t, Matrix.trace_neg, Two.tr_one, e.det] at h
  exact sq_eq_zero_iff.mp (by linear_combination -h)

lemma cubic (t : A.trace = -1) (hn : A ≠ 1) : M.trace = -1 :=
  Two.cube_value e.det (e.period 3 (Two.cubed e.det₀ t)) (mt e.one.mp hn)

lemma five_one (hp : p.val = 5) (t : A.trace = 2) (hi : IsInk M.trace) : M = 1 := by
  by_contra hn
  have hm := e.period p.val (by
    rw [Two.pow_unip (Two.tr_two e.det₀ t), ZMod.natCast_self, zero_smul, add_zero])
  have v := Two.fifth_value e.det (hp ▸ hm) hn
  have hs : Reduces (2*M.trace + 1) 0 := by
    have h := (two_red.mul e.red.trace).add .one
    have eq : (2 : ZMod p)*2+1 = p.val := by
      rw [congrArg (Nat.cast : ℕ → ZMod p) hp]; norm_num
    rw [t,eq,ZMod.natCast_self] at h
    exact h
  have hb := ink_gap ((two_ink.mul hi).add .one) hs
  have k : (2*M.trace+1)*(2*M.trace+1) = p.val := by
    rw [hp]; push_cast
    linear_combination 4*v
  exact (short hb hb).ne (congrArg _ k)

include f

lemma negative (t : A.trace = -1) : M.trace = N.trace := by
  by_cases h : A = 1
  · rw [e.one.mpr h, f.one.mpr h]
  rw [e.cubic t h, f.cubic t h]

lemma positive (t : A.trace = 1) : M.trace = N.trace := by
  simpa using e.neg.negative f.neg (by rw [Matrix.trace_neg, t])

lemma three (hp : p.val = 3) : M.trace = N.trace := by
  rcases three_cases hp A.trace with t|t|t
  · rw [e.zero t, f.zero t]
  · exact e.negative f t
  · exact e.positive f t

lemma five (hp : p.val = 5) (hi : IsInk M.trace) : M.trace = N.trace := by
  rcases five_cases hp A.trace with t|t|t|t|t
  · rw [e.zero t, f.zero t]
  · exact e.negative f t
  · exact e.positive f t
  · have h := e.five_one hp t hi
    rw [h,f.one.mpr (e.one.mp h)]
  · have h := e.neg.five_one hp (by rw [Matrix.trace_neg,t,neg_neg])
      (by rw [Matrix.trace_neg]; exact hi.neg)
    exact congrArg _ (neg_injective (h.trans (f.neg.one.mpr (e.neg.one.mp h)).symm))

end Aligned

variable (hq : q ≠ p) {r : LRes p q} (hm : r.Mild) (hs : ¬r.ScalarI)
include hq hm hs

lemma tau_conflict (Z : Lifting r) (hf : ¬Z.FinIn) :
    r.Tame ∧ Z.tr (tau q) = 2 ∧ r.tr (tau q) = 2 ∧ r.rho (tau q) ≠ 1 := by
  have h := infinite_profile hq Z hm hf
  have ht := (tame_of_two hq Z h).res
  have t := two Z h (tau_mem q)
  exact ⟨ht,t,reduced_two Z t,fun e => hs (scalar_of_ur (ur_r ht e))⟩

lemma five_conflict (hp : p.val = 5) (Y Z : Lifting r) (hy : Y.Solid) (hf : Y.FinIn) :
    Z.FinIn := by
  by_contra h
  obtain ⟨-, -, t, hn⟩ := tau_conflict hq hm hs Z h
  have e := solid_aligned (by omega) hq Y hy hf (tau_mem q)
  exact hn (e.one.mp (e.five_one hp t (hy.tr _)))

lemma five_match (hp : p.val = 5) (Y Z : Lifting r) (hy : Y.Solid) (hz : Z.Solid) :
    Y.profile = Z.profile := by
  by_cases h : Y.FinIn
  · have k := five_conflict hq hm hs hp Y Z hy h
    have hh : 3 ≤ p.val := by omega
    exact funext fun i => (solid_aligned hh hq Y hy h i.2).five
      (solid_aligned hh hq Z hz k i.2) hp (hy.tr _)
  · rw [infinite_profile hq Y hm h,
      infinite_profile hq Z hm (mt (five_conflict hq hm hs hp Z Y hz) h)]

lemma mismatch (hp : p.val = 3) (Y Z : Lifting r) (hy : Y.Solid) (hz : Z.Solid)
    (hf : Y.FinIn) (hne : Y.profile ≠ Z.profile) :
    r.Tame ∧ Y.tr (tau q) = -1 ∧ Z.tr (tau q) = 2 := by
  have h : ¬Z.FinIn := fun k => hne (funext fun i =>
    (solid_aligned hp.ge hq Y hy hf i.2).three (solid_aligned hp.ge hq Z hz k i.2) hp)
  obtain ⟨ht,t,u,hn⟩ := tau_conflict hq hm hs Z h
  exact ⟨ht,(solid_aligned hp.ge hq Y hy hf (tau_mem q)).cubic (u.trans (three_two hp)) hn,t⟩
end OAI.NumberTheory.RankCircuits.XL.Gal.Lode
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Fork -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

open Topology

variable {p q : Nat.Primes}

lemma coprime_period {M : Type*} [Monoid M] {x : M} {m n : ℕ}
    (h : x^m = 1) (k : x^n = 1) (c : m.Coprime n) : x = 1 :=
  orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (c ▸ Nat.dvd_gcd
    (orderOf_dvd_of_pow_eq_one h) (orderOf_dvd_of_pow_eq_one k)))

variable (hp : p.val = 3) (hq : q ≠ p) {r : LRes p q}

include hp hq

lemma wild_test (hm : r.Mild) (ht : ¬r.Tame) :
    q.val = 2 ∧ ∃ w ∈ wild q, r.tr w = 0 := by
  have hs : ¬r.ScalarW := fun h => ht (hm h).1
  obtain ⟨w,neg⟩ := not_forall.mp hs
  obtain ⟨hw,hne⟩ := Classical.not_imp.mp neg
  obtain ⟨k,hk⟩ := residual_period r hw
  have d := det hq r (wild_le_inertia q hw)
  have c : Nat.Coprime 3 (q.val^k) := ((hp ▸ p.2.coprime_iff_not_dvd.mpr (not_dvd hq)) :
    Nat.Coprime 3 q.val).pow_right k
  rcases three_cases hp (r.rho w).trace with t|t|t
  · refine ⟨?_, w, hw, t⟩
    by_contra h
    have hs := Two.zero_sq d t
    have hf : (r.rho w)^(2^2) = 1 := by rw [pow_two 2,pow_mul,hs,neg_sq,one_pow]
    refine hne ⟨1, (coprime_period hk hf ?_).trans (one_smul _ _).symm⟩
    exact (((Nat.coprime_primes q.2 Nat.prime_two).mpr h).pow ..)
  · exact (hne ⟨1, by rw [one_smul]; exact coprime_period (Two.cubed d t) hk c⟩).elim
  · have hc := Two.cubed ((Two.det_neg _).trans d) (by rw [Matrix.trace_neg,t])
    have h : (-r.rho w)^(q.val^k*2) = 1 := by
      rw [Nat.mul_comm,pow_mul,neg_sq,pow_right_comm,hk,one_pow]
    exact (hne ⟨-1, by rw [neg_one_smul,← neg_eq_iff_eq_neg]
                       exact coprime_period hc h (c.mul_right (by decide))⟩).elim

omit hp in
lemma tau_cube (two : q.val = 2) (hm : r.Mild) (ht : ¬r.Tame) (Y : Lifting r) :
    Y.rho (tau q)^3 = 1 := by
  have hi := (inertia q).pow_mem (tau_mem q) 3
  have t : Y.tr (tau q ^ 3) = 2 := (show 1 * (q.val^2-1) = 3 by rw [two]; rfl) ▸ tau_power hq Y 1
  rw [← map_pow]
  exact Two.finite_pos (detY hq Y hi) (finite_order Y (wild_finIn hq Y hm ht) hi) t

lemma across (Z : Lifting r) (ha : Aligned (Z.rho (tau q)) (r.rho (tau q)))
    {w} (hw : w ∈ wild q) : Aligned (Z.rho (tau q*w)) (r.rho (tau q*w)) := by
  refine aligned hp.ge hq Z (cross q hw) fun n h => ?_
  let i := (tau q*w)^n
  let g := tau q^n
  have hc : cut i = cut g := by simp [i,g,cut_one.mpr hw]
  obtain ⟨k,hk⟩ := residual_period r (cut_one.mp ((brings _ _ _).mp hc.symm))
  have hr : r.rho (g / i) = r.rho g := by
    change r.rho i = 1 at h
    simpa only [map_mul,h,mul_one] using congrArg r.rho (div_mul_cancel g i)
  obtain ⟨d,hd,he⟩ := tau_period r
  have hg : r.rho g = 1 := by
    rw [hr] at hk
    exact coprime_period hk (by unfold g; rw [map_pow, pow_right_comm, he, one_pow])
      ((q.2.coprime_iff_not_dvd.mpr hd).pow_left k)
  refine (transport hq Z hc (h.trans hg.symm)).trans ?_
  unfold g at *
  rw [map_pow] at hg ⊢
  exact ha.period n hg

lemma wild_match (Y Z : Lifting r) (hy : Y.Solid) (hf : Y.FinIn)
    (ha : Aligned (Z.rho (tau q)) (r.rho (tau q))) : Z.profile = Y.profile :=
  two_tests hq Z Y fun _ hw =>
    ⟨(wild_aligned hp.ge hq Z hw).three (wild_aligned hp.ge hq Y hw) hp,
     (across hp hq Z ha hw).three (solid_aligned hp.ge hq Y hy hf (cross q hw)) hp⟩

lemma fork_sq (Z : Lifting r) (h : r.rho (tau q) = 1)
    {w} (hw : w ∈ wild q) (t : r.tr w = 0)
    (hc : Z.rho (tau q)^3 = 1) (hne : Z.rho (tau q) ≠ 1) :
    Z.tr (tau q*w) ^ 2 = 3 := by
  have d := detY hq Z (tau_mem q)
  have hm := Two.mirror d (show Z.rho (tau q)*Z.rho (tau q)^2 = 1 by rw [← pow_succ',hc])
  have v := Two.cube_value d hc hne
  have e := Two.tr_sq (Z.rho (tau q*w))
  rw [detY hq Z (cross q hw), ← Lifting.tr, map_mul, (commutes hq Z h hw).mul_pow,
    (wild_aligned hp.ge hq Z hw).zero_sq t, mul_neg_one, Matrix.trace_neg, hm, v] at e
  linear_combination -e

lemma aligned_cube (Z : Lifting r)
    (hc : Z.rho (tau q)^3 = 1) (hne : r.rho (tau q) ≠ 1) :
    Aligned (Z.rho (tau q)) (r.rho (tau q)) := by
  have hr : r.rho (tau q)^3 = 1 := by
    rw [← map_pow]
    exact (Z.reduction _).unique (by rw [map_pow,hc]; exact .one)
  have o := orderOf_eq_prime hr hne
  refine aligned hp.ge hq Z (tau_mem q) fun n h => ?_
  rw [map_pow] at h ⊢
  obtain ⟨k,rfl⟩ := orderOf_dvd_of_pow_eq_one h
  rw [o,pow_mul,hc,one_pow]

lemma ambiguity (hm : r.Mild) (ht : ¬r.Tame) (Y : Lifting r) (hy : Y.Solid) :
    q.val = 2 ∧ ∃ i ∈ inertia q, ∀ Z : Lifting r,
      (Z.tr i = 0 ↔ Z.profile = Y.profile) ∧ (Z.tr i ≠ 0 → (Z.tr i)^2 = 3) := by
  obtain ⟨two,w,hw,t⟩ := wild_test hp hq hm ht
  have hf := wild_finIn hq Y hm ht
  by_cases h : r.rho (tau q) = 1
  swap
  · refine ⟨two,w,wild_le_inertia q hw,fun Z => ?_⟩
    have e := wild_match hp hq Y Z hy hf
      (aligned_cube hp hq Z (tau_cube hq two hm ht Z) h)
    have z : Z.tr w = 0 := (wild_aligned hp.ge hq Z hw).zero t
    simp [z,e]
  have hi := cross q hw
  refine ⟨two,_,hi,fun Z => ?_⟩
  have hz : Y.tr (tau q*w) = 0 := by
    rw [Lifting.tr, map_mul, solid_one hp.ge hq Y hy hf (tau_mem q) h, one_mul]
    exact (wild_aligned hp.ge hq Y hw).zero t
  by_cases e : Z.profile = Y.profile
  · simp [e,(profile Z e hi).trans hz]
  have he : Z.rho (tau q) ≠ 1 := fun he => e (wild_match hp hq Y Z hy hf
    (aligned hp.ge hq Z (tau_mem q) (fun n _ => by rw [map_pow,he,one_pow])))
  have s := fork_sq hp hq Z h hw t (tau_cube hq two hm ht Z) he
  exact ⟨iff_of_false (fun z => by rw [z] at s; norm_num at s) e,fun _ => s⟩

omit hp hq

theorem inertia_law : Inertia where
  laws hp hq _ := {
    wild_iff := wild_iff hq
    wild_rigid := wild_rigid hq
    eigen := eigen hq
    tame_match := tame_match hq
    tame_two := tame_two hq
    two_inv := two_inv hq
    two_st := two_st hq
    st_column := st_column hq
    interface := interface hq
    selector := selector hq
    solid_ur := solid_ur hp hq
    scalar := scalar hq
    dichotomy := dichotomy hq
    match_five := fun h m s => five_match hq m s h
    mismatch := fun h m s => mismatch hq m s h
    ambiguity := fun h => ambiguity h hq
  }
end OAI.NumberTheory.RankCircuits.XL.Gal.Lode
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Whorl -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

open Topology

variable {p q : Nat.Primes}

structure Spin (V W : GRep p) (z : QB) : Prop where
  ne : z ≠ 0
  rat : ∃ d : ℚ, z^2 = d
  acts (g : GQ) : (g z = z ∧ W.rho g = V.rho g) ∨ (g z = -z ∧ W.rho g = -V.rho g)

def Spun (V W : GRep p) := ∃ z, Spin V W z

variable {U V W : GRep p} {z : QB}

lemma self (V : GRep p) : Spun V V :=
  ⟨1,one_ne_zero,⟨1,by simp⟩,fun g => .inl ⟨map_one g,rfl⟩⟩

lemma Spun.trans (h : Spun U V) (k : Spun V W) : Spun U W := by
  obtain ⟨x,h⟩ := h
  obtain ⟨y,k⟩ := k
  obtain ⟨a,ha⟩ := h.rat
  obtain ⟨b,hb⟩ := k.rat
  refine ⟨x*y,mul_ne_zero h.ne k.ne,⟨a*b,by rw [mul_pow,ha,hb,Rat.cast_mul]⟩,fun g => ?_⟩
  rcases h.acts g with ⟨hx,hv⟩|⟨hx,hv⟩ <;> rcases k.acts g with ⟨hy,hw⟩|⟨hy,hw⟩ <;>
    simp [hx,hy,hv,hw]

lemma spun_of (h : Spin V W z) : Spun V W := ⟨_,h⟩

lemma spin (V : GRep p) {d : ℚ} (hd : d ≠ 0) :
    ∃ W z, z^2 = (d : QB) ∧ Spin V W z := by
  classical
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (d : QB) (by decide : 0 < 2)
  have hn : z ≠ 0 := mt (sq_eq_zero_iff.mpr) (hz.trans_ne (by exact_mod_cast hd))
  have dist := neg_ne_self.mpr hn
  have acts (g : GQ) : g z = z ∨ g z = -z :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow,hz,map_ratCast])
  let f (g : GQ) : ℤ_[p] := if g z = z then 1 else -1
  have fm (g l) : f (g*l) = f g * f l := by
    rcases acts g with h|h <;> rcases acts l with k|k <;> simp [f,h,k,dist]
  have c : IsLocallyConstant f :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun g => (eventually_eval _ g z).mono
      (fun _ e => by simp [f,e])
  let W : GRep p :=
    { rho := {
        toFun := fun g => f g • V.rho g
        map_one' := by simp [f]
        map_mul' := fun g l => by rw [fm,map_mul,smul_mul_assoc,mul_smul_comm,mul_smul] }
      continuous := c.continuous.smul V.continuous
      det := fun g => by
        change (f g • V.rho g).det = _
        rw [Matrix.det_smul,V.det,Fintype.card_fin]
        unfold f
        split <;> simp }
  refine ⟨W,z,hz,hn,⟨d,hz⟩,fun g => ?_⟩
  rcases acts g with h|h <;> simp [W,f,h,dist]

namespace Spin

variable (h : Spin V W z)
include h

lemma rule (g : GQ) : (g z = z → W.rho g = V.rho g) ∧ (g z = -z → W.rho g = -V.rho g) := by
  have hn := neg_ne_self.mpr h.ne
  rcases h.acts g with ⟨hx,hw⟩|⟨hx,hw⟩
  · exact ⟨fun _ => hw,fun hn' => (hn (hn'.symm.trans hx)).elim⟩
  · exact ⟨fun hn' => (hn (hx.symm.trans hn')).elim, fun _ => hw⟩

lemma rule' {y} (hy : y^2 = z^2) (g : GQ) :
    (g y = y → W.rho g = V.rho g) ∧ (g y = -y → W.rho g = -V.rho g) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with rfl|rfl
  · exact h.rule g
  · rw [map_neg, neg_inj, neg_inj]; exact h.rule g

lemma adequate (hv : V.Adequate) : W.Adequate := by
  rw [GRep.Adequate,GRes.Adequate]
  refine top_unique (hv.ge.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨g,hg,rfl⟩
  have hh : W.bar.rho g ∈ Submodule.span (ZMod p) (W.bar.rho '' {g | cycl₁ p g = 1}) :=
    Submodule.subset_span ⟨g,hg,rfl⟩
  rw [GRep.bar_rho] at hh ⊢
  rcases h.acts g with e|e
  · rwa [← e.2]
  · rwa [e.2,map_neg,Submodule.neg_mem_iff] at hh

lemma local_ne : via q z ≠ 0 := (map_ne_zero _).mpr h.ne

lemma sign (g : GLoc q) : g (via q z) = via q z ∨ g (via q z) = -via q z := by
  rw [← via_loc, ← map_neg]
  exact (h.acts _).imp (fun e => congrArg _ e.1) (fun e => congrArg _ e.1)

lemma plus {g : GLoc q} (e : g (via q z) = via q z) :
    (W.bar.here q).rho g = (V.bar.here q).rho g := by
  rw [← via_loc] at e
  rw [GRes.here_rho,GRes.here_rho,GRep.bar_rho,GRep.bar_rho,
    (h.rule _).1 ((via q).injective e)]

lemma minus {g : GLoc q} (e : g (via q z) = -via q z) :
    (W.bar.here q).rho g = -(V.bar.here q).rho g := by
  rw [← via_loc, ← map_neg] at e
  rw [GRes.here_rho,GRes.here_rho,GRep.bar_rho,GRep.bar_rho,
    (h.rule _).2 ((via q).injective e),map_neg]
end Spin
end OAI.NumberTheory.RankCircuits.XL.Gal.Lode
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Odd -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

open Topology

variable {p q : Nat.Primes}

def Settled (V : GRep p) := ∀ q : Nat.Primes, 3 ≤ q.val → (V.bar.here q).tr (tau q) ≠ -2

lemma odd_mild {r : LRes p q} (ho : 3 ≤ q.val) (hq : q ≠ p)
    (h : r.tr (tau q) ≠ -2) : r.Mild := by
  refine fun hs => ⟨fun w hw => ?_, h⟩
  obtain ⟨k,hk⟩ := residual_period r hw
  have c := q.2.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) ho)
  refine coprime_period hk ?_ (c.pow_left k)
  rcases Two.signed (det hq r (wild_le_inertia q hw)) (hs w hw) with e|e <;> simp [e]

variable {V W : GRep p} {z : QB} {d : ℚ}

lemma via_sq (hz : z^2 = d) : (via q z)^2 = d := by rw [← map_pow,hz,map_ratCast]

lemma Spin.unit_trace (h : Spin V W z) (ho : 3 ≤ q.val) (hz : z^2 = d)
    (hu : ‖(d : QL q)‖ = 1) :
    (W.bar.here q).tr (tau q) = (V.bar.here q).tr (tau q) := by
  have hv : ‖via q z‖ = 1 :=
    (sq_eq_one_iff.mp (by rw [← norm_pow,via_sq hz]; exact hu)).resolve_right
      (ne_of_gt (lt_of_lt_of_le (by norm_num) (norm_nonneg _)))
  refine congrArg Matrix.trace (h.plus ((h.sign _).resolve_right fun e => ?_))
  have t := (mem_inertia_iff q).mp (tau_mem q) _ hv.le
  rw [e,sub_eq_add_neg,← two_mul,norm_mul,norm_neg,two_red.norm_eq (two_mod ho),hv,one_mul] at t
  exact t.false

lemma Spin.fixed_here (h : Spin V W z) (hp : 3 ≤ p.val) (ho : 3 ≤ q.val)
    (hz : z^2 = q.val) (t : (V.bar.here q).tr (tau q) = -2) :
    (W.bar.here q).tr (tau q) ≠ -2 := by
  have e : tau q (via q z) = -via q z := by
    have hzeta := via_primitive q (by decide : 2 ≠ 0)
    rw [tau_root q (Nat.not_dvd_of_pos_of_lt (by decide) ho)
      (by rw [← map_pow,hz,map_natCast]), (sq_eq_one_iff.mp hzeta.pow_eq_one).resolve_left
        (hzeta.ne_one (by decide)), neg_one_mul]
  rw [Resid.tr,h.minus e,Matrix.trace_neg, ← Resid.tr,t,neg_neg]
  exact two_ne_neg hp

lemma adjust_odd (hp : 3 ≤ p.val) (V : GRep p) (hu : ∀ᶠ q in cofinite, V.Ur q) :
    ∃ W, Spun V W ∧ Settled W := by
  suffices ∀ s : Set Nat.Primes, s.Finite → ∀ V : GRep p,
      (∀ q ∉ s, 3 ≤ q.val → (V.bar.here q).tr (tau q) ≠ -2) →
      ∃ W, Spun V W ∧ Settled W by
    refine this _ (eventually_cofinite.mp hu) V fun q h _ => ?_
    have hr := (show V.Ur q from not_not.mp h).bar
    rw [Resid.tr,hr _ (tau_mem q),Two.tr_one]
    exact two_ne_neg hp
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty => exact fun V h => ⟨V,self V,fun q => h q (Set.notMem_empty _)⟩
  | @insert q s _ _ ih =>
    intro V h
    by_cases t : 3 ≤ q.val → (V.bar.here q).tr (tau q) ≠ -2
    · refine ih V fun l hl ho => ?_
      by_cases e : l = q
      · subst l; exact t ho
      exact h l (not_or.mpr ⟨e,hl⟩) ho
    push Not at t
    obtain ⟨U,z,hz,sp⟩ := spin V (Nat.cast_ne_zero (R := ℚ) |>.mpr q.2.ne_zero)
    have h' (l : Nat.Primes) (hl : l ∉ s) (ho : 3 ≤ l.val) :
        (U.bar.here l).tr (tau l) ≠ -2 := by
      by_cases e : l = q
      · subst l
        exact sp.fixed_here hp ho (by simpa using hz) t.2
      rw [sp.unit_trace ho hz (by rw [Rat.cast_natCast]; exact norm_nat_unit l (not_dvd (Ne.symm e)))]
      exact h l (not_or.mpr ⟨e,hl⟩) ho
    obtain ⟨W,sw,st⟩ := ih U h'
    exact ⟨W,(spun_of sp).trans sw,st⟩
end OAI.NumberTheory.RankCircuits.XL.Gal.Lode
end
end
end

