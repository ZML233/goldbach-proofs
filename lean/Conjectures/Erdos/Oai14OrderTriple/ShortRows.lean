import Conjectures.Erdos.Oai14OrderTriple.FourthRoots
import Conjectures.Erdos.Oai14OrderTriple.Volume

/-
SPDX-License-Identifier: Apache-2.0
Conjugates of the quadratic radical depend only on the cyclotomic character.
-/
noncomputable section
namespace OrderTriple.Quadratic
open OAI.NumberTheory.Beal.Cyclic
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
variable {w u a b v ρ t r x y i : K} {X Y : ℤ}
open NumberField
variable {E : Type} [Field E] [CharZero E] {m : ℕ} {s ζ : E} {d : ℚ}

lemma Adequate.determined (ha : Adequate m d) (hζ : IsPrimitiveRoot ζ m)
    {x : E} (hx : x^2 = d) {σ τ : Gal(E/ℚ)} (h : σ ζ = τ ζ) : σ x = τ x := by
  let F := IntermediateField.adjoin ℚ ({ζ}:Set E)
  let ξ : F := ⟨ζ,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  have hξ : IsPrimitiveRoot ξ m := by
    apply IsPrimitiveRoot.of_map_of_injective (f:=F.val) _ F.val.injective
    exact hζ
  obtain ⟨y,hy⟩ := ha hξ
  have he : x^2 = (y:E)^2 := by
    rw [hx,sq]
    have hh := congrArg F.val hy
    rw [map_ratCast,map_mul] at hh
    exact hh
  have hu : σ (y:E) = τ (y:E) := by
    refine IntermediateField.adjoin_induction ℚ (motive:=fun z _ => σ z = τ z)
      ?_ ?_ ?_ ?_ ?_ y.2
    · rintro z (rfl : z = ζ); exact h
    · intro a; rw [σ.commutes,τ.commutes]
    · intro _ _ _ _ a b; rw [map_add,map_add,a,b]
    · intro _ _ a; rw [map_inv₀,map_inv₀,a]
    intro _ _ _ _ a b; rw [map_mul,map_mul,a,b]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e|e
  · rwa [e]
  rw [e,map_neg,map_neg,hu]

lemma moves [FiniteDimensional ℚ E] [IsGalois ℚ E] {x : E}
    (hs : ¬ IsSquare d) (hx : x^2 = d) : ∃ τ : Gal(E/ℚ), τ x ≠ x := by
  by_contra! he
  obtain ⟨b,hb⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed x).mpr he)
  apply hs
  refine ⟨b,Rat.cast_injective (α:=E) ?_⟩
  rw [← hx,← hb,Rat.cast_mul,sq]
  rfl

end OrderTriple.Quadratic
end

/-
SPDX-License-Identifier: Apache-2.0
Disjoint translation gives the required half-density among residue classes.
-/
noncomputable section
namespace OrderTriple.Quadratic
open OAI.NumberTheory.Beal.Cyclic
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
variable {w u a b v ρ t r x y i : K} {X Y : ℤ}
open NumberField
variable {E : Type} [Field E] [CharZero E] {m : ℕ} {s ζ : E} {d : ℚ}

open Finset
open scoped Classical

variable [NeZero m] (hζ : IsPrimitiveRoot ζ m)

def choices (hζ : IsPrimitiveRoot ζ m) (x y : E) : Finset (ZMod m)ˣ :=
  univ.filter fun a => ∃ σ : Gal(E/ℚ), hζ.autToPow ℚ σ = a ∧ σ x = y

lemma choice_mem (x : E) (σ : Gal(E/ℚ)) :
    hζ.autToPow ℚ σ ∈ choices hζ x (σ x) :=
  mem_filter.mpr ⟨mem_univ _,σ,rfl,rfl⟩

lemma choice_spec {x y : E} {a : (ZMod m)ˣ} (h : a ∈ choices hζ x y) :
    ∃ σ : Gal(E/ℚ), hζ.autToPow ℚ σ = a ∧ σ x = y := (mem_filter.mp h).2

lemma half [FiniteDimensional ℚ E] [IsGalois ℚ E] (ha : Adequate m d)
    (hs : ¬ IsSquare d) {x : E} (hx : x^2 = d) (y : E) :
    2*(choices hζ x y).card ≤ Fintype.card (ZMod m)ˣ := by
  obtain ⟨τ,hτ⟩ := moves hs hx
  let A := choices hζ x y
  let f : (ZMod m)ˣ → (ZMod m)ˣ := (· * hζ.autToPow ℚ τ)
  have hdis : Disjoint A (A.image f) := by
    rw [disjoint_left]
    intro a he hf
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hf
    obtain ⟨σ,hσ,hσ'⟩ := choice_spec hζ he
    obtain ⟨r,hr,hr'⟩ := choice_spec hζ hb
    have heq : σ ζ = (r*τ) ζ := by
      rw [← hζ.autToPow_spec ℚ σ,← hζ.autToPow_spec ℚ (r*τ),map_mul,hσ,hr]
    have hu := ha.determined hζ hx heq
    exact hτ (r.injective (hu.symm.trans (hσ'.trans hr'.symm)))
  have hc := card_le_univ (A ∪ A.image f)
  rw [card_union_of_disjoint hdis,card_image_of_injective _
    (show Function.Injective f from fun _ _ h => mul_right_cancel h),← two_mul] at hc
  exact hc

end OrderTriple.Quadratic
end

/-
SPDX-License-Identifier: Apache-2.0
Reading Frobenius on a root of unity away from a finite exceptional set.
-/
noncomputable section
namespace OrderTriple.Quadratic
open OAI.NumberTheory.Beal.Cyclic
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
variable {w u a b v ρ t r x y i : K} {X Y : ℤ}
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Finset Filter Real
open scoped Classical Topology
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {m : ℕ} {s ζ : E} {d : ℚ}

omit [NumberField E] [IsGalois ℚ E] in
lemma power_period [NeZero m] (hζ : IsPrimitiveRoot ζ m) (n : ℕ) :
    ζ^n = ζ^(n:ZMod m).val := by
  rw [ZMod.val_natCast]
  nth_rw 1 [← Nat.mod_add_div n m]
  rw [pow_add,pow_mul,hζ.pow_eq_one,one_pow,mul_one]

lemma frob_residues [NeZero m] (hζ : IsPrimitiveRoot ζ m) :
    ∀ᶠ v : FinPlace E in cofinite,
      ((hζ.autToPow ℚ (frob v) : (ZMod m)ˣ):ZMod m) = v.resPrime.val := by
  have h (σ : Gal(E/ℚ)) (a : ZMod m) :
      ∀ᶠ v : FinPlace E in cofinite, v.abv (σ ζ-ζ^a.val) < 1 → σ ζ = ζ^a.val := by
    by_cases he : σ ζ = ζ^a.val
    · exact Eventually.of_forall fun _ _ => he
    filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_one (sub_ne_zero.mpr he))]
      with v hv h
    exact (lt_irrefl _ (h.trans_le hv.ge)).elim
  filter_upwards [eventually_all.mpr (fun σ => eventually_all.mpr (h σ))] with v hv
  have hu := frob_spec v ⟨ζ,hζ.isIntegral (NeZero.pos _)⟩
  change v.abv (frob v ζ - ζ^v.resPrime.val) < 1 at hu
  rw [power_period hζ] at hu
  have hs := hv (frob v) v.resPrime.val hu
  rw [← hζ.autToPow_spec ℚ (frob v)] at hs
  exact ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hs)

end OrderTriple.Quadratic
end

/-
SPDX-License-Identifier: Apache-2.0
At most half the unit classes can take a mark to a given direction.
-/
noncomputable section
namespace OrderTriple.Quadratic
open OAI.NumberTheory.Beal.Cyclic
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
variable {w u a b v ρ t r x y i : K} {X Y : ℤ}
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Finset Filter Real
open scoped Classical Topology
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {m : ℕ} {s ζ : E} {d : ℚ}

structure Split (s : E) where
  m : ℕ
  nz : NeZero m
  classes : E → Finset (ZMod m)ˣ
  small (t : E) : 2*(classes t).card ≤ Fintype.card (ZMod m)ˣ
  detect : ∀ᶠ v : FinPlace E in cofinite,
    ∃ a ∈ classes (frob v s), (a:ZMod m) = v.resPrime.val

lemma split (h : Guided s ζ) : Nonempty (Split s) := by
  obtain ⟨c,d,m,hd,he,hm,hζ,ha⟩ := h
  have h₀ : NeZero m := ⟨hm.ne'⟩
  refine ⟨m,h₀,fun t => choices hζ (value c s) (value c t),
    fun t => half hζ ha hd he _,?_⟩
  filter_upwards [frob_residues hζ] with v hv
  refine ⟨_,?_,hv⟩
  rw [← show frob v (value c s) = value c (frob v s) from
    value_map c (frob v).toRingEquiv.toRingHom s]
  exact choice_mem hζ _ _

end OrderTriple.Quadratic
end

/-
SPDX-License-Identifier: Apache-2.0
The prime-number theorem for a single congruence class in log coordinates.
-/
noncomputable section
namespace OrderTriple.Quadratic
open OAI.NumberTheory.Beal.Cyclic
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
variable {w u a b v ρ t r x y i : K} {X Y : ℤ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open Finset Filter Real
open scoped Classical Topology
variable {m : ℕ} [NeZero m] {g t : ℝ}

def share (a : (ZMod m)ˣ) (p : Nat.Primes) : ℝ :=
  if (p.val:ZMod m) = a then log p.val else 0

lemma sum_class (a : (ZMod m)ˣ) {x : ℝ} (hx : 0 < x) :
    (∑ p ∈ PrimeEstimate.primes (log x), share a p) =
      ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ p ≡ (a:ZMod m).val [MOD m], log p := by
  simp only [share,← sum_filter]
  refine sum_bij (fun p _ => p.val) (fun p hp => ?_)
    (fun _ _ _ _ h => Subtype.ext h) (fun p hp => ?_) (fun _ _ => rfl)
  · obtain ⟨hu,ha⟩ := mem_filter.mp hp
    rw [PrimeEstimate.mem_primes,log_le_log_iff (prime_pos p) hx] at hu
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨p.prop.pos,(Nat.le_floor_iff hx.le).mpr hu⟩,
      p.prop,?_⟩
    rwa [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
  obtain ⟨hu,hp,ha⟩ := mem_filter.mp hp
  rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val] at ha
  refine ⟨(⟨p,hp⟩:Nat.Primes),mem_filter.mpr ⟨?_,ha⟩,rfl⟩
  exact (PrimeEstimate.mem_primes (p:=⟨p,hp⟩)).mpr (log_le_log (prime_pos _)
    ((Nat.le_floor_iff hx.le).mp (mem_Ioc.mp hu).2))

def fraction (m : ℕ) [NeZero m] := (Fintype.card (ZMod m)ˣ:ℝ)⁻¹

lemma share_limit (a : (ZMod m)ˣ) :
    Tendsto (fun x => (∑ p ∈ PrimeEstimate.primes (log x), share a p)/x)
      atTop (𝓝 (fraction m)) := by
  rw [fraction,ZMod.card_units_eq_totient]
  refine (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop
    (ZMod.val_coe_unit_coprime a)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [sum_class a hx]

end OrderTriple.Quadratic
end

/-
SPDX-License-Identifier: Apache-2.0
Prime mass on a short band, with one reduced residue class.
-/
noncomputable section
namespace OrderTriple.Quadratic
open OAI.NumberTheory.Beal.Cyclic
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
variable {w u a b v ρ t r x y i : K} {X Y : ℤ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open Finset Filter Real
open scoped Classical Topology
variable {m : ℕ} [NeZero m] {g t : ℝ}

def reach (I : Band) (g : ℝ) := 1/I.lo - exp g/I.hi

lemma share_scaled (a : (ZMod m)ˣ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun t => (∑ p ∈ PrimeEstimate.primes (log (b*exp t)), share a p) / exp t)
      atTop (𝓝 (fraction m * b)) := by
  have hh := ((share_limit a).comp (Tendsto.const_mul_atTop hb tendsto_exp_atTop)).mul_const b
  refine Tendsto.congr' (.of_forall fun t => ?_) hh
  simp only [Function.comp_apply]
  field_simp

lemma share_band (I : Band) (hg : 0 < g) (hi : g < I.len) (a : (ZMod m)ˣ) :
    Tendsto (fun t => (∑ p ∈ denominators I (logBand hg t), share a p) / exp t)
      atTop (𝓝 (fraction m * reach I g)) := by
  rw [reach,mul_sub]
  refine Tendsto.congr' (.of_forall fun t => ?_)
    ((share_scaled a (one_div_pos.mpr I.pos)).sub
      (share_scaled a (div_pos (exp_pos g) I.hi_pos)))
  have hratio : exp g / I.hi ≤ 1 / I.lo := by
    rw [div_le_div_iff₀ I.hi_pos I.pos, one_mul, ← le_div_iff₀ I.pos, ← Band.exp_len]
    exact exp_le_exp.mpr hi.le
  dsimp only
  rw [denominators, logBand_lo, logBand_hi,
      show exp t / I.lo = _ from (one_div_mul_eq_div I.lo (exp t)).symm,
      mul_div_right_comm (exp g), Finset.sum_sdiff_eq_sub, sub_div]
  intro p hp
  rw [PrimeEstimate.mem_primes] at *
  exact hp.trans (log_le_log (mul_pos (div_pos (exp_pos g) I.hi_pos) (exp_pos t))
    (mul_le_mul_of_nonneg_right hratio (exp_pos t).le))

lemma reach_pos (I : Band) (hi : g < I.len) : 0 < reach I g := by
  rw [reach,sub_pos,div_lt_div_iff₀ I.hi_pos I.pos,one_mul,← lt_div_iff₀ I.pos,← Band.exp_len]
  exact exp_lt_exp.mpr hi

end OrderTriple.Quadratic
end

/-
SPDX-License-Identifier: Apache-2.0
Sharp upper bound for the resonances carrying a particular algebraic direction.
-/
noncomputable section
namespace OrderTriple.Quadratic
open OAI.NumberTheory.Beal.Cyclic
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
variable {w u a b v ρ t r x y i : K} {X Y : ℤ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open Finset Filter Real
open scoped Classical Topology
variable {m : ℕ} [NeZero m] {g t : ℝ}

variable {A : Finset (ZMod m)ˣ}

def groupPay (A : Finset (ZMod m)ˣ) (p : Nat.Primes) := ∑ a ∈ A, share a p
def portion (A : Finset (ZMod m)ˣ) := A.card*fraction m

omit [NeZero m] in
lemma group_nonneg (A : Finset (ZMod m)ˣ) (p : Nat.Primes) : 0 ≤ groupPay A p := by
  apply sum_nonneg
  intro a _
  rw [share]
  split
  · exact (prime_log_pos p).le
  exact le_rfl

omit [NeZero m] in
lemma group_eq (a : (ZMod m)ˣ) (ha : a ∈ A) (p : Nat.Primes) (hp : (a:ZMod m)=p.val) :
    groupPay A p = log p.val := by
  rw [groupPay,sum_eq_single_of_mem a ha,share,ite_eq_left hp.symm]
  intro b _ hn
  exact ite_eq_right fun e => hn (Units.ext (e.symm.trans hp.symm))

lemma group_limit (I : Band) (hg : 0 < g) (hi : g < I.len) (A : Finset (ZMod m)ˣ) :
    Tendsto (fun t => (∑ p ∈ denominators I (logBand hg t), groupPay A p)/exp t)
      atTop (𝓝 (portion A * reach I g)) := by
  have hh := tendsto_finsetSum A (fun a _ => share_band I hg hi a)
  simp only [sum_const,nsmul_eq_mul,← mul_assoc] at hh
  refine hh.congr' (Eventually.of_forall fun t => ?_)
  simp only [groupPay,← sum_div]
  rw [sum_comm]

lemma group_half (h : 2*A.card ≤ Fintype.card (ZMod m)ˣ) : portion A ≤ 1/2 := by
  rw [portion,fraction,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),
    one_mul,mul_comm]
  exact_mod_cast h

lemma group_bound (I : Band) (hg : 0 < g) (hi : g < I.len) (h : 2*A.card ≤ Fintype.card (ZMod m)ˣ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, (∑ p ∈ denominators I (logBand hg t), groupPay A p) ≤
      exp t * (reach I g/2+ε) := by
  have hl : portion A * reach I g < reach I g/2+ε := by
    linarith only [mul_le_mul_of_nonneg_right (group_half h) (reach_pos I hi).le,he]
  filter_upwards [(group_limit I hg hi A).eventually_le_const hl] with t ht
  exact (div_le_iff₀' (exp_pos t)).mp ht

end OrderTriple.Quadratic
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676
OAI/NumberTheory/Beal/NeutralSubstitution/Minkowski and LocalBoxes. Use the local determinant and ball calculation for arbitrary rank-two systems.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open OAI.NumberTheory.Transcendence.Arith.Gauge
open Module (finrank)

abbrev Row (R : Type*) := Fin 2 → R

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

lemma measures (hd : B.UnitDet v) :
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

end Box
open Spectral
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

def flagRate (F : Flag) (D : Band) (i : Fin 2) : ℝ :=
  if i = 0 then D.lo * (F.w / 2) else -D.hi * (F.w / 2)

def flagBox (F : Flag) (D : Band) : Box K :=
  ⟨fun i j => (F.mat i j : K), flagRate F D⟩

omit [NumberField K] in
lemma flagBox_det (F : Flag) (D : Band) :
    (flagBox (K := K) F D).det = 1 := by
  simpa [flagBox, Box.det, Matrix.det_fin_two] using congrArg (Int.cast (R := K)) F.det

lemma flagBox_unit (F : Flag) (D : Band) (v : FinPlace K) :
    (flagBox F D).UnitDet v := by simp [Box.UnitDet, flagBox_det]

omit [NumberField K] in
lemma flagBox_vol (F : Flag) (D : Band) :
    (flagBox (K := K) F D).vol = (D.lo - D.hi) * (F.w / 2) := by
  simp [Box.vol, flagBox, Fin.sum_univ_two, flagRate, sub_eq_add_neg, add_mul]

lemma flagBox_mono {F : Flag} {D D' : Band} {v : FinPlace K} {x : Row K}
    (hx : (flagBox F D).Contains v x) (h : D' ≤ D) :
    (flagBox F D').Contains v x := by
  obtain ⟨c, hc, hx⟩ := hx
  refine ⟨c, fun i => (hc i).trans <| exp_le_exp.mpr ?_, hx⟩
  have hw := div_nonneg F.w_nonneg zero_le_two
  obtain ⟨hl, hu⟩ := Band.le_iff.mp h
  simp only [flagBox, flagRate]
  split <;> gcongr

lemma flagBox_bound {F : Flag} {D : Band} {v : FinPlace K} {x : Row K}
    (hx : (flagBox F D).Contains v x) (i) :
    v.abv (x i) ≤ exp (D.lo * (F.w / 2)) := by
  obtain ⟨c, hc, rfl⟩ := hx
  have hb (j) : v.abv (c j * (F.mat j i : K)) ≤ exp (D.lo * (F.w / 2)) := by
    rw [map_mul]
    have hm : v.abv (F.mat j i : K) ≤ 1 := by simpa using v.abv_le_one (F.mat j i)
    refine (mul_le_of_le_one_right (v.abv.nonneg _) hm).trans <| (hc j).trans ?_
    apply exp_le_exp.mpr
    simp only [flagBox, flagRate]
    split
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_right
        ((neg_nonpos.mpr D.hi_pos.le).trans D.pos.le) (div_nonneg F.w_nonneg zero_le_two)
  rw [Fin.sum_univ_two, Pi.add_apply]
  exact (v.isNonarchimedean _ _).trans (max_le (hb 0) (hb 1))

lemma flagBox_cross {F : Flag} {D : Band} {v : FinPlace K} {x : Row K}
    (hx : (flagBox F D).Contains v x) :
    v.abv (F.cross x) ≤ exp (-D.hi * (F.w / 2)) := by
  obtain ⟨c, hc, hx⟩ := hx
  have : F.cross x = c 1 := by
    have hd := flagBox_det (K := K) F D
    simp [hx, Flag.cross, flagBox, Fin.sum_univ_two, Flag.α, Box.det] at hd ⊢
    linear_combination c 1 * hd
  rw [this]
  exact hc 1
end OAI.NumberTheory.Beal.NeutralSubstitution
end

/-
SPDX-License-Identifier: Apache-2.0
The sum of two independent log radii, allowing simultaneous rounding.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical Topology
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Module (finrank Basis)
variable {K : Type} [Field K] [NumberField K]
lemma row_pair {g : Place K → Row K → ℝ} (hg : Good g) {E} (hE : Rounds g E) :
    ∃ (b : Basis (Fin 2) K (Row K)) (d : Fin 2 → ℝ),
      d 0 ≤ d 1 ∧ d 0 + d 1 ≤ cost g + 2*(loss 2 E + fieldLoss K + mean E) ∧
      ∀ i, b i ∈ ball g (d i) := by
  have hn : finrank K (Row K) = 2 := by simp [Row]
  have hs := (hg.sum_minHeight hE).2
  rw [hn] at hs
  norm_num [Finset.sum_range_succ] at hs
  have hm : minHeight g 0 ≤ minHeight g 1 :=
    hg.discrete.minimum_mono zero_le_one (by rw [hn]; decide)
  obtain ⟨b,_,he⟩ := hg.discrete.exists_basis hn
  choose a ha ha' using fun i => hg.represent hE (b i)
  let u : Fin 2 → Kˣ := fun i => Units.mk0 _ (ha i)
  refine ⟨b.unitsSMul u,fun i => minHeight g i + fieldLoss K + mean E,?_,?_,fun i => ?_⟩
  · exact add_le_add_left (add_le_add_left hm _) _
  · simp only [Fin.val_zero,Fin.val_one]
    linarith
  rw [Basis.unitsSMul_apply]
  have h := ha' i
  rw [he i] at h
  exact h

end OAI.NumberTheory.Beal.NeutralSubstitution
end

/-
SPDX-License-Identifier: Apache-2.0
Two independent small rows for a family of boxes. Adapted from OpenAI/math, NeutralSubstitution/Minkowski.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical Topology
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Module (finrank Basis)
variable {K : Type} [Field K] [NumberField K]
namespace Box

lemma pair_minkowski (A : Set (FinPlace K)) (hA : A.Finite) :
    ∃ C : ℝ, ∀ (F : FinPlace K → Box K),
      (∀ᶠ v in cofinite, F v = std) →
      (∀ v, (F v).UnitDet v) →
      (∀ v ∉ A, (F v).Exact v) →
      ∀ {r : Place K → ℝ} {m}, HasMean r m →
        (∀ v, r (.fin v) ≤ (F v).vol) → (∀ v, r (.inf v) ≤ 0) →
        ∃ (b : Basis (Fin 2) K (Row K)) (d : Fin 2 → ℝ),
          d 0 ≤ d 1 ∧ d 0 + d 1 ≤ -m + 2*C ∧
          (∀ i v, (F v).Contains v (b i)) ∧
          ∀ i (v : InfinitePlace K) j, v (b i j) ≤ exp (d i) := by
  obtain ⟨E, -, -, hE⟩ := exists_roundBudget _ (hA.image Place.fin)
  refine ⟨loss 2 E + fieldLoss K + mean E, ?_⟩
  intro F hc hd he r m hm hf hi
  choose g hg hd' he' hc' hbox using fun v => (F v).measures v (hd v)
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
  obtain ⟨b,d,hl,hu,hb⟩ := row_pair hG heG
  refine ⟨b,d,hl,hu.trans (add_le_add_left hcst _),fun i v => hbox v _ ?_,fun i v j => ?_⟩
  · simpa [arch] using hb i (.fin v)
  refine (Gauge.le_sup (.inf v : Place K) (b i) j).trans ?_
  simpa [arch,G] using hb i (.inf v)

end Box

end OAI.NumberTheory.Beal.NeutralSubstitution
end

/-
SPDX-License-Identifier: Apache-2.0
Projective height controls the simultaneous loss from nonzero linear forms.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
def ht (x : Row K) : ℝ := height (Gauge.sup (P:=Place K)) x

lemma ht_nn (x : Row K) : 0 ≤ ht x := height_sup_nonneg x

lemma one_loss (f : Row K →ₗ[K] K) :
    ∃ C : ℝ, ∀ x : Row K, ∃ e : Place K → ℝ, ∃ m : ℝ,
      HasMean e m ∧ m ≤ ht x + C ∧ (∀ w, 0 ≤ e w) ∧ ∀ w, f x ≠ 0 →
      log (Gauge.sup w x) ≤ log (w.abv (f x)) + e w := by
  obtain ⟨E,hE,hf⟩ := good_sup.lower (P:=Place K) f
  let M := mean fun w => |E w|
  have hM : 0 ≤ M := hasMean_zero.le hE.abs.hasMean fun w => abs_nonneg _
  refine ⟨M,fun x => ?_⟩
  by_cases h : f x = 0
  · exact ⟨_,_,hasMean_zero,add_nonneg (ht_nn x) hM,fun _ => le_rfl,
      fun _ hh => (hh h).elim⟩
  have hh : HasMean (fun w : Place K =>
      log (Gauge.sup w x) + |E w| - log (w.abv (f x))) (ht x + M - 0) :=
    ((good_sup.hasMean_height x).add hE.abs.hasMean).sub (hasMean_log _)
  refine ⟨_,_,hh,(sub_zero _).le,fun w => sub_nonneg.mpr ?_,fun w _ => ?_⟩
  · exact (log_le_of_le_exp_mul (w.abv.pos h) (hf w x)).trans
      (add_le_add_right (le_abs_self _) _)
  linarith only [abs_nonneg (E w)]

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
Summing the loss only once for each of finitely many possible directions.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
lemma many_loss {ι : Type} [Fintype ι] (f : ι → Row K →ₗ[K] K) :
    ∃ C : ℝ, ∀ x : Row K, ∃ e : Place K → ℝ, ∃ m : ℝ,
      HasMean e m ∧ m ≤ Fintype.card ι * ht x + C ∧ (∀ w, 0 ≤ e w) ∧
      ∀ i w, f i x ≠ 0 → log (Gauge.sup w x) ≤ log (w.abv (f i x)) + e w := by
  choose C hC using fun i => one_loss (f i)
  refine ⟨∑ i, C i,fun x => ?_⟩
  choose e m hm hu hp he using fun i => hC i x
  refine ⟨_,_,hasMean_sum (s:=univ) (f:=e) (m:=m) (fun i _ => hm i),?_,
    fun w => sum_nonneg fun i _ => hp i w,fun i w hn => ?_⟩
  · simpa only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s:=univ) fun i _ => hu i)
  exact (he i w hn).trans (add_le_add_right
    (single_le_sum (f:=fun j => e j w) (fun j _ => hp j w) (mem_univ i)) _)

open Spectral
variable (A : FinPlace K → Spectral.Flag) (S : Finset (FinPlace K)) (z : K)

def detForm (u v : K) : Row K →ₗ[K] K := u • LinearMap.proj 1 - v • LinearMap.proj 0

abbrev Family (S : Finset (FinPlace K)) := S ⊕ Gal(K/ℚ)

def forms : Family S → Row K →ₗ[K] K :=
  Sum.elim (fun v : S => detForm ((A v).α 0) ((A v).α 1))
    (fun τ => detForm 1 (τ z))

structure Controls (x : Row K) (e : Place K → ℝ) : Prop where
  pos (w) : 0 ≤ e w
  flags (v : FinPlace K) : v ∈ S → (A v).cross x ≠ 0 →
    log (Gauge.sup v.place x) ≤ log (v.abv ((A v).cross x)) + e v.place
  poles (τ : Gal(K/ℚ)) (v : FinPlace K) : x 1 - τ z*x 0 ≠ 0 →
    log (Gauge.sup v.place x) ≤ log (v.abv (x 1 - τ z*x 0)) + e v.place

lemma controls :
    ∃ C : ℝ, ∀ x : Row K, ∃ e m, HasMean e m ∧
      m ≤ Fintype.card (Family S) * ht x + C ∧ Controls A S z x e := by
  obtain ⟨C,h⟩ := many_loss (forms A S z)
  refine ⟨C,fun x => ?_⟩
  obtain ⟨e,m,hm,hu,hp,he⟩ := h x
  refine ⟨e,m,hm,hu,hp,fun v hv => he (.inl ⟨v,hv⟩) v.place,fun τ v => ?_⟩
  simpa [forms,detForm] using he (.inr τ) v.place

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
Accounting for all resonant orders through one combined exponent at each prime.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}

structure Layers (ι : Type) where
  band : ι → Band
  order : ι → ℕ

namespace Layers
variable (L : Layers ι)

def primes (D : Band) := univ.biUnion (fun i => denominators (L.band i) D)

def level (D : Band) (p : Nat.Primes) :=
  ∑ i, if p ∈ denominators (L.band i) D then L.order i else 0

def amount (D : Band) (p : Nat.Primes) := L.level D p * log p.val

def total (D : Band) (c : Nat.Primes → ℝ) :=
  ∑ p ∈ L.primes D, (L.level D p:ℝ) * c p

def R := ∑ i, L.order i*(L.band i).width
def Rg (g : ℝ) := ∑ i, L.order i * reach (L.band i) g

lemma nn : 0 ≤ L.R :=
  sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (L.band i).width_pos.le

lemma amount_nn (D : Band) (p : Nat.Primes) : 0 ≤ L.amount D p :=
  mul_nonneg (Nat.cast_nonneg _) (prime_log_pos _).le

lemma anti : Antitone L.primes := fun _ _ h _ hp => by
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
  exact mem_biUnion.mpr ⟨i,hi,denominators_anti _ h hp⟩

lemma level_anti (p : Nat.Primes) : Antitone fun D => L.level D p := by
  intro _ _ h
  apply sum_le_sum
  intro i _
  split
  next he => rw [ite_eq_left (denominators_anti _ h he)]
  exact Nat.zero_le _

lemma level_zero (h : p ∉ L.primes D) : L.level D p = 0 :=
  sum_eq_zero fun i hi => ite_eq_right fun e => h (mem_biUnion.mpr ⟨i,hi,e⟩)

lemma amount_anti (p : Nat.Primes) : Antitone fun D => L.amount D p :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (L.level_anti _ h)) (prime_log_pos _).le

lemma total_eq (D : Band) (c : Nat.Primes → ℝ) :
    L.total D c = ∑ i, L.order i * ∑ p ∈ denominators (L.band i) D, c p := by
  simp only [total,level,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter,mul_sum]
  congr 1
  ext p
  rw [mem_filter]
  exact ⟨And.right,fun e => ⟨mem_biUnion.mpr ⟨i,hi,e⟩,e⟩⟩

end Layers

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
The required aggregate prime estimates for a fixed integer step profile.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
namespace Layers
variable (L : Layers ι)

def value (D : Band) := ∑ p ∈ L.primes D, L.amount D p
def Fits (g : ℝ) := ∀ i, g < (L.band i).len

lemma fits : ∀ᶠ g : ℝ in 𝓝[>] 0, L.Fits g :=
  eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (L.band i).len_pos)

lemma mass_lim : Tendsto L.Rg (𝓝[>] 0) (𝓝 L.R) := by
  have h : ContinuousAt L.Rg 0 := by unfold Rg reach; fun_prop
  have he : L.Rg 0 = L.R := by simp [Rg,reach,R,Band.width]
  exact he ▸ h.continuousWithinAt (s:=Set.Ioi 0)

lemma Rg_nn (hh : L.Fits g) : 0 ≤ L.Rg g :=
  sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (reach_pos _ (hh i)).le

lemma Rg_le (hg : 0 < g) : L.Rg g ≤ L.R := by
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (Nat.cast_nonneg _)
  exact div_le_div_of_nonneg_right (one_le_exp_iff.mpr hg.le) (L.band i).hi_pos.le

lemma earnings (hg : 0 < g) (hh : L.Fits g) :
    Tendsto (fun t => L.value (logBand hg t)/exp t) atTop (𝓝 (L.Rg g)) := by
  have h := tendsto_finsetSum univ fun i _ =>
    (denLog_limit PrimeEstimate.result (L.band i) hg (hh i)).const_mul (L.order i:ℝ)
  refine h.congr' (Eventually.of_forall fun t => ?_)
  change _ = L.total _ (fun p => log p.val) / exp t
  rw [L.total_eq,sum_div]
  exact sum_congr rfl fun i _ => (mul_div_assoc ..).symm

lemma by_class {m : ℕ} [NeZero m] (hg : 0 < g) (hh : L.Fits g) (A : Finset (ZMod m)ˣ) :
    Tendsto (fun t => L.total (logBand hg t) (groupPay A)/exp t) atTop
      (𝓝 (portion A * L.Rg g)) := by
  have h := tendsto_finsetSum univ fun i _ =>
    (group_limit (L.band i) hg (hh i) A).const_mul (L.order i:ℝ)
  rw [Rg,mul_sum]
  simp_rw [mul_left_comm (portion A) _ (reach _ _)]
  refine h.congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [L.total_eq,sum_div]
  exact sum_congr rfl fun i _ => (mul_div_assoc ..).symm

end Layers

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
Local constraints for two short rows, including all weighted flags.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}

open Spectral

def bias (A : Spectral.Flag) (x : Row K) : ℝ :=
  if A.cross x = 0 then A.w/2 else -(A.w/2)

structure Task (K : Type) [Field K] [NumberField K] (L : Layers ι) where
  flags : FinPlace K → Spectral.Flag
  S : Finset (FinPlace K)
  z : K
  sign : Split z
  int (v : FinPlace K) : v ∉ S → v.abv (frob v z) ≤ 1
  detect (v : FinPlace K) : v ∉ S → ∃ a ∈ sign.classes (frob v z),
    (a:ZMod sign.m) = v.resPrime.val
  nrat (τ : Gal(K/ℚ)) (B : Spectral.Flag) : B.cross ![1,τ z] ≠ 0
  balance (x : Row K) : x ≠ 0 → ∑ v ∈ S, v.place.weight * bias (flags v) x ≤ L.R/2

namespace Task
variable {L : Layers ι} (M : Task K L)

def line (x : Row K) : Prop := ∃ τ : Gal(K/ℚ), x 1 = τ M.z * x 0

def W := ∑ v ∈ M.S, v.place.weight * ((M.flags v).w/2)
def rate (x : Row K) := ∑ v ∈ M.S, v.place.weight * bias (M.flags v) x

lemma line_ne (hx : x ≠ 0) (hl : M.line x) : x 0 ≠ 0 := by
  obtain ⟨τ,h⟩ := hl
  intro he
  apply hx
  funext i
  fin_cases i
  · exact he
  exact h.trans (by rw [he,mul_zero]; rfl)

lemma line_rate (hx : x ≠ 0) (hl : M.line x) : M.rate x ≤ 0 := by
  have hn := M.line_ne hx hl
  obtain ⟨τ,ht⟩ := hl
  have hu : x = x 0 • ![1,τ M.z] := by
    funext i
    fin_cases i <;> simp [ht,mul_comm]
  apply sum_nonpos
  intro v _
  have he : (M.flags v).cross x ≠ 0 := by
    rw [hu,Spectral.Flag.cross_smul]
    exact mul_ne_zero hn (M.nrat τ _)
  rw [bias,ite_eq_right he]
  exact mul_nonpos_of_nonneg_of_nonpos v.place.weight_pos.le
    (neg_nonpos.mpr (div_nonneg (M.flags v).w_nonneg zero_le_two))

structure Local (D : Band) (v : FinPlace K) (x : Row K) : Prop where
  flag : v ∈ M.S → (flagBox (M.flags v) D).Contains v x
  bound : v ∉ M.S → ∀ i, v.abv (x i) ≤ exp (L.amount D v.resPrime)
  cross : v ∉ M.S → v.abv (x 1 - frob v M.z * x 0) ≤ 1

structure RowAt (d : ℝ) (D : Band) (x : Row K) : Prop where
  ne : x ≠ 0
  fin (v : FinPlace K) : M.Local D v x
  small (v : InfinitePlace K) (i : Fin 2) : v (x i) ≤ exp (-D.hi*d)

def BasisAt (d : ℝ) (D : Band) :=
  ∃ b : Basis (Fin 2) K (Row K), ∀ i, M.RowAt d D (b i)

end Task

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
The pole box and its two coefficients in the Frobenius direction.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
open Spectral
namespace Task
variable {L : Layers ι} {M : Task K L}

def pole (M : Task K L) (D : Band) (v : FinPlace K) : Box K where
  b := ![![1,frob v M.z],![0,1]]
  w := ![L.amount D v.resPrime,0]

lemma pole_unit : (M.pole D v).UnitDet v := by
  simp [Box.UnitDet,Box.det,pole]

lemma pole_volume : (M.pole D v).vol = L.amount D v.resPrime := by
  simp [Box.vol,pole,Fin.sum_univ_two]

lemma pole_exact : (M.pole D v).Exact v := by
  intro i
  fin_cases i
  · refine ⟨((v.resPrime.val:K)⁻¹)^(L.level D v.resPrime),?_⟩
    simp [pole,Layers.amount,map_pow,v.abv_resPrime,exp_nat_mul,exp_log (prime_pos v.resPrime)]
  exact ⟨1,by simp [pole]⟩

lemma pole_read (h : (M.pole D v).Contains v x) (hv : v ∉ M.S) : M.Local D v x := by
  obtain ⟨c,hc,rfl⟩ := h
  have h₀ : v.abv (c 0) ≤ exp (L.amount D v.resPrime) := hc 0
  have h₁ : v.abv (c 1) ≤ 1 := by simpa [pole] using hc 1
  refine ⟨fun e => (hv e).elim,fun _ i => ?_,fun _ => ?_⟩
  · fin_cases i
    · simpa [Fin.sum_univ_two,pole] using h₀
    rw [Fin.sum_univ_two]
    change v.abv (c 0 * frob v M.z + c 1 * 1) ≤ _
    rw [mul_one]
    refine (v.isNonarchimedean _ _).trans (max_le ?_
      (h₁.trans (one_le_exp_iff.mpr (L.amount_nn _ _))))
    rw [map_mul]
    exact (mul_le_of_le_one_right (v.abv.nonneg _) (M.int v hv)).trans h₀
  simpa [Fin.sum_univ_two,pole,mul_comm] using h₁

end Task

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
The global family of boxes is standard off a finite set.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
open Spectral
namespace Task
variable {L : Layers ι} {M : Task K L}

def boxes (M : Task K L) (D : Band) (v : FinPlace K) :=
  if v ∈ M.S then flagBox (M.flags v) D else
  if v.resPrime ∈ L.primes D then M.pole D v else Box.std

lemma standard (M : Task K L) (D : Band) :
    ∀ᶠ v in cofinite, M.boxes D v = Box.std := by
  filter_upwards [M.S.finite_toSet.compl_mem_cofinite,
    (finite_primes (K:=K) (L.primes D)).compl_mem_cofinite] with v hv hp
  exact (ite_eq_right hv).trans (ite_eq_right hp)

lemma unit_det (M : Task K L) (D : Band) (v : FinPlace K) :
    (M.boxes D v).UnitDet v := by
  rw [boxes]
  split
  · exact flagBox_unit ..
  split
  · exact pole_unit
  exact Box.unitDet_std _

lemma boxes_exact (M : Task K L) (D : Band) (v : FinPlace K) (hv : v ∉ M.S) :
    (M.boxes D v).Exact v := by
  rw [boxes,ite_eq_right hv]
  split
  · exact pole_exact
  exact Box.exact_std _

lemma boxes_read (h : (M.boxes D v).Contains v x) : M.Local D v x := by
  rw [boxes] at h
  split at h
  next hv => exact ⟨fun _ => h,fun e => (e hv).elim,fun e => (e hv).elim⟩
  next hv =>
    split at h
    · exact pole_read h hv
    have he := Box.integral_std _ h
    refine ⟨fun e => (hv e).elim,fun _ i =>
      (he i).trans (one_le_exp_iff.mpr (L.amount_nn _ _)),fun _ => ?_⟩
    rw [sub_eq_add_neg]
    refine (v.isNonarchimedean _ _).trans (max_le (he 1) ?_)
    rw [v.abv.map_neg,map_mul]
    exact (mul_le_of_le_one_left (v.abv.nonneg _) (M.int v hv)).trans (he 0)

end Task

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
Mass and exceptional places of the row lattice.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
open Spectral
namespace Task
variable {L : Layers ι} {M : Task K L}

def Clear (M : Task K L) (D : Band) := ∀ v ∈ M.S, v.resPrime ∉ L.primes D

lemma eventually_clear (M : Task K L) (hg : 0 < g) :
    ∀ᶠ t in atTop, M.Clear (logBand hg t) := by
  have hc (i : ι) : ∀ᶠ t in atTop, ∀ v ∈ M.S,
      v.resPrime ∉ denominators (L.band i) (logBand hg t) := by
    obtain ⟨a,ha⟩ := denominators_eventually (L.band i)
      (show ∀ᶠ v in cofinite, v ∉ M.S from M.S.finite_toSet.compl_mem_cofinite)
    filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop a)] with t ht v hv hp
    exact ha (logBand hg t) ht v hp hv
  filter_upwards [eventually_all.mpr hc] with t ht v hv hp
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  exact ht i v hv hi

def mass (M : Task K L) (D : Band) := L.value D + (D.lo-D.hi)*M.W

lemma box_mean (h : M.Clear D) :
    ∃ r : Place K → ℝ, HasMean r (M.mass D) ∧ (∀ v, r (.fin v) ≤ (M.boxes D v).vol) ∧
      ∀ v, r (.inf v) ≤ 0 := by
  have hp := primePart_mean (K:=K) (L.primes D) (L.amount D)
  have hx := finitePart_mean M.S (fun v => (M.flags v).w / 2)
  refine ⟨_,hp.add (hx.const_mul (D.lo-D.hi)),fun v => ?_,fun v => ?_⟩
  · by_cases hv : v ∈ M.S
    · simp [boxes,finitePart,primePart,hv,h v hv,flagBox_vol]
    by_cases hp : v.resPrime ∈ L.primes D <;> simp [boxes,finitePart,primePart,hv,hp,pole_volume]
  simp [finitePart,primePart]

end Task

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform savings for two rows from the local volume estimate.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
open Spectral
namespace Task
variable {L : Layers ι} {M : Task K L}

lemma approach (M : Task K L) {u : ℝ} (hu : u < L.R) :
    ∀ᶠ b : ℝ in 𝓝[>] 0, exp b*u < L.Rg b+(1-exp b)*M.W := by
  have he : Tendsto exp (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.continuous_exp.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  refine (he.mul_const u).eventually_lt
    (L.mass_lim.add ((tendsto_const_nhds (x:=(1:ℝ)) |>.sub he).mul_const M.W)) ?_
  simpa using hu

lemma budget (M : Task K L) {u C : ℝ} (hg : 0 < g) (hf : L.Fits g)
    (hu : exp g*u < L.Rg g+(1-exp g)*M.W) :
    ∀ᶠ t in atTop, (logBand hg t).hi*u+C ≤ M.mass (logBand hg t) := by
  have h : Tendsto (fun t => exp g*u+C/exp t) atTop (𝓝 (exp g*u)) := by
    simpa using (tendsto_const_nhds (x:=exp g*u)).add
      (tendsto_const_nhds (x:=C) |>.div_atTop tendsto_exp_atTop)
  have h' := h.eventually_lt ((L.earnings hg hf).add_const ((1-exp g)*M.W)) hu
  filter_upwards [h'] with t ht
  rw [mass,logBand_hi,logBand_lo]
  have he := mul_le_mul_of_nonneg_right ht.le (exp_pos t).le
  rw [add_mul,div_mul_cancel₀ _ (exp_pos _).ne',add_mul (_/exp t),
    div_mul_cancel₀ _ (exp_pos _).ne'] at he
  linarith only [he]

end Task

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
Failure of the second short row forces a stronger bound on the first.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
open Spectral
namespace Task
variable {L : Layers ι} {M : Task K L}

lemma pair_offer (M : Task K L) :
    ∃ C : ℝ, ∀ D, M.Clear D → ∀ d d' : ℝ, D.hi*(d+d')+C ≤ M.mass D →
      M.BasisAt d D ∨ ∃ x, M.RowAt d' D x := by
  obtain ⟨C,h⟩ := Box.pair_minkowski _ M.S.finite_toSet
  refine ⟨2*C,fun D hd d d' hu => ?_⟩
  obtain ⟨r,hr,hf,hi⟩ := box_mean hd
  obtain ⟨b,u,hl,hb,hf',hb'⟩ := h _ (M.standard D) (M.unit_det D) (M.boxes_exact D) hr hf hi
  have hx (i : Fin 2) (z : ℝ) (he : u i ≤ -D.hi*z) : M.RowAt z D (b i) :=
    ⟨b.ne_zero i,fun v => boxes_read (hf' i v),
      fun v j => (hb' i v j).trans (exp_le_exp.mpr he)⟩
  rcases le_total (u 1) (-D.hi*d) with h₁|h₁
  · left
    exact ⟨b,fun i => hx i d (by fin_cases i; exact hl.trans h₁; exact h₁)⟩
  exact Or.inr ⟨_,hx 0 d' (by linarith only [hb,h₁,hu])⟩

end Task

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
An adelic height estimate with a simultaneous error function.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
open Spectral
namespace Task
variable {L : Layers ι} {M : Task K L}

lemma RowAt.estimate (hx : M.RowAt d D x) (f : FinPlace K → ℝ) (P : Nat.Primes → ℝ)
    (hp : ∀ p, 0 ≤ P p) {e : Place K → ℝ} {m : ℝ} (he : HasMean e m) (he' : ∀ v, 0 ≤ e v)
    (hf : ∀ v ∈ M.S, log (Gauge.sup v.place x) ≤ D.lo * f v + e v.place)
    (ho : ∀ v ∉ M.S, log (Gauge.sup v.place x) ≤
      (if v.resPrime ∈ L.primes D then P v.resPrime else 0) + e v.place) :
    ht x ≤ -D.hi*d + (∑ p ∈ L.primes D, P p) +
      D.lo*(∑ v ∈ M.S, v.place.weight*f v) + m := by
  refine (good_sup.hasMean_height x).le
    ((((hasMean_arch _).add (primePart_mean K (L.primes D) P)).add
      ((finitePart_mean M.S f).const_mul _)).add he) ?_
  rintro (v|v)
  · simp only [arch,isArch_place,primePart,finitePart,Place.isInf_inf,ite_true,add_zero,mul_zero]
    apply le_add_of_le_of_nonneg _ (he' _)
    exact (log_le_iff_le_exp (good_sup.pos _ hx.ne)).mpr (sup_le (exp_pos _).le (hx.small v))
  rw [arch_eq_zero (by simp),zero_add,finitePart,primePart]
  by_cases hv : v ∈ M.S
  · rw [ite_eq_left hv]
    exact (hf v hv).trans (add_le_add_left
      (le_add_of_nonneg_left (by split; exact hp _; exact le_rfl)) _)
  rw [ite_eq_right hv,mul_zero,add_zero]
  exact ho v hv

lemma RowAt.pole_bound (hx : M.RowAt d D x) (hv : v ∉ M.S) :
    log (Gauge.sup v.place x) ≤ L.amount D v.resPrime :=
  (log_le_iff_le_exp (good_sup.pos _ hx.ne)).mpr (sup_le (exp_pos _).le ((hx.fin v).bound hv))

lemma RowAt.top (hx : M.RowAt d D x) :
    ht x ≤ -D.hi*d + L.value D + D.lo*M.W := by
  rw [← add_zero (-D.hi*d + L.value D + D.lo*M.W)]
  refine hx.estimate (fun v => (M.flags v).w/2) (L.amount D) (L.amount_nn D)
    hasMean_zero (fun _ => le_rfl) (fun v hv => ?_) (fun v hv => ?_)
  · rw [add_zero]
    exact (log_le_iff_le_exp (good_sup.pos _ hx.ne)).mpr
      (sup_le (exp_pos _).le (flagBox_bound ((hx.fin v).flag hv)))
  rw [add_zero]
  apply (hx.pole_bound hv).trans
  split
  · exact le_rfl
  next h => simp [Layers.amount,L.level_zero h]

end Task

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
The restricted prime and flag contributions for a single projective line.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
open Spectral
namespace Task
variable {L : Layers ι} {M : Task K L}

def matchSet (M : Task K L) (x : Row K) : Finset (ZMod M.sign.m)ˣ :=
  if M.line x then M.sign.classes (x 1 / x 0) else ∅

lemma at_match (hx : x ≠ 0) (hv : v ∉ M.S) (he : x 1 = frob v M.z*x 0) :
    groupPay (M.matchSet x) v.resPrime = log v.resPrime.val := by
  have hl : M.line x := ⟨frob v,he⟩
  have hs := (div_eq_iff (M.line_ne hx hl)).mpr he
  obtain ⟨a,ha,he'⟩ := M.detect v hv
  rw [matchSet,ite_eq_left hl,hs]
  exact group_eq a ha _ he'

variable {e : Place K → ℝ} {m : ℝ}

lemma RowAt.flag_rate (hx : M.RowAt d D x) (he : Controls M.flags M.S M.z x e)
    (v : FinPlace K) (hv : v ∈ M.S) :
    log (Gauge.sup v.place x) ≤ D.lo * bias (M.flags v) x + e v.place := by
  have hf := (hx.fin v).flag hv
  rw [bias]
  split
  · refine le_add_of_le_of_nonneg ?_ (he.pos _)
    exact (log_le_iff_le_exp (good_sup.pos _ hx.ne)).mpr
      (sup_le (exp_pos _).le (flagBox_bound hf))
  next hn =>
    apply (he.flags v hv hn).trans
    refine add_le_add_left (((log_le_iff_le_exp (v.abv.pos hn)).mpr (flagBox_cross hf)).trans ?_) _
    rw [mul_neg,← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_le_neg D.lt.le)
      (div_nonneg (M.flags v).w_nonneg zero_le_two)

lemma RowAt.restrict_height (hx : M.RowAt d D x) (h : HasMean e m)
    (he : Controls M.flags M.S M.z x e) :
    ht x ≤ -D.hi*d + L.total D (groupPay (M.matchSet x)) + D.lo*M.rate x + m := by
  refine hx.estimate (fun v => bias (M.flags v) x)
    (fun p => L.level D p * groupPay (M.matchSet x) p)
    (fun p => mul_nonneg (Nat.cast_nonneg _) (group_nonneg ..)) h he.pos
    (hx.flag_rate he) ?_
  intro v hv
  split
  next hp =>
    by_cases ht : x 1 = frob v M.z*x 0
    · rw [at_match hx.ne hv ht]
      exact le_add_of_le_of_nonneg (hx.pole_bound hv) (he.pos _)
    have hn := sub_ne_zero.mpr ht
    refine (he.poles _ v hn).trans (add_le_add_left ?_ _)
    refine (log_nonpos (v.abv.nonneg _) ((hx.fin v).cross hv)).trans ?_
    exact mul_nonneg (Nat.cast_nonneg _) (group_nonneg ..)
  next hp =>
    refine le_add_of_le_of_nonneg ((hx.pole_bound hv).trans ?_) (he.pos _)
    simp [Layers.amount,L.level_zero hp]

end Task

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
Half the order mass bounds the total allowance on any line.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
open Spectral
namespace Task
variable {L : Layers ι} {M : Task K L}

lemma line_allowance (M : Task K L) (hg : 0 < g) (hf : L.Fits g) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ x, x ≠ 0 →
      L.total (logBand hg t) (groupPay (M.matchSet x)) + exp t*M.rate x ≤ exp t*(L.R/2+ε) := by
  have : NeZero M.sign.m := M.sign.nz
  have hh (A : Finset (ZMod M.sign.m)ˣ) : ∀ᶠ t in atTop,
      L.total (logBand hg t) (groupPay A) / exp t ≤ portion A * L.Rg g + ε :=
    (L.by_class hg hf A).eventually_le_const (lt_add_of_pos_right _ he)
  filter_upwards [eventually_all.mpr hh] with t ht x hx
  by_cases hm : M.line x
  · have hu := M.sign.small (x 1 / x 0)
    rw [matchSet,ite_eq_left hm]
    refine (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      (M.line_rate hx hm))).trans ?_
    rw [← div_le_iff₀' (exp_pos _)]
    refine (ht _).trans (add_le_add_left ?_ _)
    linarith only [L.Rg_le hg,mul_le_mul_of_nonneg_right (group_half hu) (L.Rg_nn hf)]
  rw [matchSet,ite_eq_right hm]
  have hz : L.total (logBand hg t) (groupPay (m:=M.sign.m) ∅) = 0 := by
    simp [Layers.total,groupPay]
  rw [hz,zero_add]
  exact mul_le_mul_of_nonneg_left ((M.balance x hx).trans (le_add_of_nonneg_right he.le))
    (exp_pos _).le

end Task

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
Upper and lower linear growth of projective height in the bad bands.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
open Spectral
namespace Task
variable {L : Layers ι} {M : Task K L}

lemma height_range (M : Task K L) (hd : L.R/2 < d) (hg : 0 < g) (hf : L.Fits g) :
    ∃ a : ℝ, 0 < a ∧ ∃ U C : ℝ, ∀ᶠ t in atTop,
      ∀ x, M.RowAt d (logBand hg t) x →
        ht x ≤ exp t * U ∧ exp t * a ≤ Fintype.card (Family M.S) * ht x + C := by
  let a := (d-L.R/2)/2
  have ha : 0 < a := half_pos (sub_pos.mpr hd)
  obtain ⟨C,hc⟩ := controls M.flags M.S M.z
  refine ⟨a,ha,L.R+1+M.W,C,?_⟩
  filter_upwards [M.line_allowance hg hf ha,(L.earnings hg hf).eventually_le_const
    (lt_of_le_of_lt (L.Rg_le hg) (lt_add_one _))] with t hs hu x hx
  have hd' := (div_nonneg L.nn zero_le_two).trans hd.le
  have h₀ := mul_le_mul_of_nonneg_right (logBand hg t).lt.le hd'
  constructor
  · have he := (div_le_iff₀' (exp_pos t)).mp hu
    have ht := hx.top
    rw [logBand_lo] at ht
    linarith only [ht,he,mul_nonneg (logBand hg t).hi_pos.le hd']
  obtain ⟨e,m,hm,hb,hf'⟩ := hc x
  have hh := hx.restrict_height hm hf'
  rw [logBand_lo] at hh h₀
  have h₁ := hs x hx.ne
  dsimp only [a] at h₁ ⊢
  linarith only [hh,hb,h₁,ht_nn x,h₀]

end Task

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
Restriction to any common subband and assembly of a basis from two directions.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
open Spectral
namespace Task
variable {L : Layers ι} {M : Task K L}

lemma RowAt.mono {d' : ℝ} (hx : M.RowAt d D x) (hd : 0 ≤ d') (he : d' ≤ d)
    (h : D' ≤ D) : M.RowAt d' D' x := by
  refine ⟨hx.ne,fun v => ⟨fun hv => flagBox_mono ((hx.fin v).flag hv) h,
    fun hv i => ((hx.fin v).bound hv i).trans (exp_le_exp.mpr (L.amount_anti _ h)),
    (hx.fin v).cross⟩,fun w i => (hx.small w i).trans (exp_le_exp.mpr ?_)⟩
  rw [neg_mul,neg_mul]
  exact neg_le_neg (mul_le_mul (Band.le_iff.mp h).2 he hd D.hi_pos.le)

lemma BasisAt.mono {d' : ℝ} (hx : M.BasisAt d D) (hd : 0 ≤ d') (he : d' ≤ d)
    (h : D' ≤ D) : M.BasisAt d' D' := by
  obtain ⟨b,hb⟩ := hx
  exact ⟨b,fun i => (hb i).mono hd he h⟩

lemma combine (hx : M.RowAt d D x) (hy : M.RowAt d D y) (hne : ht x ≠ ht y) :
    M.BasisAt d D := by
  have h : LinearIndependent K ![x,y] := by
    rw [LinearIndependent.pair_iff' hx.ne]
    rintro a rfl
    have ha : a ≠ 0 := by rintro rfl; exact hy.ne (zero_smul ..)
    exact hne (good_sup.height_smul ha x).symm
  refine ⟨basisOfLinearIndependentOfCardEqFinrank h (by simp [Row]),fun i => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  fin_cases i
  · exact hx
  exact hy

end Task

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
An explicit upper bound on a run of bad bands.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
open Spectral
namespace Task
variable {L : Layers ι} {M : Task K L}

lemma different {a U C c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hg : 0 < g) :
    ∃ N : ℕ, ∀ t ≥ (0:ℝ), ∀ h : ℕ → ℝ,
      (∀ i ≤ N, h i ≤ exp (t+i*g)*U ∧ exp (t+i*g)*a ≤ c*h i + C) →
      ∃ i < N, h i ≠ h (i+1) := by
  obtain ⟨N,hN⟩ := ((tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const hg)).atTop_mul_const ha |>.eventually
      (eventually_gt_atTop (c*U+|C|))).exists
  refine ⟨N,fun t ht h hh => ?_⟩
  by_contra! hrun
  have he (i : ℕ) (hi : i ≤ N) : h 0 = h i := by
    induction i with
    | zero => rfl
    | succ i ih => exact (ih (by omega)).trans (hrun i hi)
  have hu := (hh N le_rfl).2
  rw [← he N le_rfl,exp_add] at hu
  have h₀ := (hh 0 (Nat.zero_le _)).1
  simp only [Nat.cast_zero,zero_mul,add_zero] at h₀
  have hb := mul_lt_mul_of_pos_left hN (exp_pos t)
  simp only [Function.comp_apply] at hb
  have hv := (le_abs_self C).trans (le_mul_of_one_le_left (abs_nonneg C)
    (one_le_exp_iff.mpr ht))
  linarith only [hu,hb,hv,mul_le_mul_of_nonneg_left h₀ hc]

lemma starts (hg : 0 < g) (hb : 0 < g+g) (t : ℝ) :
    logBand hg t ≤ logBand hb t ∧ logBand hg (t+g) ≤ logBand hb t := by
  simp only [Band.le_iff,logBand_lo,logBand_hi,← exp_add,exp_le_exp]
  constructor <;> constructor <;> linarith

end Task

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
A bounded set of offsets always contains an admissible band.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
open Spectral
namespace Task
variable {L : Layers ι} {M : Task K L}

def Often (M : Task K L) (d : ℝ) (hg : 0 < g) :=
  ∃ N : ℕ, ∀ᶠ t in atTop, ∃ i : Fin (N+1), M.BasisAt d (logBand hg (t+i.val*g))

lemma bounded (M : Task K L) (hd : 0 ≤ d) {d' : ℝ} (h' : L.R/2 < d') (he : d ≤ d')
    (hg : 0 < g) (hf : L.Fits (g+g))
    (hs : exp (g+g)*(d+d') < L.Rg (g+g) + (1-exp (g+g))*M.W) :
    M.Often d hg := by
  have hb : 0 < g+g := add_pos hg hg
  obtain ⟨a,ha,U,C,hU⟩ := M.height_range h' hb hf
  obtain ⟨N,hN⟩ := different (U:=U) (C:=C) ha
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Family M.S))) hg
  obtain ⟨B,hB⟩ := M.pair_offer
  obtain ⟨t₀,ht₀⟩ := eventually_atTop.mp
    (hU.and ((M.eventually_clear hb).and (M.budget (C:=B) hb hf hs)))
  refine ⟨N,?_⟩
  filter_upwards [eventually_ge_atTop t₀,eventually_ge_atTop 0] with t ht0 ht'
  let w (i : ℕ) := t+i*g
  have ha' (i) := ht₀ (w i) (ht0.trans (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) hg.le)))
  by_contra! bad
  have h (i : ℕ) (hi : i ≤ N) : ∃ x, M.RowAt d' (logBand hb (w i)) x := by
    obtain ⟨_,hv,hu⟩ := ha' i
    refine (hB _ hv d d' hu).resolve_left fun h => bad ⟨i,by omega⟩ ?_
    exact h.mono hd le_rfl (starts hg hb _).1
  choose! x hx using h
  obtain ⟨i,hi,hn⟩ := hN t ht' (fun i => ht (x i)) (fun i hi => (ha' i).1 _ (hx i hi))
  apply bad ⟨i+1,by omega⟩
  have hw : w (i+1) = w i + g := by simp [w,add_mul,add_assoc]
  apply combine (x:=x i) (y:=x (i+1)) _ _ hn
  · change M.RowAt d (logBand hg (w (i+1))) _
    rw [hw]
    exact (hx i hi.le).mono hd he (starts hg hb _).2
  exact (hx (i+1) hi).mono hd he (starts hg hb _).1

end Task

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
Short bases at bounded gaps, with arbitrarily small fixed bandwidth.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
open Spectral
namespace Task
variable {L : Layers ι} {M : Task K L}

lemma twice_small : Tendsto (fun g : ℝ => g+g) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_,?_⟩
  · have h := (nhdsWithin_le_nhds (s:=Set.Ioi 0) (a:=(0:ℝ)))
    simpa using ((tendsto_id.mono_right h).add (tendsto_id.mono_right h))
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0 < x at hx
  exact add_pos hx hx

lemma often (M : Task K L) (hd : 0 ≤ d) (hd' : d < L.R/2) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ hg : 0 < g, M.Often d hg := by
  let u := (L.R-d+L.R/2)/2
  have h₁ : L.R/2 < u := by dsimp [u]; linarith
  have h₂ : d+u < L.R := by dsimp [u]; linarith
  filter_upwards [twice_small.eventually L.fits,twice_small.eventually (M.approach h₂)]
    with g hf hs hg
  exact M.bounded hd h₁ (hd'.le.trans h₁.le) hg hf hs

lemma cover (M : Task K L) (hd : 0 ≤ d) (hd' : d < L.R/2) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ hg : 0 < g, ∃ C : ℝ, 0 < C ∧
      ∀ R : ℝ, ∃ p : Nat.Primes, R ≤ log p.val ∧
        ∃ m : ℕ, (m : ℝ) ≤ C * log p.val ∧
          ∀ B : ℝ, ∃ t : Fin m → ℝ, (∀ i, B ≤ t i ∧ M.BasisAt d (logBand hg (t i))) ∧
            Covers p (fun i => logBand hg (t i)) := by
  filter_upwards [M.often hd hd'] with g h hg
  obtain ⟨N,hN⟩ := h hg
  exact covering PrimeEstimate.result (fun i : Fin (N+1) => (i.val:ℝ)*g) hg
    (fun t => M.BasisAt d (logBand hg t)) hN

end Task

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
Scalar rows can be taken rational for order data constant on residue classes.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
namespace Scalar
variable {m : ℕ} [NeZero m] (a : (ZMod m)ˣ) (L : Layers ι)

def selected (D : Band) (p : Nat.Primes) :=
  if (p.val:ZMod m) = a then L.level D p else 0

def coin (D : Band) : K := ∏ p ∈ L.primes D, ((p.val:K)⁻¹)^selected a L D p

def income (D : Band) := L.total D (share a)

omit [NeZero m]
lemma coin_ne (D : Band) : (coin a L D:K) ≠ 0 :=
  prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _
    (inv_ne_zero (Nat.cast_ne_zero.mpr p.property.ne_zero))

lemma local_coin (D : Band) (v : FinPlace K) :
    v.abv (coin a L D) = exp (selected a L D v.resPrime * lp v) := by
  rw [coin,map_prod,prod_eq_single v.resPrime]
  · simp [lp,map_pow,v.abv_resPrime,exp_nat_mul,exp_log (prime_pos v.resPrime)]
  · intro p _ h
    have ne : v.resPrime.val ≠ p.val := fun e => h (Subtype.ext e.symm)
    have he : v.abv p.val = 1 := by
      simpa using (v.abv_eq_one_iff p.val).mpr ((v.prime_mem_iff _ p.property).not.mpr ne)
    simp [map_pow,he]
  intro h
  simp [selected,L.level_zero h]

omit [NumberField K] in
lemma high_coin (D : Band) (v : InfinitePlace K) :
    v (coin a L D) = exp (-income a L D) := by
  rw [coin,map_prod,income,Layers.total,← sum_neg_distrib,exp_sum]
  apply prod_congr rfl
  intro p _
  simp [selected,share,exp_neg]
  split <;> simp [exp_nat_mul,exp_log (prime_pos p)]

end Scalar

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
One scalar coefficient for each profile over the reduced residue classes.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
namespace Scalar
variable {m : ℕ} [NeZero m] (a : (ZMod m)ˣ) (L : Layers ι)
variable (A : (ZMod m)ˣ → Layers ι)

def shift (D : Band) : K := ∏ i, coin i (A i) D
def q (D : Band) (p : Nat.Primes) := ∑ i, selected i (A i) D p
def gain (D : Band) := ∑ i, income i (A i) D
def mean := fraction m * ∑ i, (A i).R
def mean_g (g : ℝ) := fraction m * ∑ i, (A i).Rg g

lemma shift_ne (D : Band) : (shift A D:K) ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => coin_ne i (A i) D

lemma shift_low (D : Band) (v : FinPlace K) :
    v.abv (shift A D) = exp (q A D v.resPrime * lp v) := by
  simp only [shift,map_prod,local_coin,q,Nat.cast_sum,sum_mul,exp_sum]

omit [NumberField K] in
lemma shift_high (D : Band) (v : InfinitePlace K) :
    v (shift A D) = exp (-gain A D) := by
  simp only [shift,map_prod,high_coin,gain,← sum_neg_distrib,exp_sum]

lemma q_eq (D : Band) (hp : (a:ZMod m) = p.val) : q A D p = (A a).level D p := by
  rw [q,sum_eq_single a,selected,ite_eq_left hp.symm]
  · intro b _ hn
    exact ite_eq_right fun h => hn (Units.ext (h.symm.trans hp.symm))
  simp

lemma mean_g_lim : Tendsto (mean_g A) (𝓝[>] 0) (𝓝 (mean A)) :=
  (tendsto_finsetSum univ fun i _ => (A i).mass_lim).const_mul _

lemma gain_lim (hg : 0 < g) (hh : ∀ i, (A i).Fits g) :
    Tendsto (fun t => gain A (logBand hg t)/exp t) atTop (𝓝 (mean_g A g)) := by
  have h := tendsto_finsetSum univ fun i _ => (A i).by_class hg (hh i) {i}
  simp only [portion,card_singleton,Nat.cast_one,one_mul,← mul_sum] at h
  have he (i : (ZMod m)ˣ) : groupPay {i} = share i := by funext p; simp [groupPay]
  simpa [gain,income,mean_g,sum_div,he] using h

omit [NumberField K] in
lemma shift_bound (hd : d < mean A) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ hg : 0 < g, ∀ᶠ t : ℝ in atTop,
      ∀ v : InfinitePlace K, v (shift A (logBand hg t)) ≤ exp (-(logBand hg t).hi*d) := by
  have hh : Tendsto (fun g => exp g*d) (𝓝[>] 0) (𝓝 (exp 0*d)) :=
    (continuous_exp.continuousWithinAt (x:=0) (s:=Set.Ioi 0) |>.tendsto).mul_const d
  filter_upwards [eventually_all.mpr fun i => (A i).fits,
    (show ∀ᶠ g in 𝓝[>] (0:ℝ), exp g*d < mean_g A g from
      hh.eventually_lt (mean_g_lim A) (by simpa using hd))] with g ha he hg
  filter_upwards [(gain_lim A hg ha).eventually (lt_mem_nhds he)] with t ht v
  rw [shift_high,exp_le_exp]
  have hu := (lt_div_iff₀ (exp_pos t)).mp ht
  rw [logBand_hi]
  linarith

end Scalar

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
Finite-place coefficient bound for a binary homogeneous form, retaining the exact multiplicities.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
open OrderTriple.Sym Spectral
open scoped Matrix
variable {n : ℕ} {B F : Two K} {c : K} {u : ℝ}

def blend (n : ℕ) (r : Fin 2 → ℝ) (j : N n) := j.val*r 0 + ((n-j.val:ℕ):ℝ)*r 1

lemma product_price (r : Fin 2 → ℝ) (w : Word n) :
    (∏ k, exp (r (w k))) = exp (blend n r (wt w)) := by
  let A : Two ℝ := Matrix.of fun _ i => exp (r i)
  change entry A w w = _
  rw [entry_diag,blend,exp_add,exp_nat_mul,exp_nat_mul]
  rfl

lemma finite_price (r : Fin 2 → ℝ)
    (hb : ∀ i j, v.abv (B i j) ≤ exp (r j)) (i j : N n) :
    v.abv (rep n B i j) ≤ exp (blend n r j) := by
  change v.abv (∑ w ∈ words j, entry B (headWord i) w) ≤ _
  have hw : (words j).Nonempty := ⟨headWord j,by simp [words]⟩
  refine (v.isNonarchimedean.apply_sum_le_sup hw).trans (sup'_le _ _ ?_)
  intro w hw
  rw [← (mem_filter.mp hw).2,← product_price,entry,map_prod]
  exact Finset.prod_le_prod₀ (fun k _ => v.abv.nonneg _) (fun k _ => hb _ _)

def Express (Z U : Matrix (N n) (N n) K) (v : FinPlace K) (r : N n → ℝ) :=
  ∃ C : Matrix (N n) (N n) K, Z = C * U ∧ ∀ i j, v.abv (C i j) ≤ exp (r j)

lemma express (r : Fin 2 → ℝ)
    (hb : ∀ i, ∃ b : Fin 2 → K, (∀ j, v.abv (b j) ≤ exp (r j)) ∧
      ∀ k, B i k = ∑ j, b j * F j k) (hc : v.abv c ≤ exp u) :
    Express (c • rep n B) (rep n F) v (fun j => u + blend n r j) := by
  choose b h₁ h₂ using hb
  let C : Two K := Matrix.of b
  have he : B = C*F := Matrix.ext h₂
  refine ⟨c • rep n C,by rw [he,rep_mul,Matrix.smul_mul],fun i j => ?_⟩
  rw [Matrix.smul_apply,smul_eq_mul,map_mul,exp_add]
  exact mul_le_mul hc (finite_price (B:=C) r h₁ i j) (v.abv.nonneg _) (exp_pos _).le

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
Archimedean price of expanding a monomial and a left inverse for the resulting basis.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
open OrderTriple.Sym Spectral
open scoped Matrix
variable {n : ℕ} {B F : Two K} {c : K} {u : ℝ}

omit [NumberField K] in
lemma high_price (τ : K →+* ℂ) (hb : ∀ i j, ‖τ (B i j)‖ ≤ exp u)
    (i j : N n) :
    ‖τ (rep n B i j)‖ ≤ exp (n*log 2+n*u) := by
  have hc : ((words j).card:ℝ) ≤ (2:ℝ)^n := by
    exact_mod_cast (show (words j).card ≤ 2^n by
      simpa [Word,Fintype.card_fun] using (card_le_univ (words j)))
  change ‖τ (∑ w ∈ words j, entry B (headWord i) w)‖ ≤ _
  rw [map_sum,exp_add,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]
  refine (norm_sum_le _ _).trans (le_trans (b:=∑ _w ∈ words j, exp (n*u)) (sum_le_sum ?_) ?_)
  · intro w _
    rw [entry,map_prod,norm_prod]
    exact (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hb _ _)).trans_eq
      (by simp [exp_nat_mul])
  simpa only [sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right hc (exp_pos (n*u)).le

omit [NumberField K] in
lemma inverse (b : Basis (Fin 2) K (Row K)) (hc : c ≠ 0) (n : ℕ) :
    ∃ C : Matrix (N n) (N n) K, C * (c • rep n (Matrix.of b)) = 1 := by
  let U : Two K := Matrix.of fun i => b.repr ((1:Two K) i)
  have hu : U * Matrix.of b = 1 := by
    ext i j
    simpa [Matrix.mul_apply,U,Finset.sum_apply,Finsupp.linearCombination_apply] using
      congrFun (b.sum_repr ((1:Two K) i)) j
  refine ⟨c⁻¹ • rep n U,?_⟩
  rw [Matrix.smul_mul,Matrix.mul_smul,← rep_mul,hu,rep_one,smul_smul,inv_mul_cancel₀ hc,one_smul]

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
Coordinate descriptions of the powered rows in flag bases and at the Frobenius pole.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
open OrderTriple.Sym Spectral
open scoped Matrix
variable {n : ℕ} {B F : Two K} {c : K} {u : ℝ}

def flagMatrix (A : Spectral.Flag) : Two K := Matrix.of fun i j => (A.mat i j : K)
def flagWeight (A : Spectral.Flag) (j : N n) := (j.val-(n:ℝ)/2)*A.w

lemma flag_price (A : Spectral.Flag) (hu : u ∈ D) (j : N n) :
    blend n (flagRate A D) j ≤ u * flagWeight A j := by
  have h₁ := mul_le_mul_of_nonneg_right hu.1 (show 0 ≤ (j.val:ℝ)*(A.w/2) from
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg A.w_nonneg zero_le_two))
  have h₂ := mul_le_mul_of_nonneg_right hu.2.le (show 0 ≤ ((n-j.val:ℕ):ℝ)*(A.w/2) from
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg A.w_nonneg zero_le_two))
  simp only [blend,flagRate,ite_true,one_ne_zero,ite_false,
    Nat.cast_sub (show j.val ≤ n by omega),flagWeight] at *
  linarith only [h₁,h₂]

lemma flag_expression (A : Spectral.Flag) (hc : v.abv c ≤ 1)
    (hb : ∀ i, (flagBox A D).Contains v (B i)) :
    Express (c • rep n B) (rep n (flagMatrix A)) v (blend n (flagRate A D)) := by
  have he : v.abv c ≤ exp 0 := by rwa [exp_zero]
  suffices Express (c • rep n B) (rep n (flagMatrix A)) v (fun j => 0+blend n (flagRate A D) j) by
    simpa only [zero_add] using this
  apply express _ _ he
  intro i
  obtain ⟨b,hb,h⟩ := hb i
  exact ⟨b,hb,fun k => by simpa [Finset.sum_apply,flagBox,flagMatrix] using congrFun h k⟩

def poleMatrix (z : K) : Two K := !![1,z;0,1]

lemma pole_expression (z : K) (l a : ℕ)
    (hc : v.abv c ≤ exp (l*lp v))
    (hb : ∀ i, v.abv (B i 0) ≤ exp (a*lp v))
    (he : ∀ i, v.abv (B i 1-z*B i 0) ≤ 1) :
    Express (c • rep n B) (rep n (poleMatrix z)) v
      (fun j => ((l+j.val*a:ℕ):ℝ)*lp v) := by
  have hh (j : N n) : ((l+j.val*a:ℕ):ℝ)*lp v =
      l*lp v+blend n ![a*lp v,0] j := by simp [blend]; ring
  simp_rw [hh]
  apply express _ _ hc
  intro i
  refine ⟨![B i 0,B i 1-z*B i 0],fun j => ?_,fun j => ?_⟩
  · fin_cases j
    · exact hb i
    simpa using he i
  fin_cases j <;> simp [Fin.sum_univ_two,poleMatrix]; ring

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
A basis of a symmetric block with specified local coefficients and a uniform archimedean saving.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
open OrderTriple.Sym Spectral
open scoped Matrix
variable {n : ℕ} {B F : Two K} {c : K} {u : ℝ}
variable {L : Layers ι} {M : Task K L} {m : ℕ} [NeZero m] {ι' : Type} [Fintype ι']
  {A : (ZMod m)ˣ → Layers ι'}

def charge (L : Layers ι) (A : (ZMod m)ˣ → Layers ι') (D : Band) (p : Nat.Primes)
    (j : N n) : ℕ := Scalar.q A D p + j.val*L.level D p

structure Block (M : Task K L) (n : ℕ) (A : (ZMod m)ˣ → Layers ι') (d : ℝ) (D : Band) where
  rows : Matrix (N n) (N n) K
  spans : ∃ C : Matrix (N n) (N n) K, C*rows = 1
  flag (v : FinPlace K) : v ∈ M.S →
    Express rows (rep n (flagMatrix (M.flags v))) v (blend n (flagRate (M.flags v) D))
  pole (v : FinPlace K) : v ∉ M.S →
    Express rows (rep n (poleMatrix (frob v M.z))) v
      (fun j => charge L A D v.resPrime j * lp v)
  plain (v : FinPlace K) : v ∉ M.S → L.level D v.resPrime = 0 → Scalar.q A D v.resPrime = 0 →
    ∀ i j, v.abv (rows i j) ≤ 1
  small (τ : K →+* ℂ) (i j) : ‖τ (rows i j)‖ ≤ exp (-D.hi*d)

lemma assemble {r b : ℝ} (h : M.BasisAt r D)
    (hs : ∀ v ∈ M.S, Scalar.q A D v.resPrime = 0)
    (hc : ∀ v : InfinitePlace K, v (Scalar.shift A D) ≤ exp (-D.hi*b))
    (ha : n*log 2 ≤ D.hi*(b+n*r-d)) : Nonempty (Block M n A d D) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨⟨Scalar.shift A D • rep n (Matrix.of f),
    inverse f (Scalar.shift_ne A D) n,fun v hv => ?_,fun v hv => ?_,fun v hv hl hq i j => ?_,
    fun τ i j => ?_⟩⟩
  · exact flag_expression _ (by rw [Scalar.shift_low,hs v hv]; simp)
      (fun i => ((hf i).fin v).flag hv)
  · exact pole_expression _ _ _ (Scalar.shift_low _ _ _).le
      (fun i => ((hf i).fin v).bound hv 0) (fun i => ((hf i).fin v).cross hv)
  · have hh : ∀ i j, v.abv (Matrix.of f i j) ≤ exp ((0 : Fin 2 → ℝ) j) := by
      intro i j
      simpa [Layers.amount,hl] using ((hf i).fin v).bound hv j
    have hz := finite_price (B:=Matrix.of f) _ hh i j
    rw [Matrix.smul_apply,smul_eq_mul,map_mul,Scalar.shift_low,hq]
    simpa [blend] using hz
  · have h₁ := high_price (B:=Matrix.of f) (u:=-D.hi*r) τ
      (fun i j => (hf i).small (.mk τ) j) i j
    have h₂ : ‖τ (Scalar.shift A D)‖ ≤ exp (-D.hi*b) := hc (.mk τ)
    rw [Matrix.smul_apply,smul_eq_mul,map_mul,norm_mul]
    exact (mul_le_mul h₂ h₁ (norm_nonneg _) (exp_pos _).le).trans
      (by rw [← exp_add,exp_le_exp]; linarith only [ha])

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
Keeping zero savings available for scalar blocks of zero mass.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
open OrderTriple.Sym Spectral
open scoped Matrix
variable {n : ℕ} {B F : Two K} {c : K} {u : ℝ}
variable {L : Layers ι} {M : Task K L} {m : ℕ} [NeZero m] {ι' : Type} [Fintype ι']
  {A : (ZMod m)ˣ → Layers ι'}

def delta (L : Layers ι) (n : ℕ) (A : (ZMod m)ˣ → Layers ι') := Scalar.mean A+n*(L.R/2)

lemma discount (A : (ZMod m)ˣ → Layers ι') (hR : 0 < L.R)
    (hd : d = 0 ∨ d < delta L n A) :
    ∀ᶠ r in 𝓝[<] (L.R/2), ∃ b : ℝ, b < Scalar.mean A ∧
      (n = 0 ∧ d = 0 ∨ d < b+n*r) := by
  have hn : 0 ≤ Scalar.mean A :=
    mul_nonneg (by unfold fraction; positivity) (sum_nonneg fun i _ => (A i).nn)
  by_cases h : n = 0 ∧ d = 0
  · exact Eventually.of_forall fun _ => ⟨_,sub_lt_self _ zero_lt_one,Or.inl h⟩
  have hu : d < delta L n A := hd.elim (fun e => e.symm ▸
    (add_pos_of_nonneg_of_pos hn (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero
      (fun he => h ⟨he,e⟩))) (half_pos hR)))) id
  have hi : Tendsto (fun r : ℝ => Scalar.mean A + n*r) (𝓝[<] (L.R/2)) (𝓝 (delta L n A)) :=
    (show ContinuousAt (fun r : ℝ => Scalar.mean A + n*r) (L.R/2) by
      fun_prop).continuousWithinAt
  filter_upwards [hi.eventually (lt_mem_nhds hu)] with r hr
  obtain ⟨b,hb,hb'⟩ := exists_between (show d - n*r < Scalar.mean A by linarith)
  exact ⟨b,hb',Or.inr (by linarith)⟩

omit [NumberField K] in
lemma remove_high (A : (ZMod m)ˣ → Layers ι') (D : Band) (v : InfinitePlace K) :
    v (Scalar.shift A D) ≤ 1 := by
  rw [Scalar.shift_high,exp_le_one_iff,neg_nonpos]
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro p _
  apply mul_nonneg (Nat.cast_nonneg _)
  rw [share]
  split
  · exact (prime_log_pos p).le
  exact le_rfl

lemma spare_cost {r b : ℝ} (hg : 0 < g) (hs : n = 0 ∧ d = 0 ∨ d < b+n*r) :
    ∀ᶠ t : ℝ in atTop, n*log 2 ≤ (logBand hg t).hi*(max 0 b+n*r-d) := by
  rcases hs with ⟨rfl,rfl⟩|hh
  · filter_upwards with t
    simpa using mul_nonneg (logBand hg t).hi_pos.le (le_max_left (0:ℝ) b)
  have he : 0 < max 0 b+n*r-d := by linarith [le_max_right 0 b]
  filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop (n*log 2/(max 0 b+n*r-d)))]
    with t ht
  exact (div_le_iff₀ he).mp (ht.trans (logBand hg t).lt.le)

end OrderTriple.Short
end
