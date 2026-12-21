import Conjectures.Bsd.LfunctionRational.Part03
import Conjectures.Bsd.LfunctionRational.Part07
import Conjectures.Bsd.LfunctionRational.Part12
import Conjectures.Bsd.LfunctionRational.Part19
import Conjectures.Bsd.LfunctionRational.Part28
import Conjectures.Bsd.LfunctionRational.Part61
import Conjectures.Bsd.LfunctionRational.Part62
import Conjectures.Bsd.LfunctionRational.Part63
import Conjectures.Bsd.LfunctionRational.Part67
import Mathlib.NumberTheory.PrimesCongruentOne

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Seal -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open Dance Filter

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {S : Finset Nat.Primes} (b : Breath L S)

def Token.lift (i : K →+* L) : Token K →+ Token L :=
  MonoidHom.toAdditive (Units.map i.toMonoidHom)

omit [NumberField K] [NumberField L] in
lemma Token.lift_raw (i : K →+* L) (x : Token K) : raw (x.lift i) = i x.raw := rfl

namespace Cover
variable {i : K →+* L} {Q : Subgroup (Deck L)} (h : Cover i Q)

omit [NumberField K] in
lemma secure (h : Cover i Q) (x : Token K) (hx : x.lift i ∈ b.U) :
    (⟨x.lift i,hx⟩ : b.U) ∈ b.action.fixed Q :=
  fun g hg ↦ Subtype.ext (Token.ext (h.fix g hg x.raw))

variable (σ : b.action.Plus Q →+ faces.Plus Q)

def signet (h : Cover i Q) (σ : b.action.Plus Q →+ faces.Plus Q) :
    D K →+ b.Mint Q σ :=
  (b.coin Q σ).comp ((tracks.plus Q).comp
    (((fly i).codRestrict (tracks.fixed Q) (h.fly_fixed)).comp (lay S)))

lemma signet_zero (J : D K) :
    h.signet b σ J = 0 ↔
      ∃ x : b.action.fixed Q, σ (b.action.plus Q x) = 0 ∧
        fly i (lay S J) - b.ink x.val ∈ (tracks.sweep Q).range := by
  let w : tracks.fixed Q := ⟨_,h.fly_fixed (lay S J)⟩
  change b.coin Q σ (tracks.plus Q w) = 0 ↔ _
  rw [b.coin_zero]
  have e (x) : b.high Q (b.action.plus Q x) = tracks.plus Q w ↔
      fly i (lay S J) - b.ink x.val ∈ (tracks.sweep Q).range := by
    rw [eq_comm,b.high_plus,← sub_eq_zero,← map_sub,plus_zero]; rfl
  constructor
  · rintro ⟨a,ha,ea⟩
    obtain ⟨x,rfl⟩ := b.action.plus_surj Q a
    exact ⟨x,ha,(e x).mp ea⟩
  · rintro ⟨x,hx,ex⟩; exact ⟨_,hx,(e x).mpr ex⟩

lemma signet_onto (a) : ∃ J, Away (overP K S) J ∧ h.signet b σ J = a := by
  obtain ⟨z,rfl⟩ : ∃ z, b.coin Q σ z = a := QuotientAddGroup.mk'_surjective _ a
  obtain ⟨x,rfl⟩ := tracks.plus_surj Q z
  obtain ⟨J,e⟩ := h.descend _ x.prop
  exact ⟨J.val,J.prop,congrArg (b.coin Q σ) (congrArg (tracks.plus Q)
    (Subtype.ext (show fly i (lay S _) = _ by rwa [lay_self])))⟩

lemma signet_split (v : V K) (gv : Glassy L v.p) (s : Split i v) :
    h.signet b σ v.atom = 0 := by
  obtain ⟨w,rfl⟩ := below_surj i v
  refine (h.signet_zero ..).mpr ⟨0,by simp,lay S w.atom,?_⟩
  simp [h.fly_split S gv w (by simp) s]

lemma signet_div (g : ClearSky L S) (x : Token K) (hx : x.lift i ∈ b.U)
    (z : σ (b.action.plus Q ⟨_,h.secure b x hx⟩) = 0) :
    h.signet b σ (divAdd x) = 0 := by
  refine (h.signet_zero ..).mpr ⟨_,z,?_⟩
  rw [div_token,g.fly_div]
  exact (show _ - lay S (divisor (i x.raw)) ∈ _ by rw [sub_self]; exact zero_mem _)

lemma quotient (g : ClearSky L S) :
    IsSmoothQuot (A := b.Mint Q 0) (overP K S) (h.signet b 0) :=
  ⟨(softSmooth (A := b.Mint Q 0) _).mpr (by
    obtain ⟨r,hr,a⟩ := b.open_ball
    exact ⟨r,hr,fun x hx ↦ h.signet_div b 0 g x (a _ (by
      simpa [Token.lift_raw] using hx.map i)) rfl⟩), h.signet_onto b 0⟩

variable [IsTotallyComplex K]
include h

lemma uniform (g : ClearSky L S) (d : ℕ+) {τ} (gen : Subgroup.zpowers τ = Q) :
    Nat.card (b.Mint Q 0) = Nat.card Q ∧
    Nat.card ((b.turn d).Plus Q) = Nat.card Q := by
  have q := h.quotient b g
  have := q.finite
  have surj : Function.Surjective (0 : b.action.Plus Q →+ faces.Plus Q) := by
    intro x
    refine ⟨0,(plus_trivial ?_ x).symm⟩
    intro w m
    exact ⟨_,rims.sweep_slice Q w ((rims.row_fixed ..).mp m) (fun _ _ ↦ h.rims_free _)⟩
  have up := h.upper q ((V.p_cofinite.eventually (glassy L)).mono fun _ gv ↦
    h.signet_split b 0 _ gv)
  obtain ⟨n,t,e⟩ := b.sharp d Q 0 gen surj up
  have : Subsingleton (b.high Q).ker := ⟨fun _ _ ↦ t rfl⟩
  exact ⟨n,e.trans (by rw [Nat.card_unique (α := (b.high Q).ker),mul_one])⟩

lemma rigid (g : ClearSky L S) (d : ℕ+) {τ} (gen : Subgroup.zpowers τ = Q)
    (z) (comm : ∀ t ∈ Q, Commute z t)
    (x : b.Registry d) (zero : (b.turn d).sweep Q x = 0) :
    b.turn d z x - x ∈ ((b.turn d).delta τ).range := by
  exact ((b.short d).detects Q gen (AddMonoidHom.snd _ _) (fun _ _ ↦ rfl)
    (fun n ↦ ⟨_,rfl,b.print_sweeps d Q 0 n (by simp)⟩)).2
      (h.uniform b g d gen).2.le z comm x zero

end Cover

end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Mesh -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open Module Filter Topology



private lemma rationalizers :
    ∃ f : ℕ → ℝ →ₗ[ℚ] ℚ, ∀ x, Tendsto (fun n ↦ (f n x : ℝ)) atTop (𝓝 x) := by
  let b := Free.chooseBasis ℚ ℝ
  choose u hu using (show ∀ i, ∃ u : ℕ → ℚ, Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝 (b i)) from
    fun i ↦ by
      obtain ⟨u,m,t⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast (b i))
      choose v hv using m
      exact ⟨v, by simpa [hv]⟩)
  refine ⟨fun n ↦ b.constr ℚ (fun i ↦ u i n), ?_⟩
  intro x
  have h : x ∈ Submodule.span ℚ (Set.range b) := by rw [b.span_eq]; trivial
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    simp_rw [Basis.constr_basis]
    exact hu i
  | zero => simp
  | add _ _ _ _ hx hy =>
    simp_rw [map_add,Rat.cast_add]; exact hx.add hy
  | smul r _ _ hx =>
    simp_rw [map_smul, smul_eq_mul, Rat.cast_mul, Rat.smul_def]
    exact tendsto_const_nhds.mul hx

variable {K : Type} [Field K] [NumberField K]

def rails : Move (Deck K) (Arch K) where
  act g σ := σ.comp (g⁻¹.toAlgHom.toRingHom)
  one _ := RingHom.ext fun _ ↦ rfl
  mul _ _ _ := RingHom.ext fun _ ↦ rfl

lemma rails_apply (g : Deck K) (σ : Arch K) (x : K) :
    rails g σ x = σ (g⁻¹ x) := rfl

lemma rails_free (Q : Subgroup (Deck K)) (σ : Arch K) : rails.Free Q σ := by
  intro g _ h
  ext x
  apply σ.injective
  simpa [rails_apply] using (DFunLike.congr_fun h (g x)).symm

lemma mesh_exists : ∃ f : K ≃ₗ[ℚ] (Arch K → ℚ), ∀ g : Deck K, ∀ x : K, ∀ σ,
    f (g x) σ = f x (rails g⁻¹ σ) := by
  let b := (integralBasis K).reindex (HR.archIdx (integralBasis K))
  obtain ⟨u,t⟩ := rationalizers
  let A (n : ℕ) := Matrix.of fun σ i ↦ (u n (hart σ (b i)) : ℝ)
  let B := Matrix.of fun σ i ↦ hart σ (b i)
  have lim : Tendsto A atTop (𝓝 B) :=
    tendsto_pi_nhds.mpr fun σ ↦ tendsto_pi_nhds.mpr fun i ↦ t _
  have ne : B.det ≠ 0 := by
    intro h
    have e := HR.hart_det b
    change |B.det| ^ 2 = _ at e
    simp [h] at e
    exact Algebra.discr_not_zero_of_basis ℚ b (by simpa using e.symm)
  obtain ⟨n,hn⟩ := (lim.eventually
    ((isOpen_ne_fun continuous_id.matrix_det continuous_const).mem_nhds ne)).exists
  have inj : Function.Injective (A n).mulVec := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
  let f : K →ₗ[ℚ] (Arch K → ℚ) := LinearMap.pi fun σ ↦
    (u n).comp ({ hart σ with map_smul' := map_rat_smul (hart σ) } : K →ₗ[ℚ] ℝ)
  have eq (x : K) : (A n).mulVec (fun i ↦ (b.repr x i : ℝ)) = fun σ ↦ (f x σ : ℝ) := by
    funext σ
    calc
      _ = ↑(f (∑ i, b.repr x i • b i) σ) := by
        simp_rw [map_sum,Finset.sum_apply,map_smul, Pi.smul_apply,smul_eq_mul,
          Rat.cast_sum,Rat.cast_mul]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm (f (b i) σ : ℝ) _
      _ = _ := by rw [Basis.sum_repr]
  have hi : Function.Injective f := fun x y e ↦ b.repr.injective
    (Finsupp.ext fun i ↦ Rat.cast_injective (congrFun
      (inj ((eq x).trans (by rw [eq y,e]))) i))
  refine ⟨LinearEquiv.ofInjectiveOfFinrankEq f hi
    (by rw [finrank_fintype_fun_eq_card]; exact finrank_eq_card_basis b), fun g x σ ↦ ?_⟩
  change u n (hart σ (g x)) = u n (hart (rails g⁻¹ σ) x)
  simp [hart, rails_apply]

def mesh : K ≃ₗ[ℚ] (Arch K → ℚ) := mesh_exists.choose

lemma mesh_deck (g : Deck K) (x : K) (σ : Arch K) :
    mesh (g x) σ = mesh x (rails g⁻¹ σ) := mesh_exists.choose_spec ..

def railBasis : Basis (Arch K) ℚ K := Basis.ofEquivFun mesh

lemma mesh_repr (x : K) (σ : Arch K) : railBasis.repr x σ = mesh x σ := rfl

lemma mesh_sum (x : K) : ∑ σ, mesh x σ • railBasis σ = x :=
  railBasis.sum_repr x

lemma mesh_trace (x : K) (σ : Arch K) :
    mesh x σ = Algebra.trace ℚ K (x * railBasis.traceDual σ) := by
  rw [← mesh_repr, ← Algebra.traceForm_apply, ← Basis.traceDual_repr_apply]
  simp
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Grid -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {S : Finset Nat.Primes}
variable {x y : K}

def Grid (S : Finset Nat.Primes) (x : K) : Prop :=
  ∀ σ, Soft S 1 (mesh x σ)

namespace Grid

lemma zero : Grid S (0 : K) :=
  fun σ ↦ by simpa using Soft.zero (S := S) (K := ℚ) zero_le_one

lemma add (hx : Grid S x) (hy : Grid S y) : Grid S (x+y) :=
  fun σ ↦ by simpa using (hx σ).add (hy σ)

lemma neg (hx : Grid S x) : Grid S (-x) :=
  fun σ ↦ by simpa using (hx σ).neg

lemma deck (hx : Grid S x) (g : Deck K) : Grid S (g x) :=
  fun σ ↦ by rw [mesh_deck]; exact hx _

lemma nat (hx : Grid S x) (n : ℕ) : Grid S (x * n) :=
  fun σ ↦ by rw [← nsmul_eq_mul', map_nsmul, Pi.smul_apply,nsmul_eq_mul']; exact (hx σ).mul' (Soft.nat n)

lemma ceiling (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes) :
    ∃ c > 0, ∀ x : K, Grid S x → Soft S c x := by
  obtain ⟨c,hc,b⟩ := Soft.bound S (railBasis (K := K))
  refine ⟨c,hc,fun x hx ↦ ?_⟩
  rw [← mesh_sum x]
  exact Soft.sum hc.le fun σ _ ↦ by rw [Rat.smul_def,mul_comm]; exact (b σ).mul' (hx σ).cast

lemma floor (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes) :
    ∃ c > 0, ∀ x : K, Soft S c x → Grid S x := by
  obtain ⟨c,hc,b⟩ := Soft.shrink S zero_lt_one ((railBasis (K := K)).traceDual)
  exact ⟨c,hc,fun _ hx σ ↦ by rw [mesh_trace]; exact (b hx σ).trace zero_le_one⟩

end Grid

def Lining (S : Finset Nat.Primes) (d : ℕ) (x : K) : Prop :=
  Grid S (x / d)

namespace Lining

variable {d e : ℕ}

lemma zero : Lining S d (0 : K) := by rw [Lining,zero_div]; exact Grid.zero
lemma add (hx : Lining S d x) (hy : Lining S d y) : Lining S d (x+y) := by
  rw [Lining,add_div]; exact Grid.add hx hy
lemma neg (hx : Lining S d x) : Lining S d (-x) := by
  rw [Lining,neg_div]; exact Grid.neg hx
lemma sub (hx : Lining S d x) (hy : Lining S d y) : Lining S d (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma deck (hx : Lining S d x) (g : Deck K) : Lining S d (g x) := by
  simpa [Lining] using Grid.deck hx g

lemma floor (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes) (d : ℕ) :
    ∃ c > 0, ∀ x : K, Soft S c x → Lining S d x := by
  obtain ⟨b,hb,a⟩ := Grid.floor K S
  obtain ⟨c,hc,h⟩ := Soft.shrink S hb (fun _ : Unit ↦ (d : K)⁻¹)
  exact ⟨c,hc,fun _ hx ↦ a _ (by rw [div_eq_mul_inv]; exact h hx ())⟩

lemma lower (he : e ≠ 0) (hx : Lining S (d*e) x) : Lining S d x := by
  simpa [Lining, ← div_div,he] using Grid.nat hx e

lemma mesh_div (d : ℕ) (x : K) (σ : Arch K) :
    mesh (x / d) σ = mesh x σ / d := by
  simpa [Rat.smul_def,div_eq_inv_mul] using congrFun (mesh.map_smul (d : ℚ)⁻¹ x) σ

lemma fixed (Q : Subgroup (Deck K))
    (h : ∀ g ∈ Q, Lining S d (g x - x)) :
    ∃ y : K, Lining S d (y-x) ∧ ∀ g ∈ Q, g y = y := by
  let y := mesh.symm (fun σ ↦ mesh x (rails.base Q σ))
  refine ⟨y,fun σ ↦ ?_,fun g hg ↦ mesh.injective (funext fun σ ↦ ?_)⟩
  · obtain ⟨g,hg,e⟩ := rails.base_rel Q σ
    simpa only [mesh_div,y,map_sub,Pi.sub_apply,mesh_deck,inv_inv,e,LinearEquiv.apply_symm_apply] using h _ (Q.inv_mem hg) σ
  · simp [mesh_deck,y,rails.base_eq Q (Q.inv_mem hg)]

end Lining

structure Weft (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes)
    (c : ℝ) (d : ℕ) : Prop where
  touched : S.Nonempty
  pos : 0 < c
  lt : c < 1
  ne : d ≠ 0
  small {x : K} (Q : Subgroup (Deck K)) : Lining S d x → Soft S c (x / Nat.card Q)
  mul {x y : K} : Lining S d x → Soft S c y → Lining S d (x*y)

theorem weft_pair (K : Type) [Field K] [NumberField K] (hS : S.Nonempty)
    (p : Nat.Primes) {ε : ℝ} (hε : 0 < ε) :
    ∃ c ≤ ε, ∃ d, Weft K S c d ∧ Weft K S c (d*p.val) ∧
      ∀ x y : K, Lining S d x → Soft S c y → Lining S (d*p.val) (x*y) := by
  obtain ⟨m,hm,b⟩ := Grid.ceiling K S
  obtain ⟨r,hr,a⟩ := Lining.floor K S p.val
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min (lt_min hε zero_lt_one) (div_pos hr hm))
  obtain ⟨⟨ce,cl⟩,cs⟩ := (lt_min_iff.trans (and_congr_left' lt_min_iff)).mp hc'
  obtain ⟨u,hu,g⟩ := Soft.shrink S hc (fun Q : Subgroup (Deck K) ↦ (Nat.card Q : K)⁻¹)
  obtain ⟨d,hd,t⟩ := Soft.tiny_nat S (div_pos hu hm)
  have small {x : K} (Q : Subgroup (Deck K)) (hx : Lining S d x) :
      Soft S c (x / Nat.card Q) := by
    rw [div_eq_mul_inv]
    exact g (by simpa [mul_div_cancel₀ _ hm.ne',hd.ne'] using (b _ hx).mul t.cast) Q
  have mul {x y : K} (hx : Lining S d x) (hy : Soft S c y) :
      Lining S (d*p.val) (x*y) := by
    rw [Lining,Nat.cast_mul,← div_div, mul_div_right_comm]
    exact a _ (((b _ hx).mul hy).mono ((lt_div_iff₀' hm).mp cs).le)
  have hp := p.prop.ne_zero
  exact ⟨c,ce.le,d,
    ⟨hS,hc,cl,hd.ne',small, fun hx hy ↦ (mul hx hy).lower hp⟩,
    ⟨hS,hc,cl,mul_ne_zero hd.ne' hp,fun Q hx ↦ small Q (hx.lower hp),fun hx ↦ mul (hx.lower hp)⟩,
    fun _ _ ↦ mul⟩

namespace Weft

variable {c : ℝ} {d : ℕ} (w : Weft K S c d)
include w

lemma soft (hx : Lining S d x) : Soft S c x := by
  simpa using w.small ⊥ hx

lemma calm (hx : Lining S d (x-1)) : Calm S x :=
  (w.soft hx).calm w.lt

lemma soft_ne (hx : Soft S c (x-1)) : x ≠ 0 := (hx.calm w.lt).ne w.touched

lemma mul_one (hx : Lining S d x) (hy : Soft S c (y-1)) : Lining S d (x*y) := by
  simpa [mul_sub] using (w.mul hx hy).add hx

lemma div_one (hx : Lining S d x) (hy : Soft S c (y-1)) : Lining S d (x/y) := by
  rw [div_eq_mul_inv]
  exact w.mul_one hx (by simpa [sub_div,w.soft_ne hy] using (hy.div (hy.calm w.lt)).neg)

lemma ratio (hx : Lining S d (x-y)) (hy : Soft S c (y-1)) : Lining S d (x/y-1) := by
  simpa [sub_div,w.soft_ne hy] using w.div_one hx hy

lemma unit_mul (hx : Lining S d (x-1)) (hy : Lining S d (y-1)) : Lining S d (x*y-1) := by
  rw [show x*y-1 = (x-1)*y+(y-1) by ring]
  exact (w.mul_one hx (w.soft hy)).add hy

lemma unit_inv (hx : Lining S d (x-1)) : Lining S d (x⁻¹-1) := by
  simpa using w.ratio (x := 1) (by simpa using hx.neg) (w.soft hx)

end Weft

end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Puff -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {S : Finset Nat.Primes}

namespace Weft

variable {c : ℝ} {d : ℕ} (w : Weft K S c d)

def gust (w : Weft K S c d) : AddSubgroup (Token K) where
        carrier := {x | Lining S d (x.raw-1)}
        zero_mem' := by simpa using (Lining.zero (K := K) (S := S) (d := d))
  /- -/ add_mem' := fun hx hy ↦ w.unit_mul hx hy
        neg_mem' {x} hx := by change Lining _ _ _; rw [Token.neg]; exact w.unit_inv hx

lemma gust_stable : tokens.Stable w.gust := by
  intro g x hx
  change Lining _ _ _
  simpa using Lining.deck hx g

lemma lifted (Q : Subgroup (Deck K)) : (tokens.sub w.gust_stable).Clear Q := by
  intro b hb
  let := Fintype.ofFinite Q
  let f (g : Q) := (b g).val.raw
  have hf g : Lining S d (f g - 1) := (b g).2
  have mul (g h : Q) : f (g*h) = f g * g.val (f h) := by
    unfold f; rw [hb]; rfl
  have pos : (Nat.card Q : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let y := (∑ g, f g) / (Nat.card Q : K)
  have close : Soft S c (y-1) := by
    rw [show y-1 = ∑ g : Q, (f g - 1) / Nat.card Q by
      simp [y, ← Finset.sum_div,Finset.sum_sub_distrib,sub_div,
        ← Nat.card_eq_fintype_card,pos]]
    exact Soft.sum w.pos.le fun g _ ↦ w.small Q (hf g)
  have ne := w.soft_ne close
  have eq (g : Q) : f g * g.val y = y := by
    unfold y
    rw [map_div₀,map_natCast,map_sum,mul_div_assoc',Finset.mul_sum]
    simp_rw [← mul]
    rw [show ∑ h, f (g*h) = _ from Equiv.sum_comp (Equiv.mulLeft g) f]
  have inv (g : Q) : Lining S d (g.val y - y) := by
    have soft : Soft S c (g.val y - 1) := by
      simpa using close.map g.val.toAlgHom.toRingHom
    simpa [sub_mul, eq] using (w.mul_one (hf g) soft).neg
  obtain ⟨x,hx,fix⟩ := Lining.fixed Q (fun g hg ↦ inv ⟨g,hg⟩)
  have hy := w.ratio hx close
  have hy' := w.soft_ne (w.soft hy)
  refine ⟨⟨Token.of _ hy',hy⟩, fun g ↦ ?_⟩
  rw [eq_sub_iff_add_eq]
  apply Subtype.ext
  apply Token.ext
  change f g * (x/y) = g.val (x/y)
  rw [map_div₀,fix _ g.2,← mul_div_assoc]
  exact (div_eq_div_iff ne ((map_ne_zero _).mpr ne)).mpr (by rw [mul_comm (f g),mul_assoc,eq])

end Weft

open North Filter Topology

lemma hush (S : Finset Nat.Primes) {n : ℕ} (hn : 0 < n) :
    ∃ r > 0, ∀ p ∈ S, ∀ x : QL p, x^n = 1 → ‖x - 1‖ ≤ r → x = 1 := by
  have e : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ p ∈ S, ∀ x ∈ (Polynomial.nthRoots n (1 : QL p)).toFinset,
      ‖x-1‖ ≤ r → x = 1 := (eventually_all_finset _).mpr fun p _ ↦
    (eventually_all_finset _).mpr fun x _ ↦ by
      by_cases h : x=1
      · exact Eventually.of_forall fun _ _ ↦ h
      · exact (eventually_nhdsWithin_of_eventually_nhds
          (gt_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr h)))).mono
            fun _ le hi ↦ (le.not_ge hi).elim
  obtain ⟨r,b,pos⟩ := (e.and self_mem_nhdsWithin).exists
  exact ⟨r,pos,fun p hp x hx ↦ b p hp x (by simpa [Polynomial.mem_nthRoots hn])⟩

namespace Weft

def Precise (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes) (r : ℝ) : Prop :=
  ∀ x : Scroll K, Soft S r (x.1.raw - 1) → divAdd x.1 = 0 → etch x = 0 → x = 0

lemma precise (K : Type) [Field K] [NumberField K] (hS : S.Nonempty) :
    ∃ r > 0, Precise K S r := by
  obtain ⟨n,hn,k⟩ := etch_kill (K := K)
  obtain ⟨r,hr,u⟩ := hush S hn
  obtain ⟨p,hp⟩ := hS
  obtain ⟨a⟩ : Nonempty (Emb K) := inferInstance
  refine ⟨r,hr,fun x hx dx ex ↦ ?_⟩
  have eq := k _ dx ex
  have fst : x.1.raw^n = 1 := congrArg (fun y : Scroll K ↦ y.1.raw) eq
  refine Prod.ext (Token.ext (a.injective ((via p).injective ?_))) ?_
  · change via p (a x.1.raw) = via p (a 1)
    rw [map_one,map_one]
    exact u p hp _ (by rw [← map_pow, ← map_pow, fst,map_one,map_one]) (by simpa using hx hp a)
  · simpa [hn.ne'] using congrArg Prod.snd eq

variable {c : ℝ} {d : ℕ}

def breath (w : Weft K S c d) (h : Precise K S c) : Breath K S where
  U := w.gust
  stable := w.gust_stable
  calm _ hx := w.calm hx
  open_ball := by
    obtain ⟨r,hr,a⟩ := Lining.floor K S d
    exact ⟨r,hr,fun _ ↦ a _⟩
  rises := w.lifted
  faithful x hx := h x (w.soft hx)

end Weft



structure Puff (b b' : Breath K S) (p : Nat.Primes) where
  le : b'.U ≤ b.U
  π : b.U →+ (Arch K → ZMod p)
  sync : b.action.Sync (rails.row (ZMod p)) π
  surj : Function.Surjective π
  test (x : b.U) : π x = 0 ↔ x.val ∈ b'.U

def pebble (p : Nat.Primes) (x : ℚ) : ZMod p :=
  if h : ‖(x : ℚ_[p])‖ ≤ 1 then PadicInt.toZMod ⟨(x:ℚ_[p]),h⟩ else 0

lemma pebble_nat (p : Nat.Primes) (n : ℕ) : pebble p n = n := by
  rw [pebble,dite_eq_left (by simpa using IsUltrametricDist.norm_natCast_le_one ℚ_[p] n),
    ← map_natCast PadicInt.toZMod]
  congr 1

lemma pebble_add {p} (hp : p ∈ S) {x y : ℚ} (hx : Soft S 1 x) (hy : Soft S 1 y) :
    pebble p (x+y) = pebble p x + pebble p y := by
  unfold pebble
  rw [dite_eq_left (Soft.rat.mp (hx.add hy) p hp), dite_eq_left (Soft.rat.mp hx p hp),
      dite_eq_left (Soft.rat.mp hy p hp)]
  rw [show (⟨((x + y : ℚ) : ℚ_[p]), Soft.rat.mp (hx.add hy) p hp⟩ : ℤ_[p]) =
      ⟨↑x, Soft.rat.mp hx p hp⟩ + ⟨↑y, Soft.rat.mp hy p hp⟩ from Subtype.ext (Rat.cast_add x y)]
  exact map_add _ _ _

lemma pebble_zero {p} (hp : p ∈ S) {x : ℚ} (hx : Soft S 1 x) :
    pebble p x = 0 ↔ Soft S 1 (x / p.val) := by
  rw [pebble, dite_eq_left (Soft.rat.mp hx p hp)]
  refine (RingHom.mem_ker (f := PadicInt.toZMod (p := p.val))).symm.trans ?_
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
  rw [Soft.rat (x := _/_)]
  suffices local_ : _ ↔ ‖((x / p.val : ℚ) : ℚ_[p])‖ ≤ 1 from local_.trans
    ⟨fun b q hq ↦ by
      by_cases e : q = p
      · subst q; exact b
      rw [Rat.cast_div,Rat.cast_natCast,norm_div, Padic.norm_natCast_eq_one_iff.mpr
        ((Nat.coprime_primes q.prop p.prop).mpr (e ∘ Subtype.ext)), div_one]
      exact Soft.rat.mp hx q hq, fun b ↦ b p hp⟩
  rw [Rat.cast_div,Rat.cast_natCast,norm_div,div_le_one (norm_pos_iff.mpr
    (Nat.cast_ne_zero.mpr p.prop.ne_zero)),Padic.norm_p]
  convert (PadicInt.norm_le_pow_iff_mem_span_pow
    (⟨(x : ℚ_[p]), Soft.rat.mp hx p hp⟩ : ℤ_[p]) 1).symm using 1
  · simp
  · simp only [Nat.cast_one, zpow_neg, zpow_one]; rfl

lemma puff_exists (K : Type) [Field K] [NumberField K] {p} (hp : p ∈ S)
    {r : ℝ} (hr : 0 < r) :
    ∃ b b' : Breath K S, b.Thin r ∧ Nonempty (Puff b b' p) := by
  have hS : S.Nonempty := ⟨p,hp⟩
  obtain ⟨t,ht,k⟩ := Weft.precise K hS
  obtain ⟨c,hc,d,w,w',mul⟩ := weft_pair K hS p (lt_min hr ht)
  have precise : Weft.Precise K S c := fun x hx ↦ k x (hx.mono (le_min_iff.mp hc).2)
  let b := w.breath precise
  let b' := w'.breath precise
  let f (x : K) (σ : Arch K) : ZMod p := pebble p (mesh (x/d) σ)
  have add {x y} (hx : Lining S d x) (hy : Lining S d y) :
      f (x+y) = f x + f y := funext fun σ ↦ by
    unfold f
    rw [add_div,map_add,Pi.add_apply]
    exact pebble_add hp (hx σ) (hy σ)
  have zero {x} (hx : Lining S d x) :
      f x = 0 ↔ Lining S (d*p.val) x := by
    rw [Lining,Nat.cast_mul,← div_div,Grid,funext_iff]
    exact forall_congr' fun σ ↦ by
      unfold f
      rw [Pi.zero_apply,pebble_zero hp (hx σ), Lining.mesh_div p.val]
  have add' {x y} (hx : x ∈ b.U) (hy : y ∈ b.U) :
      f ((x+y).raw-1) = f (x.raw-1) + f (y.raw-1) := by
    change Lining S d _ at hx hy
    have v := mul _ _ hx (w.soft hy)
    have v0 := v.lower p.prop.ne_zero
    rw [Token.add,show x.raw*y.raw-1 = x.raw-1+(y.raw-1)+(x.raw-1)*(y.raw-1) by ring,
      add (hx.add hy) v0,add hx hy,(zero v0).mpr v,add_zero]
  refine ⟨b,b', fun _ hx ↦ (w.soft hx).mono (le_min_iff.mp hc).1, ⟨{
    le := fun _ h ↦ Lining.lower p.prop.ne_zero h
    π := {
      toFun := fun x ↦ f (x.val.raw - 1)
      map_zero' := (zero b.U.zero_mem).mpr b'.U.zero_mem
      map_add' := fun x y ↦ add' x.2 y.2
    }
    test := fun x ↦ zero x.2
    sync := fun g x ↦ funext fun σ ↦ ?_
    surj := ?_
  }⟩⟩
  · change f (g x.val.raw - 1) σ = f _ _
    unfold f
    rw [← mesh_deck,map_div₀ g,map_sub g,map_one g,map_natCast g]
  · intro z
    let y := mesh.symm (fun σ ↦ ((z σ).val : ℚ))
    let x := y*d + 1
    have e : (x-1)/d = y := by simp [x,w.ne]
    have hx : Lining S d (x-1) := fun σ ↦ by
      simp only [e,y,LinearEquiv.apply_symm_apply]; exact Soft.nat _
    refine ⟨⟨Token.of x (w.soft_ne (w.soft hx)),hx⟩,funext fun σ ↦ ?_⟩
    change f (x-1) σ = z σ
    simp only [f,e,y,LinearEquiv.apply_symm_apply,pebble_nat,ZMod.natCast_zmod_val]

lemma breath_exists (K : Type) [Field K] [NumberField K] (hS : S.Nonempty)
    {r : ℝ} (hr : 0 < r) : ∃ b : Breath K S, b.Thin r := by
  obtain ⟨b,_,t,_⟩ := puff_exists K hS.choose_spec hr
  exact ⟨b,t⟩

end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Footprint -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open Filter
variable {K : Type} [Field K] [NumberField K]

lemma over_mono {S T : Finset Nat.Primes} (h : S ⊆ T) : overP K S ⊆ overP K T :=
  fun _ m ↦ mem_over.mpr (h (mem_over.mp m))

namespace Hum
variable {χ η : Hum K} {S T : Finset Nat.Primes}
  {A B : Type} [AddCommGroup A] [AddCommGroup B] {q : D K →+ A} {r : D K →+ B}

structure Footprint (χ : Hum K) (S : Finset Nat.Primes) (q : D K →+ A) : Prop where
  quotient : IsSmoothQuot (overP K S) q
  card : Nat.card A = χ.order
  zero (v : V K) : v.p ∉ S → χ.ping v = 0 → q v.atom = 0

lemma Footprint.mono (h : χ.Footprint S q) (s : S ⊆ T) : χ.Footprint T q :=
  ⟨h.quotient.mono (over_mono s),h.card,fun v hv ↦ h.zero v (mt (@s _) hv)⟩

section
variable [IsTotallyComplex K]

lemma density_ping (χ : Hum K) :
    Density (fun v ↦ χ.ping v = 0) (χ.order : ℝ)⁻¹ := by
  obtain ⟨L,f,n,i,Q,h⟩ := χ.amplify
  have := night i
  rw [← h.card]
  exact h.cover.density_split.congr ((V.p_cofinite.eventually χ.usual).mono (fun _ ↦ h.split _))

lemma footprint (ns : S.Nonempty) (hχ : χ.On S) :
    ∃ (A : Type) (_ : AddCommGroup A) (q : D K →+ A), χ.Footprint S q := by
  obtain ⟨L,f,n,i,Q,h⟩ := χ.amplify
  obtain ⟨_,gen⟩ := h.cyclic
  obtain ⟨b,-⟩ := breath_exists L ns one_pos
  have g : ClearSky L S := fun _ e ↦ h.glass (hχ _ e)
  exact ⟨b.Mint Q 0, inferInstance, h.cover.signet b 0, h.cover.quotient b g,
    (h.cover.uniform b g 1 gen).1.trans h.card,
    fun v hv z ↦ h.cover.signet_split b 0 v (g _ hv) ((h.split v (hχ _ hv)).mpr z)⟩

lemma Footprint.transfer (h : χ.Footprint S q) (k : η.Footprint S r)
    (smooth : Smooth (overP K S) (χ.tint - η.tint))
    {J : D K} (hj : Away (overP K S) J) (agree : χ.tint J = η.tint J)
    (hz : q J = 0) : r J = 0 := by
  have e := V.p_cofinite (K := K) |>.eventually (fresh S)
  obtain ⟨v,⟨_,z,m⟩,hv⟩ := ((h.quotient.meet χ.density_ping
    (e.mono fun _ hv ↦ h.zero _ hv) (by rw [h.card])
    (smooth.prod k.quotient.smooth) hj hz).and_eventually e).exists
  rw [← show r v.atom = r J from congrArg Prod.snd m]
  refine k.zero v hv ?_
  simpa [agree, atom,z] using congrArg Prod.fst m

lemma quot_of_smooth (h : Smooth (overP K S) χ.tint) :
    IsSmoothQuot (overP K S) χ.palette := by
  let t := overP K S
  have z : Smooth t χ.palette :=
    let ⟨n,p⟩ := h; ⟨n, fun x hx ↦ Subtype.ext (p x hx)⟩
  let F := awayImage t χ.palette
  have le : (Nat.card F : ℝ)⁻¹ ≤ (χ.order : ℝ)⁻¹ :=
    (z.toImage_quot.density 0).le χ.density_ping ((fresh t).mono fun v hv _ e ↦ by
      rw [← χ.atom, ← χ.palette_val, ← (Away.atom hv).toImage_val,e]
      rfl)
  have card : Nat.card χ.tones ≤ Nat.card F := by
    rw [inv_le_inv₀ (by exact_mod_cast Nat.card_pos) (by exact_mod_cast χ.order_pos)] at le
    exact_mod_cast le
  have eq : F = ⊤ := AddSubgroup.eq_of_le_of_card_ge le_top (by simpa)
  exact ⟨z,fun a ↦ (show a ∈ F by rw [eq]; trivial)⟩

end

lemma Footprint.promote (h : χ.Footprint S q)
    (dead : ∀ J, Away (overP K S) J → χ.tint J = 0 → q J = 0) :
    IsSmoothQuot (overP K S) χ.palette := by
  have := h.quotient.finite
  choose f away right using h.quotient.onto
  let j := χ.palette ∘ f
  have ret (J) (hj : Away (overP K S) J) (a) (e : χ.palette J = j a) : q J = a :=
    let z := dead _ (hj.sub (away a)) (by
      rw [map_sub,sub_eq_zero]
      exact congrArg Subtype.val e)
    by simpa only [map_sub,right,sub_eq_zero] using z
  have inj : Function.Injective j :=
    fun a b e ↦ (right a).symm.trans (ret _ (away a) b e)
  have onto : Function.Surjective j := by
    let := Fintype.ofFinite A
    let := Fintype.ofFinite χ.tones
    exact ((Fintype.bijective_iff_injective_and_card j).mpr ⟨inj,
      by simpa only [order,Nat.card_eq_fintype_card] using h.card⟩).2
  have hit (J) (hj : Away (overP K S) J) : χ.palette J = j (q J) :=
    let ⟨_,e⟩ := onto (χ.palette J); by rw [ret J hj _ e.symm,e]
  constructor
  · obtain ⟨n,k⟩ := h.quotient.smooth
    exact ⟨n, fun x hx ↦ by
      rw [hit _ (by simpa [deep_bad] using hx.away), k x hx,
        ← map_zero q, ← hit 0 (Away.zero _),map_zero]⟩
  · intro y
    obtain ⟨a,rfl⟩ := onto y
    exact ⟨_,away a,rfl⟩

end Hum
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Salute -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open North Topology Filter

def salute (n : ℕ) [NeZero n] : GQ →* (ZMod n)ˣ :=
  (Auto.UnitHat.res n).comp cyclHat

variable (n : ℕ) [NeZero n]

def locked : Finset Nat.Primes := (Nat.primeFactors n).attach.image
  (fun p ↦ (⟨p.val,Nat.prime_of_mem_primeFactors p.prop⟩ : Nat.Primes))

lemma mem_locked {p : Nat.Primes} : p ∈ locked n ↔ p.val ∣ n := by
  unfold locked
  refine Finset.mem_image.trans ?_
  constructor
  · rintro ⟨q,-,rfl⟩
    exact (Nat.mem_primeFactors.mp q.prop).2.1
  · exact fun h ↦ ⟨⟨p.val,Nat.mem_primeFactors.mpr ⟨p.prop,h,NeZero.ne n⟩⟩,
      Finset.mem_attach .., rfl⟩

lemma locked_prime (p : Nat.Primes) : locked p.val = {p} := by
  ext q
  rw [mem_locked, Finset.mem_singleton, Nat.prime_dvd_prime_iff_eq q.prop p.prop]
  exact Subtype.ext_iff.symm

lemma continuous_salute : Continuous (salute n) :=
  (Auto.UnitHat.continuous_res n).comp continuous_cyclHat

lemma salute_prime (p : Nat.Primes) : salute p.val = cycl₁ p :=
  DFunLike.ext _ _ fun g ↦ Auto.UnitHat.res_prime p (cyclHat g)

lemma salute_ball :
    ∃ r : ℝ, 0 < r ∧ ∀ (g : GQ) (a : ℤ),
      (∀ p ∈ locked n, ‖(cycl p g : ℤ_[p]) - a‖ ≤ r) →
      (salute n g : ZMod n) = a := by
  let f (p : Nat.Primes) := Auto.residue p (n.factorization p.val)
  have ev : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ p ∈ locked n,
      ∀ x : ℤ_[p], ‖x‖ ≤ r → f p x = 0 := by
    refine (Finset.eventually_all _).mpr fun p _ ↦ ?_
    have c : Continuous (f p) := continuous_toZModPow _
    have e : ∀ᶠ x in 𝓝 0, f p x = 0 :=
      c.continuousAt.eventually (show ∀ᶠ x in 𝓝 (f p 0), x = 0 by simp)
    obtain ⟨t,pos,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp e
    exact ((ge_mem_nhds pos).filter_mono nhdsWithin_le_nhds).mono
      fun _ le x hx ↦ h (by simpa using hx.trans le)
  obtain ⟨r,pos,h⟩ := (Eventually.and (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin) ev).exists
  refine ⟨r,pos,fun g a small ↦ ?_⟩
  change Auto.ZHat.res n _ = _
  rw [← map_intCast (Auto.ZHat.res n),Auto.ZHat.res_eq_iff]
  intro p
  rw [Pi.intCast_apply]
  by_cases hp : p ∈ locked n
  · exact sub_eq_zero.mp (by rw [← map_sub]; exact h p hp _ (small p hp))
  · rw [mem_locked] at hp
    rw [Nat.factorization_eq_zero_of_not_dvd hp]
    have : Subsingleton (ZMod (p.val ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _

lemma salute_int (g : GQ) (a : ℤ)
    (h : ∀ p ∈ locked n, (cycl p g : ℤ_[p]) = a) :
    (salute n g : ZMod n) = a :=
  let ⟨_,pos,f⟩ := salute_ball n
  f g a (fun p hp ↦ by simpa [h p hp] using pos.le)

lemma salute_inertia {p : Nat.Primes} (h : p ∉ locked n) {g : GLoc p} (hg : g ∈ inertia p) :
    salute n (loc p g) = 1 := Units.ext <| by
  simpa using salute_int n (loc p g) 1
    (fun q hq ↦ by rw [cycl_unram (ne_of_mem_of_not_mem hq h) hg]; simp)

lemma salute_frob {p : Nat.Primes} (h : p ∉ locked n) :
    (salute n (loc p (frob p)) : ZMod n) = p := by
  simpa using salute_int n (loc p (frob p)) p.val
    (fun q hq ↦ by rw [cycl_frob (ne_of_mem_of_not_mem hq h)]; simp)
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Tag -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North Topology Filter
open scoped ComplexOrder ComplexConjugate
variable {K : Type} [Field K] [NumberField K]

lemma norm_QB (x : K) :
    algebraMap ℚ QB (Algebra.norm ℚ x) = ∏ a : Emb K, a x := by
  rw [Algebra.norm_eq_prod_embeddings]
  exact (Fintype.prod_equiv Emb.alg _ _ (fun _ ↦ rfl)).symm

lemma norm_nn [IsTotallyComplex K] (x : K) : 0 ≤ Algebra.norm ℚ x := by
  let c : Equiv.Perm (Emb K) := MulAction.toPerm conjInf
  have cc (a) : c (c a) = a := by
    change conjInf • conjInf • a = a
    rw [← mul_smul, ← pow_two, conjInf_sq,one_smul]
  let i := Fintype.equivFin (Emb K)
  let f (a : Emb K) := if i (c a) < i a then arch (a x) else 1
  have pair (a) : f a * conj (f (c a)) = arch (a x) := by
    have ne : c a ≠ a := dark.mp ‹_› a
    rcases lt_or_gt_of_ne (i.injective.ne ne) with e|e
    · simp [f,e,cc,not_lt.mpr e.le]
    · have mirror : arch (c a x) = (starRingEnd ℂ) (arch (a x)) := arch_conjInf _
      simp [f,e,cc,not_lt.mpr e.le,mirror]
  have : 0 ≤ arch (algebraMap ℚ QB (Algebra.norm ℚ x)) := by
    rw [norm_QB,map_prod]
    simp_rw [← pair]
    rw [Finset.prod_mul_distrib, ← map_prod, Equiv.prod_comp c f, Complex.mul_conj]
    exact ⟨Complex.normSq_nonneg _,rfl⟩
  simpa using this.1

variable {S : Finset Nat.Primes}

lemma Soft.prod_near {L : Type} [Field L] {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    {ι} (s : Finset ι) (f : ι → L) (h : ∀ i, Soft S r (f i - 1)) :
    Soft S r ((∏ i ∈ s, f i)-1) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,sub_self]; exact .zero hr
  | @insert i s e ih =>
    rw [Finset.prod_insert e, show ∀ a b : L, a*b-1=(a-1)+(b-1)*a from fun _ _ ↦ by ring]
    exact (h i).add (ih.mul' ((h i).calm hr').soft)

lemma Soft.norm_near {x : K} {r : ℝ} (h : Soft S r (x-1)) (hr : 0 ≤ r) (hr' : r < 1) :
    Soft S r (Algebra.norm ℚ x - 1) := by
  have lift : Soft S r (algebraMap ℚ QB (Algebra.norm ℚ x - 1)) := by
    rw [map_sub,map_one,norm_QB]
    exact prod_near hr hr' _ _ (fun i ↦ by simpa using h.map i.hom)
  intro p hp a
  rw [show a = (algebraMap ℚ QB : Emb ℚ) from Subsingleton.elim (α := ℚ →+* QB) ..]
  exact lift hp (RingHom.id _)

structure Tag where
  n : ℕ+
  key : Additive (ZMod n)ˣ →+ Phase

namespace Tag
variable (t : Tag)

def bad := locked t.n
def say (g : GQ) := t.key (.ofMul (salute t.n g))

lemma say_one : t.say 1 = 0 := by simp [say]
lemma say_mul (g h : GQ) : t.say (g*h) = t.say g + t.say h := by simp [say]
lemma say_inv (g : GQ) : t.say g⁻¹ = -t.say g := by simp [say]

def hum (K : Type) [Field K] : Hum K where
  val _ := t.say
  mul _ _ := say_mul ..
  move _ _ _ := by rw [say_mul, say_mul, say_inv]; abel
  quiet _ := by
    filter_upwards [(continuous_salute t.n).continuousAt.eventually
      (show ∀ᶠ x in 𝓝 (salute t.n 1), x = 1 by simp)] with g e _
    simp [say,e]

omit [NumberField K] in
lemma pure {p} (g : Glassy K p) (hp : p ∉ t.bad) : (t.hum K).Pure p := by
  intro x hx a
  refine ⟨g x hx a,?_⟩
  change t.say _ = 0
  simp [say,salute_inertia _ hp hx]

lemma ping (v : V K) (g : Glassy K v.p) :
    (t.hum K).ping v = t.say (fr v.p ^ v.f) := by
  rw [Hum.ping,ite_eq_left g]; rfl


lemma calls (g : ClearSky K S) {J : D K} (hj : Away (overP K S) J) :
    ∃ x : GQ, (∀ p ∈ S, ((cycl p x : ℤ_[p]) : ℚ_[p]) = J.norm) ∧
      (t.hum K).tint J = t.say x := by
  apply D.span_ind J
  · exact ⟨1,by simp,by simp [say_one]⟩
  · rintro I J ⟨x,e,a⟩ ⟨y,f,b⟩
    exact ⟨x*y,fun p hp ↦ by simp [D.norm_add,e p hp,f p hp],by rw [map_add,a,b,say_mul]⟩
  · rintro I ⟨x,e,a⟩
    refine ⟨x⁻¹,fun p hp ↦ ?_,by rw [map_neg,a,say_inv]⟩
    rw [map_inv,D.norm_neg,Rat.cast_inv, ← e p hp]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← PadicInt.coe_mul, Units.inv_mul, PadicInt.coe_one]
  · intro v hv
    have fresh : v.p ∉ S := mt mem_over.mpr (hj.notMem hv)
    refine ⟨_,fun p hp ↦ ?_, (t.hum K).atom v |>.trans (t.ping v (g _ fresh))⟩
    rw [map_pow,Units.val_pow_eq_pow_val,fr,cycl_frob (ne_of_mem_of_not_mem hp fresh),D.norm_atom]
    simp [v.q_eq]

lemma smooth [IsTotallyComplex K] (g : ClearSky K S) (le : t.bad ⊆ S) :
    Smooth (overP K S) (t.hum K).tint := by
  obtain ⟨r,pos,s⟩ := salute_ball t.n
  let d := min r (1/2)
  have pd : 0 < d := lt_min pos (by norm_num)
  have d1 : d < 1 := (min_le_right ..).trans_lt (by norm_num)
  obtain ⟨n,h⟩ := soft_of_near K S pd
  refine ⟨n,fun x hx ↦ ?_⟩
  obtain ⟨y,e,a⟩ := t.calls g (J := divisor x.val) (by simpa using hx.away)
  rw [a]
  have f := s y 1 (fun p hp ↦ by
    have b := Soft.rat.mp ((h _ hx).norm_near pd.le d1) p (le hp)
    have z := e p (le hp)
    rw [D.norm_divisor x,abs_of_nonneg (norm_nn _)] at z
    change ‖(((cycl p y : ℤ_[p]) - (↑(1:ℤ))) : ℤ_[p])‖ ≤ _
    rw [Int.cast_one,PadicInt.norm_def,PadicInt.coe_sub,z]
    simpa using b.trans (min_le_left ..))
  have : salute t.n y = 1 := Units.ext (by simpa using f)
  simp [say,this]

end Tag
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Pin -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North Filter
variable {K : Type} [Field K] [NumberField K]

namespace Tag


lemma match_one (v : V K) (g : Glassy K v.p) {m : ℕ} (hm : 0 < m)
    {z : Phase} (hz : m • z = 0) :
    ∃ t : Tag, v.p ∉ t.bad ∧ (t.hum K).ping v = z := by
  have q : 1 < v.q := by
    rw [v.q_eq]; exact one_lt_pow₀ v.p.prop.one_lt v.f_pos.ne'
  have qm := one_lt_pow₀ q hm.ne'
  let n : ℕ+ := ⟨v.q ^ m - 1,Nat.sub_pos_of_lt qm⟩
  have good : v.p ∉ locked n := by
    rw [mem_locked]
    intro h
    have d : v.p.val ∣ v.q ^ m := dvd_pow
      (by rw [v.q_eq]; exact dvd_pow_self _ v.f_pos.ne') hm.ne'
    have d1 := Nat.dvd_sub d h
    rw [show (n : ℕ) = v.q ^ m - 1 from rfl, Nat.sub_sub_self qm.le] at d1
    exact v.p.prop.not_dvd_one d1
  let a := salute n (fr v.p ^ v.f)
  have val : (a : ZMod n) = v.q := by
    rw [v.q_eq]
    unfold a
    rw [map_pow,Units.val_pow_eq_pow_val,fr,salute_frob _ good,Nat.cast_pow]
  have test (k : ℕ) : a ^ k = 1 ↔ v.q ^ m - 1 ∣ v.q ^ k - 1 := by
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, val, Units.val_one, ← Nat.cast_pow,
      ← Nat.cast_one, eq_comm, ZMod.natCast_eq_natCast_iff]
    exact Nat.modEq_iff_dvd' (one_le_pow₀ q.le)
  have ord : orderOf a = m := by
    rw [orderOf_eq_iff hm, test]
    exact ⟨dvd_rfl, fun k hk p e ↦
      (show v.q ^ k < v.q ^ m from pow_lt_pow_right₀ q hk).not_ge
        (by have := Nat.le_of_dvd (Nat.sub_pos_of_lt (one_lt_pow₀ q p.ne')) ((test k).mp e); omega)⟩
  obtain ⟨χ,e⟩ := tone_hit (Additive.ofMul a) (x := z) (by
    change orderOf a • z = 0
    rwa [ord])
  exact ⟨⟨n,χ⟩,good,(ping _ v g).trans e⟩

structure Pins (t : Tag) (m : ℕ) (r : Nat.Primes) : Prop where
  bad : t.bad = {r}
  span (x) : t.say x ∈ knots m
  hit (z) : z ∈ knots m → ∃ g ∈ inertia r, t.say (loc r g) = z

lemma pinning {m : ℕ} (hm : 0 < m) (r : Nat.Primes) (d : m ∣ r.val-1) :
    ∃ t : Tag, t.Pins m r := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_generator (α := (ZMod r)ˣ)
  have ord : orderOf a = r.val - 1 := by
    rw [← Nat.card_zpowers, show Subgroup.zpowers a = ⊤ from top_unique (fun x _ ↦ ha x)]
    simp [Nat.card_eq_fintype_card,Nat.totient_prime r.prop]
  obtain ⟨χ,e⟩ := tone_hit (Additive.ofMul a) (x := twine m) (by
    change orderOf a • _ = 0
    rwa [← addOrderOf_dvd_iff_nsmul_eq_zero,twine_order hm,ord])
  let t : Tag := ⟨⟨r.val,r.prop.pos⟩,χ⟩
  have eq (x) : t.say x = χ (Additive.ofMul (cycl₁ r x)) := by
    rw [← salute_prime]; rfl
  refine ⟨t,locked_prime r,fun x ↦ ?_,?_⟩
  · obtain ⟨k,hk⟩ := ha (cycl₁ r x)
    dsimp only at hk
    rw [eq,← hk, ofMul_zpow, map_zsmul,e]
    exact ⟨k,rfl⟩
  · rintro _ ⟨k,rfl⟩
    obtain ⟨g,hg,u⟩ := cycl₁_onto_inertia r (a ^ k)
    exact ⟨g,hg,by rw [eq,u,ofMul_zpow,map_zsmul,e]⟩

lemma pin_freq {m : ℕ} (hm : 0 < m) :
    ∃ᶠ r in cofinite, ∃ t : Tag, t.Pins m r := by
  intro e
  obtain ⟨N,b⟩ := (e.image (fun p : Nat.Primes ↦ p.val)).bddAbove
  obtain ⟨p,hp,hN,h⟩ := Nat.exists_prime_gt_modEq_one N hm.ne'
  exact hN.not_ge (b ⟨⟨p,hp⟩,not_not.mpr
    (pinning hm _ ((Nat.modEq_iff_dvd' hp.one_lt.le).mp h.symm)),rfl⟩)

end Tag
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Dress -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North Filter
variable {K : Type} [Field K] [NumberField K] {S T : Finset Nat.Primes}

namespace Hum

lemma sub_tint (χ η : Hum K) : (χ-η).tint = χ.tint - η.tint := by
  refine AddMonoidHom.ext (fun J ↦ ?_)
  induction J using D.induction with
  | zero => simp
  | add _ _ x y => rw [map_add,map_add,x,y]
  | neg _ x => rw [map_neg,map_neg,x]
  | atom v => rw [AddMonoidHom.sub_apply,atom,atom,atom,sub_ping]

omit [NumberField K] in
lemma On.clear {χ : Hum K} (h : χ.On S) : ClearSky K S := fun _ e ↦ (h _ e).glass

omit [NumberField K] in
lemma On.tag {χ : Hum K} (h : χ.On S) (s : S ⊆ T) {t : Tag} (bad : t.bad ⊆ T) :
    (χ - t.hum K).On T := by
  intro p hp
  have g := h p (mt (fun m ↦ s m) hp)
  exact g.sub (t.pure g.glass (fun e ↦ hp (bad e)))

variable [IsTotallyComplex K]

lemma correct (χ η : Hum K)
    {m : ℕ} {r : Nat.Primes} {t : Tag} (h : t.Pins m r)
    (x : χ.Pure r) (y : η.Pure r) {z} (hz : z ∈ knots m)
    (S : Finset Nat.Primes) :
    ∃ v : V K, v.p ∉ S ∧ χ.ping v = 0 ∧ η.ping v = 0 ∧ (t.hum K).ping v = z := by
  obtain ⟨a⟩ : Nonempty (Emb K) := inferInstance
  obtain ⟨L,f,n,b,e⟩ := Emb.nest (χ.hush a ⊓ η.hush a)
    ((χ.hush_open a).inter (η.hush_open a))
  have : IsTotallyComplex L :=
    b.dark_iff.mpr fun g m ↦ by
      rw [e] at m
      exact a.dark_iff.mp ‹_› g m.1.1
  obtain ⟨B,g⟩ := clears L
  have q := quot_of_smooth (t.smooth (g.mono (Finset.subset_union_left (s₂ := t.bad)))
    Finset.subset_union_right)
  obtain ⟨l,hl,d⟩ := h.hit z hz
  have ml : loc r l ∈ b.den := by rw [e]; exact ⟨x l hl a,y l hl a⟩
  obtain ⟨w,⟨wf,u⟩,fresh,gk,gl⟩ :=
    ((q.find ⟨_,(t.hum L).tone ml⟩).and_eventually
      (V.p_cofinite.eventually ((fresh S).and ((glassy K).and (glassy L))))).exists
  obtain ⟨c,ec⟩ := send (v := w) rfl
  obtain ⟨s,rfl⟩ := b.trans c
  have fix : fr w.p ∈ (s • b).den := (gl.fixed _).mpr (by rwa [ec])
  rw [b.den_smul,e] at fix
  have f1 := (χ.hush_smul ..).mpr fix.1
  have f2 := (η.hush_smul ..).mpr fix.2
  refine ⟨post w.p (s • a),by rwa [post_p],?_⟩
  rw [χ.ping_eq gk _ rfl, η.ping_eq gk _ rfl,(t.hum K).ping_eq gk _ rfl,
    (gk.fixed _).mp f1.1,pow_one]
  refine ⟨f1.2, f2.2, ?_⟩
  have k := congrArg Subtype.val u
  rw [palette_val,atom,(t.hum L).ping_eq gl _ ec,wf,pow_one] at k
  exact k.trans d

variable {χ : Hum K} {A : Type} [AddCommGroup A] {q : D K →+ A}



def Dress (χ : Hum K) (S : Finset Nat.Primes) (q : D K →+ A) (J : D K) :=
  ∀ᶠ r in cofinite, ∀ t : Tag, t.Pins χ.order r →
    ∀ (B : Type) (_ : AddCommGroup B) (b : D K →+ B),
    (χ - t.hum K).Footprint (insert r S) b →
      ∃ I, Away (overP K (insert r S)) I ∧ q I = q J ∧ (t.hum K).tint I = χ.tint J ∧ b I = 0

lemma Dress.atom (ns : S.Nonempty) (h : χ.On S) (qf : χ.Footprint S q)
    (v : V K) (hv : v.p ∉ S) : χ.Dress S q v.atom := by
  have tone : χ.ping v ∈ knots χ.order := χ.tones_knots ▸ χ.ping_tone v
  obtain ⟨d,vd,hit⟩ := Tag.match_one v (h.clear _ hv) χ.order_pos
    ((knots_iff χ.order_pos).mp tone)
  filter_upwards [fresh (insert v.p (S ∪ d.bad))] with r hr t pin B inst b bf
  simp only [Finset.mem_insert, Finset.mem_union,not_or] at hr
  have pure := h r hr.2.1
  let T := insert r S ∪ d.bad
  have rs : insert r S ⊆ T := Finset.subset_union_left
  have s : S ⊆ T := (Finset.subset_insert ..).trans rs
  have ds : d.bad ⊆ T := Finset.subset_union_right
  have ts : t.bad ⊆ T := by
    rw [pin.bad]; exact Finset.singleton_subset_iff.mpr (rs (Finset.mem_insert_self ..))
  have vt : v.p ∉ T := by simp [T,Ne.symm hr.1,hv,vd]
  have tp : (t.hum K).ping v ∈ knots χ.order := by
    rw [t.ping _ (h.clear _ hv)]; exact pin.span _
  obtain ⟨w,wt,x,y,e⟩ := correct χ (d.hum K) pin pure (d.pure pure.glass hr.2.2)
    ((knots _).sub_mem tone tp) T

  have aw : Away (overP K T) (v.atom+w.atom) :=
    (Away.atom (by simpa)).add (Away.atom (by simpa))
  refine ⟨_,aw.mono (over_mono rs), by rw [map_add,(qf.mono s).zero w wt x,add_zero],
    by rw [map_add, Hum.atom, Hum.atom, e, Hum.atom]; abel,?_⟩
  obtain ⟨C,cg,c,cf⟩ := footprint (ns.mono s) (h.tag s ds)
  apply cf.transfer (bf.mono rs) _ aw
  · simp only [map_add, Hum.atom, sub_ping, x, y, hit, e]
    abel
  · rw [map_add,cf.zero v vt (by rw [sub_ping,hit,sub_self]),
      cf.zero w wt (by rw [sub_ping,x,y,sub_self]),add_zero]
  · rw [sub_tint,sub_tint,sub_sub_sub_cancel_left]
    obtain ⟨n,u⟩ := (t.smooth (h.clear.mono s) ts).prod (d.smooth (h.clear.mono s) ds)
    refine ⟨n,fun x hx ↦ sub_eq_zero.mpr ?_⟩
    exact (congrArg Prod.fst (u x hx)).trans (congrArg Prod.snd (u x hx)).symm

lemma dress (ns : S.Nonempty) (h : χ.On S) (qf : χ.Footprint S q)
    {J : D K} (hj : Away (overP K S) J) : χ.Dress S q J := by
  apply D.span_ind J
  · exact Eventually.of_forall fun _ _ _ _ _ _ _ ↦ ⟨0,Away.zero _,by simp⟩
  · intro I J x y
    filter_upwards [x,y] with r x y t p B inst b m
    obtain ⟨_,a,c,d,e⟩ := x t p B inst b m
    obtain ⟨_,a',c',d',e'⟩ := y t p B inst b m
    exact ⟨_,a.add a', by simp [c,d,e,c',d',e']⟩
  · intro I x
    filter_upwards [x] with r x t p B inst b m
    obtain ⟨_,a,c,d,e⟩ := x t p B inst b m
    exact ⟨_,a.neg,by simp [c,d,e]⟩
  · exact fun v hv ↦ Dress.atom ns h qf v (mt mem_over.mpr (hj.notMem hv))

theorem reciprocity (ns : S.Nonempty) (h : χ.On S) :
    IsSmoothQuot (overP K S) χ.palette := by
  obtain ⟨C,inst,c,f⟩ := footprint ns h
  apply f.promote
  intro J hj z
  obtain ⟨r,⟨t,p⟩,a⟩ :=
    ((Tag.pin_freq χ.order_pos).and_eventually (dress ns h f hj)).exists
  have s := Finset.subset_insert r S
  have bad : t.bad ⊆ insert r S := by simp [p.bad]
  obtain ⟨B,inst',b,m⟩ := footprint (ns.mono s) (h.tag s bad)
  obtain ⟨I,u,v,w,g⟩ := a t p B inst' b m
  rw [← v]
  refine m.transfer (f.mono s) ?_ u (by rw [sub_tint, AddMonoidHom.sub_apply,w,z,sub_zero]) g
  rw [sub_tint,sub_right_comm,sub_self,zero_sub]
  obtain ⟨n,k⟩ := t.smooth (h.clear.mono s) bad
  exact ⟨n,fun x hx ↦ by rw [AddMonoidHom.neg_apply,k x hx,neg_zero]⟩

end Hum

theorem fillElls : Ells := ⟨Hum.reciprocity⟩
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Block -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North Filter

variable {G : Type} [Group G] {π : GQ →* G} {H : Subgroup G}

structure Cant (H : Subgroup G) where
  val : G → Phase
  mul {g h : G} : g ∈ H → h ∈ H → val (g*h) = val g + val h

namespace Cant
variable (ν : Cant H)

instance : Zero (Cant H) := ⟨⟨fun _ ↦ 0,fun _ _ ↦ (add_zero _).symm⟩⟩

@[simp] lemma zero_val (g) : (0 : Cant H).val g = 0 := rfl

@[simp] lemma one : ν.val 1 = 0 := by simpa using ν.mul (one_mem _) (one_mem _)

lemma inv {g} (hg : g ∈ H) : ν.val g⁻¹ = -ν.val g :=
  eq_neg_of_add_eq_zero_left (by rw [← ν.mul (H.inv_mem hg) hg,inv_mul_cancel,one])

lemma conjugate {g h} (hg : g ∈ H) (hh : h ∈ H) : ν.val (h⁻¹*g*h) = ν.val g := by
  rw [ν.mul (H.mul_mem (H.inv_mem hh) hg) hh, ν.mul (H.inv_mem hh) hg,ν.inv hh]; abel

def ofHom (f : H →* Multiplicative Phase) : Cant H where
  val g := if hg : g ∈ H then (f ⟨g,hg⟩).toAdd else 0
  mul {g h} hg hh := by
    rw [dite_eq_left hg,dite_eq_left hh,dite_eq_left (H.mul_mem hg hh)]
    exact congrArg Multiplicative.toAdd (map_mul f ⟨g,hg⟩ ⟨h,hh⟩)

lemma ofHom_val (f : H →* Multiplicative Phase) (g : H) :
    (ofHom f).val g.val = (f g).toAdd := dite_eq_left g.prop

def pulse {A : Type*} [Zero A] (u : Phase → A) (g : G) : A :=
  if g ∈ H then u (ν.val g) else 0

lemma pulse_conj {A : Type*} [Zero A] (u : Phase → A) (g : G) {h} (hh : h ∈ H) :
    ν.pulse u (h⁻¹*g*h) = ν.pulse u g := by
  unfold pulse
  rw [H.mul_mem_cancel_right hh,H.mul_mem_cancel_left (H.inv_mem hh)]
  exact if_ctx_congr Iff.rfl (fun m ↦ by rw [ν.conjugate m hh]) (fun _ ↦ rfl)

end Cant

variable {x : G}

def Junior (π : GQ →* G) (H : Subgroup G) (x y : G) :=
  ∃ (g : GQ) (h : H), y = π g * x * h.val

lemma Junior.refl : Junior π H x x := ⟨1,1,by simp⟩

lemma Junior.symm {y} (h : Junior π H x y) : Junior π H y x :=
  let ⟨g,z,e⟩ := h
  ⟨g⁻¹,z⁻¹,by rw [map_inv,e,Subgroup.coe_inv]; group⟩

lemma Junior.trans {y z} (a : Junior π H x y) (b : Junior π H y z) : Junior π H x z :=
  let ⟨g,h,e⟩ := a; let ⟨u,v,f⟩ := b
  ⟨u*g,h*v,by rw [f,e,map_mul,Subgroup.coe_mul]; simp only [mul_assoc]⟩

def block [Fintype G] (π : GQ →* G) (H : Subgroup G) (x : G) :=
  Finset.univ.filter (Junior π H x)

lemma block_all [Fintype G] (surj : Function.Surjective π) : block π H x = Finset.univ := by
  refine Finset.filter_true_of_mem (fun y _ ↦ ?_)
  obtain ⟨g,e⟩ := surj (y*x⁻¹)
  exact ⟨g,1,by simp [e]⟩

variable {K : Type} [Field K]

def Room (π : GQ →* G) (H : Subgroup G) (x : G) (a : Emb K) :=
  ∀ g, g ∈ a.den ↔ x⁻¹ * π g * x ∈ H

lemma room (π : GQ →* G) (lc : IsLocallyConstant π) (H : Subgroup G) (x : G) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (a : Emb K), Room π H x a := by
  let f : GQ →* G := {
    toFun g := x⁻¹ * π g * x
    map_one' := by simp
    map_mul' _ _ := by rw [map_mul]; group }
  obtain ⟨K,i,n,a,e⟩ := Emb.nest (H.comap f)
    (lc {y | x⁻¹ * y * x ∈ H})
  exact ⟨K,i,n,a,fun _ ↦ by rw [e]; rfl⟩

namespace Room
variable {a : Emb K} (h : Room π H x a)
include h

lemma shift (t : GQ) : Room π H (π t * x) (t • a) := by
  intro g
  rw [a.den_smul,h _,map_mul,map_mul,map_inv,mul_inv_rev]
  simp only [mul_assoc]

variable [NumberField K]

lemma night (darkness : ∀ y, y⁻¹ * π conjInf * y ∉ H) : IsTotallyComplex K := by
  rw [dark]
  intro b fix
  obtain ⟨t,rfl⟩ := a.trans b
  exact darkness _ ((h.shift t _).mp fix)

lemma hum (lc : IsLocallyConstant π) (ν : Cant H) :
    ∃ χ : Hum K, ∀ g ∈ a.den, χ.val a g = ν.val (x⁻¹ * π g * x) := by
  apply Hum.extend
  · intro g hg u hu
    rw [← ν.mul ((h _).mp hg) ((h _).mp hu), map_mul]
    congr 1; group
  · filter_upwards [(lc {π 1}).eventually_mem (Set.mem_preimage.mpr (Set.mem_singleton (π 1)))] with g e _
    change π g = π 1 at e
    simp [e]

lemma pure {p} (g : ∀ u ∈ inertia p, π (loc p u) = 1)
    (ν : Cant H) {χ : Hum K}
    (hev : ∀ u ∈ a.den, χ.val a u = ν.val (x⁻¹ * π u * x)) :
    χ.Pure p := by
  intro u m b
  obtain ⟨t,rfl⟩ := a.trans b
  rw [χ.hush_smul]
  have e : x⁻¹ * π (t⁻¹ * loc p u * t) * x = 1 := by simp [g u m]
  have k := (h _).mpr (e.symm ▸ one_mem _)
  exact ⟨k,by rw [hev _ k,e,ν.one]⟩

lemma sum [Fintype G] {A : Type*} [AddCommMonoid A] (ν : Cant H) (u : Phase → A)
    {χ : Hum K} (ev : ∀ g ∈ a.den, χ.val a g = ν.val (x⁻¹ * π g * x))
    (g : GQ) :
    ∑ y ∈ block π H x, ν.pulse u (y⁻¹ * π g * y) =
      Nat.card H • ∑ b : Emb K, if g ∈ b.den then u (χ.val b g) else 0 := by
  choose t e using a.trans
  let z (b : Emb K) := π (t b) * x
  have coset (b) (w : GQ) : (z b)⁻¹ * (π w * x) ∈ H ↔ w • a = b := by
    have : (z b)⁻¹ * (π w * x) = x⁻¹ * π ((t b)⁻¹ * w) * x := by
      unfold z; rw [map_mul,map_inv]; group
    rw [this, ← h]
    change _ • a = a ↔ _
    rw [mul_smul, inv_smul_eq_iff,e]
  symm
  rw [Finset.smul_sum,Nat.card_eq_fintype_card]
  have ecard (v : A) : Fintype.card H • v = ∑ _ : H, v := by simp
  simp_rw [ecard, ← Fintype.sum_prod_type']
  apply Finset.sum_bij (fun s _ ↦ z s.1 * s.2.val)
  · exact fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, _,rfl⟩
  · rintro ⟨b,v⟩ _ ⟨c,w⟩ _ (eq : z b * v.val = z c * w.val)
    have m : (z b)⁻¹ * z c ∈ H := by
      rw [← H.mul_mem_cancel_right w.prop,mul_assoc, ← eq,inv_mul_cancel_left]
      exact v.prop
    have bc := (coset b (t c)).mp m
    rw [e] at bc
    subst c
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel eq))
  · intro y m
    obtain ⟨_,w,v,rfl⟩ := Finset.mem_filter.mp m
    exact ⟨⟨w • a, ⟨_,H.mul_mem ((coset (w • a) w).mpr rfl) v.prop⟩⟩,Finset.mem_univ _,
      by dsimp only; group⟩
  · rintro ⟨b,v⟩ _
    dsimp only
    rw [show (z b * v.val)⁻¹ * π g * (z b * v.val) =
      v.val⁻¹ * ((z b)⁻¹ * π g * z b) * v.val by group, ν.pulse_conj _ _ v.prop,Cant.pulse]
    have iff : g ∈ b.den ↔ _ := (e b) ▸ h.shift (t b) g
    apply if_ctx_congr iff _ (fun _ ↦ rfl)
    intro m
    have m' := (h.shift (t b) g).mpr m
    have eval := χ.move _ m'
    rw [ev _ ((a.den_smul ..).mp m'),map_mul,map_mul,map_inv,e] at eval
    rw [eval]
    unfold z
    rw [mul_inv_rev]; simp only [mul_assoc]

end Room

lemma Cant.spin (g : G) (z : Phase) (h : addOrderOf z = orderOf g) :
    ∃ ν : Cant (Subgroup.zpowers g),
      Set.InjOn ν.val (Subgroup.zpowers g : Set G) ∧
      ∀ n : ℤ, ν.val (g^n) = n • z := by
  let v (x : G) : Phase := if m : x ∈ Subgroup.zpowers g then m.choose • z else 0
  have iff (m n : ℤ) : m • z = n • z ↔ g ^ m = g ^ n := by
    rw [zsmul_eq_zsmul_iff_modEq,zpow_eq_zpow_iff_modEq,h]
  have e (m : ℤ) : v (g ^ m) = m • z := by
    have mem : g^m ∈ Subgroup.zpowers g := ⟨m,rfl⟩
    unfold v; rw [dite_eq_left mem]
    exact (iff ..).mpr mem.choose_spec
  have vm : ∀ x ∈ Subgroup.zpowers g, ∀ y ∈ Subgroup.zpowers g, v (x*y) = v x + v y := by
    rintro _ ⟨m,rfl⟩ _ ⟨n,rfl⟩
    rw [← zpow_add,e,e,e,add_smul]
  refine ⟨⟨v,fun a b ↦ vm _ a _ b⟩,?_,e⟩
  rintro _ ⟨m,rfl⟩ _ ⟨n,rfl⟩ (u : v (g^m) = v (g^n))
  rw [e,e] at u
  exact (iff ..).mp u
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Scouts -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North Filter
variable {K : Type} [Field K] [NumberField K]

lemma Hum.signal [Ells] [IsTotallyComplex K] (χ : Hum K) {z} (m : z ∈ χ.tones) :
    Score (fun p ↦ (χ.order : ℂ) * ∑ b : Emb K,
      if fr p ∈ b.den then (if χ.val b (fr p) = z then 1 else 0) else 0) 1 := by
  obtain ⟨S,h⟩ := off_finset χ.usual
  let t : Nat.Primes := ⟨2,by decide⟩
  have q := Ells.law (χ := χ) (Finset.insert_nonempty t S)
    (fun _ e ↦ h _ (fun k ↦ e (Finset.mem_insert_of_mem k)))
  have d := Score.mul (q.density ⟨z,m⟩) (χ.order : ℂ)
  rw [Complex.ofReal_inv,Complex.ofReal_natCast,← Hum.order,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr χ.order_pos.ne')] at d
  refine d.congr ((glassy K).mono fun p g ↦ ?_)
  beta_reduce
  rw [← g.sum_fixed]
  congr 1
  refine Finset.sum_congr rfl (fun b _ ↦ if_ctx_congr Iff.rfl ?_ (fun _ ↦ rfl))
  intro e
  rw [Subtype.ext_iff,χ.palette_val,χ.atom,χ.ping_eq g _ rfl,(g.fixed _).mp e,pow_one]
  rfl

theorem fillScout [Ells] : Scout where
  score {G} _ _ _ π lc surj g dark := by
    let H := Subgroup.zpowers g
    have gm : g ∈ H := Subgroup.mem_zpowers _
    obtain ⟨K,f,n,a,h⟩ := room π lc H 1
    have := h.night dark
    obtain ⟨ν,inj,-⟩ := Cant.spin g _ (twine_order (orderOf_pos g))
    obtain ⟨χ,e⟩ := h.hum lc ν
    have fix (x) : x ∈ a.den ↔ π x ∈ H := by simpa using h x
    have tone (x) (m : x ∈ H) : ν.val x ∈ χ.tones := by
      obtain ⟨t,rfl⟩ := surj x
      have d := (fix _).mpr m
      simpa [e t d] using χ.tone d
    let P (x : H) : χ.tones := ⟨_,tone x.val x.prop⟩
    have bij : Function.Bijective P := by
      refine ⟨fun x y t ↦ Subtype.ext (inj x.prop y.prop (congrArg Subtype.val t)), fun z ↦ ?_⟩
      obtain ⟨x,m,r⟩ := χ.hits a z
      refine ⟨⟨_,(fix x).mp m⟩, Subtype.ext ?_⟩
      change ν.val (π x) = z.val
      simpa [e x m] using r
    have ord : Nat.card H = χ.order := Nat.card_congr (Equiv.ofBijective P bij)
    refine (χ.signal (tone g gm)).congr (Eventually.of_forall (fun p ↦ ?_))
    let u (z) : ℂ := if z = ν.val g then 1 else 0
    have s := h.sum ν u e (fr p)
    rw [block_all surj,ord,nsmul_eq_mul] at s
    have pulse (x) : ν.pulse u x = if x = g then 1 else 0 := by
      by_cases m : x ∈ H
      · rw [Cant.pulse,ite_eq_left m]
        exact if_congr ⟨inj m gm,congrArg _⟩ rfl rfl
      · rw [Cant.pulse,ite_eq_right m,ite_eq_right (ne_of_mem_of_not_mem gm m).symm]
    simp_rw [pulse] at s
    exact s.symm

lemma Scout.locate [Scout] (H : Subgroup GQ) [H.Normal] (o : IsOpen (H : Set GQ))
    (x : GQ) (dark : ∀ (u : GQ) (n : ℤ), (x^n)⁻¹ * (u⁻¹*conjInf*u) ∉ H) :
    ∃ᶠ p in cofinite, ∃ u : GQ, x⁻¹ * (u⁻¹ * fr p * u) ∈ H := by
  have := H.quotient_finite_of_isOpen o
  let := Fintype.ofFinite (GQ ⧸ H)
  let π := QuotientGroup.mk' H
  have surj := QuotientGroup.mk'_surjective H
  have iff (g h) : π g = π h ↔ g⁻¹ * h ∈ H := QuotientGroup.eq
  have lc : IsLocallyConstant π := by
    intro S
    refine isOpen_iff_mem_nhds.mpr (fun g m ↦ ?_)
    filter_upwards [((continuous_const (y := g⁻¹)).mul continuous_id).continuousAt
      (o.mem_nhds (show g⁻¹*g ∈ H by simp))] with h mh
    change π h ∈ S
    exact (iff g h).mpr mh ▸ m
  have sc := Scout.score π lc surj (π x) (fun y ↦ by
    obtain ⟨u,rfl⟩ := surj y
    rintro ⟨n, e⟩
    exact dark u n ((iff ..).mp (by rw [map_mul,map_mul,map_inv,map_zpow]; exact e)))
  refine (sc.freq (by simp)).mono fun p m ↦ ?_
  by_contra! h
  refine m (Finset.sum_eq_zero (fun y _ ↦ ite_eq_right (fun e ↦ ?_)))
  obtain ⟨u,rfl⟩ := surj y
  exact h u ((iff ..).mp (by rw [map_mul,map_mul,map_inv,e]))

lemma prime_gt (n : ℕ) : ∀ᶠ p : Nat.Primes in cofinite, n < p.val :=
  (Set.finite_Iic n).preimage (f := fun p : Nat.Primes ↦ p.val) (fun _ _ _ _ ↦ Subtype.ext)
    |>.subset (fun p h ↦ show p.val ≤ n from not_lt.mp h)

open Topology in
theorem fillChebot [Scout] : Chebot where
  often g S hs n := by
    obtain ⟨K,f,j,a,m,normal⟩ :=
      Emb.surround {x | g*x ∈ S} ((continuous_const.mul continuous_id).continuousAt
        (by simpa using hs))
    obtain ⟨r,gl,gt⟩ := ((glassy K).and (prime_gt 2)).exists
    obtain ⟨u,hu,eu⟩ := cycl₁_onto_inertia r (cycl₁ r g)⁻¹
    let x := g*loc r u
    have ex : cycl₁ r x = 1 := by unfold x; rw [map_mul,eu,mul_inv_cancel]
    obtain ⟨p,⟨v,hv⟩,big⟩ := ((Scout.locate (a.den ⊓ (cycl₁ r).ker)
      (a.den_open.inter ((isOpen_discrete ({1} : Set (ZMod r)ˣ)).preimage (continuous_cycl₁ r)))
      x (fun z k h ↦ by
        have e : cycl₁ r _ = 1 := h.2
        rw [map_mul,map_mul,map_mul,map_inv,map_inv,map_zpow,
          ex,one_zpow,inv_one,one_mul,mul_comm _ (cycl₁ r conjInf),mul_assoc,inv_mul_cancel,
          mul_one,cycl₁_conjInf] at e
        have u : (-1 : ZMod r) = 1 := by simpa using congrArg Units.val e
        exact (Nat.not_dvd_of_pos_of_lt (by decide) gt)
          ((CharP.cast_eq_zero_iff (ZMod r) r 2).mp (by push_cast; linear_combination -u)))).and_eventually
          (prime_gt n)).exists
    have t := m (a.den.mul_mem (gl u hu a) hv.1)
    change g*_ ∈ S at t
    rw [← mul_assoc, show g * loc r u = x from rfl, mul_inv_cancel_left] at t
    exact ⟨p,big,v⁻¹,by rw [inv_inv]; exact t⟩
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Swoop -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

theorem swoop : Ells ∧ Scout ∧ North.Chebot := by
  have := fillElls
  have := fillScout
  exact ⟨fillElls,this,fillChebot⟩
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.OnRing -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K M N I J P Q m : Span F} {x y z f g t : F} {n : ℕ}

variable {H L : Type*} [Field H] [Field L]
variable {A B : Type*} [CommRing A] [CommRing B]


structure OnRing (R : Span F) (f : F → A) : Prop where
  box : Box R
  one : f 1 = 1
  add : ∀ ⦃x y⦄, x ∈ R → y ∈ R → f (x+y) = f x + f y
  mul : ∀ ⦃x y⦄, x ∈ R → y ∈ R → f (x*y) = f x * f y

lemma Box.onRing (r : Box R) {Φ : Type*} [FunLike Φ F A] [RingHomClass Φ F A] (f : Φ) :
    OnRing R (f : F → A) :=
  ⟨r,map_one f, fun _ _ _ _ => map_add .., fun _ _ _ _ => map_mul ..⟩

namespace OnRing
variable {u : F → A} (a : OnRing R u)
include a

lemma restrict (s : Box S) (le : S ≤ R) : OnRing S u :=
  ⟨s,a.one,fun _ _ x y => a.add (le x) (le y), fun _ _ x y => a.mul (le x) (le y)⟩

lemma zero : u 0 = 0 := by
  have h := a.add (zero_mem _) (zero_mem _)
  simpa [eq_comm] using h

lemma neg (hx : x ∈ R) : u (-x) = -u x := by
  rw [eq_neg_iff_add_eq_zero, ← a.add (neg_mem hx) hx, neg_add_cancel, a.zero]

lemma sub (hx : x ∈ R) (hy : y ∈ R) : u (x-y) = u x - u y := by
  rw [sub_eq_add_neg,a.add hx (neg_mem hy),a.neg hy, sub_eq_add_neg]

def hom : a.box.ring →+* A where
  toFun x := u x
  map_zero' := a.zero
  map_one' := a.one
  map_add' x y := a.add x.prop y.prop
  map_mul' x y := a.mul x.prop y.prop

lemma hom_apply (x : a.box.ring) : a.hom x = u x := rfl

lemma pow (hx : x ∈ R) (k : ℕ) : u (x ^ k) = u x ^ k :=
  map_pow a.hom ⟨x,hx⟩ k

lemma nat (k : ℕ) : u k = k := by
  have h := map_natCast a.hom k
  rw [hom_apply] at h
  simpa using h

lemma prod {ι : Type*} {s : Finset ι} {f : ι → F} (h : ∀ i ∈ s, f i ∈ R) :
    u (∏ i ∈ s, f i) = ∏ i ∈ s, u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using a.one
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi,Finset.prod_insert hi,a.mul h.1 (a.box.prod_mem h.2),ih h.2]

lemma post (g : A →+* B) : OnRing R (fun x => g (u x)) where
  box := a.box
  one := by rw [a.one,map_one]
  add _ _ hx hy := by rw [a.add hx hy,map_add]
  mul _ _ hx hy := by rw [a.mul hx hy,map_mul]

lemma congr {v : F → A} (e : ∀ x ∈ R, v x = u x) : OnRing R v where
  box := a.box
  one := (e _ a.box.one_mem).trans a.one
  add _ _ hx hy := by rw [e _ (add_mem hx hy),e _ hx,e _ hy,a.add hx hy]
  mul _ _ hx hy := by rw [e _ (a.box.mul_mem hx hy),e _ hx,e _ hy,a.mul hx hy]

lemma equalizer {v : F → A} (b : OnRing R v) :
    ∃ S, Box S ∧ ∀ x, x ∈ S ↔ x ∈ R ∧ u x = v x := by
  let S := Span.ofPred (fun x => x ∈ R ∧ u x = v x)
    ⟨zero_mem _,a.zero.trans b.zero.symm⟩ (by
      rintro _ _ ⟨x,e⟩ ⟨y,f⟩
      exact ⟨sub_mem x y, by rw [a.sub x y,b.sub x y,e,f]⟩)
  have m x : x ∈ S ↔ x ∈ R ∧ u x = v x := Span.mem_ofPred
  refine ⟨S,⟨Span.one_le.mpr ((m _).mpr ⟨a.box.one_mem,a.one.trans b.one.symm⟩),
    Span.mul_le.mpr ?_⟩,m⟩
  simp only [m]
  rintro _ _ ⟨x,e⟩ ⟨y,f⟩
  exact ⟨a.box.mul_mem x y,by rw [a.mul x y,b.mul x y,e,f]⟩

end OnRing

lemma Box.flatten (r : Box R) (f : r.ring →+* A) :
    ∃ g, OnRing R g ∧ ∀ x (hx : x ∈ R), g x = f ⟨x,hx⟩ := by
  classical
  let g x := if h : x ∈ R then f ⟨x,h⟩ else 0
  have e x (hx : x ∈ R) : g x = f ⟨x,hx⟩ := dite_eq_left hx
  refine ⟨g, ⟨r,(e _ r.one_mem).trans (map_one f),?_,?_⟩,e⟩
  · intro x y hx hy
    rw [e _ (add_mem hx hy), e _ hx, e _ hy, ← map_add]
    rfl
  · intro x y hx hy
    rw [e _ (r.mul_mem hx hy), e _ hx, e _ hy, ← map_mul]
    rfl

lemma OnRing.desc {u : F → A} {v : F → B}
    (a : OnRing R u) (onto : ∀ z, ∃ x ∈ R, u x = z)
    (b : OnRing R v) (h : ∀ x ∈ R, u x = 0 → v x = 0) :
    ∃ g : A →+* B, ∀ x ∈ R, g (u x) = v x := by
  choose f hf e using onto
  have w x (hx : x ∈ R) : v (f (u x)) = v x := by
    rw [← sub_eq_zero, ← b.sub (hf _) hx]
    exact h _ (sub_mem (hf _) hx) (by rw [a.sub (hf _) hx,e,sub_self])
  refine ⟨{ toFun := fun z => v (f z)
            , map_zero' := by rw [← a.zero, w _ (zero_mem _), b.zero]
            , map_one' := by rw [← a.one, w _ a.box.one_mem, b.one]
            , map_add' := ?_, map_mul' := ?_ }, w⟩
  swap
  · intro x y
    rw [← b.add (hf x) (hf y), ← w _ (add_mem (hf x) (hf y)), a.add (hf x) (hf y),e,e]
  · intro x y
    rw [← b.mul (hf x) (hf y), ← w _ (b.box.mul_mem (hf x) (hf y)), a.mul (hf x) (hf y),e,e]

def send (u : F → H) (M : Span F) : Span H := hull (u '' M)
def pull (R : Span F) (u : F → H) (T : Span H) : Span F := hull {x | x ∈ R ∧ u x ∈ T}

variable {u : F → H} {D G : Span H} {b : H}

lemma mem_send (u : F → H) (hx : x ∈ M) : u x ∈ send u M := mem_hull ⟨x,hx,rfl⟩

lemma send_le : send u M ≤ G ↔ ∀ x ∈ M, u x ∈ G := by
  simp [send,hull_le]

lemma send_mono (u : F → H) (h : M ≤ N) : send u M ≤ send u N :=
  send_le.mpr fun _ hx => mem_send u (h hx)

namespace OnRing
variable (a : OnRing R u)
include a

lemma mem_pull : x ∈ pull R u D ↔ x ∈ R ∧ u x ∈ D :=
  ⟨hull_induction (p := fun x => x ∈ R ∧ u x ∈ D)
    ⟨zero_mem _,by rw [a.zero]; exact zero_mem _⟩
    (fun _ _ hx hy => ⟨sub_mem hx.1 hy.1, by rw [a.sub hx.1 hy.1]; exact sub_mem hx.2 hy.2⟩)
    (fun _ => id), fun h => mem_hull h⟩

lemma le_pull : M ≤ pull R u D ↔ M ≤ R ∧ send u M ≤ D :=
  ⟨fun h => ⟨fun _ hx => (a.mem_pull.mp (h hx)).1,
    send_le.mpr fun _ hx => (a.mem_pull.mp (h hx)).2⟩,
   fun ⟨h,g⟩ _ hx => a.mem_pull.mpr ⟨h hx,send_le.mp g _ hx⟩⟩

lemma send_mem (h : M ≤ R) : b ∈ send u M ↔ ∃ x ∈ M, u x = b := by
  refine ⟨hull_induction (p := fun b => ∃ x ∈ M, u x = b)
    ⟨0,zero_mem _,a.zero⟩ ?_ (fun _ => id), fun g => mem_hull g⟩
  rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  exact ⟨x-y,sub_mem hx hy,a.sub (h hx) (h hy)⟩

lemma pull_send (h : M ≤ R) :
    pull R u (send u M) = M + pull R u 0 := by
  apply SetLike.ext
  intro x
  simp only [a.mem_pull,a.send_mem h,Span.mem_add_iff,Span.mem_zero]
  constructor
  · rintro ⟨hx,y,hy,e⟩
    exact ⟨y,hy,sub_mem hx (h hy), by rw [a.sub hx (h hy),e,sub_self]⟩
  · rintro ⟨y,hy,s,e⟩
    have hx : x ∈ R := by focus (rename_i _ri0 _; exact (Classical.byContradiction fun h_1 ↦ (fun h ↦ h_1 (Weave.memForward x R h)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus x y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.triangleZ (Weave.minus x y) y x (Weave.minus_eq x y)) (Weave.memBackward (Weave.minus x y) R s) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.s_one F) R M (Weave.memBackward y M hy) (Weave.backward M R h)))))
    rw [a.sub hx (h hy)] at e
    exact ⟨hx,y,hy,(sub_eq_zero.mp e).symm⟩

lemma send_pull (D : Span H) :
    send u (pull R u D) = send u R ⊓ D := by
  obtain ⟨le,w⟩ := a.le_pull.mp (le_refl (pull R u D))
  refine le_antisymm (le_inf (send_mono u le) w) (fun b hb => ?_)
  obtain ⟨g,t⟩ := Span.mem_inf.mp hb
  obtain ⟨x,hx,rfl⟩ := (a.send_mem le_rfl).mp g
  exact mem_send u (a.mem_pull.mpr ⟨hx,t⟩)

lemma send_hull {s : Set F} (le : s ⊆ R) : send u (hull s) = hull (u '' s) := by
  apply le_antisymm
  · exact (a.le_pull.mp (hull_le.mpr fun _ hx =>
      a.mem_pull.mpr ⟨le hx, mem_hull (s := u '' s) ⟨_,hx,rfl⟩⟩)).2
  · exact hull_mono (Set.image_mono fun _ hx => mem_hull hx)

lemma send_atom (hx : x ∈ R) : send u (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) = (OAI.NumberTheory.RankCircuits.XL.Silk.atom (u x)) := by
  simpa only [Set.image_singleton,hull_singleton] using
    a.send_hull (Set.singleton_subset_iff.mpr hx)

lemma send_zero : send u 0 = 0 := by
  simpa [a.zero] using a.send_atom (zero_mem _)

lemma send_one : send u 1 = 1 := by
  simpa [a.one] using a.send_atom a.box.one_mem

lemma send_add (h : M ≤ R) (g : N ≤ R) : send u (M+N) = send u M + send u N := by
  apply le_antisymm _ (sup_le (send_mono u le_sup_left) (send_mono u le_sup_right))
  exact (a.le_pull.mp (sup_le (a.le_pull.mpr ⟨h,le_sup_left⟩)
    (a.le_pull.mpr ⟨g,le_sup_right⟩))).2

lemma send_mul (h : M ≤ R) (g : N ≤ R) : send u (M*N) = send u M * send u N := by
  apply le_antisymm
  · refine (a.le_pull.mp (Span.mul_le.mpr ?_)).2
    intro x y hx hy
    refine a.mem_pull.mpr ⟨a.box.mul_mem (h hx) (g hy),?_⟩
    rw [a.mul (h hx) (g hy)]
    exact Span.mul_mem (mem_send u hx) (mem_send u hy)
  · refine hull_mul_hull_le.mpr ?_
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    rw [← a.mul (h hx) (g hy)]
    exact mem_send u (Span.mul_mem hx hy)

lemma send_pow (h : M ≤ R) (n : ℕ) : send u (M ^ n) = send u M ^ n := by
  induction n with
  | zero => simpa using a.send_one
  | succ n ih =>
    rw [pow_succ,pow_succ,a.send_mul _ h,ih]
    focus (rename_i _ri0 _ri1; exact (Classical.byContradiction fun h_1 ↦ have _d0 := a.box; (fun h ↦ h_1 (Weave.forward (Weave.s_pow M n) R h)) (Weave.m_swap (Weave.s_one F) (Weave.s_pow M n) R (Weave.m_pre (Weave.s_one F) (Weave.s_pow M n) R R (Weave.backward (Weave.s_one F) R _d0.1) (Weave.m_swap (Weave.s_pow M n) R R (Weave.m_diag (Weave.s_pow M n) R M (Weave.powerDiag M n) (Weave.m_pre M R R R (Weave.backward M R h) _d0.2)))))))

lemma box_send : Box (send u R) :=
  ⟨a.send_one ▸ send_mono u a.box.one,
    (a.send_mul le_rfl le_rfl).ge.trans (send_mono u a.box.over)⟩

lemma pocket_send (p : Pocket R I) : Pocket (send u R) (send u I) :=
  ⟨(a.send_mul le_rfl p.le).ge.trans (send_mono u p.over),
   send_mono u p.le⟩

lemma pocket_pull (h : Over (send u R) D) : Pocket R (pull R u D) :=
  ⟨Span.mul_le.mpr fun _ _ hx hy =>
    let ⟨g,v⟩ := a.mem_pull.mp hy
    a.mem_pull.mpr ⟨a.box.mul_mem hx g,by rw [a.mul hx g]; exact h.mul_mem (mem_send u hx) v⟩,
   fun _ hx => (a.mem_pull.mp hx).1⟩

lemma box_pull (h : Box D) : Box (pull R u D) :=
  ⟨Span.one_le.mpr (a.mem_pull.mpr ⟨a.box.one_mem,a.one.symm ▸ h.one_mem⟩),
   Span.mul_le.mpr fun _ _ hx hy =>
     let ⟨x,g⟩ := a.mem_pull.mp hx
     let ⟨y,v⟩ := a.mem_pull.mp hy
     a.mem_pull.mpr ⟨a.box.mul_mem x y,by rw [a.mul x y]; exact h.mul_mem g v⟩⟩

lemma prime_pull (p : PrimeAt D G) (le : send u R ≤ D) :
    PrimeAt R (pull R u G) where
  box := a.box
  pocket := a.pocket_pull (by focus (rename_i _ri0 _ri1; exact (Weave.m_pre (send u R) G G D (Weave.backward (send u R) D le) p.2.1)))
  proper := fun h =>
    let ⟨_,w⟩ := a.mem_pull.mp (Span.one_le.mp h)
    p.proper (Span.one_le.mpr (a.one ▸ w))
  prime _ _ hx hy w := by
    have v := (a.mem_pull.mp w).2
    rw [a.mul hx hy] at v
    exact (p.prime (le (mem_send u hx)) (le (mem_send u hy)) v).imp
      (fun g => a.mem_pull.mpr ⟨hx,g⟩) (fun g => a.mem_pull.mpr ⟨hy,g⟩)

lemma prime_ker : PrimeAt R (pull R u 0) := a.prime_pull a.box_send.zero_prime le_rfl

lemma fg (h : FG M N) (m : 1 ≤ M) (hm : M ≤ R) (hn : N ≤ R) :
    FG (send u M) (send u N) := by
  obtain ⟨s,rfl⟩ := h
  have le : hull (s : Set F) ≤ R := by focus (rename_i _ri0 _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul M (hull (SetLike.coe s)); (fun h_1 ↦ h (Weave.forward (hull (SetLike.coe s)) R h_1)) (Weave.m_pre (hull (SetLike.coe s)) (Weave.s_one F) R _d0 (Weave.m_swap (Weave.s_one F) (hull (SetLike.coe s)) _d0 (Weave.m_pre (Weave.s_one F) (hull (SetLike.coe s)) _d0 M (Weave.backward (Weave.s_one F) M m) (Weave.ident _d0))) (Weave.backward _d0 R hn))))
  rw [a.send_mul hm le,a.send_hull (fun _ hx => le (mem_hull hx))]
  exact FG.hull _ (s.finite_toSet.image u)

lemma noeth_send (h : Noeth R R) : Noeth (send u R) (send u R) :=
  ⟨a.box_send.over, fun D d le => by
    have p := a.pocket_pull d
    have g := a.fg (h.small p.over p.le) a.box.one le_rfl p.le
    rwa [a.send_pull,inf_eq_right.mpr le] at g⟩

lemma unit_send (h : UnitAt R x) : UnitAt (send u R) (u x) := by
  have e := a.mul h.mem h.inv_mem
  rw [mul_inv_cancel₀ h.ne,a.one] at e
  focus (rename_i _ri0 _ri1; exact (Classical.byContradiction fun h_1 ↦ have _d0 := Weave.m_pre (Weave.s_one H) (Weave.s_one H); let _d1 := Weave.times (u x) (u x⁻¹); let _d2 := Weave.minus (Weave.co H) _d1; have _d3 := _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co H)) (Weave.backward (Weave.s_one H) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co H)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co H)) (Weave.s_one H) atom_one)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co H)) (Weave.s_one H) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.triangleZ _d2 _d1 (Weave.co H) (Weave.minus_eq (Weave.co H) _d1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one H) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_zero H) (Weave.memBackward _d2 (Weave.s_zero H) ((Weave.van_iff _d2).mpr ((Weave.eqEl (Weave.co H) _d1).mpr e))) (Weave.m_zero (Weave.s_one H) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)))) (Weave.m_refl (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)))); have _d4 := Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)); let _d5 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (u x)); have _d6 := Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (_d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (u x⁻¹))) (atom_mul (u x) (u x⁻¹)); let _d7 := _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (u x))); (fun h ↦ Weave.nonzero H (Weave.forward (Weave.s_one H) (Weave.s_zero H) h)) (_d0 (Weave.s_zero H) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) _d3 (_d4 (Weave.s_one H) (Weave.s_zero H) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (u x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (u x⁻¹)) (Weave.s_zero H) _d6 (Classical.byContradiction fun h_2 ↦ h_1 (UnitAt.mk (fun h ↦ h_2 (Weave.memBackward (u x) (Weave.s_zero H) ((Weave.van_iff (u x)).mpr h))) (Weave.memForward (u x) (send u R) (Weave.memBackward (u x) (send u R) (mem_send u h.mem))) (Weave.memForward (Weave.inv (u x)) (send u R) (Weave.m_swap (Weave.s_one H) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (u x))) (send u R) (Weave.m_pre (Weave.s_one H) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (u x))) (send u R) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) _d3 (_d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (u x))) (send u R) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (u x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (u x⁻¹)) _d7 _d6 (Weave.ident _d7) (Weave.m_swap _d7 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (u x⁻¹)) (send u R) (Weave.m_pre _d7 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (u x⁻¹)) (send u R) (Weave.s_one H) (Weave.backward _d7 (Weave.s_one H) (Weave.inv_le (u x))) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (u x⁻¹)) (Weave.s_one H) (send u R) (Weave.memBackward (u x⁻¹) (send u R) (mem_send u h.inv_mem))))))))))) (Weave.m_swap (Weave.s_zero H) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (u x⁻¹)) (Weave.s_zero H) (Weave.m_zero (OAI.NumberTheory.RankCircuits.XL.Silk.atom (u x⁻¹)) (Weave.s_zero H)))))))

lemma inv (h : UnitAt R x) : u (x⁻¹) = (u x)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← a.mul h.mem h.inv_mem,mul_inv_cancel₀ h.ne,a.one])

lemma safe_send (s : Safe R) : Safe (send u R) := by
  refine ⟨a.box_send,fun b hb => ?_⟩
  obtain ⟨x,hx,rfl⟩ := (a.send_mem le_rfl).mp hb
  by_cases n : x = 0
  · rw [n,a.zero,inv_zero]; exact zero_mem _
  exact (a.unit_send ⟨n,hx,s.inv hx⟩).inv_mem

lemma compose {v : H → A} (b : OnRing D v) (le : send u R ≤ D) :
    OnRing R (v ∘ u) := by
  refine ⟨a.box,?_,?_,?_⟩ <;> simp only [Function.comp_apply]
  · rw [a.one,b.one]
  · intro _ _ x y
    rw [a.add x y,b.add (le (mem_send u x)) (le (mem_send u y))]
  · intro _ _ x y
    rw [a.mul x y,b.mul (le (mem_send u x)) (le (mem_send u y))]

lemma extend_den {s : Set F} (d : Denom R s) (nz : ∀ x ∈ s, u x ≠ 0) :
    ∃ v, OnRing (den R s) v ∧ ∀ x ∈ R, v x = u x := by
  have lift x (hx : x ∈ den R s) :
      ∃ b, ∀ t ∈ s, t*x ∈ R → u t*b = u (t*x) := by
    obtain ⟨z,hz,zx⟩ := d.mem.mp hx
    refine ⟨(u z)⁻¹ * u (z*x),fun t ht tx => ?_⟩
    rw [mul_left_comm,← a.mul (d.le ht) zx,mul_left_comm t,a.mul (d.le hz) tx,
      inv_mul_cancel_left₀ (nz z hz)]
  choose! v e using lift
  have agree x (hx : x ∈ R) : v x = u x := by
    simpa only [a.one,one_mul] using e x (d.le_den hx) 1 d.one (by simpa)
  refine ⟨v, ⟨d.box_den,(agree _ d.box.one_mem).trans a.one,?_,?_⟩,agree⟩
  · intro x y hx hy
    obtain ⟨t,ht,_⟩ := d.mem.mp hx
    obtain ⟨z,hz,_⟩ := d.mem.mp hy
    have m := d.mul ht hz
    have tx : t*z*x ∈ R := by focus (rename_i _ri0 _ _ri2 _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.times (Weave.times t z) x; let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)); (fun h_1 ↦ h (Weave.memForward _d0 R h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t z)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t z)) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t z)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x))) (atom_mul (Weave.times t z) x)) (Weave.m_refl (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t z))) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t z)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t z)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) R (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t z)) (_d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z))) (atom_mul t z)) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t x)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t x)) (_d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x))) (atom_mul t x)) (Weave.memBackward (Weave.times t x) R _ri2)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) R R R (Weave.memBackward z R (d.le hz)) d.box.2))))))
    have ty : t*z*y ∈ R := by focus (rename_i _ri0 _ _ _ri3; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.times (Weave.times t z) y; (fun h_1 ↦ h (Weave.memForward _d0 R h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t z)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t z)) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t z)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))) (atom_mul (Weave.times t z) y)) (Weave.m_refl (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t z))) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t z)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) R (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t z)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) R (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times t z)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z))) (atom_mul t z)) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times z y)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times z y)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))) (atom_mul z y)) (Weave.memBackward (Weave.times z y) R _ri3)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (t)) R R R (Weave.memBackward t R (d.le ht)) d.box.2))))))
    apply mul_left_cancel₀ (nz _ m)
    rw [mul_add, e x hx _ m tx,e y hy _ m ty,e _ (add_mem hx hy) _ m, mul_add,a.add tx ty]
    rw [mul_add]
    exact add_mem tx ty
  · intro x y hx hy
    obtain ⟨t,ht,tx⟩ := d.mem.mp hx
    obtain ⟨z,hz,zy⟩ := d.mem.mp hy
    have m := d.mul ht hz
    apply mul_left_cancel₀ (nz _ m)
    rw [e _ (d.box_den.mul_mem hx hy) _ m, a.mul (d.le ht) (d.le hz), mul_mul_mul_comm t,
      a.mul tx zy, mul_mul_mul_comm (u t), e x hx _ ht tx, e y hy _ hz zy]
    rw [mul_mul_mul_comm]
    exact d.box.mul_mem tx zy

end OnRing
end OAI.NumberTheory.RankCircuits.XL.Silk
end
end
end


