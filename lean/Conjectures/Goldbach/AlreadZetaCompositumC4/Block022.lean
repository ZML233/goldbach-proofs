import Conjectures.Goldbach.AlreadZetaCompositumC4.Block021
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block018
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.EquivFin
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block020
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section FileRieszCapRows
/-!
SPDX-License-Identifier: Apache-2.0

# 正方读数表的双窗实现

所有输入先补高段，再把同一变换逐槽作用于整张表。
每张叶在乘法轨上给出恰好一次标记。
每行的宽度公式只对输入断言，输出用跨行守恒。
-/

noncomputable section
namespace Goldbach.Carry.Cyc.Fiber.Assembly
open NumberField Finset Sum
open Goldbach.Cubic.Period
open Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.Arch.Far
open Goldbach.Cubic.Period.Arch.Cap
open Goldbach.Arithmetic (Mixer)
open Goldbach.Cyclotomic
open scoped Classical

namespace Line
variable {G : Type} (u : Line G) (w : Window)

def Inside : Prop := ∀ g x, x ∉ Set.Ico w.lo w.hi → u.value g x = 0

theorem inside_of_bounds (h : ∀ i, w.lo < (u.terms i).lo ∧ (u.terms i).hi < w.hi) :
    u.Inside w := by
  let _ := u.finite
  intro g x hx
  change profile u.terms g x = 0
  refine sum_eq_zero fun i _ => ?_
  have hn : ¬ covers (u.terms i) g x := fun t =>
    hx ⟨(h i).1.le.trans t.2.1,t.2.2.trans (h i).2⟩
  exact ite_eq_right hn

theorem attach_value (v : Line G) {X : ℝ} (hX : 0 < X) (g : G) (x : ℝ) :
    (u.attach v X).value g x = u.value g x + v.value g (x/X) := by
  let _ := u.finite
  let _ := v.finite
  exact Window.joined_profile u.terms v.terms hX g x

def girth (g : G) :=
  letI := u.finite
  Window.labelWidth u.terms g

variable [Fintype G]

def partner (z : ℝ) :=
  letI := u.finite
  make (w.cap u.terms z)

variable {u w} {p X : ℝ}

theorem partner_value (h : u.Inside w) (z : ℝ) (g : G) (x : ℝ) :
    (u.partner w z).value g x = w.fill z x - u.value g x := by
  let _ := u.finite
  exact w.cap_profile u.terms h z g x

theorem partner_width (h : u.Inside w) (z : ℝ) (hX : 0 < X)
    (he : w.hi = p*w.lo) (g : G) :
    (u.attach (u.partner w z) X).girth g = z * Real.log p := by
  let _ := u.finite
  exact (w.cap_width u.terms h z hX g).trans (by rw [w.ratio he])

theorem partner_mark (h : u.Inside w)
    (hb : ∀ g x, u.value g x = 0 ∨ u.value g x = 1)
    (hp : 1 < p) (he : w.hi = p*w.lo) (n : ℕ) (g : G) {x : ℝ} (hx : 0 < x) :
    ∃! k : ℤ, (u.attach (u.partner w 1) (p^n)).value g (x*p^k) = 1 := by
  let _ := u.finite
  exact w.binary_orbit u.terms (w.cap u.terms 1) h hp he
    (w.cap_profile u.terms h 1) hb n g hx

end Line

namespace Ledger
variable {G I : Type} {J z : ℕ}
variable (d : Ledger G I J) (act : Rows I J → Finset (Fin z)) (w : Window)

/-- 对每个输入只读低段。 -/
structure Seated : Prop where
  counts : d.Counts act
  leaf : ∀ i, (d.leaf i).Inside w
  values : ∀ i g x, ∃ n : ℕ, n ≤ z ∧ (d.supplied i).value g x = (n:ℝ)
  binary : ∀ i l g x, (d.marked act i l).value g x = 0 ∨ (d.marked act i l).value g x = 1

variable {d act w}

theorem Seated.inside (h : d.Seated act w) (i : Rows I J) : (d.supplied i).Inside w := by
  intro g x hx
  rw [supplied,Line.value_scaled,h.leaf i g x hx,mul_zero]

theorem Seated.markInside (h : d.Seated act w) (i : Rows I J) (l : Fin z) :
    (d.marked act i l).Inside w := by
  intro g x hx
  rw [marked,Line.value_enabled,h.leaf i g x hx,ite_self]

variable [Fintype G] (d w)

def collars (z : ℕ) (i : Rows I J) := (d.supplied i).partner w z

def tags (act : Rows I J → Finset (Fin z)) (i : Rows I J) (l : Fin z) :=
  (d.marked act i l).partner w 1

def left (z : ℕ) (X : ℝ) (i : Rows I J) :=
  (d.supplied i).attach (d.collars w z i) X

def stamped (act : Rows I J → Finset (Fin z)) (X : ℝ) (i : Rows I J) (l : Fin z) :=
  (d.marked act i l).attach (d.tags w act i l) X

variable {d w} {X p : ℝ}

theorem Seated.all_marks (h : d.Seated act w) (hX : 0 < X) (i : Rows I J) (g : G) (x : ℝ) :
    (∑ l, (d.stamped w act X i l).value g x) = (d.left w z X i).value g x := by
  simp only [stamped,left,tags,collars,Line.attach_value _ _ hX,
    Line.partner_value (h.inside i),fun l => Line.partner_value (h.markInside i l)]
  rw [sum_add_distrib,sum_sub_distrib,d.marked_sum act h.counts,d.marked_sum act h.counts]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Window.fill]
  split <;> simp

theorem Seated.one_mark (h : d.Seated act w) (hp : 1 < p) (he : w.hi = p*w.lo)
    (n : ℕ) (i : Rows I J) (l : Fin z) (g : G) {x : ℝ} (hx : 0 < x) :
    ∃! k : ℤ, (d.stamped w act (p^n) i l).value g (x*p^k) = 1 :=
  Line.partner_mark (h.markInside i l) (h.binary i l) hp he n g hx

theorem Seated.mark_width (h : d.Seated act w) (hX : 0 < X) (he : w.hi = p*w.lo)
    (i : Rows I J) (l : Fin z) (g : G) :
    (d.stamped w act X i l).girth g = Real.log p :=
  (Line.partner_width (h.markInside i l) 1 hX he g).trans (one_mul _)

theorem Seated.left_width (h : d.Seated act w) (hX : 0 < X) (he : w.hi = p*w.lo)
    (i : Rows I J) (g : G) :
    (d.left w z X i).girth g = (z:ℝ) * Real.log p :=
  Line.partner_width (h.inside i) z hX he g

variable [Fintype I] (d w)

abbrev bank (i : Rows I J) := (d.supplied i).terms

def roofs (z : ℕ) (T : Mixer (Rows I J)) (i : Rows I J) :=
  letI : ∀ j, Fintype (d.supplied j).shape := fun j => (d.supplied j).finite
  Line.make (Route.high w d.bank z T.order i)

def right (z : ℕ) (c : I) (T : Mixer (Rows I J)) (X : ℝ) (i : Rows I J) :=
  (d.padded c i).attach (d.roofs w z T i) X

variable {d w} {T : Mixer (Rows I J)} {c : I}

theorem Seated.on_grid (h : d.Seated act w) :
    letI : ∀ j, Fintype (d.supplied j).shape := fun j => (d.supplied j).finite
    Route.Valid w d.bank z := by
  let _ : ∀ j, Fintype (d.supplied j).shape := fun j => (d.supplied j).finite
  exact ⟨h.inside,h.values⟩

theorem Seated.transmitted (h : d.Seated act w) (ht : Aligned d c T)
    (hX : w.hi/w.lo ≤ X) (g : G) (x : ℝ) (i : Rows I J) :
    (d.right w z c T X i).value g x =
      (T.order (fun j => ⌊(d.left w z X j).value g x⌋₊) i:ℝ) := by
  let _ : ∀ j, Fintype (d.supplied j).shape := fun j => (d.supplied j).finite
  have hT : Route.Balanced T.order := T.balance
  have hs : Route.Valid w d.bank z := h.on_grid
  have a : (d.padded c i).value g x = profile (Route.low w d.bank T.order i) g x :=
    (ht.2.2 g x i).trans (Route.low_profile hs hT i g x).symm
  refine Eq.trans ?_ (Route.output_profile hs hT hX g x i)
  rw [right,Line.attach_value _ _ (Route.positive hX),a,Route.outputRows,
    Window.joined_profile _ _ (Route.positive hX)] <;> rfl

theorem Seated.left_integer (h : d.Seated act w) (hX : w.hi/w.lo ≤ X)
    (g : G) (x : ℝ) (i : Rows I J) :
    ∃ n : ℕ, n ≤ z ∧ (d.left w z X i).value g x = (n:ℝ) := by
  let _ : ∀ j, Fintype (d.supplied j).shape := fun j => (d.supplied j).finite
  have hs : Route.Valid w d.bank z := h.on_grid
  exact ⟨_,Route.slot_le hs X g x i,Route.input_profile hs hX g x i⟩

theorem Seated.equal_powers (h : d.Seated act w) (ht : Aligned d c T)
    (hX : w.hi/w.lo ≤ X) (k : ℕ) (g : G) (x : ℝ) :
    ∑ i, (d.right w z c T X i).value g x ^ k =
      ∑ i, (d.left w z X i).value g x ^ k := by
  have hp : Route.Balanced T.order := T.balance
  let f := fun j => ⌊(d.left w z X j).value g x⌋₊
  simp only [h.transmitted ht hX]
  refine (hp.powers f k).trans (sum_congr rfl fun i _ => ?_)
  obtain ⟨n,_,hn⟩ := h.left_integer hX g x i
  simp only [f,hn,Nat.floor_natCast]

theorem Seated.equal_totals (h : d.Seated act w) (ht : Aligned d c T)
    (hX : w.hi/w.lo ≤ X) :
    (∀ g, ∑ i, (d.right w z c T X i).girth g = ∑ i, (d.left w z X i).girth g) ∧
    (∑ i, (d.right w z c T X i).mass) = ∑ i, (d.left w z X i).mass := by
  let u := d.right w z c T X
  let v := d.left w z X
  let _ : ∀ i, Fintype (u i).shape := fun i => (u i).finite
  let _ : ∀ i, Fintype (v i).shape := fun i => (v i).finite
  have he := Route.conserved_of_powers (fun i => (u i).terms) (fun i => (v i).terms)
    (h.equal_powers ht hX)
  exact ⟨he.width,he.total_square⟩

theorem Seated.output_width (h : d.Seated act w) (ht : Aligned d c T)
    (hX : w.hi/w.lo ≤ X) (he : w.hi = p*w.lo) (g : G) :
    ∑ i, (d.right w z c T X i).girth g = (Fintype.card (Rows I J):ℝ) * (z * Real.log p) := by
  rw [(h.equal_totals ht hX).1 g]
  simp only [fun i => h.left_width (Route.positive hX) he i g,sum_const,card_univ,nsmul_eq_mul]

end Ledger

section Real

variable {G I : Type} [Group G] [Fintype G] {M m : ℕ} [Fact M.Prime]
variable (s : I → Arch.Carry.Input G M) (y : Line G) (b : I → Fin m) (J : ℕ)

theorem seated_frame (hj : 0 < J) (w : Window)
    (hs : ∀ i, ((frame s y b J).leaf i).Inside w) :
    (frame s y b J).Seated (seats b J) w := by
  refine ⟨seat_counts s y b J hj,hs,?_,?_⟩
  · exact fun i g x => ⟨_,Ledger.enough s b J g x i,
      Ledger.supply_real s y b J hj g x i⟩
  · rintro (i|⟨i,k⟩) l g x
    · rw [first_value,Dyadic.Batch.bit]
      split <;> simp
    · rw [other_value,Dyadic.Batch.bit]
      split <;> simp

end Real

section Original

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (hd : ¬ (M:ℤ) ∣ discr F)
variable {m : ℕ} (t : ℕ → Gal(F/ℚ)) (r : ℕ → ℝ) (hr : Dyadic.Cuts m r)
variable (hM : 7 ≤ M) (X : ℝ) (J : ℕ)

abbrev activeSlots := seats (fun i : indexes F E M hd t r hr => i.val.2) J

theorem seated_actual (hj : 0 < J) (w : Window)
    (hs : ∀ i j, w.lo < ((RealBook.trialRows F E M hd t r hr hM X J i).terms j).lo ∧
      ((RealBook.trialRows F E M hd t r hr hM X J i).terms j).hi < w.hi) :
    (actualSquare F E M hd t r hr hM X J).Seated (activeSlots F E M hd t r hr J) w := by
  apply seated_frame (grid F E M hd t r hr hM X)
    (Line.make (finalBand F E M hd t r hr J))
    (fun i : indexes F E M hd t r hr => i.val.2) J hj
  intro i
  apply Line.inside_of_bounds
  exact hs (inr i)

end Original
end Goldbach.Carry.Cyc.Fiber.Assembly
end
end FileRieszCapRows

section FileCycPrismSplit
/-!
SPDX-License-Identifier: Apache-2.0

# 标记素数的完全分裂

在一个上方素理想上给出恒等算术 Frobenius。共轭把这一等式送到所有上方
素理想，有限域上 Frobenius 的阶给出剩余次数。判别式条件只用于消去惯性。
素位采用公开 Arith 的 PPlace，与理想之间沿用 CycPrismPlace 的双射。
-/
noncomputable section

open NumberField Module
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Pointwise

namespace Goldbach.Cyclotomic.AtPrism

variable (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]

/-- 只在一个上方理想处要求恒等算术 Frobenius。 -/
abbrev IdentityFrob :=
  ∃ Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), IsArithFrobAt ℤ (1 : Gal(K/ℚ)) Q

theorem residue_degree_one (q : Above K p) (hf : IsArithFrobAt ℤ (1 : Gal(K/ℚ)) q.val) :
    q.val.inertiaDeg ℤ = 1 := by
  have : q.val.IsMaximal := above_maximal K p q
  have : Finite (ℤ ⧸ Ideal.span {(p : ℤ)}) :=
    Nat.finite_of_card_ne_zero (by rw [Int.card_ideal_quot]; exact (Fact.out : p.Prime).ne_zero)
  have : Finite (𝓞 K ⧸ q.val) :=
    Ideal.finiteQuotientOfFreeOfNeBot q.val (prime_ne_bot K p q.val)
  let : Field (ℤ ⧸ Ideal.span {(p : ℤ)}) := Ideal.Quotient.field _
  let : Field (𝓞 K ⧸ q.val) := Ideal.Quotient.field _
  let : Fintype (ℤ ⧸ Ideal.span {(p : ℤ)}) := Fintype.ofFinite _
  have he : FiniteField.frobeniusAlgHom (ℤ ⧸ Ideal.span {(p : ℤ)}) (𝓞 K ⧸ q.val) = 1 := by
    refine DFunLike.ext _ _ fun x => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change (Ideal.Quotient.mk q.val a) ^ Fintype.card (ℤ ⧸ Ideal.span {(p : ℤ)}) =
      Ideal.Quotient.mk q.val a
    rw [← Nat.card_eq_fintype_card, Int.card_ideal_quot, ← map_pow]
    simpa only [pow_one, one_smul] using (frob_iterate K p q.val hf 1 a).symm
  rw [Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span {(p : ℤ)}) q.val,
    ← FiniteField.orderOf_frobeniusAlgHom, he, orderOf_one]

section Galois
variable [IsGalois ℚ K]

omit [Fact p.Prime] in
theorem identity_at (hf : IdentityFrob K p) (q : Above K p) :
    IsArithFrobAt ℤ (1 : Gal(K/ℚ)) q.val := by
  obtain ⟨Q, hQ, h⟩ := hf
  have : Q.IsPrime := hQ.1
  have : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQ.2
  obtain ⟨σ, he⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
    (Ideal.span {(p : ℤ)}) Q q.val Gal(K/ℚ)
  have ht := h.conj σ
  rw [he, mul_one, mul_inv_cancel] at ht
  exact ht

theorem split_degrees (hu : ¬ (p : ℤ) ∣ discr K) (hf : IdentityFrob K p) (q : Above K p) :
    q.val.ramificationIdx ℤ = 1 ∧ q.val.inertiaDeg ℤ = 1 := by
  refine ⟨?_, residue_degree_one K p q (identity_at K p hf q)⟩
  rw [← inertia_card K p q.val, Subgroup.card_eq_one]
  exact inertia_trivial K p q.val hu

theorem split_norm (hf : IdentityFrob K p) (q : Above K p) : Ideal.absNorm q.val = p := by
  rw [← Ideal.pow_inertiaDeg p q.val, residue_degree_one K p q (identity_at K p hf q), pow_one]

theorem split_localDegree (hu : ¬ (p : ℤ) ∣ discr K) (hf : IdentityFrob K p) (q : Above K p) :
    localDegree K p q = 1 := by
  obtain ⟨he, hres⟩ := split_degrees K p hu hf q
  rw [localDegree, he, hres, one_mul]

theorem split_above_card (hu : ¬ (p : ℤ) ∣ discr K) (hf : IdentityFrob K p) :
    Fintype.card (Above K p) = finrank ℚ K := by
  have ht : (∑ q : Above K p, localDegree K p q) = finrank ℚ K := by
    unfold localDegree
    rw [Ideal.sum_ramification_inertia_eq_card _ (𝓞 K) (G := Gal(K/ℚ)),
      IsGalois.card_aut_eq_finrank]
  simpa only [split_localDegree K p hu hf, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one] using ht

theorem split_place_card (hu : ¬ (p : ℤ) ∣ discr K) (hf : IdentityFrob K p) :
    Fintype.card (PPlace K p) = finrank ℚ K :=
  (Fintype.card_congr (aboveEquiv K p)).symm.trans (split_above_card K p hu hf)

/-- 固定一个位置后，所有自同构恰好遍历上方素理想一次。 -/
theorem split_orbit (hu : ¬ (p : ℤ) ∣ discr K) (hf : IdentityFrob K p) (q : Above K p) :
    Function.Bijective (fun σ : Gal(K/ℚ) => movePrime K p σ q) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro w
    obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
      (Ideal.span {(p : ℤ)}) q.val w.val Gal(K/ℚ)
    exact ⟨σ, Subtype.ext hσ⟩
  · rw [split_above_card K p hu hf, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

/-- 任意两槽的整元同余判别都固定原标签。 -/
theorem split_contact (hu : ¬ (p : ℤ) ∣ discr K) (hf : IdentityFrob K p) (q : Above K p)
    (d : ℕ) (g k : Gal(K/ℚ)) : Contact q.val p d g k ↔ g = k := by
  rw [contact_iff_eq K p q.val hu (identity_at K p hf q), one_pow, one_mul]

end Galois

/-- 正规数域的直接入口。剩余次数、分歧指数、局部度数和素位数均为实际值。 -/
theorem split_of_identity [Normal ℚ K] (hu : ¬ (p : ℤ) ∣ discr K) (hf : IdentityFrob K p) :
    (∀ v : PPlace K p, v.val.f = 1 ∧ v.val.e = 1 ∧ v.val.deg = 1 ∧
      Ideal.absNorm v.val.asIdeal = p ∧ IsArithFrobAt ℤ (1 : Gal(K/ℚ)) v.val.asIdeal) ∧
    Fintype.card (PPlace K p) = finrank ℚ K := by
  have : IsGalois ℚ K := ⟨⟩
  refine ⟨fun v => ?_, split_place_card K p hu hf⟩
  let q := idealAt K p v
  obtain ⟨he, hres⟩ := split_degrees K p hu hf q
  exact ⟨hres, he, split_localDegree K p hu hf q, split_norm K p hf q, identity_at K p hf q⟩

end Goldbach.Cyclotomic.AtPrism
end
end FileCycPrismSplit

section FileRieszLensWindow
/-!
SPDX-License-Identifier: Apache-2.0

# 实际局部模型与共同分裂周期

公开 JetsPart02 的 Fontaine 构造在每个有理素数上给出同一个带 Lifts
的 Prism。有限位仅决定进入该模型的局部分支。下文把分支、绝对值、
所有正差的 Frobenius 读数接到实账本，再固定原行共用的报价表。
-/
noncomputable section

namespace Goldbach.Carry.Cyc.Fiber.Lens

open NumberField Module Finset Filter
open Goldbach.Cyclotomic Goldbach.Cyclotomic.AtPrism
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Arch
open Goldbach.Arithmetic.Contact
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets (Prism)
open Assembly RealBook
open scoped Classical Pointwise Topology

local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

section Model

variable (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]

def model (p : Nat.Primes) : Prism p E :=
  (OAI.NumberTheory.Beal.Jets.prisms E p).choose

def family : PrimePorts.Prismatic E := fun v => model E v.resPrime

theorem lifts (p : Nat.Primes) : (model E p).Lifts :=
  (OAI.NumberTheory.Beal.Jets.prisms E p).choose_spec

theorem available {I : Type} [Fintype I] (p : I → Nat.Primes) : Available E p :=
  fun q _ => ⟨model E q⟩

theorem by_prime (p : Nat.Primes) :
    PrimePorts.families E (family E) p = constantFamily E p (model E p) := by
  funext v
  have move (a b : Nat.Primes) (h : a = b) :
      (h ▸ model E a : Prism b E) = model E b := by
    subst b
    rfl
  exact (move p v.val.resPrime (Subtype.ext v.property.symm)).symm

variable (v : FinPlace E)

local instance over_res : v.asIdeal.LiesOver (Ideal.span {(v.resPrime.val : ℤ)}) :=
  ⟨v.under_int.symm⟩

theorem site_lifts : (family E v).Lifts := lifts E v.resPrime

/-- 槽号不改变整元在相应分支的离散绝对值。 -/
theorem integral_norm (s : ℕ) (g : Gal(E/ℚ)) (a : 𝓞 E) :
    ‖(family E v).ev (s,branches E v g) ((family E v).of a)‖ =
      pAbs E v.resPrime.val v.asIdeal (g • a) := by
  rw [Prism.ev_of]
  exact norm_integer E v (g • a)

theorem discrete (s : ℕ) (a : 𝓞 E) :
    ‖(family E v).ev (s,Prism.atPlace v) ((family E v).of a)‖ =
      v.abv (algebraMap (𝓞 E) E a) := by
  rw [Prism.ev_of]
  exact Prism.norm_atPlace v _

theorem zero_entry (hu : ¬ (v.resPrime.val:ℤ) ∣ discr E) (s : ℕ) (g k : Gal(E/ℚ)) :
    raw E v (family E v) s 0 g k = 0 := by
  by_cases he : g = k
  · subst k
    exact raw_diag E v (family E v) s g
  have hh : branches E v g ≠ branches E v k := (branches E v).injective.ne he
  rw [Goldbach.Cyclotomic.AtPrism.raw_eq, add_zero, (family E v).contact_unram (Prism.unit_place v hu) s hh,
    Real.log_one, neg_zero]

/-- 由行和及唯一可能的列得到逐项值，算术 Frobenius 左乘低槽标签。 -/
theorem positive_entry (hu : ¬ (v.resPrime.val:ℤ) ∣ discr E)
    {φ : Gal(E/ℚ)} (hf : IsArithFrobAt ℤ φ v.asIdeal)
    (s d : ℕ) (hd : 0 < d) (g k : Gal(E/ℚ)) :
    raw E v (family E v) s d g k =
      if g = φ^d * k then Real.log v.resPrime.val else 0 := by
  have hs (j : Gal(E/ℚ)) (h : raw E v (family E v) s d g j ≠ 0) : g = φ^d * j :=
    (family E v).positions (branches E v) φ s d (Prism.unit_place v hu)
      (Prism.frob_place v hf) h
  split
  next he =>
    rw [← raw_row E v (family E v) s d hd g]
    symm
    refine sum_eq_single k (fun j _ hj => ?_) (by simp)
    by_contra hn
    exact hj (mul_left_cancel ((hs j hn).symm.trans he))
  next he =>
    by_contra hn
    exact he (hs k hn)

theorem grid_entry (hu : ¬ (v.resPrime.val:ℤ) ∣ discr E)
    {φ : Gal(E/ℚ)} (hf : IsArithFrobAt ℤ φ v.asIdeal)
    (B : LatticeData v.resPrime) (d : ℕ) (u : ℝ) (g k : Gal(E/ℚ)) :
    PrimePorts.localKernel E v (family E v) B d u g k =
      if 0 < d ∧ g = φ^d * k then Real.log v.resPrime.val else 0 := by
  unfold PrimePorts.localKernel shifted
  by_cases hd : 0 < d
  · have hn : (Fintype.card Gal(E/ℚ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [positive_entry E v hu hf _ d hd, ← mul_assoc, mul_right_cancel_iff, hd, true_and,
      sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hn]
  · have h0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst d
    simp [zero_entry E v hu]

theorem grid_mixed (hu : ¬ (v.resPrime.val:ℤ) ∣ discr E)
    {φ : Gal(E/ℚ)} (hf : IsArithFrobAt ℤ φ v.asIdeal)
    (B : LatticeData v.resPrime) (d : ℕ) (hd : 0 < d) (u : ℝ)
    (x y : Gal(E/ℚ) → ℝ) :
    mixed (PrimePorts.localKernel E v (family E v) B d u) x y =
      Real.log v.resPrime.val * ∑ k, x (φ^d * k) * y k :=
  (family E v).frob_mixed (branches E v) φ (PrimePorts.level B d u) d
    (Prism.unit_place v hu) (Prism.frob_place v hf) hd x y

/-- 即使每个素位用不同网格，完全分裂素数上的度数平均仍是对角读数。 -/
theorem split_kernel (p : Nat.Primes) (hu : ¬ (p.val:ℤ) ∣ discr E)
    (hf : IdentityFrob E p.val) (L : PrimePorts.Meshes E)
    (d : ℕ) (hd : 0 < d) (u : ℝ) (x y : Gal(E/ℚ) → ℝ) :
    PrimePorts.kernel E (PrimePorts.families E (family E)) (PrimePorts.levels E L)
      (p,d) u x y = Real.log p.val * ∑ g, x g * y g := by
  rw [PrimePorts.kernel_read]
  have he (w : PPlace E p.val) :
      mixed (PrimePorts.localKernel E w.val (family E w.val) (L w.val) d u) x y =
        Real.log p.val * ∑ g, x g * y g := by
    have hφ := ((split_of_identity E p.val hu hf).1 w).2.2.2.2
    have hw : ¬ (w.val.resPrime.val:ℤ) ∣ discr E := by rwa [w.property]
    rw [grid_mixed E w.val hw hφ (L w.val) d hd u x y, w.property]
    simp only [one_pow, one_mul]
  simp_rw [he]
  rw [← avg_eq, placeAvg_const]

end Model

section Moving

variable {G I H : Type} {J z : ℕ}

abbrev Inputs (I : Type) (J : ℕ) := I ⊕ (I × Fin J)
abbrev Outputs (I : Type) (J : ℕ) := Unit ⊕ (I × Fin J)
abbrev Extras (G I : Type) (J z : ℕ) := Inputs I J → Fin z → Line G

/-- 测试行和逐座位补行都在同一张网格里。 -/
def tails (V : Caps G I J) (extra : Extras G I J z) :
    Outputs I J ⊕ (Inputs I J ⊕ (Inputs I J ⊕ (Inputs I J × Fin z))) → Line G :=
  Sum.elim V.out (Sum.elim V.inc (Sum.elim V.test (fun w => extra w.1 w.2)))

theorem enabled_cover {q : Nat.Primes} {B : LatticeData q} (u : Line G)
    (h : B.covers u.terms) (b : Prop) [Decidable b] :
    B.covers (u.enabled b).terms := by
  by_cases hb : b
  · have he : u.enabled b = u := ite_eq_left hb
    rw [he]
    exact h
  · have he : u.enabled b = Line.emptyLine G := ite_eq_right hb
    rw [he]
    change B.covers (Fin.elim0 : Fin 0 → Band G)
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-- withCaps 和 gross 涉及的四类拼接行。 -/
structure Covered (d : Ledger G I J) (V : Caps G I J) (extra : Extras G I J z)
    {q : Nat.Primes} (B : LatticeData q) (x : ℝ) : Prop where
  out : ∀ h, B.covers ((d.result h).attach (V.out h) x).terms
  inc : ∀ i, B.covers (((d.leaf i).scaled (d.factor i)).attach (V.inc i) x).terms
  test : ∀ i, B.covers ((d.leaf i).attach (V.test i) x).terms
  seat : ∀ (act : Inputs I J → Finset (Fin z)) i l,
    B.covers ((d.marked act i l).attach (extra i l) x).terms

theorem moved_cover {q : Nat.Primes} {B : LatticeData q} (x : ℝ)
    (d : Ledger G I J) (V : Caps G I J) (extra : Extras G I J z)
    (h : CoversAll (rows d) B)
    (hv : ∀ i, B.covers (Family.shifted (tails V extra i).terms x)) :
    Covered d V extra B x := by
  constructor
  · intro i
    exact cover_join (U := (d.result i).terms) (V := (V.out i).terms) (x := x)
      (h (.inl i)) (hv (.inl i))
  · intro i
    have hi : B.covers (d.leaf i).terms := h (.inr i)
    exact cover_join (U := ((d.leaf i).scaled (d.factor i)).terms) (V := (V.inc i).terms)
      (x := x) (cover_boost hi (d.factor i)) (hv (.inr (.inl i)))
  · intro i
    exact cover_join (U := (d.leaf i).terms) (V := (V.test i).terms) (x := x)
      (h (.inr i)) (hv (.inr (.inr (.inl i))))
  · intro act i l
    exact cover_join (U := (d.marked act i l).terms) (V := (extra i l).terms) (x := x)
      (enabled_cover (d.leaf i) (h (.inr i)) (l ∈ act i)) (hv (.inr (.inr (.inr (i,l)))))

variable [Fintype I] [Fintype H]

theorem common_grid (d : Ledger G I J) (U : H → Line G)
    (V : Caps G I J) (extra : Extras G I J z) :
    ∃ D : Schedule, Stable (rows d) D ∧ Stable U D ∧
      ∀ q x, 1 ≤ x → Covered d V extra (D q x) x := by
  obtain ⟨D,hd,hv⟩ := schedule (Sum.elim (rows d) U) (tails V extra)
  have hr : Stable (rows d) D := ⟨fun q x i => hd.cover q x (.inl i),hd.start⟩
  have hu : Stable U D := ⟨fun q x i => hd.cover q x (.inr i),hd.start⟩
  exact ⟨D,hr,hu,fun q x hx => moved_cover x d V extra (hr.cover q x) (hv q x hx)⟩

omit [Fintype I] in
theorem powers_covered (d : Ledger G I J) (V : Caps G I J) (extra : Extras G I J z)
    {D : Schedule} (h : ∀ q x, 1 ≤ x → Covered d V extra (D q x) x)
    (p : Nat.Primes) (n : ℕ) (q : Nat.Primes) :
    Covered d V extra (D q ((p.val:ℝ)^n)) ((p.val:ℝ)^n) :=
  h q _ (one_le_pow₀ (by exact_mod_cast p.property.one_le : (1:ℝ) ≤ p.val))

end Moving

section Fixed

variable (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]

/-- 仅用于实际阶数的有限求和；不在调用处要求序。 -/
abbrev galOrder : LinearOrder Gal(E/ℚ) :=
  let e := Fintype.equivFin Gal(E/ℚ)
  LinearOrder.lift' e e.injective

def bound (p : Nat.Primes) := max p.val (discr E).natAbs

omit [IsGalois ℚ E] in
theorem unramified_above (p : Nat.Primes) (q : ℕ) (_ : q.Prime) (h : bound E p < q) :
    ¬ (q : ℤ) ∣ discr E :=
  unramified_of_large E ((le_max_right ..).trans_lt h)

structure SplitWindow {I : Type} (U : I → Line Gal(E/ℚ)) (T N : ℕ)
    (l : ℝ) (p : Nat.Primes) : Prop where
  pos : 0 < l
  beyond : T < p.val
  large : N < p.val
  unram : ¬ (p.val:ℤ) ∣ discr E
  inside : ∀ i j, l < ((U i).terms j).lo ∧ ((U i).terms j).hi < p.val * l
  identity : IdentityFrob E p.val
  split : ∀ v : PPlace E p.val, v.val.f = 1 ∧ v.val.e = 1 ∧ v.val.deg = 1 ∧
    Ideal.absNorm v.val.asIdeal = p.val ∧ IsArithFrobAt ℤ (1 : Gal(E/ℚ)) v.val.asIdeal
  count : Fintype.card (PPlace E p.val) = finrank ℚ E

theorem choose_window {I : Type} [Fintype I] (U : I → Line Gal(E/ℚ)) (T N : ℕ) :
    ∃ l p, SplitWindow E U T N l p := by
  obtain ⟨l,p,h₀,hT,hN,hu,hi,hf⟩ := RealBook.window E U T N
  obtain ⟨hs,hc⟩ := split_of_identity E p.val hu hf
  exact ⟨l,p,h₀,hT,hN,hu,hi,hf,hs,hc⟩

end Fixed

section AssemblyBridge

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]

def account (p : Nat.Primes) (D : Schedule) : Reading E :=
  letI := galOrder E
  RealBook.reading F E M (Assembly.places E) (bound E p) (family E) D p

def tableAt (T : ℕ) (D : Schedule) : Slots E M :=
  fixedSlots E M (family E) D T

/-- 直接读取固定报价表的正幂槽，不向调用方索取任何 Frobenius 选择。 -/
theorem unramified_off (T : ℕ) (D : Schedule) (p : Nat.Primes) (d : ℕ)
    (hu : ¬ (p.val:ℤ) ∣ discr E) (hd : 0 < d) (ht : p.val ^ d ≤ T)
    (u : ℝ) (x y : Gal(E/ℚ) → ℝ) :
    ((tableAt E M T D).toTable F E M).off (p.val ^ d) u x y =
      finiteAvg E p.val fun w => Real.log p.val *
        ∑ k, x (chosenFrob E p.val (idealAt E p.val w) ^ d * k) * y k := by
  unfold tableAt fixedSlots PrimePorts.meshSlots
  rw [PrimePorts.off_power E M T _ _ F p d hd ht, PrimePorts.kernel_read]
  refine congrArg (finiteAvg E p.val) ?_
  funext w
  have hw : ¬ (w.val.resPrime.val:ℤ) ∣ discr E := by rwa [w.property]
  have hf : IsArithFrobAt ℤ (chosenFrob E p.val (idealAt E p.val w)) w.val.asIdeal :=
    chosenFrob_spec E p.val (idealAt E p.val w)
  rw [grid_mixed E w.val hw hf _ d hd u x y, w.property]

theorem account_main (p : Nat.Primes) (D : Schedule) :
    (account F E M p D).main =
      Assembly.forms E (conjugation F E M) (reflection F E M) (bound E p) (logDiscr E) := rfl

/-- 额外指定的有限异构族也按同一张表读取。 -/
theorem extra_quote {H : Type} [Fintype H] (U : H → Line Gal(E/ℚ))
    (T : ℕ) (p : Nat.Primes) (D : Schedule) (hs : Stable U D)
    (ht : limit U ≤ T) (hp : T < p.val) (hu : ¬ (p.val:ℤ) ∣ discr E)
    (i : H) (hi : Whole (U i).terms) (x : ℝ) :
    letI := (U i).finite
    (account F E M p D).W x (U i).terms =
      feeAt F E M (tableAt E M T D) (U i).terms := by
  let _ := galOrder E
  exact line_quote F E M (Assembly.places E) (bound E p) (family E) D T p U hs ht
    (le_max_right ..) hp hu i hi x

variable (hd : ¬ (M:ℤ) ∣ discr F) {m : ℕ} (t : ℕ → Gal(F/ℚ)) (r : ℕ → ℝ)
  (hr : Dyadic.Cuts m r) (hM : 7 ≤ M) (X : ℝ) (J : ℕ)

abbrev trial :=
  Assembly.actual F E M hd t r hr hM (J:ℝ) X ((J:ℝ)*Dyadic.height m) J

/-- 与 FullAtScale 对应的有限处结论。母带和存储层共用固定表；
    这里不对远移补段的算术费用作任何假设。 -/
structure Certified (T : ℕ) (p : Nat.Primes) (D : Schedule) : Prop where
  stable : Stable (trialRows F E M hd t r hr hM X J) D
  fit : ∀ i, (pieceAt F E M hd t r hr hM i).fit E M X (tableAt E M T D)
  enough : cutsEnough F E M t r hr J (tableAt E M T D)
  main : (account F E M p D).main =
    Assembly.forms E (conjugation F E M) (reflection F E M) (bound E p) (logDiscr E)
  quotes : ∀ x, Quotes F E M hd t r hr hM J X (J * Dyadic.height m) J
    (account F E M p D) (fun _ _ => tableAt E M T D) (tableAt E M T D) x

theorem certify (T : ℕ) (p : Nat.Primes) (D : Schedule)
    (hj : 0 < J) (hs : Stable (trialRows F E M hd t r hr hM X J) D)
    (ht : threshold F E M hd t r hr hM X J ≤ T)
    (hp : T < p.val) (hu : ¬ (p.val:ℤ) ∣ discr E) :
    Certified F E M hd t r hr hM X J T p D := by
  let _ := galOrder E
  obtain ⟨hf,hc⟩ := all_fit F E M hd t r hr hM X J (family E) D T ht
  refine ⟨hs,hf,hc,account_main F E M p D,fun x => ?_⟩
  have h := all_quotes F E M hd t r hr hM X J (family E) D T (Assembly.places E)
    (bound E p) p hj hs ht (le_max_right ..) hp hu x
  refine ⟨h.1.le,fun i k hk => ?_⟩
  exact ⟨(h.2 i k hk).1.le,(h.2 i k hk).2.le⟩

variable {H : Type} [Fintype H] (U : H → Line Gal(E/ℚ))

/-- 主入口。额外的原行 U 在选 p 之前指定，补段允许看过 p 及周期后再选。
    网格日程固定之后，全部实外参的报价以及全部正向频移的覆盖同时成立。 -/
theorem supply (N : ℕ) (hj : 0 < J) :
    let T := max (threshold F E M hd t r hr hM X J) (limit U)
    ∃ l p, SplitWindow E (Sum.elim (trialRows F E M hd t r hr hM X J) U) T N l p ∧
      ∀ (V : Caps Gal(E/ℚ) (indexes F E M hd t r hr) J)
        (extra : Extras Gal(E/ℚ) (indexes F E M hd t r hr) J (Dyadic.Batch.Z J m)),
      ∃ D : Schedule,
        Certified F E M hd t r hr hM X J T p D ∧
        (∀ q x, 1 ≤ x → Covered (trial F E M hd t r hr hM X J) V extra (D q x) x) ∧
        Stable U D ∧
        ∀ i, Whole (U i).terms → ∀ x : ℝ,
          letI := (U i).finite
          (account F E M p D).W x (U i).terms =
            feeAt F E M (tableAt E M T D) (U i).terms := by
  intro T
  obtain ⟨l,p,hp⟩ := choose_window E (Sum.elim (trialRows F E M hd t r hr hM X J) U) T N
  refine ⟨l,p,hp,fun V extra => ?_⟩
  obtain ⟨D,hs,hu,hc⟩ := common_grid (trial F E M hd t r hr hM X J) U V extra
  exact ⟨D,certify F E M hd t r hr hM X J T p D hj hs (le_max_left ..) hp.beyond hp.unram,
    hc,hu,extra_quote F E M U T p D hu (le_max_right ..) hp.beyond hp.unram⟩

end AssemblyBridge
end Goldbach.Carry.Cyc.Fiber.Lens
end
end FileRieszLensWindow

section FileArchCopiesGrid
/-!
A single set of unit columns for all rows. Both windows use exactly the
same cells. The two local definitions withOrders and column follow
Family.withOrders and Mixer.column, without arithmetic imports.
-/
noncomputable section
open Finset
open Set (Ico)
open scoped Classical

namespace Goldbach.Cubic.Period.Arch.Cap.Grid
open Far (covers readBand profile)
open Route (Slots deck countAt rest rows inputRows outputRows Balanced Valid positive)

variable {B G I : Type*} {ι : B → Type*} {X : ℝ} {z : ℕ}

def withOrders (s : I → Band G) (d : I → ℕ) : I → Band G :=
  fun i => {s i with amp := (d i:ℝ)}

def column (O : (B → ℕ) → B → ℕ) (d : B → I → ℕ) (b : B) (i : I) :=
  O (fun j => d j i) b

theorem unique_cover {s : I → Band G} (hd : DisjointTags s) {i j : I} {g : G} {x : ℝ}
    (hi : covers (s i) g x) (hj : covers (s j) g x) : i = j := by
  by_contra hn
  rcases hd i j hn (hi.1.trans hj.1.symm) with he|he
  · exact hi.2.2.not_ge (he.trans hj.2.1)
  · exact hj.2.2.not_ge (he.trans hi.2.1)

theorem profile_at [Fintype I] {s : I → Band G} (hd : DisjointTags s) (d : I → ℕ)
    {g : G} {x : ℝ} {i : I} (hi : covers (s i) g x) :
    profile (withOrders s d) g x = (d i:ℝ) := by
  unfold profile
  rw [sum_eq_single i]
  · have he : covers (withOrders s d i) g x := hi
    rw [readBand,ite_eq_left he]
    rfl
  · intro j _ hj
    have he : ¬ covers (withOrders s d j) g x := fun h => hj (unique_cover hd (i := j) h hi)
    rw [readBand,ite_eq_right he]
  · simp

variable [Fintype B] [∀ b, Fintype (ι b)] (w : Window) (v : ∀ b, ι b → Band G)

abbrev E := Slots w v ⊕ Slots w v

def base : Slots w v → Band G := w.tiles (deck v) (fun _ _ => 1)

def u (X : ℝ) : E w v → Band G := Family.joined (base w v) (base w v) X

def values (F H : (B → ℕ) → B → ℕ) (b : B) : E w v → ℕ :=
  Sum.elim (fun i => F (countAt v i.1 i.2.val) b)
    (fun i => H (countAt v i.1 i.2.val) b)

def q (z : ℕ) := values w v id (rest z)

theorem base_bounds (i : Slots w v) :
    w.lo ≤ (base w v i).lo ∧ (base w v i).lo < (base w v i).hi ∧
      (base w v i).hi ≤ w.hi :=
  w.tile_bounds (deck v) _ i

variable {w v}

theorem gap (hX : w.hi/w.lo ≤ X) : w.hi ≤ w.lo*X :=
  ((div_le_iff₀ w.pos).mp hX).trans_eq (mul_comm _ _)

theorem unit_bounds (hX : w.hi/w.lo ≤ X) (i : E w v) :
    (u w v X i).amp = 1 ∧ w.lo ≤ (u w v X i).lo ∧
    (u w v X i).lo < (u w v X i).hi ∧ (u w v X i).hi ≤ w.hi*X := by
  have hp := positive hX
  have hg := gap hX
  rcases i with i|i
  · obtain ⟨hl,ht,hh⟩ := base_bounds w v i
    exact ⟨rfl,hl,ht,hh.trans (hg.trans (mul_le_mul_of_nonneg_right w.ordered hp.le))⟩
  · obtain ⟨hl,ht,hh⟩ := base_bounds w v i
    simp only [u,Family.joined,Sum.elim_inr,Family.shifted,dite_eq_left hp]
    exact ⟨rfl,w.ordered.trans (hg.trans (mul_le_mul_of_nonneg_right hl hp.le)),
      mul_lt_mul_of_pos_right ht hp,mul_le_mul_of_nonneg_right hh hp.le⟩

theorem unit_positive (hX : w.hi/w.lo ≤ X) (i : E w v) :
    0 < (u w v X i).lo ∧ (u w v X i).lo < (u w v X i).hi ∧ (u w v X i).amp = 1 :=
  ⟨(u w v X i).pos,(unit_bounds hX i).2.2.1,(unit_bounds hX i).1⟩

theorem disjoint (hX : w.hi/w.lo ≤ X) (v : ∀ b, ι b → Band G) :
    DisjointTags (u w v X) := by
  have hp := positive hX
  have hd : DisjointTags (base w v) := w.tiles_disjoint (deck v) _
  have sep (i j : Slots w v) : (base w v i).hi ≤ (base w v j).lo * X :=
    (base_bounds w v i).2.2.trans ((gap hX).trans
      (mul_le_mul_of_nonneg_right (base_bounds w v j).1 hp.le))
  rintro (i|i) (j|j) hn ht <;>
    simp only [u,Family.joined,Sum.elim_inl,Sum.elim_inr,Family.shifted,
      dite_eq_left hp] at ht ⊢
  · exact hd i j (fun h => hn (congrArg Sum.inl h)) ht
  · exact Or.inl (sep i j)
  · exact Or.inr (sep j i)
  · have he := hd i j (fun h => hn (congrArg Sum.inr h)) ht
    exact he.imp (fun h => mul_le_mul_of_nonneg_right h hp.le)
      (fun h => mul_le_mul_of_nonneg_right h hp.le)

theorem cover_iff (hX : w.hi/w.lo ≤ X) (v : ∀ b, ι b → Band G) (g : G) (x : ℝ) :
    (∃! i, covers (u w v X i) g x) ↔ x ∈ Ico w.lo w.hi ∪ Ico (w.lo*X) (w.hi*X) := by
  have hp := positive hX
  have hmove (i : Slots w v) :
      covers (u w v X (.inr i)) g x ↔ covers (base w v i) g (x/X) := by
    simp only [u,Family.joined,Sum.elim_inr,Family.shifted,dite_eq_left hp,covers,
      Band.move,le_div_iff₀ hp,div_lt_iff₀ hp]
  constructor
  · rintro ⟨i,hi,_⟩
    rcases i with i|i
    · exact Or.inl (w.inside (deck v) (i := i.2) hi.2)
    · exact Or.inr ((Route.shifted_mem hX x).mp
        (w.inside (deck v) (i := i.2) ((hmove i).mp hi).2))
  · intro hx
    have hex : ∃ i, covers (u w v X i) g x := by
      rcases hx with hl|hr
      · obtain ⟨i,hi,_⟩ := w.partition (deck v) hl
        exact ⟨.inl (g,i),rfl,hi⟩
      · obtain ⟨i,hi,_⟩ := w.partition (deck v) ((Route.shifted_mem hX x).mpr hr)
        exact ⟨.inr (g,i),(hmove (g,i)).mpr ⟨rfl,hi⟩⟩
    obtain ⟨i,hi⟩ := hex
    exact ⟨i,hi,fun j hj => unique_cover (disjoint hX v) hj hi⟩

theorem q_bound (h : Valid w v z) (b : B) (i : E w v) :
    0 ≤ q w v z b i ∧ q w v z b i ≤ z := by
  refine ⟨Nat.zero_le _,?_⟩
  rcases i with i|i
  · exact (h.spec i.1 i.2.val b).1
  · exact Nat.sub_le _ _

theorem column_bound {O : (B → ℕ) → B → ℕ} (h : Valid w v z) (hO : Balanced O)
    (b : B) (i : E w v) : column O (q w v z) b i ≤ z :=
  hO.le (fun j => (q_bound h j i).2) b

/-- Putting two vectors of orders on the grid gives the actual joined bands. -/
theorem values_eq (w : Window) (v : ∀ b, ι b → Band G) (F H : (B → ℕ) → B → ℕ)
    (b : B) (hX : 0 < X) :
    withOrders (u w v X) (values w v F H b) =
      Family.joined (rows w v F b) (rows w v H b) X := by
  funext i
  rcases i with i|i
  · rfl
  · simp only [withOrders,u,Family.joined,Sum.elim_inr,Family.shifted,dite_eq_left hX]
    rfl

theorem column_eq (w : Window) (v : ∀ b, ι b → Band G) (z : ℕ) (O : (B → ℕ) → B → ℕ)
    (b : B) (hX : 0 < X) :
    withOrders (u w v X) (column O (q w v z) b) = outputRows w v z O X b := by
  have he : column O (q w v z) b = values w v O (fun c => O (rest z c)) b := by
    funext i
    rcases i with i|i <;> rfl
  rw [he]
  exact values_eq w v _ _ b hX

variable [Fintype G]

theorem input_profile (h : Valid w v z) (hX : w.hi/w.lo ≤ X) (b : B) (g : G) (x : ℝ) :
    profile (withOrders (u w v X) (q w v z b)) g x = profile (inputRows w v z X b) g x := by
  have hid : Balanced (id : (B → ℕ) → B → ℕ) := fun _ _ => rfl
  have he : withOrders (u w v X) (q w v z b) =
      outputRows w v z id X b := column_eq w v z id b (positive hX)
  rw [he]
  exact (Route.output_slot h hid hX g x b).trans (Route.input_profile h hX g x b).symm

theorem output_profile (h : Valid w v z) {O : (B → ℕ) → B → ℕ} (hO : Balanced O)
    (hX : w.hi/w.lo ≤ X) (b : B) (g : G) (x : ℝ) :
    profile (withOrders (u w v X) (column O (q w v z) b)) g x =
      (O (countAt (inputRows w v z X) g x) b:ℝ) := by
  rw [column_eq w v z O b (positive hX),Route.output_profile h hO hX]

end Goldbach.Cubic.Period.Arch.Cap.Grid
end
end FileArchCopiesGrid

section FileRieszCapSelect
/-!
SPDX-License-Identifier: Apache-2.0

# 从原题自动选择分裂素数和共同精细网格

先选变换和素数，再指定高段与公共列，最后在同一次网格选择中覆盖
全部输入、填充后的全部输出、每个测试叶以及公共列。固定的底端保证
实参数变动时旧段的报价仍可由同一张槽表读取。
-/

noncomputable section
namespace Goldbach.Carry.Cyc.Fiber.Assembly
open Finset Sum Filter NumberField
open Goldbach.Cubic.Period
open Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.Arch.Far
open Goldbach.Cubic.Period.Arch.Cap
open Goldbach.Cyclotomic
open Goldbach.Arithmetic (Mixer)
open scoped Classical Topology

namespace Ledger
variable {G I : Type} [Fintype G] [Fintype I] {J z : ℕ}
variable (d : Ledger G I J) (w : Window) (act : Rows I J → Finset (Fin z))
variable (c : I) (T : Mixer (Rows I J))

def common :=
  letI : ∀ i, Fintype (d.supplied i).shape := fun i => (d.supplied i).finite
  Line.make (Grid.base w d.bank)

def whole (X : ℝ) := (d.common w).attach (d.common w) X

def orders (z : ℕ) (i : Rows I J) : (d.whole w 1).shape → ℕ :=
  letI : ∀ i, Fintype (d.supplied i).shape := fun i => (d.supplied i).finite
  Grid.q w d.bank z i

theorem apart_whole {X : ℝ} (hX : w.hi/w.lo ≤ X) :
    DisjointTags (d.whole w X).terms := by
  let _ : ∀ i, Fintype (d.supplied i).shape := fun i => (d.supplied i).finite
  exact Grid.disjoint hX d.bank

variable {d w act c T} {X : ℝ}

theorem Seated.ordered (h : d.Seated act w) (i : Rows I J) (k : (d.whole w 1).shape) :
    d.orders w z i k ≤ z := by
  let _ : ∀ i, Fintype (d.supplied i).shape := fun i => (d.supplied i).finite
  have hv : Route.Valid w d.bank z := h.on_grid
  exact (Grid.q_bound hv i k).2

theorem Seated.left_columns (h : d.Seated act w) (hX : w.hi/w.lo ≤ X)
    (i : Rows I J) (g : G) (x : ℝ) :
    letI := (d.whole w X).finite
    profile (Family.withOrders (d.whole w X).terms (d.orders w z i)) g x =
    (d.left w z X i).value g x := by
  let _ : ∀ i, Fintype (d.supplied i).shape := fun i => (d.supplied i).finite
  have hv : Route.Valid w d.bank z := h.on_grid
  exact Grid.input_profile hv hX i g x

theorem Seated.right_columns (h : d.Seated act w) (ht : Aligned d c T)
    (hX : w.hi/w.lo ≤ X) (i : Rows I J) (g : G) (x : ℝ) :
    letI := (d.whole w X).finite
    profile (Family.withOrders (d.whole w X).terms (T.column (d.orders w z) i)) g x =
    (d.right w z c T X i).value g x := by
  let _ : ∀ i, Fintype (d.supplied i).shape := fun i => (d.supplied i).finite
  have hv : Route.Valid w d.bank z := h.on_grid
  have hT : Route.Balanced T.order := T.balance
  exact (Grid.output_profile hv hT hX i g x).trans (h.transmitted ht hX g x i).symm

variable (d w act c T)

abbrev Heads (I : Type) (J z : ℕ) :=
  Unit ⊕ (Rows I J ⊕ (Rows I J ⊕ (Rows I J × Fin z)))

def ground : Heads I J z → Line G :=
  Sum.elim (fun _ => d.common w) (Sum.elim (d.padded c) (Sum.elim d.supplied
    (fun t => d.marked act t.1 t.2)))

def lifted : Heads I J z → Line G :=
  Sum.elim (fun _ => d.common w) (Sum.elim (d.roofs w z T) (Sum.elim (d.collars w z)
    (fun t => d.tags w act t.1 t.2)))

structure Ready {p : Nat.Primes} (B : LatticeData p) (X : ℝ) : Prop where
  columns : B.covers (d.whole w X).terms
  out : ∀ i, B.covers (d.right w z c T X i).terms
  inc : ∀ i, B.covers (d.left w z X i).terms
  test : ∀ i l, B.covers (d.stamped w act X i l).terms

/-- 这里保留根以外每个空低段的补行。 -/
theorem prepare :
    ∃ D : RealBook.Schedule, RealBook.Stable (RealBook.rows d) D ∧
      ∀ q x, 1 ≤ x → d.Ready w act c T (D q x) x := by
  let a := d.ground w act c
  let b := d.lifted w act T
  obtain ⟨D,h,hb⟩ := RealBook.schedule (Sum.elim (RealBook.rows d) a) b
  refine ⟨D,⟨fun q x i => h.cover q x (inl i),h.start⟩,fun q x hx => ?_⟩
  have hu (i : Heads I J z) : (D q x).covers ((a i).attach (b i) x).terms :=
    RealBook.cover_join (U := (a i).terms) (V := (b i).terms) (x := x)
      (h.cover q x (inr i)) (hb q x hx i)
  exact ⟨hu (inl ()),fun i => hu (inr (inl i)),fun i => hu (inr (inr (inl i))),
    fun i l => hu (inr (inr (inr (i,l))))⟩

end Ledger

section Sale
open Goldbach.Cyclotomic.AtPrism

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable {I : Type} [Fintype I] {J z : ℕ}
variable (d : Ledger Gal(E/ℚ) I J) (act : Rows I J → Finset (Fin z))

/-- 已给出的工作条件。不假设任何待证的价格不等式。 -/
structure Setup (w : Window) (c : I) (T : Mixer (Rows I J))
    (p : Nat.Primes) (D : RealBook.Schedule) : Prop where
  large : 2 < p.val
  unram : ¬ (p.val:ℤ) ∣ discr E
  split : IdentityFrob E p.val
  period : w.hi = p.val * w.lo
  routed : Aligned d c T
  occupied : d.Seated act w
  many : 2 ≤ z
  scale : d.Z = (z:ℝ)
  stable : RealBook.Stable (RealBook.rows d) D
  all : ∀ q x, 1 ≤ x → d.Ready w act c T (D q x) x

variable {E d act} {w : Window} {c : I} {T : Mixer (Rows I J)}
variable {p : Nat.Primes} {D : RealBook.Schedule}

theorem Setup.power (h : Setup E d act w c T p D)
    (n : ℕ) (hn : 1 ≤ n) :
    let Y := (p.val:ℝ)^n
    w.hi/w.lo ≤ Y ∧ ∀ q, d.Ready w act c T (D q Y) Y := by
  have hp : (1:ℝ) ≤ p.val := by exact_mod_cast p.property.one_le
  have he : w.hi/w.lo ≤ (p.val:ℝ)^n := by
    rw [w.ratio h.period]
    exact le_self_pow₀ hp (Nat.ne_of_gt hn)
  exact ⟨he,fun q => h.all q _ (one_le_pow₀ hp)⟩

variable (E d act)

def balanceAt (w : Window) (c : I) (T : Mixer (Rows I J))
    (p : Nat.Primes) (D : RealBook.Schedule) (n : ℕ) :=
  d.square (Lens.account F E M p D) c act (d.roofs w z T) (d.collars w z)
    (d.tags w act) ((p.val:ℝ)^n)

/-- 在任何预先给定的误差内，能对任意远的某个单一平移实现整张表的比较。 -/
def Discount : Prop :=
  ∃ N : ℕ, ∀ (w : Window) (c : I) (T : Mixer (Rows I J))
    (p : Nat.Primes) (D : RealBook.Schedule), N < p.val → Setup E d act w c T p D →
      ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, balanceAt F E M d act w c T p D n ≤ ε

end Sale

section Genuine

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (hd : ¬ (M:ℤ) ∣ discr F)
variable {m : ℕ} (t : ℕ → Gal(F/ℚ)) (r : ℕ → ℝ) (hr : Dyadic.Cuts m r)
variable (hM : 7 ≤ M) (X : ℝ) (J : ℕ)

/-- 这里的素数、网格和每个实际槽读数都由选择定理给出。 -/
theorem initial_table (hj : 0 < J) (hi : (indexes F E M hd t r hr).Nonempty) (N : ℕ) :
    ∃ (w : Window) (c : indexes F E M hd t r hr) (T : Mixer (Rows (indexes F E M hd t r hr) J))
      (p : Nat.Primes) (D : RealBook.Schedule),
      N < p.val ∧ Setup E (actualSquare F E M hd t r hr hM X J)
        (activeSlots F E M hd t r hr J) w c T p D ∧
      Lens.Certified F E M hd t r hr hM X J
        (RealBook.threshold F E M hd t r hr hM X J) p D := by
  let d := actualSquare F E M hd t r hr hM X J
  let a := activeSlots F E M hd t r hr J
  let K := RealBook.threshold F E M hd t r hr hM X J
  obtain ⟨c,T,ht⟩ := actual_route F E M hd t r hr hM X J hj hi
  obtain ⟨l,p,hs⟩ := Lens.choose_window E (RealBook.trialRows F E M hd t r hr hM X J)
    K (max N 2)
  have hp : (1:ℝ) ≤ p.val := by exact_mod_cast p.property.one_le
  let w : Window := ⟨l,p.val*l,hs.pos,le_mul_of_one_le_left hs.pos.le hp⟩
  obtain ⟨D,hf,hcover⟩ := d.prepare w a c T
  have hz : d.Z = (Dyadic.Batch.Z J m:ℝ) := (Dyadic.Batch.cast_Z J m).symm
  exact ⟨w,c,T,p,D,(le_max_left ..).trans_lt hs.large,
    ⟨(le_max_right ..).trans_lt hs.large,hs.unram,hs.identity,rfl,ht,
      seated_actual F E M hd t r hr hM X J hj w hs.inside,
      Dyadic.Batch.two_le_Z hj m,hz,hf,hcover⟩,
    Lens.certify F E M hd t r hr hM X J K p D hj hf le_rfl hs.beyond hs.unram⟩

theorem from_discount (hj : 0 < J) (hi : (indexes F E M hd t r hr).Nonempty)
    (h : Discount F E M (actualSquare F E M hd t r hr hM X J)
      (activeSlots F E M hd t r hr J)) :
    FullAtScale F E M hd t r hr hM X J := by
  obtain ⟨N,h⟩ := h
  obtain ⟨w,c,T,p,D,hp,hs,hh⟩ := initial_table F E M hd t r hr hM X J hj hi N
  let d := actualSquare F E M hd t r hr hM X J
  let a := activeSlots F E M hd t r hr J
  let K := RealBook.threshold F E M hd t r hr hM X J
  let B := Lens.tableAt E M K D
  let C := ((M:ℝ)-1)*(J:ℝ)^2
  have hc : 0 < C := mul_pos (sub_pos.mpr (by exact_mod_cast (show 1 < M by omega)))
    (pow_pos (by exact_mod_cast hj) _)
  refine from_square F E M hd t r hr hM X J (fun _ _ => B) B (Lens.account F E M p D) c
    (d.roofs w (Dyadic.Batch.Z J m) T) (d.collars w (Dyadic.Batch.Z J m)) (d.tags w a)
    p.val (Lens.bound E p) (Goldbach.Cyclotomic.AtPrism.logDiscr E) C (fun _ => C)
    (fun i _ _ => hh.fit i) hh.enough hh.main p.property tendsto_const_nhds le_rfl ?_
  exact (h w c T p D hp hs C hc).mono fun n hn => ⟨hn,hh.quotes _⟩

end Genuine
end Goldbach.Carry.Cyc.Fiber.Assembly
end
end FileRieszCapSelect

section FileArchCopiesGridLeaf
/-!
The sheet labels must survive the move. A paired high cell receives
the opposite bit of that very sheet in the low cell. In particular a
complemented initial segment need not itself be an initial segment.
-/
noncomputable section
open Finset
open Set (Ico)
open scoped Classical

namespace Goldbach.Cubic.Period.Arch.Cap.Grid
open Far (profile)
open Route (Slots countAt Valid)
open Window (mark labelWidth)
open Dyadic.Batch (initial initial_card)

variable {B G : Type*} {ι : B → Type*} {z n : ℕ} {X p : ℝ}

def flag (l : Fin z) (n : ℕ) : ℕ := if l.val < n then 1 else 0

theorem flag_le (l : Fin z) (n : ℕ) : flag l n ≤ 1 := by
  unfold flag
  split <;> simp

theorem flag_sum (hn : n ≤ z) : ∑ l : Fin z, flag l n = n := by
  unfold flag
  rw [← Finset.sum_filter]
  change ∑ _ ∈ initial z n, (1:ℕ) = n
  simp [initial_card hn]

theorem other_sum (hn : n ≤ z) : ∑ l : Fin z, (1 - flag l n) = z - n := by
  rw [Finset.sum_tsub_distrib _ (f := fun _ => 1) (g := fun l : Fin z => flag l n)
    (fun l _ => flag_le l n),flag_sum hn]
  simp

theorem cast_flag (l : Fin z) (n : ℕ) : (flag l n:ℝ) = mark l n := by
  have he : l.val < n ↔ (l.val:ℝ)+1 ≤ (n:ℝ) := by
    exact_mod_cast (show l.val < n ↔ l.val+1 ≤ n from Iff.rfl)
  simp only [flag,mark,he,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

def present (l : Fin z) (c : B → ℕ) (b : B) := flag l (c b)

def absent (l : Fin z) (c : B → ℕ) (b : B) := 1 - flag l (c b)

variable [Fintype B] [∀ b, Fintype (ι b)] (w : Window) (v : ∀ b, ι b → Band G)

def a (b : B) (l : Fin z) : E w v → ℕ := values w v (present l) (absent l) b

theorem a_pair (b : B) (l : Fin z) (s : Slots w v) :
    (a w v b l (.inl s) = 1 ∧ a w v b l (.inr s) = 0) ∨
    (a w v b l (.inl s) = 0 ∧ a w v b l (.inr s) = 1) := by
  by_cases h : l.val < countAt v s.1 s.2.val b <;>
    simp [a,values,present,absent,flag,h]

theorem a_binary (b : B) (l : Fin z) (i : E w v) :
    a w v b l i = 0 ∨ a w v b l i = 1 := by
  rcases i with i|i
  · rcases a_pair w v b l i with h|h
    · exact Or.inr h.1
    · exact Or.inl h.1
  · rcases a_pair w v b l i with h|h
    · exact Or.inl h.2
    · exact Or.inr h.2

variable {w v}

theorem a_sum (h : Valid w v z) (b : B) (i : E w v) :
    ∑ l : Fin z, a w v b l i = q w v z b i := by
  rcases i with i|i
  · exact flag_sum (h.spec i.1 i.2.val b).1
  · exact other_sum (h.spec i.1 i.2.val b).1

variable [Fintype G]

theorem low_match (h : Valid w v z) (b : B) (l : Fin z) (g : G) (x : ℝ) :
    profile (Route.rows w v (present l) b) g x = profile (w.low (v b) l) g x := by
  by_cases hx : x ∈ Ico w.lo w.hi
  · rw [Route.on_window w v _ b g hx,w.low_profile (v b) (h.support b),(h.spec g x b).2]
    exact cast_flag l _
  · exact (Route.support w v (present l) b g x hx).trans (w.low_support (v b) l g x hx).symm

theorem high_match (h : Valid w v z) (b : B) (l : Fin z) (g : G) (x : ℝ) :
    profile (Route.rows w v (absent l) b) g x = profile (w.high (v b) l) g x := by
  by_cases hx : x ∈ Ico w.lo w.hi
  · rw [Route.on_window w v _ b g hx,w.high_profile,w.low_profile (v b) (h.support b),
      Window.fill,ite_eq_left hx,(h.spec g x b).2,absent,Nat.cast_sub (flag_le l _),
      Nat.cast_one,cast_flag]
  · exact (Route.support w v (absent l) b g x hx).trans (w.high_support (v b) l g x hx).symm

theorem leaf_profile (h : Valid w v z) (hX : 0 < X) (b : B) (l : Fin z) (g : G) (x : ℝ) :
    profile (withOrders (u w v X) (a w v b l)) g x = profile (w.sheet (v b) l X) g x := by
  rw [a,values_eq w v _ _ b hX,Window.sheet,Window.joined_profile _ _ hX,
    Window.joined_profile _ _ hX,low_match h,high_match h]

theorem leaf_total (h : Valid w v z) (hX : w.hi/w.lo ≤ X) (b : B) (g : G) (x : ℝ) :
    ∑ l : Fin z, profile (withOrders (u w v X) (a w v b l)) g x =
      profile (withOrders (u w v X) (q w v z b)) g x := by
  simp only [leaf_profile h (Route.positive hX),input_profile h hX]
  exact w.sheet_sum (v b) (h.support b) (h.integer b) (Route.positive hX) g x

theorem leaf_width (h : Valid w v z) (hX : 0 < X) (he : w.hi = p*w.lo)
    (b : B) (l : Fin z) (g : G) :
    labelWidth (withOrders (u w v X) (a w v b l)) g = Real.log p :=
  (Window.label_congr _ _ g (leaf_profile h hX b l g)).trans
    (w.sheet_width (v b) l hX he g)

theorem leaf_width_all (h : Valid w v z) (hX : 0 < X) (he : w.hi = p*w.lo)
    (b : B) (l : Fin z) :
    Family.width (withOrders (u w v X) (a w v b l)) = Fintype.card G * Real.log p := by
  rw [Window.width_sum]
  simp only [leaf_width h hX he,sum_const,card_univ,nsmul_eq_mul]

theorem row_width (h : Valid w v z) (hX : w.hi/w.lo ≤ X) (he : w.hi = p*w.lo)
    (b : B) (g : G) :
    labelWidth (withOrders (u w v X) (q w v z b)) g = (z:ℝ) * Real.log p := by
  rw [Window.label_congr _ _ g (input_profile h hX b g),Route.inputRows,
    w.cap_width _ (h.support b) _ (Route.positive hX),w.ratio he]

theorem row_width_all (h : Valid w v z) (hX : w.hi/w.lo ≤ X) (he : w.hi = p*w.lo)
    (b : B) :
    Family.width (withOrders (u w v X) (q w v z b)) = Fintype.card G * ((z:ℝ)*Real.log p) := by
  rw [Window.width_sum]
  simp only [row_width h hX he,sum_const,card_univ,nsmul_eq_mul]

/-- Every positive orbit sees a single indicator, including when n = 0. -/
theorem leaf_location (h : Valid w v z) (hp : 1 < p) (he : w.hi = p*w.lo)
    (n : ℕ) (b : B) (l : Fin z) (g : G) {x : ℝ} (hx : 0 < x) :
    ∃ j : ℤ, ∀ k : ℤ, profile (withOrders (u w v (p^n)) (a w v b l)) g (x*p^k) =
      if k = j then 1 else 0 := by
  have hb (g : G) (x : ℝ) :
      profile (w.low (v b) l) g x = 0 ∨ profile (w.low (v b) l) g x = 1 := by
    rw [w.low_profile (v b) (h.support b)]
    exact Window.mark_cases l _
  obtain ⟨j,hj⟩ := w.binary_location _ _ (w.low_support (v b) l) hp he
    (w.high_profile (v b) l) hb n g hx
  exact ⟨j,fun k => (leaf_profile h (pow_pos (zero_lt_one.trans hp) n) b l g _).trans (hj k)⟩

theorem leaf_orbit (h : Valid w v z) (hp : 1 < p) (he : w.hi = p*w.lo)
    (n : ℕ) (b : B) (l : Fin z) (g : G) {x : ℝ} (hx : 0 < x) :
    ∃! k : ℤ, profile (withOrders (u w v (p^n)) (a w v b l)) g (x*p^k) = 1 := by
  obtain ⟨j,hj⟩ := leaf_location h hp he n b l g hx
  refine ⟨j,by simp [hj j],fun k hk => ?_⟩
  by_contra hn
  simp [hj k,hn] at hk

theorem leaf_hasSum (h : Valid w v z) (hp : 1 < p) (he : w.hi = p*w.lo)
    (n : ℕ) (b : B) (l : Fin z) (g : G) {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℤ => profile (withOrders (u w v (p^n)) (a w v b l)) g (x*p^k)) 1 := by
  obtain ⟨j,hj⟩ := leaf_location h hp he n b l g hx
  simp_rw [hj]
  exact hasSum_ite_eq j (1:ℝ)

end Goldbach.Cubic.Period.Arch.Cap.Grid
end
end FileArchCopiesGridLeaf

section FileRieszPeriodLeaves
/-!
SPDX-License-Identifier: Apache-2.0

# 叶名的校正

各行独立换序一次，同一行的所有标签、频率及远段均使用这同一个排列。
若有零个启用槽则底行不受二值假设限制，因子此时已为零。
-/

noncomputable section
namespace Goldbach.Carry.Cyc.Fiber.Assembly.Ledger
open Finset NumberField
open Goldbach.Cubic.Period
open Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.Arch.Far
open Goldbach.Cubic.Period.Arch.Cap
open Dyadic.Batch (initial initial_card mem_initial)
open scoped Classical

variable {G I : Type} {J z : ℕ}

theorem relabel (s : Finset (Fin z)) :
    ∃ e : Equiv.Perm (Fin z), ∀ l, e l ∈ s ↔ l.val < s.card := by
  have hs : s.card ≤ z := (card_le_univ s).trans_eq (Fintype.card_fin z)
  let t := initial z s.card
  let f : {x // x ∈ t} ≃ {x // x ∈ s} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using initial_card hs)
  refine ⟨f.extendSubtype,fun l => ?_⟩
  change f.extendSubtype l ∈ s ↔ l.val < s.card
  rw [← mem_initial]
  exact ⟨fun h => Classical.byContradiction fun hn => f.extendSubtype_not_mem l hn h,
    f.extendSubtype_mem l⟩

variable {d : Ledger G I J} {act : Rows I J → Finset (Fin z)} {w : Window}

theorem Seated.bit_at (h : d.Seated act w) (i : Rows I J) (l k : Fin z)
    (hk : k ∈ act i ↔ l.val < (act i).card) (g : G) (x : ℝ) :
    Window.mark l ((d.supplied i).value g x) = (d.marked act i k).value g x := by
  have h0 : Window.mark l ((act i).card:ℝ) = if k ∈ act i then 1 else 0 := by
    rw [← Grid.cast_flag, Grid.flag]
    by_cases h1 : k ∈ act i
    · rw [ite_eq_left h1,ite_eq_left (hk.mp h1),Nat.cast_one]
    rw [ite_eq_right h1,ite_eq_right (mt hk.mpr h1),Nat.cast_zero]
  rw [supplied,Line.value_scaled,h.counts,marked,Line.value_enabled]
  rcases (act i).eq_empty_or_nonempty with hs | hs
  · simp [hs,Window.mark_zero]
  obtain ⟨j,hj⟩ := hs
  have hv := h.binary i j g x
  rw [marked,Line.value_enabled,ite_eq_left hj] at hv
  rcases hv with ha|ha
  · rw [ha,mul_zero,Window.mark_zero,ite_self]
  rw [ha,mul_one,h0]

variable [Fintype G] [Fintype I]
variable (d w)

def bits (i : Rows I J) (l : Fin z) : (d.whole w 1).shape → ℕ :=
  letI : ∀ i, Fintype (d.supplied i).shape := fun i => (d.supplied i).finite
  Grid.a w d.bank i l

theorem bits_binary (i : Rows I J) (l : Fin z) (k : (d.whole w 1).shape) :
    d.bits w i l k = 0 ∨ d.bits w i l k = 1 := by
  let _ : ∀ i, Fintype (d.supplied i).shape := fun i => (d.supplied i).finite
  exact Grid.a_binary w d.bank i l k

variable {d w} {X p : ℝ}

theorem Seated.bits_sum (h : d.Seated act w) (i : Rows I J) (k : (d.whole w 1).shape) :
    ∑ l : Fin z, d.bits w i l k = d.orders w z i k := by
  let _ : ∀ i, Fintype (d.supplied i).shape := fun i => (d.supplied i).finite
  have hv : Route.Valid w d.bank z := h.on_grid
  exact Grid.a_sum hv i k

theorem Seated.sheet_at (h : d.Seated act w) (hX : 0 < X) (i : Rows I J)
    (l k : Fin z) (hk : k ∈ act i ↔ l.val < (act i).card) (g : G) (x : ℝ) :
    letI := (d.whole w X).finite
    profile (Family.withOrders (d.whole w X).terms (d.bits w i l)) g x =
      (d.stamped w act X i k).value g x := by
  let _ : ∀ i, Fintype (d.supplied i).shape := fun i => (d.supplied i).finite
  have hv : Route.Valid w d.bank z := h.on_grid
  refine (Grid.leaf_profile hv hX i l g x).trans ?_
  rw [w.sheet_profile _ (hv.support i) l hX,stamped,tags,Line.attach_value _ _ hX,
    Line.partner_value (h.markInside i k)]
  exact congrArg₂ (· + ·) (h.bit_at i l k hk g x)
    (congrArg (w.fill 1 (x/X) - ·) (h.bit_at i l k hk g (x/X)))

theorem Seated.align_sheets (h : d.Seated act w) (i : Rows I J) :
    ∃ e : Equiv.Perm (Fin z), ∀ X : ℝ, 0 < X → ∀ l : Fin z, ∀ g x,
      letI := (d.whole w X).finite
      profile (Family.withOrders (d.whole w X).terms (d.bits w i l)) g x =
        (d.stamped w act X i (e l)).value g x := by
  obtain ⟨e,he⟩ := relabel (act i)
  exact ⟨e,fun _ hX l => h.sheet_at hX i l (e l) (he l)⟩

theorem Seated.bits_width (h : d.Seated act w) (hX : 0 < X) (he : w.hi = p*w.lo)
    (i : Rows I J) (l : Fin z) :
    letI := (d.whole w X).finite
    Family.width (Family.withOrders (d.whole w X).terms (d.bits w i l)) =
      Fintype.card G * Real.log p := by
  let _ : ∀ i, Fintype (d.supplied i).shape := fun i => (d.supplied i).finite
  have hv : Route.Valid w d.bank z := h.on_grid
  exact Grid.leaf_width_all hv hX he i l

theorem Seated.column_width (h : d.Seated act w) (hX : w.hi/w.lo ≤ X) (he : w.hi = p*w.lo)
    (i : Rows I J) :
    letI := (d.whole w X).finite
    Family.width (Family.withOrders (d.whole w X).terms (d.orders w z i)) =
      Fintype.card G * ((z:ℝ)*Real.log p) := by
  let _ : ∀ i, Fintype (d.supplied i).shape := fun i => (d.supplied i).finite
  have hv : Route.Valid w d.bank z := h.on_grid
  exact Grid.row_width_all hv hX he i

end Goldbach.Carry.Cyc.Fiber.Assembly.Ledger
end
end FileRieszPeriodLeaves

section FileGBBoard
/-!
# 末次上扫所需的有限乘积平均

每个位次选用自己的一张高度表与一张修正表。
仅要求每位修正之和为零，允许负的单项读价差。
-/
noncomputable section
namespace Goldbach.Arithmetic.Board
open Finset Real
open scoped BigOperators Classical

variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [DecidableEq J]
variable (x y : J → I → ℝ) (b d : ℝ)

def total (a : J → I) := ∑ j, x j (a j)

omit [Nonempty I] in
theorem factor (f : J → I → ℝ) :
    (𝔼 a : J → I, ∏ j, f j (a j)) = ∏ j, 𝔼 i, f j i := by
  simp only [Fintype.expect_eq_sum_div_card,prod_div_distrib,prod_const,card_univ,
    Fintype.card_fun,Nat.cast_pow,Fintype.prod_sum]

def line (k : J) : I × ({j : J // j ≠ k} → I) ≃ (J → I) :=
  (Equiv.piSplitAt k (fun _ => I)).symm

omit [Nonempty I] in
theorem along (k : J) (f : (J → I) → ℝ) :
    (𝔼 a, f a) = 𝔼 i, 𝔼 u, f (line k (i,u)) := by
  rw [← Fintype.expect_equiv (line k) (fun z => f (line k z)) f (fun _ => rfl),
    ← univ_product_univ,expect_product]

theorem at_one (k : J) (f : I → ℝ) :
    (𝔼 a : J → I, f (a k)) = 𝔼 i, f i := by
  rw [along k]
  simp [line]

theorem off (k j : J) (f g : I → ℝ) (hk : j ≠ k) (hg : 𝔼 i, g i = 0) :
    (𝔼 a : J → I, f (a j)*g (a k)) = 0 := by
  rw [along k,expect_comm]
  have h (i : I) (u : {j : J // j ≠ k} → I) : line k (i,u) j = u ⟨j,hk⟩ := by
    simp [line,hk]
  have e (i : I) (u : {j : J // j ≠ k} → I) : line k (i,u) k = i := by
    simp [line]
  simp only [h,e,← mul_expect,hg,mul_zero,expect_const_zero]

theorem centered (hy : ∀ j, 𝔼 i, y j i = 0) :
    (𝔼 a, total y a) = 0 := by
  simp only [total,expect_sum_comm,at_one,hy,sum_const_zero]

theorem interaction (hy : ∀ j, 𝔼 i, y j i = 0) :
    (𝔼 a, total x a * total y a) = ∑ j, 𝔼 i, x j i * y j i := by
  simp only [total,mul_sum,expect_sum_comm]
  simp only [sum_mul,expect_sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · exact at_one j (fun i => x j i * y j i)
  · exact fun k _ h => off j k (x k) (y j) h (hy j)

theorem forecast (hy : ∀ j, 𝔼 i, y j i = 0) :
    (𝔼 a, (d + total x a) * (b + total y a)) =
      d*b + ∑ j, 𝔼 i, x j i * (b + y j i) := by
  have h : (𝔼 a, total x a) = ∑ j, 𝔼 i, x j i := by
    simp only [total,expect_sum_comm,at_one]
  simp only [mul_add,add_mul,expect_add_distrib,Fintype.expect_const,
    ← expect_mul,← mul_expect,centered y hy,interaction x y hy,h,mul_zero,
    sum_add_distrib,← sum_mul]
  ring

theorem laplace {a s : ℝ} (hs : 0 ≤ s) (hb : |a| ≤ s) (hu : s ≤ 1) :
    exp a ≤ exp (s^2) + a := by
  have hx := (abs_le.mp (abs_exp_sub_one_sub_id_le (hb.trans hu))).2
  have hy : a^2 ≤ s^2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hs])
  linarith [add_one_le_exp (s^2)]

theorem moment {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1)
    (hx : ∀ j, 𝔼 i, x j i = 0) (hb : ∀ j i, |x j i| ≤ s) :
    (𝔼 a, exp (total x a)) ≤ exp (Fintype.card J * s^2) := by
  simp only [total,Real.exp_sum]
  rw [factor (fun j i => exp (x j i)),Real.exp_nat_mul,
    ← card_univ (α := J),← prod_const]
  refine prod_le_prod₀ (fun _ _ => expect_nonneg (fun _ _ => (exp_pos _).le)) ?_
  intro j _
  refine le_trans (expect_le_expect (fun i _ => laplace hs (hb j i) hu)) ?_
  rw [expect_add_distrib,Fintype.expect_const,hx,add_zero]

def center := ∑ j, 𝔼 i, x j i

def deficit (w : ℝ) (a : J → I) := max 0 (center x - w - total x a)

theorem low_tail {s θ w : ℝ} (hθ : 0 < θ) (hs : 0 ≤ s) (hu : s ≤ 1)
    (hb : ∀ j i, |θ * ((𝔼 k, x j k) - x j i)| ≤ s) :
    (𝔼 a, deficit x w a) ≤ exp (Fintype.card J * s^2 - θ*w) / θ := by
  let z (j : J) (i : I) := θ * ((𝔼 k, x j k) - x j i)
  have hz (j : J) : 𝔼 i, z j i = 0 := by
    rw [show z j = (fun i => θ * ((𝔼 k, x j k) - x j i)) from rfl]
    rw [← mul_expect,expect_sub_distrib,Fintype.expect_const,sub_self,mul_zero]
  have hm := moment z hs hu hz hb
  rw [le_div_iff₀' hθ,Real.exp_sub,mul_expect,div_eq_mul_inv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (inv_pos.mpr (exp_pos _)).le)
  rw [expect_mul]
  refine expect_le_expect fun a _ => ?_
  rw [← div_eq_mul_inv,← exp_sub]
  have he : total z a = θ * (center x - total x a) := by
    simp only [z,total,center,← mul_sum,sum_sub_distrib]
  rw [he,deficit,mul_max_of_nonneg _ _ hθ.le,mul_zero]
  exact max_le (exp_pos _).le (by
    rw [show θ * (center x - w - total x a) = θ * (center x - total x a) - θ * w by ring]
    linarith [add_one_le_exp (θ * (center x - total x a) - θ*w)])

def clipped (w : ℝ) (a : J → I) :=
  max (d + center x - w) (d + total x a) - (d + center x - w)

omit [Nonempty I] [DecidableEq J] in
theorem clipped_eq (w : ℝ) (a : J → I) :
    clipped x d w a = total x a - center x + w + deficit x w a := by
  unfold clipped deficit
  rcases le_total (center x-w) (total x a) with hc|hc
  · rw [max_eq_right (by linarith : d + center x - w ≤ d + total x a),
      max_eq_left (sub_nonpos.mpr hc)]
    ring
  · rw [max_eq_left (by linarith : d + total x a ≤ d + center x - w),
      max_eq_right (sub_nonneg.mpr hc)]
    ring

theorem settle (w R : ℝ) (hy : ∀ j, 𝔼 i, y j i = 0) :
    (d + center x - w) * b + (𝔼 a, clipped x d w a * (b + total y a + R)) =
    d*b + (∑ j, 𝔼 i, x j i * (b + y j i)) + w*R +
      𝔼 a, deficit x w a * (b + total y a + R) := by
  have he (a : J → I) :
      clipped x d w a * (b + total y a + R) =
        (d + total x a)*(b + total y a) - (d + center x - w)*(b + total y a) +
        (total x a - center x + w)*R + deficit x w a * (b + total y a + R) := by
    rw [clipped_eq]
    ring
  have hm : (𝔼 a, total x a) = center x := by
    simp only [total,expect_sum_comm,at_one,center]
  simp only [he,expect_add_distrib,expect_sub_distrib,forecast x y b d hy,
    ← mul_expect,← expect_mul,Fintype.expect_const,hm,centered y hy]
  ring

theorem sweep {s θ w R M : ℝ} (hθ : 0 < θ) (hs : 0 ≤ s) (hu : s ≤ 1)
    (hb : ∀ j i, |θ * ((𝔼 k, x j k) - x j i)| ≤ s)
    (hy : ∀ j, 𝔼 i, y j i = 0) (hM : 0 ≤ M)
    (hm : ∀ a, b + total y a + R ≤ M) :
    (d + center x - w) * b + (𝔼 a, clipped x d w a * (b + total y a + R)) ≤
      d*b + (∑ j, 𝔼 i, x j i * (b + y j i)) + w*R +
        exp (Fintype.card J * s^2 - θ*w) / θ * M := by
  rw [settle x y b d w R hy]
  refine add_le_add le_rfl (le_trans ?_
    (mul_le_mul_of_nonneg_right (low_tail x hθ hs hu hb) hM))
  rw [expect_mul]
  exact expect_le_expect fun a _ => mul_le_mul_of_nonneg_left (hm a) (le_max_left _ _)

end Goldbach.Arithmetic.Board
end

noncomputable section
namespace Goldbach.Arithmetic.Board
open Finset Real Sum
open scoped BigOperators Classical

/-!
每个包的字母按差分、右边输入、储备排列。
纯测试读满差分和储备，混合测试只读满差分。
-/

abbrev Row (I : Type) := I ⊕ I ⊕ I

variable {I J : Type} [Fintype I] (p f t δ : I → ℝ) (b d U : ℝ)

def scale (I : Type) [Fintype I] : ℝ := 3 * Fintype.card I

theorem count : (Fintype.card (Row I) : ℝ) = scale I := by
  simp only [Row,Fintype.card_sum,Nat.cast_add,scale]
  ring

def roof (mix : Bool) : Row I → ℝ :=
  Sum.elim (fun _ => U) (Sum.elim (fun i => if mix then t i else t i - δ i)
    (fun _ => if mix then 0 else U))

def change (mix : Bool) : Row I → ℝ :=
  Sum.elim p (Sum.elim (fun i => if mix then 0 else -f i)
    (fun i => if mix then -p i else 0))

def prior (r : I → ℝ) :=
  (Fintype.card I * U + ∑ i, r i) * b + ∑ i, (U-r i)*f i

def invoice (mix : Bool) :=
  if mix then prior f b U t + ∑ i, t i*f i
  else prior f b U (t-δ) + Fintype.card I * U * b

theorem balanced (h : ∑ i, f i = ∑ i, p i) (mix : Bool) :
    𝔼 a, change p f mix a = 0 := by
  rw [Fintype.expect_eq_sum_div_card]
  cases mix <;> simp [change,Row,Fintype.sum_sum_type,sum_neg_distrib,h]

theorem measured (h : ∑ i, f i = ∑ i, p i) (mix : Bool) :
    (𝔼 a, roof t δ U mix a * (b + change p f mix a)) = invoice f t δ b U mix / scale I := by
  rw [Fintype.expect_eq_sum_div_card,count]
  congr 1
  cases mix <;>
    simp only [Row,Fintype.sum_sum_type,roof,change,invoice,prior,Sum.elim_inl,
      Sum.elim_inr,ite_true,Bool.false_eq_true,ite_false,Pi.sub_apply,zero_mul,add_zero,
      mul_zero,mul_neg,sum_neg_distrib,mul_add,sub_mul,sum_sub_distrib,
      sum_add_distrib,sum_const_zero,sum_const,card_univ,nsmul_eq_mul,
      ← Finset.mul_sum,← Finset.sum_mul,h] <;> ring

omit [Fintype I] in
theorem in_range (hU : 0 ≤ U) (hδ : ∀ i, 0 ≤ δ i) (ht : ∀ i, δ i ≤ t i)
    (hm : ∀ i, t i ≤ U) (mix : Bool) (i : Row I) :
    roof t δ U mix i ∈ Set.Icc (0 : ℝ) U := by
  rcases i with i|i|i
  · exact ⟨hU,le_rfl⟩
  · cases mix
    · exact ⟨sub_nonneg.mpr (ht i),(sub_le_self _ (hδ i)).trans (hm i)⟩
    · exact ⟨(hδ i).trans (ht i),hm i⟩
  · cases mix
    · exact ⟨hU,le_rfl⟩
    · exact ⟨le_rfl,hU⟩

omit [Fintype I] in
theorem change_max {P : ℝ} (hP : 0 ≤ P) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) P)
    (hf : ∀ i, 0 ≤ f i) (mix : Bool) (i : Row I) : change p f mix i ≤ P := by
  rcases i with i|i|i
  · exact (hp i).2
  · cases mix
    · exact (neg_nonpos.mpr (hf i)).trans hP
    · exact hP
  · cases mix
    · exact hP
    · exact (neg_nonpos.mpr (hp i).1).trans hP

variable [Nonempty I] [Fintype J] [DecidableEq J] (m : J → Bool)

theorem exact_prediction (h : ∑ i, f i = ∑ i, p i) :
    (𝔼 a, (d + total (fun j => roof t δ U (m j)) a) *
      (b + total (fun j => change p f (m j)) a)) =
      d*b + (∑ j, invoice f t δ b U (m j)) / scale I := by
  rw [forecast _ _ b d (fun j => balanced p f h (m j)),Finset.sum_div]
  simp only [measured p f t δ b U h]

def bill (w R : ℝ) :=
  (d + center (fun j => roof t δ U (m j)) - w) * b +
    𝔼 a, clipped (fun j => roof t δ U (m j)) d w a *
      (b + total (fun j => change p f (m j)) a + R)

def remainder (r : ℕ) (b U w R P θ : ℝ) :=
  w*R + exp (r * (θ*U)^2 - θ*w) / θ * max 0 (b + r * P + R)

set_option maxHeartbeats 430000 in
theorem full (h : ∑ i, f i = ∑ i, p i)
    (hU : 0 ≤ U) (hδ : ∀ i, 0 ≤ δ i) (ht : ∀ i, δ i ≤ t i) (hm : ∀ i, t i ≤ U)
    {P : ℝ} (hP : 0 ≤ P) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) P) (hf : ∀ i, 0 ≤ f i)
    {θ : ℝ} (hθ : 0 < θ) (hs : θ*U ≤ 1) (w R : ℝ) :
    bill p f t δ b d U m w R ≤ d*b + (∑ j, invoice f t δ b U (m j)) / scale I +
      remainder (Fintype.card J) b U w R P θ := by
  let x := fun j => roof t δ U (m j)
  let y := fun j => change p f (m j)
  have hx (j : J) (a : Row I) : |θ*((𝔼 k, x j k) - x j a)| ≤ θ*U := by
    have hr := in_range t δ U hU hδ ht hm (m j)
    have he : 0 ≤ 𝔼 k, x j k := expect_nonneg fun k _ => (hr k).1
    have hu : (𝔼 k, x j k) ≤ U := expect_le univ_nonempty fun k _ => (hr k).2
    have ha : x j a ∈ Set.Icc (0:ℝ) U := hr a
    rw [abs_mul,abs_of_pos hθ]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,?_⟩) hθ.le
    · linarith [ha.2]
    · exact (sub_le_self _ ha.1).trans hu
  have hy (a : J → Row I) : b + total y a + R ≤ max 0 (b + Fintype.card J * P + R) := by
    apply le_max_of_le_right
    have he : total y a ≤ ∑ _ : J, P :=
      sum_le_sum fun j _ => change_max p f hP hp hf (m j) (a j)
    simp only [sum_const,card_univ,nsmul_eq_mul] at he
    exact add_le_add (add_le_add le_rfl he) le_rfl
  refine (sweep x y b d hθ (mul_nonneg hθ.le hU) hs hx
    (fun j => balanced p f h (m j)) (le_max_left 0 _) hy).trans_eq ?_
  simp only [x,y,measured p f t δ b U h,← Finset.sum_div,remainder,add_assoc]

end Goldbach.Arithmetic.Board
end

noncomputable section
namespace Goldbach.Arithmetic.Board
open Finset
open scoped BigOperators Classical

variable {C : Type} (v : List C → ℝ) (price : C → ℝ) {r : ℕ} (a ε : ℝ)

def amount (s : List C) := ∑ j, price (s.get j)

theorem head (c : C) (s : List C) :
    amount price (c::s) = price c + amount price s := by
  unfold amount
  change (∑ j : Fin (s.length+1), price ((c::s).get j)) = _
  rw [Fin.sum_univ_succ]
  rfl

theorem short (hr : 0 < r)
    (he : ∀ s : List C, s.length = r → a * (v s - v []) ≤ amount price s + r * ε) :
    ∃ s : List C, s.length < r ∧ ∀ c, a * (v (c::s) - v s) - price c ≤ ε := by
  by_contra! h
  have go : ∀ n : ℕ, n ≤ r → ∃ s : List C, s.length = n ∧
      (0 < n → amount price s + n*ε < a*(v s - v [])) := by
    intro n hn
    induction n with
    | zero => exact ⟨[],rfl,fun h => (lt_irrefl _ h).elim⟩
    | succ n ih =>
      obtain ⟨s,hs,he⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨c,hc⟩ := h s (by rw [hs]; exact hn)
      have hlo : amount price s + n*ε ≤ a*(v s - v []) := by
        rcases Nat.eq_zero_or_pos n with h0|hp
        · have hnil := List.eq_nil_of_length_eq_zero (hs.trans h0)
          simp [h0,hnil,amount]
        · exact (he hp).le
      refine ⟨c::s,by simp [hs],fun _ => ?_⟩
      rw [head,Nat.cast_succ]
      linarith
  obtain ⟨s,hs,hg⟩ := go r le_rfl
  exact (hg hr).not_ge (he s hs)

variable {I : Type} [Fintype I] [Nonempty I] (p f t δ : I → ℝ)
variable (b d U : ℝ) (mix : C → Bool)

def atEnd (s : List C) (w R : ℝ) :=
  bill p f t δ b d U (fun j => mix (s.get j)) w R

def stage (c : C) := invoice f t δ b U (mix c)

theorem terminal (h : ∑ i, f i = ∑ i, p i)
    (hU : 0 ≤ U) (hδ : ∀ i, 0 ≤ δ i) (ht : ∀ i, δ i ≤ t i) (hm : ∀ i, t i ≤ U)
    {P : ℝ} (hP : 0 ≤ P) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) P) (hf : ∀ i, 0 ≤ f i)
    {θ : ℝ} (hθ : 0 < θ) (hs : θ*U ≤ 1) (w R : ℝ) (s : List C) :
    scale I * (atEnd p f t δ b d U mix s w R - d*b) ≤
      amount (stage f t δ b U mix) s + scale I * remainder s.length b U w R P θ := by
  have hl : 0 < scale I := by
    have hn : 0 < Fintype.card I := Fintype.card_pos
    unfold scale
    positivity
  have HH := full p f t δ b d U (fun j => mix (s.get j)) h hU hδ ht hm hP hp hf hθ hs w R
  rw [Fintype.card_fin] at HH
  change atEnd p f t δ b d U mix s w R ≤
    d*b + amount (stage f t δ b U mix) s / scale I + remainder s.length b U w R P θ at HH
  refine (mul_le_mul_of_nonneg_left (show
      atEnd p f t δ b d U mix s w R - d*b ≤
        amount (stage f t δ b U mix) s / scale I + remainder s.length b U w R P θ
      by linarith) hl.le).trans_eq ?_
  rw [mul_add,← mul_div_assoc,mul_div_cancel_left₀ _ hl.ne']

end Goldbach.Arithmetic.Board
end
end FileGBBoard

section FileGBPrices
/-!
# 三列终端扣费和实际有限位账单

输出高度先按本列倒数质量除以群阶修正，
再核算按处加权的全部实际接触。两张表用同一组名义窗。
-/
noncomputable section
namespace Goldbach.Arithmetic.Mixer
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.LatticeData
open OAI.NumberTheory.Beal.Jets NumberField Finset
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {B E : Type} [Fintype B] [Fintype E] (M : Mixer B)
variable {K : Type} [Field K] [NumberField K]
variable (u : E → Band Gal(K/ℚ)) (q : B → E → ℕ)

def src (i : B) := width (withOrders u (q i))

def dst (i : B) := width (withOrders u (M.column q i))

def notch (i : B) :=
  depth (withOrders u (M.column q i)) / Fintype.card Gal(K/ℚ)

def error (c : ℝ) :=
  ∑ i, (src u q i / Fintype.card Gal(K/ℚ) - c) * depth (withOrders u (q i))

omit [Fintype B] in
theorem nonneg (a : E → ℕ) :
    0 ≤ width (withOrders u a) ∧ 0 ≤ depth (withOrders u a) := by
  constructor
  · refine sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) ?_
    exact Real.log_nonneg ((one_le_div (u e).pos).mpr (u e).ordered)
  · refine sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ?_)
    exact one_div_le_one_div_of_le (u e).pos (u e).ordered

theorem notch_sum :
    ∑ i, M.notch u q i = depthSum u q / Fintype.card Gal(K/ℚ) := by
  unfold notch depthSum
  rw [← Finset.sum_div,M.depth_balance]

variable (b U : ℝ) (t : B → ℝ)

def clean := Board.prior (M.dst u q) b U t
def tagged := Board.invoice (M.dst u q) t (M.notch u q) b U
def leftOff := M.tagged u q b U t false - Fintype.card B * U * b - M.clean u q b U t
def rightOff := M.tagged u q b U t true - M.clean u q b U t

theorem rightOff_eq : M.rightOff u q b U t = M.volumeFee u q t := by
  simp only [rightOff,tagged,Board.invoice,ite_true,clean,add_sub_cancel_left,volumeFee]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem leftOff_eq : M.leftOff u q b U t =
    M.volumeFee u q (M.notch u q) - b * (depthSum u q / Fintype.card Gal(K/ℚ)) := by
  have hb : (∑ i, (U - (t i - M.notch u q i)) * M.dst u q i) =
      (∑ i, (U-t i)*M.dst u q i) + M.volumeFee u q (M.notch u q) := by
    rw [volumeFee,← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (U - (t i - M.notch u q i)) * M.dst u q i =
      _ + M.dst u q i * M.notch u q i
    ring
  simp only [leftOff,tagged,Board.invoice,Bool.false_eq_true,ite_false,
    clean,Board.prior,Pi.sub_apply,hb,Finset.sum_sub_distrib,M.notch_sum]
  ring

theorem constant_error (c w : ℝ) (hw : ∀ i, src u q i = w) :
    error u q c = (w / Fintype.card Gal(K/ℚ) - c) * depthSum u q := by
  simp only [error,hw,depthSum,Finset.mul_sum]

variable [IsGalois ℚ K] (D : Reading K) (x : ℝ)

def netJ := (∑ i, D.J x (withOrders u (M.column q i))) -
  ∑ i, D.J x (withOrders u (q i))

theorem remove_bias (c : ℝ) :
    ((∑ i, recorded D x u (M.column q i)) - ∑ i, recorded D x u (q i)) +
      c * depthSum u q - M.volumeFee u q (M.notch u q) =
    M.netJ u q D x - error u q c := by
  have hl : (∑ i, recorded D x u (M.column q i)) =
      (∑ i, D.J x (withOrders u (M.column q i))) + M.volumeFee u q (M.notch u q) := by
    simp only [recorded,Finset.sum_add_distrib,volumeFee,notch,mul_div_assoc]
  have hr : (∑ i, recorded D x u (q i)) =
      (∑ i, D.J x (withOrders u (q i))) + (error u q c + c * depthSum u q) := by
    unfold error depthSum
    simp only [recorded,Finset.sum_add_distrib]
    refine congrArg (_ + ·) ?_
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [src]
    ring
  rw [hl,hr,netJ]
  ring

variable [LinearOrder Gal(K/ℚ)]
variable (L : ∀ p : Nat.Primes, ℝ → LatticeData p)
variable (P : ∀ v : FinPlace K, Prism v.resPrime K) (F : FormData K) (p T : ℕ)

set_option maxHeartbeats 420000 in
theorem joint_fee (hs : Arch.DisjointTags u) (hL : ∀ p, (L p x).covers u) (ht : capIndex u ≤ T)
    (hd : ∀ l : ℕ, l.Prime → F.cutoff < l → ¬ (l:ℤ) ∣ discr K)
    (c : Nat.Primes) (hc : c.val ∈ Book.run F.cutoff p T) (j : ℕ) :
    Book.total (Book.run F.cutoff p T) (M.assessed L P x u q c.val j t) -
        (Book.run F.cutoff p T).card * M.rightOff u q b U t - M.leftOff u q b U t -
        b * (depthSum u q / Fintype.card Gal(K/ℚ)) =
      M.netJ u q (Book.data L P F p) x - error u q (j * Real.log c.val) := by
  rw [M.rightOff_eq,M.leftOff_eq,M.report L P F p x u q hs hL ht hd c hc j t,
    ← M.remove_bias u q (Book.data L P F p) x (j * Real.log c.val)]
  ring

end Goldbach.Arithmetic.Mixer
end

noncomputable section
namespace Goldbach.Arithmetic.Mixer
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family
open NumberField Finset
open scoped Classical BigOperators

variable {B E C : Type} [Fintype B] [Fintype E] (M : Mixer B)
variable {K : Type} [Field K] [NumberField K]
variable (u : E → Band Gal(K/ℚ)) (q : B → E → ℕ)
variable {R : ℝ} {r j : ℕ} (H : Schedule.Layout M R r j (M.notch u q))

theorem src_nonneg (i : B) : 0 ≤ src u q i := (nonneg u (q i)).1

theorem dst_nonneg (i : B) : 0 ≤ M.dst u q i := (nonneg u _).1

theorem notch_nonneg (i : B) : 0 ≤ M.notch u q i :=
  div_nonneg (nonneg u _).2 (Nat.cast_nonneg _)

theorem peak (hR : 0 < R) (i : B) : H.t i ≤ H.U :=
  (sub_nonneg.mp ((mul_nonneg (by positivity) hR.le).trans (H.gap i))).trans (H.high i)

variable (mix : C → Bool) (b d : ℝ)

theorem forecast {J : Type} [Fintype J] [DecidableEq J] (σ : J → Bool) :
    (𝔼 a, (d + Board.total (fun k => Board.roof H.t (M.notch u q) H.U (σ k)) a) *
      (b + Board.total (fun k => Board.change (src u q) (M.dst u q) (σ k)) a)) =
      d*b + (∑ k, M.tagged u q b H.U H.t (σ k)) / Board.scale B := by
  let _ : Nonempty B := ⟨M.root⟩
  exact Board.exact_prediction _ _ _ _ _ _ _ σ (M.width_balance u q)

def fullCharge (s : List C) (w A : ℝ) :=
  Board.atEnd (src u q) (M.dst u q) H.t (M.notch u q) b d H.U mix s w A

theorem terminal (hR : 0 < R) {θ : ℝ} (hθ : 0 < θ) (hs : θ * H.U ≤ 1)
    (w A : ℝ) (s : List C) :
    Board.scale B * (M.fullCharge u q H mix b d s w A - d*b) ≤
      Board.amount (M.tagged u q b H.U H.t ∘ mix) s +
        Board.scale B * Board.remainder s.length b H.U w A (∑ i, src u q i) θ := by
  let _ : Nonempty B := ⟨M.root⟩
  exact Board.terminal _ _ _ _ b d H.U mix (M.width_balance u q)
    ((H.bot M.root).trans (M.peak u q H hR _)) (M.notch_nonneg u q)
    (fun i => sub_nonneg.mp (H.reduced i)) (M.peak u q H hR)
    (sum_nonneg fun i _ => src_nonneg u q i)
    (fun i => ⟨src_nonneg u q i, single_le_sum (fun k _ => src_nonneg u q k) (mem_univ i)⟩)
    (M.dst_nonneg u q) hθ hs w A s

end Goldbach.Arithmetic.Mixer
end

noncomputable section
namespace Goldbach.Arithmetic.Mixer
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family
open Real Finset NumberField
open scoped Classical BigOperators

theorem dyadic (S : ℝ) (hS : 0 < S) (a : ℕ) (ha : (2:ℝ)^a ≤ S) :
    ∃ j : ℕ, (2:ℝ)^j * 2^a ≤ S ∧ S < 2^(j+1) * 2^a ∧
      0 ≤ log S - j * log 2 ∧ log S - j * log 2 ≤ ((a:ℝ)+1) * log 2 := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  let u := log S - a * log 2
  have hu : 0 ≤ u := sub_nonneg.mpr (by rw [← log_pow]; exact log_le_log (by positivity) ha)
  let j := ⌊u / log 2⌋₊
  have hl : j * log (2:ℝ) ≤ u := (le_div_iff₀ h₂).mp (Nat.floor_le (div_nonneg hu h₂.le))
  have hh : u < ((j:ℝ)+1) * log 2 := (div_lt_iff₀ h₂).mp (Nat.lt_floor_add_one _)
  unfold u at hl hh
  refine ⟨j,?_,?_,?_,?_⟩
  · apply (log_le_log_iff (by positivity) hS).mp
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    linarith
  · apply (log_lt_log_iff hS (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_add,Nat.cast_one]
    linarith
  · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) h₂.le]
  · linarith

variable {K : Type} [Field K] [NumberField K] {B E : Type} [Fintype B] [Fintype E]
variable (u : E → Band Gal(K/ℚ)) (q : B → E → ℕ)

theorem choose_price (S : ℝ) (hS : 0 < S) (a : ℕ) (ha : (2:ℝ)^a ≤ S)
    (hw : ∀ i, src u q i = Fintype.card Gal(K/ℚ) * log S) :
    ∃ j : ℕ, (2:ℝ)^j * 2^a ≤ S ∧ S < 2^(j+1)*2^a ∧
      error u q (j * log 2) ∈ Set.Icc 0 (((a:ℝ)+1) * log 2 * depthSum u q) := by
  obtain ⟨j,h₁,h₂,h₃,h₄⟩ := dyadic S hS a ha
  have hd : 0 ≤ depthSum u q := sum_nonneg fun i _ => (nonneg u (q i)).2
  have he : (Fintype.card Gal(K/ℚ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨j,h₁,h₂,?_⟩
  rw [constant_error u q _ _ hw,mul_div_cancel_left₀ _ he]
  exact ⟨mul_nonneg h₃ hd,mul_le_mul_of_nonneg_right h₄ hd⟩

end Goldbach.Arithmetic.Mixer
end
end FileGBPrices

section FileRieszPeriodFee
/-!
SPDX-License-Identifier: Apache-2.0

# 整数放大与实际账单

在共同小格上把所有重数放大 A 倍。选择的 2 幂只需达到固定
的乘法精度。其对数舍入在读数中只损失一次量，而主项恰为二次量。
取任意大的 A 后不再保留舍入费用。
-/

noncomputable section
namespace Goldbach.Arithmetic.Mixer
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open Finset Filter NumberField
open scoped Classical Topology

variable {B H : Type} [Fintype B] [Fintype H] (R : Mixer B)
variable {K : Type} [Field K] [NumberField K]
variable (u : H → Band Gal(K/ℚ)) (q : B → H → ℕ)

def inflate (A : ℕ) (i : B) (e : H) := A * q i e

theorem inflated (A : ℕ) (i : B) :
    withOrders u (inflate q A i) = boost A (withOrders u (q i)) := by
  funext e
  simp only [withOrders,inflate,boost,Nat.cast_mul]

theorem after_inflating (hr : R.Scalable) (A : ℕ) (i : B) :
    R.column (inflate q A) i = inflate (R.column q) A i := by
  funext e
  exact hr A (fun j => q j e) i

theorem width_inflated (A : ℕ) (i : B) :
    src u (inflate q A) i = A * src u q i := by
  rw [src,src,inflated,width_boost]

theorem depth_inflated (A : ℕ) :
    depthSum u (inflate q A) = A * depthSum u q := by
  simp only [depthSum,inflated,depth_boost,Finset.mul_sum]

theorem notch_inflated (hr : R.Scalable) (A : ℕ) (i : B) :
    R.notch u (inflate q A) i = A * R.notch u q i := by
  rw [notch,notch,R.after_inflating q hr,inflated,depth_boost,mul_div_assoc]

theorem repeated_width {p : Nat.Primes} {z : ℕ}
    (hw : ∀ i, src u q i = Fintype.card Gal(K/ℚ) * ((z:ℝ) * Real.log p.val))
    (A : ℕ) (i : B) :
    src u (inflate q A) i = Fintype.card Gal(K/ℚ) * Real.log ((p.val:ℝ)^(A*z)) := by
  rw [width_inflated,hw,Real.log_pow,Nat.cast_mul]
  ring

def gapCost (a : ℕ) := ((a:ℝ)+1) * Real.log 2 * depthSum u q

def Fits (p : Nat.Primes) (z a A j : ℕ) : Prop :=
  (2:ℝ)^j * 2^a ≤ (p.val:ℝ)^(A*z) ∧ (p.val:ℝ)^(A*z) < 2^(j+1)*2^a

theorem rounded {p : Nat.Primes} {z : ℕ} (hz : 0 < z)
    (hw : ∀ i, src u q i = Fintype.card Gal(K/ℚ) * ((z:ℝ) * Real.log p.val))
    (a A : ℕ) (ha : a ≤ A) :
    ∃ j, Fits p z a A j ∧
      error u (inflate q A) (j * Real.log 2) ∈ Set.Icc 0 (A * gapCost u q a) := by
  have hp : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  have hs : (2:ℝ)^a ≤ (p.val:ℝ)^(A*z) :=
    (pow_le_pow_left₀ (by norm_num) hp a).trans
      (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ p.val) (ha.trans (Nat.le_mul_of_pos_right _ hz)))
  obtain ⟨j,h₁,h₂,h⟩ := choose_price u (inflate q A) _ ((by positivity : 0 < (2:ℝ)^a).trans_le hs)
    a hs (repeated_width u q hw A)
  refine ⟨j,⟨h₁,h₂⟩,h.1,?_⟩
  refine h.2.trans_eq ?_
  rw [depth_inflated,gapCost]
  ring

variable [IsGalois ℚ K]

theorem net_inflated (hr : R.Scalable) (D : Reading K) (x : ℝ) (A : ℕ) :
    R.netJ u (inflate q A) D x = (A:ℝ)^2 * R.netJ u q D x := by
  simp only [netJ,R.after_inflating q hr,inflated,D.J_boost,mul_sub,Finset.mul_sum]

/-- 足以抵消任意固定线性损失的有限尺度。 -/
theorem linear_exit {x y c : ℝ}
    (h : ∃ᶠ A : ℕ in atTop, (A:ℝ)^2 * x ≤ (A:ℝ)^2 * y + A*c) : x ≤ y := by
  by_contra! hx
  obtain ⟨N,hN⟩ := exists_nat_gt (c / (x-y))
  obtain ⟨A,ha,hA⟩ := (h.and_eventually (eventually_gt_atTop N)).exists
  have he : c < (A:ℝ) * (x-y) :=
    (div_lt_iff₀ (sub_pos.mpr hx)).mp (hN.trans (by exact_mod_cast hA))
  have hh := mul_lt_mul_of_pos_left he (show (0:ℝ) < A by exact_mod_cast (Nat.zero_le N).trans_lt hA)
  linarith only [ha,hh]

variable [LinearOrder Gal(K/ℚ)]
variable (L : ∀ p : Nat.Primes, ℝ → LatticeData p)
variable (P : ∀ v : FinPlace K, Prism v.resPrime K) (F : FormData K)
variable (p : Nat.Primes) (T : ℕ) (x : ℝ)

def atTwo (A j : ℕ) (b U : ℝ) (t : B → ℝ) :=
  let S := Book.run F.cutoff p.val T
  let f := inflate q A
  Book.total S (R.assessed L P x u f 2 j t) -
    S.card * R.rightOff u f b U t - R.leftOff u f b U t -
    b * (depthSum u f / Fintype.card Gal(K/ℚ))

theorem two_mem (hp : 2 < p.val) (hf : p.val ≤ F.cutoff) :
    2 ∈ Book.run F.cutoff p.val T :=
  mem_union_right _ (mem_filter.mpr ⟨mem_Iic.mpr (hp.le.trans hf),Nat.prime_two,hp.ne⟩)

theorem exact_two (hr : R.Scalable) (hs : Arch.DisjointTags u)
    (hL : ∀ q, (L q x).covers u) (ht : capIndex u ≤ T)
    (hd : ∀ l : ℕ, l.Prime → F.cutoff < l → ¬ (l:ℤ) ∣ discr K)
    (hp : 2 < p.val) (hf : p.val ≤ F.cutoff)
    (A j : ℕ) (b U : ℝ) (t : B → ℝ) :
    R.atTwo u q L P F p T x A j b U t =
      (A:ℝ)^2 * R.netJ u q (Book.data L P F p.val) x -
        error u (inflate q A) (j * Real.log 2) := by
  let c : Nat.Primes := ⟨2,Nat.prime_two⟩
  have hc : c.val ∈ Book.run F.cutoff p.val T := two_mem F p T hp hf
  have h := R.joint_fee u (inflate q A) b U t x L P F p.val T hs hL ht hd c hc j
  rw [R.net_inflated u q hr] at h
  simpa only [atTwo,c,Nat.cast_ofNat] using h

/-- 每次放大后的读数上界可以带一个依赖于原表的线性损失。
    比较只须在给定的精度下选出的指数处成立。 -/
def Replicated (z a : ℕ) (E : ℝ) : Prop :=
  ∃ loss : ℝ, ∃ᶠ A : ℕ in atTop, ∀ j, Fits p z a A j →
    ∃ b U t, R.atTwo u q L P F p T x A j b U t ≤ (A:ℝ)^2 * E + A * loss

theorem reduce_repeated (hr : R.Scalable) (hs : Arch.DisjointTags u)
    (hL : ∀ q, (L q x).covers u) (ht : capIndex u ≤ T)
    (hd : ∀ l : ℕ, l.Prime → F.cutoff < l → ¬ (l:ℤ) ∣ discr K)
    (hp : 2 < p.val) (hf : p.val ≤ F.cutoff) {z a : ℕ} (hz : 0 < z)
    (hw : ∀ i, src u q i = Fintype.card Gal(K/ℚ) * ((z:ℝ) * Real.log p.val))
    {E : ℝ} (h : R.Replicated u q L P F p T x z a E) :
    R.netJ u q (Book.data L P F p.val) x ≤ E := by
  obtain ⟨loss,h⟩ := h
  apply linear_exit (c := loss + gapCost u q a)
  refine (h.and_eventually (eventually_ge_atTop a)).mono fun A hh => ?_
  obtain ⟨j,hj,herr⟩ := rounded u q hz hw a A hh.2
  obtain ⟨b,U,t,hbound⟩ := hh.1 j hj
  rw [R.exact_two u q L P F p T x hr hs hL ht hd hp hf] at hbound
  rw [mul_add (A:ℝ) loss (gapCost u q a)]
  linarith only [hbound,herr.2]

end Goldbach.Arithmetic.Mixer
end
end FileRieszPeriodFee

section FileRieszLensRefine
/-!
SPDX-License-Identifier: Apache-2.0

# 真实读数不依赖带的分片

每个标签的半开阶梯确定每个端点的净跳跃。因而任意端点原函数的
增量和都不变，包括双变量矩形差与有截断的交长。由此分别处理
无穷位、主素数和真实有限层。只有从整槽读回 amount 时才需要自然振幅。
-/

noncomputable section
namespace Goldbach.Cubic.Period.Refine

open NumberField Finset
open Arch
open Arch.Far (profile readBand)
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets (Prism factor factor_pos)
open scoped Classical

variable {G ι κ : Type} [Fintype ι] [Fintype κ]
variable {U : ι → Band G} {V : κ → Band G}

def Same (U : ι → Band G) (V : κ → Band G) :=
  ∀ g x, profile U g x = profile V g x

section Endpoints

private def ends (u : ι → Band G) : Finset (G × ℝ) :=
  univ.image (fun i => ((u i).tag,(u i).lo)) ∪
  univ.image (fun i => ((u i).tag,(u i).hi))

private theorem lo_mem (u : ι → Band G) (i : ι) : ((u i).tag,(u i).lo) ∈ ends u :=
  mem_union_left _ (mem_image_of_mem _ (mem_univ i))

private theorem hi_mem (u : ι → Band G) (i : ι) : ((u i).tag,(u i).hi) ∈ ends u :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ i))

private theorem preceding (S : Finset (G × ℝ)) (x : ℝ) :
    ∃ y, y < x ∧ ∀ z ∈ S, z.2 < x → z.2 ≤ y := by
  let T := insert (x-1) ((S.image Prod.snd).filter (· < x))
  have hn : T.Nonempty := ⟨x-1,mem_insert_self ..⟩
  refine ⟨T.max' hn, ?_, fun z hz h => le_max' T _ (mem_insert_of_mem
    (mem_filter.mpr ⟨mem_image_of_mem _ hz,h⟩))⟩
  rcases mem_insert.mp (max'_mem T hn) with he | he
  · exact he.trans_lt (sub_lt_self _ one_pos)
  · exact (mem_filter.mp he).2

private def dropAt (b : Band G) (z : G × ℝ) :=
  (if (b.tag,b.hi) = z then b.amp else 0) - (if (b.tag,b.lo) = z then b.amp else 0)

private theorem read_diff (b : Band G) (g : G) (x : ℝ) :
    readBand b g x = (if b.tag = g ∧ b.lo ≤ x then b.amp else 0) -
      (if b.tag = g ∧ b.hi ≤ x then b.amp else 0) := by
  by_cases ht : b.tag = g
  · by_cases hh : b.hi ≤ x
    · simp [readBand,Far.covers,ht,hh,hh.not_gt,b.ordered.trans hh]
    · simp [readBand,Far.covers,ht,hh,lt_of_not_ge hh]
  · simp [readBand,Far.covers,ht]

private theorem delta (b : Band G) (g : G) {x y t : ℝ} (hy : y < x)
    (h : t < x → t ≤ y) :
    (if b.tag = g ∧ t ≤ x then b.amp else 0) -
      (if b.tag = g ∧ t ≤ y then b.amp else 0) =
    if (b.tag,t) = (g,x) then b.amp else 0 := by
  rcases lt_trichotomy t x with he|rfl|he
  · simp [he.le,h he,he.ne]
  · simp [hy.not_ge]
  · simp [he.not_ge,(hy.trans he).not_ge,he.ne']

private theorem sum_drop (u : ι → Band G) {S : Finset (G × ℝ)} (hu : ends u ⊆ S)
    (g : G) {x y : ℝ} (hy : y < x) (h : ∀ z ∈ S, z.2 < x → z.2 ≤ y) :
    ∑ i, dropAt (u i) (g,x) = profile u g y - profile u g x := by
  unfold profile
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [read_diff,read_diff,dropAt,
    ← delta (u i) g hy (h _ (hu (hi_mem u i))),
    ← delta (u i) g hy (h _ (hu (lo_mem u i)))]
  abel

private theorem sum_ends (u : ι → Band G) {S : Finset (G × ℝ)} (hu : ends u ⊆ S)
    (f : G → ℝ → ℝ) :
    (∑ i, (u i).amp * (f (u i).tag (u i).hi - f (u i).tag (u i).lo)) =
      ∑ z ∈ S, (∑ i, dropAt (u i) z) * f z.1 z.2 := by
  simp only [sum_mul]
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun i _ => ?_
  simp [dropAt,sub_mul,ite_mul,hu (hi_mem u i),hu (lo_mem u i),sum_sub_distrib,mul_sub]

/-- f 无须连续。同标签重叠、零宽和负振幅均允许。 -/
theorem Same.endpoints (h : Same U V) (f : G → ℝ → ℝ) :
    (∑ i, (U i).amp * (f (U i).tag (U i).hi - f (U i).tag (U i).lo)) =
      ∑ j, (V j).amp * (f (V j).tag (V j).hi - f (V j).tag (V j).lo) := by
  let S := ends U ∪ ends V
  have hu : ends U ⊆ S := subset_union_left
  have hv : ends V ⊆ S := subset_union_right
  rw [sum_ends U hu, sum_ends V hv]
  refine sum_congr rfl fun z _ => ?_
  obtain ⟨y,hy,hs⟩ := preceding S z.2
  rcases z with ⟨g,x⟩
  rw [sum_drop U hu g hy hs, sum_drop V hv g hy hs, h g y, h g x]

end Endpoints

section Pair

/-- 单变量带函数是端点差。 -/
def Increment (k : Band G → ℝ) :=
  ∃ f : G → ℝ → ℝ, ∀ b, k b = b.amp * (f b.tag b.hi - f b.tag b.lo)

theorem Same.apply (h : Same U V) {k : Band G → ℝ} (hk : Increment k) :
    ∑ i, k (U i) = ∑ j, k (V j) := by
  obtain ⟨f,hf⟩ := hk
  simp_rw [hf]
  exact h.endpoints f

structure Respects (U : ι → Band G) (V : κ → Band G) (k : Band G → Band G → ℝ) : Prop where
  left : ∀ b, ∑ i, k (U i) b = ∑ j, k (V j) b
  right : ∀ b, ∑ i, k b (U i) = ∑ j, k b (V j)

variable {k : Band G → Band G → ℝ}

theorem Respects.total (h : Respects U V k) :
    ∑ i, ∑ j, k (U i) (U j) = ∑ i, ∑ j, k (V i) (V j) := by
  simp_rw [h.right]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j _ => h.left (V j)

theorem Respects.sum {α : Type} (s : Finset α) (f : α → Band G → Band G → ℝ)
    (h : ∀ a ∈ s, Respects U V (f a)) :
    Respects U V (fun b c => ∑ a ∈ s, f a b c) := by
  constructor
  · intro b
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun a ha => (h a ha).left b
  · intro b
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun a ha => (h a ha).right b

theorem Same.form_pair (h : Same U V) (F : Form G) :
    Respects U V (fun b c => F.pair (Arch.cell b) (Arch.cell c)) := by
  have hleft (c : Band G) : ∑ i, F.pair (Arch.cell (U i)) (Arch.cell c) =
      ∑ j, F.pair (Arch.cell (V j)) (Arch.cell c) := by
    apply h.apply (k := fun b => F.pair (Arch.cell b) (Arch.cell c))
    refine ⟨fun g x => c.amp * (F.val g c.tag (1/x) (1/c.hi) -
      F.val g c.tag (1/x) (1/c.lo)), fun b => ?_⟩
    simp only [Form.pair,Arch.cell,rect]
    ring
  refine ⟨hleft,fun b => ?_⟩
  simp_rw [F.pair_symm (Arch.cell b)]
  exact hleft b

theorem Same.form (h : Same U V) (F : Form G) : F.onBands U = F.onBands V :=
  (h.form_pair F).total

theorem Same.sqMass_eq (h : Same U V) : sqMass U = sqMass V := h.form (square G)

theorem Same.gamma [Group G] {τ : Type} [Fintype τ] (h : Same U V)
    (c : τ → G) (hc : ∀ i, c i * c i = 1) :
    archGamma c hc U = archGamma c hc V := by
  unfold archGamma
  simp_rw [h.form]

theorem Same.width [Fintype G] (h : Same U V) : Family.width U = Family.width V := by
  rw [Cap.Window.width_sum,Cap.Window.width_sum V]
  exact sum_congr rfl fun g _ => Cap.Window.label_congr U V g (h g)

theorem Same.depth [Fintype G] (h : Same U V) : Family.depth U = Family.depth V := by
  rw [Cap.Route.depth_sum,Cap.Route.depth_sum V]
  exact sum_congr rfl fun g _ => Cap.Route.depth_congr U V g (h g)

end Pair

section Contacts

private theorem swap_contact (a b c d : ℝ) :
    contact a b c d = contact c d a b := by
  unfold contact
  rw [max_comm a c,min_comm b d]

private theorem delta_contact (a b : ℝ) {l h : ℝ} (hl : 0 ≤ l) (hh : l ≤ h) :
    contact a b l h = contact a b 0 h - contact a b 0 l := by
  rw [← Region.append (a := a) (b := b) hl hh]
  ring

private theorem clip_left (a b c d l h : ℝ) :
    contact (max a c) (min b d) l h = contact (max c l) (min d h) a b := by
  rw [swap_contact (max c l)]
  simp only [contact,max_assoc,min_assoc]

private theorem clip_right (a b c d l h : ℝ) :
    contact (max a c) (min b d) l h = contact (max a l) (min b h) c d := by
  rw [max_comm a c,min_comm b d,clip_left]

theorem Same.contact_pair (h : Same U V) (w : G → G → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Respects U V (fun b c => w b.tag c.tag * (b.amp * c.amp) *
      contact b.lo b.hi (t*c.lo) (t*c.hi)) := by
  constructor
  · intro c
    apply h.apply (k := fun b => w b.tag c.tag * (b.amp * c.amp) * contact b.lo b.hi (t*c.lo) (t*c.hi))
    refine ⟨fun g x => w g c.tag * c.amp * contact (t*c.lo) (t*c.hi) 0 x, fun b => ?_⟩
    dsimp only
    rw [swap_contact,delta_contact _ _ b.pos.le b.ordered]
    ring
  · intro b
    apply h.apply (k := fun c => w b.tag c.tag * (b.amp * c.amp) * contact b.lo b.hi (t*c.lo) (t*c.hi))
    refine ⟨fun g x => w b.tag g * b.amp * contact b.lo b.hi 0 (t*x), fun c => ?_⟩
    dsimp only
    rw [delta_contact _ _ (mul_nonneg ht c.pos.le) (mul_le_mul_of_nonneg_left c.ordered ht)]
    ring

theorem Same.clipped (h : Same U V) (r : ℝ) (w : G → G → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (l a : ℝ) :
    Respects U V (fun b c => r * (w b.tag c.tag * (b.amp * c.amp)) *
      contact (max b.lo (t*c.lo)) (min b.hi (t*c.hi)) l a) := by
  constructor
  · intro c
    apply h.apply (k := fun b => r * (w b.tag c.tag * (b.amp * c.amp)) *
      contact (max b.lo (t*c.lo)) (min b.hi (t*c.hi)) l a)
    refine ⟨fun g x => r * w g c.tag * c.amp *
      contact (max (t*c.lo) l) (min (t*c.hi) a) 0 x, fun b => ?_⟩
    dsimp only
    rw [clip_left,delta_contact _ _ b.pos.le b.ordered]
    ring
  · intro b
    apply h.apply (k := fun c => r * (w b.tag c.tag * (b.amp * c.amp)) *
      contact (max b.lo (t*c.lo)) (min b.hi (t*c.hi)) l a)
    refine ⟨fun g x => r * w b.tag g * b.amp *
      contact (max b.lo l) (min b.hi a) 0 (t*x), fun c => ?_⟩
    dsimp only
    rw [clip_right,delta_contact _ _ (mul_nonneg ht c.pos.le)
      (mul_le_mul_of_nonneg_left c.ordered ht)]
    ring

variable [Group G]

theorem Same.power (h : Same U V) (p T : ℕ) (φ : G) :
    Family.atPower U p T φ = Family.atPower V p T φ := by
  let w (j : ℕ) (g k : G) : ℝ := if φ^j = g*k⁻¹ then Real.log p else 0
  have he := (Respects.sum (Icc 1 T) (fun j (b c : Band G) =>
      w j b.tag c.tag * (b.amp * c.amp) *
        contact b.lo b.hi ((p:ℝ)^j*c.lo) ((p:ℝ)^j*c.hi))
    (fun j _ => h.contact_pair (w j) (pow_nonneg (Nat.cast_nonneg p) j))).total
  simpa only [Family.atPower,w,ite_mul,zero_mul] using he

variable [Fintype G]

theorem Same.cost (h : Same U V) (sh : G → ℕ → ℝ) (K : ℕ) :
    Family.cost sh K U U 1 = Family.cost sh K V V 1 := by
  let T := max (Family.capIndex U) (Family.capIndex V)
  rw [Family.decompose sh K U (show Family.capIndex U ≤ T from le_max_left ..),
    Family.decompose sh K V (show Family.capIndex V ≤ T from le_max_right ..)]
  simp_rw [h.power]

theorem Same.residual (h : Same U V) (sh : G → ℕ → ℝ) (K : ℕ) :
    Family.residual sh K U = Family.residual sh K V := by
  unfold Family.residual
  rw [h.cost,h.width,h.depth]

end Contacts

section Layers

variable {p : Nat.Primes} {C : ℝ}

theorem Same.term (h : Same U V) (q : Layers p G C) (j : ℕ) :
    Respects U V (q.term j) := by
  unfold Layers.term Region.part
  exact Respects.sum univ (fun s : Fin q.count => fun b c =>
      OAI.NumberTheory.Beal.Jets.Mesh.partWeight j * (q.Q s j b.tag c.tag * (b.amp*c.amp)) *
        contact (max b.lo (factor p j*c.lo)) (min b.hi (factor p j*c.hi))
          (Region.edge p q.start s.val) (Region.edge p q.start (s.val+1)))
    (fun s _ => h.clipped _ _ (factor_pos p j).le _ _)

private theorem pair_sum {α : Type} [Fintype α] (s : Site G) (x : ℝ) (u v : α → Band G) :
    ∑ i, s.pair x (u i) (v i) = ∑' j, ∑ i, s.entry x j (u i) (v i) :=
  (Summable.tsum_finsetSum (s := univ) (f := fun i j => s.entry x j (u i) (v i))
    (fun i _ => s.summable x (u i) (v i))).symm

theorem Same.layers (h : Same U V) (Q : ℝ → Layers p G C) (hc : 0 ≤ C) (x : ℝ) :
    Respects U V ((Layers.site Q hc).pair x) := by
  let s := Layers.site Q hc
  constructor
  · intro b
    rw [pair_sum s x U (fun _ => b),pair_sum s x V (fun _ => b)]
    exact tsum_congr fun j => (h.term (Q x) j).left b
  · intro b
    rw [pair_sum s x (fun _ => b) U,pair_sum s x (fun _ => b) V]
    exact tsum_congr fun j => (h.term (Q x) j).right b

end Layers

section Actual
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
variable {u : ι → Band Gal(E/ℚ)} {v : κ → Band Gal(E/ℚ)}

theorem Same.finitePart (h : Same u v) (A : FormData E) :
    A.finitePart u = A.finitePart v :=
  h.residual _ A.cutoff

variable (L : ∀ p : Nat.Primes, ℝ → LatticeData p)
variable (R : ∀ w : FinPlace E, Prism w.resPrime E)
variable (A : FormData E) (p : ℕ) (x : ℝ)

theorem Same.raw (h : Same u v) (w : FinPlace E) (P : Prism w.resPrime E)
    (D : ℝ → LatticeData w.resPrime) :
    (LatticeData.raw w P D).linear.bill x u = (LatticeData.raw w P D).linear.bill x v := by
  let hb := (Prism.uniform_bound w.resPrime E).choose_spec
  rw [LatticeData.raw,Layers.linear]
  exact (h.layers (LatticeData.kernels w P D hb) hb.1 x).total

theorem Same.remainder (h : Same u v) {n : ℕ} (z : Fin n → FinPlace E) (a : Fin n → ℝ) :
    (LatticeData.ledger L R z a A).rem x u = (LatticeData.ledger L R z a A).rem x v := by
  unfold Reading.rem Site.late LatticeData.ledger
  refine sum_congr rfl fun i _ => ?_
  rw [Site.times_bill,Site.times_bill,h.raw]

theorem Same.ledger_J (h : Same u v) {n : ℕ} (z : Fin n → FinPlace E) (a : Fin n → ℝ) :
    (LatticeData.ledger L R z a A).J x u = (LatticeData.ledger L R z a A).J x v :=
  congrArg₂ (· + ·) (h.finitePart A) (h.remainder L R A x z a)

/-- 两个实振幅分片在真实账本上给出同一个 J。无需网格覆盖或不交条件。 -/
theorem Same.book_J (h : Same u v) :
    (Book.data L R A p).J x u = (Book.data L R A p).J x v := by
  unfold Book.data
  exact h.ledger_J L R A x _ _

/-- balance 只用于 J 已经对齐的账本。 -/
theorem Same.W_of_J (h : Same u v) (B : Reading E) (hj : B.J x u = B.J x v) :
    B.W x u = B.W x v := by
  have he := B.balance x u
  unfold Reading.gamma at he
  rw [h.gamma,h.sqMass_eq,hj] at he
  exact add_left_cancel (he.trans (B.balance x v).symm)

theorem Same.book_W (h : Same u v) :
    (Book.data L R A p).W x u = (Book.data L R A p).W x v :=
  h.W_of_J x _ (h.book_J L R A p x)

section Integer
variable [LinearOrder Gal(E/ℚ)]

/-- 对照整数槽。两个索引类型及逐项阶数均可以不同。 -/
theorem Same.averaged (h : Same u v) (w : FinPlace E) (P : Prism w.resPrime E)
    (B : LatticeData w.resPrime) (a : ι → ℕ) (b : κ → ℕ)
    (hu : B.covers u) (hv : B.covers v)
    (ha : ∀ i, (u i).amp = a i) (hb : ∀ j, (v j).amp = b j) :
    LatticeData.averaged w P B u a = LatticeData.averaged w P B v b := by
  let D := fun _ : ℝ => B
  exact (LatticeData.raw_bill w P u a D 0 hu ha).symm.trans
    ((h.raw 0 w P D).trans (LatticeData.raw_bill w P v b D 0 hv hb))

theorem Same.amount (h : Same u v) (a : ι → ℕ) (b : κ → ℕ)
    (hu : ∀ q, (L q x).covers u) (hv : ∀ q, (L q x).covers v)
    (ha : ∀ i, (u i).amp = a i) (hb : ∀ j, (v j).amp = b j) :
    LatticeData.amount L R x u a = LatticeData.amount L R x v b := by
  funext w
  exact h.averaged w (R w) (L w.resPrime x) a b (hu _) (hv _) ha hb

theorem Same.total (h : Same u v) (H : Finset ℕ) (a : ι → ℕ) (b : κ → ℕ)
    (hu : ∀ q, (L q x).covers u) (hv : ∀ q, (L q x).covers v)
    (ha : ∀ i, (u i).amp = a i) (hb : ∀ j, (v j).amp = b j) :
    Book.total H (LatticeData.amount L R x u a) =
      Book.total H (LatticeData.amount L R x v b) :=
  congrArg (Book.total H) (h.amount L R x a b hu hv ha hb)

/-- 两张表甚至可以用不同的截断；均只需覆盖各自的 capIndex。 -/
theorem Same.realize (h : Same u v) (a : ι → ℕ) (b : κ → ℕ)
    (hu : ∀ q, (L q x).covers u) (hv : ∀ q, (L q x).covers v)
    (ha : ∀ i, (u i).amp = a i) (hb : ∀ j, (v j).amp = b j)
    {T S : ℕ} (ht : Family.capIndex u ≤ T) (hs : Family.capIndex v ≤ S)
    (hd : ∀ q : ℕ, q.Prime → A.cutoff < q → ¬ (q:ℤ) ∣ discr E) :
    Book.total (Book.run A.cutoff p T) (LatticeData.amount L R x u a) =
      (Book.data L R A p).J x v + Family.width v * Family.depth v / Fintype.card Gal(E/ℚ) ∧
    Book.total (Book.run A.cutoff p T) (LatticeData.amount L R x u a) =
      Book.total (Book.run A.cutoff p S) (LatticeData.amount L R x v b) := by
  rw [Book.realize L R A p x u a ha hu ht hd, Book.realize L R A p x v b hb hv hs hd,
    h.book_J L R A p x,h.width,h.depth]
  exact ⟨rfl,rfl⟩

end Integer

open Goldbach.Arithmetic.Mixer (recorded)

theorem recorded_eq (a : ι → ℕ) (b : κ → ℕ)
    (h : Same (Family.withOrders u a) (Family.withOrders v b)) :
    recorded (Book.data L R A p) x u a = recorded (Book.data L R A p) x v b := by
  unfold recorded
  rw [h.book_J L R A p x,h.width,h.depth]

end Actual

section Fixed

open Goldbach.Carry.Cyc.Fiber
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (p : Nat.Primes) (D : RealBook.Schedule) (x : ℝ)
variable {u : ι → Band Gal(E/ℚ)} {v : κ → Band Gal(E/ℚ)}

theorem Same.account_J (h : Same u v) :
    (Lens.account F E M p D).J x u = (Lens.account F E M p D).J x v := by
  exact h.book_J D (Lens.family E) (RealBook.mainData F E M
    (Goldbach.Carry.Cyc.Fiber.Assembly.places E) (Lens.bound E p)) p.val x

theorem Same.account_W (h : Same u v) :
    (Lens.account F E M p D).W x u = (Lens.account F E M p D).W x v :=
  h.W_of_J x _ (h.account_J F E M p D x)

end Fixed
end Goldbach.Cubic.Period.Refine
end
end FileRieszLensRefine
