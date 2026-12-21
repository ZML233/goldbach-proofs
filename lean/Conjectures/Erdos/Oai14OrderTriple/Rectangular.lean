import Conjectures.Erdos.Oai14OrderTriple.Matrices
import Conjectures.Erdos.Oai14Beal.BosePart03
import Conjectures.Erdos.Oai14Beal.CalibrationPart03
import Conjectures.Erdos.Oai14Beal.ConePart03
import Conjectures.Erdos.Oai14Beal.GaussPart02
import Conjectures.Erdos.Oai14Beal.JetBoundsPart04
import Conjectures.Erdos.Oai14Beal.PowerPricePart01
import Conjectures.Erdos.Oai14Beal.ProfilePart04
import Conjectures.Erdos.Oai14Beal.SensorPart02
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Positive.Ring
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Matrix.LDL
import Mathlib.Data.Fintype.BigOperators

/-
SPDX-License-Identifier: Apache-2.0
A finite subdivision of a base interval by an arbitrary finite family of endpoints.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open Real Finset Filter NumberField
open scoped BigOperators Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ} {p : Nat.Primes}
    {r t : ℝ} {D E B : Band} {S : Finset ℝ} {i : α}
def clear (S : Finset ℝ) (D : Band) :=
  ∀ t ∈ S, D.lo < t → D.hi ≤ t

def partition (S : Finset ℝ) (B : Band) : Finset Band :=
  let h : {D : Band | D ≤ B ∧ D.lo ∈ S ∧ D.hi ∈ S ∧ clear S D}.Finite := by
    have h₀ := ((finite_toSet S).prod (finite_toSet S)).preimage
      (show Function.Injective (fun D : Band => (D.lo,D.hi)) from
        fun _ _ e => Band.ext (congrArg Prod.fst e) (congrArg Prod.snd e)).injOn
    exact h₀.subset fun D h => ⟨h.2.1,h.2.2.1⟩
  h.toFinset

lemma mem_partition : D ∈ partition S B ↔ D ≤ B ∧ D.lo ∈ S ∧ D.hi ∈ S ∧ clear S D :=
  Set.Finite.mem_toFinset _

lemma partition_apart (hd : D ∈ partition S B) (he : E ∈ partition S B)
    (hr : r ∈ D) (hr' : r ∈ E) : D = E := by
  obtain ⟨_,hl,hh,hc⟩ := mem_partition.mp hd
  obtain ⟨_,hl',hh',hc'⟩ := mem_partition.mp he
  apply Band.ext
  · exact le_antisymm (le_of_not_gt (fun h => hr'.2.not_ge ((hc' _ hl h).trans hr.1)))
      (le_of_not_gt fun h => hr.2.not_ge ((hc _ hl' h).trans hr'.1))
  exact le_antisymm (hc _ hh' (hr.1.trans_lt hr'.2)) (hc' _ hh (hr'.1.trans_lt hr.2))

lemma refine_band (hc : clear S E) (hl : D.lo ∈ S) (hh : D.hi ∈ S)
    (he : r ∈ E) (hd : r ∈ D) : E ≤ D := by
  exact Band.le_iff.mpr ⟨le_of_not_gt fun h => he.2.not_ge ((hc _ hl h).trans hd.1),
    hc _ hh (he.1.trans_lt hd.2)⟩

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Identifying the unique atom through a point, and the prime translates of the base period.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open Real Finset Filter NumberField
open scoped BigOperators Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ} {p : Nat.Primes}
    {r t : ℝ} {D E B : Band} {S : Finset ℝ} {i : α}
lemma partition_cover (hl : B.lo ∈ S) (hh : B.hi ∈ S) (hr : r ∈ B) :
    ∃ D ∈ partition S B, r ∈ D := by
  let f := S.filter (· ≤ r)
  let g := S.filter (r < ·)
  have hf : B.lo ∈ f := mem_filter.mpr ⟨hl,hr.1⟩
  have hg : B.hi ∈ g := mem_filter.mpr ⟨hh,hr.2⟩
  have hf' : f.Nonempty := ⟨_,hf⟩
  have hg' : g.Nonempty := ⟨_,hg⟩
  have ha := mem_filter.mp (f.max'_mem hf')
  have hb := mem_filter.mp (g.min'_mem hg')
  have hx := f.le_max' B.lo hf
  have hy := g.min'_le B.hi hg
  let D : Band := ⟨f.max' hf',g.min' hg',B.pos.trans_le hx,ha.2.trans_lt hb.2⟩
  refine ⟨D,mem_partition.mpr ⟨Band.le_iff.mpr ⟨hx,hy⟩,ha.1,hb.1,fun u hu h => ?_⟩,ha.2,hb.2⟩
  refine g.min'_le u (mem_filter.mpr ⟨hu,lt_of_not_ge fun h' => ?_⟩)
  exact h.not_ge (f.le_max' u (mem_filter.mpr ⟨hu,h'⟩))

def factor (p : Nat.Primes) (m : ℕ) := (p.val:ℝ)^m

lemma positive (p : Nat.Primes) (m : ℕ) : 0 < factor p m :=
  pow_pos (one_pos.trans (prime_gt p)) m

def lift (p : Nat.Primes) (m : ℕ) (E : Band) := E.scale (factor p m) (positive _ _)
def fold (p : Nat.Primes) (m : ℕ) (E : Band) :=
  E.scale (factor p m)⁻¹ (inv_pos.mpr (positive _ _))

lemma mem_lift : r ∈ lift p n E ↔ r / factor p n ∈ E := Band.mem_scale ..
lemma mem_fold : r ∈ fold p n E ↔ factor p n * r ∈ E := by
  rw [fold,Band.mem_scale,div_inv_eq_mul,mul_comm]

lemma lift_le : lift p n E ≤ D ↔ E ≤ fold p n D := by
  constructor
  · exact fun h _ hr => mem_fold.mpr (h ((E.mul_mem_scale _ _).mpr hr))
  intro h r hr
  have ha := mem_fold.mp (h (mem_lift.mp hr))
  rwa [mul_div_cancel₀ _ (positive _ _).ne'] at ha

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
A bounded positive profile is covered once by a finite list of prime shifts.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open Real Finset Filter NumberField
open scoped BigOperators Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ} {p : Nat.Primes}
    {r t : ℝ} {D E B : Band} {S : Finset ℝ} {i : α}
lemma high_level (hb : Period p B) (n : ℕ) :
    (lift p n B).hi = factor p (n+1) * B.lo := by
  rw [lift,Band.hi_scale,hb,factor,factor,pow_succ,mul_assoc]

lemma no_overlap {m : ℕ} (hb : Period p B) (h : n < m) (hr : r ∈ lift p n B) :
    r ∉ lift p m B := by
  intro hr'
  have ht := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (prime_gt p).le (show n+1 ≤ m from h)) B.pos.le
  exact hr.2.not_ge ((high_level hb n).le.trans (ht.trans hr'.1))

lemma level_unique {m : ℕ} (hb : Period p B) (hr : r ∈ lift p n B) (hr' : r ∈ lift p m B) :
    n = m := by
  by_contra hn
  exact (lt_or_gt_of_ne hn).elim (fun h => no_overlap hb h hr hr') (fun h => no_overlap hb h hr' hr)

lemma level_cover (hb : Period p B) (hr : B.lo ≤ r) (he : r < factor p n * B.lo) :
    ∃ j : Fin n, r ∈ lift p j B := by
  induction n with
  | zero => simp [factor,hr.not_gt] at he
  | succ n ih =>
    by_cases ht : factor p n * B.lo ≤ r
    · exact ⟨Fin.last n,ht,he.trans_le (high_level hb n).ge⟩
    obtain ⟨j,hj⟩ := ih (lt_of_not_ge ht)
    exact ⟨j.castSucc,hj⟩

lemma enough_shifts (p : Nat.Primes) (B : Band) (f : α → Band) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, (f i).hi ≤ factor p n * B.lo := by
  have h : Tendsto (factor p) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (prime_gt p)
  have he : ∀ᶠ n in atTop, ∀ i, (f i).hi ≤ factor p n * B.lo := by
    refine eventually_all.mpr fun i => ?_
    exact (h.eventually (eventually_ge_atTop ((f i).hi/B.lo))).mono fun _ hn =>
      (div_le_iff₀ B.pos).mp hn
  exact ((eventually_gt_atTop (0:ℕ)).and he).exists

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
A finite subdivision on which every translated source profile is constant.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open Real Finset Filter NumberField
open scoped BigOperators Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ} {p : Nat.Primes}
    {r t : ℝ} {D E B : Band} {S : Finset ℝ} {i : α}
structure Mosaic (p : Nat.Primes) (f : α → Band) where
  n : ℕ
  pos : 0 < n
  base : Band
  period : Period p base
  starts (i : α) : base.lo ≤ (f i).lo
  stops (i : α) : (f i).hi ≤ factor p n * base.lo
  separate (i j : α) : i ≠ j → ∀ r ∈ f i, r ∉ f j
  pieces : Finset Band
  inner (E : Band) : E ∈ pieces → E ≤ base
  apart (E E' : Band) : E ∈ pieces → E' ∈ pieces → ∀ r ∈ E, r ∈ E' → E = E'
  cover (r : ℝ) : r ∈ base → ∃ E ∈ pieces, r ∈ E
  stable (E : Band) : E ∈ pieces → ∀ (m : Fin n) (i : α) (r : ℝ),
    r ∈ lift p m E → r ∈ f i → lift p m E ≤ f i

theorem mosaic (p : Nat.Primes) (f : α → Band) (h : 0 < t)
    (hs : ∀ i, t ≤ (f i).lo) (hd : ∀ i j, i ≠ j → ∀ r ∈ f i, r ∉ f j) :
    Nonempty (Mosaic p f) := by
  let B : Band := ⟨t,p.val*t,h,lt_mul_of_one_lt_left h (prime_gt p)⟩
  obtain ⟨n,hn,he⟩ := enough_shifts p B f
  let S := insert B.lo (insert B.hi ((univ : Finset (Fin n × α)).biUnion fun x =>
    {(fold p x.1 (f x.2)).lo,(fold p x.1 (f x.2)).hi}))
  have hl (m : Fin n) (i : α) : (fold p m (f i)).lo ∈ S ∧ (fold p m (f i)).hi ∈ S := by
    constructor <;> exact mem_insert_of_mem (mem_insert_of_mem
      (mem_biUnion.mpr ⟨(m,i),mem_univ _,by simp⟩))
  refine ⟨n,hn,B,rfl,hs,he,hd,partition S B,fun _ h => (mem_partition.mp h).1,
    fun _ _ h h' _ => partition_apart h h',fun _ => partition_cover (by simp [S]) (by simp [S]),
    fun E h m i r hr hf => lift_le.mpr ?_⟩
  exact refine_band (mem_partition.mp h).2.2.2 (hl m i).1 (hl m i).2 (mem_lift.mp hr)
    (mem_fold.mpr (by rwa [mul_div_cancel₀ _ (positive _ _).ne']))

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
A partition of each source cell and the set of its incident shifts.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open Real Finset Filter NumberField
open scoped BigOperators Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ} {p : Nat.Primes}
    {r t : ℝ} {D E B : Band} {S : Finset ℝ} {i : α}
variable {f : α → Band}
namespace Mosaic
variable (M : Mosaic p f)
abbrev Key := ↥M.pieces × Fin M.n
def cell (y : M.Key) := lift p y.2 y.1.val
def visits (i : α) := univ.filter (fun y : M.Key => M.cell y ≤ f i)
def atBase (E : ↥M.pieces) :=
  univ.filter fun z : Fin M.n × α => lift p z.1 E ≤ f z.2
abbrev Hits (E : ↥M.pieces) := ↥(M.atBase E)

omit [Fintype α] in
lemma mem_visits (y : M.Key) : y ∈ M.visits i ↔ M.cell y ≤ f i := by simp [visits]

lemma lies {E : ↥M.pieces} (z : M.Hits E) : lift p z.val.1 E ≤ f z.val.2 :=
  (mem_filter.mp z.property).2

lemma distinct (E : ↥M.pieces) : Function.Injective (fun z : M.Hits E => z.val.1) := by
  intro x y he
  change x.val.1 = y.val.1 at he
  have hx := M.lies x (Band.lo_mem _)
  have hy := M.lies y
  rw [← he] at hy
  exact Subtype.ext (Prod.ext he (by_contra fun h =>
    M.separate _ _ h _ hx (hy (Band.lo_mem _))))

omit [Fintype α]
lemma exclusive {x y : M.Key} (h : r ∈ M.cell x) (h' : r ∈ M.cell y) : x = y := by
  obtain ⟨E,a⟩ := x
  obtain ⟨F,b⟩ := y
  have he : a = b := Fin.ext (level_unique M.period
    (mem_lift.mpr (M.inner _ E.property (mem_lift.mp h)))
    (mem_lift.mpr (M.inner _ F.property (mem_lift.mp h'))))
  subst b
  have hh : E = F := Subtype.ext (M.apart _ _ E.property F.property _
    (mem_lift.mp h) (mem_lift.mp h'))
  rw [hh]

lemma find (hr : r ∈ f i) : ∃ y ∈ M.visits i, r ∈ M.cell y := by
  obtain ⟨m,hm⟩ := level_cover M.period ((M.starts i).trans hr.1) (hr.2.trans_le (M.stops i))
  obtain ⟨E,he,h⟩ := M.cover _ (mem_lift.mp hm)
  have ht : r ∈ lift p m E := mem_lift.mpr h
  exact ⟨(⟨E,he⟩,m),(M.mem_visits _).mpr (M.stable _ he m i _ ht hr),ht⟩

end Mosaic

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Both log lengths and reciprocal widths are sums over assigned atoms.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open Real Finset Filter NumberField
open scoped BigOperators Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ} {p : Nat.Primes}
    {r t : ℝ} {D E B : Band} {S : Finset ℝ} {i : α}
variable {f : α → Band}
namespace Mosaic
variable (M : Mosaic p f)
open MeasureTheory Profile
omit [Fintype α]
lemma value (i : α) (t s r : ℝ) : (f i).lid 0 t s r =
    ∑ k ∈ M.visits i, (M.cell k).lid 0 t s r := by
  by_cases hr : r ∈ f i
  · obtain ⟨y,hy,hu⟩ := M.find hr
    rw [sum_eq_single_of_mem y hy,(f i).lid_of_mem _ _ _ hr,(M.cell y).lid_of_mem _ _ _ hu]
    intro j _ hn
    exact (M.cell j).lid_of_notMem _ _ _ (fun h => hn (M.exclusive h hu))
  rw [(f i).lid_of_notMem _ _ _ hr]
  exact (sum_eq_zero fun k hk =>
    (M.cell k).lid_of_notMem _ _ _ fun h => hr ((M.mem_visits _).mp hk h)).symm

lemma recover (i : α) (t s : ℝ) (hh : ∀ r, 0 < r → 0 ≤ t + s/r) :
    (f i).len * t + s*(f i).width =
      ∑ y ∈ M.visits i, ((M.cell y).len * t + s*(M.cell y).width) := by
  have h (B : Band) : ∫ r, B.lid 0 t s r ∂logHaar = B.len*t + s*B.width := by
    simpa only [sub_zero] using B.integral_lid 0 t s (fun r hr => hh r (B.mem_pos hr))
  rw [← h (f i),show (fun r => (f i).lid 0 t s r) =
      (fun r => ∑ k ∈ M.visits i, (M.cell k).lid 0 t s r) from funext (M.value i t s)]
  rw [integral_finsetSum _ fun j _ => by simpa using ((M.cell j).window_lid 0 t s).logIntegrable]
  exact sum_congr rfl fun j _ => h _

lemma lengths (i : α) : ∑ y ∈ M.visits i, y.1.val.len = (f i).len := by
  simpa [cell,lift] using (M.recover i 1 0 (fun _ _ => by simp)).symm

lemma widths (i : α) : ∑ y ∈ M.visits i, y.1.val.width / factor p y.2 = (f i).width := by
  simpa [cell,lift] using (M.recover i 0 1 (fun _ hr => by rw [zero_add]; positivity)).symm

end Mosaic

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Changing the summation index from incident shifts to source intervals.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open Real Finset Filter NumberField
open scoped BigOperators Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ} {p : Nat.Primes}
    {r t : ℝ} {D E B : Band} {S : Finset ℝ} {i : α}
variable {f : α → Band}
namespace Mosaic
variable (M : Mosaic p f)
lemma reindex (u : ↥M.pieces → Fin M.n → α → ℝ) :
    ∑ E, ∑ z : M.Hits E, u E z.val.1 z.val.2 =
      ∑ i, ∑ y ∈ M.visits i, u y.1 y.2 i := by
  rw [show (∑ E, ∑ z : M.Hits E, u E z.val.1 z.val.2) =
      ∑ E, ∑ z ∈ M.atBase E, u E z.1 z.2 by
        apply sum_congr rfl
        intro E _
        rw [← sum_attach (M.atBase E),attach_eq_univ]]
  simp only [atBase,visits,sum_filter,Fintype.sum_prod_type]
  simp only [cell]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma every_length (a : α → ℝ) :
    ∑ E, ∑ z : M.Hits E, E.val.len * a z.val.2 = ∑ i, (f i).len * a i := by
  have h := M.reindex fun E _ i => E.val.len * a i
  simpa only [← sum_mul,M.lengths] using h

lemma every_width (a : α → ℝ) :
    ∑ E, ∑ z : M.Hits E, E.val.width / factor p z.val.1 * a z.val.2 =
      ∑ i, (f i).width * a i := by
  have h := M.reindex fun E j i => E.val.width / factor p j * a i
  simpa only [← sum_mul,M.widths] using h

end Mosaic

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Local order profiles, the physical slots in a base piece, and their scalar contact.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open Real Finset Filter NumberField
open scoped BigOperators Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ} {p : Nat.Primes}
    {r t : ℝ} {D E B : Band} {S : Finset ℝ} {i : α}
variable {f : α → Band} {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {P : Prism v.resPrime K}
open OAI.NumberTheory.Transcendence.Arith.Local
open scoped Topology Matrix
abbrev Orders (K α : Type) [Field K] [NumberField K] := α → Gal(K/ℚ) → ℕ

variable (f)
def breadth (a : Orders K α) := ∑ i, (f i).len * ∑ τ, (a i τ:ℝ)
def mass (a : Orders K α) := ∑ i, (f i).width * ∑ τ, (a i τ:ℝ)
variable {f}

namespace Mosaic
variable (M : Mosaic v.resPrime f)
abbrev Bundle (E : ↥M.pieces) := M.Hits E × Gal(K/ℚ)

def slot (E : ↥M.pieces) (y : M.Bundle E) : Jets.Slot v.resPrime K :=
  (y.1.val.1,emb v y.2)

def orders (E : ↥M.pieces) (a : Orders K α) (y : M.Bundle E) := a y.1.val.2 y.2

def fee (P : Prism v.resPrime K) (a : Orders K α) (E : ↥M.pieces) :=
  P.quadratic (M.slot E) (Prism.count (M.orders E a))

def contact (P : Prism v.resPrime K) (a : Orders K α) :=
  ∑ E, E.val.width * M.fee P a E

lemma slot_injective (E : ↥M.pieces) : Function.Injective (M.slot E) := by
  intro x y h
  exact Prod.ext (M.distinct E (Fin.ext (congrArg Prod.fst h))) (emb_inj v (congrArg Prod.snd h))

lemma orders_length (a : Orders K α) : (∑ E, E.val.len * ∑ y, (M.orders E a y:ℝ)) =
    breadth f a := by
  simp only [Fintype.sum_prod_type,orders,Finset.mul_sum]
  simpa only [breadth,Finset.mul_sum] using M.every_length fun i => ∑ τ, (a i τ:ℝ)

lemma orders_width (a : Orders K α) :
    (∑ E, E.val.width * ∑ y, ((M.orders E a y:ℝ) / factor v.resPrime (M.slot E y).1)) =
      mass f a := by
  rw [mass,← M.every_width]
  simp only [Fintype.sum_prod_type,slot,orders,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    by ring

end Mosaic

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
A common precision bound on all the scaled pieces of a period.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open Real Finset Filter NumberField
open scoped BigOperators Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ} {p : Nat.Primes}
    {r t : ℝ} {D E B : Band} {S : Finset ℝ} {i : α}
variable {f : α → Band} {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {P : Prism v.resPrime K}
open OAI.NumberTheory.Transcendence.Arith.Local
open scoped Topology Matrix
open ProbeCalculus.BProbe
namespace Mosaic
variable (M : Mosaic v.resPrime f) {a : Orders K α}
  {E' : ↥M.pieces} {c h d : ℝ} {b : Budget v.resPrime}
  {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
  (T : Frame L P b)
structure Room (a : Orders K α) (b : Budget v.resPrime) (c h : ℝ) : Prop where
  scale : 0 < c
  height : 0 ≤ h
  energy : c * M.base.hi * h ≤ b.energy
  shifts : M.n ≤ b.shifts
  order (i : α) (τ : Gal(K/ℚ)) : 2*a i τ ≤ b.n

variable {M} (hr : M.Room a b c h)

omit [Fintype α] in
lemma period_scale (M : Mosaic v.resPrime f) (hc : 0 < c) : Period v.resPrime (M.base.scale c hc) := by
  rw [Period,Band.hi_scale,Band.lo_scale,M.period]
  ring

include hr
omit [Fintype α]
lemma Room.base_flat : (Strip.rect b (M.base.scale c hr.scale) h).Flat
    (M.base.scale c hr.scale) h :=
  Strip.rect_flat hr.height hr.energy

lemma Room.below (E : ↥M.pieces) : E.val.scale c hr.scale ≤ M.base.scale c hr.scale := by
  intro r h
  exact (Band.mem_scale ..).mpr (M.inner _ E.property ((Band.mem_scale ..).mp h))

def Room.band (hr : M.Room a b c h) (E : ↥M.pieces) := E.val.scale c hr.scale
def Room.bar (hr : M.Room a b c h) (E : ↥M.pieces) := Strip.rect b (hr.band E) h

lemma Room.flat (E : ↥M.pieces) : (hr.bar E).Flat (hr.band E) h :=
  Strip.rect_flat hr.height ((mul_le_mul_of_nonneg_right
    (Band.le_iff.mp (hr.below E)).2 hr.height).trans hr.energy)

lemma Room.high (E : ↥M.pieces) (hd : d ≤ c * E.val.lo * h) :
    (hr.bar E).High (hr.band E) d := by
  refine ⟨(hr.flat E).onBand,fun r hr' => ?_⟩
  rw [(hr.flat E).of_mem hr']
  exact hd.trans (mul_le_mul_of_nonneg_right hr'.1 hr.height)

lemma Room.separated {E F : ↥M.pieces} (he : E ≠ F) : Disjoint (hr.bar E) (hr.bar F) := by
  refine (hr.flat E).onBand.disjoint (hr.flat F).onBand (Set.disjoint_left.mpr fun r h₁ h₂ => ?_)
  exact he (Subtype.ext (M.apart _ _ E.property F.property (r/c)
    ((Band.mem_scale ..).mp h₁) ((Band.mem_scale ..).mp h₂)))

end Mosaic

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
The combined probe lives on a single period, with additivity on the disjoint pieces.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open Real Finset Filter NumberField
open scoped BigOperators Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ} {p : Nat.Primes}
    {r t : ℝ} {D E B : Band} {S : Finset ℝ} {i : α}
variable {f : α → Band} {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {P : Prism v.resPrime K}
open OAI.NumberTheory.Transcendence.Arith.Local
open scoped Topology Matrix
open ProbeCalculus.BProbe
namespace Mosaic
variable (M : Mosaic v.resPrime f) {a : Orders K α}
  {E' : ↥M.pieces} {c h d : ℝ} {b : Budget v.resPrime}
  {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
  (T : Frame L P b)
variable {M} (hr : M.Room a b c h)
def Room.observe (hr : M.Room a b c h) (T : Frame L P b) (I : Sector) :=
  univ.sup fun E => T.mixed I univ (M.slot E) (M.orders E a) (hr.bar E)

lemma Room.visible : hr.observe T I ≤ T.F I (Strip.rect b (M.base.scale c hr.scale) h) :=
  Finset.sup_le fun E _ => (T.mixed_le I _ _ _ _).trans (T.F_mono _ <| (Strip.le_rect hr.height).mpr
    ⟨(hr.flat E).onBand.mono (hr.below E),(hr.flat E).ceil⟩)

lemma Room.stable : (hr.observe T I).Stable :=
  stable_finset_sup fun _ _ => T.stable_mixed I _ _ _ _

lemma Room.additive (x : P.R) : (T.C.star x (hr.observe T I)).cap =
    ∑ E, (T.C.star x (T.mixed I univ (M.slot E) (M.orders E a) (hr.bar E))).cap := by
  rw [observe,T.C.star_finset_sup]
  exact T.additive_split hr.bar _
    (fun E _ => (T.C.star_le (T.stable_mixed I univ (M.slot E) (M.orders E a) (hr.bar E)) x).trans (T.mixed_le I _ _ _ _))
    fun _ _ _ _ hn => hr.separated hn

lemma Room.cap_lit : ((hr.observe T I).pull T.lit).cap = (hr.observe T I).cap :=
  T.cap_lit ⟨_,M.period_scale hr.scale,hr.base_flat.onBand⟩ (hr.visible T)

end Mosaic

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
A scalar evaluation of uniform valuation shifts each contact cost by its local width.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open Real Finset Filter NumberField
open scoped BigOperators Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ} {p : Nat.Primes}
    {r t : ℝ} {D E B : Band} {S : Finset ℝ} {i : α}
variable {f : α → Band} {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {P : Prism v.resPrime K}
open OAI.NumberTheory.Transcendence.Arith.Local
open scoped Topology Matrix
open ProbeCalculus.BProbe
namespace Mosaic
variable (M : Mosaic v.resPrime f) {a : Orders K α}
  {E' : ↥M.pieces} {c h d : ℝ} {b : Budget v.resPrime}
  {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
  (T : Frame L P b)
def weighted (a : Orders K α) (E : ↥M.pieces) :=
  ∑ y, ((M.orders E a y:ℝ) / factor v.resPrime (M.slot E y).1)

def Fits (P : Prism v.resPrime K) (a : Orders K α) (c h d : ℝ) :=
  ∀ E, M.fee P a E + d * M.weighted a E ≤ c * E.val.lo * h

variable {M} (hr : M.Room a b c h)

lemma Room.atom (E : ↥M.pieces) (x : P.R) (hx : ∀ i, P.ev i x ≠ 0)
    (hv : ∀ i, P.w i x = d / factor v.resPrime i.1) (hf : M.Fits P a c h d) :
    (T.C.star x (T.mixed I univ (M.slot E) (M.orders E a) (hr.bar E))).cap =
    E.val.len * (∑ y, (M.orders E a y:ℝ)) * h -
      E.val.width * (M.fee P a E + d * M.weighted a E) / c := by
  let e := Fintype.equivFin (M.Bundle E)
  let _ := LinearOrder.lift' e e.injective
  have ht : P.toll univ (M.slot E) (M.orders E a) x = d * M.weighted a E := by
    rw [weighted,Finset.mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [hv,mul_div_assoc',mul_div_assoc',mul_comm]
  have hh := hr.high E (hf E)
  rw [← ht] at hh
  rw [T.cap_packet I (q:=M.orders E a) (s:=M.slot E) (fun y => le_trans y.1.val.1.isLt.le hr.shifts)
    (fun y => hr.order y.1.val.2 y.2) (M.slot_injective E) (fun _ => hx _) hh, ht,
    (hr.flat E).area,band,Band.len_scale,Band.width_scale,fee]
  congr 1
  · rw [← mul_assoc,mul_comm _ E.val.len]
  · exact div_mul_eq_mul_div .. 

end Mosaic

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Exact contact charge and the additional saving from a scalar with positive valuation.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open Real Finset Filter NumberField
open scoped BigOperators Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ} {p : Nat.Primes}
    {r t : ℝ} {D E B : Band} {S : Finset ℝ} {i : α}
variable {f : α → Band} {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {P : Prism v.resPrime K}
open OAI.NumberTheory.Transcendence.Arith.Local
open scoped Topology Matrix
open ProbeCalculus.BProbe
namespace Mosaic
variable (M : Mosaic v.resPrime f) {a : Orders K α}
  {E' : ↥M.pieces} {c h d : ℝ} {b : Budget v.resPrime}
  {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
  (T : Frame L P b)
variable {M} (hr : M.Room a b c h)
lemma Room.price (x : P.R) (hx : ∀ i, P.ev i x ≠ 0)
    (hv : ∀ i, P.w i x = d / factor v.resPrime i.1) (hf : M.Fits P a c h d) :
    (T.C.star x (hr.observe T I)).cap =
    breadth f a * h - (M.contact P a + d * mass f a) / c := by
  rw [hr.additive T,← M.orders_length,← M.orders_width,contact,
    Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_div,← Finset.sum_sub_distrib]
  refine sum_congr rfl fun E _ => ?_
  rw [hr.atom T E x hx hv hf,weighted,mul_add,mul_left_comm E.val.width d]

lemma Room.price_one (hf : M.Fits P a c h 0) :
    (hr.observe T I).cap = breadth f a * h - M.contact P a / c := by
  simpa only [T.C.star_one,zero_mul,add_zero] using
    hr.price T (I:=I) 1 (fun _ => by rw [map_one]; exact one_ne_zero)
      (fun _ => by simp [Prism.w]) hf

lemma Room.gain (x : P.R) (hx : ∀ i, P.ev i x ≠ 0)
    (hv : ∀ i, P.w i x = d / factor v.resPrime i.1) (hf : M.Fits P a c h d)
    (h0 : M.Fits P a c h 0) :
    (T.C.ker x (hr.observe T I)).cap = d * mass f a / c := by
  rw [T.C.cap_ker,Coeff.loss,hr.price T x hx hv hf,hr.price_one T h0,add_div]
  abel

end Mosaic

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
The part of a probe killed by a prime power descends to that prime power.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open Real Finset Filter NumberField
open scoped BigOperators Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ} {p : Nat.Primes}
    {r t : ℝ} {D E B : Band} {S : Finset ℝ} {i : α}
variable {f : α → Band} {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {P : Prism v.resPrime K}
open OAI.NumberTheory.Transcendence.Arith.Local
open scoped Topology Matrix
open ProbeCalculus.BProbe
namespace Mosaic
variable (M : Mosaic v.resPrime f) {a : Orders K α}
  {E' : ↥M.pieces} {c h d : ℝ} {b : Budget v.resPrime}
  {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
  (T : Frame L P b)
variable {M} (hr : M.Room a b c h)

lemma Room.down_pow {l : ℕ} (hl : l ≤ b.n) :
    let x := P.of (v.resPrime.val ^ l : ℕ)
    let O := hr.observe T I
    ∃ Q : BProbe L I (fun _ => ModO K (v.resPrime.val ^ l)),
    Q.Ceil h ∧ Q.pull (down (pow_dvd_pow v.resPrime.val hl)) ≤ O.pull T.lit ∧
    Q.cap = (T.C.ker x O).cap := by
  intro x O
  let m := v.resPrime.val ^ l
  let hd := pow_dvd_pow v.resPrime.val hl
  let J := T.C.ker x O
  have hJ := (T.C.ker_le x O).trans (hr.visible T)
  have hf := T.ceil_F I _ hr.base_flat.ceil
  have hk : (J.pull T.lit).pull (mulBy (m : 𝓞 K)) = ⊥ := by
    refine (T.lit_star (m : 𝓞 K) J).symm.trans ?_
    change (T.C.star x (T.C.ker x O)).pull T.lit = _
    rw [T.C.kill_ker,pull_bot]
  have hs := surj_down (K:=K) (u:=u) hd
  obtain ⟨Q,hQ,hc⟩ := exists_descend hr.height ((hf.of_le hJ).pull hr.height T.lit)
    _ hs _ hk (down_ker hd)
  refine ⟨Q,hc,hQ.le.trans (pull_mono _ (T.C.ker_le _ _)),?_⟩
  rw [← cap_pull _ Q hs,hQ,T.cap_lit ⟨_,M.period_scale hr.scale,hr.base_flat.onBand⟩ hJ]

end Mosaic

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Prefix information on any modulus divisible by the relevant prime power.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open Real Finset Filter NumberField
open scoped BigOperators Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ} {p : Nat.Primes}
    {r t : ℝ} {D E B : Band} {S : Finset ℝ} {i : α}
variable {f : α → Band} {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {P : Prism v.resPrime K}
open OAI.NumberTheory.Transcendence.Arith.Local
open scoped Topology Matrix
open ProbeCalculus.BProbe
namespace Mosaic
variable (M : Mosaic v.resPrime f) {a : Orders K α}
  {E' : ↥M.pieces} {c h d : ℝ} {b : Budget v.resPrime}
  {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
  (T : Frame L P b)
variable {M} (hr : M.Room a b c h)
lemma Room.descend {l m : ℕ} [NeZero m] (hl : l ≤ b.n) (hd : v.resPrime.val ^ l ∣ m)
    (hf : M.Fits P a c h (l * log v.resPrime.val)) (h0 : M.Fits P a c h 0) :
    ∃ Q : BProbe L I (fun _ => ModO K m), Q.Ceil h ∧
      Q.cap = (l * log v.resPrime.val) * mass f a / c ∧
    ∀ (W : World L) (x : W.Val (fun _ => 𝓞 K)), W.Typed I x → W.At 0 x →
      W.Has (hr.observe T I).raw (fun i w => T.lit i (modO _ (x i w))) →
      W.Has Q.raw (fun i w => modO m (x i w)) := by
  let p := v.resPrime
  let z := P.of (p.val^l : ℕ)
  have hx (i) : P.ev i z ≠ 0 := by
    unfold z
    rw [map_natCast,map_natCast]
    exact_mod_cast pow_ne_zero l p.prop.ne_zero
  have hv (i) : P.w i z = (l * log p.val) / factor p i.1 := by
    rw [Prism.w]
    unfold z
    rw [map_natCast,map_natCast,Nat.cast_pow,norm_pow,Real.log_pow,cp_norm_p,Real.log_inv,
      mul_neg,neg_neg]
    rfl
  obtain ⟨Q,hc,hq,hcap⟩ := hr.down_pow T (I:=I) hl
  refine ⟨Q.pull (down hd),hc.pull hr.height _,?_,?_⟩
  · rw [cap_pull _ _ (surj_down _),hcap]
    exact hr.gain T z hx hv hf h0
  intro W x ht ha ho
  have h' : W.Has ((hr.observe T I).pull T.lit).raw (fun i w => modO _ (x i w)) :=
    has_pull.mpr ⟨World.has_tap.mpr ⟨ht.map _,ha.map _⟩,ho⟩
  have hq' := has_pull.mp (h'.mono (raw_mono hq))
  refine has_pull.mpr ⟨World.has_tap.mpr ⟨ht.map _,ha.map _⟩,?_⟩
  simpa only [down_modO] using hq'.2
end Mosaic
end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform height bound for a target containing a scalar multiple of the whole module.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField Finset
open scoped Classical Matrix
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β] {m : ℕ}
    {s : κ → Slot p K} {t q : κ → ℕ} {U V : P.Space κ}
    {d e : ℝ} {x : P.R} {B : Matrix κ β P.R}
lemma Route.scalarSteps (h : P.Route s U q t d) (hs : ∀ i, (s i).1 ≤ m)
    (hz : P.relations s q ≤ V) (hx : ∀ i, P.ev (s i) x ≠ 0)
    (hv : ∀ v, x • v ∈ V) :
    P.Steps m V (V ⊔ P.relations s t)
      (P.scaleVal s (fun _ => x) q - P.scaleVal s (fun _ => x) t) := by
  induction h with
  | finish =>
    rw [sub_self]
    exact .start (sup_le le_rfl hz)
  | lower _ _ ih => exact ih
  | @add t i c d _ _ _ ih =>
    rw [scale_bump] at ih
    have he := ih.step (P.basisCol s t i) (s i) (hs i) x (hx i)
      (Submodule.mem_sup_right basisCol_drop) (Submodule.mem_sup_left (hv _))
      (V:=V ⊔ P.relations s t)
    rw [sub_add_eq_sub_sub,sub_add_cancel] at he
    refine he (sup_le (le_sup_left.trans le_sup_left) ?_)
    intro y hy
    obtain ⟨a,ha⟩ := hy i
    exact Submodule.mem_sup.mpr ⟨_,Submodule.mem_sup_right (residual hy ha),_,
      Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton _)),sub_add_cancel ..⟩

lemma scalar_bound (supply : P.Supply) (hs : ∀ i, (s i).1 ≤ m)
    (h : P.Stair m (P.relations s q) ⊤ U (∑ i, q i) d)
    (hx : ∀ i, P.ev (s i) x ≠ 0) (hv : ∀ v, x • v ∈ U) :
    d ≤ P.scaleVal s (fun _ => x) q := by
  have he := Route.scalarSteps (Route.empty P s U (t:=0) (q:=q) (fun _ => Nat.zero_le _))
    hs h.contain.1 hx hv
  apply supply.compare hs h
  simpa only [rel_zero,sup_top_eq,scaleVal,Pi.zero_apply,Nat.cast_zero,zero_mul,sum_const_zero,
    sub_zero] using he

end OAI.NumberTheory.Beal.Jets.Prism
end

/-
SPDX-License-Identifier: Apache-2.0
Rescaling an entire leading block by one common scalar.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField Finset
open scoped Classical Matrix
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β] {m : ℕ}
    {s : κ → Slot p K} {t q : κ → ℕ} {U V : P.Space κ}
    {d e : ℝ} {x : P.R} {B : Matrix κ β P.R}
omit [Fintype κ] in
lemma Full.smul (h : P.Full s B) (hx : ∀ i, P.ev (s i) x ≠ 0) :
    P.Full s (x • B) := by
  intro i
  obtain ⟨y,hy,hk⟩ := h i
  refine ⟨y,?_,fun k e hn => ?_⟩
  · rw [Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,map_mul]
    exact mul_ne_zero (hx i) hy
  rw [Matrix.smul_mulVec,Pi.smul_apply,hk k e hn,smul_zero]

omit [Fintype κ] in
lemma smul_range {w : κ → P.R} (hw : w ∈ P.relations s q ⊔ B.mulVecLin.range) (x : P.R) :
    x • w ∈ P.relations s q ⊔ (x • B).mulVecLin.range := by
  obtain ⟨z,hz,_,⟨u,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hw
  rw [smul_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _ hz))
    (Submodule.mem_sup_right ⟨u, Matrix.smul_mulVec ..⟩)

lemma Route.smul (h : P.Route s B.mulVecLin.range q 0 d)
    (hx : ∀ i, P.ev (s i) x ≠ 0) :
    P.Route s (x • B).mulVecLin.range q 0 (d + P.scaleVal s (fun _ => x) q) := by
  have hh : P.Scaled s B.mulVecLin.range (x • B).mulVecLin.range 0 (fun _ => x) := by
    rintro _ ⟨u,rfl⟩ _
    exact ⟨B *ᵥ u,⟨u,rfl⟩,fun k => by
      change ((x • B) *ᵥ u) k = _
      rw [Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul]⟩
  simpa [scaleVal] using h.rescale hx hh

end OAI.NumberTheory.Beal.Jets.Prism
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform threshold and saturation for a scaled block, independent of the precision of the frame.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField Finset
open scoped Classical Matrix
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β] {m : ℕ}
    {s : κ → Slot p K} {t q : κ → ℕ} {U V : P.Space κ}
    {d e : ℝ} {x : P.R} {B : Matrix κ β P.R}
abbrev Rows (P : Prism p K) (s : κ → Slot p K) (q : κ → ℕ) (B : Matrix κ β P.R) :=
  P.relations s q ⊔ B.mulVecLin.range

def ceiling (P : Prism p K) (s : κ → Slot p K) (q : κ → ℕ) (x : P.R) (e : ℝ) :=
  ∑ i, (q i : ℝ) * (P.w (s i) x + e)

structure Priced (P : Prism p K) (m : ℕ) (s : κ → Slot p K) (q : κ → ℕ)
    (B : Matrix κ β P.R) (d e : ℝ) : Prop where
  shifts : ∀ i, (s i).1 ≤ m
  full : P.Full s B
  route : P.Route s B.mulVecLin.range q 0 d
  stair : P.Stair m (P.relations s q) ⊤ (P.Rows s q B) (∑ i,q i) e

lemma price (hs : ∀ i, (s i).1 ≤ m) (hf : P.Full s B)
    (hr : P.Route s B.mulVecLin.range q 0 d) : ∃ e, P.Priced m s q B d e := by
  obtain ⟨e,_,he⟩ := hr.matrix hs hf
  exact ⟨e,hs,hf,hr,he⟩

lemma Priced.smul (h : P.Priced m s q B d e) (supply : P.Supply)
    (hx : ∀ i, P.ev (s i) x ≠ 0) :
    ∃ e' ≤ P.ceiling s q x e, P.Priced m s q (x • B)
      (d + P.scaleVal s (fun _ => x) q) e' := by
  obtain ⟨e',h'⟩ := price h.shifts (h.full.smul hx) (h.route.smul hx)
  obtain ⟨y,_,hy,hw,hv⟩ := h.stair.sat
  have hn (i) : P.ev (s i) (x*y) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (hx i) (hy _)
  have hb := scalar_bound supply h.shifts h'.stair hn
    (fun v => by rw [mul_smul]; exact smul_range (hv v Submodule.mem_top) x)
  refine ⟨e',hb.trans_eq ?_,h'⟩
  exact sum_congr rfl fun i _ => by rw [P.w_mul (hx i) (hy _),hw]

end OAI.NumberTheory.Beal.Jets.Prism
end

/-
SPDX-License-Identifier: Apache-2.0
Upper bound for a scaled leading block in the presence of earlier taps.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band}

open Prism
lemma scaled_cap {m : ℕ} {d e : ℝ} {B : Matrix κ β P.R} (hm : m ≤ b.shifts)
    (h : P.Priced m s q B d e) (hq : ∀ i, 2*q i ≤ b.n)
    (hP : P.Supply) (hc : P.Comparable) (x : P.R) (hx : ∀ i, P.ev (s i) x ≠ 0)
    (hg : g.High D (P.ceiling s q x e))
    (A : α → κ → P.R) (hA : ∀ j, A j ∈ B.mulVecLin.range ∨ P.Accepts e (A j)) :
    ((T.jets I s q g).pull (T.C.array (fun j => x • A j))).cap ≤
      (∑ i, (q i : ℝ))*g.area - D.width*(d + P.scaleVal s (fun _ => x) q) := by
  obtain ⟨e',he,h'⟩ := h.smul hP hx
  have hh : g.High D e' := ⟨hg.1,fun r hr => he.trans (hg.2 r hr)⟩
  have ha (j) : x • A j ∈ P.Rows s q (x • B) :=
    smul_range ((hA j).elim Submodule.mem_sup_right (h.stair.accept hc)) x
  obtain ⟨e'',hd',hh'⟩ := h'.route.matrix h'.shifts h'.full
  rw [hP.unique h'.shifts hh' h'.stair] at hd'
  exact (T.target_bound I (fun i => (h.shifts i).trans hm) hq (h'.stair.raise hm) hh _ ha).trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hd' D.width_pos.le) _)

end Frame

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
Slotwise rectangular row maps with invertible restrictions to each level of the filtration.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField Finset
open scoped Classical Matrix
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β] {m : ℕ}
    {s : κ → Slot p K} {t q : κ → ℕ} {U V : P.Space κ}
    {d e : ℝ} {x : P.R} {B : Matrix κ β P.R}
abbrev Belt {δ : Type} (w : δ → ℕ) (l : ℕ) := {i : δ // l < w i}

def cutMatrix {R : Type} {w : β → ℕ} {u : α → ℕ} {l : ℕ}
    (J : Matrix β α R) (f : Belt w l ≃ Belt u l) : Matrix (Belt w l) (Belt w l) R :=
  J.submatrix Subtype.val (fun i => (f i).val)

def relabel (s : κ → Slot p K) (δ : Type) : δ × κ → Slot p K := fun i => s i.2
def along (b : κ → β → ℕ) (i : β × κ) := b i.2 i.1

def bySlot (J : κ → Matrix β α P.R) : Matrix (β × κ) (α × κ) P.R :=
  Matrix.of fun i j => if i.2 = j.2 then J i.2 i.1 j.1 else 0

structure Wiring (P : Prism p K) (s : κ → Slot p K) (b : κ → β → ℕ)
    (u : κ → α → ℕ) (J : κ → Matrix β α P.R) where
  order (k i j) : J k i j ≠ 0 → b k i ≤ u k j
  label (k l) : Belt (b k) l ≃ Belt (u k) l
  unit (k l) : P.ev (s k) (cutMatrix (J k) (label k l)).det ≠ 0

variable {b : κ → β → ℕ} {u : κ → α → ℕ} {J : κ → Matrix β α P.R}
    (h : P.Wiring s b u J)
def Wiring.fee (h : P.Wiring s b u J) (k : κ) (l : ℕ) :=
  P.w (s k) (cutMatrix (J k) (h.label k l)).det

def Wiring.charge (h : P.Wiring s b u J) (n : ℕ) :=
  ∑ k, ∑ l ∈ range n, h.fee k l

omit [Fintype κ] [Fintype α] [Fintype β] in
lemma bySlot_entry (J : κ → Matrix β α P.R) (i : β) (k : κ) (j : α) (l : κ) :
    bySlot (P:=P) J (i,k) (j,l) = if k=l then J k i j else 0 := rfl

end OAI.NumberTheory.Beal.Jets.Prism
end

/-
SPDX-License-Identifier: Apache-2.0
A rectangular change preserving every level preserves the sum of all jet orders.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField Finset
open scoped Classical Matrix
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β] {m : ℕ}
    {s : κ → Slot p K} {t q : κ → ℕ} {U V : P.Space κ}
    {d e : ℝ} {x : P.R} {B : Matrix κ β P.R}
variable {b : κ → β → ℕ} {u : κ → α → ℕ} {J : κ → Matrix β α P.R}
    (h : P.Wiring s b u J) {Z : P.Space (β × κ)} {n l : ℕ} {k : κ}
lemma belt_total (w : α → ℕ) (hn : ∀ i, w i ≤ n) :
    (∑ l ∈ range n, Fintype.card (Belt w l)) = ∑ i, w i := by
  have hh (l) : Fintype.card (Belt w l) = ∑ i, if l < w i then 1 else 0 := by
    rw [Fintype.card_subtype,Finset.card_filter]
  simp_rw [hh]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_filter]
  have he : (range n).filter (fun l => l < w i) = range (w i) := by
    ext k
    simp only [mem_filter,mem_range,and_iff_right_iff_imp]
    exact fun h' => h'.trans_le (hn i)
  rw [he,card_range]

lemma belt_mass (w : β → ℕ) (u : α → ℕ)
    (f : ∀ l, Belt w l ≃ Belt u l) :
    (∑ i, w i) = ∑ i, u i := by
  let n := max (univ.sup w) (univ.sup u)
  rw [← belt_total w (n:=n) (fun i => (Finset.le_sup (f:=w) (mem_univ i)).trans (le_max_left ..)),
    ← belt_total u (n:=n) (fun i => (Finset.le_sup (f:=u) (mem_univ i)).trans (le_max_right ..))]
  exact sum_congr rfl fun l _ => Fintype.card_congr (f l)

include h in
lemma Wiring.size : (∑ i,(along b i : ℝ)) = ∑ i,(along u i : ℝ) := by
  rw [← Nat.cast_sum,← Nat.cast_sum,Fintype.sum_prod_type,Fintype.sum_prod_type,
    Finset.sum_comm,Finset.sum_comm (s:=@univ α _)]
  congr 1
  exact sum_congr rfl fun k _ => belt_mass _ _ (h.label k)

end OAI.NumberTheory.Beal.Jets.Prism
end

/-
SPDX-License-Identifier: Apache-2.0
Generate the level columns from the global map and the inactive jet relations.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField Finset
open scoped Classical Matrix
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β] {m : ℕ}
    {s : κ → Slot p K} {t q : κ → ℕ} {U V : P.Space κ}
    {d e : ℝ} {x : P.R} {B : Matrix κ β P.R}
variable {b : κ → β → ℕ} {u : κ → α → ℕ} {J : κ → Matrix β α P.R}
    (h : P.Wiring s b u J) {Z : P.Space (β × κ)} {n l : ℕ} {k : κ}
omit [Fintype κ] [Fintype α] in
lemma bySlot_col (J : κ → Matrix β α P.R) (k : κ) (l : ℕ) (j : α) :
    (∑ i, J k i j • (Pi.single (i,k) (P.eta (s k)^l) : β × κ → P.R)) =
      (P.eta (s k)^l) • (bySlot (P:=P) J).col (j,k) := by
  ext ⟨i,t⟩
  rw [Finset.sum_apply,Pi.smul_apply,Matrix.col_apply,bySlot_entry]
  by_cases he : t = k
  · subst t
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [mul_comm]
    intro j _ hj
    simp [Pi.single_eq_of_ne (show (i,k) ≠ (j,k) by simp [Ne.symm hj])]
  rw [ite_eq_right he,smul_zero]
  exact sum_eq_zero fun j _ => by
    simp [Pi.single_eq_of_ne (show (i,t) ≠ (j,k) by simp [he])]

lemma Wiring.one (hz : P.relations (relabel s β) (along b) ≤ Z)
    (hu : (bySlot (P:=P) J).mulVecLin.range ≤ Z) (j : Belt (b k) l) :
    (∑ i : Belt (b k) l, cutMatrix (J k) (h.label k l) i j •
      (Pi.single (i.val,k) (P.eta (s k)^l) : β × κ → P.R)) ∈ Z := by
  let a := (h.label k l j).val
  let f (i : β) := J k i a • (Pi.single (i,k) (P.eta (s k)^l) : β × κ → P.R)
  have hc : ∑ i, f i ∈ Z := by
    rw [show (∑ i, f i) = _ from bySlot_col J k l a (s:=s) (P:=P)]
    exact Z.smul_mem _ (hu ⟨_,Matrix.mulVec_single_one _ _⟩)
  let w (i) := l < b k i
  have ht : (∑ i : {i // ¬ w i}, f i.val) ∈ Z := by
    refine Z.sum_mem fun i _ => Z.smul_mem _ (hz ?_)
    intro x
    by_cases he : x = (i.val,k)
    · subst x
      rw [Pi.single_eq_same]
      exact pow_dvd_pow _ (le_of_not_gt i.property)
    rw [Pi.single_eq_of_ne he]
    exact dvd_zero _
  rw [← Fintype.sum_subtype_add_sum_subtype w f] at hc
  exact (Z.add_mem_iff_left ht).mp hc

end OAI.NumberTheory.Beal.Jets.Prism
end

/-
SPDX-License-Identifier: Apache-2.0
Filtration gives containment after pulling the new independent jets to the older row space.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band}

open Prism
lemma pull_slot {n : κ → β → ℕ} {w : κ → α → ℕ} {J : κ → Matrix β α P.R}
    (h : P.Wiring s n w J) (hq : ∀ i, 2*along w i ≤ b.n) (g : Strip b) :
    (T.jets I (relabel s β) (along n) g).pull (T.C.array (bySlot (P:=P) J).col) ≤
      T.jets I (relabel s α) (along w) g := by
  refine T.C.array_le _ _ _ fun j => ?_
  rw [jets,Coeff.product_col]
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨i,k⟩ := i
  obtain ⟨j,l⟩ := j
  rw [Matrix.col_apply,bySlot_entry]
  by_cases he : k = l
  · subst l
    rw [ite_eq_left rfl]
    by_cases hj : J k i j = 0
    · rw [hj,Coeff.star_zero]; exact bot_le
    refine (T.C.star_le (T.stable_jet I _ _ _) _).trans ?_
    exact T.jet_incr I _ (h.order k i j hj)
      (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) (hq (j,k))) g
  rw [ite_eq_right he,Coeff.star_zero]
  exact bot_le

end Frame

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
Cost of a single positive level and iterative descent along one slot.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField Finset
open scoped Classical Matrix
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β] {m : ℕ}
    {s : κ → Slot p K} {t q : κ → ℕ} {U V : P.Space κ}
    {d e : ℝ} {x : P.R} {B : Matrix κ β P.R}
variable {b : κ → β → ℕ} {u : κ → α → ℕ} {J : κ → Matrix β α P.R}
    (h : P.Wiring s b u J) {Z : P.Space (β × κ)} {n l : ℕ} {k : κ}
lemma Wiring.step (hs : (s k).1 ≤ m)
    (hz : P.relations (relabel s β) (along b) ≤ Z) (hu : (bySlot (P:=P) J).mulVecLin.range ≤ Z)
    (hk : ∀ i, Pi.single (i,k) (P.eta (s k)^(l+1)) ∈ Z) :
    ∃ V ≥ Z, P.Steps m Z V (h.fee k l) ∧
      ∀ i, Pi.single (i,k) (P.eta (s k)^l) ∈ V := by
  let v (i : Belt (b k) l) := (Pi.single (i.val,k) (P.eta (s k)^l) : β × κ → P.R)
  have hn (i) : P.eta (s k) • v i ∈ Z := by
    unfold v; rw [← Pi.single_smul,smul_eq_mul,← pow_succ']
    exact hk i.val
  refine ⟨_,le_sup_left,steps_matrix hs v _ (h.unit k l) hn (h.one hz hu),fun i => ?_⟩
  by_cases hl : l < b k i
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨i,hl⟩,rfl⟩)
  refine Submodule.mem_sup_left (hz ?_)
  intro j
  by_cases he : j = (i,k)
  · subst j; rw [Pi.single_eq_same]; exact pow_dvd_pow _ (le_of_not_gt hl)
  rw [Pi.single_eq_of_ne he]; exact dvd_zero _

lemma Wiring.descent (hs : (s k).1 ≤ m)
    (hz : P.relations (relabel s β) (along b) ≤ Z) (hu : (bySlot (P:=P) J).mulVecLin.range ≤ Z)
    (hk : ∀ i, Pi.single (i,k) (P.eta (s k)^n) ∈ Z) :
    ∃ V ≥ Z, P.Steps m Z V (∑ l ∈ range n, h.fee k l) ∧
      ∀ i, Pi.single (i,k) (1:P.R) ∈ V := by
  induction n generalizing Z with
  | zero => rw [range_zero,sum_empty]; exact ⟨Z,le_rfl,.start le_rfl,by simpa using hk⟩
  | succ n ih =>
    obtain ⟨V,hV,hv,hk'⟩ := h.step hs hz hu hk
    obtain ⟨W,hW,hw,hw'⟩ := ih (hz.trans hV) (hu.trans hV) hk'
    rw [sum_range_succ,add_comm]
    exact ⟨W,hV.trans hW,hv.comp hw,hw'⟩

end OAI.NumberTheory.Beal.Jets.Prism
end

/-
SPDX-License-Identifier: Apache-2.0
Summing the costs of the level determinants across all slots.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField Finset
open scoped Classical Matrix
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β] {m : ℕ}
    {s : κ → Slot p K} {t q : κ → ℕ} {U V : P.Space κ}
    {d e : ℝ} {x : P.R} {B : Matrix κ β P.R}
variable {b : κ → β → ℕ} {u : κ → α → ℕ} {J : κ → Matrix β α P.R}
    (h : P.Wiring s b u J) {Z : P.Space (β × κ)} {n l : ℕ} {k : κ}
lemma Wiring.many (S : Finset κ)
    (hs : ∀ k, (s k).1 ≤ m) (hn : ∀ k i,b k i ≤ n)
    (hz : P.relations (relabel s β) (along b) ≤ Z) (hu : (bySlot (P:=P) J).mulVecLin.range ≤ Z) :
    ∃ V ≥ Z, P.Steps m Z V (∑ k ∈ S, ∑ l ∈ range n, h.fee k l) ∧
      ∀ k ∈ S, ∀ i, Pi.single (i,k) (1:P.R) ∈ V := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact ⟨Z,le_rfl,.start le_rfl,by simp⟩
  | insert t S ht ih =>
    obtain ⟨V,hV,hv,hk⟩ := ih
    have hi (i) : Pi.single (i,t) (P.eta (s t)^n) ∈ V := by
      refine hV (hz ?_)
      intro a
      by_cases hk : a = (i,t)
      · subst a; rw [Pi.single_eq_same]; exact pow_dvd_pow _ (hn t i)
      rw [Pi.single_eq_of_ne hk]; exact dvd_zero _
    obtain ⟨W,hW,hw,hw'⟩ := h.descent (hs t) (hz.trans hV) (hu.trans hV) hi
    rw [sum_insert ht,add_comm]
    refine ⟨W,hV.trans hW,hv.comp hw,fun i h' j => ?_⟩
    rcases mem_insert.mp h' with rfl|hi'
    · exact hw' j
    exact hW (hk i hi' j)

lemma Wiring.steps (hs : ∀ k, (s k).1 ≤ m) (hn : ∀ k i,b k i ≤ n) :
    P.Steps m (P.relations (relabel s β) (along b) ⊔ (bySlot (P:=P) J).mulVecLin.range)
      ⊤ (h.charge n) := by
  obtain ⟨V,_,hv,hk⟩ := h.many univ hs hn
    (le_sup_left (b:=(bySlot (P:=P) J).mulVecLin.range)) le_sup_right
  refine hv.weaken ?_ le_rfl
  intro x _
  have h' := V.sum_mem (t:=univ) (fun (i : β × κ) _ => V.smul_mem (x i) (hk i.2 (mem_univ _) i.1))
  change ∑ i,x i • Pi.single i (1:P.R) ∈ V at h'
  have he : (∑ i,x i • Pi.single i (1:P.R)) = x := by
    ext a
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem a (mem_univ _)]
    · simp
    intro j _ hj
    simp [Pi.single_eq_of_ne hj.symm]
  rwa [he] at h'

end OAI.NumberTheory.Beal.Jets.Prism
end

/-
SPDX-License-Identifier: Apache-2.0
Changing independent jet rows between two rectangular lists with the same layer ranks.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band}

open Prism
lemma change_slot {δ : Type} [Fintype δ] {n : κ → β → ℕ} {w : κ → α → ℕ}
    {J : κ → Matrix β α P.R} (h : P.Wiring s n w J)
    (hs : ∀ i, (s i).1 ≤ b.shifts) {N : ℕ} (hn : ∀ k i, n k i ≤ N)
    (hb : 2*N ≤ b.n) (hq : ∀ i, 2*along w i ≤ b.n)
    (hg : g.On D) (A : Matrix (α × κ) δ P.R) :
    ((T.jets I (relabel s α) (along w) g).pull (T.C.array A.col)).cap ≤
      ((T.jets I (relabel s β) (along n) g).pull
        (T.C.array ((bySlot (P:=P) J)*A).col)).cap + D.width*h.charge N := by
  have hc := h.steps hs hn
  rw [Matrix.range_mulVecLin] at hc
  have hs' (i : β × κ) : (relabel s β i).1 ≤ b.shifts := hs i.2
  have hq' (i : β × κ) : 2*along n i ≤ b.n := (Nat.mul_le_mul_left _ (hn _ _)).trans hb
  have hl := T.target_lower I hs' hq' _ hc hg
  have ht := pull_loss_mono (T.C.array A.col) (T.pull_slot I h hq g)
  rw [T.jets_cap I (s:=relabel s α) (fun i => hs i.2) hq,← h.size] at ht
  rw [T.C.array_mul]
  linarith only [ht,hl]

end Frame

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
A fixed block with a route bound, a common depth multiplier, and the earlier columns it absorbs.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField Finset
open scoped Classical Matrix
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β] {m : ℕ}
    {s : κ → Slot p K} {t q : κ → ℕ} {U V : P.Space κ}
    {d e : ℝ} {x : P.R} {B : Matrix κ β P.R}
structure Paid (P : Prism p K) (m : ℕ) (s : κ → Slot p K) (q : κ → ℕ) (A : α → κ → P.R)
    (d : ℝ) where
  cols : Type
  [finiteCols : Fintype cols]
  B : Matrix κ cols P.R
  e : ℝ
  net : ℝ
  price : P.Priced m s q B net e
  z : P.R
  alive : ∀ i, P.ev (s i) z ≠ 0
  fee : d ≤ net + P.scaleVal s (fun _ => z) q
  carry (j : α) : ∃ a : κ → P.R, (∀ i, 0 < q i → A j i = z * a i) ∧
    (a ∈ B.mulVecLin.range ∨ P.Accepts e a)

variable {A : α → κ → P.R}
def Paid.lid (h : P.Paid m s q A d) (x : P.R) := P.ceiling s q (x*h.z) h.e

lemma scale_mul (hx : ∀ i, P.ev (s i) x ≠ 0) {y : P.R} (hy : ∀ i, P.ev (s i) y ≠ 0) :
    P.scaleVal s (fun _ => x*y) q =
      P.scaleVal s (fun _ => x) q + P.scaleVal s (fun _ => y) q := by
  rw [scaleVal,scaleVal,scaleVal,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [P.w_mul (hx i) (hy i),mul_add]

end OAI.NumberTheory.Beal.Jets.Prism
end

/-
SPDX-License-Identifier: Apache-2.0
Separating the common initial segment valuation from a fixed paid block.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band}

open Prism
lemma paid_cap {m : ℕ} {d : ℝ} {A : α → κ → P.R}
    (h : P.Paid m s q A d) (hm : m ≤ b.shifts) (hq : ∀ i, 2*q i ≤ b.n)
    (hP : P.Supply) (hc : P.Comparable) (x : P.R) (hx : ∀ i, P.ev (s i) x ≠ 0)
    (hg : g.High D (h.lid x)) :
    ((T.jets I s q g).pull (T.C.array (fun j => x • A j))).cap ≤
      (∑ i, (q i : ℝ))*g.area - D.width*(d + P.scaleVal s (fun _ => x) q) := by
  let := h.finiteCols
  choose C he hC using h.carry
  have hz (i) : P.ev (s i) (x*h.z) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (hx i) (h.alive i)
  obtain ⟨e',he',h'⟩ := h.price.smul hP hz
  have hh : g.High D e' := ⟨hg.1,fun r hr => he'.trans (hg.2 r hr)⟩
  have ha (j) : x • A j ∈ P.Rows s q ((x*h.z) • h.B) := by
    have hu : (x*h.z) • C j ∈ P.Rows s q ((x*h.z) • h.B) :=
      smul_range ((hC j).elim Submodule.mem_sup_right (h.price.stair.accept hc)) _
    refine (sub_add_cancel (x • A j) ((x*h.z) • C j)) ▸ ?_
    exact Submodule.add_mem _ (Submodule.mem_sup_left (by
      intro i
      rcases Nat.eq_zero_or_pos (q i) with hi|hi
      · rw [hi,pow_zero]; exact one_dvd _
      · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,he j i hi,mul_assoc,sub_self,dvd_zero])) hu
  obtain ⟨e'',hd',hh'⟩ := h'.route.matrix h'.shifts h'.full
  rw [hP.unique h'.shifts hh' h'.stair] at hd'
  refine (T.target_bound I (fun i => (h.price.shifts i).trans hm) hq
    (h'.stair.raise hm) hh _ ha).trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (le_trans ?_ hd') D.width_pos.le) _)
  rw [scale_mul hx h.alive,add_comm (P.scaleVal s (fun _ => x) q),← add_assoc]
  exact add_le_add h.fee le_rfl

end Frame

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
Sums over the leading blocks, with weights constant on each incident slot.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField Finset
open scoped Classical Matrix
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β] {m : ℕ}
    {s : κ → Slot p K} {t q : κ → ℕ} {U V : P.Space κ}
    {d e : ℝ} {x : P.R} {B : Matrix κ β P.R}
variable {H : Type} [Fintype H] {γ : H → Type} [∀ i, Fintype (γ i)]
    {b : κ → (Σ h, γ h) → ℕ} {u : κ → α → ℕ}
    {J : κ → Matrix (Σ h, γ h) α P.R} (h : P.Wiring s b u J)
def selectBlock (γ : H → Type) (κ : Type) (i : H) :
    κ × γ i → (Σ h, γ h) × κ := fun y => (⟨i,y.2⟩,y.1)

lemma sum_blocks {R : Type} [AddCommMonoid R] (f : (Σ h, γ h) × κ → R) :
    (∑ h, ∑ y, f (selectBlock γ κ h y)) = ∑ i, f i := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sigma,Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => Finset.sum_comm

include h in
lemma Wiring.initialPart (x : P.R) :
    (∑ i, P.scaleVal (relabel s _ ∘ selectBlock γ κ i) (fun _ => x)
      (along b ∘ selectBlock γ κ i)) =
      P.scaleVal (relabel s α) (fun _ => x) (along u) := by
  refine (sum_blocks (fun i => (along b i:ℝ) * P.w (relabel s _ i) x)).trans ?_
  simp only [scaleVal,Fintype.sum_prod_type,relabel,along]
  rw [Finset.sum_comm,Finset.sum_comm (s:=@univ α _)]
  refine sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,← Nat.cast_sum,
    belt_mass (b k) (u k) (h.label k)]

end OAI.NumberTheory.Beal.Jets.Prism
end

/-
SPDX-License-Identifier: Apache-2.0
Account for the conditional cost with a single estimate over the leading blocks.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band}

open Prism Finset
variable {H : Type} [Fintype H] {γ : H → Type} [∀ i, Fintype (γ i)]
    {n : κ → (Σ h, γ h) → ℕ} {w : κ → α → ℕ}
    {J : κ → Matrix (Σ h, γ h) α P.R} (h : P.Wiring s n w J)
    {A : Matrix (α × κ) β P.R} {m N : ℕ} {d : H → ℝ}
abbrev Groups (P : Prism p K) (m : ℕ) (s : κ → Slot p K)
    (n : κ → (Σ h, γ h) → ℕ) (B : Matrix ((Σ h, γ h) × κ) β P.R) (d : H → ℝ) :=
  ∀ i, P.Paid m (relabel s _ ∘ selectBlock γ κ i) (along n ∘ selectBlock γ κ i)
    (fun j => B.col j ∘ selectBlock γ κ i) (d i)

include h in
lemma groups_cost {B : Matrix ((Σ h, γ h) × κ) β P.R}
    (hp : Groups P m s n B d)
    (hm : m ≤ b.shifts) (hq : ∀ i, 2*along n i ≤ b.n)
    (hP : P.Supply) (hc : P.Comparable) (x : P.R) (hx : ∀ i, P.ev (s i) x ≠ 0)
    (hg : ∀ i, g.High D ((hp i).lid x)) :
    ((T.jets I (relabel s _) (along n) g).pull (T.C.array (x • B).col)).cap ≤
      (∑ i, (along w i:ℝ))*g.area -
        D.width*((∑ i,d i) + P.scaleVal (relabel s α) (fun _ => x) (along w)) := by
  refine (T.cap_groups I (x • B).col (selectBlock γ κ) ?_).trans ?_
  · rintro ⟨⟨i,j⟩,k⟩
    exact ⟨i,(k,j),rfl⟩
  rw [← h.size,← sum_blocks (fun i => (along n i:ℝ)),← h.initialPart x,
    ← sum_add_distrib,Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib]
  exact sum_le_sum fun i _ =>
    T.paid_cap I (hp i) hm (fun _ => hq _) hP hc x (fun _ => hx _) (hg i)

end Frame

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
The initial segment contribution to independent coordinate jets is exactly their weighted scalar valuation.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band}

open Prism
def chooseRow (P : Prism p K) (κ : Type) [DecidableEq β] (e : α → β) :
    Matrix (α × κ) β P.R := Matrix.of fun y j => if j=e y.1 then 1 else 0

def packets (P : Prism p K) (s : κ → Slot p K) (w : κ → α → ℕ) :=
  ∑ j, P.quadratic s (count fun k => w k j)

omit [Fintype κ] [Fintype α] [Fintype β] in
lemma scaled_entry [DecidableEq β] (e : α → β) (x : P.R) (y : α × κ) (j : β) :
    (x • chooseRow P κ e) y j = if j=e y.1 then x else 0 := by
  simp [chooseRow]

lemma select_price [LinearOrder κ] [DecidableEq β] {e : α → β} (he : Function.Injective e)
    (hs : ∀ i, (s i).1 ≤ b.shifts) {w : κ → α → ℕ} (hq : ∀ i, 2*along w i ≤ b.n)
    (hi : Function.Injective s) (x : P.R) (hx : ∀ i, P.ev (s i) x ≠ 0)
    (hg : ∀ j, g.High D (P.quadratic s (count (fun k => w k j)) +
      P.toll Finset.univ s (fun k => w k j) x)) :
    ((T.jets I (relabel s α) (along w) g).pull (T.C.array (x • chooseRow P κ e).col)).cap =
      (∑ i, (along w i:ℝ))*g.area -
        D.width*(packets P s w + P.scaleVal (relabel s α) (fun _ => x) (along w)) := by
  have hh := T.packet_cost I (q:=fun j k => w k j) he hs
    (fun j k => hq (j,k)) hi hx hg (A:=x • chooseRow P κ e) (scaled_entry e x)
  rw [scalarCost,Finset.sum_add_distrib] at hh
  have ht : P.scaleVal (relabel s α) (fun _ => x) (along w) = ∑ j,P.toll Finset.univ s (fun k => w k j) x := by
    rw [scaleVal,Fintype.sum_prod_type]
    rfl
  rw [ht]
  exact hh

end Frame

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
Cost after a filtration-preserving change of rows and block decomposition.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band}

open Prism
variable {H : Type} [Fintype H] {γ : H → Type} [∀ i, Fintype (γ i)]
    {n : κ → (Σ h, γ h) → ℕ} {w : κ → α → ℕ}
    {J : κ → Matrix (Σ h, γ h) α P.R} (h : P.Wiring s n w J)
    {A : Matrix (α × κ) β P.R} {m N : ℕ} {d : H → ℝ}
lemma cross_bound (hp : Groups P m s n (bySlot (P:=P) J * A) d)
    (hs : ∀ i, (s i).1 ≤ b.shifts) (hm : m ≤ b.shifts)
    (hn : ∀ k i, n k i ≤ N) (hb : 2*N ≤ b.n) (hq : ∀ i, 2*along w i ≤ b.n)
    (hP : P.Supply) (hc : P.Comparable) (x : P.R) (hx : ∀ i, P.ev (s i) x ≠ 0)
    (ho : g.On D) (hg : ∀ i, g.High D ((hp i).lid x)) :
    ((T.jets I (relabel s α) (along w) g).pull (T.C.array (x • A).col)).cap ≤
      (∑ i, (along w i:ℝ))*g.area -
        D.width*((∑ i,d i) + P.scaleVal (relabel s α) (fun _ => x) (along w)) +
        D.width*h.charge N := by
  have he := T.change_slot I h hs hn hb hq ho (x • A)
  rw [Matrix.mul_smul] at he
  exact he.trans (add_le_add (T.groups_cost I h hp hm
    (fun i => (Nat.mul_le_mul_left _ (hn i.2 i.1)).trans hb) hP hc x hx hg) le_rfl)

end Frame

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
One-piece common capacity with both the deep-jet term and the common initial segment canceled.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band}

open Prism
variable {H : Type} [Fintype H] {γ : H → Type} [∀ i, Fintype (γ i)]
    {n : κ → (Σ h, γ h) → ℕ} {w : κ → α → ℕ}
    {J : κ → Matrix (Σ h, γ h) α P.R} (h : P.Wiring s n w J)
    {A : Matrix (α × κ) β P.R} {m N : ℕ} {d : H → ℝ}
open Coeff
lemma shared_gain [LinearOrder κ] [DecidableEq β]
    {e : α → β} (he : Function.Injective e)
    (hs : ∀ i, (s i).1 ≤ b.shifts) (hm : m ≤ b.shifts)
    (hn : ∀ k i, n k i ≤ N) (hb : 2*N ≤ b.n) (hq : ∀ i, 2*along w i ≤ b.n)
    (hP : P.Supply) (hc : P.Comparable) (hi : Function.Injective s)
    (x : P.R) (hx : ∀ i, P.ev (s i) x ≠ 0)
    (ho : g.On D)
    (hj : ∀ j, g.High D (P.quadratic s (count (fun k => w k j)) +
      P.toll Finset.univ s (fun k => w k j) x))
    (u : Slot p K) (a : β → P.R) (ha : ∀ j, P.isTeich (a j)) (hz : ∀ j, a j ≠ 0)
    (f : β → Strip b) (hf : ∀ j,f j ≤ g) (hh : ∀ j,(f j).High D (P.w u (a j)))
    {F B : Matrix β β P.R} (hB : B * F = 1)
    (hp : Groups P m s n
      (bySlot (P:=P) J * (chooseRow P κ e * B * Matrix.diagonal a)) d)
    (hg : ∀ i, g.High D ((hp i).lid x)) :
    let M := (T.jets I (relabel s α) (along w) g).pull (T.C.array (x • chooseRow P κ e).col)
    let Y := (product fun j => T.F I (f j)).pull (T.C.array F.col)
    D.width * ((∑ i,d i) - h.charge N - packets P s w) ≤ (M ⊓ Y).cap := by
  intro M Y
  have hr := T.basis_defect I (s:=relabel s α) (q:=along w) u ho a ha hz f hf hh
    (x • chooseRow P κ e) hB
  rw [Matrix.smul_mul,Matrix.smul_mul] at hr
  have hc' := hr.trans (T.cross_bound I h hp hs hm hn hb hq hP hc x hx ho hg)
  have hu : D.width * ((∑ i,d i) - h.charge N - packets P s w) ≤ M.cap - M.defect Y := by
    dsimp only [M,Y]
    rw [T.select_price I he hs hq hi x hx hj]
    linarith only [hc']
  rwa [defect_inf,sub_sub_cancel] at hu

end Frame

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
Independence of arbitrary subprobes dominated by disjoint coordinate rectangles.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band}

open Coeff Finset
lemma product_join (Q : κ → BProbe L I T.X) :
    (univ.sup fun i => product (fun _ : α => Q i)) =
      product (fun _ : α => univ.sup Q) := by
  unfold product
  simp_rw [pull_finset_sup]
  apply le_antisymm
  · refine Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_
    exact le_trans (Finset.le_sup (f:=fun k => (Q k).pull (pick T.X j)) (mem_univ i))
      (Finset.le_sup (f:=fun j => univ.sup fun k => (Q k).pull (pick T.X j)) (mem_univ j))
  refine Finset.sup_le fun j _ => Finset.sup_le fun i _ => ?_
  exact le_trans (Finset.le_sup (f:=fun j => (Q i).pull (pick T.X j)) (mem_univ j))
    (Finset.le_sup (f:=fun i => univ.sup fun j => (Q i).pull (pick T.X j)) (mem_univ i))

lemma independent (f : κ → Strip b) (A : κ → BProbe L I (Vec T.X α))
    (hle : ∀ i, A i ≤ product (fun _ => T.F I (f i)))
    (hd : ∀ i j, i ≠ j → Disjoint (f i) (f j)) :
    (univ.sup A).cap = ∑ i, (A i).cap := by
  let Q (i : κ) := product (fun _ : α => T.F I (f i))
  have hc : (univ.sup Q).cap = ∑ i,(Q i).cap := by
    dsimp only [Q]
    rw [T.product_join I (α:=α) (Q:=fun i => T.F I (f i)),cap_product]
    have he := T.additive_split (I:=I) (S:=univ) f (fun i => T.F I (f i)) (fun _ _ => le_rfl)
      (fun i _ j _ => hd i j)
    simp_rw [he,cap_product]
    exact Finset.sum_comm
  have h := defect_finset_sup univ Q A
  have hab : univ.sup A ≤ univ.sup Q := Finset.sup_mono_fun fun i _ => hle i
  rw [defect_of_ge hab,hc] at h
  simp_rw [show ∀ i,(Q i).defect (A i) = (Q i).cap - (A i).cap from
    fun i => defect_of_ge (hle i),sum_sub_distrib] at h
  exact le_antisymm (cap_finset_sup_le _ _) (by linarith only [h])

end Frame

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
Translating a simultaneous read into its coordinate observations in a scaled model.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix
open Finset Coeff OAI.NumberTheory.Transcendence.Arith
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {c : ℝ} {Z : ScaledModel v c}
    {W : World Z.series} {I : Sector} {P : Prism v.resPrime K} {b : Budget v.resPrime}
    (T : Frame Z.series P b) {g f : Strip b} {D : Band} {t d H : ℝ} {l m : ℕ}
    {X : Z.ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
namespace Frame
variable {x : W.Val (fun _ => α → 𝓞 K)}
lemma has_join {A : κ → BProbe Z.series I X} {z : W.Val X}
    (ht : W.Typed I z) (ha : W.At 0 z) :
    W.Has (univ.sup A).raw z ↔ ∀ i, W.Has (A i).raw z := by
  have hb : W.Supplies (.full I) ⊥ z :=
    World.supplies_bot.mpr (World.has_tap.mpr ⟨ht,ha⟩)
  refine World.supplies_full.symm.trans ((World.supplies_finset_sup (p:=A) hb).trans ?_)
  exact forall_congr' fun i => (forall_prop_of_true (mem_univ i)).trans World.supplies_full

def pushVec (T : Frame Z.series P b) (W : World Z.series)
    (x : W.Val (fun _ => α → 𝓞 K)) : W.Val (Vec T.X α) :=
  fun i w j => T.global i (x i w j)

lemma has_product {z : W.Val (Vec T.X α)} (A : α → BProbe Z.series I T.X)
    (ht : W.Typed I z) (ha : W.At 0 z) :
    W.Has (product A).raw z ↔ ∀ j, W.Has (A j).raw (fun i w => z i w j) := by
  rw [product,has_join ht ha]
  exact forall_congr' fun j => (has_pull.trans (and_iff_right (World.has_tap.mpr ⟨ht,ha⟩)))

lemma pushes (ht : W.Typed I x) (ha : W.At 0 x)
    (Q : BProbe Z.series I (Vec T.X α)) :
    W.Has (Q.pull (T.literals α)).raw (fun i w j => modO _ (x i w j)) ↔
    W.Has Q.raw (T.pushVec W x) := by
  exact has_pull.trans (and_iff_right (World.has_tap.mpr ⟨ht.map (fun _ y j => modO (v.resPrime.val^b.n) (y j)),ha.map (fun _ y j => modO (v.resPrime.val^b.n) (y j))⟩))

end Frame

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
Uniformly killed subprobes with a common read condition on an arbitrary shifted world.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix
open Finset Coeff OAI.NumberTheory.Transcendence.Arith
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {c : ℝ} {Z : ScaledModel v c}
    {W : World Z.series} {I : Sector} {P : Prism v.resPrime K} {b : Budget v.resPrime}
    (T : Frame Z.series P b) {g f : Strip b} {D : Band} {t d H : ℝ} {l m : ℕ}
    {X : Z.ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
namespace Frame
variable {x : W.Val (fun _ => α → 𝓞 K)}
abbrev Source (Z : ScaledModel v c) (α : Type) :=
  ∀ W : World Z.series, W.Val (fun _ => α → 𝓞 K) → Prop

def Shares (T : Frame Z.series P b) (I : Sector) (R : Source Z α) (d : ℝ)
    (Q : BProbe Z.series I (Vec T.X α)) :=
  ∀ (W : World Z.series) (x : W.Val (fun _ => α → 𝓞 K)), W.Typed I x → W.At (up d) x →
    R W x → (W.shift (-up d)).Has Q.raw (T.pushVec W x)

def Joint (T : Frame Z.series P b) (I : Sector) (R : Source Z α) (d : ℝ)
    (l : ℕ) (f : Strip b) (gain : ℝ) :=
  ∃ Q : BProbe Z.series I (Vec T.X α), Q ≤ product (fun _ => T.F I f) ∧
    Q.pull (timesNat _ (v.resPrime.val ^ l)) = ⊥ ∧ T.Shares I R d Q ∧ gain ≤ Q.cap

variable {T} {R : Source Z α} {r : ℝ}

lemma Joint.weaken (h : T.Joint I R d l f r) (hf : f ≤ g) (hr : t ≤ r) :
    T.Joint I R d l g t := by
  obtain ⟨Q,hq,a,c',e⟩ := h
  exact ⟨Q,hq.trans (product_mono fun _ => T.F_mono I hf),a,c',hr.trans e⟩

lemma Joint.join {F : κ → Strip b} {u : κ → ℝ}
    (h : ∀ i, T.Joint I R d l (F i) (u i)) (hf : ∀ i, F i ≤ f)
    (hd : ∀ i j, i ≠ j → Disjoint (F i) (F j)) :
    T.Joint I R d l f (∑ i, u i) := by
  choose Q hq hk hc hg using h
  refine ⟨univ.sup Q,Finset.sup_le fun i _ => (hq i).trans
    (product_mono fun _ => T.F_mono I (hf i)),?_,?_,?_⟩
  · rw [pull_finset_sup]
    simp only [hk,Finset.sup_bot]
  · intro W x hx ha hr
    have ht : (W.shift (-up d)).Typed I (T.pushVec W x) :=
      World.shift_typed.mpr (hx.map (fun i y j => T.global i (y j)))
    have hz : (W.shift (-up d)).At 0 (T.pushVec W x) := by
      rw [World.shift_at,zero_sub,neg_neg]
      exact ha.map (fun i y j => T.global i (y j))
    exact (has_join ht hz).mpr fun i => hc i W x hx ha hr
  rw [T.independent I F Q hq hd]
  exact sum_le_sum fun i _ => hg i

end Frame

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
Algebraic data and numerical bounds for computing an overlap on one band.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open NumberField Finset Real ProbeCalculus Cone ProbeCalculus.BProbe OAI.NumberTheory.Beal.Jets.Frame
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β] [DecidableEq β]
    {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {P : Prism p K}
    {m N l : ℕ} {s : κ → Slot p K} {w : κ → α → ℕ} {e : α → β}
    {F : Matrix β β (𝓞 K)} {r : β → ℝ} {D : Band} {t d U : ℝ}
    {H : Type} [Fintype H] {γ : H → Type} [∀ i, Fintype (γ i)]
    {n : κ → (Σ h, γ h) → ℕ} {J : κ → Matrix (Σ h, γ h) α P.R}
open Prism
structure SlotCase (P : Prism p K) (m N : ℕ) (s : κ → Slot p K) (w : κ → α → ℕ)
    (e : α → β) (F : Matrix β β (𝓞 K)) (r : β → ℝ) (U : ℝ) (D : Band)
    (n : κ → (Σ h, γ h) → ℕ) (J : κ → Matrix (Σ h, γ h) α P.R) where
  sel : Function.Injective e
  distinct : Function.Injective s
  shifts (i) : (s i).1 ≤ m
  order (k i) : n k i ≤ N
  count (k i) : w k i ≤ N
  wiring : P.Wiring s n w J
  u : Slot p K
  gain : H → ℝ
  inv : Matrix β β P.R
  inverse : inv * F.map P.of = 1
  weights : β → P.R
  pure (j) : P.isTeich (weights j)
  nz (j) : weights j ≠ 0
  room (j) : P.w u (weights j) ≤ D.lo * r j
  range (j) : r j ∈ Set.Icc 0 U
  groups : Groups P m s n
    (bySlot (P:=P) J * (chooseRow P κ e * inv * Matrix.diagonal weights)) gain

namespace SlotCase
variable (C : SlotCase P m N s w e F r U D n J)

def value := D.width * ((∑ i,C.gain i) - C.wiring.charge N - packets P s w)

def Enough (x : P.R) (t : ℝ) :=
  (∀ j, P.quadratic s (Prism.count (fun k => w k j)) +
      P.toll univ s (fun k => w k j) x ≤ D.lo*t) ∧
    ∀ i, (C.groups i).lid x ≤ D.lo*t

end SlotCase

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
Bounds for sets of nested rectangular strips at a common energy.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open NumberField Finset Real ProbeCalculus Cone ProbeCalculus.BProbe OAI.NumberTheory.Beal.Jets.Frame
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β] [DecidableEq β]
    {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {P : Prism p K}
    {m N l : ℕ} {s : κ → Slot p K} {w : κ → α → ℕ} {e : α → β}
    {F : Matrix β β (𝓞 K)} {r : β → ℝ} {D : Band} {t d U : ℝ}
    {H : Type} [Fintype H] {γ : H → Type} [∀ i, Fintype (γ i)]
    {n : κ → (Σ h, γ h) → ℕ} {J : κ → Matrix (Σ h, γ h) α P.R}
open Prism
variable {b : Budget p} {D' : Band}

lemma rect_high (ht : 0 ≤ t) (he : D.hi*t ≤ b.energy) (hd : d ≤ D.lo*t) :
    (Strip.rect b D t).High D d := by
  have hh := Strip.rect_flat ht he
  refine ⟨hh.onBand,fun r hr => ?_⟩
  rw [hh.of_mem hr]
  exact hd.trans (mul_le_mul_of_nonneg_right hr.1 ht)

lemma rect_subset (ht : 0 ≤ t) (hd : d ≤ t) (h : D' ≤ D)
    (hf : (Strip.rect b D' d).Flat D' d) :
    Strip.rect b D' d ≤ Strip.rect b D t :=
  (Strip.le_rect ht).mpr ⟨hf.onBand.mono h,hf.ceil.mono hd⟩

lemma rect_raise (he : D.hi*t ≤ b.energy)
    (hd : 0 ≤ d) (h : d ≤ t) : (Strip.rect b D d).Flat D d :=
  Strip.rect_flat hd ((mul_le_mul_of_nonneg_left h D.hi_pos.le).trans he)

end OAI.NumberTheory.Beal.Jets
end
