import Conjectures.Goldbach.AlreadZetaCompositumC4.Block019
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block018
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block013
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block020
import Mathlib.Data.Fintype.Option
import Mathlib.Logic.Equiv.Fin.Basic

section FileRieszPortSlots
/-!
SPDX-License-Identifier: Apache-2.0

# 实际素位层号生成的有限处表

用最小素因子及其重数恢复正差端口。等频只列一次 M，另列判别式中除 M
以外的素数。所有素位的原核都来自同一份逐素数 Prism 家族。
-/
noncomputable section

namespace Goldbach.Carry.Cyc.Fiber.PrimePorts
open NumberField Module Finset MeasureTheory
open Goldbach.Cyclotomic.AtPrism
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

local instance portFact0 (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

section Index

def terms (T : ℕ) : Finset ℕ := (Icc 1 T).filter IsPrimePow
def primes (T : ℕ) : Finset Nat.Primes := (Icc 1 T).subtype Nat.Prime
def gaps (T : ℕ) (p : Nat.Primes) : Finset ℕ :=
  (Icc 1 T).filter fun d => p.val ^ d ≤ T

theorem in_terms {T n : ℕ} :
    n ∈ terms T ↔ n ≤ T ∧ IsPrimePow n := by
  rw [terms, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.one_lt.le,h.1⟩,h.2⟩⟩

theorem in_primes {T : ℕ} {p : Nat.Primes} : p ∈ primes T ↔ p.val ≤ T := by
  change (⟨p.val,p.property⟩ : {n : ℕ // n.Prime}) ∈ (Icc 1 T).subtype Nat.Prime ↔ _
  rw [mem_subtype, mem_Icc]
  exact and_iff_right p.property.one_le

theorem in_gaps {T : ℕ} {p : Nat.Primes} {d : ℕ} :
    d ∈ gaps T p ↔ 0 < d ∧ p.val ^ d ≤ T := by
  rw [gaps, mem_filter, mem_Icc]
  have hd : d ≤ p.val ^ d := d.lt_two_pow_self.le.trans (Nat.pow_le_pow_left p.property.two_le d)
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,hd.trans h.2⟩,h.2⟩⟩

theorem power_mem {T : ℕ} (p : Nat.Primes) (d : ℕ) (hd : 0 < d) (ht : p.val ^ d ≤ T) :
    p.val ^ d ∈ terms T :=
  in_terms.mpr ⟨ht,p.property.isPrimePow.pow hd.ne'⟩

def decode (n : ℕ) (h : IsPrimePow n) : Nat.Primes × ℕ :=
  (⟨n.minFac,Nat.minFac_prime h.ne_one⟩, n.factorization n.minFac)

theorem decode_pos (n : ℕ) (h : IsPrimePow n) : 0 < (decode n h).2 :=
  Nat.pos_of_ne_zero (Nat.factorization_minFac_ne_zero h.one_lt)

theorem decode_power (n : ℕ) (h : IsPrimePow n) :
    (decode n h).1.val ^ (decode n h).2 = n := h.minFac_pow_factorization_eq

theorem power_unique {p q : Nat.Primes} {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (h : p.val ^ d = q.val ^ e) : p = q ∧ d = e := by
  obtain ⟨a,b⟩ := p.property.pow_inj' q.property hd.ne' he.ne' h
  exact ⟨Subtype.ext a,b⟩

theorem decode_exact (p : Nat.Primes) (d : ℕ) (hd : 0 < d) (h : IsPrimePow (p.val ^ d)) :
    decode (p.val ^ d) h = (p,d) :=
  Prod.ext_iff.mpr (power_unique (decode_pos _ h) hd (decode_power _ h))

/-- 两层有限和与正差幂值逐项对应，包含 T=0 和 T=1 的空表。 -/
theorem sum_powers {A : Type*} [AddCommMonoid A] (T : ℕ) (f : ℕ → A) :
    ∑ n ∈ terms T, f n = ∑ p ∈ primes T, ∑ d ∈ gaps T p, f (p.val ^ d) := by
  rw [Finset.sum_sigma' (σ := fun _ => ℕ) (primes T) (gaps T) (fun p d => f (p.val ^ d))]
  symm
  refine Finset.sum_bij (fun a _ => a.1.val ^ a.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    obtain ⟨hd,ht⟩ := in_gaps.mp (mem_sigma.mp ha).2
    exact power_mem a.1 a.2 hd ht
  · rintro ⟨p,d⟩ hp ⟨q,e⟩ hq he
    obtain ⟨rfl,rfl⟩ := power_unique (p := p) (q := q) (d := d) (e := e)
      (in_gaps.mp (mem_sigma.mp hp).2).1 (in_gaps.mp (mem_sigma.mp hq).2).1 he
    rfl
  · intro n hn
    obtain ⟨ht,h⟩ := in_terms.mp hn
    have hd := decode_pos n h
    have he := decode_power n h
    have ht' := he.le.trans ht
    refine ⟨⟨(decode n h).1,(decode n h).2⟩,mem_sigma.mpr ⟨in_primes.mpr ?_,in_gaps.mpr ⟨hd,ht'⟩⟩,he⟩
    exact (le_self_pow₀ (decode n h).1.property.one_le hd.ne').trans ht'

end Index

/-- 每个位置可以单独分段。用有限和在所有端口参数上合并这些分段。 -/
theorem step_tuple {V : Type} [Fintype V] (f : ℝ → V → ℕ)
    (h : ∀ v, Step (fun u => f u v)) : Step f := by
  let g (v : V) (u : ℝ) (w : V) := if w = v then f u v else 0
  have hg (v) : Step (g v) := (h v).map (fun n w => if w = v then n else 0)
  have he : (fun u => ∑ v, g v u) = f := by
    funext u w
    simp [Finset.sum_apply, g]
  have ht := step_sum univ g hg
  rw [he] at ht
  exact ht

variable (E : Type) [Field E] [NumberField E]

abbrev Families := ∀ p : Nat.Primes, Prisms E p.val
abbrev Levels := ∀ p : Nat.Primes, ℕ → ℝ → PPlace E p.val → ℕ
def Segmented (s : Levels E) : Prop :=
  ∀ p d v, Step (fun u => s p d u v)

variable (M : ℕ) [Fact M.Prime] (T : ℕ) (P : Families E) (s : Levels E)

def marked : Nat.Primes := ⟨M, Fact.out⟩

def port (p : Nat.Primes) (d : ℕ) : Port E p.val := ⟨P p, s p d⟩

def link (n : ℕ) (h : IsPrimePow n) : Link E n where
  prime := (decode n h).1
  gap := (decode n h).2
  pos := decode_pos n h
  ratio := decode_power n h
  port := port E P s (decode n h).1 (decode n h).2

def slots : Slots E M where
  ram := port E P s (marked M) 0
  other := (Goldbach.Cyclotomic.AtPrism.ramified E).erase (marked M)
  away r h := (mem_erase.mp r.property).1 (Subtype.ext h)
  port r := port E P s r.val 0
  terms := terms T
  link n hn := link E P s n (in_terms.mp hn).2

theorem covers : Raw.Covers T (slots E M T P s).terms := Raw.covers_powers T

theorem term_iff (n : ℕ) :
    n ∈ (slots E M T P s).terms ↔ n ≤ T ∧ IsPrimePow n := in_terms

theorem piecewise (hs : Segmented E s) : (slots E M T P s).Piecewise E M := by
  refine ⟨step_tuple _ (hs (marked M) 0), fun p => step_tuple _ (hs p.val 0), ?_⟩
  intro n hn
  let h := (in_terms.mp hn).2
  exact step_tuple _ (hs (decode n h).1 (decode n h).2)

theorem fit (S : Slice E M) (X : ℝ) (hs : Segmented E s) :
    S.fit E M X (slots E M ⌊X / S.S.lo⌋₊ P s) :=
  ⟨piecewise E M _ P s hs, covers E M _ P s⟩

theorem link_key (p : Nat.Primes) (d : ℕ) (hd : 0 < d)
    (hn : p.val ^ d ∈ (slots E M T P s).terms) :
    let l := (slots E M T P s).link (p.val ^ d) hn
    (l.prime,l.gap) = (p,d) :=
  decode_exact p d hd (in_terms.mp hn).2

variable [IsGalois ℚ E]

def kernel (a : Nat.Primes × ℕ) (u : ℝ) : Kernel Gal(E/ℚ) :=
  crossValue E a.1.val (P a.1) (s a.1 a.2 u) a.2

theorem link_read (p : Nat.Primes) (d : ℕ) (hd : 0 < d)
    (hn : p.val ^ d ∈ (slots E M T P s).terms) :
    ((slots E M T P s).link (p.val ^ d) hn).evaluate = kernel E P s (p,d) :=
  congrArg (kernel E P s) (decode_exact p d hd (in_terms.mp hn).2)

/-- 等频单列 M 的约定与在判别式素数上直接求和完全相同。 -/
theorem actual_sum (u : ℝ) (x : Gal(E/ℚ) → ℝ) :
    (slots E M T P s).actualAt E M u x =
      ∑ r : Goldbach.Cyclotomic.AtPrism.ramified E, equalValue E r.val.val (P r.val) (s r.val 0 u) x := by
  let f (p : Nat.Primes) := equalValue E p.val (P p) (s p 0 u) x
  change f (marked M) + (∑ r : (Goldbach.Cyclotomic.AtPrism.ramified E).erase (marked M), f r.val) =
    ∑ r : Goldbach.Cyclotomic.AtPrism.ramified E, f r.val
  rw [Finset.sum_coe_sort _ f, Finset.sum_coe_sort _ f]
  by_cases hm : marked M ∈ Goldbach.Cyclotomic.AtPrism.ramified E
  · exact Finset.add_sum_erase _ f hm
  · have hz : f (marked M) = 0 :=
      equal_zero E M (P (marked M)) (s (marked M) 0 u)
        (mt (mem_ramified E (marked M)).mpr hm) x
    rw [Finset.erase_eq_of_notMem hm, hz, zero_add]

theorem actual_exact (u : ℝ) (x : Gal(E/ℚ) → ℝ) :
    (slots E M T P s).actualAt E M u x =
      logDiscr E / 2 * (∑ g, (x g)^2) -
        (∑ r : Goldbach.Cyclotomic.AtPrism.ramified E, crossValue E r.val.val (P r.val) (s r.val 0 u) 0 x x) / 2 := by
  rw [actual_sum]
  simp only [equal_split, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, sum_ramified]

theorem realCost_exact (x : ℝ → Gal(E/ℚ) → ℝ) :
    (slots E M T P s).realCost x =
      ∫ u : ℝ, (logDiscr E / 2 * (∑ g, (x u g)^2) -
        (∑ r : Goldbach.Cyclotomic.AtPrism.ramified E, crossValue E r.val.val (P r.val) (s r.val 0 u) 0 (x u) (x u)) / 2) / u^2 := by
  simp only [Slots.realCost, actual_exact]

variable (F : Type) [Field F] [NumberField F] [Algebra F E] [IsGalois ℚ F]
  [IsCyclotomicExtension {M} F E]

theorem off_power (p : Nat.Primes) (d : ℕ) (hd : 0 < d) (ht : p.val ^ d ≤ T) :
    ((slots E M T P s).toTable F E M).off (p.val ^ d) = kernel E P s (p,d) := by
  have hn : p.val ^ d ∈ (slots E M T P s).terms := power_mem p d hd ht
  funext u
  simp only [Slots.toTable, dite_eq_left hn]
  exact congrFun (link_read E M T P s p d hd hn) u

/-- 正差费用按有理素数与正指数求和。高槽取 u，低槽取 u/p^d。 -/
theorem fee_exact (x y : ℝ → Gal(E/ℚ) → ℝ) :
    ((slots E M T P s).toTable F E M).fee x y =
      ∑ p ∈ primes T, ∑ d ∈ gaps T p,
        ∫ u : ℝ, crossValue E p.val (P p) (s p d u) d (x u) (y (u / (↑(p.val ^ d) : ℝ))) / u^2 := by
  change (∑ n ∈ terms T, contact n (((slots E M T P s).toTable F E M).off n) x y) = _
  rw [sum_powers]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨hpos, ht⟩ := in_gaps.mp hd
  rw [off_power E M T P s F p d hpos ht]
  rfl

end Goldbach.Carry.Cyc.Fiber.PrimePorts

end


/-!
SPDX-License-Identifier: Apache-2.0

# 分段层号与实际网格

外参固定后，每个素位都可用自己的网格。读数以高频为自变量，
低槽为高层减频差。只在两个频带确有交叠的地方识别槽位。
-/
noncomputable section

namespace Goldbach.Carry.Cyc.Fiber.PrimePorts
open NumberField Finset MeasureTheory Goldbach.Cubic.Period
open Goldbach.Cyclotomic.AtPrism Goldbach.Arithmetic.Contact
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets
open scoped Classical

local instance portFact1 (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

section Partition

variable {ι : Type} [Fintype ι] (A : ι → Set ℝ) (k : ι → ℕ)

/-- 有限个可测块上的常层号，覆盖区外取零。 -/
def byParts (u : ℝ) : ℕ := ∑ i, if u ∈ A i then k i else 0

theorem byParts_step (h : ∀ i, MeasurableSet (A i)) : Step (byParts A k) := by
  refine step_sum univ (fun i u => if u ∈ A i then k i else 0) fun i => ?_
  refine ⟨SimpleFunc.piecewise (A i) (h i) (SimpleFunc.const ℝ (k i))
    (SimpleFunc.const ℝ 0), fun u => ?_⟩
  simp [SimpleFunc.piecewise_apply]

theorem byParts_on {u : ℝ} (i : ι) (hi : u ∈ A i)
    (hu : ∀ j, u ∈ A j → i = j) : byParts A k u = k i := by
  unfold byParts
  rw [sum_eq_single i, ite_eq_left hi]
  · exact fun j _ h => ite_eq_right fun hj => h (hu j hj).symm
  · simp

end Partition

variable {p : Nat.Primes} (B : LatticeData p)

def cell (r : Fin B.N) := Set.Ico (Region.edge p B.mesh.whole.lo r.val)
  (Region.edge p B.mesh.whole.lo (r.val+1))

def level (d : ℕ) := byParts (cell B) (fun r => r.val - d)

theorem level_step (d : ℕ) : Step (level B d) :=
  byParts_step _ _ (fun _ => measurableSet_Ico)

theorem level_on (d : ℕ) (r : Fin B.N) (a : B.D) {u : ℝ} (hu : u ∈ B.mesh.slab r a) :
    level B d u = r.val - d :=
  byParts_on _ _ r (B.mesh.slab_in r a hu)
    (fun t => (Region.where_layer B.mesh r t a hu).mp)

theorem active {d : ℕ} (r : Fin B.N) {u : ℝ} (hu : u ∈ cell B r)
    (hd : Region.edge p B.mesh.whole.lo d ≤ u) : d ≤ r.val := by
  by_contra! h
  exact hu.2.not_ge ((Region.mono p B.mesh.whole.pos (Nat.succ_le_of_lt h)).trans hd)

variable (E : Type) [Field E] [NumberField E]

abbrev Prismatic := ∀ v : FinPlace E, Prism v.resPrime E
abbrev Meshes := ∀ v : FinPlace E, LatticeData v.resPrime

def families (R : Prismatic E) : Families E := fun _ v => R v.val
def levels (L : Meshes E) : Levels E := fun _ d u v => level (L v.val) d u

theorem levels_segmented (L : Meshes E) : Segmented E (levels E L) :=
  fun _ d v => level_step (L v.val) d

def atParam (L : ∀ q : Nat.Primes, ℝ → LatticeData q) (x : ℝ) : Meshes E :=
  fun v => L v.resPrime x

variable (M : ℕ) [Fact M.Prime] (T : ℕ) (R : Prismatic E) (L : Meshes E)

def meshSlots := slots E M T (families E R) (levels E L)

theorem mesh_piecewise : (meshSlots E M T R L).Piecewise E M :=
  piecewise E M T _ _ (levels_segmented E L)

theorem mesh_covers : Raw.Covers T (meshSlots E M T R L).terms :=
  covers E M T _ _

variable [IsGalois ℚ E]

def localKernel (v : FinPlace E) (P : Prism v.resPrime E) (D : LatticeData v.resPrime)
    (d : ℕ) (u : ℝ) : Gal(E/ℚ) → Gal(E/ℚ) → ℝ :=
  shifted (raw E v P (level D d u) d)

theorem read_layer (v : FinPlace E) (P : Prism v.resPrime E) (D : LatticeData v.resPrime)
    {C : ℝ} (hb : Prism.Bounded v.resPrime E C) (r : Fin D.N) (a : D.D)
    {d : ℕ} {u : ℝ} (hu : u ∈ D.mesh.slab r a)
    (hd : Region.edge v.resPrime D.mesh.whole.lo d ≤ u) :
    (Layers.shiftedTable P (branches E v) D.mesh hb).Q r d =
      localKernel E v P D d u := by
  have hle := active D r (D.mesh.slab_in r a hu) hd
  change shifted (P.indexed (branches E v) (r.val-d) (r.val-(r.val-d))) =
    shifted (P.indexed (branches E v) (level D d u) d)
  rw [Nat.sub_sub_self hle, level_on D d r a hu]

theorem kernel_read (q : Nat.Primes) (d : ℕ) (u : ℝ) (x y : Gal(E/ℚ) → ℝ) :
    kernel E (families E R) (levels E L) (q,d) u x y =
      finiteAvg E q.val fun v =>
        mixed (localKernel E v.val (R v.val) (L v.val) d u) x y := rfl

end Goldbach.Carry.Cyc.Fiber.PrimePorts

end

/-!
SPDX-License-Identifier: Apache-2.0

# 网格原始账单的逐位积分

先按两条带的交集切分，再由绝对层号恢复每个分段上的实际核。
最后按标签归并，保留同标签不同带之间的交叉项。
-/
noncomputable section

namespace Goldbach.Carry.Cyc.Fiber.PrimePorts
open NumberField Finset MeasureTheory Goldbach.Cubic.Period
open Goldbach.Cyclotomic.AtPrism Goldbach.Arithmetic.Contact
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open scoped Classical

private theorem clip {a : ℝ} (ha : 0 < a) (b l h : ℝ) :
    IntegrableOn (hit l h) (Set.Ico a b) ∧
    (∫ u in Set.Ico a b, hit l h u) = Goldbach.Cubic.Period.contact a b l h := by
  by_cases hab : a ≤ b
  · refine ⟨((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      (hit_int ha hab l h)).mono_set Set.Ico_subset_Icc_self, ?_⟩
    rw [← hit_eval ha hab, intervalIntegral.integral_of_le hab,
      ← setIntegral_congr_set Ico_ae_eq_Ioc]
  · have he : min b h ≤ max a l :=
      (min_le_left ..).trans ((le_of_not_ge hab).trans (le_max_left ..))
    simp [Set.Ico_eq_empty_of_le (le_of_not_ge hab), Goldbach.Cubic.Period.contact, he.not_gt]

variable (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
variable (v : FinPlace E) (P : Prism v.resPrime E) (B : LatticeData v.resPrime)
variable (d : ℕ) (A D : Goldbach.Cubic.Period.Band Gal(E/ℚ))

def amplitude (u : ℝ) := if u ∈ Set.Ico A.lo A.hi then A.amp else 0

def pairTime (u : ℝ) : ℝ :=
  Mesh.partWeight d * (localKernel E v P B d u A.tag D.tag *
    (amplitude E A u * amplitude E D (u / factor v.resPrime d))) / u^2

/-- 两带读数在重叠区间内只命中一个高层。 -/
theorem pair_eval {C : ℝ} (hb : Prism.Bounded v.resPrime E C)
    (ha : A.hi ≤ B.mesh.upper) (hl : B.mesh.whole.lo ≤ D.lo) :
    Integrable (pairTime E v P B d A D) ∧
    (∫ u, pairTime E v P B d A D u) =
      (Layers.shiftedTable P (branches E v) B.mesh hb).term d A D := by
  let q := Layers.shiftedTable P (branches E v) B.mesh hb
  let t := factor v.resPrime d
  let l := max A.lo (t * D.lo)
  let h := min A.hi (t * D.hi)
  let edge := Region.edge v.resPrime B.mesh.whole.lo
  let c (r : Fin B.N) := Mesh.partWeight d * (q.Q r d A.tag D.tag * (A.amp * D.amp))
  let f (r : Fin B.N) := (Set.Ico l h).indicator
    (fun u => c r * hit (edge r.val) (edge (r.val+1)) u)
  have hp : 0 < t := factor_pos _ _
  have hpos : 0 < l := A.pos.trans_le (le_max_left ..)
  have hi (r : Fin B.N) (_ : r ∈ univ) : Integrable (f r) :=
    (integrable_indicator_iff measurableSet_Ico).mpr
      (Integrable.const_mul (clip hpos h (edge r.val) (edge (r.val+1))).1 (c r))
  have he : pairTime E v P B d A D = fun u => ∑ r, f r u := by
    funext u
    have hu : u ∈ Set.Ico l h ↔
        u ∈ Set.Ico A.lo A.hi ∧ u / t ∈ Set.Ico D.lo D.hi := by
      simp only [l, h, Set.mem_Ico, max_le_iff, lt_min_iff, le_div_iff₀' hp, div_lt_iff₀' hp]
      tauto
    by_cases hx : u ∈ Set.Ico l h
    · obtain ⟨hA,hD⟩ := hu.mp hx
      have hd : edge d ≤ u :=
        (mul_le_mul_of_nonneg_left hl hp.le).trans ((le_max_right ..).trans hx.1)
      have hlo : B.mesh.whole.lo ≤ u := by
        have hh := (Region.mono v.resPrime B.mesh.whole.pos (Nat.zero_le d)).trans hd
        simpa [Region.edge, factor] using hh
      obtain ⟨r,a,hr⟩ := B.mesh.slab_cover (x := u) ⟨hlo, hA.2.trans_le ha⟩
      rw [sum_eq_single r]
      · have hr' : u ∈ cell B r := B.mesh.slab_in r a hr
        unfold f
        rw [Set.indicator_of_mem hx]
        change _ = c r * (cell B r).indicator (fun w => (w^2)⁻¹) u
        rw [Set.indicator_of_mem hr']
        unfold pairTime amplitude
        rw [ite_eq_left hA, ite_eq_left hD, div_eq_mul_inv]
        unfold c q
        rw [read_layer E v P B hb r a hr hd]
      · intro s _ hs
        have hn : u ∉ cell B s := fun hh => hs ((Region.where_layer B.mesh r s a hr).mp hh).symm
        unfold f
        rw [Set.indicator_of_mem hx]
        change c s * (cell B s).indicator (fun w => (w^2)⁻¹) u = _
        rw [Set.indicator_of_notMem hn, mul_zero]
      · simp
    · have hz : amplitude E A u * amplitude E D (u / t) = 0 := by
        by_cases hA : u ∈ Set.Ico A.lo A.hi
        · have hD : u / t ∉ Set.Ico D.lo D.hi := fun hy => hx (hu.mpr ⟨hA,hy⟩)
          simp [amplitude,hD]
        · simp [amplitude,hA]
      unfold pairTime
      rw [hz, mul_zero, mul_zero, zero_div]
      exact (sum_eq_zero fun r _ => Set.indicator_of_notMem hx _).symm
  rw [he]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  unfold Layers.term
  refine sum_congr rfl fun r _ => ?_
  unfold f
  rw [integral_indicator measurableSet_Ico, integral_const_mul, (clip hpos h _ _).2]
  rfl

variable {ι : Type} [Fintype ι] (U : ι → Goldbach.Cubic.Period.Band Gal(E/ℚ))

def placeTime (u : ℝ) : ℝ :=
  Mesh.partWeight d * mixed (localKernel E v P B d u)
    (vector U u) (vector U (u / factor v.resPrime d)) / u^2

omit [IsGalois ℚ E] in
theorem tag_vector (u : ℝ) :
    vector U u = tagged (fun i => (U i).tag) (fun i => amplitude E (U i) u) := by
  funext g
  refine sum_congr rfl fun i _ => ?_
  by_cases h : (U i).tag = g <;>
    simp [Arch.Far.readBand, Arch.Far.covers, amplitude, h]

theorem place_time_sum (u : ℝ) :
    placeTime E v P B d U u = ∑ i, ∑ k, pairTime E v P B d (U i) (U k) u := by
  unfold placeTime
  rw [tag_vector E U, tag_vector E U, tagged_mixed]
  simp only [Finset.mul_sum, Finset.sum_div, pairTime]

theorem place_eval {C : ℝ} (hb : Prism.Bounded v.resPrime E C) (h : B.covers U) :
    Integrable (placeTime E v P B d U) ∧
    (∫ u, placeTime E v P B d U u) =
      ∑ i, ∑ k, (Layers.shiftedTable P (branches E v) B.mesh hb).term d (U i) (U k) := by
  have he := fun i k => pair_eval E v P B d (U i) (U k) hb (h.2.1 i) (h.1 k)
  have hi (i : ι) (_ : i ∈ univ) :=
    integrable_finsetSum univ (fun k _ => (he i k).1)
  rw [funext (place_time_sum E v P B d U)]
  refine ⟨integrable_finsetSum univ hi, ?_⟩
  rw [integral_finsetSum univ hi]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum univ (fun k _ => (he i k).1)]
  exact sum_congr rfl fun k _ => (he i k).2

/-- 从实际 Prism 的整槽平均直接得到读数积分。 -/
theorem averaged_eq [LinearOrder Gal(E/ℚ)] (a : ι → ℕ)
    (h : B.covers U) (ha : ∀ i, (U i).amp = a i) :
    LatticeData.averaged v P B U a =
      ∑ d ∈ Iic B.N, ∫ u, placeTime E v P B d U u := by
  let hb := (Prism.uniform_bound v.resPrime E).choose_spec
  let Q := LatticeData.kernels v P (fun _ => B) hb
  rw [← LatticeData.raw_bill v P U a (fun _ => B) 0 h ha]
  change (Layers.site Q hb.1).linear.bill 0 U = _
  rw [Layers.linear, Site.bill, Site.tally]
  simp_rw [fun j => (place_eval E v P B j U hb h).2]
  rw [sum_comm (s := Iic B.N)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := Iic B.N)]
  exact sum_congr rfl fun k _ => Layers.pair (U i) (U k) Q hb.1 0 (h.2.1 i) (h.1 k)

end Goldbach.Carry.Cyc.Fiber.PrimePorts

end

/-!
SPDX-License-Identifier: Apache-2.0

# 从网格层数到统一幂截断

有效交叠同时满足网格层数界和比值截断。先在各位改求和集，
再按局部度数求平均，故同一素数上各位无须共用同一网格。
-/
noncomputable section

namespace Goldbach.Carry.Cyc.Fiber.PrimePorts
open NumberField Finset MeasureTheory Goldbach.Cubic.Period
open Goldbach.Cyclotomic.AtPrism Goldbach.Arithmetic.Contact
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open scoped Classical

local instance portFact2 (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
variable (v : FinPlace E) (P : Prism v.resPrime E) (B : LatticeData v.resPrime)
variable {ι : Type} [Fintype ι] (U : ι → Goldbach.Cubic.Period.Band Gal(E/ℚ))
variable (T : ℕ)

theorem place_out (h : B.covers U) (ht : Family.capIndex U ≤ T) (d : ℕ)
    (ho : d ≤ B.N → v.resPrime.val^d ≤ T → False) :
    (∫ u, placeTime E v P B d U u) = 0 := by
  suffices he : placeTime E v P B d U = fun _ => 0 by rw [he, integral_zero]
  funext u
  rw [place_time_sum]
  refine sum_eq_zero fun i _ => sum_eq_zero fun k _ => ?_
  have hp := factor_pos v.resPrime d
  by_cases hi : u ∈ Set.Ico (U i).lo (U i).hi
  · by_cases hk : u / factor v.resPrime d ∈ Set.Ico (U k).lo (U k).hi
    · have hlt := ((le_div_iff₀' hp).mp hk.1).trans_lt hi.2
      have hN : d ≤ B.N := by
        by_contra! hn
        exact hlt.not_ge ((h.2.1 i).trans
          ((Region.mono v.resPrime B.mesh.whole.pos hn.le).trans
            (mul_le_mul_of_nonneg_left (h.1 k) hp.le)))
      have hc : v.resPrime.val ^ d ≤ ⌊(U i).hi / (U k).lo⌋₊ := by
        apply Nat.le_floor
        rw [Nat.cast_pow]
        exact (le_div_iff₀ (U k).pos).mpr hlt.le
      exact (ho hN (hc.trans ((Family.lt_capIndex U i k).trans ht))).elim
    · simp [pairTime, amplitude, hk]
  · simp [pairTime, amplitude, hi]

theorem averaged_gaps [LinearOrder Gal(E/ℚ)] (a : ι → ℕ)
    (h : B.covers U) (ha : ∀ i, (U i).amp = a i) (ht : Family.capIndex U ≤ T) :
    LatticeData.averaged v P B U a =
      (∫ u, placeTime E v P B 0 U u) +
      ∑ d ∈ gaps T v.resPrime, ∫ u, placeTime E v P B d U u := by
  rw [averaged_eq E v P B U a h ha, zeroth]
  congr 1
  let f := fun d => ∫ u, placeTime E v P B d U u
  let I := Icc 1 B.N
  let J := gaps T v.resPrime
  change (∑ d ∈ I, f d) = ∑ d ∈ J, f d
  trans ∑ d ∈ I ∪ J, f d
  · refine sum_subset subset_union_left fun d hd hn => ?_
    have hd' := in_gaps.mp ((mem_union.mp hd).resolve_left hn)
    exact place_out E v P B U T h ht d fun hu _ => hn (mem_Icc.mpr ⟨hd'.1,hu⟩)
  · symm
    refine sum_subset subset_union_right fun d hd hn => ?_
    have hd' := mem_Icc.mp ((mem_union.mp hd).resolve_right hn)
    exact place_out E v P B U T h ht d fun _ hu => hn (in_gaps.mpr ⟨hd'.1,hu⟩)

variable (R : Prismatic E) (L : Meshes E) (p : Nat.Primes)

def primeTime (d : ℕ) (u : ℝ) : ℝ :=
  Mesh.partWeight d * kernel E (families E R) (levels E L) (p,d) u
    (vector U u) (vector U (u / (↑(p.val^d) : ℝ))) / u^2

theorem prime_point (d : ℕ) (u : ℝ) :
    primeTime E U R L p d u =
      finiteAvg E p.val fun w => placeTime E w.val (R w.val) (L w.val) d U u := by
  unfold primeTime
  rw [kernel_read]
  simp only [finiteAvg, ← mul_div_assoc, Finset.mul_sum, div_right_comm _
    (Module.finrank ℚ E : ℝ) (u^2), Finset.sum_div]
  refine sum_congr rfl fun w _ => ?_
  unfold placeTime
  have hf : factor w.val.resPrime d = (↑(p.val^d) : ℝ) := by
    simp [factor,w.property]
  rw [hf]
  ring

theorem prime_eval (h : ∀ w : PPlace E p.val, (L w.val).covers U) (d : ℕ) :
    Integrable (primeTime E U R L p d) ∧
    (∫ u, primeTime E U R L p d u) =
      finiteAvg E p.val fun w => ∫ u, placeTime E w.val (R w.val) (L w.val) d U u := by
  let f (w : PPlace E p.val) := placeTime E w.val (R w.val) (L w.val) d U
  have hi (w : PPlace E p.val) (_ : w ∈ univ) : Integrable (fun u => (w.val.deg : ℝ) * f w u) :=
    (place_eval E w.val (R w.val) (L w.val) d U
      (Prism.uniform_bound w.val.resPrime E).choose_spec (h w)).1.const_mul _
  rw [funext (prime_point E U R L p d)]
  unfold finiteAvg
  refine ⟨(integrable_finsetSum univ hi).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum univ hi]
  simp only [integral_const_mul, f]

variable [LinearOrder Gal(E/ℚ)] (a : ι → ℕ)

def bill :=
  finiteAvg E p.val fun w => LatticeData.averaged w.val (R w.val) (L w.val) U a

theorem bill_prime (h : ∀ w : PPlace E p.val, (L w.val).covers U)
    (ha : ∀ i, (U i).amp = a i) (ht : Family.capIndex U ≤ T) :
    bill E U R L p a =
      (∫ u, primeTime E U R L p 0 u) +
      ∑ d ∈ gaps T p, ∫ u, primeTime E U R L p d u := by
  have he (w : PPlace E p.val) : LatticeData.averaged w.val (R w.val) (L w.val) U a =
      (∫ u, placeTime E w.val (R w.val) (L w.val) 0 U u) +
      ∑ d ∈ gaps T p, ∫ u, placeTime E w.val (R w.val) (L w.val) d U u := by
    rw [averaged_gaps E w.val (R w.val) (L w.val) U T a (h w) ha ht,
      show gaps T w.val.resPrime = gaps T p from congrArg (gaps T) (Subtype.ext w.property)]
  unfold bill
  simp_rw [he, fun j => (prime_eval E U R L p h j).2]
  simp only [finiteAvg, mul_add, Finset.mul_sum, Finset.sum_add_distrib, add_div, Finset.sum_div]
  rw [sum_comm (s := gaps T p)]

end Goldbach.Carry.Cyc.Fiber.PrimePorts

end

/-!
SPDX-License-Identifier: Apache-2.0

# 完整有限处结算

任意覆盖分歧素数和截断内素数的有限表都给出同一结果。
同标签带可以重叠，所以保留合并之后的平方积分。
-/
noncomputable section
namespace Goldbach.Carry.Cyc.Fiber.PrimePorts
open NumberField Finset MeasureTheory Goldbach.Cubic.Period
open Goldbach.Cyclotomic.AtPrism
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

local instance portFact3 (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
variable {ι : Type} [Fintype ι] (U : ι → Band Gal(E/ℚ))
variable (T : ℕ) (R : Prismatic E) (L : Meshes E)

theorem zero_rate (p : Nat.Primes) (u : ℝ) :
    primeTime E U R L p 0 u =
      crossValue E p.val (families E R p) (levels E L p 0 u) 0 (vector U u) (vector U u) / 2 / u^2 := by
  simp only [primeTime, OAI.NumberTheory.Beal.Jets.Mesh.partWeight, ite_true,
    kernel, pow_zero, Nat.cast_one, div_one]
  ring

theorem no_gap (p : Nat.Primes) (hp : p ∉ primes T) : gaps T p = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun d hd => ?_
  have he := in_gaps.mp hd
  exact hp (in_primes.mpr ((le_self_pow₀ p.property.one_le he.1.ne').trans he.2))

theorem outside (p : Nat.Primes) (hp : p ∉ Goldbach.Cyclotomic.AtPrism.ramified E) :
    (∫ u, primeTime E U R L p 0 u) = 0 := by
  simp only [zero_rate, cross_zero E p.val _ _ (mt (mem_ramified E p).mpr hp), zero_div,
    integral_zero]

theorem sq_all : Integrable (sqRate U) := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  obtain ⟨B,h⟩ := LatticeData.common p Unit (fun _ => ι) (fun _ => U)
  have hle : B.mesh.whole.lo ≤ B.mesh.upper := by
    have hm := Region.mono p B.mesh.whole.pos (Nat.zero_le B.N)
    change B.mesh.whole.lo ≤ Region.edge p B.mesh.whole.lo B.N
    simpa only [Region.edge, OAI.NumberTheory.Beal.Jets.factor, pow_zero, one_mul] using hm
  have ho := vector_on U (a := B.mesh.whole.lo) (b := B.mesh.upper)
    (fun i => ⟨(h ()).1 i,(h ()).2.1 i⟩)
  apply ((step_vector U).map (fun x => ∑ g, (x g)^2)).integrable B.mesh.whole.pos hle
  intro u hu
  simp [ho u hu]

variable (M : ℕ) [Fact M.Prime]

theorem equal_balance (H : Finset Nat.Primes) (hr : Goldbach.Cyclotomic.AtPrism.ramified E ⊆ H)
    (h : ∀ p ∈ H, ∀ w : PPlace E p.val, (L w.val).covers U) :
    (meshSlots E M T R L).realCost (vector U) =
      logDiscr E / 2 * (∫ u, sqRate U u) -
      ∑ p ∈ H, ∫ u, primeTime E U R L p 0 u := by
  have hi (p) (hp : p ∈ Goldbach.Cyclotomic.AtPrism.ramified E) := (prime_eval E U R L p (h p (hr hp)) 0).1
  have he : (fun u =>
      (meshSlots E M T R L).actualAt E M u (vector U u) / u^2) =
      fun u => logDiscr E / 2 * sqRate U u - ∑ p ∈ Goldbach.Cyclotomic.AtPrism.ramified E, primeTime E U R L p 0 u := by
    funext u
    unfold meshSlots
    rw [actual_exact, sub_div, mul_div_assoc]
    refine congrArg (fun t => logDiscr E / 2 * sqRate U u - t) ?_
    rw [Finset.sum_coe_sort _ (fun p => crossValue E p.val (families E R p)
      (levels E L p 0 u) 0 (vector U u) (vector U u))]
    simp only [Finset.sum_div, zero_rate]
  unfold Slots.realCost
  rw [he, integral_sub ((sq_all E U).const_mul _) (integrable_finsetSum _ hi),
    integral_const_mul, integral_finsetSum _ hi]
  congr 1
  exact sum_subset hr fun p _ hp => outside E U R L p hp

variable (F : Type) [Field F] [NumberField F] [Algebra F E] [IsGalois ℚ F]
  [IsCyclotomicExtension {M} F E]

theorem off_balance (H : Finset Nat.Primes) (ht : primes T ⊆ H) :
    ((meshSlots E M T R L).toTable F E M).fee (vector U) (vector U) =
      ∑ p ∈ H, ∑ d ∈ gaps T p, ∫ u, primeTime E U R L p d u := by
  unfold meshSlots
  rw [fee_exact]
  trans ∑ p ∈ primes T, ∑ d ∈ gaps T p, ∫ u, primeTime E U R L p d u
  · refine sum_congr rfl fun p _ => sum_congr rfl fun d hd => ?_
    simp only [primeTime, OAI.NumberTheory.Beal.Jets.Mesh.partWeight,
      ite_eq_right (in_gaps.mp hd).1.ne', one_mul, kernel]
  · exact sum_subset ht fun p _ hp => by rw [no_gap T p hp, sum_empty]

variable [LinearOrder Gal(E/ℚ)] (a : ι → ℕ)

theorem finite_balance (H : Finset Nat.Primes) (hr : Goldbach.Cyclotomic.AtPrism.ramified E ⊆ H) (hp : primes T ⊆ H)
    (h : ∀ p ∈ H, ∀ w : PPlace E p.val, (L w.val).covers U)
    (ha : ∀ i, (U i).amp = a i) (ht : Family.capIndex U ≤ T) :
    (meshSlots E M T R L).realCost (vector U) -
      ((meshSlots E M T R L).toTable F E M).fee (vector U) (vector U) =
      logDiscr E / 2 * (∫ u, sqRate U u) - ∑ p ∈ H, bill E U R L p a := by
  rw [equal_balance E U T R L M H hr h, off_balance E U T R L M F H hp, sub_sub]
  congr 1
  rw [← sum_add_distrib]
  exact sum_congr rfl fun p h' => (bill_prime E U T R L p a (h p h') ha ht).symm

theorem bill_zero (p : Nat.Primes) (h : ∀ w : PPlace E p.val, (L w.val).covers U)
    (ha : ∀ i, (U i).amp = a i) (ht : Family.capIndex U ≤ T)
    (hu : ¬ (p.val : ℤ) ∣ discr E) (hp : T < p.val) : bill E U R L p a = 0 := by
  rw [bill_prime E U T R L p a h ha ht, outside E U R L p (mt (mem_ramified E p).mp hu),
    no_gap T p (mt in_primes.mp hp.not_ge), sum_empty, add_zero]

end Goldbach.Carry.Cyc.Fiber.PrimePorts

end

/-!
SPDX-License-Identifier: Apache-2.0

# Book.realize 的实际读数

Book.run 从小素数中去掉标记素数。缺少的账单必须显式补回。
-/
noncomputable section
namespace Goldbach.Carry.Cyc.Fiber.PrimePorts
open NumberField Finset MeasureTheory Goldbach.Cubic.Period Goldbach.Cubic.Period.Arch
open Goldbach.Cyclotomic.AtPrism
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

local instance portFact4 (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (E : Type) [Field E] [NumberField E]

theorem place_weight (p : Nat.Primes) (f : FinPlace E → ℝ) :
    finiteAvg E p.val (fun w => f w.val) = ∑ v ∈ pPlaces E p.val, v.place.weight * f v := by
  rw [finiteAvg, Finset.sum_div]
  refine sum_bij (fun w _ => w.val) ?_ ?_ ?_ ?_
  · exact fun w _ => mem_pPlaces.mpr w.property
  · exact fun _ _ _ _ h => Subtype.ext h
  · exact fun v hv => ⟨⟨v,mem_pPlaces.mp hv⟩,mem_univ _,rfl⟩
  · intro w _
    rw [mul_div_right_comm]
    rfl

variable [IsGalois ℚ E] [LinearOrder Gal(E/ℚ)]
variable {ι : Type} [Fintype ι] (U : ι → Band Gal(E/ℚ))
variable (T : ℕ) (R : Prismatic E) (D : ∀ q : Nat.Primes, ℝ → LatticeData q)
variable (x : ℝ) (a : ι → ℕ) (A : FormData E) (p : Nat.Primes)

def listed : Finset Nat.Primes := (Book.run A.cutoff p.val T).subtype Nat.Prime

theorem in_listed (q : Nat.Primes) :
    q ∈ listed E T A p ↔ q.val ∈ Book.run A.cutoff p.val T := by
  change (⟨q.val,q.property⟩ : {n : ℕ // n.Prime}) ∈
    (Book.run A.cutoff p.val T).subtype Nat.Prime ↔ _
  rw [mem_subtype]

theorem book_sum :
    ∑ q ∈ listed E T A p, bill E U R (atParam E D x) q a =
      Book.total (Book.run A.cutoff p.val T) (LatticeData.amount D R x U a) := by
  change _ = ∑ v ∈ Book.above E (Book.run A.cutoff p.val T), v.place.weight * LatticeData.amount D R x U a v
  rw [Book.fibers]
  refine sum_bij (fun q _ => q.val) ?_ ?_ ?_ ?_
  · exact fun q h => (in_listed E T A p q).mp h
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro q h
    let r : Nat.Primes := ⟨q,Book.prime_run q h⟩
    exact ⟨r,(in_listed E T A p r).mpr h,rfl⟩
  · exact fun q _ => place_weight E q (LatticeData.amount D R x U a)

def correction :=
  if p ∈ listed E T A p then 0 else bill E U R (atParam E D x) p a

theorem correction_zero (h : (D p x).covers U)
    (ha : ∀ i, (U i).amp = a i) (ht : Family.capIndex U ≤ T)
    (hu : ¬ (p.val : ℤ) ∣ discr E) (hp : T < p.val) :
    correction E U T R D x a A p = 0 := by
  unfold correction
  split
  · rfl
  · apply bill_zero E U T R (atParam E D x) a p _ ha ht hu hp
    intro w
    change (D w.val.resPrime x).covers U
    rwa [show w.val.resPrime = p from Subtype.ext w.property]

variable (F : Type) [Field F] [NumberField F] [Algebra F E] [IsGalois ℚ F]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]

theorem book_actual {τ : Type*} [Fintype τ] (c : τ → Gal(E/ℚ)) (hc : ∀ i, c i*c i = 1)
    (ha : ∀ i, (U i).amp = a i) (hs : ∀ q, (D q x).covers U)
    (ht : Family.capIndex U ≤ T)
    (hd : ∀ q : ℕ, q.Prime → A.cutoff < q → ¬ (q:ℤ) ∣ discr E) :
    (meshSlots E M T R (atParam E D x)).actual F c hc U =
      archGamma c hc U + logDiscr E / 2 * (∫ u, sqRate U u) -
        (Book.data D R A p.val).J x U - correction E U T R D x a A p := by
  let H : Finset Nat.Primes := insert p (listed E T A p)
  have hh (q : Nat.Primes) (hq : q.val ≤ A.cutoff ∨ q.val ≤ T) : q ∈ H := by
    by_cases he : q = p
    · exact mem_insert.mpr (Or.inl he)
    refine mem_insert.mpr (Or.inr ((in_listed E T A p q).mpr (mem_union.mpr ?_)))
    by_cases hb : A.cutoff < q.val
    · exact Or.inl (mem_filter.mpr ⟨mem_Iic.mpr (hq.resolve_left hb.not_ge),q.property,hb⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_Iic.mpr (le_of_not_gt hb),q.property,
        fun e => he (Subtype.ext e)⟩)
  have hr : Goldbach.Cyclotomic.AtPrism.ramified E ⊆ H := fun q hq => hh q (Or.inl (le_of_not_gt fun he =>
    hd q.val q.property he ((mem_ramified E q).mp hq)))
  have ht' : primes T ⊆ H := fun q hq => hh q (Or.inr (in_primes.mp hq))
  have he : ∑ q ∈ H, bill E U R (atParam E D x) q a =
      correction E U T R D x a A p + ∑ q ∈ listed E T A p, bill E U R (atParam E D x) q a := by
    by_cases hi : p ∈ listed E T A p
    · rw [show H = listed E T A p from Finset.insert_eq_of_mem hi,
        correction,ite_eq_left hi,zero_add]
    · unfold H
      rw [sum_insert hi,correction,ite_eq_right hi]
  rw [book_sum, Book.realize D R A p.val x U a ha hs ht hd] at he
  rw [Slots.actual, add_sub_assoc,
    finite_balance E U T R (atParam E D x) M F a H hr ht' (fun _ _ w => hs w.val.resPrime) ha ht, he]
  ring


/-- 同标签不重叠时，与原账本的 W 精确对接。 -/
theorem book_W (ha : ∀ i, (U i).amp = a i) (hs : ∀ q, (D q x).covers U)
    (ht : Family.capIndex U ≤ T)
    (hd : ∀ q : ℕ, q.Prime → A.cutoff < q → ¬ (q:ℤ) ∣ discr E)
    (hc : A.disc = logDiscr E) (hu : DisjointTags U) :
    (Book.data D R A p.val).W x U =
      (meshSlots E M T R (atParam E D x)).actual F A.conj A.invol U +
        correction E U T R D x a A p := by
  have he := (Book.data D R A p.val).balance x U
  change _ = archGamma A.conj A.invol U + A.disc * sqMass U / 2 at he
  rw [hc] at he
  rw [book_actual E U T R D x a A p F M A.conj A.invol ha hs ht hd, sqRate_eval hu]
  linarith only [he]

/-- 未列素数也有真实非负账单，故不能事先将它静默删去。 -/
theorem correction_nonneg (ha : ∀ i, (U i).amp = a i) (hs : ∀ q, (D q x).covers U)
    (ht : Family.capIndex U ≤ T) :
    0 ≤ correction E U T R D x a A p := by
  have hv (u : ℝ) (g : Gal(E/ℚ)) : 0 ≤ vector U u g := by
    change 0 ≤ ∑ i, Arch.Far.readBand (U i) g u
    refine sum_nonneg fun i _ => ?_
    unfold Arch.Far.readBand
    split
    · rw [ha i]
      positivity
    · exact le_rfl
  have hn (j : ℕ) : 0 ≤ ∫ u, primeTime E U R (atParam E D x) p j u := by
    unfold primeTime kernel
    refine integral_nonneg fun u => div_nonneg (mul_nonneg ?_ ?_) (sq_nonneg _)
    · unfold OAI.NumberTheory.Beal.Jets.Mesh.partWeight
      split <;> norm_num
    · exact cross_nonneg E p.val _ _ j _ _ (hv _) (hv _)
  unfold correction
  split
  · exact le_rfl
  · rw [bill_prime E U T R (atParam E D x) p a (fun w => hs w.val.resPrime) ha ht]
    exact add_nonneg (hn 0) (sum_nonneg fun d _ => hn d)

end Goldbach.Carry.Cyc.Fiber.PrimePorts
end
end FileRieszPortSlots

section FileRieszBookRows
/-!
SPDX-License-Identifier: Apache-2.0

# 固定有限处表与可移动补段

母带和存储行只改振幅。为它们和远处的补段共同切网格时，固定每个
网格的左端点，允许改变层数和周期内的细分。这样原行始终读同一低槽。
实际账本采用 RieszPortSlots 的局部度数权重与标记素数修正。
-/

noncomputable section

namespace Goldbach.Carry.Cyc.Fiber.RealBook
open NumberField Finset Filter
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.Arch.Far
open Goldbach.Cubic.Period.Arch.Carry (Input)
open Goldbach.Cyclotomic.AtPrism
open Assembly
open scoped Classical

section Shapes
variable {G : Type} {ι κ : Type} {M : ℕ} [Fact M.Prime]

def Whole (U : ι → Band G) : Prop :=
  DisjointTags U ∧ ∀ i, ∃ n : ℕ, (U i).amp = n

theorem Whole.natural {U : ι → Band G} (h : Whole U) :
    ∃ a : ι → ℕ, ∀ i, (U i).amp = a i :=
  ⟨fun i => (h.2 i).choose, fun i => (h.2 i).choose_spec⟩

theorem whole_single (S : Band G) (h : S.amp = 1) : Whole (single S) := by
  refine ⟨fun i j ne => (ne (Subsingleton.elim i j)).elim, fun _ => ⟨1, ?_⟩⟩
  change S.amp = ((1:ℕ):ℝ)
  rw [h,Nat.cast_one]

variable [Fintype G] (P : Input G M)

theorem node_disjoint (b a : ℝ) :
    DisjointTags (node P.S P.table.band b a) := by
  rintro (i|i) (j|j) ne ht
  · exact (ne (congrArg Sum.inl (Subsingleton.elim i j))).elim
  · exact Or.inl (P.setup.gap.le.trans (P.same_start j ht.symm))
  · exact Or.inr (P.setup.gap.le.trans (P.same_start i ht))
  · exact P.table.disjoint i j (fun h => ne (congrArg Sum.inr h)) ht

theorem bands_disjoint : DisjointTags P.bands := node_disjoint P 1 1

theorem whole_node {b a : ℝ} (hb : ∃ n : ℕ, b = n) (ha : ∃ n : ℕ, a = n) :
    Whole (node P.S P.table.band b a) := by
  refine ⟨node_disjoint P b a, ?_⟩
  rintro (i|i)
  · change ∃ n : ℕ, b * P.S.amp = n
    rw [P.unit, mul_one]
    exact hb
  · change ∃ n : ℕ, a * (P.table.band i).amp = n
    rw [P.table.amp, mul_one]
    exact ha

theorem whole_bands : Whole P.bands :=
  whole_node P ⟨1, Nat.cast_one.symm⟩ ⟨1, Nat.cast_one.symm⟩


omit [Fintype G] in
theorem whole_boost {U : ι → Band G} (h : Whole U) {c : ℝ} (hc : ∃ n : ℕ, c = n) :
    Whole (boost c U) := by
  refine ⟨fun i j ne ht => h.1 i j ne ht, fun i => ?_⟩
  obtain ⟨a,ha⟩ := hc
  obtain ⟨b,hb⟩ := h.2 i
  exact ⟨a*b, show c * (U i).amp = _ by rw [ha,hb,Nat.cast_mul]⟩

end Shapes

section Stair
private theorem height_nat (m : ℕ) : ∃ n : ℕ, Dyadic.height m = n := by
  refine ⟨2^(m/2+1), ?_⟩
  simp [Dyadic.height]

theorem step_nat (m i J k : ℕ) (hj : 0 < J) (hk : k ≤ J) :
    ∃ n : ℕ, Far.level (J * Dyadic.height m) (J * Dyadic.height i) J k = n := by
  obtain ⟨u,hu⟩ := height_nat m
  obtain ⟨v,hv⟩ := height_nat i
  refine ⟨(J-k)*u+k*v, ?_⟩
  have hj' : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  rw [hu,hv,Far.level,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hk]
  field_simp
  ring

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (hd : ¬ (M:ℤ) ∣ discr F) {m : ℕ} (t : ℕ → Gal(F/ℚ)) (r : ℕ → ℝ)
  (hr : Dyadic.Cuts m r) (hM : 7 ≤ M) (X : ℝ) (J : ℕ)

omit [IsGalois ℚ E] in
theorem final_disjoint (L : ℝ) : DisjointTags (finalBand F E M hd t r hr L) := by
  apply copies_disjoint
  exact fun i j hij ht => Dyadic.steps_disjoint t r hr i j hij ht

theorem whole_final : Whole (finalBand F E M hd t r hr J) := by
  refine ⟨final_disjoint F E M hd t r hr J, fun i => ?_⟩
  obtain ⟨n,hn⟩ := height_nat i.2.val
  refine ⟨J*n, ?_⟩
  change (J : ℝ) * Dyadic.height i.2.val = _
  rw [hn,Nat.cast_mul]

theorem whole_store (hj : 0 < J) (i : indexes F E M hd t r hr) (k : ℕ) (hk : k < J) :
    let P := Assembly.grid F E M hd t r hr hM X i
    let b := Far.level (J * Dyadic.height m) (bill F E M hd t r hr J i) J
    Whole (node P.S P.table.band (b k) (b (k+1))) := by
  intro P b
  exact whole_node P (step_nat m i.val.2.val J k hj hk.le)
    (step_nat m i.val.2.val J (k+1) hj hk)

end Stair

section Rows
variable {G I : Type} {J : ℕ}

abbrev RowIndex (I : Type) (J : ℕ) := (Unit ⊕ (I × Fin J)) ⊕ (I ⊕ (I × Fin J))

def rows (d : Ledger G I J) : RowIndex I J → Line G :=
  Sum.elim d.result d.leaf

def cap (U : Line G) :=
  letI := U.finite
  Family.capIndex U.terms

variable [Fintype I] (U : I → Line G)

def limit := univ.sup fun i => cap (U i)

theorem cap_le (i : I) : cap (U i) ≤ limit U :=
  le_sup (f := fun j => cap (U j)) (mem_univ i)

def CoversAll {q : Nat.Primes} (B : LatticeData q) : Prop :=
  ∀ i, B.covers (U i).terms

abbrev Schedule := ∀ q : Nat.Primes, ℝ → LatticeData q

structure Stable (D : Schedule) : Prop where
  cover : ∀ q x, CoversAll U (D q x)
  start : ∀ q x, (D q x).mesh.whole.lo = (D q 0).mesh.whole.lo

def shiftLine (u : Line G) (x : ℝ) : Line G :=
  ⟨u.shape, u.finite, Family.shifted u.terms x⟩

end Rows

section Partition
open OAI.NumberTheory.Beal.Jets

/-- 用 GBMesh.Mesh.exists_mesh 的切割法保留指定的正左端点。
    起点不随覆盖区间的上界变化。 -/
theorem from_base {ι : Type} [Fintype ι] (p : Nat.Primes) (lo hi : ι → ℝ)
    {l : ℝ} (hl : 0 < l) (hmin : ∀ i, l ≤ lo i) :
    ∃ B : LatticeData p, B.mesh.whole.lo = l ∧ B.mesh.Aligned lo hi := by
  obtain ⟨r,hr⟩ := (Set.finite_range hi).bddAbove
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (r/l) (prime_gt p)
  rw [div_lt_iff₀ hl] at hN
  let f (x : ι × Fin N) := lo x.1 / OAI.NumberTheory.Beal.Jets.factor p x.2.val
  let g (x : ι × Fin N) := hi x.1 / OAI.NumberTheory.Beal.Jets.factor p x.2.val
  let C := univ.image f ∪ univ.image g
  let I := Strip.period p l hl
  obtain ⟨D,hD,⟨F⟩⟩ := OAI.NumberTheory.Beal.Band.refine_cuts I C
  let A : Mesh p N D := ⟨I,rfl,F.cell,F.inside,F.sep,F.cover⟩
  refine ⟨⟨N,D,hD,A⟩,rfl,hmin,fun i => (hr ⟨i,rfl⟩).trans hN.le,?_⟩
  intro i s d x hx
  have hp := factor_pos p s.val
  have hx' : x / OAI.NumberTheory.Beal.Jets.factor p s.val ∈ F.cell d :=
    (OAI.NumberTheory.Beal.Band.mem_scale _ _ hp).mp hx
  have hf : lo i / OAI.NumberTheory.Beal.Jets.factor p s.val ∈ C :=
    mem_union_left _ (mem_image.mpr ⟨(i,s),mem_univ _,rfl⟩)
  have hg : hi i / OAI.NumberTheory.Beal.Jets.factor p s.val ∈ C :=
    mem_union_right _ (mem_image.mpr ⟨(i,s),mem_univ _,rfl⟩)
  have ha := F.stable d _ hf _ hx'
  have hb := F.stable d _ hg _ hx'
  rw [div_le_div_iff_of_pos_right hp,div_le_iff₀' hp] at ha hb
  rw [Set.mem_Ico,Set.mem_Ico,← not_le,← not_le (a := hi i)]
  exact and_congr ha (not_congr hb)

end Partition

section Plan
variable {G I H : Type} [Fintype I] [Fintype H]

theorem bottom (U : I → Line G) :
    ∃ l : ℝ, 0 < l ∧ ∀ i j, l ≤ ((U i).terms j).lo := by
  let _ : ∀ i, Fintype (U i).shape := fun i => (U i).finite
  let f : (Σ i, (U i).shape) → ℝ := fun z => ((U z.1).terms z.2).lo
  let S := insert 1 (univ.image f)
  have hn : S.Nonempty := ⟨1, mem_insert_self ..⟩
  refine ⟨S.min' hn, ?_, fun i j => min'_le S (f ⟨i,j⟩)
    (mem_insert_of_mem (mem_image_of_mem f (mem_univ _)))⟩
  rcases mem_insert.mp (min'_mem S hn) with h|h
  · rw [h]
    exact one_pos
  · obtain ⟨z,_,hz⟩ := mem_image.mp h
    rw [← hz]
    exact ((U z.1).terms z.2).pos

theorem common_from (U : I → Line G) (q : Nat.Primes) {l : ℝ} (hl : 0 < l)
    (hb : ∀ i j, l ≤ ((U i).terms j).lo) :
    ∃ B : LatticeData q, B.mesh.whole.lo = l ∧ CoversAll U B := by
  let _ : ∀ i, Fintype (U i).shape := fun i => (U i).finite
  let f : (Σ i, (U i).shape) → Band G := fun z => (U z.1).terms z.2
  obtain ⟨B,hB,h⟩ := from_base q (fun z => (f z).lo) (fun z => (f z).hi)
    hl (fun z => hb z.1 z.2)
  exact ⟨B,hB,fun i => ⟨fun j => h.1 ⟨i,j⟩,fun j => h.2.1 ⟨i,j⟩,
    fun j => h.2.2 ⟨i,j⟩⟩⟩

/-- 固定原行，可另外指定任意异构有限族的补段。推远至 x ≥ 1 时
    全部被覆盖，即使不同补段的标签和形状彼此无关。 -/
theorem schedule (U : I → Line G) (V : H → Line G) :
    ∃ D : Schedule, Stable U D ∧
      ∀ q x, 1 ≤ x → ∀ i, (D q x).covers (Family.shifted (V i).terms x) := by
  obtain ⟨l,hl,hb⟩ := bottom (Sum.elim U V)
  have ex (q : Nat.Primes) (x : ℝ) : ∃ B : LatticeData q,
      B.mesh.whole.lo = l ∧ CoversAll U B ∧
      (1 ≤ x → ∀ i, B.covers (Family.shifted (V i).terms x)) := by
    let W := Sum.elim U (fun i => shiftLine (V i) (max 1 x))
    have hw : ∀ i j, l ≤ ((W i).terms j).lo := by
      rintro (i|i) j
      · exact hb (.inl i) j
      · change l ≤ (Family.shifted (V i).terms (max 1 x) j).lo
        have hp : 0 < max 1 x := one_pos.trans_le (le_max_left ..)
        simp only [Family.shifted, dite_eq_left hp, Band.move]
        exact (hb (.inr i) j).trans
          (le_mul_of_one_le_right ((V i).terms j).pos.le (le_max_left ..))
    obtain ⟨B,hB,h⟩ := common_from W q hl hw
    refine ⟨B,hB,fun i => h (.inl i),fun hx i => ?_⟩
    have hh : B.covers (Family.shifted (V i).terms (max 1 x)) := h (.inr i)
    rwa [max_eq_right hx] at hh
  choose D h using ex
  exact ⟨D,⟨fun q x => (h q x).2.1,fun q x => (h q x).1.trans (h q 0).1.symm⟩,
    fun q x => (h q x).2.2⟩

variable {ι κ : Type} {q : Nat.Primes} {U : ι → Band G} {V : κ → Band G}

theorem cover_join {B : LatticeData q} {x : ℝ} (hu : B.covers U)
    (hv : B.covers (Family.shifted V x)) : B.covers (Family.joined U V x) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i|i)
    · exact hu.1 i
    · exact hv.1 i
  · rintro (i|i)
    · exact hu.2.1 i
    · exact hv.2.1 i
  · rintro (i|i)
    · exact hu.2.2 i
    · exact hv.2.2 i

theorem cover_boost {B : LatticeData q} (h : B.covers U) (a : ℝ) :
    B.covers (boost a U) := h

theorem disjoint_join [Fintype ι] [Fintype κ] (hu : DisjointTags U) (hv : DisjointTags V) :
    ∀ᶠ x : ℝ in atTop, DisjointTags (Family.joined U V x) := by
  have h : ∀ᶠ x : ℝ in atTop, ∀ i j, (U i).hi ≤ (V j).lo * x :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (eventually_ge_atTop ((U i).hi / (V j).lo)).mono fun _ hx =>
        (div_le_iff₀' (V j).pos).mp hx
  filter_upwards [eventually_gt_atTop (0:ℝ), h] with x hx hs
  rintro (i|i) (j|j) ne ht
  · exact hu i j (fun he => ne (congrArg Sum.inl he)) ht
  · exact Or.inl (by simpa [Family.joined, Family.shifted, hx, Band.move] using hs i j)
  · exact Or.inr (by simpa [Family.joined, Family.shifted, hx, Band.move] using hs j i)
  · simp only [Family.joined, Sum.elim_inr, Family.shifted, dite_eq_left hx, Band.move] at ht ⊢
    exact (hv i j (fun he => ne (congrArg Sum.inr he)) ht).imp
      (fun h => mul_le_mul_of_nonneg_right h hx.le) (fun h => mul_le_mul_of_nonneg_right h hx.le)

end Plan

section Identical
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets (Prism)
open PrimePorts

/-- 两个网格可以有不同的层数和内部分割。共同覆盖内只需对齐起点。 -/
theorem same_level {q : Nat.Primes} {B C : LatticeData q}
    (hs : B.mesh.whole.lo = C.mesh.whole.lo) (d : ℕ) {u : ℝ}
    (hb : u ∈ Set.Ico B.mesh.whole.lo B.mesh.upper)
    (hc : u ∈ Set.Ico C.mesh.whole.lo C.mesh.upper) :
    PrimePorts.level B d u = PrimePorts.level C d u := by
  obtain ⟨r,a,ha⟩ := B.mesh.slab_cover hb
  obtain ⟨s,b,hb'⟩ := C.mesh.slab_cover hc
  have hr : u ∈ PrimePorts.cell B r := B.mesh.slab_in r a ha
  have ht : u ∈ PrimePorts.cell C s := C.mesh.slab_in s b hb'
  have he : r.val = s.val := by
    apply le_antisymm
    · apply PrimePorts.active C s ht
      rw [← hs]
      exact hr.1
    · apply PrimePorts.active B r hr
      rw [hs]
      exact ht.1
  rw [level_on B d r a ha, level_on C d s b hb', he]

variable (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
variable (v : FinPlace E) (P : Prism v.resPrime E) {B C : LatticeData v.resPrime}
variable {ι : Type} [Fintype ι] (U : ι → Band Gal(E/ℚ))

theorem place_same (hs : B.mesh.whole.lo = C.mesh.whole.lo)
    (hb : B.covers U) (hc : C.covers U) (d : ℕ) :
    placeTime E v P B d U = placeTime E v P C d U := by
  funext u
  rw [place_time_sum, place_time_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  by_cases hi : u ∈ Set.Ico (U i).lo (U i).hi
  · have he := same_level hs d (u := u)
      ⟨(hb.1 i).trans hi.1,hi.2.trans_le (hb.2.1 i)⟩
      ⟨(hc.1 i).trans hi.1,hi.2.trans_le (hc.2.1 i)⟩
    unfold pairTime localKernel
    rw [he]
  · simp [pairTime,amplitude,hi]

variable [LinearOrder Gal(E/ℚ)] (a : ι → ℕ)

theorem average_same (hs : B.mesh.whole.lo = C.mesh.whole.lo)
    (hb : B.covers U) (hc : C.covers U) (ha : ∀ i, (U i).amp = a i) :
    LatticeData.averaged v P B U a = LatticeData.averaged v P C U a := by
  let T := Family.capIndex U
  rw [averaged_gaps E v P B U T a hb ha le_rfl, averaged_gaps E v P C U T a hc ha le_rfl]
  simp_rw [place_same E v P U hs hb hc]

variable (R : Prismatic E) (D : Schedule) (A : FormData E) (p : Nat.Primes)

/-- 外参只改变原行之外的网格。账本主项和原行额外项均保持。 -/
theorem W_fixed (x : ℝ) (ha : ∀ i, (U i).amp = a i)
    (h : ∀ q y, (D q y).covers U)
    (hs : ∀ q, (D q x).mesh.whole.lo = (D q 0).mesh.whole.lo)
    (hd : ∀ q : ℕ, q.Prime → A.cutoff < q → ¬ (q:ℤ) ∣ discr E) :
    (Book.data D R A p.val).W x U = (Book.data D R A p.val).W 0 U := by
  have he : LatticeData.amount D R x U a = LatticeData.amount D R 0 U a := by
    funext w
    exact average_same E w (R w) U a (hs _) (h _ x) (h _ 0) ha
  let b := Book.data D R A p.val
  have hj : b.J x U = b.J 0 U := by
    have hm := Book.realize D R A p.val x U a ha (fun q => h q x)
      (le_refl (Family.capIndex U)) hd
    rw [he, Book.realize D R A p.val 0 U a ha (fun q => h q 0) le_rfl hd] at hm
    exact add_right_cancel hm.symm
  have he' := (b.balance x U).trans (b.balance 0 U).symm
  rw [hj] at he'
  exact add_left_cancel he'

end Identical

section Marker

/-- 留给上层的标记是真实未分歧的恒等 Frobenius 素数，阈值可任意增大。 -/
theorem marker (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (T N : ℕ) :
    ∃ p : Nat.Primes, T < p.val ∧ N < p.val ∧ ¬ (p.val:ℤ) ∣ discr E ∧
      ∃ Q : Ideal (𝓞 E), Q ∈ (Ideal.span {(p.val:ℤ)}).primesOver (𝓞 E) ∧
        IsArithFrobAt ℤ (1 : Gal(E/ℚ)) Q := by
  obtain ⟨p,hp,hl,hu,hq⟩ := Goldbach.Cubic.Primes.large_prime E (max T N) 1
  exact ⟨⟨p,hp⟩,(le_max_left ..).trans_lt hl,(le_max_right ..).trans_lt hl,hu,hq⟩


/-- 可先定整批原行的包围区间，再为它选完全分裂标记素数。
    这使周期 [l,p·l) 对所有原行留出严格余量。 -/
theorem window (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    {I : Type} [Fintype I] (U : I → Line Gal(E/ℚ)) (T N : ℕ) :
    ∃ (l : ℝ) (p : Nat.Primes), 0 < l ∧ T < p.val ∧ N < p.val ∧
      ¬ (p.val:ℤ) ∣ discr E ∧
      (∀ i j, l < ((U i).terms j).lo ∧ ((U i).terms j).hi < p.val * l) ∧
      ∃ Q : Ideal (𝓞 E), Q ∈ (Ideal.span {(p.val:ℤ)}).primesOver (𝓞 E) ∧
        IsArithFrobAt ℤ (1 : Gal(E/ℚ)) Q := by
  obtain ⟨b,hb,hmin⟩ := bottom U
  let _ : ∀ i, Fintype (U i).shape := fun i => (U i).finite
  let f : (Σ i, (U i).shape) → ℝ := fun z => ((U z.1).terms z.2).hi
  obtain ⟨r,hr⟩ := (Set.finite_range f).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt (r / (b / 2))
  obtain ⟨p,hp,hN,hu,hQ⟩ := marker E T (max N n)
  have hl : 0 < b / 2 := half_pos hb
  have hi : r < (p.val:ℝ) * (b / 2) := (div_lt_iff₀ hl).mp
    (hn.trans (Nat.cast_lt.mpr ((le_max_right N n).trans_lt hN)))
  refine ⟨b/2,p,hl,hp,(le_max_left N n).trans_lt hN,hu,fun i j => ?_,hQ⟩
  have hle : f ⟨i,j⟩ ≤ r := hr ⟨⟨i,j⟩,rfl⟩
  exact ⟨(half_lt_self hb).trans_le (hmin i j),hle.trans_lt hi⟩

end Marker

section Pay
open Goldbach.Cyclotomic
open PrimePorts (Prismatic meshSlots atParam book_W correction_zero)

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (e : Gal(E/ℚ) ≃ (E →+* ℂ)) (K : ℕ)

/-- 枚举无穷位由使用者指定，有限处归一化保持不变。 -/
def mainData : FormData E where
  cutoff := K
  disc := logDiscr E
  conj g := conjugation F E M (e g)
  invol g := reflection F E M (e g)

theorem reindex {ι : Type} [Fintype ι] (U : ι → Band Gal(E/ℚ)) :
    archGamma (mainData F E M e K).conj (mainData F E M e K).invol U =
      archGamma (conjugation F E M) (reflection F E M) U := by
  unfold archGamma
  rw [Fintype.card_congr e]
  exact congrArg (fun z : ℝ => z / (2 * Fintype.card (E →+* ℂ) : ℝ))
    (e.sum_comp fun i => (arch (conjugation F E M i) (reflection F E M i) gamma0).onBands U)

variable (R : Prismatic E) (D : Schedule) (T : ℕ) (p : Nat.Primes)

def fixedSlots : Slots E M := meshSlots E M T R (atParam E D 0)

omit [IsGalois ℚ E] in
theorem fit_to {n : ℕ} (h : n ≤ T) :
    Goldbach.Carry.Cyc.Raw.Covers n (fixedSlots E M R D T).terms := by
  intro j hj hpow
  exact PrimePorts.mesh_covers E M T R (atParam E D 0) j
    (Icc_subset_Icc_right h hj) hpow

variable [LinearOrder Gal(E/ℚ)]

def reading := Book.data D R (mainData F E M e K) p.val

theorem line_quote {I : Type} [Fintype I] (U : I → Line Gal(E/ℚ))
    (hs : Stable U D) (ht : limit U ≤ T) (hk : (discr E).natAbs ≤ K)
    (hp : T < p.val) (hu : ¬ (p.val:ℤ) ∣ discr E)
    (i : I) (hw : Whole (U i).terms) (x : ℝ) :
    letI := (U i).finite
    (reading F E M e K R D p).W x (U i).terms =
      (fixedSlots E M R D T).actual F (conjugation F E M) (reflection F E M) (U i).terms := by
  let _ := (U i).finite
  let A := mainData F E M e K
  obtain ⟨a,ha⟩ := hw.natural
  have hd : ∀ q : ℕ, q.Prime → A.cutoff < q → ¬ (q:ℤ) ∣ discr E :=
    fun _ _ h => unramified_of_large E (hk.trans_lt h)
  have hT : Family.capIndex (U i).terms ≤ T := (cap_le U i).trans ht
  have h : ∀ q y, (D q y).covers (U i).terms := fun q y => hs.cover q y i
  unfold reading fixedSlots
  rw [W_fixed E (U i).terms a R D A p x ha h (fun q => hs.start q x) hd,
    book_W E (U i).terms T R D 0 a A p F M ha (fun q => h q 0) hT hd rfl hw.1,
    correction_zero E (U i).terms T R D 0 a A p (h p 0) ha hT hu hp, add_zero]
  unfold Slots.actual
  rw [reindex]

end Pay

section Apply
open Goldbach.Cyclotomic
open PrimePorts (Prismatic)

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (hd : ¬ (M:ℤ) ∣ discr F) {m : ℕ} (t : ℕ → Gal(F/ℚ)) (r : ℕ → ℝ)
  (hr : Dyadic.Cuts m r) (hM : 7 ≤ M) (X : ℝ) (J : ℕ)

abbrev trialRows :=
  rows (Assembly.actual F E M hd t r hr hM J X (J * Dyadic.height m) J)


/-- 账本第二组行所乘的整系数，允许最后一级直接等于目标权。 -/
theorem factor_nat (hj : 0 < J) (z : indexes F E M hd t r hr ⊕
    (indexes F E M hd t r hr × Fin J)) :
    ∃ n : ℕ, (Assembly.actual F E M hd t r hr hM J X (J * Dyadic.height m) J).factor z = n := by
  rcases z with i | ⟨i,k⟩
  · obtain ⟨n,hn⟩ := height_nat m
    refine ⟨J*n, ?_⟩
    change (J : ℝ) * Dyadic.height m = _
    rw [hn,Nat.cast_mul]
  · exact step_nat m i.val.2.val J (k.val+1) hj k.isLt

theorem all_whole (hj : 0 < J) :
    ∀ z, Whole ((trialRows F E M hd t r hr hM X J) z).terms := by
  rintro ((u|⟨i,k⟩)|(i|⟨i,k⟩))
  · exact whole_final F E M hd t r hr J
  · exact whole_store F E M hd t r hr hM X J hj i k.val k.isLt
  · exact whole_single _ (Assembly.grid F E M hd t r hr hM X i).unit
  · exact whole_bands (Assembly.grid F E M hd t r hr hM X i)

/-- 同一个整数控制原行读数、所有储存层的单片覆盖与末行覆盖。 -/
def threshold : ℕ :=
  max (limit (trialRows F E M hd t r hr hM X J))
    (max (univ.sup fun i : indexes F E M hd t r hr =>
        ⌊X / (pieceAt F E M hd t r hr hM i).S.lo⌋₊)
      (Return.bandCut (times J (Dyadic.steps t r hr)) (times J (Dyadic.steps t r hr))))

variable (R : Prismatic E) (D : Schedule) (T : ℕ)

theorem all_fit (ht : threshold F E M hd t r hr hM X J ≤ T) :
    (∀ i, (pieceAt F E M hd t r hr hM i).fit E M X (fixedSlots E M R D T)) ∧
    cutsEnough F E M t r hr J (fixedSlots E M R D T) := by
  have he := PrimePorts.mesh_piecewise E M T R (PrimePorts.atParam E D 0)
  unfold threshold at ht
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (max_le_iff.mp ht).2
  refine ⟨fun i => ⟨he, fit_to E M R D T ?_⟩,⟨he,fit_to E M R D T h₂⟩⟩
  exact (le_sup (f := fun i : indexes F E M hd t r hr =>
    ⌊X / (pieceAt F E M hd t r hr hM i).S.lo⌋₊) (mem_univ i)).trans h₁

variable [LinearOrder Gal(E/ℚ)] (e : Gal(E/ℚ) ≃ (E →+* ℂ)) (K : ℕ) (p : Nat.Primes)

/-- 原行共用一张固定表。对每个外参同时成立，非仅逐项选取子列。 -/
theorem all_quotes (hj : 0 < J) (hs : Stable (trialRows F E M hd t r hr hM X J) D)
    (ht : threshold F E M hd t r hr hM X J ≤ T)
    (hk : (discr E).natAbs ≤ K) (hp : T < p.val) (hu : ¬ (p.val:ℤ) ∣ discr E) (x : ℝ) :
    let b := reading F E M e K R D p
    let s := fixedSlots E M R D T
    b.W x (finalBand F E M hd t r hr J) =
      s.actual F (conjugation F E M) (reflection F E M) (finalBand F E M hd t r hr J) ∧
    ∀ i k, k < J →
      let P := Assembly.grid F E M hd t r hr hM X i
      let w := Far.level (J * Dyadic.height m) (bill F E M hd t r hr J i) J
      let u := node P.S P.table.band (w k) (w (k+1))
      b.W x u = s.actual F (conjugation F E M) (reflection F E M) u ∧
      b.W x P.bands = s.actual F (conjugation F E M) (reflection F E M) P.bands := by
  unfold threshold at ht
  have eq := fun z => line_quote F E M e K R D T p _ hs (max_le_iff.mp ht).1 hk hp hu z
    (all_whole F E M hd t r hr hM X J hj z) x
  exact ⟨eq (.inl (.inl ())),fun i k h => ⟨eq (.inl (.inr (i,⟨k,h⟩))),
    eq (.inr (.inr (i,⟨k,h⟩)))⟩⟩

end Apply
end Goldbach.Carry.Cyc.Fiber.RealBook
end
end FileRieszBookRows

section FileRieszWiring
/-!
SPDX-License-Identifier: Apache-2.0

# 整数进位所需的一个固定可逆变换

每层接入一条母行，较小的一项送往下一层，较大的一项留在本层。
不同标签的末行再逐个取大。只有末端的数值需要互斥；行的排列、
可逆变换以及深度的先后关系从头到尾不依赖实数槽的位置。
-/

noncomputable section
namespace Goldbach.Arithmetic.Mixer
open Finset Sum
open scoped Classical

section Rename

variable {B D : Type} [Fintype B] [Fintype D] (M : Mixer B) (e : B ≃ D)

/-- 行坐标改名时，两个方向都同时搬运。 -/
def renamed : Mixer D where
  root := e M.root
  rank i := M.rank (e.symm i)
  center := by simp [M.center]
  order q i := M.order (q ∘ e) (e.symm i)
  act A := ((AddEquiv.arrowCongr e.symm (AddEquiv.refl A)).trans (M.act A)).trans
    (AddEquiv.arrowCongr e (AddEquiv.refl A))
  vary A _ q x i := M.vary A (q ∘ e) (x ∘ e) (e.symm i)
  balance q w := by
    calc
      _ = ∑ i, w (M.order (q ∘ e) i) :=
        e.symm.sum_comp (fun i => w (M.order (q ∘ e) i))
      _ = _ := (M.balance (q ∘ e) w).trans (e.sum_comp (fun i => w (q i)))
  commute f x i := M.commute f (x ∘ e) (e.symm i)
  generate q x H d h i hi := by
    have t := M.generate (q ∘ e) (x ∘ e) H d
    have a : ∀ j, d ≤ M.order (q ∘ e) j → M.vary _ (q ∘ e) (x ∘ e) j ∈ H := by
      intro j hj
      have r := h (e j)
      rw [e.symm_apply_apply] at r
      exact r hj
    have r := t a (e.symm i)
    simp only [Function.comp_apply,Equiv.apply_symm_apply] at r
    exact r hi
  earlier q x H i h := by
    apply M.earlier (q ∘ e) (x ∘ e) H (e.symm i)
    intro j hj
    have r := h (e j)
    change M.rank (e.symm i) < M.rank (e.symm (e j)) →
      M.act _ (x ∘ e) (e.symm (e j)) ∈ H at r
    rw [e.symm_apply_apply] at r
    exact r hj

theorem renamed_scalable (h : M.Scalable) : (M.renamed e).Scalable :=
  fun k f i => h k (f ∘ e) (e.symm i)

theorem renamed_at (f : D → ℕ) (i : B) :
    (M.renamed e).order f (e i) = M.order (f ∘ e) i := by
  change M.order (f ∘ e) (e.symm (e i)) = _
  rw [e.symm_apply_apply]

end Rename

/-- 同一个坐标变换对所有槽实现给定转移。 -/
def Realizes {B X : Type} [Fintype B] (u v : X → B → ℕ) (i : B) : Prop :=
  ∃ M : Mixer B, M.Scalable ∧ M.root = i ∧ ∀ x j, M.order (u x) j = v x j

namespace Realizes

variable {B C D X : Type} [Fintype B] [Fintype C] [Fintype D]
variable {u v : X → B → ℕ} {r s : X → C → ℕ} {i : B} {j : C}

theorem move (h : Realizes u v i) (e : B ≃ D)
    (a b : X → D → ℕ) (hu : ∀ x t, a x (e t) = u x t)
    (hv : ∀ x t, b x (e t) = v x t) :
    Realizes a b (e i) := by
  obtain ⟨M,hs,hr,ho⟩ := h
  refine ⟨M.renamed e,M.renamed_scalable e hs,congrArg e hr,?_⟩
  intro x d
  obtain ⟨t,rfl⟩ := e.surjective d
  rw [renamed_at,hv]
  have he : a x ∘ e = u x := funext (hu x)
  rw [he,ho]

theorem solo (f : X → Unit → ℕ) : Realizes f f () :=
  ⟨one,scalable_one,rfl,fun _ _ => rfl⟩

theorem pair (h : Realizes u v i) (k : Realizes r s j) (e : B ⊕ C ≃ D)
    (a b : X → D → ℕ) (keep : Bool)
    (ha : ∀ x t, a x (e (inl t)) = u x t) (hc : ∀ x t, a x (e (inr t)) = r x t)
    (hl : ∀ x t, t ≠ i → b x (e (inl t)) = v x t)
    (hr : ∀ x t, t ≠ j → b x (e (inr t)) = s x t)
    (hm : ∀ x, b x (e (inl i)) = min (v x i) (s x j))
    (hp : ∀ x, b x (e (inr j)) = max (v x i) (s x j)) :
    Realizes a b (e (if keep then inr j else inl i)) := by
  obtain ⟨L,hL,rfl,pL⟩ := h
  obtain ⟨R,hR,rfl,pR⟩ := k
  refine ⟨(L.combine R keep).renamed e,
    (L.combine R keep).renamed_scalable e (hL.combine hR keep),rfl,?_⟩
  intro x d
  obtain ⟨t,rfl⟩ := e.surjective d
  rw [renamed_at]
  change L.merged R (a x ∘ e) t = _
  have hu : (a x ∘ e) ∘ inl = u x := funext (ha x)
  have hq : (a x ∘ e) ∘ inr = r x := funext (hc x)
  simp only [merged,hu,hq,funext (pL x),funext (pR x)]
  cases t with
  | inl y =>
    by_cases hy : y = L.root
    · subst y
      rw [atL,hm]
    rw [offL _ _ _ _ _ _ hy,hl x y hy]
  | inr y =>
    by_cases hy : y = R.root
    · subst y
      rw [atR,hp]
    rw [offR _ _ _ _ _ _ hy,hr x y hy]

end Realizes

section Ladders

variable {X : Type}

def grow (J : ℕ) : (Unit ⊕ Fin J) ⊕ Unit ≃ Unit ⊕ Fin (J+1) :=
  (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv))

def stub : Unit ≃ Unit ⊕ Fin 0 where
  toFun _ := inl ()
  invFun _ := ()
  left_inv _ := rfl
  right_inv x := by
    cases x with
    | inl x => rfl
    | inr x => exact Fin.elim0 x

def ladder (a : X → ℕ) (f : X → ℕ → ℕ) (J : ℕ) (x : X) : Unit ⊕ Fin J → ℕ :=
  Sum.elim (fun _ => a x) (fun k => f x k.val)

theorem ladder_route (u r v : X → ℕ → ℕ) (J : ℕ)
    (hm : ∀ x k, k < J → r x (k+1) = min (r x k) (u x k))
    (hp : ∀ x k, k < J → v x k = max (r x k) (u x k)) :
    Realizes (ladder (fun x => r x 0) u J) (ladder (fun x => r x J) v J) (inl ()) := by
  induction J with
  | zero =>
    exact (Realizes.solo (fun x _ => r x 0)).move stub _ _ (fun _ _ => rfl) (fun _ _ => rfl)
  | succ J ih =>
    have h := ih (fun x k hk => hm x k (Nat.lt_succ_of_lt hk))
      (fun x k hk => hp x k (Nat.lt_succ_of_lt hk))
    refine h.pair (Realizes.solo (fun x _ => u x J)) (grow J)
      (ladder (fun x => r x 0) u (J+1)) (ladder (fun x => r x (J+1)) v (J+1)) false
      ?_ ?_ ?_ ?_ ?_ ?_
    · intro x t
      cases t <;> rfl
    · intro x t
      rfl
    · intro x t ht
      cases t with
      | inl a => exact (ht rfl).elim
      | inr a => rfl
    · exact fun _ _ h => (h rfl).elim
    · exact fun x => hm x J (Nat.lt_succ_self _)
    · exact fun x => hp x J (Nat.lt_succ_self _)

end Ladders

section Tops

variable {I B X : Type} [Fintype I] [Fintype B]

/-- 由左侧新分支与右侧余下的全部分支拼成一棵树。 -/
def more (I B : Type) : B ⊕ (I × B) ≃ Option I × B where
  toFun := Sum.elim (fun t => (none,t)) (fun i => (some i.1,i.2))
  invFun x := match x.1 with
    | none => inl x.2
    | some i => inr (i,x.2)
  left_inv x := by
    cases x <;> rfl
  right_inv x := by
    rcases x with ⟨_|i,t⟩ <;> rfl

def lastOnly (I B : Type) [IsEmpty I] : B ≃ Option I × B where
  toFun t := (none,t)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨_|i,t⟩
    · rfl
    · exact isEmptyElim i

def scatter (u : I → X → B → ℕ) (x : X) (t : I × B) := u t.1 x t.2

def gather (v : I → X → B → ℕ) (z : B) (c : I) (x : X) (t : I × B) : ℕ :=
  if t.2 = z then if t.1 = c then ∑ i, v i x z else 0 else v t.1 x t.2

def AllTops (X B I : Type) [Fintype B] [Fintype I] : Prop :=
  Nonempty I → ∀ (u v : I → X → B → ℕ) (z : B), (∀ i, Realizes (u i) (v i) z) →
    (∀ x i j, i ≠ j → v i x z = 0 ∨ v j x z = 0) →
    ∃ c, Realizes (scatter u) (gather v z c) (c,z)

theorem transport_tops {D : Type} [Fintype D] (e : I ≃ D) (h : AllTops X B I) :
    AllTops X B D := by
  intro hD u v z hr hd
  have hI := hD.map e.symm
  obtain ⟨c,hc⟩ := h hI (u ∘ e) (v ∘ e) z (fun i => hr (e i))
    (fun x i j hij => hd x _ _ (e.injective.ne hij))
  refine ⟨e c,hc.move (Equiv.prodCongr e (Equiv.refl _)) _ _ (fun _ _ => rfl) ?_⟩
  rintro x ⟨i,t⟩
  change gather v z (e c) x (e i,t) = gather (v ∘ e) z c x (i,t)
  have hu := e.sum_comp (fun j => v j x z)
  simp only [gather,Function.comp_apply,e.injective.eq_iff,hu]

theorem pairwise_zero (u : Option I → ℕ)
    (hd : ∀ i j, i ≠ j → u i = 0 ∨ u j = 0) :
    u none = 0 ∨ ∑ i : I, u (some i) = 0 := by
  by_cases hn : u none = 0
  · exact Or.inl hn
  exact Or.inr (sum_eq_zero fun i _ => (hd none (some i) (by simp)).resolve_left hn)

theorem extend_tops (h : AllTops X B I) : AllTops X B (Option I) := by
  intro _ u v z hr hd
  rcases isEmpty_or_nonempty I with hi|hi
  · let _ := hi
    refine ⟨none,(hr none).move (lastOnly I B) _ _ (fun _ _ => rfl) ?_⟩
    intro x t
    change gather v z none x (none,t) = _
    by_cases ht : t = z
    · subst t
      simp only [gather, ↓reduceIte, Fintype.sum_option, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    · simp [gather,ht]
  obtain ⟨c,hc⟩ := h hi (fun i => u (some i)) (fun i => v (some i)) z
    (fun i => hr (some i)) (fun x i j hij => hd x (some i) (some j) (by simpa using hij))
  have hz := fun x => pairwise_zero (fun i => v i x z) (hd x)
  refine ⟨some c,(hr none).pair hc (more I B) (scatter u) (gather v z (some c)) true
    (fun _ _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_⟩
  · intro x t ht
    change gather v z (some c) x (none,t) = _
    simp [gather,ht]
  · rintro x ⟨i,t⟩ ht
    change gather v z (some c) x (some i,t) = _
    by_cases he : t = z
    · subst t
      have hi' : i ≠ c := fun a => ht (by rw [a])
      simp [gather,hi']
    · simp [gather,he]
  · intro x
    change gather v z (some c) x (none,z) = _
    have e := hz x
    rcases e with e|e <;> simp [gather,e]
  · intro x
    change gather v z (some c) x (some c,z) = _
    have e := hz x
    rcases e with e|e <;> simp [gather,Fintype.sum_option,e]

theorem top_route (X B I : Type) [Fintype B] [Fintype I] : AllTops X B I := by
  apply Fintype.induction_empty_option (P := fun T _ => AllTops X B T)
  · intro A C _ e h
    let _ := Fintype.ofEquiv C e.symm
    exact transport_tops e h
  · intro h
    exact h.elim isEmptyElim
  · intro A _ h
    exact extend_tops h

end Tops

section Batches

open Goldbach.Cubic.Period Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.Arch.Dyadic.Batch
open Goldbach.Cubic.Period.Arch.Far

variable {z : ℕ}

theorem packet_order (s t : Finset (Fin z)) (h : s ⊆ t ∨ t ⊆ s) :
    (s ∩ t).card = min s.card t.card ∧ (s ∪ t).card = max s.card t.card := by
  rcases h with h|h
  · rw [inter_eq_left.mpr h,union_eq_right.mpr h,min_eq_left (card_le_card h),
      max_eq_right (card_le_card h)]
    exact ⟨rfl,rfl⟩
  · rw [inter_eq_right.mpr h,union_eq_left.mpr h,min_eq_right (card_le_card h),
      max_eq_left (card_le_card h)]
    exact ⟨rfl,rfl⟩

theorem linear_masks (z b c : ℕ) (p q : ℝ) :
    mask z b p ⊆ mask z c q ∨ mask z c q ⊆ mask z b p := by
  unfold mask
  split_ifs
  · exact (le_total b c).imp initial_mono initial_mono
  · exact Or.inr (empty_subset _)
  · exact Or.inl (empty_subset _)
  · exact Or.inl (empty_subset _)

variable {G I : Type} [Fintype G] [Fintype I] {M m : ℕ} [Fact M.Prime]
variable (P : I → Arch.Carry.Input G M) (b : I → Fin m) (J : ℕ)

def liveN (i : I) (x : G × ℝ) (k : ℕ) :=
  (runMask (P i) J (b i) x.1 x.2 k).card

def addedN (i : I) (x : G × ℝ) (k : ℕ) :=
  (rowMask (P i) J (b i) x.1 x.2 k).card

def savedN (i : I) (x : G × ℝ) (k : ℕ) :=
  (savedMask (P i) J (b i) x.1 x.2 k).card

omit [Fintype I] in
theorem one_row (i : I) (x : G × ℝ) (k : ℕ) :
    liveN P b J i x (k+1) = min (liveN P b J i x k) (addedN P b J i x k) ∧
    savedN P b J i x k = max (liveN P b J i x k) (addedN P b J i x k) := by
  unfold liveN addedN savedN savedMask
  rw [runMask]
  apply packet_order
  rw [run_eq]
  exact linear_masks _ _ _ _ _

def here (i : I) := ladder (fun x => liveN P b J i x 0) (addedN P b J i) J

def there (i : I) := ladder (fun x => liveN P b J i x J) (savedN P b J i) J

omit [Fintype I] in
theorem local_route (i : I) : Realizes (here P b J i) (there P b J i) (inl ()) :=
  ladder_route (addedN P b J i) (liveN P b J i) (savedN P b J i) J
    (fun x k _ => (one_row P b J i x k).1) (fun x k _ => (one_row P b J i x k).2)

def spread (I : Type) (J : ℕ) : I × (Unit ⊕ Fin J) ≃ I ⊕ (I × Fin J) where
  toFun x := Sum.elim (fun _ => inl x.1) (fun k => inr (x.1,k)) x.2
  invFun := Sum.elim (fun i => (i,inl ())) (fun z => (z.1,inr z.2))
  left_inv x := by rcases x with ⟨i,u|k⟩ <;> rfl
  right_inv x := by cases x <;> rfl

def starting (x : G × ℝ) : I ⊕ (I × Fin J) → ℕ :=
  Sum.elim (fun i => liveN P b J i x 0) (fun t => addedN P b J t.1 x t.2.val)

def ending (c : I) (x : G × ℝ) : I ⊕ (I × Fin J) → ℕ :=
  Sum.elim (fun i => if i = c then ∑ j, liveN P b J j x J else 0)
    (fun t => savedN P b J t.1 x t.2.val)

theorem stage_route (hi : Nonempty I)
    (hd : ∀ x i j, i ≠ j → liveN P b J i x J = 0 ∨ liveN P b J j x J = 0) :
    ∃ c, Realizes (starting P b J) (ending P b J c) (inl c) := by
  obtain ⟨c,hc⟩ := top_route (G × ℝ) (Unit ⊕ Fin J) I hi (here P b J) (there P b J)
    (inl ()) (local_route P b J) hd
  refine ⟨c,hc.move (spread I J) (starting P b J) (ending P b J c) ?_ ?_⟩
  · rintro x ⟨i,u|k⟩ <;> rfl
  · rintro x ⟨i,u|k⟩
    · change (if i = c then ∑ j, liveN P b J j x J else 0) =
        gather (there P b J) (inl ()) c x (i,inl u)
      cases u
      rw [gather,ite_eq_left rfl]
      rfl
    · change savedN P b J i x k.val = gather (there P b J) (inl ()) c x (i,inr k)
      rw [gather,ite_eq_right (by simp)]
      rfl

variable [Group G]

omit [Fintype I] [Group G] in
theorem last_separate (h : DisjointTags (fun i => (P i).S)) (x : G × ℝ) (i j : I)
    (hij : i ≠ j) : liveN P b J i x J = 0 ∨ liveN P b J j x J = 0 := by
  have no (k : I) (hk : ¬ covers (P k).S x.1 x.2) : liveN P b J k x J = 0 := by
    have r := run_card (P k) J (b k) x.1 x.2 J
    rw [readBand,ite_eq_right hk,mul_zero] at r
    unfold liveN
    exact_mod_cast r
  by_cases hi : covers (P i).S x.1 x.2
  · refine Or.inr (no j fun hj => ?_)
    rcases h i j hij (hi.1.trans hj.1.symm) with h₁|h₂
    · exact hi.2.2.not_ge (h₁.trans hj.2.1)
    · exact hj.2.2.not_ge (h₂.trans hi.2.1)
  · exact Or.inl (no i hi)

theorem fixed_route (hi : Nonempty I) (h : DisjointTags (fun i => (P i).S)) :
    ∃ c, Realizes (starting P b J) (ending P b J c) (inl c) :=
  stage_route P b J hi (last_separate P b J h)

end Batches
end Goldbach.Arithmetic.Mixer
end

/-!
SPDX-License-Identifier: Apache-2.0

# 方形读数表与消去空行

对每个存活片保留一行。末次取大以后，除指定根以外这些行的低段都为空。
各自的高段仍允许非空。比较式中所有行、所有叶只需共用同一次幂，
高段退出后才删去这些多余低行。
-/

noncomputable section
namespace Goldbach.Carry.Cyc.Fiber.Assembly

open NumberField Filter Finset Sum
open Goldbach.Cubic.Period
open Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.Arch.Far
open Goldbach.Cyclotomic
open Goldbach.Arithmetic (Mixer)
open scoped Classical Topology

namespace Line

theorem empty_j {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (a : Reading E) (x : ℝ) : (emptyLine Gal(E/ℚ)).j a x = 0 := by
  let u : Fin 0 → Band Gal(E/ℚ) := Fin.elim0
  have hu : boost 0 u = u := funext fun i => Fin.elim0 i
  change a.J x u = 0
  have h := a.J_boost x 0 u
  simpa only [hu,zero_pow (by decide : 2 ≠ 0),zero_mul] using h

theorem value_scaled {G : Type} (u : Line G) (r : ℝ) (g : G) (x : ℝ) :
    (u.scaled r).value g x = r * u.value g x := by
  let _ := u.finite
  exact profile_times r u.terms g x

end Line

namespace Ledger

variable {G I : Type} {J z : ℕ} (d : Ledger G I J)

def supplied (i : I ⊕ (I × Fin J)) := (d.leaf i).scaled (d.factor i)

def padded (c : I) : I ⊕ (I × Fin J) → Line G :=
  Sum.elim (fun i => if i = c then d.finalRow else Line.emptyLine G)
    (fun t => d.stash t.1 t.2.val)

theorem pad_sum [Fintype I] (c : I) (f : Line G → ℝ) (hf : f (Line.emptyLine G) = 0) :
    (∑ t, f (d.padded c t)) = ∑ t, f (d.result t) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  conv_rhs => rw [Fintype.sum_unique]
  have h : (∑ i : I, f (d.padded c (inl i))) = f d.finalRow := by
    rw [sum_eq_single c]
    · simp [padded]
    · intro i _ hi
      simp [padded,hi,hf]
    · simp
  rw [h]
  rfl

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [Fintype I]
variable (a : Reading E) (v : Ledger Gal(E/ℚ) I J) (c : I)
variable (act : I ⊕ (I × Fin J) → Finset (Fin z))
variable (out inc : I ⊕ (I × Fin J) → Line Gal(E/ℚ))
variable (test : I ⊕ (I × Fin J) → Fin z → Line Gal(E/ℚ))

/-- 两边使用同一套行标签。移位补段可按实际路由选定。 -/
def square (x : ℝ) :=
  (∑ i, ((v.padded c i).attach (out i) x).j a x) -
  (∑ i, ((v.supplied i).attach (inc i) x).j a x) -
    v.Z * ∑ i, ∑ l, ((v.marked act i l).attach (test i l) x).read a x

def trim (c : I) (out inc : I ⊕ (I × Fin J) → Line Gal(E/ℚ)) :
    Caps Gal(E/ℚ) I J where
  out := Sum.elim (fun _ => out (inl c)) (fun t => out (inr t))
  inc := inc
  test := fun _ => Line.emptyLine _

theorem remove_spares :
    Tendsto (fun x => v.gross act a (trim c out inc) test x -
      v.square a c act out inc test x) atTop (𝓝 0) := by
  have h := tendsto_finsetSum Finset.univ fun i _ =>
    (v.result i).j_remove a ((trim c out inc).out i)
  have k := tendsto_finsetSum Finset.univ fun i _ =>
    (v.padded c i).j_remove a (out i)
  have t := h.sub k
  simp only [sum_const_zero,sub_zero] at t
  refine t.congr' (Eventually.of_forall fun x => ?_)
  simp only [sum_sub_distrib]
  rw [v.pad_sum c (fun u => u.j a x) (Line.empty_j a x)]
  simp only [gross,square,supplied,trim]
  ring

theorem erase_spares {p : ℕ} (hp : p.Prime) {e : ℕ → ℝ} {C : ℝ}
    (he : Tendsto e atTop (𝓝 C)) (P : ℕ → Prop)
    (h : ∃ᶠ n : ℕ in atTop, v.square a c act out inc test ((p:ℝ)^n) ≤ e n ∧ P n) :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 C) ∧
      ∃ᶠ n : ℕ in atTop, v.gross act a (trim c out inc) test ((p:ℝ)^n) ≤ f n ∧ P n := by
  have t := he.add ((v.remove_spares a c act out inc test).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp.one_lt : (1:ℝ) < p)))
  rw [add_zero] at t
  refine ⟨_,t,h.mono fun n hn => ⟨?_,hn.2⟩⟩
  change v.gross act a (trim c out inc) test ((p:ℝ)^n) ≤
    e n + (v.gross act a (trim c out inc) test ((p:ℝ)^n) -
      v.square a c act out inc test ((p:ℝ)^n))
  linarith only [hn.1]

end Ledger

namespace Ledger

variable {G I : Type} {J₀ z : ℕ} (d : Ledger G I J₀)
variable (act : I ⊕ (I × Fin J₀) → Finset (Fin z))

theorem marked_sum (hc : d.Counts act) (i : I ⊕ (I × Fin J₀)) (g : G) (x : ℝ) :
    (∑ l, (d.marked act i l).value g x) = (d.supplied i).value g x := by
  simp only [marked,Line.value_enabled,supplied,Line.value_scaled]
  rw [← sum_filter,hc i]
  simp [nsmul_eq_mul]

variable [Group G] [Fintype G] {M m : ℕ} [Fact M.Prime]
variable (s : I → Arch.Carry.Input G M) (y : Line G) (b : I → Fin m) (J : ℕ)

theorem supply_real (hj : 0 < J) (g : G) (x : ℝ) (i : I ⊕ (I × Fin J)) :
    ((frame s y b J).supplied i).value g x = (Mixer.starting s b J (g,x) i:ℝ) := by
  rw [← marked_sum _ (seats b J) (seat_counts s y b J hj)]
  cases i with
  | inl p =>
    simp only [first_value,Dyadic.Batch.sum_bit]
    rfl
  | inr t =>
    rcases t with ⟨p,k⟩
    simp only [other_value,Dyadic.Batch.sum_bit]
    rfl

omit [Group G] [Fintype G] in
theorem enough (g : G) (x : ℝ) (i : I ⊕ (I × Fin J)) :
    Mixer.starting s b J (g,x) i ≤ Dyadic.Batch.Z J m := by
  cases i with
  | inl p =>
    change (Dyadic.Batch.runMask (s p) J (b p) g x 0).card ≤ _
    simpa using card_le_univ (Dyadic.Batch.runMask (s p) J (b p) g x 0)
  | inr t =>
    change (Dyadic.Batch.rowMask (s t.1) J (b t.1) g x t.2.val).card ≤ _
    simpa using card_le_univ (Dyadic.Batch.rowMask (s t.1) J (b t.1) g x t.2.val)

variable [Fintype I]

def Totals : Prop :=
  ∀ g x, y.value g x = ∑ i, (Mixer.liveN s b J i (g,x) J:ℝ)

omit [Group G] in
theorem pad_real (hj : 0 < J) (h : Totals s y b J)
    (c : I) (g : G) (x : ℝ) (i : I ⊕ (I × Fin J)) :
    ((frame s y b J).padded c i).value g x = (Mixer.ending s b J c (g,x) i:ℝ) := by
  cases i with
  | inl p =>
    change (if p = c then y else Line.emptyLine G).value g x =
      ((if p = c then ∑ j, Mixer.liveN s b J j (g,x) J else 0 : ℕ):ℝ)
    by_cases he : p = c
    · rw [ite_eq_left he,ite_eq_left he,Nat.cast_sum,h]
    rw [ite_eq_right he,ite_eq_right he,Line.value_empty,Nat.cast_zero]
  | inr z' =>
    rcases z' with ⟨p,k⟩
    let a := level ((J:ℝ)*Dyadic.height m) ((J:ℝ)*Dyadic.height (b p).val) J
    change profile (node (s p).S (s p).table.band (a k.val) (a (k.val+1))) g x =
      ((Dyadic.Batch.savedMask (s p) J (b p) g x k.val).card:ℝ)
    rw [Dyadic.Batch.saved_card,
      Dyadic.Batch.cast_a hj (b p) k.isLt.le,
      Dyadic.Batch.cast_a hj (b p) (show k.val+1 ≤ J from k.isLt)]

end Ledger

section Data

abbrev Rows (I : Type) (J : ℕ) := I ⊕ (I × Fin J)

variable {G I : Type} [Fintype I] {J : ℕ}
variable (d : Ledger G I J) (c : I)

def Aligned (M : Mixer (Rows I J)) : Prop :=
  M.Scalable ∧ M.root = inl c ∧
  ∀ g x i, ((d.padded c i).value g x) =
    (M.order (fun j => ⌊(d.supplied j).value g x⌋₊) i:ℝ)

variable [Fintype G] [Group G] {M m : ℕ} [Fact M.Prime]
variable (s : I → Arch.Carry.Input G M) (y : Line G) (b : I → Fin m)

theorem choose_route (hj : 0 < J) (hi : Nonempty I)
    (hs : DisjointTags (fun i => (s i).S)) (h : Ledger.Totals s y b J) :
    ∃ (c : I) (T : Mixer (Rows I J)), Aligned (frame s y b J) c T := by
  obtain ⟨z,T,ht,hr,ho⟩ := Mixer.fixed_route s b J hi hs
  refine ⟨z,T,ht,hr,fun g x i => ?_⟩
  have he : (fun j => ⌊((frame s y b J).supplied j).value g x⌋₊) =
      Mixer.starting s b J (g,x) := by
    funext j
    rw [Ledger.supply_real s y b J hj,Nat.floor_natCast]
  rw [he,ho,Ledger.pad_real s y b J hj h]

end Data

section Actual

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (hd : ¬ (M:ℤ) ∣ discr F)
variable {m : ℕ} (t : ℕ → Gal(F/ℚ)) (r : ℕ → ℝ) (hr : Dyadic.Cuts m r)
variable (hM : 7 ≤ M) (X : ℝ) (J : ℕ)

abbrev actualSquare :=
  actual F E M hd t r hr hM J X ((J:ℝ)*Dyadic.height m) J

omit [IsGalois ℚ E] in
theorem actual_totals : Ledger.Totals (grid F E M hd t r hr hM X)
    (Line.make (finalBand F E M hd t r hr J))
    (fun i : indexes F E M hd t r hr => i.val.2) J := by
  intro g x
  have h := Dyadic.Batch.terminal_sum (copyIndex F E M hd) t r hr
    (grid F E M hd t r hr hM X) (fun _ => rfl) J g x
  simp only [Dyadic.Batch.sum_bit] at h
  exact h.symm

/-- 得到同一棵实际比较树，含整可逆变换和前缀恢复证书。 -/
theorem actual_route (hj : 0 < J) (hi : (indexes F E M hd t r hr).Nonempty) :
    ∃ c, ∃ T : Mixer (Rows (indexes F E M hd t r hr) J),
      Aligned (actualSquare F E M hd t r hr hM X J) c T := by
  obtain ⟨i,hi⟩ := hi
  exact choose_route (grid F E M hd t r hr hM X)
    (Line.make (finalBand F E M hd t r hr J)) (fun i => i.val.2) hj ⟨⟨i,hi⟩⟩
    (Dyadic.leaf_disjoint (copyIndex F E M hd) t r hr)
    (actual_totals F E M hd t r hr hM X J)

omit [IsGalois ℚ E] in
theorem actual_inputs (hj : 0 < J) (g : Gal(E/ℚ)) (x : ℝ)
    (i : Rows (indexes F E M hd t r hr) J) :
    ∃ n : ℕ, n ≤ Dyadic.Batch.Z J m ∧
      ((actualSquare F E M hd t r hr hM X J).supplied i).value g x = (n:ℝ) := by
  let u := grid F E M hd t r hr hM X
  let b := fun i : indexes F E M hd t r hr => i.val.2
  exact ⟨_,Ledger.enough u b J g x i,
    Ledger.supply_real u (Line.make (finalBand F E M hd t r hr J)) b J hj g x i⟩

/-- 未指定任何一对冗余行的高段相同，也不需假设它们为空。 -/
theorem from_square
    (S : indexes F E M hd t r hr → ℕ → Slots E M) (B : Slots E M)
    (u : Reading E) (c : indexes F E M hd t r hr)
    (out inc : Rows (indexes F E M hd t r hr) J → Line Gal(E/ℚ))
    (test : Rows (indexes F E M hd t r hr) J → Fin (Dyadic.Batch.Z J m) → Line Gal(E/ℚ))
    (p K : ℕ) (D C : ℝ) (e : ℕ → ℝ)
    (hfit : ∀ i k, k < J → (pieceAt F E M hd t r hr hM i).fit E M X (S i k))
    (hcut : cutsEnough F E M t r hr J B)
    (heq : u.main = forms E (conjugation F E M) (reflection F E M) K D)
    (hp : p.Prime) (he : Tendsto e atTop (𝓝 C)) (hc : C ≤ ((M:ℝ)-1)*(J:ℝ)^2)
    (hg : ∃ᶠ n : ℕ in atTop,
      (actualSquare F E M hd t r hr hM X J).square u c
        (seats (fun i : indexes F E M hd t r hr => i.val.2) J) out inc test ((p:ℝ)^n) ≤ e n ∧
      Quotes F E M hd t r hr hM J X ((J:ℝ)*Dyadic.height m) J u S B ((p:ℝ)^n)) :
    FullAtScale F E M hd t r hr hM X J := by
  obtain ⟨f,hf,hh⟩ := (actualSquare F E M hd t r hr hM X J).erase_spares u c
    (seats (fun i : indexes F E M hd t r hr => i.val.2) J) out inc test hp he
    (fun n => Quotes F E M hd t r hr hM J X ((J:ℝ)*Dyadic.height m) J u S B ((p:ℝ)^n)) hg
  exact ⟨S,B,u,Ledger.trim c out inc,test,p,K,D,C,f,hfit,hcut,heq,hp,hf,hc,hh⟩

end Actual
end Goldbach.Carry.Cyc.Fiber.Assembly
end
end FileRieszWiring

section FileArchCopiesRouteJoin
/-!
Reading the actual joined families. The exclusion of the upper endpoint
makes the two source windows disjoint even at the least allowed scale.
This is why a nonlinear routing map can be applied to the joined counts.
-/
noncomputable section
open Finset
open Set (Ico)
open scoped Classical

namespace Goldbach.Cubic.Period.Arch.Cap.Route
open Far (profile)

variable {B G : Type*} {ι : B → Type*} {O : (B → ℕ) → B → ℕ}
variable {z : ℕ} {w : Window} {X : ℝ}

theorem positive (hX : w.hi/w.lo ≤ X) : 0 < X :=
  (div_pos (w.pos.trans_le w.ordered) w.pos).trans_le hX

theorem separate (hX : w.hi/w.lo ≤ X) {x : ℝ} (hx : x ∈ Ico w.lo w.hi) :
    x/X ∉ Ico w.lo w.hi := by
  intro hy
  have h := (div_le_iff₀ w.pos).mp hX
  rw [mul_comm] at h
  exact hx.2.not_ge (h.trans ((le_div_iff₀ (positive hX)).mp hy.1))

theorem shifted_mem (hX : w.hi/w.lo ≤ X) (x : ℝ) :
    x/X ∈ Ico w.lo w.hi ↔ x ∈ Ico (w.lo*X) (w.hi*X) := by
  simp only [Set.mem_Ico,le_div_iff₀ (positive hX),div_lt_iff₀ (positive hX)]

variable [∀ b, Fintype (ι b)] (w) (v : ∀ b, ι b → Band G)

def inputRows (z : ℕ) (X : ℝ) (b : B) :=
  Family.joined (v b) (w.cap (v b) z) X

def slot (z : ℕ) (X : ℝ) (g : G) (x : ℝ) : B → ℕ :=
  if x ∈ Ico w.lo w.hi then countAt v g x
  else if x/X ∈ Ico w.lo w.hi then rest z (countAt v g (x/X)) else 0

variable {w v}

theorem slot_le (h : Valid w v z) (X : ℝ) (g : G) (x : ℝ) (b : B) :
    slot w v z X g x b ≤ z := by
  unfold slot
  split
  · exact (h.spec g x b).1
  · split
    · exact Nat.sub_le _ _
    · exact Nat.zero_le _

section Input
variable [Fintype G]

theorem input_profile (h : Valid w v z) (hX : w.hi/w.lo ≤ X) (g : G) (x : ℝ) (b : B) :
    profile (inputRows w v z X b) g x = (slot w v z X g x b:ℝ) := by
  rw [inputRows,w.cap_join _ (h.support b) _ (positive hX),slot,Window.fill]
  by_cases hx : x ∈ Ico w.lo w.hi
  · have hy := separate hX hx
    rw [ite_eq_left hx,ite_eq_right hy,h.support b g _ hy,sub_zero,add_zero]
    exact (h.spec g x b).2
  · rw [ite_eq_right hx,h.support b g x hx,zero_add]
    by_cases hy : x/X ∈ Ico w.lo w.hi
    · rw [ite_eq_left hy,ite_eq_left hy,rest,Nat.cast_sub (h.spec g (x/X) b).1,
        (h.spec g (x/X) b).2]
    · rw [ite_eq_right hy,ite_eq_right hy,h.support b g _ hy,sub_zero,Pi.zero_apply,Nat.cast_zero]

theorem input_count (h : Valid w v z) (hX : w.hi/w.lo ≤ X) (g : G) (x : ℝ) :
    countAt (inputRows w v z X) g x = slot w v z X g x := by
  funext b
  rw [countAt,input_profile h hX,Nat.floor_natCast]

end Input

variable [Fintype B] (w v)

def outputRows (z : ℕ) (F : (B → ℕ) → B → ℕ) (X : ℝ) (b : B) :=
  Family.joined (low w v F b) (high w v z F b) X

variable {w v}

theorem output_amp (h : Valid w v z) (hO : Balanced O) (hX : w.hi/w.lo ≤ X)
    (b : B) (i : Slots w v ⊕ Slots w v) :
    ∃ n : ℕ, n ≤ z ∧ (outputRows w v z O X b i).amp = (n:ℝ) := by
  cases i with
  | inl i => exact low_amp h hO b i
  | inr i =>
    simp only [outputRows,Family.joined,Sum.elim_inr,Family.shifted,dite_eq_left (positive hX)]
    exact high_amp hO z b i

theorem output_disjoint (hX : w.hi/w.lo ≤ X) (v : ∀ b, ι b → Band G) (z : ℕ)
    (F : (B → ℕ) → B → ℕ) (b : B) :
    DisjointTags (outputRows w v z F X b) := by
  have hp := positive hX
  have gap (i j : Slots w v) :
      (low w v F b i).hi ≤ (high w v z F b j).lo * X := by
    apply (bounds w v F b i).2.2.trans
    have hl : w.lo ≤ (high w v z F b j).lo := (bounds w v (fun q => F (rest z q)) b j).1
    have ht := (div_le_iff₀ w.pos).mp hX
    rw [mul_comm] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right hl hp.le)
  rintro (i|i) (j|j) hn ht <;>
    simp only [outputRows,Family.joined,Sum.elim_inl,Sum.elim_inr,Family.shifted,
      dite_eq_left hp] at ht ⊢
  · exact disjoint w v F b i j (fun h => hn (congrArg Sum.inl h)) ht
  · exact Or.inl (gap i j)
  · exact Or.inr (gap j i)
  · have hd := disjoint w v (fun q => F (rest z q)) b i j
      (fun h => hn (congrArg Sum.inr h)) ht
    exact hd.imp (fun h => mul_le_mul_of_nonneg_right h hp.le)
      (fun h => mul_le_mul_of_nonneg_right h hp.le)

variable [Fintype G]

theorem output_slot (h : Valid w v z) (hO : Balanced O) (hX : w.hi/w.lo ≤ X)
    (g : G) (x : ℝ) (b : B) :
    profile (outputRows w v z O X b) g x = (O (slot w v z X g x) b:ℝ) := by
  rw [outputRows,Window.joined_profile _ _ (positive hX),low_profile h hO,
    high_profile,slot]
  by_cases hx : x ∈ Ico w.lo w.hi
  · rw [ite_eq_left hx,ite_eq_right (separate hX hx),add_zero]
  · rw [ite_eq_right hx,h.outside g hx,hO.zero,Pi.zero_apply,Nat.cast_zero,zero_add]
    by_cases hy : x/X ∈ Ico w.lo w.hi
    · rw [ite_eq_left hy,ite_eq_left hy]
    · rw [ite_eq_right hy,ite_eq_right hy,hO.zero,Pi.zero_apply,Nat.cast_zero]

/-- The count vector on the right is read from the actual joined inputs. -/
theorem output_profile (h : Valid w v z) (hO : Balanced O) (hX : w.hi/w.lo ≤ X)
    (g : G) (x : ℝ) (b : B) :
    profile (outputRows w v z O X b) g x =
      (O (countAt (inputRows w v z X) g x) b:ℝ) := by
  rw [input_count h hX,output_slot h hO hX]

theorem output_integer (h : Valid w v z) (hO : Balanced O) (hX : w.hi/w.lo ≤ X)
    (g : G) (x : ℝ) (b : B) :
    ∃ n : ℕ, n ≤ z ∧ profile (outputRows w v z O X b) g x = (n:ℝ) :=
  ⟨_,hO.le (slot_le h X g x) b,output_slot h hO hX g x b⟩

theorem output_outside (h : Valid w v z) (hO : Balanced O) (hX : w.hi/w.lo ≤ X)
    (g : G) {x : ℝ} (hx : x ∉ Ico w.lo w.hi ∪ Ico (w.lo*X) (w.hi*X)) (b : B) :
    profile (outputRows w v z O X b) g x = 0 := by
  have hl : x ∉ Ico w.lo w.hi := fun h => hx (Or.inl h)
  have hu : x/X ∉ Ico w.lo w.hi := fun h => hx (Or.inr ((shifted_mem hX x).mp h))
  rw [output_slot h hO hX,slot,ite_eq_right hl,ite_eq_right hu,hO.zero,Pi.zero_apply,
    Nat.cast_zero]

theorem output_count (h : Valid w v z) (hO : Balanced O) (hX : w.hi/w.lo ≤ X)
    (g : G) (x : ℝ) :
    countAt (outputRows w v z O X) g x = O (countAt (inputRows w v z X) g x) := by
  funext b
  rw [countAt,output_profile h hO hX,Nat.floor_natCast]

theorem joined_powers (h : Valid w v z) (hO : Balanced O) (hX : w.hi/w.lo ≤ X)
    (d : ℕ) (g : G) (x : ℝ) :
    ∑ b, profile (outputRows w v z O X b) g x ^ d =
      ∑ b, profile (inputRows w v z X b) g x ^ d := by
  simp only [output_slot h hO hX,input_profile h hX]
  exact hO.powers _ d

theorem low_powers (h : Valid w v z) (hO : Balanced O) (d : ℕ) (g : G) (x : ℝ) :
    ∑ b, profile (low w v O b) g x ^ d = ∑ b, profile (v b) g x ^ d := by
  have he (b : B) := (h.spec g x b).2
  simp only [low_profile h hO,he]
  exact hO.powers _ d

theorem high_powers (h : Valid w v z) (hO : Balanced O) (d : ℕ) (g : G) (x : ℝ) :
    ∑ b, profile (high w v z O b) g x ^ d =
      ∑ b, profile (w.cap (v b) z) g x ^ d := by
  by_cases hx : x ∈ Ico w.lo w.hi
  · have hc (b : B) : profile (w.cap (v b) z) g x = (rest z (countAt v g x) b:ℝ) := by
      rw [w.cap_profile _ (h.support b),Window.fill,ite_eq_left hx,rest,
        Nat.cast_sub (h.spec g x b).1,(h.spec g x b).2]
    simp only [high_profile,ite_eq_left hx,hc]
    exact hO.powers _ d
  · have hc (b : B) : profile (w.cap (v b) z) g x = 0 :=
      w.tiles_zero (v b) _ g x hx
    simp only [high_profile,ite_eq_right hx,hc]

end Goldbach.Cubic.Period.Arch.Cap.Route
end
end FileArchCopiesRouteJoin

section FileArchCopiesRouteMass
/-!
Pass from pointwise conservation to the actual band masses. To allow
overlapping input bands of the same tag, the square uses every ordered
pair of bands, including the off-diagonal intersections.
-/
noncomputable section
open Finset
open scoped Classical

namespace Goldbach.Cubic.Period.Arch.Cap.Route
open Far (covers readBand profile)
open Window (labelWidth)

variable {G B I K : Type*}

/-- An empty interval represents either different tags or an empty intersection. -/
def meetBand (a b : Band G) : Band G :=
  if h : a.tag = b.tag ∧ max a.lo b.lo < min a.hi b.hi then
    ⟨a.tag,a.amp*b.amp,max a.lo b.lo,min a.hi b.hi,
      a.pos.trans_le (le_max_left _ _),h.2.le⟩
  else ⟨a.tag,0,a.lo,a.lo,a.pos,le_rfl⟩

theorem meet_covers (a b : Band G) (g : G) (x : ℝ) :
    covers (meetBand a b) g x ↔ covers a g x ∧ covers b g x := by
  unfold meetBand
  split
  next h =>
    constructor
    · rintro ⟨ht,hl,hu⟩
      have ha := max_le_iff.mp (show max a.lo b.lo ≤ x from hl)
      have hb := lt_min_iff.mp (show x < min a.hi b.hi from hu)
      exact ⟨⟨ht,ha.1,hb.1⟩,⟨h.1.symm.trans ht,ha.2,hb.2⟩⟩
    · rintro ⟨⟨ht,ha,hb⟩,⟨_,hc,hd⟩⟩
      exact ⟨ht,max_le ha hc,lt_min hb hd⟩
  next h =>
    constructor
    · rintro ⟨_,hl,hu⟩
      exact False.elim ((show x < a.lo from hu).not_ge hl)
    · rintro ⟨⟨ha,hl,hu⟩,⟨hb,hl',hu'⟩⟩
      exact False.elim (h ⟨ha.trans hb.symm,(max_le hl hl').trans_lt (lt_min hu hu')⟩)

theorem read_meet (a b : Band G) (g : G) (x : ℝ) :
    readBand (meetBand a b) g x = readBand a g x * readBand b g x := by
  by_cases ha : covers a g x
  · by_cases hb : covers b g x
    · have he := (meet_covers a b g x).mpr ⟨ha,hb⟩
      have h : a.tag = b.tag ∧ max a.lo b.lo < min a.hi b.hi :=
        ⟨ha.1.trans hb.1.symm,(max_le ha.2.1 hb.2.1).trans_lt (lt_min ha.2.2 hb.2.2)⟩
      simp only [readBand,ite_eq_left he,ite_eq_left ha,ite_eq_left hb]
      simp only [meetBand,dite_eq_left h]
    · simp [readBand,meet_covers,hb]
  · simp [readBand,meet_covers,ha]

theorem meet_depth (a b : Band G) :
    (meetBand a b).depth = (square G).pair (cell a) (cell b) := by
  by_cases ht : a.tag = b.tag
  · have hv : (square G).val (cell a).tag (cell b).tag = min := by
      simp only [square,cell,ite_eq_left ht]
    rw [Form.pair,hv,rect_contact]
    by_cases he : max a.lo b.lo < min a.hi b.hi
    · have h := And.intro ht he
      simp only [meetBand,dite_eq_left h,Band.depth,contact,ite_eq_left he,one_div,cell]
    · simp [meetBand,he,contact,Band.depth]
  · simp [Form.pair,square,cell,ht,rect,meetBand,Band.depth]

def pairs (u : I → Band G) (i : I × I) := meetBand (u i.1) (u i.2)

section Single
variable [Fintype I] [Fintype K] (u : I → Band G) (v : K → Band G)

theorem profile_pairs (g : G) (x : ℝ) :
    profile (pairs u) g x = profile u g x ^ 2 := by
  simp only [profile,pairs,Fintype.sum_prod_type,read_meet]
  rw [pow_two,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem depth_pairs : Family.depth (pairs u) = sqMass u := by
  simp only [Family.depth,pairs,Fintype.sum_prod_type,meet_depth,sqMass,Form.onBands,
    Form.total,Form.cross]

def labelDepth (g : G) := ∑ i, if (u i).tag = g then (u i).depth else 0

def labelSquare (g : G) := labelDepth (pairs u) g

theorem depth_congr (g : G) (h : ∀ x, profile u g x = profile v g x) :
    labelDepth u g = labelDepth v g := by
  obtain ⟨a,ha⟩ := (Set.finite_range (fun i => (u i).hi)).bddAbove
  obtain ⟨b,hb⟩ := (Set.finite_range (fun j => (v j).hi)).bddAbove
  have hu (i : I) : (u i).hi ≤ max a b := le_max_of_le_left (ha ⟨i,rfl⟩)
  have hv (j : K) : (v j).hi ≤ max a b := le_max_of_le_right (hb ⟨j,rfl⟩)
  unfold labelDepth
  rw [← Mass.label_depth u hu g,← Mass.label_depth v hv g,funext h]

theorem depth_sum [Fintype G] : Family.depth u = ∑ g, labelDepth u g := by
  unfold labelDepth Family.depth
  rw [Finset.sum_comm (s := univ (α := G))]
  simp

theorem square_sum [Fintype G] : sqMass u = ∑ g, labelSquare u g := by
  exact (depth_pairs u).symm.trans (depth_sum (pairs u))

/-- An exact split at any scale with separated profiles. Cancellation
outside the prescribed support is allowed within each input family. -/
theorem square_separated [Fintype G] {X : ℝ} (hX : 0 < X)
    (hs : ∀ g x, profile u g x = 0 ∨ profile v g (x/X) = 0) :
    sqMass (Family.joined u v X) = sqMass u + sqMass v / X := by
  have he (g : G) (x : ℝ) :
      profile (pairs (Family.joined u v X)) g x =
        profile (Family.joined (pairs u) (pairs v) X) g x := by
    rw [profile_pairs,Window.joined_profile u v hX,
      Window.joined_profile (pairs u) (pairs v) hX,profile_pairs,profile_pairs]
    rcases hs g x with h|h <;> simp [h]
  have hd : Family.depth (pairs (Family.joined u v X)) =
      Family.depth (Family.joined (pairs u) (pairs v) X) := by
    rw [depth_sum,depth_sum]
    exact sum_congr rfl fun g _ => depth_congr _ _ g (he g)
  rw [depth_pairs,Family.depth_join _ _ hX,depth_pairs,depth_pairs] at hd
  exact hd

end Single

variable [Fintype B] {ι κ : B → Type*} [∀ b, Fintype (ι b)] [∀ b, Fintype (κ b)]
variable (u : ∀ b, ι b → Band G) (v : ∀ b, κ b → Band G)

theorem deck_profile (g : G) (x : ℝ) :
    profile (deck u) g x = ∑ b, profile (u b) g x :=
  Fintype.sum_sigma (fun i : Σ b, ι b => readBand (deck u i) g x)

theorem deck_width (g : G) : labelWidth (deck u) g = ∑ b, labelWidth (u b) g :=
  Fintype.sum_sigma (fun i : Σ b, ι b => if (deck u i).tag = g then (deck u i).width else 0)

theorem deck_depth (g : G) : labelDepth (deck u) g = ∑ b, labelDepth (u b) g :=
  Fintype.sum_sigma (fun i : Σ b, ι b => if (deck u i).tag = g then (deck u i).depth else 0)

/-- All comparisons sum across output rows for a fixed tag. -/
structure Conserved : Prop where
  width : ∀ g, ∑ b, labelWidth (u b) g = ∑ b, labelWidth (v b) g
  depth : ∀ g, ∑ b, labelDepth (u b) g = ∑ b, labelDepth (v b) g
  square : ∀ g, ∑ b, labelSquare (u b) g = ∑ b, labelSquare (v b) g

theorem conserved_of_powers
    (h : ∀ (d : ℕ) g x, ∑ b, profile (u b) g x ^ d = ∑ b, profile (v b) g x ^ d) :
    Conserved u v := by
  have he (g : G) (x : ℝ) : profile (deck u) g x = profile (deck v) g x := by
    rw [deck_profile,deck_profile]
    simpa only [pow_one] using h 1 g x
  refine ⟨fun g => ?_,fun g => ?_,fun g => ?_⟩
  · rw [← deck_width,← deck_width]
    exact Window.label_congr _ _ g (he g)
  · rw [← deck_depth,← deck_depth]
    exact depth_congr _ _ g (he g)
  · let U := fun b => pairs (u b)
    let V := fun b => pairs (v b)
    change ∑ b, labelDepth (U b) g = ∑ b, labelDepth (V b) g
    rw [← deck_depth U,← deck_depth V]
    apply depth_congr
    intro x
    simp only [deck_profile,U,V,profile_pairs]
    exact h 2 g x

variable {u v} [Fintype G]

theorem Conserved.total_width (h : Conserved u v) :
    ∑ b, Family.width (u b) = ∑ b, Family.width (v b) := by
  simp only [Window.width_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact sum_congr rfl fun g _ => h.width g

theorem Conserved.total_depth (h : Conserved u v) :
    ∑ b, Family.depth (u b) = ∑ b, Family.depth (v b) := by
  simp only [depth_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact sum_congr rfl fun g _ => h.depth g

theorem Conserved.total_square (h : Conserved u v) :
    ∑ b, sqMass (u b) = ∑ b, sqMass (v b) := by
  simp only [square_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact sum_congr rfl fun g _ => h.square g

end Goldbach.Cubic.Period.Arch.Cap.Route
end
end FileArchCopiesRouteMass

section FileArchCopiesCapBits
/-!
Resolve a bounded integer profile into binary sheets using a common grid.
Each sheet takes exactly one of two complementary values on every cell.
The threshold convention is that of the finite batch masks.
-/
noncomputable section
open Finset
open Set (Ico)
open scoped Classical

namespace Goldbach.Cubic.Period.Arch.Cap.Window
open Far (profile)
open Dyadic.Batch (mask mask_threshold mask_card bit sum_bit)

variable {G ι : Type*} [Fintype ι] {z : ℕ} {p X : ℝ}

def mark (l : Fin z) (q : ℝ) : ℝ := if (l.val:ℝ)+1 ≤ q then 1 else 0

theorem mark_zero (l : Fin z) : mark l 0 = 0 := by
  have h : 0 < (l.val:ℝ)+1 := by positivity
  exact if_neg h.not_ge

theorem mark_cases (l : Fin z) (q : ℝ) : mark l q = 0 ∨ mark l q = 1 := by
  unfold mark
  split <;> simp

theorem marks {q : ℝ} (hq : ∃ n : ℕ, n ≤ z ∧ q = (n:ℝ)) :
    ∑ l : Fin z, mark l q = q := by
  obtain ⟨n,hn,rfl⟩ := hq
  have h1 : (1:ℝ) = 0 ∨ (1:ℝ) = 1 := Or.inr rfl
  have he (l : Fin z) : mark l n = bit (mask z n 1) l := by
    simp only [bit,mask_threshold h1,mul_one,mark]
  simp only [he,sum_bit,mask_card hn h1,mul_one]

variable (w : Window) (v : ι → Band G)

def low (l : Fin z) := w.tiles v (fun g x => mark l (profile v g x))

def high (l : Fin z) := w.tiles v (fun g x => 1 - mark l (profile v g x))

theorem sheet_split (l : Fin z) (i : G × w.Index v) :
    ((w.low v l i).amp = 0 ∧ (w.high v l i).amp = 1) ∨
    ((w.low v l i).amp = 1 ∧ (w.high v l i).amp = 0) := by
  rcases mark_cases l (profile v i.1 i.2.val) with h|h <;> simp [low,high,tiles,h]

theorem low_thin (l : Fin z) : Far.Thin (w.low v l) := by
  refine Far.thin_of_disjoint (fun i => ?_) (w.tiles_disjoint v _)
  rcases w.sheet_split v l i with h|h <;> simp [h.1]

theorem high_thin (l : Fin z) : Far.Thin (w.high v l) := by
  refine Far.thin_of_disjoint (fun i => ?_) (w.tiles_disjoint v _)
  rcases w.sheet_split v l i with h|h <;> simp [h.2]

variable [Fintype G]

theorem low_support (l : Fin z) : w.Supported (w.low v l) := w.tiles_zero v _

theorem high_support (l : Fin z) : w.Supported (w.high v l) := w.tiles_zero v _

theorem low_profile (hs : w.Supported v) (l : Fin z) (g : G) (x : ℝ) :
    profile (w.low v l) g x = mark l (profile v g x) := by
  rw [low,w.sample v (mark l)]
  by_cases hx : x ∈ Ico w.lo w.hi
  · rw [ite_eq_left hx]
  · rw [ite_eq_right hx,hs g x hx,mark_zero]

theorem high_profile (l : Fin z) (g : G) (x : ℝ) :
    profile (w.high v l) g x = w.fill 1 x - profile (w.low v l) g x := by
  rw [high,w.sample v (fun q => 1 - mark l q),low,w.sample v (mark l),fill]
  by_cases hx : x ∈ Ico w.lo w.hi <;> simp [hx]

theorem low_sum (hs : w.Supported v)
    (hc : ∀ g x, ∃ n : ℕ, n ≤ z ∧ profile v g x = (n:ℝ)) (g : G) (x : ℝ) :
    ∑ l : Fin z, profile (w.low v l) g x = profile v g x := by
  simp only [w.low_profile v hs]
  exact marks (hc g x)

theorem high_sum (hs : w.Supported v)
    (hc : ∀ g x, ∃ n : ℕ, n ≤ z ∧ profile v g x = (n:ℝ)) (g : G) (x : ℝ) :
    ∑ l : Fin z, profile (w.high v l) g x = profile (w.cap v z) g x := by
  simp only [w.high_profile v,sum_sub_distrib,w.low_sum v hs hc,w.cap_profile v hs,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold fill
  split <;> simp

/-- A real family of bands for a single sheet, with the complementary
cells at their final (dilated) locations. -/
def sheet (l : Fin z) (X : ℝ) := Family.joined (w.low v l) (w.high v l) X

theorem sheet_profile (hs : w.Supported v) (l : Fin z) (hX : 0 < X) (g : G) (x : ℝ) :
    profile (w.sheet v l X) g x =
      mark l (profile v g x) + (w.fill 1 (x/X) - mark l (profile v g (x/X))) := by
  rw [sheet,joined_profile _ _ hX,w.high_profile v,w.low_profile v hs,w.low_profile v hs]

theorem sheet_sum (hs : w.Supported v)
    (hc : ∀ g x, ∃ n : ℕ, n ≤ z ∧ profile v g x = (n:ℝ))
    (hX : 0 < X) (g : G) (x : ℝ) :
    ∑ l : Fin z, profile (w.sheet v l X) g x =
      profile (Family.joined v (w.cap v z) X) g x := by
  have h (l : Fin z) := joined_profile (w.low v l) (w.high v l) hX g x
  rw [joined_profile _ _ hX]
  simp only [sheet,h,sum_add_distrib,w.low_sum v hs hc,w.high_sum v hs hc]

theorem sheet_width (l : Fin z) (hX : 0 < X) (he : w.hi = p*w.lo) (g : G) :
    labelWidth (w.sheet v l X) g = Real.log p := by
  have h (x : ℝ) : profile (w.low v l) g x + profile (w.high v l) g x = w.fill 1 x := by
    rw [w.high_profile v,add_comm,sub_add_cancel]
  rw [sheet,w.paired_width _ _ hX g h,w.ratio he,one_mul]

theorem sheet_orbit (hs : w.Supported v) (l : Fin z) (hp : 1 < p) (he : w.hi = p*w.lo)
    (n : ℕ) (g : G) {x : ℝ} (hx : 0 < x) :
    ∃! k : ℤ, profile (w.sheet v l (p^n)) g (x*p^k) = 1 := by
  refine w.binary_orbit _ _ (w.low_support v l) hp he (w.high_profile v l) ?_ n g hx
  intro a y
  rw [w.low_profile v hs]
  exact mark_cases l _

end Goldbach.Cubic.Period.Arch.Cap.Window
end
end FileArchCopiesCapBits

section FileArchCopiesCapBatch
/-!
Terminal batch masks on the common subdivision. The complement is taken
inside Fin (Z J m) only on the window. Outside the window the entire
complementary row is zero, including at the excluded right endpoint.
-/
noncomputable section
open Finset
open Set (Ico)
open scoped Classical

namespace Goldbach.Cubic.Period.Arch.Dyadic.Batch
open Far (profile times)
open Cap (Window)
open Cap.Window (labelWidth mark)
open Sparse (piece)

variable {G H ρ : Type*} {m M : ℕ} {X p : ℝ}
variable [Fintype ρ] (e : G × ρ ≃ H) (t : ℕ → G) (r : ℕ → ℝ) (hr : Cuts m r)

abbrev lastRows (J : ℕ) := times (J:ℝ) (copiedSteps e t r hr)

variable (w : Window) (hl : w.lo ≤ 1) (hu : (2:ℝ)^m ≤ w.hi)

include hl hu in
theorem last_support (J : ℕ) : w.Supported (lastRows e t r hr J) := by
  intro g x hx
  by_contra hn
  obtain ⟨_,_,_,_,h₁,h₂⟩ := leaf_support e t r hr J g x hn
  exact hx ⟨hl.trans h₁,h₂.trans_le hu⟩

variable [Fintype H]

include hl hu in
theorem last_orbit (J : ℕ) (l : Fin (Z J m)) (hp : 1 < p) (he : w.hi = p*w.lo)
    (n : ℕ) (g : H) {x : ℝ} (hx : 0 < x) :
    ∃! k : ℤ, profile (w.sheet (lastRows e t r hr J) l (p^n)) g (x*p^k) = 1 :=
  w.sheet_orbit _ (last_support e t r hr w hl hu J) l hp he n g hx

include hl hu in
theorem last_width (J : ℕ) (hX : 0 < X) (he : w.hi = p*w.lo) (g : H) :
    labelWidth (Family.joined (lastRows e t r hr J)
      (w.cap (lastRows e t r hr J) (Z J m)) X) g = (Z J m:ℝ) * Real.log p := by
  rw [w.cap_width _ (last_support e t r hr w hl hu J) _ hX,w.ratio he]

variable [Group G] [Fact M.Prime] (P : leafSet e t r hr → Carry.Input H M)
variable (hS : ∀ i, (P i).S = piece (copiedSteps e t r hr) i)

private theorem size_bound {z : ℕ} (s : Finset (Fin z)) : s.card ≤ z := by
  simpa only [Fintype.card_fin] using card_le_univ s

include hS in
theorem last_counts (J : ℕ) (g : H) (x : ℝ) :
    ∃ n : ℕ, n ≤ Z J m ∧ profile (lastRows e t r hr J) g x = (n:ℝ) :=
  ⟨(finalMask e t r hr P J g x).card,size_bound _,(final_card e t r hr P hS J g x).symm⟩

include hS in
theorem complement_count (J : ℕ) (g : H) (x : ℝ) :
    (((finalMask e t r hr P J g x)ᶜ).card:ℝ) =
      (Z J m:ℝ) - profile (lastRows e t r hr J) g x := by
  rw [Finset.card_compl,Fintype.card_fin,Nat.cast_sub (size_bound _)]
  exact congrArg (fun y => (Z J m:ℝ) - y) (final_card e t r hr P hS J g x)

include hS in
theorem last_amp (J : ℕ) (i : H × w.Index (lastRows e t r hr J)) :
    (w.cap (lastRows e t r hr J) (Z J m) i).amp =
      (((finalMask e t r hr P J i.1 i.2.val)ᶜ).card:ℝ) :=
  (complement_count e t r hr P hS J i.1 i.2.val).symm

include hS hl hu in
theorem last_low (J : ℕ) (l : Fin (Z J m)) (g : H) (x : ℝ) :
    profile (w.low (lastRows e t r hr J) l) g x =
      bit (finalMask e t r hr P J g x) l := by
  rw [w.low_profile _ (last_support e t r hr w hl hu J)]
  simp only [mark,bit,final_threshold e t r hr P hS,lastRows]

include hS hl hu in
theorem last_high (J : ℕ) (l : Fin (Z J m)) (g : H) (x : ℝ) :
    profile (w.high (lastRows e t r hr J) l) g x =
      if x ∈ Ico w.lo w.hi then bit (finalMask e t r hr P J g x)ᶜ l else 0 := by
  by_cases hx : x ∈ Ico w.lo w.hi
  · rw [ite_eq_left hx,w.high_profile,last_low e t r hr w hl hu P hS,Window.fill,ite_eq_left hx]
    by_cases h : l ∈ finalMask e t r hr P J g x <;> simp [bit,h]
  · rw [ite_eq_right hx]
    exact w.high_support _ l g x hx

include hS hl hu in
theorem last_sheet (J : ℕ) (l : Fin (Z J m)) (hX : 0 < X) (g : H) (x : ℝ) :
    profile (w.sheet (lastRows e t r hr J) l X) g x =
      bit (finalMask e t r hr P J g x) l +
      if x/X ∈ Ico w.lo w.hi then bit (finalMask e t r hr P J g (x/X))ᶜ l else 0 := by
  rw [Window.sheet,Window.joined_profile _ _ hX,last_low e t r hr w hl hu P hS,
    last_high e t r hr w hl hu P hS]

include hS hl hu in
theorem last_sum_rows (J : ℕ) (hX : 0 < X) (g : H) (x : ℝ) :
    (∑ l : Fin (Z J m), profile (w.sheet (lastRows e t r hr J) l X) g x) =
      profile (Family.joined (lastRows e t r hr J)
        (w.cap (lastRows e t r hr J) (Z J m)) X) g x :=
  w.sheet_sum _ (last_support e t r hr w hl hu J) (last_counts e t r hr P hS J) hX g x

include hS hl hu in
theorem last_join (J : ℕ) (hX : 0 < X) (g : H) (x : ℝ) :
    profile (Family.joined (lastRows e t r hr J)
      (w.cap (lastRows e t r hr J) (Z J m)) X) g x =
      ((finalMask e t r hr P J g x).card:ℝ) +
      if x/X ∈ Ico w.lo w.hi then (((finalMask e t r hr P J g (x/X))ᶜ).card:ℝ) else 0 := by
  have hf : ((finalMask e t r hr P J g x).card:ℝ) = profile (lastRows e t r hr J) g x :=
    final_card e t r hr P hS J g x
  rw [w.cap_join _ (last_support e t r hr w hl hu J) _ hX,hf]
  by_cases hx : x/X ∈ Ico w.lo w.hi
  · rw [ite_eq_left hx,complement_count e t r hr P hS,Window.fill,ite_eq_left hx]
  · rw [ite_eq_right hx,Window.fill,ite_eq_right hx,last_support e t r hr w hl hu J g _ hx,
      sub_zero]

end Goldbach.Cubic.Period.Arch.Dyadic.Batch
end
end FileArchCopiesCapBatch

section FileArchCopiesRouteBatch
/-!
Conservation across all rows, and the original batch implementation of
the input counts. The high vector passed to the router consists of the
cardinalities of the complements of the INPUT masks.
-/
noncomputable section
open Finset
open Set (Ico)
open scoped Classical

namespace Goldbach.Cubic.Period.Arch.Cap.Route
open Far (profile)
open Window (labelWidth)

variable {G B : Type*} [Fintype B] [Fintype G] {ι : B → Type*} [∀ b, Fintype (ι b)]
variable {v : ∀ b, ι b → Band G} {w : Window} {z : ℕ} {O : (B → ℕ) → B → ℕ} {X p : ℝ}

theorem low_conserved (h : Valid w v z) (hO : Balanced O) : Conserved (low w v O) v :=
  conserved_of_powers _ _ (low_powers h hO)

theorem high_conserved (h : Valid w v z) (hO : Balanced O) :
    Conserved (high w v z O) (fun b => w.cap (v b) z) :=
  conserved_of_powers _ _ (high_powers h hO)

theorem joined_conserved (h : Valid w v z) (hO : Balanced O) (hX : w.hi/w.lo ≤ X) :
    Conserved (outputRows w v z O X) (inputRows w v z X) :=
  conserved_of_powers _ _ (joined_powers h hO hX)

theorem joined_width (h : Valid w v z) (hO : Balanced O) (hX : w.hi/w.lo ≤ X)
    (he : w.hi = p*w.lo) (g : G) :
    ∑ b, labelWidth (outputRows w v z O X b) g =
      (Fintype.card B:ℝ) * ((z:ℝ)*Real.log p) := by
  rw [(joined_conserved h hO hX).width g]
  have hw (b : B) : labelWidth (inputRows w v z X b) g = (z:ℝ)*Real.log p := by
    rw [inputRows,w.cap_width _ (h.support b) _ (positive hX),w.ratio he]
  simp only [hw,sum_const,card_univ,nsmul_eq_mul]

theorem joined_total_width (h : Valid w v z) (hO : Balanced O) (hX : w.hi/w.lo ≤ X)
    (he : w.hi = p*w.lo) :
    ∑ b, Family.width (outputRows w v z O X b) =
      (Fintype.card G:ℝ) * ((Fintype.card B:ℝ) * ((z:ℝ)*Real.log p)) := by
  simp only [Window.width_sum]
  rw [Finset.sum_comm]
  simp only [joined_width h hO hX he,sum_const,card_univ,nsmul_eq_mul]

theorem joined_square (h : Valid w v z) (hO : Balanced O) (hX : w.hi/w.lo ≤ X) :
    ∑ b, sqMass (outputRows w v z O X b) = ∑ b, sqMass (inputRows w v z X b) :=
  (joined_conserved h hO hX).total_square

/-- The square of a particular output splits into its own two pieces,
even though its total width need not equal the width of any input. -/
theorem output_square_split (w : Window) (v : ∀ b, ι b → Band G) (z : ℕ)
    (F : (B → ℕ) → B → ℕ) (hX : w.hi/w.lo ≤ X) (b : B) :
    sqMass (outputRows w v z F X b) =
      sqMass (low w v F b) + sqMass (high w v z F b) / X := by
  apply square_separated (low w v F b) (high w v z F b) (positive hX)
  intro g x
  by_cases hx : x ∈ Ico w.lo w.hi
  · exact Or.inr (support w v (fun q => F (rest z q)) b g _ (separate hX hx))
  · exact Or.inl (support w v F b g x hx)

/-- The whole routed output can be read by applying O to the low counts,
or by applying O afresh to the list of high counts. -/
theorem split_profile (h : Valid w v z) (hO : Balanced O) (hX : w.hi/w.lo ≤ X)
    (b : B) (g : G) (x : ℝ) :
    profile (outputRows w v z O X b) g x =
      (O (countAt v g x) b:ℝ) +
      if x/X ∈ Ico w.lo w.hi then (O (rest z (countAt v g (x/X))) b:ℝ) else 0 := by
  rw [outputRows,Window.joined_profile _ _ (positive hX),low_profile h hO,high_profile]

end Goldbach.Cubic.Period.Arch.Cap.Route

namespace Goldbach.Cubic.Period.Arch.Dyadic.Batch
open Cap (Window)
open Cap.Route (Valid countAt rest Balanced low high outputRows)
open Far (profile)
open Sparse (piece)

variable {G H B ρ : Type*} {m M : ℕ} [Fintype ρ]
variable (e : G × ρ ≃ H) (t : B → ℕ → G) (r : B → ℕ → ℝ) (hr : ∀ b, Cuts m (r b))

abbrev terminalRows (J : ℕ) (b : B) := lastRows e (t b) (r b) (hr b) J

variable [Fintype H] [Group G] [Fact M.Prime]
variable (P : ∀ b, leafSet e (t b) (r b) (hr b) → Carry.Input H M)
variable (hS : ∀ b i, (P b i).S = piece (copiedSteps e (t b) (r b) (hr b)) i)

def terminalMasks (J : ℕ) (g : H) (x : ℝ) (b : B) :=
  finalMask e (t b) (r b) (hr b) (P b) J g x

include hS in
theorem terminal_count (J : ℕ) (g : H) (x : ℝ) :
    countAt (terminalRows e t r hr J) g x =
      fun b => (terminalMasks e t r hr P J g x b).card := by
  funext b
  have he : profile (terminalRows e t r hr J b) g x =
      ((terminalMasks e t r hr P J g x b).card:ℝ) :=
    (final_card e (t b) (r b) (hr b) (P b) (hS b) J g x).symm
  rw [countAt,he,Nat.floor_natCast]

include hS in
theorem terminal_rest (J : ℕ) (g : H) (x : ℝ) :
    rest (Z J m) (countAt (terminalRows e t r hr J) g x) =
      fun b => ((terminalMasks e t r hr P J g x b)ᶜ).card := by
  rw [terminal_count e t r hr P hS]
  funext b
  rw [rest,Finset.card_compl,Fintype.card_fin]

variable (w : Window) (hl : w.lo ≤ 1) (hu : (2:ℝ)^m ≤ w.hi)

include hS hl hu in
theorem terminal_valid (J : ℕ) : Valid w (terminalRows e t r hr J) (Z J m) where
  support b := last_support e (t b) (r b) (hr b) w hl hu J
  integer b := last_counts e (t b) (r b) (hr b) (P b) (hS b) J

variable [Fintype B] {O : (B → ℕ) → B → ℕ} {X : ℝ}

include hS in
theorem terminal_high (J : ℕ) (F : (B → ℕ) → B → ℕ) (b : B) (g : H) (x : ℝ) :
    profile (high w (terminalRows e t r hr J) (Z J m) F b) g x =
      if x ∈ Ico w.lo w.hi then
        (F (fun a => ((terminalMasks e t r hr P J g x a)ᶜ).card) b:ℝ) else 0 := by
  rw [Cap.Route.high_profile,terminal_rest e t r hr P hS]

include hS hl hu in
theorem terminal_output (J : ℕ) (hO : Balanced O) (hX : w.hi/w.lo ≤ X)
    (b : B) (g : H) (x : ℝ) :
    profile (outputRows w (terminalRows e t r hr J) (Z J m) O X b) g x =
      (O (fun a => (terminalMasks e t r hr P J g x a).card) b:ℝ) +
      if x/X ∈ Ico w.lo w.hi then
        (O (fun a => ((terminalMasks e t r hr P J g (x/X) a)ᶜ).card) b:ℝ) else 0 := by
  have h := terminal_valid e t r hr P hS w hl hu J
  rw [Cap.Route.split_profile h hO hX,terminal_rest e t r hr P hS,
    terminal_count e t r hr P hS]

end Goldbach.Cubic.Period.Arch.Dyadic.Batch
end
end FileArchCopiesRouteBatch
