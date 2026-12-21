import Conjectures.Goldbach.AlreadZetaCompositumC4.Block012
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block007
import Mathlib.Tactic.LinearCombination
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block003
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Int
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.RamificationInertia.Basic

section FileGBRegions
/-!
# 把倒数交长分配给绝对层

单层区间由底素数和起点确定。界适用于所有区间，无须预先假定端点已切齐。
-/

noncomputable section
namespace Goldbach.Cubic.Period
open OAI.NumberTheory.Beal.Jets Finset
open scoped Classical

namespace Region
variable {a b c d e : ℝ}

theorem left_off (h : d ≤ a) : contact a b c d = 0 :=
  ite_eq_right <| not_lt.mpr ((min_le_right ..).trans (h.trans (le_max_left ..)))

theorem closed (h : max a c ≤ min b d) :
    contact a b c d = (max a c)⁻¹ - (min b d)⁻¹ := by
  rcases h.eq_or_lt with hh|hh
  · simp [contact,hh]
  · exact ite_eq_left hh

theorem append (h : c ≤ d) (k : d ≤ e) :
    contact a b c d + contact a b d e = contact a b c e := by
  by_cases h₁ : d ≤ a
  · rw [left_off h₁,zero_add]
    simp only [contact,max_eq_left h₁,max_eq_left (h.trans h₁)]
  by_cases h₂ : b ≤ d
  · rw [no_overlap h₂,add_zero]
    simp only [contact,min_eq_left h₂,min_eq_left (h₂.trans k)]
  have ha := (lt_of_not_ge h₁).le
  have hb := (lt_of_not_ge h₂).le
  have hl := max_le ha h
  have hu := le_min hb k
  rw [closed (show max a c ≤ min b d by rwa [min_eq_right hb]),
    closed (show max a d ≤ min b e by rwa [max_eq_right ha]),
    closed (hl.trans hu),min_eq_right hb,max_eq_right ha]
  abel

theorem pos (ha : 0 < a) : 0 ≤ contact a b c d := by
  unfold contact
  split
  · rename_i h
    have h₀ := ha.trans_le (le_max_left a c)
    exact sub_nonneg.mpr ((inv_le_inv₀ (h₀.trans h) h₀).mpr h.le)
  · exact le_rfl

theorem inside (ha : 0 < a) :
    contact a b c d ≤ if a < b then a⁻¹-b⁻¹ else 0 := by
  unfold contact
  split
  · rename_i h
    have hl := le_max_left a c
    have hr := min_le_left b d
    have hx := ha.trans_le hl
    have hy := hx.trans h
    rw [ite_eq_left (hl.trans_lt (h.trans_le hr))]
    exact sub_le_sub ((inv_le_inv₀ hx ha).mpr hl) ((inv_le_inv₀ (hy.trans_le hr) hy).mpr hr)
  · split
    · rename_i h
      exact sub_nonneg.mpr ((inv_le_inv₀ (ha.trans h) ha).mpr h.le)
    · exact le_rfl

variable {p : Nat.Primes} {L : ℝ} {G : Type}

def edge (p : Nat.Primes) (L : ℝ) (s : ℕ) := factor p s * L

theorem mono (p : Nat.Primes) (hL : 0 < L) : Monotone (edge p L) :=
  fun _ _ hi => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (prime_gt p).le hi) hL.le

def part (p : Nat.Primes) (L : ℝ) (j : ℕ) (u v : Band G) (s : ℕ) :=
  contact (max u.lo (factor p j*v.lo)) (min u.hi (factor p j*v.hi))
    (edge p L s) (edge p L (s+1))

theorem sum_part (hL : 0 < L) (p : Nat.Primes) (j : ℕ) (u v : Band G) (N : ℕ) :
    (∑ s : Fin N, part p L j u v s.val) =
      contact (max u.lo (factor p j*v.lo)) (min u.hi (factor p j*v.hi)) L (edge p L N) := by
  rw [Fin.sum_univ_eq_sum_range (part p L j u v)]
  induction N with
  | zero =>
    rw [Finset.sum_range_zero]
    have hm : edge p L 0 = L := by simp [edge,factor]
    rw [hm]
    exact (ite_eq_right <| not_lt.mpr ((min_le_right ..).trans (le_max_right ..))).symm
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,part]
    apply append _ (mono p hL (Nat.le_succ n))
    simpa only [edge,factor,pow_zero,one_mul] using mono p hL (Nat.zero_le n)

theorem sum_part_le (hL : 0 < L) (p : Nat.Primes) (j : ℕ) (u v : Band G) (N : ℕ) :
    (∑ s : Fin N, part p L j u v s.val) ≤
      contact u.lo u.hi (factor p j*v.lo) (factor p j*v.hi) := by
  rw [sum_part hL]
  exact inside (u.pos.trans_le (le_max_left ..))

theorem part_nonneg (p : Nat.Primes) (j : ℕ) (u v : Band G) (s : ℕ) :
    0 ≤ part p L j u v s := pos (u.pos.trans_le (le_max_left ..))

variable {N : ℕ} {D E : Type} (M : Mesh p N D) (u : E → Band G)

theorem where_layer (r s : Fin N) (d : D) {x : ℝ} (hx : x ∈ M.slab r d) :
    x ∈ Set.Ico (edge p M.whole.lo s.val) (edge p M.whole.lo (s.val+1)) ↔ r = s := by
  have h : x ∈ Set.Ico (edge p M.whole.lo r.val) (edge p M.whole.lo (r.val+1)) :=
    M.slab_in r d hx
  refine ⟨fun k => ?_,fun he => he ▸ h⟩
  rcases lt_trichotomy r s with hb|hb|hb
  · exact (h.2.not_ge ((mono p M.whole.pos hb).trans k.1)).elim
  · exact hb
  · exact (k.2.not_ge ((mono p M.whole.pos hb).trans h.1)).elim

theorem card_piece [Fintype D]
    (h : M.Aligned (fun i => (u i).lo) (fun i => (u i).hi)) (i k : E) (j : ℕ) (s : Fin N) :
    (∑ d, if M.active (fun i => (u i).lo) (fun i => (u i).hi) i s d ∧
      M.echo (fun i => (u i).lo) (fun i => (u i).hi) k j s d
      then (M.band d).width / factor p s.val else 0) =
      part p M.whole.lo j (u i) (u k) s.val := by
  let a := max (u i).lo (factor p j*(u k).lo)
  let b := min (u i).hi (factor p j*(u k).hi)
  let l := edge p M.whole.lo s.val
  let r := edge p M.whole.lo (s.val+1)
  let f (t : Fin N) (d : D) :=
    (M.active (fun i => (u i).lo) (fun i => (u i).hi) i t d ∧
    M.echo (fun i => (u i).lo) (fun i => (u i).hi) k j t d) ∧ t = s
  have ha : M.whole.lo ≤ max a l := (h.1 i).trans ((le_max_left ..).trans (le_max_left ..))
  have hb : min b r ≤ M.upper := (min_le_left ..).trans ((min_le_left ..).trans (h.2.1 i))
  have hf (t d x) (hx : x ∈ M.slab t d) : x ∈ Set.Ico (max a l) (min b r) ↔ f t d := by
    unfold a b l r f
    rw [← Set.Ico_inter_Ico,Set.mem_inter_iff,where_layer M t s d hx,
      ← Set.Ico_inter_Ico,Set.mem_inter_iff,← h.delayed k j t d hx]
    refine and_congr (and_congr (h.2.2 i t d _ hx) ?_) Iff.rfl
    rw [Set.mem_Ico,Set.mem_Ico,le_div_iff₀' (factor_pos ..),div_lt_iff₀' (factor_pos ..)]
  have ht := M.sum_cells (fun z => -(1/z)) f ha hb hf
  simp only [neg_sub_neg,one_div] at ht
  have heq (t : Fin N) (d : D) : (M.slab t d).lo⁻¹ - (M.slab t d).hi⁻¹ =
      (M.band d).width / factor p t.val := by
    simpa only [OAI.NumberTheory.Beal.Band.width,one_div] using M.slab_width t d
  simp_rw [heq] at ht
  rw [Finset.sum_eq_single_of_mem s (mem_univ _)] at ht
  · refine Eq.trans ?_ ht
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hg : M.active (fun i => (u i).lo) (fun i => (u i).hi) i s d ∧
      M.echo (fun i => (u i).lo) (fun i => (u i).hi) k j s d
    · rw [ite_eq_left hg,ite_eq_left (show f s d from ⟨hg,rfl⟩)]
    · rw [ite_eq_right hg,ite_eq_right (show ¬ f s d from fun hh => hg hh.1)]
  · intro t _ hn
    simp [f,hn]

end Region
end Goldbach.Cubic.Period
end
end FileGBRegions

section FileRieszWeighted
/-!
SPDX-License-Identifier: Apache-2.0

# 任意振幅的二次性与可变的小素点

先把每个例外素点的读数限制到单位振幅，然后按两项的振幅相乘。
同一次测量中只改变标记重数。对浓缩后的整行，二次性不依赖
补段选法，也不需要例外素点在不同试验中的取值收敛。
-/

noncomputable section
namespace Goldbach.Cubic.Period
open Filter NumberField
open scoped Classical Topology

variable {G ι κ : Type} [Fintype ι] [Fintype κ]

def Band.unit (u : Band G) : Band G := {u with amp := 1}

def boost (t : ℝ) (u : ι → Band G) (i : ι) : Band G :=
  {u i with amp := t * (u i).amp}

namespace Site

/-- 对带的单位振幅读数作双线性延拓。 -/
def linear (s : Site G) : Site G where
  base := s.base
  gt := s.gt
  cap := s.cap
  cap_nonneg := s.cap_nonneg
  entry x j u v := u.amp * v.amp * s.entry x j u.unit v.unit
  bound x j u v := by
    have h := s.bound x j u.unit v.unit
    simp only [Band.unit,one_mul,abs_one,mul_one] at h
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq ?_
    ring

theorem linear_pair (s : Site G) (x : ℝ) (u v : Band G) :
    s.linear.pair x u v = u.amp * v.amp * s.pair x u.unit v.unit := by
  simp only [linear,pair,tsum_mul_left]

theorem linear_boost (s : Site G) (x t : ℝ) (u : ι → Band G) :
    s.linear.bill x (boost t u) = t^2 * s.linear.bill x u := by
  simp only [bill,tally,linear_pair,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [boost,Band.unit]
  ring

end Site

theorem width_boost (t : ℝ) (u : ι → Band G) :
    Family.width (boost t u) = t * Family.width u := by
  simp only [Family.width,Band.width,boost,Finset.mul_sum,mul_assoc]

theorem depth_boost (t : ℝ) (u : ι → Band G) :
    Family.depth (boost t u) = t * Family.depth u := by
  simp only [Family.depth,Band.depth,boost,Finset.mul_sum,mul_assoc]

theorem residual_boost [Group G] [Fintype G] [DecidableEq G]
    (sh : G → ℕ → ℝ) (K : ℕ) (t : ℝ) (u : ι → Band G) :
    Family.residual sh K (boost t u) = t^2 * Family.residual sh K u := by
  have h : Family.cost sh K (boost t u) (boost t u) 1 = t^2 * Family.cost sh K u u 1 := by
    simp only [Family.cost,Band.cost,boost,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [Family.residual,Family.residual,h,width_boost,depth_boost]
  ring

theorem form_boost (F : Arch.Form G) (t : ℝ) (u : ι → Band G) :
    F.onBands (boost t u) = t^2 * F.onBands u := by
  simp only [Arch.Form.onBands,Arch.Form.total,Arch.Form.cross,Arch.Form.pair,Arch.cell,
    boost,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem square_boost (t : ℝ) (u : ι → Band G) :
    Arch.sqMass (boost t u) = t^2 * Arch.sqMass u :=
  form_boost _ _ _

/-- 一次固定数域上的全读数。各例外素点归一到单位振幅后求和。 -/
structure Reading (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] where
  main : FormData M
  count : ℕ
  extra : Fin count → Site Gal(M/ℚ)

namespace Reading

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M] (a : Reading M)

def rem (x : ℝ) (u : ι → Band Gal(M/ℚ)) :=
  Site.late (fun k => (a.extra k).linear) x u

def J (x : ℝ) (u : ι → Band Gal(M/ℚ)) := a.main.finitePart u + a.rem x u

def W (x : ℝ) (u : ι → Band Gal(M/ℚ)) := a.main.energy u - a.rem x u

def gamma (u : ι → Band Gal(M/ℚ)) := Arch.archGamma a.main.conj a.main.invol u

theorem balance (x : ℝ) (u : ι → Band Gal(M/ℚ)) :
    a.J x u + a.W x u = a.gamma u + a.main.disc * Arch.sqMass u / 2 := by
  unfold J W gamma FormData.energy Arch.contribution
  ring

theorem rem_boost (x t : ℝ) (u : ι → Band Gal(M/ℚ)) :
    a.rem x (boost t u) = t^2 * a.rem x u := by
  simp only [rem,Site.late,Site.linear_boost,Finset.mul_sum]

theorem J_boost (x t : ℝ) (u : ι → Band Gal(M/ℚ)) :
    a.J x (boost t u) = t^2 * a.J x u := by
  rw [J,J,FormData.finitePart,FormData.finitePart,residual_boost,rem_boost,mul_add]

theorem gamma_boost (t : ℝ) (u : ι → Band Gal(M/ℚ)) :
    a.gamma (boost t u) = t^2 * a.gamma u := by
  simp only [gamma,Arch.archGamma,form_boost,← Finset.mul_sum,mul_div_assoc]

theorem W_boost (x t : ℝ) (u : ι → Band Gal(M/ℚ)) :
    a.W x (boost t u) = t^2 * a.W x u := by
  have h := a.balance x (boost t u)
  rw [J_boost,gamma_boost,square_boost] at h
  linear_combination h - t^2 * a.balance x u

theorem J_exit (u : ι → Band Gal(M/ℚ)) (v : κ → Band Gal(M/ℚ)) :
    Tendsto (fun x => a.J x (Family.joined u v x) - a.J x u) atTop (𝓝 0) := by
  have h := (Family.removal M a.main.cutoff u v).sub_const (a.main.finitePart u)
  change Tendsto _ _ (𝓝 (a.main.finitePart u - a.main.finitePart u)) at h
  rw [sub_self] at h
  have l := h.add (Site.correction (fun k => (a.extra k).linear) u v)
  rw [zero_add] at l
  refine l.congr' (Eventually.of_forall fun x => ?_)
  unfold J rem FormData.finitePart
  ring

theorem W_exit (u : ι → Band Gal(M/ℚ)) (v : κ → Band Gal(M/ℚ)) :
    Tendsto (fun x => a.W x (Family.joined u v x) - a.W x u) atTop (𝓝 0) := by
  have h := (a.main.energy_exit u v).sub_const (a.main.energy u)
  rw [sub_self] at h
  have l := h.sub (Site.correction (fun k => (a.extra k).linear) u v)
  rw [sub_self] at l
  refine l.congr' (Eventually.of_forall fun x => ?_)
  unfold W rem
  ring

end Reading
end Goldbach.Cubic.Period
end
end FileRieszWeighted

section FileGBExtras
/-!
# 有限变层核给出一个实参 Site

整数阶数表的读数在每个实参处逐项精确。未使用的频率段仍有统一上界。
-/

noncomputable section
namespace Goldbach.Cubic.Period
open OAI.NumberTheory.Beal.Jets NumberField Finset Goldbach.Arithmetic.Contact
open scoped Classical

variable {p : Nat.Primes} {G : Type} {C : ℝ}

structure Layers (p : Nat.Primes) (G : Type) (C : ℝ) where
  start : ℝ
  pos : 0 < start
  count : ℕ
  Q : Fin count → ℕ → G → G → ℝ
  small : ∀ s j g h, |Q s j g h| ≤ C

namespace Layers
variable (q : Layers p G C) (j : ℕ) (u v : Band G)

def term :=
  ∑ s : Fin q.count, Mesh.partWeight j * (q.Q s j u.tag v.tag * (u.amp*v.amp)) *
    Region.part p q.start j u v s.val

theorem estimate (hc : 0 ≤ C) :
    |q.term j u v| ≤ C * |u.amp*v.amp| * contact u.lo u.hi (factor p j*v.lo) (factor p j*v.hi) := by
  have hw : |Mesh.partWeight j| ≤ 1 := by unfold Mesh.partWeight; split <;> norm_num
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Region.sum_part_le q.pos p j u v q.count)
    (mul_nonneg hc (abs_nonneg _)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  have hs : 0 ≤ Region.part p q.start j u v s.val := Region.part_nonneg ..
  rw [abs_mul,abs_of_nonneg hs,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (by positivity) hw).trans
      (mul_le_mul_of_nonneg_right (q.small s j u.tag v.tag) (abs_nonneg _))) hs

def site (Q : ℝ → Layers p G C) (hc : 0 ≤ C) : Site G where
  base := p.val
  gt := prime_gt p
  cap := C
  cap_nonneg := hc
  entry x := (Q x).term
  bound x j u v := (Q x).estimate j u v hc

theorem scale (a b : ℝ) :
    q.term j {u with amp := a} {v with amp := b} =
    a*b*q.term j {u with amp := 1} {v with amp := 1} := by
  unfold term
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  change Mesh.partWeight j * (q.Q s j u.tag v.tag * (a*b)) * Region.part p q.start j u v s.val =
    a*b * (Mesh.partWeight j * (q.Q s j u.tag v.tag * (1*1)) * Region.part p q.start j u v s.val)
  ring

theorem linear (Q : ℝ → Layers p G C) (hc : 0 ≤ C) :
    (site Q hc).linear = site Q hc := by
  unfold Site.linear site
  congr 1
  funext x j u v
  exact ((Q x).scale j u v u.amp v.amp).symm

theorem high (hc : 0 ≤ C) (hu : u.hi ≤ factor p q.count*q.start) (hv : q.start ≤ v.lo)
    (hj : q.count < j) : q.term j u v = 0 := by
  have hh : u.hi ≤ factor p j*v.lo := hu.trans
    (mul_le_mul (pow_le_pow_right₀ (prime_gt p).le hj.le) hv q.pos.le (factor_pos ..).le)
  have he := q.estimate j u v hc
  rw [no_overlap hh,mul_zero] at he
  exact abs_nonpos_iff.mp he

theorem pair (Q : ℝ → Layers p G C) (hc : 0 ≤ C) (x : ℝ)
    (hu : u.hi ≤ factor p (Q x).count*(Q x).start) (hv : (Q x).start ≤ v.lo) :
    (site Q hc).pair x u v = ∑ j ∈ Iic (Q x).count, (Q x).term j u v := by
  exact tsum_eq_sum (fun j h => (Q x).high j u v hc hu hv (lt_of_not_ge (mt mem_Iic.mpr h)))

variable {N : ℕ} {D E : Type} [Group G] [Fintype G]
variable {K : Type} [Field K] [NumberField K]
variable (P : Prism p K) (e : G ≃ (K →+* ℂ_[p])) (M : Mesh p N D)

def shiftedTable (hb : Prism.Bounded p K C) : Layers p G C where
  start := M.whole.lo
  pos := M.whole.pos
  count := N
  Q := Mesh.atDelay fun s u => shifted (P.stack e s u)
  small := fun _ _ g h => hb.average P e _ _ g h

variable [Fintype D] [Fintype E] (f : E → Band G)
variable (hf : M.Aligned (fun i => (f i).lo) (fun i => (f i).hi))

include hf in
omit [Fintype E] in
theorem local_term (hb : Prism.Bounded p K C) (i k : E) :
    (shiftedTable P e M hb).term j (f i) (f k) =
      ∑ s, ∑ d, M.chunk (fun i => (f i).lo) (fun i => (f i).hi)
        (Mesh.atDelay fun s u => shifted (P.stack e s u)) (fun i => (f i).tag)
          (fun i => (f i).amp) s d j i k := by
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [shiftedTable,Mesh.chunk,Mesh.portion,← Finset.mul_sum]
  congr 1
  exact (Region.card_piece M f hf i k j s).symm

variable [LinearOrder G]

include hf in
theorem exact_table (a : E → ℕ) (ha : ∀ i, (f i).amp = a i)
    (hb : Prism.Bounded p K C) (Q : ℝ → Layers p G C) (x : ℝ) (hq : Q x = shiftedTable P e M hb) :
    (site Q hb.1).bill x f =
      (∑ r : G, (M.toTable e).cross P (M.orders (fun i => (f i).lo) (fun i => (f i).hi)
        (fun i => (f i).tag*r) a)) / (Fintype.card G:ℝ) := by
  rw [Mesh.average_contact P e (fun i => (f i).tag) a hf]
  unfold Site.bill Site.tally
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have hu : (f i).hi ≤ factor p (Q x).count*(Q x).start := by rw [hq]; exact hf.2.1 i
  have hv : (Q x).start ≤ (f k).lo := by rw [hq]; exact hf.1 k
  rw [pair (f i) (f k) Q hb.1 x hu hv,hq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [local_term j P e M f hf hb]
  simp only [ha]

end Layers
end Goldbach.Cubic.Period
end


/-!
# 显式记录带符号的有限位清单

有限个底素数可以增加或扣去。每个实参数的格在每个素数处单独选择。
-/

noncomputable section
namespace Goldbach.Cubic.Period
open OAI.NumberTheory.Beal.Jets NumberField Finset Goldbach.Arithmetic.Contact
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {G : Type}

namespace Site

def times (s : Site G) (r : ℝ) : Site G where
  base := s.base
  gt := s.gt
  cap := |r| * s.cap
  cap_nonneg := mul_nonneg (abs_nonneg _) s.cap_nonneg
  entry x j u v := r * s.entry x j u v
  bound x j u v := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (s.bound x j u v) (abs_nonneg _)).trans_eq ?_
    ring

variable {E : Type} [Fintype E]
theorem times_bill (s : Site G) (r x : ℝ) (u : E → Band G) :
    (s.times r).linear.bill x u = r * s.linear.bill x u := by
  unfold bill tally
  simp only [linear_pair,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm r]
  simp only [pair,times,tsum_mul_left]

end Site

structure LatticeData (p : Nat.Primes) where
  N : ℕ
  D : Type
  sized : Fintype D
  mesh : Mesh p N D

namespace LatticeData
variable {E F : Type} {p : Nat.Primes}
variable (L : LatticeData p)

def covers (u : E → Band G) := Family.onMesh u L.mesh

variable [Fintype E]

theorem common (p : Nat.Primes) (J : Type) [Fintype J] (F : J → Type)
    [∀ i, Fintype (F i)] (u : ∀ i, F i → Band G) :
    ∃ L : LatticeData p, ∀ i, L.covers (u i) := by
  let v : (Σ i, F i) → Band G := fun z => u z.1 z.2
  obtain ⟨N,D,hD,M,hM⟩ := Mesh.exists_mesh p (fun z => (v z).lo) (fun z => (v z).hi)
    (fun z => (v z).pos)
  exact ⟨⟨N,D,hD,M⟩,fun i => ⟨fun j => hM.1 ⟨i,j⟩,fun j => hM.2.1 ⟨i,j⟩,
    fun j => hM.2.2 ⟨i,j⟩⟩⟩

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
variable (v : FinPlace K) (P : Prism v.resPrime K) (B : LatticeData v.resPrime)
variable (u : E → Band Gal(K/ℚ)) (a : E → ℕ)

def value (r : Gal(K/ℚ)) : ℝ :=
  letI := B.sized
  (Family.actual v B.mesh).cross P (B.mesh.orders (fun i => (u i).lo) (fun i => (u i).hi)
    (fun i => (u i).tag*r) a)

def averaged : ℝ :=
  (∑ r, value v P B u a r) / (Fintype.card Gal(K/ℚ):ℝ)

variable (M : ℝ → LatticeData v.resPrime)

def kernels {C : ℝ} (hc : Prism.Bounded v.resPrime K C) (x : ℝ) :=
  Layers.shiftedTable P (Prism.branchEquiv (Prism.atPlace v)) (M x).mesh hc

def raw : Site Gal(K/ℚ) :=
  let h := (Prism.uniform_bound v.resPrime K).choose_spec
  Layers.site (kernels v P M h) h.1

theorem raw_bill (x : ℝ) (h : (M x).covers u) (ha : ∀ i, (u i).amp = a i) :
    (raw v P M).linear.bill x u = averaged v P (M x) u a := by
  let _ := (M x).sized
  have hb := (Prism.uniform_bound v.resPrime K).choose_spec
  rw [raw,Layers.linear]
  exact Layers.exact_table P (Prism.branchEquiv (Prism.atPlace v)) (M x).mesh u
    h a ha hb (kernels v P M hb) x rfl

end LatticeData
end Goldbach.Cubic.Period
end

noncomputable section
namespace Goldbach.Cubic.Period.LatticeData
open OAI.NumberTheory.Beal.Jets NumberField Finset
open OAI.NumberTheory.Transcendence.Arith
open Family (atPower capIndex read_place target localSum)
open scoped Classical

variable {G E : Type} [Group G] [Fintype E] {T : ℕ}

def rotate (u : E → Band G) (r : G) : E → Band G := fun i => {u i with tag := (u i).tag*r}

theorem at_rotate (u : E → Band G) (r : G) (p T : ℕ) (g : G) :
    atPower (rotate u r) p T g = atPower u p T g := by
  simp only [atPower,rotate,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
variable (v : FinPlace K) (P : Prism v.resPrime K) (B : LatticeData v.resPrime)
variable (u : E → Band Gal(K/ℚ)) (a : E → ℕ)

theorem average_free (h : B.covers u) (ha : ∀ i, (u i).amp = a i) (ht : capIndex u ≤ T)
    (g : Gal(K/ℚ)) (hd : ¬ (v.resPrime.val:ℤ) ∣ discr K) (hg : IsArithFrobAt ℤ g v.asIdeal) :
    averaged v P B u a = atPower u v.resPrime.val T g := by
  let _ := B.sized
  have he (r : Gal(K/ℚ)) : value v P B u a r = atPower u v.resPrime.val T g :=
    (read_place a v (rotate u r) ha (J := B.mesh) h ht P g hd hg).2.2.trans
      (at_rotate u r _ _ g)
  unfold averaged
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

variable (L : ∀ p : Nat.Primes, ℝ → LatticeData p)
variable (R : ∀ v : FinPlace K, Prism v.resPrime K)
variable {n : ℕ} (z : Fin n → FinPlace K) (w : Fin n → ℝ) (F : FormData K)

def ledger : Reading K where
  main := F
  count := n
  extra i := (raw (z i) (R (z i)) (L (z i).resPrime)).times (w i)

def amount (x : ℝ) (u : E → Band Gal(K/ℚ)) (a : E → ℕ) (v : FinPlace K) :=
  averaged v (R v) (L v.resPrime x) u a

theorem remainder (x : ℝ) (ha : ∀ i, (u i).amp = a i)
    (hs : ∀ p, (L p x).covers u) :
    (ledger L R z w F).rem x u = ∑ i, w i * amount L R x u a (z i) := by
  unfold Reading.rem Site.late ledger
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Site.times_bill _ (w i) x u).trans
    (congrArg (fun z => w i*z) (raw_bill (z i) (R (z i)) u a (L (z i).resPrime) x (hs _) ha))

theorem main_part (x : ℝ) (ha : ∀ i, (u i).amp = a i)
    (hs : ∀ p, (L p x).covers u) (ht : capIndex u ≤ T)
    (hd : ∀ p : ℕ, p.Prime → F.cutoff < p → ¬ (p:ℤ) ∣ discr K) :
    target F.cutoff u = localSum F.cutoff T (amount L R x u a) := by
  refine Family.on_places u ht hd _ ?_
  intro y hy _ g hg
  exact (average_free y (R y) (L y.resPrime x) u a (hs _) ha ht g
    (hd _ y.resPrime.property hy) hg).symm

theorem full (x : ℝ) (ha : ∀ i, (u i).amp = a i)
    (hs : ∀ p, (L p x).covers u) (ht : capIndex u ≤ T)
    (hd : ∀ p : ℕ, p.Prime → F.cutoff < p → ¬ (p:ℤ) ∣ discr K) :
    (ledger L R z w F).J x u =
      (localSum F.cutoff T (amount L R x u a) + ∑ i, w i * amount L R x u a (z i))
        - Family.width u * Family.depth u / Fintype.card Gal(K/ℚ) := by
  change target F.cutoff u - _ + (ledger L R z w F).rem x u = _
  rw [main_part u a L R F x ha hs ht hd,remainder u a L R z w F x ha hs,sub_add_eq_add_sub]

end Goldbach.Cubic.Period.LatticeData
end
end FileGBExtras

section FileGBRoute
/-!
# 把消元固定到一张公共带表

同标签的小段只需互斥。每列的多重集合不变，截面上可同时比较
带对数长度、带倒数长度与平方积分，远带和近带可以选不同主元。
-/

noncomputable section
namespace Goldbach.Arithmetic.Mixer
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family
open OAI.NumberTheory.Beal.Jets NumberField Finset Sum
open scoped Classical

variable {B C G E D : Type} [Fintype B] [Fintype C] [Fintype E] (M : Mixer B)
variable (u : E → Band G) (q : B → E → ℕ)

def column (i : B) (e : E) := M.order (fun j => q j e) i

def Scalable : Prop := ∀ k : ℕ, ∀ f : B → ℕ, ∀ j,
    M.order (fun i => k*f i) j = k*M.order f j

theorem scalable_one : one.Scalable := fun _ _ _ => rfl

theorem Scalable.combine {M : Mixer B} {R : Mixer C} (hm : M.Scalable) (hr : R.Scalable)
    (v : Bool) : (M.combine R v).Scalable := by
  intro k f i
  change merged M R (fun j => k*f j) i = k * merged M R f i
  unfold Scalable at hm hr
  simp only [merged,Function.comp_def]
  cases i with
  | inl i =>
    by_cases hi : i = M.root
    · subst i
      rw [atL,atL,hm,hr,mul_min_of_nonneg _ _ (Nat.zero_le k)]
    · rw [offL _ _ _ _ _ _ hi,offL _ _ _ _ _ _ hi]
      exact hm _ _ _
  | inr i =>
    by_cases hi : i = R.root
    · subst i
      rw [atR,atR,hm,hr,mul_max_of_nonneg _ _ (Nat.zero_le k)]
    · rw [offR _ _ _ _ _ _ hi,offR _ _ _ _ _ _ hi]
      exact hr _ _ _

theorem zero_order (i : B) : M.order (fun _ => 0) i = 0 := by
  have h := M.balance (fun _ => 0) id
  simp only [id,Finset.sum_const_zero] at h
  exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans_eq h)

theorem column_sum (w : E → ℝ) (f : ℕ → ℕ) :
    (∑ j, ∑ i, (f (M.column q j i):ℝ) * w i) = ∑ j, ∑ i, (f (q j i):ℝ) * w i := by
  rw [Finset.sum_comm, Finset.sum_comm (s := univ) (t := univ)
    (f := fun j i => (f (q j i):ℝ)*w i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,← Nat.cast_sum]
  exact congrArg (fun n : ℕ => (n:ℝ)*w i) (M.balance (fun j => q j i) f)

theorem width_balance :
    ∑ j, width (withOrders u (M.column q j)) = ∑ j, width (withOrders u (q j)) :=
  M.column_sum q (fun i => Real.log ((u i).hi / (u i).lo)) id

theorem depth_balance :
    ∑ j, depth (withOrders u (M.column q j)) = ∑ j, depth (withOrders u (q j)) :=
  M.column_sum q (fun i => 1/(u i).lo - 1/(u i).hi) id

set_option maxHeartbeats 550000 in
theorem square_balance (hs : Arch.DisjointTags u) :
    ∑ j, Arch.sqMass (withOrders u (M.column q j)) = ∑ j, Arch.sqMass (withOrders u (q j)) := by
  have h (a : E → ℕ) : Arch.sqMass (withOrders u a) =
      ∑ e, (a e:ℝ)^2 * (1/(u e).lo-1/(u e).hi) := Arch.sqMass_eq (u := withOrders u a) hs
  simp only [h]
  have eq := M.column_sum q (fun i => 1/(u i).lo-1/(u i).hi) (fun n => n^2)
  simp only [Nat.cast_pow] at eq
  exact eq

theorem pick_cell (hs : Arch.DisjointTags u) (g : G) (x : ℝ) :
    (∀ a, counts u a g x = 0) ∨ ∃ i, ∀ a, counts u a g x = a i := by
  by_cases h : ∃ i, (u i).tag = g ∧ x ∈ Set.Ico (u i).lo (u i).hi
  · obtain ⟨i,he,hx⟩ := h
    right
    refine ⟨i,fun a => ?_⟩
    rw [counts,Finset.sum_eq_single_of_mem i (mem_univ _)]
    · simp [he,hx]
    · intro j _ hj
      by_cases hm : (u j).tag = g
      · have hn : x ∉ Set.Ico (u j).lo (u j).hi := by
          intro hy
          rcases hs j i hj (hm.trans he.symm) with ht|ht
          · exact (ht.trans hx.1).not_gt hy.2
          · exact (ht.trans hy.1).not_gt hx.2
        simp [hm,hn]
      · simp [hm]
  left
  intro a
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases he : (u i).tag = g
  · simp [he,show x ∉ Set.Ico (u i).lo (u i).hi from fun hx => h ⟨i,he,hx⟩]
  · simp [he]

theorem at_point (hs : Arch.DisjointTags u) (g : G) (x : ℝ) (j : B) :
    M.order (fun i => counts u (q i) g x) j = counts u (M.column q j) g x := by
  rcases pick_cell u hs g x with h|⟨i,h⟩
  · simp only [h,M.zero_order]
  · simp only [h,column]

end Goldbach.Arithmetic.Mixer
end

noncomputable section
namespace Goldbach.Arithmetic.Mixer
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family
open OAI.NumberTheory.Beal.Jets NumberField Finset
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {B E D : Type} [Fintype B] [Fintype E] (M : Mixer B)
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable (v : FinPlace K) {N : ℕ} (J : Mesh v.resPrime N D)
variable (u : E → Band Gal(K/ℚ)) (q : B → E → ℕ)

theorem materialize (hs : Arch.DisjointTags u) (j : B) :
    M.profile (fun i => marks u J (q i)) j = marks u J (M.column q j) := by
  funext d z
  unfold profile
  simp_rw [← counts_at u _ J d z]
  exact M.at_point u q hs _ _ j

variable [Fintype D] [LinearOrder Gal(K/ℚ)] (P : Prism v.resPrime K)

def charge (c j : ℕ) (t : B → ℝ) :=
  (∑ i, width (withOrders u (M.column q i)) * t i) +
    ((∑ i, (actual v J).cross P (marks u J (M.column q i))) -
      ∑ i, (actual v J).cross P (marks u J (q i))) +
    j * (-Real.log (v.abv c)) * ∑ i, depth (withOrders u (q i))

theorem charge_eq (hs : Arch.DisjointTags u) (hm : onMesh u J) (c j : ℕ) (t : B → ℝ) :
    M.price (actual v J) P (fun i => marks u J (q i)) c j t =
      M.charge v J u q P c j t := by
  have hl (i : B) := moments u (M.column q i) hm (Prism.branchEquiv (Prism.atPlace v))
  have h₁ (i : B) : (actual v J).volume (marks u J (M.column q i)) =
      width (withOrders u (M.column q i)) := (hl i).1
  have h₂ (i : B) : (actual v J).radial (marks u J (M.column q i)) =
      depth (withOrders u (M.column q i)) := (hl i).2
  simp only [price,charge,M.materialize v J u q hs,h₁,h₂,Prism.norm_atPlace_nat,
    Finset.sum_add_distrib,← Finset.mul_sum,M.depth_balance]
  ring

variable (z : Gal(K/ℚ))

omit [Fintype E] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)] in
theorem column_rotate (hs : Arch.DisjointTags u) :
    Arch.DisjointTags (LatticeData.rotate u z) := by
  intro i j hij he
  exact hs i j hij (mul_right_cancel he)

omit [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)] in
theorem rotate_width (f : E → ℕ) :
    width (withOrders (LatticeData.rotate u z) f) = width (withOrders u f) := rfl

omit [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)] in
theorem rotate_depth (f : E → ℕ) :
    depth (withOrders (LatticeData.rotate u z) f) = depth (withOrders u f) := rfl

end Goldbach.Arithmetic.Mixer
end

/-!
# 多行比较的实际高度与前缀

优先序可有并列。每一步对同一组有理素数各增加 k 次，
旧前缀的范围不影响中段读数及 k。顶端高度按旧前缀的指数增加。
-/

noncomputable section
namespace Goldbach.Arithmetic.Schedule
open OAI.NumberTheory.Beal.Jets NumberField Finset
open OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic.Period (LatticeData)

variable (S : Finset Nat.Primes) (k a : ℕ)

def base : ℕ := ∏ p ∈ S, p.val

def prior : ℕ := base S ^ (a*k)

theorem base_pos : 0 < base S := Finset.prod_pos fun p _ => p.property.pos

theorem prior_pos : 0 < prior S k a := pow_pos (base_pos S) _

theorem prior_add : prior S k (a+1) = prior S k a * base S ^ k := by
  rw [prior,prior,add_mul,one_mul,pow_add]

theorem prior_dvd : prior S k a ∣ prior S k (a+1) := by
  rw [prior_add]
  exact dvd_mul_right ..

theorem step {p : Nat.Primes} (hp : p ∈ S) :
    p.val ^ (a*k) ∣ prior S k a ∧
    p.val ^ (a*k) * p.val ^ k ∣ prior S k (a+1) ∧
    Nat.gcd (prior S k a) (p.val ^ (a*k) * p.val ^ k) ∣ p.val ^ (a*k) := by
  have he : base S = p.val * base (S.erase p) :=
    (Finset.mul_prod_erase S (fun p => p.val) hp).symm
  have hg : Nat.Coprime (base (S.erase p)) p.val := by
    refine Nat.coprime_prod_left_iff.mpr fun q hq =>
      (Nat.coprime_primes q.property p.property).mpr ?_
    exact fun h => (mem_erase.mp hq).1 (Subtype.ext h)
  have hd : p.val ∣ base S := by rw [he]; exact dvd_mul_right ..
  refine ⟨pow_dvd_pow_of_dvd hd _,?_,?_⟩
  · rw [prior_add]
    exact Nat.mul_dvd_mul (pow_dvd_pow_of_dvd hd _) (pow_dvd_pow_of_dvd hd _)
  · rw [prior,he,mul_pow,Nat.gcd_mul_left,(hg.pow (a*k) k).gcd_eq_one,mul_one]

theorem log_prior :
    Real.log (prior S k a) = (a:ℝ) * k * ∑ p ∈ S, Real.log p.val := by
  have hn (p : Nat.Primes) (_ : p ∈ S) : (p.val:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  rw [prior,base,Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_prod,Real.log_prod hn]

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
variable {D A : Type} [Fintype A] [LinearOrder A]
variable {P : Prism p K} {c : ℕ} {G : Table p K D A} {R R' : ℝ}

theorem bigger (h : G.Rate P c R) (hh : R ≤ R') : G.Rate P c R' where
  pos := h.pos.trans_le hh
  contacts i := (h.contacts i).trans (mul_le_mul_of_nonneg_left hh (G.band i).pos.le)
  up i j := (h.up i j).trans (mul_le_mul_of_nonneg_left hh (G.band i).pos.le)
  down i j := (h.down i j).trans (mul_le_mul_of_nonneg_right hh (threshold_pos ..).le)

variable [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
open Goldbach.Cubic.Period.Family (actual)

theorem uniform {V : Type} [Finite V] (z : V → FinPlace K)
    (Y : ∀ i, LatticeData (z i).resPrime) (P : ∀ i, Prism (z i).resPrime K) (c : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ i, (actual (z i) (Y i).mesh).Rate (P i) c R ∧
      (actual (z i) (Y i).mesh).Rate (P i) 1 R := by
  have h i (a : ℕ) : ∃ r, (actual (z i) (Y i).mesh).Rate (P i) a r := by
    let _ := (Y i).sized
    exact Table.exists_rate .. 
  let rate i := max (h i c).choose (h i 1).choose
  obtain ⟨m,hm⟩ := (Set.finite_range rate).bddAbove
  refine ⟨max m 1,lt_of_lt_of_le one_pos (le_max_right ..),fun i => ?_⟩
  have h' := (hm ⟨i,rfl⟩).trans (le_max_left m 1)
  exact ⟨bigger (h i c).choose_spec ((le_max_left ..).trans h'),
    bigger (h i 1).choose_spec ((le_max_right ..).trans h')⟩

variable {B : Type} [Fintype B] (M : Mixer B)

structure Layout (R : ℝ) (r j : ℕ) (δ : B → ℝ) where
  t : B → ℝ
  u : B → ℝ
  U : ℝ
  bot : ∀ i, 0 ≤ t i
  reduced : ∀ i, 0 ≤ t i-δ i
  order : ∀ i l, M.rank i < M.rank l → t i-δ i < t l-δ l
  gap : ∀ i, ((r:ℝ)+j)*R ≤ u i-t i
  prev : ∀ i l, M.rank i < M.rank l → u i ≤ t l
  high : ∀ i, u i ≤ U
  top : ((r:ℝ)+j)*R ≤ U

theorem layout (hR : 0 < R) (r j : ℕ) (δ : B → ℝ) : Nonempty (Layout M R r j δ) := by
  obtain ⟨d,hd⟩ := (Set.finite_range fun i => |δ i|).bddAbove
  obtain ⟨b,hb⟩ := (Set.finite_range M.rank).bddBelow
  let D := max d 0
  let g := ((r:ℝ)+j)*R
  let cost := g+2*D+1
  let t := fun i => D + ((M.rank i:ℝ)-b)*cost
  let u := fun i => t i+g
  obtain ⟨m,hm⟩ := (Set.finite_range u).bddAbove
  have hD : 0 ≤ D := le_max_right ..
  have hg : 0 ≤ g := by unfold g; positivity
  have hc : 0 ≤ cost := by unfold cost; positivity
  have hδ i : -D ≤ δ i ∧ δ i ≤ D := abs_le.mp ((hd ⟨i,rfl⟩).trans (le_max_left ..))
  have ht i : D ≤ t i := le_add_of_nonneg_right <| mul_nonneg
    (sub_nonneg.mpr (Int.cast_le.mpr (hb ⟨i,rfl⟩))) hc
  have hop i l (h : M.rank i < M.rank l) : t i + cost ≤ t l := by
    have hh : (M.rank i:ℝ)+1 ≤ M.rank l := by exact_mod_cast (show M.rank i+1 ≤ M.rank l by omega)
    unfold t
    linarith only [mul_le_mul_of_nonneg_right hh hc]
  refine ⟨t,u,max m g,fun i => hD.trans (ht i),
    fun i => sub_nonneg.mpr ((hδ i).2.trans (ht i)),?_,?_,?_,
    fun i => (hm ⟨i,rfl⟩).trans (le_max_left ..),le_max_right ..⟩
  · intro i l h
    have hh := hop i l h
    unfold cost at hh
    linarith only [hh,(hδ i).1,(hδ l).2,hg]
  · intro i
    exact (add_sub_cancel_left (t i) g).symm.le
  · intro i l h
    exact le_trans (add_le_add_right (show g ≤ cost by unfold cost; linarith) _) (hop i l h)

end Goldbach.Arithmetic.Schedule
end
end FileGBRoute

section FileCycDisjoint
/-!
SPDX-License-Identifier: Apache-2.0

# 辅助圆分扩张的无交与次数

在 E = F(ζ_M) 内取 F 的像及 ℚ(ζ_M)。用 Mathlib 的圆分域判别式公式和
判别式互素的线性无交判据。对每个不整除 discr F 的素数 M 适用。
-/

noncomputable section

open NumberField Module
open scoped Classical

namespace Goldbach.Cyclotomic

open IntermediateField

theorem unramified_of_large (F : Type) [Field F] [NumberField F] {M : ℕ}
    (h : (discr F).natAbs < M) : ¬ (M : ℤ) ∣ discr F := by
  rw [Int.natCast_dvd]
  exact fun hd => h.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero F)) hd)

theorem large_prime (F : Type) [Field F] [NumberField F] (N : ℕ) :
    ∃ M : ℕ, M.Prime ∧ N < M ∧ 2 < M ∧ ¬ (M : ℤ) ∣ discr F := by
  obtain ⟨M, hM, hp⟩ := Nat.exists_infinite_primes (max (max N 2) (discr F).natAbs + 1)
  exact ⟨M, hp, by omega, by omega, unramified_of_large F (by omega)⟩

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

/-- F 在 E 中的像。 -/
def ground : IntermediateField ℚ E := (IsScalarTower.toAlgHom ℚ F E).fieldRange

def groundEquiv : F ≃ₐ[ℚ] ground F E := (IsScalarTower.toAlgHom ℚ F E).equivFieldRange

variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]

def root : E := IsCyclotomicExtension.zeta M F E

theorem root_spec : IsPrimitiveRoot (root F E M) M :=
  IsCyclotomicExtension.zeta_spec M F E

/-- 只取根在 ℚ 上生成的域。 -/
def rationalPart : IntermediateField ℚ E := IntermediateField.adjoin ℚ {root F E M}

theorem rationalPart_spec : IsCyclotomicExtension {M} ℚ (rationalPart F E M) :=
  (root_spec F E M).intermediateField_adjoin_isCyclotomicExtension ℚ

theorem generate : Algebra.adjoin F {root F E M} = ⊤ :=
  IsCyclotomicExtension.adjoin_primitive_root_eq_top (root_spec F E M)

theorem sup_eq_top : ground F E ⊔ rationalPart F E M = ⊤ := by
  let S := ground F E ⊔ rationalPart F E M
  apply top_unique
  intro x _
  have hx : x ∈ Algebra.adjoin F {root F E M} := by rw [generate]; trivial
  refine Algebra.adjoin_induction (p := fun y _ => y ∈ S) ?_ ?_ ?_ ?_ hx
  · intro y hy
    exact (le_sup_right : rationalPart F E M ≤ S) (IntermediateField.subset_adjoin ℚ _ hy)
  · intro y
    exact (le_sup_left : ground F E ≤ S) (show algebraMap F E y ∈ ground F E from ⟨y,rfl⟩)
  · exact fun _ _ _ _ ha hb => S.add_mem ha hb
  · exact fun _ _ _ _ ha hb => S.mul_mem ha hb

theorem discr_coprime (h : ¬ (M : ℤ) ∣ discr F) :
    IsCoprime (discr (ground F E)) (discr (rationalPart F E M)) := by
  letI := rationalPart_spec F E M
  rw [← NumberField.discr_eq_discr_of_algEquiv F (groundEquiv F E),
    Int.isCoprime_iff_nat_coprime, IsCyclotomicExtension.Rat.natAbs_discr M (rationalPart F E M)]
  rw [Int.natCast_dvd] at h
  refine Nat.Coprime.coprime_div_right ?_ (Nat.prod_primeFactors_pow_totient_ediv_dvd _)
  exact ((Fact.out : M.Prime).coprime_iff_not_dvd.mpr h).symm.pow_right _

variable [IsGalois ℚ F]

theorem disjoint (h : ¬ (M : ℤ) ∣ discr F) :
    (ground F E).LinearDisjoint (rationalPart F E M) := by
  haveI : IsGalois ℚ (ground F E) := IsGalois.of_algEquiv (groundEquiv F E)
  apply NumberField.linearDisjoint_of_isGalois_isCoprime_discr
  exact discr_coprime F E M h

include F M in
/-- 即使 M 分歧，整个辅助扩张在 ℚ 上仍 Galois。 -/
theorem galois : IsGalois ℚ E := by
  haveI : IsGalois ℚ (ground F E) := IsGalois.of_algEquiv (groundEquiv F E)
  letI := rationalPart_spec F E M
  haveI : IsGalois ℚ (rationalPart F E M) :=
    IsCyclotomicExtension.isGalois {M} ℚ (rationalPart F E M)
  have hs : IsGalois ℚ ↥(ground F E ⊔ rationalPart F E M) := ⟨⟩
  haveI : IsGalois ℚ ↥(⊤ : IntermediateField ℚ E) :=
    (congrArg (fun K : IntermediateField ℚ E => IsGalois ℚ K) (sup_eq_top F E M)).mp hs
  exact IsGalois.of_algEquiv (IntermediateField.topEquiv (F := ℚ) (E := E))

theorem degree (h : ¬ (M : ℤ) ∣ discr F) :
    finrank ℚ E = finrank ℚ F * (M-1) := by
  letI := rationalPart_spec F E M
  calc
    _ = finrank ℚ ↥(⊤ : IntermediateField ℚ E) := finrank_top'.symm
    _ = finrank ℚ ↥(ground F E ⊔ rationalPart F E M) :=
      congrArg (fun K : IntermediateField ℚ E => finrank ℚ K) (sup_eq_top F E M).symm
    _ = finrank ℚ (ground F E) * finrank ℚ (rationalPart F E M) :=
      (disjoint F E M h).finrank_sup
    _ = _ := by
      rw [← (groundEquiv F E).toLinearEquiv.finrank_eq,
        IsCyclotomicExtension.Rat.finrank M (rationalPart F E M), Nat.totient_prime Fact.out]

theorem relative_degree (h : ¬ (M : ℤ) ∣ discr F) : finrank F E = M-1 := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < finrank ℚ F from finrank_pos)
  rw [finrank_mul_finrank, degree F E M h]

end Goldbach.Cyclotomic
end
end FileCycDisjoint

section FileCycLabels
/-!
SPDX-License-Identifier: Apache-2.0

# 两个实际的 Galois 标签

第一分量限制到 F，第二分量取本原根的作用指数。证明本身不选择补群。
-/

noncomputable section

open NumberField Module
open scoped Classical

namespace Goldbach.Cyclotomic

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois ℚ F]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]

def tags : Gal(E/ℚ) →* Gal(F/ℚ) × (ZMod M)ˣ :=
  (AlgEquiv.restrictNormalHom F).prod ((root_spec F E M).autToPow ℚ)

@[simp] theorem tags_fst (g : Gal(E/ℚ)) : (tags F E M g).1 = g.restrictNormal F := rfl

theorem on_ground (g : Gal(E/ℚ)) (x : F) :
    g (algebraMap F E x) = algebraMap F E ((tags F E M g).1 x) :=
  (g.restrictNormal_commutes F x).symm

theorem on_root (g : Gal(E/ℚ)) :
    g (root F E M) = root F E M ^ ((tags F E M g).2 : ZMod M).val :=
  ((root_spec F E M).autToPow_spec ℚ g).symm

theorem tags_injective : Function.Injective (tags F E M) := by
  intro g k he
  apply AlgEquiv.ext
  intro x
  have hx : x ∈ Algebra.adjoin F {root F E M} := by rw [generate]; trivial
  refine Algebra.adjoin_induction (p := fun y _ => g y = k y) ?_ ?_ ?_ ?_ hx
  · intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    rw [on_root F E M g, on_root F E M k, he]
  · intro a
    rw [on_ground F E M g, on_ground F E M k, he]
  · intro a b _ _ ha hb
    rw [map_add, map_add, ha, hb]
  · intro a b _ _ ha hb
    rw [map_mul, map_mul, ha, hb]

theorem group_order (h : ¬ (M : ℤ) ∣ discr F) :
    Fintype.card Gal(E/ℚ) = finrank ℚ F * (M-1) := by
  have : IsGalois ℚ E := galois F E M
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, degree F E M h]

theorem tags_bijective (h : ¬ (M : ℤ) ∣ discr F) : Function.Bijective (tags F E M) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨tags_injective F E M, ?_⟩
  rw [Fintype.card_prod, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out,
    group_order F E M h, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

/-- 限制映射本身是所需的直积同构。 -/
def galEquiv (h : ¬ (M : ℤ) ∣ discr F) : Gal(E/ℚ) ≃* Gal(F/ℚ) × (ZMod M)ˣ :=
  MulEquiv.ofBijective (tags F E M) (tags_bijective F E M h)

theorem galEquiv_apply (h : ¬ (M : ℤ) ∣ discr F) (g : Gal(E/ℚ)) :
    galEquiv F E M h g = tags F E M g := rfl

theorem tags_mul (g k : Gal(E/ℚ)) :
    tags F E M (g*k) = ((tags F E M g).1 * (tags F E M k).1,
      (tags F E M g).2 * (tags F E M k).2) := map_mul _ _ _

theorem tags_pow (g : Gal(E/ℚ)) (d : ℕ) :
    tags F E M (g^d) = ((tags F E M g).1 ^ d, (tags F E M g).2 ^ d) := map_pow _ _ _

variable (h : ¬ (M : ℤ) ∣ discr F)

/-- 给定一对标签的唯一提升。 -/
def lift (b : Gal(F/ℚ)) (r : (ZMod M)ˣ) : Gal(E/ℚ) := (galEquiv F E M h).symm (b, r)

@[simp] theorem tags_lift (b : Gal(F/ℚ)) (r : (ZMod M)ˣ) :
    tags F E M (lift F E M h b r) = (b,r) :=
  (galEquiv F E M h).apply_symm_apply _

@[simp] theorem lift_tags (g : Gal(E/ℚ)) :
    lift F E M h (tags F E M g).1 (tags F E M g).2 = g :=
  (galEquiv F E M h).symm_apply_apply _

def fiberBase (b : Gal(F/ℚ)) : {g : Gal(E/ℚ) // (tags F E M g).1 = b} ≃ (ZMod M)ˣ where
  toFun g := (tags F E M g.val).2
  invFun r := ⟨lift F E M h b r, by rw [tags_lift]⟩
  left_inv g := by
    apply Subtype.ext
    change lift F E M h b (tags F E M g.val).2 = g.val
    apply tags_injective F E M
    rw [tags_lift]
    exact Prod.ext g.property.symm rfl
  right_inv r := by simp only [tags_lift]

def fiberRoot (r : (ZMod M)ˣ) : {g : Gal(E/ℚ) // (tags F E M g).2 = r} ≃ Gal(F/ℚ) where
  toFun g := (tags F E M g.val).1
  invFun b := ⟨lift F E M h b r, by rw [tags_lift]⟩
  left_inv g := by
    apply Subtype.ext
    change lift F E M h (tags F E M g.val).1 r = g.val
    apply tags_injective F E M
    rw [tags_lift]
    exact Prod.ext rfl g.property.symm
  right_inv b := by simp only [tags_lift]

include h in
theorem card_fiberBase (b : Gal(F/ℚ)) :
    Nat.card {g : Gal(E/ℚ) // (tags F E M g).1 = b} = M-1 := by
  rw [Nat.card_congr (fiberBase F E M h b), Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]

include h in
theorem card_fiberRoot (r : (ZMod M)ˣ) :
    Nat.card {g : Gal(E/ℚ) // (tags F E M g).2 = r} = finrank ℚ F := by
  rw [Nat.card_congr (fiberRoot F E M h r), IsGalois.card_aut_eq_finrank]

theorem sum_lifts {A : Type} [AddCommMonoid A] (w : Gal(E/ℚ) → A) :
    ∑ g, w g = ∑ b : Gal(F/ℚ), ∑ r : (ZMod M)ˣ, w (lift F E M h b r) := by
  rw [← Fintype.sum_prod_type' (fun b r => w (lift F E M h b r))]
  exact (Equiv.sum_comp (galEquiv F E M h).symm.toEquiv w).symm

/-- 任意给定下界之后，都有实际的辅助扩张和直积同构。 -/
theorem actual (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (N : ℕ) :
    ∃ M : ℕ, ∃ _ : Fact M.Prime, N < M ∧ 2 < M ∧ ¬ (M : ℤ) ∣ discr F ∧
      IsGalois ℚ (CyclotomicField M F) ∧ finrank F (CyclotomicField M F) = M-1 ∧
      Nonempty (Gal(CyclotomicField M F/ℚ) ≃* Gal(F/ℚ) × (ZMod M)ˣ) := by
  obtain ⟨m, hm, hn, ho, hd⟩ := large_prime F N
  have : Fact m.Prime := ⟨hm⟩
  exact ⟨m, inferInstance, hn, ho, hd, galois F _ m, relative_degree F _ m hd,
    ⟨galEquiv F _ m hd⟩⟩

end Goldbach.Cyclotomic
end
end FileCycLabels

section FileCycContact
/-!
SPDX-License-Identifier: Apache-2.0

# 有限处的圆分标签

利用 Mathlib 的 associated_zeta_sub_one_pow_prime。它适用于含有本原根的任意数域。
素理想上无需假定 p 在底域或扩域非分歧。
-/

noncomputable section

open NumberField Module
open scoped Classical

namespace Goldbach.Cyclotomic

open scoped Pointwise

/-- 两嵌入在 P 上相差 d 次绝对 Frobenius 的同余检验。 -/
def Contact {E : Type} [Field E] [NumberField E] (P : Ideal (𝓞 E)) (p d : ℕ)
    (g k : Gal(E/ℚ)) : Prop :=
  ∀ x : 𝓞 E, g • x - (k • x) ^ (p^d) ∈ P

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]

def zint : 𝓞 E := (root_spec F E M).toInteger

theorem zint_spec : IsPrimitiveRoot (zint F E M) M :=
  (root_spec F E M).toInteger_isPrimitiveRoot

theorem powers_eq (a b : ℕ) :
    zint F E M ^ a = zint F E M ^ b ↔ (a : ZMod M) = (b : ZMod M) := by
  have h := zint_spec F E M
  rw [(h.isOfFinOrder (NeZero.ne M)).pow_inj_mod, ← h.eq_orderOf,
    ZMod.natCast_eq_natCast_iff']

/-- 所有不同根的差取 M−1 次方后与 M 相伴。 -/
theorem gap_associated {a b : ℕ} (hne : (a : ZMod M) ≠ b) :
    Associated ((zint F E M ^ a - zint F E M ^ b) ^ (M-1)) (M : 𝓞 E) := by
  let u : (ZMod M)ˣ := Units.mk0 ((a : ZMod M) - b) (sub_ne_zero.mpr hne)
  let i := (u : ZMod M).val
  have hi : i.Coprime M := ZMod.val_coe_unit_coprime u
  have he : zint F E M ^ a = zint F E M ^ (b+i) := by
    rw [powers_eq, Nat.cast_add,
      show (i : ZMod M) = u from ZMod.natCast_zmod_val (u : ZMod M)]
    change _ = (b : ZMod M) + (a - (b : ZMod M))
    abel
  have hz := zint_spec F E M
  have h₁ : Associated (zint F E M ^ a - zint F E M ^ b) (zint F E M - 1) := by
    rw [he, pow_add, ← mul_sub_one]
    exact (associated_unit_mul_left _ _ ((hz.isUnit (NeZero.ne M)).pow b)).trans
      (hz.associated_sub_one_pow_sub_one_of_coprime hi).symm
  exact h₁.pow_pow.trans
    (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime M (root_spec F E M))

variable [IsGalois ℚ F]

theorem smul_zint (g : Gal(E/ℚ)) :
    g • zint F E M = zint F E M ^ ((tags F E M g).2 : ZMod M).val := by
  apply FaithfulSMul.algebraMap_injective (𝓞 E) E
  rw [map_pow]
  exact on_root F E M g

/-- 在特殊素数上，正次位移或同次异标签的差具有相同的局部大小。 -/
theorem special_gap (g k : Gal(E/ℚ)) (d : ℕ)
    (h : 0 < d ∨ (tags F E M g).2 ≠ (tags F E M k).2) :
    Associated ((g • zint F E M - (k • zint F E M) ^ (M^d)) ^ (M-1)) (M : 𝓞 E) := by
  rw [smul_zint, smul_zint, ← pow_mul]
  apply gap_associated
  rw [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  by_cases hd : d = 0
  · rw [hd, pow_zero, mul_one]
    exact fun he => h.resolve_left (by omega) (Units.ext he)
  · rw [ZMod.natCast_self, zero_pow hd, mul_zero]
    exact Units.ne_zero _

variable (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 E)) [P.IsPrime]
  [P.LiesOver (Ideal.span {(p : ℤ)})]

omit [IsGalois ℚ F] in
theorem powers_mod (a b : ℕ) :
    zint F E M ^ a - zint F E M ^ b ∈ P ↔ p = M ∨ (a : ZMod M) = b := by
  have hm : (M : 𝓞 E) ∈ P ↔ p = M := by
    rw [← show algebraMap ℤ (𝓞 E) (M : ℤ) = (M : 𝓞 E) by simp,
      ← P.mem_of_liesOver (Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton,
      Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq Fact.out Fact.out]
  by_cases he : (a : ZMod M) = b
  · simp [he, (powers_eq F E M a b).mpr he]
  rw [or_iff_left he, ← hm]
  have ha := gap_associated F E M he
  have hd : 0 < M-1 := Nat.sub_pos_of_lt (Fact.out : M.Prime).one_lt
  exact ⟨fun hx => P.mem_of_dvd ha.dvd (P.pow_mem_of_mem hx _ hd),
    fun hy => (inferInstance : P.IsPrime).mem_of_pow_mem _ (P.mem_of_dvd ha.dvd' hy)⟩

theorem root_contact_iff (g k : Gal(E/ℚ)) (d : ℕ) :
    g • zint F E M - (k • zint F E M) ^ (p^d) ∈ P ↔
      p = M ∨ ((tags F E M g).2 : ZMod M) = (tags F E M k).2.val * (p : ZMod M)^d := by
  rw [smul_zint, smul_zint, ← pow_mul, powers_mod F E M p P, Nat.cast_mul, Nat.cast_pow,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- 乘积式直接在单位群内成立。 -/
theorem contact_label (hne : p ≠ M) {g k : Gal(E/ℚ)} {d : ℕ} (hc : Contact P p d g k) :
    (tags F E M g).2 = (tags F E M k).2 *
      ZMod.unitOfCoprime p ((Nat.coprime_primes Fact.out Fact.out).mpr hne) ^ d := by
  have he := ((root_contact_iff F E M p P g k d).mp (hc _)).resolve_left hne
  apply Units.ext
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] using he

theorem frobenius_label (hne : p ≠ M) {g : Gal(E/ℚ)} (hg : IsArithFrobAt ℤ g P) :
    (tags F E M g).2 = ZMod.unitOfCoprime p ((Nat.coprime_primes Fact.out Fact.out).mpr hne) := by
  have hq : Nat.card (ℤ ⧸ P.under ℤ) = p := by
    rw [← P.over_def (Ideal.span {(p : ℤ)}), Int.card_ideal_quot]
  have hc : Contact P p 1 g 1 := by
    intro x
    rw [one_smul, pow_one, ← hq]
    exact hg x
  simpa only [map_one, Prod.snd_one, one_mul, pow_one] using contact_label F E M p P hne hc

end Goldbach.Cyclotomic
end
end FileCycContact

section FileCycGround
/-!
SPDX-License-Identifier: Apache-2.0

# 把整元同余投到底域

先在单个 Galois 数域中用惯性群刻画相差 d 次 Frobenius 的同余。
再限制到 F。即使 p=M 且顶层分歧，限制到非分歧的 F 后仍唯一确定底域标签。
-/
noncomputable section

open NumberField Module
open scoped Classical

namespace Goldbach.Cyclotomic

open scoped Pointwise

section Single

variable (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
variable (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})]

omit [Q.IsPrime] in
include p in
theorem prime_ne_bot : Q ≠ ⊥ := by
  apply Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(p : ℤ)})
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact_mod_cast (Fact.out : p.Prime).ne_zero

omit [Q.IsPrime] in
theorem frob_iterate {τ : Gal(K/ℚ)} (ht : IsArithFrobAt ℤ τ Q) (d : ℕ) (x : 𝓞 K) :
    Ideal.Quotient.mk Q (τ^d • x) = Ideal.Quotient.mk Q (x ^ (p^d)) := by
  have hq : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
    rw [← Q.over_def (Ideal.span {(p : ℤ)}), Int.card_ideal_quot]
  induction d with
  | zero => rw [pow_zero, pow_zero, one_smul, pow_one]
  | succ d ih =>
    rw [pow_succ' τ, mul_smul, pow_succ p, pow_mul]
    have h : τ • (τ^d • x) - (τ^d • x) ^ Nat.card (ℤ ⧸ Q.under ℤ) ∈ Q :=
      ht (τ^d • x)
    rw [hq, ← Ideal.Quotient.mk_eq_mk_iff_sub_mem] at h
    rw [h, map_pow, ih, ← map_pow]

omit [Q.IsPrime] in
theorem contact_iff_inertia {τ : Gal(K/ℚ)} (ht : IsArithFrobAt ℤ τ Q)
    (d : ℕ) (g k : Gal(K/ℚ)) :
    Contact Q p d g k ↔ g * (τ^d * k)⁻¹ ∈ Q.inertia Gal(K/ℚ) := by
  have eq : Contact Q p d g k ↔ ∀ x : 𝓞 K, g • x - (τ^d * k) • x ∈ Q := by
    apply forall_congr'
    intro x
    rw [mul_smul, ← Ideal.Quotient.mk_eq_mk_iff_sub_mem,
      ← Ideal.Quotient.mk_eq_mk_iff_sub_mem, frob_iterate K p Q ht]
  rw [eq]
  constructor
  · intro h x
    have hh := h ((τ^d * k)⁻¹ • x)
    rw [smul_inv_smul] at hh
    rw [mul_smul]
    exact hh
  · intro h x
    have hh := h ((τ^d * k) • x)
    rw [mul_smul, inv_smul_smul] at hh
    exact hh

variable [IsGalois ℚ K]

include p in
theorem exists_frob : ∃ τ : Gal(K/ℚ), IsArithFrobAt ℤ τ Q := by
  have := Ideal.finiteQuotientOfFreeOfNeBot Q (prime_ne_bot K p Q)
  exact IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) Q

include p in
theorem inertia_card : Nat.card (Q.inertia Gal(K/ℚ)) = Q.ramificationIdx ℤ := by
  have : Finite (ℤ ⧸ Ideal.span {(p : ℤ)}) :=
    Nat.finite_of_card_ne_zero (by rw [Int.card_ideal_quot]; exact (Fact.out : p.Prime).ne_zero)
  rw [Ideal.card_inertia_eq_ramificationIdxIn (Ideal.span {(p : ℤ)}),
    Ideal.ramificationIdxIn_eq_ramificationIdx _ Q Gal(K/ℚ)]

theorem inertia_trivial (hu : ¬ (p : ℤ) ∣ discr K) : Q.inertia Gal(K/ℚ) = ⊥ := by
  have h := (not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
    (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime))).mp hu
  rw [← Subgroup.card_eq_one, inertia_card K p Q]
  exact h.ramificationIdx_eq_one (inferInstance : Q.LiesOver (Ideal.span {(p : ℤ)}))

theorem contact_iff_eq (hu : ¬ (p : ℤ) ∣ discr K) {τ : Gal(K/ℚ)}
    (ht : IsArithFrobAt ℤ τ Q) (d : ℕ) (g k : Gal(K/ℚ)) :
    Contact Q p d g k ↔ g = τ^d * k := by
  rw [contact_iff_inertia K p Q ht, inertia_trivial K p Q hu, Subgroup.mem_bot,
    mul_inv_eq_one]

end Single

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois ℚ F]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 E)) [P.IsPrime]
  [P.LiesOver (Ideal.span {(p : ℤ)})]

theorem smul_integer (g : Gal(E/ℚ)) (x : 𝓞 F) :
    g • algebraMap (𝓞 F) (𝓞 E) x = algebraMap (𝓞 F) (𝓞 E) ((tags F E M g).1 • x) := by
  apply FaithfulSMul.algebraMap_injective (𝓞 E) E
  exact on_ground F E M g x

omit [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] [Fact p.Prime] in
theorem contact_restrict {d : ℕ} {g k : Gal(E/ℚ)} (hc : Contact P p d g k) :
    Contact (P.under (𝓞 F)) p d (tags F E M g).1 (tags F E M k).1 := by
  intro x
  rw [Ideal.mem_under, map_sub, map_pow, ← smul_integer, ← smul_integer]
  exact hc _

theorem contact_base (hu : ¬ (p : ℤ) ∣ discr F)
    {τ : Gal(F/ℚ)} (ht : IsArithFrobAt ℤ τ (P.under (𝓞 F)))
    {d : ℕ} {g k : Gal(E/ℚ)} (hc : Contact P p d g k) :
    (tags F E M g).1 = τ^d * (tags F E M k).1 :=
  (contact_iff_eq F p _ hu ht d _ _).mp (contact_restrict F E M p P hc)

/-- 一次选定底域 Frobenius 即可同时控制所有行和所有位移。 -/
theorem base_support (hu : ¬ (p : ℤ) ∣ discr F) :
    ∃ τ : Gal(F/ℚ), IsArithFrobAt ℤ τ (P.under (𝓞 F)) ∧
      ∀ (d : ℕ) (g k : Gal(E/ℚ)), Contact P p d g k →
        (tags F E M g).1 = τ^d * (tags F E M k).1 := by
  obtain ⟨τ, ht⟩ := exists_frob F p (P.under (𝓞 F))
  exact ⟨τ, ht, fun _ _ _ => contact_base F E M p P hu ht⟩

theorem same_row (hu : ¬ (p : ℤ) ∣ discr F) (hne : p ≠ M)
    {g k : Gal(E/ℚ)} (hc : Contact P p 0 g k) : g = k := by
  obtain ⟨τ, _, h⟩ := base_support F E M p P hu
  apply tags_injective F E M
  exact Prod.ext (by simpa only [pow_zero, one_mul] using h 0 g k hc)
    (by simpa only [pow_zero, mul_one] using contact_label F E M p P hne hc)

end Goldbach.Cyclotomic
end
end FileCycGround

section FileCycInertia
/-!
SPDX-License-Identifier: Apache-2.0

# 特殊素数的全部提升

圆分子域给出分歧指数下界。底域在 M 非分歧给出相反的上界，
从而惯性群恰等于限制到 F 的核。由此把同余的必要条件加强为充要条件。
-/
noncomputable section

open NumberField Module
open scoped Classical

namespace Goldbach.Cyclotomic

open scoped Pointwise

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois ℚ F]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]

section Special

variable (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver (Ideal.span {(M : ℤ)})]

omit [IsGalois ℚ F] in
include F in
theorem special_lower : M - 1 ≤ P.ramificationIdx ℤ := by
  let L := rationalPart F E M
  have : IsCyclotomicExtension {M} ℚ L := rationalPart_spec F E M
  let Q := P.under (𝓞 L)
  have h : Q.ramificationIdx ℤ = M - 1 :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_prime M L Q
  rw [← h]
  exact Ideal.ramificationIdx_below_le Q P

variable (hd : ¬ (M : ℤ) ∣ discr F)

include hd in
theorem special_inertia :
    (P.inertia Gal(E/ℚ) : Set (Gal(E/ℚ))) = {g | (tags F E M g).1 = 1} := by
  have : IsGalois ℚ E := galois F E M
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
  · intro g hg
    have hc : Contact P M 0 g 1 := by
      intro x
      rw [one_smul, pow_zero, pow_one]
      exact hg x
    obtain ⟨τ, _, ht⟩ := base_support F E M M P hd
    change (tags F E M g).1 = 1
    simpa only [map_one, Prod.fst_one, pow_zero, one_mul] using ht 0 g 1 hc
  · change Nat.card {g : Gal(E/ℚ) // (tags F E M g).1 = 1} ≤ Nat.card (P.inertia Gal(E/ℚ))
    rw [card_fiberBase F E M hd, inertia_card E M P]
    exact special_lower F E M P

include hd in
theorem special_ramification : P.ramificationIdx ℤ = M - 1 := by
  have : IsGalois ℚ E := galois F E M
  rw [← inertia_card E M P]
  change (P.inertia Gal(E/ℚ) : Set (Gal(E/ℚ))).ncard = _
  rw [special_inertia F E M P hd]
  exact card_fiberBase F E M hd 1

include hd in
theorem special_contact_iff {τ : Gal(F/ℚ)} (ht : IsArithFrobAt ℤ τ (P.under (𝓞 F)))
    (d : ℕ) (g k : Gal(E/ℚ)) :
    Contact P M d g k ↔ (tags F E M g).1 = τ^d * (tags F E M k).1 := by
  have : IsGalois ℚ E := galois F E M
  obtain ⟨σ, hs⟩ := exists_frob E M P
  have hc : Contact P M d (σ^d * k) k :=
    (contact_iff_inertia E M P hs d _ k).mpr (by rw [mul_inv_cancel]; exact Subgroup.one_mem _)
  have hb := contact_base F E M M P hd ht hc
  rw [contact_iff_inertia E M P hs]
  change g * (σ^d * k)⁻¹ ∈ (P.inertia Gal(E/ℚ) : Set (Gal(E/ℚ))) ↔ _
  rw [special_inertia F E M P hd, Set.mem_ofPred_eq, map_mul, map_inv, Prod.fst_mul,
    Prod.fst_inv, hb, mul_inv_eq_one]

include hd in
theorem special_fiber {τ : Gal(F/ℚ)} (ht : IsArithFrobAt ℤ τ (P.under (𝓞 F)))
    (d : ℕ) (k : Gal(E/ℚ)) : Nat.card {g : Gal(E/ℚ) // Contact P M d g k} = M - 1 := by
  rw [← card_fiberBase F E M hd (τ^d * (tags F E M k).1)]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun g => special_contact_iff F E M P hd ht d g k)

include hd in
theorem special_reverse_fiber {τ : Gal(F/ℚ)} (ht : IsArithFrobAt ℤ τ (P.under (𝓞 F)))
    (d : ℕ) (g : Gal(E/ℚ)) : Nat.card {k : Gal(E/ℚ) // Contact P M d g k} = M - 1 := by
  rw [← card_fiberBase F E M hd ((τ^d)⁻¹ * (tags F E M g).1)]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro k
  rw [special_contact_iff F E M P hd ht, eq_inv_mul_iff_mul_eq, eq_comm]

end Special

variable (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 E)) [P.IsPrime]
  [P.LiesOver (Ideal.span {(p : ℤ)})]

/-- 其余底域非分歧素数处两标签一起给出充要条件。 -/
theorem ordinary_contact_iff (hu : ¬ (p : ℤ) ∣ discr F) (hne : p ≠ M)
    {τ : Gal(F/ℚ)} (ht : IsArithFrobAt ℤ τ (P.under (𝓞 F)))
    (d : ℕ) (g k : Gal(E/ℚ)) :
    Contact P p d g k ↔ (tags F E M g).1 = τ^d * (tags F E M k).1 ∧
      (tags F E M g).2 = (tags F E M k).2 *
        ZMod.unitOfCoprime p ((Nat.coprime_primes Fact.out Fact.out).mpr hne) ^ d := by
  have : IsGalois ℚ E := galois F E M
  obtain ⟨σ, hs⟩ := exists_frob E p P
  have hc : Contact P p d (σ^d * k) k :=
    (contact_iff_inertia E p P hs d _ k).mpr (by rw [mul_inv_cancel]; exact Subgroup.one_mem _)
  constructor
  · exact fun h => ⟨contact_base F E M p P hu ht h, contact_label F E M p P hne h⟩
  · rintro ⟨hb, hr⟩
    have he : g = σ^d * k := tags_injective F E M (Prod.ext
      (hb.trans (contact_base F E M p P hu ht hc).symm)
      (hr.trans (contact_label F E M p P hne hc).symm))
    exact he.symm ▸ hc

end Goldbach.Cyclotomic
end
end FileCycInertia

section FileCycConjugation
/-!
SPDX-License-Identifier: Apache-2.0

# 依嵌入选取的复共轭

不假定复共轭作用与嵌入无关。固定 E 的复嵌入后，左乘该共轭正好配对所有行。
-/
noncomputable section

open NumberField Module
open scoped Classical

namespace Goldbach.Cyclotomic

open ComplexEmbedding InfinitePlace

theorem exists_conj (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (φ : K →+* ℂ) :
    ∃ c : Gal(K/ℚ), ComplexEmbedding.IsConj φ c := by
  by_cases hr : ComplexEmbedding.IsReal φ
  · exact ⟨1, isConj_one_iff.mpr hr⟩
  exact exists_isConj_of_isRamified (isRamified_iff.mpr
    ⟨isComplex_mk_iff.mpr hr, IsTotallyReal.isReal _⟩)

def conjAt (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (φ : K →+* ℂ) :
    Gal(K/ℚ) := (exists_conj K φ).choose

theorem conjAt_spec (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (φ : K →+* ℂ) :
    ComplexEmbedding.IsConj φ (conjAt K φ) := (exists_conj K φ).choose_spec

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois ℚ F]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (φ : E →+* ℂ)

def conjugation : Gal(E/ℚ) :=
  let _ : IsGalois ℚ E := galois F E M
  conjAt E φ

theorem conjugation_spec : ComplexEmbedding.IsConj φ (conjugation F E M φ) := by
  have : IsGalois ℚ E := galois F E M
  exact conjAt_spec E φ

theorem conjugate_row (g : Gal(E/ℚ)) (x : E) :
    φ ((conjugation F E M φ * g) x) = star (φ (g x)) :=
  (conjugation_spec F E M φ).eq _

theorem conjugation_base :
    (tags F E M (conjugation F E M φ)).1 = conjAt F (φ.comp (algebraMap F E)) := by
  apply AlgEquiv.ext
  intro x
  apply (φ.comp (algebraMap F E)).injective
  rw [(conjAt_spec F _).eq, RingHom.comp_apply, RingHom.comp_apply, ← on_ground]
  exact (conjugation_spec F E M φ).eq _

theorem conjugation_root :
    conjugation F E M φ (root F E M) = (root F E M)⁻¹ := by
  apply φ.injective
  rw [(conjugation_spec F E M φ).eq, map_inv₀]
  exact (Complex.inv_eq_conj
    (((root_spec F E M).map_of_injective φ.injective).norm'_eq_one (NeZero.ne M))).symm

theorem conjugation_label : (tags F E M (conjugation F E M φ)).2 = -1 := by
  have hz := root_spec F E M
  have h : root F E M ^ (((tags F E M (conjugation F E M φ)).2 : ZMod M).val + 1) = 1 := by
    rw [pow_succ, ← on_root, conjugation_root, inv_mul_cancel₀ (hz.ne_zero (NeZero.ne M))]
  rw [hz.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff, Nat.cast_add,
    ZMod.natCast_zmod_val, Nat.cast_one] at h
  apply Units.ext
  rw [Units.coe_neg_one]
  exact eq_neg_of_add_eq_zero_left h

theorem conjugate_tags (g : Gal(E/ℚ)) :
    tags F E M (conjugation F E M φ * g) =
      (conjAt F (φ.comp (algebraMap F E)) * (tags F E M g).1, -(tags F E M g).2) := by
  rw [tags_mul, conjugation_base, conjugation_label, neg_one_mul]

theorem conjugation_involutive :
    Function.Involutive (fun g : Gal(E/ℚ) => conjugation F E M φ * g) := by
  intro g
  apply AlgEquiv.ext
  intro x
  exact isConj_apply_apply (conjugation_spec F E M φ) (g x)

theorem conjugation_ne_one (hM : 2 < M) : conjugation F E M φ ≠ 1 := by
  have : Fact (2 < M) := ⟨hM⟩
  intro he
  have h := conjugation_label F E M φ
  rw [he, map_one, Prod.snd_one] at h
  exact ZMod.neg_one_ne_one (congrArg Units.val h.symm)

include F M in
theorem totallyComplex (hM : 2 < M) : IsTotallyComplex E where
  isComplex w := by
    rw [← mk_embedding w, isComplex_mk_iff]
    exact (isConj_ne_one_iff (conjugation_spec F E M w.embedding)).mp
      (conjugation_ne_one F E M w.embedding hM)

end Goldbach.Cyclotomic
end
end FileCycConjugation

section FileCycScale
/-!
SPDX-License-Identifier: Apache-2.0

# 进位计算的有符号圆分标签

采用 j ≡ −c h (mod M)。j 取 1,…,M−1，每个 j 恰有 [F:ℚ] 行。
-/
noncomputable section

open NumberField Module
open scoped Classical

namespace Goldbach.Cyclotomic

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois ℚ F]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (c : (ZMod M)ˣ)

/-- 从单位到规范代表的双射，含全局的 −c 伸缩。 -/
def residues : (ZMod M)ˣ ≃ ↥(Finset.Ico 1 M) :=
  (Equiv.mulLeft (-c)).trans
    (Equiv.ofBijective (fun u : (ZMod M)ˣ => (⟨(u : ZMod M).val, Finset.mem_Ico.mpr
      ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr u.ne_zero), ZMod.val_lt _⟩⟩ :
        ↥(Finset.Ico 1 M))) (by
      constructor
      · intro u v h
        exact Units.ext (ZMod.val_injective M (congrArg Subtype.val h))
      · intro j
        obtain ⟨hj, hj'⟩ := Finset.mem_Ico.mp j.property
        have hn : (j.val : ZMod M) ≠ 0 := by
          rw [← ZMod.val_ne_zero, ZMod.val_natCast_of_lt hj']
          exact Nat.ne_of_gt hj
        exact ⟨Units.mk0 _ hn, Subtype.ext (ZMod.val_natCast_of_lt hj')⟩))

def index (g : Gal(E/ℚ)) : ℕ := (residues M c (tags F E M g).2).val

def ratio (g : Gal(E/ℚ)) : ℝ := (index F E M c g : ℝ) / M

theorem index_range (g : Gal(E/ℚ)) : 1 ≤ index F E M c g ∧ index F E M c g < M :=
  Finset.mem_Ico.mp (residues M c (tags F E M g).2).property

theorem index_mod (g : Gal(E/ℚ)) :
    (index F E M c g : ZMod M) = -(c : ZMod M) * (tags F E M g).2.val :=
  ZMod.natCast_zmod_val ((-c * (tags F E M g).2 : (ZMod M)ˣ) : ZMod M)

theorem ratio_range (g : Gal(E/ℚ)) : 0 < ratio F E M c g ∧ ratio F E M c g < 1 := by
  obtain ⟨ha, hb⟩ := index_range F E M c g
  have hp : (0 : ℝ) < M := by exact_mod_cast (Fact.out : M.Prime).pos
  exact ⟨div_pos (by exact_mod_cast (show 0 < index F E M c g from ha)) hp,
    (div_lt_one hp).mpr (by exact_mod_cast hb)⟩

theorem index_conjugate (φ : E →+* ℂ) (g : Gal(E/ℚ)) :
    index F E M c (conjugation F E M φ * g) = M - index F E M c g := by
  unfold index
  rw [conjugate_tags]
  change ((-c * -(tags F E M g).2 : (ZMod M)ˣ) : ZMod M).val =
    M - ((-c * (tags F E M g).2 : (ZMod M)ˣ) : ZMod M).val
  have : NeZero ((-c * (tags F E M g).2 : (ZMod M)ˣ) : ZMod M) :=
    ⟨Units.ne_zero _⟩
  rw [mul_neg, Units.val_neg, ZMod.val_neg_of_ne_zero]

theorem ratio_conjugate (φ : E →+* ℂ) (g : Gal(E/ℚ)) :
    ratio F E M c (conjugation F E M φ * g) = 1 - ratio F E M c g := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : M.Prime).ne_zero
  rw [ratio, ratio, index_conjugate, Nat.cast_sub (index_range F E M c g).2.le,
    sub_div, div_self hM]

theorem choose_scale (φ : E →+* ℂ) (g : Gal(E/ℚ)) :
    ∃ a : (ZMod M)ˣ, index F E M a g = 1 ∧
      index F E M a (conjugation F E M φ * g) = M - 1 := by
  let a := -(tags F E M g).2⁻¹
  have he : index F E M a g = 1 := by
    change ((-a * (tags F E M g).2 : (ZMod M)ˣ) : ZMod M).val = 1
    have : Fact (1 < M) := ⟨(Fact.out : M.Prime).one_lt⟩
    simp [a, ZMod.val_one]
  exact ⟨a, he, by rw [index_conjugate, he]⟩

theorem index_contact (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 E)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p : ℤ)})] (hne : p ≠ M)
    {g k : Gal(E/ℚ)} {d : ℕ} (hc : Contact P p d g k) :
    (index F E M c g : ZMod M) = (index F E M c k : ZMod M) * (p : ZMod M)^d := by
  rw [index_mod, index_mod, contact_label F E M p P hne hc, Units.val_mul,
    Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, mul_assoc]

variable (hd : ¬ (M : ℤ) ∣ discr F)

def rowEquiv : Gal(E/ℚ) ≃ Gal(F/ℚ) × ↥(Finset.Ico 1 M) :=
  (galEquiv F E M hd).toEquiv.trans ((Equiv.refl _).prodCongr (residues M c))

include hd in
theorem card_index (j : ℕ) (hj : j ∈ Finset.Ico 1 M) :
    Nat.card {g : Gal(E/ℚ) // index F E M c g = j} = finrank ℚ F := by
  rw [← card_fiberRoot F E M hd ((residues M c).symm ⟨j, hj⟩)]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro g
  rw [Equiv.eq_symm_apply, ← Subtype.val_inj]
  exact Iff.rfl

include hd in
theorem sum_rows {A : Type} [AddCommMonoid A] (w : Gal(F/ℚ) → ℕ → A) :
    (∑ g : Gal(E/ℚ), w (tags F E M g).1 (index F E M c g)) =
      ∑ b : Gal(F/ℚ), ∑ j ∈ Finset.Ico 1 M, w b j := by
  let f : Gal(F/ℚ) × ↥(Finset.Ico 1 M) → A := fun t => w t.1 t.2
  change ∑ g, f (rowEquiv F E M c hd g) = _
  rw [Equiv.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_coe_sort _ (w b)

end Goldbach.Cyclotomic
end
end FileCycScale

section FileCycProjection
/-!
SPDX-License-Identifier: Apache-2.0

# 同余支持的行列求和

两方向的同余纤维在任意分歧处都是惯性群的平移。p=M 时对所有圆分提升
求和，p≠M 时同余纤维上圆分标签恒定。这里仅对实际整元同余求和。
-/
noncomputable section

open NumberField Module
open scoped Classical

namespace Goldbach.Cyclotomic

open scoped Pointwise

section Single

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
variable (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 K)) [Q.IsPrime]
  [Q.LiesOver (Ideal.span {(p : ℤ)})]

theorem card_high (d : ℕ) (k : Gal(K/ℚ)) :
    Nat.card {g : Gal(K/ℚ) // Contact Q p d g k} = Q.ramificationIdx ℤ := by
  obtain ⟨τ, ht⟩ := exists_frob K p Q
  rw [← inertia_card K p Q]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulRight (τ^d * k)⁻¹)
    (fun g => contact_iff_inertia K p Q ht d g k))

theorem card_low (d : ℕ) (g : Gal(K/ℚ)) :
    Nat.card {k : Gal(K/ℚ) // Contact Q p d g k} = Q.ramificationIdx ℤ := by
  obtain ⟨τ, ht⟩ := exists_frob K p Q
  let e := ((Equiv.mulLeft (τ^d)).trans (Equiv.inv _)).trans (Equiv.mulLeft g)
  rw [← inertia_card K p Q]
  exact Nat.card_congr (Equiv.subtypeEquiv e (fun k => contact_iff_inertia K p Q ht d g k))

end Single

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois ℚ F]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]

section AllRows

variable (hd : ¬ (M : ℤ) ∣ discr F) {A : Type} [AddCommMonoid A]

include hd in
theorem sum_base (w : Gal(F/ℚ) → A) :
    ∑ g : Gal(E/ℚ), w (tags F E M g).1 = (M-1) • ∑ b, w b := by
  rw [sum_lifts F E M hd]
  simp only [tags_lift, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
    Nat.totient_prime (Fact.out : M.Prime), Finset.sum_nsmul]

include hd in
theorem sum_index (c : (ZMod M)ˣ) (w : ℕ → A) :
    ∑ g : Gal(E/ℚ), w (index F E M c g) = finrank ℚ F • ∑ j ∈ Finset.Ico 1 M, w j := by
  rw [sum_rows F E M c hd (fun _ => w), Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

variable (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver (Ideal.span {(M : ℤ)})]

theorem sum_special_high {τ : Gal(F/ℚ)} (ht : IsArithFrobAt ℤ τ (P.under (𝓞 F)))
    (d : ℕ) (k : Gal(E/ℚ)) (w : Gal(E/ℚ) → A) :
    ∑ g : {g : Gal(E/ℚ) // Contact P M d g k}, w g.val =
      ∑ r : (ZMod M)ˣ, w (lift F E M hd (τ^d * (tags F E M k).1) r) := by
  let e := (Equiv.subtypeEquivRight (fun g => special_contact_iff F E M P hd ht d g k)).trans
    (fiberBase F E M hd (τ^d * (tags F E M k).1))
  exact (Equiv.sum_comp e.symm (fun g => w g.val)).symm

theorem sum_special_low {τ : Gal(F/ℚ)} (ht : IsArithFrobAt ℤ τ (P.under (𝓞 F)))
    (d : ℕ) (g : Gal(E/ℚ)) (w : Gal(E/ℚ) → A) :
    ∑ k : {k : Gal(E/ℚ) // Contact P M d g k}, w k.val =
      ∑ r : (ZMod M)ˣ, w (lift F E M hd ((τ^d)⁻¹ * (tags F E M g).1) r) := by
  have hh (k : Gal(E/ℚ)) :
      Contact P M d g k ↔ (tags F E M k).1 = (τ^d)⁻¹ * (tags F E M g).1 := by
    rw [special_contact_iff F E M P hd ht, eq_inv_mul_iff_mul_eq, eq_comm]
  let e := (Equiv.subtypeEquivRight hh).trans (fiberBase F E M hd ((τ^d)⁻¹ * (tags F E M g).1))
  exact (Equiv.sum_comp e.symm (fun k => w k.val)).symm

end AllRows

section Ordinary

variable (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 E)) [P.IsPrime]
  [P.LiesOver (Ideal.span {(p : ℤ)})] (hne : p ≠ M)
variable {A : Type} [Semiring A]

theorem high_label_sum (d : ℕ) (k : Gal(E/ℚ)) (w : Gal(E/ℚ) → A) (a : (ZMod M)ˣ → A) :
    (∑ g : {g : Gal(E/ℚ) // Contact P p d g k}, w g.val * a (tags F E M g.val).2) =
      (∑ g : {g : Gal(E/ℚ) // Contact P p d g k}, w g.val) *
        a ((tags F E M k).2 * ZMod.unitOfCoprime p
          ((Nat.coprime_primes Fact.out Fact.out).mpr hne) ^ d) := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun g _ => by rw [contact_label F E M p P hne g.property]

theorem low_label_sum (d : ℕ) (g : Gal(E/ℚ)) (w : Gal(E/ℚ) → A) (a : (ZMod M)ˣ → A) :
    (∑ k : {k : Gal(E/ℚ) // Contact P p d g k}, w k.val * a (tags F E M k.val).2) =
      (∑ k : {k : Gal(E/ℚ) // Contact P p d g k}, w k.val) *
        a ((tags F E M g).2 / ZMod.unitOfCoprime p
          ((Nat.coprime_primes Fact.out Fact.out).mpr hne) ^ d) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [contact_label F E M p P hne k.property, mul_div_cancel_right]

end Ordinary

end Goldbach.Cyclotomic
end
end FileCycProjection

section FileCycBounds
/-!
SPDX-License-Identifier: Apache-2.0

# 等频非对角项的一致控制

对所有辅助扩张同时使用一个非零有理整数。它是底域中有限多个
整元差的公倍数，因而在整数环上有界的任一绝对值下给出距离下界。
-/
noncomputable section

open NumberField Module
open scoped Classical

namespace Goldbach.Cyclotomic

open scoped Pointwise

/-- 在固定底域里先选整数，再选辅助素数。 -/
def Separates (F : Type) [Field F] [NumberField F] (D : ℤ) : Prop :=
  ∀ b t : Gal(F/ℚ), b ≠ t → ∃ x : 𝓞 F, b • x - t • x ∣ (D : 𝓞 F)

theorem exists_separator (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] :
    ∃ D : ℤ, D ≠ 0 ∧ Separates F D := by
  have hf : FaithfulSMul Gal(F/ℚ) (𝓞 F) :=
    (inferInstance : IsGaloisGroup Gal(F/ℚ) ℤ (𝓞 F)).faithful
  have sep (a : Gal(F/ℚ) × Gal(F/ℚ)) :
      ∃ n : ℤ, n ≠ 0 ∧ (a.1 ≠ a.2 → ∃ x : 𝓞 F, a.1 • x - a.2 • x ∣ (n : 𝓞 F)) := by
    by_cases h : a.1 = a.2
    · exact ⟨1, one_ne_zero, fun hn => (hn h).elim⟩
    obtain ⟨x, hx⟩ : ∃ x : 𝓞 F, a.1 • x ≠ a.2 • x :=
      not_forall.mp (fun he => h (hf.eq_of_smul_eq_smul he))
    let y := a.1 • x - a.2 • x
    have hy : y ≠ 0 := sub_ne_zero.mpr hx
    have hi : (Ideal.span {y}).under ℤ ≠ ⊥ :=
      Ideal.under_ne_bot_of_integral_mem hy (Ideal.subset_span (Set.mem_singleton _))
        (Algebra.IsIntegral.isIntegral y)
    obtain ⟨n, hn, hn0⟩ := (Submodule.ne_bot_iff _).mp hi
    rw [Ideal.mem_under, Ideal.mem_span_singleton] at hn
    exact ⟨n, hn0, fun _ => ⟨x, hn⟩⟩
  choose f h0 h using sep
  refine ⟨∏ a, f a, Finset.prod_ne_zero_iff.mpr fun a _ => h0 a, ?_⟩
  intro b t hbt
  obtain ⟨x, hx⟩ := h (b, t) hbt
  refine ⟨x, hx.trans ?_⟩
  exact map_dvd (Int.castRingHom (𝓞 F)) (Finset.dvd_prod_of_mem f (Finset.mem_univ (b, t)))

/-- 在整环上有界的绝对值使整除关系反向。 -/
theorem abs_le_of_dvd {R : Type} [CommRing R] (v : AbsoluteValue R ℝ)
    (hv : ∀ z, v z ≤ 1) {x y : R} (hxy : x ∣ y) : v y ≤ v x := by
  obtain ⟨z, rfl⟩ := hxy
  rw [map_mul]
  exact mul_le_of_le_one_right (v.nonneg _) (hv _)

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois ℚ F]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 E)) [P.IsPrime]
  [P.LiesOver (Ideal.span {(p : ℤ)})]

theorem same_label (hne : p ≠ M) {g k : Gal(E/ℚ)} (hc : Contact P p 0 g k) :
    (tags F E M g).2 = (tags F E M k).2 := by
  simpa only [pow_zero, mul_one] using contact_label F E M p P hne hc

theorem different_base (hne : p ≠ M) {g k : Gal(E/ℚ)} (hc : Contact P p 0 g k)
    (hg : g ≠ k) : (tags F E M g).1 ≠ (tags F E M k).1 :=
  fun hb => hg (tags_injective F E M (Prod.ext hb (same_label F E M p P hne hc)))

theorem off_diagonal_bound (hne : p ≠ M) (k : Gal(E/ℚ)) :
    Nat.card {g : Gal(E/ℚ) // Contact P p 0 g k ∧ g ≠ k} ≤ finrank ℚ F - 1 := by
  let f : {g : Gal(E/ℚ) // Contact P p 0 g k ∧ g ≠ k} →
      {b : Gal(F/ℚ) // ¬ b = (tags F E M k).1} :=
    fun g => ⟨(tags F E M g.val).1, different_base F E M p P hne g.property.1 g.property.2⟩
  have hf : Function.Injective f := by
    intro g t he
    apply Subtype.ext
    exact tags_injective F E M (Prod.ext (congrArg Subtype.val he)
      ((same_label F E M p P hne g.property.1).trans
        (same_label F E M p P hne t.property.1).symm))
  refine (Nat.card_le_card_of_injective f hf).trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

theorem off_diagonal_support (hne : p ≠ M) {g k : Gal(E/ℚ)} (hc : Contact P p 0 g k)
    (hg : g ≠ k) : (p : ℤ) ∣ discr F := by
  by_contra hu
  exact hg (same_row F E M p P hu hne hc)

theorem off_diagonal_gap (hne : p ≠ M) {g k : Gal(E/ℚ)} (hc : Contact P p 0 g k)
    (hg : g ≠ k) {D : ℤ} (hD : Separates F D) :
    ∃ y : 𝓞 E, g • y - k • y ∣ (D : 𝓞 E) := by
  obtain ⟨x, hx⟩ := hD _ _ (different_base F E M p P hne hc hg)
  refine ⟨algebraMap (𝓞 F) (𝓞 E) x, ?_⟩
  rw [smul_integer F E M, smul_integer F E M, ← map_sub]
  simpa only [map_intCast] using map_dvd (algebraMap (𝓞 F) (𝓞 E)) hx

theorem off_diagonal_abs (hne : p ≠ M) {g k : Gal(E/ℚ)} (hc : Contact P p 0 g k)
    (hg : g ≠ k) {D : ℤ} (hD : Separates F D) (v : AbsoluteValue (𝓞 E) ℝ)
    (hv : ∀ z, v z ≤ 1) : ∃ y : 𝓞 E, v (D : 𝓞 E) ≤ v (g • y - k • y) := by
  obtain ⟨y, hy⟩ := off_diagonal_gap F E M p P hne hc hg hD
  exact ⟨y, abs_le_of_dvd v hv hy⟩

end Goldbach.Cyclotomic
end
end FileCycBounds

section FileCycMetric
/-!
SPDX-License-Identifier: Apache-2.0

# 归一化的有限处距离

对 P|p 把 Mathlib 的整元绝对值取底 p^(1/e)，其中 e 是实际分歧指数。
在这个归一化下 p 的绝对值为 1/p。由根差相伴直接算出特殊素数处的对数。
-/
noncomputable section

open NumberField Module
open scoped Classical

namespace Goldbach.Cyclotomic

open IsDedekindDomain
open scoped Pointwise NNReal

section Normalization

variable (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
variable (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})]

def place : HeightOneSpectrum (𝓞 K) := ⟨P, inferInstance, prime_ne_bot K p P⟩

def adicBase : ℝ≥0 :=
  ⟨(p : ℝ) ^ (P.ramificationIdx ℤ : ℝ)⁻¹, Real.rpow_nonneg (Nat.cast_nonneg _) _⟩

omit [P.LiesOver (Ideal.span {(p : ℤ)})] in
theorem adicBase_gt : 1 < adicBase K p P := by
  change (1 : ℝ) < (p : ℝ) ^ (P.ramificationIdx ℤ : ℝ)⁻¹
  exact Real.one_lt_rpow (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    (inv_pos.mpr (by exact_mod_cast P.ramificationIdx_pos ℤ))

def pAbs : AbsoluteValue (𝓞 K) ℝ := (place K p P).intAdicAbv (adicBase_gt K p P)

theorem pAbs_le (x : 𝓞 K) : pAbs K p P x ≤ 1 :=
  (place K p P).intAdicAbv_le_one (adicBase_gt K p P) x

theorem pAbs_lt (x : 𝓞 K) : pAbs K p P x < 1 ↔ x ∈ P :=
  (place K p P).intAdicAbv_lt_one_iff (adicBase_gt K p P) x

theorem pAbs_unit (x : 𝓞 K) : pAbs K p P x = 1 ↔ x ∉ P :=
  (place K p P).intAdicAbv_eq_one_iff (adicBase_gt K p P) x

theorem prime_multiplicity :
    multiplicity P (Ideal.span {(p : 𝓞 K)}) = P.ramificationIdx ℤ := by
  have hp : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast, Ne, Ideal.span_singleton_eq_bot]
    exact NeZero.ne _
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ hp,
    Ideal.map_span, Set.image_singleton, map_natCast]

theorem pAbs_prime : pAbs K p P (p : 𝓞 K) = (p : ℝ)⁻¹ := by
  let v := place K p P
  change ((WithZeroMulInt.toNNReal (adicBase_gt K p P).ne_zero
    (v.intValuation (p : 𝓞 K)) : ℝ≥0) : ℝ) = _
  rw [v.intValuation_eq_exp_neg_multiplicity (NeZero.ne _),
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.log_exp,
    zpow_neg, zpow_natCast, NNReal.coe_inv, NNReal.coe_pow]
  change (((p : ℝ) ^ (P.ramificationIdx ℤ : ℝ)⁻¹) ^
    multiplicity P (Ideal.span {(p : 𝓞 K)}))⁻¹ = _
  rw [prime_multiplicity, Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (P.ramificationIdx_pos ℤ).ne']

theorem pAbs_nat {n : ℕ} (hn : n ≠ 0) :
    pAbs K p P (n : 𝓞 K) = ((p : ℝ)⁻¹) ^ n.factorization p := by
  have hu : pAbs K p P (ordCompl[p] n : ℕ) = 1 := by
    rw [pAbs_unit, ← show algebraMap ℤ (𝓞 K) ((ordCompl[p] n : ℕ) : ℤ) =
      ((ordCompl[p] n : ℕ) : 𝓞 K) by rw [map_natCast],
      ← P.mem_of_liesOver (Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton,
      Int.natCast_dvd_natCast]
    exact Nat.not_dvd_ordCompl Fact.out hn
  calc
    _ = pAbs K p P ((ordProj[p] n * ordCompl[p] n : ℕ) : 𝓞 K) := by
      rw [Nat.ordProj_mul_ordCompl_eq_self]
    _ = _ := by rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, pAbs_prime, hu, mul_one]

end Normalization

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois ℚ F]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver (Ideal.span {(M : ℤ)})]

theorem special_order (hd : ¬ (M : ℤ) ∣ discr F) (g k : Gal(E/ℚ)) (d : ℕ)
    (h : 0 < d ∨ (tags F E M g).2 ≠ (tags F E M k).2) :
    multiplicity P (Ideal.span {g • zint F E M - (k • zint F E M) ^ (M^d)}) = 1 := by
  have hp : Prime P := Ideal.prime_of_isPrime (prime_ne_bot E M P) inferInstance
  have ha := Ideal.span_singleton_eq_span_singleton.mpr (special_gap F E M g k d h)
  have he := prime_multiplicity E M P
  rw [← ha, ← Ideal.span_singleton_pow, multiplicity_pow hp, special_ramification F E M P hd] at he
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt (Fact.out : M.Prime).one_lt)
    (he.trans (mul_one _).symm)

theorem special_abs (g k : Gal(E/ℚ)) (d : ℕ)
    (h : 0 < d ∨ (tags F E M g).2 ≠ (tags F E M k).2) :
    pAbs E M P (g • zint F E M - (k • zint F E M) ^ (M^d)) =
      (M : ℝ) ^ (-((M-1 : ℕ) : ℝ)⁻¹) := by
  have ha := special_gap F E M g k d h
  have hv := pAbs_le E M P
  have he := le_antisymm (abs_le_of_dvd _ hv ha.dvd') (abs_le_of_dvd _ hv ha.dvd)
  rw [map_pow, pAbs_prime] at he
  rw [← Real.pow_rpow_inv_natCast
    ((pAbs E M P).nonneg (g • zint F E M - (k • zint F E M) ^ (M^d)))
    (Nat.sub_pos_of_lt (Fact.out : M.Prime).one_lt).ne', he,
    Real.inv_rpow (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _)]

theorem special_log (g k : Gal(E/ℚ)) (d : ℕ)
    (h : 0 < d ∨ (tags F E M g).2 ≠ (tags F E M k).2) :
    -Real.log (pAbs E M P (g • zint F E M - (k • zint F E M) ^ (M^d))) =
      Real.log M / (M - 1 : ℝ) := by
  rw [special_abs F E M P g k d h, Real.log_rpow (by exact_mod_cast (Fact.out : M.Prime).pos),
    Nat.cast_sub (Fact.out : M.Prime).one_le, Nat.cast_one, neg_mul, neg_neg, div_eq_mul_inv,
    mul_comm]

theorem positive_separator (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ D : ℕ, D ≠ 0 ∧ Separates K D := by
  obtain ⟨n, hn, hs⟩ := exists_separator K
  refine ⟨n.natAbs, Int.natAbs_ne_zero.mpr hn, ?_⟩
  intro b t he
  obtain ⟨x, hx⟩ := hs b t he
  exact ⟨x, hx.trans (map_dvd (Int.castRingHom (𝓞 K)) n.associated_natAbs.dvd)⟩

/-- 坏项距离下界中的 D 在引入 E、M、P 前选定。 -/
theorem off_diagonal_metric (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 E)) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (hne : p ≠ M) {g k : Gal(E/ℚ)}
    (hc : Contact Q p 0 g k) (hg : g ≠ k) {D : ℕ} (hD : D ≠ 0) (hs : Separates F D) :
    ∃ y : 𝓞 E, ((p : ℝ)⁻¹) ^ D.factorization p ≤ pAbs E p Q (g • y - k • y) := by
  obtain ⟨y, hy⟩ := off_diagonal_abs F E M p Q hne hc hg hs _ (pAbs_le E p Q)
  rw [Int.cast_natCast, pAbs_nat E p Q hD] at hy
  exact ⟨y, hy⟩

end Goldbach.Cyclotomic
end
end FileCycMetric

section FileCycTransfer
/-!
SPDX-License-Identifier: Apache-2.0

# 在 p ≠ M 的全部素数上精确提升同余

底域可以在 p 分歧。圆分标签固定给出限制映射的单射性，沿塔的分歧指数
不等式给出满射性。由此对每一个指定的底域 Frobenius 都有唯一的顶层提升。
-/
noncomputable section

open NumberField Module
open scoped Classical

namespace Goldbach.Cyclotomic

open scoped Pointwise

theorem contact_one_iff (K : Type) [Field K] [NumberField K] (p : ℕ)
    (Q : Ideal (𝓞 K)) [Q.LiesOver (Ideal.span {(p : ℤ)})] (g : Gal(K/ℚ)) :
    Contact Q p 1 g 1 ↔ IsArithFrobAt ℤ g Q := by
  have hq : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
    rw [← Q.over_def (Ideal.span {(p : ℤ)}), Int.card_ideal_quot]
  change (∀ x : 𝓞 K, g • x - ((1 : Gal(K/ℚ)) • x) ^ (p^1) ∈ Q) ↔
    ∀ x : 𝓞 K, g • x - x ^ Nat.card (ℤ ⧸ Q.under ℤ) ∈ Q
  simp only [hq, pow_one, one_smul]

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois ℚ F]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 E)) [P.IsPrime]
  [P.LiesOver (Ideal.span {(p : ℤ)})]

def restrictHigh (d : ℕ) (k : Gal(E/ℚ)) :
    {g : Gal(E/ℚ) // Contact P p d g k} →
    {b : Gal(F/ℚ) // Contact (P.under (𝓞 F)) p d b (tags F E M k).1} :=
  fun g => ⟨(tags F E M g.val).1, contact_restrict F E M p P g.property⟩

theorem restrictHigh_bijective (hne : p ≠ M) (d : ℕ) (k : Gal(E/ℚ)) :
    Function.Bijective (restrictHigh F E M p P d k) := by
  have : IsGalois ℚ E := galois F E M
  apply Function.Injective.bijective_of_nat_card_le
  · intro g g' he
    apply Subtype.ext
    exact tags_injective F E M (Prod.ext (congrArg Subtype.val he)
      ((contact_label F E M p P hne g.property).trans
        (contact_label F E M p P hne g'.property).symm))
  · rw [card_high, card_high]
    exact Ideal.ramificationIdx_below_le _ _

include F in
theorem ramification_away (hne : p ≠ M) :
    P.ramificationIdx ℤ = (P.under (𝓞 F)).ramificationIdx ℤ := by
  have : IsGalois ℚ E := galois F E M
  have he := Nat.card_congr
    (Equiv.ofBijective _ (restrictHigh_bijective F E M p P hne 0 1))
  rwa [card_high, card_high] at he

theorem relative_unramified (hne : p ≠ M) : P.ramificationIdx (𝓞 F) = 1 := by
  have he := ramification_away F E M p P hne
  rw [Ideal.ramificationIdx_tower (P.under (𝓞 F)) P] at he
  exact Nat.eq_of_mul_eq_mul_left ((P.under (𝓞 F)).ramificationIdx_pos ℤ)
    (he.trans (mul_one _).symm)

theorem transfer_iff (hne : p ≠ M) (d : ℕ) (g k : Gal(E/ℚ)) :
    Contact P p d g k ↔
      Contact (P.under (𝓞 F)) p d (tags F E M g).1 (tags F E M k).1 ∧
      (tags F E M g).2 = (tags F E M k).2 *
        ZMod.unitOfCoprime p ((Nat.coprime_primes Fact.out Fact.out).mpr hne) ^ d := by
  constructor
  · exact fun hc => ⟨contact_restrict F E M p P hc, contact_label F E M p P hne hc⟩
  · rintro ⟨hb, hr⟩
    obtain ⟨g', he⟩ := (restrictHigh_bijective F E M p P hne d k).surjective
      ⟨(tags F E M g).1, hb⟩
    have heq : g'.val = g := tags_injective F E M (Prod.ext (congrArg Subtype.val he)
      ((contact_label F E M p P hne g'.property).trans hr.symm))
    exact heq ▸ g'.property

theorem frobenius_iff (hne : p ≠ M) (g : Gal(E/ℚ)) :
    IsArithFrobAt ℤ g P ↔ IsArithFrobAt ℤ (tags F E M g).1 (P.under (𝓞 F)) ∧
      (tags F E M g).2 = ZMod.unitOfCoprime p ((Nat.coprime_primes Fact.out Fact.out).mpr hne) := by
  rw [← contact_one_iff E p P, transfer_iff F E M p P hne, map_one, Prod.fst_one,
    Prod.snd_one, contact_one_iff, pow_one, one_mul]

/-- 不要求 p 在 F 非分歧，也不要求 M 在 F 非分歧。 -/
theorem unique_frob_lift (hne : p ≠ M) {τ : Gal(F/ℚ)}
    (ht : IsArithFrobAt ℤ τ (P.under (𝓞 F))) :
    ∃! g : Gal(E/ℚ), IsArithFrobAt ℤ g P ∧ (tags F E M g).1 = τ := by
  have hc : Contact (P.under (𝓞 F)) p 1 τ (tags F E M 1).1 := by
    rw [map_one, Prod.fst_one, contact_one_iff]
    exact ht
  obtain ⟨g, he⟩ := (restrictHigh_bijective F E M p P hne 1 1).surjective ⟨τ, hc⟩
  have hb : (tags F E M g.val).1 = τ := congrArg Subtype.val he
  have hg := (contact_one_iff E p P g.val).mp g.property
  refine ⟨g.val, ⟨hg, hb⟩, ?_⟩
  rintro g' ⟨hg', hb'⟩
  exact tags_injective F E M (Prod.ext (hb'.trans hb.symm)
    ((frobenius_label F E M p P hne hg').trans (frobenius_label F E M p P hne hg).symm))

theorem lift_frobenius (hd : ¬ (M : ℤ) ∣ discr F) (hne : p ≠ M) {τ : Gal(F/ℚ)}
    (ht : IsArithFrobAt ℤ τ (P.under (𝓞 F))) :
    IsArithFrobAt ℤ (lift F E M hd τ
      (ZMod.unitOfCoprime p ((Nat.coprime_primes Fact.out Fact.out).mpr hne))) P := by
  rw [frobenius_iff F E M p P hne, tags_lift]
  exact ⟨ht, rfl⟩

/-- 以绝对局部次数 e·f 加权，所有上方素位投到底域后恰有 M−1 倍的权重。 -/
theorem sum_local_degree (hd : ¬ (M : ℤ) ∣ discr F) (Q : Ideal (𝓞 F)) [Q.IsMaximal] :
    (∑ v : Q.primesOver (𝓞 E), v.val.ramificationIdx ℤ * v.val.inertiaDeg ℤ) =
      (M-1) * (Q.ramificationIdx ℤ * Q.inertiaDeg ℤ) := by
  have : IsGalois F E := IsCyclotomicExtension.isGalois {M} F E
  calc
    _ = ∑ v : Q.primesOver (𝓞 E), (v.val.ramificationIdx (𝓞 F) * v.val.inertiaDeg (𝓞 F)) *
        (Q.ramificationIdx ℤ * Q.inertiaDeg ℤ) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      have : v.val.LiesOver Q := v.property.2
      rw [Ideal.ramificationIdx_tower (R := ℤ) Q v.val, Ideal.inertiaDeg_tower (R := ℤ) Q v.val]
      ac_rfl
    _ = _ := by
      rw [← Finset.sum_mul, Ideal.sum_ramification_inertia_eq_card Q (𝓞 E) (G := Gal(E/F)),
        IsGalois.card_aut_eq_finrank, relative_degree F E M hd]

end Goldbach.Cyclotomic
end
end FileCycTransfer

section FileCycKernel
/-!
SPDX-License-Identifier: Apache-2.0

# 实际上方素理想处的接触矩阵

沿用 GBContact 的高行、低列约定。整元检验只在距离非零时取对数。
由此检验推出同余支持，右平移平均只需对原矩阵给出行和。
-/
noncomputable section

open NumberField Module
open scoped Classical Pointwise
open Goldbach.Arithmetic.Contact

namespace Goldbach.Cyclotomic

section Test
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
  {P : Ideal (𝓞 E)} [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})]
  {d : ℕ} {K : Gal(E/ℚ) → Gal(E/ℚ) → ℝ}

/-- 等频与跨频共用的两个整元检验。 -/
structure Tested (P : Ideal (𝓞 E)) (p : ℕ) [Fact p.Prime] [P.IsPrime]
    [P.LiesOver (Ideal.span {(p : ℤ)})] (d : ℕ) (K : Gal(E/ℚ) → Gal(E/ℚ) → ℝ) : Prop where
  nonneg : ∀ g k, 0 ≤ K g k
  test : ∀ (g k : Gal(E/ℚ)) (x : 𝓞 E),
    0 < pAbs E p P (g • x - (k • x) ^ (p^d)) →
    K g k ≤ -Real.log (pAbs E p P (g • x - (k • x) ^ (p^d)))

/-- 仅正位移矩阵使用行列和。 -/
structure Cross (P : Ideal (𝓞 E)) (p : ℕ) [Fact p.Prime] [P.IsPrime]
    [P.LiesOver (Ideal.span {(p : ℤ)})] (d : ℕ) (K : Gal(E/ℚ) → Gal(E/ℚ) → ℝ) : Prop
    extends Tested P p d K where
  pos : 0 < d
  row : ∀ g, ∑ k, K g k = Real.log p
  col : ∀ k, ∑ g, K g k = Real.log p

theorem Tested.of_exp (hn : ∀ g k, 0 ≤ K g k)
    (h : ∀ (g k : Gal(E/ℚ)) (x : 𝓞 E),
      pAbs E p P (g • x - (k • x) ^ (p^d)) ≤ Real.exp (-K g k)) : Tested P p d K := by
  refine ⟨hn, fun g k x hx => ?_⟩
  simpa only [neg_neg] using neg_le_neg ((Real.log_le_iff_le_exp hx).mpr (h g k x))

theorem Tested.support (h : Tested P p d K) {g k : Gal(E/ℚ)} (hne : K g k ≠ 0) :
    Contact P p d g k := by
  intro x
  by_contra hnot
  have hu := (pAbs_unit E p P _).mpr hnot
  have hl := h.test g k x (by rw [hu]; exact zero_lt_one)
  rw [hu, Real.log_one, neg_zero] at hl
  exact hne (le_antisymm hl (h.nonneg g k))

theorem Tested.average (h : Tested P p d K) : Tested P p d (shifted K) := by
  refine ⟨shifted_nonneg K h.nonneg, ?_⟩
  intro g k x hx
  apply shifted_le
  intro r
  simpa only [mul_smul, smul_inv_smul] using
    h.test (g*r) (k*r) (r⁻¹ • x) (by simpa only [mul_smul, smul_inv_smul] using hx)

theorem Cross.of_rows (h : Tested P p d K) (hd : 0 < d)
    (hr : ∀ g, ∑ k, K g k = Real.log p) : Cross P p d (shifted K) :=
  ⟨h.average, hd, fun g => (shifted_row K g).trans (density_of_rows K hr),
    fun k => (shifted_col K k).trans (density_of_rows K hr)⟩

theorem Cross.support (h : Cross P p d K) {g k : Gal(E/ℚ)} (hne : K g k ≠ 0) :
    Contact P p d g k := h.toTested.support hne

theorem Cross.discard (h : Cross P p d K) {x y : Gal(E/ℚ) → ℝ}
    (hx : ∀ g, 0 ≤ x g) (hy : ∀ k, 0 ≤ y k) : -mixed K x y ≤ 0 := by
  apply neg_nonpos.mpr
  exact Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg (h.nonneg g k) (mul_nonneg (hx g) (hy k))

end Test

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois ℚ F]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable {d : ℕ} {K : Gal(E/ℚ) → Gal(E/ℚ) → ℝ}

section Ordinary
variable (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 E)) [P.IsPrime]
  [P.LiesOver (Ideal.span {(p : ℤ)})]
variable (hne : p ≠ M)

/-- 高行处读取低列的圆分函数，指数除以 p^d。 -/
theorem rotate_high (h : Cross P p d K) (w : Gal(E/ℚ) → ℝ) (a : (ZMod M)ˣ → ℝ) :
    mixed K w (fun k => a (tags F E M k).2) =
      Real.log p * ∑ g, w g * a ((tags F E M g).2 /
        ZMod.unitOfCoprime p ((Nat.coprime_primes Fact.out Fact.out).mpr hne) ^ d) := by
  apply at_high K h.row
  intro g k hk
  rw [contact_label F E M p P hne (h.support hk), mul_div_cancel_right]

/-- 低列处读取高行的圆分函数，指数乘以 p^d。 -/
theorem rotate_low (h : Cross P p d K) (w : Gal(E/ℚ) → ℝ) (a : (ZMod M)ˣ → ℝ) :
    mixed K (fun g => a (tags F E M g).2) w =
      Real.log p * ∑ k, a ((tags F E M k).2 *
        ZMod.unitOfCoprime p ((Nat.coprime_primes Fact.out Fact.out).mpr hne) ^ d) * w k := by
  apply at_low K h.col
  intro g k hk
  rw [contact_label F E M p P hne (h.support hk)]

end Ordinary

section Special
variable (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver (Ideal.span {(M : ℤ)})]

theorem root_cap (h : Tested P M d K) (g k : Gal(E/ℚ))
    (hd : 0 < d ∨ (tags F E M g).2 ≠ (tags F E M k).2) :
    K g k ≤ Real.log M / (M - 1 : ℝ) := by
  rw [← special_log F E M P g k d hd]
  apply h.test
  rw [special_abs F E M P g k d hd]
  exact Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : M.Prime).pos) _

/-- 在 M 处行质量和根差上界已唯一确定全部跨频矩阵元。 -/
theorem special_uniform (hd : ¬ (M : ℤ) ∣ discr F) (h : Cross P M d K) (g k : Gal(E/ℚ)) :
    K g k = if Contact P M d g k then Real.log M / (M - 1 : ℝ) else 0 := by
  obtain ⟨τ, ht⟩ := exists_frob F M (P.under (𝓞 F))
  let S := Finset.univ.filter fun u : Gal(E/ℚ) => Contact P M d g u
  have hs (u : Gal(E/ℚ)) : u ∈ S ↔ Contact P M d g u := by simp [S]
  have hc : S.card = M - 1 := by
    rw [← special_reverse_fiber F E M P hd ht d g, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have ho (u : Gal(E/ℚ)) (hu : u ∉ S) : K g u = 0 :=
    Classical.byContradiction fun hn => hu ((hs u).mpr (h.support hn))
  split
  · rename_i hk
    refine uniform_on_fiber (K g) S ho
      (fun u _ => root_cap F E M P h.toTested g u (.inl h.pos)) ?_ k ((hs k).mpr hk)
    have hm : (1 : ℝ) < M := by exact_mod_cast (Fact.out : M.Prime).one_lt
    rw [h.row, hc, Nat.cast_sub (Fact.out : M.Prime).one_le, Nat.cast_one,
      mul_div_cancel₀ _ (sub_pos.mpr hm).ne']
  · rename_i hk
    exact ho k (mt (hs k).mp hk)

end Special
end Goldbach.Cyclotomic
end
end FileCycKernel

section FileCycRead
/-!
SPDX-License-Identifier: Apache-2.0

# 跨频矩阵的精确读数

高行 g 对应低列 k 的 d 次算术 Frobenius。先分别计算 M 处的行、列，
再在任意底域非分歧素数（允许等于 M）上把整个混合项降到底域。
-/
noncomputable section

open NumberField Module
open scoped Classical Pointwise
open Goldbach.Arithmetic.Contact

namespace Goldbach.Cyclotomic

/-- 以左乘约定表示底域矩阵元，保留高行和低列各自的权。 -/
def frobPair {F : Type} [Field F] [NumberField F] (τ : Gal(F/ℚ)) (d : ℕ)
    (x y : Gal(F/ℚ) → ℝ) : ℝ :=
  ∑ b, x (τ^d * b) * y b

theorem frob_unique (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
    (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 F)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (hu : ¬ (p : ℤ) ∣ discr F) {τ σ : Gal(F/ℚ)}
    (ht : IsArithFrobAt ℤ τ Q) (hs : IsArithFrobAt ℤ σ Q) : τ = σ := by
  have he := (contact_iff_eq F p Q hu hs 1 τ 1).mp ((contact_one_iff F p Q τ).mpr ht)
  simpa only [pow_one, mul_one] using he

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois ℚ F]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable {d : ℕ} {K : Gal(E/ℚ) → Gal(E/ℚ) → ℝ}

theorem units_cast : (Fintype.card (ZMod M)ˣ : ℝ) = (M : ℝ) - 1 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : M.Prime),
    Nat.cast_sub (Fact.out : M.Prime).one_le, Nat.cast_one]

theorem width_pos : 0 < (M : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (Fact.out : M.Prime).one_lt)

def basePull (x : Gal(F/ℚ) → ℝ) (g : Gal(E/ℚ)) : ℝ := x (tags F E M g).1

def labelPull (a : (ZMod M)ˣ → ℝ) (g : Gal(E/ℚ)) : ℝ := a (tags F E M g).2

def labelMean (a : (ZMod M)ˣ → ℝ) : ℝ := (∑ r, a r) / (M - 1 : ℝ)

section Special

variable (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver (Ideal.span {(M : ℤ)})]
variable (hd : ¬ (M : ℤ) ∣ discr F)

include hd in
theorem special_row (h : Cross P M d K) (a : (ZMod M)ˣ → ℝ) (g : Gal(E/ℚ)) :
    ∑ k, K g k * labelPull F E M a k = Real.log M * labelMean M a := by
  obtain ⟨τ, ht⟩ := exists_frob F M (P.under (𝓞 F))
  simp only [special_uniform F E M P hd h, ite_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.mul_sum,
    Finset.sum_subtype (p := fun k => Contact P M d g k)
      (Finset.univ.filter fun k => Contact P M d g k) (by simp),
    sum_special_low F E M hd P ht d g (labelPull F E M a)]
  simp only [labelPull, tags_lift, labelMean]
  ring

include hd in
theorem special_col (h : Cross P M d K) (a : (ZMod M)ˣ → ℝ) (k : Gal(E/ℚ)) :
    ∑ g, K g k * labelPull F E M a g = Real.log M * labelMean M a := by
  obtain ⟨τ, ht⟩ := exists_frob F M (P.under (𝓞 F))
  simp only [special_uniform F E M P hd h, ite_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.mul_sum,
    Finset.sum_subtype (p := fun g => Contact P M d g k)
      (Finset.univ.filter fun g => Contact P M d g k) (by simp),
    sum_special_high F E M hd P ht d k (labelPull F E M a)]
  simp only [labelPull, tags_lift, labelMean]
  ring

include hd in
theorem average_high (h : Cross P M d K) (w : Gal(E/ℚ) → ℝ) (a : (ZMod M)ˣ → ℝ) :
    mixed K w (labelPull F E M a) = Real.log M * ∑ g, w g * labelMean M a := by
  rw [mixed, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mul_left_comm, ← special_row F E M P hd h a g, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

include hd in
theorem average_low (h : Cross P M d K) (w : Gal(E/ℚ) → ℝ) (a : (ZMod M)ˣ → ℝ) :
    mixed K (labelPull F E M a) w = Real.log M * ∑ k, labelMean M a * w k := by
  rw [mixed, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← special_col F E M P hd h a k, Finset.sum_mul]
  exact Finset.sum_congr rfl fun g _ => (mul_assoc _ _ _).symm

end Special

section Ground

variable (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 E)) [P.IsPrime]
  [P.LiesOver (Ideal.span {(p : ℤ)})]
variable (hd : ¬ (M : ℤ) ∣ discr F) (hu : ¬ (p : ℤ) ∣ discr F)

include hd hu in
theorem base_mixed {τ : Gal(F/ℚ)} (ht : IsArithFrobAt ℤ τ (P.under (𝓞 F)))
    (h : Cross P p d K) (x y : Gal(F/ℚ) → ℝ) :
    mixed K (basePull F E M x) (basePull F E M y) =
      ((M : ℝ) - 1) * (Real.log p * frobPair τ d x y) := by
  rw [at_low K h.col (basePull F E M x) (basePull F E M y)
    (fun k => x (τ^d * (tags F E M k).1))
    (fun _ _ hn => congrArg x (contact_base F E M p P hu ht (h.support hn)))]
  unfold basePull
  rw [sum_base F E M hd (fun b => x (τ^d * b) * y b), nsmul_eq_mul,
    Nat.cast_sub (Fact.out : M.Prime).one_le, Nat.cast_one, frobPair, mul_left_comm]

include hd hu in
theorem base_read {τ : Gal(F/ℚ)} (ht : IsArithFrobAt ℤ τ (P.under (𝓞 F)))
    (h : Cross P p d K) (x y : Gal(F/ℚ) → ℝ) :
    mixed K (basePull F E M x) (basePull F E M y) / (M - 1 : ℝ) =
      Real.log p * frobPair τ d x y := by
  rw [base_mixed F E M p P hd hu ht h, mul_div_cancel_left₀ _ (width_pos M).ne']

end Ground

end Goldbach.Cyclotomic
end
end FileCycRead

section FileCycPlaces
/-!
SPDX-License-Identifier: Apache-2.0

# 逐个实际素位归并到底域

上方核与素位一起变化。底域向量不依赖上方素位。
用绝对局部次数 e·f 除以数域次数作加权平均，允许 p=M。
-/
noncomputable section

open NumberField Module
open scoped Classical Pointwise
open Goldbach.Arithmetic.Contact

namespace Goldbach.Cyclotomic

abbrev Above (L : Type) [Field L] [NumberField L] (p : ℕ) :=
  ↥((Ideal.span {(p : ℤ)}).primesOver (𝓞 L))

section Places
variable (L : Type) [Field L] [NumberField L] (p : ℕ) [Fact p.Prime]

theorem above_maximal (q : Above L p) : q.val.IsMaximal :=
  Ideal.IsMaximal.of_liesOver_isMaximal q.val (Ideal.span {(p : ℤ)})

def localDegree (q : Above L p) : ℕ :=
  q.val.ramificationIdx ℤ * q.val.inertiaDeg ℤ

def placeAvg (f : Above L p → ℝ) : ℝ :=
  (∑ q, (localDegree L p q : ℝ) * f q) / finrank ℚ L

theorem placeAvg_const [IsGalois ℚ L] (a : ℝ) :
    placeAvg L p (fun _ => a) = a := by
  have hl : 0 < (finrank ℚ L : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [placeAvg, ← Finset.sum_mul, ← Nat.cast_sum]
  unfold localDegree
  rw [Ideal.sum_ramification_inertia_eq_card _ (𝓞 L) (G := Gal(L/ℚ)),
    IsGalois.card_aut_eq_finrank, mul_div_cancel_left₀ _ hl.ne']

theorem placeAvg_mono {f g : Above L p → ℝ} (h : ∀ q, f q ≤ g q) :
    placeAvg L p f ≤ placeAvg L p g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun q _ =>
    mul_le_mul_of_nonneg_left (h q) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem placeAvg_mul (a : ℝ) (f : Above L p → ℝ) :
    placeAvg L p (fun q => a * f q) = a * placeAvg L p f := by
  rw [placeAvg, placeAvg, ← mul_div_assoc, Finset.mul_sum]
  exact congrArg (fun z : ℝ => z / finrank ℚ L)
    (Finset.sum_congr rfl fun q _ => mul_left_comm _ _ _)

theorem placeAvg_div (a : ℝ) (f : Above L p → ℝ) :
    placeAvg L p f / a = placeAvg L p (fun q => f q / a) := by
  simp only [placeAvg, ← mul_div_assoc, ← Finset.sum_div]
  rw [div_right_comm]

variable [IsGalois ℚ L]

def chosenFrob (q : Above L p) : Gal(L/ℚ) := (exists_frob L p q.val).choose

theorem chosenFrob_spec (q : Above L p) : IsArithFrobAt ℤ (chosenFrob L p q) q.val :=
  (exists_frob L p q.val).choose_spec

theorem chosenFrob_eq (hu : ¬ (p : ℤ) ∣ discr L) (q : Above L p)
    {τ : Gal(L/ℚ)} (ht : IsArithFrobAt ℤ τ q.val) : chosenFrob L p q = τ :=
  frob_unique L p q.val hu (chosenFrob_spec L p q) ht

end Places

section Tower

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (p : ℕ) [Fact p.Prime]

def below (v : Above E p) : Above F p :=
  ⟨v.val.under (𝓞 F), inferInstance, inferInstance⟩

def assemble (t : Σ q : Above F p, ↥(q.val.primesOver (𝓞 E))) : Above E p :=
  ⟨t.2.val, t.2.property.1, Ideal.LiesOver.trans t.2.val t.1.val (Ideal.span {(p : ℤ)})⟩

omit [Fact p.Prime] in
theorem below_assemble (t : Σ q : Above F p, ↥(q.val.primesOver (𝓞 E))) :
    below F E p (assemble F E p t) = t.1 :=
  Subtype.ext (t.2.val.over_def t.1.val).symm

/-- 等价直接保留上方理想，不选择各个纤维的序号。 -/
def placesEquiv : (Σ q : Above F p, ↥(q.val.primesOver (𝓞 E))) ≃ Above E p :=
  Equiv.ofBijective (assemble F E p) (by
    constructor
    · rintro ⟨q, v⟩ ⟨q', v'⟩ he
      have hq := congrArg (below F E p) he
      rw [below_assemble, below_assemble] at hq
      change q = q' at hq
      subst q'
      have ht := congrArg (fun u : Above E p => u.val) he
      have hv : v = v' := Subtype.ext ht
      rw [hv]
    · intro v
      exact ⟨⟨below F E p v, ⟨v.val, v.property.1, ⟨rfl⟩⟩⟩, rfl⟩)

variable [IsGalois ℚ F]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E] (hd : ¬ (M : ℤ) ∣ discr F)

include hd in
theorem sum_over_places (f : Above F p → ℝ) :
    (∑ v : Above E p, (localDegree E p v : ℝ) * f (below F E p v)) =
      (M - 1 : ℝ) * ∑ q, (localDegree F p q : ℝ) * f q := by
  let _ : ∀ q : Above F p, Fintype (q.val.primesOver (𝓞 E)) := fun q => by
    have : q.val.IsMaximal := above_maximal F p q
    infer_instance
  rw [← Equiv.sum_comp (placesEquiv F E p)
    (fun v => (localDegree E p v : ℝ) * f (below F E p v)), Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have : q.val.IsMaximal := above_maximal F p q
  change (∑ v : q.val.primesOver (𝓞 E), ((v.val.ramificationIdx ℤ * v.val.inertiaDeg ℤ : ℕ) : ℝ) *
    f (below F E p (assemble F E p ⟨q, v⟩))) = _
  simp only [below_assemble]
  unfold localDegree
  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_local_degree F E M hd q.val,
    Nat.cast_mul, Nat.cast_sub (Fact.out : M.Prime).one_le, Nat.cast_one, mul_assoc]

include hd in
theorem avg_over_places (f : Above F p → ℝ) :
    placeAvg E p (fun v => f (below F E p v)) = placeAvg F p f := by
  rw [placeAvg, placeAvg, sum_over_places F E p M hd, degree F E M hd, Nat.cast_mul,
    Nat.cast_sub (Fact.out : M.Prime).one_le, Nat.cast_one,
    mul_comm (finrank ℚ F : ℝ), mul_div_mul_left _ _ (width_pos M).ne']

include hd in
/-- 任意逐位选择的整元接触矩阵，除以 M−1 后，精确降为底域 Frobenius 读数。 -/
theorem weighted_read (hu : ¬ (p : ℤ) ∣ discr F) {d : ℕ}
    {K : Above E p → Gal(E/ℚ) → Gal(E/ℚ) → ℝ}
    (h : ∀ v : Above E p, Cross v.val p d (K v)) (x y : Gal(F/ℚ) → ℝ) :
    placeAvg E p (fun v => mixed (K v) (basePull F E M x) (basePull F E M y)) /
        (M - 1 : ℝ) =
      Real.log p * placeAvg F p (fun q => frobPair (chosenFrob F p q) d x y) := by
  rw [placeAvg_div, ← placeAvg_mul, ← avg_over_places F E p M hd]
  apply congrArg (placeAvg E p)
  funext v
  exact base_read F E M p v.val hd hu (chosenFrob_spec F p (below F E p v)) (h v) x y

end Tower

end Goldbach.Cyclotomic
end
end FileCycPlaces

section FileCycClass
/-!
SPDX-License-Identifier: Apache-2.0

# 从实际素位读数到 Frobenius 共轭类平均

同一底域素位上的 Frobenius 唯一。改变底域素位时只得到共轭，
故对任意两列权保留整个共轭平均。
-/
noncomputable section

open NumberField Module
open scoped Classical Pointwise
open Goldbach.Arithmetic.Contact

namespace Goldbach.Cyclotomic

def classPair {F : Type} [Field F] [NumberField F] (τ : Gal(F/ℚ)) (d : ℕ)
    (x y : Gal(F/ℚ) → ℝ) : ℝ :=
  (∑ σ : Gal(F/ℚ), frobPair (σ * τ * σ⁻¹) d x y) / (Fintype.card Gal(F/ℚ) : ℝ)

section Base

variable (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (p : ℕ) [Fact p.Prime]

omit [IsGalois ℚ F] in
theorem placeAvg_sum {I : Type} [Fintype I] (f : I → Above F p → ℝ) :
    placeAvg F p (fun q => ∑ i, f i q) = ∑ i, placeAvg F p (f i) := by
  simp only [placeAvg, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]

omit [Fact p.Prime] in
theorem localDegree_eq (q q' : Above F p) : localDegree F p q = localDegree F p q' := by
  unfold localDegree
  rw [Ideal.ramificationIdx_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)}) q.val q'.val Gal(F/ℚ),
    Ideal.inertiaDeg_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)}) q.val q'.val Gal(F/ℚ)]

/-- 在理想上作用后再取子类型，使之与 IsArithFrobAt.conj 的作用一致。 -/
def movePrime (σ : Gal(F/ℚ)) : Equiv.Perm (Above F p) where
  toFun q := Ideal.primesOver.mk (Ideal.span {(p : ℤ)}) (σ • q.val)
  invFun q := Ideal.primesOver.mk (Ideal.span {(p : ℤ)}) (σ⁻¹ • q.val)
  left_inv q := Subtype.ext (inv_smul_smul σ q.val)
  right_inv q := Subtype.ext (smul_inv_smul σ q.val)

omit [Fact p.Prime] [IsGalois ℚ F] in
theorem movePrime_mul (σ ρ : Gal(F/ℚ)) (q : Above F p) :
    movePrime F p (σ * ρ) q = movePrime F p σ (movePrime F p ρ q) :=
  Subtype.ext (mul_smul σ ρ q.val)

theorem placeAvg_smul (σ : Gal(F/ℚ)) (f : Above F p → ℝ) :
    placeAvg F p (fun q => f (movePrime F p σ q)) = placeAvg F p f := by
  unfold placeAvg
  rw [← Equiv.sum_comp (movePrime F p σ)
    (fun q => (localDegree F p q : ℝ) * f q)]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  exact congrArg (fun n : ℕ => (n : ℝ) * f (movePrime F p σ q)) (localDegree_eq F p q (movePrime F p σ q))

theorem orbit_placeAvg (q : Above F p) (f : Above F p → ℝ) :
    placeAvg F p f =
      (∑ σ : Gal(F/ℚ), f (movePrime F p σ q)) / (Fintype.card Gal(F/ℚ) : ℝ) := by
  let a (v : Above F p) := ∑ σ : Gal(F/ℚ), f (movePrime F p σ v)
  have he (v : Above F p) : a v = a q := by
    obtain ⟨ρ, hρ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
      (Ideal.span {(p : ℤ)}) q.val v.val Gal(F/ℚ)
    have hv : movePrime F p ρ q = v := Subtype.ext hρ
    rw [← hv]
    unfold a
    simp_rw [← movePrime_mul F p]
    exact Equiv.sum_comp (Equiv.mulRight ρ) (fun σ => f (movePrime F p σ q))
  have ht : placeAvg F p a = (Fintype.card Gal(F/ℚ) : ℝ) * placeAvg F p f := by
    unfold a
    rw [placeAvg_sum F p (fun σ : Gal(F/ℚ) => fun v => f (movePrime F p σ v))]
    simp only [placeAvg_smul F p, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [funext he, placeAvg_const] at ht
  change _ = a q / _
  rw [ht, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

theorem frob_conjugate (hu : ¬ (p : ℤ) ∣ discr F) (q : Above F p) (σ : Gal(F/ℚ)) :
    chosenFrob F p (movePrime F p σ q) = σ * chosenFrob F p q * σ⁻¹ :=
  chosenFrob_eq F p hu _ ((chosenFrob_spec F p q).conj σ)

theorem avg_class (hu : ¬ (p : ℤ) ∣ discr F) (q : Above F p)
    {τ : Gal(F/ℚ)} (ht : IsArithFrobAt ℤ τ q.val) (d : ℕ) (x y : Gal(F/ℚ) → ℝ) :
    placeAvg F p (fun v => frobPair (chosenFrob F p v) d x y) = classPair τ d x y := by
  rw [orbit_placeAvg F p q, classPair]
  simp only [frob_conjugate F p hu, chosenFrob_eq F p hu q ht]

theorem class_independent (hu : ¬ (p : ℤ) ∣ discr F) (q q' : Above F p)
    {τ σ : Gal(F/ℚ)} (ht : IsArithFrobAt ℤ τ q.val) (hs : IsArithFrobAt ℤ σ q'.val)
    (d : ℕ) (x y : Gal(F/ℚ) → ℝ) : classPair τ d x y = classPair σ d x y :=
  (avg_class F p hu q ht d x y).symm.trans (avg_class F p hu q' hs d x y)

end Base

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois ℚ F]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (p : ℕ) [Fact p.Prime] (hd : ¬ (M : ℤ) ∣ discr F)

include hd in
theorem class_read (hu : ¬ (p : ℤ) ∣ discr F) (q : Above F p)
    {τ : Gal(F/ℚ)} (ht : IsArithFrobAt ℤ τ q.val) {d : ℕ}
    {K : Above E p → Gal(E/ℚ) → Gal(E/ℚ) → ℝ}
    (h : ∀ v : Above E p, Cross v.val p d (K v)) (x y : Gal(F/ℚ) → ℝ) :
    placeAvg E p (fun v => mixed (K v) (basePull F E M x) (basePull F E M y)) /
        (M - 1 : ℝ) = Real.log p * classPair τ d x y := by
  rw [weighted_read F E p M hd hu h, avg_class F p hu q ht]

include hd in
theorem large_read (hp : (discr F).natAbs < p) (q : Above F p)
    {τ : Gal(F/ℚ)} (ht : IsArithFrobAt ℤ τ q.val) {d : ℕ}
    {K : Above E p → Gal(E/ℚ) → Gal(E/ℚ) → ℝ}
    (h : ∀ v : Above E p, Cross v.val p d (K v)) (x y : Gal(F/ℚ) → ℝ) :
    placeAvg E p (fun v => mixed (K v) (basePull F E M x) (basePull F E M y)) /
        (M - 1 : ℝ) = Real.log p * classPair τ d x y :=
  class_read F E M p hd (unramified_of_large F hp) q ht h x y

end Goldbach.Cyclotomic
end
end FileCycClass
