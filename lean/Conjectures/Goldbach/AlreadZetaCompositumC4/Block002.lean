import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Order.Lattice
import Mathlib.Tactic.Abel
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import Conjectures.Erdos.Oai14Beal.JetBoundsPart02
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Finset.Lattice.Prod

section FileGBOrder
/-!
# 逐层取小取大的整数消元

同一个坐标变换用于所有频率。每处单独选择较大的阶数来自哪一行。
读数在取和时不增长，且可从高阶下降到低阶。
剩余项在已知坐标构成的加法子群内。每步只用加法和取负。
-/

namespace Goldbach.Arithmetic.Layers

variable {A Y : Type*} [AddCommGroup A] [SemilatticeSup Y] [OrderBot Y]

/-- q 是阶数，x 是实际消元行，y 是辅助坐标。 -/
structure Row (A : Type*) where
  q : ℕ
  x : A
  y : A

namespace Row

def small (a b : Row A) : Row A := ⟨min a.q b.q, a.x+b.x, a.y+b.y⟩

def large (a b : Row A) : Row A :=
  ⟨max a.q b.q, if b.q < a.q then -a.x else b.x, b.y⟩

def basis (A : Type*) [AddCommGroup A] : A × A ≃+ A × A where
  toFun p := (p.1+p.2, p.2)
  invFun p := (p.1-p.2, p.2)
  left_inv p := Prod.ext (add_sub_cancel_right ..) rfl
  right_inv p := Prod.ext (sub_add_cancel ..) rfl
  map_add' p q := Prod.ext (add_add_add_comm ..) rfl

theorem basis_apply (a b : Row A) :
    basis A (a.y,b.y) = ((small a b).y, (large a b).y) := rfl

theorem small_ok {H : AddSubgroup A} {a b : Row A} (ha : a.x-a.y ∈ H) (hb : b.x-b.y ∈ H) :
    (small a b).x - (small a b).y ∈ H := by
  change a.x+b.x-(a.y+b.y) ∈ H
  rw [show a.x+b.x-(a.y+b.y) = a.x-a.y+(b.x-b.y) by abel]
  exact H.add_mem ha hb

theorem large_ok {H : AddSubgroup A} {a b : Row A} (ha : a.x-a.y ∈ H) (hb : b.x-b.y ∈ H)
    (hs : (small a b).y ∈ H) : (large a b).x - (large a b).y ∈ H := by
  change (if b.q < a.q then -a.x else b.x) - b.y ∈ H
  split
  · rw [show -a.x-b.y = -(a.x-a.y) - (a.y+b.y) by abel]
    exact H.sub_mem (H.neg_mem ha) hs
  · exact hb

theorem recover {H : AddSubgroup A} {a b : Row A}
    (hs : (small a b).y ∈ H) (hl : (large a b).y ∈ H) : a.y ∈ H ∧ b.y ∈ H := by
  refine ⟨?_,hl⟩
  simpa only [small, large, add_sub_cancel_right] using H.sub_mem hs hl

end Row

/-- 不论末主元的先后如何，每一行的修正项都来自最初已知量和更早坐标。 -/
def Tri : List (Row A) → AddSubgroup A → Prop
  | [], _ => True
  | a::l, S => a.x-a.y ∈ S ∧ ∀ H : AddSubgroup A, S ≤ H → a.y ∈ H → Tri l H

def Known (l : List (Row A)) (S : AddSubgroup A) : Prop := ∀ a ∈ l, a.y ∈ S

variable {S H : AddSubgroup A} {l r : List (Row A)}

theorem Known.mono (h : Known l S) (hS : S ≤ H) : Known l H :=
  fun a ha => hS (h a ha)

theorem Tri.mono (h : Tri l S) (hS : S ≤ H) : Tri l H := by
  cases l with
  | nil => trivial
  | cons a l =>
    exact ⟨hS h.1, fun J hJ => h.2 J (hS.trans hJ)⟩

theorem Tri.tail (h : Tri (l++r) S) (hS : S ≤ H) (hL : Known l H) : Tri r H := by
  induction l generalizing S with
  | nil => exact h.mono hS
  | cons a l ih =>
    exact ih (h.2 H hS (hL a (List.mem_cons_self ..))) le_rfl
      (fun b hb => hL b (List.mem_cons_of_mem _ hb))

theorem Tri.first (h : Tri (l++r) S) : Tri l S := by
  induction l generalizing S with
  | nil => trivial
  | cons a l ih => exact ⟨h.1, fun J hJ ha => ih (h.2 J hJ ha)⟩

theorem Tri.join (h : Tri l S)
    (hr : ∀ H : AddSubgroup A, S ≤ H → Known l H → Tri r H) : Tri (l++r) S := by
  induction l generalizing S with
  | nil => exact hr S le_rfl (by simp [Known])
  | cons a l ih =>
    refine ⟨h.1, fun J hJ ha => ih (h.2 J hJ ha) ?_⟩
    intro B hB hb
    apply hr B (hJ.trans hB)
    intro c hc
    rcases List.mem_cons.mp hc with he | he
    · exact he.symm ▸ hB ha
    · exact hb c he

structure Branch (A : Type*) where
  early : List (Row A)
  live : Row A
  late : List (Row A)

namespace Branch
variable (a b : Branch A)

def rows : List (Row A) := a.early ++ (a.live :: a.late)

def mergeMin : Branch A :=
  ⟨a.early ++ b.early, Row.small a.live b.live,
    Row.large a.live b.live :: (a.late ++ b.late)⟩

def mergeMax : Branch A :=
  ⟨a.early ++ b.early ++ [Row.small a.live b.live], Row.large a.live b.live,
    a.late ++ b.late⟩

theorem sameRows : (mergeMax a b).rows = (mergeMin a b).rows := by
  simp [rows, mergeMin, mergeMax]

theorem mergeMin_tri (ha : Tri a.rows S) (hb : Tri b.rows S) :
    Tri (mergeMin a b).rows S := by
  unfold rows at ha hb
  change Tri ((a.early ++ b.early) ++ _) S
  rw [List.append_assoc]
  refine ha.first.join fun H hH ha' => (hb.first.mono hH).join fun J hJ hb' => ?_
  have h₁ := ha.tail (hH.trans hJ) (ha'.mono hJ)
  have h₂ := hb.tail (hH.trans hJ) hb'
  refine ⟨Row.small_ok h₁.1 h₂.1, fun K hK hs =>
    ⟨Row.large_ok (hK h₁.1) (hK h₂.1) hs, fun D hD hl => ?_⟩⟩
  have h := Row.recover (hD hs) hl
  exact (h₁.2 D (hK.trans hD) h.1).join fun R hR _ =>
    h₂.2 R (hK.trans (hD.trans hR)) (hR h.2)

theorem mergeMax_tri (ha : Tri a.rows S) (hb : Tri b.rows S) :
    Tri (mergeMax a b).rows S := by rw [sameRows]; exact mergeMin_tri a b ha hb

/-- 辅助坐标的顺序独立于各槽的阶数，连选用哪个原行也不需要指定。 -/
def coordinates : List A × A × List A := (a.early.map Row.y, a.live.y, a.late.map Row.y)

theorem coordinates_min {a b c d : Branch A}
    (hac : a.coordinates = c.coordinates) (hbd : b.coordinates = d.coordinates) :
    (mergeMin a b).coordinates = (mergeMin c d).coordinates := by
  simp only [coordinates, Prod.mk.injEq] at hac hbd
  simp only [coordinates, mergeMin, Row.small, Row.large, List.map_append, List.map_cons,
    hac.1, hac.2.1, hac.2.2, hbd.1, hbd.2.1, hbd.2.2]

theorem coordinates_max {a b c d : Branch A}
    (hac : a.coordinates = c.coordinates) (hbd : b.coordinates = d.coordinates) :
    (mergeMax a b).coordinates = (mergeMax c d).coordinates := by
  simp only [coordinates, Prod.mk.injEq] at hac hbd
  simp only [coordinates, mergeMax, Row.small, Row.large, List.map_append, List.map_cons,
    hac.1, hac.2.1, hac.2.2, hbd.1, hbd.2.1, hbd.2.2]

/-- 各层个数、阶数和与平方和都通过这同一恒等式。 -/
def weight {M : Type*} [AddCommMonoid M] (f : ℕ → M) : M :=
  (a.rows.map (fun r => f r.q)).sum

theorem weight_min {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    (mergeMin a b).weight f = a.weight f + b.weight f := by
  simp only [weight, rows, mergeMin, Row.small, Row.large, List.map_append, List.map_cons,
    List.sum_append, List.sum_cons]
  cases le_total a.live.q b.live.q with
  | inl h => rw [min_eq_left h, max_eq_right h]; ac_rfl
  | inr h => rw [min_eq_right h, max_eq_left h]; ac_rfl

theorem weight_max {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    (mergeMax a b).weight f = a.weight f + b.weight f := by
  simpa only [weight, sameRows] using weight_min a b f

end Branch

structure Reader (A Y : Type*) [AddCommGroup A] [SemilatticeSup Y] [OrderBot Y] where
  get : ℕ → A → Y
  lower : ∀ {i j : ℕ}, i ≤ j → ∀ x, get i x ≤ get j x
  add : ∀ n x y, get n (x+y) ≤ get n x ⊔ get n y
  neg : ∀ n x, get n (-x) = get n x

namespace Reader
variable (R : Reader A Y)

def read (a : Row A) : Y := R.get a.q a.x

def gather : List (Row A) → Y
  | [] => ⊥
  | a::l => R.read a ⊔ gather l

theorem gather_append (l r : List (Row A)) :
    R.gather (l++r) = R.gather l ⊔ R.gather r := by
  induction l with
  | nil => simp [gather]
  | cons a l ih => rw [List.cons_append, gather, gather, ih, sup_assoc]

theorem compare_rows (a b : Row A) :
    R.read (Row.small a b) ⊔ R.read (Row.large a b) = R.read a ⊔ R.read b := by
  unfold read Row.small Row.large
  by_cases h : b.q < a.q
  · simp only [h, ite_true, min_eq_right h.le, max_eq_left h.le, R.neg]
    refine le_antisymm (sup_le ((R.add ..).trans
      (sup_le_sup_right (R.lower h.le _) _)) le_sup_left) (sup_le le_sup_right ?_)
    have he : R.get b.q b.x = R.get b.q (a.x+b.x + -a.x) := by
      rw [show a.x+b.x + -a.x = b.x by abel]
    rw [he]
    refine (R.add ..).trans (sup_le_sup_left ?_ _)
    rw [R.neg]
    exact R.lower h.le _
  · have hh := le_of_not_gt h
    simp only [h, ite_false, min_eq_left hh, max_eq_right hh]
    refine le_antisymm (sup_le ((R.add ..).trans
      (sup_le_sup_left (R.lower hh _) _)) le_sup_right) (sup_le ?_ le_sup_right)
    have he : R.get a.q a.x = R.get a.q (a.x+b.x + -b.x) := by
      rw [show a.x+b.x + -b.x = a.x by abel]
    rw [he]
    refine (R.add ..).trans (sup_le_sup_left ?_ _)
    rw [R.neg]
    exact R.lower hh _

theorem mergeMin (a b : Branch A) :
    R.gather (a.mergeMin b).rows = R.gather a.rows ⊔ R.gather b.rows := by
  unfold Branch.rows Branch.mergeMin
  simp only [gather_append, gather]
  rw [← sup_assoc (R.read _) (R.read _), R.compare_rows]
  ac_rfl

theorem mergeMax (a b : Branch A) :
    R.gather (a.mergeMax b).rows = R.gather a.rows ⊔ R.gather b.rows := by
  rw [Branch.sameRows, R.mergeMin]

end Reader
end Goldbach.Arithmetic.Layers
end FileGBOrder

section FileTriangleCRT
/-!
# 多个主理想的有损插值

取定一个分量 x。对每个别的分量 y 给定 c = a x + b y。
若所有 c 都整除同一个 d，乘积只需要额外乘一次 d 的适当幂，
而不必把每个因子都提高同样的次数。证明在任意交换环中有效。
-/

namespace Goldbach.Interpolation
variable {R ι : Type*} [CommRing R]

def Pair (x y c : R) : Prop := ∃ a b : R, c = a*x + b*y

theorem pair_iff {x y c : R} :
    Pair x y c ↔ c ∈ Ideal.span ({x,y} : Set R) := by
  rw [Ideal.mem_span_pair]
  exact ⟨fun ⟨a,b,h⟩ => ⟨a,b,h.symm⟩, fun ⟨a,b,h⟩ => ⟨a,b,h.symm⟩⟩

/-- 第 n 个余式可用 d 的 n 次幂清除全部分母。 -/
def Series (x d C B : R) : Prop :=
  ∀ n : ℕ, Pair (x^(n+1)) B (d^n*C)

def Extend (x d c y : R) : Prop :=
  ∀ C B, Series x d C B → Series x d (c*C) (y*B)

variable {x y d c : R}

theorem one_series (x d : R) : Series x d 1 1 := by
  intro n
  exact ⟨0,d^n,by simp⟩

theorem stay (x d : R) : Extend x d 1 1 := by
  intro C B h
  simpa only [one_mul] using h

theorem joint {w z : R} (hc : Extend x d c y) (hw : Extend x d w z) :
    Extend x d (c*w) (y*z) := by
  intro C B h
  rw [mul_assoc, mul_assoc y]
  exact hc _ _ (hw C B h)

/-- 消去一次因子的关键递推，不要求 c 或 d 为正则元。 -/
theorem step (h : Pair x y c) (hd : c ∣ d) : Extend x d c y := by
  obtain ⟨a,b,he⟩ := h
  obtain ⟨z,hz⟩ := hd
  intro C B hC n
  induction n with
  | zero =>
    obtain ⟨u,v,h0⟩ := hC 0
    simp only [pow_zero, one_mul, zero_add, pow_one] at h0 ⊢
    refine ⟨a*C+b*y*u,b*v,?_⟩
    calc
      c*C = a*C*x + b*y*C := by rw [he]; ring
      _ = a*C*x + b*y*(u*x+v*B) := by rw [← h0]
      _ = _ := by ring
  | succ n ih =>
    obtain ⟨u,v,hu⟩ := hC (n+1)
    obtain ⟨r,s,hr⟩ := ih
    have aux : d^(n+1)*(c*C) =
        b*y*(d^(n+1)*C) + x*a*z*(d^n*(c*C)) := by
      rw [pow_succ, hz, he]
      ring
    refine ⟨b*y*u + a*z*r, b*v + x*a*z*s,?_⟩
    rw [aux,hu,hr,pow_succ x (n+1)]
    ring

theorem repeat_step (h : Extend x d c y) (q : ℕ) :
    Extend x d (c^q) (y^q) := by
  induction q with
  | zero => simpa only [pow_zero] using stay x d
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact joint ih h

theorem accumulate (s : Finset ι) (c y : ι → R)
    (h : ∀ j ∈ s, Extend x d (c j) (y j)) :
    Extend x d (∏ j ∈ s, c j) (∏ j ∈ s, y j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.prod_empty]
    exact stay x d
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj,Finset.prod_insert hj]
    exact joint (h j (Finset.mem_insert_self ..)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- 所有接触元共用一个最大深度。额外代价只出现一次。 -/
theorem shared (s : Finset ι) (c y : ι → R) (q : ι → ℕ)
    {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ j ∈ s, Pair x (y j) (c j)) (hd : ∀ j ∈ s, c j ∣ d) :
    Pair (x^m) (∏ j ∈ s, (y j)^(q j))
      (d^(m-1) * ∏ j ∈ s, (c j)^(q j)) := by
  have he := accumulate (x := x) (d := d) s (fun j => (c j)^(q j)) (fun j => (y j)^(q j))
    (fun j hj => repeat_step (step (h j hj) (hd j hj)) (q j))
  have hz := he 1 1 (one_series x d) (m-1)
  simpa only [mul_one, Nat.sub_add_cancel hm] using hz

theorem pair_pow {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (h : Pair x y c) :
    Pair (x^m) (y^n) (c^(m+n-1)) := by
  have he := repeat_step (step h (dvd_refl c)) n 1 1 (one_series x c) (m-1)
  rw [show m+n-1 = m-1+n by omega, pow_add]
  simpa only [mul_one, Nat.sub_add_cancel hm] using he

theorem pair_mul {w z : R} (h : Pair x y c) (g : Pair x z w) :
    Pair x (y*z) (c*w) := by
  obtain ⟨a,b,ha⟩ := h
  obtain ⟨u,v,hu⟩ := g
  refine ⟨a*w + b*y*u,b*v,?_⟩
  rw [ha,hu]
  ring

theorem separate (s : Finset ι) (c y : ι → R) (q : ι → ℕ)
    {m : ℕ} (hm : 1 ≤ m) (h : ∀ j ∈ s, Pair x (y j) (c j)) :
    Pair (x^m) (∏ j ∈ s, (y j)^(q j)) (∏ j ∈ s, (c j)^(m+q j-1)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.prod_empty]
    exact ⟨0,1,by simp⟩
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj,Finset.prod_insert hj]
    exact pair_mul (pair_pow hm _ (h j (Finset.mem_insert_self ..)))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

variable [DecidableEq ι]

/-- 每个分量分别给出消去其他分量的系数，然后一次加总。 -/
theorem glue (s : Finset ι) (X M z : ι → R)
    (h : ∀ i ∈ s, Pair (X i) (∏ j ∈ s.erase i, X j) (M i)) :
    ∃ y : R, ∀ i ∈ s, X i ∣ y-M i*z i := by
  classical
  have lift (i : ι) : ∃ u : R, i ∈ s →
      (∏ j ∈ s.erase i, X j) ∣ u ∧ X i ∣ u-M i*z i := by
    by_cases hi : i ∈ s
    · obtain ⟨a,b,he⟩ := h i hi
      refine ⟨(∏ j ∈ s.erase i, X j)*(b*z i),fun _ => ⟨⟨_,rfl⟩,?_⟩⟩
      refine ⟨-(a*z i),?_⟩
      rw [he]
      ring
    · exact ⟨0,fun h' => (hi h').elim⟩
  choose u hu using lift
  refine ⟨∑ i ∈ s, u i,fun i hi => ?_⟩
  rw [← Finset.sum_erase_add _ _ hi, add_sub_assoc]
  refine dvd_add (Finset.dvd_sum ?_) (hu i hi).2
  intro j hj
  obtain ⟨hji,hj'⟩ := Finset.mem_erase.mp hj
  exact (Finset.dvd_prod_of_mem X (Finset.mem_erase.mpr ⟨Ne.symm hji,hi⟩)).trans (hu j hj').1

theorem target (s : Finset ι) (X M : ι → R)
    (h : ∀ i ∈ s, Pair (X i) (∏ j ∈ s.erase i, X j) (M i))
    (u : ι → R) (hu : ∀ i ∈ s, M i ∣ u i) :
    ∃ y : R, ∀ i ∈ s, X i ∣ y-u i := by
  classical
  have lift (i : ι) : ∃ z : R, i ∈ s → u i = M i*z := by
    by_cases hi : i ∈ s
    · obtain ⟨z,hz⟩ := hu i hi
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun h' => (hi h').elim⟩
  choose z hz using lift
  obtain ⟨y,hy⟩ := glue s X M z h
  exact ⟨y,fun i hi => by rw [hz i hi]; exact hy i hi⟩

def factor (s : Finset ι) (q : ι → ℕ) (c : ι → ι → R) (d : ι → R) (i : ι) :=
  (d i)^(q i-1) * ∏ j ∈ s.erase i, (c i j)^(q j)

theorem interpolate (s : Finset ι) (x : ι → R) (q : ι → ℕ)
    (c : ι → ι → R) (d z : ι → R) (hq : ∀ i ∈ s, 1 ≤ q i)
    (h : ∀ i ∈ s, ∀ j ∈ s.erase i, c i j ∈ Ideal.span ({x i,x j} : Set R))
    (hd : ∀ i ∈ s, ∀ j ∈ s.erase i, c i j ∣ d i) :
    ∃ y : R, ∀ i ∈ s, (x i)^(q i) ∣ y-factor s q c d i*z i :=
  glue s (fun i => (x i)^(q i)) (factor s q c d) z
    (fun i hi => shared (s.erase i) (c i) x q (hq i hi) (fun j hj => pair_iff.mpr (h i hi j hj)) (hd i hi))

theorem interpolate_separate (s : Finset ι) (x : ι → R) (q : ι → ℕ)
    (c : ι → ι → R) (z : ι → R) (hq : ∀ i ∈ s, 1 ≤ q i)
    (h : ∀ i ∈ s, ∀ j ∈ s.erase i, c i j ∈ Ideal.span ({x i,x j} : Set R)) :
    ∃ y : R, ∀ i ∈ s, (x i)^(q i) ∣
      y-(∏ j ∈ s.erase i, (c i j)^(q i+q j-1))*z i :=
  glue s (fun i => (x i)^(q i)) (fun i => ∏ j ∈ s.erase i, (c i j)^(q i+q j-1)) z
    (fun i hi => separate (s.erase i) (c i) x q (hq i hi) (fun j hj => pair_iff.mpr (h i hi j hj)))

end Goldbach.Interpolation
end FileTriangleCRT

section FileGBCapacity
/-!
# 多个不同阶数的主理想及其联合容量

背景是带有模性容量的格、交换环作用、各槽的一阶费用和系数的局部求值。
无须预设多槽的容量公式。每个槽可以取自己的阶数。
用一次共同代表和二项式把饱和深度降低到最大阶数的一次量。
-/

noncomputable section
namespace Goldbach.Arithmetic

open Finset

/-- X 表示同一个频段上可能的高度函数。Y 是读数的格。
    各个关系均只涉及单个槽或格与系数作用的一般运算。 -/
structure JetData (α R V X Y : Type*) [CommRing R] [Field V] [Lattice Y] [OrderBot Y] where
  valid : α → Prop
  η : α → R
  ev : α → R →+* V
  w : α → R → ℝ
  eval_weight : ∀ i a c, ev i a = ev i c → w i a = w i c
  origin : ∀ i, ev i (η i) = 0
  w0 : ∀ i a, 0 ≤ w i a
  wadd : ∀ i a c, ev i a ≠ 0 → ev i c ≠ 0 → w i (a*c) = w i a + w i c
  wpow : ∀ i z (n : ℕ), w i (z^n) = n * w i z
  mark : R → Prop
  marked : ∀ z, mark z → ∀ i, ev i z ≠ 0
  powers : ∀ z, mark z → ∀ n : ℕ, mark (z^n)
  lift : ∀ S : Finset α, ∀ a, (∀ i ∈ S, ev i a ≠ 0) →
    ∃ z c, mark z ∧ (∀ i, w i z = ∑ j ∈ S, w j a) ∧ (∏ j ∈ S, η j) ∣ z-a*c
  width : ℝ
  area : X → ℝ
  tilt : X → ℝ → X
  high : X → ℝ → Prop
  lower : ∀ g t v, high g t → v ≤ t → high g v
  reduce : ∀ g t v, high g (v+t) → 0 ≤ t → high (tilt g t) v
  cut_le : ∀ g h t, high g h → 0 ≤ t → area g - area (tilt g t) ≤ t * width
  cut_eq : ∀ g t, high g t → 0 ≤ t → area g - area (tilt g t) = t * width
  cap : Y → ℝ
  cap0 : cap ⊥ = 0
  mono : Monotone cap
  modular : ∀ x y, cap (x ⊔ y) + cap (x ⊓ y) = cap x + cap y
  star : R → Y → Y
  kernel : R → Y → Y
  star_bot : ∀ a, star a ⊥ = ⊥
  star_sup : ∀ a x y, star a (x ⊔ y) = star a x ⊔ star a y
  star_mul : ∀ a c y, star (a*c) y = star c (star a y)
  star_eq : ∀ a c y, star (a-c) y = ⊥ → star a y = star c y
  ker_spec : ∀ a x y, x ≤ kernel a y ↔ x ≤ y ∧ star a x = ⊥
  split : ∀ a x, cap (star a x) + cap (kernel a x) = cap x
  ambient : X → Y
  jet : α → ℕ → X → Y
  limit : ℕ
  first : ∀ i, valid i → ∀ g, cap (jet i 1 g) = area g
  start : ∀ i, valid i → ∀ g, jet i 0 g = ⊥
  step : ∀ i, valid i → ∀ j, j+1 ≤ limit → ∀ g, star (η i) (jet i (j+1) g) = jet i j g
  eq_ker : ∀ i, valid i → ∀ j, j ≤ limit → ∀ g, jet i j g = kernel (η i ^ j) (ambient g)
  shrink : ∀ i j g a, star a (jet i j g) ≤ jet i j g
  scalar : ∀ i, valid i → ∀ a, ev i a ≠ 0 → ∀ g,
    star a (jet i 1 g) = jet i 1 (tilt g (w i a))
  move : ∀ i j g z, mark z → star z (jet i j g) = jet i j (tilt g (w i z))

namespace JetData
variable {α R V X Y : Type*} [CommRing R] [Field V] [Lattice Y] [OrderBot Y]
variable (F : JetData α R V X Y)
variable {a c : R} {x y : Y} {j : ℕ} {i : α} {g : X} {S : Finset α}

theorem ker_lower (a : R) (y : Y) : F.kernel a y ≤ y :=
  ((F.ker_spec a _ y).mp le_rfl).1

theorem kill_key (a : R) (y : Y) : F.star a (F.kernel a y) = ⊥ :=
  ((F.ker_spec a _ y).mp le_rfl).2

theorem ker_between (hl : F.kernel a y ≤ x) (hu : x ≤ y) :
    F.kernel a x = F.kernel a y := by
  apply le_antisymm
  · exact (F.ker_spec ..).mpr ⟨(F.ker_lower a x).trans hu, F.kill_key ..⟩
  · exact (F.ker_spec ..).mpr ⟨hl, F.kill_key ..⟩

theorem apply_mono (a : R) (h : x ≤ y) : F.star a x ≤ F.star a y := by
  rw [← sup_eq_right, ← F.star_sup, sup_eq_right.mpr h]

theorem apply_swap (a c : R) (y : Y) :
    F.star a (F.star c y) = F.star c (F.star a y) := by
  rw [← F.star_mul, mul_comm, F.star_mul]

theorem apply_dvd (h : F.star a y = ⊥) (hd : a ∣ c) : F.star c y = ⊥ := by
  obtain ⟨r, rfl⟩ := hd
  rw [F.star_mul, h, F.star_bot]

theorem jet_inside (hi : F.valid i) (hj : j ≤ F.limit) (g : X) :
    F.jet i j g ≤ F.ambient g := by
  rw [F.eq_ker i hi j hj]
  exact F.ker_lower _ _

theorem kill (hi : F.valid i) (hj : j ≤ F.limit) (g : X) :
    F.star (F.η i ^ j) (F.jet i j g) = ⊥ := by
  rw [F.eq_ker i hi j hj, F.kill_key]

theorem jet_congr (hi : F.valid i) (hj : j ≤ F.limit) (hd : F.η i ^ j ∣ a-c)
    (g : X) : F.star a (F.jet i j g) = F.star c (F.jet i j g) :=
  F.star_eq _ _ _ (F.apply_dvd (F.kill hi hj g) hd)

theorem jet_le (hi : F.valid i) {k : ℕ} (hj : j ≤ k) (hk : k ≤ F.limit) (g : X) :
    F.jet i j g ≤ F.jet i k g := by
  rw [F.eq_ker i hi k hk]
  exact (F.ker_spec ..).mpr ⟨F.jet_inside hi (hj.trans hk) g,
    F.apply_dvd (F.kill hi (hj.trans hk) g) (pow_dvd_pow _ hj)⟩

theorem jet_one (hi : F.valid i) (hm : 1 ≤ F.limit) (g : X) :
    F.jet i 1 g = F.kernel (F.η i) (F.ambient g) := by
  rw [F.eq_ker i hi 1 hm, pow_one]

theorem cap_jet (hi : F.valid i) (hj : j ≤ F.limit) (g : X) :
    F.cap (F.jet i j g) = j * F.area g := by
  induction j with
  | zero => rw [F.start i hi, F.cap0, Nat.cast_zero, zero_mul]
  | succ j ih =>
    have hh := F.jet_le hi (show 1 ≤ j+1 by omega) hj g
    have hm : 1 ≤ F.limit := by omega
    rw [F.jet_one hi hm] at hh
    rw [← F.split (F.η i) (F.jet i (j+1) g), F.step i hi j hj,
      F.ker_between hh (F.jet_inside hi hj g), ← F.jet_one hi hm,
      F.first i hi, ih (by omega), Nat.cast_succ, add_mul, one_mul]

theorem cap_multiplier (hi : F.valid i) (hj : j ≤ F.limit) (ha : F.ev i a ≠ 0) (g : X) :
    j * F.area (F.tilt g (F.w i a)) ≤ F.cap (F.star a (F.jet i j g)) := by
  induction j with
  | zero => rw [F.start i hi, F.star_bot, F.cap0, Nat.cast_zero, zero_mul]
  | succ j ih =>
    have hm : 1 ≤ F.limit := by omega
    have hk : F.star a (F.jet i 1 g) ≤ F.kernel (F.η i) (F.star a (F.jet i (j+1) g)) := by
      refine (F.ker_spec ..).mpr ⟨F.apply_mono a (F.jet_le hi (by omega) hj g), ?_⟩
      rw [F.apply_swap, F.jet_one hi hm, F.kill_key, F.star_bot]
    have hh := F.mono hk
    rw [F.scalar i hi a ha, F.first i hi] at hh
    rw [Nat.cast_succ, add_mul, one_mul,
      ← F.split (F.η i) (F.star a (F.jet i (j+1) g)), F.apply_swap (F.η i) a,
      F.step i hi j hj]
    exact add_le_add (ih (by omega)) hh

/-- 先取最外层，余下层数整体下移一次。 -/
theorem split_range {β : Type*} [SemilatticeSup β] [OrderBot β] (f : ℕ → β) (n : ℕ) :
    (Finset.range (n+1)).sup f =
      f 0 ⊔ (Finset.range n).sup (fun i => f (i+1)) := by
  apply le_antisymm
  · refine Finset.sup_le fun i hi => ?_
    cases i with
    | zero => exact le_sup_left
    | succ i =>
      have hh : i ∈ Finset.range n := Finset.mem_range.mpr
        (Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hi))
      exact le_sup_of_le_right (Finset.le_sup (f := fun i => f (i+1)) hh)
  · refine sup_le (Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega))) ?_
    refine Finset.sup_le fun i hi => Finset.le_sup (f := f) (Finset.mem_range.mpr ?_)
    exact Nat.succ_lt_succ (Finset.mem_range.mp hi)

theorem apply_max {β : Type*} (a : R) (s : Finset β) (f : β → Y) :
    F.star a (s.sup f) = s.sup (fun i => F.star a (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [F.star_bot]
  | insert i s hi ih => rw [Finset.sup_insert, F.star_sup, ih, Finset.sup_insert]

theorem cap_layers (hi : F.valid i) (hj : j ≤ F.limit)
    (f : ℕ → X) (hf : Antitone fun k => F.ambient (f k)) :
    F.cap ((Finset.range j).sup (fun k => F.jet i (k+1) (f k))) =
      ∑ k ∈ Finset.range j, F.area (f k) := by
  induction j generalizing f with
  | zero => simp [F.cap0]
  | succ j ih =>
    let B := (Finset.range (j+1)).sup (fun k => F.jet i (k+1) (f k))
    have hm : 1 ≤ F.limit := by omega
    have hlow : F.jet i 1 (f 0) ≤ B :=
      Finset.le_sup (f := fun k => F.jet i (k+1) (f k))
        (Finset.mem_range.mpr (by omega : 0 < j+1))
    have hu : B ≤ F.ambient (f 0) := Finset.sup_le fun k hk =>
      (F.jet_inside hi (by have := Finset.mem_range.mp hk; omega : k+1 ≤ F.limit) (f k)).trans
        (hf (Nat.zero_le k))
    rw [F.jet_one hi hm] at hlow
    have he : F.star (F.η i) B =
        (Finset.range j).sup (fun k => F.jet i (k+1) (f (k+1))) := by
      dsimp only [B]
      rw [split_range, F.star_sup, F.jet_one hi hm, F.kill_key, bot_sup_eq, F.apply_max]
      exact Finset.sup_congr rfl fun k hk =>
        F.step i hi (k+1) (by have := Finset.mem_range.mp hk; omega) _
    change F.cap B = _
    rw [← F.split (F.η i) B, F.ker_between hlow hu, ← F.jet_one hi hm,
      he, F.first i hi, ih (by omega) (fun k => f (k+1))
        (fun _ _ h => hf (Nat.succ_le_succ h)),
      Finset.sum_range_succ']

def loss (a : R) (y : Y) : ℝ := F.cap y - F.cap (F.star a y)

theorem loss_as_kernel (a : R) (y : Y) : F.loss a y = F.cap (F.kernel a y) := by
  rw [loss, sub_eq_iff_eq_add', F.split]

theorem loss_mono (a : R) (h : x ≤ y) : F.loss a x ≤ F.loss a y := by
  rw [F.loss_as_kernel, F.loss_as_kernel]
  exact F.mono ((F.ker_spec ..).mpr ⟨(F.ker_lower a x).trans h, F.kill_key ..⟩)

theorem loss_mul (a c : R) (hy : F.star a y ≤ y) :
    F.loss (a*c) y ≤ F.loss a y + F.loss c y := by
  calc
    _ = F.loss a y + F.loss c (F.star a y) := by
      rw [loss, loss, loss, F.star_mul, sub_add_sub_cancel]
    _ ≤ _ := add_le_add le_rfl (F.loss_mono c hy)

theorem loss_join (a : R) (hx : F.star a x ≤ x) (hy : F.star a y ≤ y) :
    F.loss a (x ⊔ y) ≤ F.loss a x + F.loss a y := by
  have h := F.mono (inf_le_inf hx hy)
  unfold loss
  rw [F.star_sup]
  linarith only [h, F.modular x y, F.modular (F.star a x) (F.star a y)]

theorem loss_single (hi : F.valid i) (hj : j ≤ F.limit) (ha : F.ev i a ≠ 0)
    {t : ℝ} (hg : F.high g t) :
    F.loss a (F.jet i j g) ≤ F.width * (j * F.w i a) := by
  rw [loss, F.cap_jet hi hj]
  refine (sub_le_sub_left (F.cap_multiplier hi hj ha g) _).trans ?_
  rw [← mul_sub, mul_comm F.width, mul_assoc]
  exact mul_le_mul_of_nonneg_left (F.cut_le g t _ hg (F.w0 ..)) (Nat.cast_nonneg _)

def joint (S : Finset α) (q : α → ℕ) (g : X) : Y := S.sup fun i => F.jet i (q i) g

def charge (S : Finset α) (q : α → ℕ) (a : R) : ℝ :=
  ∑ i ∈ S, (q i : ℝ) * F.w i a

def mass (S : Finset α) (a : R) : ℝ := ∑ i ∈ S, F.w i a

def spanCost (S : Finset α) (m n : ℕ) (a : R) : ℝ :=
  ((m+n-1:ℕ) : ℝ) * F.mass S a

theorem span_nonneg (S : Finset α) (m n : ℕ) (a : R) :
    0 ≤ F.spanCost S m n a :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => F.w0 ..)

theorem joint_shrink (a : R) (S : Finset α) (q : α → ℕ) (g : X) :
    F.star a (F.joint S q g) ≤ F.joint S q g := by
  rw [joint, F.apply_max]
  exact Finset.sup_mono_fun fun i _ => F.shrink i (q i) g a

variable {q : α → ℕ} {m n : ℕ}

theorem joint_loss_le (hv : ∀ i ∈ S, F.valid i) (hq : ∀ i ∈ S, q i ≤ F.limit)
    (ha : ∀ i ∈ S, F.ev i a ≠ 0) {t : ℝ} (hg : F.high g t) :
    F.loss a (F.joint S q g) ≤ F.width * F.charge S q a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [joint, charge, loss, F.star_bot, F.cap0]
  | insert i S hi ih =>
    have hsub := Finset.subset_insert i S
    have hm := Finset.mem_insert_self i S
    rw [joint, Finset.sup_insert, charge, Finset.sum_insert hi, mul_add]
    exact (F.loss_join a (F.shrink i (q i) g a) (F.joint_shrink a S q g)).trans
      (add_le_add (F.loss_single (hv i hm) (hq i hm) (ha i hm) hg)
        (ih (fun j hj => hv _ (hsub hj)) (fun j hj => hq _ (hsub hj))
          (fun j hj => ha _ (hsub hj))))

/-- 对 a 的 n 次幂，同时给出所有槽上的补元。 -/
theorem complement (hv : ∀ i ∈ S, F.valid i) (hm : 1 ≤ m) (hl : m ≤ F.limit)
    (hq : ∀ i ∈ S, q i ≤ m) (ha : ∀ i ∈ S, F.ev i a ≠ 0) (n : ℕ) :
    ∃ c : R, (∀ i ∈ S, F.ev i c ≠ 0) ∧
      F.charge S q (a^n) + F.charge S q c =
        (∑ i ∈ S, (q i : ℝ)) * F.spanCost S m n a ∧
      ∀ f, F.star (a^n*c) (F.joint S q f) =
        F.joint S q (F.tilt f (F.spanCost S m n a)) := by
  obtain ⟨z,d,hz,hw,hd⟩ := F.lift S a ha
  let r := m+n-1
  let x := ∏ i ∈ S, F.η i
  have hp : Goldbach.Interpolation.Pair x a z := by
    obtain ⟨w, hw'⟩ := hd
    change z-a*d = x*w at hw'
    exact ⟨w,d,by rw [mul_comm w x, mul_comm d a, ← hw', sub_add_cancel]⟩
  obtain ⟨u,c,huc⟩ := Goldbach.Interpolation.pair_pow hm n hp
  have hx : x^m ∣ z^r-a^n*c := by
    refine ⟨u, ?_⟩
    dsimp only [r]
    rw [huc, mul_comm c, add_sub_cancel_right, mul_comm]
  have hdvd i (hi : i ∈ S) : F.η i ^ m ∣ z^r-a^n*c :=
    (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem F.η hi) m).trans hx
  have he (i) (hi : i ∈ S) : F.ev i (z^r) = F.ev i (a^n*c) := by
    obtain ⟨l,hl'⟩ := (dvd_pow_self (F.η i) (by omega : m ≠ 0)).trans (hdvd i hi)
    rw [← sub_eq_zero, ← map_sub, hl', map_mul, F.origin, zero_mul]
  have hh := F.powers z hz r
  have hc i (hi : i ∈ S) : F.ev i c ≠ 0 := by
    have hh' := F.marked _ hh i
    rw [he i hi, map_mul] at hh'
    exact right_ne_zero_of_mul hh'
  have hw' (i) : F.w i (z^r) = F.spanCost S m n a := by
    rw [F.wpow, hw]
    rfl
  refine ⟨c,hc,?_,?_⟩
  · rw [charge, charge, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have han : F.ev i (a^n) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ (ha i hi)
    rw [← mul_add, ← F.wadd i _ _ han (hc i hi), ← hw' i]
    have he' := he i hi
    exact congrArg ((q i : ℝ) * ·) (F.eval_weight i _ _ he'.symm)
  · intro f
    rw [joint, F.apply_max, joint]
    refine Finset.sup_congr rfl fun i hi => ?_
    have hdiv := (pow_dvd_pow (F.η i) (hq i hi)).trans (hdvd i hi)
    rw [← F.jet_congr (hv i hi) ((hq i hi).trans hl) hdiv, F.move i _ _ _ hh, hw']

/-- 若原有容量的缺额固定，则倍乘后的缺额同样可精确计算。 -/
theorem exact_loss (hv : ∀ i ∈ S, F.valid i) (hm : 1 ≤ m) (hl : m ≤ F.limit)
    (hq : ∀ i ∈ S, q i ≤ m) {t d : ℝ} (ht : 0 ≤ t)
    (hc : ∀ f, F.high f t → F.cap (F.joint S q f) =
      (∑ i ∈ S, (q i : ℝ)) * F.area f - d)
    (ha : ∀ i ∈ S, F.ev i a ≠ 0) (hg : F.high g (t + F.spanCost S m n a)) :
    F.loss (a^n) (F.joint S q g) = F.width * F.charge S q (a^n) := by
  obtain ⟨c, hn, he, he'⟩ := F.complement hv hm hl hq ha n
  have hd i (hi : i ∈ S) := (hq i hi).trans hl
  have hw := F.span_nonneg S m n a
  have han i (hi : i ∈ S) : F.ev i (a^n) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ (ha i hi)
  apply le_antisymm (F.joint_loss_le hv hd han hg)
  apply le_of_add_le_add_right (a := F.width * F.charge S q c)
  calc
    _ = F.loss (a^n*c) (F.joint S q g) := by
      rw [← mul_add, he, loss, he', hc _ (F.lower _ _ _ hg (le_add_of_nonneg_right hw)),
        hc _ (F.reduce _ _ _ hg hw), sub_sub_sub_cancel_right, ← mul_sub,
        F.cut_eq _ _ (F.lower _ _ _ hg (le_add_of_nonneg_left ht)) hw]
      ring
    _ ≤ _ := (F.loss_mul _ _ (F.joint_shrink _ S q g)).trans
      (add_le_add le_rfl (F.joint_loss_le hv hd hn hg))

theorem peel [DecidableEq α] (hi : F.valid i) (hq : q i ≤ F.limit)
    (hv : ∀ j ∈ S, F.valid j) (hs : ∀ j ∈ S, q j ≤ F.limit) (g : X) :
    F.cap (F.joint (insert i S) q g) =
      F.cap (F.star (F.η i ^ q i) (F.joint S q g)) + (q i : ℝ) * F.area g := by
  have hrow : F.joint (insert i S) q g = F.jet i (q i) g ⊔ F.joint S q g :=
    Finset.sup_insert
  have hu : F.joint (insert i S) q g ≤ F.ambient g := by
    rw [hrow]
    exact sup_le (F.jet_inside hi hq g)
      (Finset.sup_le fun j hj => F.jet_inside (hv j hj) (hs j hj) g)
  have lo : F.kernel (F.η i ^ q i) (F.ambient g) ≤ F.joint (insert i S) q g := by
    rw [← F.eq_ker i hi _ hq, hrow]
    exact le_sup_left
  rw [← F.split (F.η i ^ q i) (F.joint (insert i S) q g), F.ker_between lo hu,
    ← F.eq_ker i hi _ hq, F.cap_jet hi hq, hrow, F.star_sup, F.kill hi hq, bot_sup_eq]

variable [LinearOrder α]

def totalContact (S : Finset α) : ℝ :=
  ∑ i ∈ S, ∑ k ∈ S.filter (· < i), F.w i (F.η k)

def pairs (S : Finset α) (q : α → ℕ) : ℝ :=
  ∑ i ∈ S, ∑ k ∈ S.filter (· < i),
    (q i : ℝ) * ((q k : ℝ) * F.w i (F.η k))

def depth (S : Finset α) (m : ℕ) : ℝ :=
  ((m+m-1:ℕ) : ℝ) * F.totalContact S

theorem depth_nonneg (S : Finset α) (m : ℕ) : 0 ≤ F.depth S m :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => F.w0 ..)

theorem first_sum (h : ∀ j ∈ S, i < j) (f : α → α → ℝ) :
    (∑ j ∈ insert i S, ∑ k ∈ (insert i S).filter (· < j), f j k) =
      (∑ j ∈ S, ∑ k ∈ S.filter (· < j), f j k) + ∑ j ∈ S, f j i := by
  have hn : i ∉ S := fun hi => lt_irrefl _ (h i hi)
  have he : (insert i S).filter (· < i) = ∅ := by
    ext k
    simp
    exact fun hk => hk.elim (by rintro rfl; exact le_rfl) (fun hk => (h _ hk).le)
  rw [Finset.sum_insert hn, he, Finset.sum_empty, zero_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.filter_insert, ite_eq_left (h k hk), Finset.sum_insert
    (fun hm => hn (Finset.mem_filter.mp hm).1), add_comm]

theorem pairs_insert (h : ∀ j ∈ S, i < j) (q : α → ℕ) :
    F.pairs (insert i S) q = F.pairs S q + F.charge S q (F.η i ^ q i) := by
  unfold pairs charge
  rw [first_sum h]
  simp only [F.wpow]

theorem depth_insert (h : ∀ j ∈ S, i < j) (hn : n ≤ m) :
    F.depth S m + F.spanCost S m n (F.η i) ≤ F.depth (insert i S) m := by
  unfold depth spanCost totalContact mass
  rw [first_sum h, mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (by omega)) (Finset.sum_nonneg fun _ _ => F.w0 ..))

/-- 联合容量按成对阶数积计费。饱和条件只随最大阶数线性增长。 -/
theorem joint_cap (hv : ∀ i ∈ S, F.valid i)
    (hsep : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → F.ev i (F.η k) ≠ 0)
    (hm : 1 ≤ m) (hl : m ≤ F.limit) (hq : ∀ i ∈ S, q i ≤ m)
    (hg : F.high g (F.depth S m)) :
    F.cap (F.joint S q g) = (∑ i ∈ S, (q i : ℝ)) * F.area g - F.width * F.pairs S q := by
  induction S using Finset.induction_on_min generalizing g with
  | empty => simp [joint, pairs, F.cap0]
  | insert k S hk ih =>
    have sub := Finset.subset_insert k S
    have mem := Finset.mem_insert_self k S
    have hn : k ∉ S := fun h => lt_irrefl _ (hk _ h)
    have hv' i (hi : i ∈ S) := hv i (sub hi)
    have hq' i (hi : i ∈ S) := hq i (sub hi)
    have ha i (hi : i ∈ S) : F.ev i (F.η k) ≠ 0 :=
      hsep i (sub hi) k mem (hk i hi).ne'
    have hh := F.lower _ _ _ hg (F.depth_insert hk (hq k mem))
    have ht := F.depth_nonneg S m
    have hh' := F.lower _ _ _ hh (le_add_of_nonneg_right (F.span_nonneg S m (q k) (F.η k)))
    have hrec (f : X) (hf : F.high f (F.depth S m)) :=
      @ih f hv' (fun i hi j hj => hsep i (sub hi) j (sub hj)) hq' hf
    have he := F.exact_loss hv' hm hl hq' ht hrec ha hh
    have hp := F.peel (hv k mem) ((hq k mem).trans hl) hv'
      (fun j hj => (hq' j hj).trans hl) g
    rw [hp, F.pairs_insert hk, Finset.sum_insert hn]
    unfold loss at he
    rw [hrec _ hh'] at he
    linarith only [he]

theorem weighted_joint_cap (hv : ∀ i ∈ S, F.valid i)
    (hsep : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → F.ev i (F.η k) ≠ 0)
    (hm : 1 ≤ m) (hl : m ≤ F.limit) (hq : ∀ i ∈ S, q i ≤ m)
    (ha : ∀ i ∈ S, F.ev i a ≠ 0)
    (hg : F.high g (F.depth S m + F.spanCost S m n a)) :
    F.cap (F.star (a^n) (F.joint S q g)) =
      (∑ i ∈ S, (q i : ℝ)) * F.area g -
        F.width * (F.pairs S q + F.charge S q (a^n)) := by
  have hh (f : X) (hf : F.high f (F.depth S m)) := F.joint_cap hv hsep hm hl hq hf
  have he := F.exact_loss hv hm hl hq (F.depth_nonneg S m) hh ha hg
  unfold loss at he
  rw [hh _ (F.lower _ _ _ hg (le_add_of_nonneg_right (F.span_nonneg ..)))] at he
  linarith only [he]

end JetData
end Goldbach.Arithmetic
end
end FileGBCapacity

section FileGBOverlap
/-!
# 由标量读数得到多行重叠下界

先把每个末主元读到它自己的中间高度，再逐个槽补足至最高处。
已有各坐标的读数只需用于中间高度，故第二步无须再联合计算。
两个乘法映射各用一次损量单调性，处理前缀和额外精度。
-/

noncomputable section
namespace Goldbach.Arithmetic

structure Capacity (Y : Type*) [Lattice Y] [OrderBot Y] where
  cap : Y → ℝ
  zero : cap ⊥ = 0
  mono : Monotone cap
  modular : ∀ x y, cap (x ⊔ y) + cap (x ⊓ y) = cap x + cap y
  separate : ∀ {x y}, x ≤ y → cap y ≤ cap x → x = y

namespace Capacity

variable {Y : Type*} [Lattice Y] [OrderBot Y] (v : Capacity Y)
variable {ι σ : Type*} {x y b d : Y}

def rise (x b : Y) : ℝ := v.cap (x ⊔ b) - v.cap b

theorem rise_eq (x b : Y) : v.rise x b = v.cap x - v.cap (x ⊓ b) := by
  unfold rise
  linarith only [v.modular x b]

theorem rise_of_le (h : b ≤ x) : v.rise x b = v.cap x - v.cap b := by
  rw [rise, sup_eq_left.mpr h]

theorem rise_mono (b : Y) (h : x ≤ y) : v.rise x b ≤ v.rise y b :=
  sub_le_sub_right (v.mono (sup_le_sup_right h b)) _

theorem rise_anti (x : Y) (h : b ≤ d) : v.rise x d ≤ v.rise x b := by
  rw [v.rise_eq, v.rise_eq]
  exact sub_le_sub_left (v.mono (inf_le_inf_left x h)) _

theorem rise_join (x y b : Y) :
    v.rise (x ⊔ y) b = v.rise x (y ⊔ b) + v.rise y b := by
  unfold rise
  rw [sup_assoc, sub_add_sub_cancel]

theorem detour (x y b : Y) : v.rise x b ≤ v.rise x y + v.rise y b := by
  refine (v.rise_mono b (show x ≤ x ⊔ y from le_sup_left)).trans ?_
  rw [v.rise_join]
  exact add_le_add (v.rise_anti x le_sup_left) le_rfl

theorem join_le (x y b d : Y) :
    v.rise (x ⊔ y) (b ⊔ d) ≤ v.rise x b + v.rise y d := by
  rw [v.rise_join]
  exact add_le_add (v.rise_anti _ (le_sup_of_le_right le_sup_left))
    (v.rise_anti _ le_sup_right)

theorem sum_le (S : Finset ι) (X B : ι → Y) :
    v.rise (S.sup X) (S.sup B) ≤ ∑ i ∈ S, v.rise (X i) (B i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rise]
  | insert i S hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hi]
    exact (v.join_le ..).trans (add_le_add le_rfl ih)

theorem sum_at (S : Finset ι) (X : ι → Y) (b : Y) :
    v.rise (S.sup X) b ≤ ∑ i ∈ S, v.rise (X i) b :=
  (v.rise_anti _ (Finset.sup_le (s := S) (f := fun _ => b) (fun _ _ => le_rfl))).trans
    (v.sum_le S X (fun _ => b))

theorem free_add (h : x ≤ y ⊔ b) (hd : d ≤ b) : v.rise x b ≤ v.rise y d := by
  refine le_trans ?_ (v.rise_anti y hd)
  unfold rise
  exact sub_le_sub_right (v.mono (sup_le h le_sup_right)) _

/-- 同一主元上，已知读数 b 供给低段的所有非主元坐标。
    主元自身已有 d。c 是直属主元的基底、接触和行缩放三项之和。 -/
theorem one_row (S : Finset σ) (full mid : σ → Y) (b d r : Y)
    (W V : σ → ℝ) (c : ℝ)
    (hd : d ≤ b) (hl : ∀ j ∈ S, mid j ≤ r ⊔ b)
    (hupper : ∀ j ∈ S, v.rise (full j) (mid j) ≤ W j - V j)
    (hlower : v.rise r d ≤ (∑ j ∈ S, V j) - c) :
    v.rise (S.sup full) b ≤ (∑ j ∈ S, W j) - c := by
  have hstep := (v.sum_le S full mid).trans (Finset.sum_le_sum hupper)
  rw [Finset.sum_sub_distrib] at hstep
  have hbase := (v.free_add (Finset.sup_le hl) hd).trans hlower
  exact (v.detour _ (S.sup mid) b).trans (by
    linarith only [hstep, hbase])

/-- 行集合为 E。每行可以具有不同的槽集合、不同的中间高度。
    X 是原读数包。C 为该包独立各行的接触之和。
    只需单方向的逐层覆盖和标量估计，不要求多行体积公式。 -/
theorem triangular (E : Finset ι) (S : ι → Finset σ)
    (full mid : ι → σ → Y) (X b : Y) (d r : ι → Y)
    (W V : ι → σ → ℝ) (c : ι → ℝ) (C : ℝ)
    (hX : X ≤ E.sup fun i => (S i).sup (full i))
    (hsize : (∑ i ∈ E, ∑ j ∈ S i, W i j) - C ≤ v.cap X)
    (hd : ∀ i ∈ E, d i ≤ b)
    (hl : ∀ i ∈ E, ∀ j ∈ S i, mid i j ≤ r i ⊔ b)
    (hupper : ∀ i ∈ E, ∀ j ∈ S i, v.rise (full i j) (mid i j) ≤ W i j - V i j)
    (hlower : ∀ i ∈ E, v.rise (r i) (d i) ≤ (∑ j ∈ S i, V i j) - c i) :
    (∑ i ∈ E, c i) - C ≤ v.cap (X ⊓ b) := by
  have hrow (i) (hi : i ∈ E) := v.one_row (S i) (full i) (mid i) b (d i) (r i)
    (W i) (V i) (c i) (hd i hi) (hl i hi) (hupper i hi) (hlower i hi)
  have h := ((v.rise_mono b hX).trans
    (v.sum_at E (fun i => (S i).sup (full i)) b)).trans (Finset.sum_le_sum hrow)
  rw [v.rise_eq, Finset.sum_sub_distrib] at h
  linarith only [h, hsize]

/-- 反像映射的两条基本规则。 -/
structure Pull where
  map : Y → Y
  join : ∀ x y, map (x ⊔ y) = map x ⊔ map y
  loss_mono : ∀ {x y}, x ≤ y → v.cap x - v.cap (map x) ≤ v.cap y - v.cap (map y)

namespace Pull
variable {v} (φ ψ : v.Pull)
variable {D M A T U N : Y}

theorem mono : Monotone φ.map := by
  intro x y h
  rw [← sup_eq_right, ← φ.join, sup_eq_right.mpr h]

theorem between (hb : φ.map b = ⊥)
    (hD : v.cap D - v.cap (φ.map D) ≤ v.cap b)
    (hx : b ≤ x) (hx' : x ≤ D) :
    v.cap (φ.map x) = v.cap x - v.cap b := by
  have hl := φ.loss_mono hx
  rw [hb, v.zero] at hl
  linarith only [hl, (φ.loss_mono hx').trans hD]

theorem meet_interval (hb : φ.map b = ⊥)
    (hD : v.cap D - v.cap (φ.map D) ≤ v.cap b)
    (hx : b ≤ x) (hx' : x ≤ D) (hy : b ≤ y) (hy' : y ≤ D) :
    φ.map (x ⊓ y) = φ.map x ⊓ φ.map y := by
  apply v.separate (le_inf (φ.mono inf_le_left) (φ.mono inf_le_right))
  have ht := φ.between hb hD (hx.trans le_sup_left) (sup_le hx' hy')
  rw [φ.join] at ht
  have hu := φ.between hb hD (le_inf hx hy) (inf_le_left.trans hx')
  linarith only [ht, hu, φ.between hb hD hx hx', φ.between hb hD hy hy',
    v.modular x y, v.modular (φ.map x) (φ.map y)]

/-- 若 y 已承担 d 上的全部损量，d 内被此映射清掉的部分必已在 y 中。 -/
theorem recover (hy : y ≤ d)
    (he : v.cap d - v.cap (ψ.map d) ≤ v.cap y - v.cap (ψ.map y))
    (hx : x ≤ d) (h0 : ψ.map x = ⊥) : x ≤ y := by
  have h := (ψ.loss_mono (sup_le hx hy)).trans he
  rw [ψ.join, h0, bot_sup_eq] at h
  have heq : y = x ⊔ y := v.separate le_sup_right (by linarith only [h])
  exact le_sup_left.trans heq.ge

def common (b M A T : Y) : Y := ((b ⊔ M) ⊓ (b ⊔ A)) ⊓ (b ⊔ T)

theorem size_common (hb : φ.map b = ⊥) (hbd : b ≤ D)
    (hD : v.cap D - v.cap (φ.map D) ≤ v.cap b)
    (hm : M ≤ D) (ha : A ≤ D) (ht : T ≤ D) :
    v.cap (common b M A T) - v.cap b = v.cap (φ.map M ⊓ φ.map A ⊓ φ.map T) := by
  have hm' := sup_le hbd hm
  have ha' := sup_le hbd ha
  have ht' := sup_le hbd ht
  have hm'' : b ≤ b ⊔ M := le_sup_left
  have ha'' : b ≤ b ⊔ A := le_sup_left
  have ht'' : b ≤ b ⊔ T := le_sup_left
  have h1 := le_inf hm'' ha''
  have h2 := (inf_le_left.trans hm' : (b ⊔ M) ⊓ (b ⊔ A) ≤ D)
  rw [common, ← φ.between hb hD (le_inf h1 ht'') (inf_le_left.trans h2),
    φ.meet_interval hb hD h1 h2 ht'' ht', φ.meet_interval hb hD hm'' hm' ha'' ha',
    φ.join, φ.join, φ.join, hb, bot_sup_eq, bot_sup_eq, bot_sup_eq]

/-- φ 表示乘以前缀，ψ 表示乘以额外精度的素数幂。
    N 是固定较低深度的原读数。只对 N 使用 ψ 的消去。 -/
theorem extend (hb : φ.map b = ⊥) (hbd : b ≤ D)
    (hD : v.cap D - v.cap (φ.map D) ≤ v.cap b)
    (hm : M ≤ D) (ha : A ≤ D) (ht : T ≤ D)
    (hn : N ≤ φ.map M) (hk : ψ.map N = ⊥)
    (hua : φ.map A ≤ A) (haut : A ≤ U) (hut : φ.map T ≤ U)
    (hea : v.cap A - v.cap (ψ.map A) ≤ v.cap (φ.map A) - v.cap (ψ.map (φ.map A)))
    (het : v.cap U - v.cap (ψ.map U) ≤ v.cap (φ.map T) - v.cap (ψ.map (φ.map T))) :
    v.cap (N ⊓ A) ≤ v.cap (common b M A T) - v.cap b := by
  rw [φ.size_common hb hbd hD hm ha ht]
  have hk' : ψ.map (N ⊓ A) = ⊥ :=
    le_bot_iff.mp ((ψ.mono inf_le_left).trans_eq hk)
  exact v.mono (le_inf (le_inf (inf_le_left.trans hn) (ψ.recover hua hea inf_le_right hk'))
    (ψ.recover hut het (inf_le_right.trans haut) hk'))

end Pull
end Capacity
end Goldbach.Arithmetic
end
end FileGBOverlap

section FileGBJets
/-!
# 变阶算术射流的联合容量

沿用 OAI.NumberTheory.Beal.Jets 的 Frame 及 Prism。
已公布的二阶等式可在两倍阶数以内的精度下推广至任意阶。
对角计费按各槽自身阶数，成对接触按二者阶数之积。
借用 Goldbach.Interpolation.pair_pow 同时控制校准所需深度。

The frame identities extend the work of OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K} {α : Type*}
variable (T : Frame L P b) (I : Sector)
variable {s : Slot p K} {j : ℕ} {g : Strip b} {D : Band}

namespace Frame

theorem jet_successor (s : Slot p K) (hj : j+1 ≤ b.n) (g : Strip b) :
    T.C.star (P.eta s) (T.jet I s (j+1) g) = T.jet I s j g := by
  have hb : T.C.star (P.xi s.1) (T.block I s.1 (j+1) g) = T.block I s.1 j g := by
    rw [block, ← Coeff.star_mul, ← pow_succ, show b.n - (j+1) + 1 = b.n-j by omega,
      block]
  rw [jet, ← Coeff.star_mul, pow_succ, mul_assoc, P.coeta_mul, mul_comm,
    Coeff.star_mul, hb, jet]

theorem high_kernel (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (g : Strip b) :
    T.jet I s j g = T.C.ker (P.eta s ^ j) (T.F I g) := by
  rw [jet, block, ← Coeff.star_mul]
  exact ((T.full I hs g).ker_factor hj (by rw [← mul_pow, P.coeta_mul])).symm

def slotModel (D : Band) (σ : α → Slot p K) :
    Goldbach.Arithmetic.JetData α P.R ℂ_[p] (Strip b) (BProbe L I T.X) where
  valid i := (σ i).1 ≤ b.shifts
  η i := P.eta (σ i)
  ev i := P.ev (σ i)
  w i := P.w (σ i)
  eval_weight i a c h := by rw [Prism.w, h, Prism.w]
  origin i := P.ev_eta_self (σ i)
  w0 i := P.w_nonneg (σ i)
  wadd i _ _ := P.w_mul (i := σ i)
  wpow i := P.w_pow (σ i)
  mark z := P.isTeich z ∧ z ≠ 0
  marked z hz i := P.teich_ne hz.1 hz.2 (σ i)
  powers z hz n := by
    refine ⟨P.teich_pow hz.1 n, fun he => ?_⟩
    let k : Slot p K := (0, Classical.ofNonempty)
    have hn := congrArg (P.ev k) he
    rw [map_pow, map_zero] at hn
    exact (pow_ne_zero _ (P.teich_ne hz.1 hz.2 k)) hn
  lift S a ha := by
    obtain ⟨z,c,hz,hn,hw,he⟩ := P.common_teich S σ 1 a ha
    refine ⟨z,c,⟨hz,hn⟩,fun i => ?_,?_⟩
    · simpa only [Nat.cast_one, one_mul] using hw (σ i)
    · simpa only [pow_one] using he
  width := D.width
  area := Strip.area
  tilt := Strip.tilt
  high g t := g.High D t
  lower _ _ _ hg h := hg.mono h
  reduce _ _ _ hg h := hg.tilt h
  cut_le _ _ _ hg h := Strip.area_sub_tilt_le hg.1 h
  cut_eq _ _ hg h := Strip.area_sub_tilt_eq hg h
  cap := BProbe.cap
  cap0 := cap_bot
  mono := fun _ _ h => cap_mono h
  modular := cap_modular
  star := T.C.star
  kernel := T.C.ker
  star_bot := T.C.star_bot
  star_sup := T.C.star_sup
  star_mul := T.C.star_mul
  star_eq _ _ _ h := T.C.star_congr h
  ker_spec _ _ _ := T.C.le_ker
  split := T.C.cap_add
  ambient := T.F I
  jet i := T.jet I (σ i)
  limit := b.n / 2
  first i hi := T.cap_one I (s := σ i) hi
  start i hi := T.jet_zero I (s := σ i) hi
  step i _ k hk := T.jet_successor I (σ i) (by omega : k+1 ≤ b.n)
  eq_ker i hi k hk := T.high_kernel I (s := σ i) hi (by omega : 2*k ≤ b.n)
  shrink i k f a := T.C.star_le (T.stable_jet I (σ i) k f) a
  scalar i hi a ha := T.one_scalar I (s := σ i) hi ha
  move i k f z hz := T.jet_teich I (σ i) k hz.1 hz.2 f

/-- 同一槽的每一层可以选用自己的条带，依次缩小。 -/
theorem cap_layers (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n)
    (f : ℕ → Strip b) (hf : Antitone f) :
    ((Finset.range j).sup (fun k => T.jet I s (k+1) (f k))).cap =
      ∑ k ∈ Finset.range j, (f k).area := by
  let F := T.slotModel I (Strip.period p 1 one_pos) (fun _ : Unit => s)
  exact F.cap_layers (i := ()) hs (j := j) (by change j ≤ b.n / 2; omega)
    f (fun _ _ h => T.F_mono I (hf h))

def varied (S : Finset α) (σ : α → Slot p K) (q : α → ℕ) (g : Strip b) :
    BProbe L I T.X :=
  S.sup fun i => T.jet I (σ i) (q i) g

theorem varied_le (S : Finset α) (σ : α → Slot p K) (q : α → ℕ) (g : Strip b) :
    T.varied I S σ q g ≤ T.F I g :=
  Finset.sup_le fun i _ => T.jet_le I (σ i) (q i) g

variable [LinearOrder α]
variable {S : Finset α} {σ : α → Slot p K} {q : α → ℕ} {m n : ℕ} {a : P.R}

/-- 各槽独立指定阶数，允许零阶。 -/
theorem cap_varied (hv : ∀ i ∈ S, (σ i).1 ≤ b.shifts)
    (hs : Set.InjOn σ ↑S)
    (hm : 1 ≤ m) (hl : 2*m ≤ b.n) (hq : ∀ i ∈ S, q i ≤ m)
    (hg : g.High D (((m+m-1:ℕ) : ℝ) * P.contacts S σ)) :
    (T.varied I S σ q g).cap = (∑ i ∈ S, (q i : ℝ)) * g.area - D.width *
      ∑ i ∈ S, ∑ k ∈ S.filter (· < i), (q i : ℝ) * ((q k : ℝ) * P.w (σ i) (P.eta (σ k))) := by
  let F := T.slotModel I D σ
  exact F.joint_cap (g := g) hv
    (fun _ hi _ hk h => P.ev_eta_ne (fun he => h (hs hi hk he)))
    hm (by change m ≤ b.n / 2; omega) hq hg

/-- 同时加上系数幂的深度。 -/
theorem weighted_varied (hv : ∀ i ∈ S, (σ i).1 ≤ b.shifts)
    (hs : Set.InjOn σ ↑S)
    (hm : 1 ≤ m) (hl : 2*m ≤ b.n) (hq : ∀ i ∈ S, q i ≤ m)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0)
    (hg : g.High D (((m+m-1:ℕ) : ℝ) * P.contacts S σ +
      ((m+n-1:ℕ) : ℝ) * ∑ i ∈ S, P.w (σ i) a)) :
    (T.C.star (a^n) (T.varied I S σ q g)).cap =
      (∑ i ∈ S, (q i : ℝ)) * g.area - D.width *
        ((∑ i ∈ S, ∑ k ∈ S.filter (· < i), (q i : ℝ) * ((q k : ℝ) * P.w (σ i) (P.eta (σ k)))) +
          ∑ i ∈ S, (q i : ℝ) * P.w (σ i) (a^n)) := by
  let F := T.slotModel I D σ
  exact F.weighted_joint_cap (g := g) (n := n) (a := a) hv
    (fun _ hi _ hk h => P.ev_eta_ne (fun he => h (hs hi hk he)))
    hm (by change m ≤ b.n / 2; omega) hq ha hg

theorem literal_varied (hv : ∀ i ∈ S, (σ i).1 ≤ b.shifts)
    (hs : Set.InjOn σ ↑S)
    (hm : 1 ≤ m) (hl : 2*m ≤ b.n) (hq : ∀ i ∈ S, q i ≤ m)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0)
    (hu : g.Simple)
    (hg : g.High D (((m+m-1:ℕ) : ℝ) * P.contacts S σ +
      ((m+n-1:ℕ) : ℝ) * ∑ i ∈ S, P.w (σ i) a)) :
    ((T.C.star (a^n) (T.varied I S σ q g)).pull T.lit).cap =
      (∑ i ∈ S, (q i : ℝ)) * g.area - D.width *
        ((∑ i ∈ S, ∑ k ∈ S.filter (· < i), (q i : ℝ) * ((q k : ℝ) * P.w (σ i) (P.eta (σ k)))) +
          ∑ i ∈ S, (q i : ℝ) * P.w (σ i) (a^n)) := by
  have hu' := (T.C.star_mono (a^n) (T.varied_le I S σ q g)).trans
    (T.C.star_le (T.stable_F I g) (a^n))
  rw [T.cap_lit hu hu']
  exact T.weighted_varied I hv hs hm hl hq ha hg

end Frame
end OAI.NumberTheory.Beal.Jets
end

/-!
# 变阶乘法

从同一素点上的两项读数得到其乘积。允许零阶。
只使用已发表的普通条带乘法与核的定义。
Extends the frame construction of OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Frame
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) {I : Sector} {s : Slot p K} {j : ℕ}
variable {W : World L} {x y : W.Val T.X} {a : Angle}
variable {f g k : Strip b}

def coeffVal (W : World L) (r : P.R) : W.Val T.X := fun i _ => T.C.rep r i

theorem split_value (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n)
    (hx : W.Has (T.jet I s j f).raw x) :
    ∃ x' e, W.Has (T.F I f).raw x' ∧ W.Has (Probe.tap 0 : Probe L I _) e ∧
      x = x' + T.coeffVal W (P.eta s ^ j) * e := by
  rw [T.high_kernel I hs hj, Coeff.has_ker] at hx
  obtain ⟨e, he, hx⟩ := hx
  exact ⟨x - T.coeffVal W (P.eta s ^ j) * e, e, hx, he, (sub_add_cancel ..).symm⟩

theorem focus_mul {A : BProbe L a.mid T.X} (r : P.R)
    (hx : W.Has ((T.C.star r A).raw.focus a.all 0) x) :
    W.Has (A.raw.focus a.all 0) (T.coeffVal W r * x) := by
  rw [Coeff.star, raw_pull, ← Probe.pull_focus _ _ _ a.mid_le] at hx
  exact (World.has_pull.mp hx).2

theorem gate_sum (hs : s.1 ≤ b.shifts) {m n : ℕ} (hmn : 2*(m+n) ≤ b.n)
    (hf : Strip.Gate a f ⊥ k) (hg : Strip.Gate a ⊥ g k)
    (hx : W.Has (T.jet a.left s m f).raw x)
    (hy : W.Has (T.jet a.right s n g).raw y) :
    W.Has ((T.jet a.mid s (m+n) k).raw.focus a.all 0) (x*y) := by
  obtain ⟨x', e, hx', he, ex⟩ := T.split_value hs (by omega : 2*m ≤ b.n) hx
  obtain ⟨y', z, hy', hz, ey⟩ := T.split_value hs (by omega : 2*n ≤ b.n) hy
  let A := T.jet a.mid s (m+n) k
  let d := T.coeffVal W (P.eta s ^ m)
  let c := T.coeffVal W (P.eta s ^ n)
  have hle : A.raw.focus a.all 0 ≤ (T.F a.mid k).raw.focus a.all 0 :=
    Probe.focus_mono a.mid_le (T.jet_le _ _ _ _)
  have h1 : W.Has (A.raw.focus a.all 0) (x'*y) := by
    refine (T.gate a hf hx' ?_).mono hle
    rw [F_bot]
    exact hy.mono (floor _)
  have h2 : W.Has (A.raw.focus a.all 0) ((d*e)*y') := by
    refine (T.gate a hg ?_ hy').mono hle
    rw [F_bot]
    have hd : d * e = x - x' := by rw [ex, add_sub_cancel_left]
    rw [hd]
    exact (hx.mono (floor _)).sub (hx'.mono (floor _))
  have h3 : W.Has (A.raw.focus a.all 0) (c*(d*(e*z))) := by
    refine T.focus_mul (a := a) (P.eta s ^ n) (T.focus_mul (a := a) (P.eta s ^ m) ?_)
    rw [← Coeff.star_mul, mul_comm, ← pow_add]
    dsimp only [A]
    rw [T.high_kernel _ hs hmn, Coeff.kill_ker, raw_bot, Probe.focus_tap _ a.mid_le]
    exact World.has_tap.mpr ⟨(he.typed.mono a.left_le).mul (hz.typed.mono a.right_le),
      (World.has_tap.mp he).2.mul (World.has_tap.mp hz).2⟩
  have heq : x*y = x'*y + (d*e)*y' + c*(d*(e*z)) := by
    change x = x' + d*e at ex
    change y = y' + c*z at ey
    rw [ex, ey]
    ring
  rw [heq]
  exact (h1.add h2).add h3

end OAI.NumberTheory.Beal.Jets.Frame
end

/-!
# 标量读数的低段费用及前缀计算

将容量的抽象组合规则接到公开的格上。
额外精度只取决于较低矩形。高矩形的提升只需要一次增长。
Extends OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section

namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter NumberField
open Goldbach.Arithmetic
open Goldbach.Interpolation (Pair pair_pow)

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}

namespace ProbeCalculus.BProbe

variable {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]

def sizeModel (L : Series u) (I : Sector) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] : Capacity (BProbe L I X) where
  cap := cap
  zero := cap_bot
  mono := fun _ _ h => cap_mono h
  modular := cap_modular
  separate := fun h hc => eq_of_cap_le h hc

def pullModel (L : Series u) (I : Sector) (f : ∀ i, X i →+ X i) :
    (sizeModel L I X).Pull where
  map A := A.pull f
  join A B := pull_sup f A B
  loss_mono := fun h => pull_loss_mono f h

theorem rise_cool {A : Type} [Finite A] [AddCommGroup A]
    (Q : BProbe L I (fun _ => A)) {t : ℝ} (ht : 0 ≤ t) :
    Q.defect (tap t) = (Q.cool t).cap := by
  apply scale_inj u I
  rw [scale_defect, raw_tap ht, defect_up Q ht]

end ProbeCalculus.BProbe

namespace Jets
open ProbeCalculus.BProbe

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {D : Band} {f g : Strip b} {h t : ℝ}

theorem Strip.Flat.depth_floor (hg : g.Flat D h) :
    g.High D (D.lo * h) := by
  refine ⟨hg.onBand, fun r hr => ?_⟩
  rw [hg.of_mem hr]
  exact mul_le_mul_of_nonneg_right hr.1 hg.1

theorem Strip.Flat.drop_height (hg : g.Flat D h) (ht : 0 ≤ t) (hh : t ≤ h) :
    (g.cool t).Flat D (h-t) := by
  refine ⟨sub_nonneg.mpr hh, fun r _ => ?_⟩
  rw [g.cool_apply ht]
  by_cases hr : r ∈ D
  · rw [hg.of_mem hr, D.up_of_mem _ _ hr]
  · rw [hg.onBand hr, D.up_of_notMem _ _ hr, max_eq_left (sub_nonpos.mpr ht)]

theorem Strip.Flat.tilt_contains (hg : g.Flat D h) (hf : f.Flat D t)
    {d : ℝ} (hd : 0 ≤ d) (he : d ≤ D.lo * (h-t)) :
    f ≤ g.tilt d := by
  refine Strip.le_of_pos fun r hr => ?_
  by_cases hD : r ∈ D
  · rw [hf.of_mem hD, g.tilt_apply hd hr, hg.of_mem hD]
    refine le_max_of_le_right (le_sub_comm.mpr ((div_le_iff₀' hr).mpr ?_))
    exact he.trans (mul_le_mul_of_nonneg_right hD.1 (nonneg_of_mul_nonneg_right
      (hd.trans he) D.pos))
  · rw [hf.onBand hD]
    exact (g.tilt d).nonneg r

namespace Frame

variable {P : Prism p K} (T : Frame L P b) (I : Sector)
variable {s : Slot p K} {j n : ℕ}

theorem kill_high (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (g : Strip b) :
    T.C.star (P.eta s ^ j) (T.jet I s j g) = ⊥ := by
  rw [T.high_kernel I hs hj, Coeff.kill_ker]

theorem teich_jet (s : Slot p K) (j n : ℕ) (g : Strip b) :
    T.C.star ((P.teich s.1 p.val)^n) (T.jet I s j g) =
      T.jet I s j (g.tilt (n * threshold p s.1)) := by
  rw [jet, block, Coeff.star_swap, Coeff.star_swap T.C _ (P.xi s.1 ^ (b.n-j)),
    T.teich_p_pow, jet, block]

/-- 给定最低保留高度，提升高矩形的共用系数。 -/
theorem raise_prime (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (n : ℕ)
    (hf : f.Flat D t) (hg : g.Flat D h)
    (he : ((j+n-1:ℕ) : ℝ) * threshold p s.1 ≤ D.lo * (h-t)) :
    T.jet I s j f ≤ T.C.star ((p.val : P.R)^n) (T.jet I s j g) := by
  by_cases hj0 : j = 0
  · rw [hj0, T.jet_zero I hs]
    exact bot_le
  have hp : Pair (P.eta s) (p.val : P.R) (P.teich s.1 p.val) :=
    ⟨-P.coeta s, 1, by rw [one_mul, neg_mul, P.coeta_mul, P.xi_def]; ring⟩
  obtain ⟨u,v,hv⟩ := pair_pow (by omega : 1 ≤ j) n hp
  have hd := mul_nonneg (Nat.cast_nonneg (α := ℝ) (j+n-1)) (threshold_pos p s.1).le
  refine (T.jet_mono I s j (hg.tilt_contains hf hd he)).trans ?_
  rw [← T.teich_jet, hv]
  refine (T.C.star_add _ _ _).trans (sup_le ?_ ?_)
  · rw [T.C.kill_dvd (T.kill_high I hs hj g) (dvd_mul_left _ _)]
    exact bot_le
  · exact T.C.star_anti (T.stable_jet I s j g) (dvd_mul_left _ _)

/-- 小矩形被固定幂杀掉，不需要取与大矩形同阶的前缀增量。 -/
theorem clear_prime (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (n : ℕ)
    (hg : g.Low (n * threshold p s.1)) :
    T.C.star ((p.val : P.R)^(j+n-1)) (T.jet I s j g) = ⊥ := by
  by_cases hj0 : j = 0
  · rw [hj0, T.jet_zero I hs, Coeff.star_bot]
  have hp : Pair (P.eta s) (P.teich s.1 p.val) (p.val : P.R) :=
    ⟨P.coeta s, 1, by rw [one_mul, P.coeta_mul, P.xi_def, sub_add_cancel]⟩
  obtain ⟨u,v,hv⟩ := pair_pow (by omega : 1 ≤ j) n hp
  rw [hv]
  refine le_bot_iff.mp ((T.C.star_add _ _ _).trans (sup_le ?_ ?_))
  · exact (T.C.kill_dvd (T.kill_high I hs hj g) (dvd_mul_left ..)).le
  · have h0 := T.C.kill_down (T.jet_le I s j g) (T.kill_teich_p_pow I s.1 n hg)
    exact (T.C.kill_dvd h0 (dvd_mul_left ..)).le

theorem clear_at (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n)
    (hg : g.Flat D h) {k : ℕ}
    (he : D.hi * h ≤ (n : ℝ) * threshold p s.1) (hk : j+n-1 ≤ k) :
    T.C.star ((p.val : P.R)^k) (T.jet I s j g) = ⊥ :=
  T.C.kill_dvd (T.clear_prime I hs hj n ((hg.onBand.low hg.ceil).mono he))
    (pow_dvd_pow _ hk)

variable {α : Type*} {S : Finset α} {σ : α → Slot p K} {q : α → ℕ}

theorem varied_cool (S : Finset α) (σ : α → Slot p K) (q : α → ℕ) (g : Strip b)
    (ht : 0 ≤ t) : (T.varied I S σ q g).cool t = T.varied I S σ q (g.cool t) := by
  rw [varied, cool_finset_sup, varied]
  exact Finset.sup_congr rfl fun _ _ => T.jet_cool _ _ _ _ ht

theorem varied_raise (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj : ∀ i ∈ S, 2*q i ≤ b.n)
    (n : ℕ) (hf : f.Flat D t) (hg : g.Flat D h)
    (he : ∀ i ∈ S, ((q i+n-1:ℕ) : ℝ) * threshold p (σ i).1 ≤ D.lo * (h-t)) :
    T.varied I S σ q f ≤ T.C.star ((p.val : P.R)^n) (T.varied I S σ q g) := by
  rw [varied, varied, Coeff.star_finset_sup]
  exact Finset.sup_mono_fun fun i hi => T.raise_prime I (hs i hi) (hj i hi) n hf hg (he i hi)

theorem varied_clear (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj : ∀ i ∈ S, 2*q i ≤ b.n)
    (hg : g.Flat D h) {k : ℕ} (ν : α → ℕ)
    (he : ∀ i ∈ S, D.hi * h ≤ (ν i : ℝ) * threshold p (σ i).1)
    (hk : ∀ i ∈ S, q i+ν i-1 ≤ k) :
    T.C.star ((p.val : P.R)^k) (T.varied I S σ q g) = ⊥ := by
  rw [varied, Coeff.star_finset_sup]
  exact le_bot_iff.mp (Finset.sup_le fun i hi =>
    (T.clear_at I (hs i hi) (hj i hi) hg (he i hi) (hk i hi)).le)

variable [LinearOrder α] {m : ℕ} {a : P.R}

theorem low_fee (hv : ∀ i ∈ S, (σ i).1 ≤ b.shifts)
    (hs : Set.InjOn σ ↑S) (hm : 1 ≤ m) (hl : 2*m ≤ b.n) (hq : ∀ i ∈ S, q i ≤ m)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) (ht : 0 ≤ t) (hh : t ≤ h)
    (hg : g.Flat D h) (hu : D.hi ≤ p.val * D.lo)
    (he : ((m+m-1:ℕ) : ℝ) * P.contacts S σ +
      ((m+n-1:ℕ) : ℝ) * ∑ i ∈ S, P.w (σ i) a ≤ D.lo * (h-t)) :
    ((T.C.star (a^n) (T.varied I S σ q g)).pull T.lit).defect (tap t) =
      (∑ i ∈ S, (q i : ℝ)) * (D.len * (h-t)) - D.width *
        ((∑ i ∈ S, ∑ k ∈ S.filter (· < i), (q i : ℝ) * ((q k : ℝ) * P.w (σ i) (P.eta (σ k)))) +
          ∑ i ∈ S, (q i : ℝ) * P.w (σ i) (a^n)) := by
  have hc := hg.drop_height ht hh
  rw [rise_cool _ ht, cool_pull, Coeff.cool_star, T.varied_cool I _ _ _ _ ht,
    T.literal_varied I hv hs hm hl hq ha (hc.onBand.simple hu) (hc.depth_floor.mono he),
    hc.area]

end Frame
end Jets
end OAI.NumberTheory.Beal
end
end FileGBJets

section FileGBProduct
/-!
# 独立坐标和共同前缀

对任意同维加法换基，乘以正整数与之交换。
每个坐标的下降量都由整商环的基数给出。
Extends OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
namespace OAI.NumberTheory.Beal

open ProbeCalculus Cone Filter NumberField
open Goldbach.Arithmetic

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {B : Type} [Fintype B]
variable {A : Type} [Finite A] [AddCommGroup A]

namespace ProbeCalculus.BProbe

def atCoord (j : B) (_ : ι) : (B → A) →+ A where
  toFun x := x j
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Fintype B] [Finite A] in
theorem atCoord_surj (j : B) : ∀ᶠ (i : ι) in u, Function.Surjective (atCoord (A := A) j i) :=
  Eventually.of_forall fun _ a => ⟨fun _ => a, rfl⟩

def tuple (q : B → BProbe L I (fun _ => A)) : BProbe L I (fun _ => B → A) :=
  Finset.univ.sup (fun j => (q j).pull (atCoord j))

theorem coord_le_tuple (q : B → BProbe L I (fun _ => A)) (j : B) :
    (q j).pull (atCoord j) ≤ tuple q :=
  Finset.le_sup (f := fun k => (q k).pull (atCoord k)) (Finset.mem_univ j)

theorem tuple_le_tap {q : B → BProbe L I (fun _ => A)} {t : ℝ} (ht : 0 ≤ t)
    (hq : ∀ j, (q j).Ceil t) : tuple q ≤ tap t :=
  (le_tap ht).mpr (ceil_finset_sup ht fun j _ => (hq j).pull ht (atCoord j))

theorem tuple_tap {t : ℝ} (ht : 0 ≤ t) :
    tuple (fun _ : B => (tap t : BProbe L I (fun _ => A))) = tap t := by
  refine le_antisymm (tuple_le_tap ht fun _ => ceil_tap ht) ?_
  refine le_iff.mpr fun W x hx => ?_
  have hc (j : B) : W.Has (Probe.tap (up t) : Probe L I (fun _ => A))
      (fun i w => x i w j) := by
    have hh := coord_le_tuple (fun _ : B => (tap t : BProbe L I (fun _ => A))) j
    have h := (has_pull.mp (hx.mono (raw_mono hh))).2
    rw [raw_tap ht] at h
    exact h
  rw [raw_tap ht, World.has_tap]
  exact ⟨(World.typed_pi (X := fun _ : B => fun _ : ι => A) (x := x)).mpr fun j => (World.has_tap.mp (hc j)).1,
    (World.at_pi (X := fun _ : B => fun _ : ι => A) (x := x)).mpr fun j => (World.has_tap.mp (hc j)).2⟩

theorem cap_tuple {q : B → BProbe L I (fun _ => A)} {t : ℝ} (ht : 0 ≤ t)
    (hq : ∀ j, (q j).Ceil t) : (tuple q).cap = ∑ j, (q j).cap := by
  have he (j : B) : ((q j).pull (atCoord j)).cap = (q j).cap :=
    cap_pull _ _ (atCoord_surj j)
  apply le_antisymm
  · exact (cap_finset_sup_le Finset.univ (fun j => (q j).pull (atCoord j))).trans_eq (Finset.sum_congr rfl fun j _ => he j)
  have hp : (tap t : BProbe L I (fun _ => B → A)).cap =
      ∑ _ : B, (tap t : BProbe L I (fun _ => A)).cap := by
    rw [cap_tap ht, Nat.card_fun, Nat.cast_pow, Real.log_pow,
      Nat.card_eq_fintype_card (α := B), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      cap_tap ht, mul_left_comm]
  let f (j : B) : BProbe L I (fun _ => B → A) :=
    (tap t : BProbe L I (fun _ => A)).pull (atCoord j)
  let g (j : B) := (q j).pull (atCoord j)
  have hf : Finset.univ.sup f = tap t := tuple_tap ht
  have hg : Finset.univ.sup g = tuple q := rfl
  have hd := defect_finset_sup Finset.univ f g
  rw [hf, hg, defect_of_ge (tuple_le_tap ht hq), hp] at hd
  have ha (j : B) : (f j).defect (g j) =
      (tap t : BProbe L I (fun _ => A)).cap - (q j).cap := by
    rw [defect_of_ge (pull_mono _ ((le_tap ht).mpr (hq j)))]
    exact congrArg₂ (· - ·) (cap_pull _ _ (atCoord_surj j)) (he j)
  simp_rw [ha] at hd
  rw [Finset.sum_sub_distrib] at hd
  linarith only [hd]

def integerMul (n : ℕ) (_ : ι) : A →+ A := n • AddMonoidHom.id A

omit [Finite A] in
theorem integerMul_app (n : ℕ) (i : ι) (x : A) :
    integerMul n i x = n • x := rfl

theorem integerMul_composite (q : BProbe L I (fun _ => A)) (m n : ℕ) :
    (q.pull (integerMul m)).pull (integerMul n) = q.pull (integerMul (m*n)) := by
  rw [pull_pull]
  refine pull_congr _ (Eventually.of_forall fun i x => ?_)
  rw [AddMonoidHom.comp_apply, integerMul_app, integerMul_app, integerMul_app, mul_smul]

theorem integerMul_additive {C : Type} [Finite C] [AddCommGroup C]
    (q : BProbe L I (fun _ => A)) (f : ∀ _ : ι, C →+ A) (n : ℕ) :
    (q.pull f).pull (integerMul n) = (q.pull (integerMul n)).pull f := by
  rw [pull_pull, pull_pull]
  refine pull_congr _ (Eventually.of_forall fun i x => ?_)
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, integerMul_app, integerMul_app, map_nsmul]

theorem tuple_integerMul (q : B → BProbe L I (fun _ => A)) (n : ℕ) :
    (tuple q).pull (integerMul n) = tuple (fun j => (q j).pull (integerMul n)) := by
  rw [tuple, pull_finset_sup, tuple]
  exact Finset.sup_congr rfl fun _ _ => integerMul_additive ..

end ProbeCalculus.BProbe

namespace ProbeCalculus.BProbe

theorem integerMul_le (q : BProbe L I (fun _ => A)) (n : ℕ) :
    q.pull (integerMul n) ≤ q := by
  induction n with
  | zero =>
    have he : (integerMul 0 : ∀ _ : ι, A →+ A) = 0 := by
      funext i
      exact zero_smul ℕ (AddMonoidHom.id A)
    rw [he, pull_zero]
    exact bot_le
  | succ n ih =>
    have he : (integerMul (n+1) : ∀ _ : ι, A →+ A) =
        integerMul n + (fun _ => AddMonoidHom.id A) := by
      funext i
      exact succ_nsmul (AddMonoidHom.id A) n
    rw [he]
    exact (pull_add_le q (integerMul n) (fun _ => AddMonoidHom.id A)).trans (sup_le ih (pull_id q).le)

def flag (e : (B → A) ≃+ (B → A)) (h : B → ℝ) : BProbe L I (fun _ => B → A) :=
  (tuple (fun j => (tap (h j) : BProbe L I (fun _ => A)))).pull (fun _ => e.toAddMonoidHom)

theorem flag_le {h : B → ℝ} {t : ℝ} (e : (B → A) ≃+ (B → A)) (ht : 0 ≤ t)
    (hh : ∀ j, h j ≤ t) : (flag e h : BProbe L I (fun _ => B → A)) ≤ tap t := by
  apply (le_tap ht).mpr
  apply Ceil.pull _ ht
  exact (le_tap ht).mp
    (tuple_le_tap ht fun j => (le_tap ht).mp (tap_mono (hh j)))

theorem cap_flag (e : (B → A) ≃+ (B → A)) {h : B → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hh : ∀ j, h j ≤ t) :
    (flag e h : BProbe L I (fun _ => B → A)).cap =
      ∑ j, (tap (h j) : BProbe L I (fun _ => A)).cap := by
  rw [flag, cap_pull _ _ (Eventually.of_forall fun _ => e.surjective)]
  exact cap_tuple ht fun j => (le_tap ht).mp (tap_mono (hh j))

theorem cap_flag_mul (e : (B → A) ≃+ (B → A)) {h : B → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hh : ∀ j, h j ≤ t) (m : ℕ) :
    ((flag e h : BProbe L I (fun _ => B → A)).pull (integerMul m)).cap =
      ∑ j, ((tap (h j) : BProbe L I (fun _ => A)).pull (integerMul m)).cap := by
  rw [flag, integerMul_additive, cap_pull _ _ (Eventually.of_forall fun _ => e.surjective),
    tuple_integerMul]
  exact cap_tuple ht fun j => ((le_tap ht).mp (tap_mono (hh j))).pull ht _

theorem loss_tuple_tap (L : Series u) (I : Sector) (B A : Type)
    [Fintype B] [Finite A] [AddCommGroup A] {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    (tap t : BProbe L I (fun _ => B → A)).cap -
      ((tap t : BProbe L I (fun _ => B → A)).pull (integerMul m)).cap =
      ∑ _ : B, ((tap t : BProbe L I (fun _ => A)).cap -
        ((tap t : BProbe L I (fun _ => A)).pull (integerMul m)).cap) := by
  rw [← tuple_tap (A := A) (B := B) ht, tuple_integerMul, Finset.sum_sub_distrib,
    cap_tuple ht (fun _ => ceil_tap ht), cap_tuple ht (fun _ => (ceil_tap ht).pull ht _)]

end ProbeCalculus.BProbe

namespace Jets
open ProbeCalculus.BProbe

variable {K : Type} [Field K] [NumberField K]
variable {m n k : ℕ} [NeZero n] [NeZero m] [NeZero k] {t H U : ℝ}

def cut (K : Type) [Field K] [NumberField K] (hd : m ∣ n) (t : ℝ) :
    BProbe L I (fun _ => ModO K n) :=
  (tap t).pull (down hd)

theorem cut_le (hd : m ∣ n) (ht : 0 ≤ t) :
    (cut K hd t : BProbe L I (fun _ => ModO K n)) ≤ tap t :=
  (le_tap ht).mpr ((ceil_tap ht).pull ht _)

theorem cut_clear (hd : m ∣ n) (t : ℝ) :
    (cut K hd t : BProbe L I (fun _ => ModO K n)).pull (integerMul m) = ⊥ := by
  rw [cut, pull_pull, ← pull_zero (tap t : BProbe L I (fun _ => ModO K m))]
  refine pull_congr _ (Eventually.of_forall fun i x => ?_)
  rw [AddMonoidHom.comp_apply, integerMul_app, map_nsmul, ModO.smul_self]
  rfl

theorem cap_cut (hd : m ∣ n) (ht : 0 ≤ t) :
    (cut K hd t : BProbe L I (fun _ => ModO K n)).cap =
      t * (Module.finrank ℚ K * Real.log m) := by
  rw [cut, cap_pull _ _ (surj_down hd), cap_tap ht, ModO.card, Nat.cast_pow, Real.log_pow]

theorem tap_reduce_mul (ht : 0 ≤ t) (hd : m ∣ n)
    (c : ℕ) (hc : n = c*m) :
    (tap t : BProbe L I (fun _ => ModO K n)).pull (integerMul c) = cut K hd t := by
  rw [cut, ← tap_mul ht hd c hc]
  refine pull_congr _ (Eventually.of_forall fun i x => ?_)
  change c • x = modO n c * x
  rw [nsmul_eq_mul, map_natCast]

theorem cap_drop (ht : 0 ≤ t) (hd : m ∣ n) :
    (tap t : BProbe L I (fun _ => ModO K n)).cap -
      ((tap t : BProbe L I (fun _ => ModO K n)).pull (integerMul m)).cap =
      t * (Module.finrank ℚ K * Real.log m) := by
  obtain ⟨r, hr⟩ := hd
  have : NeZero r := ⟨right_ne_zero_of_mul (hr ▸ NeZero.ne n)⟩
  have hdr : r ∣ n := hr.symm ▸ dvd_mul_left r m
  rw [tap_reduce_mul ht hdr m hr, cap_cut hdr ht, cap_tap ht, ModO.card, Nat.cast_pow,
    Real.log_pow, hr, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (NeZero.ne m)) (Nat.cast_ne_zero.mpr (NeZero.ne r))]
  ring

theorem cap_flag_drop (e : (B → ModO K n) ≃+ (B → ModO K n)) {h : B → ℝ}
    (ht : 0 ≤ t) (h0 : ∀ j, 0 ≤ h j) (hh : ∀ j, h j ≤ t) (hd : m ∣ n) :
    (flag e h : BProbe L I (fun _ => B → ModO K n)).cap -
      ((flag e h : BProbe L I (fun _ => B → ModO K n)).pull (integerMul m)).cap =
      ∑ j, h j * (Module.finrank ℚ K * Real.log m) := by
  rw [cap_flag e ht hh, cap_flag_mul e ht hh, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => cap_drop (h0 j) hd

theorem loss_after_mul (e : (B → ModO K n) ≃+ (B → ModO K n)) {h : B → ℝ}
    (ht : 0 ≤ t) (h0 : ∀ j, 0 ≤ h j) (hh : ∀ j, h j ≤ t) (hd : m*k ∣ n) :
    (flag e h : BProbe L I (fun _ => B → ModO K n)).cap -
      ((flag e h : BProbe L I (fun _ => B → ModO K n)).pull (integerMul k)).cap =
    ((flag e h : BProbe L I (fun _ => B → ModO K n)).pull (integerMul m)).cap -
      (((flag e h : BProbe L I (fun _ => B → ModO K n)).pull
        (integerMul m)).pull (integerMul k)).cap := by
  have hm := cap_flag_drop (L := L) (I := I) e ht h0 hh ((dvd_mul_right m k).trans hd)
  have hk := cap_flag_drop (L := L) (I := I) e ht h0 hh ((dvd_mul_left k m).trans hd)
  have ha := cap_flag_drop (L := L) (I := I) e ht h0 hh hd
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (NeZero.ne m)) (Nat.cast_ne_zero.mpr (NeZero.ne k))] at ha
  simp only [mul_add, Finset.sum_add_distrib] at ha
  rw [integerMul_composite]
  linarith only [hm,hk,ha]

def tupleCut (K B : Type) [Field K] [NumberField K] [Fintype B]
    (hd : m ∣ n) (t : ℝ) : BProbe L I (fun _ => B → ModO K n) :=
  tuple (fun _ => cut K hd t)

theorem prefix_le (hd : m ∣ n) (ht : 0 ≤ t) :
    (tupleCut K B hd t : BProbe L I (fun _ => B → ModO K n)) ≤ tap t :=
  tuple_le_tap ht fun _ => (le_tap ht).mp (cut_le hd ht)

theorem prefix_clear (hd : m ∣ n) (t : ℝ) :
    (tupleCut K B hd t : BProbe L I (fun _ => B → ModO K n)).pull (integerMul m) = ⊥ := by
  rw [tupleCut, tuple_integerMul]
  apply le_bot_iff.mp
  refine Finset.sup_le fun _ _ => ?_
  rw [cut_clear hd t, pull_bot]

theorem prefix_loss (ht : 0 ≤ t) (hd : m ∣ n) :
    (tap t : BProbe L I (fun _ => B → ModO K n)).cap -
      ((tap t : BProbe L I (fun _ => B → ModO K n)).pull (integerMul m)).cap =
    (tupleCut K B hd t : BProbe L I (fun _ => B → ModO K n)).cap := by
  rw [loss_tuple_tap L I B _ ht, tupleCut,
    cap_tuple ht (fun _ => (le_tap ht).mp (cut_le hd ht))]
  exact Finset.sum_congr rfl fun _ _ => (cap_drop ht hd).trans (cap_cut hd ht).symm

theorem prefix_residual (ht : 0 ≤ t) (hd : m*k ∣ n) :
    (tap t : BProbe L I (fun _ => B → ModO K n)).cap -
      ((tap t : BProbe L I (fun _ => B → ModO K n)).pull (integerMul k)).cap =
    ((tupleCut K B hd t : BProbe L I (fun _ => B → ModO K n)).pull (integerMul m)).cap -
      (((tupleCut K B hd t : BProbe L I (fun _ => B → ModO K n)).pull
        (integerMul m)).pull (integerMul k)).cap := by
  rw [integerMul_composite, prefix_clear hd, cap_bot, sub_zero,
    loss_tuple_tap L I B _ ht, tupleCut, tuple_integerMul,
    cap_tuple ht (fun _ => ((le_tap ht).mp (cut_le hd ht)).pull ht _)]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [cap_drop ht ((dvd_mul_left k m).trans hd), cut, integerMul_additive,
    cap_pull _ _ (surj_down hd), tap_reduce_mul ht (dvd_mul_left k m) m rfl,
    cap_cut _ ht]

/-- 去掉共同前缀 m。固定小读数 N 只需由乘 m 的大读数提供，且被额外因子 k 清掉。 -/
theorem extend_prefix (hd : m*k ∣ n) (hu : 0 ≤ U) (hU : U ≤ H)
    (e : (B → ModO K n) ≃+ (B → ModO K n)) {h : B → ℝ}
    (h0 : ∀ j, 0 ≤ h j) (hh : ∀ j, h j ≤ U)
    {M N : BProbe L I (fun _ => B → ModO K n)} (hm : M ≤ tap H)
    (hn : N ≤ M.pull (integerMul m)) (hk : N.pull (integerMul k) = ⊥) :
    (N ⊓ flag e h).cap ≤
      (Capacity.Pull.common (tupleCut K B ((dvd_mul_right m k).trans hd) H)
        M (flag e h) (tupleCut K B hd U)).cap -
      (tupleCut K B ((dvd_mul_right m k).trans hd) H :
        BProbe L I (fun _ => B → ModO K n)).cap := by
  let φ := pullModel L I (X := fun _ => B → ModO K n) (integerMul m)
  let ψ := pullModel L I (X := fun _ => B → ModO K n) (integerMul k)
  have hp : m ∣ n := (dvd_mul_right m k).trans hd
  have hA := flag_le (L := L) (I := I) e hu hh
  have hT := prefix_le (L := L) (I := I) (K := K) (B := B) hd hu
  have hH := hu.trans hU
  exact φ.extend ψ (D := tap H) (U := tap U)
    (prefix_clear hp H) (prefix_le hp hH) (prefix_loss hH hp).le hm
    (hA.trans (tap_mono hU)) (hT.trans (tap_mono hU)) hn hk (integerMul_le (flag e h) m) hA
    ((integerMul_le (tupleCut K B hd U) m).trans hT) (loss_after_mul e hu h0 hh hd).le
    (prefix_residual hu hd).le

end Jets
end OAI.NumberTheory.Beal
end
end FileGBProduct

section FileGBPacket
/-!
# 由谱带到任意共同模数上的坐标读数

在一份足够大的公开局部框架上做全部计算。
每次只反拉低读数，并且明示不同矩形间的单向增量。
Extends OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section

namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter NumberField
open Goldbach.Arithmetic

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {A Y : Type} [Finite A] [Finite Y] [AddCommGroup A] [AddCommGroup Y]

namespace ProbeCalculus.BProbe

theorem pull_neg (Q : BProbe L I (fun _ => A)) (f : ∀ _ : ι, Y →+ A) :
    Q.pull (-f) = Q.pull f := by
  refine eq_semantic fun W x hx => ?_
  rw [has_pull, has_pull, and_iff_right hx, and_iff_right hx]
  change W.Has Q.raw (-(fun i w => f i (x i w))) ↔ _
  constructor
  · intro h
    simpa only [neg_neg] using h.neg
  · exact fun h => h.neg

def reader (Q : ℕ → BProbe L I (fun _ => A)) (h : Monotone Q) :
    Layers.Reader (Y →+ A) (BProbe L I (fun _ => Y)) where
  get n f := (Q n).pull (fun _ => f)
  lower hmn _ := pull_mono _ (h hmn)
  add n f g := pull_add_le (Q n) (fun _ => f) (fun _ => g)
  neg n f := pull_neg (Q n) (fun _ => f)

def supplied (Q : BProbe L I (fun _ => A)) (W : BProbe L I (fun _ => Y)) :
    AddSubgroup (Y →+ A) :=
  AddSubgroup.ofSub {f | Q.pull (fun _ => f) ≤ W}
    ⟨0, (pull_zero Q).trans_le bot_le⟩ fun f hf g hg =>
      (pull_add_le Q (fun _ => f) (-(fun _ => g))).trans
        (sup_le hf ((pull_neg Q (fun _ => g)).trans_le hg))

theorem supplied_correct {Q : BProbe L I (fun _ => A)} {W : BProbe L I (fun _ => Y)}
    {x y : Y →+ A} (h : x-y ∈ Q.supplied W) :
    Q.pull (fun _ => x) ≤ Q.pull (fun _ => y) ⊔ W := by
  have he : (fun _ : ι => x) = (fun _ => y) + (fun _ => x-y) := by
    funext
    exact (sub_add_cancel x y).symm.trans (add_comm ..)
  rw [he]
  exact (pull_add_le _ _ _).trans (sup_le_sup_left h _)

theorem supplied_of_tap {Q : BProbe L I (fun _ => A)} {W : BProbe L I (fun _ => Y)}
    {x : Y →+ A} {t : ℝ} (ht : 0 ≤ t) (hq : Q.Ceil t)
    (hx : (tap t).pull (fun _ => x) ≤ W) : x ∈ Q.supplied W :=
  (pull_mono _ ((le_tap ht).mpr hq)).trans hx

theorem step_pull (Q R : BProbe L I (fun _ => A)) (f : ∀ _ : ι, Y →+ A)
    (h : R ≤ Q) :
    (sizeModel L I (fun _ => Y)).rise (Q.pull f) (R.pull f) ≤ Q.cap - R.cap := by
  exact (defect_pull_le f Q R).trans_eq (defect_of_ge h)

end ProbeCalculus.BProbe

namespace Jets
open ProbeCalculus.BProbe

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K} {n : ℕ} [NeZero n]
variable {m j r : ℕ} {s : Slot p K} {f g : Strip b}
variable {D : Band} {t H U : ℝ}

namespace Frame
variable (T : Frame L P b) (I : Sector) (hd : p.val ^ b.n ∣ n)

def liftProbe (Q : BProbe L I T.X) : BProbe L I (fun _ => ModO K n) :=
  (Q.pull T.lit).pull (down hd)

theorem liftProbe_mono {Q R : BProbe L I T.X} (h : Q ≤ R) :
    T.liftProbe I hd Q ≤ T.liftProbe I hd R :=
  pull_mono _ (pull_mono _ h)

theorem liftProbe_le {Q : BProbe L I T.X} (ht : 0 ≤ t) (h : Q.Ceil t) :
    T.liftProbe I hd Q ≤ tap t :=
  (le_tap ht).mpr ((h.pull ht _).pull ht _)

theorem liftProbe_mul (Q : BProbe L I T.X) (c : ℕ) :
    (T.liftProbe I hd Q).pull (integerMul c) = T.liftProbe I hd (T.C.star (c : P.R) Q) := by
  have he : (integerMul c : ∀ _ : ι, ModO K n →+ ModO K n) = mulBy (c : 𝓞 K) := by
    funext i
    apply AddMonoidHom.ext
    intro x
    change c • x = modO n c * x
    rw [nsmul_eq_mul, map_natCast]
  rw [he, liftProbe, down_mulBy, lit_mulBy, map_natCast]
  rfl

theorem liftProbe_cap {Q : BProbe L I T.X} (hs : g.Simple) (hq : Q ≤ T.F I g) :
    (T.liftProbe I hd Q).cap = Q.cap := by
  rw [liftProbe, cap_pull _ _ (surj_down hd), T.cap_lit hs hq]

theorem cap_single (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (g : Strip b) :
    (T.jet I s j g).cap = (j : ℝ) * g.area := by
  let F := T.slotModel I (Strip.period p 1 one_pos) (fun _ : Unit => s)
  exact F.cap_jet (i := ()) hs (j := j) (by change j ≤ b.n / 2; omega) g

theorem jet_order (hs : s.1 ≤ b.shifts) (hr : r ≤ j) (hj : 2*j ≤ b.n) (g : Strip b) :
    T.jet I s r g ≤ T.jet I s j g := by
  let F := T.slotModel I (Strip.period p 1 one_pos) (fun _ : Unit => s)
  exact F.jet_le (i := ()) hs hr (by change j ≤ b.n / 2; omega) g

def capped (s : Slot p K) (m : ℕ) (g : Strip b) (j : ℕ) :
    BProbe L I (fun _ => ModO K n) := T.liftProbe I hd (T.jet I s (min j m) g)

theorem capped_mono (hs : s.1 ≤ b.shifts) (hm : 2*m ≤ b.n) (g : Strip b) :
    Monotone (T.capped I hd s m g) := by
  intro i j hij
  exact T.liftProbe_mono I hd (T.jet_order I hs
    (min_le_min_right _ hij) (by have := min_le_right j m; omega) g)

def rowReader (Y : Type) [Finite Y] [AddCommGroup Y]
    (hs : s.1 ≤ b.shifts) (hm : 2*m ≤ b.n) (g : Strip b) :
    Layers.Reader (Y →+ ModO K n) (BProbe L I (fun _ => Y)) :=
  reader (T.capped I hd s m g) (T.capped_mono I hd hs hm g)

theorem rowReader_apply (hs : s.1 ≤ b.shifts) (hm : 2*m ≤ b.n) (g : Strip b)
    (hj : j ≤ m) (x : Y →+ ModO K n) :
    (T.rowReader I hd Y hs hm g).get j x =
      (T.liftProbe I hd (T.jet I s j g)).pull (fun _ => x) := by
  change (T.liftProbe I hd (T.jet I s (min j m) g)).pull _ = _
  rw [min_eq_left hj]

theorem step_slot (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n)
    (hg : g.Simple) (hf : f.Simple) (he : f ≤ g) (x : Y →+ ModO K n) :
    (sizeModel L I (fun _ => Y)).rise
      ((T.liftProbe I hd (T.jet I s j g)).pull (fun _ => x))
      ((T.liftProbe I hd (T.jet I s j f)).pull (fun _ => x)) ≤
      (j : ℝ) * g.area - (j : ℝ) * f.area := by
  refine (step_pull _ _ _ (T.liftProbe_mono I hd (T.jet_mono I s j he))).trans_eq ?_
  rw [T.liftProbe_cap I hd hg (T.jet_le I s j g), T.liftProbe_cap I hd hf (T.jet_le I s j f),
    T.cap_single I hs hj g, T.cap_single I hs hj f]

variable {α δ : Type*} {E : Finset δ} {S : δ → Finset α} {σ : δ → α → Slot p K}
variable {q : δ → α → ℕ} {v w : δ → Strip b}

/-- 各个小带上可以有不同的槽和不同阶数。 -/
def packet (E : Finset δ) (S : δ → Finset α) (σ : δ → α → Slot p K)
    (q : δ → α → ℕ) (v : δ → Strip b) : BProbe L I T.X :=
  E.sup fun d => T.varied I (S d) (σ d) (q d) (v d)

theorem packet_ceiling (ht : 0 ≤ t) (hv : ∀ d ∈ E, (v d).Ceil t) :
    T.liftProbe I hd (T.packet I E S σ q v) ≤ tap t :=
  T.liftProbe_le I hd ht (ceil_finset_sup ht fun d h =>
    (T.ceil_F I (v d) (hv d h)).of_le (T.varied_le I (S d) (σ d) (q d) (v d)))

theorem packet_jet {d : δ} {i : α} (he : d ∈ E) (hi : i ∈ S d) :
    T.liftProbe I hd (T.jet I (σ d i) (q d i) (v d)) ≤
      T.liftProbe I hd (T.packet I E S σ q v) :=
  T.liftProbe_mono I hd ((Finset.le_sup (f := fun k => T.jet I (σ d k) (q d k) (v d)) hi).trans
    (Finset.le_sup (f := fun e => T.varied I (S e) (σ e) (q e) (v e)) he))

theorem liftProbe_split {Q : δ → BProbe L I T.X}
    (hv : (E.sup v).Simple) (hdisj : (E : Set δ).Pairwise fun d e => Disjoint (v d) (v e))
    (hle : ∀ d ∈ E, Q d ≤ T.F I (v d)) :
    (T.liftProbe I hd (E.sup Q)).cap = ∑ d ∈ E, (Q d).cap := by
  rw [T.liftProbe_cap I hd hv (T.le_F_sup v Q hle)]
  exact T.additive_split v Q hle hdisj

theorem packet_zero (hc : ∀ d ∈ E, T.C.star (m : P.R)
    (T.varied I (S d) (σ d) (q d) (v d)) = ⊥) :
    (T.liftProbe I hd (T.packet I E S σ q v)).pull (integerMul m) = ⊥ := by
  rw [T.liftProbe_mul, packet, Coeff.star_finset_sup, liftProbe, pull_finset_sup,
    pull_finset_sup]
  refine le_bot_iff.mp (Finset.sup_le fun d he => ?_)
  rw [hc d he, pull_bot, pull_bot]

theorem packet_raise (hc : ∀ d ∈ E, T.varied I (S d) (σ d) (q d) (v d) ≤
    T.C.star (m : P.R) (T.varied I (S d) (σ d) (q d) (w d))) :
    T.liftProbe I hd (T.packet I E S σ q v) ≤
    (T.liftProbe I hd (T.packet I E S σ q w)).pull (integerMul m) := by
  rw [T.liftProbe_mul, packet, packet, Coeff.star_finset_sup]
  exact T.liftProbe_mono I hd (Finset.sup_mono_fun hc)

theorem packet_unit {c m : ℕ} (hu : Nat.Coprime c (p.val ^ b.n)) :
    (T.liftProbe I hd (T.packet I E S σ q v)).pull (integerMul (c*m)) =
      (T.liftProbe I hd (T.packet I E S σ q v)).pull (integerMul m) := by
  let Q := (T.packet I E S σ q v).pull T.lit
  have H : Q.pull (integerMul c) = Q := by
    apply eq_of_cap_le (integerMul_le Q c)
    apply le_of_eq
    symm
    apply cap_pull
    refine Eventually.of_forall fun _ y => ?_
    obtain ⟨a,d,hab⟩ := hu.cast (R := ModO K (p.val ^ b.n))
    refine ⟨a*y, ?_⟩
    rw [ModO.cast_self, mul_zero, add_zero] at hab
    rw [integerMul_app, nsmul_eq_mul, ← mul_assoc, mul_comm _ a, hab, one_mul]
  rw [← integerMul_composite]
  change ((Q.pull (down hd)).pull _).pull _ = (Q.pull (down hd)).pull _
  rw [integerMul_additive Q, H]

variable [LinearOrder α]
variable {D₀ : δ → Band}

theorem cap_packet
    (hv : (E.sup v).Simple) (hdisj : (E : Set δ).Pairwise fun d e => Disjoint (v d) (v e))
    (hs : ∀ d ∈ E, ∀ i ∈ S d, (σ d i).1 ≤ b.shifts)
    (hi : ∀ d ∈ E, Set.InjOn (σ d) ↑(S d))
    (hm : 1 ≤ m) (hl : 2*m ≤ b.n) (hq : ∀ d ∈ E, ∀ i ∈ S d, q d i ≤ m)
    (he : ∀ d ∈ E, (v d).High (D₀ d)
      (((m+m-1:ℕ) : ℝ) * P.contacts (S d) (σ d))) :
    (T.liftProbe I hd (T.packet I E S σ q v)).cap =
      ∑ d ∈ E, ((∑ i ∈ S d, (q d i : ℝ)) * (v d).area - (D₀ d).width *
        ∑ i ∈ S d, ∑ k ∈ (S d).filter (· < i),
          (q d i : ℝ) * ((q d k : ℝ) * P.w (σ d i) (P.eta (σ d k)))) := by
  rw [packet, T.liftProbe_split I hd hv hdisj
    (fun d _ => T.varied_le I (S d) (σ d) (q d) (v d))]
  exact Finset.sum_congr rfl fun d he' =>
    T.cap_varied I (hs d he') (hi d he') hm hl (hq d he') (he d he')

theorem charge_packet {c : ℕ} (hc : 0 < c) (ht : 0 ≤ t) (hH : t ≤ H)
    (hv : ∀ d ∈ E, (v d).Flat (D₀ d) H)
    (hg : (E.sup (fun d => (v d).cool t)).Simple)
    (hdisj : (E : Set δ).Pairwise fun d e => Disjoint ((v d).cool t) ((v e).cool t))
    (hs : ∀ d ∈ E, ∀ i ∈ S d, (σ d i).1 ≤ b.shifts)
    (hi : ∀ d ∈ E, Set.InjOn (σ d) ↑(S d))
    (hm : 1 ≤ m) (hl : 2*m ≤ b.n) (hq : ∀ d ∈ E, ∀ i ∈ S d, q d i ≤ m)
    (he : ∀ d ∈ E, ((m+m-1:ℕ) : ℝ) * P.contacts (S d) (σ d) +
        ((m+j-1:ℕ) : ℝ) * ∑ i ∈ S d, P.w (σ d i) c ≤ (D₀ d).lo * (H-t)) :
    ((T.liftProbe I hd (T.packet I E S σ q v)).pull (integerMul (c^j))).defect (tap t) =
      ∑ d ∈ E, ((∑ i ∈ S d, (q d i : ℝ)) * ((D₀ d).len * (H-t)) - (D₀ d).width *
        ((∑ i ∈ S d, ∑ k ∈ (S d).filter (· < i),
          (q d i : ℝ) * ((q d k : ℝ) * P.w (σ d i) (P.eta (σ d k)))) +
          ∑ i ∈ S d, (q d i : ℝ) * P.w (σ d i) ((c : P.R)^j))) := by
  let g' := fun d => (v d).cool t
  let Q := fun d => T.C.star ((c : P.R)^j) (T.varied I (S d) (σ d) (q d) (g' d))
  have hle (d) (_ : d ∈ E) : Q d ≤ T.F I (g' d) :=
    (T.C.star_mono _ (T.varied_le I (S d) (σ d) (q d) (g' d))).trans
      (T.C.star_le (T.stable_F I (g' d)) _)
  have heq : ((T.liftProbe I hd (T.packet I E S σ q v)).pull (integerMul (c^j))).cool t =
      T.liftProbe I hd (E.sup Q) := by
    rw [T.liftProbe_mul, Nat.cast_pow, liftProbe, liftProbe, cool_pull, cool_pull, Coeff.cool_star,
      packet, cool_finset_sup, Coeff.star_finset_sup]
    simp only [Q, g', T.varied_cool I _ _ _ _ ht]
  rw [rise_cool _ ht, heq, T.liftProbe_split I hd hg hdisj hle]
  refine Finset.sum_congr rfl fun d h => ?_
  have hf := (hv d h).drop_height ht hH
  have hn (i : α) (_ : i ∈ S d) : P.ev (σ d i) (c : P.R) ≠ 0 := by
    rw [map_natCast]
    exact_mod_cast hc.ne'
  unfold Q g'
  rw [T.weighted_varied I (hs d h) (hi d h) hm hl (hq d h) hn
    (hf.depth_floor.mono (he d h)), hf.area]

omit [LinearOrder α] in
theorem head_supplied {d : δ} {i : α} (he : d ∈ E) (hi : i ∈ S d)
    {x y : Y →+ ModO K n} {W : BProbe L I (fun _ => Y)}
    (hy : x-y ∈ (T.liftProbe I hd (T.jet I (σ d i) (q d i) (v d))).supplied W) :
    (T.liftProbe I hd (T.jet I (σ d i) (q d i) (v d))).pull (fun _ => x) ≤
      (T.liftProbe I hd (T.packet I E S σ q v)).pull (fun _ => y) ⊔ W :=
  (supplied_correct hy).trans (sup_le_sup_right (pull_mono _ (T.packet_jet I hd he hi)) _)

end Frame
end Jets
end OAI.NumberTheory.Beal
end
end FileGBPacket

section FileGBAssemble
/-!
# 共用前缀上的多行局部不等式

把独立输入的各槽按同一组主元排列。中间读数之前只需知道早先坐标。
高段各槽分别支付增量，低段按主元合并后扣除全部接触。
-/

noncomputable section
namespace OAI.NumberTheory.Beal

open ProbeCalculus Cone Filter NumberField
open Goldbach.Arithmetic

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {B D J : Type} [Fintype B] [Fintype D] [Fintype J]
variable {A : Type} [Finite A] [AddCommGroup A]

namespace ProbeCalculus.BProbe

theorem tuple_increasing {q r : B → BProbe L I (fun _ => A)} (h : ∀ j, q j ≤ r j) :
    tuple q ≤ tuple r :=
  Finset.sup_mono_fun fun j _ => pull_mono _ (h j)

theorem tuple_killed {q : B → BProbe L I (fun _ => A)}
    (m : ℕ) (h : ∀ j, (q j).pull (integerMul m) = ⊥) :
    (tuple q).pull (integerMul m) = ⊥ := by
  rw [tuple_integerMul]
  refine le_bot_iff.mp (Finset.sup_le fun j _ => ?_)
  change ((q j).pull (integerMul m)).pull (atCoord j) ≤ ⊥
  rw [h j, pull_bot]

def valueAt (e : (B → A) ≃+ (B → A)) (j : B) : (B → A) →+ A where
  toFun x := e x j
  map_zero' := by rw [map_zero]; rfl
  map_add' x y := by rw [map_add]; rfl

theorem flag_coord (e : (B → A) ≃+ (B → A)) (h : B → ℝ) (j : B) :
    (tap (h j)).pull (fun _ => valueAt e j) ≤
      (flag e h : BProbe L I (fun _ => B → A)) := by
  have hd := pull_mono (fun _ => e.toAddMonoidHom)
    (coord_le_tuple (fun k => (tap (h k) : BProbe L I (fun _ => A))) j)
  rw [pull_pull] at hd
  exact hd

theorem image_integer (Q : BProbe L I (fun _ => A)) (c : ℕ)
    (x : (B → A) →+ A) :
    Q.pull (fun _ => c • x) = (Q.pull (integerMul c)).pull (fun _ => x) := by
  rw [pull_pull]
  exact pull_congr _ (Eventually.of_forall fun _ _ => rfl)

theorem flag_lift {Q : BProbe L I (fun _ => A)}
    {e : (B → A) ≃+ (B → A)} {h : B → ℝ} {j : B} {t : ℝ}
    (ht : 0 ≤ t) (hh : t ≤ h j) (hq : Q.Ceil t) :
    valueAt e j ∈ Q.supplied (flag e h) :=
  supplied_of_tap ht hq
    ((pull_mono _ (tap_mono hh)).trans (flag_coord e h j))

theorem tuple_cost {x : B → BProbe L I (fun _ => A)}
    {t : ℝ} (ht : 0 ≤ t) (hx : ∀ i, (x i).Ceil t)
    (W : B → ℝ) (C : B → ℝ) (he : ∀ i, (x i).cap = W i - C i) :
    (tuple x).cap = (∑ i, W i) - ∑ i, C i := by
  rw [cap_tuple ht hx, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => he _

theorem tuple_cover
    (N : B → BProbe L I (fun _ => A)) (p : B → J → BProbe L I (fun _ => A))
    (f : D → J → BProbe L I (fun _ => B → A))
    (hn : ∀ i, N i ≤ Finset.univ.sup (p i))
    (hl : ∀ j, tuple (fun i => p i j) ≤ Finset.univ.sup (fun d => f d j)) :
    tuple N ≤ Finset.univ.sup fun d => Finset.univ.sup (f d) := by
  refine Finset.sup_le fun i _ => ?_
  refine (pull_mono _ (hn i)).trans ?_
  rw [pull_finset_sup]
  refine Finset.sup_le fun j _ => ?_
  refine (coord_le_tuple (fun k => p k j) i).trans ((hl j).trans ?_)
  exact Finset.sup_le fun d _ => Finset.le_sup_of_le (Finset.mem_univ d)
    (Finset.le_sup (Finset.mem_univ j))

theorem lift_row (q r : BProbe L I (fun _ => A))
    (e : (B → A) ≃+ (B → A)) (h : B → ℝ) (c : ℕ)
    (j : B) (x : (B → A) →+ A)
    (hqr : q ≤ r) (hc : x - c • valueAt e j ∈ q.supplied (flag e h)) :
    q.pull (fun _ => x) ≤
      (r.pull (integerMul c)).pull (fun _ => valueAt e j) ⊔ flag e h := by
  refine (supplied_correct hc).trans (sup_le_sup_right ?_ _)
  rw [image_integer]
  exact pull_mono _ (pull_mono _ hqr)

theorem grouped_cost
    (N : B → BProbe L I (fun _ => A)) (p : B → J → BProbe L I (fun _ => A))
    (f g : D → J → BProbe L I (fun _ => A))
    (e : (B → A) ≃+ (B → A)) (h : B → ℝ) (y : D → B)
    (c : ℕ) (x : D → J → (B → A) →+ A)
    (W V : D → J → ℝ) (R : D → ℝ) (Z C : B → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (hx : ∀ i, (N i).Ceil t)
    (hN : ∀ i, (N i).cap = Z i - C i)
    (hw : (∑ i, Z i) = ∑ d, ∑ j, W d j)
    (hn : ∀ i, N i ≤ Finset.univ.sup (p i))
    (hl : ∀ j, tuple (fun i => p i j) ≤
      Finset.univ.sup (fun d => (f d j).pull (fun _ => x d j)))
    (hc : ∀ d j, x d j - c • valueAt e (y d) ∈ (g d j).supplied (flag e h))
    (hi : ∀ d j, g d j ≤ f d j)
    (hs : ∀ d j, (f d j).cap - (g d j).cap ≤ W d j - V d j)
    (hr : ∀ d, ((Finset.univ.sup (g d)).pull (integerMul c)).defect (tap (h (y d))) ≤
      (∑ j, V d j) - R d) :
    (∑ d, R d) - ∑ i, C i ≤ (tuple N ⊓ flag e h).cap := by
  let v := sizeModel L I (fun _ => B → A)
  let F := fun d j => (f d j).pull (fun _ => x d j)
  let G := fun d j => (g d j).pull (fun _ => x d j)
  let df := fun d => (tap (h (y d)) : BProbe L I (fun _ => A)).pull
    (fun _ => valueAt e (y d))
  let rf := fun d => ((Finset.univ.sup (g d)).pull (integerMul c)).pull
    (fun _ => valueAt e (y d))
  have hsize := tuple_cost ht hx Z C hN
  rw [hw] at hsize
  refine v.triangular Finset.univ (fun _ => Finset.univ) F G (tuple N) (flag e h) df rf
    W V R (∑ i, C i) (tuple_cover N p F hn hl) hsize.ge
    (fun d _ => flag_coord e h (y d)) ?_ ?_ ?_
  · exact fun d _ j _ => lift_row _ _ e h c (y d) (x d j)
      (Finset.le_sup (Finset.mem_univ j)) (hc d j)
  · exact fun d _ j _ => (step_pull _ _ _ (hi d j)).trans (hs d j)
  · intro d _
    exact (defect_pull_le (fun _ => valueAt e (y d))
      ((Finset.univ.sup (g d)).pull (integerMul c)) (tap (h (y d)))).trans (hr d)

end ProbeCalculus.BProbe

namespace Jets
open ProbeCalculus.BProbe

variable {K : Type} [Field K] [NumberField K]
variable {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k] {t H U : ℝ}

/-- L 是同一局部系统，M 和 N 分别是高、低两组标量读数。
    输入不必被精确地写为各槽的并，下方只要求逐槽提供。 -/
theorem common_bound
    (hd : m*k ∣ n) (hu : 0 ≤ U) (hU : U ≤ H)
    (e : (B → ModO K n) ≃+ (B → ModO K n)) (h : B → ℝ)
    (h0 : ∀ j, 0 ≤ h j) (hh : ∀ j, h j ≤ U)
    (M N : B → BProbe L I (fun _ => ModO K n))
    (p : B → J → BProbe L I (fun _ => ModO K n))
    (f g : D → J → BProbe L I (fun _ => ModO K n)) (y : D → B)
    (c : ℕ) (x : D → J → (B → ModO K n) →+ ModO K n)
    (W V : D → J → ℝ) (R : D → ℝ) (Z C : B → ℝ)
    (hm : ∀ i, (M i).Ceil H) (hraise : ∀ i, N i ≤ (M i).pull (integerMul m))
    (hkill : ∀ i, (N i).pull (integerMul k) = ⊥)
    (ht : 0 ≤ t) (hx : ∀ i, (N i).Ceil t)
    (hN : ∀ i, (N i).cap = Z i - C i)
    (hw : (∑ i, Z i) = ∑ d, ∑ j, W d j)
    (hn : ∀ i, N i ≤ Finset.univ.sup (p i))
    (hl : ∀ j, tuple (fun i => p i j) ≤
      Finset.univ.sup (fun d => (f d j).pull (fun _ => x d j)))
    (hc : ∀ d j, x d j - c • valueAt e (y d) ∈ (g d j).supplied (flag e h))
    (hi : ∀ d j, g d j ≤ f d j)
    (hs : ∀ d j, (f d j).cap - (g d j).cap ≤ W d j - V d j)
    (hr : ∀ d, ((Finset.univ.sup (g d)).pull (integerMul c)).defect (tap (h (y d))) ≤
      (∑ j, V d j) - R d) :
    (∑ d, R d) - ∑ i, C i ≤
      (Capacity.Pull.common (tupleCut K B ((dvd_mul_right m k).trans hd) H)
        (tuple M) (flag e h) (tupleCut K B hd U)).cap -
      (tupleCut K B ((dvd_mul_right m k).trans hd) H :
        BProbe L I (fun _ => B → ModO K n)).cap := by
  refine (grouped_cost N p f g e h y c x W V R Z C ht hx hN hw hn hl hc hi hs hr).trans
    (extend_prefix hd hu hU e h0 hh (tuple_le_tap (hu.trans hU) hm) ?_
      (tuple_killed k hkill))
  rw [tuple_integerMul]
  exact tuple_increasing hraise

end Jets
end OAI.NumberTheory.Beal
end
end FileGBAssemble

section FileGBGrid
/-!
# 从一张有限频率表构造实际读数

行是互不相交的基带，列是局部素位和次数组成的槽。
每行允许独立的槽枚举。零阶保留为零，以便统一网格。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets

open ProbeCalculus Cone Filter NumberField Finset
open ProbeCalculus.BProbe

structure Table (p : Nat.Primes) (K : Type) [Field K] [NumberField K] (D A : Type) where
  band : D → Band
  pos : D → A → Slot p K
  uniq : ∀ d, Function.Injective (pos d)
  whole : Band
  single : Period p whole
  inside : ∀ d, band d ≤ whole
  sep : ∀ d e, d ≠ e → Disjoint (band d : Set ℝ) (band e : Set ℝ)

namespace Table

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {p : Nat.Primes}
variable {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
variable {D A : Type} (G : Table p K D A) (T : Frame L P b) (I : Sector)
variable {r n : ℕ} [NeZero n] (hd : p.val ^ b.n ∣ n) {t h : ℝ}

def fits (b : Budget p) (h : ℝ) : Prop :=
  0 ≤ h ∧ ∀ d, (G.band d).hi * h ≤ b.energy

def legal (b : Budget p) : Prop :=
  ∀ d a, (G.pos d a).1 ≤ b.shifts

def rect (b : Budget p) (h : ℝ) (d : D) := Strip.rect b (G.band d) h

theorem flat (hf : G.fits b h) (d : D) : (G.rect b h d).Flat (G.band d) h :=
  Strip.rect_flat hf.1 (hf.2 d)

theorem restrict (hf : G.fits b h) (ht : 0 ≤ t) (hle : t ≤ h) : G.fits b t :=
  ⟨ht,fun d => (mul_le_mul_of_nonneg_left hle (G.band d).hi_pos.le).trans (hf.2 d)⟩

theorem rect_le (hf : G.fits b h) (ht : 0 ≤ t) (hle : t ≤ h) (d : D) :
    G.rect b t d ≤ G.rect b h d :=
  (Strip.le_rect hf.1).mpr ⟨(G.flat (G.restrict hf ht hle) d).onBand,
    (G.flat (G.restrict hf ht hle) d).ceil.mono hle⟩

theorem rect_simple (hf : G.fits b h) (d : D) : (G.rect b h d).Simple :=
  ⟨G.whole,G.single,(G.flat hf d).onBand.mono (G.inside d)⟩

def entry (q : D → A → ℕ) (h : ℝ) (i : D × A) : BProbe L I (fun _ => ModO K n) :=
  T.liftProbe I hd (T.jet I (G.pos i.1 i.2) (q i.1 i.2) (G.rect b h i.1))

def mass (q : D → A → ℕ) (h : ℝ) (i : D × A) : ℝ :=
  (q i.1 i.2 : ℝ) * ((G.band i.1).len*h)

theorem entry_ceiling (q : D → A → ℕ) (hf : G.fits b h) (i : D × A) :
    (G.entry T I hd q h i).Ceil h :=
  (le_tap hf.1).mp <| T.liftProbe_le I hd hf.1 <|
    (T.ceil_F I _ (G.flat hf i.1).ceil).of_le (T.jet_le I _ _ _)

theorem entry_cap {q : D → A → ℕ} (hl : G.legal b)
    (hq : ∀ d a, 2*q d a ≤ b.n) (hf : G.fits b h) (i : D × A) :
    (G.entry T I hd q h i).cap = G.mass q h i := by
  rw [entry,T.liftProbe_cap I hd (G.rect_simple hf i.1) (T.jet_le I _ _ _),
    T.cap_single I (hl _ _) (hq _ _),(G.flat hf i.1).area,mass]

theorem entry_increasing (q : D → A → ℕ) (hf : G.fits b h)
    (ht : 0 ≤ t) (hle : t ≤ h) (i : D × A) :
    G.entry T I hd q t i ≤ G.entry T I hd q h i :=
  T.liftProbe_mono I hd (T.jet_mono I _ _ (G.rect_le hf ht hle i.1))

variable [Fintype D] [Fintype A]

def bundle (q : D → A → ℕ) (h : ℝ) : BProbe L I (fun _ => ModO K n) :=
  T.liftProbe I hd (T.packet I univ (fun _ => univ) G.pos q (G.rect b h))

theorem bundle_entries (q : D → A → ℕ) (h : ℝ) :
    G.bundle T I hd q h = univ.sup (G.entry T I hd q h) := by
  rw [bundle,Frame.liftProbe,Frame.packet,pull_finset_sup,pull_finset_sup,
    ← univ_product_univ,sup_product_left]
  refine Finset.sup_congr rfl fun d _ => ?_
  rw [Frame.varied,pull_finset_sup,pull_finset_sup]
  rfl

theorem bundle_ceiling (q : D → A → ℕ) (hf : G.fits b h) :
    (G.bundle T I hd q h).Ceil h :=
  (le_tap hf.1).mp (T.packet_ceiling I hd hf.1 fun d _ => (G.flat hf d).ceil)

omit [Fintype A] in
theorem simple_of_flat {v : D → Strip b} (hw : 0 ≤ h)
    (hv : ∀ d, (v d).Flat (G.band d) h) : (univ.sup v).Simple := by
  have hs : univ.sup v ≤ Strip.rect b G.whole h :=
    Finset.sup_le fun d _ => (Strip.le_rect hw).mpr
      ⟨(hv d).onBand.mono (G.inside d),(hv d).ceil⟩
  exact ⟨G.whole,G.single,((Strip.le_rect hw).mp hs).1⟩

omit [Fintype A] in
theorem apart_of_flat {v : D → Strip b} (hv : ∀ d, (v d).Flat (G.band d) h) :
    (↑(univ : Finset D) : Set D).Pairwise fun d e => Disjoint (v d) (v e) :=
  fun d _ e _ h => (hv d).onBand.disjoint (hv e).onBand (G.sep d e h)

theorem bundle_up {q : D → A → ℕ} (hl : G.legal b)
    (hq : ∀ d a, 2*q d a ≤ b.n) (hf : G.fits b h) (hF : G.fits b t)
    (j : ℕ) (he : ∀ d a, ((q d a+j-1:ℕ):ℝ) * threshold p (G.pos d a).1 ≤
        (G.band d).lo * (h-t)) :
    G.bundle T I hd q t ≤ (G.bundle T I hd q h).pull (integerMul (p.val^j)) := by
  refine T.packet_raise I hd fun d _ => ?_
  rw [Nat.cast_pow]
  exact T.varied_raise I (fun a _ => hl d a) (fun a _ => hq d a) j
    (G.flat hF d) (G.flat hf d) (fun a _ => he d a)

theorem bundle_clear {q : D → A → ℕ} (hl : G.legal b)
    (hq : ∀ d a, 2*q d a ≤ b.n) (hf : G.fits b h)
    (k : ℕ) (ν : D → A → ℕ)
    (he : ∀ d a, (G.band d).hi * h ≤ (ν d a:ℝ)*threshold p (G.pos d a).1)
    (hk : ∀ d a, q d a+ν d a-1 ≤ k) :
    (G.bundle T I hd q h).pull (integerMul (p.val^k)) = ⊥ := by
  refine T.packet_zero I hd fun d _ => ?_
  rw [Nat.cast_pow]
  exact T.varied_clear I (fun a _ => hl d a) (fun a _ => hq d a)
    (G.flat hf d) (ν d) (fun a _ => he d a) (fun a _ => hk d a)

theorem sum_mass (q : D → A → ℕ) (h : ℝ) :
    ∑ i, G.mass q h i = ∑ d, (∑ a, (q d a:ℝ))*((G.band d).len*h) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun d _ =>
    (Finset.sum_mul univ (fun a => (q d a:ℝ)) ((G.band d).len*h)).symm

variable [LinearOrder A]

def pair (P : Prism p K) (q : D → A → ℕ) (d : D) : ℝ :=
  ∑ a, ∑ i ∈ univ.filter (· < a),
    (q d a:ℝ) * ((q d i:ℝ) * P.w (G.pos d a) (P.eta (G.pos d i)))

def cross (P : Prism p K) (q : D → A → ℕ) : ℝ :=
  ∑ d, (G.band d).width * G.pair P q d

def gain (P : Prism p K) (q : D → A → ℕ) (t : ℝ) (c : ℕ) : ℝ :=
  ∑ d, ((∑ a, (q d a:ℝ)) * ((G.band d).len*t) + (G.band d).width *
    (G.pair P q d + ∑ a, (q d a:ℝ) * P.w (G.pos d a) c))

theorem bundle_cap {q : D → A → ℕ} (hl : G.legal b)
    (hr : 1 ≤ r) (h2 : 2*r ≤ b.n) (hq : ∀ d a, q d a ≤ r) (hf : G.fits b h)
    (he : ∀ d, ((r+r-1:ℕ):ℝ) * P.contacts univ (G.pos d) ≤ (G.band d).lo*h) :
    (G.bundle T I hd q h).cap = (∑ i, G.mass q h i) - G.cross P q := by
  rw [bundle,T.cap_packet I hd (G.simple_of_flat hf.1 (G.flat hf)) (G.apart_of_flat (G.flat hf))
    (fun d _ a _ => hl d a) (fun d _ => (G.uniq d).injOn) hr h2 (fun d _ a _ => hq d a)
    (fun d _ => (G.flat hf d).depth_floor.mono (he d)),G.sum_mass,cross,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun d _ => by rw [(G.flat hf d).area,pair]

theorem bundle_gain {q : D → A → ℕ} (hl : G.legal b)
    (hr : 1 ≤ r) (h2 : 2*r ≤ b.n) (hq : ∀ d a, q d a ≤ r) (hf : G.fits b h)
    {c j : ℕ} (hc : 0 < c) (ht : 0 ≤ t) (hle : t ≤ h)
    (he : ∀ d, ((r+r-1:ℕ):ℝ) * P.contacts univ (G.pos d) +
        ((r+j-1:ℕ):ℝ) * ∑ a, P.w (G.pos d a) c ≤ (G.band d).lo*(h-t)) :
    ((G.bundle T I hd q h).pull (integerMul (c^j))).defect (tap t) =
      (∑ i, G.mass q h i) - G.gain P q t (c^j) := by
  have ht' d := (G.flat hf d).drop_height ht hle
  rw [bundle,T.charge_packet I hd hc ht hle (fun d _ => G.flat hf d)
    (G.simple_of_flat (sub_nonneg.mpr hle) ht') (G.apart_of_flat ht')
    (fun d _ a _ => hl d a) (fun d _ => (G.uniq d).injOn) hr h2 (fun d _ a _ => hq d a)
    (fun d _ => he d),G.sum_mass,gain,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [pair,Nat.cast_pow]
  ring

end Table
end OAI.NumberTheory.Beal.Jets
end
end FileGBGrid

section FileGBLocal
/-!
# 共同前缀上的局部不等式

输入只需普通整数的深度、阶数和阈值条件，以及逐层可逆和三角换行。
下界中每个输出主元只出现一次。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets

open ProbeCalculus Cone Filter NumberField Finset
open ProbeCalculus.BProbe Goldbach.Arithmetic

variable {B C D A F : Type} [Fintype B] [Fintype C] [AddCommGroup F]

abbrev RowMap (B F : Type) [AddCommGroup F] := (B → F) →+ F

def projection (i : B) : RowMap B F := valueAt (AddEquiv.refl _) i

def Spans (q : B → D → A → ℕ) (f : C → D → A → ℕ) (x : C → D × A → RowMap B F) : Prop :=
  ∀ d a i, 0 < q i d a → ∀ S : AddSubgroup (RowMap B F),
    (∀ j, q i d a ≤ f j d a → x j (d,a) ∈ S) → projection i ∈ S

def LowerRows (x : C → D × A → RowMap B F) (u : C → ℝ)
    (e : (B → F) ≃+ (B → F)) (h : B → ℝ) (y : C → B) (c : ℕ) : Prop :=
  ∀ j da, ∀ S : AddSubgroup (RowMap B F),
    (∀ k, u j ≤ h k → valueAt e k ∈ S) → x j da - c • valueAt e (y j) ∈ S

def Matched (q : B → D → A → ℕ) (f : C → D → A → ℕ) : Prop :=
  ∀ d a, ∑ i, q i d a = ∑ j, f j d a

namespace Table

variable {ι : Type} {v : Ultrafilter ι} {L : Series v} {p : Nat.Primes}
variable {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
variable (G : Table p K D A) (T : Frame L P b) (I : Sector)
variable {n : ℕ} [NeZero n] (hd : p.val ^ b.n ∣ n)
variable {q : B → D → A → ℕ} {f : C → D → A → ℕ} {t : ℝ}
variable {x : C → D × A → RowMap B (ModO K n)}

theorem from_rows (hl : G.legal b) (h2 : ∀ j d a, 2*f j d a ≤ b.n)
    (hp : Spans q f x) (da : D × A) :
    tuple (fun i => G.entry T I hd (q i) t da) ≤
      univ.sup (fun j => (G.entry T I hd (f j) t da).pull (fun _ => x j da)) := by
  obtain ⟨d,a⟩ := da
  refine Finset.sup_le fun i _ => ?_
  let Q := G.entry T I hd (q i) t (d,a)
  let W := univ.sup (fun j => (G.entry T I hd (f j) t (d,a)).pull (fun _ => x j (d,a)))
  change Q.pull (fun _ => projection i) ≤ W
  by_cases h : 0 < q i d a
  · change projection i ∈ Q.supplied W
    refine hp d a i h _ fun j hj => ?_
    change Q.pull (fun _ => x j (d,a)) ≤ W
    refine le_sup_of_le (mem_univ j) (pull_mono _ ?_)
    exact T.liftProbe_mono I hd (T.jet_order I (hl d a) hj (h2 j d a) _)
  have he : q i d a = 0 := by omega
  simp only [Q,entry,Frame.liftProbe,he,T.jet_zero I (hl d a),pull_bot,bot_le]

variable [Fintype D] [Fintype A]

theorem mass_eq (hm : Matched q f) (t : ℝ) :
    ∑ i, ∑ l, G.mass (q i) t l = ∑ j, ∑ l, G.mass (f j) t l := by
  rw [Finset.sum_comm, Finset.sum_comm (s := univ) (t := univ) (f := fun j l => G.mass (f j) t l)]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [mass,← Finset.sum_mul,← Nat.cast_sum,hm l.1 l.2]

variable [LinearOrder A]

theorem local_bound {r m k j c : ℕ} {h : B → ℝ} {u : C → ℝ} {H U : ℝ}
    (divs : p.val^m * p.val^k ∣ n)
    (hl : G.legal b) (hr : 1 ≤ r) (h2 : 2*r ≤ b.n)
    (hQ : ∀ i d a, q i d a ≤ r) (hF : ∀ i d a, f i d a ≤ r)
    (hH : G.fits b H) (ht : G.fits b t) (hu : 0 ≤ U) (hU : U ≤ H)
    (h0 : ∀ i, 0 ≤ h i) (h1 : ∀ i, h i ≤ U)
    (e : (B → ModO K n) ≃+ (B → ModO K n)) (y : C → B)
    (hlo : ∀ j, h (y j) ≤ u j) (hhi : ∀ j, u j ≤ t)
    (hc : 0 < c) (hmat : Matched q f) (hs : Spans q f x)
    (hrow : LowerRows x u e h y (c^j))
    (hw : ∀ d, ((r+r-1:ℕ):ℝ) * P.contacts univ (G.pos d) ≤ (G.band d).lo*t)
    (hv : ∀ i d, ((r+r-1:ℕ):ℝ) * P.contacts univ (G.pos d) +
        ((r+j-1:ℕ):ℝ) * ∑ a, P.w (G.pos d a) c ≤ (G.band d).lo*(u i-h (y i)))
    (hrise : ∀ i d a, ((q i d a+m-1:ℕ):ℝ)*threshold p (G.pos d a).1 ≤
         (G.band d).lo*(H-t))
    (ν : D → A → ℕ)
    (hfall : ∀ d a, (G.band d).hi*t ≤ (ν d a:ℝ)*threshold p (G.pos d a).1)
    (hk : ∀ i d a, q i d a+ν d a-1 ≤ k) :
    (∑ i, G.gain P (f i) (h (y i)) (c^j)) - ∑ i, G.cross P (q i) ≤
      (Capacity.Pull.common (tupleCut K B ((dvd_mul_right _ _).trans divs) H)
        (tuple (fun i => G.bundle T I hd (q i) H)) (flag e h) (tupleCut K B divs U)).cap -
      (tupleCut K B ((dvd_mul_right _ _).trans divs) H :
        BProbe L I (fun _ => B → ModO K n)).cap := by
  have hq i d a := (Nat.mul_le_mul_left 2 (hQ i d a)).trans h2
  have hf i d a := (Nat.mul_le_mul_left 2 (hF i d a)).trans h2
  have nonneg i := (h0 (y i)).trans (hlo i)
  have mid i := G.restrict ht (nonneg i) (hhi i)
  refine common_bound divs hu hU e h h0 h1
    (fun i => G.bundle T I hd (q i) H) (fun i => G.bundle T I hd (q i) t)
    (fun i => G.entry T I hd (q i) t)
    (fun i => G.entry T I hd (f i) t) (fun i => G.entry T I hd (f i) (u i))
    y (c^j) x (fun i => G.mass (f i) t) (fun i => G.mass (f i) (u i))
    (fun i => G.gain P (f i) (h (y i)) (c^j))
    (fun i => ∑ l, G.mass (q i) t l) (fun i => G.cross P (q i))
    (fun i => G.bundle_ceiling T I hd (q i) hH)
    (fun i => G.bundle_up T I hd hl (hq i) hH ht m (hrise i))
    (fun i => G.bundle_clear T I hd hl (hq i) ht k ν hfall (hk i))
    ht.1 (fun i => G.bundle_ceiling T I hd (q i) ht)
    (fun i => G.bundle_cap T I hd hl hr h2 (hQ i) ht hw)
    (G.mass_eq hmat t) (fun i => (G.bundle_entries T I hd (q i) t).le)
    (G.from_rows T I hd hl hf hs) ?_
    (fun i => G.entry_increasing T I hd (f i) ht (nonneg i) (hhi i)) ?_ ?_
  · exact fun i da => hrow i da _ fun s hh =>
      flag_lift (nonneg i) hh (G.entry_ceiling T I hd (f i) (mid i) da)
  · intro i da
    rw [G.entry_cap T I hd hl (hf i) ht da, G.entry_cap T I hd hl (hf i) (mid i) da]
  · intro i
    rw [← G.bundle_entries T I hd (f i) (u i)]
    exact (G.bundle_gain T I hd hl hr h2 (hF i) (mid i) hc (h0 (y i)) (hlo i) (hv i)).le

end Table
end OAI.NumberTheory.Beal.Jets
end
end FileGBLocal
