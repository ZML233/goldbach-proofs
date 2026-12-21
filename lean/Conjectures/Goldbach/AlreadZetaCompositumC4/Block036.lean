import Conjectures.Goldbach.AlreadZetaCompositumC4.Block032
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block012
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block035

section FileGBStrips
/-!
# 两组对角因子的四点差

只在做矩阵时移动端点。对数前保留原系数，因此每个误差只涉及
s 乘对数的增量，允许原间距为零。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic
open Goldbach.Arithmetic.Mesh Finset
open Real (log)
open scoped Classical BigOperators

variable {D I : Type} [Fintype D] [DecidableEq D] {g : D → I}

namespace Stripe
variable (S : Stripe g)

theorem log_factor (i : D) :
    log (S.walk.factor i) =
      log (S.walk.m i) + (∑ j ∈ S.walk.left i, log (S.walk.step i j)) -
        ∑ j ∈ S.walk.right i, log (S.walk.step i j) := by
  have hr : S.walk.rev.right i = S.walk.left i := by
    ext j
    simp [Walk.right,Walk.left,Walk.rev_before]
  rw [Walk.factor,Real.log_div (mul_pos (S.walk.pos _) (S.regular.dual _)).ne'
    (S.regular.direct _).ne',Real.log_mul (S.walk.pos _).ne' (S.regular.dual _).ne',
    Walk.row,Walk.row,hr]
  have hl : ∀ j ∈ S.walk.left i, S.walk.rev.step i j ≠ 0 := by
    intro j hj
    have h : S.walk.before j i := (mem_filter.mp hj).2
    exact (S.step_pos h.1.symm (fun e => S.walk.irrefl i (e.symm ▸ h))).ne'
  have hh : ∀ j ∈ S.walk.right i, S.walk.step i j ≠ 0 := by
    intro j hj
    have h : S.walk.before i j := (mem_filter.mp hj).2
    exact (S.step_pos h.1 (fun e => S.walk.irrefl i (e.symm ▸ h))).ne'
  rw [Real.log_prod hl,Real.log_prod hh]
  rfl

theorem log_turn (i : D) :
    log (S.flip.walk.factor i) =
      log (S.walk.m i) + (∑ j ∈ S.walk.right i, log (S.flip.walk.step i j)) -
        ∑ j ∈ S.walk.left i, log (S.flip.walk.step i j) := by
  have hr : S.flip.walk.left i = S.walk.right i := by
    ext j
    simp [Walk.right,Walk.left,S.turn]
  have hl : S.flip.walk.right i = S.walk.left i := by
    ext j
    simp [Walk.right,Walk.left,S.turn]
  rw [S.flip.log_factor,S.same_mass,hr,hl]

def value (a b : D → ℝ) (i : D) :=
  b i * log (S.walk.factor i) - a i * log (S.flip.walk.factor i)

def arc (a b : D → ℝ) (i j : D) :=
  b j * log (S.walk.step j i) + a j * log (S.flip.walk.step j i) -
    (b i * log (S.walk.step i j) + a i * log (S.flip.walk.step i j))

theorem order_swap (f : D → D → ℝ) :
    (∑ i, ∑ j ∈ S.walk.left i, f i j) = ∑ i, ∑ j ∈ S.walk.right i, f j i := by
  simp only [Walk.left,Walk.right,sum_filter]
  rw [Finset.sum_comm]

theorem separate (a b : D → ℝ) :
    (∑ i, S.value a b i) =
      (∑ i, (b i-a i) * log (S.walk.m i)) + ∑ i, ∑ j ∈ S.walk.right i, S.arc a b i j := by
  simp only [value,S.log_factor,S.log_turn,arc,mul_add,mul_sub,sub_mul,mul_sum,
    sum_add_distrib,sum_sub_distrib]
  rw [S.order_swap (fun i j => b i * log (S.walk.step i j)),
    S.order_swap (fun i j => a i * log (S.flip.walk.step i j))]
  ring

theorem log_left {i j : D} (h : S.walk.before i j) :
    log (S.walk.step j i) = log (S.b j - S.a i) - log (S.b j - S.b i) := by
  have hn : j ≠ i := fun e => S.walk.irrefl i (e ▸ h)
  have ht : S.b i < S.b j := h.2
  rw [S.ratio h.1.symm hn,Real.log_div
    (sub_pos.mpr ((S.width i).trans ht)).ne' (sub_pos.mpr ht).ne']

theorem log_right {i j : D} (h : S.walk.before i j) :
    log (S.walk.step i j) = log (S.a j - S.b i) - log (S.b j - S.b i) := by
  have hn : i ≠ j := fun e => S.walk.irrefl i (e.symm ▸ h)
  have ht : S.b i < S.b j := h.2
  rw [S.ratio h.1 hn,← neg_div_neg_eq,neg_sub,neg_sub,Real.log_div
    (sub_pos.mpr (S.direct h)).ne' (sub_pos.mpr ht).ne']

theorem arc_eq (a b : D → ℝ) {i j : D} (h : S.walk.before i j) :
    S.arc a b i j = (b j-a i) * log (S.b j-S.a i) - (b j-b i) * log (S.b j-S.b i) -
      (a j-a i) * log (S.a j-S.a i) + (a j-b i) * log (S.a j-S.b i) := by
  have ht := (S.turn j i).mpr h
  rw [arc,S.log_left h,S.log_right h,S.flip.log_left ht,S.flip.log_right ht]
  simp only [flip,neg_sub_neg]
  ring

end Stripe

theorem gain_log {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ent s ≤ s * log (s+t) ∧ s * log (s+t) ≤ ent s + t := by
  rcases hs.eq_or_lt with he|he
  · subst s
    simp [ent,ht]
  have hp := add_pos_of_pos_of_nonneg he ht
  have h₀ := mul_le_mul_of_nonneg_left (Real.log_le_log he (le_add_of_nonneg_right ht)) he.le
  have h₁ := log_increment he hp
  rw [mul_sub] at h₁
  exact ⟨h₀,by rw [ent];linarith only [h₁]⟩

theorem four {a b c d t : ℝ} (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ d) (ht : 0 ≤ t) :
    box (c-b) (b-a) (d-c) - 2*t ≤
      (d-a) * log (d-a+t) - (d-b) * log (d-b+t) -
        (c-a) * log (c-a+t) + (c-b) * log (c-b+t) := by
  unfold Goldbach.Arithmetic.Mesh.box
  rw [show c-b+(b-a)+(d-c) = d-a by ring,
    show c-b+(b-a) = c-a by ring,show c-b+(d-c) = d-b by ring]
  linarith only [(gain_log (sub_nonneg.mpr (ha.trans (hb.trans hc))) ht).1,
    (gain_log (sub_nonneg.mpr (hb.trans hc)) ht).2,
    (gain_log (sub_nonneg.mpr (ha.trans hb)) ht).2,(gain_log (sub_nonneg.mpr hb) ht).1]

end OAI.NumberTheory.Beal.Gauss.Quadratic
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic
open Goldbach.Arithmetic.Mesh Finset
open Real (log)
open scoped Classical BigOperators

variable {D I : Type} [Fintype D] [DecidableEq D] {g : D → I}

structure Ribbon (g : D → I) where
  a : D → ℝ
  b : D → ℝ
  width : ∀ i, a i < b i
  apart : ∀ i j, g i = g j → i ≠ j → b i ≤ a j ∨ b j ≤ a i

namespace Ribbon
variable (R : Ribbon g)

def before (i j : D) := g i = g j ∧ R.b i < R.b j

def family (_R : Ribbon g) (i : D) := univ.filter fun j => g j = g i
def starts (i : D) := univ.filter fun j => R.before j i
def later (i : D) := univ.filter (R.before i)
def index (i : D) := (R.starts i).card
def count (i : D) := (R.family i).card
def m (i : D) := R.b i - R.a i
def loss (δ : ℝ) (i : D) := (R.count i:ℝ)^2*δ
def drift (δ : ℝ) (i : D) := (R.index i:ℝ)*δ
def fee (i j : D) := box (R.a j-R.b i) (R.m i) (R.m j)

theorem compare {i j : D} (hg : g i = g j) (hn : i ≠ j) :
    R.before i j ∨ R.before j i :=
  (R.apart i j hg hn).imp (fun h => ⟨hg,h.trans_lt (R.width j)⟩)
    (fun h => ⟨hg.symm,h.trans_lt (R.width i)⟩)

theorem interval {i j : D} (h : R.before i j) : R.b i ≤ R.a j := by
  have hn : i ≠ j := fun e => (ne_of_lt h.2) (congrArg R.b e)
  exact (R.apart _ _ h.1 hn).resolve_right fun he => h.2.not_ge (he.trans (R.width i).le)

theorem strict {i j : D} (h : R.before i j) : R.index i < R.index j := by
  apply Finset.card_lt_card
  constructor
  · intro k hk
    have hh : R.before k i := (mem_filter.mp hk).2
    exact mem_filter.mpr ⟨mem_univ _,hh.1.trans h.1,hh.2.trans h.2⟩
  intro hh
  have h₁ : i ∈ R.starts j := mem_filter.mpr ⟨mem_univ _,h⟩
  exact (lt_irrefl _ ((mem_filter.mp (hh h₁)).2.2))

theorem index_le {i j : D} (h : g i = g j) : R.index j ≤ R.count i :=
  card_le_card (fun _ hk => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.1.trans h.symm⟩)

theorem later_le (i : D) : (R.later i).card ≤ R.count i :=
  card_le_card (fun _ hk => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.1.symm⟩)

variable {δ : ℝ} (hd : 0 < δ)
include hd

theorem drift_gap {i j : D} (h : R.before i j) : δ ≤ R.drift δ j - R.drift δ i := by
  have he : (R.index i:ℝ)+1 ≤ R.index j := by exact_mod_cast R.strict h
  rw [drift,drift,← sub_mul]
  exact le_mul_of_one_le_left hd.le (by linarith only [he])

theorem drift_le {i j : D} (h : R.before i j) :
    R.drift δ j - R.drift δ i ≤ R.count i * δ := by
  rw [drift,drift]
  exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hd.le)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (R.index_le h.1)) hd.le)

def moved (hd : 0 < δ) : Stripe g where
  a i := R.a i + R.drift δ i
  b i := R.b i + R.drift δ i
  width i := add_lt_add_left (R.width i) _
  apart i j hg hn := by
    rcases R.compare hg hn with h|h
    · exact Or.inl (by linarith only [R.interval h,R.drift_gap hd h,hd])
    exact Or.inr (by linarith only [R.interval h,R.drift_gap hd h,hd])

theorem m_fixed (i : D) : (R.moved hd).walk.m i = R.m i := by
  change R.b i + R.drift δ i - (R.a i + R.drift δ i) = _
  rw [add_sub_add_right_eq_sub,m]

theorem order (i j : D) : (R.moved hd).walk.before i j ↔ R.before i j := by
  constructor
  · intro h
    rcases R.compare h.1 (show i ≠ j from fun e => (R.moved hd).walk.irrefl i (e.symm ▸ h)) with h'|h'
    · exact h'
    have he : R.b i + R.drift δ i < R.b j + R.drift δ j := h.2
    linarith only [he,h'.2,R.drift_gap hd h',hd]
  intro h
  refine ⟨h.1,?_⟩
  change R.b i + R.drift δ i < R.b j + R.drift δ j
  linarith only [h.2,R.drift_gap hd h,hd]

theorem bounded {C : ℝ} (hc : δ ≤ C)
    (h : ∀ i j, R.before i j → R.b j - R.a i + R.count i * δ ≤ C) :
    (R.moved hd).Gap δ C := by
  refine ⟨hd,hc,fun i j hh => ?_⟩
  have he := (R.order hd i j).mp hh
  simp only [moved]
  constructor
  · linarith only [R.drift_gap hd he,R.interval he]
  linarith only [R.drift_le hd he,h i j he]

theorem one_pair {i j : D} (h : R.before i j) :
    R.fee i j - 2 * (R.drift δ j - R.drift δ i) ≤
      (R.moved hd).arc R.a R.b i j := by
  have ht := hd.le.trans (R.drift_gap hd h)
  rw [Stripe.arc_eq _ _ _ ((R.order hd _ _).mpr h)]
  have hr (x y : ℝ) : x + R.drift δ j - (y + R.drift δ i) = x-y+(R.drift δ j-R.drift δ i) := by ring
  simp only [moved,hr]
  exact four (R.width i).le (R.interval h) (R.width j).le ht

theorem all_pairs (i : D) :
    (∑ j ∈ R.later i, R.fee i j) - 2*R.loss δ i ≤
      ∑ j ∈ (R.moved hd).walk.right i, (R.moved hd).arc R.a R.b i j := by
  have hr : (R.moved hd).walk.right i = R.later i := by
    ext j
    simp [Walk.right,later,R.order hd]
  rw [hr]
  have he : ∑ j ∈ R.later i, 2 * (R.drift δ j - R.drift δ i) ≤ 2 * R.loss δ i := by
    calc
      _ ≤ ∑ _j ∈ R.later i, 2 * (R.count i * δ) :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
          (R.drift_le hd (mem_filter.mp hj).2) (by norm_num)
      _ = ((R.later i).card:ℝ) * (2 * (R.count i * δ)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (R.count i:ℝ) * (2 * (R.count i * δ)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (R.later_le _)) (by positivity)
      _ = _ := by rw [loss];ring
  refine (sub_le_sub_left he _).trans ?_
  rw [← sum_sub_distrib]
  exact sum_le_sum fun j hj => R.one_pair hd (mem_filter.mp hj).2

theorem price :
    (∑ i, (ent (R.m i) + (∑ j ∈ R.later i, R.fee i j) - 2*R.loss δ i)) ≤
      ∑ i, (R.moved hd).value R.a R.b i := by
  rw [Stripe.separate,← sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [R.m_fixed hd,add_sub_assoc]
  exact add_le_add (le_refl (ent (R.m i))) (R.all_pairs hd i)

end Ribbon
end OAI.NumberTheory.Beal.Gauss.Quadratic
end

/-!
# 原标签与共轭标签的端点账

相同来源和同一对标签组成一组。遇到同标签只允许端点接触，
共轭的另一类则反射到负轴。
-/

noncomputable section
namespace Goldbach.Arithmetic.Signed
open OAI.NumberTheory.Beal.Gauss.Quadratic
open Goldbach.Cubic.Period.Arch Goldbach.Arithmetic.Mesh Finset
open scoped Classical BigOperators

variable {D J G : Type} [Fintype D] [DecidableEq D] [Group G] [Fintype G]

structure Split (G : Type) [Group G] where
  c : G
  square : c*c = 1
  nontrivial : c ≠ 1
  sign : G → Bool
  exchange : ∀ t, sign (c*t) = !sign t

namespace Split
variable (L : Split G)

theorem involution (t : G) : L.c * (L.c * t) = t := by rw [← mul_assoc,L.square,one_mul]

theorem change (t : G) : L.c * t ≠ t :=
  fun h => L.nontrivial (mul_right_cancel (h.trans (one_mul _).symm))

def make (c : G) (h : c*c = 1) (hn : c ≠ 1) : Split G where
  c := c
  square := h
  nontrivial := hn
  sign t := decide (Fintype.equivFin G t < Fintype.equivFin G (c*t))
  exchange t := by
    have he : Fintype.equivFin G t ≠ Fintype.equivFin G (c*t) :=
      fun e => hn (mul_right_cancel (((Fintype.equivFin G).injective e).symm.trans (one_mul _).symm))
    rw [← mul_assoc,h,one_mul]
    rcases lt_or_gt_of_ne he with h'|h' <;> simp [h',h'.not_gt]

def pair (u : G) : Finset G := {u,L.c*u}

theorem same_pair (u v : G) : L.pair u = L.pair v ↔ u = v ∨ u = L.c*v := by
  constructor
  · intro h
    have hu : u ∈ L.pair u := by simp [pair]
    rw [h] at hu
    simpa [pair] using hu
  rintro (rfl|rfl)
  · rfl
  rw [pair,pair,L.involution,pair_comm]

theorem same_side {u v : G} (h : L.pair u = L.pair v) (he : L.sign u = L.sign v) : u = v := by
  rcases (L.same_pair u v).mp h with hh|hh
  · exact hh
  rw [hh,L.exchange] at he
  cases hs : L.sign v <;> simp [hs] at he

end Split

structure Sheet (D J G : Type) where
  origin : D → J
  tag : D → G
  p : D → ℝ
  q : D → ℝ
  positive : ∀ i, 0 < q i
  wide : ∀ i, q i < p i
  separate : ∀ i j, origin i = origin j → tag i = tag j → i ≠ j → p i ≤ q j ∨ p j ≤ q i

namespace Sheet
variable (A : Sheet D J G) (L : Split G)

def group (i : D) := (A.origin i,L.pair (A.tag i))

def side (i : D) := L.sign (A.tag i)

def left (i : D) := if A.side L i then A.q i else -A.p i
def right (i : D) := if A.side L i then A.p i else -A.q i

def width (i : D) := A.p i - A.q i

theorem group_eq (i j : D) : A.group L i = A.group L j ↔
    A.origin i = A.origin j ∧ (A.tag i = A.tag j ∨ A.tag i = L.c * A.tag j) := by
  simp only [group,Prod.mk.injEq,L.same_pair]

theorem matched {i j : D} (hg : A.group L i = A.group L j) (hs : A.side L i = A.side L j) :
    A.tag i = A.tag j := L.same_side (congrArg Prod.snd hg) hs

def ribbon : Ribbon (A.group L) where
  a := A.left L
  b := A.right L
  width i := by
    rw [left,right]
    split
    · exact A.wide i
    exact neg_lt_neg (A.wide i)
  apart i j hg hn := by
    have ho : A.origin i = A.origin j := congrArg Prod.fst hg
    cases hi : A.side L i <;> cases hj : A.side L j
    · have he := A.matched L hg (hi.trans hj.symm)
      simpa [left,right,hi,hj,or_comm] using A.separate i j ho he hn
    · left
      simp only [left,right,hi,hj,if_true,Bool.false_eq_true,if_false]
      linarith only [A.positive i,A.positive j]
    · right
      simp only [left,right,hi,hj,if_true,Bool.false_eq_true,if_false]
      linarith only [A.positive i,A.positive j]
    have he := A.matched L hg (hi.trans hj.symm)
    simpa [left,right,hi,hj] using A.separate i j ho he hn

theorem ribbon_width (i : D) : (A.ribbon L).m i = A.width i := by
  simp only [Ribbon.m,ribbon,left,right,width]
  split <;> ring

theorem movement {i j : D} (h : (A.ribbon L).before i j) :
    (A.side L i ≠ A.side L j → A.side L i = false) ∧
    (A.side L i = A.side L j →
      if A.side L i then A.p i < A.p j else A.p j < A.p i) := by
  have he := (A.ribbon L).interval h
  simp only [ribbon,left,right] at he
  cases hi : A.side L i <;> cases hj : A.side L j <;> simp [hi,hj] at he ⊢
  all_goals linarith only [he,A.positive i,A.positive j,A.wide i,A.wide j]

def pose {w : D → ℝ} (hw : ∀ i j, A.p j < A.p i → w i < w j)
    {δ : ℝ} (hd : 0 < δ) : Pose (A.group L) w where
  toStripe := (A.ribbon L).moved hd
  side := A.side L
  sorted i j h := by
    have hh := A.movement L (((A.ribbon L).order hd i j).mp h)
    refine ⟨hh.1,fun he => ?_⟩
    have hn := hh.2 he
    cases h' : A.side L i <;> simp only [h',if_true,Bool.false_eq_true,if_false] at hn ⊢
    · exact hw _ _ hn
    exact hw _ _ hn

end Sheet
end Goldbach.Arithmetic.Signed
end

noncomputable section
namespace Goldbach.Arithmetic.Signed.Sheet
open OAI.NumberTheory.Beal.Gauss.Quadratic
open Goldbach.Cubic.Period.Arch Goldbach.Arithmetic.Mesh Finset
open scoped Classical BigOperators

variable {D J G : Type} [Fintype D] [DecidableEq D] [Group G] [Fintype G]
  (A : Sheet D J G) (L : Split G) (Γ : ℝ)

def item (i : D) : Cell G := ⟨A.tag i,1,A.q i,A.p i⟩

def pair (i j : D) : ℝ :=
  if A.origin i = A.origin j then
    (arch L.c L.square Γ).pair (A.item i) (A.item j) else 0

def total := ∑ i, ∑ j, A.pair L Γ i j

theorem pair_symm (i j : D) : A.pair L Γ i j = A.pair L Γ j i := by
  rw [pair,pair,eq_comm (a := A.origin i),Form.pair_symm]

theorem diagonal (i : D) : A.pair L Γ i i = diag Γ (A.q i) (A.p i) := by
  simp only [pair,if_true,Form.pair,item,arch,one_mul]
  exact rect_diag Γ (A.wide i).le

theorem pair_zero {i j : D} (h : A.group L i ≠ A.group L j) : A.pair L Γ i j = 0 := by
  rw [pair]
  split
  · rename_i he
    have hn : A.tag i ≠ A.tag j :=
      fun e => h ((A.group_eq L i j).mpr ⟨he,Or.inl e⟩)
    have ht : A.tag i ≠ L.c * A.tag j :=
      fun e => h ((A.group_eq L i j).mpr ⟨he,Or.inr e⟩)
    simp [Form.pair,item,arch,hn,ht,rect]
  rfl

theorem box_symm (s a b : ℝ) : box s a b = box s b a := by
  unfold Goldbach.Arithmetic.Mesh.box
  rw [add_right_comm s a b]
  ring

theorem same_pair {i j : D} (h : (A.ribbon L).before i j) (hs : A.side L i = A.side L j) :
    A.pair L Γ i j = -(A.ribbon L).fee i j / 2 := by
  have hg := (A.group_eq L _ _).mp h.1
  have he := A.matched L h.1 hs
  simp only [pair,if_pos hg.1,Form.pair,item,arch,if_pos he,one_mul,
    Ribbon.fee,A.ribbon_width]
  have hi := (A.ribbon L).interval h
  change A.right L i ≤ A.left L j at hi
  change _ = -box (A.left L j - A.right L i) _ _ / 2
  rw [left,right,← hs]
  rw [left,right,← hs] at hi
  cases h' : A.side L i
  · simp only [h',Bool.false_eq_true,if_false,neg_le_neg_iff,neg_sub_neg] at hi ⊢
    rw [rect_symm (same_symm Γ),rect_same Γ (A.wide j).le hi (A.wide i).le,box_symm]
    rfl
  simp only [h',if_true] at hi ⊢
  exact rect_same Γ (A.wide i).le hi (A.wide j).le

theorem dual_pair {i j : D} (h : (A.ribbon L).before i j) (hs : A.side L i ≠ A.side L j) :
    A.pair L Γ i j = -(A.ribbon L).fee i j / 2 := by
  have hg := (A.group_eq L _ _).mp h.1
  have hn : A.tag i ≠ A.tag j := fun e => hs (congrArg L.sign e)
  have he := hg.2.resolve_left hn
  have hi := (A.movement L h).1 hs
  have hj : A.side L j = true := by
    cases h' : A.side L j
    · exact (hs (hi.trans h'.symm)).elim
    rfl
  simp only [pair,if_pos hg.1,Form.pair,item,arch,if_neg hn,if_pos he,one_mul,
    Ribbon.fee,A.ribbon_width,rect_dual]
  change _ = -box (A.left L j - A.right L i) _ _ / 2
  rw [left,right,if_pos hj,if_neg (by simp [hi]),sub_neg_eq_add,add_comm (A.q j)]
  rfl

theorem paired {i j : D} (h : (A.ribbon L).before i j) :
    A.pair L Γ i j = -(A.ribbon L).fee i j / 2 := by
  rcases eq_or_ne (A.side L i) (A.side L j) with he|he
  · exact A.same_pair L Γ h he
  exact A.dual_pair L Γ h he

def forward (i j : D) := if (A.ribbon L).before i j then (A.ribbon L).fee i j else 0

theorem split_pair (i j : D) :
    A.pair L Γ i j = (if i = j then diag Γ (A.q i) (A.p i) else 0) -
      (A.forward L i j + A.forward L j i)/2 := by
  rcases eq_or_ne i j with h|h
  · subst j
    have he : ¬(A.ribbon L).before i i := fun z => lt_irrefl _ z.2
    simp [A.diagonal L Γ,forward,he]
  rw [if_neg h,forward,forward]
  by_cases he : A.group L i = A.group L j
  · rcases (A.ribbon L).compare he h with ht|ht
    · rw [A.paired L Γ ht,if_pos ht,
        if_neg (show ¬(A.ribbon L).before j i from fun z => ht.2.not_gt z.2)]
      ring
    rw [A.pair_symm,A.paired L Γ ht,if_pos ht,
      if_neg (show ¬(A.ribbon L).before i j from fun z => ht.2.not_gt z.2)]
    ring
  rw [A.pair_zero L Γ he,if_neg (show ¬(A.ribbon L).before i j from fun h => he h.1),
    if_neg (show ¬(A.ribbon L).before j i from fun h => he h.1.symm)]
  ring

theorem total_eq : A.total L Γ =
    (∑ i, diag Γ (A.q i) (A.p i)) - ∑ i, ∑ j ∈ (A.ribbon L).later i, (A.ribbon L).fee i j := by
  have h (i : D) : (∑ j, A.forward L i j) =
      ∑ j ∈ (A.ribbon L).later i, (A.ribbon L).fee i j := by
    rw [Ribbon.later,sum_filter]
    rfl
  have he : (∑ i, ∑ j, A.forward L j i) = ∑ i, ∑ j, A.forward L i j := sum_comm
  simp only [total,A.split_pair L Γ,sum_sub_distrib,← sum_div,sum_add_distrib,he]
  simp [h]
  <;> ring

end Goldbach.Arithmetic.Signed.Sheet
end
end FileGBStrips

section FileGBTariffs
/-!
# 分组缩放与一页的真实费用

同一来源内使用同一正实数，其余来源可独立选择。矩阵的对角对数
和同一来源上的二次式分别缩放，先算迹再放回端点质量。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic
open Matrix Finset
open scoped Classical Matrix BigOperators ComplexConjugate

variable {D I J : Type} [Fintype D] [DecidableEq D] {g : D → I} {w : D → ℝ}

theorem Grouped.coarsen {X : Mat D} (h : Grouped g X) {r : D → J}
    (hr : ∀ i j, g i = g j → r i = r j) : Grouped r X :=
  fun i j he => h i j (fun e => he (hr i j e))

structure Rays (g : D → I) where
  d : D → ℝ
  pos : ∀ i, 0 < d i
  same : ∀ i j, g i = g j → d i = d j

namespace Rays
variable (r : Rays g)

def front : Mat D := diagonal fun i => (r.d i:ℂ)
def rear : Mat D := diagonal fun i => (r.d i:ℂ)⁻¹

theorem real : RealMatrix r.front := by
  intro i j
  rcases eq_or_ne i j with he|he
  · subst j
    rw [front,diagonal_apply_eq,Complex.star_def,Complex.conj_ofReal]
  rw [front,diagonal_apply_ne _ he,star_zero]

theorem cancel : r.rear * r.front = 1 := by
  rw [rear,front,diagonal_mul_diagonal]
  ext i j
  rcases eq_or_ne i j with he|he
  · subst j
    rw [diagonal_apply_eq,Matrix.one_apply_eq,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (r.pos i).ne')]
  rw [diagonal_apply_ne _ he,Matrix.one_apply_ne he]

def damp (B : Node D) : Node D where
  gate := B.gate
  U := r.rear * B.U
  H := B.H * r.front
  realH := B.realH.mul r.real
  undo := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc r.rear,B.undo,mul_one,r.cancel]

theorem L (B : Node D) : (r.damp B).L = B.L * r.front :=
  (Matrix.mul_assoc _ _ _).symm

theorem damp_group (B : Node D) (h : B.Respects g) : (r.damp B).Respects g :=
  ⟨h.1,(grouped_diagonal g _).mul h.2.1,h.2.2.mul (grouped_diagonal g _)⟩

theorem group (B : Node D) (h : B.Respects g) {e : D → J}
    (he : ∀ i j, g i = g j → e i = e j) : (r.damp B).Respects e := by
  obtain ⟨⟨hc,ht,hs⟩,hu,hh⟩ := r.damp_group B h
  exact ⟨⟨hc.coarsen he,ht.coarsen he,hs.coarsen he⟩,hu.coarsen he,hh.coarsen he⟩

theorem gram (B : Node D) (i : D) :
    (r.damp B).gram i i = ((r.d i:ℂ)^2 * B.gram i i) := by
  change ((B.H * r.front)ᵀ * (B.H * r.front)) i i = _
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc B.Hᵀ,front,diagonal_transpose,
    diagonal_mul,mul_diagonal,Node.gram]
  ring

theorem quad (B : Node D) (x : Vec D) :
    (r.damp B).quad x = B.quad (r.front *ᵥ x) := by
  rw [Node.exact,Node.exact,mulVec_mulVec _ B.H r.front] <;> rfl

theorem weighted {F : Faces D} (hg : Grouped g F.price)
    {x : Vec D} (h : F.Aligned x) : F.Aligned (r.front *ᵥ x) := by
  intro i j hn
  have he := r.same i j (hg.tag hn)
  rw [front,mulVec_diagonal,mulVec_diagonal,h i j hn,he]
  split
  · rfl
  rw [star_mul,Complex.star_def,Complex.conj_ofReal,mul_comm]

end Rays

namespace Pose
variable (P : Pose g w) (r : Rays g)

def node := r.damp P.portal.node

theorem grouped_node {e : D → J} (he : ∀ i j, g i = g j → e i = e j) :
    (P.node r).Respects e := r.group _ P.grouped he

theorem L_scaled (i : D) :
    (P.node r).L i i = (√(P.last i):ℂ) * (r.d i:ℂ) := by
  rw [node,Rays.L,Rays.front,mul_diagonal,L_entry]

theorem U_scaled (i : D) :
    (P.node r).U i i = (r.d i:ℂ)⁻¹ * (√(P.first i):ℂ)⁻¹ := by
  change (r.rear * P.portal.node.U) i i = _
  rw [Rays.rear,diagonal_mul,U_entry]

theorem L_positive (i : D) : Positive ((P.node r).L i i) := by
  rw [L_scaled]
  exact Positive.mul ⟨_,Real.sqrt_pos.mpr (P.last_pos _),rfl⟩ ⟨_,r.pos _,rfl⟩

theorem U_positive (i : D) : Positive ((P.node r).U i i) := by
  rw [U_scaled]
  exact Positive.mul (Positive.inv ⟨_,r.pos _,rfl⟩)
    (Positive.inv ⟨_,Real.sqrt_pos.mpr (P.first_pos _),rfl⟩)

theorem L_order (i j : D) (hi : i ≠ j) (h : (P.node r).L i j ≠ 0) : w j < w i := by
  rw [node,Rays.L,Rays.front,mul_diagonal] at h
  exact P.L_step hi (left_ne_zero_of_mul h)

theorem U_order (i j : D) (hi : i ≠ j) (h : (P.node r).U i j ≠ 0) : w i < w j := by
  change (r.rear * P.portal.node.U) i j ≠ 0 at h
  rw [Rays.rear,diagonal_mul] at h
  exact P.U_step hi (right_ne_zero_of_mul h)

theorem log_L (i : D) : Real.log ‖(P.node r).L i i‖ =
    Real.log (P.last i)/2 + Real.log (r.d i) := by
  rw [L_scaled,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (r.pos _),abs_of_nonneg (Real.sqrt_nonneg _),
    Real.log_mul (Real.sqrt_pos.mpr (P.last_pos _)).ne' (r.pos _).ne',
    Real.log_sqrt (P.last_pos _).le]

theorem log_U (i : D) : Real.log ‖(P.node r).U i i‖ =
    -(Real.log (P.first i)/2) - Real.log (r.d i) := by
  rw [U_scaled,norm_mul,norm_inv,norm_inv,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (r.pos _),abs_of_nonneg (Real.sqrt_nonneg _),
    Real.log_mul (inv_pos.mpr (r.pos _)).ne' (inv_pos.mpr (Real.sqrt_pos.mpr (P.first_pos _))).ne',
    Real.log_inv,Real.log_inv,Real.log_sqrt (P.first_pos _).le]
  ring

end Pose
end OAI.NumberTheory.Beal.Gauss.Quadratic
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic
open Matrix Finset
open scoped Classical Matrix BigOperators ComplexConjugate

variable {D I : Type} [Fintype D] [DecidableEq D] {g : D → I} {w : D → ℝ}

theorem Portal.coupling (B : Portal D) : B.node.coupling = -(B.Hᵀ * B.N) := by
  change B.Hᵀ * B.C * B.H = _
  rw [Matrix.mul_assoc,B.pull,mul_neg]

theorem Faces.quad (F : Faces D) (hu : IsUnit F.H) (lu : IsUnit F.L) (x : Vec D) :
    (F.portal hu lu).node.quad x = F.wave x := by
  rw [Node.quad,Portal.coupling,form,form,Faces.wave,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.neg_apply,neg_mul,sub_neg_eq_add]
  rfl

namespace Pose
variable (P : Pose g w) (r : Rays g)

def energyAt (x : Vec D) (i : D) := P.walk.m i * r.d i ^ 2 * ‖x i‖^2
def tax := (∑ i, (P.node r).gram i i).re

theorem charge {x : Vec D} (hx : P.faces.Aligned x) :
    ((P.node r).quad x).re = ∑ i, P.energyAt r x i := by
  have hh := r.weighted (F := P.faces) P.walk.metric_grouped hx
  rw [node,Rays.quad,portal,Faces.quad,P.faces.collapse hh P.regular.mass_row,
    Complex.ofReal_re]
  refine sum_congr rfl fun i _ => ?_
  rw [energyAt,Rays.front,mulVec_diagonal,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (r.pos _),mul_pow,mul_assoc]

theorem tax_eq :
    P.tax r = ∑ i, r.d i ^ 2 * ∑ k, (P.walk.root i k * P.walk.root i k).re := by
  have he (i : D) : P.portal.node.gram i i = P.walk.metric i i := P.faces.same rfl
  rw [tax,node,Complex.re_sum]
  simp only [Rays.gram,he,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Walk.metric,Matrix.mul_apply,transpose_apply,
    Complex.re_sum,mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hg : g i = g j
  · rw [r.same i j hg]
  simp [P.walk.root_grouped i j hg]

theorem tax_le {δ R : ℝ} (h : P.toStripe.Gap δ R) :
    P.tax r ≤ ∑ i, 2 * r.d i ^ 2 * P.walk.m i * (R/δ)^2 := by
  rw [tax_eq]
  refine sum_le_sum fun i _ => ?_
  calc
    _ ≤ r.d i ^ 2 * (2 * (P.walk.m i * (R/δ)^2)) := by
      exact mul_le_mul_of_nonneg_left ((P.row_bound i).trans
        (mul_le_mul_of_nonneg_left (h.factor_bound i) (by norm_num))) (sq_nonneg _)
    _ = _ := by ring

theorem fee_eq {x : Vec D} (hx : P.faces.Aligned x) :
    (P.node r).fee x = P.tax r + ∑ i, P.energyAt r x i := by
  rw [Node.fee,P.charge r hx,tax]

end Pose
end OAI.NumberTheory.Beal.Gauss.Quadratic
end

/-!
# 每个嵌入的一页总价

Z 把正规倒数坐标换成真实质量。每个来源有自己的正数 Y，
它只在最后对所有嵌入和原始样本取平均时才需要控制二次项。
-/

noncomputable section
namespace Goldbach.Arithmetic.Signed.Sheet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss.Quadratic
open Goldbach.Cubic.Period.Arch Goldbach.Arithmetic.Mesh Finset
open Real (log eulerMascheroniConstant)
open scoped Classical BigOperators

variable {D J G : Type} [Fintype D] [DecidableEq D] [Group G] [Fintype G]
  (A : Sheet D J G) (L : Split G)

structure Budget (w : D → ℝ) where
  Z : ℝ
  Y : D → ℝ
  δ : ℝ
  range : ℝ
  pos : 0 < Z
  rms : ∀ i, 0 < Y i
  same : ∀ i j, A.origin i = A.origin j → Y i = Y j
  moved : 0 < δ
  bound : δ ≤ range
  size : ∀ i j, (A.ribbon L).before i j →
    A.right L j - A.left L i + (A.ribbon L).count i * δ ≤ range
  order : ∀ i j, A.p j < A.p i → w i < w j

def fixed (i : D) (Γ : ℝ) :=
  ent (A.p i) - ent (A.q i) - Γ * A.width i

def credit {δ : ℝ} (hd : 0 < δ) (i : D) :=
  ((A.ribbon L).moved hd).value (A.ribbon L).a (A.ribbon L).b i

theorem price_sum {δ : ℝ} (hd : 0 < δ) (Γ : ℝ) :
    (∑ i, (A.fixed i Γ - A.credit L hd i)) ≤
      A.total L Γ + 2 * ∑ i, (A.ribbon L).loss δ i := by
  have he (i : D) : A.fixed i Γ =
      diag Γ (A.q i) (A.p i) + ent ((A.ribbon L).m i) := by
    rw [fixed,Goldbach.Cubic.Period.Arch.diag,A.ribbon_width,width]
    ring
  have h := (A.ribbon L).price hd
  rw [A.total_eq L Γ]
  simp only [he,credit,sum_sub_distrib,sum_add_distrib,← mul_sum] at h ⊢
  linarith only [h]

namespace Budget
variable {A L} {w : D → ℝ} (B : A.Budget L w)

def frame := A.pose L B.order B.moved

def rays : Rays (A.group L) where
  d i := √B.Z/B.Y i
  pos i := div_pos (Real.sqrt_pos.mpr B.pos) (B.rms _)
  same i j h := by rw [B.same i j (congrArg Prod.fst h)]

def node := B.frame.node B.rays

theorem width (i : D) : B.frame.walk.m i = A.width i :=
  ((A.ribbon L).m_fixed B.moved i).trans (A.ribbon_width L i)

theorem bound_gap : B.frame.toStripe.Gap B.δ B.range :=
  (A.ribbon L).bounded B.moved B.bound B.size

theorem scale (i : D) : B.rays.d i ^ 2 = B.Z / B.Y i ^ 2 := by
  rw [rays,div_pow,Real.sq_sqrt B.pos.le]

theorem log_scale (i : D) : log (B.rays.d i) = log B.Z / 2 - log (B.Y i) := by
  rw [rays,Real.log_div (Real.sqrt_pos.mpr B.pos).ne' (B.rms _).ne',Real.log_sqrt B.pos.le]

theorem diagonal_fee (i : D) :
    A.p i * log (B.frame.last i) - A.q i * log (B.frame.first i) =
      A.credit L B.moved i := by
  change A.p i * log (B.frame.last i) - A.q i * log (B.frame.first i) =
    A.right L i * log (B.frame.walk.factor i) -
      A.left L i * log (B.frame.flip.walk.factor i)
  have hs : B.frame.side i = A.side L i := rfl
  rw [Pose.first,Pose.last,hs,left,right]
  cases h : A.side L i <;> simp only [Stripe.read,h,Bool.not_false,Bool.not_true,
    if_true,Bool.false_eq_true,if_false] <;> ring

def gap (i : D) := WindowPrice.Mux.changeAt (B.Z*A.p i) (B.Z*A.q i)
  ‖B.node.L i i‖ ‖B.node.U i i‖

theorem gap_eq (Γ : ℝ) (i : D) :
    B.gap i = B.Z * ((A.fixed i Γ - A.credit L B.moved i)/2 +
      A.width i * (log (B.Y i) + (Γ-eulerMascheroniConstant)/2)) := by
  have hp := (A.positive i).trans (A.wide i)
  rw [gap,node,WindowPrice.Mux.changeAt,WindowPrice.Mux.principal,WindowPrice.Mux.principal,
    Pose.log_L,Pose.log_U,B.log_scale,Real.log_mul B.pos.ne' hp.ne',
    Real.log_mul B.pos.ne' (A.positive _).ne',fixed,ent,ent,← B.diagonal_fee]
  unfold Sheet.width
  ring

theorem gap_sum (Γ : ℝ) : (∑ i, B.gap i) ≤ B.Z *
    (A.total L Γ/2 + ∑ i, ((A.ribbon L).loss B.δ i +
      A.width i * (log (B.Y i) + (Γ-eulerMascheroniConstant)/2))) := by
  simp only [B.gap_eq Γ,← mul_sum,sum_add_distrib,← sum_div]
  exact mul_le_mul_of_nonneg_left (by linarith only [A.price_sum L B.moved Γ]) B.pos.le

def traceEntry (i : D) := A.width i * (B.range/B.δ)^2 / B.Y i ^ 2

theorem tax_bound : B.frame.tax B.rays / 2 ≤ B.Z * ∑ i, B.traceEntry i := by
  refine (div_le_div_of_nonneg_right (B.frame.tax_le B.rays B.bound_gap)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [sum_div,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [B.width,B.scale,traceEntry]
  ring

def tone (x : Vec D) (i : D) := A.width i * ‖x i‖^2 / B.Y i ^ 2

theorem signal (x : Vec D) (i : D) :
    B.frame.energyAt B.rays x i = B.Z * B.tone x i := by
  rw [Pose.energyAt,B.width,B.scale,tone]
  ring

def Aligned (x : Vec D) : Prop :=
  ∀ i j, A.origin i = A.origin j →
    (A.tag i = A.tag j → x j = x i) ∧ (A.tag i = L.c * A.tag j → x j = star (x i))

theorem aligns {x : Vec D} (h : Aligned (A := A) (L := L) x) :
    B.frame.faces.Aligned x := by
  intro i j he
  have hg : A.group L i = A.group L j := B.frame.walk.metric_grouped.tag he
  have hi := h i j (congrArg Prod.fst hg)
  change x j = if A.side L i = A.side L j then x i else star (x i)
  split
  · rename_i hs
    exact hi.1 (A.matched L hg hs)
  rename_i hn
  exact hi.2 (((A.group_eq L i j).mp hg).2.resolve_left (fun e => hn (congrArg L.sign e)))

theorem fee_eq {x : Vec D} (h : Aligned (A := A) (L := L) x) :
    B.node.fee x = B.frame.tax B.rays + B.Z * ∑ i, B.tone x i := by
  rw [node,Pose.fee_eq _ _ (B.aligns h),mul_sum]
  simp only [B.signal]

end Budget
end Goldbach.Arithmetic.Signed.Sheet
end

noncomputable section
namespace Goldbach.Arithmetic.Signed.Sheet
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone Sensor NumberField Finset Gauss.Quadratic
open Real (log eulerMascheroniConstant)
open scoped Classical BigOperators

variable {D J G K X : Type} [Fintype D] [DecidableEq D] [Group G] [Fintype G]
  [Field K] [NumberField K] [Fintype X] [Nonempty X] {E : Env X}
  (A : Sheet D J G) (P : Mux K E Unit D 1) (q : Factor)

def average (σ : K →+* ℂ) (i : D) := 𝔼 x, ‖Cascade.values P σ x i‖^2

structure Pattern where
  Z : ℝ
  Y : D → ℝ
  δ : ℝ
  scale : ℝ
  cap : ℝ
  pos : 0 < Z
  rms : ∀ i, 0 < Y i
  same : ∀ i j, A.origin i = A.origin j → Y i = Y j
  moved : 0 < δ
  span : ∀ i j, A.origin i = A.origin j → A.p i + A.p j + cap * δ ≤ scale
  bound : δ ≤ scale
  count : ∀ i, ((univ.filter fun j => A.origin j = A.origin i).card:ℝ) ≤ cap
  order : ∀ i j, A.p j < A.p i → (P.base i).lo < (P.base j).lo
  ratio : ∀ i, Sensor.ratio (P.base i) = q.val
  weight : ∀ i, P.weight i = Z * A.p i
  next : ∀ i, q.val * A.p i = A.q i
  cut : ∀ i j, A.origin i = A.origin j → (P.win j).cut = (P.win i).cut
  unique : ∀ i j, A.origin i = A.origin j → (P.base i).lo = (P.base j).lo → i = j
  full : ∀ i, (P.win i).cut.J = (P.win i).cut.I
  one : ∀ i, (P.win i).d = 1

namespace Pattern
variable {A P q} (W : A.Pattern P q) (L : Split G)

theorem size (i : D) : ((A.ribbon L).count i:ℝ) ≤ W.cap := by
  apply le_trans _ (W.count i)
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro j hj
  simp only [Ribbon.family,mem_filter] at hj
  have he : A.group L j = A.group L i := hj.2
  exact mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst he⟩

theorem maximum (i j : D) (h : (A.ribbon L).before i j) :
    A.right L j - A.left L i + (A.ribbon L).count i * W.δ ≤ W.scale := by
  have hi : -A.p i ≤ A.left L i := by
    rw [left]
    split
    · linarith only [A.positive i,A.wide i]
    exact le_rfl
  have hj : A.right L j ≤ A.p j := by
    rw [right]
    split
    · exact le_rfl
    linarith only [A.positive j,A.wide j]
  have he := W.span i j (congrArg Prod.fst h.1)
  linarith only [hi,hj,he,mul_le_mul_of_nonneg_right (W.size L i) W.moved.le]

def budget : A.Budget L (fun i => (P.base i).lo) where
  Z := W.Z
  Y := W.Y
  δ := W.δ
  range := W.scale
  pos := W.pos
  rms := W.rms
  same := W.same
  moved := W.moved
  bound := W.bound
  size := W.maximum L
  order := W.order

def node := (W.budget L).node

theorem page : Cascade.Page P q (W.node L) A.origin := by
  let B := W.budget L
  exact ⟨W.ratio,W.cut,W.unique,B.frame.grouped_node B.rays
    (fun _ _ h => congrArg Prod.fst h),B.frame.L_positive B.rays,
    B.frame.U_positive B.rays,B.frame.L_order B.rays,B.frame.U_order B.rays⟩

theorem gap (i : D) :
    Cascade.gap P q (W.node L) i = (W.budget L).gap i := by
  rw [Cascade.gap,W.weight,mul_left_comm q.val,W.next]
  rfl

theorem loss (i : D) : (A.ribbon L).loss W.δ i ≤ W.cap^2 * W.δ :=
  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (W.size L i) 2) W.moved.le

def row (Γ : ℝ) (i : D) :=
  W.cap^2 * W.δ + A.width i * (log (W.Y i) + (Γ-eulerMascheroniConstant)/2) +
    A.width i * (W.scale/W.δ)^2 / W.Y i ^ 2

def noise (σ : K →+* ℂ) (i : D) := A.width i / W.Y i ^ 2 * average P σ i

theorem row_sum (Γ : ℝ) :
    ((W.budget L).frame.tax (W.budget L).rays)/2 + (∑ i, Cascade.gap P q (W.node L) i) ≤
      W.Z * (A.total L Γ/2 + ∑ i, W.row Γ i) := by
  simp only [W.gap]
  refine (add_le_add (W.budget L).tax_bound ((W.budget L).gap_sum Γ)).trans ?_
  rw [← mul_add,add_left_comm,add_comm (∑ i, (W.budget L).traceEntry i),← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (sum_le_sum fun i _ => ?_)) W.pos.le
  exact add_le_add (add_le_add (W.loss L i) le_rfl) le_rfl

theorem noise_eq (σ : K →+* ℂ) :
    (𝔼 x, ∑ i, (W.budget L).tone (Cascade.values P σ x) i) = ∑ i, W.noise σ i := by
  rw [expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [noise,average,mul_expect]
  refine expect_congr rfl fun x _ => ?_
  change A.width i * ‖Cascade.values P σ x i‖^2 / W.Y i ^ 2 = _
  ring

theorem one_bound (Γ : ℝ) (σ : K →+* ℂ)
    (h : ∀ x, Budget.Aligned (A := A) (L := L) (Cascade.values P σ x)) :
    Cascade.oneFee P q (W.node L) σ ≤ W.Z *
      (A.total L Γ/2 + (∑ i, W.row Γ i) + (∑ i, W.noise σ i)/2) := by
  have he (x : X) := (W.budget L).fee_eq (h x)
  rw [Cascade.oneFee]
  simp only [node,he,expect_add_distrib,Fintype.expect_const,← mul_expect,W.noise_eq L σ]
  have hh := W.row_sum L Γ
  simp only [node,budget] at hh ⊢
  linarith only [hh]

end Pattern
end Goldbach.Arithmetic.Signed.Sheet
end

noncomputable section
namespace Goldbach.Arithmetic.Signed.Sheet.Pattern
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone Sensor NumberField Finset Gauss.Quadratic
open Real (log eulerMascheroniConstant)
open scoped Classical BigOperators

variable {D J G K X : Type} [Fintype D] [DecidableEq D] [Group G] [Fintype G]
  [Field K] [NumberField K] [Fintype X] [Nonempty X] {E : Env X}
  {A : Sheet D J G} {P : Mux K E Unit D 1} {q : Factor}
  (W : A.Pattern P q) (L : (K →+* ℂ) → Split G) (Γ : ℝ)

def base (i : D) := W.cap^2 * W.δ + A.width i *
  (log (W.Y i) + (Γ + 1 - eulerMascheroniConstant)/2 + (W.scale/W.δ)^2 / W.Y i ^ 2)

def budgetSum := W.Z * ((𝔼 σ, A.total (L σ) Γ)/2 + ∑ i, W.base Γ i)

theorem noise_sum (hr : ∀ i, (𝔼 σ, average P σ i) ≤ W.Y i ^ 2) :
    (𝔼 σ, ∑ i, W.noise σ i) ≤ ∑ i, A.width i := by
  rw [expect_sum_comm]
  refine sum_le_sum fun i _ => ?_
  have hw : 0 < A.width i := sub_pos.mpr (A.wide i)
  have hy := sq_pos_of_pos (W.rms i)
  simp only [noise,← mul_expect]
  exact (mul_le_mul_of_nonneg_left (hr i) (div_pos hw hy).le).trans_eq
    (div_mul_cancel₀ _ hy.ne')

theorem ticket_bound (hr : ∀ i, (𝔼 σ, average P σ i) ≤ W.Y i ^ 2)
    (h : ∀ σ x, Budget.Aligned (A := A) (L := L σ) (Cascade.values P σ x)) :
    Glass.Realization.ticket P q (fun σ => W.node (L σ)) ≤ W.budgetSum L Γ := by
  have hh := expect_le_expect (s := univ) (fun σ _ => W.one_bound (L σ) Γ σ (h σ))
  rw [← mul_expect,expect_add_distrib,expect_add_distrib,← expect_div,← expect_div,
    Fintype.expect_const] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ W.pos.le)
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  refine (add_le_add le_rfl (div_le_div_of_nonneg_right (W.noise_sum hr)
    (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  rw [sum_div,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [row,base]
  ring

variable [IsTotallyComplex K] [IsGalois ℚ K]

theorem joint (Z : Glass.Realization K) (V : Finset (FinPlace K)) {κ r : ℝ} (hk : 0 < κ)
    (hr : ∀ i, (𝔼 σ, average P σ i) ≤ W.Y i ^ 2)
    (h : ∀ σ x, Budget.Aligned (A := A) (L := L σ) (Cascade.values P σ x))
    (ha : Z.witnessAt V hk P q r) : r < κ * W.budgetSum L Γ :=
  (Z.collapse (fun σ => W.page (L σ)) W.full W.one V hk ha).trans_le
    (mul_le_mul_of_nonneg_left (W.ticket_bound L Γ hr h) hk.le)

end Goldbach.Arithmetic.Signed.Sheet.Pattern
end
end FileGBTariffs
