import Conjectures.Goldbach.AlreadZetaCompositumC4.Block031
import Conjectures.Erdos.Oai14Beal.PowerPricePart01
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block028

section FileGBPortal
/-!
# 实根因子与正交门

用支集最高坐标证明上三角逆保留原零元位置。不同组可有相同的频率。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic
open Matrix Finset
open scoped Classical Matrix BigOperators ComplexConjugate

variable {D I : Type} [Fintype D] [DecidableEq D]

structure Rising (w : D → ℝ) (A : Mat D) : Prop where
  diag : ∀ i, A i i ≠ 0
  step : ∀ i k, i ≠ k → A i k ≠ 0 → w i < w k

namespace Rising
variable {A : Mat D} {w : D → ℝ} (U : Rising w A)
include U

theorem pivot (x : Vec D) {i : D} (hx : ∀ k, x k ≠ 0 → w k ≤ w i) :
    (A *ᵥ x) i = A i i * x i := by
  change (∑ j, A i j * x j) = _
  refine sum_eq_single_of_mem i (mem_univ _) fun k _ hk => ?_
  by_cases h : x k = 0
  · rw [h,mul_zero]
  have hz : A i k = 0 := by
    by_contra h'
    exact (hx k h).not_gt (U.step i k hk.symm h')
  rw [hz,zero_mul]

theorem last_nonzero (x : Vec D) {i : D} (hi : x i ≠ 0) :
    ∃ j, (A *ᵥ x) j ≠ 0 ∧ ∀ k, x k ≠ 0 → w k ≤ w j := by
  let s := univ.filter fun k => x k ≠ 0
  have hm (k : D) : k ∈ s ↔ x k ≠ 0 := by simp [s]
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image w ⟨i,(hm i).mpr hi⟩
  have h (k : D) (hk : x k ≠ 0) := hmax k ((hm k).mpr hk)
  exact ⟨j,by rw [U.pivot x h]; exact mul_ne_zero (U.diag j) ((hm j).mp hj),h⟩

theorem unit : IsUnit A := by
  refine unit_of_kernel A fun x hx => ?_
  funext i
  by_contra he
  obtain ⟨j,hj,_⟩ := U.last_nonzero x (i := i) he
  exact hj (congrFun hx j)

theorem cancel : A * A⁻¹ = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp U.unit)

theorem col (j i : D) : (A *ᵥ fun k => A⁻¹ k j) i = (1 : Mat D) i j :=
  congrArg (fun B : Mat D => B i j) U.cancel

theorem limit {i j : D} (h : A⁻¹ i j ≠ 0) : w i ≤ w j := by
  obtain ⟨k,hk,hmax⟩ := U.last_nonzero (fun a => A⁻¹ a j) (i := i) h
  rw [U.col j] at hk
  have he : k = j := by
    by_contra he
    exact hk (Matrix.one_apply_ne he)
  exact he ▸ hmax i h

theorem right (j : D) : A⁻¹ j j = (A j j)⁻¹ := by
  have ht := U.pivot (fun k => A⁻¹ k j) (i := j) (fun _ => U.limit)
  rw [U.col,Matrix.one_apply_eq] at ht
  exact (eq_inv_of_mul_eq_one_right ht.symm)

theorem inv : Rising w A⁻¹ := by
  refine ⟨fun j => by rw [U.right]; exact inv_ne_zero (U.diag j),?_⟩
  intro i k he hn
  by_contra ht
  have hh := U.pivot (fun j => A⁻¹ j k) (i := i)
    (fun _ hj => (U.limit hj).trans (le_of_not_gt ht))
  rw [U.col,Matrix.one_apply_ne he] at hh
  exact mul_ne_zero (U.diag i) hn hh.symm

end Rising

namespace RealMatrix
variable {A B : Mat D} (h : RealMatrix A)
include h

theorem neg : RealMatrix (-A) := by
  intro i j
  rw [Matrix.neg_apply,star_neg,h]

theorem sub (k : RealMatrix B) : RealMatrix (A-B) := by
  intro i j
  rw [Matrix.sub_apply,star_sub,h,k]

theorem mul (k : RealMatrix B) : RealMatrix (A*B) := by
  intro i j
  rw [Matrix.mul_apply,star_sum]
  exact sum_congr rfl fun a _ => by rw [star_mul,h,k,mul_comm]

theorem ct : Aᴴ = Aᵀ := by
  ext i j
  exact h j i

theorem inv : RealMatrix A⁻¹ := by
  have he : A⁻¹ᴴ = (A⁻¹)ᵀ := by
    rw [conjTranspose_nonsing_inv,h.ct,transpose_nonsing_inv]
  intro i j
  exact congrArg (fun X : Mat D => X j i) he

end RealMatrix
end OAI.NumberTheory.Beal.Gauss.Quadratic
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic
open Matrix Finset
open scoped Classical Matrix BigOperators ComplexConjugate

variable {D I : Type} [Fintype D] [DecidableEq D]

structure Portal (D : Type) [Fintype D] [DecidableEq D] where
  H : Mat D
  L : Mat D
  N : Mat D
  hr : RealMatrix H
  lr : RealMatrix L
  nr : RealMatrix N
  hu : IsUnit H
  lu : IsUnit L
  symmetric : Hᵀ * N = Nᵀ * H
  identity : Nᵀ * N + Lᵀ * L = Hᵀ * H

namespace Portal
variable (B : Portal D)

def T := B.L * B.H⁻¹
def C := -(B.N * B.H⁻¹)
def S := (B.Tᵀ)⁻¹ * (B.C * B.Tᵀ)

theorem undo : B.H⁻¹ * B.H = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp B.hu)

theorem act : B.T * B.H = B.L := by rw [T,Matrix.mul_assoc,B.undo,mul_one]

theorem pull : B.C * B.H = -B.N := by rw [C,neg_mul,Matrix.mul_assoc,B.undo,mul_one]

theorem tu : IsUnit B.T := B.lu.mul (isUnit_nonsing_inv_iff.mpr B.hu)

theorem tt : IsUnit B.Tᵀ := (isUnit_transpose _).mpr B.tu

theorem tr : RealMatrix B.T := B.lr.mul B.hr.inv
theorem cr : RealMatrix B.C := (B.nr.mul B.hr.inv).neg
theorem sr : RealMatrix B.S := B.tr.trans.inv.mul (B.cr.mul B.tr.trans)

theorem cs : B.Cᵀ = B.C := by
  apply B.hu.mul_right_cancel
  apply ((isUnit_transpose _).mpr B.hu).mul_left_cancel
  rw [← Matrix.mul_assoc,← transpose_mul,B.pull,transpose_neg,neg_mul,mul_neg,B.symmetric]

theorem first : B.C * B.C + B.Tᵀ * B.T = 1 := by
  apply B.hu.mul_right_cancel
  apply ((isUnit_transpose _).mpr B.hu).mul_left_cancel
  have h : B.Hᵀ * B.C = (-B.N)ᵀ := by rw [← B.cs,← transpose_mul,B.pull]
  rw [Matrix.add_mul,Matrix.mul_add,one_mul,Matrix.mul_assoc,B.pull,← Matrix.mul_assoc,h,
    transpose_neg,neg_mul_neg,Matrix.mul_assoc,B.act,← Matrix.mul_assoc,← transpose_mul,
    B.act,B.identity]

theorem cross : B.C * B.Tᵀ = B.Tᵀ * B.S := by
  rw [S,mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp B.tt)]

theorem ss : B.Sᵀ = B.S := by
  have h := congrArg Matrix.transpose B.cross
  rw [transpose_mul,transpose_transpose,B.cs,transpose_mul,transpose_transpose] at h
  have hi : B.Tᵀ * B.T = 1 - B.C * B.C := by rw [← B.first,add_sub_cancel_left]
  apply B.tu.mul_right_cancel
  apply B.tt.mul_left_cancel
  rw [← h,← Matrix.mul_assoc,← Matrix.mul_assoc B.Tᵀ B.S,← B.cross,
    Matrix.mul_assoc B.C,hi,sub_mul,mul_sub,one_mul,mul_one,Matrix.mul_assoc]

def gate : Gate D where
  C := B.C
  T := B.T
  S := B.S
  cs := B.cs
  ss := B.ss
  cr := B.cr
  tr := B.tr
  sr := B.sr
  inv := B.tu
  first := B.first
  cross := B.cross

def node : Node D where
  gate := B.gate
  U := B.H⁻¹
  H := B.H
  realH := B.hr
  undo := B.undo

theorem node_L : B.node.L = B.L := B.act

theorem respects {g : D → I} (hh : Grouped g B.H) (hl : Grouped g B.L)
    (hn : Grouped g B.N) : B.node.Respects g := by
  have ht : Grouped g B.T := hl.mul hh.inv
  have hc : Grouped g B.C := by
    intro i j hij
    rw [C,Matrix.neg_apply,(hn.mul hh.inv) i j hij,neg_zero]
  exact ⟨⟨hc,ht,ht.trans.inv.mul (hc.mul ht.trans)⟩,hh.inv,hh⟩

end Portal
end OAI.NumberTheory.Beal.Gauss.Quadratic
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic
open Matrix Finset
open scoped Classical Matrix BigOperators

variable {D I : Type} [Fintype D] [DecidableEq D]

structure Faces (D : Type) [Fintype D] [DecidableEq D] where
  side : D → Bool
  root : Bool → Mat D
  price : Mat D
  real : ∀ b, RealMatrix (root b)
  equal : ∀ b, (root b)ᵀ * root b = price
  split : ∀ i j, side i ≠ side j → root (side j) i j = 0

namespace Faces
variable (F : Faces D)

def top : Mat D := Matrix.of fun i j => F.root (F.side i) i j
def L : Mat D := Matrix.of fun i j => F.root (!F.side i) i j
def H : Mat D := Matrix.of fun i j => if F.side i = F.side j then F.top i j else 0
def N := F.top - F.H

theorem H_entry (i j : D) : F.H i j = F.root (F.side j) i j := by
  by_cases h : F.side i = F.side j
  · simp [H,top,h]
  rw [H,Matrix.of_apply,if_neg h,F.split i j h]

theorem L_real : RealMatrix F.L := fun i j => F.real _ i j

theorem H_real : RealMatrix F.H := by
  intro i j
  rw [F.H_entry,F.real]

theorem N_real : RealMatrix F.N :=
  RealMatrix.sub (A := F.top) (fun i j => F.real _ i j) F.H_real

theorem grouped {g : D → I} (h : ∀ b, Grouped g (F.root b)) :
    Grouped g F.H ∧ Grouped g F.L ∧ Grouped g F.N := by
  have he : Grouped g F.H := fun i j hij => (F.H_entry i j).trans (h _ i j hij)
  refine ⟨he,fun i j hij => h _ i j hij,?_⟩
  intro i j hij
  rw [N,Matrix.sub_apply,he i j hij,top,Matrix.of_apply,h _ i j hij,sub_zero]

theorem symmetric : F.priceᵀ = F.price := by
  rw [← F.equal false,transpose_mul,transpose_transpose]

theorem H_top : F.Hᵀ * F.top = F.price := by
  ext i j
  rw [← F.equal (F.side i),Matrix.mul_apply,Matrix.mul_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [transpose_apply,transpose_apply,F.H_entry]
  by_cases h : F.side a = F.side i
  · simp only [top,Matrix.of_apply,h]
  rw [F.split a i h,zero_mul,zero_mul]

theorem top_H : F.topᵀ * F.H = F.price := by
  have h := congrArg Matrix.transpose F.H_top
  rwa [transpose_mul,transpose_transpose,F.symmetric] at h

theorem whole : F.topᵀ * F.top + F.Lᵀ * F.L = F.price + F.price := by
  calc
    _ = (F.root false)ᵀ * F.root false + (F.root true)ᵀ * F.root true := by
      ext i j
      simp only [Matrix.add_apply,Matrix.mul_apply,transpose_apply,← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      cases h : F.side k <;> simp [top,L,h,add_comm]
    _ = _ := by rw [F.equal,F.equal]

theorem cross : F.Hᵀ * F.N = F.Nᵀ * F.H := by
  rw [N,Matrix.mul_sub,transpose_sub,Matrix.sub_mul,F.H_top,F.top_H]

theorem identity : F.Nᵀ * F.N + F.Lᵀ * F.L = F.Hᵀ * F.H := by
  rw [N,transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,F.top_H,F.H_top]
  calc
    _ = (F.topᵀ * F.top + F.Lᵀ * F.L) - (F.price + F.price) + F.Hᵀ * F.H := by abel
    _ = _ := by rw [F.whole,sub_self,zero_add]

def portal (hu : IsUnit F.H) (lu : IsUnit F.L) : Portal D where
  H := F.H
  N := F.N
  L := F.L
  hr := F.H_real
  nr := F.N_real
  lr := F.L_real
  hu := hu
  lu := lu
  symmetric := F.cross
  identity := F.identity

theorem same {i j : D} (h : F.side i = F.side j) :
    (F.Hᵀ * F.H) i j = F.price i j := by
  rw [← F.equal (F.side i),Matrix.mul_apply,Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [transpose_apply,transpose_apply,F.H_entry,F.H_entry,h]

theorem other {i j : D} (h : F.side i ≠ F.side j) : (F.Hᵀ * F.H) i j = 0 := by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun k _ => ?_
  rw [transpose_apply,H,Matrix.of_apply,Matrix.of_apply]
  by_cases hk : F.side k = F.side i
  · rw [if_neg (show F.side k ≠ F.side j from fun e => h (hk.symm.trans e)),mul_zero]
  rw [if_neg hk,zero_mul]

end Faces
end OAI.NumberTheory.Beal.Gauss.Quadratic
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic.Faces
open Matrix Finset
open scoped Classical Matrix BigOperators ComplexConjugate

variable {D : Type} [Fintype D] [DecidableEq D] (F : Faces D)

def Aligned (x : Vec D) : Prop :=
  ∀ i k, F.price i k ≠ 0 → x k = if F.side i = F.side k then x i else star (x i)

def wave (x : Vec D) :=
  ∑ i, ∑ k, ((F.Hᵀ * F.H) i k * (star (x i) * x k) + (F.Hᵀ * F.N) i k * (x i * x k))

theorem item {x : Vec D} (h : F.Aligned x) (i k : D) :
    (F.Hᵀ * F.H) i k * (star (x i) * x k) + (F.Hᵀ * F.N) i k * (x i * x k) =
      F.price i k * ((‖x i‖^2:ℝ):ℂ) := by
  rw [N,Matrix.mul_sub,F.H_top,Matrix.sub_apply]
  have he : star (x i) * x i = ((‖x i‖^2:ℝ):ℂ) := by
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
  by_cases hs : F.side i = F.side k
  · rw [F.same hs,sub_self,zero_mul,add_zero]
    by_cases hz : F.price i k = 0
    · rw [hz,zero_mul,zero_mul]
    rw [h i k hz,if_pos hs,he]
  rw [F.other hs,zero_mul,zero_add,sub_zero]
  by_cases hz : F.price i k = 0
  · rw [hz,zero_mul,zero_mul]
  rw [h i k hz,if_neg hs,mul_comm (x i),he]

theorem collapse {x : Vec D} (h : F.Aligned x) {m : D → ℝ}
    (hm : ∀ i, ∑ k, F.price i k = (m i:ℂ)) :
    F.wave x = ((∑ i, m i * ‖x i‖^2 : ℝ) : ℂ) := by
  rw [wave,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [F.item h,← sum_mul,hm,Complex.ofReal_mul]

theorem trace_bound {f : D → ℝ} (h : ∀ i,
    (∑ j, (F.root false i j * F.root false i j).re) ≤ f i) :
    (∑ i, (F.Hᵀ * F.H) i i).re ≤ ∑ i, f i := by
  have ex : (∑ i, (F.Hᵀ * F.H) i i) = ∑ i, F.price i i :=
    sum_congr rfl fun _ _ => F.same rfl
  rw [ex,← F.equal false]
  simp only [Matrix.mul_apply,transpose_apply,Complex.re_sum]
  rw [Finset.sum_comm]
  exact sum_le_sum fun i _ => h i

end OAI.NumberTheory.Beal.Gauss.Quadratic.Faces
end
end FileGBPortal

section FileGBWalk
/-!
# 三角递推和乘积

每个分组内部按实数坐标排序。正向和反向共用一条乘积递推，
对角数值与排序坐标分开指定。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic
open Matrix Finset
open scoped Classical Matrix BigOperators

variable {D I : Type} [Fintype D] [DecidableEq D] {g : D → I}

theorem ordered_product (w f : D → ℝ) (s : Finset D)
    (hw : Set.InjOn w s) :
    1 + (∑ i ∈ s, (f i - 1) * ∏ k ∈ s.filter (fun k => w k < w i), f k) =
      ∏ i ∈ s, f i := by
  induction s using Finset.induction_on_max_value w with
  | empty => simp
  | insert a s ha hm ih =>
    have he : ∀ k ∈ s, w k < w a := by
      intro k hk
      exact (hm k hk).lt_of_ne (fun h => ha
        ((hw (mem_insert_of_mem hk) (mem_insert_self a s) h) ▸ hk))
    have hn (k : D) (hk : k ∈ s) :
        (insert a s).filter (fun i => w i < w k) = s.filter (fun i => w i < w k) := by
      rw [filter_insert,if_neg (hm k hk).not_gt]
    have hh : (insert a s).filter (fun k => w k < w a) = s := by
      rw [filter_insert,if_neg (lt_irrefl _),filter_true_of_mem he]
    have hi := ih (hw.mono (show (s : Set D) ⊆ ↑(insert a s) from fun _ h => mem_insert_of_mem h))
    rw [sum_insert ha,prod_insert ha,hh]
    have heq := sum_congr (s₁ := s) rfl fun k hk =>
      congrArg (fun t : Finset D => (f k - 1) * ∏ i ∈ t, f i) (hn k hk)
    rw [heq,← hi]
    ring

structure Walk (g : D → I) where
  w : D → ℝ
  z : D → ℝ
  m : D → ℝ
  pos : ∀ i, 0 < m i
  order : ∀ i k, g i = g k → w i = w k → i = k
  simple : ∀ i k, g i = g k → z i = z k → i = k

namespace Walk
variable (A : Walk g)

def before (i k : D) := g i = g k ∧ A.w i < A.w k

theorem irrefl (i : D) : ¬A.before i i := fun h => lt_irrefl _ h.2

theorem trans {i k l : D} (h : A.before i k) (h' : A.before k l) :
    A.before i l := ⟨h.1.trans h'.1,h.2.trans h'.2⟩

theorem neq {i k : D} (h : A.before i k) : A.z i ≠ A.z k :=
  fun he => A.irrefl _ (A.simple i k h.1 he ▸ h)

def right (i : D) := univ.filter (A.before i)
def left (i : D) := univ.filter fun k => A.before k i
def interior (i k : D) := univ.filter fun t => A.before i t ∧ A.before t k

def step (i k : D) := 1 + A.m k / (A.z i - A.z k)

def piece (i k : D) :=
  if A.before i k then (A.step i k - 1) * (∏ t ∈ A.interior i k, A.step i t) else 0

def entry (i k : D) := (if i = k then (1:ℝ) else 0) + A.piece i k

def row (i : D) := ∏ k ∈ A.right i, A.step i k

theorem entry_self (i : D) : A.entry i i = 1 := by simp [entry,piece,A.irrefl]

theorem entry_other {i k : D} (hi : i ≠ k) (h : ¬A.before i k) : A.entry i k = 0 := by
  simp [entry,piece,hi,h]

theorem entry_support {i k : D} (h : A.entry i k ≠ 0) : i = k ∨ A.before i k :=
  or_iff_not_imp_left.mpr (fun hi => Classical.byContradiction fun hb => h (A.entry_other hi hb))

theorem entry_sum (i : D) (s : Finset D) (hi : i ∈ s)
    (hs : ∀ k ∈ s, ∀ t, A.before i t → A.before t k → t ∈ s) :
    (∑ k ∈ s, A.entry i k) = ∏ k ∈ s.filter (A.before i), A.step i k := by
  have hu : Set.InjOn A.w ↑(s.filter (A.before i)) := by
    intro k hk l hl he
    exact A.order k l ((mem_filter.mp hk).2.1.symm.trans (mem_filter.mp hl).2.1) he
  have he (k : D) (hk : k ∈ s.filter (A.before i)) :
      (s.filter (A.before i)).filter (fun t => A.w t < A.w k) = A.interior i k := by
    obtain ⟨hk,hg,_⟩ := mem_filter.mp hk
    ext t
    simp only [interior,mem_filter,mem_univ,true_and]
    exact ⟨fun h => ⟨h.1.2,h.1.2.1.symm.trans hg,h.2⟩,
      fun h => ⟨⟨hs k hk t h.1 h.2,h.1⟩,h.2.2⟩⟩
  rw [← ordered_product _ _ _ hu]
  simp only [entry,piece,sum_add_distrib,← sum_filter]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp [Finset.filter_eq,hi]
  exact sum_congr rfl fun k hk => by rw [he k hk]

theorem sum_all (i : D) : (∑ k, A.entry i k) = A.row i :=
  A.entry_sum i univ (mem_univ _) (fun _ _ _ _ _ => mem_univ _)

theorem sum_left {i j : D} (h : A.before i j) :
    (∑ k ∈ A.left j, A.entry i k) = ∏ k ∈ A.interior i j, A.step i k := by
  have ht : i ∈ A.left j := mem_filter.mpr ⟨mem_univ _,h⟩
  have he : (A.left j).filter (A.before i) = A.interior i j := by
    ext k
    simp [left,interior,and_comm]
  rw [A.entry_sum i _ ht,he]
  intro k hk l _ hl
  exact mem_filter.mpr ⟨mem_univ _,A.trans hl (mem_filter.mp hk).2⟩

theorem off_left {i j : D} (h : ¬A.before i j) :
    (∑ k ∈ A.left j, A.entry i k) = 0 := by
  refine sum_eq_zero fun k hk => ?_
  have ht : A.before k j := (mem_filter.mp hk).2
  by_contra hn
  rcases A.entry_support hn with he|he
  · exact h (he.symm ▸ ht)
  exact h (A.trans he ht)

theorem equation (i j : D) :
    A.entry i j * A.z j + (∑ k ∈ A.left j, A.entry i k) * A.m j =
      A.z i * A.entry i j := by
  by_cases h : A.before i j
  · have he : i ≠ j := fun he => A.irrefl _ (he ▸ h)
    rw [A.sum_left h,entry,if_neg he,zero_add,piece,if_pos h,step,add_sub_cancel_left]
    field_simp [(sub_ne_zero.mpr (A.neq h))]
    <;> ring
  rw [A.off_left h,zero_mul,add_zero]
  rcases eq_or_ne i j with he|he
  · rw [he,mul_comm]
  rw [A.entry_other he h,zero_mul,mul_zero]

end Walk
end OAI.NumberTheory.Beal.Gauss.Quadratic
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic.Walk
open Matrix Finset
open scoped Classical Matrix BigOperators ComplexConjugate

variable {D I : Type} [Fintype D] [DecidableEq D] {g : D → I} (A : Walk g)

def rev : Walk g where
  w i := -A.w i
  z := A.z
  m := A.m
  pos := A.pos
  order i k hg he := A.order i k hg (neg_injective he)
  simple := A.simple

theorem rev_before (i k : D) : A.rev.before i k ↔ A.before k i := by
  simp only [before,rev,neg_lt_neg_iff,eq_comm (a := g i)]

def T : Mat D := Matrix.of fun i j => (A.entry i j : ℂ)
def B : Mat D := Matrix.of fun i j =>
  if i = j then A.z i else if A.before i j then A.m j else 0
def Z : Mat D := diagonal fun i => (A.z i : ℂ)
def M : Mat D := diagonal fun i => (A.m i : ℂ)

theorem M_unit : IsUnit A.M := by
  refine unit_of_kernel _ fun x hx => ?_
  funext i
  have h := congrFun hx i
  rw [M,mulVec_diagonal,Pi.zero_apply] at h
  exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr (A.pos i).ne')

theorem M_cancel : A.M * A.M⁻¹ = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp A.M_unit)

theorem T_self (i : D) : A.T i i = 1 := by simp [T,entry_self]

theorem support {i j : D} (h : A.T i j ≠ 0) : i = j ∨ A.before i j :=
  A.entry_support (fun he => h (by rw [T,Matrix.of_apply,he,Complex.ofReal_zero]))

theorem T_grouped : Grouped g A.T := by
  intro i j he
  rw [T,Matrix.of_apply,A.entry_other (fun h => he (congrArg g h)) (fun h => he h.1),
    Complex.ofReal_zero]

theorem T_upper : Rising A.w A.T :=
  ⟨fun i => by rw [T_self];exact one_ne_zero,fun _ _ hi h => ((A.support h).resolve_left hi).2⟩

theorem T_real : RealMatrix A.T := by
  intro i j
  rw [T,Matrix.of_apply,Complex.star_def,Complex.conj_ofReal]

theorem B_entry (i j : D) : A.B i j =
    (if i = j then (A.z j:ℂ) else 0) + if i ∈ A.left j then (A.m j:ℂ) else 0 := by
  rcases eq_or_ne i j with h|h
  · subst i
    simp [B,left,A.irrefl]
  simp [B,left,h]

theorem diagonalize : A.T * A.B = A.Z * A.T := by
  ext i j
  rw [Z,diagonal_mul,Matrix.mul_apply]
  simp only [B_entry,mul_add,sum_add_distrib,mul_ite,mul_zero,ite_false,
    Finset.sum_ite_eq',mem_univ,if_true,← sum_filter,← sum_mul]
  rw [Finset.filter_mem_eq_of_subset (Finset.subset_univ (A.left j))]
  simpa only [T,Matrix.of_apply,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sum] using
    congrArg Complex.ofReal (A.equation i j)

theorem dual : A.M * A.B = A.rev.Bᵀ * A.M := by
  ext i j
  rw [M,diagonal_mul,mul_diagonal,transpose_apply]
  by_cases h : i = j
  · subst j
    simp [B,rev,mul_comm]
  simp only [B,Matrix.of_apply,A.rev_before,ite_eq_right h,ite_eq_right (Ne.symm h)]
  split <;> simp [rev]

def V := A.M⁻¹ * (A.rev.Tᵀ * A.M)

theorem M_V : A.M * A.V = A.rev.Tᵀ * A.M := by
  rw [V,← Matrix.mul_assoc,A.M_cancel,one_mul]

theorem M_Z : A.M * A.Z = A.Z * A.M := by
  simp only [M,Z,diagonal_mul_diagonal,mul_comm]

theorem eigen : A.B * A.V = A.V * A.Z := by
  have h := congrArg Matrix.transpose A.rev.diagonalize
  rw [transpose_mul,transpose_mul] at h
  have he : A.rev.Zᵀ = A.Z := by rw [Z,diagonal_transpose];rfl
  rw [he] at h
  apply A.M_unit.mul_left_cancel
  rw [← Matrix.mul_assoc,A.dual,Matrix.mul_assoc,A.M_V,← Matrix.mul_assoc,h,
    Matrix.mul_assoc,← A.M_Z,← Matrix.mul_assoc,← A.M_V,Matrix.mul_assoc]

theorem V_entry (i j : D) : (A.m i:ℂ) * A.V i j = A.rev.T j i * (A.m j:ℂ) := by
  have h := congrArg (fun X : Mat D => X i j) A.M_V
  change (A.M * A.V) i j = (A.rev.Tᵀ * A.M) i j at h
  rwa [M,diagonal_mul,mul_diagonal,transpose_apply] at h

theorem V_self (i : D) : A.V i i = 1 := by
  have h := A.V_entry i i
  rw [T_self,one_mul] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (A.pos i).ne') (h.trans (mul_one _).symm)

theorem V_grouped : Grouped g A.V :=
  (grouped_diagonal g _).inv.mul (A.rev.T_grouped.trans.mul (grouped_diagonal g _))

theorem V_support {i j : D} (h : A.V i j ≠ 0) : i = j ∨ A.before i j := by
  have hm := mul_ne_zero (Complex.ofReal_ne_zero.mpr (A.pos i).ne') h
  rw [A.V_entry] at hm
  rcases A.rev.support (left_ne_zero_of_mul hm) with he|he
  · exact Or.inl he.symm
  exact Or.inr ((A.rev_before j i).mp he)

theorem off {X : Mat D} (hx : Grouped g X) (hz : A.Z * X = X * A.Z)
    {i j : D} (h : i ≠ j) : X i j = 0 := by
  by_cases hg : g i = g j
  · have he := congrArg (fun Y : Mat D => Y i j) hz
    change (A.Z * X) i j = (X * A.Z) i j at he
    rw [Z,diagonal_mul,mul_diagonal,mul_comm (X i j)] at he
    by_contra hn
    exact h (A.simple i j hg (Complex.ofReal_injective (mul_right_cancel₀ hn he)))
  exact hx i j hg

theorem TV : A.T * A.V = 1 := by
  ext i j
  rcases eq_or_ne i j with he|he
  · subst j
    rw [Matrix.one_apply_eq,Matrix.mul_apply,sum_eq_single_of_mem i (mem_univ _),T_self,
      V_self,one_mul]
    intro k _ hn
    by_contra hm
    have h := (A.support (left_ne_zero_of_mul hm)).resolve_left hn.symm
    have h' := (A.V_support (right_ne_zero_of_mul hm)).resolve_left hn
    exact A.irrefl i (A.trans h h')
  rw [Matrix.one_apply_ne he]
  refine A.off (A.T_grouped.mul A.V_grouped) ?_ he
  rw [← Matrix.mul_assoc,← A.diagonalize,Matrix.mul_assoc,A.eigen,Matrix.mul_assoc]

theorem VT : A.V * A.T = 1 := mul_eq_one_comm.mp A.TV

theorem paired : A.Tᵀ * (A.M * A.rev.T) = A.M := by
  have h : A.rev.Tᵀ * A.M * A.T = A.M := by
    rw [← A.M_V,Matrix.mul_assoc,A.VT,mul_one]
  have he := congrArg Matrix.transpose h
  rwa [transpose_mul,transpose_mul,transpose_transpose,M,diagonal_transpose] at he

end OAI.NumberTheory.Beal.Gauss.Quadratic.Walk
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic.Walk
open Matrix Finset
open scoped Classical Matrix BigOperators ComplexConjugate

variable {D I : Type} [Fintype D] [DecidableEq D] {g : D → I} (A : Walk g)

def mass : Vec D := fun i => (A.m i:ℂ)

def factor (i : D) := A.m i * A.rev.row i / A.row i

def root : Mat D := diagonal (fun i => ((√(A.factor i)):ℂ)) * A.T

def metric := A.rootᵀ * A.root

theorem metric_grouped : Grouped g A.metric :=
  ((grouped_diagonal g _).mul A.T_grouped).trans.mul ((grouped_diagonal g _).mul A.T_grouped)

theorem root_entry (i j : D) : A.root i j = (√(A.factor i):ℂ) * (A.entry i j:ℂ) := by
  rw [root,diagonal_mul]
  rfl

theorem root_real : RealMatrix A.root := by
  intro i j
  rw [A.root_entry,star_mul,Complex.star_def,Complex.conj_ofReal,
    Complex.conj_ofReal,mul_comm]

theorem root_grouped : Grouped g A.root := (grouped_diagonal g _).mul A.T_grouped

theorem root_diag (i : D) : A.root i i = (√(A.factor i):ℂ) := by
  rw [root,diagonal_mul,T_self,mul_one]

theorem root_support {i j : D} (h : A.root i j ≠ 0) : i = j ∨ A.before i j := by
  rw [root,diagonal_mul] at h
  exact A.support (right_ne_zero_of_mul h)

theorem symmetric : A.metricᵀ = A.metric := by rw [metric,transpose_mul,transpose_transpose]

theorem eigen_root : A.root * A.B = A.Z * A.root := by
  rw [root,Matrix.mul_assoc,A.diagonalize,← Matrix.mul_assoc,← Matrix.mul_assoc A.Z]
  congr 1
  simp only [Z,diagonal_mul_diagonal,mul_comm]

theorem self_adjoint : A.metric * A.B = A.Bᵀ * A.metric := by
  have h := congrArg Matrix.transpose A.eigen_root
  rw [transpose_mul,transpose_mul,Z,diagonal_transpose] at h
  rw [metric,Matrix.mul_assoc,A.eigen_root,← Matrix.mul_assoc A.Bᵀ,h,Matrix.mul_assoc]
  rfl

theorem T_one (i : D) : (A.T *ᵥ (1 : Vec D)) i = (A.row i:ℂ) := by
  change (∑ j, A.T i j * (1:ℂ)) = _
  simp only [T,Matrix.of_apply,mul_one,← Complex.ofReal_sum,A.sum_all]

theorem M_one : A.M *ᵥ (1 : Vec D) = A.mass := by
  funext i
  rw [M,mulVec_diagonal,Pi.one_apply,mul_one]
  rfl

structure Regular : Prop where
  direct : ∀ i, 0 < A.row i
  dual : ∀ i, 0 < A.rev.row i

namespace Regular
variable {A} (h : A.Regular)
include h

theorem pos (i : D) : 0 < A.factor i :=
  div_pos (mul_pos (A.pos i) (h.dual i)) (h.direct i)

theorem factorization : A.metric = A.Tᵀ * (diagonal (fun i => (A.factor i:ℂ)) * A.T) := by
  have hh : diagonal (fun i => (√(A.factor i):ℂ)) * diagonal (fun i => (√(A.factor i):ℂ)) =
      diagonal (fun i => (A.factor i:ℂ)) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (h.pos _).le]
  rw [metric,root,transpose_mul,diagonal_transpose,Matrix.mul_assoc,
    ← Matrix.mul_assoc (diagonal _),hh]

theorem scale : diagonal (fun i => (A.factor i:ℂ)) *ᵥ A.T *ᵥ (1 : Vec D) =
    A.M *ᵥ A.rev.T *ᵥ (1 : Vec D) := by
  funext i
  rw [mulVec_diagonal,M,mulVec_diagonal,A.T_one,A.rev.T_one,← Complex.ofReal_mul,
    ← Complex.ofReal_mul,factor,div_mul_cancel₀ _ (h.direct _).ne']

theorem mass_eq : A.metric *ᵥ (1 : Vec D) = A.mass := by
  rw [h.factorization,← mulVec_mulVec,← mulVec_mulVec,h.scale,
    mulVec_mulVec (1 : Vec D) A.M A.rev.T,mulVec_mulVec,A.paired,A.M_one]

theorem mass_row (i : D) : (∑ k, A.metric i k) = (A.m i : ℂ) := by
  have he := congrFun h.mass_eq i
  simpa only [mulVec,dotProduct,Pi.one_apply,mul_one,mass] using he

end Regular

def jordan (X : Mat D) := A.Vᵀ * X * A.V

theorem jordan_eq {X : Mat D} (hx : X * A.B = A.Bᵀ * X) :
    A.Z * A.jordan X = A.jordan X * A.Z := by
  have he := congrArg Matrix.transpose A.eigen
  rw [transpose_mul,transpose_mul,Z,diagonal_transpose] at he
  have hv : A.Z * A.Vᵀ = A.Vᵀ * A.Bᵀ := he.symm
  rw [jordan,← Matrix.mul_assoc,← Matrix.mul_assoc,hv,Matrix.mul_assoc A.Vᵀ A.Bᵀ X,
    ← hx,Matrix.mul_assoc,Matrix.mul_assoc,A.eigen]
  <;> simp only [Matrix.mul_assoc]

theorem jordan_mul {X : Mat D} (hm : X *ᵥ (1 : Vec D) = A.mass) :
    A.jordan X *ᵥ A.T *ᵥ (1 : Vec D) = A.Vᵀ *ᵥ A.mass := by
  rw [jordan,← mulVec_mulVec,mulVec_mulVec (1 : Vec D) A.V A.T,A.VT,
    one_mulVec,← mulVec_mulVec,hm]

theorem jordan_recover (X : Mat D) : A.Tᵀ * A.jordan X * A.T = X := by
  rw [jordan,← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,A.VT,transpose_one,
    one_mul,Matrix.mul_assoc,A.VT,mul_one]

structure Balanced (X : Mat D) : Prop where
  grouped : Grouped g X
  links : X * A.B = A.Bᵀ * X
  weight : X *ᵥ (1 : Vec D) = A.mass

theorem jordan_off {X : Mat D} (h : A.Balanced X) {i j : D} (he : i ≠ j) :
    A.jordan X i j = 0 :=
  A.off ((A.V_grouped.trans.mul h.grouped).mul A.V_grouped) (A.jordan_eq h.links) he

theorem jordan_diag {X : Mat D} (h : A.Balanced X) (i : D) :
    A.jordan X i i * (A.row i:ℂ) = (A.Vᵀ *ᵥ A.mass) i := by
  rw [← A.jordan_mul h.weight]
  change _ = ∑ k, A.jordan X i k * (A.T *ᵥ (1 : Vec D)) k
  rw [sum_eq_single_of_mem i (mem_univ _),A.T_one]
  intro k _ he
  rw [A.jordan_off h he.symm,zero_mul]

theorem unique (ha : A.Regular) {X : Mat D} (hx : A.Balanced X) : X = A.metric := by
  have hy : A.Balanced A.metric := ⟨A.metric_grouped,A.self_adjoint,ha.mass_eq⟩
  have h : A.jordan X = A.jordan A.metric := by
    ext i j
    rcases eq_or_ne i j with he|he
    · subst j
      exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (ha.direct i).ne')
        ((A.jordan_diag hx i).trans (A.jordan_diag hy i).symm)
    rw [A.jordan_off hx he,A.jordan_off hy he]
  calc
    X = _ := (A.jordan_recover X).symm
    _ = _ := by rw [h,A.jordan_recover]

end OAI.NumberTheory.Beal.Gauss.Quadratic.Walk
end
end FileGBWalk

section FileGBStripe
/-!
# 实际分组内的两个方向

正反各建一个实三角根。两个伴随关系之和只含分组质量。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic
open Finset Matrix
open scoped Classical Matrix BigOperators

variable {D I : Type} [Fintype D] [DecidableEq D] {g : D → I}

structure Stripe (g : D → I) where
  a : D → ℝ
  b : D → ℝ
  width : ∀ i, a i < b i
  apart : ∀ i k, g i = g k → i ≠ k → b i < a k ∨ b k < a i

namespace Stripe
variable (S : Stripe g)

theorem plain (i k : D) (hg : g i = g k) (h : S.b i = S.b k) : i = k := by
  by_contra hn
  rcases S.apart i k hg hn with he|he <;> linarith only [he,h,S.width i,S.width k]

def walk : Walk g where
  w := S.b
  z := S.b
  m i := S.b i - S.a i
  pos i := sub_pos.mpr (S.width i)
  order := S.plain
  simple := S.plain

def flip : Stripe g where
  a i := -S.b i
  b i := -S.a i
  width i := neg_lt_neg (S.width i)
  apart i k hg hn := (S.apart i k hg hn).symm.imp neg_lt_neg neg_lt_neg

theorem back : S.flip.flip = S := by
  cases S
  simp [flip]

theorem same_mass (i : D) : S.flip.walk.m i = S.walk.m i := by
  change -S.a i - -S.b i = S.b i - S.a i
  ring

theorem direct {i j : D} (h : S.walk.before i j) : S.b i < S.a j := by
  have hj : S.b i < S.b j := h.2
  rcases S.apart i j h.1 (fun e => S.walk.irrefl i (e.symm ▸ h)) with he|he
  · exact he
  exact (hj.not_ge ((he.trans (S.width i)).le)).elim

theorem turn (i k : D) : S.flip.walk.before i k ↔ S.walk.before k i := by
  constructor
  · intro h
    have hs := S.flip.direct h
    change -S.a i < -S.b k at hs
    exact ⟨h.1.symm,(neg_lt_neg_iff.mp hs).trans (S.width i)⟩
  intro h
  exact ⟨h.1.symm,neg_lt_neg ((S.width k).trans (S.direct h))⟩

theorem ratio {i k : D} (hg : g i = g k) (hi : i ≠ k) :
    S.walk.step i k = (S.b i - S.a k)/(S.b i - S.b k) := by
  change 1 + (S.b k - S.a k)/(S.b i - S.b k) = _
  have hn := sub_ne_zero.mpr (show S.b i ≠ S.b k from fun he => hi (S.plain i k hg he))
  field_simp
  <;> ring

theorem step_pos {i k : D} (hg : g i = g k) (hi : i ≠ k) :
    0 < S.walk.step i k := by
  rw [S.ratio hg hi]
  rcases S.apart i k hg hi with he|he
  · exact div_pos_of_neg_of_neg (sub_neg.mpr he) (sub_neg.mpr (he.trans (S.width k)))
  exact div_pos (sub_pos.mpr ((S.width k).trans (he.trans (S.width i))))
    (sub_pos.mpr (he.trans (S.width i)))

theorem regular : S.walk.Regular := by
  constructor
  · intro i
    refine prod_pos fun k hk => ?_
    have ht : S.walk.before i k := (mem_filter.mp hk).2
    exact S.step_pos ht.1 (fun e => S.walk.irrefl i (e.symm ▸ ht))
  intro i
  refine prod_pos fun k hk => ?_
  have ht : S.walk.rev.before i k := (mem_filter.mp hk).2
  exact S.step_pos ht.1 (fun e => S.walk.rev.irrefl i (e.symm ▸ ht))

def lump : Mat D := Matrix.of (fun i j => if g i = g j then (S.walk.m j:ℂ) else 0)

theorem complement : S.walk.B + S.flip.walk.B = S.lump := by
  ext i j
  rw [Matrix.add_apply,Walk.B,Walk.B,lump,Matrix.of_apply,Matrix.of_apply,Matrix.of_apply,
    S.turn,S.same_mass]
  rcases eq_or_ne i j with h|h
  · subst j
    simp only [if_true]
    change (S.b i:ℂ) + ((-S.a i:ℝ):ℂ) = ((S.b i - S.a i:ℝ):ℂ)
    simp [sub_eq_add_neg]
  rw [if_neg h,if_neg h]
  by_cases he : g i = g j
  · rw [if_pos he]
    rcases lt_or_gt_of_ne (show S.b i ≠ S.b j from fun e => h (S.plain i j he e)) with h₁|h₁
    · rw [if_pos (show S.walk.before i j from ⟨he,h₁⟩),
        if_neg (show ¬S.walk.before j i from fun z => h₁.not_gt z.2),add_zero]
    rw [if_neg (show ¬S.walk.before i j from fun z => h₁.not_gt z.2),
      if_pos (show S.walk.before j i from ⟨he.symm,h₁⟩),zero_add]
  rw [if_neg he,if_neg (show ¬S.walk.before i j from fun z => he z.1),
    if_neg (show ¬S.walk.before j i from fun z => he z.1.symm),zero_add]

theorem lump_weight {X : Mat D} (h : Grouped g X)
    (hs : ∀ i, (∑ k, X i k) = (S.walk.m i:ℂ)) (i j : D) :
    (X * S.lump) i j = if g i = g j then (S.walk.m i:ℂ) * S.walk.m j else 0 := by
  rw [Matrix.mul_apply,lump]
  by_cases he : g i = g j
  · rw [if_pos he,← hs i,sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [Matrix.of_apply]
    by_cases hk : g i = g k
    · rw [if_pos (hk.symm.trans he)]
    rw [h i k hk,zero_mul,zero_mul]
  rw [if_neg he]
  refine sum_eq_zero fun k _ => ?_
  rw [Matrix.of_apply]
  by_cases hk : g i = g k
  · rw [if_neg (show g k ≠ g j from fun e => he (hk.trans e)),mul_zero]
  rw [h i k hk,zero_mul]

theorem lump_adjoint :
    S.walk.metric * S.lump = S.lumpᵀ * S.walk.metric := by
  have he : S.walk.metric * S.lump = (S.walk.metric * S.lump)ᵀ := by
    ext i j
    rw [transpose_apply,S.lump_weight S.walk.metric_grouped S.regular.mass_row,
      S.lump_weight S.walk.metric_grouped S.regular.mass_row,eq_comm (a := g j),mul_comm]
  rwa [transpose_mul,Walk.symmetric] at he

theorem reflect : S.flip.walk.metric = S.walk.metric := by
  refine (S.flip.walk.unique S.flip.regular
    ⟨S.walk.metric_grouped,?_,?_⟩).symm
  · have he := S.lump_adjoint
    rw [← S.complement,Matrix.mul_add,transpose_add,Matrix.add_mul,S.walk.self_adjoint] at he
    exact add_left_cancel he
  rw [S.regular.mass_eq]
  funext i
  rw [Walk.mass,Walk.mass,S.same_mass]

end Stripe
end OAI.NumberTheory.Beal.Gauss.Quadratic
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic
open Matrix Finset
open scoped Classical Matrix BigOperators

variable {D I : Type} [Fintype D] [DecidableEq D] {g : D → I} {w : D → ℝ}

def Stripe.read (S : Stripe g) (b : Bool) := if b then S.flip else S

structure Pose (g : D → I) (w : D → ℝ) extends Stripe g where
  side : D → Bool
  sorted : ∀ i j, toStripe.walk.before i j →
    (side i ≠ side j → side i = false) ∧
    (side i = side j → if side i then w j < w i else w i < w j)

namespace Pose
variable (P : Pose g w)

theorem order (b : Bool) {i j : D} (h : (P.read b).walk.before i j) :
    (P.side i ≠ P.side j → P.side i = b) ∧
      (P.side i = P.side j → if P.side i = b then w i < w j else w j < w i) := by
  cases b with
  | false =>
    have hh := P.sorted i j h
    exact ⟨hh.1,fun he => by
      have ht := hh.2 he
      cases hs : P.side i <;> simp [hs] at ht ⊢ <;> exact ht⟩
  | true =>
    have hh := P.sorted j i ((P.turn i j).mp h)
    constructor
    · intro he
      have hs := hh.1 he.symm
      cases hi : P.side i
      · exact (he (hi.trans hs.symm)).elim
      rfl
    intro he
    have ht := hh.2 he.symm
    rw [← he] at ht
    exact ht

def faces : Faces D where
  side := P.side
  root b := (P.read b).walk.root
  price := P.walk.metric
  real b := (P.read b).walk.root_real
  equal b := by
    cases b
    · rfl
    exact P.reflect
  split i j h := by
    by_contra hn
    have ht := ((P.read (P.side j)).walk.root_support hn).resolve_left
      (fun he => h (congrArg P.side he))
    exact h ((P.order (P.side j) ht).1 h)

def first (i : D) := (P.read (P.side i)).walk.factor i
def last (i : D) := (P.read (!P.side i)).walk.factor i

theorem first_pos (i : D) : 0 < P.first i := (P.read (P.side i)).regular.pos i
theorem last_pos (i : D) : 0 < P.last i := (P.read (!P.side i)).regular.pos i

theorem H_diag (i : D) : P.faces.H i i = (√(P.first i):ℂ) := by
  rw [Faces.H_entry]
  exact (P.read (P.side i)).walk.root_diag i

theorem L_diag (i : D) : P.faces.L i i = (√(P.last i):ℂ) :=
  (P.read (!P.side i)).walk.root_diag i

theorem rise : Rising w P.faces.H := by
  constructor
  · intro i
    rw [P.H_diag]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (P.first_pos i)).ne'
  intro i j hi hn
  rw [Faces.H_entry] at hn
  have hh := ((P.read (P.side j)).walk.root_support hn).resolve_left hi
  have ht := P.order (P.side j) hh
  have he : P.side i = P.side j := Classical.byContradiction fun e => e (ht.1 e)
  simpa only [if_pos he] using ht.2 he

theorem fall : Rising (fun i => -w i) P.faces.L := by
  constructor
  · intro i
    rw [P.L_diag]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (P.last_pos i)).ne'
  intro i j hi hn
  have hh := ((P.read (!P.side i)).walk.root_support hn).resolve_left hi
  have ht := P.order (!P.side i) hh
  have hp : P.side i ≠ (!P.side i) := by cases P.side i <;> decide
  have he : P.side i = P.side j := Classical.byContradiction fun e => hp (ht.1 e)
  exact neg_lt_neg (by simpa only [if_neg hp] using ht.2 he)

def portal := P.faces.portal P.rise.unit P.fall.unit

theorem grouped : P.portal.node.Respects g := by
  obtain ⟨hh,hl,hn⟩ := P.faces.grouped (fun b => (P.read b).walk.root_grouped)
  exact P.portal.respects hh hl hn

theorem L_entry (i : D) : P.portal.node.L i i = (√(P.last i):ℂ) :=
  congrArg (fun X : Mat D => X i i) P.portal.node_L |>.trans (P.L_diag i)

theorem U_entry (i : D) : P.portal.node.U i i = (√(P.first i):ℂ)⁻¹ :=
  (P.rise.right i).trans (congrArg Inv.inv (P.H_diag i))

theorem L_step {i j : D} (hi : i ≠ j) (hn : P.portal.node.L i j ≠ 0) :
    w j < w i := by
  rw [Portal.node_L] at hn
  exact neg_lt_neg_iff.mp (P.fall.step i j hi hn)

theorem U_step {i j : D} (hi : i ≠ j) (hn : P.portal.node.U i j ≠ 0) :
    w i < w j := P.rise.inv.step i j hi hn

end Pose
end OAI.NumberTheory.Beal.Gauss.Quadratic
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic
open Matrix Finset
open scoped Classical Matrix BigOperators

variable {D I : Type} [Fintype D] [DecidableEq D] {g : D → I}

theorem span_product {δ : ℝ} (hδ : 0 < δ) (l u : D → ℝ) (s : Finset D)
    (hw : ∀ i ∈ s, δ ≤ l i ∧ l i ≤ u i)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → l i ≤ l j → u i ≤ l j) :
    ∀ R, δ ≤ R → (∀ i ∈ s, u i ≤ R) → (∏ i ∈ s, u i / l i) ≤ R/δ := by
  induction s using Finset.induction_on_max_value l with
  | empty =>
    intro R hr _
    rw [prod_empty]
    exact (one_le_div hδ).mpr hr
  | insert a s ha hm ih =>
    intro R hr hu
    have ha' := hw a (mem_insert_self a s)
    have hp : 0 < l a := hδ.trans_le ha'.1
    have ht := ih (fun i hi => hw i (mem_insert_of_mem hi))
      (fun i hi j hj => hs i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
      (l a) ha'.1 (fun i hi => hs i (mem_insert_of_mem hi) a (mem_insert_self a s)
        (fun e => ha (e ▸ hi)) (hm i hi))
    rw [prod_insert ha]
    calc
      _ ≤ u a/l a * (l a/δ) := mul_le_mul_of_nonneg_left ht
        (div_nonneg (hp.le.trans ha'.2) hp.le)
      _ = u a/δ := by rw [← mul_div_assoc,div_mul_cancel₀ _ hp.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (hu a (mem_insert_self a s)) hδ.le

namespace Stripe
variable (S : Stripe g)

theorem piece_nonpos (i j : D) : S.walk.piece i j ≤ 0 := by
  rw [Walk.piece]
  split
  · rename_i h
    have ht := S.direct h
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (prod_nonneg fun k hk => ?_)
    · rw [Walk.step,add_sub_cancel_left]
      exact (div_neg_of_pos_of_neg (S.walk.pos j) (sub_neg.mpr h.2)).le
    have he : S.walk.before i k := (mem_filter.mp hk).2.1
    exact (S.step_pos he.1 (fun e => S.walk.irrefl i (e.symm ▸ he))).le
  exact le_rfl

theorem coefficient_bound (i : D) : (∑ j, (S.walk.entry i j)^2) ≤ 2 := by
  have ha := S.walk.sum_all i
  simp only [Walk.entry,sum_add_distrib] at ha
  simp at ha
  have h : (∑ j, -S.walk.piece i j) ≤ 1 := by
    rw [sum_neg_distrib]
    linarith only [ha,S.regular.direct i]
  have hn (j : D) (_ : j ∈ univ) : 0 ≤ -S.walk.piece i j := neg_nonneg.mpr (S.piece_nonpos i j)
  have hp := (Finset.sum_sq_le_sq_sum_of_nonneg hn).trans (pow_le_pow_left₀ (sum_nonneg hn) h 2)
  simp only [neg_sq,one_pow] at hp
  have he (j : D) : S.walk.entry i j ^ 2 =
      (if i = j then 1 else 0) + (S.walk.piece i j)^2 := by
    rcases eq_or_ne i j with hj|hj
    · subst j
      rw [Walk.entry_self,Walk.piece,if_neg (S.walk.irrefl _),if_pos rfl]
      norm_num
    rw [Walk.entry,if_neg hj,zero_add,zero_add]
  simp only [he,sum_add_distrib]
  simp
  <;> linarith only [hp]

theorem row_bound (i : D) :
    (∑ j, (S.walk.root i j * S.walk.root i j).re) ≤ 2*S.walk.factor i := by
  have he (j : D) : (S.walk.root i j * S.walk.root i j).re =
      S.walk.factor i * S.walk.entry i j ^ 2 := by
    rw [Walk.root_entry,← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re,
      ← sq,mul_pow,Real.sq_sqrt (S.regular.pos i).le]
  simp only [he,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (S.coefficient_bound i) (S.regular.pos _).le).trans_eq
    (mul_comm _ _)

structure Gap (δ R : ℝ) : Prop where
  pos : 0 < δ
  bound : δ ≤ R
  separate : ∀ i k, S.walk.before i k → δ ≤ S.a k - S.b i ∧ S.b k - S.a i ≤ R

namespace Gap
variable {S} {δ R : ℝ} (h : S.Gap δ R)
include h

theorem backward (i : D) : S.walk.rev.row i ≤ R/δ := by
  let s := S.walk.rev.right i
  have hm (j : D) (hj : j ∈ s) : S.walk.before j i :=
    (S.walk.rev_before i j).mp (mem_filter.mp hj).2
  have he (j : D) (hj : j ∈ s) :
      S.walk.rev.step i j = (S.b i - S.a j)/(S.b i - S.b j) :=
    S.ratio (hm j hj).1.symm (fun e => S.walk.irrefl j (e ▸ hm j hj))
  rw [Walk.row,prod_congr (s₁ := s) rfl he]
  refine span_product h.pos (fun j => S.b i - S.b j) (fun j => S.b i - S.a j) s
    (fun j hj => ?_) (fun j hj k hk hn hle => ?_) R h.bound (fun j hj => (h.separate j i (hm j hj)).2)
  · have hh := h.separate j i (hm j hj)
    exact ⟨by linarith only [hh.1,S.width i],sub_le_sub_left (S.width j).le _⟩
  rcases S.apart j k ((hm j hj).1.trans (hm k hk).1.symm) hn with hh|hh
  · linarith only [hle,hh,S.width k]
  exact sub_le_sub_left hh.le _

theorem forward (i : D) : (S.walk.row i)⁻¹ ≤ R/δ := by
  let s := S.walk.right i
  have hm (j : D) (hj : j ∈ s) : S.walk.before i j := (mem_filter.mp hj).2
  have he (j : D) (hj : j ∈ s) :
      (S.walk.step i j)⁻¹ = (S.b j - S.b i)/(S.a j - S.b i) := by
    rw [S.ratio (hm j hj).1 (fun e => S.walk.irrefl j (e ▸ hm j hj)),inv_div,
      ← neg_div_neg_eq,neg_sub,neg_sub]
  rw [Walk.row,← prod_inv_distrib,prod_congr (s₁ := s) rfl he]
  refine span_product h.pos (fun j => S.a j - S.b i) (fun j => S.b j - S.b i) s
    (fun j hj => ⟨(h.separate i j (hm j hj)).1,sub_le_sub_right (S.width j).le _⟩)
    (fun j hj k hk hn hle => ?_) R h.bound (fun j hj => ?_)
  · rcases S.apart j k ((hm j hj).1.symm.trans (hm k hk).1) hn with hh|hh
    · exact sub_le_sub_right hh.le _
    linarith only [hle,hh,S.width k]
  linarith only [(h.separate i j (hm j hj)).2,S.width i]

theorem factor_bound (i : D) : S.walk.factor i ≤ S.walk.m i * (R/δ)^2 := by
  rw [Walk.factor,div_eq_mul_inv,mul_assoc,sq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (h.backward i) (h.forward i) (inv_nonneg.mpr (S.regular.direct i).le)
      (div_nonneg (h.pos.le.trans h.bound) h.pos.le)) (S.walk.pos _).le

end Gap
end Stripe
end OAI.NumberTheory.Beal.Gauss.Quadratic
end
end FileGBStripe

section FileGBPower
/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
PowerPricePart01 source SHA256 524b84590dc3555f2fb71f620b6219a11b1b8c96e42d6378986afb057a14ff19.
The variables in a coefficient can occur in other coefficients of
the same leg. The penalty parameter is chosen separately at each site.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.PowerPrice
open Cone Gauss OAI.NumberTheory.ExtendedRiemannHypothesis Finset
open scoped Classical BigOperators

variable {A B S X : Type} [Field A] [Field B] {ι τ : S → Type}
  (F : ∀ s, ι s → Finset (τ s))

def monomial {D : Type} [CommMonoid D] (z : ∀ s, τ s → D) (s : S) (i : ι s) :=
  ∏ j ∈ F s i, z s j

def score (Q : ∀ s, τ s → ℝ) (s : S) (i : ι s) :=
  ∑ j ∈ F s i, Q s j

variable [Fintype S] [∀ s, Fintype (ι s)] [∀ s, Fintype (τ s)]

theorem monomial_av {a : Arena A B} {p : PriceAt B} (ha : a.Generic p)
    (w : ∀ s, τ s → ℝ) (s : S) (i : ι s) :
    p.av (monomial F (vars X a w) s i) = Real.exp (-score F w s i) := by
  rw [monomial,map_prod,score,← Finset.sum_neg_distrib,Real.exp_sum]
  exact prod_congr rfl fun _ _ => av_vars ha _ _ _

theorem score_wt (Q : ∀ s, τ s → ℝ) (b : ℝ) (s : S) (i : ι s) :
    score F (wt Q b) s i = score F Q s i / b := by
  simp only [score,wt,Finset.sum_div]

namespace Rig
variable (R : Rig A X ι) [Finite X] [Nonempty X]

def powers : Trial A (Var X τ) X where
  env := R.env
  tap := R.tap
  S := S
  idx _ := Fin (Nat.card X)
  site s := up (R.top s)
  coeff s k x := mark MvPolynomial.X s k *
    R.signal MvPolynomial.C (monomial F (sig MvPolynomial.X)) s x ^ k.val
  sep := R.separates
  unit _ := ⟨⟨0,Nat.card_pos⟩, fun x => by simp [mark]⟩
  integral s k x := by
    apply mul_mem
    · unfold mark
      split
      · exact one_mem _
      · exact intPoly_X _
    · apply pow_mem
      exact sum_mem fun i _ => mul_mem (prod_mem fun _ _ => intPoly_X _)
        (intPoly_C (R.integral s i x))

theorem powers_dim : (R.powers F).dim = (1 + Fintype.card S) * Real.log (Nat.card X) := by
  change Real.log _ + (∑ _s : S, Real.log (Nat.card (Fin (Nat.card X)))) = _
  simp [add_mul]

theorem powers_eval (σ : A →+* B) (z : Var X τ → B) (s : S)
    (k : Fin (Nat.card X)) (x : X) :
    MvPolynomial.eval₂Hom σ z ((R.powers F).coeff s k x) =
      mark z s k * R.signal σ (monomial F (sig z)) s x ^ k.val := by
  dsimp only [powers]
  rw [map_mul,map_pow]
  congr 1
  · unfold mark
    split <;> simp
  simp [signal,monomial,sig]

theorem powers_gauss (a : Arena A B) (w : ∀ s, τ s → ℝ) (f : S → ℕ → ℝ)
    (s : S) (k : Fin (Nat.card X)) (x : X) :
    a.eval (extend X w f) ((R.powers F).coeff s k x) =
      mark (a.x (extend X w f)) s k *
        R.signal a.emb (monomial F (vars X a w)) s x ^ k.val :=
  R.powers_eval F _ (a.x (extend X w f)) s k x

variable {a : Arena A B} {p : PriceAt B} (ha : a.Generic p)
  (w : ∀ s, τ s → ℝ)

include ha

theorem powers_leg {f : S → ℕ → ℝ} (s : S) (hf : f s 0 = 0) :
    (R.powers F).leg a p (extend X w f) s =
      R.leg p a.emb (monomial F (vars X a w)) s (f s) := by
  apply ((R.powers F).gen_leg ..).unique
  erw [show (fun k x => a.eval _ _) =
       (fun k : Fin (Nat.card X) => mark (a.x (extend X w f)) s k •
          R.signal a.emb (monomial F (vars X a w)) s ^ k.val)
      from funext fun k => funext fun x => R.powers_gauss F a w f s k x]
  exact (Leg.gen_series_card _ _ hf).rescale fun k =>
    (av_mark ha w f s hf k).trans (p.lab.av_scl _).symm

theorem powers_price {f : S → ℕ → ℝ} (hf : ∀ s, f s 0 = 0) :
    (R.powers F).price a p (extend X w f) = R.charge p a.emb (monomial F (vars X a w)) f := by
  unfold Trial.price charge
  change Body.cost _ R.env = Body.cost _ R.env
  congr 1
  unfold Trial.body body
  change Body.view p.lab R.tap + (∑ s : S, _) = _
  congr 1
  exact sum_congr rfl fun s _ => congrArg (Leg.atSite · _) (R.powers_leg F ha w s (hf s))

theorem powers_le [Costs] {f : S → ℕ → ℝ} (hf : ∀ s, f s 0 = 0)
    (hm : ∀ s, Monotone (f s)) :
    (R.powers F).price a p (extend X w f) ≤ (R.powers F).price a p (extend X w 0) := by
  rw [R.powers_price F ha w hf,R.powers_price F ha w (fun _ => rfl)]
  refine Costs.cost_mono R.env (R.sep_body ..) (R.sep_body ..)
    (add_le_add le_rfl (sum_le_sum fun s _ => Leg.atSite_mono ?_ _))
  apply (Leg.gen_series_card p.lab _ (hf s)).le
  intro k
  exact p.lab.shrink_scl ((hf s).ge.trans (hm s (Nat.zero_le _)))
    ((Leg.gen_series_card _ _ (pen := 0) rfl).mem k)

end Rig
end OAI.NumberTheory.Beal.PowerPrice
end

noncomputable section

namespace OAI.NumberTheory.Beal.PowerPrice
open Gauss Cone Degree OAI.NumberTheory.Transcendence.Arith Finset Asymptotic Filter Real

variable {S : Type} [Fintype S]

def fines (m α : S → ℝ) (b ε : ℝ) (s : S) := charges m (α s) b ε s

theorem fines_zero (m α : S → ℝ) (b ε : ℝ) (s : S) : fines m α b ε s 0 = 0 :=
  charges_zero ..

theorem fines_mono (m α : S → ℝ) {b ε : ℝ} (hb : 0 < b) (hε : 0 ≤ ε) (s : S) :
    Monotone (fines m α b ε s) := charges_mono m (α s) hb hε s


private lemma peel {Ω Y : Type} {U : Ultrafilter Ω} [Zero Y]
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

private lemma absorb_column (f : X → B) :
    R.body p e z a + Body.tap _ (up 0) f = R.body p e z a := by
  rw [body, add_right_comm, up_zero, Body.tap, ← Body.view_sup, sup_eq_left.mpr]
  exact (show R.tap.Has 0 f from fun _ _ h => congrArg f (R.tap_zero h)).copy_le

variable [DecidableEq S]
private def other : Body p.lab X :=
  Body.view _ R.tap + ∑ t ∈ univ.erase s, (R.leg p e z t (a t)).atSite (up (R.top t))

private lemma sep_other : (R.other p e z s a).Sep :=
  (Body.sep_view R.separates).add_right _

private lemma reinstate (h : ∀ t, t ≠ s → b t = a t)
    {H : ℝ} (ht : R.top s = H) {g : ℕ → ℝ} (hg : b s = g) :
    R.other p e z s a + (Leg.series _ (R.signal e z s) g).atSite (up H) = R.body p e z b := by
  rw [other, body, add_assoc, ← ht, ← hg,
    ← sum_erase_add _ (fun t => (R.leg p e z t (b t)).atSite _) (mem_univ s)]
  congr 2
  refine sum_congr rfl fun t ht => ?_
  rw [h t (mem_erase.mp ht).1]

end Rig

section
variable [PenaltyTheory]

set_option maxHeartbeats 800000 in
theorem loss_each [CharZero B] {p : Nat.Primes} {Ω : Type} (U : Ultrafilter Ω)
    (L : Ω → LocalModel B p) (b : Ω → ℝ) (hb : ∀ j, 0 < b j) (hr : OAI.NumberTheory.Beal.Degree.Rate U L b)
    {X : Ω → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] (R : ∀ j, Rig A (X j) ι)
    (I : S → Sector) (ht : ∀ j, (R j).Typed I)
    {H : S → ℝ} (hH : ∀ s, 0 < H s) (htop : ∀ j, (R j).top = H)
    {a m : S → ℝ} (ha : ∀ s, 0 < a s) (hm : ∀ s, 0 < m s)
    (hme : ∀ s, H s * (I s).mass / a s = m s)
    (e : A →+* B) (z : Ω → ∀ s, ι s → B)
    (hz : ∀ j s i, (L j).av (z j s i) < exp (-(a s / b j)))
    (α : S → ℝ) {ε : ℝ} (hε : 0 < ε) :
    mk U (fun j => (R j).charge (L j).toPriceAt e (z j) 0)
     - mk U (fun j => (R j).charge (L j).toPriceAt e (z j) (fines m α (b j) ε)) ≤
       const U (ε * ∑ s, m s * lossRate (α s)) := by
  classical
  rw [mul_sum, map_sum]
  refine peel (fun f => mk U fun j => (R j).charge (L j).toPriceAt e (z j) (f j))
    (fun j => fines m α (b j) ε) _ ?_
  intro s f g hf hg hgf
  have htop' (j) : (R j).top s = H s := congrFun (htop j) s
  have h := PenaltyTheory.bound U L b hr (fun j => (R j).env)
    (fun j => (R j).other (L j).toPriceAt e (z j) s (f j))
    (I s) (fun j => (R j).signal e (z j) s)
    0 (H s) (a s) (hH s) (ha s) (fun j => fines m α (b j) ε s)
    (fun x => ε * G (m s * exp (-2*α s)) x)
    (by rw [sub_zero, hme]; exact (G_continuousAt _ (hm s)).const_mul ε)
    (Eventually.of_forall fun j =>
      ⟨Rig.sep_other ..,
       (R j).signal_typed (ht j) _ _ _,
       (R j).av_signal_lt (L j).toPriceAt e (z j) s (exp_pos _) (hz j s),
       fines_zero .., fines_mono _ _ (hb j) hε.le _,
       fun n _ k => by
         unfold fines charges
         rw [← mul_expect]
         exact mul_le_mul_of_nonneg_left
           (expect_pen_le (mul_pos (hm s) (exp_pos _)) (hb j) k 0) hε.le⟩)
  rw [sub_zero, hme, G_limit (hm s)] at h
  refine Eq.trans_le ?_ (h.trans_eq (congrArg (· + _) ?_))
  · apply congrArg
    funext j
    rw [(R j).reinstate _ _ _ s _ _ (fun _ _ => rfl) (htop' j) (hf j)]
    rfl
  · apply congrArg
    funext j
    rw [(R j).reinstate _ _ _ s _ _ (hgf j) (htop' j) (hg j), (R j).absorb_column]
    rfl

variable {K : Type} [Field K] [NumberField K]
variable {e : K →+* A} {P : PriceSystem e} (Z : Zoom P)
variable {X : ℕ → Type} (R : ∀ n, Rig A (X n) ι) [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
variable {τ : S → Type} [∀ s, Fintype (τ s)] (F : ∀ s, ι s → Finset (τ s))
  (Q : ∀ s, τ s → ℝ)

omit [PenaltyTheory] in
theorem powers_charge (v : FinPlace K) (h : P.Valid) (f : ℕ → S → ℕ → ℝ)
    (hf : ∀ n s, f n s 0 = 0) :
    (mk Z.U fun j => P.coldPrice ((R (Z.b j)).powers F)
      (extend _ (wt Q (Z.b j)) (f (Z.b j)))) =
    mk Z.U fun j => (R (Z.b j)).charge (P.lab (Z.cold v j)) P.arena.emb
      (monomial F (vars (X (Z.b j)) P.arena (wt Q (Z.b j)))) (f (Z.b j)) := by
  simp_rw [← Rig.powers_price F _ (P.generic_lab _) _ (hf _)]
  exact mk_eq.mpr (Z.loss_cold h v (fun n => (R n).powers F) (fun n => extend _ (wt Q n) (f n)))

set_option maxHeartbeats 930000 in
theorem powers_pay [CharZero A] [IsAlgClosed A] (v : FinPlace K) (h : P.Valid)
    (I : S → Sector) (ht : ∀ n, (R n).Typed I)
    {H : S → ℝ} (hH : ∀ s, 0 < H s) (htop : ∀ n, (R n).top = H)
    {a m : S → ℝ} (ha : ∀ s, 0 < a s) (hm : ∀ s, 0 < m s)
    (hme : ∀ s, H s * (I s).mass / a s = m s)
    (hQ : ∀ s i, a s < score F Q s i) (α : S → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (mk Z.U fun j =>
      P.coldPrice ((R (Z.b j)).powers F) (extend _ (wt Q (Z.b j)) 0) -
      P.coldPrice ((R (Z.b j)).powers F)
        (extend _ (wt Q (Z.b j)) (fines m α (Z.b j) ε))) ≤
          const Z.U (ε * ∑ s, m s * lossRate (α s)) := by
  rw [mk_sub,powers_charge Z R F Q v h (fun _ => 0) (fun _ _ => rfl),
    powers_charge Z R F Q v h (fun n => fines m α n ε) (fun _ _ => fines_zero ..)]
  refine loss_each Z.U (Z.coldLab v).lab (fun j => Z.b j) Z.b_pos_real (Z.coldLab v).rate
    (fun j => R (Z.b j)) I (fun _ => ht _) hH (fun _ => htop _) ha hm hme
    P.arena.emb (fun j => monomial F (vars (X (Z.b j)) P.arena (wt Q (Z.b j)))) ?_ α hε
  intro j s i
  change (P.lab (Z.cold v j)).av _ < _
  erw [monomial_av _ (P.generic_lab _),score_wt,exp_lt_exp,neg_lt_neg_iff]
  exact div_lt_div_of_pos_right (hQ ..) (Z.b_pos_real j)

end

def alpha (c : ℝ) (m : ℝ) := c + log m / 2

theorem param {m : ℝ} (hm : 0 < m) (c : ℝ) : m * exp (-2*alpha c m) = exp (-2*c) := by
  rw [alpha,show -2*(c+log m/2) = -2*c - log m by ring,exp_sub,exp_log hm,mul_div_cancel₀ _ hm.ne']

theorem term {m : ℝ} (hm : 0 < m) (c : ℝ) :
    m * lossRate (alpha c m) =
      m*(c + log m/2 - eulerMascheroniConstant/2) + exp (-2*c)/2 := by
  rw [lossRate,← param hm c,alpha]
  ring

theorem uniform_fine (m : S → ℝ) (hm : ∀ s, 0 < m s) (c b ε : ℝ) (s : S) (k : ℕ) :
    fines m (fun s => alpha c (m s)) b ε s k = ε*pen (exp (-2*c)) b k := by
  simp only [fines,charges,param (hm s)]

end OAI.NumberTheory.Beal.PowerPrice
end
end FileGBPower

section FileGBColumns
/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
WindowProtocolPart01 SHA256 fe37d513db87d8e352ea9950d122eb8f007932465aef0f7eefc89ad3b4b8d9ab.
The argument of WindowProtocolPart01 is used with products of
shared variables. Its sensor inequality already allows these products.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss OAI.NumberTheory.Transcendence.Arith Finset Filter
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] {A : Env X}
  {N : ℕ} (P : Mux K A J D N)

def increments (f : Fin (N+1) → ℝ) : Fin (N+1) → ℝ :=
  Fin.cases (f 0) (fun j => f j.succ - f j.castSucc)

theorem ic (k : Fin N) : Iic k.succ = insert k.succ (Iic k.castSucc) := by
  ext j
  simp only [mem_Iic,mem_insert,Fin.le_def,Fin.ext_iff]
  change j.val ≤ k.val + 1 ↔ j.val = k.val + 1 ∨ j.val ≤ k.val
  omega

theorem prefix_total (f : Fin (N+1) → ℝ) (k : Fin (N+1)) :
    ∑ j ∈ Iic k, increments f j = f k := by
  induction k using Fin.induction with
  | zero =>
    have h₀ : Iic (0 : Fin (N+1)) = {0} := by
      ext a
      simp only [mem_Iic,mem_singleton,Fin.le_def,Fin.ext_iff]
      change a.val ≤ 0 ↔ a.val = 0
      omega
    rw [h₀,sum_singleton,increments,Fin.cases_zero]
  | succ k ih =>
    rw [ic,sum_insert (by rw [mem_Iic,Fin.le_def]; change ¬k.val+1 ≤ k.val; omega),ih,increments,Fin.cases_succ,sub_add_cancel]

def factorsAt (i : D) (t : P.Term i) := Iic t.1

def levels (h T : ℝ) (β : D → Fin (N+1) → ℝ) (i : D) :=
  increments (fun j => P.floorScore h T i + (P.coeffScore h T i j + β i j))

theorem combined (h T : ℝ) (β : D → Fin (N+1) → ℝ) (i : D) (t : P.Term i) :
    PowerPrice.score P.factorsAt (P.levels h T β) i t = P.score h T 0 β i t := by
  rw [PowerPrice.score,factorsAt,levels,prefix_total]
  simp only [Mux.score,Pi.zero_apply,ite_self,sub_zero]

theorem positive {h : ℝ} (hh : 0 < h) (β : D → Fin (N+1) → ℝ) [Finite D] :
    ∀ᶠ T in atTop, ∀ i t, P.floorScore h T i < PowerPrice.score P.factorsAt (P.levels h T β) i t := by
  filter_upwards [P.eventually_floorScore_lt hh 0 β] with T ht
  intro i t
  rw [combined]
  exact ht i t

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss OAI.NumberTheory.Transcendence.Arith Finset Filter Asymptotic
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
variable [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (P : Mux K A J D N)
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (e : K →+* F)
variable {v : FinPlace K} {κ : ℝ}
variable (L : ScaledModel v κ) (a : Arena F L.B)
  (h : ℝ) (β : D → Fin (N+1) → ℝ) (T : ℝ)

def cumulative (b : L.I → ℝ) : Asymptotic L.u :=
  Asymptotic.mk L.u fun k => ((P.rig e h T true (b k)).powers P.factorsAt).price a (L.lab k).toPriceAt
    (PowerPrice.extend _ (PowerPrice.wt (P.levels h T β) (L.b k)) 0)

theorem cumulative_eq (b : L.I → ℝ) (ha : ∀ k, a.Generic (L.lab k).toPriceAt) :
    P.cumulative e L a h β T b = P.raw h T true L b e a.emb (fun k =>
      PowerPrice.monomial P.factorsAt (PowerPrice.vars (P.Assign (b k)) a
        (PowerPrice.wt (P.levels h T β) (L.b k)))) := by
  unfold cumulative raw
  apply congrArg
  funext k
  exact (P.rig e h T true (b k)).powers_price P.factorsAt (ha k)
    (PowerPrice.wt (P.levels h T β) (L.b k)) (f := 0) (fun _ => rfl)

theorem cumulative_sensor (hf : SensorFormula) {ε : ℝ} (hε : 0 < ε) (hh : 0 < h) :
    ∀ᶠ T in atTop, ∀ (L : ScaledModel v κ) (b : L.I → ℝ),
      (∃ g > 0, ∀ k, L.b k = g * b k) →
      ∀ a : Arena F L.B, a.emb.comp e = L.emb →
        (∀ k, a.Generic (L.lab k).toPriceAt) →
        Near (P.cumulative e L a h β T b - P.baseline h T L b)
          (P.cost L 0 - P.correction v κ β) ε := by
  filter_upwards [(hf P).1 v κ hh 0 β hε] with T ht
  intro L b hb a he ha
  rw [cumulative_eq _ _ _ _ _ _ _ _ ha]
  refine ht true L b hb e a.emb he _ ?_
  intro k i t
  erw [PowerPrice.monomial_av _ (ha k),PowerPrice.score_wt,P.combined]

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss OAI.NumberTheory.Transcendence.Arith Finset Filter Asymptotic
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
variable [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (P : Mux K A J D N)
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : Gauss.PriceSystem e} (Z : Zoom S)
variable {v : FinPlace K} {κ : ℝ}
variable (T : ℝ)

def cumulative_trial (e : K →+* F) (n : ℕ) :=
  ((P.rig e 1 T true n).powers P.factorsAt)

def zero_weight (n : ℕ) :=
  PowerPrice.extend (P.Assign n) (PowerPrice.wt (P.levels 1 T 0) n) 0

def static_price : Asymptotic Z.U :=
  Asymptotic.mk Z.U fun j => S.coldPrice (P.cumulative_trial T e (Z.b j)) (P.zero_weight T (Z.b j))

def sample_price (z : Z.Z v κ) : Asymptotic Z.U :=
  Asymptotic.mk Z.U fun j => (P.cumulative_trial T e (Z.b j)).price S.arena (S.lab (Z.pr z j))
    (P.zero_weight T (Z.b j))

theorem static_eq (v : FinPlace K) (hs : S.Valid) :
    P.static_price Z T =
      P.cumulative e (Z.coldLab v) S.arena 1 0 T (fun k => Z.b k) :=
  mk_eq.mpr (Z.loss_cold hs v (P.cumulative_trial T e) (P.zero_weight T))

theorem sample_eq (hk : 0 < κ) (z : Z.Z v κ) :
    P.sample_price Z T z =
      P.cumulative e (Z.thermalLab hk z) S.arena 1 0 T (fun k => Z.b k) := rfl

def common (v : FinPlace K) : Asymptotic Z.U := P.baseline 1 T (Z.coldLab v) (fun k => Z.b k)

theorem common_warm [UnivBose] (hs : S.Valid) (v₀ : FinPlace K)
    (hk : 0 < κ) (z : Z.Z v κ) :
    P.common Z T v₀ = P.baseline 1 T (Z.thermalLab hk z) (fun k => Z.b k) := by
  change Asymptotic.mk Z.U (fun k =>
      P.baseCost 1 T (Z.b k) (fun I => ((Z.coldLab v₀).lab k).μ I (Z.b k))) =
    Asymptotic.mk Z.U (fun k =>
      P.baseCost 1 T (Z.b k) (fun I => ((Z.thermalLab hk z).lab k).μ I (Z.b k)))
  apply congrArg
  funext k
  have he := UnivBose.μ_eq hs (Z.t_pos k) (div_pos hk (Z.b_pos_real k))
    (Z.cold v₀ k) (Z.pr z k)
    ((Z.coldLab v₀).lab k) ((Z.thermalLab hk z).lab k) (Z.coldLab_price v₀ k)
    (Z.thermalLab_price hk z k)
  exact congrArg (P.baseCost 1 T (Z.b k)) (funext fun I => congrFun (congrFun he I) (Z.b k))

theorem static_near (hf : SensorFormula) (hs : S.Valid) (v : FinPlace K) :
    Tracks (fun T => P.static_price Z T - P.common Z T v) (P.cost (Z.coldLab v) 0) := by
  intro ε hε
  filter_upwards [P.cumulative_sensor (v := v) (κ := 0) e 1 0 hf hε one_pos] with T ht
  rw [P.static_eq Z T v hs,common]
  have h := ht (Z.coldLab v) (fun k => Z.b k)
    ⟨1,one_pos,fun _ => (one_mul _).symm⟩ S.arena rfl (fun k => S.generic_lab (Z.cold v k))
  simp [Mux.correction] at h
  exact h

theorem sample_near [UnivBose] (hf : SensorFormula) (hs : S.Valid) (v₀ v : FinPlace K)
    (hk : 0 < κ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ z : Z.Z v κ,
      Near (P.sample_price Z T z - P.common Z T v₀)
        (P.cost (Z.thermalLab hk z) 0 - P.dues κ v) ε := by
  filter_upwards [P.cumulative_sensor (v := v) (κ := κ) e 1 0 hf hε one_pos] with T ht
  intro z
  have hc : P.correction v κ 0 = P.dues κ v := by
    simp [Mux.correction,Mux.dues,Win.slope]
  rw [← hc,P.common_warm Z T hs v₀ hk z,P.sample_eq Z T hk z]
  exact ht (Z.thermalLab hk z) (fun k => Z.b k)
    ⟨1,one_pos,fun _ => (one_mul _).symm⟩ S.arena rfl (fun k => S.generic_lab (Z.pr z k))

theorem cumulative_difference [UnivBose] (hf : SensorFormula) (hs : S.Valid)
    (v₀ v : FinPlace K) (hk : 0 < κ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ z : Z.Z v κ,
      Near (P.static_price Z T - P.sample_price Z T z)
        (P.cost (Z.coldLab v₀) 0 - P.cost (Z.thermalLab hk z) 0 + P.dues κ v) ε := by
  filter_upwards [P.static_near Z hf hs v₀ (ε/2) (half_pos hε),
    P.sample_near Z hf hs v₀ v hk (half_pos hε)] with T ht hu
  intro z
  rw [show P.cost (Z.coldLab v₀) 0 - P.cost (Z.thermalLab hk z) 0 + P.dues κ v =
    P.cost (Z.coldLab v₀) 0 - (P.cost (Z.thermalLab hk z) 0 - P.dues κ v) by ring]
  exact ht.diff (hu z)

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss OAI.NumberTheory.Transcendence.Arith Sensor Finset Filter Asymptotic Topology
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K]
variable {A : Env X} {N : ℕ} (P : Mux K A J D N)

theorem levels_first (h T : ℝ) (β : D → Fin (N+1) → ℝ) (i : D) :
    P.levels h T β i 0 =
      P.floorScore h T i + (rate (P.base i) 0 * (h*T) + β i 0) := by
  rw [levels,increments,Fin.cases_zero]
  rfl

theorem levels_succ (h T : ℝ) (β : D → Fin (N+1) → ℝ) (i : D) (j : Fin N) :
    P.levels h T β i j.succ =
      (bandAt (P.base i) (j.val+1)).lo * (h*T) + (β i j.succ - β i j.castSucc) := by
  rw [levels,increments,Fin.cases_succ]
  change (P.floorScore h T i + (rate (P.base i) (j.val+1) * (h*T) + β i j.succ)) -
    (P.floorScore h T i + (rate (P.base i) j.val * (h*T) + β i j.castSucc)) = _
  rw [rate_succ,lo_succ]
  ring

variable [Finite X] [Nonempty X] [Fintype J] [Fintype D]
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : Gauss.PriceSystem e} (Z : Zoom S)
variable (T : ℝ)

def final_weight (α : D → ℝ) (ε : ℝ) (n : ℕ) :=
  PowerPrice.extend (P.Assign n) (PowerPrice.wt (P.levels 1 T 0) n)
    (PowerPrice.fines P.weight α n ε)

theorem sample_reduced [Costs] (α : D → ℝ) {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ} (hn : 0 < n)
    {v : FinPlace K} {t : ℝ} (z : S.Ω v t) :
    (P.cumulative_trial T e n).price S.arena (S.lab z) (P.final_weight T α ε n) ≤
      (P.cumulative_trial T e n).price S.arena (S.lab z) (P.zero_weight T n) :=
  (P.rig e 1 T true n).powers_le P.factorsAt (S.generic_lab z) _
    (PowerPrice.fines_zero P.weight α n ε)
    (PowerPrice.fines_mono P.weight α (by exact_mod_cast hn : (0:ℝ) < n) hε)

theorem vanishing_dimension (e : K →+* F) :
    Tendsto (fun n : ℕ => (P.cumulative_trial T e n).dim/n) atTop (𝓝 0) := by
  simp only [cumulative_trial,PowerPrice.Rig.powers_dim,mul_div_assoc]
  simpa only [mul_zero,Function.comp_def] using
    (P.tends_log_card.comp tendsto_natCast_atTop_atTop).const_mul
      (1 + (Fintype.card D : ℝ))

def fine_budget (α : D → ℝ) := ∑ i, P.weight i * PowerPrice.lossRate (α i)

theorem pay [Degree.PenaltyTheory] (v : FinPlace K) (hs : S.Valid) :
    ∀ᶠ T in atTop, ∀ (α : D → ℝ) (ε : ℝ), 0 < ε →
      (Asymptotic.mk Z.U fun j =>
        S.coldPrice (P.cumulative_trial T e (Z.b j)) (P.zero_weight T (Z.b j)) -
        S.coldPrice (P.cumulative_trial T e (Z.b j)) (P.final_weight T α ε (Z.b j))) ≤
        const Z.U (ε * P.fine_budget α) := by
  filter_upwards [eventually_gt_atTop 0,P.positive one_pos 0] with T hT ht
  intro α ε hε
  refine PowerPrice.powers_pay Z (fun n => P.rig e 1 T true n) P.factorsAt
    (P.levels 1 T 0) v hs P.sector (fun _ => P.rig_typed _ _ _ _ _)
    (fun _ => height_pos one_pos hT) (fun _ => rfl)
    (P.floorScore_pos one_pos hT) P.weight_pos (fun i => ?_) ht α hε
  exact mul_div_mul_left _ _ (height_pos one_pos hT).ne'

end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end FileGBColumns

section FileGBStage
/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
GaussPart02 source SHA256 d40ef50a6214a239f42cc38f13c9806669d6fb08d9e7449f62390d5cd8234d7f.
We use the same finite records in all the deformations. The variable
with value one is common to the reflected polynomials. Clearing a
single scalar lets us reflect nonintegral deformation coefficients.
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Deform
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open Finset
open scoped Classical BigOperators

variable {A B K ν X : Type} [Field A] [Field B] [Field K] [NumberField K]
section
variable (s : ν → Bool)
open MvPolynomial

private def reflect : MvPolynomial ν A →+* MvPolynomial ν A :=
  eval₂Hom C (signed s MvPolynomial.X)

private theorem reflect_eval (e : A →+* B) (z : ν → B) (f : MvPolynomial ν A) :
    eval₂Hom e z (reflect s f) = eval₂Hom e (signed s z) f := by
  apply DFunLike.congr_fun (f := (eval₂Hom e z).comp (reflect s)) _ f
  apply MvPolynomial.ringHom_ext
  · simp [reflect]
  · intro j
    cases h : s j <;> simp [reflect, signed, h]

private theorem reflect_twice (P : X → MvPolynomial ν A) :
    reflect s ∘ reflect s ∘ P = P := by
  have : (reflect (A := A) s).comp (reflect s) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · simp [reflect]
    · intro j
      cases h : s j <;> simp [reflect, signed, h]
  funext x
  exact DFunLike.congr_fun this (P x)

private theorem reflect_int {f : MvPolynomial ν A} (hf : f ∈ intPoly ν A) :
    reflect s f ∈ intPoly ν A := by
  rw [reflect, expand le_rfl]
  refine (intPoly ν A).sum_mem fun d _ => (intPoly ν A).mul_mem ?_
    (intPoly_C (intPoly_coeff hf _))
  refine (intPoly ν A).prod_mem fun j _ => (intPoly ν A).pow_mem ?_ _
  unfold signed
  split
  · exact (intPoly ν A).neg_mem (intPoly_X _)
  · exact intPoly_X _

variable {P : X → MvPolynomial ν A}

private theorem reflect_ne (hP : P ≠ 0) : reflect s ∘ P ≠ 0 := by
  intro h
  exact hP (by rw [← reflect_twice s P, h]; funext; exact map_zero _)

variable [Finite X] [Finite ν] {a : Arena A B} {p : PriceAt B}
    (hg : Good a p) (L : Layout Plane X) (w : ν → ℝ)
include hg

private theorem reflect_le (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A) :
    poly a p L (reflect s ∘ P) w ≤ poly a p L P w := by
  have e : a.eval w ∘ reflect s ∘ P =
      eval₂Hom a.emb (signed s (a.x w)) ∘ P := funext fun i => reflect_eval s a.emb (a.x w) (P i)
  rw [poly, e]
  have hd : Dominates a p a p := by intro _ _ _ _ _; exact le_rfl
  apply hd.eval hg L hi
  · intro j
    cases h : s j <;> simp [signed, h, hg.generic.av_x]
  · rw [← e]; exact eval_ne (hg.inj _) (reflect_ne s hP)

private theorem reflect_eq (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A) :
    poly a p L (reflect s ∘ P) w = poly a p L P w := by
  apply le_antisymm (reflect_le s hg L w hP hi)
  simpa only [reflect_twice] using reflect_le s hg L w (reflect_ne s hP)
    (fun x => reflect_int s (hi x))
end

section
open MvPolynomial

private theorem integral_poly {P : MvPolynomial ν A}
    (hi : ∀ d, IsIntegral ℤ (P.coeff d)) : P ∈ intPoly ν A := by
  have h : (eval₂Hom C MvPolynomial.X : MvPolynomial ν A →+* MvPolynomial ν A) =
      RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · simp
    · simp
  have e := expand (P := P) le_rfl (C : A →+* MvPolynomial ν A) MvPolynomial.X
  rw [h,RingHom.id_apply] at e
  rw [e]
  refine (intPoly ν A).sum_mem fun d _ => (intPoly ν A).mul_mem ?_ (intPoly_C (hi _))
  exact (intPoly ν A).prod_mem fun _ _ => (intPoly ν A).pow_mem (intPoly_X _) _

variable [Finite X] [Finite ν] {a : Arena A B} {p : PriceAt B}
  {P : X → MvPolynomial ν A}

private theorem scale_poly (hg : Good a p) (L : Layout Plane X)
    (w : ν → ℝ) (hP : P ≠ 0) {c : A} (hc : c ≠ 0) :
    poly a p L ((C c : MvPolynomial ν A) • P) w = Real.log (p.av (a.emb c)) + poly a p L P w := by
  have he : a.eval w ∘ ((C c : MvPolynomial ν A) • P) = a.emb c • (a.eval w ∘ P) := by
    funext x
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul,Arena.eval_C]
  rw [poly,he]
  exact real_smul p.price.toFlexPrice L ((map_ne_zero a.emb).mpr hc) (eval_ne (hg.inj w) hP)

variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

private theorem clear_factor (P : X → MvPolynomial ν A) :
    ∃ c : A, c ≠ 0 ∧ ∀ x, ((C c : MvPolynomial ν A) • P) x ∈ intPoly ν A := by
  let _ := Fintype.ofFinite X
  let I := Σ x, ↥(P x).support
  choose d hd hi using fun j : I => denominator ((P j.1).coeff j.2)
  let D (j : I) := (d j : A)
  have hD (j) : D j ≠ 0 := Int.cast_ne_zero.mpr (hd j)
  refine ⟨∏ j, D j,Finset.prod_ne_zero_iff.mpr (fun j _ => hD j),?_⟩
  intro x
  refine integral_poly fun m => ?_
  have hmul : (((C (∏ j, D j) : MvPolynomial ν A) • P) x).coeff m =
      (∏ j, D j) * (P x).coeff m :=
    MvPolynomial.coeff_C_mul m (∏ j, D j) (P x)
  rw [hmul]
  by_cases hm : m ∈ (P x).support
  · let j : I := ⟨x,m,hm⟩
    rw [← Finset.prod_erase_mul _ D (mem_univ j),mul_assoc]
    exact (IsIntegral.prod D (fun i _ => isIntegral_intCast (d i))).mul (hi j)
  · have hz : (P x).coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    rw [hz,mul_zero]
    exact isIntegral_zero

private theorem flip_price (s : ν → Bool) (hg : Good a p) (L : Layout Plane X)
    (w : ν → ℝ) (hP : P ≠ 0) :
    poly a p L (reflect s ∘ P) w = poly a p L P w := by
  obtain ⟨c,hc,hi⟩ := clear_factor P
  have he := reflect_eq s hg L w (smul_ne_zero (show (C c : MvPolynomial ν A) ≠ 0 from C_ne_zero.mpr hc) hP) hi
  have hf : reflect s ∘ ((C c : MvPolynomial ν A) • P) = (C c : MvPolynomial ν A) • (reflect s ∘ P) := by
    funext x
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul]
    rw [show (reflect s (C c) : MvPolynomial ν A) = C c from eval₂Hom_C ..]
  rw [hf,scale_poly hg L w (reflect_ne s hP) hc,scale_poly hg L w hP hc] at he
  exact add_left_cancel he

end

def extend (s : ν → Bool) : Extra ν → Bool := put s false

private theorem flip_close (s : ν → Bool) (P : MvPolynomial (Extra ν) A) :
    close (reflect (extend s) P) = reflect s (close P) := by
  apply DFunLike.congr_fun (f := close.comp (reflect (extend s)))
    (g := (reflect s).comp close) _ P
  apply MvPolynomial.ringHom_ext
  · simp [close,reflect]
  · rintro (j|u)
    · cases h : s j <;> simp [close,reflect,extend,signed,put,h]
    · simp [close,reflect,extend,signed,put]

theorem flip_point (s : ν → Bool) (w : ν → ℂ) (z : ℂ) :
    signed (extend s) (put w z) = put (signed s w) z := by
  funext j
  cases j <;> simp [signed,extend,put] <;> rfl

variable {J : Type} [Fintype J] {i : K →+* A}
  {P : X → MvPolynomial ν A} {d : Params K ν}
  {G : (K →+* ℂ) → X → MvPolynomial (Extra ν) A}
  {M b : (K →+* ℂ) → ℝ} {sign : J → ν → Bool}

def Signed [Fintype X] (i : K →+* A) (d : Params K ν)
    (G : (K →+* ℂ) → X → MvPolynomial (Extra ν) A)
    (M b : (K →+* ℂ) → ℝ) (sign : J → ν → Bool) : Prop :=
  ∀ σ, ∀ τ : A →+* ℂ, τ.comp i = σ → ∀ z : ℂ, ‖z‖ = Real.exp (-M σ) →
    ∀ w : ν → ℂ, (∀ j, ‖w j‖ = Real.exp (d.radius σ j)) →
      ∏ j, anorm τ (put (signed (sign j) w) z) (G σ) ≤ Real.exp (Fintype.card J * b σ)

private theorem flip_tensor [Finite ν] [Finite X] {a : Arena A B} {p : PriceAt B}
    [CharZero A] [Algebra.IsAlgebraic ℚ A] (hg : Good a p) (L : Layout Plane X)
    (P : X → MvPolynomial ν A) (hp : P ≠ 0) (sign : J → ν → Bool) (w : ν → ℝ) :
    poly a p (Layout.pi (fun _ : J => L)) (tpi (fun j => reflect (sign j) ∘ P)) w =
      Fintype.card J * poly a p L P w := by
  let R (j) := reflect (sign j) ∘ P
  have e : a.eval w ∘ tpi R = tpi (fun j => a.eval w ∘ R j) := by
    funext x
    simp [tpi]
  change poly a p _ (tpi R) _ = _
  rw [poly,e,p.price.real_tpi _ (fun j => eval_ne (hg.inj _) (reflect_ne (sign j) hp))]
  change ∑ j, poly a p L (reflect (sign j) ∘ P) w = _
  simp [flip_price _ hg L w hp]

end OAI.NumberTheory.Beal.Gauss.Deform
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Deform
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open Finset
open scoped Classical BigOperators

variable {K A ν X J : Type} [Field K] [NumberField K] [Field A]
  [CharZero A] [Algebra.IsAlgebraic ℚ A] [Fintype X] [Finite ν]
  [Fintype J] [Nonempty J] {i : K →+* A} {H : ColdPrice A} {S : PriceSystem i}
  {P : X → MvPolynomial ν A} {d : Params K ν}
  {G : (K →+* ℂ) → X → MvPolynomial (Extra ν) A}
  {M b : (K →+* ℂ) → ℝ} {sign : J → ν → Bool}

set_option maxHeartbeats 1350000 in
theorem signed_formula (hs : JointCore H S) (L : Layout Plane X)
    (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A) (hG : ∀ σ, close ∘ G σ = P)
    (ha : Signed i d G M b sign) :
    PolynomialFormula S d (fun σ =>
      b σ + (price S d L G M σ - poly S.arena S.cold L P (d.w₁ σ))/d.t)
      (S.polyProf L P) (poly S.arena S.cold L P d.w) := by
  let R (j) := reflect (sign j) ∘ P
  let Q := tpi R
  let F (σ) := tpi (fun j => reflect (extend (sign j)) ∘ G σ)
  let L' := Layout.pi (fun _ : J => L)
  have hne : Q ≠ 0 := by
    have hx (j) := Function.ne_iff.mp (show R j ≠ 0 from reflect_ne _ hP)
    choose x hx using hx
    exact Function.ne_iff.mpr ⟨x,Finset.prod_ne_zero_iff.mpr fun j _ => hx j⟩
  have hint (x) : Q x ∈ intPoly ν A :=
    (intPoly ν A).prod_mem fun _ _ => reflect_int _ (hi _)
  have hF (σ) : close ∘ F σ = Q := by
    funext x
    simp only [Function.comp_apply,F,Q,R,tpi,map_prod,flip_close]
    exact Finset.prod_congr rfl fun j _ =>
      congrArg (reflect (sign j)) (congrFun (hG σ) (x j))
  have har : Arch i d F M (fun σ => Fintype.card J*b σ) := by
    intro σ τ hτ z hz w hw
    unfold F
    rw [anorm_tpi]
    simpa only [anorm,Function.comp_apply,reflect_eval,flip_point] using ha σ τ hτ z hz w hw
  have h₁ (σ) : price S d L' F M σ = Fintype.card J * price S d L G M σ :=
    flip_tensor hs.core.cold_good L (G σ) (nonzero hP (hG σ))
      (fun j => extend (sign j)) _
  have he (p : PriceAt S.B) (hg : Good S.arena p) (w) :
      poly S.arena p L' Q w = Fintype.card J * poly S.arena p L P w :=
    flip_tensor hg L P hP sign w
  have hh := formula hs L' hne hint hF har
  have eq :
      (fun σ => Fintype.card J*b σ +
        (price S d L' F M σ-poly S.arena S.cold L' Q (d.w₁ σ))/d.t) =
      (fun σ => Fintype.card J *
        (b σ + (price S d L G M σ-poly S.arena S.cold L P (d.w₁ σ))/d.t)) := by
    funext σ
    rw [h₁ σ,he _ hs.core.cold_good]
    ring
  rw [eq] at hh
  refine PolynomialFormula.transfer hs.core (by positivity) hh
    (hs.core.bounded_poly _) (hs.core.bounded_poly _) ?_
  intro p hg w
  dsimp only [PriceSystem.polyProf]
  rw [he p hg,he _ hs.core.cold_good,mul_sub]

end OAI.NumberTheory.Beal.Gauss.Deform
end

/-!
# A common finite projection and a lower bound on logarithmic costs
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Trial
open Cone Deform Finset
open scoped Classical BigOperators

variable {K A ν X : Type} [Field K] [Field A] [Fintype X] [Nonempty X]
  {n : ℕ} {s : Finset (Fin n → X)} {ε : ℝ}
private theorem dim_card (T : Trial A ν X) [∀ j, Fintype (T.idx j)] [DecidableEq T.S] :
    (Fintype.card (s × (Fin n → ∀ j, T.idx j)) : ℝ) ≤ Real.exp (n * T.dim) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_pi, Fintype.card_fin,
    dim, Real.exp_nat_mul, Real.exp_add, mul_pow, Real.exp_sum]
  simp_rw [Nat.card_eq_fintype_card]
  have h (j) : 0 < (Fintype.card (T.idx j) : ℝ) := by positivity
  rw [Real.exp_log (by positivity)]
  simp_rw [Real.exp_log (h _)]
  have hs : Fintype.card s ≤ Fintype.card X ^ n := by
    simpa using Fintype.card_subtype_le (fun x => x ∈ s)
  exact_mod_cast Nat.mul_le_mul_right _ hs

theorem Typical.shift (hs : Typical s ε) {w : Fin n → X} (hw : w ∈ s)
    (b : X → ℝ) (B : ℝ) (hb : ∀ x, 0 ≤ b x + B) :
    ∑ j, b (w j) ≤ n*((1+ε)*(𝔼 x, b x) + ε*B) := by
  have he := hs w hw (fun x => b x+B) hb
  have hsum : ((∑ x, (b x+B)) / Nat.card X) = (𝔼 x, b x) + B := by
    rw [Nat.card_eq_fintype_card,← Fintype.expect_eq_sum_div_card,
      Finset.expect_add_distrib,Fintype.expect_const]
  rw [hsum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  linarith only [he]

variable (T : Trial A ν X)

abbrev MatrixCoeff := X → (∀ j, T.idx j) → MvPolynomial (Extra ν) A

abbrev sheet (G : T.MatrixCoeff) : Fam (MvPolynomial (Extra ν) A) X :=
  ⟨T.gears.idx,T.gears.lay,G⟩

set_option maxHeartbeats 940000 in
def project (G : T.MatrixCoeff) (R : Rows X) (r : ℝ) (s : Finset (Fin n → X)) :
    (T.batchTape R r s).idx → MvPolynomial (Extra ν) A :=
  fun j => (((Fam.view (MvPolynomial (Extra ν) A) (T.listen R r)).tmul
    (T.sheet G)).batch s).total j

set_option maxHeartbeats 780000 in
theorem close_project (G : T.MatrixCoeff) (R : Rows X) (r : ℝ) (s : Finset (Fin n → X))
    (hG : ∀ x j, Deform.close (G x j) = T.gears.coeff x j) :
    Deform.close ∘ T.project G R r s = (T.batchTape R r s).total := by
  let Q (c : X → (∀ j, T.idx j) → MvPolynomial ν A) :=
    fun j : (T.batchTape R r s).idx =>
      (((Fam.view (MvPolynomial ν A) (T.listen R r)).tmul
        ⟨T.gears.idx,T.gears.lay,c⟩).batch s).total j
  have h₁ : (fun x j => Deform.close (G x j)) = T.gears.coeff :=
    funext fun x => funext (hG x)
  refine Eq.trans ?_ (congrArg Q h₁)
  exact funext fun j =>
    (Fam.total_batch_map (V := T.listen R r) (T.sheet G) Deform.close s j).symm

set_option maxHeartbeats 670000 in
private theorem bound (G : T.MatrixCoeff) (R : Rows X) (r : ℝ)
    [Fintype (T.batchTape R r s).idx]
    (σ : A →+* ℂ) (z : Extra ν → ℂ) (hs : Typical s ε) (b : X → ℝ) (B : ℝ)
    (hl : ∀ x, 0 ≤ b x+B) (hb : ∀ x k,
      ‖MvPolynomial.eval₂Hom σ z (G x k)‖ ≤ Real.exp (b x)) :
    anorm σ z (T.project G R r s) ≤
      Real.exp (n*T.dim + n*((1+ε)*(𝔼 x, b x) + ε*B)) := by
  classical
  let (j : T.S) := Fintype.ofFinite (T.idx j)
  let enc (p : s × (Fin n → ∀ j, T.idx j)) : (T.batchTape R r s).idx :=
    fun j => ((T.listen R r).encode (p.1.val j), p.2 j)
  let D := Finset.univ.image enc
  have outside (a) (_ : a ∈ Finset.univ) (ha : a ∉ D) :
      ‖MvPolynomial.eval₂Hom σ z ((T.project G R r s) a)‖ = 0 := by
    suffices (T.project G R r s) a = 0 by rw [this, map_zero, norm_zero]
    by_contra h
    obtain ⟨w,hw,he⟩ := Fam.total_batch_ne (V := T.listen R r) (T.sheet G) a h
    exact ha (Finset.mem_image.mpr ⟨(⟨w,hw⟩,fun j => (a j).2),Finset.mem_univ _,
      funext fun j => Prod.ext (he j) rfl⟩)
  rw [anorm, ← Finset.sum_subset (Finset.subset_univ D) outside, Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right (show (D.card : ℝ) ≤ Real.exp (n*T.dim) from
    le_trans (by exact_mod_cast Finset.card_image_le) (dim_card (s := s) T))
    (Real.exp_pos _).le)
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun a ha => ?_
  obtain ⟨⟨⟨w,hw⟩,q⟩,_,rfl⟩ := Finset.mem_image.mp ha
  have e : (T.project G R r s) (enc (⟨w,hw⟩,q)) = ∏ j, G (w j) (q j) :=
    Fam.total_batch_encode (T.sheet G) (T.listen_sep R r) w hw q
  rw [e, map_prod, norm_prod]
  apply (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hb (w j) (q j))).trans
  rw [← Real.exp_sum, Real.exp_le_exp]
  exact hs.shift hw b B hl

variable {J : Type} [Fintype J] [Nonempty J] [NumberField K]
  (i : K →+* A) (d : Params K ν) (G : (K →+* ℂ) → T.MatrixCoeff)
  (M a B : (K →+* ℂ) → ℝ) (sign : J → ν → Bool)

def Bounds : Prop :=
  ∀ σ, ∀ τ : A →+* ℂ, τ.comp i = σ → ∀ z : ℂ, ‖z‖ = Real.exp (-M σ) →
    ∀ w : ν → ℂ, (∀ j, ‖w j‖ = Real.exp (d.radius σ j)) →
    ∃ b : J → X → ℝ, (∀ j x, 0 ≤ b j x + B σ) ∧
      (∀ j x k, ‖MvPolynomial.eval₂Hom τ (put (signed (sign j) w) z)
        (G σ x k)‖ ≤ Real.exp (b j x)) ∧ (𝔼 j, 𝔼 x, b j x) ≤ a σ

def amount (ε : ℝ) (σ : K →+* ℂ) :=
  (1+ε)*a σ + ε*B σ + T.dim

set_option maxHeartbeats 810000 in
theorem projected (hb : T.Bounds i d G M a B sign) (R : Rows X) (r : ℝ)
    [Fintype (T.batchTape R r s).idx] (hε : 0 < ε) (hs : Typical s ε) :
    Signed i d (fun σ => T.project (G σ) R r s) M
      (fun σ => n*T.amount a B ε σ) sign := by
  intro σ τ hτ z hz w hw
  obtain ⟨b,hl,hu,he⟩ := hb σ τ hτ z hz w hw
  refine (Finset.prod_le_prod₀ (fun _ _ => anorm_nonneg ..)
    (fun j _ => T.bound (G σ) R r τ (put (signed (sign j) w) z) hs
      (b j) (B σ) (hl j) (hu j))).trans ?_
  rw [← Real.exp_sum,Real.exp_le_exp,← Finset.card_mul_expect,Finset.card_univ]
  simp only [Finset.expect_add_distrib,Fintype.expect_const,← Finset.mul_expect]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  unfold amount
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ n*(1+ε))]

end OAI.NumberTheory.Beal.Gauss.Trial
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Trial
open Cone Deform Finset
open scoped Classical BigOperators

variable {A B ν μ X : Type} [Field A] [Field B] [Fintype X] [Nonempty X]
  [Finite ν] [Finite μ] (T : Trial A ν X) (U : Trial A μ X)
  (a : Arena A B) (p : PriceAt B) (w : Extra ν → ℝ) (u : μ → ℝ)
  (G : T.MatrixCoeff)

def Compare : Prop :=
  (U.gears.mapCoeff (a.eval u)).Sim p.lab.int ((T.sheet G).mapCoeff (a.eval w))

set_option maxHeartbeats 750000 in
theorem measured (R : Rows X) (r : ℝ) {n : ℕ} (s : Finset (Fin n → X)) :
    (((Fam.view B (T.listen R r)).tmul
       ((T.sheet G).mapCoeff (a.eval w))).batch s).total =
      a.eval w ∘ T.project G R r s :=
  funext fun _ => Fam.total_batch_map (T.sheet G) (a.eval w) s _

set_option maxHeartbeats 750000 in
theorem comparison (hg : Good a p) (ht : U.tap = T.tap)
    (hc : ∀ x j, Deform.close (G x j) = T.gears.coeff x j)
    (he : T.Compare U a p w u G)
    (R : Rows X) (r : ℝ) {n : ℕ} {s : Finset (Fin n → X)} (hn : s.Nonempty) :
    poly a p (T.batchTape R r s).lay (T.project G R r s) w ≤
      (((U.body a p u).backed R r).batch s).ord := by
  let _ : Nonempty s := hn.to_subtype
  let O := (Fam.view B (U.listen R r)).tmul (U.gears.mapCoeff (a.eval u))
  let D := (Fam.view B (T.listen R r)).tmul ((T.sheet G).mapCoeff (a.eval w))
  have hv : U.listen R r = T.listen R r := by rw [listen,listen,ht]
  have he' : O.Sim p.lab.int D := by
    unfold O D
    rw [hv]
    exact (Fam.sim_refl _).tmul he
  have hb : (O.batch s).Sim p.lab.int (D.batch s) :=
    Fam.Sim.tpi fun j => he'.comap (fun x : s => x.val j)
  have hv' := Cone.Proof.val_le_of_sim (L := p.lab) hb
  have hl : (D.batch s).total ≠ 0 := by
    rw [show (D.batch s).total = _ from T.measured a w G R r s]
    apply eval_ne (hg.inj w)
    intro hzero
    apply T.batchTape_ne R r hn
    rw [← T.close_project G R r s hc,hzero]
    exact funext fun _ => map_zero _
  have hgen : (((U.body a p u).backed R r).batch s).Gen (O.batch s) :=
    (U.tape_gen R r a p u).batch s
  rw [p.lab.price.val_eq_real _ hl,
    Cone.Proof.val_ord hgen ((Body.sep_backed ..).batch s),WithBot.coe_le_coe] at hv'
  change p.price.real (T.batchTape R r s).lay (D.batch s).total ≤ _ at hv'
  rw [show (D.batch s).total = _ from T.measured a w G R r s] at hv'
  exact hv'

end OAI.NumberTheory.Beal.Gauss.Trial
end

/-!
# A common projection for three geometric prices

Only the undeformed cold price needs a concentration lower bound.
The deformed coefficients need a comparison on each unbatched assignment.
All rear charges cancel before the limit.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Trial
open Cone Deform OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology Finset
open scoped Classical BigOperators

variable {K A ν μ X J : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]
  [Field K] [NumberField K] [Finite ν] [Finite μ] [Fintype X] [Nonempty X]
  [Fintype J] [Nonempty J] {i : K →+* A} {H : ColdPrice A} {S : PriceSystem i}
  {d : Params K ν} {T : Trial A ν X} {U : (K →+* ℂ) → Trial A μ X}
  {u : (K →+* ℂ) → μ → ℝ} {G : (K →+* ℂ) → T.MatrixCoeff}
  {M a B : (K →+* ℂ) → ℝ} {sign : J → ν → Bool}

private theorem transfer_finite {f g : Profile S ν} {b c n : ℝ} (hs : Core S)
    (hg : Bounded S g) (hf : Bounded S f)
    (h : ∀ p : PriceAt S.B, Good S.arena p → g p d.w - b ≤ n*(f p d.w-c)) :
    n * (∑ v ∈ d.V, v.place.weight * S.mean v d.t (fun s => c - f (S.lab s) d.w)) ≤
      ∑ v ∈ d.V, v.place.weight * S.mean v d.t (fun s => b - g (S.lab s) d.w) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_left_comm n,← Mean.mul]
  apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
  apply Mean.mono _ (((Mean.Bdd.const _).sub (hf _ _ _)).smul n)
    ((Mean.Bdd.const _).sub (hg _ _ _))
  intro s
  change n * (c - _) ≤ b - _
  rw [← neg_sub,mul_neg,← neg_sub (g _ _),neg_le_neg_iff]
  exact h _ (hs.good s)

private theorem compare_numbers {b b' f g h h' y z t a n q : ℝ} (ht : 0 < t) (hq : 0 ≤ q)
    (hu : y-b' ≤ n*(f-b)) (hv : z-b' ≤ n*(g-b)) :
    t*(n*a+(y-h')/t)+(h'-b')+q*(z-b') ≤
      n*(t*(a+(f-h)/t)+(h-b)+q*(g-b)) := by
  rw [mul_add t,mul_div_cancel₀ _ ht.ne',mul_add t,mul_div_cancel₀ _ ht.ne']
  linarith only [hu,mul_le_mul_of_nonneg_left hv hq]

variable [Costs]
  (hs : JointCore H S)
  (hb : T.Bounds i d G M a B sign)
  (hc : ∀ σ x j, Deform.close (G σ x j) = T.gears.coeff x j)
  (ht : ∀ σ, (U σ).tap = T.tap)
  (he : ∀ σ, T.Compare (U σ) S.arena S.cold (put (d.w₁ σ) (-(d.t*M σ))) (u σ) (G σ))

include hs hb hc ht he

set_option maxHeartbeats 1700000 in
theorem projected_stage (R : Rows X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, PolynomialFormula S d
      (fun σ => T.amount a B ε σ +
        ((U σ).stage S.arena R r S.cold (u σ) - T.stage S.arena R r S.cold (d.w₁ σ))/d.t)
      (T.stage S.arena R r) (T.stage S.arena R r S.cold d.w - ε) := by
  filter_upwards [Costs.concentration R (T.body_sep S.arena S.cold d.w) ε hε] with r hr
  obtain ⟨n,s,hn,hne,hcold,htyp⟩ := hr
  let _ := Fintype.ofFinite (T.batchTape R r s).idx
  let L := (T.batchTape R r s).lay
  let P := (T.batchTape R r s).total
  let Q (σ) := T.project (G σ) R r s
  let b' := poly S.arena S.cold L P d.w
  let b := T.stage S.arena R r S.cold d.w - ε
  have hl (p : PriceAt S.B) (w : ν → ℝ) :
      poly S.arena p L P w - b' ≤ n * (T.stage S.arena R r p w - b) := by
    unfold b' b L P stage
    rw [← T.batchTape_ord,← T.batchTape_ord]
    exact (sub_le_sub (Costs.ord_batch_le _ _ _ hne) hcold).trans_eq (by ring)
  have hj (σ) :
      Deform.price S d L Q M σ - b' ≤
        n * ((U σ).stage S.arena R r S.cold (u σ) - b) := by
    have hm := T.comparison (U σ) S.arena S.cold
      (put (d.w₁ σ) (-(d.t*M σ))) (u σ) (G σ) hs.core.cold_good (ht σ) (hc σ) (he σ) R r hne
    unfold b' b L P stage
    rw [← T.batchTape_ord]
    exact (sub_le_sub (hm.trans (Costs.ord_batch_le _ _ _ hne)) hcold).trans_eq (by ring)
  have hf := Deform.signed_formula hs L (T.batchTape_ne R r hne) (T.batchTape_int R r s)
    (fun σ => T.close_project (G σ) R r s (hc σ)) (T.projected i d G M a B sign hb R r hε htyp)
  unfold PolynomialFormula at hf ⊢
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  have hfin := transfer_finite (d := d) (b := b') (c := b) (n := n) hs.core
    (hs.core.bounded_poly (P := P) L) (hs.core.bounded_stage T R r)
    (fun p _ => hl p d.w)
  refine hfin.trans (hf.trans ?_)
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun σ _ => ?_
  exact compare_numbers d.ht d.hq (hj σ) (hl S.cold (d.w₂ σ))

set_option maxHeartbeats 1150000 in
theorem perturb_formula (hU : ∀ σ, (U σ).env = T.env) :
    PolynomialFormula S d (fun σ => a σ + T.dim +
      ((U σ).price S.arena S.cold (u σ) - T.price S.arena S.cold (d.w₁ σ))/d.t)
      (T.price S.arena) (T.price S.arena S.cold d.w) := by
  refine pf_eps (fun ε σ => T.amount a B ε σ +
    ((U σ).price S.arena S.cold (u σ)-T.price S.arena S.cold (d.w₁ σ))/d.t)
    (fun σ => ?_) ?_
  · have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hv := (((h0.const_add 1).mul_const (a σ)).add (h0.mul_const (B σ))).add_const T.dim
    simpa only [amount,add_zero,mul_zero,zero_mul,one_mul] using
      hv.add_const (((U σ).price S.arena S.cold (u σ)-T.price S.arena S.cold (d.w₁ σ))/d.t)
  intro ε hε
  obtain ⟨R,hR⟩ := T.env.rows_exists
  refine pf_limit atTop
    (fun r σ => T.amount a B ε σ +
      ((U σ).stage S.arena R r S.cold (u σ)-T.stage S.arena R r S.cold (d.w₁ σ))/d.t)
    (T.stage S.arena R) (fun r => T.stage S.arena R r S.cold d.w-ε)
    (fun σ => ?_) (T.tendsto_stage _ hR.symm _)
    (fun v => hs.core.tendsto_stage T hR.symm _ v _)
    ((T.tendsto_stage _ hR.symm _ _).sub_const ε)
    (projected_stage hs hb hc ht he R hε)
  have hu := (U σ).tendsto_stage S.arena ((hU σ).trans hR.symm) S.cold (u σ)
  have hw := T.tendsto_stage S.arena hR.symm S.cold (d.w₁ σ)
  exact ((hu.sub hw).div_const d.t).const_add _

theorem perturb (hU : ∀ σ, (U σ).env = T.env) :
    ∑ v ∈ d.V, v.place.weight * S.mean v d.t (fun s =>
      T.price S.arena S.cold d.w - T.price S.arena (S.lab s) d.w) ≤
      𝔼 σ, (d.t*(a σ+T.dim) + ((U σ).price S.arena S.cold (u σ)-T.price S.arena S.cold d.w) +
        d.q*(T.price S.arena S.cold (d.w₂ σ)-T.price S.arena S.cold d.w)) := by
  refine (perturb_formula hs hb hc ht he hU).trans_eq ?_
  refine Finset.expect_congr rfl fun σ _ => ?_
  rw [mul_add d.t,mul_div_cancel₀ _ d.ht.ne']
  ring

end OAI.NumberTheory.Beal.Gauss.Trial
end
end FileGBStage

section FileGBLimit
/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
PowerPricePart01 source SHA256 524b84590dc3555f2fb71f620b6219a11b1b8c96e42d6378986afb057a14ff19.
This passage applies to weighted polynomial columns. All deformations
are tested on the same sample and pay the original rear only once.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Exchange
open Cone Deform OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith Finset Filter Topology
open scoped Classical BigOperators

variable {K A ν μ X J : Type} [Field A] [Field K] [NumberField K] [Finite ν] [Finite μ]
  [Fintype X] [Nonempty X] [Fintype J] [Nonempty J]
  {i : K →+* A} (S : PriceSystem i)
  (T : Trial A ν X) (V : Finset (FinPlace K)) (t : ℝ)
  (w f : ν → ℝ)

def debit := ∑ v ∈ V, v.place.weight * S.mean v t (S.loss T w)

def drop := S.coldPrice T w - S.coldPrice T f

def Reduced : Prop :=
  ∀ v, ∀ s : S.Ω v t, T.price S.arena (S.lab s) f ≤ T.price S.arena (S.lab s) w

theorem incurred (h : S.Valid) (ht : 0 < t) (hf : Reduced S T t w f) :
    debit S T V t w ≤ debit S T V t f + (∑ v ∈ V, v.place.weight) * drop S T w f := by
  rw [debit,debit,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
  rw [add_comm,← sub_le_iff_le_add,← map_sub]
  apply (S.mean v t).le_const ((h.bdd _ _ _ ht).sub (h.bdd _ _ _ ht))
  intro s
  rw [Pi.sub_apply,PriceSystem.loss,PriceSystem.loss,sub_sub_sub_comm]
  exact sub_le_self _ (sub_nonneg.mpr (hf v s))

theorem account {ι : Type} [Fintype ι] [Nonempty ι]
    {t q d c p z z' W : ℝ} {M c' : ι → ℝ}
    (ht : z ≤ z' + W * (c-p))
    (hp : z' ≤ 𝔼 i, (t*(M i+d) + (c' i-p) + q*(c-p))) :
    z ≤ (𝔼 i, (c' i-c)) + t*d + t*(𝔼 i, M i) + (1+q+W)*(c-p) := by
  rw [expect_add_distrib,Fintype.expect_const,expect_add_distrib,← mul_expect,
    expect_add_distrib,Fintype.expect_const,expect_sub_distrib,Fintype.expect_const] at hp
  rw [expect_sub_distrib,Fintype.expect_const]
  linear_combination ht + hp

variable {S} [CharZero A] [Algebra.IsAlgebraic ℚ A] [Costs]
  {H : ColdPrice A} {T V t w f} {q : ℝ} (ht : 0 < t) (hq : 0 ≤ q)
  (a : (K →+* ℂ) → ν → ℝ)

def parameters (V : Finset (FinPlace K)) (w f : ν → ℝ) : Params K ν :=
  ⟨V,t,ht,f,a,fun _ => w,q,hq⟩

variable {M L B : (K →+* ℂ) → ℝ} {sign : J → ν → Bool}
  {G : (K →+* ℂ) → T.MatrixCoeff}
  {U : (K →+* ℂ) → Trial A μ X} {u : (K →+* ℂ) → μ → ℝ}

set_option maxHeartbeats 840000 in
theorem at_scale (h : S.Valid) (hs : JointCore H S) (hf : Reduced S T t w f)
    (hb : T.Bounds i (parameters ht hq a V w f) G M L B sign)
    (hc : ∀ σ x j, Deform.close (G σ x j) = T.gears.coeff x j)
    (htap : ∀ σ, (U σ).tap = T.tap) (henv : ∀ σ, (U σ).env = T.env)
    (he : ∀ σ, T.Compare (U σ) S.arena S.cold (put (a σ) (-(t*M σ))) (u σ) (G σ)) :
    debit S T V t w ≤
      (𝔼 σ, (S.coldPrice (U σ) (u σ) - S.coldPrice T w)) +
      t*T.dim + t*(𝔼 σ, L σ) + (1+q+∑ v ∈ V, v.place.weight)*drop S T w f := by
  exact account (incurred S T V t w f h ht hf)
    (Trial.perturb (d := parameters ht hq a V w f) hs hb hc htap he henv)

end OAI.NumberTheory.Beal.Gauss.Exchange
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Exchange
open Cone Deform OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith Finset Filter Topology Asymptotic
open scoped Classical BigOperators

variable {K A : Type} [Field A] [Field K] [NumberField K]
  {i : K →+* A} {S : PriceSystem i} (Z : Zoom S)
  {ν X : ℕ → Type} [∀ n, Finite (ν n)] [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
  (T : ∀ n, Trial A (ν n) (X n)) (w : ∀ n, ν n → ℝ)
  (V : Finset (FinPlace K)) {κ : ℝ}

def frozen : Asymptotic Z.U := mk Z.U fun j => S.coldPrice (T (Z.b j)) (w (Z.b j))

def warm {v : FinPlace K} (z : Z.Z v κ) : Asymptotic Z.U :=
  mk Z.U fun j => (T (Z.b j)).price S.arena (S.lab (Z.pr z j)) (w (Z.b j))

theorem cold_eq (h : S.Valid) (v : FinPlace K) :
    frozen Z T w = mk Z.U (fun j =>
      (T (Z.b j)).price S.arena (S.lab (Z.cold v j)) (w (Z.b j))) :=
  mk_eq.mpr (Z.loss_cold h v T w)

theorem lower (h : S.Valid) (hk : 0 < κ) (g : ∀ v, Z.Z v κ → ℝ)
    (hb : ∀ v ∈ V, Mean.Bdd (g v))
    (hg : ∀ v ∈ V, ∀ z, const Z.U (g v z) ≤ frozen Z T w - warm Z T w z) :
    const Z.U (∑ v ∈ V, v.place.weight * Z.mean v κ (g v)) ≤
      mk Z.U fun j => debit S (T (Z.b j)) V (κ/Z.b j) (w (Z.b j)) := by
  unfold debit
  rw [map_sum,mk_sum]
  refine sum_le_sum fun v hv => ?_
  rw [const_mul,mk_const_mul]
  apply smul_le_smul_of_nonneg_left _ v.place.weight_pos.le
  rw [← mk_const,mk_le]
  have ht (j) : 0 < κ/Z.b j := div_pos hk (Nat.cast_pos.mpr (Z.b_pos j))
  refine Z.fatou _ (fun j => h.bdd _ _ _ (ht j)) (fun j => h.nonneg _ _ (ht j))
    (hb v hv) (fun z => ?_)
  specialize hg v hv z
  rw [frozen,warm,← mk_const,← mk_sub] at hg
  exact mk_le.mp hg

theorem remove {a c κ W x y : ℝ}
    (h : ∀ q : ℝ, 0 ≤ q → a ≤ c + κ*x + (1+q+W)*(κ/(1+q)*y)) :
    a ≤ c + κ*(x+y) := by
  have ht : Tendsto (fun q : ℝ => κ/(1+q)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop _ tendsto_id)
  have ht' : Tendsto (fun q => c + κ*(x+y) + W*(κ/(1+q)*y)) atTop
      (𝓝 (c + κ*(x+y))) := by
    simpa using ((ht.mul_const y).const_mul W).const_add (c + κ*(x+y))
  refine ge_of_tendsto ht' ?_
  filter_upwards [eventually_ge_atTop 0] with q hq
  exact (h q hq).trans_eq (by field_simp; ring)

theorem dimension (hd : Tendsto (fun n => (T n).dim/n) atTop (𝓝 0)) (κ : ℝ) :
    (mk Z.U fun j => κ/Z.b j*(T (Z.b j)).dim) = 0 := by
  rw [mk_eq_zero]
  have h := (hd.comp Z.tendsto_b).const_mul κ
  rw [mul_zero] at h
  exact h.congr (fun _ => by simp only [Function.comp_apply];ring)

theorem average {D : Type} [Fintype D]
    (f : ℕ → D → ℝ) (F : D → ℝ)
    (h : ∀ d, mk Z.U (fun j => f (Z.b j) d) ≤ const Z.U (F d)) :
    (mk Z.U fun j => 𝔼 d, f (Z.b j) d) ≤ const Z.U (𝔼 d, F d) := by
  simp only [Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
  rw [mk_const_mul,const_mul]
  apply smul_le_smul_of_nonneg_left _ (by positivity)
  rw [mk_sum,map_sum]
  exact sum_le_sum fun d _ => h d

set_option maxHeartbeats 840000 in
theorem pass (h : S.Valid) (hk : 0 < κ) (g : ∀ v, Z.Z v κ → ℝ)
    (hb : ∀ v ∈ V, Mean.Bdd (g v))
    (hg : ∀ v ∈ V, ∀ z, const Z.U (g v z) ≤ frozen Z T w - warm Z T w z)
    (hd : Tendsto (fun n => (T n).dim/n) atTop (𝓝 0))
    (s : ℕ → (K →+* ℂ) → ℝ) (a : ℕ → ℝ) (r : ℕ → ℝ)
    (c : (K →+* ℂ) → ℝ) {B R q : ℝ} (hq : 0 ≤ q)
    (hs : ∀ σ, mk Z.U (fun j => s (Z.b j) σ) ≤ const Z.U (c σ))
    (ha : (mk Z.U fun j => κ/Z.b j*a (Z.b j)) ≤ const Z.U B)
    (hr : (mk Z.U fun j => r (Z.b j)) ≤ const Z.U R)
    (ht : ∀ᶠ n : ℕ in atTop,
      debit S (T n) V (κ/n) (w n) ≤ (𝔼 σ, s n σ) + κ/n*(T n).dim +
        κ/n*a n + (1+q+∑ v ∈ V, v.place.weight)*r n) :
    ∑ v ∈ V, v.place.weight * Z.mean v κ (g v) ≤
      (𝔼 σ, c σ) + B + (1+q+∑ v ∈ V, v.place.weight)*R := by
  apply (const_le (u := Z.U)).mp
  refine (lower Z T w V h hk g hb hg).trans ?_
  refine (mk_mono (u := Z.U) (Z.tendsto_b.eventually ht)).trans ?_
  rw [mk_add,mk_add,mk_add,dimension Z T hd,add_zero,map_add,map_add,mk_const_mul,const_mul]
  exact add_le_add (add_le_add (average Z s c hs) ha)
    (smul_le_smul_of_nonneg_left hr
      (add_nonneg (by positivity) (sum_nonneg fun v _ => v.place.weight_pos.le)))

end OAI.NumberTheory.Beal.Gauss.Exchange
end

/-!
# 扰动试验的连续极限

同一原价格同时用于扰动前和撤罚后。逐试验的证据只点名各行的
多项式、模拟关系、圆周界和同一后方记录，毋须假定任何联合价差公式。
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Exchange
open Cone Deform OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith Finset Filter Topology Asymptotic
open scoped Classical BigOperators

variable {K A : Type} [Field A] [Field K] [NumberField K]
  {i : K →+* A} {S : PriceSystem i}

section
variable {ν X : Type} [Finite ν] [Fintype X] [Nonempty X]

structure Sample (S : PriceSystem i) (T : Trial A ν X) (V : Finset (FinPlace K))
    (w f : ν → ℝ) (t q : ℝ) (s : (K →+* ℂ) → ℝ) (a : ℝ) where
  μ : Type
  J : Type
  [finite : Finite μ]
  [signs : Fintype J]
  [ne : Nonempty J]
  ht : 0 < t
  hq : 0 ≤ q
  w₁ : (K →+* ℂ) → ν → ℝ
  U : (K →+* ℂ) → Trial A μ X
  u : (K →+* ℂ) → μ → ℝ
  G : (K →+* ℂ) → T.MatrixCoeff
  M : (K →+* ℂ) → ℝ
  L : (K →+* ℂ) → ℝ
  B : (K →+* ℂ) → ℝ
  sign : J → ν → Bool
  reduced : Reduced S T t w f
  bounds : T.Bounds i (parameters ht hq w₁ V w f) G M L B sign
  specialize_one : ∀ σ x j, Deform.close (G σ x j) = T.gears.coeff x j
  taps : ∀ σ, (U σ).tap = T.tap
  env : ∀ σ, (U σ).env = T.env
  sim : ∀ σ, T.Compare (U σ) S.arena S.cold (put (w₁ σ) (-(t*M σ))) (u σ) (G σ)
  height : (𝔼 σ, L σ) ≤ a
  changeAt : ∀ σ, S.coldPrice (U σ) (u σ) - S.coldPrice T w ≤ s σ

variable [CharZero A] [Algebra.IsAlgebraic ℚ A] [Costs]
  {T : Trial A ν X} {V : Finset (FinPlace K)}
  {w f : ν → ℝ} {t q : ℝ} {s : (K →+* ℂ) → ℝ} {a : ℝ}
  {H : ColdPrice A}

set_option maxHeartbeats 840000 in
theorem Sample.estimate (D : Sample S T V w f t q s a) (h : S.Valid) (hs : JointCore H S) :
    debit S T V t w ≤ (𝔼 σ, s σ) + t*T.dim + t*a +
      (1+q+∑ v ∈ V, v.place.weight)*drop S T w f := by
  let _ := D.finite
  let _ := D.signs
  let _ := D.ne
  refine (at_scale D.ht D.hq D.w₁ h hs D.reduced D.bounds D.specialize_one D.taps D.env D.sim).trans ?_
  exact add_le_add (add_le_add (add_le_add (expect_le_expect fun σ _ => D.changeAt σ) le_rfl)
    (mul_le_mul_of_nonneg_left D.height D.ht.le)) le_rfl

end

variable (Z : Zoom S)
  {ν X : ℕ → Type} [∀ n, Finite (ν n)] [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
  (T : ∀ n, Trial A (ν n) (X n)) (w : ∀ n, ν n → ℝ)
  (V : Finset (FinPlace K)) {κ : ℝ}

def Feasible (c : (K →+* ℂ) → ℝ) (κ B R : ℝ) : Prop :=
  ∀ q : ℝ, 0 ≤ q → ∃ (f : ∀ n, ν n → ℝ) (s : ℕ → (K →+* ℂ) → ℝ) (a : ℕ → ℝ),
    (∀ σ, mk Z.U (fun j => s (Z.b j) σ) ≤ const Z.U (c σ)) ∧
    (mk Z.U (fun j => κ/Z.b j*a (Z.b j)) ≤ const Z.U (κ*B)) ∧
    (mk Z.U (fun j => drop S (T (Z.b j)) (w (Z.b j)) (f (Z.b j))) ≤
      const Z.U (κ/(1+q)*R)) ∧
    ∀ᶠ n in atTop, Nonempty (Sample S (T n) V (w n) (f n) (κ/n) q (s n) (a n))

variable [CharZero A] [Algebra.IsAlgebraic ℚ A] [Costs] {H : ColdPrice A}

set_option maxHeartbeats 770000 in
theorem joint (h : S.Valid) (hs : JointCore H S) (hk : 0 < κ) (g : ∀ v, Z.Z v κ → ℝ)
    (hb : ∀ v ∈ V, Mean.Bdd (g v))
    (hg : ∀ v ∈ V, ∀ z, const Z.U (g v z) ≤ frozen Z T w - warm Z T w z)
    (hd : Tendsto (fun n => (T n).dim/n) atTop (𝓝 0))
    {c : (K →+* ℂ) → ℝ} {B R : ℝ} (hp : Feasible Z T w V c κ B R) :
    ∑ v ∈ V, v.place.weight * Z.mean v κ (g v) ≤ (𝔼 σ, c σ) + κ*(B+R) := by
  apply remove (W := ∑ v ∈ V, v.place.weight)
  intro q hq
  obtain ⟨f,s,a,hu,ha,hr,hh⟩ := hp q hq
  refine pass Z T w V h hk g hb hg hd s a (fun n => drop S (T n) (w n) (f n))
    c hq hu ha hr ?_
  filter_upwards [hh] with n hn
  obtain ⟨D⟩ := hn
  exact D.estimate h hs

end OAI.NumberTheory.Beal.Gauss.Exchange
end
end FileGBLimit
