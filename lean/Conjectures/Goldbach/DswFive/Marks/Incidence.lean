import Conjectures.Goldbach.FfsumOdd.SliceEstimates
-- SPDX-License-Identifier: Apache-2.0

/-! ## Rows -/
section
/- Adapted from Conjectures.Goldbach.FfsumOdd.DoubleRows in goldbach-proofs.
The two copies use a common selected divisor in addition to the common cofactor. -/
open OddCarrier
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace OddGoldbach.Critical
open Polynomial Finset
open Pick


/-- For fixed degree and divisor index choose the common tag as a function
of the two primes. This keeps the original projection multiplicities. -/
class TagChoice (c : outParam ℕ) [OddCarrier.Data c] where
  len : ℕ
  choose : Poly → Poly → Poly
  recover : Poly → Poly

variable [τ : TagChoice baseChar]

def Duo.tag (p : Duo) : Poly := τ.choose p.E p.D

def Duo.delta (p : Duo) : Poly := (p.E-p.D) / p.tag

def Duo.tagTarget (p : Duo) (F : Poly) : Poly := F * p.delta

def Duo.tagMark (p : Duo) (F : Poly) : Poly × Poly × Poly :=
  (p.D, p.J, seedLift p.B (rowSeed p.B (p.tagTarget F) p.A))

structure Duo.TagClean (p : Duo) (F : Poly) (v u w : ℕ) : Prop extends p.Clean F v u w where
  fixed : p.tag ∈ primes τ.len
  common : p.tag ∣ p.E-p.D
  canonical : τ.recover (p.tag*p.M) = p.tag
  shorter : τ.len ≤ v
  longer : v ≤ u+τ.len

variable {p q : Duo} {F : Poly} {v u w : ℕ}

theorem Duo.TagClean.tag_ne (h : p.TagClean F v u w) : p.tag ≠ 0 :=
  (mem_primes.mp h.fixed).1.ne_zero

theorem Duo.TagClean.cleared (h : p.TagClean F v u w) : p.tag*p.delta = p.E-p.D :=
  EuclideanDomain.mul_div_cancel' h.tag_ne h.common

theorem Duo.TagClean.scale (h : p.TagClean F v u w) :
    p.tag*p.tagTarget F = p.target F := by
  unfold tagTarget target
  rw [mul_left_comm,h.cleared]

theorem Duo.TagClean.admissible (h : p.TagClean F v u w) :
    IsCoprime p.B (p.tagTarget F) := by
  have hh := h.rhs
  rw [← h.scale] at hh
  exact (IsCoprime.mul_right_iff.mp hh).2

theorem Duo.TagClean.represent (h : p.TagClean F v u w) :
    p.B ∣ p.A*(p.tagMark F).2.2-p.tagTarget F := by
  rw [← AdjoinRoot.mk_eq_zero,map_sub,map_mul,sub_eq_zero]
  change AdjoinRoot.mk p.B p.A *
    AdjoinRoot.mk p.B (seedLift p.B (rowSeed p.B (p.tagTarget F) p.A)) = _
  rw [seedLift_eval,← classUnit_eval h.pair,← Units.val_mul,rowSeed,
    mul_comm,div_mul_cancel,classUnit_eval h.admissible]

/-- 可用于双行消去估计的一组外部参数与仿射原点。 -/
structure Duo.TagValid (p : Duo) (F X Y Z : Poly) (v u w h₁ h₂ z y : ℕ) : Prop where
  clean : p.TagClean F v u w
  first : p.E*X+p.tag*p.J*Y=F
  second : p.D*X+p.tag*p.M*Z=F
  left : monicAt h₁ Y
  right : monicAt h₂ Z
  square : Squarefree p.B
  base : rough z p.B
  other : rough z p.A
  outer : rough y (p.tag*p.J*p.M)
  unit : IsCoprime p.A Y

/-- 双行仿射函数在参数 x 的三个坐标及三个斜率。 -/
def Duo.tagFrame (p : Duo) (X Y Z x : Poly) : Trio :=
  ⟨X+(p.tag*p.J*p.M)*x,Y-p.A*x,Z-p.B*x,p.tag*p.J*p.M,p.A,p.B⟩

/-- 每枚素因子上禁止的三个剩余类，第一侧可提早截断。 -/
def Duo.tagTests (p : Duo) (z : ℕ) (X Y Z : Poly) :=
  triTests z X Y Z (p.tag*p.J*p.M) p.A p.B

variable {p : Duo} {F X Y Z x : Poly} {v u w h₁ h₂ z y m : ℕ}

/-- 第一方程在整条线上保持。 -/
theorem Duo.TagValid.shift_first (h : p.TagValid F X Y Z v u w h₁ h₂ z y) (x : Poly) :
    p.E*(p.tagFrame X Y Z x).a+p.tag*p.J*(p.tagFrame X Y Z x).c₁=F := by
  rw [← h.first]
  simp only [tagFrame,A]
  ring

/-- 第二方程在整条线上保持。 -/
theorem Duo.TagValid.shift_second (h : p.TagValid F X Y Z v u w h₁ h₂ z y) (x : Poly) :
    p.D*(p.tagFrame X Y Z x).a+p.tag*p.M*(p.tagFrame X Y Z x).c₂=F := by
  rw [← h.second]
  simp only [tagFrame,B]
  ring

/-- 消掉共同变量，得到用于单侧投影的方程。 -/

theorem Duo.TagValid.combined (h : p.TagValid F X Y Z v u w h₁ h₂ z y) :
    p.B*(-Y)+p.A*Z=p.tagTarget F := by
  apply mul_left_cancel₀ h.clean.tag_ne
  rw [h.clean.scale]
  unfold A B target
  linear_combination -p.D*h.first + p.E*h.second

/-- 第二分子在分母处是单位。 -/
theorem Duo.TagValid.unit_right (h : p.TagValid F X Y Z v u w h₁ h₂ z y) : IsCoprime p.B Z := by
  have hh := h.clean.admissible
  rw [← h.combined,add_comm] at hh
  exact (IsCoprime.mul_right_iff.mp hh.of_add_mul_left_right).2

/-- 两个分子沿本方向平移后依旧和各自的分母互素。 -/
theorem Duo.TagValid.ready (h : p.TagValid F X Y Z v u w h₁ h₂ z y) (x : Poly) :
    (p.tagFrame X Y Z x).ready y := by
  have aux {C B : Poly} (hc : IsCoprime B C) : IsCoprime B (C-B*x) :=
    (same_unit (show B ∣ C-B*x-C from ⟨-x,by ring⟩)).mp hc
  exact ⟨h.outer,aux h.unit,aux h.unit_right⟩

theorem Duo.TagValid.frame_left (h : p.TagValid F X Y Z v u w h₁ h₂ z y)
    (hl : v+u+m ≤ h₁) (hx : x ∈ vectors m) : monicAt h₁ (p.tagFrame X Y Z x).c₁ :=
  frame_monic h.left h.clean.other hl hx

/-- 第二分子的首项在自由窗口内固定。 -/
theorem Duo.TagValid.frame_right (h : p.TagValid F X Y Z v u w h₁ h₂ z y)
    (hl : v+w+m ≤ h₂) (hx : x ∈ vectors m) : monicAt h₂ (p.tagFrame X Y Z x).c₂ :=
  frame_monic h.right h.clean.base hl hx

/-- 三侧粗糙条件下两个莫比乌斯符号的行相关。 -/
def tagRow (p : Duo) (X Y Z : Poly) (m z y : ℕ) (f : Frequency) : ℝ :=
  ‖∑ x ∈ vectors m,
    let q := p.tagFrame X Y Z x
    if rough z q.a ∧ rough y q.c₁ ∧ rough y q.c₂ then
      (μ q.c₁:ℂ) * (μ q.c₂:ℂ) * phase f x else 0‖

/-- 双行估计的统一接口。允许任意双行子集及逐行加性特征。 -/
def TaggedEstimate (v u w m h₁ h₂ z y : ℕ) (η τ : ℝ) : Prop :=
  ∀ {F : Poly} {S : Finset Duo} {X Y Z : Duo → Poly},
    (∀ p ∈ S, p.TagValid F (X p) (Y p) (Z p) v u w h₁ h₂ z y) →
    ∀ f : Duo → Frequency, ∑ p ∈ S, tagRow p (X p) (Y p) (Z p) m z y (f p) ≤
      (𝓺:ℝ)^m * (∑ p ∈ S, triMass y (p.tagTests z (X p) (Y p) (Z p))) * η +
        (𝓺:ℝ)^(m+2*v+u+w)*τ


end OddGoldbach.Critical
end
end

/-! ## Enlarge -/
section
/- Incorporating the common factor into the short mark lets the original
two-row collision lemma read the divided residue as an ordinary residue. -/
open OddCarrier
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace OddGoldbach.Critical
open Polynomial Finset Pick
variable [τ : TagChoice baseChar] {p q : Duo} {F : Poly} {v u w : ℕ}

def Duo.enlarge (p : Duo) : Duo := ⟨p.D,p.J,p.E,p.tag*p.M⟩

theorem Duo.enlarge_A (p : Duo) : p.enlarge.A = p.tag*p.A := by
  unfold enlarge A
  exact mul_left_comm _ _ _

theorem Duo.TagClean.unit (h : p.TagClean F v u w) : IsCoprime p.B p.tag := by
  have hh := h.rhs
  rw [← h.scale] at hh
  exact (IsCoprime.mul_right_iff.mp hh).1

theorem Duo.TagClean.enlarge (h : p.TagClean F v u w) :
    p.enlarge.Clean F v (u+τ.len) w := by
  refine ⟨h.primeD,h.primeE,?_,h.long,h.distinct,?_,h.rhs⟩
  · change p.tag*p.M ∈ monics _
    rw [add_comm]
    exact mem_monics.mpr (monicAt_mul (mem_monics.mp (mem_filter.mp h.fixed).1)
      (mem_monics.mp h.short))
  · rw [enlarge_A]
    exact h.unit.mul_right h.pair

omit τ in
private theorem classUnit_prod {B X Y : Poly} (hx : IsCoprime B X) (hy : IsCoprime B Y) :
    classUnit B (X*Y) = classUnit B X * classUnit B Y := by
  apply Units.ext
  rw [Units.val_mul,classUnit_eval hx,classUnit_eval hy,classUnit_eval (hx.mul_right hy),map_mul]

theorem Duo.TagClean.mark_eq (h : p.TagClean F v u w) :
    p.enlarge.mark F = p.tagMark F := by
  change (p.D,p.J,seedLift p.B (rowSeed p.B (p.target F) p.enlarge.A)) =
    (p.D,p.J,seedLift p.B (rowSeed p.B (p.tagTarget F) p.A))
  rw [enlarge_A,← h.scale,rowSeed,rowSeed,classUnit_prod h.unit h.admissible,
    classUnit_prod h.unit h.pair,mul_div_mul_left_eq_div]

theorem Duo.TagClean.delta_mem (h : p.TagClean F v u w) : p.delta ∈ vectors (v-τ.len) := by
  obtain ⟨hm,_,hd⟩ := mem_primes.mp h.fixed
  rw [← vector_mul hm.ne_zero,h.cleared,hd,Nat.add_sub_of_le h.shorter,mem_vectors]
  exact diff_degree (mem_monics.mp (mem_filter.mp h.primeE).1)
    (mem_monics.mp (mem_filter.mp h.primeD).1)

theorem Duo.TagClean.restore (h : p.TagClean F v u w) (h' : q.TagClean F v u w)
    (he : p.enlarge = q.enlarge) : p = q := by
  have hm : p.tag*p.M = q.tag*q.M := congrArg Duo.M he
  have ht := congrArg τ.recover hm
  rw [h.canonical,h'.canonical] at ht
  rw [← ht] at hm
  have hd := congrArg Duo.D he
  have hj := congrArg Duo.J he
  have hx := congrArg Duo.E he
  exact Duo.equal hd hj hx
    (mul_left_cancel₀ h.tag_ne hm)

structure Duo.TagMatch (p q : Duo) (F : Poly) (v u w : ℕ) : Prop where
  fst : p.TagClean F v u w
  snd : q.TagClean F v u w
  same : p.tagMark F = q.tagMark F

theorem Duo.TagMatch.original (h : p.TagMatch q F v u w) :
    p.enlarge.Match q.enlarge F v (u+τ.len) w :=
  ⟨h.fst.enlarge,h.snd.enlarge,h.fst.mark_eq.trans (h.same.trans h.snd.mark_eq.symm)⟩

end OddGoldbach.Critical
end
end

/-! ## Code -/
section
/- A five-coordinate encoding of matching seeds, adapted from
Conjectures.Goldbach.FfsumOdd.DoubleExceptions.  Subtracting the degree
of the common factor from the fourth coordinate pays for adding it to
the last coordinate. -/
open OddCarrier
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace OddGoldbach.Critical
open Polynomial Finset Pick
variable [τ : TagChoice baseChar] {p q p' q' : Duo} {F : Poly} {v u w : ℕ}

def tagCode (x : Duo × Duo) : DuoWitness :=
  (x.1.D, x.1.E, x.1.M, x.2.delta, x.1.enlarge.step x.2.enlarge)

def tagBox (v u : ℕ) : Finset DuoWitness :=
  monics v ×ˢ monics v ×ˢ monics u ×ˢ vectors (v-τ.len) ×ˢ vectors (u+τ.len-v)

theorem tagBox_card (ht : τ.len ≤ v) (hv : v ≤ u+τ.len) (hw : u ≤ w) :
    (tagBox v u).card ≤ 𝓺^(2*v+u+w) := by
  simp only [tagBox,card_product,card_monics,card_vectors,← pow_add]
  exact Nat.pow_le_pow_right order_pos (by omega)

theorem Duo.TagMatch.code (h : p.TagMatch q F v u w) :
    tagCode (p,q) ∈ tagBox v u :=
  mem_product.mpr ⟨(mem_filter.mp h.fst.primeD).1,mem_product.mpr
    ⟨(mem_filter.mp h.fst.primeE).1,mem_product.mpr
      ⟨h.fst.short,mem_product.mpr ⟨h.snd.delta_mem,h.original.step_mem h.fst.longer⟩⟩⟩⟩

theorem Duo.TagMatch.decode (h : p.TagMatch q F v u w) (h' : p'.TagMatch q' F v u w)
    (he : tagCode (p,q) = tagCode (p',q')) :
    duoCode (p.enlarge,q.enlarge) = duoCode (p'.enlarge,q'.enlarge) := by
  simp only [tagCode,Prod.mk.injEq] at he
  obtain ⟨hd,hE,hm,hδ,hs⟩ := he
  have hD : p.enlarge.D = p'.enlarge.D := hd
  have hD' : q.D = q'.D := h.original.sameD.symm.trans (hD.trans h'.original.sameD)
  have ht : p.tag = p'.tag := by unfold tag; rw [hd,hE]
  have hM : p.enlarge.M = p'.enlarge.M := congrArg₂ (· * ·) ht hm
  have hh := h.original.step_mul
  rw [hD,hs,hM,h'.original.step_mul] at hh
  have hM' := sub_left_inj.mp hh.symm
  have ht' := congrArg τ.recover hM'
  change τ.recover (q.tag*q.M) = τ.recover (q'.tag*q'.M) at ht'
  rw [h.snd.canonical,h'.snd.canonical] at ht'
  have hE' := h.snd.cleared
  rw [ht',hδ,h'.snd.cleared,hD'] at hE'
  have he' := sub_left_inj.mp hE'.symm
  exact Prod.ext hD (Prod.ext hE (Prod.ext hM (Prod.ext he' hs)))

theorem Duo.TagMatch.code_unique (h : p.TagMatch q F v u w) (h' : p'.TagMatch q' F v u w)
    (he : tagCode (p,q) = tagCode (p',q')) (hj : p.J = p'.J) :
    (p,q) = (p',q') := by
  have hm := h.original.code_unique h'.original (h.decode h' he) hj
  exact Prod.ext (h.fst.restore h'.fst (congrArg Prod.fst hm))
    (h.snd.restore h'.snd (congrArg Prod.snd hm))

theorem tag_match_mem {S : Finset Duo} (h : ∀ p ∈ S, p.TagClean F v u w)
    {x : Duo × Duo} (hx : x ∈ matchesAt S (fun p => p.tagMark F)) :
    x.1.TagMatch x.2 F v u w := by
  obtain ⟨hm,he⟩ := mem_filter.mp hx
  obtain ⟨hp,hq⟩ := mem_product.mp hm
  exact ⟨h _ hp,h _ hq,he⟩

end OddGoldbach.Critical
end
end

/-! ## Collision -/
section
/- Adapted from Conjectures.Goldbach.FfsumOdd.DoubleExceptions in goldbach-proofs.
The two copies use a common selected divisor in addition to the common cofactor. -/
open OddCarrier
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace OddGoldbach.Critical
open Polynomial Finset
open Pick

variable [τ : TagChoice baseChar] {F : Poly} {v u w r n : ℕ}

theorem tag_special_count {S : Finset Duo} (h : ∀ p ∈ S, p.TagClean F v u w) :
    ((matchesAt S (fun p => p.tagMark F)).filter fun x => x.1.enlarge.cross x.2.enlarge = 0).card ≤
      𝓺^(2*v+u+w)*(v+(u+τ.len)) := by
  apply le_trans _ (Nat.mul_le_mul_right _ (duo_card (fun p hp => (h p hp).toClean)))
  apply fiber_count Prod.fst
  · intro x hx
    exact (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  intro x hx
  have h₀ := (tag_match_mem h (mem_filter.mp hx).1).fst.enlarge.other
  refine le_trans ?_ ((factors_card h₀.1.ne_zero).trans h₀.2.le)
  apply card_le_card_of_injOn (fun y : Duo × Duo => y.2.E)
  · intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    obtain ⟨hy,hz⟩ := mem_filter.mp hy
    rw [← he]
    exact (tag_match_mem h hy).original.special hz
  · rintro ⟨p,q⟩ hy ⟨p',q'⟩ hy' he
    obtain ⟨hy,hy₀⟩ := mem_filter.mp hy
    obtain ⟨hy',hy₀'⟩ := mem_filter.mp hy'
    have hp : p' = p := hy₀'.trans hy₀.symm
    subst p'
    obtain ⟨hy,hz⟩ := mem_filter.mp hy
    obtain ⟨hy',hz'⟩ := mem_filter.mp hy'
    exact Prod.ext rfl ((tag_match_mem h hy).snd.restore (tag_match_mem h hy').snd
      ((tag_match_mem h hy).original.unique (tag_match_mem h hy').original hz hz' he))

theorem tag_code_count {S : Finset (Duo × Duo)}
    (hs : ∀ x ∈ S, x.1.TagMatch x.2 F v u w ∧ x.1.enlarge.cross x.2.enlarge ≠ 0)
    {x : Duo × Duo} (hx : x ∈ S) (r : ℕ) (hn : 2*v+u+τ.len ≤ n) :
    (S.filter fun y => tagCode y = tagCode x).card ≤ divisorLoss r n := by
  let T := S.filter fun y => tagCode y = tagCode x
  let f (y : Duo × Duo) := y.1.J
  have hi : Set.InjOn f T := by
    intro y hy z hz he
    obtain ⟨hy,hey⟩ := mem_filter.mp hy
    obtain ⟨hz,hez⟩ := mem_filter.mp hz
    exact (hs y hy).1.code_unique (hs z hz).1 (hey.trans hez.symm) he
  change T.card ≤ _
  rw [← card_image_of_injOn hi]
  apply divisor_count r n _ (hs x hx).2 ((hs x hx).1.original.cross_degree.trans (by omega))
  intro J hJ
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hJ
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  have h := (hs y hy).1
  rw [← h.original.code_cross (hs x hx).1.original (h.decode (hs x hx).1 he)]
  exact ⟨(mem_monics.mp h.fst.long).1,h.original.long_dvd⟩

variable {S : Finset Duo}

theorem tag_ordinary_count (h : ∀ p ∈ S, p.TagClean F v u w) (ht : τ.len ≤ v) (hv : v ≤ u+τ.len) (hw : u ≤ w)
    (r : ℕ) (hn : 2*v+u+τ.len ≤ n) :
    ((matchesAt S (fun p => p.tagMark F)).filter fun x => ¬x.1.enlarge.cross x.2.enlarge = 0).card ≤
      𝓺^(2*v+u+w)*divisorLoss r n := by
  let T := (matchesAt S (fun p => p.tagMark F)).filter fun x => ¬x.1.enlarge.cross x.2.enlarge = 0
  have hs (x) (hx : x ∈ T) : x.1.TagMatch x.2 F v u w ∧ x.1.enlarge.cross x.2.enlarge ≠ 0 :=
    ⟨tag_match_mem h (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  apply le_trans _ (Nat.mul_le_mul_right _ (tagBox_card ht hv hw))
  exact fiber_count tagCode (fun x hx => (hs x hx).1.code)
    (fun x hx => tag_code_count hs hx r hn)

/-- 双行单位种子碰撞的原始有序对数。 -/
theorem tag_collision (h : ∀ p ∈ S, p.TagClean F v u w) (ht : τ.len ≤ v) (hv : v ≤ u+τ.len) (hw : u ≤ w)
    (r : ℕ) (hn : 2*v+u+τ.len ≤ n) :
    (matchesAt S (fun p => p.tagMark F)).card ≤
      𝓺^(2*v+u+w)*(v+(u+τ.len)+divisorLoss r n) := by
  rw [← card_filter_add_card_filter_not (s := matchesAt S (fun p => p.tagMark F))
    (fun x => x.1.enlarge.cross x.2.enlarge = 0),mul_add]
  exact Nat.add_le_add (tag_special_count h) (tag_ordinary_count h ht hv hw r hn)

/-- 只含少量单位种子的条目子集必然很小。 -/
theorem tag_transfer {a b : ℕ} (h : ∀ p ∈ S, p.TagClean F v u w)
    (ht : τ.len ≤ v) (hv : v ≤ u+τ.len) (hw : u ≤ w) (hn : 2*v+u+τ.len ≤ n)
    (hc : (S.image (fun p => p.tagMark F)).card * 𝓺^(2*a+b) ≤ 𝓺^(2*v+u+w))
    (hl : v+(u+τ.len)+divisorLoss r n ≤ 𝓺^b) :
    S.card * 𝓺^a ≤ 𝓺^(2*v+u+w) := by
  let N := 𝓺^(2*v+u+w)
  let M := (S.image (fun p => p.tagMark F)).card
  have hm : S.card^2 ≤ M*(N*𝓺^b) :=
    (matchesAt_cs S (fun p => p.tagMark F)).trans
      (Nat.mul_le_mul_left _ ((tag_collision h ht hv hw r hn).trans (Nat.mul_le_mul_left _ hl)))
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow,← pow_mul,mul_comm a 2]
  exact (Nat.mul_le_mul_right _ hm).trans (calc
    _ = M*𝓺^(2*a+b)*N := by rw [pow_add]; ring
    _ ≤ N*N := Nat.mul_le_mul_right _ hc
    _ = _ := (sq _).symm)

end OddGoldbach.Critical
end
end

/-! ## Rare -/
section
/- Adapted from Conjectures.Goldbach.FfsumOdd.DoubleExceptions in goldbach-proofs.
The two copies use a common selected divisor in addition to the common cofactor. -/
open OddCarrier
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace OddGoldbach.Critical
open Polynomial Finset
open Pick

variable [τ : TagChoice baseChar]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {u v w s r h j i a H U y n g : ℕ} {F I M : Poly} {S : Finset Duo}

/-- 双行的可用性，以第一分母作为单位种子的分母。 -/
def Duo.tagMissed (p : Duo) (F I : Poly) (D : ι → ℕ) (a h j H U u s : ℕ) : Prop :=
  p.A ∈ rare p.B (p.tagTarget F) I D a h j H U u s

/-- 固定分母时可直接选择同一套多项式代表。 -/
theorem Duo.tagLabel (p : Duo) (F : Poly) {B : Poly} (he : p.B = B) :
    (p.tagMark F).2.2 = seedLift B (rowSeed B (p.tagTarget F) p.A) := by
  subst B
  rfl

/-- 保留相同分解的条目恰有相同的第二分母。 -/
theorem splitTag_same {q k : Duo} (h : splitKey (k.tagMark F) = splitKey (q.tagMark F)) :
    k.B = q.B := by
  change (k.D,k.J) = (q.D,q.J) at h
  obtain ⟨hd,hj⟩ := Prod.mk.inj h
  rw [Duo.B,Duo.B,hd,hj]

variable (p : Panel D (v+u) (v+w) s r h j i H U y)
include p

/-- 对固定分母的每个分解，短缺的碰撞标签数很小。 -/
theorem tag_rare_split (hnarrow : v+w+32*U ≤ v+u+r) (hm : M.Monic) (hi : (M^𝓹).natDegree = i)
    (hs : ∀ q ∈ S, q.TagClean F v u w) (hr : ∀ q ∈ S, rough y q.B)
    (hg : ∀ q ∈ S, goodSupply q.B (M^𝓹) a s h r j H U)
    (hc : ∀ q ∈ S, q.tagMissed F (M^𝓹) D a h j H U (v+u) s)
    (x : Poly × Poly) :
    ((S.image fun q => q.tagMark F).filter fun z => splitKey z = x).card *
      𝓺^(14*U) ≤ 𝓺^(v+u) := by
  let W := (S.image fun q => q.tagMark F).filter fun z => splitKey z = x
  rcases W.eq_empty_or_nonempty with he|he
  · change W.card * _ ≤ _
    rw [he,card_empty,zero_mul]
    exact Nat.zero_le _
  obtain ⟨z,hz⟩ := he
  obtain ⟨hz,hzx⟩ := mem_filter.mp hz
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
  let T := S.image fun k => rowSeed q.B (k.tagTarget F) k.A
  let V := seedRare q.B (M^𝓹) T D a h j H U s
  apply le_trans _ (seed_rare_cost p hnarrow T (hs q hq).base (hr q hq) hm hi (hg q hq))
  apply Nat.mul_le_mul_right
  apply le_trans _ (card_image_le (s := V) (f := seedLift q.B))
  apply card_le_card_of_injOn (fun z => z.2.2)
  · intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    have he : k.B = q.B := splitTag_same (F := F) (hz'.trans hzx.symm)
    have hbad := hc k hk
    unfold Duo.tagMissed at hbad
    rw [he] at hbad
    have hkin : rowSeed q.B (k.tagTarget F) k.A ∈ T := mem_image_of_mem
      (fun k : Duo => rowSeed q.B (k.tagTarget F) k.A) hk
    have hkin' : rowSeed q.B (k.tagTarget F) k.A ∈ V := seed_rare_of_rare hkin hbad
    exact mem_image.mpr ⟨rowSeed q.B (k.tagTarget F) k.A,hkin',(k.tagLabel F he).symm⟩
  · intro z hz z' hz' he
    have h₀ := (mem_filter.mp hz).2.trans (mem_filter.mp hz').2.symm
    unfold splitKey at h₀
    obtain ⟨hd,hj⟩ := Prod.mk.inj h₀
    exact Prod.ext hd (Prod.ext hj he)

/-- 汇总所有分母的带序分解。 -/
theorem tag_rare_marks (hnarrow : v+w+32*U ≤ v+u+r) (hm : M.Monic) (hi : (M^𝓹).natDegree = i)
    (hs : ∀ q ∈ S, q.TagClean F v u w) (hr : ∀ q ∈ S, rough y q.B)
    (hg : ∀ q ∈ S, goodSupply q.B (M^𝓹) a s h r j H U)
    (hc : ∀ q ∈ S, q.tagMissed F (M^𝓹) D a h j H U (v+u) s) :
    (S.image fun q => q.tagMark F).card * 𝓺^(14*U) ≤ 𝓺^(2*v+u+w) := by
  let T := monics v ×ˢ monics w
  have hh : Set.MapsTo splitKey (S.image fun q => q.tagMark F) T := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨(mem_filter.mp (hs q hq).primeD).1,(hs q hq).long⟩
  rw [card_eq_sum_card_fiberwise hh,sum_mul]
  refine (sum_le_sum fun x _ => tag_rare_split p hnarrow hm hi hs hr hg hc x).trans_eq ?_
  rw [sum_const,smul_eq_mul,show T.card = 𝓺^(v+w) by simp only [T,card_product,card_monics,pow_add],
    ← pow_add]
  congr 1
  omega

/-- 在次指数因子预算内，除去全部异常行的代价。 -/
theorem tag_rare (hnarrow : v+w+32*U ≤ v+u+r) (hm : M.Monic) (hi : (M^𝓹).natDegree = i)
    (hs : ∀ q ∈ S, q.TagClean F v u w) (hr : ∀ q ∈ S, rough y q.B)
    (hg : ∀ q ∈ S, goodSupply q.B (M^𝓹) a s h r j H U)
    (ht : τ.len ≤ v) (hv : v ≤ u+τ.len) (hw : u ≤ w) (hn : 2*v+u+τ.len ≤ n)
    (hl : v+(u+τ.len)+divisorLoss g n ≤ 𝓺^(4*U)) :
    (S.filter fun q => q.tagMissed F (M^𝓹) D a h j H U (v+u) s).card *
      𝓺^(5*U) ≤ 𝓺^(2*v+u+w) := by
  refine tag_transfer (fun q hq => hs q (mem_filter.mp hq).1) ht hv hw hn ?_ hl
  rw [show 2*(5*U)+4*U = 14*U by omega]
  exact tag_rare_marks p hnarrow hm hi (fun q hq => hs q (mem_filter.mp hq).1)
    (fun q hq => hr q (mem_filter.mp hq).1)
    (fun q hq => hg q (mem_filter.mp hq).1) (fun _ hq => (mem_filter.mp hq).2)


end OddGoldbach.Critical
end
end

/-! ## Parameters -/
section
/- Adapted from Conjectures.Goldbach.FfsumOdd.DoubleExceptions in goldbach-proofs.
The two copies use a common selected divisor in addition to the common cofactor. -/
open OddCarrier
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace OddGoldbach.Critical
open Polynomial Finset
open Pick

variable [τ : TagChoice baseChar]

open OddGoldbach.Crt
variable {v u w h₁ h₂ z y : ℕ} {F P X Y Z x : Poly} {p : Duo}
/-- 一处禁类至多有三种标签。 -/
theorem Duo.TagValid.class_count (h : p.TagValid F X Y Z v u w h₁ h₂ z y)
    (hp : P ∈ primeSet y) : (p.tagTests z X Y Z P).ncard ≤ 3 := by
  let q : Trio := ⟨X,Y,Z,p.tag*p.J*p.M,p.A,p.B⟩
  have hq : q.ready y := ⟨h.outer,h.unit,h.unit_right⟩
  let r (x : AdjoinRoot P) := Classical.choose (AdjoinRoot.mk_surjective x)
  have hr (x : AdjoinRoot P) : AdjoinRoot.mk P (r x) = x :=
    Classical.choose_spec (AdjoinRoot.mk_surjective x)
  have he (x) (hx : x ∈ p.tagTests z X Y Z P) :
      q.localTest (fun l => l.natDegree ≤ z) P (r x) := by
    apply (tri_iff z X Y Z (p.tag*p.J*p.M) p.A p.B P (r x)).mp
    rw [hr]
    exact hx
  refine le_trans (Set.ncard_le_ncard_of_injOn (fun x => q.tag P (r x))
    (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_) (by simp)
  intro x hx x' hx' hh
  have hd := (AdjoinRoot.mk_eq_mk (f := P)).mpr
    (Trio.same_tag hq hp (he x hx) (he x' hx') hh)
  rwa [hr,hr] at hd

/-- 有生存点时，每个局部禁类都真小于完整剩余域。 -/
theorem Duo.TagValid.live_of_pass (h : p.TagValid F X Y Z v u w h₁ h₂ z y)
    (hz : z ≤ y)
    (hx : rough z (X+p.tag*p.J*p.M*x) ∧ rough y (Y-p.A*x) ∧ rough y (Z-p.B*x)) :
    TriLive y (p.tagTests z X Y Z) := by
  intro P hp
  refine ⟨h.class_count hp,?_⟩
  have hm := (mem_primeSet.mp hp).1
  let : Module.Finite (𝓚) (AdjoinRoot P) := hm.finite_adjoinRoot
  let : Finite (AdjoinRoot P) := Module.finite_of_finite (𝓚)
  have hn : AdjoinRoot.mk P x ∉ p.tagTests z X Y Z P :=
    (tri_survive hz X Y Z (p.tag*p.J*p.M) p.A p.B x).mpr hx P hp
  have he : p.tagTests z X Y Z P ≠ Set.univ := by
    intro he
    rw [he] at hn
    exact hn (Set.mem_univ _)
  exact (Set.ncard_lt_card he).trans_eq (rc hm)

/-- 全覆盖行的相关和恒等于零。 -/
theorem Duo.TagValid.dead (h : p.TagValid F X Y Z v u w h₁ h₂ z y)
    (hz : z ≤ y) (hd : ¬TriLive y (p.tagTests z X Y Z)) (m : ℕ) (f : Frequency) :
    tagRow p X Y Z m z y f = 0 := by
  unfold tagRow
  rw [sum_eq_zero,norm_zero]
  intro x _
  exact ite_eq_right (fun hx => hd (h.live_of_pass hz (x := x) hx))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 半长度一侧任意三侧筛的统一投影和消去条件。 -/
structure TagParameters (D : ι → ℕ) (v u w m h₁ h₂ z y : ℕ) where
  s : ℕ
  r : ℕ
  k : ℕ
  U : ℕ
  H : ℕ
  a : ℕ
  d : ℕ
  K : ℕ
  n : ℕ
  c : ℕ
  b : ℕ
  t : ℕ
  T : ℕ
  l : ℕ
  o : ℕ
  j : ℕ
  M : Poly
  ε : ℝ
  N : ℕ
  g : ℕ
  shape : DuoShape v u w m h₁ h₂ z y s r a d T b t c n K (3+4*(k+2)*y)
  narrow : v+w+32*U ≤ v+u+r
  panel : Panel D (v+u) (v+w) s r h₂ j (M^𝓹).natDegree H U z
  ctrl : Control m z s r T b t l
  order : τ.len ≤ v ∧ v ≤ u+τ.len
  lower : z ≤ y
  prime : y < s
  slots : ∀ i, y < D i
  room : 3+4*(k+2)*y ≤ m
  free : o ≤ m
  leading : j+(v+w)+o=h₂
  monic : M.Monic
  error : 0 ≤ ε
  cap : 2*v+u+τ.len ≤ N
  budget : v+(u+τ.len)+divisorLoss g N ≤ 𝓺^(4*U)
  supply : ∀ E, monicAt (v+w) E → Squarefree E → rough z E →
    goodSupply E (M^𝓹) a s h₂ r j H U
  bound : ∀ (E J C : Poly) (O : Tests), TriLive y O →
    deviation E J C (M^𝓹) a m o s D (triSift m y O) ≤
      (𝓺:ℝ)^m * triMass y O * (directions s D).card * ε

namespace TagParameters

variable {D : ι → ℕ} {v u w m h₁ h₂ z y : ℕ} {F : Poly} {X Y Z : Duo → Poly}
  {S : Finset Duo} (p : TagParameters D v u w m h₁ h₂ z y)

open SuperPolyChar2.Part52JointBinBound

/-- 使用投影倒数时的放大系数。 -/
def multiplier : ℝ := 16*(p.H:ℝ)/p.U

/-- 投影放大系数非负。 -/
theorem multiplier_nonneg : 0 ≤ p.multiplier := by unfold multiplier; positivity

/-- 以三侧局部生存率为单位的相对误差。 -/
def scale : ℝ := p.multiplier*(p.ε + rate 3 p.k)

/-- 相对误差非负。 -/
theorem scale_nonneg : 0 ≤ p.scale :=
  mul_nonneg p.multiplier_nonneg (add_nonneg p.error (tri_rate p.k).le)

/-- 双行上存在短缺投影的异常。 -/
def excluded (F : Poly) (q : Duo) :=
  q.tagMissed F (p.M^𝓹) D p.a h₂ p.j p.H p.U (v+u) p.s

/-- 在任意给定的有效双行上，短缺异常是指数小的。 -/
theorem count (h : ∀ q ∈ S, q.TagValid F (X q) (Y q) (Z q) v u w h₁ h₂ z y) :
    (S.filter (p.excluded F)).card*𝓺^(5*p.U) ≤ 𝓺^(2*v+u+w) :=
  tag_rare p.panel p.narrow p.monic rfl (fun q hq => (h q hq).clean) (fun q hq => (h q hq).base)
    (fun q hq => p.supply q.B (h q hq).clean.base (h q hq).square (h q hq).base)
    p.order.1 p.order.2 ((Nat.le_add_right _ _).trans p.shape.offset) p.cap p.budget

/-- 非异常行满足单行投影所需的厚度。 -/
theorem dense {q : Duo} {X Y Z : Poly}
    (hq : q.TagValid F X Y Z v u w h₁ h₂ z y) (he : ¬p.excluded F q) :
    thick q.B q.A Z (p.M^𝓹) p.a m p.o p.s D p.multiplier :=
  p.panel.thick hq.clean.base hq.base hq.clean.other hq.other hq.clean.pair
    ⟨p.monic.pow _,rfl⟩ hq.right p.shape.right p.free p.leading hq.clean.admissible hq.combined he

end TagParameters
namespace TagParameters

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
  {v u w m h₁ h₂ z y : ℕ} (p : TagParameters D v u w m h₁ h₂ z y)

/-- 在非异常行上，除生存率相对误差外的绝对误差。 -/
def leakage : ℝ :=
  p.multiplier * (duoOmitCost (v+w) p.s p.r h₂ m p.T p.t / (𝓺:ℝ)^p.b) +
    (keptModes m (p.M^𝓹) p.o).card * (p.multiplier*duoCellCost v w h₂ m y p.s p.b)

/-- 绝对误差非负。 -/
theorem leakage_nonneg : 0 ≤ p.leakage := add_nonneg (mul_nonneg p.multiplier_nonneg
    (div_nonneg (duoOmitCost_nonneg _ _ _ _ _ _ _) (by positivity))) (mul_nonneg
      (Nat.cast_nonneg _) (mul_nonneg p.multiplier_nonneg (duoCellCost_nonneg _ _ _ _ _ _ _)))

/-- 以原始方向总数为单位的遗漏界。 -/
theorem omitted {q : Duo} {F X Y Z : Poly} (h : q.TagValid F X Y Z v u w h₁ h₂ z y) :
    omission q.B q.A Z p.a m p.s D (duoTested q.B q.A Z p.a p.T p.b p.t p.s D) ≤
      (directions p.s D).card * ((𝓺:ℝ)^m*(duoOmitCost (v+w) p.s p.r h₂ m p.T p.t / (𝓺:ℝ)^p.b)) := by
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact duo_omitted p.panel p.ctrl h.clean.base h.right.2 q.A p.a

end TagParameters

end OddGoldbach.Critical
end
end

/-! ## Frames -/
section
/- Adapted from Conjectures.Goldbach.FfsumOdd.DoubleRows in goldbach-proofs.
The two copies use a common selected divisor in addition to the common cofactor. -/
open OddCarrier
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace OddGoldbach.Critical
open Polynomial Finset
open Pick

variable [τ : TagChoice baseChar]

section
def tagFrameRow (X Y Z : Duo → Poly) (i : DuoEntry) : Trio :=
  i.1.tagFrame (X i.1) (Y i.1) (Z i.1) i.2

variable {v u w h₁ h₂ z y m b : ℕ} {F : Poly} {X Y Z : Duo → Poly}
    {i j : DuoEntry} {S : Finset Duo} {L : Finset DuoEntry}

/-- 全部合法起点的组键均落在包围集合中。 -/
theorem tagLabel_mem (hp : i.1.TagValid F (X i.1) (Y i.1) (Z i.1) v u w h₁ h₂ z y)
    (hl : v+u+m ≤ h₁) (hx : i.2 ∈ vectors m) :
    rowLabel Y i ∈ labelBox v u h₁ :=
  mem_product.mpr ⟨(mem_filter.mp hp.clean.primeE).1,mem_product.mpr
    ⟨hp.clean.short,mem_monics.mpr (hp.frame_left hl hx)⟩⟩

/-- 固定组键、第二分母和其中的素因子，就能恢复整个起点。 -/
theorem tagLabel_unique (hi : i.1.TagValid F (X i.1) (Y i.1) (Z i.1) v u w h₁ h₂ z y)
    (hj : j.1.TagValid F (X j.1) (Y j.1) (Z j.1) v u w h₁ h₂ z y)
    (hl : rowLabel Y i = rowLabel Y j)
    (hb : i.1.B = j.1.B) (hd : i.1.D = j.1.D) : i = j := by
  obtain ⟨p,x⟩ := i
  obtain ⟨q,x'⟩ := j
  simp only [rowLabel,Prod.mk.injEq] at hl
  change p.D = q.D at hd
  change p.B = q.B at hb
  unfold Duo.B at hb
  rw [← hd] at hb
  obtain ⟨he,hm,hc⟩ := hl
  have hp := Duo.equal hd
    (mul_left_cancel₀ (mem_primes.mp hi.clean.primeD).1.ne_zero hb) he hm
  subst q
  exact Prod.ext rfl (mul_left_cancel₀ hi.clean.other.1.ne_zero (sub_right_inj.mp hc))

/-- 同组同分母的重数界，适用于任何起点子集。 -/
theorem tagLabel_repeat
    (hs : ∀ j ∈ L, j.1.TagValid F (X j.1) (Y j.1) (Z j.1) v u w h₁ h₂ z y)
    (hl : ∀ j ∈ L, rowLabel Y i = rowLabel Y j) (hi : i ∈ L) :
    (L.filter fun j => (tagFrameRow X Y Z i).b₂ = (tagFrameRow X Y Z j).b₂).card ≤ v+w := by
  have h := (hs i hi).clean.base
  refine le_trans ?_ ((factors_card h.1.ne_zero).trans h.2.le)
  apply card_le_card_of_injOn (fun j => j.1.D)
  · intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    change i.1.B = j.1.B at he
    obtain ⟨hm,hir,_⟩ := mem_primes.mp (hs j hj).clean.primeD
    exact (mem_factors h.1.ne_zero).mpr ⟨hm,hir,by rw [he]; exact dvd_mul_right _ _⟩
  · intro j hj k hk he
    obtain ⟨hj,hb⟩ := mem_filter.mp hj
    obtain ⟨hk,hb'⟩ := mem_filter.mp hk
    exact tagLabel_unique (hs j hj) (hs k hk) ((hl j hj).symm.trans (hl k hk))
      (hb.symm.trans hb') he


end
section
variable {v u w h₁ h₂ z y m b s c d k T t L n : ℕ} {F R : Poly}
    {X Y Z : Duo → Poly} {H : Poly → Finset DuoEntry} {q : DuoEntry → Trio}
    {U : Poly → DuoEntry → ℂ} {f : Poly → DuoEntry → Frequency}
    {W : Finset Poly → ℝ} {A : Poly → Prop} {S : Finset DuoEntry}

/-- 方向与分组的两层柯西不等式。 -/
theorem grouped_tag (hh : TriSize y s c d k T b t L)
    (hv : ∀ i ∈ S, i.1.TagValid F (X i.1) (Y i.1) (Z i.1) v u w h₁ h₂ z y)
    (hm : ∀ i ∈ S, rowLabel Y i ∈ labelBox v u h₁)
    (hu : h₁ ≤ v+u+m+1) (hb : u+b ≤ w) (hN : (S.card:ℝ) ≤ (𝓺:ℝ)^(m+2*v+u+w))
    (hs : ∀ i ∈ S, (tagFrameRow X Y Z i).Start y t n)
    (h : ∀ P ∈ primes s, H P ⊆ S)
    (hp : ∀ P ∈ primes s, ∀ i ∈ H P, (tagFrameRow X Y Z i).Chosen P R c d k T b t L)
    (hD : ∀ P ∈ primes s, rough y P) (hR : rough y R)
    (hw : ∀ I, |W I| ≤ 1) (A : Poly → Prop)
    (hU : ∀ P ∈ primes s, ∀ i ∈ H P, ‖U P i‖ ≤ 1) (f : Poly → DuoEntry → Frequency) :
    ∑ P ∈ primes s, ‖∑ i ∈ H P, ∑ z ∈ vectors c,
      duoCell (tagFrameRow X Y Z) Y P R y L W A (U P) (f P) i z‖ ≤
      ((primes s).card*(𝓺:ℝ)^c)*(𝓺:ℝ)^(m+2*v+u+w)*duoRate y s n b (v+w) := by
  apply (split_duo_cells (fun P hP i hi => hm i (h P hP hi))
    (tagFrameRow X Y Z) R c y L W A U f).trans
  apply weighted_groups (ν := v+w) (M := fun g => (rowGroup Y S g).card)
    _ _ (by positivity) (triCost_nonneg _) (by positivity) (triLoss_nonneg _ _ _)
    ((total_groups hm).trans_le hN) (labelBox_saving hu hb)
  intro g hg
  apply tri_group hh (S := rowGroup Y S g) _ _ _ _ hD hR hw A _ f
    (W := sharedSign g R) (fun P _ z _ => sharedSign_le g R P z)
  · intro P hP i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h P hP hi,he⟩
  · exact fun i hi => hs i (mem_filter.mp hi).1
  · intro i hi
    exact tagLabel_repeat (fun j hj => hv j (mem_filter.mp hj).1)
      (fun j hj => (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) hi
  · exact fun P hP i hi => hp P hP i (mem_filter.mp hi).1
  · exact fun P hP i hi => hU P hP i (mem_filter.mp hi).1


end
section
variable {p : Duo} {v u w m h₁ h₂ z y s r a d T b t c n K L : ℕ}
  {F X Y Z x P R : Poly} (g : DuoShape v u w m h₁ h₂ z y s r a d T b t c n K L)

include g

/-- 起点不含大平方因子时满足分组前提。 -/
theorem DuoShape.tag_start (h : p.TagValid F X Y Z v u w h₁ h₂ z y)
    (hx : x ∈ vectors m) (he : NoDouble (Z-p.B*x) t) :
    (p.tagFrame X Y Z x).Start y t (v+w+h₂) :=
  ⟨h.ready x,h.clean.base.1,h.square,rough_mono h.base g.small,he,
    h.clean.base.2.trans_le (Nat.le_add_right _ _),
    (h.frame_right g.right hx).2.trans_le (Nat.le_add_left _ _)⟩

/-- 合格的加强选取给出行对消去所需的全部方向性条件。 -/
theorem DuoShape.tag_chosen (h : p.TagValid F X Y Z v u w h₁ h₂ z y)
    (hx : x ∈ vectors m) (q : Step P R s r y)
    (he : duoEligible p.B p.A P R a T b t (Z-p.B*x)) :
    (p.tagFrame X Y Z x).Chosen P R c a K T b t L := by
  have hc := h.frame_right g.right hx
  have hk := g.critical h.clean.base hc q.prime q.mult
  have hB := monicAt_mul h.clean.base q.prime
  refine ⟨?_,he.2.2,g.volume.trans_eq hk.2.symm⟩
  apply selected_line hB.1 q.mult.1 hc.1
    (squarefree_mul_iff.mpr ⟨(IsCoprime.mul_right_iff.mp he.1.1).1.symm.isRelPrime,h.square,q.sp⟩)
    q.sr ((IsCoprime.mul_right_iff.mp he.1.2.1).1.symm.mul_left q.unit)
    (IsCoprime.mul_right_iff.mp he.2.1.symm).2 rfl hk.1.ne_zero he.1.2.2.1
    he.1.2.2.2 (hk.2.trans_le g.budget)
  rw [natDegree_mul hB.1.ne_zero (pow_ne_zero _ q.mult.1.ne_zero),natDegree_pow,
    hB.2,q.mult.2,hc.2]
  have hh := g.right
  have hm := g.step
  omega

/-- 起点大平方因子在整条行上的损失。 -/
theorem DuoShape.tag_drop_start (h : p.TagValid F X Y Z v u w h₁ h₂ z y) :
    (𝓺:ℝ)^b * ((vectors m).filter fun x => ¬NoDouble (Z-p.B*x) t).card ≤
      (𝓺:ℝ)^m * ((2*(v+w)+h₂+m+1 : ℕ):ℝ) := by
  have hb : b ≤ t :=
    (Nat.le_mul_of_pos_right b (by positivity : 0 < 2^(K+K+2))).trans g.trial.saving
  have hh := start_count h.clean.base.1.ne_zero h.unit_right g.starts
  rw [h.clean.base.2,h.right.2] at hh
  exact real_count ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right order_pos hb)).trans hh)


end
section
variable {v u w h₁ h₂ z y s r m c a d n K T b t L : ℕ} {F P R : Poly}
    {X Y Z : Duo → Poly} {S : Finset Duo} {W : Finset Poly → ℝ}
    {A : Poly → Prop} {U : DuoEntry → ℂ} {q : DuoEntry → Trio} {i : DuoEntry}

variable (g : DuoShape v u w m h₁ h₂ z y s r a d T b t c n K L)
    (h : ∀ p ∈ S, p.TagValid F (X p) (Y p) (Z p) v u w h₁ h₂ z y)
include g h

/-- 在全部起点中统计需要排除的样本，统一保留指数节省。 -/
theorem DuoShape.tag_bad_starts :
    (((S ×ˢ vectors m).filter fun i => ¬startSimple Z t i).card:ℝ) ≤
      (𝓺:ℝ)^(m+2*v+u+w)*startLoss v w h₂ m b := by
  have hc : (S.card:ℝ) ≤ (𝓺:ℝ)^(2*v+u+w) := by
    exact_mod_cast duo_card (fun p hp => (h p hp).clean.toClean)
  have hc' : (S.card:ℝ)*(𝓺:ℝ)^m ≤ (𝓺:ℝ)^(m+2*v+u+w) := by
    rw [show m+2*v+u+w = 2*v+u+w+m by omega,pow_add]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  rw [startLoss,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm,
    ← sum_boole,sum_product,mul_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (2*(v+w)+h₂+m+1)))
  rw [mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  change (𝓺:ℝ)^b * (∑ x ∈ vectors m, if ¬NoDouble (Z p-p.B*x) t then (1:ℝ) else 0) ≤ _
  rw [sum_boole]
  exact g.tag_drop_start (h p hp)

/-- 即使再按方向筛选，需删除的起点的总质量仍由母集合控制。 -/
theorem DuoShape.tag_charge (q : Step P R s r y) (hw : ∀ I, |W I| ≤ 1)
    (hU : ∀ i, ‖U i‖ ≤ 1) (A : Poly → Prop) (f : DuoEntry → Frequency) :
    ‖∑ i ∈ (duoKept S m Z R a T b t P).filter (fun i => ¬startSimple Z t i),
      ∑ x ∈ vectors c, duoCell (tagFrameRow X Y Z) Y P R y L W A U f i x‖ ≤
      (𝓺:ℝ)^(m+2*v+u+w)*startLoss v w h₂ m b * ((𝓺:ℝ)^c*(1+triCost y)) := by
  have ht := triCost_nonneg y
  refine (norm_sum_le _ _).trans ?_
  have hc := g.tag_bad_starts h
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  have hsub : duoKept S m Z R a T b t P ⊆ S ×ˢ vectors m := filter_subset _ _
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter (fun i => ¬startSimple Z t i) hsub)
    (fun _ _ _ => by positivity))
  refine sum_le_sum fun i hi => ?_
  have hp := (mem_product.mp (mem_filter.mp (mem_filter.mp hi).1).1).1
  exact duoCell_absolute (i := i) (q := tagFrameRow X Y Z) (U := U) ((Nat.le_add_left _ _).trans g.trial.cost) g.trial.positive
    ((h i.1 hp).ready i.2) q.rp q.rr hw (hU i) Y A f


end
section
variable {v u w h₁ h₂ z y s r m c a d n K T b t L : ℕ} {F R : Poly}
    {X Y Z : Duo → Poly} {S : Finset Duo} {W : Finset Poly → ℝ}
    {U : Poly → DuoEntry → ℂ}

variable (g : DuoShape v u w m h₁ h₂ z y s r a d T b t c n K L)
    (h : ∀ p ∈ S, p.TagValid F (X p) (Y p) (Z p) v u w h₁ h₂ z y)
include g h

omit g in
/-- 全部起点的包围体积。 -/
theorem tag_population (m : ℕ) :
    ((S ×ˢ vectors m).card:ℝ) ≤ (𝓺:ℝ)^(m+2*v+u+w) := by
  rw [card_product,card_vectors,mul_comm]
  exact_mod_cast (Nat.mul_le_mul_left (𝓺^m) (duo_card (fun p hp => (h p hp).clean.toClean))).trans_eq
    (by rw [← pow_add]; congr 1; omega : 𝓺^m*𝓺^(2*v+u+w) = 𝓺^(m+2*v+u+w))

/-- 固定 R 后，对全部方向和起点的相位加权总和给出估计。 -/
theorem DuoShape.tag_cells (q : ∀ P ∈ primes s, Step P R s r y) (hr : rough y R)
    (hw : ∀ I, |W I| ≤ 1) (A : Poly → Prop)
    (hU : ∀ P i, ‖U P i‖ ≤ 1) (f : Poly → DuoEntry → Frequency) :
    ∑ P ∈ primes s, ‖∑ i ∈ duoKept S m Z R a T b t P, ∑ x ∈ vectors c,
      duoCell (tagFrameRow X Y Z) Y P R y L W A (U P) (f P) i x‖ ≤
      ((primes s).card*(𝓺:ℝ)^c)*(𝓺:ℝ)^(m+2*v+u+w)*duoCellCost v w h₂ m y s b := by
  let S₀ := (S ×ˢ vectors m).filter (startSimple Z t)
  let H (P : Poly) := (duoKept S m Z R a T b t P).filter (startSimple Z t)
  let G (P : Poly) (i : DuoEntry) :=
    ∑ x ∈ vectors c, duoCell (tagFrameRow X Y Z) Y P R y L W A (U P) (f P) i x
  have h₀ (i) (hi : i ∈ S₀) := mem_product.mp (mem_filter.mp hi).1
  have hvalid (i) (hi : i ∈ S₀) := h i.1 (h₀ i hi).1
  have hm (i) (hi : i ∈ S₀) := tagLabel_mem (hvalid i hi) g.lower (h₀ i hi).2
  have hn : (S₀.card:ℝ) ≤ (𝓺:ℝ)^(m+2*v+u+w) :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans (tag_population h m)
  have hf (P) (_hp : P ∈ primes s) : H P ⊆ S₀ :=
    filter_subset_filter _ (filter_subset _ _)
  have ht (P) (hp : P ∈ primes s) (i) (hi : i ∈ H P) :
      (tagFrameRow X Y Z i).Chosen P R c a K T b t L := by
    have hh := hf P hp hi
    exact g.tag_chosen (hvalid i hh) (h₀ i hh).2 (q P hp) (mem_filter.mp (mem_filter.mp hi).1).2
  have hh := grouped_tag g.trial hvalid hm g.upper g.offset hn
    (fun i hi => g.tag_start (hvalid i hi) (h₀ i hi).2 (mem_filter.mp hi).2)
    hf ht (fun P hp => (q P hp).rp) hr hw A (fun P _ i _ => hU P i) f
  let V := (𝓺:ℝ)^(m+2*v+u+w)*startLoss v w h₂ m b * ((𝓺:ℝ)^c*(1+triCost y))
  calc
    _ ≤ ∑ P ∈ primes s, (‖∑ i ∈ H P, G P i‖ + V) := by
      refine sum_le_sum fun P hp => ?_
      change ‖∑ i ∈ duoKept S m Z R a T b t P, G P i‖ ≤ _
      rw [← sum_filter_add_sum_filter_not _ (startSimple Z t)]
      exact (norm_add_le _ _).trans (add_le_add le_rfl
        (g.tag_charge h (q P hp) hw (hU P) A (f P)))
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      exact (add_le_add hh le_rfl).trans_eq (by unfold V duoCellCost; ring)


end

end OddGoldbach.Critical
end
end

/-! ## Assemble -/
section
/- Adapted from Conjectures.Goldbach.FfsumOdd.SliceEstimates in goldbach-proofs.
The two copies use a common selected divisor in addition to the common cofactor. -/
open OddCarrier
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace OddGoldbach.Critical
open Polynomial Finset
open Pick

variable [τ : TagChoice baseChar]

open SuperPolyChar2.Part52JointBinBound
section
/-- 双行上的三侧截断筛权。 -/
def tagSoft (p : Duo) (X Y Z : Poly) (z y L : ℕ) (w : Finset Poly → ℝ) (x : Poly) :=
  triWeight y L w (fun P => P.natDegree ≤ z) (X+p.tag*p.J*p.M*x) (Y-p.A*x) (Z-p.B*x)

/-- 将方向权、截断筛与两个符号相乘。 -/
def tagTerm (p : Duo) (X Y Z : Poly) (z y L : ℕ) (w : Finset Poly → ℝ)
    (G : Poly → ℂ) (x : Poly) : ℂ :=
  G x * (tagSoft p X Y Z z y L w x:ℂ) * duoSign p Y Z x

/-- 平移恒等式逐点形式。 -/
theorem tag_move (p : Duo) (X Y Z : Duo → Poly) (P R x l : Poly)
    (z y L a T b t : ℕ) (w : Finset Poly → ℝ) (U : Duo → ℂ) (f : Duo → Frequency) :
    U p * (tagTerm p (X p) (Y p) (Z p) z y L w (duoGate p (Z p) P R a T b t)
      (x+P*R^(𝓹-1)*l^𝓹) * phase (f p) (x+P*R^(𝓹-1)*l^𝓹)) =
      if duoEligible p.B p.A P R a T b t (Z p-p.B*x) then
        duoCell (tagFrameRow X Y Z) Y P R y L w (fun Q => Q.natDegree ≤ z)
          (duoModulate U f) (fun i => pull P R (f i.1)) (p,x) l else 0 := by
  have hx : X p+p.tag*p.J*p.M*(x+P*R^(𝓹-1)*l^𝓹) =
      X p+p.tag*p.J*p.M*x+p.tag*p.J*p.M*(P*R^(𝓹-1)*l^𝓹) := by ring
  have hy : Y p-p.A*(x+P*R^(𝓹-1)*l^𝓹) = Y p-p.A*x-p.A*P*R^(𝓹-1)*l^𝓹 := by ring
  have hz : Z p-p.B*(x+P*R^(𝓹-1)*l^𝓹) = Z p-p.B*x-p.B*P*R^(𝓹-1)*l^𝓹 := by ring
  simp only [tagTerm,tagSoft,duoSign,duoGate,duoCell,sharedSign,rowLabel,tagFrameRow,
    Duo.tagFrame,Trio.signed,Trio.weight,duoModulate,hx,hy,hz,duoEligible_shift,
    phase_add,pull_phase,Complex.ofReal_mul]
  rw [← show p.A = p.E*p.M from rfl]
  rw [show p.A*(P*R^(𝓹-1)*l^𝓹) = p.A*P*R^(𝓹-1)*l^𝓹 by ring,
    show p.B*(P*R^(𝓹-1)*l^𝓹) = p.B*P*R^(𝓹-1)*l^𝓹 by ring]
  split <;> ring

/-- 对原窗口取全和后，可无损插入平移平均。 -/
theorem tag_translate {P R : Poly} {s r c m y : ℕ} (q : Step P R s r y)
    (hm : s+(𝓹-1)*r+𝓹*c ≤ m+(𝓹-1)) (S : Finset Duo) (X Y Z : Duo → Poly)
    (z L a T b t : ℕ) (w : Finset Poly → ℝ) (U : Duo → ℂ) (f : Duo → Frequency) :
    ∑ i ∈ duoKept S m Z R a T b t P, ∑ l ∈ vectors c,
      duoCell (tagFrameRow X Y Z) Y P R y L w (fun Q => Q.natDegree ≤ z)
        (duoModulate U f) (fun i => pull P R (f i.1)) i l =
      (𝓺:ℂ)^c * ∑ p ∈ S, U p *
        correlation m (tagTerm p (X p) (Y p) (Z p) z y L w
          (duoGate p (Z p) P R a T b t)) (f p) := by
  rw [sum_comm,show (𝓺:ℂ)^c = ((vectors c).card:ℂ) by rw [card_vectors,Nat.cast_pow],
    ← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun l hl => ?_
  rw [duoKept,sum_filter,sum_product]
  refine sum_congr rfl fun p _ => ?_
  have ht := step_mem q.prime q.mult hm hl
  unfold correlation
  rw [← sum_shift ht (fun x => tagTerm p (X p) (Y p) (Z p) z y L w
    (duoGate p (Z p) P R a T b t) x * phase (f p) x),mul_sum]
  exact sum_congr rfl fun x _ => (tag_move p X Y Z P R x l z y L a T b t w U f).symm


end
section
variable {v u w h₁ h₂ z y s r m c a d n K T b t L : ℕ} {F R : Poly}
    {X Y Z : Duo → Poly} {S : Finset Duo} {W : Finset Poly → ℝ}

/-- 固定附加乘数 R 的绝对值总和界。 -/
theorem DuoShape.tag_on_mult (g : DuoShape v u w m h₁ h₂ z y s r a d T b t c n K L)
    (h : ∀ p ∈ S, p.TagValid F (X p) (Y p) (Z p) v u w h₁ h₂ z y)
    (q : ∀ P ∈ primes s, Step P R s r y) (hr : rough y R)
    (hw : ∀ I, |W I| ≤ 1) (f : Duo → Frequency) :
    ∑ P ∈ primes s, ∑ p ∈ S, ‖correlation m
      (tagTerm p (X p) (Y p) (Z p) z y L W (duoGate p (Z p) P R a T b t)) (f p)‖ ≤
      (primes s).card * ((𝓺:ℝ)^(m+2*v+u+w)*duoCellCost v w h₂ m y s b) := by
  let G (P : Poly) (p : Duo) := correlation m
    (tagTerm p (X p) (Y p) (Z p) z y L W (duoGate p (Z p) P R a T b t)) (f p)
  let U (P : Poly) (p : Duo) := turn (G P p)
  have hU (P i) : ‖duoModulate (U P) f i‖ ≤ 1 := by
    rw [duoModulate,norm_mul,phase_norm,mul_one]
    exact turn_norm _
  have hh := g.tag_cells h q hr hw (fun Q => Q.natDegree ≤ z) hU
    (fun P i => pull P R (f i.1))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (𝓺:ℝ)^c)
  rw [mul_sum]
  apply le_trans _ (hh.trans_eq (by ring))
  refine sum_le_sum fun P hp => ?_
  rw [tag_translate (q P hp) g.step S X Y Z z L a T b t W (U P) f,norm_mul,norm_pow,
    Complex.norm_natCast]
  change (𝓺:ℝ)^c * ∑ p ∈ S, ‖G P p‖ ≤ _
  rw [turn_sum]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ} {j i H U : ℕ}

/-- 乘加强方向总质量的双行截断相关函数。 -/
def tagSelected (p : Duo) (X Y Z : Poly) (z y L a T b t s : ℕ) (D : ι → ℕ)
    (W : Finset Poly → ℝ) :=
  tagTerm p X Y Z z y L W (duoTested p.B p.A Z a T b t s D)

/-- 将加强选取的相关拆成单方向相关。 -/
theorem tag_corr_sum (p : Duo) (X Y Z : Poly) (z y L a T b t s m : ℕ)
    (D : ι → ℕ) (W : Finset Poly → ℝ) (f : Frequency) :
    correlation m (tagSelected p X Y Z z y L a T b t s D W) f =
      ∑ l ∈ directions s D, correlation m
        (tagTerm p X Y Z z y L W (duoGate p Z l.1 (slotProduct l.2) a T b t)) f := by
  simp only [correlation,tagSelected,tagTerm,duoTested,sum_mul]
  rw [sum_comm]
  rfl

/-- 在全部辅助素槽上平均的双行加强选取消去。 -/
theorem DuoShape.tag_direction_bound (g : DuoShape v u w m h₁ h₂ z y s r a d T b t c n K L)
    (q : Panel D (v+u) (v+w) s r h₂ j i H U z)
    (h : ∀ p ∈ S, p.TagValid F (X p) (Y p) (Z p) v u w h₁ h₂ z y)
    (hy : y < s) (hD : ∀ i, y < D i) (hw : ∀ I, |W I| ≤ 1) (f : Duo → Frequency) :
    ∑ p ∈ S, ‖correlation m (tagSelected p (X p) (Y p) (Z p) z y L a T b t s D W) (f p)‖ ≤
      (directions s D).card * ((𝓺:ℝ)^(m+2*v+u+w)*duoCellCost v w h₂ m y s b) := by
  simp_rw [tag_corr_sum]
  refine le_trans (sum_le_sum fun _ _ => norm_sum_le _ _) ?_
  rw [sum_comm,directions,sum_product,sum_comm,card_product,Nat.cast_mul,
    mul_comm ((primes s).card:ℝ),mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun l hl => g.tag_on_mult h ?_ (slot_rough hD hl) hw f
  intro P hp
  obtain ⟨hm,hi,hd⟩ := mem_primes.mp hp
  obtain ⟨hl₁,hl₂⟩ := slot_degree hl
  exact ⟨⟨hm,hd⟩,⟨hl₁,hl₂.trans q.length⟩,hi.squarefree,disjoint_square q.distinct hl univ,
    (q.prime_coprime hp hl).symm,prime_rough hp hy,slot_rough hD hl⟩


end
section
/-- 原始三侧粗糙指示。 -/
def tagPass (q : Duo) (X Y Z : Poly) (z y : ℕ) (x : Poly) : ℂ :=
  if rough z (X+q.tag*q.J*q.M*x) ∧ rough y (Y-q.A*x) ∧ rough y (Z-q.B*x) then 1 else 0

/-- 原始相关的等价写法。 -/
theorem tagRow_eq (q : Duo) (X Y Z : Poly) (m z y : ℕ) (f : Frequency) :
    tagRow q X Y Z m z y f =
      ‖correlation m (fun x => tagPass q X Y Z z y x*duoSign q Y Z x) f‖ := by
  unfold tagRow correlation
  apply congrArg (fun z : ℂ => ‖z‖)
  refine sum_congr rfl fun x _ => ?_
  simp only [Duo.tagFrame,tagPass,duoSign]
  by_cases hp : rough z (X+q.tag*q.J*q.M*x) ∧ rough y (Y-q.A*x) ∧ rough y (Z-q.B*x) <;>
    simp [hp]

/-- 原始三侧相关的平凡界。 -/
theorem tagRow_le (q : Duo) (X Y Z : Poly) (m z y : ℕ) (f : Frequency) :
    tagRow q X Y Z m z y f ≤ (𝓺:ℝ)^m := by
  rw [tagRow_eq]
  unfold correlation
  have he : (𝓺:ℝ)^m = ∑ _ ∈ vectors m, (1:ℝ) := by simp [card_vectors]
  refine (norm_sum_le _ _).trans ?_
  rw [he]
  refine sum_le_sum fun x _ => ?_
  rw [norm_mul,phase_norm,mul_one,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (duoSign_bound _ _ _ _)
  unfold tagPass
  split <;> simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
  {m z y k a T b t s n : ℕ} {X Y Z I : Poly} {q : Duo} {L R : ℝ}

/-- 在展开倒数之前，估计原始相关与加强选取相关的差。 -/
theorem tag_insert (ht : thick q.B q.A Z I a m n s D L) (hl : 0 ≤ L)
    (hy : 1 ≤ y) (hz : z ≤ y) (hm : 3+4*(k+2)*y ≤ m)
    (hu : TriLive y (q.tagTests z X Y Z)) (T b t : ℕ) :
    (∑ x ∈ vectors m, ‖((directions s D).card:ℂ)*(tagPass q X Y Z z y x*duoSign q Y Z x) -
      restore q.B q.A Z I a m n s D x *
        tagSelected q X Y Z z y (3+4*(k+2)*y) a T b t s D (Trunc.coeff y k) x‖) ≤
      L*(deviation q.B q.A Z I a m n s D (triSift m y (q.tagTests z X Y Z)) +
        omission q.B q.A Z a m s D (duoTested q.B q.A Z a T b t s D) +
        (directions s D).card*((𝓺:ℝ)^m*triMass y (q.tagTests z X Y Z)*rate 3 k)) := by
  have hh := tri_error (A := X) (C := Y) (C' := Z) (U := q.tag*q.J*q.M) (B' := q.A) (B := q.B) hy hz hm hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))) hl)
  rw [deviation,triSift,sum_filter,omission,mul_sum (s := vectors m) (a := ((directions s D).card:ℝ)),
    ← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨h₁,h₂⟩ := restore_eval ht hl hx
  rw [← Complex.ofReal_natCast] at h₂
  have he := insertion (w := tagSoft q X Y Z z y (3+4*(k+2)*y) (Trunc.coeff y k) x)
    (duoSign_bound q Y Z x) (duoTested_bound q.B q.A Z a T b t s D x) h₁ hl h₂
    (hit q.B q.A Z a s D x)
    (rough z (X+q.tag*q.J*q.M*x) ∧ rough y (Y-q.A*x) ∧ rough y (Z-q.B*x))
  rw [Duo.tagTests,tri_survive hz,← Complex.ofReal_natCast]
  by_cases hp : rough z (X+q.tag*q.J*q.M*x) ∧ rough y (Y-q.A*x) ∧ rough y (Z-q.B*x) <;>
    simpa only [tagPass,tagSelected,tagTerm,tagSoft,hp,ite_true,ite_false] using he

/-- 以任意相位下的加强相关界为输入，撤去投影分母。 -/
theorem tag_transfer_row (ht : thick q.B q.A Z I a m n s D L) (hl : 0 ≤ L)
    (hn : n ≤ m) (hy : 1 ≤ y) (hz : z ≤ y) (hm : 3+4*(k+2)*y ≤ m)
    (hu : TriLive y (q.tagTests z X Y Z))
    (hR : ∀ f, ‖correlation m (tagSelected q X Y Z z y (3+4*(k+2)*y)
      a T b t s D (Trunc.coeff y k)) f‖ ≤ R) (f : Frequency) :
    (directions s D).card * tagRow q X Y Z m z y f ≤
      L*(deviation q.B q.A Z I a m n s D (triSift m y (q.tagTests z X Y Z)) +
        omission q.B q.A Z a m s D (duoTested q.B q.A Z a T b t s D) +
        (directions s D).card*((𝓺:ℝ)^m*triMass y (q.tagTests z X Y Z)*rate 3 k)) +
      (keptModes m I n).card*(L*R) := by
  have he := tag_insert ht hl hy hz hm hu T b t
  simp_rw [← Complex.ofReal_natCast (directions s D).card] at he
  rw [tagRow_eq]
  exact band_transfer hn (restore_periodic _ _ _ _ _ _ _ _ _)
    (fun _ hx => (restore_eval ht hl hx).1) hl (Nat.cast_nonneg _) _ he hR f


end
section
open Pick SuperPolyChar2.Part52JointBinBound

namespace TagParameters

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
  {v u w m h₁ h₂ z y : ℕ} {F : Poly} {S : Finset Duo}
  {X Y Z : Duo → Poly} (p : TagParameters D v u w m h₁ h₂ z y)

/-- 选入加强测试的行函数。 -/
def active (q : Duo) (X Y Z : Poly) :=
  tagSelected q X Y Z z y (3+4*(p.k+2)*y) p.a p.T p.b p.t p.s D (Trunc.coeff y p.k)

/-- 整行归一化的遗漏上界。 -/
def rowLeak : ℝ := duoOmitCost (v+w) p.s p.r h₂ m p.T p.t / (𝓺:ℝ)^p.b

/-- 整行遗漏上界非负。 -/
theorem rowLeak_nonneg : 0 ≤ p.rowLeak :=
  div_nonneg (duoOmitCost_nonneg _ _ _ _ _ _ _) (by positivity)

/-- 收束单行误差，允许禁类全覆盖。 -/
theorem one {q : Duo} {X Y Z : Poly} {R : ℝ} (hq : q.TagValid F X Y Z v u w h₁ h₂ z y)
    (he : ¬p.excluded F q) (hR : ∀ g, ‖correlation m (p.active q X Y Z) g‖ ≤ R) (f : Frequency) :
    (directions p.s D).card * tagRow q X Y Z m z y f ≤
      p.multiplier*((𝓺:ℝ)^m*triMass y (q.tagTests z X Y Z)*(directions p.s D).card*p.ε +
        (directions p.s D).card*((𝓺:ℝ)^m*p.rowLeak) +
        (directions p.s D).card*((𝓺:ℝ)^m*triMass y (q.tagTests z X Y Z)*rate 3 p.k)) +
      (keptModes m (p.M^𝓹) p.o).card*(p.multiplier*R) := by
  by_cases hlive : TriLive y (q.tagTests z X Y Z)
  · have hh := tag_transfer_row (T := p.T) (b := p.b) (t := p.t)
      (p.dense hq he) p.multiplier_nonneg p.free p.shape.trial.positive p.lower p.room hlive hR f
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (p.bound _ _ _ _ hlive) (p.omitted hq)) le_rfl)
      p.multiplier_nonneg) le_rfl)
  rw [hq.dead p.lower hlive,mul_zero]
  have h₀ := (norm_nonneg _).trans (hR f)
  have hu₁ := p.multiplier_nonneg
  have hu₂ := p.rowLeak_nonneg
  have h₃ := p.error
  have h₄ := triMass_nonneg y (q.tagTests z X Y Z)
  have h₅ := tri_rate p.k
  positivity

/-- 任何没有短缺异常的行集合满足生存率相对估计。 -/
theorem retained (h : ∀ q ∈ S, q.TagValid F (X q) (Y q) (Z q) v u w h₁ h₂ z y)
    (he : ∀ q ∈ S, ¬p.excluded F q) (f : Duo → Frequency) :
    ∑ q ∈ S, tagRow q (X q) (Y q) (Z q) m z y (f q) ≤
      (𝓺:ℝ)^m * (∑ q ∈ S, triMass y (q.tagTests z (X q) (Y q) (Z q))) * p.scale +
        (𝓺:ℝ)^(m+2*v+u+w)*p.leakage := by
  choose ξ hξ using fun q => maximize m (p.active q (X q) (Y q) (Z q))
  have hc : (S.card:ℝ) ≤ (𝓺:ℝ)^(2*v+u+w) := by
    exact_mod_cast duo_card (fun q hq => (h q hq).clean.toClean)
  have hh := p.shape.tag_direction_bound p.panel h p.prime p.slots (Trunc.abs_coeff y p.k) ξ
  rw [show m+2*v+u+w=m+(2*v+u+w) by omega,pow_add] at hh ⊢
  exact duo_collect (ε := p.ε) (ρ := rate 3 p.k) (p := (𝓺:ℝ)^m)
    (R := duoCellCost v w h₂ m y p.s p.b) p.panel.pos (by positivity) p.multiplier_nonneg p.rowLeak_nonneg
    (Nat.cast_nonneg (keptModes m (p.M^𝓹) p.o).card) hc
    (fun q => tagRow q (X q) (Y q) (Z q) m z y (f q))
    (fun q => triMass y (q.tagTests z (X q) (Y q) (Z q)))
    (fun q => ‖correlation m (p.active q (X q) (Y q) (Z q)) (ξ q)‖)
    (fun q hq => p.one (h q hq) (he q hq) (hξ q) (f q)) hh

end TagParameters
namespace TagParameters

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
  {v u w m h₁ h₂ z y : ℕ} {F : Poly} {S : Finset Duo}
  {X Y Z : Duo → Poly} {η τ : ℝ} (p : TagParameters D v u w m h₁ h₂ z y)

/-- 异常行的平凡贡献。 -/
theorem discarded (h : ∀ q ∈ S, q.TagValid F (X q) (Y q) (Z q) v u w h₁ h₂ z y)
    (f : Duo → Frequency) :
    ∑ q ∈ S.filter (p.excluded F), tagRow q (X q) (Y q) (Z q) m z y (f q) ≤
      (𝓺:ℝ)^(m+2*v+u+w)*(1/(𝓺:ℝ)^(5*p.U)) := by
  refine (sum_le_sum fun q _ => tagRow_le q (X q) (Y q) (Z q) m z y (f q)).trans ?_
  have hc : ((S.filter (p.excluded F)).card:ℝ)*(𝓺:ℝ)^(5*p.U) ≤ (𝓺:ℝ)^(2*v+u+w) := by
    exact_mod_cast p.count h
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),
    mul_right_comm,show m+2*v+u+w = 2*v+u+w+m by omega,pow_add]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

/-- 对任意双行子集与任意相位给出相对和绝对误差。 -/
theorem estimate (hη : p.scale ≤ η) (hτ : p.leakage+1/(𝓺:ℝ)^(5*p.U) ≤ τ) :
    TaggedEstimate v u w m h₁ h₂ z y η τ := by
  intro F S X Y Z h f
  let S₀ := S.filter fun q => ¬p.excluded F q
  have hg (q) (hq : q ∈ S₀) := h q (mem_filter.mp hq).1
  have ht := p.retained hg (fun _ hq => (mem_filter.mp hq).2) f
  have he := p.discarded h f
  rw [← sum_filter_add_sum_filter_not S (p.excluded F),add_comm]
  refine (add_le_add ht he).trans ?_
  rw [add_assoc,← mul_add]
  have hm (q : Duo) := triMass_nonneg y (q.tagTests z (X q) (Y q) (Z q))
  apply add_le_add _ (mul_le_mul_of_nonneg_left hτ (by positivity))
  apply mul_le_mul _ hη p.scale_nonneg (mul_nonneg (by positivity) (sum_nonneg fun q _ => hm q))
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun q _ _ => hm q)) (by positivity)

end TagParameters

end

end OddGoldbach.Critical
end
end
