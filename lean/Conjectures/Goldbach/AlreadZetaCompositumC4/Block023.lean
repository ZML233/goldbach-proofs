import Conjectures.Goldbach.AlreadZetaCompositumC4.Block022
import Conjectures.Erdos.Oai14Beal.WidthPart01
import Conjectures.Erdos.Oai14Beal.SegrePart01
import Conjectures.Erdos.Oai14Beal.DegreePart03
import Conjectures.Erdos.Oai14Beal.ProfilePart04
import Conjectures.Erdos.Oai14Beal.WindowPricePart01
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block007
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block003

section FileRieszPeriodBoard
/-!
SPDX-License-Identifier: Apache-2.0

# 同一张账单上的输入、输出和测试叶

不再为不同的读数另选分裂素数或平移量。先把整张表写到公共列，
用每一行自己的置换消去叶的编号，再在固定的平移量上消去整数放大。
最后只需一列趋向无穷的好指数，不要求所有充分大的指数都合格。
-/

noncomputable section
namespace Goldbach.Carry.Cyc.Fiber.Assembly
open Finset Filter NumberField
open Goldbach.Cubic.Period
open Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.Arch.Far
open Goldbach.Cubic.Period.Arch.Cap
open Goldbach.Cyclotomic
open Goldbach.Arithmetic (Mixer)
open scoped Classical Topology

section Columns

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable {I : Type} [Fintype I] {J z : ℕ}

def leavesOn (d : Ledger Gal(E/ℚ) I J) (w : Window) (z : ℕ)
    (p : Nat.Primes) (D : RealBook.Schedule) (X : ℝ) :=
  letI := (d.whole w X).finite
  ∑ i, ∑ l : Fin z, (Lens.account F E M p D).W X
    (Family.withOrders (d.whole w X).terms (d.bits w i l))

variable {E} {d : Ledger Gal(E/ℚ) I J} {act : Rows I J → Finset (Fin z)}
variable {w : Window} {c : I} {T : Mixer (Rows I J)}
variable {p : Nat.Primes} {D : RealBook.Schedule} {X : ℝ}

theorem Setup.leaf_account (h : Setup E d act w c T p D) (hX : 0 < X) :
    leavesOn F E M d w z p D X =
      ∑ i, ∑ l, (d.stamped w act X i l).read (Lens.account F E M p D) X := by
  let _ := (d.whole w X).finite
  unfold leavesOn
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨e,he⟩ := h.occupied.align_sheets i
  refine Eq.trans ?_ (Equiv.sum_comp e fun l =>
    (d.stamped w act X i l).read (Lens.account F E M p D) X)
  refine Finset.sum_congr rfl fun l _ => ?_
  let _ := (d.stamped w act X i (e l)).finite
  have hh : Refine.Same (Family.withOrders (d.whole w X).terms (d.bits w i l))
      (d.stamped w act X i (e l)).terms := he X hX l
  exact hh.account_W F E M p D X

theorem Setup.column_account (h : Setup E d act w c T p D) (hX : w.hi/w.lo ≤ X) :
    letI := (d.whole w X).finite
    T.netJ (d.whole w X).terms (d.orders w z) (Lens.account F E M p D) X =
      (∑ i, (d.right w z c T X i).j (Lens.account F E M p D) X) -
        ∑ i, (d.left w z X i).j (Lens.account F E M p D) X := by
  let _ := (d.whole w X).finite
  unfold Mixer.netJ
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun i _ => ?_)
  · let _ := (d.right w z c T X i).finite
    have hh : Refine.Same
        (Family.withOrders (d.whole w X).terms (T.column (d.orders w z) i))
        (d.right w z c T X i).terms := h.occupied.right_columns h.routed hX i
    exact hh.account_J F E M p D X
  · let _ := (d.left w z X i).finite
    have hh : Refine.Same (Family.withOrders (d.whole w X).terms (d.orders w z i))
        (d.left w z X i).terms := h.occupied.left_columns hX i
    exact hh.account_J F E M p D X

theorem Setup.on_board (h : Setup E d act w c T p D) (n : ℕ) (hn : 1 ≤ n) :
    let X := (p.val:ℝ)^n
    letI := (d.whole w X).finite
    balanceAt F E M d act w c T p D n =
      T.netJ (d.whole w X).terms (d.orders w z) (Lens.account F E M p D) X -
        (z:ℝ) * leavesOn F E M d w z p D X := by
  let X := (p.val:ℝ)^n
  let _ := (d.whole w X).finite
  have hx : w.hi/w.lo ≤ X := (h.power n hn).1
  dsimp only
  rw [h.column_account F M hx,h.leaf_account F M (Route.positive hx),← h.scale]
  rfl

variable (E d act)

/-- 选定表和指数后，线性损失可依赖整张表和指数。 -/
def RepeatedAt (w : Window) (T : Mixer (Rows I J)) (p : Nat.Primes)
    (D : RealBook.Schedule) (z n : ℕ) (ε : ℝ) : Prop :=
  letI := Lens.galOrder E
  let X := (p.val:ℝ)^n
  letI := (d.whole w X).finite
  let u := (d.whole w X).terms
  let form := RealBook.mainData F E M (places E) (Lens.bound E p)
  let cutoff := max (Lens.bound E p) (Family.capIndex u)
  ∃ a : ℕ, T.Replicated u (d.orders w z) D (Lens.family E) form p cutoff X z a
    ((z:ℝ) * leavesOn F E M d w z p D X + ε)

def Economy : Prop :=
  ∃ N : ℕ, ∀ (w : Window) (c : I) (T : Mixer (Rows I J))
    (p : Nat.Primes) (D : RealBook.Schedule), N < p.val → Setup E d act w c T p D →
      ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, RepeatedAt F E M d w T p D z n ε

variable {E d act}

theorem Setup.consume (h : Setup E d act w c T p D) (n : ℕ) (hn : 1 ≤ n)
    {ε : ℝ} (he : RepeatedAt F E M d w T p D z n ε) :
    balanceAt F E M d act w c T p D n ≤ ε := by
  let _ := Lens.galOrder E
  let X := (p.val:ℝ)^n
  let _ := (d.whole w X).finite
  let u := (d.whole w X).terms
  let form := RealBook.mainData F E M (places E) (Lens.bound E p)
  let cutoff := max (Lens.bound E p) (Family.capIndex u)
  obtain ⟨hx,hc⟩ := h.power n hn
  obtain ⟨a,ha⟩ := he
  have hz : 0 < z := Nat.lt_of_lt_of_le (by decide : 0 < 2) h.many
  have hw : ∀ i, Mixer.src u (d.orders w z) i =
      Fintype.card Gal(E/ℚ) * ((z:ℝ) * Real.log p.val) :=
    fun i => h.occupied.column_width hx h.period i
  have hb := T.reduce_repeated u (d.orders w z) D (Lens.family E) form p cutoff X
    h.routed.1 (d.apart_whole w hx) (fun q => (hc q).columns) (le_max_right ..)
    (Lens.unramified_above E p) h.large (le_max_left ..) hz hw ha
  rw [h.on_board F M n hn]
  exact sub_le_iff_le_add'.mpr hb

theorem Economy.discount (h : Economy F E M d act) : Discount F E M d act := by
  obtain ⟨N,h⟩ := h
  refine ⟨N,fun w c T p D hp hs ε hε => ?_⟩
  exact ((h w c T p D hp hs ε hε).and_eventually (eventually_ge_atTop 1)).mono
    fun n hn => hs.consume F M n hn.2 hn.1

end Columns

section Actual

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (hd : ¬ (M:ℤ) ∣ discr F)
variable {m : ℕ} (t : ℕ → Gal(F/ℚ)) (r : ℕ → ℝ) (hr : Dyadic.Cuts m r)
variable (hM : 7 ≤ M) (X : ℝ) (J : ℕ)

theorem from_economy (hj : 0 < J) (hi : (indexes F E M hd t r hr).Nonempty)
    (h : Economy F E M (actualSquare F E M hd t r hr hM X J)
      (activeSlots F E M hd t r hr J)) :
    FullAtScale F E M hd t r hr hM X J :=
  from_discount F E M hd t r hr hM X J hj hi (h.discount F M)

end Actual
end Goldbach.Carry.Cyc.Fiber.Assembly
end
end FileRieszPeriodBoard

section FileGBFresh
/-!
# 把独立均匀的有限输入换成一组实际读数

将每个坐标与同一扇区上的新字母相减。接入差分花费至多全部字母的容量，
从联合读数中可以分别恢复新试验和旧字母的实际费用。允许旧环境有任意背景。
-/

noncomputable section
namespace Goldbach.Arithmetic.Fresh
open OAI.NumberTheory.Beal ProbeCalculus Cone Filter Finset
open Real (log)
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} (L : Series u)
variable {X I G : Type} [Finite X] [Nonempty X] [Fintype I]
variable [Finite G] [AddCommGroup G]
variable {A : Env X} (J : I → Sector)

def space (J : I → Sector) (G : Type) [Finite G] : Env (I → G) :=
  Env.pi fun i => Env.atom (J i) G

def fee (J : I → Sector) (G : Type) (d : ℝ) :=
  ∑ i, (J i).mass * d * log (Nat.card G)

def diff (f : X → I → G) (z : X × (I → G)) := z.2 - f z.1

def changes (A : Env X) (d : ℝ) (f : X → I → G) :
    Read L (fun _ => A.prod (space J G)) :=
  univ.sup fun i => Read.tap (up d) (fun _ z => diff f z i)

variable (f : X → I → G) (d : ℝ)

omit [AddCommGroup G] in
theorem single {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y} {J : Sector}
    {g : Y → G} (hg : B.Typed J g) (hd : 0 ≤ d) :
    (Read.tap (up d) (fun _ => g) : Read L (fun _ => B)).UB ⊥
      (Asymptotic.const u (J.mass * d * log (Nat.card G))) := by
  have hu := Read.tap_ub (L := L) (up d) 0 (.of_forall fun _ => hg)
  simp only [Read.tap_zero,temp_up,temp_zero,sub_zero,max_eq_left hd,Sector.width_const,
    Asymptotic.mk_const] at hu
  have hn : (Set.range g).ncard ≤ Nat.card G := by
    simpa only [Set.ncard_univ] using
      (Set.ncard_le_ncard (Set.subset_univ (Set.range g)) (Set.finite_univ))
  have hp : 0 < (Set.range g).ncard :=
    (Set.ncard_pos (Set.finite_range g)).mpr (Set.range_nonempty _)
  exact hu.weaken (Asymptotic.const_le.mpr (mul_le_mul_of_nonneg_left
    (Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hn)) (mul_nonneg J.mass_pos.le hd)))

theorem price (hf : ∀ i, A.Typed (J i) (fun x => f x i)) (hd : 0 ≤ d) :
    (changes L J A d f).UB ⊥ (Asymptotic.const u (fee J G d)) := by
  have ht (i : I) : (A.prod (space J G)).Typed (J i) (fun z => diff f z i) := by
    intro z z' h
    exact congrArg₂ (· - ·) (h.2 i le_rfl) (hf i h.1)
  unfold fee
  rw [map_sum]
  simpa only [changes,Finset.sup_bot] using
    Read.ub_finset_sup (d := univ) (S := fun _ => ⊥) fun i _ => single L d (ht i) hd

theorem sees {W : World L} {z : W.Val (fun _ => X × (I → G))} :
    W.Sees (changes L J A d f) z ↔
      W.Assigns (fun _ => A.prod (space J G)) z ∧
      W.At (up d) (fun i w => diff f (z i w)) := by
  simp only [changes,World.sees_finset_sup,mem_univ,forall_true_left,World.sees_tap]
  exact ⟨fun ⟨ha,h⟩ => ⟨ha,World.at_pi.mpr fun i => (h i).2⟩,
    fun ⟨ha,h⟩ => ⟨ha,fun i => ⟨ha,World.at_pi.mp h i⟩⟩⟩

variable (R T : Read L (fun _ => A))
variable (C : Read L (fun _ => space J G))

def Granted : Prop :=
  ∀ (W : World L) (z : W.Val (fun _ => X × (I → G))),
    W.Assigns (fun _ => A.prod (space J G)) z →
    W.Sees R (fun i w => (z i w).1) →
    W.At (up d) (fun i w => diff f (z i w)) →
    W.Sees C (fun i w => (z i w).2)

theorem transplant (hf : ∀ i, A.Typed (J i) (fun x => f x i)) (hd : 0 ≤ d)
    (hs : Granted L J f d R C) :
    (R ⊔ Read.tap (up d) (fun _ => f)).cost + C.cost ≤
      R.cost + Asymptotic.const u (fee J G d) := by
  let D : Read L (fun _ => space J G) := Read.tap (up d) (fun _ => id)
  let E := R.left (fun _ => space J G) ⊔ changes L J A d f
  have he : E.cost ≤ R.cost + Asymptotic.const u (fee J G d) := by
    have h := ((price L J f d hf hd).sup_left (R.left (fun _ => space J G))).cost
    rwa [sup_bot_eq,Read.cost_left] at h
  refine le_trans (Read.cost_decouple ?_ D ?_) he
  · refine Read.le_iff.mpr fun W z h => ?_
    obtain ⟨hr,hc⟩ := World.sees_sup.mp h
    obtain ⟨ha,hr⟩ := (World.sees_comap (.of_forall fun _ => Env.local_fst)).mp hr
    exact (World.sees_comap (.of_forall fun _ => Env.local_snd)).mpr
      ⟨ha,hs W z ha hr ((sees L J f d).mp hc).2⟩
  · refine Read.le_iff.mpr fun W z h => ?_
    obtain ⟨h,hz⟩ := World.sees_sup.mp h
    obtain ⟨hr,hc⟩ := World.sees_sup.mp h
    obtain ⟨ha,hr⟩ := (World.sees_comap (.of_forall fun _ => Env.local_fst)).mp hr
    obtain ⟨_,ht⟩ := World.sees_tap.mp
      ((World.sees_comap (.of_forall fun _ => Env.local_snd)).mp hz).2
    have hh := ht.sub ((sees L J f d).mp hc).2
    refine (World.sees_comap (.of_forall fun _ => Env.local_fst)).mpr ⟨ha,
      World.sees_sup.mpr ⟨hr,World.sees_tap.mpr ⟨hr.assigns,?_⟩⟩⟩
    exact hh.congr (.of_forall fun _ => funext fun _ => by simp [diff])

end Goldbach.Arithmetic.Fresh
end

/-!
# 在两侧扇区的不同高度读取中间乘积

Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676,
OAI/NumberTheory/Beal/Width/Cross.lean. SPDX-License-Identifier: Apache-2.0
We take the exact lower weight in the height condition.
-/

noncomputable section
namespace Goldbach.Arithmetic.Fresh
open OAI.NumberTheory.Beal ProbeCalculus Cone Filter Finset
open Real (log)
open scoped Classical

theorem weight_lb (g : Angle) {x y r : ℝ}
    (hx : x ∈ g.left) (hy : y ∈ g.right) (hr : r ∈ g.mid) :
    (1 - g.η) / 2 ≤ (y-r)/(y-x) ∧ (1 - g.η) / 2 ≤ (r-x)/(y-x) := by
  have hxy : 0 < y - x := sub_pos.mpr <| hx.2.trans_lt (g.left_lt_right.trans_le hy.1)
  have e := g.radii (r₁ := (y-r)/(y-x)) (r₂ := (r-x)/(y-x))
    hx hy hr zero_le_one (by field_simp; ring) (by field_simp; ring)
  rw [mul_one] at e
  exact ⟨e.1.1, e.2.1⟩

theorem exists_site (g : Angle) {s t h : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hh : h ≤ (1-g.η)/2 * (s+t)) :
    ∃ a : Plane,
      (∀ r ∈ g.left, temp r a ≤ s) ∧
      (∀ r ∈ g.right, temp r a ≤ t) ∧
      ∀ r ∈ g.mid, h ≤ temp r a := by
  let X := g.right.lo - g.left.lo
  let Y := g.right.hi - g.left.hi
  have hx : 0 < X := sub_pos.mpr (g.left.lt.trans g.left_lt_right)
  have hy : 0 < Y := sub_pos.mpr (g.left_lt_right.trans g.right.lt)
  let u : Plane := WithLp.toLp 2 ![-1/X, g.right.lo/X]
  let v : Plane := WithLp.toLp 2 ![1/Y, -g.left.hi/Y]
  let a := s • u + t • v
  have hws := hs
  have hwt := ht
  have e (r) : temp r a =
      s * ((g.right.lo - r) / X) + t * ((r - g.left.hi) / Y) := by
    simp [a, temp, u, v]
    ring
  refine ⟨a, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [e]
    have hp := mul_nonpos_of_nonneg_of_nonpos hwt
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.2) hy.le)
    exact (add_le_of_nonpos_right hp).trans (mul_le_of_le_one_right hws
      ((div_le_one hx).mpr (sub_le_sub_left hr.1 _)))
  · rw [e]
    have hp := mul_nonpos_of_nonneg_of_nonpos hws
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.1) hx.le)
    exact (add_le_of_nonpos_left hp).trans (mul_le_of_le_one_right hwt
      ((div_le_one hy).mpr (sub_le_sub_right hr.2 _)))
  · rw [e]
    have hs' := mul_le_mul_of_nonneg_left
      (weight_lb g g.left.lo_mem g.right.lo_mem hr).1 hws
    have ht' := mul_le_mul_of_nonneg_left
      (weight_lb g g.left.hi_mem g.right.hi_mem hr).2 hwt
    refine le_trans ?_ (add_le_add hs' ht')
    rwa [← add_mul,mul_comm]

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y G : Type} [Finite G] [AddCommGroup G] {g : Angle}
variable {x : W.Val (fun _ => X)} {y : W.Val (fun _ => Y)} {h s t : ℝ}

theorem meet (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : W.Typed g.left x) (hy : W.Typed g.right y)
    (hx' : W.At (up s) x) (hy' : W.At (up t) y)
    (hh : h ≤ (1-g.η)/2 * (s+t)) (F : X → Y → G) :
    W.Has (Probe.mask (I := g.all) g.mid 0 (up h)) (fun i w => F (x i w) (y i w)) := by
  obtain ⟨a,ha,hb,hc⟩ := exists_site g hs ht hh
  have hz : W.Typed g.all (fun i w => F (x i w) (y i w)) :=
    (hx.mono g.left_le).map₂ (hy.mono g.right_le) (fun _ => F)
  have h₁ := hx'.cool_on (b := a) hx (by simpa using ha)
  have h₂ := hy'.cool_on (b := a) hy (by simpa using hb)
  have h₃ := World.has_tap.mpr ⟨hz,h₁.map₂ h₂ (fun _ => F)⟩
  have h₄ : W.At 0 x := hx'.cool (by simpa using hs)
  have h₅ : W.At 0 y := hy'.cool (by simpa using ht)
  rw [← Probe.focus_tap _ g.mid_le] at h₃
  exact (h₃.change_focus g.mid_le (h₄.map₂ h₅ fun _ => F)).mono
    (Probe.mask_mono g.mid_le (by simpa using hc))

variable {F : Type} [Finite F] [CommRing F]
variable {x₀ y₀ x₁ y₁ : W.Val (fun _ => F)}

theorem product_gap (hl : W.Typed g.left x₀) (hr : W.Typed g.right y₀)
    (hl' : W.Typed g.left x₁) (hr' : W.Typed g.right y₁)
    (h₁ : W.At 0 x₁) (h₂ : W.At 0 y₀)
    (dx : W.At (up (3*h)) (x₁-x₀)) (dy : W.At (up (3*h)) (y₁-y₀)) (hh : 0 ≤ h) :
    W.Has (Probe.mask (I := g.all) g.mid 0 (up h)) (x₁*y₁-x₀*y₀) := by
  have hx : h ≤ (1-g.η)/2 * (3*h+0) := by nlinarith [mul_le_mul_of_nonneg_right g.small hh]
  have hy : h ≤ (1-g.η)/2 * (0+3*h) := by rwa [add_comm]
  have hp : 0 ≤ 3*h := by positivity
  have h₁' : W.At (up 0) x₁ := by simpa using h₁
  have h₂' : W.At (up 0) y₀ := by simpa using h₂
  have he := (meet hp le_rfl (hl'.sub hl) hr dx h₂' hx (· * ·)).add
    (meet le_rfl hp hl' (hr'.sub hr) h₁' dy hy (· * ·))
  exact he.congr (.of_forall fun _ => funext fun _ => by
    simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
    ring)

end Goldbach.Arithmetic.Fresh
end

/-!
# 有限群输出的扇区裁切

一份差分读数的容量是精确的。把它附加在任何旧试验之后，净费用为零。
以下保留仅读有限群的形式，给卷积和逐位展开共用。
-/

noncomputable section
namespace Goldbach.Arithmetic.Slice
open OAI.NumberTheory.Beal ProbeCalculus Cone Filter Finset
open Real (log)
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} (L : Series u)
variable {X G : Type} [Finite X] [Nonempty X] [Finite G] [AddCommGroup G]
variable {A : Env X} (C : Cut) {d e : ℝ}
variable (f : X → G)

def mask (G : Type) [Finite G] [AddCommGroup G] (d : ℝ) : Probe L C.I (fun _ => G) :=
  Probe.mask C.J 0 (up d)

def cut (A : Env X) (d : ℝ) (f : X → G) : Read L (fun _ => A) :=
  (mask L C G d).read (fun _ => f)

def link (A : Env X) (d : ℝ) (f : X → G) :
    Read L (fun _ => A.prod (Env.atom C.J G)) :=
  cut L C _ d (fun z => f z.1-z.2)

theorem cap (G : Type) [Finite G] [AddCommGroup G] (hd : 0 ≤ d) :
    (mask L C G d).defect (Probe.tap 0) =
      Asymptotic.const u (C.J.mass*d*log (Nat.card G)) := by
  have he := Probe.defect_focus (Probe.tap (up d) : Probe L C.J (fun _ => G))
    (Probe.tap 0) 0 C.le
  rw [Probe.focus_tap _ C.le,Probe.defect_tap] at he
  simpa only [mask,Probe.mask,temp_up,temp_zero,sub_zero,max_eq_left hd,Sector.width_const,
    Asymptotic.mk_const] using he

omit [Finite X] [Nonempty X] [Finite G] in
theorem type_link (hf : A.Typed C.I f) :
    (A.prod (Env.atom C.J G)).Typed C.I (fun z => f z.1 - z.2) :=
  fun _ _ h => congrArg₂ (· - ·) (hf h.1) (h.2 C.le)

theorem charge (hf : A.Typed C.I f) (hd : 0 ≤ d) :
    (link L C A d f).UB ⊥ (Asymptotic.const u (C.J.mass*d*log (Nat.card G))) := by
  rw [← cap L C G hd]
  exact Probe.read_ub_bot (.of_forall fun _ => type_link C f hf) _

theorem reduce {W : World L} {x : W.Val (fun _ => X)} (hf : A.Typed C.I f) :
    W.Sees (cut L C A d f) x ↔ W.Assigns (fun _ => A) x ∧
      W.Has (mask L C G d) (fun i w => f (x i w)) :=
  World.sees_read (.of_forall fun _ => hf)

theorem evaluate {W : World L} {z : W.Val (fun _ => X × G)} (hf : A.Typed C.I f) :
    W.Sees (link L C A d f) z ↔
      W.Assigns (fun _ => A.prod (Env.atom C.J G)) z ∧
      W.Has (mask L C G d) (fun i w => f (z i w).1 - (z i w).2) :=
  World.sees_read (.of_forall fun _ => type_link C f hf)

theorem compatible {W : World L} {z : W.Val (fun _ => X × G)} (hf : A.Typed C.I f)
    (hv : W.Sees (link L C A d f) z) (he : e ≤ d) :
    W.Sees (cut L C A e f) (fun i w => (z i w).1) ↔ W.At (up e) (fun i w => (z i w).2) := by
  let x := fun i w => f (z i w).1
  let y := fun i w => (z i w).2
  obtain ⟨ha,hb⟩ := World.assigns_prod.mp hv.assigns
  have hy : W.Typed C.J y := (World.assigns_atom.mp hb).1
  have hdiff : W.Has (mask L C G d) (x-y) := ((evaluate L C f hf).mp hv).2
  rw [reduce L C f hf,and_iff_right ha]
  refine (World.has_focus_iff (P := Probe.tap (up e)) C.le
    (Probe.tap_mono fun _ _ => by simpa using he) hy hdiff).trans ?_
  rw [World.has_tap,and_iff_right hy]

theorem exact_cost (hf : A.Typed C.I f) (hd : 0 ≤ d) (R : Read L (fun _ => A)) :
    (R.left (fun _ => Env.atom C.J G) ⊔ link L C A d f).cost =
      R.cost + Asymptotic.const u (C.J.mass*d*log (Nat.card G)) := by
  refine le_antisymm ?_ ?_
  · simpa only [sup_bot_eq,Read.cost_left] using
      ((charge L C f hf hd).sup_left (R.left (fun _ => Env.atom C.J G))).cost
  · rw [← Read.cost_tap_id_atom_up (L := L) hd]
    refine Read.cost_decouple' le_sup_left (cut L C A d f) ?_
    refine Read.le_iff.mpr fun W z h => ?_
    obtain ⟨h,ht⟩ := World.sees_sup.mp h
    have hn := (World.sees_sup.mp h).2
    obtain ⟨ha,hs⟩ := (World.sees_comap (.of_forall fun _ => Env.local_fst)).mp ht
    exact (World.sees_comap (.of_forall fun _ => Env.local_snd)).mpr
      ⟨ha,World.sees_tap.mpr ⟨(World.assigns_prod.mp ha).2,
        (compatible L C f hf hn le_rfl).mp hs⟩⟩

end Goldbach.Arithmetic.Slice
end

/-!
# 给定有限域上有相关性的两列输入

保留任意旧背景。替换带来的费用是旧两列在三倍高度上的联合亏损。
-/

noncomputable section
namespace Goldbach.Arithmetic.Fresh
open OAI.NumberTheory.Beal ProbeCalculus Cone Filter Finset
open Real (log)
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} (L : Series u)
variable {X F : Type} [Finite X] [Nonempty X] [Field F] [Finite F] {A : Env X}
variable (g : Angle) {n : ℕ} (h : ℝ) (f : X → Bool × Fin n → F)

def fieldRead : Read L (fun _ => A) :=
  univ.sup fun k : Fin (2*n-1) =>
    (Probe.mask (I := g.all) g.mid 0 (up h)).read (fun _ x => Segre.coeff (f x) k)

def tags (g : Angle) (n : ℕ) (i : Bool × Fin n) := g.side i.1

theorem fee_field (n : ℕ) :
    fee (tags g n) F h = h * g.ω * log (Nat.card F) * (2*(n:ℝ)) := by
  simp only [fee,tags,Angle.mass_side,sum_const,card_univ,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

variable {L}
variable {W : World L}

theorem sum_vals {I G : Type} [Fintype I] [Finite G] [AddCommGroup G]
    {J : Sector} {P : Probe L J (fun _ => G)}
    {x : I → W.Val (fun _ => G)} (hx : ∀ j, W.Has P (x j)) :
    W.Has P (fun i w => ∑ j, x j i w) := by
  have he : (fun i w => ∑ j, x j i w) = ∑ j, x j := by
    funext i w
    simp only [Finset.sum_apply]
  rw [he]
  exact World.has_sum fun j _ => hx j

variable {x y : W.Val (fun _ => Bool × Fin n → F)}

set_option maxHeartbeats 440000 in
theorem shift_coeff (hx : W.Assigns (fun _ => Segre.env g n F) x)
    (hy : W.Assigns (fun _ => Segre.env g n F) y)
    (hd : W.At (up (3*h)) (y-x)) (hh : 0 ≤ h) (k : ℕ) :
    W.Has (Probe.mask (I := g.all) g.mid 0 (up h))
      (fun i w => Segre.coeff (y i w) k - Segre.coeff (x i w) k) := by
  have ax j := World.assigns_atom.mp (World.assigns_pi.mp hx j)
  have ay j := World.assigns_atom.mp (World.assigns_pi.mp hy j)
  simp only [Segre.coeff,← Finset.sum_sub_distrib]
  refine sum_vals (x := fun d i w => ∑ e : Fin n,
    ((if d.val+e.val=k then y i w (false,d)*y i w (true,e) else 0) -
    (if d.val+e.val=k then x i w (false,d)*x i w (true,e) else 0))) fun d =>
    sum_vals (x := fun e i w =>
    ((if d.val+e.val=k then y i w (false,d)*y i w (true,e) else 0) -
    (if d.val+e.val=k then x i w (false,d)*x i w (true,e) else 0))) fun e => ?_
  by_cases he : d.val+e.val=k
  · simp only [ite_eq_left he]
    exact product_gap (g := g) (ax (false,d)).1 (ax (true,e)).1
      (ay (false,d)).1 (ay (true,e)).1 (ay (false,d)).2 (ax (true,e)).2
      (World.at_pi.mp hd (false,d)) (World.at_pi.mp hd (true,e)) hh
  simp only [ite_eq_right he,sub_self]
  exact World.has_zero

theorem typed (hf : ∀ i, A.Typed (tags g n i) (fun x => f x i)) (k : ℕ) :
    A.Typed g.all (fun x => Segre.coeff (f x) k) :=
  (Segre.typed (g := g) (n := n) (R := F) (fun y => Segre.coeff y k)).comp (fun _ _ _ h i hi => (hf i).mono hi h)

variable (L)
omit [Nonempty X] in
theorem local_field (hf : ∀ i, A.Typed (tags g n i) (fun x => f x i)) :
    A.Local (Segre.env g n F) f :=
  fun _ _ _ h i hi => (hf i).mono hi h

set_option maxHeartbeats 520000 in
theorem send (hf : ∀ i, A.Typed (tags g n i) (fun x => f x i))
    (hh : 0 ≤ h) (R : Read L (fun _ => A)) :
    Granted L (tags g n) f (3*h) (R ⊔ fieldRead L g h f) (Segre.taps L g n F h) := by
  intro W z hz hr hd
  have hx := (World.assigns_prod.mp hz).1.map (.of_forall fun _ => local_field g f hf)
  have hy := (World.assigns_prod.mp hz).2
  refine World.sees_finset_sup.mpr ⟨hy,fun k hk => ?_⟩
  have hit := ((World.sees_finset_sup.mp (World.sees_sup.mp hr).2).2 k hk)
  have old := ((World.sees_read (.of_forall fun _ => typed g f hf k)).mp hit).2
  refine (World.sees_read (.of_forall fun _ => Segre.typed (g := g) (n := n) (R := F) (fun y => Segre.coeff y k))).mpr ⟨hy,?_⟩
  have he := (shift_coeff g h hx hy hd hh k).add old
  exact he.congr (.of_forall fun _ => funext fun _ => by simp)

set_option maxHeartbeats 520000 in
theorem loss (hf : ∀ i, A.Typed (tags g n i) (fun x => f x i))
    (hh : 0 ≤ h) (R : Read L (fun _ => A)) (sat : Segre.Saturated L) :
    (R ⊔ Read.tap (up (3*h)) (fun _ => f)).cost +
      Asymptotic.const u (h*g.ω*log (Nat.card F)*(2*(n:ℝ)*(1-10*g.η)-√(2*(n:ℝ)))) ≤
      (R ⊔ fieldRead L g h f).cost +
        Asymptotic.const u ((3*h)*g.ω*log (Nat.card F)*(2*(n:ℝ))) := by
  have he := transplant L (tags g n) f (3*h) (R ⊔ fieldRead L g h f)
    (Segre.taps L g n F h) hf (by positivity) (send L g h f hf hh R)
  rw [fee_field] at he
  exact le_trans (add_le_add (Read.cost_mono (sup_le_sup_right le_sup_left _))
    (sat g n F h hh)) he

end Goldbach.Arithmetic.Fresh
end

/-!
# 有限进位所需的各层温度

用非负线性截断。高位在超过独立范围后允许来自其他素位，
极小独立温度足够统一支付这些高位。
-/

noncomputable section
namespace Goldbach.Arithmetic.Gradient
open OAI.NumberTheory.Beal

structure Step where
  η : ℝ
  z : ℝ
  K : ℕ
  pos : 0 < η
  small : η ≤ 1/10
  scale : 0 ≤ z
  size : 0 < K

namespace Step
variable (s : Step)

def frac : ℝ := (1-s.η)/2

def count (n m : ℕ) := 2^m*n

def slope (m : ℕ) := (1-s.η)^m*s.z

def bonus (m : ℕ) := ((3:ℝ)⁻¹)^m*(s.z/s.K)

def raw (n m i : ℕ) : ℝ := s.slope m * (1-i/(count n m:ℝ))

def heat (n m i : ℕ) : ℝ := max 0 (s.raw n m i)

theorem frac_min : 1/3 ≤ s.frac := by unfold frac; linarith [s.small]
theorem frac_pos : 0 < s.frac := (by norm_num : (0:ℝ)<1/3).trans_le s.frac_min
theorem slope_nn (m : ℕ) : 0 ≤ s.slope m := by
  have := s.scale
  have hp : 0 < 1-s.η := by linarith [s.small]
  unfold slope
  positivity
theorem bonus_nn (m : ℕ) : 0 ≤ s.bonus m := by
  have := s.scale
  unfold bonus
  positivity
theorem heat_nn (n m i : ℕ) : 0 ≤ s.heat n m i := le_max_left _ _
theorem bonus_drop (m : ℕ) : s.bonus (m+1) ≤ s.frac * s.bonus m := by
  rw [show s.bonus (m+1) = 1/3 * s.bonus m by unfold bonus; rw [pow_succ]; ring]
  exact mul_le_mul_of_nonneg_right s.frac_min (s.bonus_nn _)
theorem count_pos {n : ℕ} (hn : 0 < n) (m : ℕ) : 0 < count n m := by
  unfold count
  positivity

theorem count_next (n m : ℕ) : count n (m+1) = 2*count n m := by
  unfold count
  rw [pow_succ]
  ring

variable {n m i j k : ℕ}

theorem high (hn : 0 < n) (hi : count n m ≤ i) : s.heat n m i = 0 := by
  have hp : (0:ℝ) < count n m := Nat.cast_pos.mpr (count_pos hn m)
  exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos (s.slope_nn m)
    (sub_nonpos.mpr ((one_le_div hp).mpr (by exact_mod_cast hi))))

theorem within (hn : 0 < n) (hi : i < count n m) :
    s.heat n m i = s.raw n m i := by
  have hp : (0:ℝ) < count n m := Nat.cast_pos.mpr (count_pos hn m)
  exact max_eq_right (mul_nonneg (s.slope_nn m)
    (sub_nonneg.mpr ((div_le_one hp).mpr (by exact_mod_cast hi.le))))

theorem key (hn : 0 < n) (m i j : ℕ) :
    s.raw n (m+1) (i+j) = s.frac * (s.raw n m i + s.raw n m j) := by
  have hp : (0:ℝ) < count n m := Nat.cast_pos.mpr (count_pos hn m)
  unfold raw slope frac
  rw [count_next,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
  field_simp
  ring

theorem balance (hn : 0 < n) (m i j : ℕ) :
    s.heat n (m+1) (i+j) ≤ s.frac * (s.heat n m i + s.heat n m j) := by
  refine max_le (mul_nonneg s.frac_pos.le (add_nonneg (s.heat_nn ..) (s.heat_nn ..))) ?_
  rw [s.key hn]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_max_right ..) (le_max_right ..)) s.frac_pos.le

theorem share_left (hn : 0 < n) (m i j : ℕ) :
    s.heat n (m+1) (i+j) + s.bonus (m+1) ≤
      s.frac * (s.heat n m i + s.bonus m + s.heat n m j) := by
  rw [add_right_comm _ (s.bonus m),mul_add]
  exact add_le_add (s.balance hn ..) (s.bonus_drop m)

theorem share_right (hn : 0 < n) (m i j : ℕ) :
    s.heat n (m+1) (i+j) + s.bonus (m+1) ≤
      s.frac * (s.heat n m i + (s.heat n m j + s.bonus m)) := by
  rw [← add_assoc,mul_add]
  exact add_le_add (s.balance hn ..) (s.bonus_drop m)

theorem jump (hn : 0 < n) (hk : count n m ≤ s.K) (hij : i < j) :
    s.raw n m j + s.bonus m ≤ s.raw n m i := by
  have hK : (0:ℝ) < s.K := Nat.cast_pos.mpr s.size
  have hp : (0:ℝ) < count n m := Nat.cast_pos.mpr (count_pos hn m)
  have hsb : ((3:ℝ)⁻¹)^m * s.z ≤ s.slope m := by
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by linarith [s.small] : (3:ℝ)⁻¹ ≤ 1-s.η) m) s.scale
  have hs : s.bonus m ≤ s.slope m / count n m := by
    unfold bonus
    rw [← mul_div_assoc]
    exact div_le_div₀ (s.slope_nn m) hsb hp (by exact_mod_cast hk)
  have hij' : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from hij)
  refine le_trans (add_le_add le_rfl hs) ?_
  unfold raw
  field_simp
  linarith [mul_le_mul_of_nonneg_left hij' (s.slope_nn m)]

theorem carry (hn : 0 < n) (hk : count n (m+1) ≤ s.K) (hk' : k < count n (m+1))
    (hlt : i+j < k) :
    s.heat n (m+1) k + s.bonus (m+1) ≤ s.frac * (s.heat n m i + s.heat n m j) := by
  rw [s.within hn hk']
  exact le_trans (s.jump hn hk hlt)
    ((le_max_right _ _).trans (s.balance hn m i j))

theorem required (n d j : ℕ) (h : ℝ) (hh : h+(1-(1-s.η)^d)*s.z ≤ s.bonus d) :
    s.z*(1-j/(count n d:ℝ))+h ≤ s.heat n d j+s.bonus d := by
  have hp : (1-s.η)^d ≤ 1 :=
    pow_le_one₀ (by linarith [s.small]) (by linarith [s.pos])
  have hb : 0 ≤ (1-(1-s.η)^d)*s.z*((j:ℝ)/count n d) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hp) s.scale) (by positivity)
  refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
  unfold raw slope
  linarith

end Step
end Goldbach.Arithmetic.Gradient
end

noncomputable section
namespace Goldbach.Arithmetic.Gradient.Step
open OAI.NumberTheory.Beal

variable (s : Step)
variable {n m i j k : ℕ}

theorem slope_le (m : ℕ) : s.slope m ≤ s.z :=
  mul_le_of_le_one_left s.scale
    (pow_le_one₀ (by linarith [s.small]) (by linarith [s.pos]))

theorem base_le (m : ℕ) : s.bonus m ≤ s.z/s.K :=
  mul_le_of_le_one_left (div_nonneg s.scale (by positivity))
    (pow_le_one₀ (by norm_num) (by norm_num))

theorem safe (n m i : ℕ) : s.heat n m i + s.bonus m ≤ 2*s.z := by
  have hb : s.z/s.K ≤ s.z :=
    div_le_self s.scale (by exact_mod_cast (show 1 ≤ s.K from s.size))
  have hh : s.heat n m i ≤ s.z := max_le s.scale
    ((mul_le_of_le_one_right (s.slope_nn m)
      (sub_le_self 1 (by positivity : 0 ≤ (i:ℝ)/count n m))).trans (s.slope_le m))
  linarith [s.base_le m]

theorem first (hn : 0 < n) (hn' : n ≤ s.K) (hi : i < n) :
    s.z/s.K ≤ s.heat n 0 i := by
  have he : count n 0 = n := by simp [count]
  have h := s.jump (m := 0) hn (he.trans_le hn') hi
  have hp : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hz : s.raw n 0 n = 0 := by simp [raw,he,hp]
  rw [hz,zero_add,bonus,pow_zero,one_mul] at h
  exact h.trans (le_max_right ..)

theorem before (hn : 0 < n) (hn' : n ≤ s.K) (hj : j < n) (hi : i < j) :
    s.heat n 0 j + s.bonus 0 ≤ s.heat n 0 i := by
  have he : count n 0 = n := by simp [count]
  rw [s.within hn (show j < count n 0 by rwa [he])]
  exact (s.jump hn (he.trans_le hn') hi).trans (le_max_right ..)

theorem share_base (m : ℕ) :
    s.bonus (m+1) ≤ s.frac*(s.bonus m+s.bonus m) :=
  (s.bonus_drop _).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (s.bonus_nn _)) s.frac_pos.le)

end Goldbach.Arithmetic.Gradient.Step
end

/-!
# 只要求过滤环末位可加和平移相容

读取 πⱼ x − ιⱼ zⱼ 后，可在同一点计算第 j 位误差。
低位项只需要是两位的函数，不要求在加法下逐位相容。
-/

noncomputable section
namespace Goldbach.Arithmetic.Gradient
open OAI.NumberTheory.Beal ProbeCalculus Cone Filter Finset Step
open scoped Classical

variable {R F : Type} [AddCommGroup R] [Field F] [Finite F]
variable {B : ℕ} {D : Fin B → Type} [∀ j, Finite (D j)] [∀ j, AddCommGroup (D j)]

structure Tape (R F : Type) [AddCommGroup R] [Field F] (D : Fin B → Type)
    [∀ j, AddCommGroup (D j)] where
  proj : ∀ j, R →+ D j
  top : ∀ j, F →+ D j
  read : ∀ j, D j → F
  mul : R → R → R
  pair : ∀ k : Fin B, Fin B → Fin B → F → F → D k
  shift : ∀ j x a, read j (proj j x - top j a) = read j (proj j x) - a
  previous : ∀ k x y, (∀ i, i < k → read i (proj i x) = read i (proj i y)) →
    proj k x - top k (read k (proj k x)) = proj k y - top k (read k (proj k y))
  identity : ∀ k x y,
    proj k (mul x y) = ∑ i : Fin B, ∑ j : Fin B, pair k i j
      (read i (proj i x)) (read j (proj j y))
  last : ∀ k i j, i.val+j.val = k.val → ∀ a b, pair k i j a b = top k (a*b)
  after : ∀ k i j, k.val < i.val+j.val → ∀ a b, pair k i j a b = 0

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {s : Step} {n m : ℕ} {J : Sector}
variable {x : W.Val (fun _ => R)} {z : W.Val (fun _ => Fin B → F)}

namespace Tape
variable (T : Tape R F D)

def digit (x : R) (i : Fin B) := T.read i (T.proj i x)

def lift (x : R) (z : Fin B → F) (i : Fin B) := T.proj i x - T.top i (z i)

def term (x y : Fin B → F) (k i j : Fin B) : F :=
  if i.val+j.val=k.val then x i*y j else 0

def field (x y : Fin B → F) (k : Fin B) := ∑ i, ∑ j, term x y k i j

def difference (x y : R) (z w : Fin B → F) (k i j : Fin B) :=
  T.pair k i j (T.digit x i) (T.digit y j) - T.top k (term z w k i j)

theorem expand (x y : R) (z w : Fin B → F) (k : Fin B) :
    T.lift (T.mul x y) (field z w) k = ∑ i, ∑ j, T.difference x y z w k i j := by
  simp only [lift,T.identity,difference,digit,field,map_sum,Finset.sum_sub_distrib]

structure Good (W : World L) (J : Sector) (s : Step) (n m : ℕ)
    (x : W.Val (fun _ => R)) (z : W.Val (fun _ => Fin B → F)) : Prop where
  ringType : W.Typed J x
  fieldType : W.Typed J z
  active (i : Fin B) : W.At (up (s.heat n m i)) (fun a b => z a b i)
  base (i : Fin B) : W.At (up (s.bonus m)) (fun a b => z a b i)
  high (i : Fin B) : W.At (up (s.heat n m i+s.bonus m)) (fun a b => T.lift (x a b) (z a b) i)

variable {T}

theorem Good.delta (h : T.Good W J s n m x z) (i : Fin B) :
    W.At (up (s.heat n m i+s.bonus m)) (fun a b => T.digit (x a b) i - z a b i) := by
  have ht := (h.high i).map (fun _ => T.read i)
  exact ht.congr (.of_forall fun _ => funext fun _ => T.shift ..)

theorem Good.digit_at (h : T.Good W J s n m x z) (i : Fin B) :
    W.At (up (s.heat n m i)) (fun a b => T.digit (x a b) i) := by
  have hh := (h.delta i).cool (b := up (s.heat n m i)) (by simpa using s.bonus_nn m)
  exact (hh.add (h.active i)).congr (.of_forall fun _ => funext fun _ => by simp)

theorem Good.digit_base (h : T.Good W J s n m x z) (i : Fin B) :
    W.At (up (s.bonus m)) (fun a b => T.digit (x a b) i) := by
  have hh := (h.delta i).cool (b := up (s.bonus m)) (by simpa using s.heat_nn n m i)
  exact (hh.add (h.base i)).congr (.of_forall fun _ => funext fun _ => by simp)

variable (T)

theorem first_read (hn : 0 < n) (hn' : n ≤ s.K)
    (ht : W.Typed J x) (hz : W.Typed J z) (hs : W.At (up (s.z/s.K)) x)
    (hx : ∀ i : Fin B, i.val < n →
      W.At (up (s.heat n 0 i)) (fun a b => T.digit (x a b) i))
    (he : ∀ a b i, z a b i = if i.val < n then T.digit (x a b) i else 0) :
    T.Good W J s n 0 x z := by
  refine ⟨ht,hz,?_,?_,?_⟩
  · intro i
    by_cases hi : i.val < n
    · exact (hx i hi).congr (.of_forall fun _ => funext fun _ => by simp [he,hi])
    · simp only [he,ite_eq_right hi]
      exact World.at_const ..
  · intro i
    rw [bonus,pow_zero,one_mul]
    exact (hs.map (fun _ x => if i.val < n then T.digit x i else 0)).congr
      (.of_forall fun _ => funext fun _ => (he ..).symm)
  · intro k
    by_cases hk : k.val < n
    · let a (i) (w) (j : {j : Fin B // j < k}) := T.digit (x i w) j
      have hg : W.At (up (s.heat n 0 k+s.bonus 0)) a := by
        refine World.at_pi.mpr fun j => ?_
        have hj : j.val.val < k.val := j.property
        exact (hx j (hj.trans hk)).cool (fun _ => by simpa using s.before hn hn' hk hj)
      refine hg.of_factors (.of_forall fun i v w hw => ?_)
      simp only [lift,he,ite_eq_left hk]
      exact T.previous k _ _ fun j hj => congrFun hw ⟨j,hj⟩
    · have hk' : count n 0 ≤ k.val := by simpa [count] using le_of_not_gt hk
      rw [s.high hn hk',zero_add,bonus,pow_zero,one_mul]
      simp only [lift,he,ite_eq_right hk,map_zero,sub_zero]
      exact hs.map (fun _ => T.proj k)

theorem terminal (h : T.Good W J s n m x z) (d : ℝ)
    (hd : d+(1-(1-s.η)^m)*s.z ≤ s.bonus m) (i : Fin B)
    (hi : Function.Injective (T.top i)) :
    W.At (up (s.z*(1-i.val/(count n m:ℝ))+d)) (fun a b => T.proj i (x a b)) ↔
      W.At (up (s.z*(1-i.val/(count n m:ℝ))+d)) (fun a b => z a b i) := by
  have ht := (h.high i).cool (b := up (s.z*(1-i.val/(count n m:ℝ))+d))
    (fun _ => by simpa using s.required n m i d hd)
  constructor
  · intro hu
    refine (hu.sub ht).of_factors (.of_forall fun a v w hw => hi ?_)
    simpa [lift] using hw
  · intro hz
    exact (ht.add (hz.map (fun _ => T.top i))).congr
      (.of_forall fun _ => funext fun _ => by simp [lift])

end Tape
end Goldbach.Arithmetic.Gradient
end

/-!
# 有限位的一列数位

各层投影只需基数、相容性、最后一位插入和高位消失。
从这些数据构造每个截断的数位双射及任意长度的末位平移公式。
-/

noncomputable section
namespace Goldbach.Arithmetic.Gradient
open Finset
open scoped Classical

structure Radix (R F : Type) [AddCommGroup R] [Field F] (Q : ℕ → Type)
    [∀ b, AddCommGroup (Q b)] where
  proj : ∀ b, R →+ Q b
  top : ∀ b, F →+ Q b
  part : ℕ → F → R
  inj : ∀ b, Function.Injective (top b)
  lead : ∀ b x, proj b (part b x) = top b x
  drop : ∀ {i j}, j < i → ∀ x, proj j (part i x) = 0
  down : ∀ {i j}, j ≤ i → ∀ {x y}, proj i x = proj i y → proj j x = proj j y
  card : ∀ b, Nat.card (Q b) = Nat.card F ^ (b+1)

namespace Radix
variable {R F : Type} [AddCommGroup R] [Field F] [Finite F]
variable {Q : ℕ → Type} [∀ j, AddCommGroup (Q j)] [∀ j, Finite (Q j)] (C : Radix R F Q)
variable {m n : ℕ}

def code (x : Fin n → F) := ∑ i : Fin n, C.part i (x i)

def alphabet (m : ℕ) (x : Fin (m+1) → F) := C.proj m (C.code x)

theorem separate (x y : Fin n → F) (i : Fin n) (h : C.proj i (C.code x) = C.proj i (C.code y))
    (he : ∀ j : Fin n, j < i → x j = y j) : x i = y i := by
  apply C.inj i
  have ht : ∑ j : Fin n, C.proj i (C.part j (x j) - C.part j (y j)) = 0 := by
    simp only [code,map_sum] at h
    simpa only [map_sub,Finset.sum_sub_distrib] using sub_eq_zero.mpr h
  rw [Finset.sum_eq_single_of_mem i (mem_univ _)] at ht
  · simpa only [map_sub,C.lead,sub_eq_zero] using ht
  intro j _ hj
  rcases lt_or_gt_of_ne hj with a|a
  · rw [he j a,sub_self,map_zero]
  · rw [map_sub,C.drop a,C.drop a,sub_self]

theorem inject : Function.Injective (C.alphabet m) := by
  intro x y h
  have step (i : ℕ) : ∀ hi : i < m+1, x ⟨i,hi⟩ = y ⟨i,hi⟩ := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      exact C.separate x y _ (C.down (show i ≤ m by omega) h) fun j hj => ih j hj j.isLt
  exact funext fun i => step i i.isLt

def decode (m : ℕ) : Q m ≃ (Fin (m+1) → F) :=
  (Equiv.ofBijective (C.alphabet m) ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨C.inject,by rw [C.card,Nat.card_fun,Nat.card_fin]⟩)).symm

theorem back (m : ℕ) (x : Q m) : C.proj m (C.code (C.decode m x)) = x :=
  (C.decode m).symm_apply_apply x

def read (m : ℕ) (x : Q m) := C.decode m x (Fin.last m)

def digit (x : R) (m : ℕ) := C.read m (C.proj m x)

theorem prefix_code (x : Fin n → F) (h : m < n) :
    C.alphabet m (fun i => x (Fin.castLE h i)) = C.proj m (C.code x) := by
  unfold alphabet code
  rw [map_sum,map_sum]
  refine Fintype.sum_of_injective _ (Fin.castLE_injective h) _ _ (fun i hi => ?_) (fun _ => rfl)
  apply C.drop
  by_contra! he
  exact hi ⟨⟨i.val,Nat.lt_succ_of_le he⟩,rfl⟩

theorem digit_code (x : Fin n → F) (i : Fin n) :
    C.digit (C.code x) i = x i := by
  unfold digit read
  rw [← C.prefix_code x i.isLt]
  exact congrFun ((C.decode i.val).apply_symm_apply (fun j => x (Fin.castLE i.isLt j))) (Fin.last _)

theorem coords (x : R) (m : ℕ) (i : Fin (m+1)) :
    C.decode m (C.proj m x) i = C.digit x i.val := by
  rw [← C.digit_code (C.decode m (C.proj m x)) i]
  exact congrArg (C.read i) (C.down (Nat.le_of_lt_succ i.isLt) (C.back m _))

theorem split_code (x : Fin (m+1) → F) :
    C.alphabet m x = C.proj m (C.code (fun i : Fin m => x i.castSucc)) +
      C.top m (x (Fin.last m)) := by
  unfold alphabet code
  rw [Fin.sum_univ_castSucc,map_add]
  exact congrArg₂ (· + ·) rfl (C.lead m (x (Fin.last m)))

theorem read_move (x : Q m) (a : F) : C.read m (x-C.top m a) = C.read m x-a := by
  let y := C.decode m x
  let z : Fin (m+1) → F := Fin.snoc (fun i : Fin m => y i.castSucc) (y (Fin.last m)-a)
  have hz : C.alphabet m z = x-C.top m a := by
    have hy : C.alphabet m y = x := C.back m x
    rw [C.split_code] at hy
    rw [C.split_code]
    simp only [z,Fin.snoc_castSucc,Fin.snoc_last,map_sub]
    rw [← add_sub_assoc,hy]
  rw [← hz]
  have he : C.decode m (C.alphabet m z) = z := (C.decode m).apply_symm_apply z
  unfold read
  rw [he]
  exact Fin.snoc_last ..

theorem restore (x : R) (m : ℕ) :
    C.proj m (C.code (fun i : Fin (m+1) => C.digit x i)) = C.proj m x := by
  simp_rw [← C.coords x m]
  exact C.back m _

theorem reduced (x : R) (m : ℕ) :
    C.proj m x - C.top m (C.digit x m) =
      C.proj m (C.code (fun i : Fin m => C.digit x i)) := by
  have h := C.split_code (fun i : Fin (m+1) => C.digit x i)
  unfold alphabet at h
  rw [C.restore] at h
  exact sub_eq_iff_eq_add.mpr h

theorem previous (x y : R) (m : ℕ) (he : ∀ i < m, C.digit x i = C.digit y i) :
    C.proj m x-C.top m (C.digit x m) = C.proj m y-C.top m (C.digit y m) := by
  rw [C.reduced,C.reduced]
  exact congrArg (fun z => C.proj m (C.code z)) (funext fun i : Fin m => he i i.isLt)

theorem full (x : R) (h : m < n) :
    C.proj m (C.code (fun i : Fin n => C.digit x i)) = C.proj m x := by
  rw [← C.prefix_code _ h]
  exact C.restore x m

theorem agrees (x y : R) (m : ℕ) :
    C.proj m x = C.proj m y ↔ ∀ i ≤ m, C.digit x i = C.digit y i := by
  refine ⟨fun h i hi => congrArg (C.read i) (C.down hi h),fun he => ?_⟩
  calc
    _ = _ := (C.restore x m).symm
    _ = C.proj m (C.code (fun i : Fin (m+1) => C.digit y i)) :=
      congrArg (fun z => C.proj m (C.code z))
        (funext fun i : Fin (m+1) => he i (Nat.le_of_lt_succ i.isLt))
    _ = _ := C.restore y m

end Radix
end Goldbach.Arithmetic.Gradient
end

/-!
# 保留一位误差的卷积

对一份未知的实际截断，使用最后一位消去后的读数。
父节点只需加法、固定群同态以及在两侧单独可读的函数。
-/

noncomputable section
namespace Goldbach.Arithmetic.Gradient.Tape
open OAI.NumberTheory.Beal ProbeCalculus Cone Filter Finset Step
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {G : Type} [Finite G] [AddCommGroup G] {g : Angle}

def view (L : Series u) (g : Angle) (G : Type) [Finite G] [AddCommGroup G] (t : ℝ) : Probe L g.all (fun _ => G) :=
  Probe.mask (I := g.all) g.mid 0 (up t)

theorem peel {x y : W.Val (fun _ => G)} {H t : ℝ}
    (hy : W.Typed g.mid y) (ht : t ≤ H)
    (hd : W.Has (view L g G H) (x-y)) (hx : W.Has (view L g G t) x) :
    W.At (up t) y := by
  have hv : W.Has (Probe.tap (up t) : Probe L g.mid _) y :=
    (World.has_focus_iff g.mid_le (Probe.tap_mono fun _ _ => by simpa using ht) hy hd).mp hx
  exact (World.has_tap.mp hv).2

variable {R F : Type} [AddCommGroup R] [Field F] [Finite F]
variable {B : ℕ} {D : Fin B → Type} [∀ j, Finite (D j)] [∀ j, AddCommGroup (D j)]
variable {T : Tape R F D} {s : Step} {n m : ℕ}
variable {x y o : W.Val (fun _ => R)}
variable {z w p : W.Val (fun _ => Fin B → F)}
variable (u₁ : T.Good W g.left s n m x z) (u₂ : T.Good W g.right s n m y w)
variable (he : g.η = s.η) (hn : 0 < n)
variable (hs : count n (m+1) ≤ s.K)

include u₁ u₂ he hn in
theorem field_top (k : Fin B) :
    W.Has (view L g F (s.heat n (m+1) k)) (fun a b => field (z a b) (w a b) k) := by
  refine Fresh.sum_vals (x := fun i a b => ∑ j, term (z a b) (w a b) k i j) fun i =>
    Fresh.sum_vals (x := fun j a b => term (z a b) (w a b) k i j) fun j => ?_
  by_cases h : i.val+j.val=k.val
  · simp only [term,ite_eq_left h]
    exact Fresh.meet (g := g) (s.heat_nn ..) (s.heat_nn ..)
      (u₁.fieldType.map fun _ z => z i) (u₂.fieldType.map fun _ w => w j)
      (u₁.active i) (u₂.active j)
      (by rw [he,← h]; exact s.balance hn ..) (· * ·)
  · simp only [term,ite_eq_right h]
    exact World.has_zero

include u₁ u₂ he in
theorem field_base (k : Fin B) :
    W.Has (view L g F (s.bonus (m+1))) (fun a b => field (z a b) (w a b) k) := by
  refine Fresh.sum_vals (x := fun i a b => ∑ j, term (z a b) (w a b) k i j) fun i =>
    Fresh.sum_vals (x := fun j a b => term (z a b) (w a b) k i j) fun j => ?_
  by_cases h : i.val+j.val=k.val
  · simp only [term,ite_eq_left h]
    exact Fresh.meet (g := g) (s.bonus_nn m) (s.bonus_nn m)
      (u₁.fieldType.map fun _ z => z i) (u₂.fieldType.map fun _ w => w j)
      (u₁.base i) (u₂.base j) (by rw [he]; exact s.share_base m) (· * ·)
  · simp only [term,ite_eq_right h]
    exact World.has_zero

include u₁ u₂ he hn in
theorem exact_pair (k i j : Fin B) (h : i.val+j.val=k.val) :
    W.Has (view L g (D k) (s.heat n (m+1) k+s.bonus (m+1)))
      (fun a b => T.difference (x a b) (y a b) (z a b) (w a b) k i j) := by
  have tx := u₁.ringType.map (fun _ x => T.digit x i)
  have ty := u₂.ringType.map (fun _ y => T.digit y j)
  have tz := u₁.fieldType.map (fun _ z => z i)
  have tw := u₂.fieldType.map (fun _ w => w j)
  have h₁ : s.heat n (m+1) k+s.bonus (m+1) ≤
      (1-g.η)/2 * (s.heat n m i+s.bonus m+s.heat n m j) := by
    rw [he,← h]
    exact s.share_left hn ..
  have h₂ : s.heat n (m+1) k+s.bonus (m+1) ≤
      (1-g.η)/2 * (s.heat n m i+(s.heat n m j+s.bonus m)) := by
    rw [he,← h]
    exact s.share_right hn ..
  have ha := Fresh.meet (g := g) (add_nonneg (s.heat_nn n m i) (s.bonus_nn _))
    (s.heat_nn n m j) (tx.sub tz) ty (u₁.delta i) (u₂.digit_at j) h₁
    (fun a b => T.top k (a*b))
  have hb := Fresh.meet (g := g) (s.heat_nn n m i) (add_nonneg (s.heat_nn n m j) (s.bonus_nn _))
    tz (ty.sub tw) (u₁.active i) (u₂.delta j) h₂ (fun a b => T.top k (a*b))
  refine (ha.add hb).congr (.of_forall fun _ => funext fun _ => ?_)
  simp only [Pi.add_apply,Pi.sub_apply,difference,T.last k i j h,term,ite_eq_left h,← map_add,← map_sub]
  congr 1
  ring

include u₁ u₂ he hn hs in
theorem lower_pair (k i j : Fin B) (h : i.val+j.val<k.val) :
    W.Has (view L g (D k) (s.heat n (m+1) k+s.bonus (m+1)))
      (fun a b => T.difference (x a b) (y a b) (z a b) (w a b) k i j) := by
  have tx := u₁.ringType.map (fun _ x => T.digit x i)
  have ty := u₂.ringType.map (fun _ y => T.digit y j)
  simp only [difference,term,ite_eq_right h.ne,map_zero,sub_zero]
  by_cases hk : k.val < count n (m+1)
  · exact Fresh.meet (g := g) (s.heat_nn n m i) (s.heat_nn n m j) tx ty
      (u₁.digit_at i) (u₂.digit_at j) (by rw [he]; exact s.carry hn hs hk h) (T.pair k i j)
  · rw [s.high hn (le_of_not_gt hk),zero_add]
    exact Fresh.meet (g := g) (s.bonus_nn m) (s.bonus_nn m) tx ty
      (u₁.digit_base i) (u₂.digit_base j) (by rw [he]; exact s.share_base m) (T.pair k i j)

include u₁ u₂ he hn hs in
theorem mixed (k : Fin B) :
    W.Has (view L g (D k) (s.heat n (m+1) k+s.bonus (m+1))) (fun a b =>
      T.lift (T.mul (x a b) (y a b)) (field (z a b) (w a b)) k) := by
  simp only [T.expand]
  refine Fresh.sum_vals (x := fun i a b => ∑ j,
    T.difference (x a b) (y a b) (z a b) (w a b) k i j) fun i =>
    Fresh.sum_vals (x := fun j a b => T.difference (x a b) (y a b) (z a b) (w a b) k i j)
      fun j => ?_
  rcases lt_trichotomy (i.val+j.val) k.val with ht|ht|ht
  · exact lower_pair u₁ u₂ he hn hs k i j ht
  · exact exact_pair u₁ u₂ he hn k i j ht
  · simp only [difference,T.after k i j ht,term,ite_eq_right ht.ne',map_zero,sub_zero]
    exact World.has_zero

include u₁ u₂ he hn hs in
theorem join {H : ℝ} (hH : 2*s.z ≤ H) (ho : W.Typed g.mid o) (hp : W.Typed g.mid p)
    (hv : ∀ k, W.Has (view L g (D k) H) (fun a b =>
      T.proj k (T.mul (x a b) (y a b)) - T.proj k (o a b)))
    (hu : ∀ k, W.Has (view L g F H) (fun a b => field (z a b) (w a b) k - p a b k)) :
    T.Good W g.mid s n (m+1) o p := by
  have hc (k : Fin B) := (s.safe n (m+1) k).trans hH
  refine ⟨ho,hp,?_,?_,?_⟩
  · intro k
    exact peel (hp.map fun _ p => p k)
      ((le_add_of_nonneg_right (s.bonus_nn _)).trans (hc k)) (hu k) (field_top u₁ u₂ he hn k)
  · intro k
    exact peel (hp.map fun _ p => p k)
      ((le_add_of_nonneg_left (s.heat_nn _ _ _)).trans (hc k)) (hu k) (field_base u₁ u₂ he k)
  · intro k
    refine peel (ho.map₂ hp fun _ o p => T.lift o p k) (hc k) ?_ (mixed u₁ u₂ he hn hs k)
    refine ((hv k).sub ((hu k).mask_map g.mid_le (fun _ => T.top k))).congr
      (.of_forall fun _ => funext fun _ => ?_)
    simp only [Pi.sub_apply,map_sub,lift]
    abel

end Goldbach.Arithmetic.Gradient.Tape
end

noncomputable section
namespace Goldbach.Arithmetic.Joint
open OAI.NumberTheory.Beal ProbeCalculus Cone Filter Finset
open Real (log)
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} (L : Series u)
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {I : Type} [Fintype I] (F : I → Type) [∀ p, Field (F p)] [∀ p, Finite (F p)]
variable (n : I → ℕ) (g : Angle) (h : ℝ)

abbrev Word := ∀ p, Fin (n p) → F p
def next (n : I → ℕ) (p : I) := 2*n p-1

def pair (x y : Word F n) (p : I) (a : Bool × Fin (n p)) : F p :=
  if a.1 then y p a.2 else x p a.2

def product (x y : Word F n) : Word F (next n) :=
  fun p i => Segre.coeff (pair F n x y p) i

def earn (p : I) :=
  h*g.ω*log (Nat.card (F p))*(2*(n p:ℝ)*(1-10*g.η)-√(2*(n p:ℝ)))

def pay (p : I) := 3*h*g.ω*log (Nat.card (F p))*(2*(n p:ℝ))

variable (f : ∀ p : I, X → Bool × Fin (n p) → F p)
variable (hf : ∀ p i, A.Typed (Fresh.tags g (n p) i) (fun x => f p x i))

def input (A : Env X) (p : I) : Read L (fun _ => A) :=
  Read.tap (up (3*h)) (fun _ => f p)

def output (A : Env X) (p : I) : Read L (fun _ => A) :=
  Fresh.fieldRead L g h (f p)

include hf in
theorem batch (hh : 0 ≤ h) (hs : Segre.Saturated L) (s : Finset I)
    (R : Read L (fun _ => A)) :
    (R ⊔ s.sup (input L F n h f A)).cost + Asymptotic.const u (∑ p ∈ s, earn F n g h p) ≤
    (R ⊔ s.sup (output L F n g h f A)).cost + Asymptotic.const u (∑ p ∈ s, pay F n g h p) := by
  induction s using Finset.induction_on generalizing R with
  | empty => simp
  | insert i s hi ih =>
    let x := input L F n h f A
    let y := output L F n g h f A
    have ha : (R ⊔ (x i ⊔ s.sup x)).cost + Asymptotic.const u (earn F n g h i) ≤
        (R ⊔ y i ⊔ s.sup x).cost + Asymptotic.const u (pay F n g h i) := by
      rw [← sup_assoc,sup_right_comm,sup_right_comm R (y i)]
      exact Fresh.loss L g h (f i) (hf i) hh (R ⊔ s.sup x) hs
    have hb := ih (R ⊔ y i)
    rw [Finset.sup_insert,Finset.sup_insert,Finset.sum_insert hi,Finset.sum_insert hi,
      map_add,map_add,← add_assoc,← add_assoc]
    refine (add_le_add ha le_rfl).trans ?_
    simp only [add_right_comm _ (Asymptotic.const u (pay F n g h i)) _]
    exact add_le_add (by simpa only [sup_assoc,y] using hb) le_rfl

variable (x y : X → Word F n)
variable (hx : A.Typed g.left x) (hy : A.Typed g.right y)

def columns (p : I) (z : X) := pair F n (x z) (y z) p

include hx hy in
theorem tags (p : I) (i : Bool × Fin (n p)) :
    A.Typed (Fresh.tags g (n p) i) (fun z => columns F n x y p z i) := by
  rcases i with ⟨(_|_),i⟩
  · exact hx.post fun z => z p i
  · exact hy.post fun z => z p i

include hx hy in
theorem typed :
    A.Typed g.all (fun z => product F n (x z) (y z)) := by
  intro z z' he
  exact congrArg₂ (product F n) (hx.mono g.left_le he) (hy.mono g.right_le he)

theorem left_all (A : Env X) :
    univ.sup (input L F n h (columns F n x y) A) =
      Read.tap (up (3*h)) (fun _ z => (x z,y z)) := by
  refine Read.ext fun W z hz => ?_
  simp only [input,World.sees_finset_sup,mem_univ,forall_true_left,World.sees_tap,hz,true_and]
  constructor
  · intro h
    have hp := World.at_pi.mpr h
    refine hp.of_factors (.of_forall fun i v w hw => ?_)
    exact Prod.ext (funext fun p => funext fun j => congrFun (congrFun hw p) (false,j))
      (funext fun p => funext fun j => congrFun (congrFun hw p) (true,j))
  · intro h p
    exact h.map fun _ a => pair F n a.1 a.2 p

include hx hy in
theorem right_all :
    univ.sup (output L F n g h (columns F n x y) A) =
      Slice.cut L g.cut A h (fun z => product F n (x z) (y z)) := by
  refine Read.ext fun W z hz => ?_
  have ht := tags F n g x y hx hy
  have hu := typed F n g x y hx hy
  simp only [output,Fresh.fieldRead,World.sees_finset_sup,mem_univ,forall_true_left,
    Slice.reduce L g.cut _ hu,hz,true_and]
  unfold Slice.mask
  refine Iff.trans ?_ (World.has_mask_pi (X := fun p _ => Fin (next n p) → F p)
    (a := 0) (b := up h) g.mid_le (fun i w => product F n (x (z i w)) (y (z i w)))).symm
  refine forall_congr' fun p => ?_
  refine Iff.trans ?_ (World.has_mask_pi (κ := Fin (next n p)) (X := fun _ _ => F p)
    (a := 0) (b := up h) g.mid_le (fun i w => product F n (x (z i w)) (y (z i w)) p)).symm
  refine forall_congr' fun i => ?_
  rw [World.sees_read (.of_forall fun _ => Fresh.typed g _ (ht p) i),and_iff_right hz]
  rfl

include hx hy in
theorem bundle (hh : 0 ≤ h) (hs : Segre.Saturated L) (R : Read L (fun _ => A)) :
    (R ⊔ Read.tap (up (3*h)) (fun _ z => (x z,y z))).cost +
      Asymptotic.const u (∑ p, earn F n g h p) ≤
    (R ⊔ Slice.cut L g.cut A h (fun z => product F n (x z) (y z))).cost +
      Asymptotic.const u (∑ p, pay F n g h p) := by
  have hb := batch L F n g h (columns F n x y) (tags F n g x y hx hy) hh hs univ R
  rwa [left_all,right_all L F n g h x y hx hy] at hb

end Goldbach.Arithmetic.Joint
end

/-!
# 在整数环上实现截断乘法

δ 在事先指定的素位有阶一。坐标按 T 的幂排列，T^q = δ。
末位插入采用公开 Width.Low 的代数证明，在这里允许外部指定同一个 δ。
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
namespace Goldbach.Arithmetic.Gradient
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Width NumberField Finset IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

structure LocalDigits (v : FinPlace K) (δ : 𝓞 K) : Prop where
  uniform : v.intValuation δ = WithZero.exp (-1)

namespace LocalDigits
variable {v : FinPlace K} {δ : 𝓞 K} (h : LocalDigits v δ)

def Residue (v : FinPlace K) (b : ℕ) := 𝓞 K ⧸ v.asIdeal ^ (b+1)
deriving CommRing

instance (v : FinPlace K) (b : ℕ) : Finite (Residue v b) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero _ v.ne_bot)

def project (v : FinPlace K) (b : ℕ) : 𝓞 K →+* Residue v b :=
  Ideal.Quotient.mk _

theorem size (v : FinPlace K) (b : ℕ) :
    Nat.card (Residue v b) = Nat.card (Res v) ^ (b+1) := by
  rw [Nat.card_eq_fintype_card (α := Res v),Res.card,← map_pow]
  exact (Ideal.absNorm_eq_natCard _).symm

theorem vanishes {i : ℕ} {x : 𝓞 K} :
    project v i x = 0 ↔ x ∈ v.asIdeal^(i+1) := Ideal.Quotient.eq_zero_iff_mem

theorem down {i j : ℕ} (he : j ≤ i) {x y : 𝓞 K} (hx : project v i x = project v i y) :
    project v j x = project v j y := by
  rw [← sub_eq_zero,← map_sub,vanishes] at hx ⊢
  exact Ideal.pow_le_pow_right (Nat.add_le_add_right he 1) hx

include h

theorem valuation (b : ℕ) : v.intValuation (δ^b) = WithZero.exp (-(b:ℤ)) := by
  rw [map_pow,h.uniform]
  simp

theorem power (b : ℕ) : δ^b ∈ v.asIdeal ^ b :=
  (v.intValuation_le_pow_iff_mem ..).mp (h.valuation b).le

theorem lead (b : ℕ) (x : 𝓞 K) :
    project v b (δ^b*x) = 0 ↔ Res.red v x = 0 := by
  rw [vanishes,← HeightOneSpectrum.intValuation_le_pow_iff_mem,map_mul,
    h.valuation,Nat.cast_add,neg_add,WithZero.exp_add,mul_le_mul_iff_right₀ WithZero.exp_pos,
    HeightOneSpectrum.intValuation_le_pow_iff_mem,pow_one,Res.red_eq_zero]

def insert (b : ℕ) : Res v →+ Residue v b :=
  (Res.red v).toAddMonoidHom.liftOfSurjective (Res.red_surjective _)
    ⟨(project v b).toAddMonoidHom.comp (AddMonoidHom.mulLeft (δ^b)),
      fun _ => (h.lead b _).mpr⟩

theorem insert_red (b : ℕ) (x : 𝓞 K) :
    h.insert b (Res.red v x) = project v b (δ^b*x) :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..

theorem inj (b : ℕ) : Function.Injective (h.insert b) := by
  rw [injective_iff_map_eq_zero]
  intro y
  obtain ⟨x,rfl⟩ := Res.red_surjective v y
  rw [h.insert_red]
  exact (h.lead ..).mp

theorem zero {i j : ℕ} (hij : j < i) (x : 𝓞 K) : project v j (δ^i*x) = 0 := by
  rw [vanishes]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right hij (h.power i))

omit h in
def rep (v : FinPlace K) (a : Res v) : 𝓞 K := (Res.red_surjective v a).choose

omit h in
theorem red_rep (v : FinPlace K) (a : Res v) : Res.red v (rep v a) = a :=
  (Res.red_surjective v a).choose_spec

def radix : Radix (𝓞 K) (Res v) (Residue v) where
  proj j := (project v j).toAddMonoidHom
  top := h.insert
  part i x := δ^i * rep v x
  inj := h.inj
  lead j a := by
    have he := h.insert_red j (rep v a)
    rw [red_rep] at he
    exact he.symm
  drop h' a := h.zero h' _
  down he := down he
  card := size v

end LocalDigits
end Goldbach.Arithmetic.Gradient
end

noncomputable section
namespace Goldbach.Arithmetic.Gradient.LocalDigits
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Width NumberField Finset IsDedekindDomain
open scoped Classical Matrix

variable {K : Type} [Field K] [NumberField K] {q r : ℕ}
variable {v : FinPlace K} {δ : 𝓞 K} (h : LocalDigits v δ)
variable (S : Stage K q)

def level (i : Fin (r*q)) : Fin r := (finProdFinEquiv.symm i).1

def slot (i : Fin (r*q)) : Fin q := (finProdFinEquiv.symm i).2

theorem at_level (i : Fin r) (j : Fin q) :
    level (finProdFinEquiv (i,j)) = i := by simp [level]

theorem at_slot (i : Fin r) (j : Fin q) :
    slot (finProdFinEquiv (i,j)) = j := by simp [slot]

theorem full_sum {M : Type} [AddCommMonoid M] (f : Fin (r*q) → M) :
    ∑ i, f i = ∑ j : Fin q, ∑ i : Fin r, f (finProdFinEquiv (i,j)) := by
  rw [← Equiv.sum_comp (finProdFinEquiv (m := r) (n := q)) f,Fintype.sum_prod_type,
    Finset.sum_comm]

def pair (v : FinPlace K) (k i j : Fin (r*q)) (a b : Res v) :=
  project v (level k) (twist S (slot k) (slot i) (slot j) *
    ((S.δ^(level i).val * rep v a) * (S.δ^(level j).val * rep v b)))

theorem wrap (k i j : Fin (r*q)) :
    ∃ c : ℕ, (i.val+j.val)/q = (level i).val+(level j).val+c ∧
      twist S (slot k) (slot i) (slot j) =
        if Nat.mod (i.val+j.val) q = Nat.mod k.val q then S.δ^c else 0 := by
  have hq : 0 < q := Nat.zero_lt_of_lt (slot k).isLt
  refine ⟨if q ≤ Nat.mod i.val q + Nat.mod j.val q then 1 else 0, Nat.add_div hq, ?_⟩
  have hr : Nat.mod k.val q < q := Nat.mod_lt k.val hq
  change (if Nat.mod i.val q + Nat.mod j.val q = Nat.mod k.val q then 1 else
      if Nat.mod i.val q + Nat.mod j.val q = Nat.mod k.val q + q then S.δ else 0) = _
  have ha : Nat.mod (i.val+j.val) q = Nat.mod i.val q + Nat.mod j.val q -
      (if Nat.mod i.val q+Nat.mod j.val q<q then 0 else q) := Nat.add_mod_eq_sub
  rw [ha]
  by_cases hc : Nat.mod i.val q+Nat.mod j.val q < q
  · simp [hc,not_le.mpr hc, show Nat.mod i.val q+Nat.mod j.val q ≠ Nat.mod k.val q+q by omega]
  · have he : Nat.mod i.val q + Nat.mod j.val q - q = Nat.mod k.val q ↔
        Nat.mod i.val q + Nat.mod j.val q = Nat.mod k.val q + q := by omega
    simp [hc,le_of_not_gt hc,he,show Nat.mod i.val q+Nat.mod j.val q ≠ Nat.mod k.val q by omega]

theorem put (k i j : Fin (r*q)) (a b : Res v) :
    pair S v k i j a b =
      if Nat.mod (i.val+j.val) q = Nat.mod k.val q
      then project v (level k) (S.δ^((i.val+j.val)/q) * (rep v a * rep v b)) else 0 := by
  obtain ⟨c,hc,ht⟩ := wrap S k i j
  rw [pair,ht,hc,pow_add,pow_add]
  split
  · congr 1
    ring
  · simp

include h

theorem at_top (hs : S.δ = δ) (k i j : Fin (r*q)) (hij : i.val+j.val=k.val)
    (a b : Res v) : pair S v k i j a b = h.insert (level k) (a*b) := by
  rw [put,hij,ite_eq_left rfl,hs]
  have he := h.insert_red (level k) (rep v a * rep v b)
  rw [map_mul,red_rep,red_rep] at he
  exact he.symm

theorem past (hs : S.δ = δ) (k i j : Fin (r*q)) (hij : k.val < i.val+j.val)
    (a b : Res v) : pair S v k i j a b = 0 := by
  rw [put,hs]
  split
  · rename_i he
    refine h.zero (show k.val/q < (i.val+j.val)/q from ?_) _
    by_contra! hl
    have hm := Nat.mul_le_mul_left q hl
    have h₁ : Nat.mod k.val q + q*(k.val/q) = k.val := Nat.mod_add_div k.val q
    have h₂ : Nat.mod (i.val+j.val) q+q*((i.val+j.val)/q) = i.val+j.val :=
      Nat.mod_add_div (i.val+j.val) q
    omega
  · rfl

def word (x : Fin q → 𝓞 K) (i : Fin (r*q)) :=
  h.radix.digit (x (slot i)) (level i)

omit h in
theorem same (i j : Fin (r*q)) (a : Fin r)
    (he : a.val < (level i).val) (hs : slot j = slot i) (ha : level j = a) :
    j < i := by
  have e₁ : j.val = (slot j).val + q*(level j).val :=
    (congrArg Fin.val (finProdFinEquiv.apply_symm_apply j)).symm
  have e₂ : i.val = (slot i).val + q*(level i).val :=
    (congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)).symm
  rw [hs,ha] at e₁
  have hq := (slot i).isLt
  have ht := Nat.mul_lt_mul_of_pos_left he (show 0 < q by omega)
  change j.val < i.val
  omega

theorem previous (i : Fin (r*q)) (x y : Fin q → 𝓞 K)
    (he : ∀ j < i, h.word x j = h.word y j) :
    project v (level i) (x (slot i)) - h.insert (level i) (h.word x i) =
      project v (level i) (y (slot i)) - h.insert (level i) (h.word y i) := by
  refine h.radix.previous _ _ _ fun a ha => ?_
  let d : Fin r := ⟨a,ha.trans (level i).isLt⟩
  let j := finProdFinEquiv (d,slot i)
  have hp := he j (same i j d ha (at_slot ..) (at_level ..))
  rw [word,word,show slot j = slot i from at_slot ..,show level j = d from at_level ..] at hp
  exact hp

theorem expand_clip (x : 𝓞 K) (a : Fin r) :
    project v a x = ∑ b : Fin r, project v a (δ^b.val * rep v (h.radix.digit x b)) := by
  have he := h.radix.full x a.isLt
  unfold Radix.code at he
  rw [map_sum] at he
  exact he.symm

theorem product (hs : S.δ = δ) (k : Fin (r*q)) (x y : Fin q → 𝓞 K) :
    project v (level k) (S.mul x y (slot k)) =
      ∑ i, ∑ j, pair S v k i j (h.word x i) (h.word y j) := by
  rw [Width.mul_sum,map_sum,full_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  simp_rw [full_sum (q := q) (r := r)]
  rw [Finset.sum_comm (f := fun d : Fin r => fun b : Fin q =>
    ∑ e : Fin r, pair S v k (finProdFinEquiv (d,a)) (finProdFinEquiv (e,b))
      (h.word x (finProdFinEquiv (d,a))) (h.word y (finProdFinEquiv (e,b))))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul,map_mul,h.expand_clip (x a) (level k),h.expand_clip (y b) (level k)]
  simp only [Finset.sum_mul,Finset.mul_sum,pair,word,at_level,at_slot,map_mul,hs]
  exact Finset.sum_comm

def tape (r : ℕ) (hs : S.δ = δ) : Tape (Fin q → 𝓞 K) (Res v)
    (fun k : Fin (r*q) => Residue v (level k)) where
  proj k := (project v (level k)).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ (slot k))
  top k := h.insert (level k)
  read k := h.radix.read (level k)
  mul := S.mul
  pair := pair S v
  shift k _ _ := h.radix.read_move _ _
  previous := h.previous
  identity := h.product S hs
  last := h.at_top S hs
  after := h.past S hs

theorem tape_inj (r : ℕ) (hs : S.δ = δ) (i : Fin (r*q)) :
    Function.Injective ((h.tape S r hs).top i) := h.inj _

theorem slots (r : ℕ) (hs : S.δ = δ) (x y : Fin q → 𝓞 K) :
    (∀ i, (h.tape S r hs).digit x i = (h.tape S r hs).digit y i) ↔
    ∀ j, x j-y j ∈ v.asIdeal^r := by
  constructor
  · intro he j
    cases r with
    | zero => simp
    | succ r =>
      rw [← vanishes,map_sub,sub_eq_zero]
      apply (h.radix.agrees _ _ r).mpr
      intro b hb
      let t : Fin (r+1) := ⟨b,Nat.lt_succ_of_le hb⟩
      have hw : h.word x (finProdFinEquiv (t,j)) = h.word y (finProdFinEquiv (t,j)) := he _
      rw [word,word,at_level,at_slot] at hw
      exact hw
  · intro hd i
    change h.word x i = h.word y i
    apply congrArg (h.radix.read (level i))
    change project v (level i) _ = project v (level i) _
    rw [← sub_eq_zero,← map_sub,vanishes]
    exact Ideal.pow_le_pow_right (level i).isLt (hd _)

end Goldbach.Arithmetic.Gradient.LocalDigits
end

noncomputable section
namespace Goldbach.Arithmetic.Gradient.LocalDigits
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Width NumberField Finset IsDedekindDomain
open scoped Classical Matrix

variable {K : Type} [Field K] [NumberField K] {q r m : ℕ}
variable {v : FinPlace K} {δ : 𝓞 K} (h : LocalDigits v δ)
variable (S : Stage K q)

theorem common (Z : Finset (FinPlace K)) :
    ∃ δ : 𝓞 K, ∀ w ∈ Z, LocalDigits w δ := by
  choose x hx using fun w : FinPlace K => w.intValuation_exists_uniformizer
  obtain ⟨y,hy⟩ := exists_forall_sub_mem_ideal (s := Z) (fun w => w.asIdeal) (fun _ => 2)
    (fun i _ => i.prime) (fun i _ j _ he e => he (HeightOneSpectrum.ext e)) (fun i => x i)
  refine ⟨y,fun w hw => ⟨?_⟩⟩
  rw [← hx w]
  apply Valuation.map_eq_of_sub_lt
  rw [hx w]
  exact ((w.intValuation_le_pow_iff_mem _ 2).mpr (hy w hw)).trans_lt
    (WithZero.exp_lt_exp.mpr (by decide))

include h

theorem shorter (hm : m*q ≤ r*q) (x : Fin q → 𝓞 K) (i : Fin (m*q)) :
    h.word (r := r) x (Fin.castLE hm i) = h.word (r := m) x i := rfl

theorem truncated (hs : S.δ = δ) (hm : m*q ≤ r*q) (x y : Fin q → 𝓞 K)
    (he : ∀ i : Fin (m*q),
      (h.tape S r hs).digit x (Fin.castLE hm i) = (h.tape S r hs).digit y (Fin.castLE hm i)) :
    ∀ j, x j-y j ∈ v.asIdeal^m :=
  (h.slots S m hs x y).mp fun i => he i

theorem red_zero {x y : 𝓞 K} (he : h.radix.digit x 0 = h.radix.digit y 0) :
    Res.red v x = Res.red v y := by
  have hu := (h.radix.agrees x y 0).mpr (fun i hi => by rwa [Nat.eq_zero_of_le_zero hi])
  change project v 0 x = project v 0 y at hu
  rw [← sub_eq_zero,← map_sub,vanishes,zero_add,pow_one] at hu
  rwa [← sub_eq_zero,← map_sub,Res.red_eq_zero]

theorem auxiliary (hs : S.δ = δ) (hm : m ≤ r*q) (x y : Fin q → 𝓞 K)
    (he : ∀ i : Fin m,
      (h.tape S r hs).digit x (Fin.castLE hm i) = (h.tape S r hs).digit y (Fin.castLE hm i))
    (j : Fin q) (hj : j.val < m) : Res.red v (x j) = Res.red v (y j) := by
  have hr : 0 < r := Nat.pos_of_mul_pos_right ((Nat.zero_lt_of_lt hj).trans_le hm)
  let a : Fin r := ⟨0,hr⟩
  have ha : Fin.castLE hm ⟨j.val,hj⟩ = finProdFinEquiv (a,j) := by
    apply Fin.ext
    change j.val = j.val+q*0
    simp
  have hw := he ⟨j.val,hj⟩
  rw [ha] at hw
  change h.word x (finProdFinEquiv (a,j)) = h.word y (finProdFinEquiv (a,j)) at hw
  rw [word,word,at_level,at_slot] at hw
  exact h.red_zero hw

end Goldbach.Arithmetic.Gradient.LocalDigits
end

/-!
# 任意素幂前缀上的独立字母

The power estimates follow OpenAI/math d8a83e95f2784780115951f4e26343f0de305676,
OAI/NumberTheory/Beal/Width/Setup.lean, Apache-2.0.
SPDX-License-Identifier: Apache-2.0
Use the given spherical code once. Every low alphabet has its own modulus.
-/

noncomputable section
namespace Goldbach.Arithmetic.Launch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Width Finset Module Matrix
open Real (log exp)
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {q D l : ℕ}
variable {v : FinPlace K} (A : Shape v D q)

theorem raise {x : Fin q → 𝓞 K} (hx : ∀ i, (D:𝓞 K)^l ∣ x i) (j : Fin q) :
    (D:𝓞 K)^(l+1) ∣ (A.M *ᵥ x) j - x j := by
  choose y hy using hx
  have he : x = (D:𝓞 K)^l • y := funext hy
  rw [he,mulVec_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← mul_sub,pow_succ]
  exact mul_dvd_mul_left _ ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (A.sub_dvd y j))

theorem inverse {x : Fin q → 𝓞 K} (hx : ∀ i, (D:𝓞 K)^l ∣ (A.M *ᵥ x) i) :
    ∀ j, (D:𝓞 K)^l ∣ x j := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hy := ih fun i => (pow_dvd_pow (D:𝓞 K) (Nat.le_succ _)).trans (hx i)
    intro j
    simpa using dvd_sub (hx j) (raise A hy j)

variable {V : Type} [Fintype V] (B : Basis V ℤ (𝓞 K))

abbrev Args (l : ℕ) := (Fin A.d → Res v) × (Fin q → ModO K (D^l))

def signal (x : Args A l) (j : Fin q) :=
  ((D^l:ℕ):𝓞 K) * A.sig x.1 j + ModO.rep B (x.2 j)

theorem low (x : Args A l) (j : Fin q) :
    modO (D^l) (signal A B x j) = x.2 j := by
  rw [signal,map_add,map_mul,map_natCast,ModO.cast_self,zero_mul,zero_add,ModO.modO_rep]

theorem high (x y : Args A l) (h : x.2 = y.2) (i : Fin q) :
    Res.red v ((A.M *ᵥ signal A B x) i) - Res.red v ((A.M *ᵥ signal A B y) i) =
      ((D^l:ℕ):Res v) * (if hi : i.val < A.d then x.1 ⟨i,hi⟩ - y.1 ⟨i,hi⟩ else 0) := by
  have hw (z : Args A l) : signal A B z =
      ((D^l:ℕ):𝓞 K) • A.sig z.1 + fun j => ModO.rep B (z.2 j) := rfl
  rw [hw,hw,h]
  simp only [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,
    map_natCast,A.target,add_sub_add_right_eq_sub,← mul_sub]
  split <;> simp

theorem separates (hD : (D : Res v) ≠ 0) {x y : Args A l}
    (hlo : ∀ j, (D:𝓞 K)^l ∣ (A.M *ᵥ signal A B x) j - (A.M *ᵥ signal A B y) j)
    (hhi : ∀ i : Fin q, i.val < A.d →
      Res.red v ((A.M *ᵥ signal A B x) i) = Res.red v ((A.M *ᵥ signal A B y) i)) :
    x = y := by
  have hd : ∀ j, (D:𝓞 K)^l ∣ (A.M *ᵥ (signal A B x - signal A B y)) j := by
    simpa only [mulVec_sub,Pi.sub_apply] using hlo
  have hxy : x.2 = y.2 := by
    funext j
    rw [← low A B x,← low A B y,← sub_eq_zero,← map_sub,modO_eq_zero,Nat.cast_pow]
    exact inverse A hd j
  refine Prod.ext ?_ hxy
  funext i
  let j : Fin q := ⟨i.val,by have := A.len; omega⟩
  have hj : j.val < A.d := i.isLt
  have he := high A B x y hxy j
  rw [hhi j hj,sub_self,dite_eq_left hj,Nat.cast_pow] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hD))

variable (L : Low K D)

theorem low_modulus (l : ℕ) (z : 𝓞 K) :
    (D:𝓞 K)^l ∣ z ↔ ∀ i, z ∈ L.prime i ^ (L.m i*l) := by
  rw [← Ideal.mem_span_singleton,← Ideal.span_singleton_pow,L.factor,← Finset.prod_pow,
    Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp [Low.prime,pow_mul]
  · intro i _ j _ h
    exact ((IsDedekindDomain.HeightOneSpectrum.isCoprime_of_ne _ _ (L.inj.ne h)).pow).pow

abbrev Chars (q l : ℕ) := ∀ i, Fin (L.m i*l*q) → L.k i

theorem letters (q l : ℕ) :
    Nat.card (Chars L q l) = ((D^l)^finrank ℚ K)^q := by
  rw [Chars,Nat.card_eq_fintype_card,Fintype.card_pi]
  simp only [Fintype.card_fun,Fintype.card_fin,pow_mul,Finset.prod_pow,L.prod_card]
  simp only [← pow_mul]
  congr 1
  ring

theorem same_size (l : ℕ) :
    Nat.card (Args A l) = Nat.card ((Fin A.d → Res v) × Chars L q l) := by
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fun (α := Fin q),ModO.card,Nat.card_fin,letters]

def leaf (l : ℕ) [NeZero (D^l)] : Leaf K q :=
  letI := Fintype.ofFinite (ModO K (D^l))
  ⟨Args A l,signal A B⟩

theorem width (hq : 0 < q) (l : ℕ) [NeZero (D^l)] :
    (leaf A B l).width = start v + log (D^l:ℕ) := by
  have hc : Fintype.card (leaf A B l).α =
      Fintype.card A.leaf.α * ((D^l)^finrank ℚ K)^q := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (Args A l) = _
    rw [Nat.card_prod,Nat.card_fun (α := Fin q),ModO.card,Nat.card_fin,Nat.card_eq_fintype_card]
    try rfl
  have he : 0 < finrank ℚ K := Module.finrank_pos
  have hp : 0 < D^l := NeZero.pos _
  rw [← A.width hq,Leaf.width,Leaf.width,hc,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,add_div,← mul_assoc,
    mul_div_cancel_left₀ _ (mul_ne_zero (Nat.cast_ne_zero.mpr hq.ne') (Nat.cast_ne_zero.mpr he.ne'))]

end Goldbach.Arithmetic.Launch
end

noncomputable section
namespace Goldbach.Arithmetic.Launch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Width Finset Module Matrix
open Real (log exp)
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {q D l : ℕ}
variable {v : FinPlace K} {A : Shape v D q}
variable {V : Type} [Fintype V] (B : Basis V ℤ (𝓞 K))
variable {R ε C : ℝ}

theorem bound_start (hq : 0 < q) (hR : 0 ≤ R) (h : A.Bounds R ε C) :
    R ≤ exp (start v + sphereTerm K + ε) := by
  haveI : NeZero q := ⟨hq.ne'⟩
  have he : R^2 ≤ exp (start v + sphereTerm K + ε) ^ 2 := by
    refine le_trans ?_ h.power_le
    refine Finset.le_expect Finset.univ_nonempty fun x _ => ?_
    refine Finset.le_expect Finset.univ_nonempty fun i _ => ?_
    refine Finset.le_expect Finset.univ_nonempty fun σ _ => ?_
    exact (pow_le_pow_left₀ hR (le_add_of_nonneg_left (norm_nonneg _)) _).trans
      (le_add_of_nonneg_left one_pos.le)
  exact le_of_sq_le_sq he (Real.exp_pos _).le

theorem avoid (hD : 0 < D) (h : log ((D:ℝ)^finrank ℚ K) / (2 * (finrank ℚ K:ℝ)) < start v) :
    (D : Res v) ≠ 0 := by
  intro hd
  rw [← map_natCast (Res.red v),Res.red_eq_zero] at hd
  have hv : Ideal.absNorm v.asIdeal ∣ D ^ finrank ℚ K := by
    have h₁ := Int.dvd_natAbs.mpr (Ideal.absNorm_dvd_norm_of_mem hd)
    rw [Algebra.norm_natCast,RingOfIntegers.rank,Int.natAbs_pow,Int.natAbs_natCast] at h₁
    exact_mod_cast h₁
  have hc : (Fintype.card (Res v):ℝ) ≤ (D:ℝ)^finrank ℚ K := by
    rw [Res.card]
    exact_mod_cast Nat.le_of_dvd (by positivity) hv
  have he : 0 < finrank ℚ K := Module.finrank_pos
  exact h.not_ge (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hc) (by positivity))

theorem shapes (hD : 0 < D) (hε : 0 < ε) :
    ∃ (v : FinPlace K) (R C : ℝ), (D:Res v) ≠ 0 ∧ ModO.repConstant B ≤ R ∧
      0 ≤ C ∧ ∃ b : ℕ, 0 < b ∧
      ∀ m : ℕ, 0 < m → ∃ S : Shape v D (m*b), S.Bounds R ε C := by
  let a := log ((D:ℝ)^finrank ℚ K) / (2 * (finrank ℚ K:ℝ))
  obtain ⟨R,hR⟩ := exists_gt (max (ModO.repConstant B) (exp (a + sphereTerm K + ε)))
  obtain ⟨hm,hn⟩ := max_lt_iff.mp hR
  have hr := (Real.exp_pos _).trans hn
  obtain ⟨v,C,hC,b,hb,hs⟩ := Width.exists_shapes (K := K) hD hr.le hε
  obtain ⟨A,ha⟩ := hs 1 one_pos
  have hu := Real.exp_lt_exp.mp (hn.trans_le (bound_start (by positivity) hr.le ha))
  exact ⟨v,R,C,avoid hD (lt_of_add_lt_add_right (lt_of_add_lt_add_right hu)),
    hm.le,hC,b,hb,hs⟩

variable [NeZero (D^l)]

theorem feedback (hR : ModO.repConstant B ≤ R) (x : Args A l) (j : Fin q) (σ : K →+* ℂ) :
    ‖embO σ (signal A B x j)‖ ≤ (D^l:ℕ) * (‖embO σ (A.sig x.1 j)‖ + R) := by
  rw [signal,map_add,map_mul,map_natCast,mul_add]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Complex.norm_natCast]
  · rw [mul_comm]
    exact (ModO.norm_rep_le B (x.2 j) σ).trans (mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg _))

theorem one (hR : ModO.repConstant B ≤ R) (x : Args A l) :
    power 0 (signal A B x) ≤ ((D^l:ℕ):ℝ)^2 * power R (A.sig x.1) := by
  simp only [power,Finset.mul_expect,add_zero]
  refine Finset.expect_le_expect fun i _ => Finset.expect_le_expect fun σ _ => ?_
  rw [mul_add,mul_one,← mul_pow]
  exact add_le_add (one_le_pow₀ (by exact_mod_cast NeZero.pos (D^l)))
    (pow_le_pow_left₀ (norm_nonneg _) (feedback B hR x i σ) 2)

theorem rms (hq : 0 < q) (hR : ModO.repConstant B ≤ R) (ha : A.Bounds R ε C)
    (l : ℕ) [NeZero (D^l)] :
    𝔼 x, power 0 ((leaf A B l).sig x) ≤ exp ((leaf A B l).width + sphereTerm K + ε)^2 := by
  letI := Fintype.ofFinite (ModO K (D^l))
  have hp : (0:ℝ) < (D^l:ℕ) := by exact_mod_cast NeZero.pos _
  rw [width _ _ hq,add_comm _ (log (D^l:ℕ)),add_assoc (log (D^l:ℕ)),add_assoc (log (D^l:ℕ)),Real.exp_add (log (D^l:ℕ)),Real.exp_log hp,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha.power_le (sq_nonneg _))
  change 𝔼 x : (Fin A.d → Res v) × (Fin q → ModO K (D^l)), power 0 (signal A B x) ≤ _
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.mul_expect]
  exact Finset.expect_le_expect fun _ _ =>
    Finset.expect_le Finset.univ_nonempty (fun _ _ => one B hR _)

theorem shaped (hq : 0 < q) (hR : ModO.repConstant B ≤ R) (ha : A.Bounds R ε C)
    (l : ℕ) [NeZero (D^l)] : (leaf A B l).Shaped ε := by
  rw [Leaf.Shaped,div_le_iff₀' two_pos,Real.log_le_iff_le_exp (by positivity),
    two_mul,Real.exp_add,← pow_two,add_sub_assoc]
  refine le_trans ?_ (rms B hq hR ha l)
  have : NeZero q := ⟨hq.ne'⟩
  simp only [power,add_zero,Finset.expect_add_distrib,Fintype.expect_const]
  refine le_of_eq (congrArg (fun x : ℝ => 1+x) ?_)
  refine Eq.trans ?_ (Finset.expect_comm ..).symm
  exact Finset.expect_congr rfl fun _ _ => Finset.expect_comm ..

end Goldbach.Arithmetic.Launch
end

/-!
# 同一个变换在全部低位和一个附加素位的字母双射
-/

noncomputable section
namespace Goldbach.Arithmetic.Launch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Width Finset Module Matrix Gradient Gradient.Step
open Real (log exp)
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {q D : ℕ}
variable {v : FinPlace K} (A : Shape v D q) (L : Low K D)
variable {V : Type} [Fintype V] (B : Basis V ℤ (𝓞 K))

def place (v : FinPlace K) : Option L.ι → FinPlace K
  | none => v
  | some i => L.v i

def size (l : ℕ) : Option L.ι → ℕ
  | none => A.d
  | some i => L.m i*l*q

def exponent (L : Low K D) (l d : ℕ) : Option L.ι → ℕ
  | none => 2^d
  | some i => 2^(d+1)*(L.m i*l)

theorem size_pos (hq : 0 < q) {l : ℕ} (hl : 0 < l) (p) : 0 < size A L l p := by
  cases p with
  | none => exact Nat.pos_of_mul_pos_left (A.len ▸ hq)
  | some i => exact Nat.mul_pos (Nat.mul_pos (L.pos i) hl) hq

theorem exact_total (l d : ℕ) (p) :
    exponent L l d p * q = count (size A L l p) (d+1) := by
  cases p with
  | none =>
    change 2^d*q=2^(d+1)*A.d
    rw [pow_succ,mul_assoc,← A.len]
  | some i =>
    change 2^(d+1)*(L.m i*l)*q=2^(d+1)*(L.m i*l*q)
    rw [mul_assoc]

theorem enough (l d : ℕ) (p) : size A L l p ≤ exponent L l d p * q := by
  rw [exact_total,count]
  exact Nat.le_mul_of_pos_left _ (by positivity)

def stages (δ : 𝓞 K) (n : ℕ) : Stage K q :=
  ⟨δ,if n = 0 then A.M else 1⟩

theorem next_gate (δ : 𝓞 K) (n : ℕ) (x y) :
    (stages A δ (n+1)).gate x y = (stages A δ 0).mul x y := by
  simp [stages,Stage.gate]
  rfl

theorem common :
    ∃ δ : 𝓞 K, ∀ p, LocalDigits (place L v p) δ := by
  obtain ⟨δ,hδ⟩ := LocalDigits.common (univ.image (place L v))
  exact ⟨δ,fun p => hδ _ (mem_image_of_mem _ (mem_univ p))⟩

abbrev Letters (L : Low K D) (v : FinPlace K) (p) := Res (place L v p)

variable {δ : 𝓞 K} (hs : ∀ p, LocalDigits (place L v p) δ) (l d : ℕ)

def tape (p) := (hs p).tape (stages A δ 0) (exponent L l d p) rfl

def encode (x : Args A l) : Joint.Word (Letters L v) (size A L l) :=
  fun p i => (tape A L hs l d p).digit (A.M *ᵥ signal A B x)
    (Fin.castLE (enough A L l d p) i)

theorem encode_inj (hD : (D:Res v) ≠ 0) :
    Function.Injective (encode A L B hs l d) := by
  intro x y he
  apply separates A B hD
  · intro j
    rw [low_modulus L]
    intro i
    exact (hs (some i)).truncated (stages A δ 0) rfl
      (m := L.m i*l) (r := exponent L l d (some i)) (enough A L l d (some i))
      _ _ (fun t => congrFun (congrFun he (some i)) t) j
  · exact (hs none).auxiliary (stages A δ 0) rfl
      (m := A.d) (r := exponent L l d none) (enough A L l d none)
      _ _ (fun t => congrFun (congrFun he none) t)

theorem encode_bij (hD : (D:Res v) ≠ 0) :
    Function.Bijective (encode A L B hs l d) := by
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨encode_inj A L B hs l d hD,?_⟩
  rw [same_size A L l]
  exact Nat.card_congr (Equiv.piOptionEquivProd (β := fun p =>
    Fin (size A L l p) → Letters L v p)).symm

def alphabet (hD : (D:Res v) ≠ 0) :
    Args A l ≃ Joint.Word (Letters L v) (size A L l) :=
  Equiv.ofBijective _ (encode_bij A L B hs l d hD)

include hs d in
theorem input_log [NeZero (D^l)] (hD : (D:Res v) ≠ 0) :
    ∑ p, (size A L l p:ℝ)*log (Nat.card (Letters L v p)) =
      log (Nat.card (leaf A B l).α) := by
  rw [show Nat.card (leaf A B l).α =
      Nat.card (Joint.Word (Letters L v) (size A L l)) from
        Nat.card_congr (alphabet A L B hs l d hD)]
  unfold Joint.Word
  rw [Nat.card_eq_fintype_card,Fintype.card_pi]
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_prod,Nat.cast_pow]
  rw [Real.log_prod (by intros; positivity)]
  simp only [Nat.card_eq_fintype_card,Real.log_pow]

end Goldbach.Arithmetic.Launch
end
end FileGBFresh

section FileGBLeaf
/-!
# 任意带族的叶片读数

对所有小素数，包括分歧素数，给出带族内每个正权区间的真实标记。
容量里的二次项保留整个带族的接触。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset
open ProbeCalculus.BProbe Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {L : ScaledModel v κ} {W : World L.series} {C : Cut}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime} {T : Frame L.series P b}
variable {x : W.Val (fun _ => 𝓞 K)} {n : ℕ} [NeZero n]

theorem Frame.literalBack (hn : v.resPrime.val^b.n ∣ n) {A : BProbe L.series C.J T.X}
    (hx : W.Supplies C (T.liftProbe C.J hn A) (fun i w => modO n (x i w))) :
    W.Supplies C A (T.push W x) := by
  unfold Frame.liftProbe at hx
  have hh := hx.image
  simp_rw [down_modO] at hh
  exact hh.image

variable {D A : Type} [Fintype D] [Fintype A]
variable (G : Table v.resPrime K D A)
variable {q : D → A → ℕ} {t : ℝ}
theorem Table.back (hn : v.resPrime.val^b.n ∣ n) (hl : G.legal b)
    (hq : ∀ i j, 2*q i j ≤ b.n) (i : D) (j : A) (hp : 1 ≤ q i j)
    (hx : W.Supplies C (G.bundle T C.J hn q t) (fun i w => modO n (x i w))) :
    W.Supplies C (T.jet C.J (G.pos i j) 1 (G.rect b t i)) (T.push W x) := by
  rw [G.bundle_entries] at hx
  have hh := hx.mono (Finset.le_sup (f := G.entry T C.J hn q t) (Finset.mem_univ (i,j)))
  exact (Frame.literalBack hn hh).mono (T.jet_order C.J (hl i j) hp (hq i j) _)

variable [LinearOrder A] {r : ℕ}
set_option maxHeartbeats 550000 in
theorem Table.leaf_cost (T : Frame L.series P b) (hn : v.resPrime.val^b.n ∣ n)
    (I : Sector) (hr : 1 ≤ r) (hl : G.legal b) (hb : 2*r ≤ b.n)
    (hq : ∀ i j, q i j ≤ r) (ht : G.fits b t)
    {R : ℝ} (hR : G.Rate P 1 R) (hm : r*R ≤ t) :
    (G.bundle T I hn q t).cap = G.volume q * t - G.cross P q := by
  have he i : ((r+r-1:ℕ):ℝ) * P.contacts univ (G.pos i) ≤ (G.band i).lo * t := by
    have hw := hR.contact_bound (j := 0) (r := r) (t := 0) (U := t) (by simpa using hm) i
    rw [sub_zero] at hw
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun a _ => P.w_nonneg (G.pos i a) ((1:ℕ) : P.R)))) hw
  rw [G.bundle_cap T I hn hl hr hb hq ht he,G.sum_mass,Table.volume,Finset.sum_mul]
  simp only [mul_assoc]

end OAI.NumberTheory.Beal.Jets
end

noncomputable section
namespace Goldbach.Cubic.Period.Family
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset Jets Profile
open scoped Classical

variable {G E D : Type} {N : ℕ}
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {v : FinPlace K}
variable {κ : ℝ} {L : ScaledModel v κ} {W : World L.series} {C : Cut}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime} {T : Frame L.series P b}
variable {n : ℕ} [NeZero n] {t : ℝ} {x : W.Val (fun _ => 𝓞 K)}
variable {I : OAI.NumberTheory.Beal.Band}

def covered (u : E → Period.Band G) (a : E → ℕ) (g : G) (I : OAI.NumberTheory.Beal.Band) :=
  ∀ r ∈ I, ∃ i, (u i).tag = g ∧ 1 ≤ a i ∧ r ∈ Set.Ico (u i).lo (u i).hi

variable [Fintype E] (u : E → Period.Band Gal(K/ℚ)) (a : E → ℕ)
variable (M : Mesh v.resPrime N D) (g : Gal(K/ℚ))

omit [IsGalois ℚ K] in
theorem hit (hm : onMesh u M) (hs : covered u a g I) {r : ℝ} (hr : r ∈ I) :
    ∃ s : Fin N, ∃ d, 1 ≤ marks u M a d (toLex (s,g)) ∧ r ∈ M.slab s d := by
  obtain ⟨i,he,ha,hi⟩ := hs r hr
  obtain ⟨s,d,hd⟩ := M.slab_cover (x := r) ⟨(hm.1 i).trans hi.1,hi.2.trans_le (hm.2.1 i)⟩
  refine ⟨s,d,?_,hd⟩
  have hm' : M.active (fun j => (u j).lo) (fun j => (u j).hi) i s d := (hm.2.2 i s d r hd).mp hi
  unfold marks Mesh.orders
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  change 1 ≤ if (u i).tag = g then if M.active (fun j => (u j).lo) (fun j => (u j).hi)
    i s d then a i else 0 else 0
  rwa [ite_eq_left he,ite_eq_left hm']

variable [Fintype D]

set_option maxHeartbeats 520000 in
theorem read_leaf (hr : Ready T) (hn : v.resPrime.val^b.n ∣ n)
    (hm : onMesh u M) (hs : covered u a g I)
    (ht : (actual v M).fits b t) (hl : (actual v M).legal b)
    (hq : ∀ d z, 2*marks u M a d z ≤ b.n)
    (hx : W.Typed C.I x) (hf : W.At 0 x)
    (hv : W.Supplies C ((actual v M).bundle T C.J hn (marks u M a) t) (fun i w => modO n (x i w))) :
    L.RealizesProfile W C ((I.scale κ hr.pos).up 0 t) (g • x) := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  let J := I.scale κ hr.pos
  let F := (actual v M).rect b t
  let S := univ.filter fun z : Fin N × D => 1 ≤ marks u M a z.2 (toLex (z.1,g))
  refine ScaledModel.RealizesProfile.of_cover (s := S)
    (f := fun z r => F z.2 (r / freq v κ z.1)) ?_
    (fun _ _ => (scaled_win hr.pos _ _).toRadial) (J.window_up ..).toRadial ?_
  · rintro ⟨s,d⟩ hz
    have hp : 1 ≤ marks u M a d (toLex (s,g)) := (mem_filter.mp hz).2
    have h := (actual v M).back hn hl hq d (toLex (s,g)) hp hv
    change W.Supplies C (T.jet C.J (s,Prism.branchEquiv (Prism.atPlace v) g) 1
      (F d)) (T.push W x) at h
    rw [Prism.same_emb] at h
    have hsh : s.val ≤ b.shifts := hl d (toLex (s,g))
    simpa only [inv_inv] using (hr.iff_realizesProfile hsh hx hf).mp h
  · intro r _
    by_cases h : r ∈ J
    · obtain ⟨s,d,ho,hd⟩ := hit u a M g hm hs ((I.mem_scale κ hr.pos).mp h)
      refine ⟨(s,d),mem_filter.mpr ⟨mem_univ _,ho⟩,?_⟩
      rw [J.up_of_mem _ _ h,max_eq_right ht.1]
      refine le_of_eq ((actual v M).flat ht d |>.of_mem ?_).symm
      change r / freq v κ s.val ∈ M.band d
      have hw := ((M.band d).mem_scale _ (factor_pos v.resPrime s.val)).mp hd
      rw [freq,div_mul_eq_div_div]
      exact hw
    · obtain ⟨s,d,ho,_⟩ := hit u a M g hm hs I.lo_mem
      refine ⟨(s,d),mem_filter.mpr ⟨mem_univ _,ho⟩,?_⟩
      rw [J.up_of_notMem _ _ h]
      exact (F d).nonneg _

end Goldbach.Cubic.Period.Family
end

/-!
# 无分歧大素数处的任意阶同时读数

复用 OpenAI/math d8a83e95f2784780115951f4e26343f0de305676 中的凸性与下推，
把二阶的上限换成预算允许的统一正整数。
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Frame
open ProbeCalculus Cone Filter NumberField Finset
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {p : Nat.Primes} {b : Budget p} {K : Type} [Field K] [NumberField K]
variable {P : Prism p K} (T : Frame L P b)
variable {m r : ℕ} {g : Strip b} {A : BProbe L I T.X} {J : Type} {S : Finset J}

theorem many_block (I : Sector) (hm : m ≤ b.shifts) (hr : r ≤ b.n) (g : Strip b) :
    (T.block I m r g).cap = r * (Module.finrank ℚ K * g.area) := by
  rw [block,← (T.full I hm g).ker_pow hr,Coeff.cap_ker,
    (T.full I hm g).loss_pow_eq hr,T.loss_xi I hm]

theorem tile_full (hm : m ≤ b.shifts) (hr : r ≤ b.n)
    (y : ModO K (p.val ^ r) → 𝓞 K) (hy : ∀ x, modO _ (y x) = x)
    (hs : g.Simple) (ha : A ≤ T.block I m r g) :
    ((A.pull T.lit).read (fun _ x => modO _ (y x))).cost = scale u I A.cap := by
  rw [read_pull]
  refine cost_read_eq_of_le _ ha ?_
  have hc : Curved (T.block I m r) := Curved.pull (T.interp_F I) _
  refine Curved.cost_sat hc (r * Module.finrank ℚ K)
    (fun f => (T.many_block I hm hr f).trans (mul_assoc ..).symm)
    _ (threshold_pos p m) ?_ hs
  intro f D t hd hf hl
  have hb : r ≤ b.n := hr
  have e (i : ι) : (fun x => down (pow_dvd_pow p.val hb) i (modO _ (y x))) = id :=
    funext fun x => (down_modO ..).trans (hy x)
  rw [← read_pull, T.lit_block I hd hf hl hb, read_pull, funext e,
    cost_read_id, cap_tap_prime K p r hf.1, T.many_block I hm hr,
    hf.area, hd.len]

theorem branch_split (hu : ‖(discr K : ℂ_[p])‖ = 1) (hm : m ≤ b.shifts)
    (hr : 1 ≤ r) (hb : 2*r ≤ b.n) (I : Sector) (g : Strip b) :
    (univ.sup (fun σ : K →+* ℂ_[p] => T.jet I (m,σ) r g)).cap =
      ∑ σ, (T.jet I (m,σ) r g).cap := by
  let : LinearOrder (K →+* ℂ_[p]) := IsWellOrder.linearOrder WellOrderingRel
  let f : (K →+* ℂ_[p]) → Slot p K := fun σ => (m,σ)
  obtain ⟨D,hD⟩ := g.exists_on
  have ho (σ τ : K →+* ℂ_[p]) (h : τ < σ) : P.w (f σ) (P.eta (f τ)) = 0 := by
    unfold f
    rw [Prism.w,P.contact_unram hu m h.ne',Real.log_one,neg_zero,zero_div]
  have hc : P.contacts univ f = 0 := by
    refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ hτ => ?_
    exact ho σ τ (Finset.mem_filter.mp hτ).2
  have hi : Function.Injective f := fun _ _ he => congrArg Prod.snd he
  have hg : g.High D (((r+r-1:ℕ) : ℝ) * P.contacts univ f) := by
    rw [hc,mul_zero]
    exact ⟨hD,fun x hx => mul_nonneg (D.mem_pos hx).le (g.nonneg _)⟩
  have hh := T.cap_varied I (q := fun _ => r) (fun _ _ => hm) hi.injOn hr hb
    (fun _ _ => le_rfl) hg
  have hz (σ : K →+* ℂ_[p]) :
      ∑ τ ∈ univ.filter (· < σ), (r:ℝ) * (r * P.w (f σ) (P.eta (f τ))) = 0 := by
    refine Finset.sum_eq_zero fun τ ht => ?_
    rw [ho _ _ (Finset.mem_filter.mp ht).2,mul_zero,mul_zero]
  simp only [hz,Finset.sum_const_zero,mul_zero,sub_zero,Finset.sum_mul] at hh
  refine hh.trans (Finset.sum_congr rfl fun σ _ => ?_)
  exact (T.cap_single I (s := (m,σ)) hm hb g).symm

theorem many_slots (hu : ‖(discr K : ℂ_[p])‖ = 1) (hm : m ≤ b.shifts)
    (hr : 1 ≤ r) (hb : 2*r ≤ b.n) (σ : J → (K →+* ℂ_[p])) (g : J → Strip b)
    (F : J → BProbe L I T.X) (hle : ∀ i ∈ S, F i ≤ T.jet I (m,σ i) r (g i))
    (hd : (S : Set J).Pairwise fun i k => σ i = σ k → Disjoint (g i) (g k)) :
    (S.sup F).cap = ∑ i ∈ S, (F i).cap := by
  classical
  refine additive_fiberwise F σ (fun i => T.jet I (m,i) r (S.sup g))
    (fun i hi => (hle i hi).trans (T.jet_mono I _ _ (Finset.le_sup hi)))
    (T.branch_split hu hm hr hb I _) ?_
  refine fun _ => T.additive_split g F ?_ ?_
  · exact fun i hi => (hle i (Finset.mem_filter.mp hi).1).trans (T.jet_le _ _ _ _)
  · intro i hi k hk hik
    obtain ⟨him,hie⟩ := Finset.mem_filter.mp hi
    obtain ⟨hkm,hke⟩ := Finset.mem_filter.mp hk
    exact hd him hkm hik (hie.trans hke.symm)

end OAI.NumberTheory.Beal.Jets.Frame
end

noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Frame
open ProbeCalculus Cone Filter NumberField Finset
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {p : Nat.Primes} {b : Budget p} {K : Type} [Field K] [NumberField K]
variable {P : Prism p K} (T : Frame L P b)
variable {r : ℕ} {J : Type} {S : Finset J}
variable {κ H d : ℝ} {B : Band} (C : Chart b κ B H)
variable (σ : J → (K →+* ℂ_[p])) (D : J → Band) (q : J → ℕ) (h : J → ℝ)

def slotted (I : Sector) (i : J) :=
  T.jet I (0,σ i) (q i) (C.rect (D i) (h i))

def ambient (I : Sector) (S : Finset J) (d : ℝ) :=
  S.sup (fun i => (T.slotted C σ D q h I i).cool d)

variable (hu : ‖(discr K : ℂ_[p])‖ = 1) (hr : 1 ≤ r) (hb : 2*r ≤ b.n)
variable (hq : ∀ i ∈ S, q i ≤ r) (hs : ∀ i ∈ S, D i ≤ B)
variable (hh : ∀ i ∈ S, h i ∈ Set.Icc 0 H)
variable (ha : (S : Set J).Pairwise fun i k => σ i = σ k →
  Disjoint (D i : Set ℝ) (D k : Set ℝ))

include hb hq hs hh in
theorem in_block (I : Sector) (d : ℝ) :
    T.ambient C σ D q h I S d ≤ T.block I 0 r (C.rect B H) := by
  refine Finset.sup_le fun i hi => (cool_le _ _).trans ?_
  exact (T.jet_order I (s := (0,σ i)) (Nat.zero_le _) (hq i hi) hb _).trans
    ((T.jet_le_block I _ _ _).trans (T.block_mono I _ _ (C.mono (hs i hi)
      (hh i hi).1 (hh i hi).2)))

include hu hr hb hq hs hh ha in
theorem ambient_cap (I : Sector) (hd : 0 ≤ d) :
    (T.ambient C σ D q h I S d).cap =
    ∑ i ∈ S, (q i:ℝ) * ((D i).len * max (h i-d) 0) := by
  rw [ambient,T.many_slots hu (Nat.zero_le _) hr hb σ (fun i => C.rect (D i) (h i))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [slotted,T.jet_cool _ _ _ _ hd,T.cap_single I (s := (0,_)) (Nat.zero_le _)
      ((Nat.mul_le_mul_left 2 (hq i hi)).trans hb),C.area_cool (hs i hi) (hh i hi).1 (hh i hi).2 hd]
  · exact fun i hi => (cool_le _ _).trans (T.jet_order I (s := (0,σ i))
      (Nat.zero_le _) (hq i hi) hb _)
  · intro i hi j hj hne he
    exact (C.flat (hs i hi) (hh i hi).1 (hh i hi).2).onBand.disjoint
      (C.flat (hs j hj) (hh j hj).1 (hh j hj).2).onBand
      (Set.disjoint_left.mpr fun _ hu' hv' =>
        Set.disjoint_left.mp (ha hi hj hne he) (C.mem.mp hu') (C.mem.mp hv'))

include hu hr hb hq hs hh ha in
theorem tile_joint (hd : 0 ≤ d)
    (y : ModO K (p.val ^ r) → 𝓞 K) (hy : ∀ x, modO _ (y x) = x) :
    let tap : Read L (fun _ => Env.atom I (ModO K (p.val ^ r))) :=
      Read.tap (up d) (fun _ => id)
    (tap ⊔ S.sup (fun i => ((T.slotted C σ D q h I i).pull T.lit).read
      (fun _ x => modO _ (y x)))).cost =
      tap.cost + Asymptotic.const u (I.mass *
        ∑ i ∈ S, (q i:ℝ) * ((D i).len * max (h i-d) 0)) := by
  have he : ((S.sup (fun i => (T.slotted C σ D q h I i).pull T.lit)).cool d) =
      (T.ambient C σ D q h I S d).pull T.lit := by
    simp only [ambient,cool_finset_sup,cool_pull,pull_finset_sup]
  dsimp only
  rw [← read_finset_sup,← raise_cool _ _ hd,Read.cost_raise _ hd,he,
    T.tile_full (m := 0) (Nat.zero_le _) (by omega : r ≤ b.n) y hy C.full
      (T.in_block C σ D q h hb hq hs hh I d),
    T.ambient_cap C σ D q h hu hr hb hq hs hh ha I hd,add_comm,scale_apply]

end OAI.NumberTheory.Beal.Jets.Frame
end
end FileGBLeaf

section FileGBTree
/-!
# 等质量的任意深度角度树

Sources for the radius identity and interval construction are in
OpenAI/math d8a83e95f2784780115951f4e26343f0de305676,
OAI/NumberTheory/Beal/Angle/Small.lean, Apache-2.0.
SPDX-License-Identifier: Apache-2.0
Use the sector mean value formula for moving centres.
-/

noncomputable section
namespace Goldbach.Arithmetic.Fan
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone Filter Set
open scoped Topology

inductive Tree (η : ℝ) : ℕ → Sector → Type where
  | leaf {J : Sector} : J.mass = η^2/100 → Tree η 0 J
  | join {n : ℕ} (a : Angle) : a.η = η → Tree η n a.left → Tree η n a.right → Tree η (n+1) a.mid

theorem Tree.mass {η : ℝ} {n : ℕ} {J : Sector} (T : Tree η n J) : J.mass = η^2/100 := by
  cases T with
  | leaf h => exact h
  | join a h _ _ => rw [a.mass_mid,a.omega_eq,h]

variable {η R L c : ℝ}

theorem cube (he : 0 < η) (hk : η ≤ 1/10) {x : ℝ} (hs : x^2 ≤ η/16) :
    Real.sqrt (1+x^2)^3 < 1+η := by
  have h₁ : Real.sqrt (1+x^2) ≤ 1+η/16 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  have h₂ : η^2 ≤ η := by nlinarith
  have h₃ : η^3 ≤ η^2 := by nlinarith [mul_le_mul_of_nonneg_left h₂ he.le]
  exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) h₁ 3).trans_lt (by linarith)

theorem upper (J : Sector) : J.mass ≤ (J.hi-J.lo)/2 := by
  obtain ⟨x,_,hx⟩ := J.mass_mvt
  rw [hx]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr J.lt.le) two_pos
    (le_mul_of_one_le_right zero_le_two (one_le_pow₀ (Real.one_le_sqrt.mpr (by nlinarith))))

theorem interval (he : 0 < η) (hk : η ≤ 1/10) (hR : R = (1+η)*(η^2/100))
    (hc : |c|+R ≤ L) (hL : L^2 ≤ η/16) :
    ∃ I : Sector, c-R < I.lo ∧ I.hi < c+R ∧ I.mass = η^2/100 := by
  have hR₀ : 0 < R := by rw [hR]; positivity
  let J : Sector := ⟨c-R,c+R,by linarith⟩
  have hb : η^2/100 < J.mass := by
    obtain ⟨x,⟨hx,hy⟩,hz⟩ := J.mass_mvt
    change c-R ≤ x at hx
    change x ≤ c+R at hy
    have ha : |x| ≤ L := abs_le.mpr ⟨by linarith [neg_le_abs c],by linarith [le_abs_self c]⟩
    have hs : x^2 ≤ η/16 := (sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2).trans hL
    rw [hz,lt_div_iff₀ (by positivity)]
    change _ < c+R-(c-R)
    linarith only [hR,mul_lt_mul_of_pos_left (cube he hk hs) (sq_pos_of_pos he)]
  let f (r : ℝ) := ((c+r)/√(1+(c+r)^2) - (c-r)/√(1+(c-r)^2))/2
  have low : f 0 < η^2/100 := by simp [f]; positivity
  have high : η^2/100 < f R := hb.trans_eq J.mass_eq
  have cont : Continuous f := by unfold f; fun_prop (disch := intro; positivity)
  obtain ⟨r,⟨hr,hr'⟩,hm⟩ := intermediate_value_Ioo hR₀.le cont.continuousOn ⟨low,high⟩
  exact ⟨⟨c-r,c+r,by linarith⟩,sub_lt_sub_left hr' c,by simpa using hr',
    (Sector.mass_eq _).trans hm⟩

theorem share {x y z r₁ r₂ r : ℝ} (he : 0 < η)
    (hR : R ≤ η/24) (hR' : R ≤ η^2/50)
    (x₁ : c-η/8-R ≤ x) (x₂ : x ≤ c-η/8+R)
    (y₁ : c+η/8-R ≤ y) (y₂ : y ≤ c+η/8+R)
    (z₁ : c-R ≤ z) (z₂ : z ≤ c+R)
    (hr : 0 ≤ r) (heq : r₁+r₂=r) (hv : r₁*x+r₂*y=r*z) :
    r₁ ∈ Icc ((1-η)/2*r) ((1+η)/2*r) ∧ r₂ ∈ Icc ((1-η)/2*r) ((1+η)/2*r) := by
  have hy : η/6 ≤ y-x := by linarith
  have key : |r₁-r₂| ≤ r*η := by
    have hpos : 0 < y-x := by linarith
    apply le_of_mul_le_mul_right ?_ hpos
    rw [← abs_of_pos hpos,← abs_mul,abs_of_pos hpos]
    have e : (r₁-r₂)*(y-x) = r*(x+y-2*z) := by
      linear_combination -2 * hv + (x+y) * heq
    rw [e,abs_mul,abs_of_nonneg hr,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hr
    have ηhy := mul_le_mul_of_nonneg_left hy he.le
    rw [abs_le]
    constructor <;> linarith
  rw [abs_le] at key
  constructor <;> constructor <;> linarith

set_option maxHeartbeats 600000 in
theorem grow (he : 0 < η) (hk : η ≤ 1/10) (hReq : R = (1+η)*(η^2/100))
    (hL : L^2 ≤ η/16) (n : ℕ) (hc : |c|+n*(η/8)+R ≤ L) {m : Sector}
    (m₁ : c-R < m.lo) (m₂ : m.hi < c+R) (mm : m.mass = η^2/100) :
    Nonempty (Tree η n m) := by
  induction n generalizing c m with
  | zero => exact ⟨.leaf mm⟩
  | succ n ih =>
    have hR₀ : 0 < R := by rw [hReq]; positivity
    have hR' : R ≤ η^2/50 := by
      rw [hReq]
      linarith [mul_le_mul_of_nonneg_right hk (sq_nonneg η)]
    have hR : R ≤ η/24 := by linarith [mul_le_mul_of_nonneg_left hk he.le]
    have hL₁ : L ≤ 1 := by nlinarith
    have hn : 0 ≤ (n:ℝ)*(η/8) := by positivity
    rw [Nat.cast_succ] at hc
    have hl : |c-η/8|+n*(η/8)+R ≤ L := by
      linarith only [hc,abs_sub c (η/8),abs_of_pos (show 0 < η/8 by positivity)]
    have hr : |c+η/8|+n*(η/8)+R ≤ L := by
      linarith only [hc,abs_add_le c (η/8),abs_of_pos (show 0 < η/8 by positivity)]
    obtain ⟨l,l₁,l₂,lm⟩ := interval he hk hReq (c := c-η/8) (by linarith only [hl,hn]) hL
    obtain ⟨r,r₁,r₂,rm⟩ := interval he hk hReq (c := c+η/8) (by linarith only [hr,hn]) hL
    obtain ⟨lt⟩ := ih hl l₁ l₂ lm
    obtain ⟨rt⟩ := ih hr r₁ r₂ rm
    have ca := le_abs_self c
    have cb := neg_le_abs c
    let a : Angle := {
      η := η
      pos := he
      small := hk
      ω := η^2/100
      omega_eq := rfl
      all := ⟨-1,1,by norm_num⟩
      left := l
      right := r
      mid := m
      wide := ⟨c-R,c+R,by linarith⟩
      left_le := by simp only [Sector.le_iff]; constructor <;> linarith
      right_le := by simp only [Sector.le_iff]; constructor <;> linarith
      mid_le_wide := by simp only [Sector.le_iff]; constructor <;> linarith
      wide_le := by simp only [Sector.le_iff]; constructor <;> linarith
      all_lo := le_rfl
      all_hi := le_rfl
      left_lt_wide := by dsimp; linarith
      wide_lt_right := by dsimp; linarith
      mass_left := lm
      mass_right := rm
      mass_mid := mm
      mass_wide_le := by
        rw [← hReq]
        exact (upper _).trans (by dsimp; linarith)
      mean_lo := by dsimp; linarith
      mean_hi := by dsimp; linarith
      radii_wide := fun hx hy hz =>
        share he hR hR' (l₁.le.trans hx.1) (hx.2.trans l₂.le)
          (r₁.le.trans hy.1) (hy.2.trans r₂.le) hz.1 hz.2 }
    exact ⟨.join a rfl lt rt⟩

theorem plant (n : ℕ) (he : 0 < η) (hk : η ≤ 1/10)
    (hn : ((n:ℝ)+1)^2*η ≤ 1/16) : ∃ J, Nonempty (Tree η n J) := by
  let L := ((n:ℝ)+1)*η
  let R := (1+η)*(η^2/100)
  have hL : L^2 ≤ η/16 := by
    unfold L
    linarith only [mul_le_mul_of_nonneg_right hn he.le]
  have hR : R ≤ η/24 := by
    unfold R
    have h₁ := mul_le_mul_of_nonneg_left hk he.le
    have h₂ := mul_le_mul_of_nonneg_right hk (sq_nonneg η)
    linarith
  have hn' : 0 ≤ (n:ℝ)*η := by positivity
  have hc : |(0:ℝ)|+n*(η/8)+R ≤ L := by unfold L; rw [abs_zero]; linarith
  obtain ⟨J,h₁,h₂,hm⟩ := interval he hk (show R = _ from rfl) (c := 0) (by rw [abs_zero]; unfold L; linarith) hL
  exact ⟨J,grow he hk rfl hL n hc h₁ h₂ hm⟩

theorem available (n : ℕ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∃ J, Nonempty (Tree η n J) := by
  have h : Tendsto (fun η : ℝ => ((n:ℝ)+1)^2*η) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (tendsto_const_nhds (x := ((n:ℝ)+1)^2)).mul (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0))
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1/10 by norm_num)),
    h.eventually (Iio_mem_nhds (show (0:ℝ) < 1/16 by norm_num))] with η h₁ h₂ h₃
  exact plant n h₁ (le_of_lt h₂) (le_of_lt h₃)

end Goldbach.Arithmetic.Fan
end

/-!
# 各个系统共用的有限扇区代表

Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676,
OAI/NumberTheory/Beal/SectorTap, Apache-2.0.
SPDX-License-Identifier: Apache-2.0
A whole vector uses one fixed symmetric box, with three margins.
The auxiliary site and extensions occur only inside the cost proof.
-/

noncomputable section
namespace Goldbach.Arithmetic.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open Cone SectorTap Filter NumberField Real WindowPrice

variable {ι : Type} {u : Ultrafilter ι} (L : Series u)
variable {K S J : Type} [Field K] [NumberField K] [Finite S] [Fintype J]
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable (b : Module.Basis S ℤ (𝓞 K)) {c : Cut} {H D R ℓ : ℝ} (r : J → ℝ)
variable {f : X → J → 𝓞 K}

abbrev Room (S : Type) (r : J → ℝ) (ℓ : ℝ) := Box S (fun j => r j + ℓ + ℓ + ℓ)

def excess (c : Cut) (n H D R ℓ : ℝ) :=
  c.J.mass * H * (n * (4 * exp (-ℓ))) + 2 * fee n H D R ℓ

def points (A : Env X) (S : Type) (c : Cut) (r : J → ℝ) (ℓ : ℝ) :=
  A.prod (Env.atom c.J (Room S r ℓ))

def error (ℓ : ℝ) (f : X → J → 𝓞 K) (z : X × Room S r ℓ) := f z.1 - z.2.val b

omit [NumberField K] [Fintype J] [Finite X] [Nonempty X] in
theorem typed (hf : A.Typed c.I f) : (points A S c r ℓ).Typed c.I (error b r ℓ f) := by
  intro z z' h
  unfold error
  rw [hf h.1,h.2 c.le]

omit [NumberField K] [Fintype J] [Finite X] [Nonempty X] in
theorem output : (points A S c r ℓ).Typed c.J (fun z => z.2.val b) := by
  intro z z' h
  exact congrArg (Box.val b) (h.2 le_rfl)

def readings (A : Env X) (c : Cut) (H ℓ : ℝ) (f : X → J → 𝓞 K) :
    Read L (fun _ => points A S c r ℓ) :=
  Finset.univ.sup fun j => Read.tapMod c H 0 (fun z => error b r ℓ f z j)

def tests (H ℓ : ℝ) (hf : A.Typed c.I f) : Test K (points A S c r ℓ) :=
  ∑ j, Test.tap ⟨c,fun z => error b r ℓ f z j,(typed b r hf).post (fun w => w j),0⟩ H

theorem read_tests {v : OAI.NumberTheory.Transcendence.Arith.FinPlace K} {κ : ℝ}
    (M : ScaledModel v κ) (hf : A.Typed c.I f) :
    (tests b r H ℓ hf).read M = readings M.series b r A c H ℓ f := by
  simp only [tests,Test.read_sum,Test.read_tap,Tap.read,readings]

set_option maxHeartbeats 650000 in
theorem cost_upper (hD : c.I.hi - c.I.lo ≤ D) (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hf : A.Typed c.I f) (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j ≤ R)
    (hx : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ exp (r j)) :
    (readings L b r A c H ℓ f).UB ⊥
      (Asymptotic.const u (c.J.mass * H * log (Nat.card (Room S r ℓ)) +
        excess c (Nat.card (J × S)) H D R ℓ)) := by
  let F : X × Room S r ℓ → J → 𝓞 K := fun z => f z.1
  have hF : (points A S c r ℓ).Typed c.I F := hf.comp Env.local_fst
  obtain ⟨Y,_,_,B,e,proj,k,hs⟩ := exists_cast (r := r) L b hD hH hR hℓ hF hr hub
    (fun x => hx x.1)
  let V := Box S (fun j => r j + ℓ + ℓ)
  let val (z : V × Room S r ℓ) := z.1.val b - z.2.val b
  let g (z : Y × V) := z.2.val b - (proj z).2.val b
  have hg : (B.prod (Env.atom c.J V)).Typed c.J g := by
    intro z z' h
    unfold g
    have he := output (A := A) (c := c) (ℓ := ℓ) b r (k.loc h)
    dsimp only at he
    rw [he,h.2 le_rfl]
  have hc : log (Set.range g).ncard ≤
      log (Nat.card (Room S r ℓ)) + Nat.card (J × S) * (4 * exp (-ℓ)) := by
    have hl : Set.range g ⊆ Set.range val := by
      rintro _ ⟨z,rfl⟩
      exact ⟨(z.2,(proj z).2),rfl⟩
    have hp : 0 < (Set.range g).ncard := (Set.ncard_pos (Set.finite_range g)).mpr (Set.range_nonempty _)
    exact (log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr (Set.ncard_le_ncard hl (Set.finite_range val)))).trans
      (log_range_sub (r := fun j => r j + ℓ + ℓ) b (fun z : V => z.val b)
        (fun j => by linarith [hr j]) (fun z => z.val_bound b) hℓ)
  rw [excess,← add_assoc,← mul_add,map_add]
  refine k.ub ?_
  have hu := Read.tap_ub (L := L) (up H) 0 (.of_forall fun _ => hg)
  simp only [Read.tap_zero,temp_up,temp_zero,sub_zero,max_eq_left hH,Sector.width_const,
    Asymptotic.mk_const] at hu
  refine ((hu.sup_right e).mono ?_ (sup_le_sup_right bot_le _)).weaken
    (Asymptotic.const_le.mpr (mul_le_mul_of_nonneg_left hc (mul_nonneg c.J.mass_pos.le hH)))
  refine Read.le_iff.mpr fun W t ht => ?_
  obtain ⟨ht,he⟩ := World.sees_sup.mp ht
  obtain ⟨ha,hat⟩ := World.sees_tap.mp ht
  refine k.sees.mpr ⟨ha,World.sees_finset_sup.mpr ⟨ha.map k.loc_ev,fun j _ => ?_⟩⟩
  have hv : W.HasTapMod c H 0 (fun i w => g (t i w) j) :=
    World.hasTapMod_of_at (ha.typed (.of_forall fun _ => (hg.post (fun y => y j)).mono c.le))
      (ha.zero.map fun _ z => g z j) (hat.map fun _ y => y j) (by simp)
  refine World.sees_tapMod_of ((typed b r hf).post (fun y => y j)) (ha.map k.loc_ev) ?_
  refine ((hs W t he j).add hv).congr (.of_forall fun _ => funext fun _ => ?_)
  simp [F,g,error,← add_assoc]

variable [Fact (¬ CountableInterFilter u.toFilter)]

theorem sees {W : World L} {z : W.Val (fun _ => X × Room S r ℓ)}
    (hf : A.Typed c.I f) :
    W.Sees (readings L b r A c H ℓ f) z ↔
      W.Assigns (fun _ => points A S c r ℓ) z ∧
      ∀ j, W.HasTapMod c H 0 (fun i w => error b r ℓ f (z i w) j) := by
  refine ⟨fun h => ⟨h.assigns,fun j =>
    ((World.sees_tapMod ((typed b r hf).post (fun y => y j))).mp
      ((World.sees_finset_sup.mp h).2 j (Finset.mem_univ _))).2⟩,?_⟩
  exact fun ⟨ha,h⟩ => World.sees_finset_sup.mpr ⟨ha,fun j _ =>
    World.sees_tapMod_of ((typed b r hf).post (fun y => y j)) ha (h j)⟩

theorem recover (hf : A.Typed c.I f) :
    let T : Read L (fun _ => Env.atom c.J (Room S r ℓ)) := Read.tap (up H) (fun _ => id)
    let D : Read L (fun _ => A) := Read.tap (up H) (fun _ => id)
    T.right (fun _ => A) ≤ readings L b r A c H ℓ f ⊔ D.left _ := by
  dsimp only [Read.left,Read.right]
  rw [Read.comap_tap (.of_forall fun _ => Env.local_snd),
    Read.comap_tap (.of_forall fun _ => Env.local_fst)]
  refine Read.le_iff.mpr fun W z h => ?_
  obtain ⟨he,hd⟩ := World.sees_sup.mp h
  obtain ⟨ha,hm⟩ := (sees L b r hf).mp he
  obtain ⟨_,hd⟩ := World.sees_tap.mp hd
  refine World.sees_tap.mpr ⟨ha,?_⟩
  have hv : W.At (up H) (fun i w => (z i w).2.val b) := by
    refine World.at_pi.mpr fun j => ?_
    have ht : W.HasTapMod c H 0 (fun i w => f (z i w).1 j) :=
      World.hasTapMod_of_at (ha.typed (.of_forall fun _ =>
        (hf.comp Env.local_fst).post (fun y => y j))) (ha.zero.map fun _ z => f z.1 j)
        (hd.map (fun _ x => f x j)) (by simp)
    have hv' : W.HasTapMod c H 0 (fun i w => (z i w).2.val b j) := by
      refine (ht.sub (hm j)).congr (.of_forall fun _ => funext fun _ => ?_)
      simp [error]
    exact hv'.at_exact (ha.typed (.of_forall fun _ => (output b r).post fun y => y j))
  exact hv.of_factors (.of_forall fun _ _ _ h => Box.val_injective b h)

theorem extend (hD : c.I.hi - c.I.lo ≤ D) (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hf : A.Typed c.I f) (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j ≤ R)
    (hx : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ exp (r j)) :
    Extension A Prod.fst (readings L b r A c H ℓ f) (excess c (Nat.card (J × S)) H D R ℓ) := by
  have he := cost_upper L b r hD hH hR hℓ hf hr hub hx
  have ht := recover L b r (H := H) (ℓ := ℓ) hf
  have hc : Asymptotic.const u (c.J.mass * H * log (Nat.card (Room S r ℓ)) +
      excess c (Nat.card (J × S)) H D R ℓ) -
      (Read.tap (up H) (fun _ => id) : Read L (fun _ => Env.atom c.J (Room S r ℓ))).cost =
      Asymptotic.const u (excess c (Nat.card (J × S)) H D R ℓ) := by
    rw [Read.cost_tap_id_atom_up hH,map_add,add_sub_cancel_left]
  exact ⟨Env.local_fst,fun h => (Read.ub_fresh he ht h).weaken (add_le_add le_rfl hc.le),
    fun h => (Read.bound_fresh he.bound ht h).weaken (add_le_add le_rfl hc.le)⟩

end Goldbach.Arithmetic.Shadow
end

/-!
# 有限卷积门的给定阶数

整数矩阵只作用于同一叶的坐标。每个卷积输出都由左右叶阶数之和控制。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Branches
open OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset
open scoped Matrix

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {L : ScaledModel v κ} {W : World L.series}
variable {g : Gal(K/ℚ)} {C : Cut} {D : Band} {m n b : ℕ} {t u : ℝ} {a : Angle}

theorem sum {J : Type} (s : Finset J) {x : J → W.Val (fun _ => 𝓞 K)}
    (h : ∀ j, Branches L W g C D n t (x j)) :
    Branches L W g C D n t (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .known World.hasTapMod_zero
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem point_sum {J : Type} (s : Finset J) {x : J → W.Val (fun _ => 𝓞 K)}
    (h : ∀ j, Branches L W g C D n t (x j)) :
    Branches L W g C D n t (fun i w => ∑ j ∈ s, x j i w) := by
  have he : (fun i w => ∑ j ∈ s, x j i w) = ∑ j ∈ s, x j := by
    funext i w; simp only [Finset.sum_apply]
  rw [he]
  exact sum s h

variable {x y z : Fin b → W.Val (fun _ => 𝓞 K)}

theorem row (M : Matrix (Fin b) (Fin b) (𝓞 K))
    (hx : ∀ i, Branches L W g C D n t (x i)) (k : Fin b) :
    Branches L W g C D n t (fun i w => (M *ᵥ fun j => x j i w) k) := by
  exact point_sum univ (x := fun j i w => M k j * x j i w) fun j => (hx j).linear (M k j)

theorem convolution (S : Stage K b) (ht : 3*t ≤ u)
    (hx : ∀ i, Branches L W g (.full a.left) (a.leaf D) m u (x i))
    (hy : ∀ i, Branches L W g (.full a.right) (a.leaf D) n u (y i))
    (k : Fin b) :
    Branches L W g a.cut D (m+n) t
      (fun i w => S.mul (fun j => x j i w) (fun j => y j i w) k) := by
  let piece (r s : Fin b) (i) (w) :=
    if r.val+s.val=k.val then x r i w * y s i w
    else if r.val+s.val=k.val+b then S.δ * (x r i w * y s i w) else 0
  refine point_sum univ (x := fun r i w => ∑ s, piece r s i w) fun r =>
    point_sum univ (x := piece r) fun s => ?_
  have h := product (a := a) (D := D) ht (hx r) (hy s)
  by_cases h₁ : r.val + s.val = k.val
  · simp only [piece,ite_eq_left h₁]
    exact h
  by_cases h₂ : r.val + s.val = k.val+b
  · simp only [piece,ite_eq_right h₁,ite_eq_left h₂]
    exact h.linear S.δ
  simp only [piece,ite_eq_right h₁,ite_eq_right h₂]
  exact .known World.hasTapMod_zero

theorem gate (S : Stage K b) (ht : 3*t ≤ u)
    (hx : ∀ i, Branches L W g (.full a.left) (a.leaf D) m u (x i))
    (hy : ∀ i, Branches L W g (.full a.right) (a.leaf D) n u (y i)) (k : Fin b) :
    Branches L W g a.cut D (m+n) t
      (fun i w => S.gate (fun j => x j i w) (fun j => y j i w) k) :=
  convolution S ht (row S.M hx) (row S.M hy) k

theorem joined (S : Stage K b) (ht : 3*t ≤ u)
    (hx : ∀ i, Branches L W g (.full a.left) (a.leaf D) m u (x i))
    (hy : ∀ i, Branches L W g (.full a.right) (a.leaf D) n u (y i))
    (hz : ∀ i, W.Typed a.mid (z i))
    (hd : ∀ k, W.HasTapMod a.cut t 0 (fun i w =>
      S.gate (fun j => x j i w) (fun j => y j i w) k - z k i w)) (k : Fin b) :
    Branches L W g (.full a.mid) D (m+n) t (z k) := by
  refine (gate S ht hx hy k).narrow (hz k) ?_
  exact (hd k).neg.congr (.of_forall fun _ => funext fun _ => by simp)

end OAI.NumberTheory.Beal.Jets.Branches
end
end FileGBTree
