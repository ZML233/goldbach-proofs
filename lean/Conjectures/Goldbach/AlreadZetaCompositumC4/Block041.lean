import Conjectures.Goldbach.AlreadZetaCompositumC4.Block040
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block029
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block027
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block030
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block024
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block022

section FileRieszTreeHeat
/-!
# 旧页降温与热费用

旧窗在 Changes.warm 中出现的下端与 Warm.price 的分母相消。
即使窗口相距很远，也只需控制每窗对数长度，无须统一的绝对下端。
-/
noncomputable section
namespace Goldbach.Arithmetic.TreePrice
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Module WindowPrice Fan Finset Terminal
open Real (log)
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {E : Type} [Fintype E]
  {b d : ℕ} {J : Sector} {r ε κ u w c η : ℝ}

namespace Cooling

set_option maxHeartbeats 1000000 in
theorem single (D : Band) (hk : 0 < κ) (hu : 0 < u) (hw : 0 < w)
    (hc : 0 ≤ c) (ha : κ*u ≤ D.lo*ε) :
    κ*(Pack.tariff (b := b) J.mass c D / w) ≤
      J.mass*b*((Warm.fixedCost+c)*ε*(u*w)⁻¹) := by
  have hp := D.pos
  have he : κ / D.lo ≤ ε / u := (div_le_div_iff₀ hp hu).mpr (ha.trans_eq (mul_comm _ _))
  have hf := add_nonneg Warm.fixed_pos.le hc
  have hm := mul_nonneg J.mass_pos.le (Nat.cast_nonneg b : (0:ℝ) ≤ _)
  calc
    _ = J.mass*b*(κ/w*(D.width*(psi (D.lo/D.hi)+c))) := by unfold Pack.tariff; ring
    _ ≤ J.mass*b*(κ/w*((Warm.fixedCost+c)/D.lo)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Warm.price D hc) (by positivity)) hm
    _ = J.mass*b*((κ/D.lo)*(Warm.fixedCost+c)/w) := by ring
    _ ≤ J.mass*b*((ε/u)*(Warm.fixedCost+c)/w) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he hf) hw.le) hm
    _ = _ := by rw [mul_inv]; ring

set_option maxHeartbeats 1000000 in
theorem sum_page {m : ℝ} (hm : 0 ≤ m) (hr : 1 ≤ r) (hd : (2:ℝ)^d ≤ r)
    (he : (Fintype.card E:ℝ) ≤ r^3) (a : Path d → E → ℕ)
    (f : E → ℝ) (hf : ∀ i e, e ∈ Pack.live (a i) →
      f e ≤ m*(r^110*(r^200)⁻¹*r)) :
    (∑ i, ∑ e ∈ Pack.live (a i), f e) ≤ m := by
  have hp := zero_lt_one.trans_le hr
  let t := m*(r^110*(r^200)⁻¹*r)
  have ht : 0 ≤ t := by unfold t; positivity
  have hi (i : Path d) : (∑ e ∈ Pack.live (a i), f e) ≤ (Fintype.card E:ℝ)*t := by
    refine (sum_le_sum (s := Pack.live (a i)) (g := fun _ => t) (hf i)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ _) ht
  refine (sum_le_sum (s := univ) (fun i _ => hi i)).trans ?_
  rw [sum_const,card_univ,Fan.cardinal,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ r*(r^3*t) := by gcongr
    _ = m*(r^115/r^200) := by unfold t; rw [div_eq_mul_inv]; ring
    _ ≤ m := mul_le_of_le_one_right hm ((div_le_one (by positivity)).mpr
      (pow_le_pow_right₀ hr (by decide)))

set_option maxHeartbeats 1000000 in
theorem debit (Z : E → Band) (a : Path d → E → ℕ) (hr : 1 ≤ r) (hd : (2:ℝ)^d ≤ r)
    (he : (Fintype.card E:ℝ) ≤ r^3) (hε : 0 ≤ ε) (hs : ε ≤ (r^200)⁻¹)
    (hl : ∀ i e, e ∈ Pack.live (a i) → (Z e).len ≤ r^110) :
    losses J b Z a ε ≤ J.mass*b := by
  have hm := mul_nonneg J.mass_pos.le (Nat.cast_nonneg b : (0:ℝ) ≤ _)
  unfold losses Pack.loss
  refine sum_page hm hr hd he a (fun e => ∑ _ : Fin b, J.mass*(Z e).len*ε) ?_
  intro i e h
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show (b:ℝ)*(J.mass*(Z e).len*ε) = J.mass*b*((Z e).len*ε) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hm
  exact (mul_le_mul (hl i e h) hs hε (by positivity)).trans
    (le_mul_of_one_le_right (by positivity) hr)

variable [IsGalois ℚ K]
set_option maxHeartbeats 1300000 in
theorem premium (A : Plan K b d η J) (j : ℕ) (hb : 0 < b) (hc : A.changes j)
    (hR : RangeBound (A.leafAt j) A.S A.β (A.upper j) A.ℓ)
    (hr : 1 ≤ r) (hd : (2:ℝ)^d ≤ r) (he : (Fintype.card (A.page j).I:ℝ) ≤ r^3)
    (hs : A.ε j ≤ (r^200)⁻¹)
    (hw : (log A.v.resPrime.val * A.v.place.weight)⁻¹ ≤ r)
    (ht : Warm.fixedCost + ((A.leafAt j).width + A.upper j + 1) ≤ r^110) :
    A.κ j * ((A.stage j).all.fee / A.v.place.weight) ≤ J.mass*b := by
  let U := A.page j
  let c := (A.leafAt j).width + A.upper j + 1
  have h₀ : 0 ≤ c := add_nonneg (add_nonneg (RangeBound.width_nn _) hR.pos) zero_le_one
  have hf := Fan.fee (A.leafAt j) A.S A.β (radius (A.leafAt j) (A.upper j) A.ℓ)
    A.H A.ℓ U.bands U.windows A.T U.live (Warm.shaped _ hb hR)
  rw [Warm.rate] at hf
  have hv := A.v.place.weight_pos
  have hu : 0 < log A.v.resPrime.val :=
    Real.log_pos (by exact_mod_cast A.v.resPrime.property.one_lt)
  have hm := mul_nonneg J.mass_pos.le (Nat.cast_nonneg b : (0:ℝ) ≤ _)
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hf hv.le) (hc default).pos.le).trans ?_
  simp only [Pack.charge,Finset.sum_div,Finset.mul_sum]
  refine sum_page hm hr hd he U.live
    (fun e => A.κ j*(Pack.tariff (b := b) J.mass c (U.windows e) / A.v.place.weight)) ?_
  intro i e h
  refine (single (J := J) (b := b) (U.windows e) (hc i).pos hu hv h₀ ((hc i).warm e h)).trans ?_
  have hx := (hc i).debit
  have hy : 0 ≤ Warm.fixedCost+c := add_nonneg Warm.fixed_pos.le h₀
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul ht hs hx (by positivity)) hw (by positivity) (by positivity)) hm

end Cooling
end Goldbach.Arithmetic.TreePrice
end

/-!
# 实际活跃标记的总超额

逐个标签剥离 Stretch 造成的对数增宽。原宽由每个位置的实际次数
恒等式与对齐比值求出。空带、未激活项均不收费。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch
open Real (log)
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K] [Fintype B] [Fintype E] [Fintype J]
  {η κ H x C ℓ W z h : ℝ} {n k r : ℕ}

private theorem logstretch (g : Stretch η) (ht : η ≤ 1/2) :
    log ((1+η)/(1-η)) ≤ 4*η := by
  have hp := sub_pos.mpr g.lt
  have he : 0 ≤ η := le_of_lt g.pos
  refine (Real.log_le_sub_one_of_pos (div_pos (by positivity) hp)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ hp]
  nlinarith only [he,ht]

private theorem mark_piece (V : E → Period.Band Gal(K/ℚ)) (g : Stretch η)
    (hk : 0 < κ) (ht : η ≤ 1/2) (a : E → ℕ) (ha : ∀ e, a e ≤ 1) (i : E) :
    (if 0 < live V a i then (windows V g n hk i).len else 0) ≤
      (withOrders V a i).width + (n:ℝ)*(4*η) := by
  have he : 0 ≤ η := g.pos.le
  have hd : 0 ≤ (n:ℝ)*(4*η) := by positivity
  change _ ≤ (a i:ℝ) * log ((V i).hi/(V i).lo) + _
  rcases (V i).ordered.eq_or_lt with hi | hi
  · simpa [live,hi,div_self (show (V i).hi ≠ 0 by rw [← hi]; exact (V i).pos.ne')] using hd
  by_cases h : a i = 0
  · simpa [live,hi,h] using hd
  have hv : a i = 1 := by have := ha i; omega
  have hw : (actualBand V i).len = log ((V i).hi/(V i).lo) := by
    simp [actualBand,hi,Band.len]
  rw [if_pos (by simp [live,hi,hv]),windows,g.length,Band.len_scale,hw,hv,Nat.cast_one,one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (logstretch g ht) (by positivity))

theorem active_bands (V : E → Period.Band Gal(K/ℚ)) (g : Stretch η)
    (hk : 0 < κ) (ht : η ≤ 1/2) (a : Path n → E → ℕ) (ha : ∀ j i, a j i ≤ 1) :
    Plain.bands (live V ∘ a) (windows V g n hk) ≤
      width (withOrders V (∑ j, a j)) + (2:ℝ)^n*(Fintype.card E * (n*(4*η))) := by
  have he : width (withOrders V (∑ j, a j)) = ∑ j, width (withOrders V (a j)) := by
    simp only [Period.Family.width,Period.Band.width,withOrders,Finset.sum_apply,
      Nat.cast_sum,Finset.sum_mul]
    exact Finset.sum_comm
  rw [he,Plain.bands]
  have hx (j : Path n) :
      Plain.weight (live V (a j)) (windows V g n hk) ≤
        width (withOrders V (a j)) + Fintype.card E*(n*(4*η)) := by
    rw [Plain.weight,sum_filter]
    refine (sum_le_sum (s := univ) (fun i _ => mark_piece (n := n) V g hk ht (a j) (ha j) i)).trans_eq ?_
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Period.Family.width]
  refine (sum_le_sum (s := univ) (fun j _ => hx j)).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_univ,Fan.cardinal,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

namespace Inputs
variable [DecidableEq J] {M : Mixer B} {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (A : Inputs u q J n k C ℓ η W z)
  (F : Scale.Deep M K E r n k x C ℓ η W z h)

include F in
set_option maxHeartbeats 1000000 in
theorem marked_unit (hj : Fintype.card J ≤ r) (hx : ∀ i, src u q i = finrank ℚ K*z)
    (i : J → Row B) :
    A.marked ((r:ℝ)^300) i ≤ (r:ℝ)^300*(finrank ℚ K * boost z i) + 1 := by
  have hr := F.time.oneR
  have hr₀ : 0 < (r:ℝ) := zero_lt_one.trans_le hr
  have ht : η ≤ 1/2 := by
    refine F.stronger.trans ?_
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((by linarith only [F.time.rank] : (2:ℝ) ≤ r).trans (le_self_pow₀ hr (by decide)))
  have hm := active_bands A.V A.g A.hk ht (A.a i) (A.ha i)
  rw [width_input q A.a A.V u A.hv A.he hx i,Fintype.card_prod,Nat.cast_mul] at hm
  have hs : (Fintype.card J:ℝ) ≤ r := by exact_mod_cast hj
  have hd := F.depth
  have he := F.cardE
  have hn := F.mult
  have hv := F.stronger
  unfold marked
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (r:ℝ)^300)).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  have hp := F.eta0
  calc
    _ ≤ (r:ℝ)^300 * (r * ((r:ℝ)*r * (r*(4*((r:ℝ)^400)⁻¹)))) := by gcongr
    _ = (4*(r:ℝ)^304)/r^400 := by rw [div_eq_mul_inv]; ring
    _ ≤ 1 := (div_le_one (by positivity)).mpr
      (Scale.grow hr (by decide : 304 < 400) 4 (by linarith only [F.time.rank]))

end Inputs
end Goldbach.Arithmetic.Terminal
end
end FileRieszTreeHeat

section FileRieszTreeToll
/-!
# 逐页总价

用实际旧页低端抵消热费。只取逐带的对数长与每页词数作为上界，
整次升温不必保留所有页的共同下端。半径和叶宽只检查末页。
-/
noncomputable section
namespace Goldbach.Arithmetic.TreePrice.Plan
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Module WindowPrice Fan Finset Terminal
open Real (log exp)
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {b d j m : ℕ} {J : Sector}
  {η r : ℝ} (A : Plan K b d η J)

theorem upper_mono : Monotone A.upper := by
  refine monotone_nat_of_le_succ fun i => Real.exp_le_exp.mp ?_
  unfold upper
  rw [margin_step]
  exact le_add_of_nonneg_right debit_nn

theorem leaf_mono (hb : 0 < b) : Monotone fun i => (A.leafAt i).width := by
  intro i j hij
  change (A.leafAt i).width ≤ (A.leafAt j).width
  rw [A.width hb,A.width hb]
  have hp := Real.log_nonneg (by exact_mod_cast A.v.resPrime.property.one_le :
    1 ≤ (A.v.resPrime.val:ℝ))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hp)

structure PageSize (r : ℝ) (j : ℕ) : Prop where
  entries : (Fintype.card (A.page j).I:ℝ) ≤ r^3
  cool : A.ε j ≤ (r^200)⁻¹
  length : ∀ i e, e ∈ Pack.live ((A.page j).live i) → ((A.page j).windows e).len ≤ r^110

structure ScaleBounds (r : ℝ) (m : ℕ) : Prop where
  rank : 120 ≤ r
  deep : (2:ℝ)^d ≤ r
  degree : (finrank ℚ K:ℝ) ≤ r
  large : r^810 ≤ (b:ℝ)
  eps : η = ((b:ℝ)^4)⁻¹
  margin : A.ℓ = 64*log b
  short : A.ℓ ≤ r^101
  cap : A.upper m ≤ r
  total : (A.leafAt m).width ≤ 2*r^101
  height : 0 ≤ A.H
  ceiling : A.H ≤ r^300
  weight : (log A.v.resPrime.val * A.v.place.weight)⁻¹ ≤ r
  fixed : Warm.fixedCost + 1 ≤ r

variable {A} (F : A.ScaleBounds r m)
include F

theorem gate_unit (C : RangeBound A.R A.S A.β A.c A.ℓ) (hb : 0 < b) (hj : j ≤ m) :
    2 * costError (A.leafAt j) (A.upper j) A.ℓ η A.H d d ≤ J.mass*b := by
  have hr := F.rank
  have hr₁ : 1 ≤ r := by linarith
  have hbr := (Zoom.room hr F.large).1
  have hb₀ : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  have hη : 0 < η := by rw [F.eps]; positivity
  have hc := A.funded C hb j
  have hu := ((A.upper_mono hj).trans F.cap).trans (le_self_pow₀ hr₁ (by decide : 101 ≠ 0))
  have hw := (A.leaf_mono hb hj).trans F.total
  obtain ⟨hs,hs'⟩ := Zoom.span_room (A.leafAt j) hr F.large F.deep hw hc.pos hu C.margin F.short
  have hH := F.ceiling.trans ((pow_le_pow_right₀ hr₁ (by decide : 300 ≤ 810)).trans F.large)
  have hg := Zoom.gates (hr.trans hbr) (F.deep.trans hbr) (F.degree.trans hbr) F.height hH hs hs'
  rw [← F.eps,← F.margin] at hg
  rw [Launch.box_price _ A.T hη]
  refine mul_le_of_le_one_right (mul_nonneg J.mass_pos.le hb₀.le) ?_
  rw [mul_comm,← le_div_iff₀ (by positivity : 0 < (b:ℝ)^2)] at hg
  exact hg.trans ((div_le_one (by positivity)).mpr
    ((by norm_num : (1:ℝ)/2 ≤ 1).trans (one_le_pow₀ (hr₁.trans hbr))))

variable [IsGalois ℚ K]
set_option maxHeartbeats 1300000 in
theorem toll_unit (C : RangeBound A.R A.S A.β A.c A.ℓ) (hb : 0 < b) (hj : j < m)
    (hc : A.changes j) (hs : A.PageSize r j) : A.toll j ≤ J.mass*b*3 := by
  have hr := F.rank
  have hr₁ : 1 ≤ r := by linarith
  have hlim : Warm.fixedCost + ((A.leafAt j).width + A.upper j + 1) ≤ r^110 := by
    have hw := (A.leaf_mono hb hj.le).trans F.total
    have hu := (A.upper_mono hj.le).trans F.cap
    have hp := le_self_pow₀ hr₁ (by decide : 101 ≠ 0)
    linarith only [F.fixed,hu,hw,hp,Scale.grow hr₁ (by decide : 101 < 110) 4 (by linarith)]
  have ht := Cooling.premium A j hb hc (A.funded C hb j) hr₁ F.deep hs.entries hs.cool F.weight hlim
  have hd := Cooling.debit (J := J) (b := b) (A.page j).windows (A.page j).live hr₁ F.deep
    hs.entries (hc default).debit hs.cool hs.length
  have hg := gate_unit F C hb (show j+1 ≤ m from hj)
  unfold toll
  linarith only [ht,hd,hg]

theorem sum_tolls (C : RangeBound A.R A.S A.β A.c A.ℓ) (hb : 0 < b)
    (hc : ∀ j < m, A.changes j) (hs : ∀ j < m, A.PageSize r j) :
    (∑ j ∈ range m, A.toll j) ≤ J.mass*b*(3*m) := by
  refine (sum_le_sum (s := range m) (fun j hj =>
    toll_unit F C hb (mem_range.mp hj) (hc j (mem_range.mp hj)) (hs j (mem_range.mp hj)))).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

end Goldbach.Arithmetic.TreePrice.Plan
end
end FileRieszTreeToll

section FileRieszTreeRoute
/-!
# 从实际行选择数恢复升位次数

每个源行贡献相同整数次加位，另外两类行贡献零。
源宽与总收益的等式在这里从计数推出。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch Scale
open Real (log)
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K] [Fintype B] [Fintype E]
  [Fintype J] [DecidableEq J]
  {M : Mixer B} {k r n D l : ℕ} {η C ℓ W z h x : ℝ}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  {w : FinPlace K}

def rounds (t : ℕ) (i : J → Row B) : ℕ :=
  ∑ j, (i j).elim (fun _ => t) (fun _ => 0)

theorem count_boost (i : J → Row B) {t : ℕ} {p : ℕ}
    (hz : z = (2:ℝ)^(r+1)*(t*log p)) :
    boost z i = (2:ℝ)^(r+1)*(rounds t i*log p) := by
  rw [rounds,Nat.cast_sum,Finset.sum_mul,Finset.mul_sum,boost]
  refine sum_congr rfl fun j _ => ?_
  rcases i j with a|a|a
  · exact hz
  · simp [gamma,three]
  · simp [gamma,three]

namespace Scale.Deep
variable (F : Deep M K E n (r+1) k x C ℓ η W z h)
include F

theorem source_small : z ≤ x :=
  (le_mul_of_one_le_left F.z0 (show (1:ℝ) ≤ finrank ℚ K by
    exact_mod_cast (show 1 ≤ finrank ℚ K from Module.finrank_pos))).trans F.axis

theorem reserve_clock : 6*x ≤ n := by
  rcases le_total x 6 with hx|hx
  · linarith only [F.time.rank,hx]
  exact (mul_le_mul_of_nonneg_right hx (zero_le_one.trans F.time.one)).trans
    ((sq x).symm.le.trans ((pow_le_pow_right₀ F.time.one (by decide : 2 ≤ 8)).trans F.time.power))

theorem boost_bound (i : J → Row B) (hj : Fintype.card J ≤ n) :
    boost z i ≤ (n:ℝ)*x := by
  have ha : ∀ j, gamma z (i j) ≤ x := by
    intro j
    rcases i j with a|a|a
    · exact F.source_small
    · exact F.time.xpos.le
    · exact F.time.xpos.le
  refine (sum_le_sum (s := univ) (fun j _ => ha j)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) F.time.xpos.le

set_option maxHeartbeats 1000000 in
theorem round_budget (i : J → Row B) (hj : Fintype.card J ≤ n) {t p : ℕ}
    (hp : 2 ≤ p) (hz : z = (2:ℝ)^(r+1)*(t*log p)) :
    2 + 3*(rounds t i:ℝ) ≤ (n:ℝ)^2 := by
  have hlog : 1 ≤ 2*log p := by
    have he := (Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hp : (2:ℝ) ≤ p))
    linarith only [he]
  have hl : 1 ≤ (2:ℝ)^(r+1)*log p :=
    hlog.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))))
  have hq : (rounds t i:ℝ) ≤ boost z i := by
    rw [count_boost i hz,mul_left_comm]
    exact le_mul_of_one_le_right (by positivity) hl
  have hm := hq.trans (F.boost_bound i hj)
  have hn := mul_le_mul_of_nonneg_left F.reserve_clock (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have h₀ : 4 ≤ (n:ℝ)^2 := by nlinarith only [F.time.rank]
  linarith only [hm,hn,h₀]

end Scale.Deep

namespace Inputs
variable [IsGalois ℚ K] (A : Inputs u q J (r+1) k C ℓ η W z)
  [NeZero (D^l)]

/-- 原始历史。页序列、覆盖、叶和门均以账本中的实际函数为准。 -/
structure Route (w : FinPlace K) (D l n : ℕ) [NeZero (D^l)] (i : J → Row B) where
  G : Shape w D A.b
  L : Low K D
  δ : 𝓞 K
  c : ℝ
  seed : Seed G L A.β δ l c
  v : FinPlace K
  hp : (v.resPrime.val : Res w) ≠ 0
  hd : v.resPrime.val.Coprime D
  weight : (log v.resPrime.val * v.place.weight)⁻¹ ≤ n
  t : ℕ
  period : z = (2:ℝ)^(r+1)*(t*log v.resPrime.val)
  base_width : W = 2^(r+1) * (leaf G A.β l).width
  pages : ℕ → Page K (r+1)
  κ : ℕ → ℝ
  ε : ℕ → ℝ
  steps : ∀ j < rounds t i, (schedule G A.β δ l v (A.T i) c ℓ ((n:ℝ)^300) pages κ ε).changes j
  sizes : ∀ j < rounds t i, (schedule G A.β δ l v (A.T i) c ℓ ((n:ℝ)^300) pages κ ε).PageSize n j
  terminal : pages (rounds t i) = A.dataPage i
  leaves : raised (leaf G A.β l) A.β v.resPrime.val (rounds t i) = A.R i
  gates : stages G δ = A.S i
  radius : marginAt (leaf G A.β l) A.β v.resPrime.val c (rounds t i) = C

namespace Route
variable {A} {i : J → Row B} (X : A.Route w D l n i)

abbrev path := schedule X.G A.β X.δ l X.v (A.T i) X.c ℓ ((n:ℝ)^300) X.pages X.κ X.ε

theorem same : X.path.stage (rounds X.t i) = A.original ((n:ℝ)^300) i := by
  rw [A.reassemble]
  change packet (raised (leaf X.G A.β l) A.β X.v.resPrime.val (rounds X.t i)) (stages X.G X.δ) A.β
    (marginAt (leaf X.G A.β l) A.β X.v.resPrime.val X.c (rounds X.t i)) ℓ ((n:ℝ)^300)
    (X.pages (rounds X.t i)).bands (X.pages (rounds X.t i)).windows (A.T i)
      (X.pages (rounds X.t i)).live = _
  rw [X.terminal,X.leaves,X.gates,X.radius]

theorem reward : (rounds X.t i:ℝ) * X.path.reward =
    A.I.mass*A.b*((n:ℝ)^300*(finrank ℚ K*boost z i)) := by
  rw [count_boost i X.period]
  change (rounds X.t i:ℝ)*(2^(r+1)*Launch.gain K A.b X.v.resPrime.val A.I ((n:ℝ)^300)) = _
  unfold Launch.gain
  ring

theorem init_le : X.c ≤ C := by
  have hu := X.path.upper_mono (Nat.zero_le (rounds X.t i))
  exact hu.trans_eq X.radius

variable (F : Deep M K E n (r+1) k x C ℓ η W z h)
include F

theorem base_le : (leaf X.G A.β l).width ≤ (n:ℝ)^101 :=
  ((le_mul_of_one_le_left (RangeBound.width_nn _)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans_eq X.base_width.symm).trans F.hi

theorem last_le (hj : Fintype.card J ≤ n) :
    (X.path.leafAt (rounds X.t i)).width ≤ 2*(n:ℝ)^101 := by
  have hs : (2:ℝ)^(r+1)*(X.path.leafAt (rounds X.t i)).width ≤ W+boost z i := by
    change (2:ℝ)^(r+1)*(raised (leaf X.G A.β l) A.β X.v.resPrime.val (rounds X.t i)).width ≤ _
    rw [X.leaves]
    exact A.hsize i
  have hu := (le_mul_of_one_le_left (RangeBound.width_nn _)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans hs
  have hx := mul_le_mul_of_nonneg_left F.time.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have hv := pow_le_pow_right₀ F.time.oneR (by decide : 2 ≤ 101)
  linarith only [hu,F.hi,F.boost_bound i hj,hx,hv]

theorem bounds (hj : Fintype.card J ≤ n) (hb : (n:ℝ)^810 ≤ A.b)
    (hl : ℓ = 64*log A.b) (hη : η = ((A.b:ℝ)^4)⁻¹) :
    X.path.ScaleBounds n (rounds X.t i) :=
  ⟨F.time.rank,F.mult,F.deg,hb,hη,hl,F.margin_small,
    X.radius.le.trans F.width,X.last_le F hj,by change 0 ≤ (n:ℝ)^300; positivity,
    le_rfl,X.weight,F.cheb⟩

end Route
end Inputs
end Goldbach.Arithmetic.Terminal
end

/-!
# 共同深度的中段结论

以实际页历史 Route 为输入。逐行付款后只余 2+3m，m 从该行的
源位置直接计数。所有允许的共同顶和异顶共享这个缺额上界。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Inputs
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch Scale
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype E] [Fintype J] [DecidableEq J]
  {M : Mixer B} {k r n D l : ℕ} {η C ℓ W z h x : ℝ}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  {w : FinPlace K} [NeZero (D^l)] [NeZero (Purse.modulus D l r)]
  {A : Inputs u q J (r+1) k C ℓ η W z}
  (Ξ : PriceSystem K) (F : Deep M K E n (r+1) k x C ℓ η W z h)
  (hb : (n:ℝ)^810 ≤ A.b) (hl : ℓ = 64*Real.log A.b)
  (hη : η = ((A.b:ℝ)^4)⁻¹) (hh : 0 < h) (hj : Fintype.card J ≤ n)
  (hx : ∀ i, src u q i = finrank ℚ K*z)

include F hb hl hη hh hj
set_option maxHeartbeats 2000000 in
theorem Route.paid {i : J → Row B} (X : A.Route w D l n i) :
    A.I.mass*A.b*(h*capacity w (Purse.modulus D l r) r - 1 +
      (n:ℝ)^300*(finrank ℚ K*boost z i) - 3*rounds X.t i) ≤
      net w D l r Ξ.C (A.original ((n:ℝ)^300) i) h := by
  have st := F.seed_start X.seed hb (X.base_le F) hη hh
  have hd := F.initial_cost (leaf X.G A.β l) hb (X.base_le F) st.rangeBound.pos X.init_le hl hη hh.le
  have hz : 1 ≤ (A.b:ℝ)^2 :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ A.b from A.hb) : 1 ≤ (A.b:ℝ))
  have h₀ : A.I.mass*A.b*(h*capacity w (Purse.modulus D l r) r - 1) ≤
      net w D l r Ξ.C (X.path.stage 0) h :=
    (unit_floor A.hb hd).trans (opening_zoom st hz Ξ (A.T i) (X.pages 0))
  have htop : h ≤ (n:ℝ)^300/3^(r+1) :=
    (le_div_iff₀ (by positivity)).mpr ((mul_comm _ _).le.trans F.markers)
  have hist := X.path.history w D l r Ξ st.rangeBound A.hb X.hp
    (show X.v.resPrime.val.Coprime (Purse.modulus D l r) from X.hd.pow_right _)
    htop (rounds X.t i) X.steps
  have ht := Plan.sum_tolls (X.bounds F hj hb hl hη) st.rangeBound A.hb X.steps X.sizes
  rw [X.same,X.reward] at hist
  linarith only [hist,h₀,ht]

include hx
theorem Route.gap_count {i : J → Row B} (X : A.Route w D l n i) :
    A.gap w D l r Ξ ((n:ℝ)^300) h i ≤ 2 + 3*(rounds X.t i:ℝ) := by
  have hs := mul_pos A.I.mass_pos (Nat.cast_pos.mpr A.hb : (0:ℝ) < A.b)
  have hu := (le_div_iff₀ hs).mpr ((mul_comm _ _).le.trans (X.paid Ξ F hb hl hη hh hj))
  have hm := A.marked_unit F hj hx i
  unfold gap
  linarith only [hu,hm]

theorem Route.gap_square {i : J → Row B} (X : A.Route w D l n i) :
    A.gap w D l r Ξ ((n:ℝ)^300) h i ≤ (n:ℝ)^2 :=
  (X.gap_count Ξ F hb hl hη hh hj hx).trans
    (F.round_budget i hj X.v.resPrime.property.two_le X.period)

variable (X : ∀ i, A.Route w D l n i) {P : ℕ} [NeZero P]
  (hp : P ∣ Purse.modulus D l r)

include X hp

theorem middle_shortage [Nonempty B] {t : ℝ} (ht : t ≤ h) :
    A.shortage Ξ P ((n:ℝ)^300) h t ≤ (n:ℝ)^2 := by
  let i : J → Row B := fun _ => .inl (Classical.arbitrary B)
  have hw : finrank ℚ K*W = capacity w (Purse.modulus D l r) r := by
    rw [capacity,Purse.amount (X i).G A.β l r A.hb,mul_assoc]
    exact congrArg (fun y : ℝ => (finrank ℚ K:ℝ)*y) (X i).base_width
  refine (A.shortage_le w D l r Ξ P _ hp ht).trans ?_
  rw [hw,sub_self,mul_zero,zero_add]
  exact expect_le univ_nonempty fun j _ => (X j).gap_square Ξ F hb hl hη hh hj hx

variable {ρ d : ℝ} {s j : ℕ} (m : J → Bool) (Y : Schedule.Layout M ρ s j (M.notch u q))

theorem middle_nominal (ht : ∀ i, height (board M u q m Y) d i ≤ h) :
    (d + Board.center (board M u q m Y)) * (finrank ℚ K*W - Plain.slope K P) -
      (n:ℝ)^2 ≤ A.nominal M m Y Ξ P ((n:ℝ)^300) h d := by
  let _ : Nonempty B := ⟨M.root⟩
  let i : J → Row B := fun _ => .inl M.root
  have hw : finrank ℚ K*W = capacity w (Purse.modulus D l r) r := by
    rw [capacity,Purse.amount (X i).G A.β l r A.hb,mul_assoc]
    exact congrArg (fun y : ℝ => (finrank ℚ K:ℝ)*y) (X i).base_width
  refine le_trans ?_ (A.nominal_lower w D l r Ξ P M m Y _ hp ht)
  exact sub_le_sub (by rw [hw]) (expect_le univ_nonempty fun j _ =>
    (X j).gap_square Ξ F hb hl hη hh hj hx)

theorem middle_value (hρ : 0 < ρ) (ht : d + Fintype.card J*Y.U ≤ h) :
    (d + Board.center (board M u q m Y)) * (finrank ℚ K*W - Plain.slope K P) -
      (n:ℝ)^2 - margin J E (r+1) ((n:ℝ)^300) A.step ≤ A.value M m Y Ξ P ((n:ℝ)^300) h d :=
  A.below M m Y Ξ P (by positivity) h d
    (middle_nominal Ξ F hb hl hη hh hj hx X hp m Y fun i =>
      (height_limits M u q m Y hρ d i).2.trans ht)

end Goldbach.Arithmetic.Terminal.Inputs
end

/-! ## 把实际下界送进 GBTravel 的两个移动矩形 -/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open Real (log)
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K] [Fintype B] [Fintype E]
  [Fintype J] [DecidableEq J]
  {M : Mixer B} {k r n D l a b s j : ℕ} {η C ℓ W z h x ρ d y : ℝ}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  {w : FinPlace K} [NeZero (D^l)] [NeZero (Purse.modulus D l r)]
  {A : Inputs u q J (r+1) k C ℓ η W z}

/-- 满商已有足够的对数宽度。前缀无需另外给出对数上界。 -/
theorem width_prefix {G : Shape w D A.b}
    (hW : W = 2^(r+1)*(Launch.leaf G A.β l).width)
    {P : ℕ} [NeZero P] (hp : P ∣ Purse.modulus D l r) : log P ≤ W := by
  have hle := Nat.le_of_dvd (NeZero.pos _) hp
  have hh : Purse.modulus D l r = (D^l)^(2^(r+1)) := by
    rw [Purse.modulus,← pow_mul,Nat.mul_comm l]
  have hu := Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos P) : (0:ℝ) < P)
    (Nat.cast_le.mpr hle)
  rw [hh,Nat.cast_pow,Real.log_pow,Nat.cast_pow,Nat.cast_ofNat] at hu
  refine hu.trans (le_trans ?_ hW.ge)
  rw [Launch.width G A.β A.hb l,← G.width A.hb]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (RangeBound.width_nn _)) (by positivity)

variable [IsGalois ℚ K]
set_option maxHeartbeats 1600000 in
/-- a 格共同升顶及多一列的前缀平移都可用同一批实际历史。
    几何取参只需提供原矩形范围和最大前缀整除，不输入任何价格。 -/
theorem Box.from_routes (F : Deep M K E n (r+1) k x C ℓ η W z h)
    (Y : Schedule.Layout M ρ s j (M.notch u q)) (Ξ : PriceSystem K)
    (P : ℕ → ℕ) [∀ t, NeZero (P t)] (X : ∀ i, A.Route w D l n i)
    (hb : (n:ℝ)^810 ≤ A.b) (hl : ℓ = 64*log A.b) (hη : η = ((A.b:ℝ)^4)⁻¹)
    (hs : A.step = 1/(16*(A.b:ℝ))) (hh : 0 < h) (hj : Fintype.card J ≤ n)
    (hx : ∀ i, src u q i = finrank ℚ K*z)
    (hρ : 0 < ρ) (hU : 1+Y.U ≤ x) (hb' : b ≤ 1)
    (ht : ∀ i < n^6+a, 0 ≤ d + (i:ℝ)*y ∧ d + (i:ℝ)*y + Fintype.card J*Y.U ≤ h)
    (hp : ∀ t ≤ n^6, P t ∣ Purse.modulus D l r) :
    Box A Y Ξ P n a b x ((n:ℝ)^300) h d y := by
  let _ : Nonempty B := ⟨M.root⟩
  have hdiv (t : ℕ) (hu : t < n^6+b) := hp t (by omega)
  refine ⟨hj,hρ,hU,F.markers,le_rfl,?_,hx,ht,?_,?_⟩
  · rw [hs,← one_div]
    have hn := F.time.pos
    exact one_div_le_one_div_of_le (by positivity)
      (((pow_le_pow_right₀ F.time.oneR (by decide : 360 ≤ 810)).trans hb).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num)))
  · exact fun t hu => width_prefix (A := A) (X (fun _ => .inl M.root)).base_width (hdiv t hu)
  · exact fun i hi t hu => Inputs.middle_shortage Ξ F hb hl hη hh hj hx X
      (hdiv t hu) (ht i hi).2

end Goldbach.Arithmetic.Terminal.Scale
end
end FileRieszTreeRoute

section FileRieszTreePeriods
/-!
# 给定带表的逐轮启用

阶梯页只增不删。先给出一般的分批插入准则，允许每片在不同路径
有不同启用时间和不同的 Frobenius 次数。再构造任意长、任意小正
相对损失的几何周期列作为实例，无需完全分裂。
-/
noncomputable section
namespace Goldbach.Arithmetic.TreePrice
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField WindowPrice Fan Finset Jets
open Filter Topology

structure Batches (K : Type) [Field K] [NumberField K] (d : ℕ) where
  I : Type
  [fin : Fintype I]
  bands : I → Goldbach.Cubic.Period.Band Gal(K/ℚ)
  windows : I → Band
  time : Path d → I → ℕ
  amount : Path d → I → ℕ

variable {K : Type} [Field K] [NumberField K] {d : ℕ}

namespace Batches
variable (U : Batches K d)

instance : Fintype U.I := U.fin

def count (j : ℕ) (i : Path d) (e : U.I) := if U.time i e < j then U.amount i e else 0

def page (j : ℕ) : Page K d where
  I := U.I
  bands := U.bands
  windows := U.windows
  live := U.count j

theorem active (j : ℕ) (i : Path d) (e : U.I) :
    e ∈ Pack.live (U.count j i) ↔ U.time i e < j ∧ 0 < U.amount i e := by
  rw [Pack.live,Finset.mem_filter (p := fun x : U.I => 0 < U.count j i x)]
  by_cases ht : U.time i e < j <;> simp [count,ht]

theorem old (j : ℕ) (i : Path d) :
    Pack.live (U.count j i) ⊆ Pack.live (U.count (j+1) i) := by
  intro e he
  obtain ⟨ht,ha⟩ := (U.active j i e).mp he
  exact (U.active (j+1) i e).mpr ⟨Nat.lt_succ_of_lt ht,ha⟩

variable [IsGalois ℚ K] (v : FinPlace K) {H κ ε : ℝ}

/-- 新片的判据只涉及当前批。老片只用一次温度比较。 -/
theorem insert (j : ℕ) (hu : v.abv (discr K) = 1) (hk : 0 < κ)
    (hH : 0 ≤ H) (he : 0 ≤ ε) (i : Path d) {D : Band} (hd : Period v.resPrime D)
    (hc : H * D.hi ≤ κ * Real.log v.resPrime.val)
    (hw : ∀ e, U.time i e < j → 0 < U.amount i e →
      κ * Real.log v.resPrime.val ≤ (U.windows e).lo * ε)
    (hl : ∀ e, U.time i e = j → 0 < U.amount i e →
      H * (U.windows e).hi ≤ κ * Real.log v.resPrime.val)
    (m : U.I → ℕ)
    (cover : ∀ σ : Gal(K/ℚ), ∀ r ∈ D, ∃ e, U.time i e = j ∧ 0 < U.amount i e ∧
      (U.bands e).tag = frob v ^ m e * σ ∧ (v.resPrime.val:ℝ)^m e * r ∈ U.windows e) :
    Launch.Changes (U.page j).bands ((U.page j).live i) (U.page j).windows
      (U.page (j+1)).bands ((U.page (j+1)).live i) (U.page (j+1)).windows v κ H ε := by
  refine ⟨hk,hu,hH,he,?_,?_,?_⟩
  · exact fun e hx => ⟨e,U.old j i hx,rfl,le_rfl⟩
  · intro e hx
    obtain ⟨ht,ha⟩ := (U.active j i e).mp hx
    exact hw e ht ha
  · let S := univ.filter fun e => U.time i e = j ∧ 0 < U.amount i e
    have hS (e : U.I) : e ∈ S ↔ U.time i e = j ∧ 0 < U.amount i e := by
      unfold S
      rw [Finset.mem_filter (p := fun x : U.I => U.time i x = j ∧ 0 < U.amount i x)]
      exact and_iff_right (mem_univ _)
    refine ⟨S,m,D,?_,hd,hc,?_,?_⟩
    · intro e hx
      obtain ⟨ht,ha⟩ := (hS e).mp hx
      exact (U.active (j+1) i e).mpr ⟨ht.trans_lt (Nat.lt_succ_self _),ha⟩
    · intro σ r hr
      obtain ⟨e,ht,ha,hg,hy⟩ := cover σ r hr
      exact ⟨e,(hS e).mpr ⟨ht,ha⟩,hg,hy⟩
    · intro e hx
      obtain ⟨ht,ha⟩ := (hS e).mp hx
      exact hl e ht ha

end Batches

namespace Tower
variable (v : FinPlace K) {q z : ℝ}

def zone (hq : 0 < q) (hz : 0 < z) (j : ℕ) : Band where
  lo := z * q^j
  hi := v.resPrime.val * (z * q^j)
  pos := mul_pos hz (pow_pos hq j)
  lt := lt_mul_of_one_lt_left (mul_pos hz (pow_pos hq j)) (prime_gt v.resPrime)

variable (hq : 0 < q) (hz : 0 < z)

theorem period (j : ℕ) : Period v.resPrime (zone v hq hz j) := rfl

def warm (H : ℝ) (j : ℕ) :=
  H * (zone v hq hz j).hi / Real.log v.resPrime.val

def error (q H : ℝ) := H * v.resPrime.val * q

theorem balance (H : ℝ) (j : ℕ) :
    warm v hq hz H j * Real.log v.resPrime.val = H * (zone v hq hz j).hi :=
  div_mul_cancel₀ _ (Real.log_pos (prime_gt v.resPrime)).ne'

theorem earlier (h₁ : q ≤ 1) {H : ℝ} (hH : 0 < H) {i j : ℕ} (hij : i < j) :
    warm v hq hz H j * Real.log v.resPrime.val ≤ (zone v hq hz i).lo * error v q H := by
  rw [balance]
  change H * (v.resPrime.val * (z * q^j)) ≤ z * q^i * (H * v.resPrime.val * q)
  have hpow := pow_le_pow_of_le_one hq.le h₁ (show i+1 ≤ j from hij)
  calc
    _ ≤ H * (v.resPrime.val * (z * q^(i+1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpow hz.le) (Nat.cast_nonneg _)) hH.le
    _ = _ := by rw [pow_succ]; ring

variable [IsGalois ℚ K]

/-- 每条路径的第 j 批是第 j 个周期的全部标签。 -/
def blocks (d n : ℕ) : Batches K d where
  I := Fin n × Gal(K/ℚ)
  bands := fun x =>
    let D := zone v hq hz x.1.val
    ⟨x.2,1,D.lo,D.hi,D.pos,D.lt.le⟩
  windows := fun x => zone v hq hz x.1.val
  time := fun _ x => x.1.val
  amount := fun _ _ => 1

theorem changes (h₁ : q ≤ 1) (hu : v.abv (discr K) = 1) {H : ℝ} (hH : 0 < H)
    (d n : ℕ) (j : ℕ) (hj : j < n) (i : Path d) :
    let U := blocks v hq hz d n
    Launch.Changes (U.page j).bands ((U.page j).live i) (U.page j).windows
      (U.page (j+1)).bands ((U.page (j+1)).live i) (U.page (j+1)).windows
        v (warm v hq hz H j) H (error v q H) := by
  have hk : 0 < warm v hq hz H j := div_pos (mul_pos hH (zone v hq hz j).hi_pos)
    (Real.log_pos (prime_gt v.resPrime))
  have he : 0 ≤ error v q H := mul_nonneg (mul_nonneg hH.le (Nat.cast_nonneg _)) hq.le
  refine (blocks v hq hz d n).insert v j hu hk hH.le he i (period v hq hz j)
    (balance v hq hz H j).ge ?_ ?_ (fun _ => 0) ?_
  · exact fun x ht _ => earlier v hq hz h₁ hH (i := x.1.val) ht
  · intro x ht _
    change x.1.val = j at ht
    change H * (zone v hq hz x.1.val).hi ≤ _
    rw [ht,balance]
  · intro σ r hr
    refine ⟨(⟨j,hj⟩,σ),rfl,Nat.zero_lt_one,?_,?_⟩
    · change σ = frob v ^ (0:ℕ) * σ
      rw [pow_zero,one_mul]
    · rw [pow_zero,one_mul]
      exact hr

/- 旧片的付费含有小因子 q^(j-i)。保留精确的 Band.width 和 psi 项，
   不以极小窗口上的未加权费用为上界。 -/
theorem tariff_shift (H w c : ℝ) (b : ℕ) {i j : ℕ} (hij : i ≤ j) :
    warm v hq hz H j * Pack.tariff (b := b) w c (zone v hq hz i) =
      q^(j-i) * (warm v one_pos hz H 0 * Pack.tariff (b := b) w c (zone v one_pos hz 0)) := by
  have hp := pow_pos hq i
  have he : zone v hq hz i = (zone v one_pos hz 0).scale (q^i) hp := by
    apply Band.ext <;> simp only [Band.lo_scale,Band.hi_scale,zone,pow_zero] <;> ring
  have hw : warm v hq hz H j = q^(j-i) * q^i * warm v one_pos hz H 0 := by
    rw [← pow_add,Nat.sub_add_cancel hij]
    simp only [warm,zone,pow_zero]
    ring
  rw [he,hw,Pack.tariff,Pack.tariff,Band.width_scale,Band.lo_scale,Band.hi_scale,
    mul_div_mul_left _ _ hp.ne']
  field_simp

def released (K : Type) [Field K] [NumberField K] (n j : ℕ) :=
  (univ : Finset (Fin n × Gal(K/ℚ))).filter fun x => x.1.val < j

theorem mem_released {n j : ℕ} (x : Fin n × Gal(K/ℚ)) :
    x ∈ released K n j ↔ x.1.val < j := by
  rw [released,Finset.mem_filter (p := fun y : Fin n × Gal(K/ℚ) => y.1.val < j)]
  exact and_iff_right (mem_univ _)

/-- 第 j 轮中除内部节点误差以外的全部支出，延拓为 q 的多项式。 -/
def fading (n d j b : ℕ) (w c H q : ℝ) : ℝ :=
  (∑ _i : Path d, ∑ _x ∈ released K n j,
    ∑ _k : Fin b, w * Real.log v.resPrime.val * error v q H) +
  (∑ _i : Path d, ∑ x ∈ released K n j,
    q^(j-x.1.val) * (warm v one_pos hz H 0 *
      Pack.tariff (b := b) w c (zone v one_pos hz 0))) / v.place.weight

theorem live_eq (n j : ℕ) (i : Path d) :
    Pack.live (((blocks v hq hz d n).page j).live i) = released K n j := by
  change Pack.live ((blocks v hq hz d n).count j i) = _
  ext x
  rw [Batches.active]
  refine Iff.trans ?_ (mem_released (K := K) (n := n) (j := j) x).symm
  change (x.1.val < j ∧ 0 < (1:ℕ)) ↔ x.1.val < j
  exact and_iff_left Nat.zero_lt_one

theorem fading_exact (n d j b : ℕ) (J : Sector) (c H : ℝ) :
    let P := (blocks v hq hz d n).page j
    losses J b P.windows P.live (error v q H) + warm v hq hz H j *
      ((∑ i, Pack.charge (b := b) (P.live i) P.windows J.mass c) / v.place.weight) =
    fading v hz n d j b J.mass c H q := by
  let P := (blocks v hq hz d n).page j
  have he (i : Path d) : Pack.live (P.live i) = released K n j :=
    live_eq v hq hz n j i
  dsimp only
  unfold losses fading
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) ?_
  · unfold Pack.loss
    rw [he i]
    refine sum_congr rfl fun x _ => sum_congr rfl fun _ _ => ?_
    change J.mass * (zone v hq hz x.1.val).len * _ = _
    rw [(period v hq hz x.1.val).len]
  · rw [← mul_div_assoc,mul_sum]
    refine congrArg (fun y => y / v.place.weight) (sum_congr rfl fun i _ => ?_)
    change warm v hq hz H j * (∑ x ∈ Pack.live (P.live i),
      Pack.tariff (b := b) J.mass c (P.windows x)) = _
    rw [he i]
    change warm v hq hz H j * (∑ x ∈ released K n j,
      Pack.tariff (b := b) J.mass c (zone v hq hz x.1.val)) = _
    rw [Finset.mul_sum]
    exact sum_congr rfl fun x hx =>
      tariff_shift v hq hz H J.mass c b (Nat.le_of_lt ((mem_released (K := K) (j := j) x).mp hx))

theorem fading_zero (n d j b : ℕ) (w c H : ℝ) :
    fading v hz n d j b w c H 0 = 0 := by
  have hz' (x : Fin n × Gal(K/ℚ)) (hx : x ∈ released K n j) :
      (0:ℝ)^(j-x.1.val) = 0 :=
    zero_pow (Nat.sub_pos_of_lt ((mem_released (K := K) (j := j) x).mp hx)).ne'
  unfold fading
  rw [show error v 0 H = 0 by simp [error]]
  simp only [mul_zero,sum_const_zero,zero_add]
  refine (congrArg (fun y => y / v.place.weight) (sum_eq_zero fun _ _ =>
    sum_eq_zero fun x hx => ?_)).trans (zero_div _)
  rw [hz' x hx,zero_mul]

/-- 所有有限轮共用一个严格正的尺度比。 -/
theorem choose_ratio (n d b : ℕ) (w H : ℝ) (c : ℕ → ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∑ j ∈ range n, fading v hz n d j b w (c j) H q < a := by
  let f (x : ℝ) := ∑ j ∈ range n, fading v hz n d j b w (c j) H x
  have hf : Continuous f := by
    unfold f fading error
    fun_prop
  have h₀ : f 0 = 0 := sum_eq_zero fun j _ => fading_zero v hz n d j b w (c j) H
  have hm : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : ContinuousWithinAt f (Set.Ioi 0) 0 := hf.continuousWithinAt
    simpa only [h₀] using hc.tendsto
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  have hlt : ∀ᶠ y : ℝ in 𝓝[>] 0, y < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1))
  obtain ⟨x,hx,hy,hu⟩ := (hpos.and (hlt.and (hm.eventually (gt_mem_nhds ha)))).exists
  exact ⟨x,hx,hy,hu⟩

open Width Launch Module Joint
variable {v₀ : FinPlace K} {D l k b : ℕ} [NeZero (D^l)] [NeZero (Purse.modulus D l k)]
  {c ℓ η H a h t : ℝ} {δ : 𝓞 K} {β : Basis (K →+* ℂ) ℤ (𝓞 K)}
  {A : Shape v₀ D b} {L : Low K D} {J : Sector}

set_option maxHeartbeats 2300000 in
/-- 先选尺度，再对一切真实价格同时成立。任意有限轮只保留启动费、
    两倍门误差和任意给定的小正数。没有额外的覆盖或付费假设。 -/
theorem attain (B : Start A L β δ l k c ℓ η H a h t)
    (T : Tree η (k+1) J) (hp : (v.resPrime.val : Res v₀) ≠ 0)
    (hD : v.resPrime.val.Coprime D) (hu : v.abv (discr K) = 1)
    {r e C : ℝ} (ha : A.Bounds r e C) (hr : 3 * ModO.repConstant β ≤ r)
    (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ (q : ℝ) (hq : 0 < q), q < 1 ∧
      let U := schedule A β δ l v T c ℓ H (blocks v hq hz (k+1) n).page
        (warm v hq hz H) (fun _ => error v q H)
      (∀ j < n, U.changes j) ∧
      (∑ j ∈ range n, U.bill e j) <
        (∑ j ∈ range n, 2 * costError (U.leafAt (j+1)) (U.upper (j+1)) ℓ η H (k+1) (k+1)) + ε ∧
      ∀ Ξ : PriceSystem K,
        floorPrice A β l k J c ℓ η H a h t + n * U.reward -
          (∑ j ∈ range n, 2 * costError (U.leafAt (j+1)) (U.upper (j+1)) ℓ η H (k+1) (k+1)) - ε <
          net v₀ D l k Ξ.C (U.stage n) h := by
  have ht := B.temp.trans_lt B.room
  have hn : 0 ≤ 8*centerBound (size A L l) (k+1) t := by
    unfold centerBound
    positivity
  have hH : 0 < H := (add_pos_of_pos_of_nonneg ht hn).trans_le B.cap
  let u (j : ℕ) := Pack.baseband (leaf A β l) e + j * Real.log v.resPrime.val
  obtain ⟨x,hx,hx₁,hxε⟩ := choose_ratio v hz n (k+1) b J.mass H u he
  let pages := (blocks v hx hz (k+1) n).page
  let U := schedule A β δ l v T c ℓ H pages (warm v hx hz H) (fun _ => error v x H)
  have hs : ∀ j < n, U.changes j := fun j hj i => changes v hx hz hx₁.le hu hH (k+1) n j hj i
  let gate (j : ℕ) := 2 * costError (U.leafAt (j+1)) (U.upper (j+1)) ℓ η H (k+1) (k+1)
  have hbill (j : ℕ) : U.bill e j = gate j + fading v hz n (k+1) j b J.mass (u j) H x := by
    rw [← fading_exact v hx hz n (k+1) j b J (u j) H, Plan.bill, add_comm (losses ..),
      (add_assoc)]
    rfl
  have hs' : (∑ j ∈ range n, U.bill e j) < (∑ j ∈ range n, gate j) + ε := by
    simp_rw [hbill]
    rw [sum_add_distrib]
    linarith only [hxε]
  refine ⟨x,hx,hx₁,hs,hs',?_⟩
  intro Ξ
  refine lt_of_lt_of_le ?_ (actual_billed B Ξ v T pages (warm v hx hz H)
    (fun _ => error v x H) hp hD ha hr n hs)
  change _ - (∑ j ∈ range n, gate j) - ε < _ - ∑ j ∈ range n, U.bill e j
  rw [← sub_add_eq_sub_sub]
  exact sub_lt_sub_left hs' _

end Tower
end Goldbach.Arithmetic.TreePrice
end
end FileRieszTreePeriods

section FileRieszTreePages
/-!
# 在同一张末页上分批释放标记

用原始周期覆盖和新旧窗高低端的分离构造真实 Changes。
每一步只过滤末页的活跃标签，故末页总宽已控制所有旧窗。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Inputs
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width Jets
open TreePrice TreePrice.Depth TreePrice.Zoom Launch Scale
open Real (log)
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K] [Fintype B] [Fintype E] [Fintype J]
  [DecidableEq J] {M : Mixer B} {k r n D l : ℕ} {η C ℓ W z h x : ℝ}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (A : Inputs u q J (r+1) k C ℓ η W z)
  (F : Deep M K E n (r+1) k x C ℓ η W z h)
  {w : FinPlace K}

private theorem len_nn (V : Band) : 0 ≤ V.len :=
  Real.log_nonneg ((one_le_div V.pos).mpr V.lt.le)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
include F in
theorem live_length (hj : Fintype.card J ≤ n) (hx : ∀ i, src u q i = finrank ℚ K*z)
    (i : J → Row B) (a : Path (r+1)) (e : J × E) (he : 0 < A.activeAt i a e) :
    ((A.dataPage i).windows e).len ≤ (n:ℝ)^110 := by
  let Z := (A.dataPage i).windows
  let f := A.activeAt i
  have hwt (j : Path (r+1)) : 0 ≤ Plain.weight (f j) Z :=
    sum_nonneg fun _ _ => len_nn _
  have hem : e ∈ Pack.live (f a) := by
    rw [Pack.live,Finset.mem_filter (p := fun y : J × E => 0 < f a y)]
    exact ⟨mem_univ e,he⟩
  have hw : (Z e).len ≤ Plain.bands f Z :=
    (single_le_sum (s := Pack.live (f a)) (f := fun i => (Z i).len)
      (fun _ _ => len_nn _) hem).trans
      (single_le_sum (f := fun j => Plain.weight (f j) Z) (fun j _ => hwt j) (mem_univ a))
  have hp := F.time.oneR
  have hH : 1 ≤ (n:ℝ)^300 := one_le_pow₀ hp
  have hm : (n:ℝ)^300*(Z e).len ≤ (n:ℝ)^300*(finrank ℚ K*boost z i) + 1 :=
    (mul_le_mul_of_nonneg_left hw (zero_le_one.trans hH)).trans (A.marked_unit F hj hx i)
  have hu : (Z e).len ≤ finrank ℚ K*boost z i + 1 := by
    have hm' : (n:ℝ)^300*(Z e).len ≤ (n:ℝ)^300*(finrank ℚ K*boost z i + 1) := by
      rw [mul_add,mul_one]
      exact hm.trans (add_le_add le_rfl hH)
    exact le_of_mul_le_mul_left hm' (zero_lt_one.trans_le hH)
  have hv : finrank ℚ K*boost z i ≤ (n:ℝ)^3 := by
    calc
      _ ≤ (finrank ℚ K:ℝ)*(n*x) :=
        mul_le_mul_of_nonneg_left (F.boost_bound i hj) (by positivity)
      _ ≤ (n:ℝ)*((n:ℝ)*n) := by
        have hdeg := F.deg
        have hle := F.time.le
        have := F.time.xpos
        gcongr
      _ = _ := by ring
  have ht := Scale.grow hp (by decide : 3 < 110) 2 (by linarith only [F.time.rank])
  exact hu.trans (by linarith only [hv,one_le_pow₀ hp (n := 3),ht])

variable [IsGalois ℚ K] {A} {i : J → Row B}

/-- 各层的原始几何资料。peak 同时容纳基准周期和该层各标签的上端。 -/
structure Release (A : Inputs u q J (r+1) k C ℓ η W z) (v : FinPlace K)
    (i : J → Row B) (n m : ℕ) where
  time : Path (r+1) → J × E → ℕ
  zone : ℕ → Band
  peak : ℕ → ℝ
  turns : ℕ → Path (r+1) → J × E → ℕ
  unram : v.abv (NumberField.discr K) = 1
  last : ∀ a e, 0 < A.activeAt i a e → time a e < m
  period : ∀ j < m, Period v.resPrime (zone j)
  bound : ∀ j < m, (zone j).hi ≤ peak j
  earlier : ∀ j < m, ∀ a e, time a e < j → 0 < A.activeAt i a e →
    (n:ℝ)^500*peak j ≤ ((A.dataPage i).windows e).lo
  now : ∀ j < m, ∀ a e, time a e = j → 0 < A.activeAt i a e →
    ((A.dataPage i).windows e).hi ≤ peak j
  cover : ∀ j < m, ∀ a (σ : Gal(K/ℚ)), ∀ y ∈ zone j, ∃ e, time a e = j ∧
    0 < A.activeAt i a e ∧ (A.V e).tag = frob v ^ turns j a e * σ ∧
    (v.resPrime.val:ℝ)^turns j a e * y ∈ (A.dataPage i).windows e

namespace Release
variable {v : FinPlace K} {m : ℕ} (U : A.Release v i n m)

def batches : Batches K (r+1) where
  I := J × E
  bands := A.V
  windows := (A.dataPage i).windows
  time := U.time
  amount := A.activeAt i

def temp (j : ℕ) := (n:ℝ)^300 * U.peak j / log v.resPrime.val

theorem final_page : U.batches.page m = A.dataPage i := by
  have he : U.batches.count m = A.activeAt i := by
    funext a e
    change (if U.time a e < m then A.activeAt i a e else 0) = A.activeAt i a e
    split
    · rfl
    · exact (Nat.eq_zero_of_not_pos (fun h => by have := U.last a e h; contradiction)).symm
  let page : (Path (r+1) → J × E → ℕ) → Page K (r+1) := fun f =>
    { I := J × E
      bands := A.V
      windows := (A.dataPage i).windows
      live := f }
  exact congrArg page he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem advance (hn : 0 < n) (j : ℕ) (hj : j < m) (a : Path (r+1)) :
    Launch.Changes (U.batches.page j).bands ((U.batches.page j).live a) (U.batches.page j).windows
      (U.batches.page (j+1)).bands ((U.batches.page (j+1)).live a)
      (U.batches.page (j+1)).windows v (U.temp j) ((n:ℝ)^300) (((n:ℝ)^200)⁻¹) := by
  have hp : 0 < log v.resPrime.val := Real.log_pos (by exact_mod_cast v.resPrime.property.one_lt)
  have hk := (U.zone j).hi_pos.trans_le (U.bound j hj)
  have hκ : 0 < U.temp j := by unfold temp; positivity
  have he : U.temp j * log v.resPrime.val = (n:ℝ)^300 * U.peak j :=
    div_mul_cancel₀ _ hp.ne'
  have hH : 0 ≤ (n:ℝ)^300 := pow_nonneg (Nat.cast_nonneg _) _
  have hε : 0 ≤ ((n:ℝ)^200)⁻¹ := inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)
  refine U.batches.insert (H := (n:ℝ)^300) (ε := ((n:ℝ)^200)⁻¹) v j U.unram hκ hH hε a (U.period j hj)
    ((mul_le_mul_of_nonneg_left (U.bound j hj) hH).trans_eq he.symm)
    ?_ ?_ (U.turns j a) (U.cover j hj a)
  · intro e ht ha
    rw [he,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (U.earlier j hj a e ht ha)
    ring
  · intro e ht ha
    rw [he]
    exact mul_le_mul_of_nonneg_left (U.now j hj a e ht ha) hH

include F in
theorem limits (hj : Fintype.card J ≤ n) (hx : ∀ i, src u q i = finrank ℚ K*z)
    (R : Leaf K A.b) (S : ℕ → Stage K A.b) (c : ℝ) (j : ℕ) :
    (⟨R,S,A.β,v,A.T i,c,ℓ,(n:ℝ)^300,U.batches.page,U.temp,fun _ => ((n:ℝ)^200)⁻¹⟩ :
      Plan K A.b (r+1) η A.I).PageSize n j := by
  refine ⟨?_,le_rfl,?_⟩
  · change (Fintype.card (J × E):ℝ) ≤ (n:ℝ)^3
    rw [Fintype.card_prod,Nat.cast_mul]
    exact (mul_le_mul (by exact_mod_cast hj : (Fintype.card J:ℝ) ≤ n) F.cardE
      (by positivity) (by positivity)).trans
      ((sq _).symm.le.trans (pow_le_pow_right₀ F.time.oneR (by decide)))
  · intro a e he
    exact A.live_length F hj hx i a e ((U.batches.active j a e).mp he).2

variable [NeZero (D^l)]

/-- 用分批释放构造 Route，不要求外部给出 Changes、费用、票数界或价格。 -/
def route (G : Shape w D A.b) (L : Low K D) (δ : 𝓞 K) (c : ℝ)
    (S : Seed G L A.β δ l c) (hp : (v.resPrime.val : Res w) ≠ 0)
    (hd : v.resPrime.val.Coprime D) (hw : (log v.resPrime.val * v.place.weight)⁻¹ ≤ n)
    (t : ℕ) (hz : z = (2:ℝ)^(r+1)*(t*log v.resPrime.val))
    (hW : W = 2^(r+1)*(leaf G A.β l).width)
    (V : A.Release v i n (rounds t i))
    (hj : Fintype.card J ≤ n) (hx : ∀ a, src u q a = finrank ℚ K*z)
    (hR : raised (leaf G A.β l) A.β v.resPrime.val (rounds t i) = A.R i)
    (hS : stages G δ = A.S i)
    (hC : marginAt (leaf G A.β l) A.β v.resPrime.val c (rounds t i) = C)
    (scale : Deep M K E n (r+1) k x C ℓ η W z h) : A.Route w D l n i where
  G := G
  L := L
  δ := δ
  c := c
  seed := S
  v := v
  hp := hp
  hd := hd
  weight := hw
  t := t
  period := hz
  base_width := hW
  pages := V.batches.page
  κ := V.temp
  ε := fun _ => ((n:ℝ)^200)⁻¹
  steps := V.advance scale.time.pos
  sizes := fun j _ => V.limits scale hj hx (leaf G A.β l) (stages G δ) c j
  terminal := V.final_page
  leaves := hR
  gates := hS
  radius := hC

end Release

include F in
/-- 统一末半径只须预留两倍代表元开销，初始半径允许随历史变化。 -/
theorem fit_seed [NeZero (D^l)] [NeZero (Purse.modulus D l r)]
    {G : Shape w D A.b} {L : Low K D} {δ : 𝓞 K} {c : ℝ}
    (S : Seed G L A.β δ l c)
    (hb : (n:ℝ)^810 ≤ A.b) (hη : η = ((A.b:ℝ)^4)⁻¹) (hh : 0 < h)
    (hW : W = 2^(r+1)*(leaf G A.β l).width)
    (hc : Real.exp c + 2*TreePrice.debit (leaf G A.β l) A.β ≤ Real.exp C)
    (v : FinPlace K) (m : ℕ) :
    ∃ c', Seed G L A.β δ l c' ∧ marginAt (leaf G A.β l) A.β v.resPrime.val c' m = C := by
  have hw : (leaf G A.β l).width ≤ (n:ℝ)^101 :=
    ((le_mul_of_one_le_left (RangeBound.width_nn _)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans_eq hW.symm).trans F.hi
  obtain ⟨y,st,hy⟩ := A.fit_radius (F.seed_start S hb hw hη hh) hc
    v.resPrime.val v.resPrime.property.two_le m
  exact ⟨y,⟨st.digits,st.unit,st.rows,st.rounds,st.limits,st.length⟩,hy⟩

end Goldbach.Arithmetic.Terminal.Inputs
end
end FileRieszTreePages

section FileGBStock
/-!
# 在初次选择形状前固定均方储备

沿用 GBFresh 中 Launch.shapes 和 RieszGBSize 中 Launch.settings 的构造。
在调用 Width.exists_shapes 之前，半径另取大于三倍代表元界。
同一功率限制对所有副本数成立。
-/
noncomputable section
namespace Goldbach.Arithmetic.Launch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus NumberField Module Width WindowPrice SectorTap Finset Cone Shadow Filter
open Real (exp log)
open scoped Matrix Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {D : ℕ} {ε : ℝ}
  {V : Type} [Fintype V] (B : Basis V ℤ (𝓞 K))

theorem wide_shapes (hD : 0 < D) (hε : 0 < ε) :
    ∃ (v : FinPlace K) (R C : ℝ), (D:Res v) ≠ 0 ∧ 3*ModO.repConstant B ≤ R ∧
      0 ≤ C ∧ ∃ b : ℕ, 0 < b ∧
      ∀ m : ℕ, 0 < m → ∃ S : Shape v D (m*b), S.Bounds R ε C := by
  let a := log ((D:ℝ)^finrank ℚ K) / (2 * (finrank ℚ K:ℝ))
  obtain ⟨R,hR⟩ := exists_gt (max (3*ModO.repConstant B) (exp (a + sphereTerm K + ε)))
  obtain ⟨hm,hn⟩ := max_lt_iff.mp hR
  have hr := (Real.exp_pos _).trans hn
  obtain ⟨v,C,hC,b,hb,hs⟩ := Width.exists_shapes (K := K) hD hr.le hε
  obtain ⟨A,ha⟩ := hs 1 one_pos
  have hu := Real.exp_lt_exp.mp (hn.trans_le (bound_start (by positivity) hr.le ha))
  exact ⟨v,R,C,avoid hD (lt_of_add_lt_add_right (lt_of_add_lt_add_right hu)),
    hm.le,hC,b,hb,hs⟩


theorem wide_settings (L : Low K D) (p : ℕ) (hp : 0 < p) (he : 0 < ε) :
    ∃ (β : Basis (K →+* ℂ) ℤ (𝓞 K)) (v : FinPlace K) (δ : 𝓞 K)
      (R C c₀ : ℝ) (b : ℕ), 0 < b ∧ (D:Res v) ≠ 0 ∧ (p:Res v) ≠ 0 ∧
      (∀ p, Gradient.LocalDigits (place L v p) δ) ∧ Limits β v δ R C c₀ ∧
      3*ModO.repConstant β ≤ R ∧
      ∀ m : ℕ, 0 < m → ∃ A : Shape v D (m*b), A.Bounds R ε C := by
  obtain ⟨d,⟨β,hx,hy⟩,hd⟩ := ((sweep_basis K).and (eventually_ge_atTop 0)).exists
  obtain ⟨v,R,C,hD,hr,hC,b,hb,hb'⟩ := wide_shapes β (Nat.mul_pos (lt_trans Nat.zero_lt_one L.gt) hp) he
  rw [Nat.cast_mul] at hD
  obtain ⟨hdv,hpv⟩ := mul_ne_zero_iff.mp hD
  obtain ⟨δ,hδ⟩ := common (v := v) L
  have hq : ∀ᶠ c : ℝ in atTop, ∀ σ : K →+* ℂ, ‖embO σ δ‖ ≤ exp c :=
    eventually_all.mpr fun σ => Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  have hs : ∀ᶠ c : ℝ in atTop, C+R ≤ exp (start v+c) :=
    (Real.tendsto_exp_atTop.comp (tendsto_atTop_mono
      (f := fun x : ℝ => x) (g := fun x => start v+x)
      (fun x => le_add_of_nonneg_left (div_nonneg (Real.log_nonneg
        (by exact_mod_cast Fintype.card_pos (α := Res v))) (by positivity))) tendsto_id)).eventually
        (eventually_ge_atTop _)
  obtain ⟨c,ht,hc,hu,hv⟩ := (hq.and ((eventually_ge_atTop d).and
    ((Real.tendsto_exp_atTop.eventually (eventually_ge_atTop C)).and hs))).exists
  refine ⟨β,v,δ,R,C,c,b,hb,hdv,hpv,hδ,⟨hd.trans hc,ht,?_,hu,hv,?_,?_⟩,hr,?_⟩
  · linarith only [hr,ModO.repConstant_nonneg β]
  · exact fun x r h i => (hx x r h i).trans (Real.exp_le_exp.mpr (add_le_add le_rfl hc))
  · exact fun x r h σ => (hy x r h σ).trans (Real.exp_le_exp.mpr (add_le_add le_rfl hc))
  · intro m hm
    obtain ⟨A,ha⟩ := hb' m hm
    exact ⟨shrink p A,ha.mat,ha.signal,ha.power_le⟩

end Goldbach.Arithmetic.Launch
end

/-!
# 统一树深下的宽度舍入和初始半径

先在给定低位模数上固定一套形状。把整树宽度按 2^n log D 向下取整。
末轮的坐标界对所有输入字相同，起点的坐标界按该字的实际加位数反推。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch Filter
open Real (log exp)
open scoped Classical BigOperators

variable {K B E : Type} [Field K] [NumberField K] [Fintype B] [Fintype E]
  {M : Mixer B} {b n D l a r ν : ℕ} {x : ℝ} {w : FinPlace K}

def pitch (D n : ℕ) : ℝ := 2^n * log D

def turns (D r n : ℕ) : ℕ := ⌊(r:ℝ)^100 / pitch D n⌋₊

def target (w : FinPlace K) (D r n : ℕ) :=
  rounded r ((2:ℝ)^n * Width.start w) (pitch D n)

theorem pitch_pos (hD : 1 < D) (n : ℕ) : 0 < pitch D n :=
  mul_pos (by positivity) (Real.log_pos (by exact_mod_cast hD))

theorem origin_nn (w : FinPlace K) : 0 ≤ Width.start w :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := Res w)))
    (by positivity)

theorem exact_width (G : Shape w D b) (β : Basis (K →+* ℂ) ℤ (𝓞 K))
    (hb : 0 < b) (hl : l = turns D r n) [NeZero (D^l)] :
    target w D r n = (2:ℝ)^n * (leaf G β l).width := by
  rw [Launch.width G β hb l,Nat.cast_pow,Real.log_pow]
  unfold target rounded
  rw [← show (l:ℝ) = (⌊(r:ℝ)^100 / pitch D n⌋₊:ℝ) from congrArg (fun t : ℕ => (t:ℝ)) hl]
  unfold pitch
  ring

theorem turns_large (F : Clock r x) (hD : 1 < D) (ht : pitch D n ≤ r) :
    r^98 ≤ turns D r n := by
  apply Nat.le_floor
  rw [Nat.cast_pow,le_div_iff₀ (pitch_pos hD n)]
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (r:ℝ)^98)).trans
    ((pow_succ (r:ℝ) 98).symm.le.trans (pow_le_pow_right₀ F.oneR (by decide)))

theorem all_powers {m : ℕ} (hm : m ∣ D) (F : Clock r x)
    (ha : a ≤ r^3) (hl : r^98 ≤ l) (i : ℕ) (hi : i ≤ r^6) :
    powers m a i ∣ Purse.modulus D l n := by
  have hr : 2 ≤ r := by exact_mod_cast (show (2:ℝ) ≤ r by linarith only [F.minR])
  have hp : 1 ≤ r := by omega
  refine prefix_dvd (r := n) (N := r^6) (a := a) hm ?_ i hi
  calc
    1 + r^6*a ≤ r^9 + r^6*r^3 := Nat.add_le_add (one_le_pow₀ hp) (Nat.mul_le_mul_left _ ha)
    _ = 2*r^9 := by rw [← pow_add,← two_mul]
    _ ≤ r*r^9 := Nat.mul_le_mul_right _ hr
    _ = r^10 := (pow_succ' r 9).symm
    _ ≤ l := (pow_le_pow_right₀ hp (by decide : 10 ≤ 98)).trans hl
    _ ≤ 2^(n+1)*l := Nat.le_mul_of_pos_left l (by positivity)

theorem bounds (F : Season M K E b ν) (hn : (2:ℝ)^n ≤ (ν:ℝ)^3)
    (hD : 1 < D) (hd : log D ≤ ν) (hw : Width.start w ≤ ν) :
    (2^ν:ℕ)^98 ≤ turns D (2^ν) n ∧
    ((2^ν:ℕ):ℝ)^12 ≤ target w D (2^ν) n ∧ target w D (2^ν) n ≤ ((2^ν:ℕ):ℝ)^101 := by
  have hs (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ ν) : (2:ℝ)^n*y ≤ ((2^ν:ℕ):ℝ) := by
    refine (mul_le_mul hn hy' hy (by positivity)).trans ?_
    rw [← pow_succ]
    exact F.up (by decide)
  have hu := hs (log D) (Real.log_pos (by exact_mod_cast hD)).le hd
  exact ⟨turns_large F.time hD hu,
    F.time.round (mul_nonneg (by positivity) (origin_nn w))
      (hs _ (origin_nn w) hw) (pitch_pos hD n) hu⟩

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end

/-!
# 在造输入表之前按字反求起点

用 RieszTreeShortage.fit_radius 的指数差恒等式推到单个叶。
叶、加位轮数和起点给定时不需要先有完整的 Inputs。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch Filter
open Real (log exp)
open scoped Classical BigOperators

variable {K B E : Type} [Field K] [NumberField K] [Fintype B] [Fintype E]
  {M : Mixer B} {b n D l ν p : ℕ} {ε : ℝ} {L : Low K D}

structure Grounds (L : Low K D) (p : ℕ) (ε : ℝ) where
  β : Basis (K →+* ℂ) ℤ (𝓞 K)
  w : FinPlace K
  δ : 𝓞 K
  R : ℝ
  C : ℝ
  c₀ : ℝ
  base : ℕ
  positive : 0 < base
  unit : (D:Res w) ≠ 0
  spare : (p:Res w) ≠ 0
  digits : ∀ t, Gradient.LocalDigits (place L w t) δ
  limits : Limits β w δ R C c₀
  triple : 3*ModO.repConstant β ≤ R
  shapes : ∀ ν : ℕ, ∃ G : Shape w D (blocks base ν), G.Bounds R ε C

theorem grounds (L : Low K D) (hp : 0 < p) (he : 0 < ε) :
    Nonempty (Grounds L p ε) := by
  obtain ⟨β,w,δ,R,C,c,b,hb,hD,hu,hd,hc,hr,hs⟩ := wide_settings L p hp he
  refine ⟨⟨β,w,δ,R,C,c,b,hb,hD,hu,hd,hc,hr,?_⟩⟩
  intro ν
  rw [blocks,Nat.mul_comm]
  exact hs _ (by positivity)

private theorem margin_diff (Q : Leaf K b) (β : Basis (K →+* ℂ) ℤ (𝓞 K))
    (p : ℕ) [NeZero p] (x y : ℝ) (m : ℕ) :
    exp (marginAt Q β p x m) - exp (marginAt Q β p y m) = exp x - exp y := by
  induction m with
  | zero => rfl
  | succ m ih => rw [margin_step,margin_step,add_sub_add_right_eq_sub,ih]

theorem reflect (Q : Leaf K b) (β : Basis (K →+* ℂ) ℤ (𝓞 K)) (p : ℕ) [NeZero p]
    {c C : ℝ} (hb : 0 < b) (hp : 2 ≤ p) (hc : exp c + 2*debit Q β ≤ exp C) (m : ℕ) :
    ∃ s, c ≤ s ∧ marginAt Q β p s m = C := by
  let z := exp C - exp (marginAt Q β p c m) + exp c
  have he : exp (marginAt Q β p c m) ≤ exp C :=
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) debit_nn)).trans
      ((margin_reserve Q β p c hb hp m).trans hc)
  have hz : exp c ≤ z := le_add_of_nonneg_left (sub_nonneg.mpr he)
  have hx := Real.exp_log ((Real.exp_pos c).trans_le hz)
  refine ⟨log z,Real.exp_le_exp.mp (hz.trans_eq hx.symm),?_⟩
  have hd := margin_diff Q β p (log z) c m
  rw [hx] at hd
  apply Real.exp_injective
  unfold z at hd
  linarith only [hd]

theorem space (Q : Leaf K b) (β : Basis (K →+* ℂ) ℤ (𝓞 K))
    (hb : 3 ≤ (b:ℝ)) (hr : ModO.repConstant β ≤ b) :
    exp (log b) + 2*debit Q β ≤ exp (64*log b) := by
  have hb₀ : (0:ℝ) < b := by linarith only [hb]
  have hv : exp (-Q.width) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (RangeBound.width_nn _))
  have hd : debit Q β ≤ b :=
    (mul_le_of_le_one_right (ModO.repConstant_nonneg β) hv).trans hr
  calc
    _ ≤ 3*(b:ℝ) := by rw [Real.exp_log hb₀]; linarith only [hd]
    _ ≤ (b:ℝ)*b := mul_le_mul_of_nonneg_right hb hb₀.le
    _ = exp (log b + log b) := by rw [Real.exp_add,Real.exp_log hb₀]
    _ ≤ _ := Real.exp_le_exp.mpr (by
      linarith only [Real.log_nonneg (by linarith only [hb] : (1:ℝ) ≤ b)])

namespace Grounds
variable (Y : Grounds L p ε)

structure Large (ν : ℕ) : Prop where
  incoming : Width.start Y.w ≤ ν
  low : log D ≤ ν
  coefficients : exp Y.c₀ ≤ ν
  radius : ModO.repConstant Y.β ≤ ν

theorem eventually_large : ∀ᶠ ν in atTop, Y.Large ν := by
  have hq (t : ℝ) : ∀ᶠ ν : ℕ in atTop, t ≤ (ν:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)
  filter_upwards [hq (Width.start Y.w),hq (log D),hq (exp Y.c₀),
    hq (ModO.repConstant Y.β)] with ν hw hd hc hr
  exact ⟨hw,hd,hc,hr⟩

variable {Y}
  {G : Shape Y.w D (blocks Y.base ν)} [NeZero (D^l)]
  (F : Season M K E Y.base ν)
  (H : Y.Large ν) (hG : G.Bounds Y.R ε Y.C)

include F H hG in
theorem seed (hl : 0 < l) (hp : 2 ≤ p) [NeZero p] (m : ℕ) :
    ∃ c, Seed G L Y.β Y.δ l c ∧
      marginAt (leaf G Y.β l) Y.β p c m = box Y.base ν := by
  have ht : (ν:ℝ) ≤ blocks Y.base ν :=
    F.start.trans ((le_self_pow₀ F.time.oneR (by decide : (400:ℕ) ≠ 0)).trans F.growth)
  have hb : 3 ≤ (blocks Y.base ν:ℝ) := by linarith only [ht,F.big]
  have hb₀ : (0:ℝ) < blocks Y.base ν := by linarith only [hb]
  have h₀ : Y.c₀ ≤ log (blocks Y.base ν) := Real.exp_le_exp.mp
    ((H.coefficients.trans ht).trans_eq (Real.exp_log hb₀).symm)
  obtain ⟨c,hc,he⟩ := reflect (leaf G Y.β l) Y.β p (Nat.cast_pos.mp hb₀) hp
    (space _ _ hb (H.radius.trans ht)) m
  exact ⟨c,⟨Y.digits,Y.unit,Nat.cast_pos.mp hb₀,hl,
    ⟨Y.R,Y.C,ε,Y.limits.raise (h₀.trans hc),hG⟩,
    (Real.exp_log hb₀).symm.le.trans (Real.exp_le_exp.mpr hc)⟩,he⟩

end Grounds
end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end

/-!
# 一批形状同时供给每条历史

加位次数是输入字的源位数。不论历史如何，任意给定次数都使用这一个形状和基。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch
open Real (log exp)
open scoped Classical BigOperators

variable {K B E J : Type} [Field K] [NumberField K] [Fintype B] [Fintype E] [Fintype J]
  {M : Mixer B} {n D l ν p : ℕ} {ε : ℝ} {L : Low K D} {Y : Grounds L p ε}

structure Stock (Y : Grounds L p ε) (n l ν : ℕ) [NeZero p] [NeZero (D^l)] where
  G : Shape Y.w D (blocks Y.base ν)
  cert : G.Bounds Y.R ε Y.C
  two_le : 2 ≤ p
  rows : 0 < blocks Y.base ν
  size : ((2^ν:ℕ):ℝ)^810 ≤ blocks Y.base ν
  depth : (2:ℝ)^n ≤ ((2^ν:ℕ):ℝ)
  large : 120 ≤ ((2^ν:ℕ):ℝ)
  turns_eq : l = turns D (2^ν) n
  enough : (2^ν:ℕ)^98 ≤ l
  nonneg : 0 ≤ box Y.base ν
  lower : ((2^ν:ℕ):ℝ)^12 ≤ target Y.w D (2^ν) n
  upper : target Y.w D (2^ν) n ≤ ((2^ν:ℕ):ℝ)^101
  fit : ∀ m, ∃ c, Seed G L Y.β Y.δ l c ∧
    marginAt (leaf G Y.β l) Y.β p c m = box Y.base ν

variable [NeZero p] [NeZero (D^l)]

theorem stock (F : Season M K E Y.base ν) (H : Y.Large ν)
    (hν : 810 ≤ ν) (hn : (2:ℝ)^n ≤ (ν:ℝ)^3) (hp : 2 ≤ p)
    (hl : l = turns D (2^ν) n) : Nonempty (Stock Y n l ν) := by
  obtain ⟨G,hG⟩ := Y.shapes ν
  obtain ⟨hm,hw,hw'⟩ := bounds F hn L.gt H.low H.incoming
  rw [← hl] at hm
  have hl₀ : 0 < l := (by positivity : 0 < (2^ν:ℕ)^98).trans_le hm
  exact ⟨⟨G,hG,hp,Nat.cast_pos.mp (zero_lt_one.trans_le F.positive),
    long_shape ν Y.base hν Y.positive,hn.trans (F.up (by decide)),F.time.rank,
    hl,hm,F.box_nonneg,hw,hw',
    Grounds.seed F H hG hl₀ hp⟩⟩

namespace Stock
variable (Z : Stock Y n l ν)

def origin := leaf Z.G Y.β l

def row (m : ℕ) := raised Z.origin Y.β p m

def radius (m : ℕ) := (Z.fit m).choose

theorem initial (m : ℕ) : Seed Z.G L Y.β Y.δ l (Z.radius m) :=
  (Z.fit m).choose_spec.1

theorem final (m : ℕ) : marginAt Z.origin Y.β p (Z.radius m) m = box Y.base ν :=
  (Z.fit m).choose_spec.2

theorem empty_seed : Seed Z.G L Y.β Y.δ l (box Y.base ν) := by
  have hc : Z.radius 0 = box Y.base ν := Z.final 0
  simpa only [hc] using Z.initial 0

theorem origin_eq : target Y.w D (2^ν) n = 2^n*Z.origin.width :=
  exact_width Z.G Y.β Z.rows Z.turns_eq

theorem shaped (m : ℕ) : (Z.row m).Shaped ε := by
  have hs := TreePrice.start_uniform Y.β Z.rows Z.cert Y.triple l
  exact (hs.iterate Z.rows p Z.two_le m).shaped Z.rows

theorem bounded (m : ℕ) :
    RangeBound (Z.row m) (stages Z.G Y.δ) Y.β (box Y.base ν) (box Y.base ν) := by
  obtain ⟨R,C,e,hu,hg⟩ := (Z.initial m).limits
  have ho := hu.shape hg Z.rows (Z.initial m).length Z.nonneg l
  have hr := raised_range Z.origin Y.β p (Z.radius m) ho Z.rows m
  rw [Z.final] at hr
  exact hr

theorem row_eq {a : ℕ} (hn : n = a+1) (i : J → Row B) :
    (2:ℝ)^n * (Z.row (rounds 1 i)).width =
      target Y.w D (2^ν) n + boost ((2:ℝ)^n*log p) i := by
  have hg : boost ((2:ℝ)^n*log p) i = (2:ℝ)^n*((rounds 1 i:ℝ)*log p) := by
    rw [hn]
    exact count_boost (t := 1) (p := p) i (by rw [Nat.cast_one,one_mul])
  rw [Z.origin_eq,hg,row,raised_width _ _ _ Z.rows,mul_add]

end Stock
end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end

/-!
# 用公共形状和实际标号造 Inputs

行树的深度可以随副本数增长。在这个深度上取一棵角度树，
对所有输入字共享。各字用不同的起点半径，末轮半径一致。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open Real (log exp)
open scoped Classical BigOperators

variable {K B E J U : Type} [Field K] [NumberField K] [Fintype B] [Fintype E]
  [Fintype J] [DecidableEq J] [Fintype U]
  {M : Mixer B} {a n D l ν p : ℕ} {ε : ℝ} {L : Low K D}
  {Y : Grounds L p ε} {q : B → E → ℕ}

structure Drawing (q : B → E → ℕ) (J : Type) [Fintype J] (n k p : ℕ) where
  v : J → ℝ
  hv : ∀ j, 0 < v j
  κ : ℝ
  hk : 0 < κ
  c : J → ℕ
  hc : ∀ i, 1 ≤ c i
  hs : ∀ i, (c i:ℝ)*2^k ≤ exp ((2:ℝ)^n*log p)
  a : (J → Row B) → Path n → J × E → ℕ
  ha : ∀ i j e, a i j e ≤ 1
  he : ∀ i, ∑ j, a i j = initial (copies J q) i

namespace Drawing

def empty (q : B → E → ℕ) (n k p : ℕ) : Drawing q (Fin 0) n k p where
  v := fun _ => 1
  hv := fun _ => zero_lt_one
  κ := 1
  hk := zero_lt_one
  c := fun _ => 1
  hc := fun _ => le_rfl
  hs := fun i => Fin.elim0 i
  a := fun _ _ _ => 0
  ha := fun _ _ _ => Nat.zero_le _
  he := by intro i; funext e; exact Fin.elim0 e.1

def marks (R : B → U → E → ℕ) (π : (J → Row B) → J → Path n ≃ U)
    (i : J → Row B) (j : Path n) (e : J × E) :=
  (i e.1).elim (fun b => R b (π i e.1 j) e.2) (fun _ => 0)

theorem marks_le (R : B → U → E → ℕ) (π : (J → Row B) → J → Path n ≃ U)
    (hr : ∀ b j e, R b j e ≤ 1) (i : J → Row B) (j : Path n) (e : J × E) :
    marks R π i j e ≤ 1 := by
  unfold marks
  cases i e.1 with
  | inl b => exact hr b _ _
  | inr _ => exact Nat.zero_le _

theorem marks_sum (R : B → U → E → ℕ) (π : (J → Row B) → J → Path n ≃ U)
    (ht : ∀ b, ∑ j, R b j = q b) (i : J → Row B) :
    ∑ j, marks R π i j = initial (copies J q) i := by
  funext e
  rcases hi : i e.1 with b|b
  · simp only [Finset.sum_apply,marks,initial,hi,Sum.elim_inl,copies]
    have hu := congrFun (ht b) e.2
    rw [Finset.sum_apply] at hu
    exact (Equiv.sum_comp (π i e.1) (fun j => R b j e.2)).trans hu
  · simp [Finset.sum_apply,marks,initial,hi]

def of_marks (R : B → U → E → ℕ) (π : (J → Row B) → J → Path n ≃ U)
    (hr : ∀ b j e, R b j e ≤ 1) (ht : ∀ b, ∑ j, R b j = q b)
    (v : J → ℝ) (hv : ∀ j, 0 < v j) (κ : ℝ) (hk : 0 < κ)
    (c : J → ℕ) (hc : ∀ i, 1 ≤ c i)
    (hs : ∀ i, (c i:ℝ)*2^ν ≤ exp ((2:ℝ)^n*log p)) : Drawing q J n ν p :=
  ⟨v,hv,κ,hk,c,hc,hs,marks R π,marks_le R π hr,marks_sum R π ht⟩

theorem row_budget {j : ℕ} (hp : 0 < p)
    (h : (2:ℝ)^j * 2^ν ≤ (p:ℝ)^(2^n)) :
    ((2^j:ℕ):ℝ)*2^ν ≤ exp ((2:ℝ)^n*log p) := by
  have ht : log ((p:ℝ)^(2^n)) = (2:ℝ)^n*log p := by
    rw [Real.log_pow,Nat.cast_pow,Nat.cast_ofNat]
  rw [Nat.cast_pow,Nat.cast_ofNat,← ht,Real.exp_log (by positivity)]
  exact h

end Drawing

namespace Stock
variable [NeZero p] [NeZero (D^l)] (Z : Stock Y n l ν)
include Z

theorem tall : ((2^ν:ℕ):ℝ) ≤ blocks Y.base ν :=
  (le_self_pow₀ (by linarith only [Z.large]) (by decide : (810:ℕ) ≠ 0)).trans Z.size

theorem angle : slack Y.base ν ≤ 1/10 := by
  have hb : 10 ≤ (blocks Y.base ν:ℝ) := by linarith only [Z.large,Z.tall]
  rw [slack,← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (hb.trans (le_self_pow₀ (by linarith only [hb]) (by decide)))

theorem stretch : Stretch (slack Y.base ν) :=
  ⟨by have := Z.rows; unfold slack; positivity,Z.angle.trans_lt (by norm_num)⟩

theorem trees : ∃ I, Nonempty (Tree (slack Y.base ν) n I) := by
  have hb : 16 ≤ (blocks Y.base ν:ℝ) := by linarith only [Z.large,Z.tall]
  have hb₁ : 1 ≤ (blocks Y.base ν:ℝ) := by linarith only [hb]
  have hn : (n:ℝ)+1 ≤ blocks Y.base ν :=
    (by exact_mod_cast (show n+1 ≤ 2^n from n.lt_two_pow_self) : (n:ℝ)+1 ≤ 2^n).trans (Z.depth.trans Z.tall)
  apply Fan.plant n Z.stretch.pos Z.angle
  have hb₀ := Z.rows
  rw [slack,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  calc
    _ ≤ (blocks Y.base ν:ℝ)^2*(blocks Y.base ν:ℝ)^2 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hn _)
        (hb.trans (le_self_pow₀ hb₁ (by decide))) (by norm_num) (by positivity)
    _ = _ := by ring

omit Z

def sector := Z.trees.choose

def tree : Tree (slack Y.base ν) n Z.sector := Classical.choice Z.trees.choose_spec

abbrev SliceGrid (Z : Stock Y (a+1) l ν) (u : E → Period.Band Gal(K/ℚ))
    (d : Drawing q J (a+1) ν p) :=
  Grid (mesh Y.base ν) (windows (moved u d.v d.hv) Z.stretch (a+1) d.hk)

theorem available_grid (Z : Stock Y (a+1) l ν) (u : E → Period.Band Gal(K/ℚ))
    (d : Drawing q J (a+1) ν p) : Nonempty (Z.SliceGrid u d) :=
  EqualEdge.available _ (by have := Z.rows; unfold mesh; positivity)

def supply (Z : Stock Y (a+1) l ν) (u : E → Period.Band Gal(K/ℚ))
    (d : Drawing q J (a+1) ν p) (Q : Z.SliceGrid u d) :
    Inputs u q J (a+1) ν (box Y.base ν) (box Y.base ν) (slack Y.base ν)
      (target Y.w D (2^ν) (a+1)) ((2:ℝ)^(a+1)*log p) where
  b := blocks Y.base ν
  hb := Z.rows
  I := Z.sector
  β := Y.β
  c := d.c
  R := fun i => Z.row (rounds 1 i)
  S := fun _ => stages Z.G Y.δ
  V := moved u d.v d.hv
  g := Z.stretch
  κ := d.κ
  hk := d.hk
  T := fun _ => Z.tree
  a := d.a
  hv := moved_ratio u d.v d.hv
  hc := d.hc
  hs := d.hs
  ha := d.ha
  he := d.he
  hsize := fun i => (Z.row_eq rfl i).le
  hbox := fun i => Z.bounded (rounds 1 i)
  step := mesh Y.base ν
  grid := Q

end Stock
end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end

/-!
# 同一张表的空历史和非空历史

空字直接给出共同前缀上的首段下界。任意字只需为其标号提供逐页释放，
算术形状、坐标界、门、叶和末半径的等式由上面的构造给出。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge Moving
open Real (log)
open scoped Classical BigOperators

variable {K B E J : Type} [Field K] [NumberField K] [Fintype B] [Fintype E]
  [Fintype J] [DecidableEq J] {M : Mixer B} {a D l ν p m f : ℕ}
  {ε w : ℝ} {L : Low K D} {Y : Grounds L p ε}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}

abbrev Calibrated (M : Mixer B) (E : Type) [Fintype E] (Y : Grounds L p ε) (a ν : ℕ) :=
  Deep M K E (2^ν) (a+1) ν ((ν:ℝ)^10) (box Y.base ν) (box Y.base ν)
    (slack Y.base ν) (target Y.w D (2^ν) (a+1)) ((2:ℝ)^(a+1)*log p)
    (((2^ν:ℕ):ℝ)^250)

namespace Stock
variable [NeZero p] [NeZero (D^l)] (Z : Stock Y (a+1) l ν)

theorem origin_zero (u : E → Period.Band Gal(K/ℚ)) (d : Drawing q (Fin 0) (a+1) ν p)
    (Q : Z.SliceGrid u d)
    (i : Fin 0 → Row B) : (Z.supply u d Q).R i = Z.origin := by
  have hr : rounds 1 i = 0 := by simp [rounds]
  change Z.row (rounds 1 i) = Z.origin
  rw [hr]
  rfl

include Z in
theorem divides [NeZero m] (F : Calibrated M E Y a ν) (hm : m ∣ D)
    (hf : (f:ℝ)*log m ≤ ((2^ν:ℕ):ℝ)) (j : ℕ) (hj : j ≤ (2^ν:ℕ)^6) :
    powers m f j ∣ Purse.modulus D l a := by
  by_cases h : m = 1
  · rw [powers,h,one_pow]
    exact one_dvd _
  have hm₂ : 2 ≤ m := by have := NeZero.pos m; omega
  have hc : 1 ≤ 2*log m := by
    have ht := (Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hm₂ : (2:ℝ) ≤ m))
    linarith only [ht]
  have hx : (f:ℝ) ≤ 2*((2^ν:ℕ):ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg f : (0:ℝ) ≤ f),hf]
  have hv : f ≤ (2^ν:ℕ)^3 := by
    have hh := Scale.grow F.time.oneR (by decide : 1 < 3) 2 (by linarith only [F.time.rank])
    rw [pow_one] at hh
    exact_mod_cast hx.trans hh
  exact all_powers hm F.time hv Z.enough j hj

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1400000 in
theorem opening [NeZero m] [NeZero (Purse.modulus D l a)]
    (u : E → Period.Band Gal(K/ℚ)) (d : Drawing q (Fin 0) (a+1) ν p)
    (Q : Z.SliceGrid u d)
    (Ξ : PriceSystem K) (F : Calibrated M E Y a ν)
    (hm : m ∣ D) (hf : (f:ℝ)*log m ≤ ((2^ν:ℕ):ℝ)) (hw : w ≤ ((2^ν:ℕ):ℝ)) :
    table ((2^ν:ℕ)^6) (fun i j => (Z.supply u d Q).shortage Ξ (powers m f j)
      (((2^ν:ℕ):ℝ)^300) (((2^ν:ℕ):ℝ)^250) (Scale.depth (2^ν) w i)) ≤ 1 := by
  letI : Nonempty B := ⟨M.root⟩
  refine (Z.supply u d Q).first_table (L := L) (w := Y.w) (D := D) (l := l)
    (G := Z.G) (δ := Y.δ) (n := 2^ν) (r := a) (N := (2^ν:ℕ)^6)
    Ξ F Z.empty_seed Z.size rfl rfl
    (by positivity) Z.origin_eq (Z.origin_zero u d Q) (fun _ => rfl)
    (powers m f) (Scale.depth (2^ν) w) (pow_pos F.time.pos _) ?_ ?_
  · exact fun j hj => Z.divides F hm hf j hj.le
  · intro i hi
    have hh := F.time.height (U := 0) (a := 0)
      (by simpa only [add_zero] using F.time.one) hw
      (by rw [Nat.cast_zero]; positivity) (by simpa only [Nat.add_zero] using hi : i < (2^ν:ℕ)^6+0)
    rw [mul_zero,add_zero] at hh
    exact hh.trans (pow_le_pow_right₀ F.time.oneR (by decide : 9 ≤ 250))

end Stock

namespace Stock
variable [IsGalois ℚ K] {v : FinPlace K} {Y : Grounds L v.resPrime.val ε}
  [NeZero (D^l)] (Z : Stock Y (a+1) l ν)
  (d : Drawing q J (a+1) ν v.resPrime.val) (Q : Z.SliceGrid u d)
  (F : Calibrated M E Y a ν)
  (hd : v.resPrime.val.Coprime D)
  (hw : (log v.resPrime.val * v.place.weight)⁻¹ ≤ ((2^ν:ℕ):ℝ))
  (hj : Fintype.card J ≤ 2^ν)
  (hx : ∀ b, src u q b = finrank ℚ K*((2:ℝ)^(a+1)*log v.resPrime.val))

def route (d : Drawing q J (a+1) ν v.resPrime.val) (Q : Z.SliceGrid u d)
    (F : Calibrated M E Y a ν)
    (hd : v.resPrime.val.Coprime D)
    (hw : (log v.resPrime.val * v.place.weight)⁻¹ ≤ ((2^ν:ℕ):ℝ))
    (hj : Fintype.card J ≤ 2^ν)
    (hx : ∀ b, src u q b = finrank ℚ K*((2:ℝ)^(a+1)*log v.resPrime.val))
    (i : J → Row B) (P : (Z.supply u d Q).Release v i (2^ν) (rounds 1 i)) :
    (Z.supply u d Q).Route Y.w D l (2^ν) i :=
  Inputs.Release.route Z.G L Y.δ (Z.radius (rounds 1 i)) (Z.initial (rounds 1 i))
    Y.spare hd hw 1 (by rw [Nat.cast_one,one_mul]) Z.origin_eq P hj hx rfl rfl
    (Z.final (rounds 1 i)) F

theorem evidence (i : J → Row B) (P : (Z.supply u d Q).Release v i (2^ν) (rounds 1 i)) :
    (Z.route d Q F hd hw hj hx i P).G.Bounds Y.R ε Y.C :=
  Z.cert

end Stock
end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end
end FileGBStock

section FileGBRun
/-!
# 由低段及补段直接提供叶的完整周期

同一格的低段和补段恰有一个叶标记。格子的选择可以依赖点，
移动次数只取决于带号。在完全分裂处无需对补段指数附加条件。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Arch.Cap
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Fan Batch Width
open Real (log)
open scoped Classical BigOperators

variable {G B E U I : Type} [Group G] {p : Nat.Primes}
  {u : E → Period.Band G} {R : B → U → E → ℕ} {g : G}

structure LeafPeriod (u : E → Period.Band G) (R : B → U → E → ℕ) (p : Nat.Primes)
    (g : G) where
  zone : Band
  top : ℝ
  turn : E → ℕ
  period : Jets.Period p zone
  bound : zone.hi ≤ top
  side : ∀ e, zone.lo ≤ (u e).lo ∧ (u e).hi ≤ top
  cover : ∀ b j σ, ∀ y ∈ zone, ∃ e, 0 < R b j e ∧ (u e).tag = g^turn e * σ ∧
    (p.val:ℝ)^turn e * y ∈ Set.Ico (u e).lo (u e).hi

namespace LeafPeriod

def before {J : Type} (P : LeafPeriod u R p g) (z : J → ℝ) (r : ℕ) (i j : J) : Prop :=
  (r:ℝ)^502 * (z j * P.top) ≤ z i * P.zone.lo

def duplicate (P : LeafPeriod u R p g) (I : Type) :
    LeafPeriod u (fun b (j : I × U) => R b j.2) p g where
  zone := P.zone
  top := P.top
  turn := P.turn
  period := P.period
  bound := P.bound
  side := P.side
  cover := fun b j => P.cover b j.2

theorem positive (P : LeafPeriod u R p g) : 0 < P.top :=
  P.zone.hi_pos.trans_le P.bound

variable [Fintype B] {ι : B → Type} [∀ b, Fintype (ι b)]
  (w : Window) (v : ∀ b, ι b → Period.Band G)

def shift (N : ℕ) : Grid.E w v → ℕ := Sum.elim (fun _ => 0) (fun _ => N)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
def tiles (z : ℕ) (p : Nat.Primes) (hw : w.hi = p.val*w.lo) (N : ℕ) (hn : 0 < N)
    (g : G) (hg : g^N = 1) :
    LeafPeriod (Grid.u w v ((p.val:ℝ)^N)) (fun i (l : Fin z) => Grid.a w v i l) p g := by
  have hp := Jets.prime_gt p
  have hp₀ := zero_lt_one.trans hp
  have hh : w.lo < w.hi := by rw [hw]; exact lt_mul_of_one_lt_left w.pos hp
  have hX : 0 < (p.val:ℝ)^N := pow_pos hp₀ _
  have hm : w.hi/w.lo ≤ (p.val:ℝ)^N := by
    rw [hw,mul_div_cancel_right₀ _ w.pos.ne']
    exact le_self_pow₀ hp.le hn.ne'
  refine ⟨⟨w.lo,w.hi,w.pos,hh⟩,w.hi*(p.val:ℝ)^N,shift w v N,hw,?_,?_,?_⟩
  · exact le_mul_of_one_le_right (w.pos.trans hh).le (one_le_pow₀ hp.le)
  · intro e
    obtain ⟨_,h₁,_,h₂⟩ := Grid.unit_bounds (v := v) hm e
    exact ⟨h₁,h₂⟩
  · intro b l σ y hy
    obtain ⟨i,hi,_⟩ := w.partition (Route.deck v) (x := y) hy
    rcases Grid.a_pair w v b l (σ,i) with ha|ha
    · refine ⟨.inl (σ,i),Nat.zero_lt_one.trans_eq ha.1.symm,?_,?_⟩
      · change σ = g^(0:ℕ)*σ
        rw [pow_zero,one_mul]
      · change (p.val:ℝ)^(0:ℕ)*y ∈ Set.Ico i.val (w.stop (Route.deck v) i)
        rwa [pow_zero,one_mul]
    · refine ⟨.inr (σ,i),Nat.zero_lt_one.trans_eq ha.2.symm,?_,?_⟩
      · simp only [Grid.u,Period.Family.joined,Sum.elim_inr,Period.Family.shifted,
          dif_pos hX,Period.Band.move,Grid.base,Window.tiles,shift,hg,one_mul]
      · simp only [Grid.u,Period.Family.joined,Sum.elim_inr,Period.Family.shifted,
          dif_pos hX,Period.Band.move,Grid.base,Window.tiles,shift]
        rw [mul_comm _ y]
        exact ⟨mul_le_mul_of_nonneg_right hi.1 hX.le,mul_lt_mul_of_pos_right hi.2 hX⟩

end LeafPeriod
end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end

/-!
# 原周期的缩放和扩窗

用扩窗后左端的因子缩放完整周期，用右端的因子计算本轮定价的高端。
按带固定的移动次数在这样缩放后不变。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Fan Batch Width
open scoped Classical BigOperators

namespace Factors

variable {η κ : ℝ} {n r : ℕ}

def left (η κ : ℝ) (n : ℕ) := ((1-η)/2)^n*κ

def right (η κ : ℝ) (n : ℕ) := ((1+η)/2)^n*κ

theorem pos (h : Stretch η) (hk : 0 < κ) (n : ℕ) : 0 < left η κ n :=
  mul_pos (pow_pos h.pos_lo _) hk

theorem ordered (h : Stretch η) (hk : 0 < κ) (n : ℕ) : left η κ n ≤ right η κ n :=
  mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h.pos_lo.le (by linarith only [h.pos]) _) hk.le

theorem close (h : Stretch η) (hk : 0 < κ) (hη : η ≤ 1/2) (hn : (2:ℝ)^n ≤ r) :
    right η κ n ≤ (r:ℝ)^2 * left η κ n := by
  have ht : (1+η)/2 ≤ (2:ℝ)^2*((1-η)/2) := by linarith only [hη]
  have hr := pow_le_pow_left₀ h.pos_hi.le ht n
  rw [mul_pow,← pow_mul,Nat.mul_comm 2 n,pow_mul] at hr
  refine (mul_le_mul_of_nonneg_right hr hk.le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn _)
    (pos h hk n).le

variable {K E J : Type} [Field K] [NumberField K] (u : E → Period.Band Gal(K/ℚ))
  (z : J → ℝ) (hz : ∀ j, 0 < z j) (h : Stretch η) (hk : 0 < κ)

theorem ends (j : J) (e : E) (he : (u e).lo < (u e).hi) :
    (windows (moved u z hz) h n hk (j,e)).lo = left η κ n*z j*(u e).lo ∧
    (windows (moved u z hz) h n hk (j,e)).hi = right η κ n*z j*(u e).hi := by
  have hx : (moved u z hz (j,e)).lo < (moved u z hz (j,e)).hi :=
    mul_lt_mul_of_pos_right he (hz j)
  simp only [windows,Stretch.wide,Band.lo_scale,Band.hi_scale,actualBand,dif_pos hx]
  simp only [moved,Period.Band.move,left,right]
  constructor <;> ring

end Factors

namespace LeafPeriod
open Factors
variable {K E J B U : Type} [Field K] [NumberField K]
  {p : Nat.Primes} {u : E → Period.Band Gal(K/ℚ)} {R : B → U → E → ℕ}
  {g : Gal(K/ℚ)} (P : LeafPeriod u R p g)
  (z : J → ℝ) (hz : ∀ j, 0 < z j) {η κ : ℝ} (h : Stretch η) (hk : 0 < κ)
  (n : ℕ)

def batch (P : LeafPeriod u R p g) (z : J → ℝ) (hz : ∀ j, 0 < z j)
    (h : Stretch η) (hk : 0 < κ) (n : ℕ) (j : J) :=
  P.zone.scale (left η κ n*z j) (mul_pos (Factors.pos h hk n) (hz j))

def peak (P : LeafPeriod u R p g) (z : J → ℝ) (η κ : ℝ) (n : ℕ) (j : J) :=
  right η κ n*z j*P.top

theorem period_scaled (j : J) : Jets.Period p (P.batch z hz h hk n j) := by
  have he : P.zone.hi = p.val * P.zone.lo := P.period
  rw [Jets.Period,batch,Band.lo_scale,Band.hi_scale,he]
  ring

theorem batch_bound (j : J) :
    (P.batch z hz h hk n j).hi ≤ P.peak z η κ n j := by
  have ht := mul_pos (Factors.pos h hk n) (hz j)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Factors.ordered h hk n) (hz j).le)
    P.bound P.zone.hi_pos.le (ht.le.trans
      (mul_le_mul_of_nonneg_right (Factors.ordered h hk n) (hz j).le))

theorem limits (j : J) (e : E) (he : (u e).lo < (u e).hi) :
    (P.batch z hz h hk n j).lo ≤ (windows (moved u z hz) h n hk (j,e)).lo ∧
    (windows (moved u z hz) h n hk (j,e)).hi ≤ P.peak z η κ n j := by
  obtain ⟨hl,hu⟩ := Factors.ends (n := n) u z hz h hk j e he
  rw [hl,hu]
  have ht := Factors.pos h hk n
  exact ⟨mul_le_mul_of_nonneg_left (P.side e).1 (mul_pos ht (hz j)).le,
    mul_le_mul_of_nonneg_left (P.side e).2
      (mul_nonneg (ht.le.trans (Factors.ordered h hk n)) (hz j).le)⟩

set_option maxHeartbeats 900000 in
theorem lifted (j : J) (b : B) (s : U) (σ : Gal(K/ℚ)) (y : ℝ)
    (hy : y ∈ P.batch z hz h hk n j) :
    ∃ e, 0 < R b s e ∧ (u e).lo < (u e).hi ∧ (moved u z hz (j,e)).tag = g^P.turn e*σ ∧
      (p.val:ℝ)^P.turn e*y ∈ windows (moved u z hz) h n hk (j,e) := by
  let t := left η κ n*z j
  have ht : 0 < t := mul_pos (Factors.pos h hk n) (hz j)
  have hy' : y/t ∈ P.zone := (Band.mem_scale P.zone t ht).mp hy
  obtain ⟨e,ha,hg,hlo,hhi⟩ := P.cover b s σ (y/t) hy'
  have he := hlo.trans_lt hhi
  rw [← mul_div_assoc] at hlo hhi
  refine ⟨e,ha,he,hg,?_⟩
  obtain ⟨hl,hu⟩ := Factors.ends (n := n) u z hz h hk j e he
  rw [Band.mem_iff,hl,hu]
  refine ⟨(le_div_iff₀' ht).mp hlo,((div_lt_iff₀' ht).mp hhi).trans_le ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Factors.ordered h hk n) (hz j).le) ((u e).pos.trans he).le

theorem gap {r : ℕ} (hη : η ≤ 1/2) (hn : (2:ℝ)^n ≤ r)
    {i j : J} (hs : P.before z r i j) :
    (r:ℝ)^500 * P.peak z η κ n j ≤ (P.batch z hz h hk n i).lo := by
  have hh := mul_le_mul_of_nonneg_right (Factors.close h hk hη hn) (mul_pos (hz j) P.positive).le
  calc
    _ = (r:ℝ)^500 * (right η κ n * (z j * P.top)) := by unfold peak; ring
    _ ≤ (r:ℝ)^500 * ((r:ℝ)^2 * left η κ n * (z j * P.top)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = left η κ n * ((r:ℝ)^502 * (z j * P.top)) := by rw [show (502:ℕ)=500+2 by decide,pow_add]; ring
    _ ≤ left η κ n * (z i * P.zone.lo) :=
      mul_le_mul_of_nonneg_left hs (Factors.pos h hk n).le
    _ = _ := by rw [batch,Band.lo_scale,mul_assoc]

end LeafPeriod
end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end

/-!
# 每个字的释放次序

只给源行安排时间。把各源位置按频率尺度从大到小排列。
相同的前缀允许不同的字跳过不同位置。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Fan Batch Width
open scoped Classical BigOperators

variable {J B E U G : Type} [Group G] [Fintype J] [DecidableEq J]
  {p : Nat.Primes} {g : G} {u : E → Period.Band G} {R : B → U → E → ℕ}
  {P : LeafPeriod u R p g} {z : J → ℝ} {r : ℕ}

def sources (i : J → Row B) := univ.filter fun j => ∃ b, i j = .inl b

theorem mem_sources {i : J → Row B} {j : J} : j ∈ sources i ↔ ∃ b, i j = .inl b := by
  simp only [sources,mem_filter,mem_univ,true_and]

theorem number (i : J → Row B) : (sources i).card = rounds 1 i := by
  have h : (∑ j, if ∃ b, i j = .inl b then (1:ℕ) else 0) = (sources i).card := by
    rw [sum_boole,Nat.cast_id]
    rfl
  rw [← h,rounds]
  refine sum_congr rfl fun j _ => ?_
  cases hi : i j <;> simp [hi]

def tick (z : J → ℝ) (i : J → Row B) (j : J) :=
  ((sources i).filter fun k => z j < z k).card

theorem tick_lt (z : J → ℝ) {i : J → Row B} {j : J} (hj : j ∈ sources i) :
    tick z i j < rounds 1 i := by
  rw [← number]
  refine card_lt_card ⟨filter_subset _ _,?_⟩
  exact fun he => (lt_irrefl (z j)) (mem_filter.mp (he hj)).2

theorem tick_strict {i : J → Row B} {j k : J} (hj : j ∈ sources i) (hk : z k < z j) :
    tick z i j < tick z i k := by
  apply Finset.card_lt_card
  constructor
  · intro t ht
    obtain ⟨ht₁,ht₂⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht₁,hk.trans ht₂⟩
  exact fun he => (lt_irrefl (z j)) (mem_filter.mp (he (mem_filter.mpr ⟨hj,hk⟩))).2

structure Separated (P : LeafPeriod u R p g) (z : J → ℝ) (r : ℕ) : Prop where
  pos : ∀ j, 0 < z j
  large : 1 ≤ r
  apart : ∀ j k, j ≠ k → P.before z r j k ∨ P.before z r k j

namespace Separated
variable (S : Separated P z r)
include S

theorem larger {j k : J} (hk : P.before z r j k) : z k < z j := by
  have ht : P.zone.lo < P.top := P.zone.lt.trans_le P.bound
  have h₁ : (1:ℝ) ≤ r := by exact_mod_cast S.large
  have hc : z k * P.top ≤ z j * P.zone.lo :=
    (le_mul_of_one_le_left (mul_pos (S.pos k) P.positive).le (one_le_pow₀ h₁)).trans hk
  exact lt_of_mul_lt_mul_right ((mul_lt_mul_of_pos_left ht (S.pos k)).trans_le hc) P.zone.pos.le

theorem inject (i : J → Row B) : Set.InjOn (tick z i) ↑(sources i) := by
  intro j hj k hk he
  by_contra hn
  rcases S.apart _ _ hn with h|h
  · exact (tick_strict hj (S.larger h)).ne he
  · exact (tick_strict hk (S.larger h)).ne he.symm

theorem order {i : J → Row B} {j k : J} (hk : k ∈ sources i)
    (h : tick z i j < tick z i k) : P.before z r j k := by
  have hn : j ≠ k := fun he => h.ne (congrArg (tick z i) he)
  exact (S.apart j k hn).resolve_right fun h' => h.not_ge (tick_strict hk (S.larger h')).le

theorem all (i : J → Row B) : (sources i).image (tick z i) = range (rounds 1 i) := by
  apply eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    exact mem_range.mpr (tick_lt z hj)
  · rw [card_range,card_image_of_injOn (S.inject i),number]

theorem locate (i : J → Row B) (t : ℕ) (ht : t < rounds 1 i) :
    ∃ j ∈ sources i, tick z i j = t := by
  apply mem_image.mp
  rw [S.all i]
  exact mem_range.mpr ht

def slot (S : Separated P z r) (i : J → Row B) (t : ℕ) (ht : t < rounds 1 i) :=
  (S.locate i t ht).choose

theorem active (i : J → Row B) (t : ℕ) (ht : t < rounds 1 i) :
    S.slot i t ht ∈ sources i := (S.locate i t ht).choose_spec.1

theorem index (i : J → Row B) (t : ℕ) (ht : t < rounds 1 i) :
    tick z i (S.slot i t ht) = t := (S.locate i t ht).choose_spec.2

theorem same {i : J → Row B} {t : ℕ} (ht : t < rounds 1 i) {j : J}
    (hj : j ∈ sources i) (he : tick z i j = t) : j = S.slot i t ht :=
  S.inject i hj (S.active i t ht) (he.trans (S.index i t ht).symm)

end Separated
end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end

/-!
# 从叶的摆放得到真实释放页

给定输入字后，按源行的尺度确定时间。若没有源位置，
所有活跃数均为零，时间表不会读取任何默认页。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Fan Batch Width Jets
open TreePrice TreePrice.Depth TreePrice.Zoom Launch
open scoped Classical BigOperators

variable {K B E J U : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype E] [Fintype J] [DecidableEq J]
  {n k r : ℕ} {η C ℓ W x : ℝ} {v : FinPlace K}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)} {z : J → ℝ}
  {A : Inputs u q J (n+1) k C ℓ η W x}

def Arrangement (A : Inputs u q J (n+1) k C ℓ η W x) (R : B → U → E → ℕ) : Prop :=
  ∀ (i : J → Row B) (j : J) (b : B), i j = .inl b →
    ∃ π : Path (n+1) ≃ U, ∀ a e, A.a i a (j,e) = R b (π a) e

theorem positive_entry {hz : ∀ j, 0 < z j} (hm : A.V = moved u z hz)
    (i : J → Row B) (a : Path (n+1)) (j : J) (e : E) :
    0 < A.activeAt i a (j,e) ↔ (u e).lo < (u e).hi ∧ 0 < A.a i a (j,e) := by
  rw [Inputs.activeAt,Function.comp_apply,Fan.live,hm]
  have he : (moved u z hz (j,e)).lo < (moved u z hz (j,e)).hi ↔ (u e).lo < (u e).hi :=
    ⟨fun h => lt_of_mul_lt_mul_right h (hz j).le,fun h => mul_lt_mul_of_pos_right h (hz j)⟩
  by_cases h : (u e).lo < (u e).hi
  · rw [if_pos (he.mpr h),and_iff_right h]
  rw [if_neg (mt he.mp h)]
  simp only [lt_self_iff_false,h,false_and]

theorem has_source {i : J → Row B} {a : Path (n+1)} {j : J} {e : E}
    (ha : 0 < A.a i a (j,e)) : j ∈ sources i := by
  have hc := congrFun (A.he i) (j,e)
  rw [Finset.sum_apply] at hc
  have ht : 0 < initial (copies J q) i (j,e) := ha.trans_le
    ((single_le_sum (f := fun t => A.a i t (j,e)) (fun _ _ => Nat.zero_le _) (mem_univ a)).trans_eq hc)
  rcases hj : i j with b|b
  · exact mem_sources.mpr ⟨b,hj⟩
  · simp [initial,hj] at ht

namespace Separated

variable (S : Separated P z r)
  (hm : A.V = moved u z S.pos)
  (ha : Arrangement A R)
  (hu : v.abv (NumberField.discr K) = 1)
  (hη : η ≤ 1/2) (hn : (2:ℝ)^(n+1) ≤ r)

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2700000 in
def release (S : Separated P z r)
    (hm : A.V = moved u z S.pos) (ha : Arrangement A R)
    (hu : v.abv (NumberField.discr K) = 1) (hη : η ≤ 1/2) (hn : (2:ℝ)^(n+1) ≤ r)
    (i : J → Row B) : A.Release v i r (rounds 1 i) where
  time := fun _ e => tick z i e.1
  zone := fun t => if ht : t < rounds 1 i then
    P.batch z S.pos A.g A.hk (n+1) (S.slot i t ht) else default
  peak := fun t => if ht : t < rounds 1 i then
    P.peak z η A.κ (n+1) (S.slot i t ht) else 0
  turns := fun _ _ e => P.turn e.2
  unram := hu
  last := by
    rintro a ⟨j,e⟩ he
    exact tick_lt z (has_source ((positive_entry hm i a j e).mp he).2)
  period := by
    intro t ht
    rw [dif_pos ht]
    exact P.period_scaled z S.pos A.g A.hk (n+1) _
  bound := by
    intro t ht
    rw [dif_pos ht,dif_pos ht]
    exact P.batch_bound z S.pos A.g A.hk (n+1) _
  earlier := by
    rintro t ht a ⟨j,e⟩ hj he
    obtain ⟨hw,_⟩ := (positive_entry hm i a j e).mp he
    have hd := S.order (S.active i t ht) (show tick z i j < tick z i (S.slot i t ht) from
      hj.trans_eq (S.index i t ht).symm)
    rw [dif_pos ht]
    change _ ≤ (windows A.V A.g (n+1) A.hk (j,e)).lo
    rw [hm]
    exact (P.gap z S.pos A.g A.hk (n+1) hη hn hd).trans
      (P.limits z S.pos A.g A.hk (n+1) j e hw).1
  now := by
    rintro t ht a ⟨j,e⟩ hj he
    obtain ⟨hw,hc⟩ := (positive_entry hm i a j e).mp he
    rw [dif_pos ht,← S.same ht (has_source hc) hj]
    change (windows A.V A.g (n+1) A.hk (j,e)).hi ≤ _
    rw [hm]
    exact (P.limits z S.pos A.g A.hk (n+1) j e hw).2
  cover := by
    intro t ht a σ y hy
    rw [dif_pos ht] at hy
    let j := S.slot i t ht
    obtain ⟨b,hb⟩ := mem_sources.mp (S.active i t ht)
    obtain ⟨π,hπ⟩ := ha i j b hb
    obtain ⟨e,hc,hw,hg,he⟩ := P.lifted z S.pos A.g A.hk (n+1) j b (π a) σ y hy
    refine ⟨(j,e),S.index i t ht,(positive_entry hm i a j e).mpr ⟨hw,?_⟩,?_,?_⟩
    · rw [hπ]
      exact hc
    · rw [hm]
      exact hg
    · change (v.resPrime.val:ℝ)^P.turn e*y ∈ windows A.V A.g (n+1) A.hk (j,e)
      rw [hm]
      exact he

end Separated
end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end

/-!
# 长度至多 r 的全部历史共用一个频率布置

用 Q=2^(r³) 迭代。表内各位置按 Q 的幂放大，全长表的第零格归一为一。
截到长度 s 时把公共倍率改成 Q^(r-s)，新表第零格是新来的一列。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Fan Batch Width Filter
open scoped Classical BigOperators

variable {K G E J B U : Type} [Group G] [Field K] [NumberField K]
  {p : Nat.Primes} {g : G} {u : E → Period.Band G} {R : B → U → E → ℕ}
  {P : LeafPeriod u R p g} {r s : ℕ}

def stride (r : ℕ) := (2:ℝ)^(r^3)

def position (r : ℕ) (j : Fin s) := (stride r)^j.val

def multiplier (r s : ℕ) (κ : ℝ) := κ * (stride r)^(r-s)

theorem stride_pos (r : ℕ) : 0 < stride r := by unfold stride; positivity

theorem stride_one (r : ℕ) : 1 ≤ stride r := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

theorem position_pos (r : ℕ) (j : Fin s) : 0 < position r j := pow_pos (stride_pos r) _

theorem position_one (r : ℕ) (j : Fin s) : 1 ≤ position r j := one_le_pow₀ (stride_one r)

theorem position_zero (r s : ℕ) : position r (0 : Fin (s+1)) = 1 := pow_zero _

theorem positive_multiplier {κ : ℝ} (hk : 0 < κ) (r s : ℕ) :
    0 < multiplier r s κ := mul_pos hk (pow_pos (stride_pos r) _)

theorem stride_le (r : ℕ) : (r:ℝ) ≤ (2:ℝ)^r := by exact_mod_cast r.lt_two_pow_self.le

theorem stride_large (hr : 120 ≤ r) : (r:ℝ)^504 ≤ stride r := by
  have ht : 504 ≤ r^2 :=
    (by decide : 504 ≤ (120:ℕ)^2).trans (Nat.pow_le_pow_left hr _)
  have hu := pow_le_pow_left₀ (Nat.cast_nonneg r : (0:ℝ) ≤ r) (stride_le r) 504
  rw [← pow_mul] at hu
  refine hu.trans (pow_le_pow_right₀ (by norm_num) ?_)
  rw [pow_succ' r 2]
  exact Nat.mul_le_mul_left _ ht

theorem position_bound (hr : 120 ≤ r) (hs : s ≤ r) (j : Fin s) :
    (r:ℝ)*position r j ≤ room r := by
  have he : 2 ≤ r := by omega
  have h₁ : 1 ≤ r := by omega
  have ha := j.isLt.le.trans hs
  have ht : r + r^3*j.val ≤ r^8 := by
    calc
      _ ≤ r^4 + r^3*r := Nat.add_le_add (le_self_pow₀ h₁ (by decide)) (Nat.mul_le_mul_left _ ha)
      _ = 2*r^4 := by rw [← pow_succ,← two_mul]
      _ ≤ r*r^4 := Nat.mul_le_mul_right _ he
      _ = r^5 := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)
  refine (mul_le_mul_of_nonneg_right (stride_le r) (position_pos r j).le).trans ?_
  rw [position,stride,← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) ht

theorem position_step (r : ℕ) {i j : Fin s} (h : i < j) :
    stride r * position r i ≤ position r j := by
  rw [position,position,← pow_succ']
  exact pow_le_pow_right₀ (stride_one r) h

namespace LeafPeriod

structure Fits (P : LeafPeriod u R p g) (r : ℕ) : Prop where
  min : 120 ≤ r
  small : 1/P.zone.lo ≤ r
  high : P.top ≤ r

theorem eventually_fits (P : LeafPeriod u R p g) : ∀ᶠ r in atTop, P.Fits r := by
  have h (x : ℝ) : ∀ᶠ r : ℕ in atTop, x ≤ (r:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)
  filter_upwards [eventually_ge_atTop 120,h (1/P.zone.lo),h P.top] with r hr hs hh
  exact ⟨hr,hs,hh⟩

namespace Fits
variable (F : P.Fits r)
include F

theorem rank : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by have := F.min; omega)

theorem initial (e : E) : 1/(u e).lo ≤ r :=
  (one_div_le_one_div_of_le P.zone.pos (P.side e).1).trans F.small

theorem ratio : (r:ℝ)^502*P.top ≤ stride r*P.zone.lo := by
  have hl : 1 ≤ (r:ℝ)*P.zone.lo := (div_le_iff₀ P.zone.pos).mp F.small
  calc
    _ ≤ (r:ℝ)^502*r := mul_le_mul_of_nonneg_left F.high (by positivity)
    _ ≤ (r:ℝ)^502*r*((r:ℝ)*P.zone.lo) := le_mul_of_one_le_right (by positivity) hl
    _ = (r:ℝ)^504*P.zone.lo := by rw [← mul_assoc,← pow_succ,← pow_succ]
    _ ≤ _ := mul_le_mul_of_nonneg_right (stride_large F.min) P.zone.pos.le

theorem earlier {i j : Fin s} (hj : i < j) : P.before (position r) r j i := by
  unfold before
  rw [mul_left_comm ((r:ℝ)^502)]
  calc
    _ ≤ position r i*(stride r*P.zone.lo) :=
      mul_le_mul_of_nonneg_left F.ratio (position_pos _ _).le
    _ = stride r*position r i*P.zone.lo := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (position_step r hj) P.zone.pos.le

theorem separated (s : ℕ) : Separated P (position r : Fin s → ℝ) r := by
  refine ⟨position_pos r,by have := F.min; omega,?_⟩
  intro i j h
  exact (lt_or_gt_of_ne h).elim (fun h => .inr (F.earlier h)) (fun h => .inl (F.earlier h))

theorem low_bound (j : Fin s) (e : E) : bottom r ≤ (u e).lo*position r j := by
  refine le_trans ?_ (le_mul_of_one_le_right (u e).pos.le (position_one _ _))
  apply (inv_le_comm₀ (room_pos r) (u e).pos).mpr
  rw [← one_div]
  exact ((F.initial e).trans (stride_le r)).trans
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (le_self_pow₀ (show 1 ≤ r by have := F.min; omega) (by decide)))

theorem high_bound (hs : s ≤ r) (j : Fin s) (e : E) :
    (u e).hi*position r j ≤ room r :=
  (mul_le_mul_of_nonneg_right ((P.side e).2.trans F.high)
    (position_pos r j).le).trans (position_bound F.min hs j)

end Fits
end LeafPeriod
end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end

/-!
# 标签分离以及真实母窗的继承

不同位置的原带完全隔开。全长和子历史共用格点相位，
插入新的第零列以后，原位置在完整表中的编号不变。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Fan Batch Width
open EqualEdge
open scoped Classical BigOperators

variable {K G E B U : Type} [Group G] [Field K] [NumberField K]
  {p : Nat.Primes} {g : G} {u : E → Period.Band G} {R : B → U → E → ℕ}
  {P : LeafPeriod u R p g} {r s n : ℕ} {κ η h : ℝ}

namespace LeafPeriod.Fits
variable (F : P.Fits r)
include F

theorem below {i j : Fin s} (hi : i < j) (e f : E) :
    (u e).hi * position r i ≤ (u f).lo * position r j := by
  have hv : position r i*P.top ≤ position r j*P.zone.lo :=
    (le_mul_of_one_le_left (mul_pos (position_pos r i) P.positive).le
      (one_le_pow₀ F.rank)).trans (F.earlier hi)
  rw [mul_comm (u e).hi,mul_comm (u f).lo]
  exact (mul_le_mul_of_nonneg_left (P.side e).2 (position_pos r i).le).trans
    (hv.trans (mul_le_mul_of_nonneg_left (P.side f).1 (position_pos r j).le))

theorem disjoint (hd : DisjointTags u) (s : ℕ) :
    DisjointTags (moved u (position r : Fin s → ℝ) (position_pos r)) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ hne htag
  rcases lt_trichotomy i j with hlt|he|hgt
  · exact Or.inl (F.below hlt e f)
  · subst j
    have h : e ≠ f := fun eq => hne (congrArg (Prod.mk i) eq)
    exact (hd e f h htag).imp (fun hx => mul_le_mul_of_nonneg_right hx (position_pos r i).le)
      (fun hx => mul_le_mul_of_nonneg_right hx (position_pos r i).le)
  exact Or.inr (F.below hgt f e)

end LeafPeriod.Fits

def address (hs : s ≤ r) (j : Fin s) : Fin r := ⟨r-s+j.val,by omega⟩

theorem address_injective (hs : s ≤ r) : Function.Injective (address hs) := by
  intro i j he
  have h := congrArg Fin.val he
  exact Fin.ext (Nat.add_left_cancel h)

theorem address_succ (hs : s+1 ≤ r) (j : Fin s) :
    address hs j.succ = address (Nat.le_of_succ_le hs) j := by
  apply Fin.ext
  change r-(s+1)+(j.val+1) = r-s+j.val
  omega

theorem at_address (hs : s ≤ r) (j : Fin s) (κ : ℝ) :
    multiplier r s κ * position r j = κ * position r (address hs j) := by
  change (κ * stride r^(r-s)) * stride r^j.val = κ * stride r^(r-s+j.val)
  rw [pow_add,mul_assoc]

def embed (hs : s ≤ r) (e : Fin s × E) := (address hs e.1,e.2)

theorem embed_injective (hs : s ≤ r) : Function.Injective (embed (E := E) hs) :=
  fun _ _ he => Prod.ext (address_injective hs (congrArg Prod.fst he)) (congrArg (fun y : Fin r × E => y.2) he)

section Full
variable {u : E → Period.Band Gal(K/ℚ)} (hu : ∀ e, (u e).lo < (u e).hi)
  (g : Stretch η) (hk : 0 < κ)

def frame (u : E → Period.Band Gal(K/ℚ)) (g : Stretch η) (hk : 0 < κ)
    (r n s : ℕ) := windows (moved u (position r : Fin s → ℝ) (position_pos r))
      g n (positive_multiplier hk r s)

include hu in
theorem same_band (hs : s ≤ r) (e : Fin s × E) :
    frame u g hk r n s e =
      windows (moved u (position r : Fin r → ℝ) (position_pos r)) g n hk (embed hs e) := by
  rcases e with ⟨j,e⟩
  have c := Factors.ends (n := n) u (position r : Fin s → ℝ) (position_pos r)
    g (positive_multiplier hk r s) j e (hu e)
  have d := Factors.ends (n := n) u (position r : Fin r → ℝ) (position_pos r)
    g hk (address hs j) e (hu e)
  unfold frame embed
  apply Band.ext
  · rw [c.1,d.1,Factors.left,Factors.left,mul_assoc _ (multiplier r s κ),at_address hs,mul_assoc _ κ]
  · rw [c.2,d.2,Factors.right,Factors.right,mul_assoc _ (multiplier r s κ),at_address hs,mul_assoc _ κ]

variable (G : Grid h (windows (moved u (position r : Fin r → ℝ)
  (position_pos r)) g n hk))

def restrict_grid (hu : ∀ e, (u e).lo < (u e).hi)
    (G : Grid h (windows (moved u (position r : Fin r → ℝ) (position_pos r)) g n hk))
    (hs : s ≤ r) : Grid h (frame u g hk r n s) where
  pos := G.pos
  phase := G.phase ∘ embed hs
  inside := fun i => G.inside _
  injective := G.injective.comp (embed_injective hs)
  first := G.first ∘ embed hs
  size := G.size ∘ embed hs
  left := by
    intro i
    rw [same_band hu g hk hs]
    exact G.left _
  right := by
    intro i
    rw [same_band hu g hk hs]
    exact G.right _

theorem mother_eq (hs : s ≤ r) (i : Fin s × E) :
    (restrict_grid g hk hu G hs).mother i = G.mother (embed hs i) := rfl

theorem mother_succ (hs : s+1 ≤ r) (j : Fin s) (e : E) :
    (restrict_grid g hk hu G hs).mother (j.succ,e) =
      (restrict_grid g hk hu G (Nat.le_of_succ_le hs)).mother (j,e) := by
  rw [mother_eq,mother_eq]
  exact congrArg G.mother (Prod.ext (address_succ hs j) rfl)

include hu in
theorem band_succ (hs : s+1 ≤ r) (j : Fin s) (e : E) :
    frame u g hk r n (s+1) (j.succ,e) =
      frame u g hk r n s (j,e) := by
  rw [same_band hu g hk hs,same_band hu g hk (Nat.le_of_succ_le hs)]
  exact congrArg _ (Prod.ext (address_succ hs j) rfl)

end Full
end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end

/-!
# 从逐列选择得到整套输入

每个位置的叶标号只读取本位的行，可以逐行置换副本。
同一频率底表供给所有可选历史。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open Real (log exp)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [Fintype B] [Fintype E]
  [Fintype U] {p ν a l D s : ℕ} {ε : ℝ} {L : Low K D}
  {Y : Grounds L p ε} [NeZero p] [NeZero (D^l)]
  {Z : Stock Y (a+1) l ν}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}

structure Letter (B U : Type) (a ν p : ℕ) where
  coefficient : ℕ
  low : 1 ≤ coefficient
  high : (coefficient:ℝ)*2^ν ≤ exp ((2:ℝ)^(a+1)*log p)
  pick : Row B → Path (a+1) ≃ U

def Letter.power {j : ℕ} (π : Row B → Path (a+1) ≃ U)
    (hf : (2:ℝ)^j*2^ν ≤ (p:ℝ)^(2^(a+1))) : Letter B U a ν p :=
  ⟨2^j,one_le_pow₀ (by decide : 1 ≤ (2:ℕ)),Drawing.row_budget (NeZero.pos p) hf,π⟩

structure Placement (Z : Stock Y (a+1) l ν) (u : E → Period.Band Gal(K/ℚ))
    (q : B → E → ℕ) (R : B → U → E → ℕ) where
  κ : ℝ
  hk : 0 < κ
  strict : ∀ e, (u e).lo < (u e).hi
  tags : DisjointTags u
  binary : ∀ b j e, R b j e ≤ 1
  total : ∀ b, ∑ j, R b j = q b
  grid : Grid (mesh Y.base ν) (windows (moved u
    (position (2^ν) : Fin (2^ν) → ℝ) (position_pos (2^ν))) Z.stretch (a+1) hk)

theorem place_all (Z : Stock Y (a+1) l ν) (κ : ℝ) (hk : 0 < κ)
    (hu : ∀ e, (u e).lo < (u e).hi) (hd : DisjointTags u)
    (hr : ∀ b j e, R b j e ≤ 1) (ht : ∀ b, ∑ j, R b j = q b) :
    ∃ D : Placement Z u q R, D.κ = κ := by
  have hb := Z.rows
  exact ⟨⟨κ,hk,hu,hd,hr,ht,Classical.choice
    (EqualEdge.available _ (by unfold mesh; positivity))⟩,rfl⟩

namespace Placement
variable (D₀ : Placement Z u q R)
  (c : Fin s → Letter B U a ν p) (hs : s ≤ 2^ν)

def drawing : Drawing q (Fin s) (a+1) ν p :=
  Drawing.of_marks R (fun i j => (c j).pick (i j)) D₀.binary D₀.total
    (position (2^ν)) (position_pos (2^ν)) (multiplier (2^ν) s D₀.κ)
    (positive_multiplier D₀.hk _ _) (fun j => (c j).coefficient)
    (fun j => (c j).low) (fun j => (c j).high)

def localGrid (hs : s ≤ 2^ν) : Z.SliceGrid u (D₀.drawing c) :=
  restrict_grid Z.stretch D₀.hk D₀.strict D₀.grid hs

def tableAt (hs : s ≤ 2^ν) :=
  Z.supply u (D₀.drawing c) (D₀.localGrid c hs)

theorem marks (i : Fin s → Row B) (t : Path (a+1)) (j : Fin s) (e : E) :
    (D₀.tableAt c hs).a i t (j,e) =
      (i j).elim (fun b => R b ((c j).pick (i j) t) e) (fun _ => 0) := rfl

theorem arranged : Arrangement (D₀.tableAt c hs) R := by
  intro i j b hj
  refine ⟨(c j).pick (i j),fun t e => ?_⟩
  rw [D₀.marks,hj]
  rfl

theorem active_eq (i : Fin s → Row B) (t : Path (a+1)) (j : Fin s) (e : E) :
    (D₀.tableAt c hs).activeAt i t (j,e) = (D₀.tableAt c hs).a i t (j,e) := by
  have hw : ((D₀.tableAt c hs).V (j,e)).lo < ((D₀.tableAt c hs).V (j,e)).hi :=
    mul_lt_mul_of_pos_right (D₀.strict e) (position_pos (2^ν) j)
  simp only [Inputs.activeAt,Function.comp_apply,Fan.live,if_pos hw]

theorem row (i : Fin s → Row B) : (D₀.tableAt c hs).R i = Z.row (rounds 1 i) := rfl

theorem shaped (i : Fin s → Row B) : ((D₀.tableAt c hs).R i).Shaped ε :=
  Z.shaped (rounds 1 i)

theorem physical (i : Fin s → Row B) (j : Fin s) (e : E) :
    ((D₀.tableAt c hs).dataPage i).windows (j,e) =
      frame u Z.stretch D₀.hk (2^ν) (a+1) s (j,e) := rfl

theorem integral (j : Fin s) (e : E) :
    (D₀.tableAt c hs).grid.mother (j,e) = D₀.grid.mother (embed hs (j,e)) := rfl

end Placement
end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end

/-!
# 新增一列的逐字恒等式
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open Real (log exp)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [Fintype B] [Fintype E]
  [Fintype U] {p ν a l D s : ℕ} {ε : ℝ} {L : Low K D}
  {Y : Grounds L p ε} [NeZero p] [NeZero (D^l)]
  {Z : Stock Y (a+1) l ν}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}

def prepend {X : Type} (x : X) (i : Fin s → X) : Fin (s+1) → X :=
  Fin.cons (α := fun _ => X) x i

theorem head {X : Type} (x : X) (i : Fin s → X) : prepend x i 0 = x :=
  Fin.cons_zero ..

theorem back {X : Type} (x : X) (i : Fin s → X) (j : Fin s) :
    prepend x i j.succ = i j := Fin.cons_succ ..

theorem new_rounds (x : Row B) (i : Fin s → Row B) :
    rounds 1 (prepend x i) = rounds 1 i + x.elim (fun _ => 1) (fun _ => 0) := by
  simp only [rounds,Fin.sum_univ_succ,head,back]
  rw [add_comm]

namespace Placement
variable (D₀ : Placement Z u q R)
  (c : Fin s → Letter B U a ν p) (hs : s+1 ≤ 2^ν) (f : Letter B U a ν p)

theorem old_marks (i : Fin s → Row B) (x : Row B) (t : Path (a+1)) (j : Fin s) (e : E) :
    (D₀.tableAt (prepend f c) hs).activeAt (prepend x i) t (j.succ,e) =
      (D₀.tableAt c (Nat.le_of_succ_le hs)).activeAt i t (j,e) := by
  rw [D₀.active_eq,D₀.active_eq,D₀.marks,D₀.marks,back,back]

theorem new_marks (i : Fin s → Row B) (x : Row B) (t : Path (a+1)) (e : E) :
    (D₀.tableAt (prepend f c) hs).activeAt (prepend x i) t (0,e) =
      x.elim (fun b => R b (f.pick x t) e) (fun _ => 0) := by
  rw [D₀.active_eq,D₀.marks,head,head]

theorem old_row (i : Fin s → Row B) (x : B ⊕ B) :
    (D₀.tableAt (prepend f c) hs).R (prepend (.inr x) i) =
      (D₀.tableAt c (Nat.le_of_succ_le hs)).R i := by
  rw [D₀.row,D₀.row,new_rounds]
  rfl

theorem new_row (i : Fin s → Row B) (b : B) :
    (D₀.tableAt (prepend f c) hs).R (prepend (.inl b) i) =
      Launch.grow ((D₀.tableAt c (Nat.le_of_succ_le hs)).R i) Y.β p := by
  rw [D₀.row,D₀.row,new_rounds]
  rfl

theorem old_band (i : Fin s → Row B) (x : Row B) (j : Fin s) (e : E) :
    ((D₀.tableAt (prepend f c) hs).dataPage (prepend x i)).windows (j.succ,e) =
      ((D₀.tableAt c (Nat.le_of_succ_le hs)).dataPage i).windows (j,e) := by
  rw [D₀.physical,D₀.physical]
  exact band_succ D₀.strict Z.stretch D₀.hk hs j e

theorem old_mother (j : Fin s) (e : E) :
    (D₀.tableAt (prepend f c) hs).grid.mother (j.succ,e) =
      (D₀.tableAt c (Nat.le_of_succ_le hs)).grid.mother (j,e) := by
  rw [D₀.integral,D₀.integral]
  exact congrArg D₀.grid.mother (Prod.ext (address_succ hs j) rfl)

theorem old_tag (j : Fin s) (e : E) :
    ((D₀.tableAt (prepend f c) hs).V (j.succ,e)).tag =
      ((D₀.tableAt c (Nat.le_of_succ_le hs)).V (j,e)).tag := rfl

theorem old_coefficient (j : Fin s) :
    (D₀.tableAt (prepend f c) hs).c j.succ =
      (D₀.tableAt c (Nat.le_of_succ_le hs)).c j :=
  congrArg Letter.coefficient (back f c j)

end Placement
end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end

/-!
# 完整实际账页的共同输入

把逐叶宽度加总还原输入宽度。释放页只从已选叶片及时间表生成，
不输入原有 Route 或短缺与价格的假设。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open Real (log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype E] [Fintype U] {ν a l D s : ℕ}
  {ε : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} [NeZero (D^l)]
  {Z : Stock Y (a+1) l ν} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}

theorem source_eq (ht : ∀ b, ∑ j, R b j = q b)
    (hn : Fintype.card U = 2^(a+1))
    (hy : ∀ b j, Period.Family.width (withOrders u (R b j)) =
      Fintype.card Gal(K/ℚ)*log v.resPrime.val) (b : B) :
    src u q b = finrank ℚ K*((2:ℝ)^(a+1)*log v.resPrime.val) := by
  calc
    _ = ∑ j, Period.Family.width (withOrders u (R b j)) := by
      unfold src
      rw [← ht b]
      simp only [Period.Family.width,withOrders,Period.Band.width,
        Finset.sum_apply,Nat.cast_sum,sum_mul]
      rw [sum_comm]
    _ = _ := by
      simp only [hy,sum_const,card_univ,nsmul_eq_mul,hn,Nat.cast_pow,Nat.cast_ofNat]
      rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
      ring

structure Runtime (Z : Stock Y (a+1) l ν) (P : LeafPeriod u R v.resPrime (frob v))
    (M : Mixer B) : Prop where
  time : Calibrated M E Y a ν
  fit : P.Fits (2^ν)
  coprime : v.resPrime.val.Coprime D
  unram : v.abv (NumberField.discr K) = 1
  weight : (log v.resPrime.val * v.place.weight)⁻¹ ≤ ((2^ν:ℕ):ℝ)
  count : Fintype.card U = 2^(a+1)
  per_leaf : ∀ b j, Period.Family.width (withOrders u (R b j)) =
    Fintype.card Gal(K/ℚ)*log v.resPrime.val

namespace Runtime
variable (F : Runtime Z P M)
  (D₀ : Placement Z u q R) (c : Fin s → Letter B U a ν v.resPrime.val)
  (hs : s ≤ 2^ν)

include F D₀ in
theorem source (b : B) :
    src u q b = finrank ℚ K*((2:ℝ)^(a+1)*log v.resPrime.val) :=
  source_eq D₀.total F.count F.per_leaf b

def pages (F : Runtime Z P M) (D₀ : Placement Z u q R)
    (c : Fin s → Letter B U a ν v.resPrime.val) (hs : s ≤ 2^ν)
    (i : Fin s → Row B) :
    (D₀.tableAt c hs).Release v i (2^ν) (rounds 1 i) :=
  (F.fit.separated s).release rfl (D₀.arranged c hs) F.unram
    (Z.angle.trans (by norm_num)) Z.depth i

def routes (F : Runtime Z P M) (D₀ : Placement Z u q R)
    (c : Fin s → Letter B U a ν v.resPrime.val) (hs : s ≤ 2^ν)
    (i : Fin s → Row B) : (D₀.tableAt c hs).Route Y.w D l (2^ν) i :=
  Z.route (D₀.drawing c) (D₀.localGrid c hs) F.time F.coprime F.weight
    (by simpa only [Fintype.card_fin] using hs) (F.source D₀) i (F.pages D₀ c hs i)

theorem bounds (i : Fin s → Row B) : (F.routes D₀ c hs i).G.Bounds Y.R ε Y.C :=
  Z.cert

include F in
theorem ends :
    (∀ e, bottom (2^ν) ≤ ((D₀.tableAt c hs).V e).lo) ∧
    (∀ e, ((D₀.tableAt c hs).V e).hi ≤ room (2^ν)) ∧
    DisjointTags (D₀.tableAt c hs).V :=
  ⟨fun e => F.fit.low_bound e.1 e.2,fun e => F.fit.high_bound hs e.1 e.2,
    F.fit.disjoint D₀.tags s⟩

end Runtime
end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end
end FileGBRun
