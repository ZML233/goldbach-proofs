import Conjectures.Goldbach.AlreadZetaCompositumC4.Block028
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block027
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block024
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block012
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block036
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block029
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block030

section FileGBChorus
/-!
# 整批终端读数的联合页

每个物理坐标由输入字、路径、叶坐标和有效母带四部分指定。
投影到输入字和路径保留概率律。所有终端向量、模前缀和扇区门使用同一个副本。
-/

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus Filter NumberField Finset Board Fan
open scoped Classical BigOperators

variable {K D : Type} [Field K] [NumberField K] [Fintype D]
  {I : Sector} {b : ℕ} (F : D → Pack K b I)

theorem project_law (a : D) : Literal.Law (fun x : Domain F => x a) :=
  fun g => @expect_pi_eval D _ (fun j => (F j).X)
    (fun _ => Fintype.ofFinite _) (fun _ => inferInstance) (Fintype.ofFinite _) a g

theorem bundle_add (f g : ∀ i, Test K (F i).env) :
    bundle F (fun i => f i + g i) = bundle F f + bundle F g := by
  simp only [bundle,map_add,Finset.sum_add_distrib]

theorem bundle_taps (f : ∀ i, Test K (F i).env) (hf : ∀ i, (f i).Taps) :
    (bundle F f).Taps := by
  rw [bundle,Test.Taps,Test.all_sum]
  exact fun i _ => Literal.tap_pull _ (hf i) (project F i)

variable {B J : Type} [Fintype B] [Fintype J] [DecidableEq J]
  (M : Mixer B) (c : J → ℕ) (A : (J → Row B) → Pack K b I)
  (P : ℕ) [NeZero P] (h : ℝ) (y : (J → Row B) → ℝ)

def skeleton : Test K (env A) :=
  bundle A (fun i => (A i).base + Plain.prior (A i) P h) + ∑ i, peakTest M c A y i

theorem skeleton_taps (ha : ∀ i, (A i).base.Taps) :
    (skeleton M c A P h y).Taps := by
  rw [skeleton,Test.Taps,Test.all_add,Test.all_sum]
  exact ⟨bundle_taps A _ (fun i =>
    (Test.all_add ..).mpr ⟨ha i,Plain.prior_taps (A i) P h⟩),
    fun i _ => peak_taps M c A y i⟩

theorem finish_eq :
    finish M c A P h y = skeleton M c A P h y + bundle A (fun i => (A i).mark) := by
  rw [finish,prepaid,skeleton,add_right_comm,← bundle_add]
  congr 1
  apply congrArg (bundle A)
  funext i
  rw [Pack.all,add_right_comm]

end Goldbach.Arithmetic.Terminal.Batch
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Chorus
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus Filter NumberField Finset Board Fan EqualEdge Batch
open scoped Classical BigOperators

variable {K D E : Type} [Field K] [NumberField K] [Fintype D] [Fintype E]
  {b n : ℕ} {h η ω : ℝ} {Z : E → Band} {I : Sector}
  (a : D → Path n → E → ℕ) (G : Grid h Z)

abbrev Index (b : ℕ) := Σ i, Slot (a i) b

def origin (u : Index a b) : D × Path n × Fin b := (u.1,group (a u.1) u.2)

def portAt (u : Index a b) : E := port (a u.1) u.2

theorem inject {x y : Index a b} (hx : origin a x = origin a y)
    (hy : portAt a x = portAt a y) : x = y := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  have e : i = j := congrArg Prod.fst hx
  subst j
  exact congrArg (Sigma.mk i) (at_slot (a i) x y (congrArg Prod.snd hx) hy)

theorem one_edge (x y : Concert.Column G (portAt (b := b) a)) (hne : x ≠ y)
    (hl : origin a x.1 = origin a y.1) :
    Concert.index G (portAt a) x ≠ Concert.index G (portAt a) y := by
  rintro he
  have hh := inject a hl (congrArg Sigma.fst he)
  rcases x with ⟨x,i⟩
  rcases y with ⟨y,j⟩
  change x = y at hh
  subst y
  have hij : i = j := eq_of_heq (Sigma.mk.inj he).2
  exact hne (by rw [hij])

variable (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
  {R : D → Leaf K b} (F : D → Pack K b I)
  (z : ∀ i, Path n → Source (F i).env (R i) ω)

def letter (i : D) (j : Path n) : Source (env F) (R i) ω :=
  (z i j).pull (project F i) (project_law F i)

def win (u : Index a b) : Win K (env F) := marker (a u.1) s (letter F z u.1) u.2

theorem win_mass (u : Index a b) : (win a s F z u).cut.J.mass = ω := (z u.1 u.2.1).mass

theorem win_unit (u : Index a b) : (win a s F z u).d = 1 := rfl

theorem win_value (u : Index a b) (x : Domain F) :
    (win a s F z u).x x = (s (portAt a u)).tag •
      (R u.1).sig ((letter F z u.1 u.2.1).letter x) u.2.2.2 := rfl

theorem unite (H : ℝ) (hm : ∀ i, (F i).mark =
    ∑ j, (z i j).sheet s (a i j) G.mother H) :
    bundle F (fun i => (F i).mark) =
      Concert.whole G (portAt a) (win a s F z) (fun _ => H) := by
  rw [bundle,Concert.whole,Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [hm i,map_sum]
  simp only [Source.pull_sheet _ (project F i) (project_law F i)]
  exact Fan.collect (a i) G s (letter F z i) H

end Goldbach.Arithmetic.Terminal.Chorus
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Chorus
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus Filter NumberField Finset Board Fan EqualEdge Batch
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K] [Fintype B] [Fintype J]
  [DecidableEq J] [Fintype E] {b n : ℕ} {h η κ ω : ℝ} {Z : E → Band} {I : Sector}
  (M : Mixer B) (c : J → ℕ) (A : (J → Row B) → Pack K b I)
  (P : ℕ) [NeZero P] (t : ℝ) (y : (J → Row B) → ℝ)
  (a : (J → Row B) → Path n → E → ℕ) (G : Grid h Z)
  (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
  {R : (J → Row B) → Leaf K b}
  (z : ∀ i, Path n → Source (A i).env (R i) ω) (H : ℝ)
  (V : Finset (FinPlace K)) (hk : 0 < κ)
  {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
  {ι : K →+* L} {S : Gauss.PriceSystem ι} (U : Gauss.Zoom S)
  (v₀ : FinPlace K) (hz : U.WindowProtocol)

def joint (r : ℝ) :=
  ∃ (D : Literal.Copy (env A)) (tap : TapList D.Y), ∀ T : ℝ, ∀ᶠ m : ℕ in atTop,
    ∃ g : Factor, (∑ j, (g * Cascade.share (Offer.rate (h := h)) (m+1) j).val) * r +
      g.val * (Offer.rate (h := h)).val^m * T <
      Cascade.net U v₀ hk V
        (Cascade.chain (Concert.solo G (portAt a) (win a s A z) (fun _ => H) D tap)
          (Offer.rate (h := h)) g (m+1)) 0

set_option maxHeartbeats 1000000 in
theorem assemble_joint [Profiles] (hb : ∀ i, (A i).base.Taps)
    (hm : ∀ i, (A i).mark = ∑ j, (z i j).sheet s (a i j) G.mother H)
    {r : ℝ} (hr : r < due V (Glass.system U v₀ hz) κ (finish M c A P t y)) :
    joint A a G s z H V hk U v₀ r := by
  rw [finish_eq,unite a G s A z H hm] at hr
  refine Concert.attain G (portAt a) (win a s A z) (fun _ => H) (fun _ => H)
    (fun _ => 0) (skeleton M c A P t y) V hk U v₀ hz (skeleton_taps M c A P t y hb)
    (by simp [Cascade.bump]) ?_
  simpa only [due,Literal.bill,Glass.difference,sub_self,sub_zero] using hr

variable (R) (d : (J → Row B) → ℕ → Stage K b)
  {X : Type} [Finite X] (β : Module.Basis X ℤ (𝓞 K))
  (u : (J → Row B) → ℕ → Fin b → ℝ) (ℓ : ℝ)
  (T : (J → Row B) → Tree η n I)

set_option maxHeartbeats 1370000 in
theorem witness [Profiles] {r : ℝ} :
    let F := fun i => Fan.assemble (R i) (d i) β (u i) H ℓ s G.mother (T i) (a i)
    r < due V (Glass.system U v₀ hz) κ (finish M c F P t y) →
      ∃ (q : ∀ i, Path n → Source (F i).env (R i) (η^2/100)),
        (∀ i, (F i).mark = ∑ j, (q i j).sheet s (a i j) G.mother H) ∧
        joint F a G s q H V hk U v₀ r := by
  intro F hr
  have hf (i) : (F i).base.Taps ∧ ∃ q : Path n → Source (F i).env (R i) (η^2/100),
      (F i).mark = ∑ j, (q j).sheet s (a i j) G.mother H :=
    Fan.trace (R i) (d i) β (u i) H ℓ s G.mother (T i) (a i)
  choose q hq using fun i => (hf i).2
  exact ⟨q,hq,assemble_joint M c F P t y a G s q H V hk U v₀ hz
    (fun i => (hf i).1) hq hr⟩

end Goldbach.Arithmetic.Terminal.Chorus
end
end FileGBChorus

section FileGBFringe
/-!
# 同比窗的末六格

相接的原带向外取整后可能交叠。保留实际整页的所有列和信号，
只在无穷处矩阵内把每条母带的最后六格放入另一组。
-/

noncomputable section
namespace Goldbach.Arithmetic.EqualEdge.Grid
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Sensor ProbeCalculus Cone WindowPrice Real Finset
open Goldbach.Cubic.Period.Arch
open scoped Classical BigOperators

variable {E D : Type} {h : ℝ} {Z : E → Band} (G : Grid h Z)

def hinge (i : E) := G.size i - 6

theorem hinge_le (i : E) : G.hinge i ≤ G.size i := Nat.sub_le _ _

def tint (i : E) (k : Fin (G.size i)) := decide (G.hinge i ≤ k.val)

def clip (i : E) (r : Bool) (k : ℕ) :=
  if r then max k (G.hinge i) else min k (G.hinge i)

theorem low (i : E) : G.clip i false 0 = 0 := by simp [clip]

theorem high (i : E) : G.clip i true (G.size i) = G.size i := by
  simp [clip,max_eq_left (G.hinge_le i)]

theorem meet (i : E) :
    G.clip i false (G.size i) = G.hinge i ∧ G.clip i true 0 = G.hinge i := by
  simp [clip,min_eq_right (G.hinge_le i)]

theorem ordered (i : E) (r : Bool) : G.clip i r 0 ≤ G.clip i r (G.size i) := by
  cases r
  · rw [G.low]
    exact Nat.zero_le _
  rw [(G.meet i).2,G.high]
  exact G.hinge_le i

theorem contains (i : E) (k : Fin (G.size i)) :
    G.clip i (G.tint i k) 0 ≤ k.val ∧ k.val+1 ≤ G.clip i (G.tint i k) (G.size i) := by
  by_cases he : G.hinge i ≤ k.val
  · rw [tint,decide_eq_true he,(G.meet i).2,G.high]
    exact ⟨he,k.isLt⟩
  rw [tint,decide_eq_false he,G.low,(G.meet i).1]
  exact ⟨Nat.zero_le _,Nat.lt_of_not_ge he⟩

theorem difference (i : E) (k : Fin (G.size i)) (r : Bool) (f : ℕ → ℝ) :
    (if G.tint i k = r then f k.val - f (k.val+1) else 0) =
      f (G.clip i r k.val) - f (G.clip i r (k.val+1)) := by
  by_cases he : G.hinge i ≤ k.val
  · have hn : G.hinge i ≤ k.val+1 := he.trans (Nat.le_succ _)
    cases r <;> simp [clip,tint,he,max_eq_left he,max_eq_left hn,min_eq_right he,min_eq_right hn]
  have h₁ : k.val+1 ≤ G.hinge i := Nat.lt_of_not_ge he
  have h₀ := (Nat.le_succ _).trans h₁
  cases r <;> simp [clip,tint,he,max_eq_right h₀,max_eq_right h₁,min_eq_left h₀,min_eq_left h₁]

theorem telescope (i : E) (r : Bool) (f : ℕ → ℝ) :
    (∑ k : Fin (G.size i), if G.tint i k = r then f k.val - f (k.val+1) else 0) =
      f (G.clip i r 0) - f (G.clip i r (G.size i)) := by
  simp_rw [G.difference i _ r f]
  rw [Fin.sum_univ_eq_sum_range (fun n => f (G.clip i r n) - f (G.clip i r (n+1))),
    sum_range_sub']

variable (s : E → Goldbach.Cubic.Period.Band D)

def layer (r : Bool) (i : E) : Goldbach.Cubic.Period.Band D :=
  ⟨(s i).tag,1,G.knot i (G.clip i r 0),G.knot i (G.clip i r (G.size i)),
    exp_pos _,(G.rising i).monotone (G.ordered i r)⟩

theorem child_bounds (i : E) (k : Fin (G.size i)) :
    (G.layer s (G.tint i k) i).lo ≤ (G.child i k).lo ∧
      (G.child i k).hi ≤ (G.layer s (G.tint i k) i).hi :=
  ⟨(G.rising i).monotone (G.contains i k).1,(G.rising i).monotone (G.contains i k).2⟩

theorem width_sum (i : E) :
    (∑ r : Bool, (1/(G.layer s r i).lo - 1/(G.layer s r i).hi)) = (G.mother i).width := by
  rw [Fintype.sum_bool]
  simp only [layer,(G.meet i).1,(G.meet i).2,G.low,G.high,Band.width,mother]
  ring

theorem segment (i : E) (k : ℕ) :
    log (G.knot i k) = log (G.mother i).lo + k*h := by
  simp only [mother,knot,log_exp,edge,Int.cast_add,Int.cast_natCast,Nat.cast_zero]
  ring

theorem long (i : E) (hi : 6*h ≤ (Z i).len) : 6 ≤ G.size i := by
  have hc : (6:ℝ) * h ≤ G.size i * h := by linarith [(G.count i).1,G.pos]
  exact_mod_cast (mul_le_mul_iff_left₀ G.pos).mp hc

theorem cut_log (i : E) (hi : 6*h ≤ (Z i).len) :
    log (G.knot i (G.hinge i)) = log (G.mother i).hi - 6*h := by
  have h₀ : log (G.mother i).hi = log (G.mother i).lo + G.size i * h :=
    G.segment i (G.size i)
  rw [G.segment,h₀,hinge,Nat.cast_sub (G.long i hi)]
  norm_num
  <;> ring

theorem core_gap (i j : E) (hi : 6*h ≤ (Z i).len)
    (hg : log (Z i).hi ≤ log (Z j).lo + h) :
    (G.layer s false i).hi ≤ (G.layer s false j).lo := by
  simp only [layer,(G.meet i).1,G.low]
  apply (Real.log_le_log_iff (exp_pos _) (exp_pos _)).mp
  change log (G.knot i (G.hinge i)) ≤ log (G.mother j).lo
  rw [G.cut_log i hi]
  linarith [(G.ends i).2.2,(G.ends j).1.2,G.pos]

theorem tail_gap (i j : E) (hj : 8*h ≤ (Z j).len)
    (hg : log (Z i).hi ≤ log (Z j).lo + h) :
    (G.layer s true i).hi ≤ (G.layer s true j).lo := by
  simp only [layer,G.high,(G.meet j).2]
  apply (Real.log_le_log_iff (exp_pos _) (exp_pos _)).mp
  change log (G.mother i).hi ≤ log (G.knot j (G.hinge j))
  rw [G.cut_log j (by linarith only [G.pos,hj])]
  rw [Band.len_eq] at hj
  linarith [(G.ends i).2.2,(G.ends j).2.1,G.pos]

theorem paired (i j : E) (hi : 6*h ≤ (Z i).len) (hj : 8*h ≤ (Z j).len)
    (hg : log (Z i).hi ≤ log (Z j).lo + h) (r : Bool) :
    (G.layer s r i).hi ≤ (G.layer s r j).lo := by
  cases r
  · exact G.core_gap s i j hi hg
  exact G.tail_gap s i j hj hg

end Goldbach.Arithmetic.EqualEdge.Grid
end

noncomputable section
namespace Goldbach.Arithmetic.EqualEdge
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Sensor ProbeCalculus Cone WindowPrice Real Finset Fan
open Goldbach.Cubic.Period.Arch
open scoped Classical BigOperators

variable {E K : Type} [Field K] [NumberField K] {η κ h : ℝ} {n : ℕ}

def unitAt (κ : ℝ) (n : ℕ) := κ / (2:ℝ)^n
def spreadAt (η : ℝ) (n : ℕ) := n * log ((1+η)/(1-η))

theorem unit_pos (hk : 0 < κ) (n : ℕ) : 0 < unitAt κ n :=
  div_pos hk (pow_pos two_pos _)

variable (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
  (g : Stretch η) (hk : 0 < κ)

include g in
theorem spread_pos (n : ℕ) : 0 ≤ spreadAt η n := by
  have hp := sub_pos.mpr g.lt
  exact mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg ((one_le_div hp).mpr (by linarith [g.pos])))

include g in
theorem spread_le (n : ℕ) (ht : η ≤ 1/2) : spreadAt η n ≤ n*(4*η) := by
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hp := sub_pos.mpr g.lt
  have he := g.pos.le
  refine (Real.log_le_sub_one_of_pos (div_pos (by positivity) hp)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ hp]
  nlinarith only [he,ht,mul_nonneg he (sub_nonneg.mpr ht)]

theorem low_eq (e : E) (n : ℕ) :
    log (windows s g n hk e).lo =
      log (unitAt κ n) + log (actualBand s e).lo + n*log (1-η) := by
  have h₁ := sub_pos.mpr g.lt
  have h₂ := (actualBand s e).pos
  change log (((1-η)/2)^n * (κ * (actualBand s e).lo)) = _
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_div h₁.ne' two_pos.ne',Real.log_mul hk.ne' h₂.ne',
    unitAt,Real.log_div hk.ne' (by positivity),Real.log_pow]
  ring

theorem high_eq (e : E) (n : ℕ) :
    log (windows s g n hk e).hi =
      log (unitAt κ n) + log (actualBand s e).hi + n*log (1+η) := by
  have h₁ : 0 < 1+η := by linarith [g.pos]
  have h₂ := (actualBand s e).hi_pos
  change log (((1+η)/2)^n * (κ * (actualBand s e).hi)) = _
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_div h₁.ne' two_pos.ne',Real.log_mul hk.ne' h₂.ne',
    unitAt,Real.log_div hk.ne' (by positivity),Real.log_pow]
  ring

include g in
theorem spread_eq (n : ℕ) :
    spreadAt η n = n*log (1+η) - n*log (1-η) := by
  rw [spreadAt,Real.log_div (by linarith [g.pos]) (sub_pos.mpr g.lt).ne',mul_sub]

theorem length_eq (e : E) (n : ℕ) :
    (windows s g n hk e).len = (actualBand s e).len + spreadAt η n := by
  rw [Band.len_eq,high_eq,low_eq,Band.len_eq,spread_eq g]
  ring

include g in
theorem drift (n : ℕ) : n*log (1-η) ≤ 0 ∧ 0 ≤ n*log (1+η) :=
  ⟨mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (Real.log_nonpos (sub_pos.mpr g.lt).le (by linarith [g.pos])),
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith [g.pos]))⟩

variable (G : Grid h (windows s g n hk))

theorem lower_shift (hu : spreadAt η n ≤ h) (i : E) :
    log (unitAt κ n) + log (actualBand s i).lo - log (G.mother i).lo ∈ Set.Icc h (3*h) := by
  have he := (G.ends i).1
  rw [low_eq] at he
  rw [spread_eq g] at hu
  exact ⟨by linarith only [he.1,(drift g n).1],
    by linarith only [he.2,hu,(drift g n).2]⟩

theorem upper_shift (hu : spreadAt η n ≤ h) (i : E) :
    log (G.mother i).hi - (log (unitAt κ n) + log (actualBand s i).hi) ∈ Set.Icc h (3*h) := by
  have he := (G.ends i).2
  rw [high_eq] at he
  rw [spread_eq g] at hu
  exact ⟨by linarith only [he.1,(drift g n).2],
    by linarith only [he.2,hu,(drift g n).1]⟩

theorem ordered_pair (hu : spreadAt η n ≤ h) (i j : E)
    (hi : 8*h ≤ (actualBand s i).len) (hj : 8*h ≤ (actualBand s j).len)
    (ho : (actualBand s i).hi ≤ (actualBand s j).lo) (r : Bool) :
    (G.layer s r i).hi ≤ (G.layer s r j).lo := by
  apply G.paired
  · rw [length_eq]
    linarith only [G.pos,hi,spread_pos g n]
  · rw [length_eq]
    linarith only [hj,spread_pos g n]
  rw [high_eq,low_eq]
  rw [spread_eq g] at hu
  linarith only [hu,Real.log_le_log (actualBand s i).hi_pos ho]

theorem both_layers {I : Type} (f : I → E) (hf : Function.Injective f)
    (hc : DisjointTags s) (hu : spreadAt η n ≤ h)
    (ht : ∀ i, (s (f i)).lo < (s (f i)).hi)
    (hw : ∀ e, (s e).lo < (s e).hi → 8*h ≤ (actualBand s e).len) (r : Bool) :
    DisjointTags (fun i => G.layer s r (f i)) := by
  intro i j hn he
  rcases hc _ _ (hf.ne hn) he with h|h
  · refine Or.inl (ordered_pair s g hk G hu _ _ (hw _ (ht i)) (hw _ (ht j)) ?_ r)
    simpa only [actualBand,dif_pos (ht i),dif_pos (ht j)] using h
  refine Or.inr (ordered_pair s g hk G hu _ _ (hw _ (ht j)) (hw _ (ht i)) ?_ r)
  simpa only [actualBand,dif_pos (ht i),dif_pos (ht j)] using h

end Goldbach.Arithmetic.EqualEdge
end
end FileGBFringe

section FileGBPayment
/-!
# 实际整页列与带符号端点表的对接

原始列、母带和标签全部沿用同一个投影副本。频率乘数 μ 仅改变
端点的单位，同组片数用母带表的总片数控制。
-/

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Chorus
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus Filter NumberField Finset Board Fan EqualEdge Batch
open Signed
open scoped Classical BigOperators

variable {K D E : Type} [Field K] [NumberField K] [Fintype D] [Fintype E]
  {b n : ℕ} {h μ : ℝ} {Z : E → Band}
  (a : D → Path n → E → ℕ) (G : Grid h Z)
  (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))

abbrev Columns (b : ℕ) := Concert.Column G (portAt (b := b) a)

def route (i : Columns a G b) := Concert.index G (portAt a) i
def label (i : Columns a G b) := (s (portAt a i.1)).tag
def slot (i : Columns a G b) := origin a i.1
def strip (i : Columns a G b) := G.strip (route a G i)

def key (i : Columns a G b) :=
  (slot a G i,G.tint (portAt a i.1) i.2)

def Distinct (b : ℕ) : Prop :=
  ∀ u v : Index a b, origin a u = origin a v → u ≠ v →
    (s (portAt a u)).tag = (s (portAt a v)).tag → ∀ r : Bool,
    (G.layer s r (portAt a u)).hi ≤ (G.layer s r (portAt a v)).lo ∨
    (G.layer s r (portAt a v)).hi ≤ (G.layer s r (portAt a u)).lo

theorem route_inj {i j : Columns a G b} (he : slot a G i = slot a G j)
    (ht : route a G i = route a G j) : i = j :=
  Classical.byContradiction fun hn => one_edge a G i j hn he ht

theorem cap (i : Columns a G b) :
    (univ.filter fun j => key a G j = key a G i).card ≤ Fintype.card G.Column := by
  rw [← card_univ]
  refine Finset.card_le_card_of_injOn (route a G) (fun _ _ => mem_univ _) ?_
  intro k hk l hl he
  exact route_inj a G (congrArg Prod.fst ((mem_filter.mp hk).2.trans (mem_filter.mp hl).2.symm)) he

theorem disjoint (ha : Distinct a G s b) (i j : Columns a G b) (he : key a G i = key a G j)
    (ht : label a G s i = label a G s j) (hn : i ≠ j) :
    (strip a G i).hi ≤ (strip a G j).lo ∨ (strip a G j).hi ≤ (strip a G i).lo := by
  by_cases hi : i.1 = j.1
  · rcases i with ⟨i,k⟩
    rcases j with ⟨j,l⟩
    change i = j at hi
    subst j
    have hne : k ≠ l := fun e => hn (by rw [e])
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact Or.inl ((G.rising (portAt a i)).monotone (Nat.succ_le_of_lt hl))
    exact Or.inr ((G.rising (portAt a i)).monotone (Nat.succ_le_of_lt hl))
  have hw : G.tint (portAt a i.1) i.2 = G.tint (portAt a j.1) j.2 := congrArg Prod.snd he
  have h₁ := G.child_bounds s (portAt a i.1) i.2
  have h₂ := G.child_bounds s (portAt a j.1) j.2
  rw [hw] at h₁
  exact (ha i.1 j.1 (congrArg Prod.fst he) hi ht _).imp
    (fun h => h₁.2.trans (h.trans h₂.1)) (fun h => h₂.2.trans (h.trans h₁.1))

def table (ha : Distinct a G s b) (hm : 0 < μ) :
    Sheet (Columns a G b) ((D × Path n × Fin b) × Bool) Gal(K/ℚ) where
  origin := key a G
  tag := label a G s
  p i := μ / (strip a G i).lo
  q i := μ / (strip a G i).hi
  positive i := div_pos hm (strip a G i).hi_pos
  wide i := div_lt_div_of_pos_left hm (strip a G i).pos (strip a G i).lt
  separate i j he ht hn :=
    (disjoint a G s ha i j he ht hn).symm.imp
      (fun h => div_le_div_of_nonneg_left hm.le (strip a G j).hi_pos h)
      (fun h => div_le_div_of_nonneg_left hm.le (strip a G i).hi_pos h)

theorem this_order (ha : Distinct a G s b) (hm : 0 < μ) (i j : Columns a G b)
    (hi : (table a G s ha hm).p j < (table a G s ha hm).p i) :
    (strip a G i).lo < (strip a G j).lo := by
  by_contra hn
  exact hi.not_ge (div_le_div_of_nonneg_left hm.le (strip a G j).pos (le_of_not_gt hn))

theorem unique (i j : Columns a G b) (he : slot a G i = slot a G j)
    (hi : (strip a G i).lo = (strip a G j).lo) : i = j :=
  route_inj a G he (G.unique_left hi)

theorem next (ha : Distinct a G s b) (hm : 0 < μ) (i : Columns a G b) :
    (Offer.rate (h := h)).val * (table a G s ha hm).p i = (table a G s ha hm).q i := by
  change Real.exp (-h) * (μ / (strip a G i).lo) = μ / (strip a G i).hi
  rw [← G.ratio_eq (route a G i)]
  change ((strip a G i).lo / (strip a G i).hi) * _ = _
  field_simp [(strip a G i).pos.ne',(strip a G i).hi_pos.ne']

end Goldbach.Arithmetic.Terminal.Chorus
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Chorus
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus Filter NumberField Finset Board Fan EqualEdge Batch
open Signed
open scoped Classical BigOperators

variable {K D E : Type} [Field K] [NumberField K] [Fintype D] [Fintype E]
  {b n : ℕ} {h μ ω : ℝ} {Z : E → Band} {I : Sector}
  (a : D → Path n → E → ℕ) (G : Grid h Z)
  (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
  {R : D → Leaf K b} (F : D → Pack K b I)
  (z : ∀ i, Path n → Source (F i).env (R i) ω) (H : ℝ)
  (B : Literal.Copy (env F)) (t : TapList B.Y)

abbrev SourceId (D : Type) (n b : ℕ) := D × Path n × Fin b

def raw (u : SourceId D n b) (x : B.Y) :=
  (R u.1).sig ((letter F z u.1 u.2.1).letter (B.proj x)) u.2.2

def panel := Concert.solo G (portAt a) (win a s F z) (fun _ => H) B t

theorem sample (i : Columns a G b) (x : B.Y) :
    ((panel a G s F z H B t).win i).x x =
      label a G s i • raw F z B (slot a G i) x := rfl

theorem panel_cut (i : Columns a G b) :
    ((panel a G s F z H B t).win i).cut =
      Cut.full (letter F z (slot a G i).1 (slot a G i).2.1).arc := rfl

theorem panel_equal (i j : Columns a G b) (h : slot a G i = slot a G j) :
    ((panel a G s F z H B t).win j).cut = ((panel a G s F z H B t).win i).cut := by
  rw [panel_cut,panel_cut,h]

theorem panel_weight (ha : Distinct a G s b) (hm : 0 < μ) (i : Columns a G b) :
    (panel a G s F z H B t).weight i = (ω/μ)*(table a G s ha hm).p i := by
  change (win a s F z i.1).cut.J.mass/(strip a G i).lo = (ω/μ)*(μ/(strip a G i).lo)
  rw [win_mass,← mul_div_assoc,div_mul_cancel₀ _ hm.ne']

variable (L : (K →+* ℂ) → Signed.Split Gal(K/ℚ))

theorem panel_aligned (ha : Distinct a G s b) (hm : 0 < μ)
    (hL : ∀ σ, ComplexEmbedding.IsConj σ (L σ).c)
    (σ : K →+* ℂ) (x : B.Y) :
    Sheet.Budget.Aligned (A := table a G s ha hm) (L := L σ)
      (Cascade.values (panel a G s F z H B t) σ x) := by
  intro i j he
  have hs : slot a G i = slot a G j := congrArg Prod.fst he
  simp only [Cascade.values,sample,hs]
  constructor
  · intro ht
    change label a G s i = label a G s j at ht
    rw [ht]
  intro ht
  change label a G s i = (L σ).c * label a G s j at ht
  rw [ht,mul_smul]
  let y := label a G s j • raw F z B (slot a G j) x
  change σ (y:K) = star (σ ((L σ).c (y:K)))
  rw [(hL σ).eq,star_star]

def average (r : Leaf K b) (j : Fin b) :=
  𝔼 σ : K →+* ℂ, 𝔼 y, ‖σ (r.sig y j)‖ ^ 2

theorem raw_law (u : SourceId D n b) (f : 𝓞 K → ℝ) :
    (letI := Fintype.ofFinite B.Y
     𝔼 x, f (raw F z B u x)) = 𝔼 y, f ((R u.1).sig y u.2.2) := by
  have ht := Literal.law_comp (letter F z u.1 u.2.1).law B.law
    (fun y => f ((R u.1).sig y u.2.2))
  have he : Fintype.ofFinite (R u.1).α = (R u.1).fin := Subsingleton.elim _ _
  rw [he] at ht
  exact ht

theorem sample_avg (i : Columns a G b) :
    (letI := Fintype.ofFinite B.Y
     𝔼 σ, Sheet.average (panel a G s F z H B t) σ i) =
      average (R (slot a G i).1) (slot a G i).2.2 := by
  letI := Fintype.ofFinite B.Y
  refine Eq.trans ?_ (Emb.expect_comp (label a G s i).toRingHom
    (fun σ => 𝔼 y, ‖σ ((R (slot a G i).1).sig y (slot a G i).2.2)‖^2))
  refine expect_congr rfl fun σ _ => ?_
  simp only [Sheet.average,Cascade.values,sample]
  exact raw_law F z B (slot a G i) (fun y => ‖σ (label a G s i • y)‖^2)

end Goldbach.Arithmetic.Terminal.Chorus
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Chorus
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus Filter NumberField Finset Board Fan EqualEdge Batch
open Signed Goldbach.Cubic.Period.Arch
open Real (log eulerMascheroniConstant)
open scoped Classical BigOperators

variable {K D E : Type} [Field K] [NumberField K] [Fintype D] [Fintype E]
  {b n : ℕ} {h ω κ : ℝ} {Z : E → Band} {I : Sector}
  (a : D → Path n → E → ℕ) (G : Grid h Z)
  (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
  (R : D → Leaf K b)

structure Quote where
  disjoint : Distinct a G s b
  μ : ℝ
  unit : 0 < μ
  δ : ℝ
  δpos : 0 < δ
  C : ℝ
  bound : δ ≤ C
  high : ∀ i : E, 2 * (μ / (G.mother i).lo) + Fintype.card G.Column * δ ≤ C
  Y : D → Fin b → ℝ
  pos : ∀ i j, 0 < Y i j
  average_le : ∀ i j, average (R i) j ≤ Y i j ^ 2

namespace Quote
variable {a G s R} (U : Quote a G s R)

def sheet := table a G s U.disjoint U.unit

def floor (i : Columns a G b) := U.Y (slot a G i).1 (slot a G i).2.2

theorem high_column (i : Columns a G b) :
    2*U.sheet.p i + Fintype.card G.Column * U.δ ≤ U.C := by
  have hl : strip a G i ≤ G.mother (portAt a i.1) := G.child_le _ _
  have hp : U.sheet.p i ≤ U.μ / (G.mother (portAt a i.1)).lo :=
    div_le_div_of_nonneg_left U.unit.le (G.mother _).pos (Band.le_iff.mp hl).1
  linarith only [hp,U.high (portAt a i.1)]

theorem spread (i j : Columns a G b) :
    U.sheet.p i + U.sheet.p j + Fintype.card G.Column * U.δ ≤ U.C := by
  linarith only [U.high_column i,U.high_column j]

def piece (Γ : ℝ) (i : Columns a G b) :=
  (Fintype.card G.Column:ℝ)^2 * U.δ + U.sheet.width i *
    (log (U.floor i) + (Γ + 1 - eulerMascheroniConstant)/2 + (U.C/U.δ)^2/U.floor i^2)

def price (L : (K →+* ℂ) → Signed.Split Gal(K/ℚ)) (Γ ω : ℝ) :=
  (ω/U.μ) * ((𝔼 σ, U.sheet.total (L σ) Γ)/2 + ∑ i, U.piece Γ i)

variable (F : D → Pack K b I)
  (z : ∀ i, Path n → Source (F i).env (R i) ω) (H : ℝ)
  (B : Literal.Copy (env F)) (t : TapList B.Y)

def pattern (ho : 0 < ω) : U.sheet.Pattern (panel a G s F z H B t) (Offer.rate (h := h)) where
  Z := ω/U.μ
  Y := U.floor
  δ := U.δ
  scale := U.C
  cap := Fintype.card G.Column
  pos := div_pos ho U.unit
  rms _ := U.pos _ _
  same i j h := congrArg (fun u : SourceId D n b => U.Y u.1 u.2.2) (congrArg Prod.fst h)
  moved := U.δpos
  span i j _ := U.spread i j
  bound := U.bound
  count i := by
    refine Nat.cast_le.mpr (le_trans (card_le_card ?_) (cap a G i))
    intro j hj
    simp only [mem_filter] at hj ⊢
    exact hj
  order := this_order a G s U.disjoint U.unit
  ratio := Concert.same G (portAt a) (win a s F z) (fun _ => H) B t
  weight := panel_weight a G s F z H B t U.disjoint U.unit
  next := next a G s U.disjoint U.unit
  cut i j h := panel_equal a G s F z H B t i j (congrArg Prod.fst h)
  unique i j h := unique a G i j (congrArg Prod.fst h)
  full _ := rfl
  one _ := rfl

variable [IsGalois ℚ K] [IsTotallyComplex K]
  (L : (K →+* ℂ) → Signed.Split Gal(K/ℚ)) (hL : ∀ σ, ComplexEmbedding.IsConj σ (L σ).c)
  (T : Glass.Realization K) (V : Finset (FinPlace K)) (hk : 0 < κ)
include hL

set_option maxHeartbeats 1600000 in
theorem panel_bound (ho : 0 < ω) (Γ : ℝ) {r : ℝ}
    (hr : T.witnessAt V hk (panel a G s F z H B t) (Offer.rate (h := h)) r) :
    r < κ * U.price L Γ ω := by
  letI := Fintype.ofFinite B.Y
  refine (U.pattern F z H B t ho).joint L Γ T V hk ?_
    (panel_aligned a G s F z H B t L U.disjoint U.unit hL) hr
  intro i
  exact (sample_avg a G s F z H B t i).trans_le (U.average_le _ _)

end Quote
end Goldbach.Arithmetic.Terminal.Chorus
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Chorus
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus Filter NumberField Finset Board Fan EqualEdge Batch
open Signed Goldbach.Cubic.Period.Arch
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype E]
  {b n : ℕ} {h η κ ω : ℝ} {Z : E → Band} {I : Sector}
  (M : Mixer B) (c : J → ℕ) (A : (J → Row B) → Pack K b I)
  (P : ℕ) [NeZero P] (t : ℝ) (y : (J → Row B) → ℝ)
  (a : (J → Row B) → Path n → E → ℕ) (G : Grid h Z)
  (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
  {R : (J → Row B) → Leaf K b}
  (z : ∀ i, Path n → Source (A i).env (R i) ω) (H : ℝ)
  (V : Finset (FinPlace K)) (hk : 0 < κ)
  (T : Glass.Realization K) (L : (K →+* ℂ) → Signed.Split Gal(K/ℚ))
  (hL : ∀ σ, ComplexEmbedding.IsConj σ (L σ).c)
  (U : Quote a G s R)

include hL hk

theorem joint_bound (ho : 0 < ω) {r : ℝ} (hr : joint A a G s z H V hk T.Z T.v₀ r) :
    r < κ * U.price L gamma0 ω := by
  obtain ⟨D,tap,ht⟩ := hr
  exact U.panel_bound A z H D tap L hL T V hk ho gamma0 ht

theorem cost_bound [Profiles] (ho : 0 < ω) (hb : ∀ i, (A i).base.Taps)
    (hm : ∀ i, (A i).mark = ∑ j, (z i j).sheet s (a i j) G.mother H) :
    due V T.actual κ (finish M c A P t y) ≤ κ * U.price L gamma0 ω := by
  by_contra! hh
  have h' := assemble_joint M c A P t y a G s z H V hk T.Z T.v₀ T.sheet hb hm hh
  exact (lt_irrefl _) (joint_bound A a G s z H V hk T L hL U ho h')

variable (d : (J → Row B) → ℕ → Stage K b)
  {X : Type} [Finite X] (β : Module.Basis X ℤ (𝓞 K))
  (u : (J → Row B) → ℕ → Fin b → ℝ) (ℓ : ℝ)
  (tr : (J → Row B) → Tree η n I)

set_option maxHeartbeats 1600000 in
theorem finish_bound [Profiles] (he : 0 < η) :
    let F := fun i => Fan.assemble (R i) (d i) β (u i) H ℓ s G.mother (tr i) (a i)
    due V T.actual κ (finish M c F P t y) ≤ κ * U.price L gamma0 (η^2/100) := by
  intro F
  have hf (i) : (F i).base.Taps ∧ ∃ q : Path n → Source (F i).env (R i) (η^2/100),
      (F i).mark = ∑ j, (q j).sheet s (a i j) G.mother H :=
    Fan.trace (R i) (d i) β (u i) H ℓ s G.mother (tr i) (a i)
  choose q hq using fun i => (hf i).2
  exact cost_bound M c F P t y a G s q H V hk T L hL U (by positivity)
    (fun i => (hf i).1) hq

end Goldbach.Arithmetic.Terminal.Chorus
end

/-!
# 把小窗总价精确还原到实际母带

每个嵌入将主体和尾段分别求和，保留两组之间的分界点。
组内其余切分点只在显式误差中留下费用。
-/

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Chorus
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus NumberField Finset Fan EqualEdge Batch
open Goldbach.Cubic.Period.Arch Signed
open scoped Classical BigOperators

variable {K D E : Type} [Field K] [NumberField K] [Fintype D] [Fintype E]
  {b n : ℕ} {h μ : ℝ} {Z : E → Band}
  (a : D → Path n → E → ℕ) (G : Grid h Z)
  (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))

def tile (i : E) (k : Fin (G.size i)) : Cell Gal(K/ℚ) :=
  ⟨(s i).tag,1,1/(G.child i k).hi,1/(G.child i k).lo⟩

theorem tile_eq (ha : Distinct a G s b) (hm : 0 < μ)
    (u : Index a b) (k : Fin (G.size (portAt a u))) :
    (table a G s ha hm).item ⟨u,k⟩ = (tile G s (portAt a u) k).scale μ := by
  change Cell.mk _ _ (μ/(G.child (portAt a u) k).hi)
    (μ/(G.child (portAt a u) k).lo) = _
  rw [tile,Cell.scale,one_div,one_div,div_eq_inv_mul,div_eq_inv_mul]
  rfl

variable (F : Form Gal(K/ℚ))

theorem fold_left (i : E) (v : Cell Gal(K/ℚ)) (r : Bool) :
    (∑ k, if G.tint i k = r then F.pair (tile G s i k) v else 0) =
      F.pair (cell (G.layer s r i)) v := by
  let f (m : ℕ) := v.amp *
    (F.val (s i).tag v.tag (1/G.knot i m) v.hi - F.val (s i).tag v.tag (1/G.knot i m) v.lo)
  calc
    _ = ∑ k : Fin (G.size i), if G.tint i k = r then f k.val - f (k.val+1) else 0 := by
      refine sum_congr rfl fun k _ => ?_
      split
      · simp only [Form.pair,tile,Grid.child,f,rect]
        ring
      rfl
    _ = f (G.clip i r 0) - f (G.clip i r (G.size i)) := G.telescope i r f
    _ = _ := by
      simp only [Form.pair,cell,Grid.layer,rect,f]
      ring

theorem fold_both (i j : E) :
    (∑ k, ∑ l, if G.tint i k = G.tint j l then F.pair (tile G s i k) (tile G s j l) else 0) =
      ∑ r, F.pair (cell (G.layer s r i)) (cell (G.layer s r j)) := by
  rw [sum_comm]
  simp_rw [fold_left G s F i]
  calc
    _ = ∑ l, ∑ r : Bool, if G.tint j l = r then
        F.pair (tile G s j l) (cell (G.layer s r i)) else 0 := by
      refine sum_congr rfl fun l _ => ?_
      rw [sum_ite_eq,if_pos (mem_univ _),F.pair_symm]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [fold_left,F.pair_symm]

abbrev options (o : SourceId D n b) := active (a o.1) o.2.1

def pin (o : SourceId D n b) (e : options a o) : Index a b :=
  ⟨o.1,o.2.1,e,o.2.2⟩

theorem place_pin (o : SourceId D n b) (e : options a o) :
    origin a (pin a o e) = o := by cases o; rfl

theorem port_pin (o : SourceId D n b) (e : options a o) :
    portAt a (pin a o e) = e.val := rfl

theorem sum_index (f : Index a b → ℝ) :
    (∑ u, f u) = ∑ o : SourceId D n b, ∑ e : options a o, f (pin a o e) := by
  rw [Fintype.sum_sigma,Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_sigma,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,sum_comm]
  rfl

def activeBand (o : SourceId D n b) (r : Bool) (i : options a o) := G.layer s r i.val

theorem by_origin (r : Bool) (u : Index a b) :
    (∑ v : Index a b, if origin a u = origin a v then
      F.pair (cell (G.layer s r (portAt a u))) (cell (G.layer s r (portAt a v))) else 0) =
      ∑ j : options a (origin a u),
        F.pair (cell (G.layer s r (portAt a u))) (cell (G.layer s r j.val)) := by
  rw [sum_index a,sum_eq_single_of_mem (origin a u) (mem_univ _)]
  · simp only [place_pin,port_pin,if_true]
  intro o _ ho
  exact sum_eq_zero fun j _ => by rw [place_pin,if_neg ho.symm]

theorem grouped (r : Bool) :
    (∑ u : Index a b, ∑ v : Index a b, if origin a u = origin a v then
      F.pair (cell (G.layer s r (portAt a u))) (cell (G.layer s r (portAt a v))) else 0) =
        ∑ o : SourceId D n b, F.onBands (activeBand a G s o r) := by
  simp_rw [by_origin a G s F r]
  rw [sum_index a]
  refine sum_congr rfl fun o _ => sum_congr rfl fun e _ => ?_
  rcases o with ⟨d,i,j⟩
  rfl

theorem grouped_all :
    (∑ u : Index a b, ∑ v : Index a b, ∑ r : Bool, if origin a u = origin a v then
      F.pair (cell (G.layer s r (portAt a u))) (cell (G.layer s r (portAt a v))) else 0) =
        ∑ o : SourceId D n b, ∑ r, F.onBands (activeBand a G s o r) := by
  simp only [Fintype.sum_bool,sum_add_distrib,grouped a G s F]

end Goldbach.Arithmetic.Terminal.Chorus
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Chorus
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus NumberField Finset Fan EqualEdge Batch
open Goldbach.Cubic.Period.Arch Signed
open scoped Classical BigOperators

variable {K D E : Type} [Field K] [NumberField K] [Fintype D] [Fintype E]
  {b n : ℕ} {h μ : ℝ} {Z : E → Band}
  (a : D → Path n → E → ℕ) (G : Grid h Z)
  (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
  (ha : Distinct a G s b) (hm : 0 < μ)

theorem keyed (u : Index a b) (k : Fin (G.size (portAt a u))) :
    (table a G s ha hm).origin ⟨u,k⟩ = (origin a u,G.tint (portAt a u) k) := rfl

theorem recover_pair (L : Signed.Split Gal(K/ℚ)) (Γ : ℝ) (u v : Index a b) :
    (∑ k : Fin (G.size (portAt a u)), ∑ j : Fin (G.size (portAt a v)),
      (table a G s ha hm).pair L Γ ⟨u,k⟩ ⟨v,j⟩) =
      μ * (∑ r : Bool, if origin a u = origin a v then
        (arch L.c L.square Γ).pair (cell (G.layer s r (portAt a u)))
          (cell (G.layer s r (portAt a v))) else 0) := by
  by_cases he : origin a u = origin a v
  · simp only [if_pos he]
    rw [← fold_both,Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Sheet.pair,keyed,keyed,tile_eq,tile_eq,Form.pair_scale _ _ _ hm.le]
    simp only [Prod.mk.injEq,he,true_and,mul_ite,mul_zero]
  simp only [Sheet.pair,keyed,Prod.mk.injEq,he,false_and,if_false,sum_const_zero,mul_zero]

theorem recover_total (L : Signed.Split Gal(K/ℚ)) (Γ : ℝ) :
    (table a G s ha hm).total L Γ =
      μ * ∑ o : SourceId D n b, ∑ r, (arch L.c L.square Γ).onBands (activeBand a G s o r) := by
  rw [Sheet.total,← grouped_all,Fintype.sum_sigma,Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have he (k : Fin (G.size (portAt a u))) :
      (∑ v, (table a G s ha hm).pair L Γ ⟨u,k⟩ v) =
        ∑ v : Index a b, ∑ j : Fin (G.size (portAt a v)),
          (table a G s ha hm).pair L Γ ⟨u,k⟩ ⟨v,j⟩ := Fintype.sum_sigma _
  simp only [he]
  rw [Finset.sum_comm,mul_sum]
  exact sum_congr rfl fun v _ => recover_pair a G s ha hm L Γ u v

theorem recover_arch (L : (K →+* ℂ) → Signed.Split Gal(K/ℚ)) :
    (𝔼 σ, (table a G s ha hm).total (L σ) gamma0)/2 =
      μ * ∑ o : SourceId D n b, ∑ r, archGamma (fun σ => (L σ).c) (fun σ => (L σ).square)
        (activeBand a G s o r) := by
  simp only [recover_total,← mul_expect,expect_sum_comm,mul_div_assoc,sum_div]
  refine congrArg (μ * ·) (sum_congr rfl fun o _ => sum_congr rfl fun r _ => ?_)
  rw [Fintype.expect_eq_sum_div_card,archGamma,← div_mul_eq_div_div,mul_comm (2:ℝ)]

def mass (o : SourceId D n b) := ∑ e : options a o, (G.mother e.val).width
def strips (o : SourceId D n b) := ∑ e : options a o, (G.size e.val : ℝ)

theorem mass_width (u : Index a b) :
    (∑ k : Fin (G.size (portAt a u)), (table a G s ha hm).width ⟨u,k⟩) =
      μ * (G.mother (portAt a u)).width := by
  rw [← G.widths,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  change μ / (G.child (portAt a u) k).lo - μ / (G.child (portAt a u) k).hi =
    μ * (1 / (G.child (portAt a u) k).lo - 1 / (G.child (portAt a u) k).hi)
  ring

namespace Quote
variable {a G s} {R : D → Leaf K b} (U : Quote a G s R)

def residue := (Fintype.card G.Column:ℝ)^2 * U.δ / U.μ

def offset (Γ : ℝ) (o : SourceId D n b) :=
  Real.log (U.Y o.1 o.2.2) + (Γ + 1 - Real.eulerMascheroniConstant)/2 +
    (U.C/U.δ)^2/U.Y o.1 o.2.2^2

theorem piece_sum (Γ : ℝ) (u : Index a b) :
    (∑ k : Fin (G.size (portAt a u)), U.piece Γ ⟨u,k⟩) =
      U.μ * (G.size (portAt a u) * U.residue +
        (G.mother (portAt a u)).width * U.offset Γ (origin a u)) := by
  change (∑ k : Fin (G.size (portAt a u)), ((Fintype.card G.Column:ℝ)^2 * U.δ +
    (table a G s U.disjoint U.unit).width ⟨u,k⟩ * U.offset Γ (origin a u))) = _
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_mul,
    mass_width a G s U.disjoint U.unit,residue]
  field_simp [U.unit.ne']
  <;> ring

theorem all_pieces (Γ : ℝ) :
    (∑ i, U.piece Γ i) = U.μ * ∑ o : SourceId D n b,
      (strips a G o * U.residue + mass a G o * U.offset Γ o) := by
  rw [Fintype.sum_sigma,sum_index a,mul_sum]
  refine sum_congr rfl fun o _ => ?_
  rw [strips,mass,sum_mul,sum_mul,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  exact (U.piece_sum Γ (pin a o e)).trans (by rw [port_pin,place_pin])

def total (L : (K →+* ℂ) → Signed.Split Gal(K/ℚ)) :=
  ∑ o : SourceId D n b, ((∑ r, archGamma (fun σ => (L σ).c) (fun σ => (L σ).square)
    (activeBand a G s o r)) + (strips a G o * U.residue + mass a G o * U.offset gamma0 o))

theorem price_eq (L : (K →+* ℂ) → Signed.Split Gal(K/ℚ)) (ω : ℝ) :
    U.price L gamma0 ω = ω * U.total L := by
  rw [price,sheet,recover_arch a G s U.disjoint U.unit,U.all_pieces,← mul_add,
    ← mul_assoc,div_mul_cancel₀ _ U.unit.ne',total]
  simp only [sum_add_distrib]

end Quote
end Goldbach.Arithmetic.Terminal.Chorus
end

/-!
# 由信号的总体平方平均选取各坐标尺度

若 B 是输入的均方根上界，d 是直径与最小间隔之比，对平方均值
x 取 Y²=x+dB。这样可以用同一条对数切线处理所有坐标，
迹项的增量也只收 d/B。
-/

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Chorus
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus NumberField Finset Fan EqualEdge Batch
open Signed Goldbach.Cubic.Period.Arch
open Real (log exp sqrt eulerMascheroniConstant)
open scoped Classical BigOperators

namespace Cushion
variable {x d B : ℝ}

def radius (x d B : ℝ) := sqrt (x+d*B)

theorem positive (hx : 0 ≤ x) (hd : 0 < d) (hb : 0 < B) :
    0 < radius x d B := Real.sqrt_pos.mpr (by positivity)

theorem square (hx : 0 ≤ x) (hd : 0 < d) (hb : 0 < B) :
    radius x d B ^ 2 = x+d*B := Real.sq_sqrt (by positivity)

theorem covers (hx : 0 ≤ x) (hd : 0 < d) (hb : 0 < B) :
    x ≤ radius x d B ^ 2 := by
  rw [square hx hd hb]
  exact le_add_of_nonneg_right (by positivity)

theorem tangent {y : ℝ} (hy : 0 < y) (hb : 0 < B) :
    log y ≤ log B + (y^2 / B^2 - 1)/2 := by
  have h := Real.log_le_sub_one_of_pos (div_pos (pow_pos hy 2) (pow_pos hb 2))
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

theorem small (hx : 0 ≤ x) (hd : 0 < d) (hb : 0 < B) :
    d^2 / radius x d B ^ 2 ≤ d / B := by
  rw [square hx hd hb,div_le_div_iff₀ (by positivity) hb]
  linarith only [mul_nonneg hd.le hx]

theorem price (hx : 0 ≤ x) (hd : 0 < d) (hb : 0 < B) :
    log (radius x d B) + d^2 / radius x d B ^ 2 ≤
      log B + 3*d/(2*B) + (x / B^2 - 1)/2 := by
  have h := tangent (positive hx hd hb) hb
  rw [square hx hd hb] at h
  refine (add_le_add h (small hx hd hb)).trans_eq ?_
  field_simp
  <;> ring

theorem sum_price {b : ℕ} (f : Fin b → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hd : 0 < d) (hb : 0 < B) (hav : 𝔼 i, f i ≤ B^2) :
    (∑ i, (log (radius (f i) d B) + d^2 / radius (f i) d B ^ 2)) ≤
      b * (log B + 3*d/(2*B)) := by
  have hh : (∑ i, f i) ≤ (b:ℝ) * B^2 := by
    rw [← Fintype.card_mul_expect,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left hav (Nat.cast_nonneg _)
  refine (sum_le_sum (s := univ) fun i _ => price (hf i) hd hb).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply add_le_of_nonpos_right
  rw [← sum_div,sum_sub_distrib,← sum_div,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
    ((div_le_iff₀ (by positivity)).mpr hh)) (by norm_num)

variable {K : Type} [Field K] [NumberField K] {b : ℕ} (R : Leaf K b)

def scale (e : ℝ) := exp (Pack.baseband R e)

theorem scale_pos (e : ℝ) : 0 < scale R e := Real.exp_pos _

theorem nonneg (i : Fin b) : 0 ≤ average R i := by
  unfold average
  positivity

theorem mean {e : ℝ} (hs : R.Shaped e) :
    𝔼 i, average R i ≤ scale R e ^ 2 := by
  have h : log (1 + 𝔼 i, average R i) / 2 ≤ Pack.baseband R e := hs
  have hp : 0 < 1 + 𝔼 i, average R i := by unfold average; positivity
  rw [div_le_iff₀' two_pos,Real.log_le_iff_le_exp hp,two_mul,Real.exp_add,← pow_two] at h
  unfold scale
  linarith only [h]

def limit (e : ℝ) :=
  R.width + OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + e

theorem log_scale (e : ℝ) :
    log (scale R e) + (gamma0+1-eulerMascheroniConstant)/2 = limit R e := by
  rw [scale,Real.log_exp,Pack.baseband,limit,gamma0,
    Real.log_mul (by positivity) (by positivity),Real.log_exp]
  ring

end Cushion
end Goldbach.Arithmetic.Terminal.Chorus
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Chorus
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus NumberField Finset Fan EqualEdge Batch
open Signed Goldbach.Cubic.Period.Arch
open Real (log exp sqrt eulerMascheroniConstant)
open scoped Classical BigOperators

variable {K D E : Type} [Field K] [NumberField K] [Fintype D] [Fintype E]
  {b n : ℕ} {h : ℝ} {Z : E → Band}
  (a : D → Path n → E → ℕ) (G : Grid h Z)
  (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))

def leafBand (i : D) (j : Path n) (r : Bool) (v : active (a i) j) := G.layer s r v.val

structure Rates where
  μ : ℝ
  unit : 0 < μ
  δ : ℝ
  small : 0 < δ
  C : ℝ
  bound : δ ≤ C
  high : ∀ i : E, 2 * (μ / (G.mother i).lo) + Fintype.card G.Column * δ ≤ C
  split : ∀ i j r, DisjointTags (leafBand a G s i j r)

def pieces (i : D) (j : Path n) := ∑ v : active (a i) j, (G.size v.val:ℝ)

def weightAt (i : D) (j : Path n) := ∑ v : active (a i) j, (G.mother v.val).width

theorem weight_nonneg (i : D) (j : Path n) : 0 ≤ weightAt a G i j :=
  sum_nonneg fun _ _ => (Band.width_pos _).le

namespace Rates
variable {a G s} (W : Rates a G s)

def coeff := W.C/W.δ
def rate := (Fintype.card G.Column:ℝ)^2 * W.δ / W.μ

theorem coeff_pos : 0 < W.coeff := div_pos (W.small.trans_le W.bound) W.small

include W in
theorem distinct : Distinct a G s b := by
  rintro ⟨i,j,v,k⟩ ⟨i',j',v',k'⟩ h hn he
  change (i,j,k) = (i',j',k') at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  intro r
  exact W.split _ _ r v v' (fun h => hn (by rw [h])) he

include W in
theorem square (i : D) (j : Path n) :
    (∑ r, sqMass (leafBand a G s i j r)) = weightAt a G i j := by
  calc
    _ = ∑ r, ∑ v : active (a i) j, (1/(G.layer s r v.val).lo - 1/(G.layer s r v.val).hi) := by
      refine sum_congr rfl fun r _ => ?_
      rw [sqMass_eq (W.split i j r)]
      simp only [leafBand,Grid.layer,one_pow,one_mul]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun v _ => G.width_sum s v.val

variable (R : D → Leaf K b) (e : D → ℝ)

def quote : Quote a G s R where
  disjoint := W.distinct
  μ := W.μ
  unit := W.unit
  δ := W.δ
  δpos := W.small
  C := W.C
  bound := W.bound
  high := W.high
  Y i j := Cushion.radius (average (R i) j) W.coeff (Cushion.scale (R i) (e i))
  pos i j := Cushion.positive (Cushion.nonneg _ _) W.coeff_pos (Cushion.scale_pos _ _)
  average_le i j := Cushion.covers (Cushion.nonneg _ _) W.coeff_pos (Cushion.scale_pos _ _)

def excess (i : D) := 3*W.coeff / (2*Cushion.scale (R i) (e i))

theorem excess_pos (i : D) : 0 < W.excess R e i :=
  div_pos (mul_pos (by norm_num) W.coeff_pos)
    (mul_pos two_pos (Cushion.scale_pos _ _))

theorem offset_sum (hs : ∀ i, (R i).Shaped (e i)) (i : D) (j : Path n) :
    (∑ l, (W.quote R e).offset gamma0 (i,j,l)) ≤
      b * (Cushion.limit (R i) (e i) + W.excess R e i) := by
  let f := average (R i)
  let Y (l : Fin b) := Cushion.radius (f l) W.coeff (Cushion.scale (R i) (e i))
  let c := (gamma0+1-eulerMascheroniConstant)/2
  calc
    _ = ∑ l : Fin b, ((log (Y l) + W.coeff^2/Y l^2) + c) := by
      refine sum_congr rfl fun l _ => ?_
      change log (Y l) + c + W.coeff^2/Y l^2 = _
      ring
    _ ≤ b * (log (Cushion.scale (R i) (e i)) + W.excess R e i) + b*c := by
      rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact add_le_add (Cushion.sum_price f (Cushion.nonneg _) W.coeff_pos
        (Cushion.scale_pos _ _) (Cushion.mean _ (hs i))) le_rfl
    _ = _ := by
      rw [← Cushion.log_scale]
      unfold c
      ring

variable (L : (K →+* ℂ) → Signed.Split Gal(K/ℚ))

def archAt (i : D) (j : Path n) :=
  ∑ r, archGamma (fun σ => (L σ).c) (fun σ => (L σ).square) (leafBand a G s i j r)

def bill (i : D) (j : Path n) :=
  archAt (a := a) (G := G) (s := s) L i j + (pieces a G i j * W.rate +
    weightAt a G i j * (Cushion.limit (R i) (e i) + W.excess R e i))

theorem bill_bound (hs : ∀ i, (R i).Shaped (e i)) :
    (W.quote R e).total L ≤ b * (∑ i, ∑ j, W.bill R e L i j) := by
  rw [Quote.total,Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun j _ => ?_
  change (∑ l : Fin b, (archAt (a := a) (G := G) (s := s) L i j + (pieces a G i j * W.rate +
    weightAt a G i j * (W.quote R e).offset gamma0 (i,j,l)))) ≤ _
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul,← mul_sum]
  have hw := mul_le_mul_of_nonneg_left (W.offset_sum R e hs i j) (weight_nonneg a G i j)
  unfold bill
  linarith only [hw]

end Rates
end Goldbach.Arithmetic.Terminal.Chorus
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Chorus
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus NumberField Finset Board Fan EqualEdge Batch
open Goldbach.Cubic.Period.Arch
open scoped Classical BigOperators

variable {K D E : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype D] [Fintype E] {b n : ℕ} {h : ℝ} {Z : E → Band}
  {G : Grid h Z} {s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)}
  (g : (K →+* ℂ) → Gal(K/ℚ)) (hg : ∀ σ, g σ * g σ = 1)
  (hc : ∀ σ, ComplexEmbedding.IsConj σ (g σ))

def signAt (σ : K →+* ℂ) : Signed.Split Gal(K/ℚ) :=
  Signed.Split.make (g σ) (hg σ) ((ComplexEmbedding.isConj_ne_one_iff (hc σ)).mpr
    (IsTotallyComplex.complexEmbedding_not_isReal σ))

theorem disc :
    OAI.NumberTheory.ABC.logRootDiscriminant K =
      Real.log (discr K).natAbs / (Module.finrank ℚ K:ℝ) := by
  rw [OAI.NumberTheory.ABC.logRootDiscriminant,Nat.cast_natAbs,Int.cast_abs]

variable (r : Gal(K/ℚ) ≃ (K →+* ℂ))

theorem relabel {ι : Type} [Fintype ι] (u : ι → Goldbach.Cubic.Period.Band Gal(K/ℚ)) :
    archGamma (fun i => g (r i)) (fun i => hg (r i)) u = archGamma g hg u := by
  unfold archGamma
  rw [Fintype.card_congr r]
  exact congrArg (fun z : ℝ => z / (2 * Fintype.card (K →+* ℂ) : ℝ))
    (r.sum_comp fun i => (arch (g i) (hg i) gamma0).onBands u)

namespace Rates
variable {a : D → Path n → E → ℕ} (W : Rates a G s)
  (R : D → Leaf K b) (e : D → ℝ)

def ticket (i : D) (j : Path n) :=
  (∑ l, contribution (fun t => g (r t)) (fun t => hg (r t))
    (Real.log (discr K).natAbs / (Module.finrank ℚ K:ℝ)) (leafBand a G s i j l)) +
    weightAt a G i j * ((R i).width + e i) +
    (pieces a G i j * W.rate + weightAt a G i j * W.excess R e i)

theorem ticket_eq (i : D) (j : Path n) :
    W.ticket g hg r R e i j = W.bill R e (signAt g hg hc) i j := by
  simp only [ticket,contribution,relabel g hg r,sum_add_distrib,← sum_div,← mul_sum,W.square i j,← disc]
  unfold bill archAt Cushion.limit
  change _ = (∑ l, archGamma g hg (leafBand a G s i j l)) + _
  ring

theorem price_bound (hs : ∀ i, (R i).Shaped (e i)) {ω : ℝ} (hω : 0 ≤ ω) :
    (W.quote R e).price (signAt g hg hc) gamma0 ω ≤
      ω * (b * (∑ i, ∑ j, W.ticket g hg r R e i j)) := by
  rw [Quote.price_eq]
  apply mul_le_mul_of_nonneg_left _ hω
  simp_rw [W.ticket_eq g hg hc r R e]
  exact W.bill_bound R e _ hs

end Rates

variable {B J : Type} [Fintype B] [Fintype J] [DecidableEq J]
  {η κ : ℝ} {I : Sector}
  (M : Mixer B) (c : J → ℕ) (P : ℕ) [NeZero P] (t : ℝ) (y : (J → Row B) → ℝ)
  {a : (J → Row B) → Path n → E → ℕ} (W : Rates a G s)
  (R : (J → Row B) → Leaf K b) (e : (J → Row B) → ℝ)
  (H : ℝ) (V : Finset (FinPlace K)) (hk : 0 < κ)
  (T : Glass.Realization K)
  (d : (J → Row B) → ℕ → Stage K b)
  {X : Type} [Finite X] (β : Module.Basis X ℤ (𝓞 K))
  (u : (J → Row B) → ℕ → Fin b → ℝ) (ℓ : ℝ)
  (tr : (J → Row B) → Tree η n I)

set_option maxHeartbeats 2000000 in
include hc hk in
theorem payment [Profiles] (he : 0 < η) (hs : ∀ i, (R i).Shaped (e i)) :
    let F := fun i => Fan.assemble (R i) (d i) β (u i) H ℓ s G.mother (tr i) (a i)
    due V T.actual κ (finish M c F P t y) ≤
      κ * (η^2/100 * (b * (∑ i, ∑ j, W.ticket g hg r R e i j))) := by
  intro F
  have hf := finish_bound M c P t y a G s H V hk T (signAt g hg hc) hc
    (W.quote R e) d β u ℓ tr he
  exact hf.trans (mul_le_mul_of_nonneg_left
    (W.price_bound g hg hc r R e hs (by positivity)) hk.le)

end Goldbach.Arithmetic.Terminal.Chorus
end
end FileGBPayment

section FileGBEndpoint
/-!
# 无穷处端点形式的显式连续性界

紧区间上的端点移动至多 t² 时，允许端点差为零。
对 x log x 先控制有序差，再用于取小、加法、绝对差和矩形差。
-/

noncomputable section
namespace Goldbach.Arithmetic.Endpoint
open Goldbach.Arithmetic.Mesh (ent)
open Goldbach.Cubic.Period.Arch
open Real (log)
open Finset
open scoped Classical BigOperators

variable {x y u v L t : ℝ}

theorem correction (hy : 0 ≤ y) (he : y ≤ x) :
    0 ≤ y*(log x-log y) ∧ y*(log x-log y) ≤ x-y := by
  rcases hy.eq_or_lt with rfl|hp
  · simpa using he
  have hx := hp.trans_le he
  refine ⟨mul_nonneg hy (sub_nonneg.mpr (Real.log_le_log hp he)),?_⟩
  rw [← Real.log_div hx.ne' hp.ne']
  refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hp)) hy).trans_eq ?_
  rw [mul_sub,mul_div_cancel₀ _ hp.ne',mul_one]

theorem log_loss (ht : 0 < t) (hx : 0 < x) (hy : 0 ≤ y)
    (he : y ≤ x) (hs : x-y ≤ t^2) : -(2*t) ≤ (x-y)*log x := by
  have hd := sub_nonneg.mpr he
  have h₁ : (x-y) * (log t-log x) ≤ t := by
    rw [← Real.log_div ht.ne' hx.ne']
    refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ht hx)) hd).trans ?_
    refine (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hd).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hx]
    linarith only [mul_nonneg ht.le hy]
  have h₂ : (x-y) * (-log t) ≤ t := by
    rw [← Real.log_inv]
    refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr ht)) hd).trans ?_
    refine (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hd).trans ?_
    rw [← div_eq_mul_inv,div_le_iff₀ ht,← pow_two]
    exact hs
  linarith only [h₁,h₂]

def err (L t : ℝ) := (L+2)*t

theorem err_nonneg (hL : 0 ≤ L) (ht : 0 ≤ t) : 0 ≤ err L t := by
  unfold err
  positivity

theorem ordered (ht : 0 < t) (ht' : t ≤ 1) (hy : 0 ≤ y) (he : y ≤ x) (hx : x ≤ L)
    (hs : x-y ≤ t^2) : |ent x-ent y| ≤ err L t := by
  have hL := hy.trans (he.trans hx)
  rcases (hy.trans he).eq_or_lt with hz|hp
  · have h₀ : y = x := le_antisymm he (hz ▸ hy)
    rw [h₀,sub_self,abs_zero]
    exact err_nonneg hL ht.le
  have h₁ := log_loss ht hp hy he hs
  have h₂ := correction hy he
  have h₃ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) (sub_nonneg.mpr he)
  have h₄ : (x-y)*x ≤ t*L :=
    mul_le_mul (hs.trans (by nlinarith only [ht,ht'])) hx hp.le ht.le
  rw [abs_le]
  unfold ent err
  constructor <;> linarith only [h₁,h₂.1,h₂.2,h₃,h₄,ht,mul_nonneg hL ht.le]

structure Near (L t x u : ℝ) : Prop where
  left : 0 ≤ x
  right : 0 ≤ u
  top : x ≤ L
  peak : u ≤ L
  gap : |x-u| ≤ t^2

namespace Near
variable (hx : Near L t x u) (hy : Near L t y v)

theorem reverse (h : Near L t x u) : Near L t u x :=
  ⟨h.right,h.left,h.peak,h.top,(abs_sub_comm u x).trans_le h.gap⟩

theorem entropy (h : Near L t x u) (ht : 0 < t) (ha : t ≤ 1) :
    |ent x-ent u| ≤ err L t := by
  rcases le_total u x with he|he
  · exact ordered ht ha h.right he h.top ((le_abs_self _).trans h.gap)
  rw [abs_sub_comm]
  exact ordered ht ha h.left he h.peak ((le_abs_self _).trans h.reverse.gap)

include hx in
theorem cap : 0 ≤ L := hx.left.trans hx.top

include hx in
theorem large : Near (2*L) (2*t) x u := by
  have he : L ≤ 2*L := by linarith [hx.cap]
  exact ⟨hx.left,hx.right,hx.top.trans he,hx.peak.trans he,
    hx.gap.trans (by nlinarith [sq_nonneg t])⟩

include hx hy
theorem smaller : Near L t (min x y) (min u v) :=
  ⟨le_min hx.left hy.left,le_min hx.right hy.right,
    (min_le_left _ _).trans hx.top,(min_le_left _ _).trans hx.peak,
    (abs_min_sub_min_le_max ..).trans (max_le hx.gap hy.gap)⟩

theorem plus : Near (2*L) (2*t) (x+y) (u+v) := by
  refine ⟨add_nonneg hx.left hy.left,add_nonneg hx.right hy.right,
    by linarith only [hx.top,hy.top],by linarith only [hx.peak,hy.peak],?_⟩
  have h₁ := abs_le.mp hx.gap
  have h₂ := abs_le.mp hy.gap
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,sq_nonneg t]

theorem distance : Near (2*L) (2*t) |x-y| |u-v| := by
  have h₁ := abs_le.mp hx.gap
  have h₂ := abs_le.mp hy.gap
  refine ⟨abs_nonneg _,abs_nonneg _,abs_le.mpr ?_,abs_le.mpr ?_,?_⟩
  · constructor <;> linarith only [hx.top,hy.top,hx.left,hy.left]
  · constructor <;> linarith only [hx.peak,hy.peak,hx.right,hy.right]
  refine (abs_abs_sub_abs_le _ _).trans (abs_le.mpr ?_)
  constructor <;> linarith only [h₁,h₂,sq_nonneg t]

end Near

def toll (Γ L t : ℝ) := 3*err (2*L) (2*t) + (1+|Γ|)*t^2

theorem toll_nonneg (Γ : ℝ) (hL : 0 ≤ L) (ht : 0 ≤ t) : 0 ≤ toll Γ L t := by
  unfold toll err
  positivity

theorem same_cost (Γ : ℝ) (ht : 0 < t) (ha : 2*t ≤ 1) (hx : Near L t x u)
    (hy : Near L t y v) : |same Γ x y - same Γ u v| ≤ toll Γ L t := by
  have hp : 0 < 2*t := by positivity
  have a := abs_le.mp (hx.large.entropy hp ha)
  have b := abs_le.mp (hy.large.entropy hp ha)
  have c := abs_le.mp ((hx.smaller hy).large.entropy hp ha)
  have d := abs_le.mp ((hx.distance hy).entropy hp ha)
  have e : |Γ * (min x y - min u v)| ≤ |Γ| * t^2 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hx.smaller hy).gap (abs_nonneg _)
  have h₀ := err_nonneg (mul_nonneg two_pos.le hx.cap) hp.le
  unfold same toll
  rw [abs_le]
  constructor <;> linarith only [a,b,c,d,abs_le.mp e,h₀,sq_nonneg t]

theorem dual_cost (Γ : ℝ) (ht : 0 < t) (ha : 2*t ≤ 1) (hx : Near L t x u)
    (hy : Near L t y v) : |dual x y - dual u v| ≤ toll Γ L t := by
  have hp : 0 < 2*t := by positivity
  have a := abs_le.mp (hx.large.entropy hp ha)
  have b := abs_le.mp (hy.large.entropy hp ha)
  have c := abs_le.mp ((hx.plus hy).entropy hp ha)
  have h₀ := err_nonneg (mul_nonneg two_pos.le hx.cap) hp.le
  have h₁ : 0 ≤ (1+|Γ|)*t^2 := by positivity
  unfold dual toll
  rw [abs_le]
  constructor <;> linarith only [a,b,c,h₀,h₁]

end Goldbach.Arithmetic.Endpoint
end

noncomputable section
namespace Goldbach.Arithmetic.Endpoint
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Arch Finset
open scoped Classical BigOperators

variable {G I U : Type} {L t μ : ℝ} {x y u v : ℝ}
variable {a b d e : Cell G}

structure Close (L t : ℝ) (a b : Cell G) : Prop where
  tag : a.tag = b.tag
  left : a.amp = 1
  right : b.amp = 1
  low : Near L t a.lo b.lo
  high : Near L t a.hi b.hi

theorem total {α : Type} [Fintype α] {f g : α → ℝ} {c : ℝ}
    (h : ∀ i, |f i-g i| ≤ c) :
    |(∑ i, f i) - ∑ i, g i| ≤ Fintype.card α*c := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  exact (sum_le_sum (s := univ) fun i _ => h i).trans_eq (by simp)

theorem four {F : Form G} {B : ℝ}
    (h : ∀ (g j : G) {x y u v : ℝ}, Near L t x u → Near L t y v →
      |F.val g j x y - F.val g j u v| ≤ B)
    (h₁ : Close L t a b) (h₂ : Close L t d e) :
    |F.pair a d - F.pair b e| ≤ 4*B := by
  have h₃ := abs_le.mp (h b.tag e.tag h₁.low h₂.low)
  have h₄ := abs_le.mp (h b.tag e.tag h₁.low h₂.high)
  have h₅ := abs_le.mp (h b.tag e.tag h₁.high h₂.low)
  have h₆ := abs_le.mp (h b.tag e.tag h₁.high h₂.high)
  simp only [Form.pair,h₁.left,h₂.left,h₁.right,h₂.right,h₁.tag,h₂.tag,one_mul,rect]
  rw [abs_le]
  constructor <;> linarith only [h₃,h₄,h₅,h₆]

variable [Fintype I] {f g : I → Band G}

theorem family {F : Form G} {B : ℝ}
    (h : ∀ (g j : G) {x y u v : ℝ}, Near L t x u → Near L t y v →
      |F.val g j x y - F.val g j u v| ≤ B)
    (hm : 0 ≤ μ) (hf : ∀ i, Close L t ((cell (f i)).scale μ) (cell (g i))) :
    |μ*F.onBands f - F.onBands g| ≤ (Fintype.card I:ℝ)^2*(4*B) := by
  rw [Form.onBands,Form.onBands,← F.total_scale _ hm]
  rw [pow_two,mul_assoc]
  exact total fun i => total fun j => four h (hf i) (hf j)

theorem square_cost (g j : G) (hx : Near L t x u) (hy : Near L t y v) :
    |(square G).val g j x y - (square G).val g j u v| ≤ t^2 := by
  by_cases he : g = j
  · simpa only [square,if_pos he] using (hx.smaller hy).gap
  simp only [square,if_neg he,sub_zero,abs_zero]
  exact sq_nonneg _

theorem square_diff (hm : 0 ≤ μ)
    (hf : ∀ i, Close L t ((cell (f i)).scale μ) (cell (g i))) :
    |μ*sqMass f - sqMass g| ≤ (Fintype.card I:ℝ)^2*(4*t^2) :=
  family (F := square G) (fun g j => square_cost g j) hm hf

variable [Group G]

theorem arch_cost (c : G) (hc : c*c = 1) (Γ : ℝ) (ht : 0 < t) (ha : 2*t ≤ 1)
    (g j : G) (hx : Near L t x u) (hy : Near L t y v) :
    |(arch c hc Γ).val g j x y - (arch c hc Γ).val g j u v| ≤ toll Γ L t := by
  by_cases he : g = j
  · simp only [arch,if_pos he]
    exact same_cost Γ ht ha hx hy
  by_cases hj : g = c*j
  · simp only [arch,if_neg he,if_pos hj]
    exact dual_cost Γ ht ha hx hy
  simp only [arch,if_neg he,if_neg hj,sub_zero,abs_zero]
  exact toll_nonneg Γ hx.cap ht.le

variable [Fintype U] [Nonempty U] (c : U → G) (hc : ∀ i, c i*c i = 1)

theorem gamma_diff (hm : 0 ≤ μ) (ht : 0 < t) (ha : 2*t ≤ 1)
    (hf : ∀ i, Close L t ((cell (f i)).scale μ) (cell (g i))) :
    |μ*archGamma c hc f - archGamma c hc g| ≤
      (Fintype.card I:ℝ)^2*(2*toll gamma0 L t) := by
  have h (i : U) :=
    family (F := arch (c i) (hc i) gamma0) (B := toll gamma0 L t)
      (fun g j => arch_cost (c i) (hc i) gamma0 ht ha g j) hm hf
  have hn : 0 < (Fintype.card U:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [archGamma,archGamma,← mul_div_assoc,mul_sum,← sub_div,abs_div,abs_of_pos (by positivity :
    (0:ℝ) < 2*Fintype.card U),div_le_iff₀ (by positivity)]
  exact (total h).trans_eq (by ring)

def fee (L t D : ℝ) := 2*toll gamma0 L t + 2 * |D| * t^2

theorem fee_nonneg {D : ℝ} (hL : 0 ≤ L) (ht : 0 ≤ t) : 0 ≤ fee L t D := by
  exact add_nonneg (mul_nonneg two_pos.le (toll_nonneg _ hL ht)) (by positivity)

theorem contribution_diff (D : ℝ) (hm : 0 ≤ μ) (ht : 0 < t) (ha : 2*t ≤ 1)
    (hf : ∀ i, Close L t ((cell (f i)).scale μ) (cell (g i))) :
    |μ*contribution c hc D f - contribution c hc D g| ≤
      (Fintype.card I:ℝ)^2*fee L t D := by
  have h₁ := abs_le.mp (gamma_diff c hc hm ht ha hf)
  have h₂ := mul_le_mul_of_nonneg_left (square_diff hm hf) (abs_nonneg D)
  rw [← abs_mul] at h₂
  rw [contribution,contribution,fee,abs_le]
  constructor <;> linarith only [h₁,abs_le.mp h₂]

theorem fee_le {D : ℝ} (ht : 0 ≤ t) (ha : t ≤ 1) :
    fee L t D ≤ (24*(L+1) + 2*(1+|gamma0|+|D|))*t := by
  have hh : t^2 ≤ t := by nlinarith only [ht,ha]
  have h₀ : 0 ≤ 1+|gamma0|+|D| := by positivity
  unfold fee toll err
  linarith only [mul_le_mul_of_nonneg_left hh h₀]

end Goldbach.Arithmetic.Endpoint
end

/-!
# 实际窗口回到标称窗口的统一余项

两个矩阵组分别与单位振幅原带和退化为右端点的带比较。
所有端点先乘 κ/2ⁿ，误差估计只使用标称倒数坐标的上界。
-/

noncomputable section
namespace Goldbach.Arithmetic.Endpoint
open Real (log)
open scoped Classical BigOperators

variable {x y C h t μ : ℝ}

theorem log_shift (hx : 0 < x) (hy : 0 < y) :
    x-y ≤ x*(log x-log y) := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [Real.log_div hy.ne' hx.ne',mul_sub x (y/x),mul_div_cancel₀ _ hx.ne'] at h
  linarith only [h]

theorem log_near (hx : 0 < x) (hy : 0 < y) (hc : y ≤ C)
    (hh : 0 ≤ h) (ha : 6*h ≤ 1/2) (ht : 12*C*h ≤ t^2)
    (he : |log x-log y| ≤ 6*h) : Near (2*C) t x y := by
  have hp := hy.trans_le hc
  have hu := (log_shift hx hy).trans (mul_le_mul_of_nonneg_left (abs_le.mp he).2 hx.le)
  have hl := (log_shift hy hx).trans (mul_le_mul_of_nonneg_left
    (show log y-log x ≤ 6*h by linarith only [(abs_le.mp he).1]) hy.le)
  have hm : x ≤ 2*C := by linarith only [hu,hc,mul_le_mul_of_nonneg_left ha hx.le]
  have hn : y ≤ 2*C := by linarith only [hp,hc]
  refine ⟨hx.le,hy.le,hm,hn,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [ht,hl,mul_le_mul_of_nonneg_right hn hh]
  linarith only [ht,hu,mul_le_mul_of_nonneg_right hm hh]

theorem inverse_near (hm : 0 < μ) (hx : 0 < x) (hy : 0 < y) (hc : 1/y ≤ C)
    (hh : 0 ≤ h) (ha : 6*h ≤ 1/2) (ht : 12*C*h ≤ t^2)
    (he : |log μ + log y - log x| ≤ 6*h) :
    Near (2*C) t (1/x*μ) (1/y) := by
  refine log_near (by positivity) (by positivity) hc hh ha ht ?_
  rw [Real.log_mul (by positivity) hm.ne',one_div,one_div,Real.log_inv,Real.log_inv]
  convert he using 2
  <;> ring

end Goldbach.Arithmetic.Endpoint
end

noncomputable section
namespace Goldbach.Arithmetic.EqualEdge
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Sensor ProbeCalculus Cone WindowPrice Real Finset Fan
open Goldbach.Cubic.Period.Arch Endpoint
open scoped Classical BigOperators

variable {E K : Type} [Field K] [NumberField K] {η κ h C t : ℝ} {n : ℕ}
  (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
  {g : Stretch η} {hk : 0 < κ} (G : Grid h (windows s g n hk))

def model (r : Bool) (i : E) : Goldbach.Cubic.Period.Band Gal(K/ℚ) where
  tag := (s i).tag
  amp := 1
  lo := if r then (actualBand s i).hi else (actualBand s i).lo
  hi := (actualBand s i).hi
  pos := by split; exact (actualBand s i).hi_pos; exact (actualBand s i).pos
  ordered := by split; exact le_rfl; exact (actualBand s i).lt.le

structure Bounds (C t : ℝ) : Prop where
  small : 6*h ≤ 1/2
  drift : spreadAt η n ≤ h
  round : 12*C*h ≤ t^2
  pos : 0 < t
  max : 2*t ≤ 1
  cap : ∀ i, 1/(actualBand s i).lo ≤ C
  len : ∀ i, (s i).lo < (s i).hi → 8*h ≤ (actualBand s i).len
  tags : DisjointTags s
  step : 0 < h
  order : 0 ≤ C

namespace Bounds
variable {s G} (V : Bounds (η := η) (n := n) (h := h) s C t)

include V in
theorem left (G : Grid h (windows s g n hk)) (i : E) :
    Near (2*C) t (1/(G.mother i).lo*unitAt κ n) (1/(actualBand s i).lo) := by
  have hl := lower_shift s g hk G V.drift i
  exact inverse_near (unit_pos hk n) (G.mother i).pos (actualBand s i).pos
    (V.cap i) G.pos.le V.small V.round (abs_le.mpr (by constructor <;>
      linarith only [hl.1,hl.2,G.pos]))

include V in
theorem right (G : Grid h (windows s g n hk)) (i : E) :
    Near (2*C) t (1/(G.mother i).hi*unitAt κ n) (1/(actualBand s i).hi) := by
  have hu := upper_shift s g hk G V.drift i
  exact inverse_near (unit_pos hk n) (G.mother i).hi_pos (actualBand s i).hi_pos
    ((one_div_le_one_div_of_le (actualBand s i).pos (actualBand s i).lt.le).trans (V.cap i))
    G.pos.le V.small V.round (abs_le.mpr (by constructor <;> linarith only [hu.1,hu.2,G.pos]))

include V in
theorem middle (G : Grid h (windows s g n hk)) (i : E) (hi : (s i).lo < (s i).hi) :
    Near (2*C) t (1/G.knot i (G.hinge i)*unitAt κ n) (1/(actualBand s i).hi) := by
  have hu := upper_shift s g hk G V.drift i
  have hl : 6*h ≤ (windows s g n hk i).len := by
    rw [length_eq]
    linarith only [G.pos,V.len i hi,spread_pos g n]
  refine inverse_near (unit_pos hk n) (exp_pos _) (actualBand s i).hi_pos
    ((one_div_le_one_div_of_le (actualBand s i).pos (actualBand s i).lt.le).trans (V.cap i))
    G.pos.le V.small V.round ?_
  rw [G.cut_log i hl,abs_le]
  constructor <;> linarith only [hu.1,hu.2,G.pos]

include V in
theorem close (G : Grid h (windows s g n hk)) (i : E) (hi : (s i).lo < (s i).hi) (r : Bool) :
    Close (2*C) t ((cell (G.layer s r i)).scale (unitAt κ n)) (cell (model s r i)) := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · cases r
    · simpa only [cell,Cell.scale,Grid.layer,model,(G.meet i).1] using V.middle G i hi
    simpa only [cell,Cell.scale,Grid.layer,model,G.high,Grid.mother] using V.right G i
  cases r
  · simpa only [cell,Cell.scale,Grid.layer,model,G.low,Grid.mother,Bool.false_eq_true,if_false]
      using V.left G i
  simpa only [cell,Cell.scale,Grid.layer,model,(G.meet i).2,if_true] using V.middle G i hi

include V in
theorem top (G : Grid h (windows s g n hk)) (i : E) :
    unitAt κ n / (G.mother i).lo ≤ 2*C := by
  have ht := (V.left G i).top
  rw [one_div,mul_comm,← div_eq_mul_inv] at ht
  exact ht

include V in
theorem lengths (G : Grid h (windows s g n hk)) (i : E) :
    G.size i * h ≤ (actualBand s i).len + 5*h := by
  have he := (G.count i).2
  rw [length_eq] at he
  linarith only [V.drift,he]

end Bounds
end Goldbach.Arithmetic.EqualEdge
end

noncomputable section
namespace Goldbach.Arithmetic.EqualEdge
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Sensor ProbeCalculus Cone WindowPrice Real Finset Fan
open Goldbach.Cubic.Period.Arch Endpoint
open scoped Classical BigOperators

variable {E K I U : Type} [Field K] [NumberField K] [Fintype I] [Fintype U] [Nonempty U]
  {η κ h C t : ℝ} {n : ℕ}
  (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
  {g : Stretch η} {hk : 0 < κ}
  (c : U → Gal(K/ℚ)) (hc : ∀ i, c i*c i = 1)
  (f : I → E)

theorem point (F : Form Gal(K/ℚ)) :
    F.onBands (fun i => model s true (f i)) = 0 := by
  rw [Form.onBands,Form.total,Form.cross]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  simp only [Form.pair,cell,rect,model,if_true]
  ring

theorem point_zero (D : ℝ) :
    contribution c hc D (fun i => model s true (f i)) = 0 := by
  simp only [contribution,archGamma,sqMass,point s f,Finset.sum_const_zero,
    zero_div,mul_zero,add_zero]

namespace Bounds
variable {s} (V : Bounds (η := η) (n := n) (h := h) s C t)
  (G : Grid h (windows s g n hk))
  (ht : ∀ i, (s (f i)).lo < (s (f i)).hi)

include V ht in
theorem layer_cost (D : ℝ) (r : Bool) :
    |unitAt κ n * contribution c hc D (fun i => G.layer s r (f i)) -
      contribution c hc D (fun i => model s r (f i))| ≤
    (Fintype.card I:ℝ)^2 * Endpoint.fee (2*C) t D :=
  contribution_diff c hc D (unit_pos hk n).le V.pos V.max
    (fun i => V.close G (f i) (ht i) r)

include V ht in
theorem both_cost (D : ℝ) :
    |unitAt κ n * (∑ r, contribution c hc D (fun i => G.layer s r (f i))) -
      contribution c hc D (fun i => model s false (f i))| ≤
      2*(Fintype.card I:ℝ)^2 * Endpoint.fee (2*C) t D := by
  have h₁ := V.layer_cost c hc f G ht D true
  have h₂ := V.layer_cost c hc f G ht D false
  rw [point_zero,sub_zero] at h₁
  rw [Fintype.sum_bool,abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂]

include V in
theorem width (i : E) :
    |unitAt κ n * (G.mother i).width - (actualBand s i).width| ≤ 2*t^2 := by
  have hl := abs_le.mp (V.left G i).gap
  have hu := abs_le.mp (V.right G i).gap
  rw [Band.width,Band.width,abs_le]
  constructor <;> linarith only [hl,hu]

include V in
theorem width_all :
    |unitAt κ n * (∑ i, (G.mother (f i)).width) - ∑ i, (actualBand s (f i)).width| ≤
      (Fintype.card I:ℝ)*(2*t^2) := by
  rw [mul_sum]
  exact Endpoint.total fun i => V.width G (f i)

include V in
theorem weight (i : E) :
    unitAt κ n * (G.mother i).width ≤ 2*C := by
  rw [Band.width,mul_comm,sub_mul]
  refine (sub_le_self _ ?_).trans (V.left G i).top
  exact (V.right G i).left

include V in
theorem weight_all :
    unitAt κ n * (∑ i, (G.mother (f i)).width) ≤ (Fintype.card I:ℝ)*(2*C) := by
  rw [mul_sum]
  exact (sum_le_sum (s := univ) fun i _ => V.weight G (f i)).trans_eq (by simp)

variable [Fintype E]

def budget (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) :=
  ∑ i, ((actualBand s i).len + 5)

theorem budget_nonneg : 0 ≤ budget s :=
  sum_nonneg fun i _ => add_nonneg (actualBand s i).len_pos.le (by norm_num)

include V in
theorem count :
    (Fintype.card G.Column:ℝ)*h ≤ budget s := by
  simp only [Grid.Column,Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum,sum_mul]
  refine sum_le_sum fun i _ => (V.lengths G i).trans ?_
  linarith only [V.small]

theorem count_subset (hf : Function.Injective f) :
    ∑ i, (G.size (f i):ℝ) ≤ Fintype.card G.Column := by
  let F : (Σ i, Fin (G.size (f i))) → G.Column := fun i => ⟨f i.1,i.2⟩
  have hinj : Function.Injective F := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    have hij : f i = f j := congrArg Sigma.fst he
    obtain rfl := hf hij
    have hxy : x = y := eq_of_heq (Sigma.mk.inj he).2
    rw [hxy]
  have h := Fintype.card_le_of_injective F hinj
  rw [Fintype.card_sigma] at h
  simp only [Fintype.card_fin] at h
  exact_mod_cast h

end Bounds
end Goldbach.Arithmetic.EqualEdge
end
end FileGBEndpoint

section FileGBControl
/-!
# 共同深度的原带账单

总片数、迹、末段位移及信号宽度的误差分别保留。
同一份正式价格先作用于整个测试，最后才除以扇区质量及行数。
-/

noncomputable section
namespace Goldbach.Arithmetic.Glass
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice

def Realization.posted {K : Type} [Field K] [NumberField K] (T : Realization K) :
    PriceSystem K := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  exact T.actual

end Goldbach.Arithmetic.Glass
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Chorus
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus NumberField Finset Board Fan EqualEdge Batch
open Goldbach.Cubic.Period.Arch
open scoped Classical BigOperators

variable {K D E : Type} [Field K] [NumberField K] [Fintype D] [Fintype E]
  {b n : ℕ} {η κ h C t : ℝ} {g : Stretch η} {hk : 0 < κ}
  {s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)}
  {a : D → Path n → E → ℕ}

def Live (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (a : D → Path n → E → ℕ) :=
  ∀ i j k, 0 < a i j k → (s k).lo < (s k).hi

theorem Live.member (ha : Live s a) (i : D) (j : Path n) (k : active (a i) j) :
    (s k.val).lo < (s k.val).hi := ha i j k.val (mem_filter.mp k.property).2

theorem live_at (a : D → Path n → E → ℕ) : Live s (fun i j => Fan.live s (a i j)) := by
  intro i j k he
  by_contra hn
  simp [Fan.live,hn] at he

def ceiling (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (C : ℝ) :=
  4*C + Bounds.budget s + 1

variable (G : Grid h (windows s g n hk)) (V : Bounds (η := η) (n := n) (h := h) s C t)
  (ha : Live s a)

include V in
theorem ceiling_le (i : E) :
    2*(unitAt κ n / (G.mother i).lo) + Fintype.card G.Column*h^5 ≤ ceiling s C := by
  have hh : h ≤ 1 := by linarith [V.small]
  have hl : h^5 ≤ h := pow_le_of_le_one G.pos.le hh (by decide)
  have hj := (mul_le_mul_of_nonneg_left hl
    (Nat.cast_nonneg (Fintype.card G.Column) : (0:ℝ) ≤ _)).trans (V.count G)
  unfold ceiling
  linarith only [hj,V.top G i]

def rates : Rates a G s where
  μ := unitAt κ n
  unit := unit_pos hk n
  δ := h^5
  small := pow_pos G.pos _
  C := ceiling s C
  bound := by
    have hl := pow_le_one₀ (n := 5) G.pos.le (show h ≤ 1 by linarith [V.small])
    unfold ceiling
    linarith only [hl,V.order,Bounds.budget_nonneg (s := s)]
  high := ceiling_le G V
  split i j r := both_layers s g hk G (fun k : active (a i) j => k.val) Subtype.val_injective
    V.tags V.drift (ha.member i j) V.len r

include V in
theorem piece_charge (i : D) (j : Path n) :
    unitAt κ n * (pieces a G i j * (rates G V ha).rate) ≤ Bounds.budget s ^ 3 * h^2 := by
  let N := (Fintype.card G.Column:ℝ)
  have hp : pieces a G i j ≤ N :=
    Bounds.count_subset (fun k : active (a i) j => k.val) G Subtype.val_injective
  have h₀ : 0 ≤ N := Nat.cast_nonneg _
  have hh := G.pos
  change unitAt κ n * (pieces a G i j * (N^2*h^5 / unitAt κ n)) ≤ _
  calc
    _ = pieces a G i j * (N^2*h^5) := by
      rw [mul_left_comm,mul_div_cancel₀ _ (unit_pos hk n).ne']
    _ ≤ N * (N^2*h^5) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = (N*h)^3*h^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (V.count G) 3) (sq_nonneg _)

theorem act_count (a : D → Path n → E → ℕ) (i : D) (j : Path n) :
    (Fintype.card (active (a i) j) : ℝ) ≤ Fintype.card E :=
  Nat.cast_le.mpr (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)

include V in
theorem nominal_width (a : D → Path n → E → ℕ) (i : D) (j : Path n) (w : ℝ) :
    unitAt κ n * (weightAt a G i j * w) ≤
      (∑ k : active (a i) j, (actualBand s k.val).width) * w +
      Fintype.card E * (2*t^2) * |w| := by
  let f := fun k : active (a i) j => k.val
  have hd := (V.width_all f G).trans (mul_le_mul_of_nonneg_right
    (act_count a i j) (by positivity))
  have hu := mul_le_mul_of_nonneg_right hd (abs_nonneg w)
  rw [← abs_mul] at hu
  have hv := (le_abs_self _).trans hu
  unfold weightAt
  unfold f at hv
  linarith only [hv]

include V in
theorem trace_charge (R : D → Leaf K b) (e : D → ℝ) (i : D) (j : Path n) :
    unitAt κ n * (weightAt a G i j * (rates G V ha).excess R e i) ≤
      Fintype.card E * (2*C) * (3*(ceiling s C/h^5)/(2*Cushion.scale (R i) (e i))) := by
  rw [← mul_assoc]
  have hv : unitAt κ n * weightAt a G i j ≤ Fintype.card E * (2*C) :=
    (V.weight_all (fun k : active (a i) j => k.val) G).trans
      (mul_le_mul_of_nonneg_right (act_count a i j) (mul_nonneg two_pos.le V.order))
  exact mul_le_mul_of_nonneg_right hv ((rates G V ha).excess_pos R e i).le

end Goldbach.Arithmetic.Terminal.Chorus
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Chorus
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus NumberField Finset Board Fan EqualEdge Batch
open Goldbach.Cubic.Period.Arch
open scoped Classical BigOperators

variable {K D E : Type} [Field K] [NumberField K] [Fintype D] [Fintype E]
  [IsGalois ℚ K] [IsTotallyComplex K] {b n : ℕ} {η κ h C t : ℝ}
  {g : Stretch η} {hk : 0 < κ}
  {s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)}
  {a : D → Path n → E → ℕ}
  (G : Grid h (windows s g n hk)) (V : Bounds (η := η) (n := n) (h := h) s C t)
  (ha : Live s a)

def discriminant (K : Type) [Field K] [NumberField K] :=
  Real.log (discr K).natAbs / (Module.finrank ℚ K:ℝ)

def remainder (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (C h t : ℝ)
    (R : Leaf K b) (e : ℝ) :=
  2*(Fintype.card E:ℝ)^2 * Endpoint.fee (2*C) t (discriminant K) +
  Fintype.card E * (2*t^2) * |R.width + e| +
  Bounds.budget s ^ 3 * h^2 +
  Fintype.card E * (2*C) * (3*(ceiling s C/h^5)/(2*Cushion.scale R e))

variable (c : (K →+* ℂ) → Gal(K/ℚ)) (hc : ∀ i, c i*c i = 1)
  (r : Gal(K/ℚ) ≃ (K →+* ℂ)) (R : D → Leaf K b) (e : D → ℝ)

def original (a : D → Path n → E → ℕ) (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
    (i : D) (j : Path n) :=
  contribution (fun σ => c (r σ)) (fun σ => hc (r σ)) (discriminant K)
    (fun k : active (a i) j => model s false k.val) +
  (∑ k : active (a i) j, (actualBand s k.val).width) * ((R i).width + e i)

include V ha in
theorem arch_charge (i : D) (j : Path n) :
    unitAt κ n * (∑ l, contribution (fun σ => c (r σ)) (fun σ => hc (r σ))
      (discriminant K) (leafBand a G s i j l)) ≤
      contribution (fun σ => c (r σ)) (fun σ => hc (r σ)) (discriminant K)
        (fun k : active (a i) j => model s false k.val) +
      2*(Fintype.card E:ℝ)^2 * Endpoint.fee (2*C) t (discriminant K) := by
  have hd := V.both_cost (fun σ => c (r σ)) (fun σ => hc (r σ))
    (fun k : active (a i) j => k.val) G (ha.member i j) (discriminant K)
  have hc' := pow_le_pow_left₀ (Nat.cast_nonneg _) (act_count a i j) 2
  have he := Endpoint.fee_nonneg (D := discriminant K) (mul_nonneg two_pos.le V.order) V.pos.le
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc' two_pos.le) he
  rw [add_comm,← sub_le_iff_le_add]
  exact ((le_abs_self _).trans hd).trans hh

set_option maxHeartbeats 900000 in
theorem amount (i : D) (j : Path n) :
    unitAt κ n * (rates G V ha).ticket c hc r R e i j ≤
      original c hc r R e a s i j + remainder s C h t (R i) (e i) := by
  have hp := piece_charge G V ha i j
  have hw := nominal_width G V a i j ((R i).width + e i)
  have ht := trace_charge G V ha R e i j
  have hq := arch_charge G V ha c hc r i j
  rw [Rates.ticket,original,remainder]
  unfold discriminant at hq ⊢
  linarith only [hp,hw,ht,hq]

def page_cost (a : D → Path n → E → ℕ) (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
    (C h t : ℝ) (i : D) :=
  (∑ j, original c hc r R e a s i j) + 2^n * remainder s C h t (R i) (e i)

theorem page_bound (i : D) :
    unitAt κ n * (∑ j, (rates G V ha).ticket c hc r R e i j) ≤
      page_cost c hc r R e a s C h t i := by
  rw [mul_sum]
  refine (sum_le_sum (s := univ) fun j _ => amount G V ha c hc r R e i j).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_univ,Fan.cardinal,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,page_cost]

theorem total_bound :
    κ * (∑ i, ∑ j, (rates G V ha).ticket c hc r R e i j) ≤
      (Fintype.card D:ℝ) * (2^n * 𝔼 i, page_cost c hc r R e a s C h t i) := by
  rw [mul_left_comm (Fintype.card D:ℝ),Fintype.card_mul_expect]
  have hs := mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun i _ => page_bound G V ha c hc r R e i)
    (show (0:ℝ) ≤ 2^n by positivity)
  rw [← mul_sum,← mul_assoc,unitAt,mul_div_cancel₀ _ (pow_pos two_pos n).ne'] at hs
  exact hs

end Goldbach.Arithmetic.Terminal.Chorus
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Chorus
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus NumberField Finset Board Fan EqualEdge Batch
open Goldbach.Cubic.Period.Arch
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype E]
  {b n : ℕ} {η κ h C t : ℝ} {g : Stretch η} {hk : 0 < κ}
  {s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)} {I : Sector}
  (M : Mixer B) (c : J → ℕ) (P : ℕ) [NeZero P] (p : ℝ) (y : (J → Row B) → ℝ)
  (V : Finset (FinPlace K))

theorem due_normalized (F : (J → Row B) → Pack K b I) (Ξ : PriceSystem K)
    (hk : 0 < κ) (hb : ∀ i, (F i).base.Taps) (x : (J → Row B) → ℝ) :
    (∑ v ∈ V, v.place.weight * (normalized M c F P p y Ξ.C x -
        normalized M c F P p y (Ξ.W v κ) x)) =
      due V Ξ κ (finish M c F P p y) / volume I b (J → Row B) := by
  rw [due,sum_div]
  refine sum_congr rfl fun v _ => ?_
  have he : (∑ i, (Ξ.W v κ).cost (F i).base) = ∑ i, Ξ.C.cost (F i).base :=
    sum_congr rfl fun i _ => Ξ.taps v hk (hb i)
  rw [normalized,normalized,premium,premium,he,sub_sub_sub_cancel_right,← sub_div,
    sub_sub_sub_cancel_right,mul_div_assoc]

variable [IsGalois ℚ K] [IsTotallyComplex K]
  (T : Glass.Realization K)
  (χ : (K →+* ℂ) → Gal(K/ℚ)) (hχ : ∀ i, χ i*χ i = 1)
  (hconj : ∀ i, ComplexEmbedding.IsConj i (χ i))
  (r : Gal(K/ℚ) ≃ (K →+* ℂ))
  (R : (J → Row B) → Leaf K b) (e : (J → Row B) → ℝ)
  (d : (J → Row B) → ℕ → Stage K b)
  (β : Module.Basis (K →+* ℂ) ℤ (𝓞 K))
  (C₀ ℓ H : ℝ) (tr : (J → Row B) → Tree η n I)
  (a : (J → Row B) → Path n → E → ℕ)
  (G : Grid h (windows s g n hk)) (Z : Bounds (η := η) (n := n) (h := h) s C t)

set_option maxHeartbeats 2300000 in
include hconj Z in
theorem finish_cost (ha : Live s a) (hs : ∀ i, (R i).Shaped (e i)) :
    let F := prepared s R d β C₀ ℓ H tr a G.mother
    due V T.posted κ (finish M c F P p y) ≤ volume I b (J → Row B) *
      (2^n * 𝔼 i, page_cost χ hχ r R e a s C h t i) := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  intro F
  have hp := payment χ hχ hconj r M c P p y (rates G Z ha) R e H V hk T d β
    (fun i => Goldbach.Arithmetic.radius (R i) C₀ ℓ) ℓ tr g.pos hs
  have hu := total_bound G Z ha χ hχ r R e
  refine hp.trans ?_
  have he := (tr (fun _ => Sum.inl M.root)).mass
  rw [volume,he]
  have hw := mul_le_mul_of_nonneg_left hu (show 0 ≤ η^2/100 * b by positivity)
  linarith only [hw]

set_option maxHeartbeats 2300000 in
include hconj Z in
theorem color_bound (hb : 0 < b) (ha : Live s a) (hs : ∀ i, (R i).Shaped (e i)) :
    let f := color s β C₀ ℓ H P p M c R d tr a y
    (∑ v ∈ V, v.place.weight * (f T.posted.C G.mother - f (T.posted.W v κ) G.mother)) ≤
       2^n * 𝔼 i, page_cost χ hχ r R e a s C h t i := by
  let _ : Nonempty B := ⟨M.root⟩
  let F := prepared s R d β C₀ ℓ H tr a G.mother
  have hF (i) : (F i).base.Taps :=
    (Fan.trace (R i) (d i) β (Goldbach.Arithmetic.radius (R i) C₀ ℓ)
      H ℓ s G.mother (tr i) (a i)).1
  have hm : 0 < volume I b (J → Row B) :=
    mul_pos (mul_pos I.mass_pos (Nat.cast_pos.mpr hb)) (Nat.cast_pos.mpr Fintype.card_pos)
  dsimp only [color]
  rw [due_normalized M c P p y V F T.posted hk hF,div_le_iff₀' hm]
  exact finish_cost M c P p y V T χ hχ hconj r R e d β C₀ ℓ H tr a G Z ha hs

end Goldbach.Arithmetic.Terminal.Chorus
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Inputs
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open WindowPrice Cone ProbeCalculus NumberField Finset Board Mixer Fan Batch EqualEdge Chorus
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype E]
  {n k l j : ℕ} {C ℓ η W z ρ L t : ℝ}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (A : Inputs u q J n k C ℓ η W z)
  (M : Mixer B) (m : J → Bool) (Y : Schedule.Layout M ρ l j (M.notch u q))
  (T : Glass.Realization K) (P : ℕ) [NeZero P] (H h d : ℝ)

def local_value (v : FinPlace K) :=
  color A.V A.β C ℓ H P h M A.c A.R A.S A.T A.activeAt
    (height (board M u q m Y) d) (T.posted.W v A.κ) A.grid.mother

variable (V : Finset (FinPlace K))
  (χ : (K →+* ℂ) → Gal(K/ℚ)) (hχ : ∀ σ, χ σ*χ σ = 1)
  (hconj : ∀ σ, ComplexEmbedding.IsConj σ (χ σ))
  (r : Gal(K/ℚ) ≃ (K →+* ℂ)) (e : (J → Row B) → ℝ)

def original_cost :=
  2^n * 𝔼 i, ∑ j, Chorus.original χ hχ r A.R e A.activeAt A.V i j

def cost_error (L t : ℝ) :=
  (2:ℝ)^n * 𝔼 i, (2:ℝ)^n * remainder A.V L A.step t (A.R i) (e i)

def tally (Φ : (J → Row B) → ℝ) (Ξ : TestPrice K) :=
  color A.V A.β C ℓ H P h M A.c A.R A.S A.T A.activeAt Φ Ξ A.grid.mother

set_option maxHeartbeats 2300000 in
include hconj in
theorem joint_at (Φ : (J → Row B) → ℝ) (Z : EqualEdge.Bounds (η := η) (n := n) (h := A.step) A.V L t)
    (hs : ∀ i, (A.R i).Shaped (e i)) :
    (∑ v ∈ V, v.place.weight * (A.tally M P H h Φ T.posted.C -
      A.tally M P H h Φ (T.posted.W v A.κ))) ≤
    A.original_cost χ hχ r e + A.cost_error e L t := by
  have ha : Live A.V A.activeAt := live_at A.a
  have hp := color_bound M A.c P h Φ V T
    χ hχ hconj r A.R e A.S A.β C ℓ H A.T A.activeAt A.grid Z A.hb ha hs
  refine hp.trans_eq ?_
  simp only [page_cost,expect_add_distrib,mul_add,original_cost,cost_error]

set_option maxHeartbeats 2300000 in
include hconj in
theorem joint_price (Z : EqualEdge.Bounds (η := η) (n := n) (h := A.step) A.V L t)
    (hs : ∀ i, (A.R i).Shaped (e i)) :
    (∑ v ∈ V, v.place.weight * (A.value M m Y T.posted P H h d -
      A.local_value M m Y T P H h d v)) ≤
    A.original_cost χ hχ r e + A.cost_error e L t :=
  A.joint_at M T P H h V χ hχ hconj r e (height (board M u q m Y) d) Z hs

end Goldbach.Arithmetic.Terminal.Inputs
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Chorus
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open WindowPrice Cone NumberField Finset Fan EqualEdge
open scoped Classical BigOperators

variable {K E : Type} [Field K] [NumberField K] [Fintype E]
  {n : ℕ} (s : E → Period.Band Gal(K/ℚ)) (a : Path n → E → ℕ)
  (j : Path n)

abbrev enabled := active (Fan.live s ∘ a) j

theorem enabled_sum (f : E → ℝ) (hz : ∀ i, Fan.live s (a j) i = 0 → f i = 0) :
    (∑ i : enabled s a j, f i.val) = ∑ i, f i := by
  refine (sum_attach (univ.filter fun i => 0 < Fan.live s (a j) i) f).trans ?_
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : 0 < Fan.live s (a j) i
  · rw [if_pos h]
  rw [if_neg h,hz i (Nat.eq_zero_of_not_pos h)]

theorem enabled_eq (ha : ∀ i, a j i ≤ 1) (i : enabled s a j) :
    model s false i.val = withOrders s (a j) i.val := by
  have hp : 0 < Fan.live s (a j) i.val := (mem_filter.mp i.property).2
  have hl : (s i.val).lo < (s i.val).hi := by
    by_contra h
    simp [Fan.live,h] at hp
  rw [Fan.live,if_pos hl] at hp
  have ho : a j i.val = 1 := le_antisymm (ha _) hp
  simp only [model,actualBand,dif_pos hl,withOrders,ho,Nat.cast_one,Bool.false_eq_true,if_false]

theorem unused (i : E) (h : Fan.live s (a j) i = 0) :
    a j i = 0 ∨ (s i).lo = (s i).hi := by
  by_cases he : (s i).lo < (s i).hi
  · exact Or.inl (by simpa only [Fan.live,if_pos he] using h)
  exact Or.inr (le_antisymm (s i).ordered (le_of_not_gt he))

theorem silent (F : Form Gal(K/ℚ)) (u : Cell Gal(K/ℚ))
    (i : E) (h : Fan.live s (a j) i = 0) :
    F.pair (cell (withOrders s (a j) i)) u = 0 := by
  rcases unused s a j i h with h|h
  · simp [Form.pair,Goldbach.Cubic.Period.Arch.cell,withOrders,h]
  simp only [Form.pair,Goldbach.Cubic.Period.Arch.cell,withOrders,h,rect]
  ring

theorem all_terms (F : Form Gal(K/ℚ)) (ha : ∀ i, a j i ≤ 1) :
    F.onBands (fun k : enabled s a j => model s false k.val) =
      F.onBands (withOrders s (a j)) := by
  let z (i : E) := cell (withOrders s (a j) i)
  simp only [Form.onBands,Form.total,Form.cross,enabled_eq s a j ha]
  calc
    _ = ∑ i : enabled s a j, ∑ k, F.pair (z i.val) (z k) := by
      refine sum_congr rfl fun i _ => enabled_sum s a j (fun k => F.pair (z i.val) (z k)) (fun k hk => ?_)
      rw [F.pair_symm]
      exact silent s a j F _ k hk
    _ = _ := by
      refine enabled_sum s a j (fun i => ∑ k, F.pair (z i) (z k)) ?_
      exact fun i hi => sum_eq_zero fun k _ => silent s a j F _ i hi

theorem all_depth (ha : ∀ i, a j i ≤ 1) :
    (∑ i : enabled s a j, (actualBand s i.val).width) =
      depth (withOrders s (a j)) := by
  calc
    _ = ∑ i : enabled s a j, (withOrders s (a j) i.val).depth := by
      refine sum_congr rfl fun i _ => ?_
      rw [← enabled_eq s a j ha]
      simp only [Period.Band.depth,model,Bool.false_eq_true,if_false,one_mul,Band.width]
    _ = _ := by
      refine enabled_sum s a j (fun i => (withOrders s (a j) i).depth) ?_
      intro i hi
      rcases unused s a j i hi with he|he <;> simp [Period.Band.depth,withOrders,he]

theorem all_cost {U : Type} [Fintype U] (c : U → Gal(K/ℚ)) (hc : ∀ i, c i*c i = 1)
    (D : ℝ) (ha : ∀ i, a j i ≤ 1) :
    contribution c hc D (fun k : enabled s a j => model s false k.val) =
      contribution c hc D (withOrders s (a j)) := by
  simp only [contribution,archGamma,sqMass,all_terms s a j _ ha]

theorem depth_add :
    (∑ j, depth (withOrders s (a j))) = depth (withOrders s (∑ j, a j)) := by
  simp only [depth,withOrders,Period.Band.depth,Finset.sum_apply,Nat.cast_sum,sum_mul]
  rw [sum_comm]

end Goldbach.Arithmetic.Terminal.Chorus
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Inputs
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open WindowPrice Cone ProbeCalculus NumberField Finset Board Mixer Fan Batch EqualEdge
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype E]
  {n k : ℕ} {C ℓ η W z : ℝ}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (A : Inputs u q J n k C ℓ η W z)
  (χ : (K →+* ℂ) → Gal(K/ℚ)) (hχ : ∀ σ, χ σ*χ σ = 1)
  (r : Gal(K/ℚ) ≃ (K →+* ℂ)) (e : (J → Row B) → ℝ)

def leaf_cost (i : J → Row B) (j : Path n) :=
  contribution (fun σ => χ (r σ)) (fun σ => hχ (r σ)) (Chorus.discriminant K)
    (withOrders A.V (A.a i j))

def input_depth (i : J → Row B) := depth (withOrders A.V (initial (copies J q) i))

theorem input_nonneg (i : J → Row B) : 0 ≤ A.input_depth i :=
  (Mixer.nonneg A.V _).2

theorem one_cost (i : J → Row B) (j : Path n) :
    Chorus.original χ hχ r A.R e A.activeAt A.V i j =
      A.leaf_cost χ hχ r i j + depth (withOrders A.V (A.a i j)) * ((A.R i).width + e i) := by
  unfold Chorus.original leaf_cost
  refine congrArg₂ (· + ·) (Chorus.all_cost A.V (A.a i) j _ _ _ (A.ha i j)) ?_
  exact congrArg (· * ((A.R i).width + e i)) (Chorus.all_depth A.V (A.a i) j (A.ha i j))

theorem path_depth (i : J → Row B) :
    (∑ j, depth (withOrders A.V (A.a i j))) = A.input_depth i := by
  rw [Chorus.depth_add,A.he,input_depth]

def whole_cost :=
  𝔼 i, ((2:ℝ)^n * (∑ j, A.leaf_cost χ hχ r i j) +
    A.input_depth i * (W + boost z i + 2^n*e i))

theorem original_eq :
    A.original_cost χ hχ r e =
      𝔼 i, ((2:ℝ)^n * (∑ j, A.leaf_cost χ hχ r i j) +
        A.input_depth i * (2^n*(A.R i).width + 2^n*e i)) := by
  rw [original_cost,mul_expect]
  refine expect_congr rfl fun i _ => ?_
  simp_rw [A.one_cost χ hχ r e i]
  rw [sum_add_distrib,← sum_mul,A.path_depth]
  ring

theorem whole_bound : A.original_cost χ hχ r e ≤ A.whole_cost χ hχ r e := by
  rw [A.original_eq,whole_cost]
  exact expect_le_expect fun i _ => add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (A.hsize i) le_rfl) (A.input_nonneg i))

end Goldbach.Arithmetic.Terminal.Inputs
end

/-!
# 共同深度上界的统一余项

令 r 为层数，连续性参数取 r 的负 120 次幂。
先将全体矩阵组、重数和真实信号宽度的四项余差逐行控制，
最后归并路径数、行数与扇区质量。
-/

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Chorus
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus NumberField Finset Board Fan EqualEdge Batch
open Goldbach.Cubic.Period.Arch
open Real (log exp)
open scoped Classical BigOperators

variable {p C D h t x w d N : ℝ}

theorem kernel_bound (hp : 1 ≤ p) (hC : C ≤ p) (hd : |D| ≤ p)
    (hg : |gamma0| ≤ p) (ht : 0 ≤ t) (hl : t ≤ 1) :
    Endpoint.fee (2*C) t D ≤ 78*p*t := by
  refine (Endpoint.fee_le ht hl).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [hp,hC,hd,hg]) ht

theorem kernel_total (hp : 1 ≤ p) (hC : C ≤ p) (hd : |D| ≤ p)
    (hg : |gamma0| ≤ p) (ht : 0 ≤ t) (hl : t ≤ 1) (hn : 0 ≤ N) (hN : N ≤ p) :
    2*N^2 * Endpoint.fee (2*C) t D ≤ 156*p^3*t := by
  have h₁ : 0 ≤ p := zero_le_one.trans hp
  refine (mul_le_mul_of_nonneg_left (kernel_bound hp hC hd hg ht hl)
    (by positivity : 0 ≤ 2*N^2)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hn hN 2) two_pos.le) (by positivity : 0 ≤ 78*p*t)).trans_eq ?_
  ring

theorem length_total (hp : 1 ≤ p) (ht : 0 ≤ t) (hw : t*|w| ≤ 1)
    (hn : 0 ≤ N) (hN : N ≤ p) :
    N*(2*t^2)*|w| ≤ 2*p^3*t := by
  calc
    _ = (2*N*t)*(t*|w|) := by ring
    _ ≤ 2*N*t := mul_le_of_le_one_right (by positivity) hw
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hN.trans (le_self_pow₀ hp (by decide : (3:ℕ) ≠ 0))) two_pos.le) ht

theorem strip_total (ht : h^2 ≤ t) (hd : 0 ≤ d) (hi : d ≤ p) :
    d^3*h^2 ≤ p^3*t :=
  mul_le_mul (pow_le_pow_left₀ hd hi _) ht (sq_nonneg _) (pow_nonneg (hd.trans hi) _)

theorem trace_total (hp : 1 ≤ p) (hh : 0 < h) (hx : 0 < x) (ht : 0 < t)
    (hs : 1 ≤ h^5*x*t) (hc : 0 ≤ C) (hC : C ≤ p)
    (hd : 4*C+d+1 ≤ 6*p) (hn : 0 ≤ N) (hN : N ≤ p) :
    N*(2*C)*(3*((4*C+d+1)/h^5)/(2*x)) ≤ 18*p^3*t := by
  have hp' := zero_lt_one.trans_le hp
  have hu : 3*((4*C+d+1)/h^5)/(2*x) ≤ 9*p*t := by
    rw [div_le_iff₀ (by positivity),← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hd,mul_le_mul_of_nonneg_left hs hp'.le]
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ N*(2*C))).trans ?_
  have hm := mul_le_mul hN (mul_le_mul_of_nonneg_left hC two_pos.le)
    (by positivity : 0 ≤ 2*C) hp'.le
  exact (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 9*p*t)).trans_eq (by ring)

variable {K E : Type} [Field K] [NumberField K] [Fintype E] {b : ℕ}
  {s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)}

structure Control (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (C p : ℝ) : Prop where
  pos : 1 ≤ p
  cap : 0 ≤ C
  high : C ≤ p
  count : (Fintype.card E : ℝ) ≤ p
  width : Bounds.budget s ≤ p
  disc : |discriminant K| ≤ p
  arch : |gamma0| ≤ p

structure Size (R : Leaf K b) (e h t : ℝ) : Prop where
  width : t*|R.width+e| ≤ 1
  signal : 1 ≤ h^5*Cushion.scale R e*t

theorem remainder_bound (Z : Control s C p) (hh : 0 < h) (ht : 0 < t) (hl : t ≤ 1)
    (hm : h^2 ≤ t) {R : Leaf K b} {e : ℝ} (S : Size R e h t) :
    remainder s C h t R e ≤ 177*p^3*t := by
  have hN := Nat.cast_nonneg (Fintype.card E) (α := ℝ)
  have h₁ := kernel_total Z.pos Z.high Z.disc Z.arch ht.le hl hN Z.count
  have h₂ := length_total Z.pos ht.le S.width hN Z.count
  have h₃ := strip_total hm Bounds.budget_nonneg Z.width
  have h₄ := trace_total Z.pos hh (Cushion.scale_pos R e) ht S.signal Z.cap Z.high
    (d := Bounds.budget s) (by linarith only [Z.pos,Z.high,Z.width]) hN Z.count
  unfold remainder ceiling
  linarith only [h₁,h₂,h₃,h₄]

end Goldbach.Arithmetic.Terminal.Chorus
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone NumberField Finset Board Fan EqualEdge Chorus
open Goldbach.Cubic.Period.Arch
open Real (log exp)
open scoped Classical BigOperators

def tolerance (r : ℕ) := ((r:ℝ)^120)⁻¹

namespace Clock
variable {r n : ℕ} {x L h : ℝ} (F : Clock r x)

include F

set_option maxRecDepth 6000 in
theorem tol_pos : 0 < tolerance r :=
  inv_pos.mpr (pow_pos (zero_lt_one.trans_le F.oneR) _)

theorem tol_small : 2*tolerance r ≤ 1 := by
  have hr := zero_lt_one.trans_le F.oneR
  rw [tolerance,← div_eq_mul_inv,div_le_one (by positivity)]
  exact (show (2:ℝ) ≤ r by linarith only [F.rank]).trans
    (le_self_pow₀ F.oneR (by decide))

theorem tol_one : tolerance r ≤ 1 := by linarith only [F.tol_small]

theorem cell_small (hh : h ≤ ((r:ℝ)^360)⁻¹) : 6*h ≤ 1/2 := by
  have hr : (12:ℝ) ≤ (r:ℝ)^360 :=
    (show (12:ℝ) ≤ r by linarith only [F.rank]).trans (le_self_pow₀ F.oneR (by decide))
  have he : h ≤ 1/12 := hh.trans (by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hr)
  linarith only [he]

set_option maxRecDepth 6000 in
theorem cell_vs_tol (hh : h ≤ ((r:ℝ)^360)⁻¹) : h ≤ tolerance r := by
  rw [tolerance,← one_div]
  refine hh.trans ?_
  rw [← one_div]
  exact one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le F.oneR) _)
    (pow_le_pow_right₀ F.oneR (by decide))

set_option maxRecDepth 6000 in
theorem displace (hh : h ≤ ((r:ℝ)^360)⁻¹) (hl : 0 ≤ L) (hw : L ≤ (r:ℝ)^10) :
    12*L*h ≤ tolerance r ^ 2 := by
  have hr := zero_lt_one.trans_le F.oneR
  have hd : 12*L ≤ (r:ℝ)^11 :=
    (mul_le_mul (show (12:ℝ) ≤ r by linarith only [F.rank]) hw hl hr.le).trans_eq
      (pow_succ' _ 10).symm
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 12*L)).trans ?_
  refine (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ ((r:ℝ)^360)⁻¹)).trans ?_
  rw [tolerance,inv_pow,← pow_mul,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ F.oneR (by decide)

set_option maxRecDepth 6000 in
theorem final_loss (hn : (2:ℝ)^n ≤ r) :
    (2:ℝ)^n * (2^n * (177*((r:ℝ)^10)^3*tolerance r)) ≤ (r:ℝ)⁻¹ := by
  have hr := zero_lt_one.trans_le F.oneR
  have hb : (177:ℝ) ≤ (r:ℝ)^2 := by nlinarith only [F.rank]
  have hp := F.tol_pos
  rw [← mul_assoc,← pow_two]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn 2)
    (by positivity : 0 ≤ 177*((r:ℝ)^10)^3*tolerance r)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ ((r:ℝ)^10)^3)) hp.le)
    (sq_nonneg _)).trans ?_
  rw [tolerance,← mul_assoc,← pow_mul,← pow_add,← pow_add,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) hr,one_mul,← pow_succ]
  exact pow_le_pow_right₀ F.oneR (by decide)

theorem spread {b : ℕ} (hb : (r:ℝ) ≤ b) (hn : (2:ℝ)^n ≤ r)
    {η : ℝ} (g : Stretch η) (he : η = ((b:ℝ)^4)⁻¹) :
    spreadAt η n ≤ 1/(16*b) := by
  have hr : (120:ℝ) ≤ b := F.rank.trans hb
  have hp : 0 < (b:ℝ) := by linarith only [hr]
  have hn' : (n:ℝ) ≤ b :=
    (by exact_mod_cast n.lt_two_pow_self.le : (n:ℝ) ≤ 2^n).trans (hn.trans hb)
  have h₁ : 1 ≤ (b:ℝ) := by linarith only [hr]
  have h₂ : (2:ℝ) ≤ (b:ℝ)^4 :=
    (show (2:ℝ) ≤ b by linarith only [hr]).trans (le_self_pow₀ h₁ (by decide))
  have h₃ : η ≤ 1/2 := by
    rw [he,← one_div]
    exact one_div_le_one_div_of_le two_pos h₂
  refine (spread_le g n h₃).trans ?_
  rw [he,← mul_assoc,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hm : (64:ℝ) ≤ (b:ℝ)^2 :=
    (show (64:ℝ) ≤ b by linarith only [hr]).trans (le_self_pow₀ h₁ (by decide))
  linarith only [mul_le_mul_of_nonneg_right hn' hp.le,mul_le_mul_of_nonneg_right hm (sq_nonneg (b:ℝ))]

end Clock
end Goldbach.Arithmetic.Terminal.Scale
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.Clock
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus NumberField Finset Fan EqualEdge Chorus
open Goldbach.Cubic.Period.Arch
open Real (log exp)
open scoped Classical BigOperators

variable {K E : Type} [Field K] [NumberField K] [Fintype E] {b r n : ℕ}
  {R : Leaf K b} {x h η C e : ℝ} {s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)}
  (F : Clock r x)

theorem circle : log (2*Real.pi) ≤ 7 := by
  linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 2*Real.pi),Real.pi_lt_four]

include F

theorem gamma : |gamma0| ≤ (r:ℝ)^10 := by
  rw [abs_of_nonneg gamma0_nonneg,gamma0]
  refine le_trans ?_ (le_self_pow₀ F.oneR (by decide : (10:ℕ) ≠ 0))
  linarith only [circle,Real.eulerMascheroniConstant_lt_two_thirds,F.rank]

theorem discr_small (hd : log (NumberField.discr K).natAbs ≤ r) :
    |discriminant K| ≤ (r:ℝ)^10 := by
  have he : 0 ≤ discriminant K := by
    rw [discriminant,Nat.cast_natAbs,Int.cast_abs]
    exact OAI.NumberTheory.ABC.logRootDiscriminant_nonneg _
  have hn : 1 ≤ (Module.finrank ℚ K:ℝ) := by
    exact_mod_cast (show 1 ≤ Module.finrank ℚ K from Module.finrank_pos)
  rw [abs_of_nonneg he,discriminant]
  apply le_trans _ (le_self_pow₀ F.oneR (by decide : (10:ℕ) ≠ 0))
  rw [div_le_iff₀ (zero_lt_one.trans_le hn)]
  exact hd.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hn)

set_option maxRecDepth 6000 in
theorem large_signal (hb : 0 < b) (hlog : log b ≤ r) (hw : (r:ℝ)^3 ≤ R.width+e) :
    1 ≤ (1/(16*b:ℝ))^5*Cushion.scale R e*tolerance r := by
  have hr := zero_lt_one.trans_le F.oneR
  have ht := F.tol_pos
  have h₁ := Cushion.scale_pos R e
  have hh : 0 < 1/(16*b:ℝ) := by positivity
  have hp := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)
  have hz := Real.log_le_sub_one_of_pos hr
  have hg : 200*(r:ℝ) ≤ (r:ℝ)^3 := by
    have h₀ : (200:ℝ) ≤ (r:ℝ)^2 := by nlinarith only [F.rank]
    rw [pow_succ _ 2]
    exact mul_le_mul_of_nonneg_right h₀ hr.le
  rw [← Real.log_nonneg_iff (by positivity),Real.log_mul (by positivity) ht.ne',
    Real.log_mul (by positivity) h₁.ne',Real.log_pow,one_div,Real.log_inv,
    Real.log_mul (by norm_num) (by positivity),tolerance,Real.log_inv,Real.log_pow,
    Cushion.scale,Real.log_exp,Pack.baseband,Real.log_mul (by positivity) (by positivity),
    Real.log_exp]
  norm_num only [Nat.cast_ofNat]
  linarith only [hg,hw,hlog,hp,hz,circle,F.rank,OAI.NumberTheory.ABC.logRootDiscriminant_nonneg K]

theorem measured (hb : 0 < b) (hlog : log b ≤ r)
    (hw : (r:ℝ)^3 ≤ R.width+e) (hu : R.width+e ≤ (r:ℝ)^120) :
    Size R e (1/(16*b)) (tolerance r) := by
  refine ⟨?_,F.large_signal hb hlog hw⟩
  have hr := zero_lt_one.trans_le F.oneR
  rw [abs_of_nonneg ((by positivity : (0:ℝ) ≤ (r:ℝ)^3).trans hw),tolerance,
    inv_mul_le_iff₀ (by positivity),mul_one]
  exact hu

set_option maxRecDepth 6000 in
theorem bounds (g : Stretch η) (Z : Control s C ((r:ℝ)^10))
    (hh : 0 < h) (hf : h ≤ ((r:ℝ)^360)⁻¹)
    (hd : spreadAt η n ≤ h)
    (hl : ∀ i, 1/(actualBand s i).lo ≤ C)
    (hl' : ∀ i, (s i).lo < (s i).hi → 8*h ≤ (actualBand s i).len)
    (hs : DisjointTags s) :
    EqualEdge.Bounds (η := η) (n := n) (h := h) s C (tolerance r) :=
  ⟨F.cell_small hf,hd,F.displace hf Z.cap Z.high,F.tol_pos,F.tol_small,hl,hl',hs,hh,Z.cap⟩

end Goldbach.Arithmetic.Terminal.Scale.Clock
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Inputs
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open WindowPrice Cone ProbeCalculus NumberField Finset Board Mixer Fan Batch EqualEdge Scale
open Real (log)
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype E]
  {n k l j r : ℕ} {C ℓ η W z ρ L x : ℝ}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (A : Inputs u q J n k C ℓ η W z) (M : Mixer B) (e : (J → Row B) → ℝ)

structure ScheduleBound (L : ℝ) (r : ℕ) (x : ℝ) : Prop where
  time : Clock r x
  fine : A.step ≤ ((r:ℝ)^360)⁻¹
  length : ∀ i, (A.V i).lo < (A.V i).hi → 8*A.step ≤ (actualBand A.V i).len
  shift : spreadAt η n ≤ A.step
  inverse : ∀ i, 1/(actualBand A.V i).lo ≤ L
  tags : DisjointTags A.V
  pay : Chorus.Control A.V L ((r:ℝ)^10)
  path : (2:ℝ)^n ≤ r
  size : ∀ i, Chorus.Size (A.R i) (e i) A.step (tolerance r)

namespace ScheduleBound
variable {A e} (Z : A.ScheduleBound e L r x)

include Z in
theorem grid :
    EqualEdge.Bounds (η := η) (n := n) (h := A.step) A.V L (tolerance r) :=
  Z.time.bounds A.g Z.pay A.grid.pos Z.fine Z.shift Z.inverse Z.length Z.tags

include Z M in
set_option maxRecDepth 6000 in
theorem error : A.cost_error e L (tolerance r) ≤ (r:ℝ)⁻¹ := by
  let _ : Nonempty B := ⟨M.root⟩
  have hl := Z.time.cell_vs_tol Z.fine
  have hm : A.step^2 ≤ tolerance r :=
    (pow_le_of_le_one A.grid.pos.le (hl.trans Z.time.tol_one) (by decide : (2:ℕ) ≠ 0)).trans hl
  refine le_trans ?_ (Z.time.final_loss Z.path)
  unfold cost_error
  refine mul_le_mul_of_nonneg_left (expect_le univ_nonempty (fun i _ => ?_)) (by positivity)
  exact mul_le_mul_of_nonneg_left (Chorus.remainder_bound Z.pay A.grid.pos Z.time.tol_pos
    Z.time.tol_one hm (Z.size i)) (by positivity)

end ScheduleBound

variable (m : J → Bool) (Y : Schedule.Layout M ρ l j (M.notch u q))
  (T : Glass.Realization K) (P : ℕ) [NeZero P] (H h d : ℝ)
  (V : Finset (FinPlace K))
  (χ : (K →+* ℂ) → Gal(K/ℚ)) (hχ : ∀ σ, χ σ*χ σ = 1)
  (hconj : ∀ σ, ComplexEmbedding.IsConj σ (χ σ))
  (r₀ : Gal(K/ℚ) ≃ (K →+* ℂ))

include hconj in
theorem common_price (Z : A.ScheduleBound e L r x)
    (hs : ∀ i, (A.R i).Shaped (e i)) :
    (∑ v ∈ V, v.place.weight * (A.value M m Y T.posted P H h d -
      A.local_value M m Y T P H h d v)) ≤
      A.whole_cost χ hχ r₀ e + (r:ℝ)⁻¹ :=
  (A.joint_price M m Y T P H h d V χ hχ hconj r₀ e Z.grid hs).trans
    (add_le_add (A.whole_bound χ hχ r₀ e) (Z.error M))

end Goldbach.Arithmetic.Terminal.Inputs
end

/-!
# 固定形状经平移后仍有统一的长度界

把正宽和零宽两类名义带分别处理。零宽带只在校准网格时使用默认带，
在实际多重集中没有标记。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus NumberField Finset Board Fan EqualEdge Batch Filter
open Goldbach.Cubic Goldbach.Cubic.Period.Arch
open Real (log)
open scoped Classical BigOperators

variable {K B E J : Type} [Field K] [NumberField K] [Fintype B] [Fintype E] [Fintype J]
  {u : E → Period.Band Gal(K/ℚ)} {s : J × E → Period.Band Gal(K/ℚ)}
  {r n k b ν : ℕ} {x C ℓ η W z h : ℝ}

structure Span (u : E → Period.Band Gal(K/ℚ)) (r : ℕ) : Prop where
  top : ∀ i, log ((u i).hi / (u i).lo) ≤ r
  bottom : ∀ i, (u i).lo < (u i).hi → (r:ℝ)⁻¹ ≤ log ((u i).hi / (u i).lo)

theorem spans (u : E → Period.Band Gal(K/ℚ)) : ∀ᶠ r : ℕ in atTop, Span u r := by
  have hs (x : ℝ) : ∀ᶠ r : ℕ in atTop, x ≤ (r:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)
  have h₁ := eventually_all.mpr (fun i => hs (log ((u i).hi / (u i).lo)))
  have h₂ := eventually_all.mpr (fun i => hs (log ((u i).hi / (u i).lo))⁻¹)
  filter_upwards [eventually_ge_atTop 1,h₁,h₂] with r hr h₃ h₄
  refine ⟨h₃,fun i h => ?_⟩
  have hp := Real.log_pos ((one_lt_div (u i).pos).mpr h)
  have hm := one_div_le_one_div_of_le (inv_pos.mpr hp) (h₄ i)
  simpa only [one_div,inv_inv] using hm

namespace Span
variable (F : Span u r) (V : aligned u s)
include F V

theorem valid (i : J × E) (hi : (s i).lo < (s i).hi) : (u i.2).lo < (u i.2).hi := by
  rw [← one_lt_div (u i.2).pos,← V i]
  exact (one_lt_div (s i).pos).mpr hi

theorem minimum (i : J × E) (hi : (s i).lo < (s i).hi) :
    (r:ℝ)⁻¹ ≤ (actualBand s i).len := by
  simp only [actualBand,dif_pos hi,Band.len,V i]
  exact F.bottom _ (F.valid V i hi)

theorem maximum (hr : (1:ℝ) ≤ r) (i : J × E) : (actualBand s i).len ≤ r := by
  by_cases hi : (s i).lo < (s i).hi
  · simp only [actualBand,dif_pos hi,Band.len,V i]
    exact F.top _
  rw [actualBand,dif_neg hi]
  change log (2/1) ≤ (r:ℝ)
  rw [div_one]
  linarith only [hr,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem cost (T : Clock r x) (hc : (Fintype.card (J × E):ℝ) ≤ (r:ℝ)^2) :
    Bounds.budget s ≤ (r:ℝ)^10 := by
  have hl (i : J × E) : (actualBand s i).len + 5 ≤ (r:ℝ)^2 := by
    refine le_trans ?_ (grow T.oneR (by decide : 1 < 2) 2 (by linarith only [T.rank]))
    rw [pow_one]
    linarith only [F.maximum V T.oneR i,T.rank]
  unfold Bounds.budget
  refine (sum_le_sum (s := univ) (fun i _ => hl i)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ T.oneR (by decide)

end Span

namespace Clock
variable (T : Clock r x)
include T

theorem mesh8 (hh : h ≤ ((r:ℝ)^360)⁻¹) : 8*h ≤ (r:ℝ)⁻¹ := by
  have hr := zero_lt_one.trans_le T.oneR
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) hr,one_mul]
  simpa only [pow_one] using grow T.oneR (by decide : 1 < 360) 8 T.minR

theorem inverse (hs : ∀ i, 1/(s i).lo ≤ (r:ℝ)^10) (i : J × E) :
    1/(actualBand s i).lo ≤ (r:ℝ)^10 := by
  by_cases hi : (s i).lo < (s i).hi
  · simpa only [actualBand,dif_pos hi] using hs i
  rw [actualBand,dif_neg hi]
  change (1:ℝ)/1 ≤ (r:ℝ)^10
  rw [div_one]
  exact one_le_pow₀ T.oneR

theorem thickness (hl : (r:ℝ)^12 ≤ W) (hn : (2:ℝ)^n ≤ r)
    {y e : ℝ} (hw : W ≤ 2^n*y) (he : 0 ≤ e) : (r:ℝ)^3 ≤ y+e := by
  refine le_trans ?_ (le_add_of_nonneg_right he)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^n)
  refine (mul_le_mul_of_nonneg_right hn (by positivity : (0:ℝ) ≤ (r:ℝ)^3)).trans ?_
  rw [← pow_succ']
  exact (pow_le_pow_right₀ T.oneR (by decide : 3+1 ≤ 12)).trans (hl.trans hw)

theorem thickness_top {y e : ℝ} (hw : y ≤ 2*(r:ℝ)^101) (he : e ≤ r) :
    y+e ≤ (r:ℝ)^120 := by
  refine le_trans ?_ (grow T.oneR (by decide : 101 < 120) 3 (by linarith only [T.rank]))
  linarith only [hw,he.trans (le_self_pow₀ T.oneR (by decide : (101:ℕ) ≠ 0))]

end Clock

namespace Deep
variable {M : Mixer B} (F : Deep M K E r n k x C ℓ η W z h)
include F

theorem cost_control (hs : Span u r) (hv : aligned u s) (hj : Fintype.card J ≤ r) :
    Chorus.Control s ((r:ℝ)^10) ((r:ℝ)^10) := by
  have hc : (Fintype.card (J × E):ℝ) ≤ (r:ℝ)^2 := by
    rw [Fintype.card_prod,Nat.cast_mul,pow_two]
    exact mul_le_mul (by exact_mod_cast hj) F.cardE (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact ⟨one_le_pow₀ F.time.oneR,by positivity,le_rfl,
    hc.trans (pow_le_pow_right₀ F.time.oneR (by decide)),hs.cost hv F.time hc,
    F.time.discr_small F.bad,F.time.gamma⟩

end Deep

theorem Season.log_count {M : Mixer B} (F : Season M K E b ν) :
    log (blocks b ν) ≤ ((2^ν:ℕ):ℝ) := by
  have hw := F.box_le.trans (F.up (by decide))
  unfold box at hw
  linarith only [hw,F.time.rank]

end Goldbach.Arithmetic.Terminal.Scale
end

/-!
# 终端批宽与行系数的二进制余量

批宽使用 ν 的平方，行系数只需保留 ν 位。固定每份的原始叶数和
增长素数后，取 ν 的平方份，叶数及首类的对数增长均落入原上限。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open WindowPrice NumberField Finset Board Mixer Module Filter
open Real (log)
open scoped Classical BigOperators

variable {K B E : Type} [Field K] [NumberField K] [Fintype B] [Fintype E]
  {M : Mixer B} {n r k k' b ν Z : ℕ} {x h C ℓ η W z y : ℝ}

theorem Deep.bits (F : Deep M K E r n k x C ℓ η W z h) (hg : (r:ℝ) ≤ 2^k') :
    Deep M K E r n k' x C ℓ η W z h :=
  ⟨⟨F.time,F.deg,F.cardB,F.cardE,F.bad,F.cheb,F.width,F.c0,F.l0,F.z0,F.z1,
    F.axis,F.mult,hg,F.cap,F.eta0,F.eta,F.height,F.lo,F.hi⟩,F.stronger,F.bound⟩

namespace Season
variable (F : Season M K E b ν)
include F

theorem duplicate_count (hn : 2^n = ν^2*Z) (hZ : Z ≤ ν) : (2:ℝ)^n ≤ (ν:ℝ)^3 := by
  have he : (2:ℝ)^n = (ν:ℝ)^2*Z := by exact_mod_cast hn
  rw [he,pow_succ _ 2]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hZ) (sq_nonneg _)

theorem calibration (hn : 2^n = ν^2*Z) (hZ : Z ≤ ν)
    (hc : 0 ≤ C) (hC : C ≤ (ν:ℝ)^3) (hy : 0 ≤ y) (hy' : y ≤ ν)
    (hL : ((2^ν:ℕ):ℝ)^12 ≤ W) (hW : W ≤ ((2^ν:ℕ):ℝ)^101) :
    Deep M K E (2^ν) n ν ((ν:ℝ)^10) C (box b ν) (slack b ν) W ((2:ℝ)^n*y)
      (((2^ν:ℕ):ℝ)^250) := by
  have hh := F.duplicate_count hn hZ
  have hz : (2:ℝ)^n*y ≤ (ν:ℝ)^5 := by
    refine (mul_le_mul hh hy' hy (by positivity)).trans ?_
    rw [← pow_succ]
    exact pow_le_pow_right₀ F.one (by decide)
  have H := F.supply (hh.trans (pow_le_pow_right₀ F.one (by decide : 3 ≤ 5)))
    hc hC (by positivity : 0 ≤ (2:ℝ)^n*y) hz hL hW
  exact H.bits (by rw [Nat.cast_pow,Nat.cast_ofNat])

end Season

theorem price_parameters (M : Mixer B) (u : E → Period.Band Gal(K/ℚ)) (Z : ℕ)
    (y ε : ℝ) (hb : 0 < b) :
    ∀ᶠ ν : ℕ in atTop, Season M K E b ν ∧ 810 ≤ ν ∧ Z ≤ ν ∧ y ≤ (ν:ℝ) ∧
      ε ≤ ((2^ν:ℕ):ℝ) ∧ Span u (2^ν) ∧ (∀ i, 1/(u i).lo ≤ ((2^ν:ℕ):ℝ)) := by
  have ht : Tendsto (fun ν : ℕ => (2:ℕ)^ν) atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop n).mono
      fun d hd => hd.trans d.lt_two_pow_self.le
  have hl : ∀ᶠ n : ℕ in atTop, ∀ k, 1/(u k).lo ≤ (n:ℝ) :=
    eventually_all.mpr fun i => tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [seasons M K E hb,eventually_ge_atTop 810,eventually_ge_atTop Z,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop y),
    ht.eventually (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ε)),
    ht.eventually (spans u),ht.eventually hl] with ν h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

end Goldbach.Arithmetic.Terminal.Scale
end
end FileGBControl
