import Conjectures.Goldbach.ZwsAllSpectral.PartC12
import Conjectures.Goldbach.ZwsAllSpectral.PartC09
import Conjectures.Goldbach.ZwsAllSpectral.PartC05
import Conjectures.Goldbach.ZwsAllSpectral.PartB17
import Conjectures.Goldbach.ZwsAllSpectral.PartC04
import Conjectures.Goldbach.ZwsAllSpectral.PartC11
import Conjectures.Goldbach.ZwsAllSpectral.PartC10
import Conjectures.Goldbach.ZwsAllSpectral.PartB03b
import Conjectures.Goldbach.ZwsAllSpectral.Reflect39
import Conjectures.Goldbach.ZwsAllSpectral.Reflect04
import Conjectures.Goldbach.ZwsAllSpectral.SpanPos
import Conjectures.Goldbach.ZwsAllSpectral.PartB05
import Conjectures.Goldbach.ZwsAllSpectral.PartC07

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- LoghatDeepPure -/
section
noncomputable section
namespace Second.Frames.Window
open Finset Real
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (g g_pos)
open ChenLoghat.Wide.Mixed (poly poly_zero poly_sandwich main)
open scoped Classical
variable {p q n m N : ℕ} {s : Finset ℕ} {P : List ℕ} {c : Board}
variable {d : Finset ℕ} {U : ℕ} {cap : ℝ}
namespace Setup
variable (h : Setup c N s P U cap)
include h
set_option maxHeartbeats 2100000 in
lemma label_above {B : ℕ} (hB : U ≤ B) (hd : d ⊆ P.toFinset) (hl : level d ≤ B)
    (ha : ∀ p ∈ d, ¬ p ∣ N) : d ∈ labels (level s) N (B) := by
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,hl⟩
  intro p hp
  obtain ⟨hpr,h3,hU,hns⟩ := h.primes p (List.mem_toFinset.mp (hd hp))
  have hc := outside (fun p hp => (h.base p hp).1) hpr hns
  have htt : p ≤ B := hU.trans hB
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le htt),hpr,h3,
    fun hh => (hpr.dvd_mul.mp hh).elim (hpr.coprime_iff_not_dvd.mp hc) (ha _ hp)⟩
end Setup
variable {a B J u β : ℝ} {R₂ R₄ : Finset s → ℝ}
namespace Shelf
variable (x : Shelf c N s a B J u β R₂ R₄) (h : Setup c N s P U cap)
include x h
set_option maxHeartbeats 2100000 in
lemma all_entries (hU : 1 ≤ U) (hd : d ⊆ P.toFinset) :
    |(∏ p ∈ d, factor N p) * jointGram c N s d ∅ -
      (if d = ∅ then principalOrdered c N ∅ else 0)| ≤
        expense c a J u β R₂ R₄ (level d) := by
  by_cases ha : ∀ p ∈ d, ¬ p ∣ N
  · have h0 : (∅:Finset ℕ) ∈ labels (level s) N (max U (level d)) :=
      h.label_above (le_max_left _ _) (empty_subset _) (by rw [level_empty];exact hU.trans (le_max_left _ _)) (by simp)
    have hb := full_joint_bound c c.response x.npos (fun p hp => (h.base p hp).1)
      (fun p hp => (h.base p hp).2.1) (h.label_above (B:=max U (level d)) (le_max_left _ _) hd (le_max_right _ _) ha) h0 x.zstart
      x.lower x.bnn x.jnn x.unn x.βnn R₂ R₄ x.r2 x.r2nn x.r4 x.moments2 x.moments4
      h.sample_unit (h.long_coprime hd) x.control x.mass_le x.spacing_le
    have hc : ∀ p ∈ d, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N := fun p hp =>
      ⟨(h.primes p (List.mem_toFinset.mp (hd hp))).1,
        h.three p (List.mem_toFinset.mp (hd hp)),ha p hp⟩
    have hh : 0 ≤ ∏ p ∈ d, factor N p :=
      prod_nonneg fun p hp => factor_nonneg N (hc p hp).2.1
    have he : (if d = ∅ then principalOrdered c N ∅ else 0) =
        (∏ p ∈ d, factor N p) * (if d = ∅ then principalOrdered c N d else 0) := by
      by_cases he : d = ∅ <;> simp [he]
    rw [he,←mul_sub,abs_mul,abs_of_nonneg hh]
    apply (mul_le_mul_of_nonneg_left hb hh).trans_eq
    rw [union_empty]
    have hw := cancel_weight d hc
    have eq := congrArg (· * expense c a J u β R₂ R₄ (level d)) hw
    rw [one_mul] at eq
    refine Eq.trans ?_ eq
    unfold expense
    ring
  push Not at ha
  obtain ⟨p,hp,ha⟩ := ha
  have he : d ≠ ∅ := nonempty_iff_ne_empty.mp ⟨p,hp⟩
  have hz : (∏ q ∈ d, factor N q) = 0 := prod_eq_zero hp (by simp [factor,ha])
  rw [hz,zero_mul,ite_eq_right he,sub_zero,abs_zero]
  exact x.expense_nn h _
end Shelf
set_option maxHeartbeats 2100000 in
theorem eval_product (c : Board) (N : ℕ) (s d : Finset ℕ) :
    eval c N s (fun n => ∏ p ∈ d, deviation N n p) =
      (∏ p ∈ d, factor N p) * jointGram c N s d ∅ := by
  simp only [eval,jointGram,gram,column,prod_empty,mul_one,mul_sum,deviation,prod_mul_distrib]
  exact sum_congr rfl fun _ _ => by ring
end Second.Frames.Window
end
end

/- LoghatDeepReal -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open Second.Early ShortBesselRow
open scoped Classical
variable {N p q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board} {r : ShortBesselRow}
open ChenLoghat.Dyn (Jet Load pureWeight)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem downward {f : ℝ → ℝ} {a b : ℝ} (hf : Continuous f)
    (h : ∀ q : ℚ, a ≤ q → b ≤ f q) : b ≤ f a := by
  by_contra! hh
  have ho : IsOpen {x | f x < b} := isOpen_lt hf continuous_const
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp ho a hh
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show a < a+δ from lt_add_of_pos_right a hδ)
  exact (h q hq.le).not_gt (hball (show (q:ℝ) ∈ Metric.ball a δ from by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hq)]
    linarith))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def lift (w : ℝ) (x : Vec) : Jet := ⟨w*x.1, w*x.2.1, w*x.2.2⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def pricing (w : ℝ) (x y : Vec) : Load := fun s => if s then lift w y else lift w x
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def query (L R : ℝ) : Load := fun s => Jet.pt (if s then R else 1) L
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma price_eq (x y : Vec) (L R : ℚ) (w : ℝ) :
    ChenLoghat.Dyn.dot (pricing w x y) (query L R) = w*amount x y L R := by
  simp only [ChenLoghat.Dyn.dot,pricing,query,Bool.false_eq_true,↓reduceIte,
    Jet.dot,lift,Jet.pt,amount,dot,pt]
  push_cast
  ring
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma first_moment (t : Finset ℕ) (hs : ∀ p ∈ t,p.Prime) :
    (∏ p ∈ t,pureWeight p) = query (log (level t)) (√(1/(level t:ℝ))) := by
  induction t using Finset.induction_on with
  | empty =>
    funext b
    simp [query,level_empty]
  | @insert p t hp ih =>
    have ht : ∀ q ∈ t,q.Prime := fun q h => hs q (Finset.mem_insert_of_mem h)
    have h₁ := (hs p (Finset.mem_insert_self _ _)).pos
    have h₂ := level_pos ht
    have he : level (insert p t) = p*level t := by unfold level; rw [prod_insert hp]
    rw [prod_insert hp,ih ht,he,Nat.cast_mul,
      log_mul (by exact_mod_cast h₁.ne') (by exact_mod_cast h₂.ne')]
    funext b
    change pureWeight p b * query _ _ b = _
    rw [pureWeight,query,query,Jet.pt_mul]
    cases b
    · simp
    simp only [↓reduceIte]
    rw [← Real.sqrt_mul (by positivity)]
    congr 2
    ring
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma pay_real (e : Family) (hr : e.reads r) (l : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    w * rawBlockCost (r.H:ℝ) (r.S:ℝ) (r.T:ℝ) (r.endLog:ℝ) (e.value r 2) (e.value r 4) l ≤
      ChenLoghat.Dyn.dot (pricing w (e.X r) (e.Y r)) (query (log l) (√(1/(l:ℝ)))) := by
  have hcont₁ : Continuous fun L => ChenLoghat.Dyn.dot (pricing w (e.X r) (e.Y r))
      (query L (√(1/(l:ℝ)))) := by
    simp only [ChenLoghat.Dyn.dot,Jet.dot,query,Jet.pt]
    fun_prop
  refine downward (a:=log l) (f:=fun L => ChenLoghat.Dyn.dot (pricing w (e.X r) (e.Y r))
    (query L (√(1/(l:ℝ))))) hcont₁ fun L hL => ?_
  have hcont₂ : Continuous fun R => ChenLoghat.Dyn.dot (pricing w (e.X r) (e.Y r))
      (query L R) := by
    simp only [ChenLoghat.Dyn.dot,Jet.dot,query,Jet.pt,Bool.false_eq_true,↓reduceIte]
    fun_prop
  refine downward (a:=√(1/(l:ℝ))) (f:=fun R => ChenLoghat.Dyn.dot (pricing w (e.X r) (e.Y r))
    (query L R)) hcont₂ fun R hR => ?_
  rw [price_eq]
  exact mul_le_mul_of_nonneg_left (e.estimate hr hL hR) hw
variable {U : ℕ} {cap a : ℝ}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def multiplier (c : Board) (a : ℝ) := 3*c.b/2*exp (-a/2)*2.42
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem reflect (e : Family) (hr : e.reads r)
    (hs : Shelf c N e.S a (r.C:ℝ) (r.H:ℝ) (r.S:ℝ) (r.T:ℝ)
        (e.value r 2) (e.value r 4))
    (h : Setup c N e.S P U cap) (hU : 1 ≤ U) (he : c.endpoint = (r.endLog:ℝ))
    (t : Finset ℕ) (ht : t ⊆ P.toFinset) :
    |eval c N e.S (fun n => ∏ p ∈ t,deviation N n p) -
       (if t = ∅ then principalOrdered c N ∅ else 0)| ≤
      ChenLoghat.Dyn.dot (pricing (multiplier c a) (e.X r) (e.Y r))
        (∏ p ∈ t,pureWeight p) := by
  rw [eval_product,first_moment _ (fun p hp => (h.primes _ (List.mem_toFinset.mp (ht hp))).1)]
  refine (hs.all_entries h hU ht).trans ?_
  rw [expense,he,rawBlock_eq,← mul_assoc]
  have hh := c.bpos
  exact pay_real e hr _ (by positivity)
end Second.Frames.Window.Deep
end
end

/- LoghatDeepNonneg -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open Second.Early ShortBesselRow
open scoped Classical
variable {N p q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board} {r : ShortBesselRow}
open ChenLoghat.Dyn (Jet Load specWeight pureWeight)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma Family.positive_XY (e : Family) (r : ShortBesselRow) :
    0 ≤ e.X r ∧ 0 ≤ e.Y r := by
  have hm (t : Finset e.S) : 0 ≤ e.price r t := by
    have ha : 0 ≤ r.H := by unfold H; positivity
    have hb : 0 ≤ e.data r 2 t := by unfold Family.data; positivity
    have hc : 0 ≤ e.data r 4 t := by unfold Family.data; positivity
    unfold Family.price rate
    exact ⟨by positivity,by positivity,by positivity⟩
  have hg (u : ℚ) : 0 ≤ shortRootUp u := by unfold shortRootUp; positivity
  have hh (x : ℚ) (t : Finset e.S) (hx : 0 ≤ x) : 0 ≤ scale x (e.price r t) :=
    ⟨mul_nonneg hx (hm t).1, mul_nonneg hx (hm t).2.1, mul_nonneg hx (hm t).2.2⟩
  have hp (t : Finset e.S) : 0 ≤ e.coeff t := by exact_mod_cast e.coeff_nonneg t
  exact ⟨sum_nonneg fun t _ => hh _ t (mul_nonneg (hp t) (hg _)),
    sum_nonneg fun t _ => hh _ t (mul_nonneg (mul_nonneg (hp t) (hg _)) (hg _))⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma positive_pricing (c : Board) (a : ℝ) (e : Family) (r : ShortBesselRow) :
    0 ≤ pricing (multiplier c a) (e.X r) (e.Y r) := by
  have hb := c.bpos
  have hw : 0 ≤ multiplier c a := by unfold multiplier; positivity
  have hh (x : Vec) (h : 0 ≤ x) : 0 ≤ lift (multiplier c a) x := by
    have h₁ : 0 ≤ x.1 := h.1
    have h₂ : 0 ≤ x.2.1 := h.2.1
    have h₃ : 0 ≤ x.2.2 := h.2.2
    exact ⟨mul_nonneg hw (by exact_mod_cast h₁),mul_nonneg hw (by exact_mod_cast h₂),
      mul_nonneg hw (by exact_mod_cast h₃)⟩
  intro b
  cases b
  · exact hh _ (e.positive_XY r).1
  exact hh _ (e.positive_XY r).2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma positive_spec (hp : 3 ≤ p) : 0 ≤ specWeight p := by
  intro b
  have h₁ := Jet.pt_nonneg (g_pos hp).1.le le_rfl
  have h₂ : 0 ≤ pureWeight p b := Jet.pt_nonneg
    (ite_nonneg (sqrt_nonneg _) zero_le_one) (log_natCast_nonneg _)
  exact ⟨add_nonneg h₁.1 h₂.1, add_nonneg h₁.2.1 h₂.2.1, add_nonneg h₁.2.2 h₂.2.2⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma positive_main (c : Board) (N : ℕ) : 0 ≤ principalOrdered c N ∅ := by
  unfold principalOrdered principalMass
  exact div_nonneg (sum_nonneg fun i _ => ite_nonneg (c.density_nonneg N i) le_rfl) (by positivity)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma positive_density (c : Board) (N : ℕ) (hs : ∀ p ∈ s,3 ≤ p) (i : Cell.Triple) :
    0 ≤ maskedWeight c N (level s) (baseAlpha s N) i := by
  have := alpha_pos N hs
  unfold maskedWeight
  exact ite_nonneg (div_nonneg (c.density_nonneg N i) (by positivity)) le_rfl
end Second.Frames.Window.Deep
end
end

/- LoghatDeepSpec -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open Second.Early ShortBesselRow
open scoped Classical
variable {N p q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board} {r : ShortBesselRow}
open ChenLoghat.Dyn (Jet Load Env specWeight Valid Basis Row)
variable {U : ℕ} {a cap : ℝ} {e : Family}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def specEnv (r : ShortBesselRow) (a : ℝ) (h : Setup c N e.S P U cap) (hn : 0 < N) :
    Env :=
  assemble (c.sample N) (maskedWeight c N (level e.S) (baseAlpha e.S N))
    (fun p i => dropAt N (Cell.prod i) p) P.toFinset (principalOrdered c N ∅) specWeight
    (pricing (multiplier c a) (e.X r) (e.Y r)) (positive_main _ _) (positive_pricing c a e r)
    (fun p hp => positive_spec (h.three _ (List.mem_toFinset.mp hp)))
    (fun i _ => positive_density c N (fun _ hp => (h.base _ hp).2.1) i)
    (by
      intro i _ hw p hp
      have ht : Cell.prod i ≤ N := by
        by_contra hh
        exact hw (by simp [maskedWeight,c.density_zero hn (not_le.mp hh).le])
      exact drop_bounds (h.three p (List.mem_toFinset.mp hp)) ht)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem spectral_basis (h : Setup c N e.S P U cap) (hn : 0 < N)
    (hr : e.reads r)
    (hs : Shelf c N e.S a (r.C:ℝ) (r.H:ℝ) (r.S:ℝ) (r.T:ℝ)
        (e.value r 2) (e.value r 4))
    (hU : 1 ≤ U) (he : c.endpoint = (r.endLog:ℝ)) :
    Basis (specEnv r a h hn) true := by
  have h3 : ∀ p ∈ (specEnv r a h hn).E, 3 ≤ p :=
    fun _ hp => h.three _ (List.mem_toFinset.mp hp)
  refine ⟨h3,rfl,by simp,?_⟩
  intro _ up
  refine ChenLoghat.Dyn.valid_spec _ up (c.sample N)
    (maskedWeight c N (level e.S) (baseAlpha e.S N))
    (fun p i => deviation N (Cell.prod i) p) h3 rfl ?_ ?_
  · intro T _
    change mixedMass _ _ _ ∅ T = _
    simp only [mixedMass,prod_empty,mul_one,dropAt]
  intro T ht
  exact reflect e hr hs h hU he T ht
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def SpectralRow (E : Finset ℕ) (u : Row) : Prop :=
  ∀ w : Env, w.E = E → Basis w true → Valid w E true u
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem SpectralRow.estimate {u : Row} (h : Setup c N e.S P U cap) (hn : 0 < N)
    (hr : e.reads r)
    (hs : Shelf c N e.S a (r.C:ℝ) (r.H:ℝ) (r.S:ℝ) (r.T:ℝ)
        (e.value r 2) (e.value r 4))
    (hU : 1 ≤ U) (he : c.endpoint = (r.endLog:ℝ)) (f : SpectralRow P.toFinset u) :
    eval c N e.S (fun n => kept N n P) ≤ u.m * principalOrdered c N ∅ +
      ChenLoghat.Dyn.dot (pricing (multiplier c a) (e.X r) (e.Y r)) u.e := by
  have hw := collected (f _ rfl (spectral_basis h hn hr hs hU he))
  have hh : (specEnv r a h hn).mass P.toFinset ∅ =
      eval c N e.S (fun n => kept N n P) := by
    simp only [specEnv,assemble,mixedMass,eval,kept,prod_empty,mul_one]
  rw [hh,ChenLoghat.Dyn.sign,ite_eq_left rfl,one_mul] at hw
  exact sub_le_iff_le_add'.mp hw
end Second.Frames.Window.Deep
end
end

/- LoghatDeepBlock -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open Second.Early ShortBesselRow
open scoped Classical
variable {N p q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board} {r : ShortBesselRow}
open ChenLoghat.Dyn (Atom atomBand atomBand_iff atomBand_nodup mask oddList Cut Ticket)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat.Wide (Cover)
open Bounds (Band)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def smallBase : Family where
  base := [7,5,3]
  levels := [3,15,21,105]
  three := by decide
  primes := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def segment (l u : ℕ) : List ℕ := (atomBand l u).map Atom.p
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
structure BlockData where
  x : Sheet
  r : ShortBesselRow
  k : ℕ
  U : ℕ
  first : ℕ
  coeff : ℕ
  error : ℕ
  witness : Ticket
  vi : ℕ
  vo : ℕ
namespace BlockData
variable {j : BlockData}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def band (j : BlockData) : Band where
  x := j.x
  r := j.r
  inside := segment 7 j.k
  outside := segment j.k j.U
  top := j.k + 1
  first := j.first
  coeff := j.coeff
  error := j.error
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def numbers (j : BlockData) : Prop :=
  20 ≤ j.k ∧ j.k < j.first ∧ j.first ≤ j.U ∧ j.U ≤ 524288 ∧
  (∀ i : Fin (j.first-j.k), (j.k+i.val).Prime → j.k+i.val ≤ j.k) ∧
    j.x.U = 0 ∧ j.r.tick = j.x.k ∧ 1152 ≤ j.x.u
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
instance : Decidable j.numbers := by unfold numbers; infer_instance
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
structure Valid (j : BlockData) : Prop where
  ok : j.numbers
  cut : Cut j.band.Z j.k
namespace Valid
variable (h : j.Valid)
include h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma size : j.U ≤ 524288 := h.ok.2.2.2.1
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma span : j.k ≤ j.U := h.ok.2.1.le.trans h.ok.2.2.1
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma minimum : 20 ≤ (exp j.band.Z) := by
  exact (show (20:ℝ) ≤ j.k by exact_mod_cast h.ok.1).trans h.cut.1.le
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma first_le (hp : p.Prime) (hz : exp j.band.Z < p) : j.first ≤ p := by
  have hk : j.k < p := lt_of_not_ge (fun h₀ => hz.not_ge (h.cut.le.mpr h₀))
  by_contra! hh
  have hx := h.ok.2.2.2.2.1 ⟨p-j.k,by omega⟩
  simp only [Nat.add_sub_of_le hk.le] at hx
  exact hk.not_ge (hx hp)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma total : ∀ p, p ∈ j.band.P ↔ p.Prime ∧ 3 ≤ p ∧ 7 < p ∧ p ≤ j.U := by
  intro p
  change p ∈ segment j.k j.U ++ segment 7 j.k ↔ _
  rw [List.mem_append,segment,segment,atomBand_iff h.size,atomBand_iff (h.span.trans h.size)]
  have := h.ok.1
  have := h.span
  constructor
  · rintro (⟨ha,hb,hc,hd⟩|⟨ha,hb,hc,hd⟩) <;> exact ⟨ha,hb,by omega,by omega⟩
  rintro ⟨ha,hb,hc,hd⟩
  rcases le_or_gt p j.k with hk|hk
  · exact Or.inr ⟨ha,hb,hc,hk⟩
  exact Or.inl ⟨ha,hb,hk,hd⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma all_distinct : j.band.P.Nodup := by
  refine List.nodup_append.mpr ⟨atomBand_nodup _ _,atomBand_nodup _ _,?_⟩
  intro p hp q hq he
  have hp' := (atomBand_iff h.size).mp hp
  have hq' := (atomBand_iff (h.span.trans h.size)).mp hq
  omega
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma m_outer : j.band.P.toFinset = mask (atomBand 7 j.U) := by
  ext p
  rw [List.mem_toFinset,h.total,mask,List.mem_toFinset,atomBand_iff h.size]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma inner : Cover (exp j.band.Z) (j.band.inside ++ smallBase.base) := by
  have hi := h.span.trans h.size
  have hb (p : ℕ) : p ∈ smallBase.base ↔ p.Prime ∧ 3 ≤ p ∧ p ≤ 7 := by
    by_cases he : p ≤ 7
    · interval_cases p <;> norm_num [smallBase]
    simp [smallBase,he]
    omega
  constructor
  · refine List.nodup_append.mpr ⟨atomBand_nodup _ _,by decide,?_⟩
    intro p hp q hq eq
    have := (atomBand_iff hi).mp hp
    have := (hb _).mp hq
    omega
  intro p
  change p ∈ segment 7 j.k ++ smallBase.base ↔ _
  rw [List.mem_append,segment,atomBand_iff hi,hb,h.cut.le]
  have := h.ok.1
  constructor
  · rintro (⟨ha,hb,_,hd⟩|⟨ha,hb,hd⟩) <;> exact ⟨ha,hb,by omega⟩
  rintro ⟨ha,hb,hc⟩
  rcases le_or_gt p 7 with hp|hp
  · exact Or.inr ⟨ha,hb,hp⟩
  exact Or.inl ⟨ha,hb,hp,hc⟩
end Valid
end BlockData
end Second.Frames.Window.Deep
end
end

/- LoghatDeepReading -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open Second.Early ShortBesselRow
open scoped Classical
variable {N p q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board} {r : ShortBesselRow}
open ChenLoghat.Dyn (unit57 read57 NatJet NatLoad Ticket Jet)
open ChenLoghat (rho)
open Bounds (Band)
namespace BlockData
variable {j : BlockData} {M : ℝ}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def ratio (n : ℕ) : ℚ := n / (unit57:ℚ)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def natVec (x : NatJet) : Vec := (ratio x.a,ratio x.b,ratio x.c)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def raw (j : BlockData) : ℚ :=
  dot (smallBase.X j.r) (natVec j.witness.e.left) +
    dot (smallBase.Y j.r) (natVec j.witness.e.right)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def feasible (j : BlockData) : Prop :=
  smallBase.reads j.r ∧ 0 ≤ j.raw ∧
  j.band.gainQ * ratio j.witness.m ≤ ratio j.vi * ((j.coeff:ℚ)/100000) ∧
  j.band.gainQ * (3*((j.x.hi:ℚ)/64)/2 * (1/6) * 2.42) * j.raw ≤ ratio j.vi * j.error
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
instance (j : BlockData) : Decidable j.feasible := by unfold feasible; infer_instance
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma ratio_cast (n : ℕ) : (ratio n:ℝ) = read57 n := by
  simp [read57,ratio]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma raw_eq (j : BlockData) (w : ℝ) :
    ChenLoghat.Dyn.dot (pricing w (smallBase.X j.r) (smallBase.Y j.r)) j.witness.val.e =
    w * (j.raw:ℝ) := by
  simp only [raw,ChenLoghat.Dyn.dot,Jet.dot,pricing,lift,Ticket.val,NatLoad.val,NatJet.val,
    Bool.false_eq_true,↓reduceIte,natVec,dot,Rat.cast_add,Rat.cast_mul,ratio_cast]
  ring
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma Valid.gain (h : j.Valid) : 1 ≤ j.band.gain := by
  have h₁ : (20:ℝ) < j.band.first := by
    exact_mod_cast (show 20 < j.band.first from h.ok.1.trans_lt h.ok.2.1)
  unfold Band.gain Band.gainQ
  push_cast
  rw [le_div_iff₀ (by linarith)]
  linarith
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem income (f : j.feasible) (hi : read57 j.vi ≤ v j.band.inside) (hm : 0 ≤ M)
    (hp : principalOrdered c N ∅ ≤ M) (hg : 1 ≤ j.band.gain) :
    j.band.gain * (j.witness.val.m * principalOrdered c N ∅) ≤
      v j.band.inside * (((j.coeff:ℝ)/100000)*M) := by
  have hh := (Rat.cast_le (K:=ℝ)).mpr f.2.2.1
  rw [Rat.cast_mul,Rat.cast_mul,ratio_cast,ratio_cast,← Band.gain] at hh
  push_cast at hh
  have h₀ := mul_le_mul_of_nonneg_right hi (show (0:ℝ) ≤ j.coeff/100000 by positivity)
  have h₁ : 0 ≤ j.band.gain * j.witness.val.m :=
    mul_nonneg (zero_le_one.trans hg) (ChenLoghat.Dyn.read_nn _)
  rw [←mul_assoc,←mul_assoc]
  exact (mul_le_mul_of_nonneg_left hp h₁).trans (mul_le_mul_of_nonneg_right (hh.trans h₀) hm)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem outgoing (f : j.feasible) (hi : read57 j.vi ≤ v j.band.inside) (hn : 0 < N)
    (hg : 1 ≤ j.band.gain) (hb : c.b ≤ (j.x.hi:ℝ)/64) :
    j.band.gain * ChenLoghat.Dyn.dot (pricing (multiplier c (log N)) (smallBase.X j.r)
      (smallBase.Y j.r)) j.witness.val.e ≤ v j.band.inside * (j.error * rho N) := by
  have hh := (Rat.cast_le (K:=ℝ)).mpr f.2.2.2
  rw [Rat.cast_mul,Rat.cast_mul j.band.gainQ,← Band.gain,Rat.cast_mul (ratio j.vi),ratio_cast] at hh
  norm_num at hh
  have he : exp (-(log N)/2) = rho N/6 := by
    rw [neg_div,exp_neg,exp_half,exp_log (by positivity),rho]
    ring
  have hfee : (0:ℝ) ≤ j.raw := by exact_mod_cast f.2.1
  have hr : 0 ≤ rho N := by unfold rho; positivity
  have hgain := zero_le_one.trans hg
  have h₁ := mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α:=ℝ) j.error)
  rw [raw_eq,multiplier,he]
  have hh' := mul_le_mul_of_nonneg_right (hh.trans h₁) hr
  linarith only [hh',mul_le_mul_of_nonneg_right hb
    (mul_nonneg (mul_nonneg hgain hr) hfee)]
end BlockData
end Second.Frames.Window.Deep
end
end

/- LoghatDeepSetup -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open Second.Early ShortBesselRow
open scoped Classical
variable {N p q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board} {r : ShortBesselRow}
open ChenLoghat.Dyn (read57 Ticket atomBand_iff atomBand_nodup v_atomBand mask atomBand)
open SpectralChen.Resolvent.Finite (log_bound)
open ChenLoghat (rho hS inactiveMark)
open ChenLoghat.Blend (flow1 shortPrimes charge ramp)
open ChenLoghat.WindowWide (kernel)
open SignedReflection.Targets (GRH)
open Bounds (Band)
namespace BlockData
variable {j : BlockData} {d n : ℕ} {a : Cell}
namespace Valid
variable (h : j.Valid)
include h in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma three : ∀ p ∈ j.band.P,3 ≤ p := by
  intro p hp
  exact ((h.total p).mp hp).2.1
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def screen (h : j.Valid) (a : Cell) : Board where
  window := a
  origin := j.band.Z
  endpoint := j.band.stop
  gain := fun p => Min.min 1 (adjust j.band.P p / j.band.gain)
  valid q := ⟨le_min zero_le_one
    (div_nonneg (zero_le_one.trans (adjust_at_least h.three q)) (zero_le_one.trans h.gain)),
    min_le_left _ _⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma normalize (hp : q ∈ (h.screen a).short N) :
    j.band.gain * (h.screen a).gain q = adjust j.band.P q := by
  have hi : j.first ≤ q := h.first_le ((h.screen a).short_prime _ _ hp)
    (mem_filter.mp (mem_filter.mp hp).1).2.2
  have hg := zero_lt_one.trans_le h.gain
  have hu : adjust j.band.P q ≤ j.band.gain := by
    refine adjust_bound h.three h.gain fun _ => ?_
    have h₁ : (j.band.first:ℝ) ≤ q := by
      exact_mod_cast (show j.band.first ≤ q from hi)
    have h₂ : (20:ℝ) < j.band.first := by
      exact_mod_cast (show 20 < j.band.first from h.ok.1.trans_lt h.ok.2.1)
    unfold Band.gain Band.gainQ
    push_cast
    have h₃ : 0 < (j.band.first:ℝ)-2 := by linarith only [h₂]
    rw [div_sub_one h₃.ne',div_mul_eq_mul_div,le_div_iff₀ h₃]
    linarith only [h₁]
  change j.band.gain * Min.min 1 (adjust j.band.P q / j.band.gain) = _
  rw [min_eq_right ((div_le_one hg).mpr hu),mul_div_cancel₀ _ hg.ne']
include h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma width (x : j.band.Step N d) : (1000000:ℝ) ≤ exp (x.pane.Y - x.pane.h) := by
  have hw : (1152:ℝ) ≤ j.band.x.u := by
    exact_mod_cast (show 1152 ≤ j.band.x.u from h.ok.2.2.2.2.2.2.2)
  have hx := log_bound (a:=18) (b:=1) (x:=1000000) (by decide) (by decide) (by decide +kernel)
  norm_num at hx
  rw [x.low,←log_le_iff_le_exp (by norm_num)]
  linarith only [hx,hw]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma setup (x : j.band.Step N d) :
    Setup (h.screen x.pane) N smallBase.S j.band.P j.U j.band.gain := by
  have h₂ := h.ok.1
  have h₃ := h.span
  have h₄ := h.size
  refine ⟨h.all_distinct,?_,?_,?_,?_,h.gain,fun _ hp => h.normalize hp⟩
  · intro p hp
    obtain ⟨hs,hk,hp,hd⟩ := (h.total _).mp hp
    refine ⟨hs,hk,hd,?_⟩
    simp [Family.S,smallBase]
    omega
  · intro p hp
    have hu : p ≤ 7 := by
      simp [Family.S,smallBase] at hp
      omega
    have hh := smallBase.primes p (List.mem_toFinset.mp hp)
    have hk : p ≤ j.k := by omega
    exact ⟨hh.1,hh.2,hk.trans h₃,h.cut.le.mpr hk⟩
  · exact le_trans (by exact_mod_cast (show j.U ≤ 1000000 by omega)) (h.width x)
  have hx := log_bound (a:=16) (b:=1) (x:=2097152) (by decide) (by decide) (by decide +kernel)
  norm_num at hx
  have hn := x.size
  have hN : (2097152:ℝ) ≤ N := (log_le_log_iff (by norm_num) (by positivity)).mp
    (by linarith only [hx,x.lower])
  have hN' : 2097152 ≤ N := by exact_mod_cast hN
  omega
end Valid
end BlockData
end Second.Frames.Window.Deep
end
end

/- LoghatDeepPack -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open Second.Early ShortBesselRow
open scoped Classical
variable {N p q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board} {r : ShortBesselRow}
open ChenLoghat.Dyn (read57 Ticket atomBand_iff atomBand_nodup v_atomBand mask atomBand)
open SpectralChen.Resolvent.Finite (log_bound)
open ChenLoghat (rho hS inactiveMark)
open ChenLoghat.Blend (flow1 shortPrimes charge ramp)
open ChenLoghat.WindowWide (kernel)
open SignedReflection.Targets (GRH)
open Bounds (Band)
namespace BlockData
variable {j : BlockData} {d n : ℕ} {a : Cell}
open ChenLoghat.Dyn (Plain Spectral oddList Upper Lower)
open ChenLoghat.Wide.Allowance (Plan Good)
open ChenLoghat.Wide (Cover)
open SpectralChen.Resolvent (v g)
variable {w : Plan} {lo hi G R : ℕ}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma Valid.mask_base (h : j.Valid) :
    (j.band.inside ++ smallBase.base).toFinset = mask (oddList j.k) := by
  ext p
  rw [List.mem_toFinset,h.inner.exact_mask,h.cut.le,mask,List.mem_toFinset,
    ChenLoghat.Dyn.oddList_mem (h.span.trans h.size)]
  tauto
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma Valid.base_value (h : j.Valid) :
    v (j.band.inside ++ smallBase.base) = ∏ p ∈ mask (oddList j.k), (1-g p) := by
  rw [← product_miss h.inner.nodup,h.mask_base]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
structure Rates (j : BlockData) (w : Plan) (lo hi : ℕ) : Prop where
  ok : j.Valid
  head : w.first = j.first
  volume : read57 lo ≤ (∏ p ∈ mask (oddList j.k),(1-g p)) ∧
    (∏ p ∈ mask (oddList j.k),(1-g p)) ≤ read57 hi
  bids : ∀ i : ℕ, ∃ x : Ticket, Plain (mask (oddList j.k)) true x.val ∧
    Upper lo x (w.menu i).base (w.menu i).slope (w.menu i).cost
namespace Rates
variable (f : Rates j w lo hi)
include f
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma density : read57 lo ≤ V N (exp j.band.Z) := by
  refine le_trans ?_ (f.ok.inner.minimal N)
  rw [f.ok.base_value]
  exact f.volume.1
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma allowed : Good w (exp j.band.Z) := by
  have h₁ := f.ok.ok.1
  have h₂ := f.ok.ok.2.1
  refine ⟨by rw [f.head];omega,?_,?_⟩
  · rw [f.head]
    exact lt_of_not_ge (fun hh => h₂.not_ge (f.ok.cut.le.mp hh))
  intro i
  obtain ⟨x,hp,hu⟩ := f.bids i
  rw [← f.ok.mask_base] at hp
  exact PlainRow.pays f.ok.inner hp hu (f.ok.base_value.symm ▸ f.volume.1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma starting (hlow : ∃ x : Ticket, Plain (mask (oddList j.k)) false x.val ∧ Lower lo hi x G R)
    (he : Even N) (hl : 21 ≤ log N) (hz : exp j.band.Z ≤ exp (log N/8)) :
    B .first N (exp j.band.Z) * ((G:ℝ)/1000000 - rho N * R) ≤ hS N (exp j.band.Z) 1 := by
  obtain ⟨x,hp,hu⟩ := hlow
  rw [← f.ok.mask_base] at hp
  refine PlainRow.gross f.ok.inner hp hu ?_ ?_ he hl hz
  · rw [f.ok.base_value]; exact f.volume.1
  rw [f.ok.base_value]; exact f.volume.2
end Rates
end BlockData
end Second.Frames.Window.Deep
end
end

/- LoghatDeepCap -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open Second.Early ShortBesselRow
open scoped Classical
variable {N p q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board} {r : ShortBesselRow}
open ChenLoghat.Dyn (read57 Ticket atomBand_iff atomBand_nodup v_atomBand mask atomBand)
open SpectralChen.Resolvent.Finite (log_bound)
open ChenLoghat (rho hS inactiveMark)
open ChenLoghat.Blend (flow1 shortPrimes charge ramp)
open ChenLoghat.WindowWide (kernel)
open SignedReflection.Targets (GRH)
open Bounds (Band)
namespace BlockData
variable {j : BlockData} {d n : ℕ} {a : Cell}
open SpectralChen.Resolvent.Finite (lower inverse_bound prec)
open ChenLoghat.Wide.Allowance (Plan)
open Bounds.Band
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
structure Costs where
  menu : Plan
  lo : ℕ
  hi : ℕ
  gross : ℕ
  pay : ℕ
  aq : ℕ
  dq : ℕ
  ia : ℕ
  id' : ℕ
  Q : ℕ
  τ : ℕ
  index : ℕ
  endpoint : ℕ
  sum : ℕ
  reserve : ℕ
  cash : ℕ
  κ : ℕ
  δ : ℕ
  target : ℕ
  bound : ℕ
namespace Costs
variable {u : Costs} {i : ℕ}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def base (u : Costs) : ℝ := ((u.aq:ℝ)+u.ia)/20000000000 + (u.τ:ℝ)/1000000
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def rate (u : Costs) : ℝ := ((u.dq:ℝ)+u.id')/20000000000
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def start (u : Costs) : ℝ := (u.gross:ℝ)/1000000
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def margin (u : Costs) : ℝ := (u.δ:ℝ)/1000000000000
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def weight (u : Costs) : ℝ := (u.κ:ℝ)/1000000000
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def slot (j : BlockData) (d : ℕ) := j.coeff * j.x.due (d-j.x.lo)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def size (u : Costs) (j : BlockData) := (j.error+u.reserve)*600000000000
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def check (u : Costs) (j : BlockData) :=
  decide (20*u.cash ≤ j.vo) &&
    (List.range' j.x.lo (j.x.hi+1-j.x.lo)).all (fun d =>
      decide (slot j d ≤ u.cash ∧
        u.size j * prec ≤ (u.cash-slot j d)*lower (d-1) 128))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem reserve_bound (x : j.band.Step N d) (hc : u.check j = true) :
    (u.reserve:ℝ) * rho N + j.band.due N d ≤ (u.cash:ℝ)/100000000000 := by
  rw [check,Bool.and_eq_true] at hc
  have hd : j.x.lo ≤ d := x.start
  have hu : d ≤ j.x.hi := x.stop
  have hm : d ∈ List.range' j.x.lo (j.x.hi+1-j.x.lo) := by simp; omega
  have h := List.all_eq_true.mp hc.2 d hm
  rw [decide_eq_true_eq] at h
  have h₁ := inverse_bound (a:=d-1) (b:=128) (by decide) h.2
  have he : exp (-(log N/2)) ≤ exp (-((↑(d-1:ℕ):ℝ)/128)) := by
    apply exp_le_exp.mpr
    have := x.ok.size
    have := x.start
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    linarith only [x.lo]
  have hn := x.size
  rw [exp_neg,exp_half,exp_log (by positivity)] at he
  rw [Nat.cast_sub h.1] at h₁
  have h₂ := mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ u.size j)
  unfold slot size at h₁
  unfold size at h₂
  push_cast at h₁ h₂
  unfold due value price
  simp only [BlockData.band]
  rw [rho,div_eq_mul_inv]
  linarith only [h₁,h₂]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem under (x : j.band.Step N d) (hc : u.check j = true) :
    2*j.band.due N d ≤ read57 j.vo := by
  have h := reserve_bound x hc
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  have h₀ : 20*(u.cash:ℝ) ≤ j.vo := by exact_mod_cast hc.1
  have ha : 0 ≤ (u.reserve:ℝ)*rho N := by unfold rho; positivity
  norm_num [read57,ChenLoghat.Dyn.unit57]
  linarith only [h,h₀,ha]
end Costs
end BlockData
end Second.Frames.Window.Deep
end
end

/- LoghatDeepQuota -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open Bounds (unscale)
open SpectralChen.Resolvent (v)
open ChenLoghat (inactiveMark)
open SpectralChen.Resolvent (g g_pos)
open ChenLoghat.Wide.Mixed (poly poly_zero poly_sandwich main)
open scoped Classical
variable {p q n m N : ℕ} {s : Finset ℕ} {P : List ℕ} {c : Board}
open SpectralChen.Intervals.Rows.Ordered.Cell (Triple)
open ChenLoghat.Blend (shadow flow1)
open ChenLoghat.WindowWide (kernel)
set_option maxHeartbeats 2100000 in
lemma liveTrial_eq (hN : 0 < N) (hs : ∀ p ∈ s, 3 ≤ p)
    (hP : ∀ p ∈ P, 3 ≤ p) (c : Board) :
    c.L N (liveTrial N s P) = baseAlpha s N * ((N:ℝ)/6) / retain N P *
      eval c N s (fun n => kept N n P) := by
  have ha := alpha_pos N hs
  have hR := retain_pos N hP
  unfold Board.L eval
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hn : Cell.prod i ≤ N
  · unfold liveTrial maskedWeight
    simp only [hn,true_and]
    split
    · field_simp
    simp
  rw [c.density_zero hN (not_le.mp hn).le]
  simp [maskedWeight,c.density_zero hN (not_le.mp hn).le]
set_option maxHeartbeats 2100000 in
lemma sum_lives {U : ℕ} {cap : ℝ} (h : Setup c N s P U cap) (hN : 0 < N) :
    (∑ q ∈ c.short N, flow1 c.window q (liveBill c N s P q)) =
      cap * (baseAlpha s N * ((N:ℝ)/6) / retain N P *
        eval c N s (fun n => kept N n P)) := by
  rw [←liveTrial_eq hN (fun _ hp => (h.base _ hp).2.1) h.three c,Board.expand,mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [←mul_assoc,h.repr q hq]
  simp only [liveBill,flow1,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
variable {a : Board} {U : ℕ} {cap E : ℝ}
variable {K D I : List ℕ}
set_option maxHeartbeats 2100000 in
theorem calibrated_live (hn : 4 ≤ N) (h : Setup a N K.toFinset (D++I) U cap)
    (hi : (I++K).Nodup)
    (hf : ∀ p, p ∈ I++K ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ a.z) (he : 2*E ≤ v D)
    (hx : cap * eval a N K.toFinset (fun n => kept N n (D++I)) ≤ v I * E) :
    (∑ q ∈ a.short N, flow1 a.window q (liveBill a N K.toFinset (D++I) q)) ≤
      B .first N a.z * (E + inactiveMark N D.toFinset / 2) := by
  have hd := (List.nodup_append.mp h.unique).1
  have hD : ∀ p ∈ D, 3 ≤ p := fun p hp => h.three p (List.mem_append_left I hp)
  have hDI := retain_pos N h.three
  have h₁ := retain_pos N hD
  have hα := alpha_pos N (s:=K.toFinset) (fun _ hp => (h.base _ hp).2.1)
  have h₂ := Bounds.unscale N D hi hf
  have h₃ : baseAlpha K.toFinset N * ((N:ℝ)/6) / retain N (D++I) * (v I * E) =
      B .first N a.z * (E / retain N D) := by
    rw [B]
    field_simp
    linear_combination E*h₂
  rw [sum_lives h (by omega),mul_left_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (extra N hd hD he) (B_pos hn _ _).le)
  exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq h₃
end Second.Frames.Window.Deep
end
end

/- LoghatDeepRecips -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance.SquareSum
open Real Finset SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent.Finite (lower lower_le prec prec_pos)
open SignedReflection.Reciprocal.Micro SignedReflection.Reciprocal.Micro.Joint
open SignedReflection.Reciprocal.Micro.Joint.Beam (supply rawEx Sheet)
open scoped Classical
variable {N p q i j a b K Q L T : ℕ} {z y : ℝ} {s : Finset ℕ} {t : Line}
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 32768 in
def unitCharge (i : ℕ) : ℕ :=
  (rawEx i*prec+(lower i 64-prec-1))/(lower i 64-prec)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 32768 in
def RangeBill (a b K : ℕ) : Prop :=
  96 ≤ a ∧ b ≤ 1042 ∧ (∀ i ∈ Ico a b, prec < lower i 64) ∧
    ∑ i ∈ Ico a b,unitCharge i ≤ K
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 32768 in
instance : Decidable (RangeBill a b K) := by unfold RangeBill; infer_instance
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 32768 in
lemma termwise (hp : p.Prime) (hi : bin p = i) :
    1/((p:ℝ)*(p-1)) * ((lower i 64:ℝ) - prec) ≤ (1/(p:ℝ))*prec := by
  have hb := (bin_exp hp).1
  rw [hi] at hb
  have hc := (lower_le i (by decide : 0 < 64)).trans
    (mul_le_mul_of_nonneg_left hb.le prec_pos.le)
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have h₁ : 0 < (p:ℝ)-1 := sub_pos.mpr hp'
  rw [←div_div,div_mul_eq_mul_div,div_le_iff₀ h₁, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hc]) (by positivity)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 32768 in
lemma slice (hi : 96 ≤ i) (hu : i < 1042) (hl : prec < lower i 64)
    (s : Finset ℕ) (hs : ∀ p ∈ s,p.Prime ∧ bin p=i) :
    (∑ p ∈ s,1/((p:ℝ)*(p-1))) ≤ (unitCharge i:ℝ)/E := by
  have he := E_pos
  have hden : 0 < (lower i 64:ℝ)-prec := sub_pos.mpr (Nat.cast_lt.mpr hl)
  apply le_of_mul_le_mul_right _ hden
  rw [sum_mul]
  refine (sum_le_sum (fun p hp => termwise (hs p hp).1 (hs p hp).2)).trans ?_
  rw [←sum_mul]
  refine (mul_le_mul_of_nonneg_right (supply hi hu s hs) prec_pos.le).trans ?_
  have h₁ : rawEx i * prec ≤ unitCharge i*(lower i 64-prec) :=
    Sheet.ceiling (Nat.sub_pos_of_lt hl)
  have h₂ := (Nat.cast_le (α:=ℝ)).mpr h₁
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hl.le] at h₂
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h₂ he.le
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 32768 in
lemma RangeBill.sum (h : RangeBill a b K)
    (hs : ∀ p ∈ s,p.Prime ∧ bin p ∈ Ico a b) :
    (∑ p ∈ s,1/((p:ℝ)*(p-1))) ≤ (K:ℝ)/E := by
  have he := E_pos
  refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le.mpr h.2.2.2) he.le)
  rw [←sum_fiberwise_of_maps_to (g:=bin) (fun p hp => (hs p hp).2),Nat.cast_sum,sum_div]
  refine sum_le_sum fun i hi => slice (h.1.trans (mem_Ico.mp hi).1)
    ((mem_Ico.mp hi).2.trans_le h.2.1) (h.2.2.1 i hi) _ ?_
  intro p hp
  exact ⟨(hs _ (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 32768 in
lemma interval (hp : p.Prime) (hl : exp (a/64) < (p:ℝ)) (hu : (p:ℝ) ≤ exp (b/64)) :
    bin p ∈ Ico a b := by
  have hpos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have h₁ := (lt_log_iff_exp_lt hpos).mpr hl
  have h₂ := (log_le_iff_le_exp hpos).mpr hu
  obtain ⟨hx,hy⟩ := bin_log hp
  have h₃ : a < bin p+1 := by
    exact_mod_cast (show (a:ℝ) < ((bin p+1:ℕ):ℝ) by push_cast; linarith)
  have h₄ : bin p < b := by exact_mod_cast (show (bin p:ℝ) < b by linarith)
  exact mem_Ico.mpr ⟨by omega,h₄⟩
end ChenLoghat.Wide.Allowance.SquareSum
end
end

/- LoghatDeepSmall -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance.SquareSum
open Real Finset SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent.Finite (lower lower_le prec prec_pos)
open SignedReflection.Reciprocal.Micro SignedReflection.Reciprocal.Micro.Joint
open SignedReflection.Reciprocal.Micro.Joint.Beam (supply rawEx Sheet)
open scoped Classical
variable {N p q i j a b K Q L T : ℕ} {z y : ℝ} {s : Finset ℕ} {t : Line}
variable {A D : ℕ}
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 32768 in
def Check (t : Line) (K b Q A D : ℕ) : Prop :=
  t.base*K ≤ A*10000000000 ∧
    Q*(2*t.slope*b + 64*t.cost) ≤ 64*D
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 32768 in
instance : Decidable (Check t K b Q A D) := by unfold Check; infer_instance
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 32768 in
lemma charge_one (ht : t.pays z) (hl : 21 ≤ log N) (hz : z ≤ exp (log N/8))
    (hz₀ : 11 ≤ z) (hp : p.Prime) (h₁ : z < p)
    (h₂ : log p ≤ (b:ℝ)/64) (h₃ : (b:ℝ)/64 ≤ log N/2) :
    hS N z (sq p) ≤ B .first N z * (((t.base:ℝ)/10000000000)*(1/((p:ℝ)*(p-1))) +
      rho N * ((t.slope*(2*((b:ℝ)/64))+t.cost)/10000000000)) := by
  have hu : 11 ≤ p := by exact_mod_cast hz₀.trans h₁.le
  have hh := ht (m:=p^2) hl hz hp hu h₁ (h₂.trans h₃) (Or.inr rfl)
  have φ : (p^2).totient = p*(p-1) := by simpa using Nat.totient_prime_pow_succ hp 1
  rw [φ,Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one,Nat.cast_pow,log_pow] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
    (B_pos (le_trans (by decide) (start_size hl)) _ _).le)
  · exact le_of_eq (by ring)
  apply mul_le_mul_of_nonneg_left _ (by unfold rho; positivity)
  norm_num only [Nat.cast_ofNat]
  gcongr
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 32768 in
lemma checked (ht : t.pays z) (hc : Check t K b Q A D)
    (hl : 21 ≤ log N) (hz : z ≤ exp (log N/8)) (hz₀ : 11 ≤ z)
    (h₁ : exp (a/64) ≤ z) (h₂ : (Q:ℝ) ≤ exp (b/64)) (h₃ : (b:ℝ)/64 ≤ log N/2)
    (h : RangeBill a b K) (s : Finset ℕ) (hs : ∀ p ∈ s,p.Prime ∧ z < p ∧ p < Q) :
    (∑ p ∈ s,hS N z (sq p)) ≤ bill N z A D := by
  have hq (p : ℕ) (hp : p ∈ s) : (p:ℝ) ≤ exp (b/64) :=
    (Nat.cast_le.mpr (hs p hp).2.2.le).trans h₂
  have hh := h.sum (s:=s) (fun p hp => ⟨(hs p hp).1,
    interval (hs p hp).1 (h₁.trans_lt (hs p hp).2.1) (hq p hp)⟩)
  have he (p : ℕ) (hp : p ∈ s) := charge_one ht hl hz hz₀ (hs p hp).1 (hs p hp).2.1
    ((log_le_iff_le_exp (Nat.cast_pos.mpr (hs p hp).1.pos)).mpr (hq p hp)) h₃
  have hs' : s ⊆ range Q := fun _ hp => mem_range.mpr (hs _ hp).2.2
  have hcard : (s.card:ℝ) ≤ Q := by exact_mod_cast (card_le_card hs').trans_eq (card_range _)
  refine (sum_le_sum he).trans ?_
  rw [←mul_sum,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,bill]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
    (B_pos (le_trans (by decide) (start_size hl)) _ _).le
  · apply (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ t.base/10000000000)).trans
    have ha : (t.base:ℝ)*K ≤ A*10000000000 := by exact_mod_cast hc.1
    change (t.base:ℝ)/10000000000 * (K/((10000000000:ℕ):ℝ)) ≤ _
    push_cast
    linarith only [ha]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold rho; positivity)
  apply (mul_le_mul_of_nonneg_right hcard (by positivity :
    0 ≤ ((t.slope:ℝ)*(2*((b:ℝ)/64))+t.cost)/10000000000)).trans
  have hd : (Q:ℝ)*(2*t.slope*b + 64*t.cost) ≤ 64*D := by exact_mod_cast hc.2
  linarith only [hd]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 32768 in
lemma small (ht : t.pays z) (hc : Check t K b Q A D)
    (hl : 46 ≤ log N) (hz : z ≤ exp (log N/8)) (hz₀ : 11 ≤ z)
    (h₁ : exp (a/64) ≤ z) (h₂ : Q*prec ≤ lower b 64)
    (h : RangeBill a b K) (y : ℝ) :
    (∑ p ∈ (band N z y).filter (fun q => q < Q), hS N z (sq p)) ≤ bill N z A D := by
  have hQ : (Q:ℝ) ≤ exp (b/64) := by
    apply le_of_mul_le_mul_left _ prec_pos
    rw [mul_comm]
    refine le_trans ?_ (lower_le b (by decide : 0 < 64))
    exact_mod_cast h₂
  have hb : (b:ℝ) ≤ 1042 := by exact_mod_cast h.2.1
  refine checked ht hc (by linarith) hz hz₀ h₁ hQ (by linarith) h _ ?_
  intro p hp
  obtain ⟨hp,hq⟩ := mem_filter.mp hp
  exact ⟨(mem_filter.mp (mem_filter.mp hp).1).2.1, (mem_filter.mp (mem_filter.mp hp).1).2.2, hq⟩
end ChenLoghat.Wide.Allowance.SquareSum
end
end

/- Shared disjoint square ranges -/
section
namespace ChenLoghat.Wide.Allowance.SquareSum
open Finset
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
lemma RangeBill.glue {a b c K L : ℕ} (h : RangeBill a b K) (g : RangeBill b c L)
    (hab : a ≤ b) (hbc : b ≤ c) : RangeBill a c (K + L) := by
  obtain ⟨ha,_,hu,hs⟩ := h
  obtain ⟨_,hc,hv,ht⟩ := g
  refine ⟨ha,hc,?_,?_⟩
  · intro i hi
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    rcases lt_or_ge i b with hi|hi
    · exact hu i (mem_Ico.mpr ⟨h₁,hi⟩)
    exact hv i (mem_Ico.mpr ⟨hi,h₂⟩)
  · rw [← sum_Ico_consecutive unitCharge hab hbc]
    exact Nat.add_le_add hs ht
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
private theorem blockFee336 : RangeBill 336 368 3979652 := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
private theorem blockFee368 : RangeBill 368 400 1966426 := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
private theorem blockFee400 : RangeBill 400 432 1148154 := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
private theorem blockFee432 : RangeBill 432 464 645879 := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
private theorem blockFee464 : RangeBill 464 496 384998 := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
private theorem blockFee496 : RangeBill 496 528 213530 := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
private theorem blockFee528 : RangeBill 528 560 120979 := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
private theorem blockFee560 : RangeBill 560 592 69791 := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
private theorem blockFee592 : RangeBill 592 752 88398 := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
private theorem blockFee752 : RangeBill 752 796 3298 := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
private theorem blockFee796 : RangeBill 796 885 2358 := by
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
theorem paid148 : RangeBill 592 885 94054 := (blockFee592.glue (blockFee752.glue blockFee796 (by decide) (by decide)) (by decide) (by decide))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
theorem paid140 : RangeBill 560 885 163845 := (blockFee560.glue paid148 (by decide) (by decide))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
theorem paid132 : RangeBill 528 885 284824 := (blockFee528.glue paid140 (by decide) (by decide))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
theorem paid124 : RangeBill 496 885 498354 := (blockFee496.glue paid132 (by decide) (by decide))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
theorem paid116 : RangeBill 464 885 883352 := (blockFee464.glue paid124 (by decide) (by decide))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
theorem paid108 : RangeBill 432 885 1529231 := (blockFee432.glue paid116 (by decide) (by decide))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
theorem paid100 : RangeBill 400 885 2677385 := (blockFee400.glue paid108 (by decide) (by decide))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
theorem paid92 : RangeBill 368 796 4641453 := (blockFee368.glue (blockFee400.glue (blockFee432.glue (blockFee464.glue (blockFee496.glue (blockFee528.glue (blockFee560.glue (blockFee592.glue blockFee752 (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
theorem paid84 : RangeBill 336 752 8617807 := (blockFee336.glue (blockFee368.glue (blockFee400.glue (blockFee432.glue (blockFee464.glue (blockFee496.glue (blockFee528.glue (blockFee560.glue blockFee592 (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
end ChenLoghat.Wide.Allowance.SquareSum
end

/- Wide57Range -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
open Real Finset ChenLoghat SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {K a b k : ℕ} {s : Finset ℕ} {c : Cell}
set_option maxHeartbeats 1800000 in
theorem range_bound57 (G : GRH) (hs : Above s K) (hK : 1320 ≤ K+a) (h : a ≤ b) :
    (∑ i ∈ Ico a b, mass s K i) ≤ (∑ i ∈ Ico a b, (price (K+i):ℝ)) + 600000 := by
  have hl : (1320:ℝ) ≤ K+a := by exact_mod_cast hK
  have hb : (a:ℝ) ≤ b := by exact_mod_cast h
  have hu : 1320/64 ≤ ((K:ℝ)+a)/64 := by linarith [Nat.cast_nonneg (α:=ℝ) a]
  have hv : ((K:ℝ)+a)/64 ≤ ((K:ℝ)+b)/64 := by linarith
  rw [mass_range hs]
  have hh' : (30000:ℝ) ≤ exp (1320/64/2) := by
    have hr := WindowWide.Space.interval_low (u:=660) (n:=30000) (k:=14)
      (by decide) (by decide +kernel)
    norm_num at hr ⊢
    exact hr
  have hh := SignedReflection.Reciprocal.S09.t2_thresholds G (by linarith) hv
    (by norm_num) (by norm_num) hu (hu.trans hv) (by norm_num) (by norm_num) hh' hh'
    (s.filter (fun p => bin p-K ∈ Ico a b)) (by
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨ha,hb⟩ := mem_Ico.mp he
      obtain ⟨hp,hy⟩ := hs p hp
      have h₁ : (K:ℝ)+a ≤ bin p := by exact_mod_cast (by omega : K+a ≤ bin p)
      have h₂ : (bin p:ℝ)+1 ≤ K+(b:ℝ) := by exact_mod_cast (by omega : bin p+1 ≤ K+b)
      exact ⟨hp,(exp_le_exp.mpr (by linarith)).trans (bin_exp hp).1.le,
        (bin_exp hp).2.trans (exp_le_exp.mpr (by linarith))⟩)
  apply (mul_le_mul_of_nonneg_right hh E_pos.le).trans
  have hu' : ((K:ℝ)+a)/64 ≠ 0 := by linarith
  have hv' : ((K:ℝ)+b)/64 ≠ 0 := by linarith
  rw [Real.log_div hv' hu',add_mul]
  exact add_le_add (price_sum (by omega : 0 < K+a) h) (by norm_num [E])
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
end

/- Wide57Ramp -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
open Real Finset ChenLoghat SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
namespace Span
def error57 (a : ℕ) := if 1320 ≤ a then 600000 else errorAt a
def grid57 (a : ℕ) : Grid := ⟨fun i => coeff (a+i),1042-a,error57 a⟩
def ramp57 (a h : ℕ) : Grid := ⟨rate a h,1042-a,error57 a⟩
theorem unweighted57 {a : ℕ} {s : Finset ℕ} (g : GRH) (ha : 96 ≤ a) (hs : Above s a) :
    (unweighted s a).Bound (grid57 a) := by
  by_cases h : 1320 ≤ a
  · intro i j hij
    by_cases hj : j ≤ 1042-a
    · have he : j=0 := by omega
      subst j
      rw [Ico_eq_empty_of_le (Nat.zero_le i),sum_empty]
      rw [ite_eq_left (Nat.zero_le _)]
    have hb := range_bound57 g hs (a:=i) (by omega) hij
    rw [sum_sub_distrib]
    simp only [same]
    rw [sub_le_iff_le_add]
    refine hb.trans ?_
    rw [add_comm]
    apply add_le_add
    · simp [grid57,error57,h,hj]
    · refine le_of_eq (sum_congr rfl fun k hk => ?_)
      change (price (a+k):ℝ) = (coeff (a+k):ℝ)
      rw [coeff,ite_eq_right (by omega : ¬a+k<1042)]
  · have hh : grid57 a = grid a := by simp [grid57,error57,h,grid]
    rw [hh]
    exact unweighted_bound g ha hs
theorem ramp57_bound {x : Source} {a h : ℕ} {s : Finset ℕ}
    (hc : (unweighted s a).Bound (grid57 a)) (hh : 0<h)
    (hw : ∀ i, (h:ℝ)*x.value i ≤ (min h (i+1):ℕ)*(unweighted s a).value i) :
    x.Bound (ramp57 a h) := by
  intro j k _
  let f := fun i => (unweighted s a).value i - (coeff (a+i):ℝ)
  have hp : 0<(h:ℝ) := by exact_mod_cast hh
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  have ht (i : ℕ) : (h:ℝ)*(x.value i-(ramp57 a h).coeff i) ≤ (min h (i+1):ℕ)*f i := by
    change (h:ℝ)*(x.value i-rate a h i) ≤ (min h (i+1):ℕ)*((unweighted s a).value i-(coeff (a+i):ℝ))
    rw [mul_sub,mul_sub]
    exact sub_le_sub (hw i) (floor_rate hh)
  apply (sum_le_sum (fun i _ => ht i)).trans
  exact ramp_cost (by split <;> positivity) (fun m _ hm => hc m k hm)
end Span
namespace Sheet
variable {x : Sheet} {c : Cell}
def deepR (x : Sheet) := Span.ramp57 x.u x.h
theorem bound_deepR (g : GRH) (hx : x.Broad) (hc : Follows x c) : (x.longs c).Bound x.deepR := by
  refine Span.ramp57_bound (Span.unweighted57 g hx.2.2.1 (above_r hc)) hx.2.2.2.1 ?_
  intro i
  simp only [Source.value,longs,Span.unweighted,mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hpr,hb⟩ := group_spec (above_r hc) hp
  have hh : 0 < (x.h:ℝ) := by exact_mod_cast hx.2.2.2.1
  have hw := (le_div_iff₀ hh).mp (ramp_le hc hpr hb)
  refine le_trans (le_of_eq (by ring : (x.h:ℝ)*(E*c.G (log p)/p) =
    (c.G (log p)*x.h)*(1/(p:ℝ)*E))) ?_
  exact mul_le_mul_of_nonneg_right hw (mul_nonneg (by positivity) E_pos.le)
end Sheet
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
end

/- Wide57Billing -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam.Sheet
open Real Finset ChenLoghat ChenLoghat.WindowWide SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Targets
variable {x : Sheet} {k d : ℕ}
def qDepth (x : Sheet) := x.farQ.fast x.n
def rDepth (x : Sheet) := x.deepR.fast x.n
def rrDepth (x : Sheet) := top (x.rDepth (x.rDepth x.L)) (x.rDepth (x.rDepth x.H))
def rqDepth (x : Sheet) := top (x.rDepth (x.qDepth x.L)) (x.rDepth (x.qDepth x.H))
def quoteDepth (x : Sheet) (k : ℕ) := x.qDepth x.rrDepth k + 3*x.rDepth x.rqDepth k
def DepthReady (x : Sheet) :=
  x.farQ.Ready x.n x.L ∧ x.farQ.Ready x.n x.H ∧ x.deepR.Ready x.n x.L ∧ x.deepR.Ready x.n x.H ∧
  x.deepR.Ready x.n (x.qDepth x.L) ∧ x.deepR.Ready x.n (x.qDepth x.H) ∧
  x.deepR.Ready x.n (x.rDepth x.L) ∧ x.deepR.Ready x.n (x.rDepth x.H) ∧
  x.farQ.Ready x.n x.rrDepth ∧ x.deepR.Ready x.n x.rqDepth
theorem quoteDepth_eq (h : x.DepthReady) (hk : k<x.n) :
    budget x.farQ x.deepR x.L x.H k = x.quoteDepth k := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := h
  have xl : Align x.n x.L x.L := Align.same _ _
  have xu : Align x.n x.H x.H := Align.same _ _
  have hq : Align x.n
      (x.farQ.run (fun t => max (x.deepR.run (x.deepR.run x.L) t) (x.deepR.run (x.deepR.run x.H) t)))
      (x.qDepth x.rrDepth) :=
    ((((xl.run c).run g).sup ((xu.run d).run h)).run i)
  have hr : Align x.n
      (x.deepR.run (fun t => max (x.deepR.run (x.farQ.run x.L) t) (x.deepR.run (x.farQ.run x.H) t)))
      (x.rDepth x.rqDepth) :=
    ((((xl.run a).run e).sup ((xu.run b).run f)).run j)
  exact congrArg₂ Nat.add (hq k hk) (congrArg (3 * ·) (hr k hk))
def DepthPrices (x : Sheet) := ∀ i : Fin (x.hi-x.lo+1),
    3*(x.lo+i.val)*x.quoteDepth (x.lo+i.val-x.a-x.u-x.u)*1000000 ≤ 8*64*E^4*x.due i.val
structure VerifiedDepth (x : Sheet) : Prop where
  legal : x.Broad
  fees : x.DepthReady
  pays : x.DepthPrices
theorem VerifiedDepth.pay (h : x.VerifiedDepth) (hd : x.lo ≤ d) (hd' : d ≤ x.hi) :
    3*d*budget x.farQ x.deepR x.L x.H (d-x.a-x.u-x.u)*1000000 ≤ 8*64*E^4*x.due (d-x.lo) := by
  have hp := h.pays ⟨d-x.lo,by omega⟩
  simp only [show x.lo+(d-x.lo)=d by omega] at hp
  rw [quoteDepth_eq h.fees (by unfold n;omega)]
  exact hp
variable {N v : ℕ}
theorem VerifiedDepth.primary (h : x.VerifiedDepth) (hv : Checked x.C x.low x.high v)
    (g : GRH) (hN : 0 < N) (c : Cell) (hc : Follows x c)
    (hd : x.lo ≤ d) (hd' : d ≤ x.hi) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N ((x.z:ℝ)/16) ((x.k:ℝ)/64),
      μ q = if q ≤ x.U then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N ((x.z:ℝ)/16) ((x.k:ℝ)/64),
      μ q * Blend.flow1 c q (fun m => WindowWide.kernel c.b ((m:ℝ)/N))) ≤
      (x.due (d-x.lo):ℝ)/1000000 := by
  have hbc : c.b ≤ (x.C:ℝ) := by
    have h' := hd'.trans h.legal.2.2.2.2
    have h₁ : (d:ℝ) ≤ 64*x.C := by exact_mod_cast h'
    linarith
  refine normalized E_pos c.bpos.le hb ?_ (h.pay hd hd')
  rw [tri_eq (x:=x) N c μ hμ]
  exact hv.total hN c.bpos hbc (bound_q g h.legal N) (bound_deepR g h.legal hc)
    (above_q x N) (above_r hc) h.fees.1.1 h.fees.2.1.1 hi hl
end SignedReflection.Reciprocal.Micro.Joint.Beam.Sheet
end
end

/- LoghatDeepSource -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open Second.Early ShortBesselRow
open scoped Classical
variable {N p q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board} {r : ShortBesselRow}
open ChenLoghat.Dyn (read57 Ticket atomBand_iff atomBand_nodup v_atomBand mask atomBand)
open SpectralChen.Resolvent.Finite (log_bound)
open ChenLoghat (rho hS inactiveMark)
open ChenLoghat.Blend (flow1 shortPrimes charge ramp)
open ChenLoghat.WindowWide (kernel)
open SignedReflection.Targets (GRH)
open Bounds (Band)
namespace BlockData
variable {j : BlockData} {d n : ℕ} {a : Cell}
open SignedReflection.Reciprocal.Micro.Joint.Beam (Checked)
open ChenLoghat.Blend (flow1_nonneg shadow)
open ChenLoghat.WindowWide (kernel_nonneg)
namespace Valid
variable (h : j.Valid) (x : j.band.Step N d)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma primary_bound (a : Cell) (N : ℕ) :
    (h.screen a).L N (fun _ => 1) / ((N:ℝ)/6) ≤
    1.5*a.b/N * (∑ q ∈ (h.screen a).short N,
      (fun _ : ℕ => (1:ℝ)) q * flow1 a q (fun m => kernel a.b ((m:ℝ)/N))) := by
  rw [Board.expand,sum_div,mul_sum]
  refine sum_le_sum fun p _ => ?_
  have hh : 0 ≤ flow1 a p (fun m => kernel a.b ((m:ℝ)/N)) :=
    flow1_nonneg a (fun _ => kernel_nonneg a.bmin.le _) _
  have he : 0 ≤ 1.5*a.b/N := by have := a.bpos; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ((h.screen a).valid p).2 hh) he)
  change (h.screen a).gain p * flow1 a p (shadow a N (fun _ => 1)) / ((N:ℝ)/6) ≤ _
  apply le_of_eq
  simp only [flow1,ChenLoghat.Blend.shadow,mul_one,mul_sum,sum_div]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma primary (g : GRH) (hv : j.x.VerifiedDepth)
    (hc : ∃ n : ℕ, Checked j.x.C j.x.low j.x.high n) :
    principalOrdered (h.screen x.pane) N ∅ ≤ j.band.price d := by
  obtain ⟨k,hk⟩ := hc
  have hn := x.size
  apply principalOrdered_le
  apply (h.primary_bound x.pane N).trans
  refine hv.primary hk g (by omega) x.pane x.follows x.start x.stop le_rfl x.hi x.lo
    (fun _ => 1) ?_
  intro q hq
  have hp := ((h.screen x.pane).short_prime N q hq).pos
  rw [show j.x.U = 0 from h.ok.2.2.2.2.2.1,ite_eq_right (not_le.mpr hp)]
include h x
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma marks : j.band.outside.toFinset ⊆ outer N (exp j.band.Z) ∧
    ∀ q ∈ j.band.outside.toFinset, log q ≤ x.pane.Y-x.pane.h := by
  have hq (q : ℕ) (hq : q ∈ j.band.outside.toFinset) :
      q.Prime ∧ 3 ≤ q ∧ j.k < q ∧ q ≤ j.U :=
    (atomBand_iff h.size).mp (List.mem_toFinset.mp hq)
  constructor
  · intro p hp
    obtain ⟨h₁,_,h₂,h₃⟩ := hq p hp
    have := (h.setup x).limit
    have := h.ok.1
    have := h.span
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),h₁,
      lt_of_not_ge (fun hh => h₂.not_ge (h.cut.le.mp hh))⟩
  intro p hp
  obtain ⟨h₁,_,_,h₂⟩ := hq p hp
  exact (log_le_iff_le_exp (Nat.cast_pos.mpr h₁.pos)).mpr
    ((Nat.cast_le.mpr h₂).trans (h.setup x).cut)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma cutoff :
    1 ≤ exp j.band.Z ∧ exp j.band.Z ≤ exp (x.pane.Y-x.pane.h) ∧
    3*(N:ℝ)/4 ≤ exp j.band.Z * exp (x.pane.Y-x.pane.h)^3 := by
  rw [x.low]
  have hn : 0 < N := by have := x.size; omega
  refine ⟨by linarith only [h.minimum],exp_le_exp.mpr x.ok.cutoff,?_⟩
  rw [←exp_nat_mul,←exp_add,←log_le_iff_le_exp (by positivity),
    log_div (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    show (4:ℝ)=2^2 by norm_num,Real.log_pow]
  push_cast
  linarith only [log_three_lt_d9,log_two_gt_d9,x.ok.final,x.hi,x.ceiling]
end Valid
end BlockData
end Second.Frames.Window.Deep
end
end

/- LoghatDeepRail -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open Second.Early ShortBesselRow
open scoped Classical
variable {N p q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board} {r : ShortBesselRow}
open ChenLoghat.Dyn (read57 Ticket atomBand_iff atomBand_nodup v_atomBand mask atomBand)
open SpectralChen.Resolvent.Finite (log_bound)
open ChenLoghat (rho hS inactiveMark)
open ChenLoghat.Blend (flow1 shortPrimes charge ramp)
open ChenLoghat.WindowWide (kernel)
open SignedReflection.Targets (GRH)
open Bounds (Band)
namespace BlockData
variable {j : BlockData} {d n : ℕ} {a : Cell}
open SignedReflection.Reciprocal.Micro.Joint.Beam (Checked)
open SpectralChen.Intervals.Fourier (mass spacing)
open ChenLoghat.Dyn (Spectral)
open Bounds.Band (Step)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
structure Reflects (j : BlockData) : Prop where
  ok : j.Valid
  feasible : j.feasible
  inner : read57 j.vi ≤ (∏ p ∈ mask (atomBand 7 j.k),(1-g p))
  outer : read57 j.vo ≤ (∏ p ∈ mask (atomBand j.k j.U),(1-g p))
  policy : Spectral (mask (atomBand 7 j.U)) j.witness.val
  prices : j.x.VerifiedDepth
  beam : ∃ n : ℕ, Checked j.x.C j.x.low j.x.high n
  kernel : ∀ c : Cell, GRH → c.Y = j.band.y → c.h = j.band.h → c.hi ≤ j.band.peak → c.Y ≤ c.U →
    ∀ d : ℕ, c.T5 d (j.r.H:ℝ) (j.r.C:ℝ)
  mass_le : GRH → ∀ N : ℕ, SpectralChen.Intervals.Fourier.mass (shortPrimes N j.band.Z j.band.stop) ≤ (j.r.S:ℝ)
  spacing_le : GRH → ∀ N : ℕ, spacing (shortPrimes N j.band.Z j.band.stop) ⌊exp j.band.stop⌋₊ ≤
    (j.r.T:ℝ)*exp j.band.stop
namespace Reflects
variable (f : j.Reflects) (x : j.band.Step N d)
include f
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma location : j.band.stop = (j.r.endLog:ℝ) := by
  change (j.x.k:ℝ)/64 = _
  unfold ShortBesselRow.endLog
  rw [f.ok.ok.2.2.2.2.2.2.1]
  push_cast
  rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma inner_value : read57 j.vi ≤ v j.band.inside := by
  change read57 j.vi ≤ v ((atomBand 7 j.k).map ChenLoghat.Dyn.Atom.p)
  rw [v_atomBand]
  exact f.inner
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma outer_value : read57 j.vo ≤ v j.band.outside := by
  change read57 j.vo ≤ v ((atomBand j.k j.U).map ChenLoghat.Dyn.Atom.p)
  rw [v_atomBand]
  exact f.outer
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem total (g : GRH) :
    j.band.gain * eval (f.ok.screen x.pane) N smallBase.S (fun n => kept N n j.band.P) ≤
      v j.band.inside * j.band.due N d := by
  have hn : 0 < N := by have := x.size; omega
  let w := f.ok.screen x.pane
  have hu : 1 ≤ j.U := by have := f.ok.ok.1; have := f.ok.span; omega
  have hs := f.ok.setup x
  have h₂ : 2 ≤ w.z := le_trans (by norm_num : (2:ℝ) ≤ 20) f.ok.minimum
  have hr := f.feasible.1
  have hf := smallBase.known_shelf (c:=w) (r:=j.r) (a:=log N) (N:=N) hr hn h₂ (le_refl _)
    (f.kernel x.pane g rfl rfl x.central.1 x.central.2) (f.mass_le g N) (f.spacing_le g N)
  have hh : w.endpoint = (j.r.endLog:ℝ) := f.location
  have hM : 0 ≤ j.band.price d := by unfold Band.price; positivity
  have hb : w.b ≤ (j.x.hi:ℝ)/64 := div_le_div_of_nonneg_right x.ceiling (by norm_num)
  have hx : SpectralRow j.band.P.toFinset j.witness.val := by
    rw [f.ok.m_outer]
    exact f.policy
  have hv := hx.estimate hs hn hr hf hu hh
  refine (mul_le_mul_of_nonneg_left hv (zero_le_one.trans f.ok.gain)).trans ?_
  rw [mul_add,Band.due,Band.value,mul_add]
  exact add_le_add (income f.feasible f.inner_value hM (f.ok.primary x g f.prices f.beam) f.ok.gain)
    (outgoing f.feasible f.inner_value hn f.ok.gain hb)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem direct (g : GRH) (hu : 2*j.band.due N d ≤ read57 j.vo)
    (ht : (j.x.hi:ℝ)/64 - 0.287 - 2*((j.x.u:ℝ)/64) ≤ j.band.stop) :
    charge N (exp j.band.Z) (ramp x.pane) ≤ B .first N (exp j.band.Z) *
      (j.band.due N d + inactiveMark N j.band.outside.toFinset/2) := by
  have hs := f.ok.setup x
  have hr := x.region ht
  have hx := hr.local_bound
    (K:=liveBill (f.ok.screen x.pane) N smallBase.S j.band.P)
    (fun q _ n => liveBill_nonneg hs q n)
    (fun _ ht _ hq _ hr' _ hs' => covers hs hr.upper ht hq hr' hs')
  exact hx.trans (calibrated_live (a:=f.ok.screen x.pane) (N:=N) (K:=smallBase.base)
    (I:=j.band.inside) (D:=j.band.outside) (E:=j.band.due N d) (U:=j.U)
    (cap:=j.band.gain) (by have := x.size;omega) hs f.ok.inner.nodup f.ok.inner.exact_mask
      (hu.trans f.outer_value) (f.total x g))
end Reflects
end BlockData
end Second.Frames.Window.Deep
end
end

/- LoghatDeepSum -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open Second.Early ShortBesselRow
open scoped Classical
variable {N p q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board} {r : ShortBesselRow}
open ChenLoghat.Dyn (read57 Ticket atomBand_iff atomBand_nodup v_atomBand mask atomBand)
open SpectralChen.Resolvent.Finite (log_bound)
open ChenLoghat (rho hS inactiveMark)
open ChenLoghat.Blend (flow1 shortPrimes charge ramp)
open ChenLoghat.WindowWide (kernel)
open SignedReflection.Targets (GRH)
open Bounds (Band)
namespace BlockData
variable {j : BlockData} {d n : ℕ} {a : Cell}
open ChenLoghat.Wide.Allowance (SpanBill)
open ChenLoghat.Wide.Allowance.SquareSum (RangeBill)
open ChenLoghat.Blend (debit debit_bound ramp_gate)
open ChenLoghat.Rough (Amount)
open SpectralChen.Resolvent.Finite (prec lower)
namespace Costs
variable {u : Costs} {code : ℕ}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def audit (u : Costs) : Prop :=
  12000 ≤ u.Q ∧ u.Q ≤ 1000000 ∧ u.Q*prec ≤ lower u.endpoint 64 ∧
    ChenLoghat.Wide.Allowance.SquareSum.Check (u.menu.menu u.index) u.sum u.endpoint u.Q u.ia u.id'
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
instance : Decidable u.audit := by unfold audit; infer_instance
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem square_part (h : j.Valid) (f : Rates j u.menu u.lo u.hi)
    (hc : u.audit)
    (hr : RangeBill (4*j.x.z) u.endpoint u.sum)
    (hl : 46 ≤ log N) (hz : exp j.band.Z ≤ exp (log N/8)) (y : ℝ) :
    (∑ p ∈ (SpectralChen.Intervals.Rows.band N (exp j.band.Z) y).filter (fun q => q < u.Q),
      hS N (exp j.band.Z) (sq p)) ≤
      ChenLoghat.Wide.Allowance.bill N (exp j.band.Z) u.ia u.id' := by
  refine ChenLoghat.Wide.Allowance.SquareSum.small (f.allowed.pays u.index)
    hc.2.2.2 hl hz (by linarith only [h.minimum]) ?_ hc.2.2.1 hr y
  apply exp_le_exp.mpr
  change _ ≤ (j.x.z:ℝ)/16
  push_cast
  exact le_of_eq (by ring)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem beyond (x : j.band.Step N d) (f : Rates j u.menu u.lo u.hi)
    (hc : u.audit) (hl : 46 ≤ log N) (hL : log N ≤ u.bound)
    (ht : 5/16 * (ChenLoghat.Rough.beyondU u.bound).tailU u.Q ≤
      read57 u.lo * ((u.τ:ℝ)/1000000)) :
    Amount N u.Q (exp j.band.Z) (exp (x.pane.Y-x.pane.h)) ≤
      ((u.τ:ℝ)/1000000) * B .first N (exp j.band.Z) := by
  have hw : (u.Q:ℝ) ≤ 1000000 := by exact_mod_cast hc.2.1
  have hx : exp (38/16) < 11 := ChenLoghat.cut_size.2
  refine ChenLoghat.Rough.beyond_squares hc.1 f.ok.inner hl hL
    (by linarith only [hx,f.ok.minimum]) (by linarith only [hw,f.ok.width x]) ?_
  rw [f.ok.base_value]
  exact ht.trans (mul_le_mul_of_nonneg_right f.volume.1 (by positivity))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem ordinary (x : j.band.Step N d) (g : GRH) (f : Rates j u.menu u.lo u.hi)
    (hc : u.audit) (hr : RangeBill (4*j.x.z) u.endpoint u.sum)
    (hf : SpanBill u.menu (4*j.x.z) (j.x.u+j.x.h) j.x.h code u.aq u.dq)
    (hl : 46 ≤ log N) (hL : log N ≤ u.bound)
    (hz : exp j.band.Z ≤ exp (log N/8)) (hu : x.pane.Y ≤ log N/2)
    (ht : 5/16 * (ChenLoghat.Rough.beyondU u.bound).tailU u.Q ≤
      read57 u.lo * ((u.τ:ℝ)/1000000)) :
    ChenLoghat.Blend.debit N (exp j.band.Z) (ramp x.pane) +
      B .first N (exp j.band.Z) * inactiveMark N j.band.outside.toFinset/2 ≤
      B .first N (exp j.band.Z) * (u.base + rho N * u.rate) := by
  let Z := exp j.band.Z
  let y := exp (x.pane.Y - x.pane.h)
  let S := SpectralChen.Intervals.Rows.band N Z y
  have hn : 4 ≤ N := le_trans (by decide) x.size
  have h₀ := debit_bound (ramp_gate x.pane (by rw [x.low]; positivity)) (f.ok.cutoff x).2.1 N
  have hmark := f.ok.marks x
  have hh : exp (((4*j.x.z:ℕ):ℝ)/64) ≤ Z := by
    apply exp_le_exp.mpr
    change _ ≤ (j.x.z:ℝ)/16
    push_cast
    exact le_of_eq (by ring)
  have h₁ := hf.full g f.allowed hn (by linarith only [hl]) (by linarith only [f.ok.minimum])
    hz x.pane rfl rfl hu _ hh hmark.1 hmark.2
  have h₂ := square_part f.ok f hc hr hl hz y
  have h₃ := beyond x f hc hl hL ht
  change (∑ q ∈ S.filter (fun q => u.Q ≤ q), hS N Z (sq q))/2 +
      (∑ q ∈ outer N y,hS N Z (sq q)) ≤ ((u.τ:ℝ)/1000000)*B .first N Z at h₃
  have h₄ := sum_filter_add_sum_filter_not S (fun q => q < u.Q) (fun q => hS N Z (sq q))
  simp only [not_lt] at h₄
  unfold ChenLoghat.Wide.Allowance.bill at h₁ h₂
  unfold base rate
  linarith only [h₀,h₁,h₂,h₃,h₄]
end Costs
end BlockData
end Second.Frames.Window.Deep
end
end

/- Wide57Bills84 -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
def sheet57a : Sheet :=
  ⟨84,1152,1239,28,0,3585,3648,66,lo66,hi66,
    0x34f6900034db500034c0100034a4e0003489b000346e70003453500034382000341d00003401e00033e6c00033cba00033b0800033957000337a6000335f50003344400033294000330e400032f3400032d8400032bd400032a2500032876000326c7000325180003236a000321bc0003200e00031e6000031cb200031b0500031958000317ab000315fe00031452000312a6000310fa00030f4e00030da200030bf700030a4c000308a1000306f70003054c000303a2000301f80003004f0002fea50002fcfc0002fb530002f9ab0002f8020002f65a0002f4b20002f30a0002f1630002efbc0002ee150002ec6e0002eac80002e9220002e77c0002e5d6⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified57a : sheet57a.VerifiedDepth := by
  constructor
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.DepthReady Grid.Ready
    decide +kernel
  · unfold Sheet.DepthPrices
    decide +kernel
def sheet58a : Sheet :=
  ⟨84,1216,1245,26,0,3649,3712,66,lo66,hi66,
    0x3a8de0003a7210003a5640003a3a80003a1eb0003a02f00039e7300039cb700039afb0003994000039784000395c90003940e000392540003909900038edf00038d2500038b6b000389b1000387f70003863e00038485000382cc0003811300037f5b00037da200037bea00037a320003787a000376c30003750b000373540003719d00036fe600036e3000036c7900036ac30003690d00036757000365a2000363ec000362370003608200035ecd00035d1900035b64000359b0000357fc0003564800035495000352e10003512e00034f7b00034dc900034c1600034a64000348b2000347000003454e0003439d000341ec0003403a00033e8a00033cd9⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified58a : sheet58a.VerifiedDepth := by
  constructor
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.DepthReady Grid.Ready
    decide +kernel
  · unfold Sheet.DepthPrices
    decide +kernel
def sheet59a : Sheet :=
  ⟨84,1216,1271,26,0,3713,3776,66,lo66,hi66,
    0x3aafe0003a9470003a7900003a5d90003a4220003a26c0003a0b600039f0000039d4a00039b94000399de0003982900039674000394bf0003930a0003915600038fa100038ded00038c3900038a85000388d20003871e0003856b000383b8000382050003805200037ea000037ced00037b3b00037989000377d70003762600037475000372c30003711200036f6200036db100036c0100036a50000368a0000366f10003654100036392000361e20003603300035e8500035cd600035b2800035979000357cb0003561e00035470000352c20003511500034f6800034dbb00034c0f00034a62000348b60003470a0003455e000343b3000342080003405c⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified59a : sheet59a.VerifiedDepth := by
  constructor
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.DepthReady Grid.Ready
    decide +kernel
  · unfold Sheet.DepthPrices
    decide +kernel
def sheet60a : Sheet :=
  ⟨84,1216,1303,26,0,3777,3840,66,lo66,hi66,
    0x394da0003932c0003917f00038fd100038e2400038c7700038aca0003891e00038772000385c5000384190003826d000380c200037f1600037d6b00037bc000037a150003786a000376c0000375160003736b000371c10003701800036e6e00036cc500036b1b00036972000367c90003662100036478000362d00003612800035f8000035dd800035c3100035a8a000358e20003573c00035595000353ee00035248000350a200034efc00034d5600034bb000034a0b00034866000346c10003451c00034378000341d30003402f00033e8b00033ce700033b44000339a0000337fd0003365a000334b7000333150003317200032fd000032e2e00032c8c⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified60a : sheet60a.VerifiedDepth := by
  constructor
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.DepthReady Grid.Ready
    decide +kernel
  · unfold Sheet.DepthPrices
    decide +kernel
def sheet61a : Sheet :=
  ⟨84,1280,1312,26,0,3841,3904,66,lo66,hi66,
    0x3dc470003da940003d8e20003d72f0003d57c0003d3ca0003d2180003d0660003ceb40003cd030003cb510003c9a00003c7ef0003c63e0003c48d0003c2dd0003c12c0003bf7c0003bdcc0003bc1c0003ba6c0003b8bd0003b70d0003b55e0003b3af0003b2000003b0510003aea30003acf40003ab460003a9980003a7ea0003a63c0003a48f0003a2e20003a13400039f8700039ddb00039c2e00039a81000398d5000397290003957d000393d1000392260003907a00038ecf00038d2400038b79000389cf000388240003867a000384d0000383260003817c00037fd200037e2900037c8000037ad70003792e00037785000375dd000374340003728c⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified61a : sheet61a.VerifiedDepth := by
  constructor
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.DepthReady Grid.Ready
    decide +kernel
  · unfold Sheet.DepthPrices
    decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
end

/- Wide57Fast -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
open Finset
def bits57 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => bits57 f n + (f n <<< (160*n))
def lane57 (x k : ℕ) : ℕ := (x >>> (160*k)) &&& (2^160-1)
def Grid.run57 (Q : Grid) (n : ℕ) (f : ℕ → ℕ) (k : ℕ) :=
  lane57 (bits57 Q.coeff n * bits57 f n) k +
    Q.err * lane57 (bits57 (rise f) n * bits57 positive n) (k-Q.cut)
lemma bits57_eq (f : ℕ → ℕ) (n : ℕ) : bits57 f n = vec radix f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bits57,ih,vec,Nat.shiftLeft_eq,Nat.pow_mul];rfl
lemma lane57_eq (x k : ℕ) : lane57 x k = atN radix x k := by
  rw [lane57,Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod,Nat.pow_mul]
  rfl
lemma Grid.run57_eq (Q : Grid) (n : ℕ) (f : ℕ → ℕ) : Q.run57 n f = Q.fast n f := by
  funext k
  simp only [run57,fast,lane57_eq,bits57_eq]
namespace Sheet
def repr57 (x : Sheet) : Prop :=
  let q := x.farQ.run57 x.n
  let r := x.deepR.run57 x.n
  let rr := top (r (r x.L)) (r (r x.H))
  let rq := top (r (q x.L)) (r (q x.H))
  x.farQ.Ready x.n x.L ∧ x.farQ.Ready x.n x.H ∧
  x.deepR.Ready x.n x.L ∧ x.deepR.Ready x.n x.H ∧
  x.deepR.Ready x.n (q x.L) ∧ x.deepR.Ready x.n (q x.H) ∧
  x.deepR.Ready x.n (r x.L) ∧ x.deepR.Ready x.n (r x.H) ∧
  x.farQ.Ready x.n rr ∧ x.deepR.Ready x.n rq ∧
  ∀ i : Fin (x.hi-x.lo+1), let k := x.lo+i.val-x.a-x.u-x.u
    3*(x.lo+i.val)*(q rr k + 3*r rq k)*1000000 ≤ 8*64*E^4*x.due i.val
theorem verified57 {x : Sheet} (hb : x.Broad) (hr : x.repr57) : x.VerifiedDepth := by
  simp only [repr57,Grid.run57_eq] at hr
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k⟩ := hr
  exact ⟨hb,⟨a,b,c,d,e,f,g,h,i,j⟩,k⟩
end Sheet
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
end

/- Wide57Bills92 -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
def sheet62a : Sheet :=
  ⟨92,1280,1335,26,0,3905,3968,66,lo66,hi66,
    0x37f5000037db900037c2200037a8b000378f50003775f000375c8000374320003729c0003710700036f7100036ddc00036c4700036ab20003691d00036788000365f40003645f000362cb0003613700035fa300035e1000035c7c00035ae900035956000357c3000356300003549d0003530b0003517900034fe700034e5500034cc300034b32000349a00003480f0003467e000344ed0003435d000341cc0003403c00033eac00033d1c00033b8c000339fd0003386e000336de0003354f000333c100033232000330a400032f1500032d8700032bf900032a6c000328de00032751000325c400032437000322aa0003211d00031f9100031e0500031c79⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified62a : sheet62a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet63a : Sheet :=
  ⟨92,1280,1367,24,0,3969,4032,66,lo66,hi66,
    0x36ebe00036d2f00036ba000036a1100036882000366f400036566000363d70003624a000360bc00035f2e00035da100035c1300035a86000358f90003576c000355e000035453000352c70003513b00034faf00034e2300034c9700034b0c00034981000347f60003466b000344e000034355000341cb0003404100033eb700033d2d00033ba300033a1a00033890000337070003357e000333f50003326d000330e400032f5c00032dd400032c4c00032ac40003293d000327b50003262e000324a7000323200003219a0003201300031e8d00031d0700031b81000319fb00031876000316f00003156b000313e600031261000310dd00030f5800030dd4⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified63a : sheet63a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet64a : Sheet :=
  ⟨92,1344,1377,28,0,4033,4096,66,lo66,hi66,
    0x3a5c60003a4340003a2a10003a10f00039f7d00039deb00039c5a00039ac800039937000397a60003961500039484000392f30003916200038fd200038e4200038cb200038b22000389920003880200038673000384e300038354000381c50003803700037ea800037d1900037b8b000379fd0003786f000376e100037553000373c600037238000370ab00036f1e00036d9100036c0400036a78000368eb0003675f000365d300036447000362bc0003613000035fa500035e1900035c8e00035b0300035979000357ee00035664000354d90003534f000351c50003503c00034eb200034d2900034ba000034a170003488e000347050003457d000343f4⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified64a : sheet64a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet65a : Sheet :=
  ⟨92,1344,1400,28,0,4097,4160,66,lo66,hi66,
    0x3b2fd0003b16e0003afdf0003ae500003acc10003ab320003a9a40003a8150003a6870003a4f90003a36b0003a1dd0003a04f00039ec200039d3500039ba700039a1a0003988d0003970100039574000393e80003925b000390cf00038f4300038db700038c2c00038aa0000389150003878a000385ff00038474000382e90003815e00037fd400037e4a00037cc000037b36000379ac00037822000376990003750f00037386000371fd0003707400036eec00036d6300036bdb00036a53000368cb00036743000365bb00036433000362ac0003612500035f9e00035e1700035c9000035b0900035983000357fd00035677000354f10003536b000351e5⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified65a : sheet65a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet66a : Sheet :=
  ⟨92,1344,1431,24,0,4161,4224,66,lo66,hi66,
    0x3a9ae0003a8250003a69c0003a5130003a38a0003a2020003a07a00039ef200039d6a00039be200039a5a000398d30003974b000395c40003943d000392b60003912f00038fa800038e2200038c9b00038b150003898f0003880900038684000384fe00038378000381f30003806e00037ee900037d6400037bdf00037a5b000378d700037752000375ce0003744a000372c70003714300036fbf00036e3c00036cb900036b36000369b300036830000366ae0003652c000363a900036227000360a500035f2400035da200035c2100035a9f0003591e0003579d0003561d0003549c0003531b0003519b0003501b00034e9b00034d1b00034b9b00034a1c⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified66a : sheet66a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
noncomputable section
namespace ChenLoghat.WindowWide
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
open SignedReflection.Reciprocal.Micro.Joint.Beam
variable {N d : ℕ}
def price62a (i : ℕ) := sheet62a.due i
set_option maxRecDepth 32768 in
theorem primary62a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1361/64) (hh : c.h = 26/64)
    (hd : 3905 ≤ d) (hd' : d ≤ 3968) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (92/16) (1280/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (92/16) (1280/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price62a (d-3905):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet62a c := by
    constructor
    · norm_num [sheet62a,hy]
    · norm_num [sheet62a,hh]
  have hx := certified62a.primary checked66 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (92/16) (1280/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet62a.z : ℝ) = 92 := by norm_num [sheet62a]
  have hk : (sheet62a.k : ℝ) = 1280 := by norm_num [sheet62a]
  rw [hz,hk] at hx
  exact hx hμ
def price63a (i : ℕ) := sheet63a.due i
set_option maxRecDepth 32768 in
theorem primary63a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1391/64) (hh : c.h = 24/64)
    (hd : 3969 ≤ d) (hd' : d ≤ 4032) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (92/16) (1280/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (92/16) (1280/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price63a (d-3969):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet63a c := by
    constructor
    · norm_num [sheet63a,hy]
    · norm_num [sheet63a,hh]
  have hx := certified63a.primary checked66 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (92/16) (1280/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet63a.z : ℝ) = 92 := by norm_num [sheet63a]
  have hk : (sheet63a.k : ℝ) = 1280 := by norm_num [sheet63a]
  rw [hz,hk] at hx
  exact hx hμ
def price64a (i : ℕ) := sheet64a.due i
set_option maxRecDepth 32768 in
theorem primary64a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1405/64) (hh : c.h = 28/64)
    (hd : 4033 ≤ d) (hd' : d ≤ 4096) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (92/16) (1344/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (92/16) (1344/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price64a (d-4033):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet64a c := by
    constructor
    · norm_num [sheet64a,hy]
    · norm_num [sheet64a,hh]
  have hx := certified64a.primary checked66 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (92/16) (1344/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet64a.z : ℝ) = 92 := by norm_num [sheet64a]
  have hk : (sheet64a.k : ℝ) = 1344 := by norm_num [sheet64a]
  rw [hz,hk] at hx
  exact hx hμ
def price65a (i : ℕ) := sheet65a.due i
set_option maxRecDepth 32768 in
theorem primary65a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1428/64) (hh : c.h = 28/64)
    (hd : 4097 ≤ d) (hd' : d ≤ 4160) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (92/16) (1344/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (92/16) (1344/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price65a (d-4097):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet65a c := by
    constructor
    · norm_num [sheet65a,hy]
    · norm_num [sheet65a,hh]
  have hx := certified65a.primary checked66 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (92/16) (1344/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet65a.z : ℝ) = 92 := by norm_num [sheet65a]
  have hk : (sheet65a.k : ℝ) = 1344 := by norm_num [sheet65a]
  rw [hz,hk] at hx
  exact hx hμ
def price66a (i : ℕ) := sheet66a.due i
set_option maxRecDepth 32768 in
theorem primary66a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1455/64) (hh : c.h = 24/64)
    (hd : 4161 ≤ d) (hd' : d ≤ 4224) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (92/16) (1344/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (92/16) (1344/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price66a (d-4161):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet66a c := by
    constructor
    · norm_num [sheet66a,hy]
    · norm_num [sheet66a,hh]
  have hx := certified66a.primary checked66 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (92/16) (1344/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet66a.z : ℝ) = 92 := by norm_num [sheet66a]
  have hk : (sheet66a.k : ℝ) = 1344 := by norm_num [sheet66a]
  rw [hz,hk] at hx
  exact hx hμ
end ChenLoghat.WindowWide
end
end

/- Wide57Bills124 -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
def sheet82a : Sheet :=
  ⟨124,1664,1785,22,0,5185,5248,102,lo102,hi102,
    0x36281000361500003601f00035eef00035dbe00035c8e00035b5e00035a2e000358fe000357ce0003569e0003556f0003543f0003530f000351e0000350b100034f8200034e5200034d2300034bf500034ac600034997000348690003473a0003460c000344dd000343af00034281000341530003402500033ef800033dca00033c9c00033b6f00033a4200033914000337e7000336ba0003358d000334600003333400033207000330db00032fae00032e8200032d5600032c2a00032afe000329d2000328a60003277a0003264f00032523000323f8000322cd000321a20003207700031f4c00031e2100031cf600031bcc00031aa1000319770003184d⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified82a : sheet82a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet83a : Sheet :=
  ⟨124,1728,1807,22,0,5249,5312,102,lo102,hi102,
    0x36fde00036eaf00036d7f00036c5000036b21000369f2000368c400036795000366660003653800036409000362db000361ad0003607e00035f5000035e2200035cf400035bc700035a990003596b0003583e00035711000355e3000354b6000353890003525c0003512f0003500200034ed600034da900034c7d00034b5000034a24000348f8000347cc000346a000034574000344480003431d000341f1000340c500033f9a00033e6f00033d4400033c1900033aee000339c3000338980003376d0003364300033518000333ee000332c40003319a0003307000032f4600032e1c00032cf200032bc900032a9f000329760003284c00032723000325fa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified83a : sheet83a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet84a : Sheet :=
  ⟨124,1728,1829,22,0,5313,5376,102,lo102,hi102,
    0x37d1c00037bee00037ac10003799300037865000377380003760a000374dd000373af00037282000371550003702800036efb00036dce00036ca200036b7500036a490003691c000367f0000366c3000365970003646b0003633f00036213000360e800035fbc00035e9000035d6500035c3a00035b0e000359e3000358b80003578d00035662000355370003540d000352e2000351b70003508d00034f6300034e3800034d0e00034be400034aba00034991000348670003473d00034614000344ea000343c1000342980003416f0003404600033f1d00033df400033ccb00033ba200033a7a000339510003382900033701000335d9000334b100033389⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified84a : sheet84a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet85a : Sheet :=
  ⟨124,1728,1852,22,0,5377,5440,102,lo102,hi102,
    0x3876a0003863e00038512000383e6000382ba0003818e0003806200037f3700037e0b00037cdf00037bb400037a890003795d0003783200037707000375dc000374b1000373870003725c000371310003700700036edc00036db200036c8800036b5e00036a340003690a000367e0000366b60003658c000364630003633900036210000360e700035fbd00035e9400035d6b00035c4200035b1a000359f1000358c8000357a0000356770003554f00035427000352ff000351d6000350af00034f8700034e5f00034d3700034c1000034ae8000349c10003489a000347720003464b00034524000343fd000342d7000341b00003408900033f6300033e3c⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified85a : sheet85a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet86a : Sheet :=
  ⟨124,1728,1879,18,0,5441,5504,102,lo102,hi102,
    0x38c0300038ad9000389af000388850003875b0003863200038508000383df000382b60003818c0003806300037f3a00037e1100037ce800037bc000037a970003796e000378460003771d000375f5000374cd000373a50003727d000371550003702d00036f0500036ddd00036cb600036b8e00036a670003694000036818000366f1000365ca000364a30003637c000362560003612f0003600800035ee200035dbb00035c9500035b6f00035a4900035923000357fd000356d7000355b10003548c00035366000352410003511b00034ff600034ed100034dac00034c8700034b6200034a3d00034918000347f4000346cf000345ab0003448600034362⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified86a : sheet86a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet87a : Sheet :=
  ⟨124,1792,1896,22,0,5505,5568,102,lo102,hi102,
    0x3a1560003a02c00039f0300039dda00039cb000039b8700039a5e000399350003980c000396e3000395bb0003949200039369000392410003911800038ff000038ec800038da000038c7800038b5000038a2800038900000387d8000386b100038589000384620003833a00038213000380ec00037fc500037e9e00037d7700037c5000037b2900037a03000378dc000377b60003768f00037569000374430003731d000371f7000370d100036fab00036e8500036d5f00036c3a00036b14000369ef000368ca000367a40003667f0003655a0003643500036310000361ec000360c700035fa200035e7e00035d5900035c3500035b11000359ed000358c9⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified87a : sheet87a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet88a : Sheet :=
  ⟨124,1792,1918,22,0,5569,5632,102,lo102,hi102,
    0x3ae200003acf80003abd00003aaa80003a9800003a8580003a7300003a6080003a4e10003a3b90003a2920003a16b0003a04300039f1c00039df500039cce00039ba700039a800003995a000398330003970d000395e6000394c000039399000392730003914d0003902700038f0100038ddb00038cb500038b8f00038a6a000389440003881f000386f9000385d4000384af0003838a00038265000381400003801b00037ef600037dd100037cad00037b8800037a64000379400003781b000376f7000375d3000374af0003738b00037267000371440003702000036efc00036dd900036cb600036b9200036a6f0003694c0003682900036706000365e3⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified88a : sheet88a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
noncomputable section
namespace ChenLoghat.WindowWide
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
open SignedReflection.Reciprocal.Micro.Joint.Beam
variable {N d : ℕ}
def price82a (i : ℕ) := sheet82a.due i
set_option maxRecDepth 32768 in
theorem primary82a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1807/64) (hh : c.h = 22/64)
    (hd : 5185 ≤ d) (hd' : d ≤ 5248) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (124/16) (1664/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (124/16) (1664/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price82a (d-5185):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet82a c := by
    constructor
    · norm_num [sheet82a,hy]
    · norm_num [sheet82a,hh]
  have hx := certified82a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (124/16) (1664/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet82a.z : ℝ) = 124 := by norm_num [sheet82a]
  have hk : (sheet82a.k : ℝ) = 1664 := by norm_num [sheet82a]
  rw [hz,hk] at hx
  exact hx hμ
def price83a (i : ℕ) := sheet83a.due i
set_option maxRecDepth 32768 in
theorem primary83a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1829/64) (hh : c.h = 22/64)
    (hd : 5249 ≤ d) (hd' : d ≤ 5312) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (124/16) (1728/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (124/16) (1728/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price83a (d-5249):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet83a c := by
    constructor
    · norm_num [sheet83a,hy]
    · norm_num [sheet83a,hh]
  have hx := certified83a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (124/16) (1728/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet83a.z : ℝ) = 124 := by norm_num [sheet83a]
  have hk : (sheet83a.k : ℝ) = 1728 := by norm_num [sheet83a]
  rw [hz,hk] at hx
  exact hx hμ
def price84a (i : ℕ) := sheet84a.due i
set_option maxRecDepth 32768 in
theorem primary84a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1851/64) (hh : c.h = 22/64)
    (hd : 5313 ≤ d) (hd' : d ≤ 5376) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (124/16) (1728/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (124/16) (1728/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price84a (d-5313):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet84a c := by
    constructor
    · norm_num [sheet84a,hy]
    · norm_num [sheet84a,hh]
  have hx := certified84a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (124/16) (1728/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet84a.z : ℝ) = 124 := by norm_num [sheet84a]
  have hk : (sheet84a.k : ℝ) = 1728 := by norm_num [sheet84a]
  rw [hz,hk] at hx
  exact hx hμ
def price85a (i : ℕ) := sheet85a.due i
set_option maxRecDepth 32768 in
theorem primary85a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1874/64) (hh : c.h = 22/64)
    (hd : 5377 ≤ d) (hd' : d ≤ 5440) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (124/16) (1728/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (124/16) (1728/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price85a (d-5377):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet85a c := by
    constructor
    · norm_num [sheet85a,hy]
    · norm_num [sheet85a,hh]
  have hx := certified85a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (124/16) (1728/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet85a.z : ℝ) = 124 := by norm_num [sheet85a]
  have hk : (sheet85a.k : ℝ) = 1728 := by norm_num [sheet85a]
  rw [hz,hk] at hx
  exact hx hμ
def price86a (i : ℕ) := sheet86a.due i
set_option maxRecDepth 32768 in
theorem primary86a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1897/64) (hh : c.h = 18/64)
    (hd : 5441 ≤ d) (hd' : d ≤ 5504) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (124/16) (1728/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (124/16) (1728/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price86a (d-5441):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet86a c := by
    constructor
    · norm_num [sheet86a,hy]
    · norm_num [sheet86a,hh]
  have hx := certified86a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (124/16) (1728/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet86a.z : ℝ) = 124 := by norm_num [sheet86a]
  have hk : (sheet86a.k : ℝ) = 1728 := by norm_num [sheet86a]
  rw [hz,hk] at hx
  exact hx hμ
def price87a (i : ℕ) := sheet87a.due i
set_option maxRecDepth 32768 in
theorem primary87a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1918/64) (hh : c.h = 22/64)
    (hd : 5505 ≤ d) (hd' : d ≤ 5568) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (124/16) (1792/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (124/16) (1792/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price87a (d-5505):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet87a c := by
    constructor
    · norm_num [sheet87a,hy]
    · norm_num [sheet87a,hh]
  have hx := certified87a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (124/16) (1792/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet87a.z : ℝ) = 124 := by norm_num [sheet87a]
  have hk : (sheet87a.k : ℝ) = 1792 := by norm_num [sheet87a]
  rw [hz,hk] at hx
  exact hx hμ
def price88a (i : ℕ) := sheet88a.due i
set_option maxRecDepth 32768 in
theorem primary88a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1940/64) (hh : c.h = 22/64)
    (hd : 5569 ≤ d) (hd' : d ≤ 5632) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (124/16) (1792/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (124/16) (1792/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price88a (d-5569):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet88a c := by
    constructor
    · norm_num [sheet88a,hy]
    · norm_num [sheet88a,hh]
  have hx := certified88a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (124/16) (1792/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet88a.z : ℝ) = 124 := by norm_num [sheet88a]
  have hk : (sheet88a.k : ℝ) = 1792 := by norm_num [sheet88a]
  rw [hz,hk] at hx
  exact hx hμ
end ChenLoghat.WindowWide
end
end

/- Wide57Bills132 -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
def sheet89a : Sheet :=
  ⟨132,1792,1943,20,0,5633,5696,102,lo102,hi102,
    0x37216000370fa00036fdf00036ec300036da800036c8d00036b7200036a570003693c0003682100036706000365eb000364d0000363b60003629b000361810003606700035f4c00035e3200035d1800035bfe00035ae4000359cb000358b1000357970003567e000355640003544b0003533200035218000350ff00034fe600034ecd00034db500034c9c00034b8300034a6b000349520003483a0003472100034609000344f1000343d9000342c1000341a90003409100033f7a00033e6200033d4a00033c3300033b1c00033a04000338ed000337d6000336bf000335a8000334920003337b000332640003314e0003303700032f2100032e0b00032cf4⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified89a : sheet89a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet90a : Sheet :=
  ⟨132,1856,1963,22,0,5697,5760,102,lo102,hi102,
    0x381280003800d00037ef200037dd800037cbd00037ba300037a890003796f000378550003773b0003762100037507000373ed000372d3000371ba000370a000036f8700036e6d00036d5400036c3b00036b2200036a09000368f0000367d7000366be000365a50003648d000363740003625c000361430003602b00035f1300035dfb00035ce300035bcb00035ab30003599b000358840003576c000356540003553d000354260003530e000351f7000350e000034fc900034eb200034d9b00034c8500034b6e00034a57000349410003482a00034714000345fe000344e8000343d2000342bc000341a60003409000033f7a00033e6500033d4f00033c3a⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified90a : sheet90a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet91a : Sheet :=
  ⟨132,1856,1985,22,0,5761,5824,102,lo102,hi102,
    0x38d7400038c5b00038b4100038a280003890f000387f6000386dc000385c3000384ab0003839200038279000381600003804800037f2f00037e1700037cfe00037be600037ace000379b60003789e000377860003766e000375560003743e000373270003720f000370f800036fe000036ec900036db200036c9b00036b8400036a6d000369560003683f0003672800036611000364fb000363e4000362ce000361b8000360a100035f8b00035e7500035d5f00035c4900035b3300035a1e00035908000357f2000356dd000355c7000354b20003539d00035288000351730003505e00034f4900034e3400034d1f00034c0a00034af6000349e1000348cd⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified91a : sheet91a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet92a : Sheet :=
  ⟨132,1856,2010,20,0,5825,5888,102,lo102,hi102,
    0x394620003934a000392320003911b0003900300038eec00038dd500038cbd00038ba600038a8f00038978000388610003874a000386330003851d00038406000382f0000381d9000380c300037fac00037e9600037d8000037c6a00037b5400037a3e0003792800037812000376fd000375e7000374d1000373bc000372a7000371910003707c00036f6700036e5200036d3d00036c2800036b13000369fe000368ea000367d5000366c1000365ac0003649800036384000362700003615b0003604700035f3400035e2000035d0c00035bf800035ae5000359d1000358be000357aa0003569700035584000354710003535e0003524b0003513800035025⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified92a : sheet92a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet93a : Sheet :=
  ⟨132,1920,2032,20,0,5889,5952,102,lo102,hi102,
    0x3a07f00039f6800039e5200039d3b00039c2500039b0f000399f9000398e3000397cd000396b7000395a10003948b00039375000392600003914a0003903500038f1f00038e0a00038cf500038bdf00038aca000389b5000388a00003878b00038677000385620003844d00038339000382240003811000037ffc00037ee700037dd300037cbf00037bab00037a97000379830003786f0003775c0003764800037534000374210003730e000371fa000370e700036fd400036ec100036dae00036c9b00036b8800036a7500036962000368500003673d0003662b0003651800036406000362f4000361e2000360d000035fbe00035eac00035d9a00035c88⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified93a : sheet93a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
def sheet94a : Sheet :=
  ⟨132,1920,2054,20,0,5953,6016,102,lo102,hi102,
    0x3ac820003ab6d0003aa580003a9420003a82d0003a7180003a6030003a4ee0003a3d90003a2c50003a1b00003a09b00039f8700039e7200039d5e00039c4a00039b3500039a210003990d000397f9000396e5000395d1000394bd000393aa00039296000391820003906f00038f5b00038e4800038d3500038c2200038b0e000389fb000388e8000387d5000386c3000385b00003849d0003838b00038278000381660003805300037f4100037e2f00037d1c00037c0a00037af8000379e6000378d5000377c3000376b10003759f0003748e0003737c0003726b0003715a0003704900036f3700036e2600036d1500036c0400036af4000369e3000368d2⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem certified94a : sheet94a.VerifiedDepth := by
  apply Sheet.verified57
  · unfold Sheet.Broad
    decide +kernel
  · unfold Sheet.repr57 Grid.Ready
    decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
noncomputable section
namespace ChenLoghat.WindowWide
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
open SignedReflection.Reciprocal.Micro.Joint.Beam
variable {N d : ℕ}
def price89a (i : ℕ) := sheet89a.due i
set_option maxRecDepth 32768 in
theorem primary89a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1963/64) (hh : c.h = 20/64)
    (hd : 5633 ≤ d) (hd' : d ≤ 5696) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (132/16) (1792/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (132/16) (1792/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price89a (d-5633):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet89a c := by
    constructor
    · norm_num [sheet89a,hy]
    · norm_num [sheet89a,hh]
  have hx := certified89a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (132/16) (1792/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet89a.z : ℝ) = 132 := by norm_num [sheet89a]
  have hk : (sheet89a.k : ℝ) = 1792 := by norm_num [sheet89a]
  rw [hz,hk] at hx
  exact hx hμ
def price90a (i : ℕ) := sheet90a.due i
set_option maxRecDepth 32768 in
theorem primary90a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 1985/64) (hh : c.h = 22/64)
    (hd : 5697 ≤ d) (hd' : d ≤ 5760) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (132/16) (1856/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (132/16) (1856/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price90a (d-5697):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet90a c := by
    constructor
    · norm_num [sheet90a,hy]
    · norm_num [sheet90a,hh]
  have hx := certified90a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (132/16) (1856/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet90a.z : ℝ) = 132 := by norm_num [sheet90a]
  have hk : (sheet90a.k : ℝ) = 1856 := by norm_num [sheet90a]
  rw [hz,hk] at hx
  exact hx hμ
def price91a (i : ℕ) := sheet91a.due i
set_option maxRecDepth 32768 in
theorem primary91a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 2007/64) (hh : c.h = 22/64)
    (hd : 5761 ≤ d) (hd' : d ≤ 5824) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (132/16) (1856/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (132/16) (1856/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price91a (d-5761):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet91a c := by
    constructor
    · norm_num [sheet91a,hy]
    · norm_num [sheet91a,hh]
  have hx := certified91a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (132/16) (1856/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet91a.z : ℝ) = 132 := by norm_num [sheet91a]
  have hk : (sheet91a.k : ℝ) = 1856 := by norm_num [sheet91a]
  rw [hz,hk] at hx
  exact hx hμ
def price92a (i : ℕ) := sheet92a.due i
set_option maxRecDepth 32768 in
theorem primary92a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 2030/64) (hh : c.h = 20/64)
    (hd : 5825 ≤ d) (hd' : d ≤ 5888) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (132/16) (1856/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (132/16) (1856/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price92a (d-5825):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet92a c := by
    constructor
    · norm_num [sheet92a,hy]
    · norm_num [sheet92a,hh]
  have hx := certified92a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (132/16) (1856/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet92a.z : ℝ) = 132 := by norm_num [sheet92a]
  have hk : (sheet92a.k : ℝ) = 1856 := by norm_num [sheet92a]
  rw [hz,hk] at hx
  exact hx hμ
def price93a (i : ℕ) := sheet93a.due i
set_option maxRecDepth 32768 in
theorem primary93a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 2052/64) (hh : c.h = 20/64)
    (hd : 5889 ≤ d) (hd' : d ≤ 5952) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (132/16) (1920/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (132/16) (1920/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price93a (d-5889):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet93a c := by
    constructor
    · norm_num [sheet93a,hy]
    · norm_num [sheet93a,hh]
  have hx := certified93a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (132/16) (1920/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet93a.z : ℝ) = 132 := by norm_num [sheet93a]
  have hk : (sheet93a.k : ℝ) = 1920 := by norm_num [sheet93a]
  rw [hz,hk] at hx
  exact hx hμ
def price94a (i : ℕ) := sheet94a.due i
set_option maxRecDepth 32768 in
theorem primary94a_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 2074/64) (hh : c.h = 20/64)
    (hd : 5953 ≤ d) (hd' : d ≤ 6016) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (132/16) (1920/64),
        μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (132/16) (1920/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price94a (d-5953):ℝ)/1000000 := by
  have hc : Sheet.Follows sheet94a c := by
    constructor
    · norm_num [sheet94a,hy]
    · norm_num [sheet94a,hh]
  have hx := certified94a.primary checked102 g hN c hc (d:=d) hd hd' hb hi hl μ
  change ∀ q ∈ Blend.shortPrimes N (132/16) (1920/64),
      μ q = if q≤0 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 at hμ
  have hz : (sheet94a.z : ℝ) = 132 := by norm_num [sheet94a]
  have hk : (sheet94a.k : ℝ) = 1920 := by norm_num [sheet94a]
  rw [hz,hk] at hx
  exact hx hμ
end ChenLoghat.WindowWide
end
end

/- LoghatDeepGlobal -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open Second.Early ShortBesselRow
open scoped Classical
variable {N q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board} {r : ShortBesselRow}
open ChenLoghat.Dyn (read57 Ticket atomBand_iff atomBand_nodup v_atomBand mask atomBand)
open SpectralChen.Resolvent.Finite (log_bound)
open ChenLoghat (rho hS inactiveMark)
open ChenLoghat.Blend (flow1 shortPrimes charge ramp)
open ChenLoghat.WindowWide (kernel)
open SignedReflection.Targets (GRH)
open Bounds (Band)
namespace BlockData
variable {j : BlockData} {d n : ℕ} {a : Cell}
open ChenLoghat.Dyn (Plain oddList Lower)
open ChenLoghat.Blend (variable_net ramp_gate)
open ChenLoghat.Wide.Allowance (SpanBill)
open ChenLoghat.Wide.Allowance.SquareSum (RangeBill)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
structure Proof (j : BlockData) (u : Costs) : Prop where
  reg : j.band.Regular
  tr : j.Reflects
  f : Rates j u.menu u.lo u.hi
  out : ∃ x : Ticket, Plain (mask (oddList j.k)) false x.val ∧
    Lower u.lo u.hi x u.gross u.pay
  audit : u.audit
  bill : RangeBill (4*j.x.z) u.endpoint u.sum
  span : ∃ code : ℕ, SpanBill u.menu (4*j.x.z) (j.x.u+j.x.h) j.x.h code u.aq u.dq
  check : u.check j = true
  tail : 5/16 * (ChenLoghat.Rough.beyondU u.bound).tailU u.Q ≤
    read57 u.lo * ((u.τ:ℝ)/1000000)
  ends : (j.x.hi:ℝ)/64 - 0.287 - 2*((j.x.u:ℝ)/64) ≤ j.band.stop
  cover : u.rate + u.pay ≤ u.reserve
  funds : (u.cash:ℝ)/100000000000 + u.base + u.margin ≤ u.start
  denom : 0 < u.target
namespace Proof
variable {u : Costs} (p : Proof j u)
include p
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem effective (g : GRH) (x : j.band.Step N d) (he : Even N)
    (hl : 46 ≤ log N) (hu : log N ≤ u.bound)
    (hz : j.band.Z ≤ log N/8) (hy : j.band.y ≤ log N/2)
    (hmax : (log N - 0.836) * 0.6964 ≤ u.weight*log N)
    (hmin : 6*u.weight < u.target*log N*(u.margin*read57 u.lo)) :
    (N:ℝ)/(u.target*log N^2) < (ChenMiddle.count N:ℝ) := by
  have hn : 4 ≤ N := le_trans (by decide) x.size
  obtain ⟨code,hcode⟩ := p.span
  have hg := p.f.starting p.out he (by linarith only [hl]) (exp_le_exp.mpr hz)
  have ho := Costs.ordinary x g p.f p.audit p.bill hcode hl hu (exp_le_exp.mpr hz) hy p.tail
  have hr := p.tr.direct x g (Costs.under x p.check) p.ends
  have gate := ramp_gate x.pane (by rw [x.low];positivity)
  refine variable_net (δ:=u.margin) (κ:=u.weight) (Nat.cast_pos.mpr p.denom) gate
    (by omega) (by linarith only [hl]) (by unfold Costs.weight; positivity)
    hmax (p.tr.ok.cutoff x) ?_ (by unfold Costs.margin;positivity) p.f.density hmin
  have hb := (B_pos hn .first (exp j.band.Z)).le
  have hρ : 0 ≤ rho N := by unfold rho; positivity
  have h₁ := mul_le_mul_of_nonneg_left (Costs.reserve_bound x p.check) hb
  have h₂ := mul_le_mul_of_nonneg_left p.funds hb
  have h₃ := mul_le_mul_of_nonneg_left p.cover (mul_nonneg hb hρ)
  unfold Costs.start at h₂
  linarith only [hg,ho,hr,h₁,h₂,h₃]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem interval (g : GRH) (he : Even N)
    (hl : 46 ≤ log N) (hu : log N ≤ u.bound)
    (hz : j.band.Z ≤ log N/8) (hy : j.band.y ≤ log N/2)
    (hmax : (log N - 0.836) * 0.6964 ≤ u.weight*log N)
    (hmin : 6*u.weight < u.target*log N*(u.margin*read57 u.lo))
    (he₀ : j.band.x.lo ≤ j.band.x.hi)
    (h₁ : (j.band.x.lo:ℝ) ≤ 64*log N+1)
    (h₂ : 64*log N ≤ j.band.x.hi) :
    (N:ℝ)/(u.target*log N^2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Bounds.Band.choose p.reg he₀ h₁ h₂
  exact p.effective g x he hl hu hz hy hmax hmin
end Proof
end BlockData
end Second.Frames.Window.Deep
end
end
