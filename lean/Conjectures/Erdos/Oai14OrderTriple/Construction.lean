import Conjectures.Erdos.Oai14OrderTriple.Construction2
import Conjectures.Erdos.Oai14OrderTriple.Periods
import Conjectures.Erdos.Oai14OrderTriple.Trees2

/-
SPDX-License-Identifier: Apache-2.0
Change the demanded letters one ideal at a time, with every other observation fixed.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

lemma swap_all {α : Type} (Y Z : α → Bill L A) {B₀ : Bill L A}
    (p : α → Asymptotic u)
    (h : ∀ i (B : Bill L A), B₀ ≤ B → (B ⊔ Y i).cost ≤ (B ⊔ Z i).cost + p i)
    (S : Finset α) {B : Bill L A} (hb : B₀ ≤ B) :
    (B ⊔ S.sup Y).cost ≤ (B ⊔ S.sup Z).cost + ∑ i ∈ S, p i := by
  induction S using Finset.induction_on generalizing B with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sup_insert,Finset.sup_insert,Finset.sum_insert hi,
      ← sup_assoc, sup_right_comm B (Y i)]
    apply le_trans (h i _ (hb.trans le_sup_left))
    rw [sup_right_comm,← sup_assoc,add_comm (p i),← add_assoc]
    exact add_le_add (ih (hb.trans le_sup_left)) le_rfl

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Remove the finite field calculations one at a time, charging only the summed shortfall.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable (R : Low K D) (i : R.ι) {m b q : ℕ}
variable [NeZero q]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {c z δ ε : ℝ}
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L (R.k i) T I n}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {N : R.ι → ℕ}
namespace Readout
variable (d : Readout K U A q)
variable {E B : Bill L A}

lemma loss_zero (T : Layout) (η : ℝ) : T.loss η 0 = 0 := by
  induction T with
  | tip => rfl
  | join l r hl hr => simp [Layout.loss,hl,hr]

lemma no_trade (hn : N i = 0) :
    (B ⊔ d.load R i L N H 0).cost ≤ (B ⊔ d.takeOut R i L N (h+t) z).cost +
      Asymptotic.const u (toll R i I T N η H t h z ε) := by
  have ht : toll R i I T N η H t h z ε = 0 := by
    have h0 (a : T.Loc → ℕ → ℝ) : tariff T I (R.k i) 0 a = 0 := by
      exact sum_eq_zero fun _ _ => sum_eq_zero fun j _ => by have := j.isLt; simp [Layout.count] at this
    simp [hn,toll,h0,wage,credit,loss_zero]
  rw [ht,map_zero,add_zero]
  apply Read.cost_mono
  apply sup_le le_sup_left
  refine Read.le_iff.mpr fun W x hx => (d.sees_load R i).mpr ⟨hx.assigns,?_⟩
  intro v j hj
  simp [Layout.count,hn] at hj

structure RangeOK (T : Layout) (N : R.ι → ℕ) (η H t h z ε : ℝ) : Prop where
  slope : 0 ≤ z
  floor : 2*z ≤ t
  pos : 0 ≤ h
  tol : 0 ≤ ε
  angle : 2*η*(H+t) ≤ ε
  room : h+z+T.height*ε ≤ H
  height : 3^T.height*h ≤ H
  margin : bonus T (h+T.height*ε) ≤ H
  width (i : R.ι) : bonus T (h+T.height*ε)*N i ≤ z

lemma trade_all (hc : Counts R T N) (hd : d.Covers R N) (hp : d.Works R E (H+t))
    (sat : Segre.Saturated L) (r : RangeOK R T N η H t h z ε) :
    (E ⊔ d.allIn R L N (H+t) 0).cost ≤ (d.whole R N E t h z).cost +
      Asymptotic.const u (∑ i, toll R i I T N η (H+t) t h z ε) := by
  let δ := h+T.height*ε
  have hh := r.pos
  have he := r.tol
  have hn : 0 ≤ H := le_trans (by positivity) r.height
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have ht : |z| ≤ t := by rw [abs_of_nonneg r.slope]; linarith [r.slope,r.floor]
  rw [map_sum]
  refine le_trans (Read.cost_mono (show E ⊔ d.allIn R L N (H+t) 0 ≤
    (E ⊔ d.allIn R L N t z) ⊔ d.allIn R L N (H+t) 0 from sup_le_sup le_sup_left le_rfl)) ?_
  refine swap_all _ _ (B₀:=E ⊔ d.allIn R L N t z) _ (fun i B hb => ?_) _ le_rfl
  by_cases hni : N i = 0
  · exact d.no_trade R i hni
  obtain ⟨P,hP⟩ := U.board L (R.k i) (hc.div i)
  have hz : δ*N i ≤ z :=
    (mul_le_mul_of_nonneg_right (bonus_le T hδ) (by positivity)).trans (r.width i)
  refine d.cost_trade R i hP sat hn ht hh r.angle he ?_ r.height ?_
  · rw [abs_of_nonneg r.slope]
    linarith [r.room]
  intro W x y hx ho hy hdif
  obtain ⟨hE,hI⟩ := World.sees_sup.mp (hx.mono hb)
  exact run_low R i hP (Nat.pos_of_ne_zero hni) hz hδ rfl (by linarith [show bonus T δ ≤ H from r.margin])
    r.angle he (hp W _ hE) hy ((d.sees_all R hI.assigns).mp hI i)
    (d.gather R hd r.width (hδ.trans (bonus_le T hδ)) hI) hdif
    ((d.sees_out R i hx.assigns).mp ho)

end Readout

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
The linear terms in the gradient and the common translation cancel.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable (R : Low K D) (i : R.ι) {m b q : ℕ}
variable [NeZero q]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {c z δ ε : ℝ}
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L (R.k i) T I n}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {N : R.ι → ℕ}
namespace Readout
variable (d : Readout K U A q)
variable {E B : Bill L A}

lemma wage_sum (I : Sector) (T : Layout) (N : R.ι → ℕ) (η h ε : ℝ) :
    (∑ i, wage T I (R.k i) η (N i) h ε) =
    I.mass * ((h-T.height*ε)*volume R N-2*h*deficit R T N η) := by
  unfold volume deficit
  simp only [Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold wage credit
  ring

lemma toll_sum (I : Sector) (T : Layout) (N : R.ι → ℕ) (η H t h z ε : ℝ) :
    ∑ i, toll R i I T N η H t h z ε = feeIn R N I T H 0 - feeIn R N I T t z -
      I.mass * ((h-T.height*ε)*volume R N-2*h*deficit R T N η) := by
  unfold toll feeIn
  rw [sum_sub_distrib,sum_sub_distrib,wage_sum,neg_zero]

lemma balance (hc : Counts R T N) :
    earned R I T N η h ε =
      (H+t)*I.mass*volume R N + (H+t)*I.mass*volume R N -
        (∑ i, toll R i I T N η (H+t) t h z ε) -
        (∑ i, toll R i I T N η (H+t) t h z ε) -
        feeIn R N I T (h+t+T.height*ε) (2*z) - feeIn R N I T t 0 := by
  rw [toll_sum,fee_flat R hc (H+t),sub_sub,fee_inner R hc]
  unfold earned
  ring

end Readout

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
A lower bound for the extra cost of the full output at zero gradient.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable (R : Low K D) (i : R.ι) {m b q : ℕ}
variable [NeZero q]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {c z δ ε : ℝ}
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L (R.k i) T I n}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {N : R.ι → ℕ}
namespace Readout
variable (d : Readout K U A q)
variable {E B : Bill L A}

lemma saturation (hc : Counts R T N) (hd : d.Covers R N) (hp : d.Works R E (H+t))
    (sat : Segre.Saturated L) (r : RangeOK R T N η H t h z ε) {e : ℝ}
    (hin : E.cost + Asymptotic.const u ((H+t)*I.mass*volume R N-e) ≤
      (E ⊔ d.allIn R L N (H+t) 0).cost) :
    Asymptotic.const u (earned R I T N η h ε-e-e) ≤
      (d.whole R N E t h 0).cost - (E ⊔ d.allIn R L N t 0).cost := by
  have hlo := hin.trans (d.trade_all R hc hd hp sat r)
  have hu := d.cost_high R hc hd hp (z:=2*z) (mul_nonneg (by norm_num) r.slope)
    r.floor r.pos (by linarith [r.room,r.slope]) r.angle r.tol
  have hi := d.input_price R E (N:=N) (t:=t) (z:=0) (by rw [abs_zero]; linarith [r.slope,r.floor])
  have hmid := d.convex R N E t h z
  have hsum := add_le_add (add_le_add hlo hlo) (add_le_add hmid (add_le_add hu hi))
  rw [balance R (H:=H) (t:=t) (z:=z) hc]
  simp only [map_sub,map_add] at hsum ⊢
  apply sub_nonpos.mp
  convert sub_nonpos.mpr hsum using 1
  abel

end Readout

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Identify all equal-depth leaf taps with one tap on the original input.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable (R : Low K D) (i : R.ι) {m b q : ℕ}
variable [NeZero q]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {c z δ ε : ℝ}
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L (R.k i) T I n}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {N : R.ι → ℕ}
namespace Readout
variable (d : Readout K U A q)
variable {E B : Bill L A}
variable {Y : Type} [Finite Y] [Nonempty Y] {C : Env Y} {p : X → Y} {Q : Bill L A}

structure Complete (N : R.ι → ℕ) (p : X → Y) : Prop where
  recovers (x x' : X) : (∀ i v j, j < T.count (N i) v →
    d.digitAt R i v x j = d.digitAt R i v x' j) → p x = p x'
  factors (x x' : X) : p x = p x' → ∀ v, d.src v x = d.src v x'

omit [Finite Y] [Nonempty Y] in
lemma all_flat (hc : d.Complete R N p) (t : ℝ) :
    d.allIn R L N t 0 = Read.tap (up t) (fun _ => p) := by
  refine Read.ext fun W x ha => ?_
  rw [d.sees_all R ha,World.sees_tap,and_iff_right ha]
  simp only [Receives,neg_zero,pitch_flat]
  refine ⟨fun h => ?_,fun h i v j _ => ?_⟩
  · let f (x : X) (i : R.ι) (v : T.Loc) (j : Fin (T.count (N i) v)) :=
      d.digitAt R i v x j
    have hz : W.At (up t) (fun k w => f (x k w)) :=
      World.at_pi.mpr fun i => World.at_pi.mpr fun v =>
        World.at_pi.mpr fun j => h i v j j.isLt
    refine hz.of_factors (.of_forall fun k w w' he => hc.recovers _ _ fun i v j hj => ?_)
    exact congrFun (congrFun (congrFun he i) v) ⟨j,hj⟩
  · exact h.of_factors (.of_forall fun _ _ _ e => congrArg
      (fun a => splice R i a j) (hc.factors _ _ e v))

omit [Finite Y] [Nonempty Y] in
lemma covered (hc : d.Complete R N p) : d.Covers R N := by
  intro ι u L W x s h v
  rw [d.all_flat R hc] at h
  exact (World.sees_tap.mp h).2.of_factors (.of_forall fun _ _ _ e => hc.factors _ _ e v)

lemma flat_gap (hc : d.Complete R N p) (hr : Reset C p E Q t) (h : ℝ) :
    (d.whole R N E t h 0).cost - (E ⊔ d.allIn R L N t 0).cost =
      (Q ⊔ d.allOut R L N h 0).cost - Q.cost := by
  rw [whole,d.all_flat R hc,sup_comm E]
  refine hr.gap (fun W x hx hat => ?_)
  have ha : (W.shift (-up t)).Assigns (fun _ => A) x := by
    rwa [World.assigns_shift_iff hx.assigns,neg_neg]
  simp only [allOut,takeOut,World.sees_finset_sup,World.sees_tap,ha,hx.assigns,true_and,
    World.shift_at,sub_neg_eq_add,ramp,neg_zero,zero_mul,zero_div,add_zero,up_add]

end Readout

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Return to the original temperature after subtracting the common translation.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable (R : Low K D) (i : R.ι) {m b q : ℕ}
variable [NeZero q]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {c z δ ε : ℝ}
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L (R.k i) T I n}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {N : R.ι → ℕ}
namespace Readout
variable (d : Readout K U A q)
variable {E B : Bill L A}
variable {Y : Type} [Finite Y] [Nonempty Y] {C : Env Y} {p : X → Y} {Q : Bill L A}

lemma flat_cost (hc : d.Complete R N p) {a b : ℝ}
    (hst : Steady C p E (Asymptotic.const u a) (Asymptotic.const u b))
    (hy : (heat L C t).cost = Asymptotic.const u (t*I.mass*volume R N)) :
    E.cost + Asymptotic.const u (t*I.mass*volume R N-(b-a)) ≤
      (E ⊔ d.allIn R L N t 0).cost := by
  have h := (hst.price (heat L C t)).1
  rw [hy,heat,Read.comap_tap (.of_forall fun _ => hst.loc),sup_comm] at h
  rw [d.all_flat R hc,map_sub,map_sub]
  apply le_trans _ h
  exact (add_le_add hst.cost.2 le_rfl).trans (le_of_eq (by abel))

lemma raw_cost (hc : Counts R T N) (hd : d.Complete R N p)
    (hp : d.Works R E (H+t)) (hr : Reset C p E Q t) {a b : ℝ}
    (hst : Steady C p E (Asymptotic.const u a) (Asymptotic.const u b))
    (hy : (heat L C (H+t)).cost = Asymptotic.const u ((H+t)*I.mass*volume R N))
    (sat : Segre.Saturated L) (r : RangeOK R T N η H t h z ε) :
    Asymptotic.const u (earned R I T N η h ε-(b-a)-(b-a)) ≤
      (Q ⊔ d.allOut R L N h 0).cost - Q.cost := by
  rw [← d.flat_gap R hd hr]
  exact d.saturation R hc (d.covered R hd) hp sat r
    (d.flat_cost R hd hst hy)

end Readout

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Construct the same shaped tree for arbitrary leaf alphabets, including enlarged ones.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone
namespace Batch
variable {S : Sites K D} (b : Batch S T q) {a : ℕ}
variable {η d H t h J z s : ℝ} {I : Sector} (U : Fan η T I) (Y : T.Loc → Leaf K q)

def source (i : T.Loc) (x : Labels Y) :=
  (b.code i).M *ᵥ (Y i).sig (x i)

lemma source_typed (i : T.Loc) : (paper U Y).Typed (U.tag i) (b.source Y i) :=
  typed_leaf U Y i (fun v => (b.code i).M *ᵥ (Y i).sig v)

def weight (i : T.Loc) (d : ℝ) := (Y i).width + 3*d
def logBound (d : ℝ) := chargeBox T d (fun i => weight Y i d)

lemma logBound_eq (d : ℝ) :
    logBound Y d = (∑ i, (Y i).width) + (3*Fintype.card T.Loc+7*T.joins)*d := by
  unfold logBound chargeBox weight
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

lemma source_small (g : b.Good B ε C) (h : BoxScale S.union q d) (hc : C ≤ exp d)
    (hy : ∀ i x, Small (exp ((Y i).width+d)) ((Y i).sig x))
    (i : T.Loc) (x : Labels Y) :
    Small (exp (weight Y i d)) (b.source Y i x) := by
  intro j σ
  simp only [source,mulVec,dotProduct,map_sum]
  refine (norm_sum_le_of_le _ (n:=fun _ => exp d * exp ((Y i).width+d)) ?_).trans ?_
  · intro k _
    rw [map_mul,norm_mul]
    exact mul_le_mul (((g.bound i).mat j k σ).trans hc) (hy i (x i) k σ)
      (norm_nonneg _) (exp_pos _).le
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h.size (by positivity)).trans_eq ?_
  rw [← exp_add,← exp_add,weight]
  congr 1
  ring

lemma realize (g : b.Good B ε C) (h : BoxScale S.union q d) (hc : C ≤ exp d)
    (hy : ∀ i x, Small (exp ((Y i).width+d)) ((Y i).sig x))
    (hH : 0 ≤ H) (hJ : logBound Y d ≤ J) :
    ∃ F : Figure K (Labels Y) q,
      F.Realizes S.union U (paper U Y) (b.source Y) H (logBound Y d)
        (T.joins * vertexFee K q H J d) :=
  build_tree U h hH (b.source_typed U Y)
    (fun i => add_nonneg (Y i).width_nonneg (mul_nonneg (by norm_num) h.pos))
    (b.source_small Y g h hc hy) hJ

end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
The shaped leaf tuple and the input readings determine each other.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone
namespace Batch
variable {S : Sites K D} (b : Batch S T q) {a : ℕ}
variable {η d H t h J z s : ℝ} {I : Sector} (U : Fan η T I) (Y : T.Loc → Leaf K q)

def reader (F : Figure K (Labels Y) q) (hp : F.env.Local (paper U Y) F.p) :
    Readout K U F.env q where
  src i := b.source Y i ∘ F.p
  out := F.out
  typed i := (b.source_typed U Y i).comp hp

lemma complete [NeZero q] (ha : 2^T.height ∣ a)
    (F : Figure K (Labels (b.inputs a)) q)
    (hp : F.env.Local (paper U (b.inputs a)) F.p) :
    (b.reader U (b.inputs a) F hp).Complete S.union (b.N a) F.p := by
  constructor
  · intro x y eq
    funext l
    have he : T.count b.d l ≤ q := (Nat.div_le_self ..).trans (by have := b.twice; omega)
    refine S.separate (b.code l) (x:=F.p x l) (y:=F.p y l) he fun i j hj => ?_
    rw [S.share_len q b.d a l ha] at hj
    exact eq i l j hj
  · intro x y eq l
    exact congrArg (b.source (b.inputs a) l) eq

lemma raw_small [NeZero q] (ha : 2^T.height ∣ a) (g : b.Good B ε C) (hB : 0 ≤ B)
    (hc : C+cell K ≤ exp d) (i : T.Loc) (x : (b.inputs a i).α) :
    Small (exp ((b.inputs a i).width + d)) ((b.inputs a i).sig x) := by
  rw [exp_add]
  exact fun j σ => ((g.sound b hB ha i).small x j σ).trans
    (mul_le_mul_of_nonneg_left hc (exp_pos _).le)

lemma raw_bound [NeZero q] (ha : 2^T.height ∣ a) (d : ℝ) :
    logBound (b.inputs a) d =
      S.baseWidth a + (3*Fintype.card T.Loc+7*T.joins)*d := by
  rw [logBound_eq]
  simp only [b.size ha,← Finset.sum_mul,T.sum_share,one_mul]

end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Restoring all remaining output digits once a initial segment and a lower literal tap have been read.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable (R : Low K D) (i : R.ι) {m b q : ℕ}
variable [NeZero q]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {c z δ ε : ℝ}
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L (R.k i) T I n}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {N : R.ι → ℕ}
namespace Readout
variable (d : Readout K U A q)
variable {E B : Bill L A}

variable {M : R.ι → ℕ}

lemma single_letter {f : X → G} (hf : A.Typed I f) (hh : h ≤ H) :
    (Read.tap (up H) (fun _ => f) : Bill L A).UB (Read.tap (up h) (fun _ => f))
      (Asymptotic.const u (I.mass * (H-h) * log (Nat.card G))) := by
  have h' := Probe.read_ub (A:=fun _ => A) (f:=fun _ => f)
    (.of_forall fun _ => hf) (Probe.tap (up H) : Probe L I (fun _ => G)) (Probe.tap (up h))
  rw [Probe.read_tap (.of_forall fun _ => hf),Probe.read_tap (.of_forall fun _ => hf),
    Probe.defect_tap] at h'
  simpa only [temp_up,max_eq_left (sub_nonneg.mpr hh),Sector.width_const,Asymptotic.mk_const]
    using h'

def rest (L : Series u) (M N : R.ι → ℕ) (h : ℝ) : Bill L A :=
  univ.sup fun i => (Finset.Ico (M i) (N i)).sup fun j =>
    Read.tap (up h) (fun _ x => splice R i (d.out x) j)

lemma rest_price (hd : A.Typed I d.out) (hh : h ≤ H) (hm : ∀ i, M i ≤ N i) :
    (d.rest R L M N H).UB (d.rest R L M N h)
      (Asymptotic.const u (I.mass * (H-h) * (volume R N - volume R M))) := by
  have hf (i : R.ι) (j : ℕ) := hd.post (fun x => splice R i x j)
  have h' := Read.ub_finset_sup (L:=L) (A:=fun _ => A) (d:=univ)
    (fun i _ => Read.ub_finset_sup (d:=Finset.Ico (M i) (N i))
      (fun j _ => single_letter (hf i j) hh))
  refine h'.weaken (le_of_eq ?_)
  simp only [← map_sum]
  rw [volume,volume,← sum_sub_distrib,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub (hm i)]
  ring

end Readout

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
The bound at full height implies all initial segment lower bounds without introducing an extra test on the auxiliary field.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable (R : Low K D) (i : R.ι) {m b q : ℕ}
variable [NeZero q]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {c z δ ε : ℝ}
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L (R.k i) T I n}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {N : R.ι → ℕ}
namespace Readout
variable (d : Readout K U A q)
variable {E B : Bill L A}

lemma regain {M : R.ι → ℕ} (hd : A.Typed I d.out) (hh : h ≤ H) (hm : ∀ i, M i ≤ N i)
    (hb : ∀ (W : World L) (x : W.Val (fun _ => X)), W.Sees B x →
      W.At (up h) (fun j w => d.out (x j w)) ∧
      ∀ i j, j < M i → W.At (up H) (fun k w => splice R i (d.out (x k w)) j)) :
    (B ⊔ d.allOut R L N H 0).cost ≤ B.cost +
      Asymptotic.const u (I.mass * (H-h) * (volume R N - volume R M)) := by
  have hs : d.rest R L M N h ≤ B := by
    refine Read.le_iff.mpr fun W x hx => World.sees_finset_sup.mpr ⟨hx.assigns,
      fun i _ => World.sees_finset_sup.mpr ⟨hx.assigns,fun j _ => World.sees_tap.mpr ?_⟩⟩
    exact ⟨hx.assigns,(hb W x hx).1.map (fun _ y => splice R i y j)⟩
  have hc := ((d.rest_price R hd hh hm).sup_left B).cost
  rw [sup_eq_left.mpr hs] at hc
  refine le_trans (Read.cost_mono ?_) hc
  apply sup_le le_sup_left
  refine Read.le_iff.mpr fun W x hx => ?_
  obtain ⟨h₁,h₂⟩ := World.sees_sup.mp hx
  refine World.sees_finset_sup.mpr ⟨h₁.assigns,fun i _ =>
    (d.sees_out R i h₁.assigns).mpr (fun j => ?_)⟩
  simp only [ramp,neg_zero,zero_mul,zero_div,add_zero]
  rcases lt_or_ge j.val (M i) with hj|hj
  · exact (hb W _ h₁).2 i j hj
  · have h := (World.sees_finset_sup.mp h₂).2 i (mem_univ _)
    exact (World.sees_tap.mp ((World.sees_finset_sup.mp h).2 j
      (Finset.mem_Ico.mpr ⟨hj,j.isLt⟩))).2

end Readout

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
A common rational modulus accounts for exactly the initial ordinary digits.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
namespace Sites
variable (S : Sites K D) {m n a d : ℕ}

lemma under (q d : ℕ) (hm : m ≤ a) (i : S.union.ι) :
    S.lengths q 0 m i ≤ S.lengths q d a i := by
  rcases i with i|i
  · rw [S.left,S.left]
    gcongr
  · change (if i = S.choice then 0 else 0) ≤ _
    simp

lemma short_total (q m : ℕ) :
    Readout.volume S.union (S.lengths q 0 m) = q * finrank ℚ K * log (D^m:ℝ) := by
  change ∑ i : S.base.ι ⊕ S.primeBase.ι,
    log (Nat.card (S.union.k i)) * (S.lengths q 0 m i) = _
  rw [Fintype.sum_sum_type]
  have hz : ∀ j : S.primeBase.ι, S.lengths q 0 m (Sum.inr j) = 0 :=
    fun j => by simp [lengths]
  simp only [hz,Nat.cast_zero,mul_zero,Finset.sum_const_zero,add_zero,S.left]
  change (∑ i, log (Nat.card (S.base.k i)) * (S.base.m i*m*q:ℕ)) = _
  rw [log_pow,mul_comm (m:ℝ),← mul_assoc, mul_assoc (q:ℝ),← S.base.log_sum,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

lemma splice_eq_of_mem [NeZero q] (R : Low K D) (i : R.ι) (j : ℕ)
    {x y : Fin q → 𝓞 K} {m : ℕ}
    (h : x (idx q j) - y (idx q j) ∈ R.prime i ^ m) (hk : j/q < m) :
    splice R i x j = splice R i y j := by
  apply digit_congr R i _ le_rfl
  rw [← sub_eq_zero,← map_sub,Low.clip_zero]
  exact Ideal.pow_le_pow_right hk h

lemma prefix_decodes [NeZero q] {x y : Fin q → 𝓞 K}
    (hx : ∀ j, modO (D^m) (x j) = modO (D^m) (y j))
    (i : S.union.ι) (j : ℕ) (hj : j < S.lengths q 0 m i) :
    splice S.union i x j = splice S.union i y j := by
  rcases i with i|i
  · have h := hx (idx q j)
    rw [← sub_eq_zero,← map_sub,modO_eq_zero,Nat.cast_pow,dvd_power S.base] at h
    have hk : j/q < S.base.m i*m := (Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr hj
    exact splice_eq_of_mem S.union (Sum.inl i) j (h i) hk
  · simp [lengths] at hj

end Sites

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Recover the whole high observation from an inspected batch and the remaining high digits.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone
namespace Batch
variable {S : Sites K D} (b : Batch S T q) {a : ℕ}
variable {η d H t h J z s : ℝ} {I : Sector} (U : Fan η T I) (Y : T.Loc → Leaf K q)
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {v : FinPlace K} {κ : ℝ} {F : Figure K (Labels Y) q}
variable {m : ℕ} [NeZero q]

lemma prefix_trade (Z : ScaledModel v κ) (o : Readout K U A q) (ho : A.Typed I o.out)
    (hm : m ≤ a) (hh : h ≤ H) (B : Bill Z.series A) :
    (B ⊔ o.allOut S.union Z.series (b.N a) H 0).cost ≤
      (B ⊔ (inspectAt ho (D^m) h H).read Z).cost +
        Asymptotic.const Z.U
          (I.mass * (H-h) * (Readout.volume S.union (b.N a) - q*finrank ℚ K*log (D^m:ℝ))) := by
  rw [← S.short_total]
  refine le_trans (Read.cost_mono (show B ⊔ _ ≤
    (B ⊔ (inspectAt ho (D^m) h H).read Z) ⊔ o.allOut S.union Z.series (b.N a) H 0
      from sup_le_sup le_sup_left le_rfl)) ?_
  refine o.regain S.union ho hh (S.under q b.d hm) (fun W x hx => ?_)
  rw [inspect_read,World.sees_sup,World.sees_sup,World.sees_tap,World.sees_tap] at hx
  refine ⟨hx.2.1.2,fun i j hj => hx.2.2.2.of_factors (.of_forall fun k w w' eq => ?_)⟩
  exact S.prefix_decodes (m:=m) (fun j => congrFun eq j) i j hj

end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Instantiate the output saturation inequality on the constructed finite batch at unit scale.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
namespace Batch
variable {S : Sites K D} (b : Batch S T q) {a : ℕ}
variable {η d H t h J z s : ℝ} {I : Sector} (U : Fan η T I) (Y : T.Loc → Leaf K q)
variable {v : FinPlace K} {κ : ℝ} {m : ℕ} [NeZero q] {r e w : ℝ}
variable {F : Figure K (Labels (b.inputs a)) q}
variable (hF : F.Realizes S.union U (paper U (b.inputs a)) (b.source (b.inputs a)) (J+t) r e)

set_option maxHeartbeats 500000 in
lemma price_raw (Z : ScaledModel v κ) (sat : Segre.Saturated Z.series)
    (ha : 2^T.height ∣ a)
    (hr : Readout.RangeOK S.union T (b.N a) η J t H z ε) :
    Asymptotic.const Z.U (Readout.earned S.union I T (b.N a) η H ε -
        (F.hi-F.lo)-(F.hi-F.lo)) ≤
      (((lowerBy t F.background).read Z) ⊔
        (b.reader U (b.inputs a) F hF.attach.loc).allOut S.union Z.series (b.N a) H 0).cost -
        ((lowerBy t F.background).read Z).cost := by
  have ht : 0 ≤ t := by linarith [hr.slope,hr.floor]
  have hJ : 0 ≤ J := le_trans (by have := hr.pos; positivity) hr.height
  have hs := hF.attach.steady Z (s:=1) zero_le_one
  have he := hF.attach.reset hF.warm ht (le_add_of_nonneg_left hJ) Z (s:=1) zero_le_one
  have hp := Runs.works hF.run
    (fun i => (b.source_typed U (b.inputs a) i).comp hF.attach.loc) Z (s:=1) zero_le_one
  simp only [Test.scale_one,one_mul] at hs he hp
  exact Readout.raw_cost S.union (b.reader U (b.inputs a) F hF.attach.loc)
    (S.legal q b.div ha) (b.complete U ha F hF.attach.loc) hp he hs
    (b.heat_eq U ha (add_nonneg hJ ht)) sat hr

end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Full calibration from below for an inspected initial segment and literal output.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone
namespace Batch
variable {S : Sites K D} (b : Batch S T q) {a : ℕ}
variable {η d H t h J z s : ℝ} {I : Sector} (U : Fan η T I) (Y : T.Loc → Leaf K q)
variable {v : FinPlace K} {κ : ℝ} {m : ℕ} [NeZero q] {r e w : ℝ}
variable {F : Figure K (Labels (b.inputs a)) q}
variable (hF : F.Realizes S.union U (paper U (b.inputs a)) (b.source (b.inputs a)) (J+t) r e)
open WindowPrice
variable (Z : ScaledModel v κ) [Z.WindowLaws]

lemma raw_prefix (sat : Segre.Saturated Z.series) (ha : 2^T.height ∣ a)
    (hr : Readout.RangeOK S.union T (b.N a) η J t H z ε)
    (hm : m ≤ a) (hh : h ≤ H) :
    Readout.earned S.union I T (b.N a) η H ε - 2*e -
      I.mass*(H-h)*(q*finrank ℚ K*(S.baseWidth a-log (D^m:ℝ))) ≤
      Z.testPrice.cost (lowerBy t F.background + inspectAt hF.typed (D^m) h H) -
        Z.testPrice.cost (lowerBy t F.background) := by
  have h₁ := b.price_raw U hF Z sat ha hr
  have h₂ := b.prefix_trade U Z (b.reader U (b.inputs a) F hF.attach.loc)
    hF.typed hm hh ((lowerBy t F.background).read Z)
  rw [N,S.total _ b.twice] at h₂
  rw [← Asymptotic.const_le (u:=Z.U),map_sub,map_sub _ (Z.testPrice.cost _),Z.const_testPrice,
    Z.const_testPrice,Test.read_add,sub_le_iff_le_add]
  rw [mul_sub (q*finrank ℚ K:ℝ),← add_sub_right_comm]
  apply le_trans _ (le_trans h₁ (sub_le_sub h₂ le_rfl))
  rw [Asymptotic.const_le]
  linarith [hF.spread]

end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Keeping the batch and all its readouts after translating the temperature of the background.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus ProbeCalculus.SectorTap Width
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {R : Low K D}
variable {η H κ s a d t ε ℓ J : ℝ} {I : Sector} {T l r : Layout} {g : Angle}
variable {U : Fan η T I} {v : FinPlace K}
variable {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
variable {A : Env X} {B : Env Y} {C : Env Z}

variable {e : ℝ} {f : T.Loc → X → Fin q → 𝓞 K}
variable {F : Figure K X q}

def Figure.trim (F : Figure K X q) (A : Env X) (d : ℝ) : Figure K X q where
  Y := F.Y
  env := F.env
  p := F.p
  out := F.out
  background := lowerBy d F.background
  lo := F.lo+d*entropy A-d*entropy F.env
  hi := F.hi+d*entropy A-d*entropy F.env

lemma Figure.Realizes.trim (hF : F.Realizes R U A f (H+d) a e)
    (hd : 0 ≤ d) (hH : 0 ≤ H) :
    (F.trim A d).Realizes R U A f H a e := by
  refine ⟨⟨hF.attach.lower hF.warm hd (le_add_of_nonneg_left hH),?_,?_,hF.typed,hF.small,hF.separate⟩,
    Runs.lower hF.run hF.attach.taps hd⟩
  · intro v κ L s hs t ht he W z hz hp
    change W.Val (fun _ => F.Y) at z
    have hsd := mul_nonneg hs hd
    have hm := lower_transfer hF.attach.taps L hsd W z hz
    have h := hF.warm L hs (add_nonneg ht hsd) (by rw [mul_add]; gcongr)
      (W.shift (up (s*d))) z hm (by rw [World.shift_at,up_add,add_sub_cancel_right]; exact hp)
    rwa [World.shift_at,up_add,add_sub_cancel_right] at h
  · simp only [Figure.trim]
    linarith [hF.spread]

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Testing all leaf markers and recognizing their profiles in a model.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone
namespace Batch
variable {S : Sites K D} (b : Batch S T q) {a : ℕ}
variable {η d H t h J z s : ℝ} {I : Sector} (U : Fan η T I) (Y : T.Loc → Leaf K q)
open WindowPrice ProbeCalculus
variable {r e : ℝ} {F : Figure K (Labels Y) q} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable (hF : F.Realizes S.union U (paper U Y) (b.source Y) H r e)
variable {M : T.Loc → Multiset (Slot K)}

def pigment (M : T.Loc → Multiset (Slot K)) (t : ℝ) : Test K (paper U Y) :=
  ∑ i, marks (typed_leaf U Y i (Y i).sig) (M i) t

def exhibit (M : T.Loc → Multiset (Slot K)) (t : ℝ) : Test K F.env :=
  F.background + (pigment U Y M t).pull hF.attach.loc

lemma pigment_scale (M : T.Loc → Multiset (Slot K)) (t s : ℝ) :
    (pigment U Y M t).scale s = pigment U Y M (s*t) := by
  simp only [pigment,map_sum,marks_scale]

lemma pigment_add (M N : T.Loc → Multiset (Slot K)) (t : ℝ) :
    pigment U Y (M+N) t = pigment U Y M t + pigment U Y N t := by
  simp only [pigment,Pi.add_apply,marks_add,Finset.sum_add_distrib]

lemma sees_exhibit {W : World L.series} {x : W.Val (fun _ => F.Y)} :
    W.Sees (((b.exhibit U Y hF M t).scale s).read L) x ↔
    W.Sees ((F.background.scale s).read L) x ∧
    ∀ i, Painted L W (U.tag i) (M i) (s*t) (fun u w => (Y i).sig (F.p (x u w) i)) := by
  rw [exhibit,map_add,← Test.pull_scale,pigment_scale,Test.read_add,World.sees_sup,
    Test.read_pull,World.sees_comap (.of_forall fun _ => hF.attach.loc),pigment,
    Test.read_sum,World.sees_finset_sup]
  refine and_congr_right fun h => ?_
  have hx := h.assigns.map (.of_forall fun _ => hF.attach.loc)
  simp only [h.assigns,hx,Finset.mem_univ,true_and,forall_true_left,sees_marks]

end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Every marked output interval supplies the sum of orders at the fixed packet depth.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone
namespace Batch
variable {S : Sites K D} (b : Batch S T q) {a : ℕ}
variable {η d H t h J z s : ℝ} {I : Sector} (U : Fan η T I) (Y : T.Loc → Leaf K q)
open WindowPrice ProbeCalculus
variable {r e : ℝ} {F : Figure K (Labels Y) q} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable (hF : F.Realizes S.union U (paper U Y) (b.source Y) H r e)
variable {M : T.Loc → Multiset (Slot K)}

variable {W : World L.series} {x : W.Val (fun _ => F.Y)}

include hF in
lemma get_actual (hs : 0 ≤ s) (hx : W.Sees ((F.background.scale s).read L) x) :
    Actual S.union W (s*H) U (fun i j w => b.source Y i (F.p (x j w))) (fun j w => F.out (x j w)) := by
  simpa only [sub_zero,Function.comp_apply] using hF.run L hs W x 0 hx.assigns
    (by rw [up_zero,World.shift_zero]; exact hx)

open Jets in
lemma exhibit_jet (laws : Profiles)
    {p : Budget v.resPrime} {P : Prism v.resPrime K} {G : Jets.Frame L.series P p}
    (hg : Ready G) {m : ℕ} (hm : m ≤ p.shifts) {τ : Gal(K/ℚ)} {E : Band}
    (j : T.Loc → ℕ) (hj : 2*(∑ i, j i) ≤ p.n)
    (hc : ∀ i, CheckMark (M i) τ (U.needs E i) (j i))
    (hs : 0 ≤ s) (ht : t ≤ H) (hu : 0 ≤ h) (he : 3^T.height*h ≤ s*t)
    (hx : W.Sees (((b.exhibit U Y hF M t).scale s).read L) x) :
    Glows W G I (m,emb v τ) (∑ i, j i) E h (fun u w => F.out (x u w)) := by
  rw [sees_exhibit] at hx
  have hy := hx.1.assigns.map (.of_forall fun _ => hF.attach.loc)
  refine sends_tree hg.pos hu he hm j hj
    (actual_smaller (b.get_actual U Y hF hs hx.1) (mul_le_mul_of_nonneg_left ht hs)) fun i => ?_
  have hi := hy.typed (.of_forall fun _ => typed_leaf U Y i (Y i).sig)
  exact glows_matrix (painted_glows laws hg hm hi
    (hy.zero.map (fun _ y => (Y i).sig (y i))) (hx.2 i) (hc i)) (b.code i).M

end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Raising only the output initial segment over an existing literal observation.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {q : ℕ}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
variable {v : FinPlace K} {κ η h H : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {z : W.Val (fun _ => X)} {x : X → Fin q → 𝓞 K} (hx : A.Typed I x)

lemma inspect_ub (m : ℕ) [NeZero m] (hh : h ≤ H) :
    ((inspectAt hx m h H).read L).UB ((literal hx h).read L)
      (Asymptotic.const L.U (q*I.mass*(H-h)*(Module.finrank ℚ K*log m))) := by
  let f (y : Fin q → 𝓞 K) := fun j => modO m (y j)
  have h₁ := Readout.single_letter (L:=L.series) (hx.post f) hh
  rw [Nat.card_fun,ModO.card,Nat.card_fin,Nat.cast_pow,Nat.cast_pow,log_pow,log_pow] at h₁
  rw [inspect_read,literal_read]
  refine ((h₁.sup_left _).mono le_rfl (sup_le le_rfl ?_)).weaken ?_
  · refine Read.le_iff.mpr fun W z hz => ?_
    rw [World.sees_tap] at hz ⊢
    exact ⟨hz.1,hz.2.map fun _ => f⟩
  · rw [Asymptotic.const_le]
    exact le_of_eq (by ring)

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Lipschitz cost for all markers of the packet, above the common leaf temperature.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone
namespace Batch
variable {S : Sites K D} (b : Batch S T q) {a : ℕ}
variable {η d H t h J z s : ℝ} {I : Sector} (U : Fan η T I) (Y : T.Loc → Leaf K q)
open WindowPrice ProbeCalculus
variable {r e : ℝ} {F : Figure K (Labels Y) q} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable (hF : F.Realizes S.union U (paper U Y) (b.source Y) H r e)
variable {M : T.Loc → Multiset (Slot K)}

def runLength (M : T.Loc → Multiset (Slot K)) := ∑ i, extent (M i)

lemma runLength_add (M N : T.Loc → Multiset (Slot K)) :
    runLength (M+N) = runLength M + runLength N := by
  simp [runLength,extent_add,Finset.sum_add_distrib]

lemma pigment_ub [L.WindowLaws] (M : T.Loc → Multiset (Slot K)) (hh : h ≤ t) :
    ((pigment U Y M t).read L).UB ((pigment U Y M h).read L)
      (Asymptotic.const L.U (q*I.mass*runLength M*(t-h))) := by
  rw [pigment,pigment,Test.read_sum,Test.read_sum]
  refine (Read.ub_finset_sup (d:=Finset.univ) fun i _ =>
    marks_ub (typed_leaf U Y i (Y i).sig) (M i) hh).weaken ?_
  simp only [U.tag_mass,runLength,← map_sum,← Finset.sum_mul,← Finset.mul_sum]
  exact le_rfl

lemma pigment_low [L.WindowLaws] (M : T.Loc → Multiset (Slot K)) :
    (pigment U Y M h).read L ≤ heat L.series (paper U Y) h := by
  rw [pigment,Test.read_sum]
  exact Finset.sup_le fun i _ => low_marks _ _

end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Lifting all leaf letters to one depth. This recovers the output and pays only one price spread.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone
namespace Batch
variable {S : Sites K D} (b : Batch S T q) {a : ℕ}
variable {η d H t h J z s : ℝ} {I : Sector} (U : Fan η T I) (Y : T.Loc → Leaf K q)
open WindowPrice ProbeCalculus
variable {r e : ℝ} {F : Figure K (Labels Y) q} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable (hF : F.Realizes S.union U (paper U Y) (b.source Y) H r e)
variable {M : T.Loc → Multiset (Slot K)}

def chamber (L : ScaledModel v κ) (h : ℝ) (U : Fan η T I) (F : Figure K (Labels Y) q) :
    Bill L.series F.env :=
  (heat L.series (paper U Y) h).comap (fun _ => F.p) ⊔ F.background.read L

include hF in
lemma chamber_out (hh : 0 ≤ h) (ht : h ≤ H) :
    (literal hF.typed h).read L ≤ chamber Y L h U F := by
  rw [literal_read]
  refine Read.le_iff.mpr fun W x hx => World.sees_tap.mpr ⟨hx.assigns,?_⟩
  rw [chamber,World.sees_sup,World.sees_comap (.of_forall fun _ => hF.attach.loc),heat,
    World.sees_tap] at hx
  have ho := hF.warm L zero_le_one hh (by rwa [one_mul]) W x
    (by rw [Test.scale_one]; exact hx.2) hx.1.2.2
  exact ho.map fun _ => F.out

include hF in
lemma chamber_cost [NeZero q] (hh : 0 ≤ h) :
    (chamber Y L h U F).cost ≤ (F.background.read L).cost +
      Asymptotic.const L.U (h*I.mass*(q*finrank ℚ K*∑ i, (Y i).width)+e) := by
  have h₁ := hF.attach.steady L zero_le_one
  rw [Test.scale_one,one_mul,one_mul] at h₁
  apply le_trans (h₁.price (heat L.series (paper U Y) h)).2
  rw [paper_heat U Y hh]
  apply le_trans _ (add_le_add h₁.cost.1 le_rfl)
  rw [← map_add,← map_add,Asymptotic.const_le]
  linarith [hF.spread]

lemma exhibit_ub [L.WindowLaws] (hh : h ≤ t) :
    ((b.exhibit U Y hF M t).read L).UB (chamber Y L h U F)
      (Asymptotic.const L.U (q*I.mass*runLength M*(t-h))) := by
  rw [exhibit,Test.read_add,Test.read_pull,sup_comm]
  exact (((pigment_ub U Y M hh).mono le_rfl (pigment_low U Y M)).comap
    (.of_forall fun _ => hF.attach.loc)).sup_right _

end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Full calibration from above at any literal depth, with marker capacities subtracted.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone
namespace Batch
variable {S : Sites K D} (b : Batch S T q) {a : ℕ}
variable {η d H t h J z s : ℝ} {I : Sector} (U : Fan η T I) (Y : T.Loc → Leaf K q)
open WindowPrice ProbeCalculus
variable {r e : ℝ} {F : Figure K (Labels Y) q} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable (hF : F.Realizes S.union U (paper U Y) (b.source Y) H r e)
variable {M : T.Loc → Multiset (Slot K)}

def remaining (Y : T.Loc → Leaf K q) (M : T.Loc → Multiset (Slot K)) :=
  (Module.finrank ℚ K : ℝ)*(∑ i, (Y i).width) - runLength M

def net (b : Batch S T q) (U : Fan η T I) (Y : T.Loc → Leaf K q)
    {F : Figure K (Labels Y) q} {H r e : ℝ}
    (hF : F.Realizes S.union U (paper U Y) (b.source Y) H r e)
    (M : T.Loc → Multiset (Slot K)) (t : ℝ) (C : TestPrice K) (P : Test K F.env) :=
  C.cost (b.exhibit U Y hF M t + P) - C.cost F.background - q*I.mass*runLength M*t

lemma upper_prefix [NeZero q] [L.WindowLaws] (m : ℕ) [NeZero m]
    (hh : 0 ≤ h) (ht : h ≤ t) (he : h ≤ H) (hz : h ≤ z) :
    b.net U Y hF M t L.testPrice (inspectAt hF.typed m h z) ≤
      q*I.mass*(h*remaining Y M + (z-h)*(finrank ℚ K*log m)) + e := by
  have hb := b.exhibit_ub U Y hF (M:=M) (L:=L) ht
  have hu := (inspect_ub (L:=L) hF.typed m hz).mono le_rfl (b.chamber_out U Y hF hh he)
  have hv := (hb.sup hu).cost
  rw [sup_idem] at hv
  have hw := hv.trans (add_le_add (b.chamber_cost U Y hF hh) le_rfl)
  rw [← Test.read_add,← L.const_testPrice,← L.const_testPrice,← map_add,← map_add,
    ← map_add,Asymptotic.const_le] at hw
  rw [net,remaining]
  linarith only [hw]

end Batch

end OrderTriple.Shaping
end
