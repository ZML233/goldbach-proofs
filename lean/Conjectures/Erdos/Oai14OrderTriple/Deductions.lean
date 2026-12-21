import Conjectures.Erdos.Oai14OrderTriple.Earnings
import Conjectures.Erdos.Oai14OrderTriple.Rectangular
import Conjectures.Erdos.Oai14OrderTriple.Scales2

/-
SPDX-License-Identifier: Apache-2.0
Encoding the entire input at an auxiliary modulus independent of the measurement matrix.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    {I : Sector} {q m : ℕ} {B H t κ s : ℝ}
    {J R : Type} [Fintype J] [Fintype R] {v : FinPlace K}
open Hall Width ProbeCalculus SectorTap Module
variable {P : J → Panel K q I} {M : Matrix R J (𝓞 K)} {d : R → ℝ}
omit [Fintype J] in
lemma identify (hp : ∀ j x, Small B ((P j).out x)) (hb : 2*B < m)
    {x y : Points P} (he : (fun j k => modO m (sample P x j k)) =
        (fun j k => modO m (sample P y j k))) :
    sample P x = sample P y := by
  funext j k
  obtain ⟨z,hz⟩ := modO_eq_zero.mp (show modO m (sample P x j k - sample P y j k) = 0 by
    rw [map_sub,show modO m (sample P x j k) = modO m (sample P y j k) from
      congrFun (congrFun he j) k,sub_self])
  by_cases h : z = 0
  · exact sub_eq_zero.mp (by rw [hz,h,mul_zero])
  obtain ⟨σ,hσ⟩ := exists_conjugate_one_le_norm h
  have ht : ‖embO σ (sample P x j k - sample P y j k : 𝓞 K)‖ ≤ B+B := by
    rw [map_sub]
    exact (norm_sub_le ..).trans (add_le_add (hp j (x j) k σ) (hp j (y j) k σ))
  rw [hz,map_mul,map_natCast,norm_mul,Complex.norm_natCast,← two_mul] at ht
  exact False.elim (hb.not_ge ((le_mul_of_one_le_right (Nat.cast_nonneg _) hσ).trans ht))

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
A uniform cost bound for all simultaneous transformed taps.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    {I : Sector} {q m : ℕ} {B H t κ s : ℝ}
    {J R : Type} [Fintype J] [Fintype R] {v : FinPlace K}
open Hall Width ProbeCalculus SectorTap Module
variable {P : J → Panel K q I} {M : Matrix R J (𝓞 K)} {d : R → ℝ}
lemma code_ub {ι : Type} {u : Ultrafilter ι} {L : Series u} [Finite X] [Nonempty X] {F : Type} [Finite F] [AddCommGroup F] {h : ℝ} {f : X → F} (hf : A.Typed I f) (hh : 0 ≤ h) :
    (Read.tap (up h) (fun _ => f) : Bill L A).UB ⊥
      (Asymptotic.const u (I.mass * h * log (Nat.card F))) := by
  have h' := Probe.read_ub_bot (A:=fun _ => A) (f:=fun _ => f)
    (.of_forall fun _ => hf) (Probe.tap (up h) : Probe L I (fun _ => F))
  rw [Probe.read_tap (.of_forall fun _ => hf),← Probe.cost_read_id,
    Probe.read_tap (.of_forall fun _ => Env.typed_atom),Read.cost_tap_id_atom_up hh] at h'
  exact h'

lemma rows_bill [NeZero m] (hp : ∀ j x, Small B ((P j).out x)) (hb : 2*B < m)
    (ht : 0 ≤ t) (hd : ∀ i, d i ≤ t) (M : Matrix R J (𝓞 K)) (C : PriceSystem K) :
    C.C.cost (recordRows P M d) ≤
      Fintype.card J * (q*I.mass * (t * (finrank ℚ K * log m))) := by
  suffices h : ∀ L : ScaledModel C.v₀ 0, ((recordRows P M d).read L).UB ⊥
      (Asymptotic.const L.U (Fintype.card J * (q*I.mass * (t * (finrank ℚ K * log m))))) by
    simpa only [C.C_transfer.cost_zero,zero_add] using
      C.C_transfer.cost_le_of_ub (t := recordRows P M d) (t' := 0)
        (c:=Fintype.card J * (q*I.mass * (t * (finrank ℚ K * log m))))
        (fun L => by simpa only [Test.read_zero] using h L)
  intro L
  let f (z : J → Fin q → 𝓞 K) := fun j k => modO m (z j k)
  have hf := code_ub (L:=L.series) ((sample_typed P).post f) ht
  rw [Nat.card_fun,Nat.card_fun,ModO.card,Nat.card_fin,Nat.card_eq_fintype_card,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,log_pow] at hf
  refine (hf.mono ?_ le_rfl).weaken ?_
  · refine Read.le_iff.mpr fun W x hx => ?_
    rw [World.sees_tap] at hx
    refine (rows_iff hx.1).mpr fun i => ?_
    refine (hx.2.cool (b:=up (d i)) (by simp [hd i])).of_factors
      (.of_forall fun a w w' he => ?_)
    exact congrArg (form (M i)) (identify hp hb he)
  · rw [Asymptotic.const_le]
    exact le_of_eq (by ring)

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Reduced-depth recession with separate charges for each prior.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    {I : Sector} {q m : ℕ} {B H t κ s : ℝ}
    {J R : Type} [Fintype J] [Fintype R] {v : FinPlace K}
open Hall Width ProbeCalculus SectorTap Module
variable {P : J → Panel K q I} {M : Matrix R J (𝓞 K)} {d : R → ℝ}
variable (C : PriceSystem K) (v : FinPlace K) (hk : 0 < κ)

include hk in
lemma reduced_survey (hs : s ∈ Set.Icc (0:ℝ) 1)
    (h₀ : t ≤ C.C.cost (orders P m H))
    (hr : C.C.cost (recordRows P M d) ≤ B) :
    s * (t-B) - (∑ i, (C.W v κ).cost (((P i).prior m H).scale s)) ≤
      C.C.cost (survey P m H M d) - (C.W v κ).cost (survey P m H M d) := by
  have hp : (C.W v κ).cost ((orders P m H).scale s) =
      ∑ i, (C.W v κ).cost (((P i).prior m H).scale s) := by
    simp only [orders,pool,map_sum,← Test.pull_scale]
    exact (C.W_transfer v hk).cost_pi (fun i => ((P i).prior m H).scale s)
  have hw := C.recession_add v hk hs (record_taps P M d).pure (orders P m H)
  rw [hp,add_comm (recordRows ..)] at hw
  have hc : t ≤ C.C.cost (survey P m H M d) := h₀.trans
    (C.C_transfer.cost_mono (le_self_add))
  have hl := mul_le_mul_of_nonneg_left (sub_le_sub hc hr) hs.1
  unfold survey at *
  linarith only [hw,hl]

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Separating the marker projection and prefixTap from the scaled prior.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
open OrderTriple.Hall
namespace Batch
variable {S : Sites K D} {b : Batch S T q}

variable {m : ℕ} (p : Panel K q I)
def prefixTap (m : ℕ) (t : ℝ) : Test K p.env :=
  literal (p.typed.post (reduce m)) t

lemma prior_layers (m : ℕ) (s t : ℝ) : (p.prior m t).scale s =
    (p.watch.scale s + prefixTap p m (s*t)) := by
  rw [Panel.prior,map_add]
  congr 1
  change (literal (p.typed.post (reduce m)) t).scale s = _
  simp [prefixTap,literal,Test.tap]

def MarkSave (p : Crate b U H) (Z : ScaledModel v κ) (s r : ℝ) : Prop :=
  ((pigment U p.X p.M (s*H)).read Z).cost ≤
    Asymptotic.const Z.U (q*I.mass*(s*H*runLength p.M-r))

def PrefixSave (Z : ScaledModel v κ) (m : ℕ) (s t r : ℝ) : Prop :=
  (((p.watch.scale s).read Z) ⊔ ((prefixTap p m (s*t)).read Z)).cost ≤
    ((p.watch.scale s).read Z).cost +
      Asymptotic.const Z.U (q*I.mass*(s*t*(finrank ℚ K*log m)-r))

lemma basic_prefix [NeZero m] (hs : 0 ≤ s*t) : PrefixSave p Z m s t 0 := by
  have hx := inspect_ub (L:=Z) p.typed m hs
  rw [inspectAt,Test.read_add,sub_zero] at hx
  have hb : (literal p.typed 0).read Z = ⊥ := by
    rw [literal_read,up_zero]
    exact Read.ext fun W x ha => by
      simp [ha]
  rw [hb,bot_sup_eq] at hx
  rw [PrefixSave,sub_zero,← mul_assoc (q*I.mass)]
  simpa only [sup_bot_eq,prefixTap] using (hx.sup_left ((p.watch.scale s).read Z)).cost

end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Combining the savings at a scaled prior and transferring the resulting price.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
open OrderTriple.Hall
namespace Batch
variable {S : Sites K D} {b : Batch S T q}

variable {m : ℕ} (p : Crate b U H)

lemma basic_marks [NeZero q] [Z.WindowLaws] (hs : 0 ≤ s*H) : MarkSave p Z s 0 := by
  have h := ((pigment_ub (L:=Z) U p.X p.M hs).mono le_rfl (pigment_low U p.X p.M)).cost
  rw [paper_heat U p.X le_rfl,zero_mul,zero_mul,map_zero,zero_add,sub_zero] at h
  rw [MarkSave,sub_zero,mul_comm (s*H),← mul_assoc]
  exact h

lemma layer_price [Z.WindowLaws] (hs : 0 ≤ s) (hr : MarkSave p Z s r)
    (hr' : PrefixSave p.panel Z m s t r') :
    Z.testPrice.cost ((p.panel.prior m t).scale s) ≤
      s*(p.rent+p.e + q*I.mass*(t*(finrank ℚ K*log m))) - q*I.mass*(r+r') := by
  have hb := ((p.ok.attach.steady Z hs).price ((pigment U p.X p.M (s*H)).read Z)).2
  have he : (p.panel.watch.scale s).read Z =
      ((pigment U p.X p.M (s*H)).read Z).comap (fun _ => p.F.p) ⊔
        (p.F.background.scale s).read Z := by
    change (((b.exhibit U p.X p.ok p.M H).scale s).read Z) = _
    rw [exhibit,map_add,← Test.pull_scale,pigment_scale,Test.read_add,Test.read_pull,sup_comm]
  unfold PrefixSave at hr'
  rw [he] at hr'
  have hh := hr'.trans (add_le_add (hb.trans (add_le_add hr le_rfl)) le_rfl)
  rw [prior_layers,← Asymptotic.const_le (u:=Z.U),Z.const_testPrice,Test.read_add,he]
  apply hh.trans
  rw [← map_add,← map_add,Asymptotic.const_le,Crate.rent]
  linarith only [mul_le_mul_of_nonneg_left p.ok.spread hs]

end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Prior savings for arbitrary place and dilation, after transfer to the price system.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
open OrderTriple.Hall
namespace Batch
variable {S : Sites K D} {b : Batch S T q}

variable {m : ℕ} (p : Crate b U H)

def Saves (v : FinPlace K) (κ s t : ℝ) (m : ℕ) (r : ℝ) : Prop :=
  ∀ Z : ScaledModel v κ, ∀ [Z.WindowLaws], ∃ r₁ r₂, MarkSave p Z s r₁ ∧
    PrefixSave p.panel Z m s t r₂ ∧ r ≤ r₁+r₂

lemma saves_nil [NeZero q] [NeZero m] (hh : 0 ≤ s*H) (ht : 0 ≤ s*t) :
    Saves p v κ s t m 0 :=
  fun _ _ => ⟨0,0,basic_marks p hh,basic_prefix p.panel ht,by simp⟩

lemma rebate (pr : Profiles) (P : PriceSystem K) (hk : 0 < κ)
    (hs : 0 ≤ s) (hr : Saves p v κ s t m r) :
    (P.W v κ).cost ((p.panel.prior m t).scale s) ≤
      s*(p.rent+p.e + q*I.mass*(t*(finrank ℚ K*log m))) - q*I.mass*r := by
  refine TestPrice.transferLE (P.W_transfer v hk) (fun C => C.cost ((p.panel.prior m t).scale s))
    (fun _ => s*(p.rent+p.e + q*I.mass*(t*(finrank ℚ K*log m))) - q*I.mass*r)
    (.cost _) (.const _) ?_
  intro Z
  let _ := pr.laws Z
  obtain ⟨_,_,h,h',hh⟩ := hr Z
  exact (layer_price p hs h h').trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_left hh (mul_nonneg (Nat.cast_nonneg _) I.mass_pos.le)) _)

end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Combining disjoint known pieces of one window on a single input.
-/
noncomputable section
namespace OrderTriple.Relief
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree
open Real Finset Filter NumberField ProbeCalculus Profile MeasureTheory
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {q : ℕ}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
variable {v : FinPlace K} {κ s t H : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {z : W.Val (fun _ => X)} {x : X → Fin q → 𝓞 K} (hx : A.Typed I x)
variable {J : Type} {D : Band} {w : Win K A} {R : Bill L.series A}
    {d : Finset J} {B : J → Band} {f g : ℝ → ℝ}
def exposed (L : ScaledModel v κ) (w : Win K A) (f : ℝ → ℝ) : Bill L.series A :=
  (L.view w.cut .id 0 f).read (fun j y => L.glob j (w.x y))

lemma join [L.WindowLaws] (hf : Window 0 f) (hg : Window 0 g) :
    exposed L w (fun r => max (f r) (g r)) = exposed L w f ⊔ exposed L w g := by
  unfold exposed
  rw [← L.view_sup hf.toRadial hg.toRadial,Probe.read_sup w.glob_typed]

lemma known_sum [L.WindowLaws]
    (he : ∀ i ∈ d, w.read L (B i) t s ≤ R)
    (ha : ∀ i ∈ d, ∀ j ∈ d, i ≠ j → ∀ r ∈ B i, r ∉ B j) :
    Window 0 (fun r => ∑ i ∈ d, (B i).lid 0 t s r) ∧
      exposed L w (fun r => ∑ i ∈ d, (B i).lid 0 t s r) ≤ R := by
  induction d using Finset.induction_on with
  | empty =>
    have h := w.read_zero (D:=⟨1,2,zero_lt_one,one_lt_two⟩) L
    have h₀ (E : Band) : E.lid 0 0 0 = fun _ => 0 := by
      funext r
      by_cases hr : r ∈ E
      · simp [E.lid_of_mem _ _ _ hr]
      simp [E.lid_of_notMem _ _ _ hr]
    rw [Win.read,h₀] at h
    simp only [sum_empty]
    exact ⟨.const _,h.le.trans bot_le⟩
  | @insert i d hi ih =>
    have hw := (B i).window_lid 0 t s
    obtain ⟨hu,hv⟩ := ih (fun j hj => he j (mem_insert_of_mem hj))
      (fun j hj k hk => ha j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    have hz : (fun r => ∑ j ∈ insert i d, (B j).lid 0 t s r) =
        (fun r => max ((B i).lid 0 t s r) (∑ j ∈ d, (B j).lid 0 t s r)) := by
      funext r
      rw [sum_insert hi]
      by_cases hr : r ∈ B i
      · have h₀ : ∑ j ∈ d, (B j).lid 0 t s r = 0 :=
          sum_eq_zero fun j hj => (B j).lid_of_notMem _ _ _ (ha i (mem_insert_self ..) j
            (mem_insert_of_mem hj) (by rintro rfl; contradiction) r hr)
        rw [h₀,add_zero,max_eq_left (hw.le ((B i).mem_pos hr))]
      rw [(B i).lid_of_notMem _ _ _ hr,zero_add]
      exact (max_eq_right (sum_nonneg fun j _ => by
        by_cases hj : r ∈ B j
        · rw [(B j).lid_of_mem _ _ _ hj]; exact le_max_left .. 
        rw [(B j).lid_of_notMem _ _ _ hj])).symm
    rw [hz,join hw hu]
    exact ⟨hw.sup hu,sup_le (he i (mem_insert_self ..)) hv⟩

end OrderTriple.Relief
end

/-
SPDX-License-Identifier: Apache-2.0
The exact incremental capacity discount on separated subbands, including reciprocal lids.
-/
noncomputable section
namespace OrderTriple.Relief
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree
open Real Finset Filter NumberField ProbeCalculus Profile MeasureTheory
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {q : ℕ}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
variable {v : FinPlace K} {κ s t H : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {z : W.Val (fun _ => X)} {x : X → Fin q → 𝓞 K} (hx : A.Typed I x)
variable {J : Type} {D : Band} {w : Win K A} {R : Bill L.series A}
    {d : Finset J} {B : J → Band} {f g : ℝ → ℝ}
lemma abate [L.WindowLaws] (hH : 0 ≤ H)
    (he : ∀ i ∈ d, w.read L (B i) t s ≤ R)
    (ha : ∀ i ∈ d, ∀ j ∈ d, i ≠ j → ∀ r ∈ B i, r ∉ B j)
    (hb : ∀ i ∈ d, B i ≤ D)
    (ht : ∀ i ∈ d, ∀ r ∈ B i, t + s/r ∈ Set.Icc 0 H) :
    (w.read L D H 0).UB R
      (Asymptotic.const L.U (w.cut.J.mass * (D.len * H -
        ∑ i ∈ d, ((B i).len * t + s * (B i).width)))) := by
  obtain ⟨hg,hk⟩ := known_sum he ha
  let f := D.lid 0 H 0
  let g := fun r => ∑ i ∈ d, (B i).lid 0 t s r
  have hf : Window 0 f := D.window_lid ..
  have hfg : (fun r => max (f r - g r) 0) = (fun r => f r - g r) := by
    funext r
    apply max_eq_left
    apply sub_nonneg.mpr
    by_cases h : ∃ i ∈ d, r ∈ B i
    · obtain ⟨i,hi,hr⟩ := h
      unfold f g
      rw [sum_eq_single_of_mem i hi,(B i).lid_of_mem _ _ _ hr,
        D.lid_of_mem _ _ _ (hb i hi hr),zero_div,add_zero]
      · exact max_le_max_left _ (ht i hi r hr).2
      intro j hj hn
      exact (B j).lid_of_notMem _ _ _ (ha i hi j hj hn.symm r hr)
    push Not at h
    unfold f g
    rw [sum_eq_zero fun i hi => (B i).lid_of_notMem _ _ _ (h i hi)]
    by_cases hr : r ∈ D
    · exact hf.le (D.mem_pos hr)
    rw [D.lid_of_notMem _ _ _ hr]
  have hi : Integrable f logHaar := by simpa using hf.logIntegrable
  have hj : Integrable g logHaar := by simpa using hg.logIntegrable
  have hm : Integrable (fun r => max (f r - g r) 0) logHaar := hfg.symm ▸ hi.sub hj
  refine ((Probe.read_ub w.glob_typed _ _).mono le_rfl hk).weaken ?_
  rw [L.view_defect hf.toRadial hg.toRadial hm,ScaledModel.Shape.card_id,Nat.cast_one,one_mul,
    Asymptotic.const_le,hfg,integral_sub hi hj]
  apply le_of_eq
  congr 2
  · simpa [f] using D.integral_lid 0 H 0 (by simpa using fun _ _ => hH)
  unfold g
  rw [integral_finsetSum _ (fun i _ => by simpa using ((B i).window_lid 0 t s).logIntegrable)]
  refine sum_congr rfl fun i hi' => ?_
  simpa only [sub_zero] using (B i).integral_lid 0 t s (fun r hr => (ht i hi' r hr).1)

end OrderTriple.Relief
end

/-
SPDX-License-Identifier: Apache-2.0
A finite family of disjoint pieces already supplied on every coordinate of a marker.
-/
noncomputable section
namespace OrderTriple.Relief
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree
open Real Finset Filter NumberField ProbeCalculus Profile MeasureTheory
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {q : ℕ}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
variable {v : FinPlace K} {κ s t H : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {z : W.Val (fun _ => X)} {x : X → Fin q → 𝓞 K} (hx : A.Typed I x)
variable {J : Type} {D : Band} {w : Win K A} {R : Bill L.series A}
    {d : Finset J} {B : J → Band} {f g : ℝ → ℝ}
variable {τ : Gal(K/ℚ)} {M : Multiset (Slot K)} {u : Slot K} {c : ℝ}
def Provides (R : Bill L.series A) (I : Sector) (x : X → Fin q → 𝓞 K)
    (τ : Gal(K/ℚ)) (D : Band) (t s : ℝ) : Prop :=
  ∀ W : World L.series, ∀ z : W.Val (fun _ => X), W.Sees R z → ∀ i,
    L.RealizesProfile W (.full I) (D.lid 0 t s)
      (fun j a => τ⁻¹ • x (z j a) i)

def Inlays (R : Bill L.series A) (I : Sector) (x : X → Fin q → 𝓞 K)
    (u : Slot K) (H c : ℝ) : Prop :=
  ∃ (J : Type) (d : Finset J) (B : J → Band) (t s : ℝ),
    (∀ i ∈ d, Provides R I x u.σ (B i) t s) ∧
    (∀ i ∈ d, ∀ j ∈ d, i ≠ j → ∀ r ∈ B i, r ∉ B j) ∧
    (∀ i ∈ d, B i ≤ u.band) ∧
    (∀ i ∈ d, ∀ r ∈ B i, t + s/r ∈ Set.Icc 0 H) ∧
    c ≤ ∑ i ∈ d, ((B i).len * t + s * (B i).width)

lemma nil : Inlays R I x u H 0 :=
  ⟨Unit,∅,fun _ => u.band,0,0,by simp⟩

lemma single [L.WindowLaws] (hH : 0 ≤ H) (h : Inlays R I x u H c) :
    ((marks hx {u} H).read L).UB R (Asymptotic.const L.U (q*I.mass*(u.band.len * H - c))) := by
  obtain ⟨J,d,B,t,s,he,ha,hb,ht,hc⟩ := h
  have hv (j : Fin q) (i) (hi : i ∈ d) : (marked hx u j).read L (B i) t s ≤ R := by
    refine Read.le_iff.mpr fun W z hz => Win.sees_read.mpr ⟨hz.assigns,he i hi W z hz j⟩
  have hz : ∀ j, (marked hx u j).slope v κ = 0 := fun _ => Win.slope_one rfl
  simp only [marks,Multiset.map_singleton,Multiset.sum_singleton,Test.read_sum,Test.read_win,hz]
  have hu := Read.ub_finset_sup (d:=univ) (S:=fun _ => R) fun j _ => abate hH (hv j) ha hb ht
  refine (hu.mono le_rfl (Finset.sup_le fun _ _ => le_rfl)).weaken ?_
  change (∑ _ : Fin q, Asymptotic.const L.U (I.mass * (u.band.len * H - ∑ i ∈ d, ((B i).len * t + s * (B i).width)))) ≤ _
  rw [← map_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Asymptotic.const_le,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hc _) (mul_nonneg (Nat.cast_nonneg _) I.mass_pos.le)

end OrderTriple.Relief
end

/-
SPDX-License-Identifier: Apache-2.0
Addition and summation rules for marker discounts.
-/
noncomputable section
namespace OrderTriple.Relief
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree
open Real Finset Filter NumberField ProbeCalculus Profile MeasureTheory
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {q : ℕ}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
variable {v : FinPlace K} {κ s t H : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {z : W.Val (fun _ => X)} {x : X → Fin q → 𝓞 K} (hx : A.Typed I x)
variable {J : Type} {D : Band} {w : Win K A} {R : Bill L.series A}
    {d : Finset J} {B : J → Band} {f g : ℝ → ℝ}
variable {M N : Multiset (Slot K)} {u : Slot K} {c c' : ℝ}
def Discount (R : Bill L.series A) (M : Multiset (Slot K)) (H c : ℝ) : Prop :=
  ((marks hx M H).read L).UB R (Asymptotic.const L.U (q*I.mass*(H*extent M-c)))

lemma one [L.WindowLaws] (hH : 0 ≤ H) (h : Inlays R I x u H c) : Discount hx R {u} H c := by
  simpa only [Discount,extent,Multiset.map_singleton,Multiset.sum_singleton,mul_comm H]
    using single hx hH h

variable {hx}
lemma Discount.add (h : Discount hx R M H c) (k : Discount hx R N H c') :
    Discount hx R (M+N) H (c+c') := by
  rw [Discount,marks_add,Test.read_add,extent_add]
  have hh := Read.UB.sup h k
  rw [sup_idem] at hh
  refine hh.weaken ?_
  rw [← map_add,Asymptotic.const_le]
  exact le_of_eq (by ring)

variable (hx)
lemma blank : Discount hx R 0 H 0 := by
  rw [Discount,marks_zero,Test.read_zero,extent_zero,mul_zero,sub_self,mul_zero,map_zero]
  exact (Read.ub_refl _).mono bot_le le_rfl

lemma Discount.sum {M : J → Multiset (Slot K)} {a : J → ℝ}
    (h : ∀ i ∈ d, Discount hx R (M i) H (a i)) :
    Discount hx R (∑ i ∈ d, M i) H (∑ i ∈ d, a i) := by
  induction d using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact blank hx
  | insert i d hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun _ hj => h _ (mem_insert_of_mem hj))

lemma no_deduction [L.WindowLaws] (hH : 0 ≤ H) : Discount hx R M H 0 := by
  induction M using Multiset.induction_on with
  | empty => exact blank hx
  | cons u M ih =>
    rw [← Multiset.singleton_add]
    simpa only [zero_add] using (one hx (u:=u) hH nil).add ih

end OrderTriple.Relief
end

/-
SPDX-License-Identifier: Apache-2.0
Paying the cost of the auxiliary observation once for all covered markers.
-/
noncomputable section
namespace OrderTriple.Relief
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree
open Real Finset Filter NumberField ProbeCalculus Profile MeasureTheory
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {q : ℕ}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
variable {v : FinPlace K} {κ s t H : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {z : W.Val (fun _ => X)} {x : X → Fin q → 𝓞 K} (hx : A.Typed I x)
variable {J : Type} {D : Band} {w : Win K A} {R : Bill L.series A}
    {d : Finset J} {B : J → Band} {f g : ℝ → ℝ}
variable {M N : Multiset (Slot K)} {u : Slot K} {c c' : ℝ}
variable {hx}
lemma Discount.pay (h : Discount hx R M H c)
    (hR : R.UB ⊥ (Asymptotic.const L.U (q*I.mass*c'))) :
    Discount (L:=L) hx ⊥ M H (c-c') := by
  refine (Read.UB.trans h hR).weaken ?_
  rw [← map_add,Asymptotic.const_le]
  exact le_of_eq (by ring)

lemma Discount.lower (h : Discount hx R M H c) (hl : c' ≤ c) : Discount hx R M H c' := by
  refine Read.UB.weaken h ?_
  rw [Asymptotic.const_le]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hl _) (mul_nonneg (Nat.cast_nonneg _) I.mass_pos.le)

lemma Discount.reuse [L.WindowLaws] (hh : 0 ≤ H)
    (h : Discount hx ((marks hx N H).read L) M H c) :
    Discount (L:=L) hx ⊥ (M+N) H c := by
  have ha := (Read.UB.sup_right h ((marks hx N H).read L))
  rw [sup_idem,← Test.read_add,← marks_add] at ha
  have hb := no_deduction (R:=(⊥ : Bill L.series A)) (M:=N) hx hh
  refine (ha.trans hb).weaken ?_
  rw [← map_add,Asymptotic.const_le,extent_add]
  exact le_of_eq (by ring)

end OrderTriple.Relief
end

/-
SPDX-License-Identifier: Apache-2.0
Total marker savings from the leaf estimates.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
open OrderTriple.Hall
namespace Batch
variable {S : Sites K D} {b : Batch S T q}

open OrderTriple.Relief
lemma pigment_discount (p : Crate b U H) (c : T.Loc → ℝ)
    (h : ∀ i, Discount (L:=Z) (typed_leaf U p.X i (p.X i).sig) ⊥ (p.M i) (s*H) (c i)) :
    MarkSave p Z s (∑ i, c i) := by
  have hh := (Read.ub_finset_sup (d:=Finset.univ) fun i _ =>
    (show Read.UB _ _ _ from h i)).cost
  rw [MarkSave,pigment,Test.read_sum]
  simpa only [U.tag_mass,Finset.sup_bot,Read.cost_bot,zero_add,runLength,
    ← map_sum,← Finset.mul_sum,Finset.sum_sub_distrib] using hh

end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
A current marker supplies a reciprocal lid on the Frobenius translate of every subband.
-/
noncomputable section
namespace OrderTriple.Relief
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree
open Real Finset Filter NumberField ProbeCalculus Profile MeasureTheory
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {q : ℕ}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
variable {v : FinPlace K} {κ s t H : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {z : W.Val (fun _ => X)} {x : X → Fin q → 𝓞 K} (hx : A.Typed I x)
variable {J : Type} {D : Band} {w : Win K A} {R : Bill L.series A}
    {d : Finset J} {B : J → Band} {f g : ℝ → ℝ}
variable {M N : Multiset (Slot K)} {u : Slot K} {c c' : ℝ}
open Jets

def lip (v : FinPlace K) (κ : ℝ) := κ * log v.resPrime.val

lemma lip_pos (v : FinPlace K) (hk : 0 < κ) : 0 < lip v κ :=
  mul_pos hk (log_pos (prime_gt _))

lemma by_frob [IsGalois ℚ K] (pr : Profiles) (lo : Lower K)
    (hk : 0 < κ) (hu : v.abv (discr K) = 1) (hm : u ∈ M)
    (hd : ∀ r : ℝ, 0 < r → v.resPrime.val*r ∈ D →
      r ∈ u.band ∧ lip v κ / (v.resPrime.val*r) ≤ H) :
    Provides ((marks hx M H).read L) I x (twist v u.σ) D 0 (lip v κ) := by
  let _ : Profiles := pr
  have hp := one_pos.trans (prime_gt v.resPrime)
  have hl := lip_pos v hk
  have hf := D.window_lid 0 0 (lip v κ)
  have hb : ∀ r : ℝ, 0 < r → r * D.lid 0 0 (lip v κ) r ≤ κ * log v.resPrime.val := by
    intro r hr
    by_cases h : r ∈ D
    · rw [D.lid_of_mem _ _ _ h,zero_add,max_eq_right (div_pos hl hr).le,mul_div_cancel₀ _ hr.ne']
      exact le_rfl
    rw [D.lid_of_notMem _ _ _ h,mul_zero]
    exact hl.le
  intro W z hz i
  have ha := (sees_marks hx M).mp hz |>.2 u hm i
  let y : W.Val (fun _ => 𝓞 K) := fun j a => x (z j a) i
  change L.RealizesProfile W (.full I) _ ((twist v u.σ)⁻¹ • y)
  rw [twist,mul_inv_rev,inv_inv,mul_smul,← realizesProfile_frob_iff lo hk hu hf hb]
  refine ha.mono (u.band.window_up ..).toRadial (hf.dilate hp).toRadial fun r hr => ?_
  by_cases h : v.resPrime.val*r ∈ D
  · obtain ⟨hs,he⟩ := hd r hr h
    rw [D.lid_of_mem _ _ _ h,u.band.up_of_mem _ _ hs,zero_add]
    exact max_le_max_left _ he
  rw [D.lid_of_notMem _ _ _ h]
  exact (u.band.window_up ..).le hr

end OrderTriple.Relief
end

/-
SPDX-License-Identifier: Apache-2.0
Clipping a current band by the inverse image of a nominal old band.
-/
noncomputable section
namespace OrderTriple.Relief
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree
open Real Finset Filter NumberField ProbeCalculus Profile MeasureTheory
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {q : ℕ}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
variable {v : FinPlace K} {κ s t H : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {z : W.Val (fun _ => X)} {x : X → Fin q → 𝓞 K} (hx : A.Typed I x)
variable {J : Type} {D : Band} {w : Win K A} {R : Bill L.series A}
    {d : Finset J} {B : J → Band} {f g : ℝ → ℝ}
variable {p : Nat.Primes} {E E' : Band} {r : ℝ}
open Jets
def meets (p : Nat.Primes) (D E : Band) := ∃ r ∈ E, p.val*r ∈ D

def clip (p : Nat.Primes) (D E : Band) : Band :=
  if h : meets p D E then
    ⟨max E.lo (D.lo/p.val),min E.hi (D.hi/p.val),E.pos.trans_le (le_max_left ..),by
      obtain ⟨r,he,hd⟩ := h
      have hp := one_pos.trans (prime_gt p)
      exact lt_of_le_of_lt (max_le he.1 ((div_le_iff₀' hp).mpr hd.1))
        (lt_min he.2 ((lt_div_iff₀' hp).mpr hd.2))⟩
  else E

lemma on_clip (h : meets p D E) : r ∈ clip p D E ↔ r ∈ E ∧ p.val*r ∈ D := by
  have hp := one_pos.trans (prime_gt p)
  simp only [clip,dite_eq_left h,Band.mem_iff,max_le_iff,lt_min_iff,div_le_iff₀' hp,
    lt_div_iff₀' hp]
  tauto

def trace (p : Nat.Primes) (D E : Band) := (clip p D E).scale p.val (one_pos.trans (prime_gt p))

lemma on_trace (h : meets p D E) : r ∈ trace p D E ↔ r/p.val ∈ E ∧ r ∈ D := by
  rw [trace,Band.mem_scale,on_clip h,mul_div_cancel₀ _ (one_pos.trans (prime_gt p)).ne']

def weight (p : Nat.Primes) := log p.val / p.val
def credit (κ : ℝ) (p : Nat.Primes) (D E : Band) : ℝ :=
  if meets p D E then κ * weight p * (clip p D E).width else 0

lemma credit_pos (hk : 0 < κ) : 0 ≤ credit κ p D E := by
  rw [credit]
  split
  · exact (mul_pos (mul_pos hk (div_pos (log_pos (prime_gt p))
      (one_pos.trans (prime_gt p)))) (Band.width_pos _)).le
  exact le_rfl

lemma credit_eq (h : meets v.resPrime D E) :
    credit κ v.resPrime D E = lip v κ * (trace v.resPrime D E).width := by
  rw [credit,ite_eq_left h,trace,Band.width_scale,weight,lip]
  ring

end OrderTriple.Relief
end

/-
SPDX-License-Identifier: Apache-2.0
Recovering the family of separated pieces at an old marker from the current block.
-/
noncomputable section
namespace OrderTriple.Relief
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree
open Real Finset Filter NumberField ProbeCalculus Profile MeasureTheory
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {q : ℕ}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
variable {v : FinPlace K} {κ s t H : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {z : W.Val (fun _ => X)} {x : X → Fin q → 𝓞 K} (hx : A.Typed I x)
variable {J : Type} {D : Band} {w : Win K A} {R : Bill L.series A}
    {d : Finset J} {B : J → Band} {f g : ℝ → ℝ}
variable {p : Nat.Primes} {E E' : Band} {r : ℝ}
open Jets
variable {M : Multiset (OAI.NumberTheory.Beal.Slot K)} {u : OAI.NumberTheory.Beal.Slot K}

lemma old_rebate [IsGalois ℚ K] (pr : Profiles) (lo : Lower K)
    (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hD : D ≤ u.band)
    (hm : ∀ i ∈ d, ∃ y ∈ M, twist v y.σ = u.σ ∧ B i ≤ y.band)
    (ha : ∀ i ∈ d, ∀ j ∈ d, i ≠ j → ∀ r ∈ B i, r ∉ B j)
    (hh : ∀ i ∈ d, ∀ r ∈ B i, lip v κ / (v.resPrime.val*r) ≤ H) :
    Inlays ((marks hx M H).read L) I x u H (∑ i ∈ d, credit κ v.resPrime D (B i)) := by
  let p := v.resPrime
  have hp := one_pos.trans (prime_gt p)
  refine ⟨J,d.filter (fun i => meets p D (B i)),fun i => trace p D (B i),0,lip v κ,
    fun i hi => ?_,fun i hi j hj hn r hr hr' => ?_,fun i hi r hr => ?_,
    fun i hi r hr => ?_,?_⟩
  · obtain ⟨hi',he⟩ := mem_filter.mp hi
    obtain ⟨y,hy,ht,hb⟩ := hm i hi'
    rw [← ht]
    refine by_frob hx pr lo hk hu hy fun r _ hr => ?_
    have hr' := ((on_trace he).mp hr).1
    rw [mul_div_cancel_left₀ _ hp.ne'] at hr'
    exact ⟨hb hr',hh i hi' _ hr'⟩
  · obtain ⟨hi',he⟩ := mem_filter.mp hi
    obtain ⟨hj',he'⟩ := mem_filter.mp hj
    exact ha i hi' j hj' hn _ ((on_trace he).mp hr).1 ((on_trace he').mp hr').1
  · exact hD ((on_trace (mem_filter.mp hi).2).mp hr).2
  · obtain ⟨hi',he⟩ := mem_filter.mp hi
    have ht := hh i hi' _ ((on_trace he).mp hr).1
    rw [mul_div_cancel₀ _ hp.ne'] at ht
    rw [zero_add]
    exact ⟨(div_pos (lip_pos _ hk) (Band.mem_pos _ hr)).le,ht⟩
  rw [sum_filter]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  by_cases h : meets p D (B i)
  · rw [ite_eq_left h,credit_eq h,mul_zero,zero_add]
  rw [ite_eq_right h,credit,ite_eq_right h]

end OrderTriple.Relief
end

/-
SPDX-License-Identifier: Apache-2.0
An integral formula for the saving on each translated interval.
-/
noncomputable section
namespace OrderTriple.Relief
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree
open Real Finset Filter NumberField ProbeCalculus Profile MeasureTheory
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {q : ℕ}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
variable {v : FinPlace K} {κ s t H : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {z : W.Val (fun _ => X)} {x : X → Fin q → 𝓞 K} (hx : A.Typed I x)
variable {J : Type} {D : Band} {w : Win K A} {R : Bill L.series A}
    {d : Finset J} {B : J → Band} {f g : ℝ → ℝ}
variable {p : Nat.Primes} {E E' : Band} {r : ℝ}
open Jets
def ray (E : Band) := E.lid 0 0 1

lemma ray_at : ray E r = if r ∈ E then 1/r else 0 := by
  by_cases hr : r ∈ E
  · rw [ray,ite_eq_left hr,E.lid_of_mem _ _ _ hr,zero_add,max_eq_right
      (one_div_pos.mpr (E.mem_pos hr)).le]
  rw [ray,ite_eq_right hr,E.lid_of_notMem _ _ _ hr]

lemma ray_l1 (E : Band) : Integrable (ray E) logHaar := by
  simpa only [sub_zero,ray] using (E.window_lid 0 0 1).logIntegrable

lemma ray_total (E : Band) : ∫ r, ray E r ∂logHaar = E.width := by
  simpa [ray] using E.integral_lid 0 0 1 (fun _ hr => by
    rw [zero_add]; exact (one_div_pos.mpr (E.mem_pos hr)).le)

def grant (κ : ℝ) (p : Nat.Primes) (D E : Band) (r : ℝ) :=
  if p.val*r ∈ D then weight p * (κ*ray E r) else 0

lemma grant_eq (κ : ℝ) (p : Nat.Primes) (D E : Band) :
    grant κ p D E = if meets p D E then fun r => (κ*weight p)*ray (clip p D E) r
      else fun _ => 0 := by
  funext r
  unfold grant
  by_cases h : meets p D E
  · rw [ite_eq_left h,ray_at,ray_at,on_clip h]
    split_ifs <;> first | ring1 | tauto
  rw [ite_eq_right h,ray_at]
  split_ifs with hr he
  · exact (h ⟨r,he,hr⟩).elim
  · ring
  rfl

lemma grant_l1 (κ : ℝ) (p : Nat.Primes) (D E : Band) : Integrable (grant κ p D E) logHaar := by
  rw [grant_eq]
  split
  · exact (ray_l1 _).const_mul _
  exact integrable_zero ..

lemma grant_total (κ : ℝ) (p : Nat.Primes) (D E : Band) :
    ∫ r, grant κ p D E r ∂logHaar = credit κ p D E := by
  rw [grant_eq,credit]
  split
  · rw [integral_const_mul,ray_total]
  simp

end OrderTriple.Relief
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform Mertens control on the logarithmic intervals attached to an old band.
-/
noncomputable section
namespace OrderTriple.Relief
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree
open Real Finset Filter NumberField ProbeCalculus Profile MeasureTheory
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {q : ℕ}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
variable {v : FinPlace K} {κ s t H : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {z : W.Val (fun _ => X)} {x : X → Fin q → 𝓞 K} (hx : A.Typed I x)
variable {J : Type} {D : Band} {w : Win K A} {R : Bill L.series A}
    {d : Finset J} {B : J → Band} {f g : ℝ → ℝ}
variable {p : Nat.Primes} {E E' : Band} {r : ℝ}
open Jets
variable {a ε : ℝ} {P : Finset Nat.Primes}

def Average (a ε : ℝ) := ∀ x y : ℝ, a ≤ x → x ≤ y → ∀ P : Finset Nat.Primes,
    (∀ p : Nat.Primes, x < log p.val → log p.val < y → p ∈ P) →
    (∀ p ∈ P, x ≤ log p.val ∧ log p.val ≤ y) →
    |(∑ p ∈ P, weight p)-(y-x)| ≤ ε

lemma mem_log (hr : 0 < r) : p.val*r ∈ D ↔
    log D.lo - log r ≤ log p.val ∧ log p.val < log D.hi - log r := by
  have hp := one_pos.trans (prime_gt p)
  rw [Band.mem_iff,sub_le_iff_le_add,lt_sub_iff_add_lt,← log_mul hp.ne' hr.ne',
    log_le_log_iff D.pos (mul_pos hp hr),log_lt_log_iff (mul_pos hp hr) D.hi_pos]

structure Covers (P : Finset Nat.Primes) (a : ℝ) (D E : Band) : Prop where
  lower : a ≤ log D.lo - log E.hi
  support (p : Nat.Primes) : meets p D E → p ∈ P

lemma Covers.ray_estimate (hc : Covers P a D E) (hm : Average a ε) (hk : 0 < κ) (r : ℝ) :
    (D.len - ε) * (κ*ray E r) ≤ ∑ p ∈ P, grant κ p D E r := by
  by_cases hr : r ∈ E
  · have hp := E.mem_pos hr
    have h := hm (log D.lo - log r) (log D.hi - log r)
      (hc.lower.trans (sub_le_sub_left (log_le_log hp hr.2.le) _))
      (sub_le_sub (log_le_log D.pos D.lt.le) le_rfl)
      (P.filter fun p => p.val*r ∈ D)
      (fun p hl hu => by
        have hd := (mem_log (p:=p) hp).mpr ⟨hl.le,hu⟩
        exact mem_filter.mpr ⟨hc.support p ⟨r,hr,hd⟩,hd⟩)
      (fun p h => by
        have hd := (mem_log hp).mp (mem_filter.mp h).2
        exact ⟨hd.1,hd.2.le⟩)
    rw [sub_sub_sub_cancel_right,← D.len_eq] at h
    have hb := (abs_le.mp h).1
    simp only [grant,← sum_filter,← sum_mul]
    have h' : 0 ≤ κ * ray E r := by rw [ray_at,ite_eq_left hr]; positivity
    exact mul_le_mul_of_nonneg_right (by linarith only [hb]) h'
  simp [grant,ray_at,hr]

end OrderTriple.Relief
end

/-
SPDX-License-Identifier: Apache-2.0
Summing the exact clipped savings without a summation over short mesh subdivisions.
-/
noncomputable section
namespace OrderTriple.Relief
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree
open Real Finset Filter NumberField ProbeCalculus Profile MeasureTheory
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {q : ℕ}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
variable {v : FinPlace K} {κ s t H : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {z : W.Val (fun _ => X)} {x : X → Fin q → 𝓞 K} (hx : A.Typed I x)
variable {J : Type} {D : Band} {w : Win K A} {R : Bill L.series A}
    {d : Finset J} {B : J → Band} {f g : ℝ → ℝ}
variable {p : Nat.Primes} {E E' : Band} {r : ℝ}
open Jets
variable {a ε : ℝ} {P : Finset Nat.Primes}

lemma Covers.lower_bound (hc : Covers P a D E) (hm : Average a ε) (hk : 0 < κ) :
    (D.len - ε) * (κ*E.width) ≤ ∑ p ∈ P, credit κ p D E := by
  have h := integral_mono ((ray_l1 E).const_mul κ |>.const_mul (D.len - ε))
    (integrable_finsetSum P fun p _ => grant_l1 κ p D E) (hc.ray_estimate hm hk)
  rw [integral_finsetSum _ (fun p _ => grant_l1 κ p D E),integral_const_mul,integral_const_mul,
    ray_total] at h
  simpa only [grant_total] using h

open Scale
lemma smooth (i : ℤ) : ∀ᶠ g : Rate in atTop, Average (g.r 2) (g.r i) := by
  obtain ⟨c,hc,hm⟩ := PrimeEstimate.result.mertens
  obtain ⟨x₀,hx⟩ := eventually_atTop.1 hm
  filter_upwards [tiny_exp hc i,(Rate.tendsto_atTop (k:=2) (by decide)).eventually
    (eventually_ge_atTop x₀)] with g ht hg
  intro x y ha hb P hp hP
  have hw := hx x (hg.trans ha) y hb P hp hP
  refine hw.trans ((exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (le_sqrt_of_sq_le ?_) (neg_nonpos.mpr hc.le))).trans (ht.to (reach g i) le_rfl))
  rw [sq,← g.r_add]
  exact ha

end OrderTriple.Relief
end

/-
SPDX-License-Identifier: Apache-2.0
Accounting for old bands with multiplicity and commuting marker and prime sums.
-/
noncomputable section
namespace OrderTriple.Relief
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree
open Real Finset Filter NumberField ProbeCalculus Profile MeasureTheory
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {q : ℕ}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
variable {v : FinPlace K} {κ s t H : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {z : W.Val (fun _ => X)} {x : X → Fin q → 𝓞 K} (hx : A.Typed I x)
variable {J : Type} {D : Band} {w : Win K A} {R : Bill L.series A}
    {d : Finset J} {B : J → Band} {f g : ℝ → ℝ}
variable {p : Nat.Primes} {E E' : Band} {r : ℝ}
open Jets
variable {β : Type} {m : Multiset β} {u u' : β → ℝ}
def total (m : Multiset β) (u : β → ℝ) := (m.map u).sum

@[simp] lemma total_zero (u : β → ℝ) : total 0 u = 0 := by simp [total]
@[simp] lemma total_cons (b : β) (m : Multiset β) (u : β → ℝ) :
    total (b ::ₘ m) u = u b + total m u := by simp [total]
lemma total_add (m n : Multiset β) (u : β → ℝ) :
    total (m+n) u = total m u + total n u := by simp [total]

lemma total_mono (h : ∀ i ∈ m, u i ≤ u' i) : total m u ≤ total m u' := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons b m ih =>
    rw [total_cons,total_cons]
    exact add_le_add (h b (Multiset.mem_cons_self ..)) (ih fun i hi =>
      h i (Multiset.mem_cons_of_mem hi))

lemma sum_total (d : Finset J) (m : Multiset β) (a : J → β → ℝ) :
    ∑ j ∈ d, total m (a j) = total m (fun b => ∑ j ∈ d, a j b) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons b m ih => simp only [total_cons,sum_add_distrib,ih]

lemma total_fee (m : Multiset β) (a : β → ℝ) (u c : ℝ) :
    total m (fun i => (a i - c) * u) = (total m a - m.card * c) * u := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons b m ih =>
    rw [total_cons,ih,total_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    ring

lemma total_discount {a : β → ℝ}
    {y : β → OAI.NumberTheory.Beal.Slot K}
    (h : ∀ b ∈ m, Discount hx R {y b} H (a b)) :
    Discount hx R (m.map y) H (total m a) := by
  induction m using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero,total_zero]; exact blank hx
  | cons b m ih =>
    rw [Multiset.map_cons,total_cons,← Multiset.singleton_add]
    exact (h b (Multiset.mem_cons_self ..)).add (ih fun i hi =>
      h i (Multiset.mem_cons_of_mem hi))

end OrderTriple.Relief
end

/-
SPDX-License-Identifier: Apache-2.0
Eliminating the Frobenius permutation by summing equal label distributions over packets.
-/
noncomputable section
namespace OrderTriple.Relief
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree
open Real Finset Filter NumberField ProbeCalculus Profile MeasureTheory
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {q : ℕ}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
variable {v : FinPlace K} {κ s t H : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {z : W.Val (fun _ => X)} {x : X → Fin q → 𝓞 K} (hx : A.Typed I x)
variable {J : Type} {D : Band} {w : Win K A} {R : Bill L.series A}
    {d : Finset J} {B : J → Band} {f g : ℝ → ℝ}
variable {p : Nat.Primes} {E E' : Band} {r : ℝ}
open Jets
open Module
variable {α β : Type} [Fintype J] {a ε : ℝ} {P : Finset Nat.Primes}
variable {Y : J → Gal(K/ℚ) → Finset α} {F : α → Band}
    {O : Gal(K/ℚ) → Multiset β} {D₀ : β → Band}
def EvenLabels (Y : J → Gal(K/ℚ) → Finset α) :=
  ∀ (τ : Gal(K/ℚ)) (f : α → ℝ),
    ∑ j, ∑ i ∈ Y j τ, f i = ∑ j, ∑ i ∈ Y j 1, f i

def recovered (O : Gal(K/ℚ) → Multiset β) (D₀ : β → Band) (F : α → Band)
    (κ : ℝ) (p : Nat.Primes) (φ : Gal(K/ℚ)) (y : Gal(K/ℚ) → Finset α) :=
  ∑ σ, total (O σ) (fun b => ∑ i ∈ y (σ * φ), credit κ p (D₀ b) (F i))

def untwisted (O : Gal(K/ℚ) → Multiset β) (D₀ : β → Band) (F : α → Band)
    (κ : ℝ) (p : Nat.Primes) (Y : J → Gal(K/ℚ) → Finset α) :=
  ∑ σ, total (O σ) (fun b => ∑ j, ∑ i ∈ Y j 1, credit κ p (D₀ b) (F i))

lemma EvenLabels.cancel (he : EvenLabels Y) (O : Gal(K/ℚ) → Multiset β)
    (D₀ : β → Band) (F : α → Band) (κ : ℝ) (p : Nat.Primes) (φ : Gal(K/ℚ)) :
    ∑ j, recovered O D₀ F κ p φ (Y j) = untwisted O D₀ F κ p Y := by
  unfold recovered untwisted
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_total]
  exact congrArg (total (O σ)) (funext fun b => he _ (fun i => credit κ p (D₀ b) (F i)))

lemma EvenLabels.spread [IsGalois ℚ K] (he : EvenLabels Y) (f : α → ℝ) :
    (∑ j, ∑ τ, ∑ i ∈ Y j τ, f i) / (finrank ℚ K:ℝ) = ∑ j, ∑ i ∈ Y j 1, f i := by
  have hc : Fintype.card Gal(K/ℚ) = finrank ℚ K :=
    Nat.card_eq_fintype_card.symm.trans (IsGalois.card_aut_eq_finrank ℚ K)
  have hh : 0 < finrank ℚ K := finrank_pos
  rw [sum_comm]
  rw [sum_congr rfl (fun τ _ => he τ f)]
  rw [sum_const,card_univ,nsmul_eq_mul,hc,mul_div_cancel_left₀ _ (by positivity)]

end OrderTriple.Relief
end

/-
SPDX-License-Identifier: Apache-2.0
Lower bound obtained after adding the contributions of all old bands.
-/
noncomputable section
namespace OrderTriple.Relief
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree
open Real Finset Filter NumberField ProbeCalculus Profile MeasureTheory
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {q : ℕ}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
variable {v : FinPlace K} {κ s t H : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {z : W.Val (fun _ => X)} {x : X → Fin q → 𝓞 K} (hx : A.Typed I x)
variable {J : Type} {D : Band} {w : Win K A} {R : Bill L.series A}
    {d : Finset J} {B : J → Band} {f g : ℝ → ℝ}
variable {p : Nat.Primes} {E E' : Band} {r : ℝ}
open Jets
open Module
variable {α β : Type} [Fintype J] {a ε : ℝ} {P : Finset Nat.Primes}
variable {Y : J → Gal(K/ℚ) → Finset α} {F : α → Band}
    {O : Gal(K/ℚ) → Multiset β} {D₀ : β → Band}
def complete (P : Finset Nat.Primes) (a : ℝ) (O : Gal(K/ℚ) → Multiset β)
    (D₀ : β → Band) (F : α → Band) :=
  ∀ σ, ∀ b ∈ O σ, ∀ i, Covers P a (D₀ b) (F i)

def length (O : Gal(K/ℚ) → Multiset β) (D₀ : β → Band) (ε : ℝ) :=
  ∑ σ, (total (O σ) (fun b => (D₀ b).len) - (O σ).card * ε)

lemma complete.estimate [IsGalois ℚ K] (h : complete P a O D₀ F)
    (hm : Average a ε) (hk : 0 < κ) (he : EvenLabels Y) :
    length O D₀ ε * ((∑ j, ∑ σ, ∑ i ∈ Y j σ, κ*(F i).width) / (finrank ℚ K:ℝ)) ≤
      ∑ p ∈ P, untwisted O D₀ F κ p Y := by
  rw [he.spread (fun i => κ*(F i).width),length,sum_mul]
  unfold untwisted
  rw [sum_comm (s:=P)]
  refine sum_le_sum fun σ _ => ?_
  rw [← total_fee,sum_total]
  refine total_mono fun b hb => ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun i _ => (h σ b hb i).lower_bound hm hk

lemma complete.sum_over [IsGalois ℚ K] (h : complete P a O D₀ F)
    (hm : Average a ε) (hk : 0 < κ) (he : EvenLabels Y)
    (V : Finset (FinPlace K)) (hw : ∀ f : Nat.Primes → ℝ,
      (∑ v ∈ V, v.place.weight * f v.resPrime) = ∑ p ∈ P, f p) :
    length O D₀ ε * ((∑ j, ∑ σ, ∑ i ∈ Y j σ, κ*(F i).width) / (finrank ℚ K:ℝ)) ≤
      ∑ v ∈ V, v.place.weight * ∑ j, recovered O D₀ F κ v.resPrime (frob v) (Y j) := by
  simp_rw [he.cancel]
  rw [hw (fun p => untwisted O D₀ F κ p Y)]
  exact h.estimate hm hk he

end OrderTriple.Relief
end

/-
SPDX-License-Identifier: Apache-2.0
Finite weighted sums over the fibres of the residue characteristic.
-/
noncomputable section
namespace OrderTriple.Relief
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree
open Real Finset Filter NumberField ProbeCalculus Profile MeasureTheory
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {q : ℕ}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
variable {v : FinPlace K} {κ s t H : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {z : W.Val (fun _ => X)} {x : X → Fin q → 𝓞 K} (hx : A.Typed I x)
variable {J : Type} {D : Band} {w : Win K A} {R : Bill L.series A}
    {d : Finset J} {B : J → Band} {f g : ℝ → ℝ}
variable {p : Nat.Primes} {E E' : Band} {r : ℝ}
open Jets
open Module
variable {α β : Type} [Fintype J] {a ε : ℝ} {P : Finset Nat.Primes}
variable {Y : J → Gal(K/ℚ) → Finset α} {F : α → Band}
    {O : Gal(K/ℚ) → Multiset β} {D₀ : β → Band}
open Weighted

def places (K : Type) [Field K] [NumberField K] (P : Finset Nat.Primes) :
    Finset (FinPlace K) :=
  (total_resPrime K (f:=fun p => if p ∈ P then 1 else 0) (by
    refine (finite_toSet P).subset ?_
    intro p hp
    exact of_not_not fun hn => hp (ite_eq_right hn))).finite.toFinset

lemma mem_places : v ∈ places K P ↔ v.resPrime ∈ P := by
  unfold places
  refine (Set.Finite.mem_toFinset _).trans ?_
  change (if v.resPrime ∈ P then (1:ℝ) else 0) ≠ 0 ↔ _
  simp

lemma sum_places (K : Type) [Field K] [NumberField K] (P : Finset Nat.Primes)
    (f : Nat.Primes → ℝ) :
    (∑ v ∈ places K P, v.place.weight * f v.resPrime) = ∑ p ∈ P, f p := by
  let u (p : Nat.Primes) := if p ∈ P then f p else 0
  have hf : Function.support u ⊆ P := by
    intro p hp
    exact of_not_not fun hn => hp (ite_eq_right hn)
  have hh := (total_resPrime K ((finite_toSet P).subset hf)).eq
  rw [wsum,finsum_eq_sum_of_support_subset _ (s:=places K P) ?_,
    finsum_eq_sum_of_support_subset _ hf] at hh
  · refine (sum_congr rfl fun v hv => congrArg (v.place.weight * ·)
      (show f v.resPrime = u v.resPrime from (ite_eq_left (mem_places.mp hv)).symm)).trans
      (hh.trans (sum_congr rfl fun _ hp => ite_eq_left hp))
  intro v hv
  exact mem_places.mpr (hf (right_ne_zero_of_mul hv))

end OrderTriple.Relief
end

/-
SPDX-License-Identifier: Apache-2.0
Recovering the amount assigned to a multiset of arbitrary old markers on a leaf.
-/
noncomputable section
namespace OrderTriple.Relief
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree
open Real Finset Filter NumberField ProbeCalculus Profile MeasureTheory
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {q : ℕ}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
variable {v : FinPlace K} {κ s t H : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {z : W.Val (fun _ => X)} {x : X → Fin q → 𝓞 K} (hx : A.Typed I x)
variable {J : Type} {D : Band} {w : Win K A} {R : Bill L.series A}
    {d : Finset J} {B : J → Band} {f g : ℝ → ℝ}
variable {p : Nat.Primes} {E E' : Band} {r : ℝ}
open Jets
open Module
variable {α β : Type} [Fintype J] {a ε : ℝ} {P : Finset Nat.Primes}
variable {Y : J → Gal(K/ℚ) → Finset α} {F : α → Band}
    {O : Gal(K/ℚ) → Multiset β} {D₀ : β → Band}
lemma restore [IsGalois ℚ K] [L.WindowLaws]
    (pr : Profiles) (lo : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hH : 0 ≤ H)
    (M : Multiset (OAI.NumberTheory.Beal.Slot K))
    (y : Gal(K/ℚ) → Finset α) (label : Gal(K/ℚ) → β → OAI.NumberTheory.Beal.Slot K)
    (hd : ∀ σ, ∀ b ∈ O σ, D₀ b ≤ (label σ b).band)
    (he : ∀ σ b, (label σ b).σ = σ)
    (hm : ∀ τ, ∀ i ∈ y τ, ∃ u ∈ M, u.σ = τ ∧ F i ≤ u.band)
    (ha : ∀ i j, i ≠ j → ∀ r ∈ F i, r ∉ F j)
    (hh : ∀ i, ∀ r ∈ F i, lip v κ / (v.resPrime.val*r) ≤ H) :
    Discount (L:=L) hx ⊥ ((∑ σ, (O σ).map (label σ)) + M) H
      (recovered O D₀ F κ v.resPrime (frob v) y) := by
  apply Discount.reuse hH
  unfold recovered
  refine Discount.sum hx fun σ _ => total_discount hx fun b hb => one hx hH ?_
  refine old_rebate hx pr lo hk hu (hd σ b hb) (fun i hi => ?_)
    (fun i _ j _ => ha i j) (fun i _ => hh i)
  obtain ⟨u,h₁,h₂,h₃⟩ := hm _ i hi
  exact ⟨u,h₁,by rw [twist,h₂,he,mul_inv_cancel_right],h₃⟩

end OrderTriple.Relief
end

/-
SPDX-License-Identifier: Apache-2.0
Controlling the union of sets of relevant primes by their Mertens weights.
-/
noncomputable section
namespace OrderTriple.Relief
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree
open Real Finset Filter NumberField ProbeCalculus Profile MeasureTheory
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {q : ℕ}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
variable {v : FinPlace K} {κ s t H : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {z : W.Val (fun _ => X)} {x : X → Fin q → 𝓞 K} (hx : A.Typed I x)
variable {J : Type} {D : Band} {w : Win K A} {R : Bill L.series A}
    {d : Finset J} {B : J → Band} {f g : ℝ → ℝ}
variable {p : Nat.Primes} {E E' : Band} {r : ℝ}
open Jets
open Module
variable {α β : Type} [Fintype J] {a ε : ℝ} {P : Finset Nat.Primes}
variable {Y : J → Gal(K/ℚ) → Finset α} {F : α → Band}
    {O : Gal(K/ℚ) → Multiset β} {D₀ : β → Band}
lemma weight_pos (p : Nat.Primes) : 0 < weight p :=
  div_pos (log_pos (prime_gt p)) (one_pos.trans (prime_gt p))

def Within (a h : ℝ) (Q : Nat.Primes → Prop) :=
  ∃ P : Finset Nat.Primes, (∀ p ∈ P, a ≤ log p.val) ∧ (∀ p, Q p → p ∈ P) ∧
    ∑ p ∈ P, weight p ≤ h

variable {h k : ℝ} {Q Q' : Nat.Primes → Prop}

lemma Within.relax (hu : Within a h Q) (hk : h ≤ k) (ht : ∀ p, Q' p → Q p) : Within a k Q' := by
  obtain ⟨P,hp,he,hw⟩ := hu
  exact ⟨P,hp,fun p hr => he p (ht p hr),hw.trans hk⟩

lemma Within.add (hu : Within a h Q) (hv : Within a k Q') :
    Within a (h+k) (fun p => Q p ∨ Q' p) := by
  obtain ⟨P,hp,he,hw⟩ := hu
  obtain ⟨U,hn,hm,hv⟩ := hv
  refine ⟨P∪U,fun p hr => (mem_union.mp hr).elim (hp p) (hn p),
    fun p hr => mem_union.mpr (hr.imp (he p) (hm p)),?_⟩
  have ht : ∑ p ∈ P∪U, weight p + ∑ p ∈ P∩U, weight p = (∑ p ∈ P, weight p) + ∑ p ∈ U, weight p := sum_union_inter
  exact le_trans (le_add_of_nonneg_right (sum_nonneg (s:=P∩U)
    fun p _ => (weight_pos p).le)) (ht.le.trans (add_le_add hw hv))

lemma within_sum (s : Finset α) (u : α → ℝ) (f : α → Nat.Primes → Prop)
    (h : ∀ i ∈ s, Within a (u i) (f i)) :
    Within a (∑ i ∈ s, u i) (fun p => ∃ i ∈ s, f i p) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | insert i d hi ih =>
    rw [sum_insert hi]
    have h₁ := h i (mem_insert_self ..)
    have h₂ := ih (fun j hj => h j (mem_insert_of_mem hj))
    refine (h₁.add h₂).relax le_rfl ?_
    simp

end OrderTriple.Relief
end

/-
SPDX-License-Identifier: Apache-2.0
Bounding weighted prime pools by sums of logarithmic lengths with multiplicity.
-/
noncomputable section
namespace OrderTriple.Relief
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree
open Real Finset Filter NumberField ProbeCalculus Profile MeasureTheory
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {q : ℕ}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
variable {v : FinPlace K} {κ s t H : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {z : W.Val (fun _ => X)} {x : X → Fin q → 𝓞 K} (hx : A.Typed I x)
variable {J : Type} {D : Band} {w : Win K A} {R : Bill L.series A}
    {d : Finset J} {B : J → Band} {f g : ℝ → ℝ}
variable {p : Nat.Primes} {E E' : Band} {r : ℝ}
open Jets
open Module
variable {α β : Type} [Fintype J] {a ε : ℝ} {P : Finset Nat.Primes}
variable {Y : J → Gal(K/ℚ) → Finset α} {F : α → Band}
    {O : Gal(K/ℚ) → Multiset β} {D₀ : β → Band}
lemma within_interval (hm : Average a ε) (x y : ℝ) (ha : a ≤ x) (hy : x ≤ y) :
    Within a (y-x+ε) (fun p => x ≤ log p.val ∧ log p.val ≤ y) := by
  let U := (PrimeEstimate.primes y).filter fun p => x ≤ log p.val
  have hu (p : Nat.Primes) : p ∈ U ↔ x ≤ log p.val ∧ log p.val ≤ y := by
    simp only [U,mem_filter,PrimeEstimate.mem_primes,and_comm]
  refine ⟨U,fun p h => ha.trans ((hu p).mp h).1,fun p => (hu p).mpr,?_⟩
  have he := hm x y ha hy U (fun p h h' => (hu p).mpr ⟨h.le,h'.le⟩)
    (fun p => (hu p).mp)
  linarith only [(abs_le.mp he).2]

lemma within_multiset (m : Multiset β) (h : β → ℝ) (f : β → Nat.Primes → Prop)
    (hu : ∀ i ∈ m, Within a (h i) (f i)) :
    Within a (total m h) (fun p => ∃ i ∈ m, f i p) := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | cons i d ih =>
    rw [total_cons]
    have h₁ := hu i (Multiset.mem_cons_self ..)
    have h₂ := ih (fun j hj => hu j (Multiset.mem_cons_of_mem hj))
    refine (h₁.add h₂).relax le_rfl ?_
    simp

end OrderTriple.Relief
end

/-
SPDX-License-Identifier: Apache-2.0
Cost of a literal window when a subprobe has already been supplied.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open Real Finset Filter NumberField
open scoped BigOperators Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ} {p : Nat.Primes}
    {r t : ℝ} {D E B : Band} {S : Finset ℝ} {i : α}
variable {f : α → Band} {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {P : Prism v.resPrime K}
open OAI.NumberTheory.Transcendence.Arith.Local
open scoped Topology Matrix
open ProbeCalculus.BProbe
open OrderTriple.Tree OAI.NumberTheory.Beal.WindowPrice
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
    {q m : ℕ} {h c κ : ℝ} {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {G : Type} [Finite G] [AddCommGroup G] {y : X → G}
    {U : Bill L A} {W : World L} {z : W.Val (fun _ => X)}
    {x : X → Fin q → 𝓞 K} [NeZero m]
lemma read_cut (hy : A.Typed I y) (hh : 0 ≤ h)
    (Q : BProbe L I (fun _ => G)) (hc : Q.Ceil h)
    (ho : ∀ (W : World L) (z : W.Val (fun _ => X)), W.Sees U z →
      W.Has Q.raw (fun i w => y (z i w))) :
    (Read.tap (up h) (fun _ => y) : Bill L A).UB U
      (Asymptotic.const u (I.mass * (h * log (Nat.card G) - Q.cap))) := by
  have ht : ∀ᶠ (_ : ι) in u, A.Typed I y := .of_forall fun _ => hy
  let F : BProbe L I (fun _ => G) := tap h
  have he := Probe.read_ub (A:=fun _ => A) (f:=fun _ => y) ht F.raw Q.raw
  rw [← scale_defect,defect_of_ge ((le_tap hh).mpr hc),cap_tap hh,
    scale_apply,raw_tap hh,Probe.read_tap ht] at he
  exact he.mono le_rfl (Read.le_iff.mpr fun W z hz =>
    (World.sees_read ht).mpr ⟨hz.assigns,ho W z hz⟩)

lemma read_price (hy : A.Typed I y) (Q : BProbe L I (fun _ => G)) :
    (Q.raw.read (fun _ => y) : Bill L A).UB ⊥
      (Asymptotic.const u (I.mass * Q.cap)) := by
  rw [← scale_apply,← defect_bot Q,scale_defect,raw_bot]
  exact Probe.read_ub_bot (A:=fun _ => A) (f:=fun _ => y)
    (.of_forall fun _ => hy) Q.raw

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Summing the conditional residue cost over the coordinates of a packet.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open Real Finset Filter NumberField
open scoped BigOperators Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ} {p : Nat.Primes}
    {r t : ℝ} {D E B : Band} {S : Finset ℝ} {i : α}
variable {f : α → Band} {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {P : Prism v.resPrime K}
open OAI.NumberTheory.Transcendence.Arith.Local
open scoped Topology Matrix
open ProbeCalculus.BProbe
open OrderTriple.Tree OAI.NumberTheory.Beal.WindowPrice
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
    {q m : ℕ} {h c κ : ℝ} {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {G : Type} [Finite G] [AddCommGroup G] {y : X → G}
    {U : Bill L A} {W : World L} {z : W.Val (fun _ => X)}
    {x : X → Fin q → 𝓞 K} [NeZero m]
variable {Z : ScaledModel v κ} {R : Bill Z.series A}

lemma prefix_cut (hx : A.Typed I x) (hh : 0 ≤ h)
    (Q : BProbe Z.series I (fun _ => ModO K m)) (hc : Q.Ceil h)
    (ho : ∀ (W : World Z.series) (z : W.Val (fun _ => X)), W.Sees R z → ∀ j,
      W.Has Q.raw (fun i w => modO m (x (z i w) j))) :
    ((literal (hx.post (Tree.reduce m)) h).read Z).UB R
      (Asymptotic.const Z.U (q * I.mass * (h * (Module.finrank ℚ K * log m) - Q.cap))) := by
  have he := Read.ub_finset_sup (d:=univ) (S:=fun _ => R) fun j _ =>
    read_cut (hx.post fun y => modO m (y j)) hh Q hc fun W z hz => ho W z hz j
  refine (he.mono ?_ (Finset.sup_le fun _ _ => le_rfl)).weaken ?_
  · rw [literal_read]
    refine Read.le_iff.mpr fun W z hz => World.sees_tap.mpr ⟨hz.assigns,?_⟩
    rw [World.at_pi]
    exact fun j => (World.sees_tap.mp ((World.sees_finset_sup.mp hz).2 j
      (mem_univ _))).2.map (fun _ => ModO.rep (RingOfIntegers.basis K))
  rw [sum_const,card_univ,Fintype.card_fin,← map_nsmul,nsmul_eq_mul,ModO.card,
    Nat.cast_pow,log_pow,← mul_assoc,← mul_assoc]

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Auxiliary read of a common probe in every leaf coordinate.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open Real Finset Filter NumberField
open scoped BigOperators Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ} {p : Nat.Primes}
    {r t : ℝ} {D E B : Band} {S : Finset ℝ} {i : α}
variable {f : α → Band} {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {P : Prism v.resPrime K}
open OAI.NumberTheory.Transcendence.Arith.Local
open scoped Topology Matrix
open ProbeCalculus.BProbe
open OrderTriple.Tree OAI.NumberTheory.Beal.WindowPrice
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
    {q m : ℕ} {h c κ : ℝ} {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {G : Type} [Finite G] [AddCommGroup G] {y : X → G}
    {U : Bill L A} {W : World L} {z : W.Val (fun _ => X)}
    {x : X → Fin q → 𝓞 K} [NeZero m]
variable (m)
def reading (A : Env X) (x : X → Fin q → 𝓞 K) (Q : BProbe L I (fun _ => ModO K m)) :
    Bill L A := univ.sup fun j => Q.raw.read (fun _ y => modO m (x y j))

variable {m}
lemma cost_reading (hx : A.Typed I x) (Q : BProbe L I (fun _ => ModO K m)) :
    (reading m A x Q).UB ⊥ (Asymptotic.const u (q * I.mass * Q.cap)) := by
  have he := Read.ub_finset_sup (d:=univ) fun j _ =>
    read_price (hx.post fun y => modO m (y j)) Q
  simpa only [reading,Finset.sup_bot,← map_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_assoc] using! he

lemma sees_reading (hx : A.Typed I x) (Q : BProbe L I (fun _ => ModO K m))
    (hz : W.Sees (reading m A x Q) z) (j : Fin q) :
    W.Has Q.raw (fun i w => modO m (x (z i w) j)) :=
  ((World.sees_read (A:=fun _ => A) (f:=fun _ y => modO m (x y j))
     (.of_forall fun _ => hx.post (fun y => modO m (y j)))).mp
     ((World.sees_finset_sup.mp hz).2 j (mem_univ _))).2

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Conversion of individual order-one observations into marked profiles on the scaled pieces.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open Real Finset Filter NumberField
open scoped BigOperators Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ} {p : Nat.Primes}
    {r t : ℝ} {D E B : Band} {S : Finset ℝ} {i : α}
variable {f : α → Band} {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {P : Prism v.resPrime K}
open OAI.NumberTheory.Transcendence.Arith.Local
open scoped Topology Matrix
open ProbeCalculus.BProbe
open OrderTriple.Tree OAI.NumberTheory.Beal.WindowPrice
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
    {q m : ℕ} {h c κ : ℝ} {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {G : Type} [Finite G] [AddCommGroup G] {y : X → G}
    {U : Bill L A} {W : World L} {z : W.Val (fun _ => X)}
    {x : X → Fin q → 𝓞 K} [NeZero m]
open Profile
namespace Mosaic
variable {M : Mosaic v.resPrime f} {a : Orders K α} {b : Budget v.resPrime}
  {Z : ScaledModel v κ} {T : Frame Z.series P b} (hr : M.Room a b c h)
  {τ : Gal(K/ℚ)} {E' : ↥M.pieces} {j : ℕ} {l : ℝ}
  {Y : Z.ι → Type} {W' : World Z.series}
lemma Room.light (pr : Profiles) (hT : Ready T)
    {x' : W'.Val (fun _ => 𝓞 K)} (ht : W'.Typed I x') (ha : W'.At 0 x')
    (ho : W'.Has (hr.observe T I).raw (T.push W' x'))
    {y : M.Key} (hy : y ∈ M.visits i) (hn : a i τ = 1) :
    Z.RealizesProfile W' (.full I)
      (((M.cell y).scale (κ*c) (mul_pos hT.pos hr.scale)).lid 0 h 0) (τ⁻¹ • x') := by
  let := pr
  let z : M.Hits y.1 := ⟨(y.2,i),mem_filter.mpr ⟨mem_univ _,(M.mem_visits y).mp hy⟩⟩
  have hj : T.jet I (y.2,emb v τ) 1 (hr.bar y.1) ≤ hr.observe T I := by
    rw [← hn]
    have h1 := Finset.le_sup (f:=fun t => T.jet I (M.slot y.1 t) (M.orders y.1 a t)
      (hr.bar y.1)) (mem_univ ((z,τ) : M.Bundle y.1))
    have h2 := Finset.le_sup (f:=fun E =>
        T.mixed I univ (M.slot E) (M.orders E a) (hr.bar E)) (mem_univ y.1)
    exact le_trans (b:=T.mixed I univ (M.slot y.1) (M.orders y.1 a) (hr.bar y.1)) h1 h2
  refine hT.realizesProfile (c:=.full I) (x:=x') (τ:=τ) (g:=hr.bar y.1) (m:=y.2.val) (y.2.isLt.le.trans hr.shifts)
    ht ha (World.supplies_full.mpr (ho.mono (raw_mono hj))) (Band.window_lid ..) ?_
  intro r _
  have he : (M.cell y).scale (κ*c) (mul_pos hT.pos hr.scale) =
      (hr.band y.1).scale (freq v κ y.2) (freq_pos hT.pos) := by
    rw [cell,lift,band,Band.scale_scale,Band.scale_scale]
    congr 1
    rw [freq,factor,mul_right_comm]
  rw [he]
  by_cases hy' : r ∈ hr.band y.1
  · have hm : freq v κ y.2 * r ∈ (hr.band y.1).scale (freq v κ y.2) (freq_pos hT.pos) := by
      rw [Band.mem_scale,mul_div_cancel_left₀ _ (freq_pos hT.pos).ne']
      exact hy'
    rw [Band.lid_of_mem _ _ _ _ hm,zero_div,add_zero,max_eq_right hr.height,
      (hr.flat _).of_mem hy']
  rw [Band.lid_of_notMem _ _ _ _ (by
    rwa [Band.mem_scale,mul_div_cancel_left₀ _ (freq_pos hT.pos).ne'])]
  exact (hr.bar _).nonneg _

end Mosaic

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
The literal observation pays exactly the linear term less the contact saving.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open Real Finset Filter NumberField
open scoped BigOperators Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ} {p : Nat.Primes}
    {r t : ℝ} {D E B : Band} {S : Finset ℝ} {i : α}
variable {f : α → Band} {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {P : Prism v.resPrime K}
open OAI.NumberTheory.Transcendence.Arith.Local
open scoped Topology Matrix
open ProbeCalculus.BProbe
open OrderTriple.Tree OAI.NumberTheory.Beal.WindowPrice
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
    {q m : ℕ} {h c κ : ℝ} {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {G : Type} [Finite G] [AddCommGroup G] {y : X → G}
    {U : Bill L A} {W : World L} {z : W.Val (fun _ => X)}
    {x : X → Fin q → 𝓞 K} [NeZero m]
open Profile
namespace Mosaic
variable {M : Mosaic v.resPrime f} {a : Orders K α} {b : Budget v.resPrime}
  {Z : ScaledModel v κ} {T : Frame Z.series P b} (hr : M.Room a b c h)
  {τ : Gal(K/ℚ)} {E' : ↥M.pieces} {j : ℕ} {l : ℝ}
  {Y : Z.ι → Type} {W' : World Z.series}
def Room.source (hr : M.Room a b c h) (T : Frame Z.series P b)
    (A : Env X) (I : Sector) (x : X → Fin q → 𝓞 K) :=
  reading (v.resPrime.val^b.n) A x ((hr.observe T I).pull T.lit)

lemma Room.expense (hx : A.Typed I x) (T : Frame Z.series P b) (h0 : M.Fits P a c h 0) :
    (hr.source T A I x).UB ⊥ (Asymptotic.const Z.U
      (q * I.mass * (breadth f a * h - M.contact P a / c))) := by
  rw [← hr.price_one T (I:=I) h0,← hr.cap_lit T]
  exact cost_reading hx _

lemma Room.seen (hx : A.Typed I x)
    {z : W'.Val (fun _ => X)} (hz : W'.Sees (hr.source T A I x) z) (j : Fin q) :
    W'.Has (hr.observe T I).raw (T.push W' (fun i w => x (z i w) j)) :=
  (has_pull.mp (sees_reading hx ((hr.observe T I).pull T.lit) hz j)).2

end Mosaic

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Disjoint folded cells recover the entire nominal length of an active marker.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open Real Finset Filter NumberField
open scoped BigOperators Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ} {p : Nat.Primes}
    {r t : ℝ} {D E B : Band} {S : Finset ℝ} {i : α}
variable {f : α → Band} {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {P : Prism v.resPrime K}
open OAI.NumberTheory.Transcendence.Arith.Local
open scoped Topology Matrix
open ProbeCalculus.BProbe
open OrderTriple.Tree OAI.NumberTheory.Beal.WindowPrice
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
    {q m : ℕ} {h c κ : ℝ} {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {G : Type} [Finite G] [AddCommGroup G] {y : X → G}
    {U : Bill L A} {W : World L} {z : W.Val (fun _ => X)}
    {x : X → Fin q → 𝓞 K} [NeZero m]
open Profile
namespace Mosaic
variable {M : Mosaic v.resPrime f} {a : Orders K α} {b : Budget v.resPrime}
  {Z : ScaledModel v κ} {T : Frame Z.series P b} (hr : M.Room a b c h)
  {τ : Gal(K/ℚ)} {E' : ↥M.pieces} {j : ℕ} {l : ℝ}
  {Y : Z.ι → Type} {W' : World Z.series}
lemma Room.fill (pr : Profiles) (hT : Ready T) (hx : A.Typed I x)
    {w : OAI.NumberTheory.Beal.Slot K} (hn : a i w.σ = 1)
    (hin : (f i).scale (κ*c) (mul_pos hT.pos hr.scale) ≤ w.band) :
    Relief.Inlays (hr.source T A I x) I x w h ((f i).len * h) := by
  let hs := mul_pos hT.pos hr.scale
  refine ⟨M.Key,M.visits i,fun y => (M.cell y).scale (κ*c) hs,h,0,?_,?_,?_,?_,?_⟩
  · intro y hy W z hz j
    exact hr.light pr hT (x':=fun k r => x (z k r) j)
      (hz.assigns.typed (.of_forall fun _ => hx.post (fun y => y j)))
      (hz.assigns.zero.map (fun _ y => x y j)) (hr.seen hx hz j) hy hn
  · intro y _ y' _ hne r h₁ h₂
    exact hne (M.exclusive ((Band.mem_scale ..).mp h₁) ((Band.mem_scale ..).mp h₂))
  · exact fun y hy _ hy' => hin ((Band.mem_scale ..).mpr ((M.mem_visits y).mp hy
      ((Band.mem_scale ..).mp hy')))
  · intro y hy r hr'
    rw [zero_div,add_zero]
    exact ⟨hr.height,le_rfl⟩
  simp only [cell,lift,Band.len_scale,zero_mul,add_zero,← Finset.sum_mul,M.lengths,le_refl]

end Mosaic

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Taking the union of the marker discounts on a zero-one array of orders.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open Real Finset Filter NumberField
open scoped BigOperators Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ} {p : Nat.Primes}
    {r t : ℝ} {D E B : Band} {S : Finset ℝ} {i : α}
variable {f : α → Band} {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {P : Prism v.resPrime K}
open OAI.NumberTheory.Transcendence.Arith.Local
open scoped Topology Matrix
open ProbeCalculus.BProbe
open OrderTriple.Tree OAI.NumberTheory.Beal.WindowPrice
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
    {q m : ℕ} {h c κ : ℝ} {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {G : Type} [Finite G] [AddCommGroup G] {y : X → G}
    {U : Bill L A} {W : World L} {z : W.Val (fun _ => X)}
    {x : X → Fin q → 𝓞 K} [NeZero m]
open Profile
namespace Mosaic
variable {M : Mosaic v.resPrime f} {a : Orders K α} {b : Budget v.resPrime}
  {Z : ScaledModel v κ} {T : Frame Z.series P b} (hr : M.Room a b c h)
  {τ : Gal(K/ℚ)} {E' : ↥M.pieces} {j : ℕ} {l : ℝ}
  {Y : Z.ι → Type} {W' : World Z.series}
open Relief
abbrev Mark (K : Type) [Field K] [NumberField K] := OAI.NumberTheory.Beal.Slot K

def binary (y : Gal(K/ℚ) → Finset α) : Orders K α :=
  fun i τ => if i ∈ y τ then 1 else 0

lemma binary_length (y : Gal(K/ℚ) → Finset α) :
    breadth f (binary y) * h =
    ∑ τ, total (y τ).val (fun i => (f i).len * h) := by
  simp only [breadth,binary,Finset.mul_sum,Finset.sum_mul,Nat.cast_ite,Nat.cast_one,
    Nat.cast_zero,mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,univ_inter]
  rfl

lemma Room.markers [Z.WindowLaws] (pr : Profiles)
    {y : Gal(K/ℚ) → Finset α} (hr : M.Room (binary y) b c h) (hT : Ready T)
    (hx : A.Typed I x) (w : Gal(K/ℚ) → α → Mark K)
    (hs : ∀ τ i, (w τ i).σ = τ)
    (hb : ∀ τ i, (f i).scale (κ*c) (mul_pos hT.pos hr.scale) ≤ (w τ i).band)
    (h0 : M.Fits P (binary y) c h 0) :
    Discount (L:=Z) hx ⊥ (∑ τ, (y τ).val.map (w τ)) h (M.contact P (binary y) / c) := by
  have he : Discount hx (hr.source T A I x) (∑ τ, (y τ).val.map (w τ)) h
      (breadth f (binary y) * h) := by
    rw [binary_length]
    refine Discount.sum hx fun τ _ => total_discount hx fun i hi =>
      Relief.one hx hr.height (hr.fill pr hT hx ?_ (hb τ i))
    rw [binary,hs,ite_eq_left (Finset.mem_val.mp hi)]
  have hu := he.pay (hr.expense hx T h0)
  rw [sub_sub_cancel] at hu
  exact hu

end Mosaic

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Sufficiency of the arc observations for the combined output probe on one common quotient.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open Real Finset Filter NumberField
open scoped BigOperators Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ} {p : Nat.Primes}
    {r t : ℝ} {D E B : Band} {S : Finset ℝ} {i : α}
variable {f : α → Band} {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {P : Prism v.resPrime K}
open OAI.NumberTheory.Transcendence.Arith.Local
open scoped Topology Matrix
open ProbeCalculus.BProbe
open OrderTriple.Tree OAI.NumberTheory.Beal.WindowPrice
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
    {q m : ℕ} {h c κ : ℝ} {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {G : Type} [Finite G] [AddCommGroup G] {y : X → G}
    {U : Bill L A} {W : World L} {z : W.Val (fun _ => X)}
    {x : X → Fin q → 𝓞 K} [NeZero m]
open Profile
namespace Mosaic
variable {M : Mosaic v.resPrime f} {a : Orders K α} {b : Budget v.resPrime}
  {Z : ScaledModel v κ} {T : Frame Z.series P b} (hr : M.Room a b c h)
  {τ : Gal(K/ℚ)} {E' : ↥M.pieces} {j : ℕ} {l : ℝ}
  {Y : Z.ι → Type} {W' : World Z.series}
open Sweep Placement
lemma Room.receives (hT : Ready T)
    {n : ℕ} (hn : 2*n ≤ b.n) {F : α → Arc}
    (he : ∀ i, (f i).scale (κ*c) (mul_pos hT.pos hr.scale) ≤ (F i).band)
    {y : W'.Val (fun _ => 𝓞 K)} (ht : W'.Typed I y) (ha : W'.At 0 y)
    (hg : ∀ i σ, 0 < a i σ → Serves W' I (F i) σ (a i σ) n h y) :
    W'.Has (hr.observe T I).raw (T.push W' y) := by
  have hf : W'.Supplies (.full I) ⊥ (T.push W' y) :=
    World.supplies_bot.mpr (World.has_tap.mpr
      ⟨ht.map (fun i x => T.global i x),ha.map (fun i x => T.global i x)⟩)
  apply World.supplies_full.mp
  refine (World.supplies_finset_sup hf).mpr fun E _ =>
    (World.supplies_finset_sup hf).mpr fun x _ => ?_
  obtain ⟨z,σ⟩ := x
  have hm := z.val.1.isLt.le.trans hr.shifts
  rw [orders,slot]
  rcases (a z.val.2 σ).eq_zero_or_pos with h'|h'
  · rw [h',T.jet_zero I hm]
    exact hf
  apply World.supplies_full.mpr
  refine hg _ _ h' hT hn _ hm (hr.bar E) ((hr.flat E).onBand.mono ?_) (hr.flat E).ceil
  intro r hr'
  apply (folded_mem hT.pos).mpr
  apply he
  apply (Band.mem_scale ..).mpr
  apply M.lies z
  apply (Band.mem_scale ..).mpr
  have hr'' : r/c ∈ E.val := (Band.mem_scale ..).mp hr'
  have ee : freq v κ z.val.1 * r / (κ*c) / factor v.resPrime z.val.1 = r/c := by
    have hk := hT.pos
    have hc := hr.scale
    have hp := positive v.resPrime z.val.1
    change κ * factor v.resPrime z.val.1 * r / _ / _ = _
    field_simp
  rwa [ee]

end Mosaic

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Choice of the precision of a common frame with arbitrary additional divisibility.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open Real Finset Filter NumberField
open scoped BigOperators Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ} {p : Nat.Primes}
    {r t : ℝ} {D E B : Band} {S : Finset ℝ} {i : α}
variable {f : α → Band} {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {P : Prism v.resPrime K}
open OAI.NumberTheory.Transcendence.Arith.Local
open scoped Topology Matrix
open ProbeCalculus.BProbe
open OrderTriple.Tree OAI.NumberTheory.Beal.WindowPrice
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
    {q m : ℕ} {h c κ : ℝ} {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {G : Type} [Finite G] [AddCommGroup G] {y : X → G}
    {U : Bill L A} {W : World L} {z : W.Val (fun _ => X)}
    {x : X → Fin q → 𝓞 K} [NeZero m]
open Profile
namespace Mosaic
variable {M : Mosaic v.resPrime f} {a : Orders K α} {b : Budget v.resPrime}
  {Z : ScaledModel v κ} {T : Frame Z.series P b} (hr : M.Room a b c h)
  {τ : Gal(K/ℚ)} {E' : ↥M.pieces} {j : ℕ} {l : ℝ}
  {Y : Z.ι → Type} {W' : World Z.series}
lemma choose_room (M : Mosaic v.resPrime f) (a : Orders K α) (hc : 0 < c) (hh : 0 ≤ h)
    (hp : Available v P) (Z : ScaledModel v κ) (hk : 0 < κ) (n : ℕ) :
    ∃ (b : Budget v.resPrime) (T : Frame Z.series P b), Ready T ∧ M.Room a b c h ∧ n ≤ b.n := by
  let N := univ.sup fun i => univ.sup fun τ => 2*a i τ
  obtain ⟨b,T,hT,he,hs,hn⟩ := available hp Z hk (c*M.base.hi*h) M.n (max N n)
  refine ⟨b,T,hT,⟨hc,hh,he,hs,fun i τ => le_trans ?_ ((le_max_left N n).trans hn)⟩,
    (le_max_right N n).trans hn⟩
  exact le_trans (Finset.le_sup (f:=fun τ => 2*a i τ) (mem_univ τ))
    (Finset.le_sup (f:=fun i => univ.sup fun τ => 2*a i τ) (mem_univ i))

end Mosaic

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Combining the common-quotient overlap with the observations supplied by current markers.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open Real Finset Filter NumberField
open scoped BigOperators Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ} {p : Nat.Primes}
    {r t : ℝ} {D E B : Band} {S : Finset ℝ} {i : α}
variable {f : α → Band} {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {P : Prism v.resPrime K}
open OAI.NumberTheory.Transcendence.Arith.Local
open scoped Topology Matrix
open ProbeCalculus.BProbe
open OrderTriple.Tree OAI.NumberTheory.Beal.WindowPrice
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
    {q m : ℕ} {h c κ : ℝ} {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {G : Type} [Finite G] [AddCommGroup G] {y : X → G}
    {U : Bill L A} {W : World L} {z : W.Val (fun _ => X)}
    {x : X → Fin q → 𝓞 K} [NeZero m]
open Profile
namespace Mosaic
variable {M : Mosaic v.resPrime f} {a : Orders K α} {b : Budget v.resPrime}
  {Z : ScaledModel v κ} {T : Frame Z.series P b} (hr : M.Room a b c h)
  {τ : Gal(K/ℚ)} {E' : ↥M.pieces} {j : ℕ} {l : ℝ}
  {Y : Z.ι → Type} {W' : World Z.series}
open Sweep Placement
lemma prefix_gain {l n : ℕ} (hp : Available v P) (hk : 0 < κ)
    (hx : A.Typed I x) {R : Bill Z.series A} (hh : 0 ≤ h)
    (hd : v.resPrime.val ^ l ∣ m) (hf : M.Fits P a 1 h (l * log v.resPrime.val))
    (h0 : M.Fits P a 1 h 0) {F : α → Arc}
    (he : ∀ i, (f i).scale κ hk ≤ (F i).band)
    (hg : ∀ (W : World Z.series) (z : W.Val (fun _ => X)), W.Sees R z → ∀ j i σ,
      0 < a i σ → Serves W I (F i) σ (a i σ) n h (fun k w => x (z k w) j)) :
    ((literal (hx.post (Tree.reduce m)) h).read Z).UB R
      (Asymptotic.const Z.U
        (q * I.mass * (h * (Module.finrank ℚ K * log m) - (l*log v.resPrime.val)*mass f a))) := by
  obtain ⟨b,T,hT,hr,hn⟩ := M.choose_room a zero_lt_one hh hp Z hk (max l (2*n))
  obtain ⟨Q,hc,hq,ho⟩ := hr.descend T (I:=I) ((le_max_left ..).trans hn) hd hf h0
  rw [div_one] at hq
  rw [← hq]
  refine prefix_cut hx hh Q hc fun W z hz j => ?_
  have ht := hz.assigns.typed (.of_forall fun _ => hx.post fun y => y j)
  have ha := hz.assigns.zero.map (fun _ y => x y j)
  exact ho W _ ht ha (hr.receives hT ((le_max_right ..).trans hn)
    (F:=F) (by simpa using he) ht ha (hg W z hz j))

end Mosaic

end OrderTriple.Atlas
end
