import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Energies
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Plans

/-
SPDX-License-Identifier: Apache-2.0
Change of variables and support of the weighted profile.
The spectral and local arguments adapt Oai14OrderTriple by OpenAI and Goldbach.FctBalanced.
-/

/-
Global upper bounds for unbalanced allocations on the hexagonal lattice.
-/
noncomputable section
namespace OrderTriple.Quadratic
open NumberField OAI.NumberTheory.Beal.Cyclic
variable {K : Type} [Field K] [NumberField K]

structure ReadyPS (y : Fin 2 → K) : Prop where
  cube : ∃ w : K, Shape.hex.Root w
  two : ∃ a : K, a^2 = 2
  split : ∀ [IsGalois ℚ K], Nonempty (Split (y 1 / y 0))

end OrderTriple.Quadratic

namespace OrderTriple.Mass
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Spectral Weighted NumberField Real Cyclic.Bridge
variable {K : Type} [Field K] [NumberField K]

end OrderTriple.Mass
end
noncomputable section
namespace OrderTriple.Mass
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Spectral Weighted NumberField Real Cyclic.Bridge
open Column Energy
variable {K : Type} [Field K] [NumberField K]
variable {y : Fin 2 → K} {k : Cover} {v : FinPlace K} {w r : ℝ} {A : Flag}

lemma aligned_eqPS {A A' : Flag} (h : Aligned A A') (y : Fin 2 → K) (v : FinPlace K) :
    depth A y v = depth A' y v ∧ Shape.hex.penalty A = Shape.hex.penalty A' := by
  rcases h with h|h
  · simp only [depth,Flag.cross,Shape.penalty,h,and_self]
  have he : A.cross y = -(A'.cross y) := by
    simp only [Flag.cross,h,Pi.neg_apply,Int.cast_neg]
    ring
  rw [depth,depth,he,v.abv.map_neg]
  exact ⟨rfl,by simp [Shape.penalty,h]⟩

def AcceptPS (k : Cover) (y : Fin 2 → K) (v : FinPlace K) (w r : ℝ) (A : Flag) : Prop :=
  0 ≤ w ∧ A.pivot y ≠ 0 ∧ VBound v.resPrime.val (v.embedding (A.slope y)) 0 ∧
    ∀ F : Jets.Fontaine v.resPrime, PayPS F (v.embedding (A.slope y)) k w
      ((r + contactPS k v.resPrime/2)/lp v + Shape.hex.penalty A*w)

lemma val_slopePS (hn : A.cross y ≠ 0) (hh : AcceptPS k y v w r A) :
    VExact v.resPrime.val (v.embedding (A.slope y)) (depth A y v/lp v) := by
  obtain ⟨_,hp,hv,_⟩ := hh
  have he : ‖v.embedding (A.slope y)‖ ≤ 1 := by simpa [VBound] using hv
  rw [v.norm_embedding,Flag.slope,map_div₀,
    div_le_iff₀ (v.abv.pos hp),one_mul] at he
  have hn' : v.embedding (A.slope y) ≠ 0 :=
    (map_ne_zero _).mpr (div_ne_zero hn hp)
  have hl : -log ‖v.embedding (A.slope y)‖ = depth A y v := by
    rw [depth,delta,v.norm_embedding,Flag.slope,map_div₀,log_div (v.abv.pos hn).ne'
      (v.abv.pos hp).ne',A.max_abv_eq,max_eq_left he]
    ring
  rw [← hl]
  exact VExact.of_log hn'

lemma local_capsPS (hn : A.cross y ≠ 0) (h : AcceptPS k y v w r A) :
    r ≤ contactPS k v.resPrime/2 + Column.BPN k/2*(w*lp v) - Shape.hex.penalty A*(w*lp v) ∧
    r ≤ contactPS k v.resPrime/2 + RPS k*depth A y v - Column.BPN k/2*(w*lp v) -
      Shape.hex.penalty A*(w*lp v) := by
  obtain ⟨F⟩ := Jets.nonempty_fontaine v.resPrime
  have hs := (val_slopePS hn h).coe
  have hp := lp_pos v
  obtain ⟨hu,hv⟩ := envelopePS hs (hs.bound_iff.mp h.2.2.1.coe) h.1 (h.2.2.2 F)
  have he : contactPS k v.resPrime = lp v*scalarPS k v.resPrime := contact_eqPS k _
  have hu' := mul_le_mul_of_nonneg_right hu hp.le
  have hv' := mul_le_mul_of_nonneg_right hv hp.le
  rw [add_mul,div_mul_cancel₀ _ hp.ne'] at hu' hv'
  rw [sub_mul,add_mul,mul_assoc (RPS k),div_mul_cancel₀ _ hp.ne'] at hv'
  rw [he] at hu' hv' ⊢
  constructor <;> linarith only [hu',hv']

end OrderTriple.Mass
end

noncomputable section
namespace OrderTriple.Mass
open Real Energy Column

lemma base_nonnegPS (k : Cover) : 0 ≤ BPN k := by
  rw [BPN]
  have h₁ := log_nonneg (by norm_num : (1:ℝ) ≤ 10/7)
  have h₂ := log_le_log (by norm_num : (0:ℝ) < 10/7) (by norm_num : (10:ℝ)/7 ≤ 18/5)
  have h₃ := log_le_log (by norm_num : (0:ℝ) < 18/5) (by norm_num : (18:ℝ)/5 ≤ 5)
  linarith

lemma scalar_boundPS (k : Cover) : CPS k - BPN k*RPS k ≤ archPS k := by
  have hΓ : Γ ≤ 2.8 := by
    have h := log_le_log (by positivity : 0 < 2*π) (show 2*π ≤ (2:ℝ)^3 by linarith [pi_lt_four])
    rw [log_pow,Nat.cast_ofNat] at h
    unfold Γ
    linarith only [h,log_two_lt_d9,eulerMascheroniConstant_lt_two_thirds]
  have hl : (2.4:ℝ) ≤ BPN k := by
    rw [BPN]
    have h : log 12 ≤ log (18/5) - log (10/7) + log 5 := by
      rw [← log_div (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num)]
      exact log_le_log (by norm_num) (by norm_num)
    linarith only [h,log12,log_two_gt_d9,log_three_gt_d9]
  rw [C_valPS,R_valPS,arch_valPS,C_valPN,arch_valPN]
  linarith only [hΓ,hl,log_two_lt_d9,log_three_gt_d9,log_five_lt_d9,
    lxPN7.1,lxPN11.2,lxPN13.2,lxPN17.1,lxPN19.2,lxPN23.2,lxPN43.1]

end OrderTriple.Mass
end
noncomputable section
namespace OrderTriple.Mass
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Spectral Weighted NumberField Real Cyclic.Bridge
open Energy Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {y : Fin 2 → K} {k : Cover} {v : FinPlace K}

def BalancedPS (k : Cover) (f : FinPlace K → Flag) (w : FinPlace K → ℝ) : Prop :=
  ∀ A : Flag, wsum (excess A f w) < RPS k

lemma column_boundPS (A : Flag) (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0)
    {f : FinPlace K → Flag} {w : FinPlace K → ℝ} {r : ℝ}
    (h : AcceptPS k y v (w v) r (f v)) :
    r ≤ contactPS k v.resPrime/2 + RPS k*depth A y v -
      (Column.BPN k/2+Shape.hex.penalty A)*excess A f w v := by
  obtain ⟨h₁,h₂⟩ := local_capsPS (nonzero _ h₀ hi) h
  rw [excess]
  split
  next h =>
    rw [(aligned_eqPS h y v).1,(aligned_eqPS h y v).2]
    linarith only [h₂]
  have hw := mul_nonneg h.1 (lp_pos v).le
  linarith only [h₁,mul_nonneg (mass_posPS k).le (depth_nonneg A (nonzero A h₀ hi) v),
    mul_nonneg (penalty_nonneg A) hw, mul_nonneg (penalty_nonneg (f v)) hw]

lemma unbalancedPS (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0)
    {f : FinPlace K → Flag} {w r : FinPlace K → ℝ} {T : ℝ}
    (hw : w.HasFiniteSupport) (hr : Total r T) (h : ∀ v, AcceptPS k y v (w v) (r v) (f v))
    (hu : ¬BalancedPS k f w) : T ≤ RPS k * (ht .hex y/2) + archPS k/2 := by
  unfold BalancedPS at hu
  push Not at hu
  obtain ⟨A,hA⟩ := hu
  have hx := total_wsum' (f:=excess A f w) (by
    filter_upwards [(total_wsum hw).eventually] with v hv
    simp [excess,hv])
  have hy : y ≠ 0 := fun e => h₀ (by rw [e]; rfl)
  obtain ⟨D,hD,hd⟩ := total_depth .hex A (nonzero A h₀ hi) hy
  have hs := hr.le ((((total_contactPS K k).div 2).add (hD.mul (RPS k))).sub
    (hx.mul (Column.BPN k/2 + Shape.hex.penalty A))) (fun v => column_boundPS A h₀ hi (h v))
  have hm := mul_le_mul_of_nonneg_left hd (mass_posPS k).le
  have hp := mul_le_mul_of_nonneg_left hA
    (add_nonneg (div_nonneg (base_nonnegPS k) (by norm_num : (0:ℝ) ≤ 2)) (penalty_nonneg A))
  linarith only [scalar_boundPS k,hs,hm,hp]

end OrderTriple.Mass
end

/-
Translating the logarithmic variable of the original plan.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}

open Atlas
variable {k : Cover} {a : CadencePN} {u v y z : ℝ} {D : Band}

def multiplicityPS (_k : Cover) (x : ℝ) : ℕ :=
  if x < 35 then 0 else if x < 50 then 1 else if x < 126 then 2 else if x < 175 then 1 else 0

lemma mul_scalePS (k : Cover) (x : ℝ) : multiplicityPS k x = multiplicityPN k (x/35) := by
  simp only [multiplicityPN,multiplicityPS]
  split_ifs <;> first | rfl | linarith

lemma LooksPN.scaled (h : LooksPN p k a (Atlas.factor p l*y/35)) (hs : 0 < y)
    (hh : Atlas.factor p l*y < p.val*35)
    (n : ℕ) : multiplicityPS k (Atlas.factor p n*y) = a.pattern l n := by
  rw [mul_scalePS,mul_div_assoc]
  rw [mul_div_assoc] at h
  have hh' := (div_lt_iff₀ (by norm_num : (0:ℝ)<35)).mpr hh
  rw [mul_div_assoc] at hh'
  exact h.correct (div_pos hs (by norm_num)) hh' n

structure PlanPS (C : Fontaine p) (s : ℂ_[p]) (k : Cover) (w g : ℝ) where
  cuts : Finset ℝ
  meter : ℝ → ℝ
  value : g ≤ meter (p.val*35) - meter 35
  offer (D : Band) : 35 ≤ D.lo → D.hi ≤ p.val*35 → clear cuts D →
    ∃ (a : CadencePN) (b : ℝ → ℝ), LooksPN p k a (D.lo/35) ∧ Segment (a.test C s) w D.lo D.hi b ∧
      cash D b = meter D.hi - meter D.lo

def scaleFnPS (f : ℝ → ℝ) (t : ℝ) := f (t-log 35) / 35

lemma cashPS (D : Band) (f : ℝ → ℝ) :
    cash D (scaleFnPS f) = amount (D.lo/35) (D.hi/35) f / 35 := by
  unfold cash scaleFnPS amount
  rw [intervalIntegral.integral_div,intervalIntegral.integral_comp_sub_right,
    log_div D.pos.ne' (by norm_num),log_div (D.pos.trans D.lt).ne' (by norm_num)]

lemma segmentPS {u : ℝ → ℝ} (hf : Segment (a.test C s) (35*w) (D.lo/35) (D.hi/35) u) :
    Segment (a.test C s) w D.lo D.hi (scaleFnPS u) := by
  refine ⟨?_,fun t ht => ?_⟩
  · have hh : Continuous u := hf.1
    unfold scaleFnPS
    fun_prop
  have hh := hf.2 (t-log 35) (by
    rw [log_div D.pos.ne' (by norm_num),log_div (D.pos.trans D.lt).ne' (by norm_num)]
    exact ⟨sub_le_sub ht.1 le_rfl,sub_le_sub ht.2 le_rfl⟩)
  rw [exp_sub,exp_log (by norm_num : (0:ℝ)<35)] at hh
  unfold scaleFnPS
  convert hh using 1 <;> ring

def scalePlanPS (P : PlanPN C s k (35*w) 1 p.val (35*g)) : PlanPS C s k w g where
  cuts := P.cuts.image fun r => r*35
  meter t := P.meter (t/35)/35
  value := by
    rw [mul_div_cancel_right₀ _ (by norm_num),div_self (by norm_num)]
    linarith only [P.value]
  offer D h₀ h₁ hd := by
    let A : Band := ⟨D.lo/35,D.hi/35,div_pos D.pos (by norm_num),
      div_lt_div_of_pos_right D.lt (by norm_num)⟩
    have hc : clear P.cuts A := by
      intro t ht hl
      exact (div_le_iff₀ (by norm_num : (0:ℝ)<35)).mpr
        (hd _ (Finset.mem_image_of_mem _ ht) ((div_lt_iff₀ (by norm_num : (0:ℝ)<35)).mp hl))
    obtain ⟨a,b,he,hs,hb⟩ := P.offer A (by change 1 ≤ D.lo/35; linarith)
      ((div_le_iff₀ (by norm_num : (0:ℝ)<35)).mpr h₁) hc
    refine ⟨a,scaleFnPS b,he,segmentPS (D:=D) hs,?_⟩
    rw [cashPS,← sub_div]
    exact congrArg (· / 35) hb

theorem PayPS.plan (h : PayPS C s k w g) : Nonempty (PlanPS C s k w g) :=
  (PayPN.plan h).map scalePlanPS

end OrderTriple.Column
end

/-
Aligning the starting edge and refining the mesh by all breakpoints.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets.Frame OrderTriple.Sweep OrderTriple.Scale
open Real Finset Filter NumberField
open scoped BigOperators Classical Matrix
variable {ι κ α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    {K : Type} [Field K] [NumberField K] {v : FinPlace K} {P : Prism v.resPrime K}
    {f : ι → Band} {a : ι → Gal(K/ℚ) → α → ℕ}
    {e : α → β} {F : Matrix β β (𝓞 K)} {r : β → ℝ}
    {m N l : ℕ} {D E B : Band} {d t c U z y : ℝ}
    {Z : ScaledModel v c} {I : Sector} {b : Budget v.resPrime}
    {T : Frame Z.series P b} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
    {W : World Z.series} {x : W.Val (fun _ => β → 𝓞 K)} {u : 𝓞 K}
def AnchoredPS (M : Mosaic v.resPrime f) (l : ℕ) (S : Finset ℝ) :=
  factor v.resPrime l * M.base.lo = 35 ∧
    ∀ A : ↥M.pieces, clear S (Atlas.lift v.resPrime l A)

omit [Fintype ι] in
lemma AnchoredPS.hi {S : Finset ℝ} (h : AnchoredPS M l S) :
    factor v.resPrime l * M.base.hi = v.resPrime.val*35 := by
  rw [M.period,mul_left_comm,h.1]

omit [Fintype ι] in
lemma AnchoredPS.total {S : Finset ℝ} (h : AnchoredPS M l S) (φ : ℝ → ℝ) :
    ∑ A : ↥M.pieces, (φ (Atlas.lift v.resPrime l A).hi -
      φ (Atlas.lift v.resPrime l A).lo) = φ (v.resPrime.val*35) - φ 35 := by
  have e := M.telescope fun x => φ (factor v.resPrime l*x)
  rw [h.1,h.hi] at e
  exact e

end OrderTriple.Atlas
end

noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets.Frame OrderTriple.Sweep OrderTriple.Scale
open Real Finset Filter NumberField
open scoped BigOperators Classical Matrix
variable {ι κ α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    {K : Type} [Field K] [NumberField K] {v : FinPlace K} {P : Prism v.resPrime K}
    {f : ι → Band} {a : ι → Gal(K/ℚ) → α → ℕ}
    {e : α → β} {F : Matrix β β (𝓞 K)} {r : β → ℝ}
    {m N l : ℕ} {D E B : Band} {d t c U z y : ℝ}
    {Z : ScaledModel v c} {I : Sector} {b : Budget v.resPrime}
    {T : Frame Z.series P b} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
    {W : World Z.series} {x : W.Val (fun _ => β → 𝓞 K)} {u : 𝓞 K}
theorem anchoredPS (v : FinPlace K) (f : α → Band) (R : Finset ℝ)
    (hd : ∀ i j, i ≠ j → ∀ r ∈ f i, r ∉ f j) :
    ∃ l, ∃ M : Mosaic v.resPrime f, AnchoredPS M l R := by
  let p := v.resPrime
  have ht : Tendsto (factor p) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (prime_gt p)
  have hh : ∀ᶠ m in atTop, ∀ i, 35 / factor p m ≤ (f i).lo := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [ht.eventually (eventually_ge_atTop (35/(f i).lo))] with m hm
    rw [div_le_iff₀ (positive _ _),mul_comm]
    exact (div_le_iff₀ (f i).pos).mp hm
  obtain ⟨l,hs⟩ := hh.exists
  let t := 35 / factor p l
  have h := div_pos (by norm_num : (0:ℝ)<35) (positive p l)
  let B : Band := ⟨t,p.val*t,h,lt_mul_of_one_lt_left h (prime_gt p)⟩
  obtain ⟨n,hn,he⟩ := enough_shifts p B f
  let S₀ := insert B.lo (insert B.hi ((univ : Finset (Fin n × α)).biUnion fun x =>
    {(fold p x.1 (f x.2)).lo,(fold p x.1 (f x.2)).hi}))
  have hl (m : Fin n) (i : α) : (fold p m (f i)).lo ∈ S₀ ∧ (fold p m (f i)).hi ∈ S₀ := by
    constructor <;> exact mem_insert_of_mem (mem_insert_of_mem
      (mem_biUnion.mpr ⟨(m,i),mem_univ _,by simp⟩))
  let S := S₀ ∪ R.image (fun x => x / factor p l)
  let M : Mosaic p f := ⟨n,hn,B,rfl,hs,he,hd,partition S B,
    fun _ h => (mem_partition.mp h).1, fun _ _ h h' _ => partition_apart h h',
    fun _ => partition_cover (by simp [S,S₀]) (by simp [S,S₀]),fun E h m i r hr hf =>
      lift_le.mpr (refine_band (mem_partition.mp h).2.2.2
        (mem_union_left _ (hl m i).1) (mem_union_left _ (hl m i).2)
        (mem_lift.mp hr) (mem_fold.mpr (by rwa [mul_div_cancel₀ _ (positive _ _).ne'])))⟩
  refine ⟨l,M,by rw [mul_div_cancel₀ _ (positive p l).ne'],?_⟩
  intro A x hx hA
  have he : clear S A.val := (mem_partition.mp A.property).2.2.2
  exact (le_div_iff₀' (positive p l)).mp (he (x / factor p l)
    (mem_union_right _ (mem_image_of_mem _ hx)) ((lt_div_iff₀' (positive p l)).mpr hA))

end OrderTriple.Atlas
end

/-
A local payment for an arbitrary certified sequence of readings.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Atlas Jets Jets.Prism Jets.Frame Matrix
variable {v : FinPlace K} {x : Fin 2 → 𝓞 K} {F : Spectral.Flag}
    {α : Type} [Fintype α] {f : α → Band} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
variable [IsGalois ℚ K]
open OrderTriple.Column Jets.Fontaine
variable {C : Fontaine v.resPrime} {R : C.A} {t : M.Hits A → ℕ} {d g r : ℝ}
    (hp : F.pivot (position x) ≠ 0)
variable {w : ℝ} {l : ℕ} {D E : Band} {b : ℝ → ℝ} {a : CadencePN}

lemma yieldPN (ht : TracePN (shiftAt A) l a t) (hw : 0 ≤ w) (he : F.w = w*lp v)
    (hA : Atlas.lift v.resPrime l A ≤ E)
    (h : Segment (a.test (rebase C l) (emb v 1 (F.slope (position x)))) w E.lo E.hi b) :
    RegularIncome (C.prism K) M A x F (Prism.across (Gal(K/ℚ)) t) A (proceeds C hp t l b) := by
  constructor
  · intro D hd ε hε
    have h₀ := div_pos hε (mul_pos (degreeR_pos v) (lp_pos v))
    obtain ⟨z,hz,y,hy,hy',hg⟩ := realize_mark C hw h.1 h₀ (Atlas.lift v.resPrime l D)
    have hs : Atlas.lift v.resPrime l D ≤ E := by
      intro r hr
      exact hA (mem_lift.mpr (hd (mem_lift.mp hr)))
    have hu := Band.le_iff.mp hs
    have hz' : z ∈ Set.Icc (log E.lo) (log E.hi) :=
      ⟨(log_le_log E.pos hu.1).trans hz.1,hz.2.trans
        (log_le_log (lt_trans (Band.pos _) (Band.lt _)) hu.2)⟩
    obtain ⟨R,hR,hv,hp'⟩ := ht.play (h.2 _ hz') hy hy'
    obtain ⟨hpure,hr⟩ := at_weight (K:=K) C hR hv
    exact ⟨_,_,play_quote hp hpure hr hp',lifted_point hz hw he,marker_value D l ε _ _ _ hg⟩
  intro B _ D D' hs
  have hm : Halves (Atlas.lift v.resPrime l B) (Atlas.lift v.resPrime l D)
      (Atlas.lift v.resPrime l D') := by
    constructor
    · simp [Atlas.lift,hs.left]
    · simp [Atlas.lift,hs.right]
    · simp [Atlas.lift,hs.mid]
  unfold proceeds
  rw [cash_add h.1 hm,hs.width]; ring

end OrderTriple.Graph
end

/-
From a scaled plan to a simultaneous portfolio over the mesh.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Atlas Jets Jets.Prism Jets.Frame Matrix
variable {v : FinPlace K} {x : Fin 2 → 𝓞 K} {F : Spectral.Flag}
    {α : Type} [Fintype α] {f : α → Band} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
open OrderTriple.Column
variable {k : Cover} {a : CadencePN} {q : α → ℕ} {S : Finset ℝ} {l : ℕ}

structure DepictsPS (f : α → Band) (q : α → ℕ) (k : Cover) : Prop where
  val : ∀ i y, y ∈ f i → multiplicityPS k y = q i
  cover : ∀ y, 0 < multiplicityPS k y → ∃ i, y ∈ f i

lemma has_shiftPS (A : ↥M.pieces) (h : DepictsPS f q k) (n)
    (hn : 0 < multiplicityPS k (Atlas.factor v.resPrime n*A.val.lo)) :
    ∃ i : M.Hits A, shiftAt A i = n := by
  let x := Atlas.factor v.resPrime n*A.val.lo
  obtain ⟨i,hi⟩ := h.cover x hn
  obtain ⟨j,hj⟩ := level_cover M.period ((M.starts i).trans hi.1) (hi.2.trans_le (M.stops i))
  have hu : x ∈ Atlas.lift v.resPrime n A :=
    (Band.mul_mem_scale ..).mpr A.val.lo_mem
  have he := level_unique M.period hj
    (show x ∈ Atlas.lift v.resPrime n M.base from
      mem_lift.mpr (M.inner _ A.property (mem_lift.mp hu)))
  refine ⟨⟨(j,i),Finset.mem_filter.mpr ⟨mem_univ _,?_⟩⟩,he⟩
  exact M.stable _ A.property j i x (by rw [he]; exact hu) hi

lemma matches_patternPS (h : DepictsPS f q k)
    (hp : LooksPN v.resPrime k a ((Atlas.lift v.resPrime l A).lo/35))
    (hb : (Atlas.lift v.resPrime l A).lo < v.resPrime.val*35) :
    TracePN (shiftAt A) l a (patternAt A q) := by
  have he := LooksPN.scaled (y:=A.val.lo) (l:=l) hp A.val.pos hb
  have hq : patternAt A q = a.pattern l ∘ shiftAt A := by
    funext i
    have hh := M.lies i ((Atlas.lift v.resPrime i.val.1 A).lo_mem)
    exact (h.val _ _ hh).symm.trans (he _)
  rw [hq]
  apply positionsPN _ _ (fun _ _ h => M.distinct A (Fin.ext h))
  intro n hn
  exact has_shiftPS A h _ (by rw [he,CadencePN.after_start]; exact hn)

end OrderTriple.Graph
end

/-
A single portfolioPS over all base cells supplying at least the accepted payoff.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Atlas Jets Jets.Prism Jets.Frame Matrix
variable {v : FinPlace K} {x : Fin 2 → 𝓞 K} {F : Spectral.Flag}
    {α : Type} [Fintype α] {f : α → Band} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
open OrderTriple.Column
variable {k : Cover} {a : CadencePN} {q : α → ℕ} {S : Finset ℝ} {l : ℕ}
variable [IsGalois ℚ K] {C : Fontaine v.resPrime} {w g : ℝ}
    (hp : F.pivot (position x) ≠ 0)

lemma portfolioPS (hs : DepictsPS f q k) (hc : Coherent C) (hw : 0 ≤ w) (hf : F.w = w * lp v)
    (h : PayPS C (emb v 1 (F.slope (position x))) k w g)
    (hd : ∀ i j, i ≠ j → ∀ r ∈ f i, r ∉ f j) :
    ∃ M : Mosaic v.resPrime f, Nonempty (Portfolio C M q hp g) := by
  obtain ⟨P⟩ := h.plan
  obtain ⟨m,M,hm⟩ := anchoredPS v f P.cuts hd
  let D (A : ↥M.pieces) := Atlas.lift v.resPrime m A
  have hl (A) : 35 ≤ (D A).lo :=
    hm.1.ge.trans (mul_le_mul_of_nonneg_left (M.inner' A).1 (Atlas.positive _ _).le)
  have hu (A) : (D A).hi ≤ v.resPrime.val*35 :=
    (mul_le_mul_of_nonneg_left (M.inner' A).2 (Atlas.positive _ _).le).trans hm.hi.le
  choose a b ha hb he using fun A => P.offer (D A) (hl A) (hu A) (hm.2 A)
  refine ⟨M,⟨fun A => proceeds C hp (patternAt A q) m (b A),?_,?_⟩⟩
  · intro A
    have ht := matches_patternPS (A:=A) (l:=m) hs (ha A) ((D A).lt.trans_le (hu A))
    apply yieldPN hp ht hw hf (E:=D A) le_rfl
    rw [hc]
    exact hb A
  unfold intake proceeds
  rw [sum_add_distrib,← mul_sum]
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_pos (degreeR_pos v) (lp_pos v)).le
  exact P.value.trans_eq ((hm.total P.meter).symm.trans
    (sum_congr rfl fun A _ => (he A).symm))

end OrderTriple.Graph
end

/-
Spectral comparison on a hexagonal lattice for the scaled quartic profile.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
open Spectral
namespace Task
variable {L : Layers ι} {M : Task K L}
open Mass Weighted Cyclic Cyclic.Bridge
variable {y : Fin 2 → K} {k : Cover} {f : FinPlace K → Spectral.Flag}
    {w : FinPlace K → ℝ} {S : Finset (FinPlace K)}

lemma balanced_ratePS (h : ∀ v, 0 ≤ w v) (hb : BalancedPS k f w)
    (hs : ∀ v, v ∉ S → w v = 0) (hx : x ≠ 0) :
    ∑ v ∈ S, v.place.weight * bias (setWeights f w h v) x ≤ Energy.RPS k/2 := by
  by_cases ht : ∃ A : Spectral.Flag, A.cross x = 0
  · obtain ⟨A,hA⟩ := ht
    have ha := hb A
    unfold wsum at ha
    rw [finsum_eq_sum_of_support_subset _ (s:=S) (by
      intro v hv
      by_contra hn
      exact hv (by simp [excess,hs v hn]))] at ha
    refine le_trans ?_ (div_le_div_of_nonneg_right ha.le zero_le_two)
    rw [sum_div]
    apply sum_le_sum
    intro v _
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
    change (if (f v).cross x = 0 then w v*lp v/2 else -(w v*lp v/2)) ≤ _
    rw [excess]
    by_cases hl : (f v).cross x = 0
    · rw [ite_eq_left hl,ite_eq_left (parallel hx hA hl)]
    rw [ite_eq_right hl]
    split
    · exact neg_le_self (div_nonneg (mul_nonneg (h v) (lp_pos v).le) zero_le_two)
    rw [neg_div]
  apply le_trans _ (div_nonneg (Energy.mass_posPS k).le zero_le_two)
  apply sum_nonpos
  intro v _
  rw [bias,ite_eq_right (fun hh => ht ⟨_,hh⟩)]
  exact mul_nonpos_of_nonneg_of_nonpos v.place.weight_pos.le
    (neg_nonpos.mpr (div_nonneg (setWeights f w h v).w_nonneg zero_le_two))

end Task

end OrderTriple.Short
end

noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
open Spectral
namespace Task
variable {L : Layers ι} {M : Task K L}
open Mass Weighted Cyclic Cyclic.Bridge
variable {y : Fin 2 → K} {k : Cover} {f : FinPlace K → Spectral.Flag}
    {w : FinPlace K → ℝ} {S : Finset (FinPlace K)}

lemma uniformPS [IsGalois ℚ K] (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0)
    (hy : ReadyPS y) (h : ∀ v, 0 ≤ w v) (hw : w.HasFiniteSupport) (hb : BalancedPS k f w)
    (hR : Energy.RPS k ≤ L.R) (U : Finset (FinPlace K)) :
    ∃ M : Task K L, M.flags = setWeights f w h ∧ M.z = y 1/y 0 ∧ U ⊆ M.S ∧
      ∀ v, v ∉ M.S → w v = 0 := by
  obtain ⟨s⟩ := hy.split
  have hz : y 1/y 0 ≠ 0 := div_ne_zero (by simpa using hi 0) h₀
  have ho : ∀ᶠ v : FinPlace K in cofinite, ∀ τ : Gal(K/ℚ), v.abv (τ (y 1/y 0)) = 1 :=
    eventually_all.mpr fun τ =>
      Place.eventually_iff_fin.mp (Place.eventually_one ((map_ne_zero τ).mpr hz))
  obtain ⟨S,hS⟩ := (eventually_cofinite.mp
    ((ho.and s.detect).and ((total_wsum hw).eventually.and
      (show ∀ᶠ v in cofinite, v ∉ U from U.finite_toSet.compl_mem_cofinite)))).exists_finset_coe
  have hv (v) (hn : v ∉ S) := not_not.mp (fun he => hn (show v ∈ S from
    (show v ∈ (S : Set (FinPlace K)) by rw [hS]; exact he)))
  have hs (v) (hn : v ∉ S) : w v = 0 := (hv v hn).2.1
  exact ⟨⟨setWeights f w h,S,_,s,fun v hn => ((hv v hn).1.1 (frob v)).le,
    fun v hn => (hv v hn).1.2,ratio h₀ hi,fun _ hx =>
      (balanced_ratePS h hb hs hx).trans (div_le_div_of_nonneg_right hR zero_le_two)⟩,
    rfl,rfl,fun v hU => by_contra fun hn => (hv v hn).2.2 hU,hs⟩

end Task

end OrderTriple.Short
end

noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {X J H : Type} {A : Env X} {rank : H → ℕ} {d : H → ℝ}
  {k : ℕ} {p : Nat.Primes} {κ : ℝ} {v : FinPlace K}
  {ι ι' : Type} [Fintype ι] [Fintype ι'] {m : ℕ} [NeZero m]
  {L : Layers ι} {M : Task K L} {U : H → Gal(K/ℚ) → (ZMod m)ˣ → Layers ι'}
namespace Family
variable [Fintype H] [Fintype J] [Finite X] [Nonempty X] (Y : Family K A J rank)
  (hd : ∀ h, 0 ≤ d h) (hk : 0 < κ) (P : PriceSystem K) (T : Test K A)
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles

variable [IsGalois ℚ K] {y : Fin 2 → K} {cover : Cover}
  {f : FinPlace K → Spectral.Flag} {w : FinPlace K → ℝ} {I : Sector}
open Mass
include hd

theorem lawPS (lo : Jets.Lower K)
    (ht : ∀ h j, 0 ≤ (Y h).t j) (hT : T.Pure) (hI : ∀ h, (Y h).cut = .full I)
    {fee : ℝ} (hR : Energy.RPS cover ≤ L.R)
    (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0) (hy : Quadratic.ReadyPS y)
    (h : ∀ v, 0 ≤ w v) (hw : w.HasFiniteSupport) (hb : BalancedPS cover f w)
    (hs : ∀ᶠ v in cofinite, Y.Fed T κ I L (y 1/y 0) U v)
    (hc : ∀ h σ, d h ≤ delta L (rank h) (U h σ))
    (hj : ∀ b : H → ℝ, ∀ hb : ∀ h, 0 ≤ b h, b ≤ d → Y.Joint hb hk P T fee)
    (S : Finset (FinPlace K)) (hS : ∀ v, v ∉ S → w v = 0) :
    Y.debt κ P T (Task.setWeights f w h) S ≤
      P.C.cost (T+Y.taps d)-P.C.cost (T+Y.taps 0)+fee := by
  obtain ⟨M,hf,hz,hsub,_⟩ := Task.uniformPS h₀ hi hy h hw hb hR S
  obtain ⟨δ,hδ,hδ'⟩ := step L rank U
  obtain ⟨B,hB⟩ := outer L U
  refine (Y.trim hk P T hT hsub (fun v hv => by simp [Task.setWeights,hS v hv])).trans ?_
  rw [← hf]
  apply Y.neutral hd hk P T lo ht hT hB hδ ((Energy.mass_posPS cover).trans_le hR) _ hc hj
  rw [hz]
  exact Y.release hk T lo ht hI hδ hδ' hs B

end Family

end OrderTriple.Neutral
end

noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open OrderTriple.Mass
structure EndowmentPS (K : Type) [Field K] [NumberField K] where
  cover : Cover
  y : Fin 2 → K
  first : y 0 ≠ 0
  irr : ∀ t : ℚ, y 1 ≠ t*y 0
  ready : Quadratic.ReadyPS y
  f : FinPlace K → Spectral.Flag
  w : FinPlace K → ℝ
  pos : ∀ v, 0 ≤ w v
  finite : w.HasFiniteSupport
  stable : BalancedPS cover f w

namespace EndowmentPS
variable (E : EndowmentPS K)
def flag := Task.setWeights E.f E.w E.pos
def z := E.y 1 / E.y 0
def includes (S : Finset (FinPlace K)) := ∀ v, v ∉ S → E.w v = 0

def core := (show (Function.support E.w).Finite from E.finite).toFinset

lemma core_includes : E.includes E.core := by
  intro v hv
  by_contra h'
  exact hv (by simp [core,Function.mem_support,h'])

end EndowmentPS

end OrderTriple.Graph
end

noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement
variable {α : Type} [LinearOrder α] [Fintype α] {G : Mesh α} {E : EndowmentPS K}

structure TariffPS (E : EndowmentPS K) (G : Mesh α) (rank : H → ℕ) where
  origin : ℝ
  base : α → ℕ
  enough : Energy.RPS E.cover ≤ (Layers.mk (site G origin) base).R
  m : ℕ
  nz : NeZero m
  residuePS : Gal(K/ℚ) →* (ZMod m)ˣ
  law : ∀ᶠ v : FinPlace K in cofinite, (residuePS (frob v):ZMod m) = v.resPrime.val
  offset : H → (ZMod m)ˣ → α → ℕ

namespace TariffPS
variable (a : TariffPS E G rank)
instance : NeZero a.m := a.nz

def profile : Layers α := ⟨site G a.origin,a.base⟩
def orders := countAt rank a.profile a.offset a.residuePS
def discount (h : H) := Short.delta a.profile (rank h)
  (fun i => ⟨a.profile.band,a.offset h i⟩)

omit [Fintype H] in
lemma discount_pos (h : H) : 0 ≤ a.discount h := by
  have hp : 0 < a.profile.R := (Energy.mass_posPS _).trans_le a.enough
  unfold discount Short.delta Scalar.mean
  have h₀ : 0 ≤ Quadratic.fraction a.m := by unfold Quadratic.fraction; positivity
  refine add_nonneg (mul_nonneg h₀ (sum_nonneg fun i _ => ?_)) (by positivity)
  exact sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (Band.width_pos _).le

omit [Fintype H] in
lemma discount_eq (h : H) (σ : Gal(K/ℚ)) :
    a.discount h = Short.delta a.profile (rank h) (rates a.profile a.offset a.residuePS h σ) :=
  (delta_eq _ _ _ _ _ _).symm

end TariffPS

end OrderTriple.Graph
end

noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open OrderTriple.Tree OrderTriple.Tensor OrderTriple.Hall OrderTriple.Polar
open Bridge Matrix
open scoped Kronecker
variable {D : Type} [Fintype D] {q m : ℕ} {I : Sector} [DecidableEq P] [LinearOrder H]
variable (V : D × Channel P rank → Panel K q I) (M : Matrix D D (𝓞 K))
    (L : Forms K P rank) (F : Spectral.Flag) (m : ℕ) (s U : ℝ) (d : D → ℝ) (u : H → ℝ)
open Jets Profile ProbeCalculus.BProbe OrderTriple.Sweep Placement
variable {v : FinPlace K} {κ r : ℝ} {E : ScaledModel v κ} {W : World E.series}
    {z : W.Val (fun _ => Points V)} {A : Arc} {τ : Gal(K/ℚ)} {k : ℕ}
open OAI.NumberTheory.Beal.NeutralSubstitution
variable {α : Type} [LinearOrder α] [Fintype α] {G : Mesh α} {l : ℝ}
    {R : Layers α} {e : ℕ} [NeZero e] {ρ : Gal(K/ℚ) →* (ZMod e)ˣ}
    {O : H → (ZMod e)ˣ → α → ℕ}
    {T : Layout} {Y : ℕ → Pattern T K α} {f : P → Fin (n+1)}
variable {V M L m s U d u}

lemma Provides.comparisonPS [IsGalois ℚ K] {B : α → Arc}
    (hs : Provides V M L m s U d u Y f B κ)
    {w : ℝ} (hg : Tiers w U u) (hw : 1 ≤ w) (hd : ∀ i, 0 ≤ d i)
    {Z : EndowmentPS K} (a : TariffPS Z G rank)
    (hB : ∀ (v : FinPlace K) t, folded v κ 0 (B t) = site G a.origin t)
    (ho : Organized L Z.z Y f a.orders) (hk : 0 < κ)
    (hp : ∀ i, (V i).watch.Pure) (lo : Jets.Lower K)
    (C : PriceSystem K) (fee : ℝ)
    (hj : ∀ b : H → ℝ, ∀ hb : ∀ h, 0 ≤ b h, b ≤ a.discount →
      (coords V M d u).Joint hb hk C (capture V M L m s U d) fee)
    (S : Finset (FinPlace K)) (hS : Z.includes S) :
    (∑ v ∈ S, v.place.weight * loss V M L m s U d u κ C v (Z.flag v)) ≤
      discounted V M L m s U d u C a.discount + fee := by
  rw [← debt_eq,discounted,rebate_test,base_test]
  refine (coords V M d u).lawPS a.discount_pos hk C (capture V M L m s U d)
    lo (fun h j => ?_) (pure_capture _ _ _ _ _ _ _ hp) (I:=I) (fun _ => rfl)
    (L:=a.profile) a.enough Z.first Z.irr Z.ready Z.pos Z.finite Z.stable
    (hs.fed hg hw (G:=G) (R:=a.profile) rfl hB ho a.law)
    (fun h σ => (a.discount_eq h σ).le) hj S hS
  exact add_nonneg (hd j.1) (hg.pos.le.trans (hg.bot h))

end OrderTriple.Graph
end

noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open OrderTriple.Tree OrderTriple.Tensor OrderTriple.Hall OrderTriple.Polar Bridge
open OrderTriple.Press OrderTriple.Scale Matrix
open scoped Kronecker
variable {D : Type} [Fintype D] {q m : ℕ} {I : Sector} [DecidableEq P] [LinearOrder H]
variable (V : D × Channel P rank → Panel K q I) (M : Matrix D D (𝓞 K))
    (L : Forms K P rank) (m : ℕ) (s U : ℝ) (d : D → ℝ) (u : H → ℝ)
    {v : FinPlace K} {κ w₀ t : ℝ} {E : EndowmentPS K} {g : Rate}
    {c : D × Channel P rank → ℝ} {C : PriceSystem K}

local instance : Costs := Cone.costs
local instance : Bose := bose

lemma ordinary_lossPS (hk : 0 < κ) (hv : E.w v = 0)
    (hs : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, Allow C v κ t m s (exp (g.r 100010)) (g.r 4) (c i) (V i))
    (hu : Tiers w₀ U u) (hd : ∀ i, d i + U ≤ g.r 60004)
    (he : Limit g 1 (Module.finrank ℚ K)) :
    q*I.mass*((∑ i, c i) - Fintype.card (D × Channel P rank)*(t*g.r 170000)) ≤
      loss V M L m s U d u κ C v (E.flag v) := by
  have hb : ∀ i : D × Channel P rank, paired d (heat (P:=P) U u) i ≤ g.r 60004 := by
    rintro ⟨i,j|j⟩
    · exact hd i
    exact le_trans (add_le_add le_rfl
      ((le_add_of_nonneg_right hu.pos.le).trans (hu.bound j.1))) (hd i)
  rw [loss]
  refine (exponent_saving h profiles hk hs hb he (M ⊗ₖ diff L)).trans
    (sub_le_sub le_rfl ?_)
  change (C.W v κ).cost _ ≤ (C.W v κ).cost (primeTest V M (diff L) m s d (heat U u))
  rw [base_test,flag_test]
  exact (coords V M d u).free (f:=E.flag) (v:=v) hk C _ (by simp [EndowmentPS.flag,Task.setWeights,hv])

end OrderTriple.Graph
end

noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Atlas Jets Jets.Prism Jets.Frame OrderTriple.Column
variable [LinearOrder H] {α : Type} [Fintype α]
    {v : FinPlace K} {f : α → Band} {V : Prism v.resPrime K} {M : Mosaic v.resPrime f}
    {q : α → ℕ} {O : H → Orders K α} {d : 𝓞 K} {x : Fin 2 → 𝓞 K}
    {L : Forms K P rank} {F : Spectral.Flag} {w : α → Gal(K/ℚ) → P → ℕ}
    {N₀ : ℕ} {g : ℝ} {C : Fontaine v.resPrime}
open OrderTriple.Mass OrderTriple.Energy Cyclic Weighted Cyclic.Bridge
variable {E : EndowmentPS K} {r : FinPlace K → ℝ}

namespace EndowmentPS

def principal (E : EndowmentPS K) (r : FinPlace K → ℝ) (v : FinPlace K) :=
  (r v + Energy.contactPS E.cover v.resPrime/2)/lp v + Shape.hex.penalty (E.f v)*E.w v

lemma normal (E : EndowmentPS K) : E.y 0 * E.z = E.y 1 := mul_div_cancel₀ _ E.first

lemma lift_point (E : EndowmentPS K) :
    ∃ x : Fin 2 → 𝓞 K, x 0 ≠ 0 ∧ (x 0:K)*E.z = x 1 := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) E.y
  choose y hy using hd
  have he (j) : (y j:K) = (d.val:K)*E.y j := hy j
  refine ⟨y,?_,?_⟩
  · have hz := mul_ne_zero (show (d.val:K) ≠ 0 by
      exact_mod_cast nonZeroDivisors.coe_ne_zero d) E.first
    rw [← he] at hz
    exact_mod_cast hz
  rw [he,he,mul_assoc,normal]

lemma recenter (h : AcceptPS E.cover E.y v (E.w v) (r v) (E.f v))
    (h₀ : x 0 ≠ 0) (he : (x 0:K)*E.z = x 1) :
    (E.flag v).pivot (position x) ≠ 0 ∧
      ∀ C : Fontaine v.resPrime,
        PayPS C (emb v 1 ((E.flag v).slope (position x))) E.cover (E.w v) (E.principal r v) := by
  have h₁ : position x 0 ≠ 0 := by unfold position; exact_mod_cast h₀
  change position x 0 * E.z = position x 1 at he
  have hp : (E.flag v).pivot E.y ≠ 0 := h.2.1
  rw [pivot_monic E.normal] at hp
  refine ⟨by rw [pivot_monic he]; exact mul_ne_zero h₁ (right_ne_zero_of_mul hp),?_⟩
  rw [slope_monic he h₁,← slope_monic E.normal E.first]
  exact h.2.2.2

end EndowmentPS

end OrderTriple.Graph
end

noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Atlas Jets Jets.Prism Jets.Frame OrderTriple.Column
variable [LinearOrder H] {α : Type} [Fintype α]
    {v : FinPlace K} {f : α → Band} {V : Prism v.resPrime K} {M : Mosaic v.resPrime f}
    {q : α → ℕ} {O : H → Orders K α} {d : 𝓞 K} {x : Fin 2 → 𝓞 K}
    {L : Forms K P rank} {F : Spectral.Flag} {w : α → Gal(K/ℚ) → P → ℕ}
    {N₀ : ℕ} {g : ℝ} {C : Fontaine v.resPrime}
open OrderTriple.Mass OrderTriple.Energy Cyclic Weighted Cyclic.Bridge
variable {E : EndowmentPS K} {r : FinPlace K → ℝ}
variable [IsGalois ℚ K]
    (hpay : ∀ v, AcceptPS E.cover E.y v (E.w v) (r v) (E.f v))
    (hs : DepictsPS f q E.cover) (hf : ∀ i j, i ≠ j → ∀ r ∈ f i, r ∉ f j)

def SelectedPS (E : EndowmentPS K) (r : FinPlace K → ℝ) (q : α → ℕ)
    (x : Fin 2 → 𝓞 K) (v : FinPlace K) (M : Mosaic v.resPrime f) :=
  ∃ hp : (E.flag v).pivot (position x) ≠ 0,
    Nonempty (Portfolio (ground v) M q hp (E.principal r v))

include hpay hs hf in
lemma select_portfolioPS (h₀ : x 0 ≠ 0) (he : (x 0:K)*E.z = x 1) (v : FinPlace K) :
    ∃ M : Mosaic v.resPrime f, SelectedPS E r q x v M := by
  obtain ⟨hp,hp'⟩ := EndowmentPS.recenter (hpay v) h₀ he
  obtain ⟨M,hM⟩ := portfolioPS hp hs (uniform_coherent _) (E.pos v) rfl (hp' (ground v)) hf
  exact ⟨M,hp,hM⟩

variable [DecidableEq P]
lemma chosen_ordersPS
    (T : ∀ i τ, Adapted L E.z τ (w i τ) (demand rank q O i τ))
    (hw : ∀ i τ j, w i τ j ≤ N₀) (h₀ : x 0 ≠ 0) (he : (x 0:K)*E.z = x 1)
    (hv : Available v ((ground v).prism K)) (hM : SelectedPS E r q x v M) :
    Late ((ground v).prism K) f w N₀ L (E.flag v) M.base
      (fun u => netAt T M (ground v) (E.flag v) N₀ (E.principal r v) +
        obligation f (demand rank q O) u) := by
  obtain ⟨d,hd,J,hJ⟩ := factor_boards h₀ he T
  obtain ⟨_,⟨D⟩⟩ := hM
  exact net_bid J T hJ h₀ hd hw he D hv

end OrderTriple.Graph
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open Placement.Terrace Atlas OrderTriple.Graph OrderTriple.Column Spectral
variable {K : Type} [Field K] [NumberField K] {H J α : Type} [Fintype H] [Fintype J]
    [LinearOrder H] [DecidableEq J] [LinearOrder α] [Fintype α] {rank : H → ℕ} {T : Layout}
    {G : Mesh α} {Y : ℕ → Pattern T K α} {n : ℕ} {sym : J → Fin (n+1)}
    {E : EndowmentPS K} {A₁ : TariffPS E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
def extraOrderPS (A₁ : TariffPS E G rank) (h : H) : Orders K α :=
  fun i τ => A₁.offset h (A₁.residuePS τ) i

variable [IsGalois ℚ K]
local instance : Costs := Cone.costs
local instance : Bose := bose

def scorePS (ho : Organized R E.z Y sym A₁.orders)
    (M : Mosaic v.resPrime (tile G A₁.origin)) (r : FinPlace K → ℝ) :=
  netAt (q:=A₁.base) (O:=extraOrderPS A₁) ho M (ground v) (E.flag v) (Fintype.card T.Loc)
    (E.principal r v)

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentPS K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffPS E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
def MatchesPS (a : TariffPS E G rank) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1)) :=
  volumes G a.origin Y (Graph.symbols rank sym) =
    finrank ℚ K * ∑ i : BlockIndex rank, a.discount i.1

omit [DecidableEq J] [LinearOrder H'] in
lemma remove_widthPS (a : TariffPS E G rank) (X : Tensor.RowData K (Channel J rank))
    (hm : MatchesPS a Y sym) (W : ℝ) (m : ℕ) :
    Graph.saving G a.orders X a.discount (finrank ℚ K*(W-log m)) +
      volumes G a.origin Y (Graph.symbols rank sym)*W =
    Graph.saving G a.orders X a.discount 0 +
      log m * volumes G a.origin Y (Graph.symbols rank sym) := by
  have he : ∀ x : ℝ, Graph.saving G a.orders X a.discount x =
      Graph.saving G a.orders X a.discount 0 - (∑ i : BlockIndex rank, a.discount i.1)*x := by
    intro x
    rw [Graph.saving,Graph.saving,Finset.sum_mul,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he,show volumes G a.origin Y (Graph.symbols rank sym) = finrank ℚ K * ∑ i : BlockIndex rank, a.discount i.1 from hm]
  ring

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Cascade
open Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K]
open Cyclic OrderTriple.Graph
lemma supply_densePS (E : EndowmentPS K) (τ : K →+* ℂ) : DenseRange (intEmb τ) := by
  obtain ⟨w,hw⟩ := E.ready.cube
  obtain ⟨a,ha⟩ := E.ready.two
  have hw' : w^2+w+1=0 := by simpa [Shape.Root,Shape.e] using hw
  have hx : w^3=1 := by linear_combination (w-1)*hw'
  have hw₀ : IsIntegral ℤ w := IsIntegral.of_pow (by decide : 0 < 3)
    (hx.symm ▸ isIntegral_one)
  have ha₀ : IsIntegral ℤ a := IsIntegral.of_pow (by decide : 0 < 2) (by
    rw [ha,show (2:K) = 1+1 by ring]
    exact isIntegral_one.add isIntegral_one)
  have ht : (τ a)^2=2 := by rw [← map_pow,ha,show (2:K) = 1+1 by ring,map_add,map_one]; ring
  have hi : (τ w).im ≠ 0 := by
    intro he
    have hc := congrArg Complex.re (congrArg τ hw')
    simp [pow_two,he] at hc
    nlinarith [sq_nonneg ((τ w).re+1/2)]
  intro x
  exact full_plane (intEmb τ).range ⟨(⟨a,ha₀⟩ : 𝓞 K),rfl⟩ ht
    ⟨(⟨w,hw₀⟩ : 𝓞 K),rfl⟩ hi x

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open Placement.Terrace Atlas OrderTriple.Graph OrderTriple.Column Spectral
variable {K : Type} [Field K] [NumberField K] {H J α : Type} [Fintype H] [Fintype J]
    [LinearOrder H] [DecidableEq J] [LinearOrder α] [Fintype α] {rank : H → ℕ} {T : Layout}
    {G : Mesh α} {Y : ℕ → Pattern T K α} {n : ℕ} {sym : J → Fin (n+1)}
    {E : EndowmentPS K} {A₁ : TariffPS E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
open Relief Module
variable {Q : Finset Nat.Primes} {A D : ℝ}
    {C : RationalForms K J rank} {γ : BlockIndex rank → ℝ}
    {β : α → Gal(K/ℚ) → BlockIndex rank → ℕ}
    {size : Channel J rank → ℝ}
open Short

omit [Fintype J] [DecidableEq J] [LinearOrder H] in
lemma flag_voidPS (v : FinPlace K) (X : Tensor.RowData K (Channel J rank))
    (h : E.w v = 0) : effect X (E.flag v) = flagPay K (E.flag v) γ D := by
  have he : (E.flag v).w = 0 := by change E.w v * lp v = 0; rw [h,zero_mul]
  simp [effect,flagPay,flagWeight,he]

end OrderTriple.Press
end
